import Submission.M4
import Submission.M6
import Submission.M73
import Submission.M76

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw table: the composition `frontierL2WBV_raw_of`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `lp_side` with the final `omega` run on a pruned context. -/
macro "lp_side_rm" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame, $ts,*] <;> first | omega_lite | omega))

/-! ## Reading the plan lengths -/

theorem l2wbvRaw_goodPos (x : OracleInst) (hp : 0 < x.p) :
    0 < (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
  have h := selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp)
  have hc : 1 ≤ (mid x hp+outer x hp).choose (mid x hp) := Nat.choose_pos (by omega)
  have : (0 : ℝ) < (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
    have : (1 : ℝ) ≤ ((mid x hp+outer x hp).choose (mid x hp) : ℕ) := by exact_mod_cast hc
    linarith
  exact_mod_cast this

/-- The words of the plan header reached from the layout record. -/
theorem l2wbvRaw_lens {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    (h : L2LaidAt ps lim x hp source plan gh mem live gh.lay) :
    mem (gh.lay+10) = (gh.stop : ℤ) ∧ ((gh.lay+10 : ℕ) : ℤ) ∈ live ∧
    mem (gh.stop+12) = (freeBase x hp gh.fr₀ : ℤ) ∧ ((gh.stop+12 : ℕ) : ℤ) ∈ live ∧
    mem (freeBase x hp gh.fr₀) = (plan.shiftsL.length : ℤ) ∧ ((freeBase x hp gh.fr₀ : ℕ) : ℤ) ∈ live ∧
    mem (freeBase x hp gh.fr₀+1) = (plan.shiftsR.length : ℤ) ∧
    ((freeBase x hp gh.fr₀+1 : ℕ) : ℤ) ∈ live ∧
    0 < plan.shiftsL.length ∧ 0 < plan.shiftsR.length ∧
    plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp ∧
    gh.stop+14 ≤ gh.lay ∧ freeBase x hp gh.fr₀+6 ≤ gh.stop := by
  obtain ⟨⟨-,hPS,hG,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := h
  obtain ⟨lp,rp,rc,rgp,hseg,-,-,-,-,p6,p7,p8,p9,hsp⟩ := hPS
  obtain ⟨hL,hR,-,hcL,hcR,-⟩ := hG
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e12 : mem (gh.stop+12) = (freeBase x hp gh.fr₀ : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 12 (by norm_num)
  obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (l2wbvRaw_goodPos x hp)
  obtain ⟨sL,hsL,-⟩ := hcL Q hQ (fun _ => false)
  obtain ⟨sR,hsR,-⟩ := hcR Q hQ (fun _ => false)
  have hL0 : 0 < plan.shiftsL.length := List.length_pos_of_mem hsL
  have hR0 : 0 < plan.shiftsR.length := List.length_pos_of_mem hsR
  refine ⟨h10,?_,e12,?_,by simpa using hseg 0 (by simp),?_,by simpa using hseg 1 (by simp),?_,
    hL0,hR0,hL,hR,hStopLay,by omega⟩
  · have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  · have := hCtxL 12 (by norm_num) (by norm_num); push_cast; exact this
  · have := hsp 0 (by norm_num) (by push_cast; omega); simpa using this
  · have := hsp 1 (by norm_num) (by push_cast; omega); push_cast; exact this

/-! ## Transport of the tables -/

theorem l2wbv_mix_lt {a b c n : ℕ} (ha : a < n) (hb : b < c) : a*c+b < n*c :=
  calc a*c+b < a*c+c := by omega
    _ = (a+1)*c := by ring
    _ ≤ n*c := Nat.mul_le_mul_right _ ha

theorem l2wbvG1_mono {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {g1 top : ℕ} (h : L2WGamma1At x hp mem live g1 top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') : L2WGamma1At x hp mem' live' g1 top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,h2,fun i a b => hL (h3 i a b)⟩
  have : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
    have := i.isLt; have := q.isLt; nlinarith
  rw [hK _ (by omega)]; exact h1 i q

theorem l2wbvG2_mono {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {g2 top : ℕ} (h : L2WGammaAt x hp mem live g2 top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') : L2WGammaAt x hp mem' live' g2 top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,h2,fun i a b => hL (h3 i a b)⟩
  have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    have := i.isLt; have := q.isLt; nlinarith
  rw [hK _ (by omega)]; exact h1 i q

theorem l2wbvSorted_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {sc top : ℕ} (h : L2WSortedAt x hp mem live sc top)
    (hK : ∀ z < top, mem' z = mem z) (hL : live ⊆ live') : L2WSortedAt x hp mem' live' sc top := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hK _ (by omega)]; exact h2 j hj,h3,fun i a b => hL (h4 i a b)⟩

theorem l2wbvBandTab_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {band : WalshBandTransform ℤ (mid x hp) (outer x hp)} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {bt f : ℕ} (h : L2WBVBandTabAt x hp band mem live bt f) (hK : ∀ z < f, mem' z = mem z)
    (hL : live ⊆ live') : L2WBVBandTabAt x hp band mem' live' bt f := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hidx : ∀ ρ < pcB x hp, ∀ (nb fq : Fin (outer x hp) → Bool) (hh : FoldMiddle (mid x hp)),
      l2wbvBandIdx ρ nb fq hh < l2wbvBandSize x hp := by
    intro ρ hρ nb fq hh
    have a1 := (walshWordIndex _ nb).isLt
    have a2 := (walshWordIndex _ fq).isLt
    have a3 := (walshWordIndex _ hh.1).isLt
    have a4 := (walshWordIndex _ hh.2).isLt
    unfold l2wbvBandIdx l2wbvBandSize l2wbvWI
    have e4 : 4^outer x hp = 2^outer x hp*2^outer x hp := by rw [← mul_pow]; norm_num
    have e4' : 4^mid x hp = 2^mid x hp*2^mid x hp := by rw [← mul_pow]; norm_num
    rw [e4,e4']
    set A := 2^outer x hp; set Bm := 2^mid x hp
    set u := (walshWordIndex (outer x hp) nb).val; set w := (walshWordIndex (outer x hp) fq).val
    set y := (walshWordIndex (mid x hp) hh.1).val; set z := (walshWordIndex (mid x hp) hh.2).val
    have s1 : (ρ*A+u)*A+w < pcB x hp*A*A := l2wbv_mix_lt (n := pcB x hp*A) (l2wbv_mix_lt (n := pcB x hp) hρ a1) a2
    have s2 : y+Bm*z < Bm*Bm := by
      have := l2wbv_mix_lt (c := Bm) (n := Bm) a4 a3
      rw [Nat.mul_comm Bm z,Nat.add_comm]; exact this
    have := l2wbv_mix_lt (c := Bm*Bm) s1 s2
    calc _ = ((ρ*A+u)*A+w)*(Bm*Bm)+(y+Bm*z) := rfl
      _ < pcB x hp*A*A*(Bm*Bm) := this
      _ = _ := by ring
  refine ⟨h1,by rw [hK _ (by omega)]; exact h2,fun i a b => hL (h3 i a b),
    fun c hc => by rw [hK _ (by omega)]; exact h4 c hc,fun Q hQ ρ hρ hs nb fq hh => ?_⟩
  have := hidx ρ hρ nb fq hh
  rw [hK _ (by omega)]; exact h5 Q hQ ρ hρ hs nb fq hh

theorem l2wbvGateTab_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {side : Bool} {ti : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {gt f : ℕ} (h : L2WBVGateTabAt x hp plan side ti mem live gt f) (hK : ∀ z < f, mem' z = mem z)
    (hL : live ⊆ live') : L2WBVGateTabAt x hp plan side ti mem' live' gt f := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1,by rw [hK _ (by omega)]; exact h2,fun i a b => hL (h3 i a b),
    fun c hc => by rw [hK _ (by omega)]; exact h4 c hc,fun Q hQ ρ hρ hs hh => ?_⟩
  have a3 := (walshWordIndex _ hh).isLt
  have : ρ*2^mid x hp+l2wbvWI hh < pcB x hp*2^mid x hp := l2wbv_mix_lt hρ a3
  rw [hK _ (by omega)]; exact h5 Q hQ ρ hρ hs hh

/-! ## The body -/

/-- Frame `[r, lay, d₁, rt, so, s, g, pg]`. -/
def l2wbvRawBody (pDiv pBands pGates pFill : ℕ) : Stmt :=
  .set 8 (M (v 2 +' k 2)) ;; .set 9 (M (v 4 +' k 3)) ;; .set 9 (M (v 9 +' v 5)) ;;
  .set 10 (M (v 4 +' k 2)) ;; .set 9 (M (v 10 +' v 9)) ;; .set 9 (v 8 +' k 15 *' v 9) ;;
  .set 10 (M (v 7 +' k 1)) ;; .set 11 (M (v 7 +' k 2)) ;; .set 12 (M (v 7 +' k 3)) ;;
  .set 13 (M (v 0 +' k 4)) ;; .set 14 (M (v 1 +' k 10)) ;; .set 14 (M (v 14 +' k 12)) ;;
  .set 15 (M (v 14)) ;; .set 16 (M (v 14 +' k 1)) ;; .set 17 (v 15 *' v 16) ;;
  .call pDiv [M (v 9 +' k 11), v 17] 18 ;; .set 18 (M (v 9 +' k 11) -' v 18 *' v 17) ;;
  .call pDiv [v 18, v 16] 19 ;; .set 20 (v 18 -' v 19 *' v 16) ;;
  .call pBands [v 1, v 3, v 12, v 13, M (v 9 +' k 5), M (v 9), M (v 9 +' k 1), M (v 9 +' k 10), v 6] 21 ;;
  .call pGates [v 1, v 10, v 12, v 13, M (v 9 +' k 5), v 19, v 20, M (v 21)] 22 ;;
  .call pFill [v 1, v 10, v 11, v 12, v 13, v 21, v 22, M (v 9 +' k 5), M (v 9 +' k 4), v 19, v 20,
    M (v 9 +' k 2), M (v 9 +' k 3), M (v 22)] 23 ;;
  .set 0 (v 23)

def l2wbvRawLib {ps : PlanStage} (Bd : L2WBVRawBands ps) (G : L2WBVRawGates ps) (F : L2WBVRawFill ps)
    (base : ℕ) : Program :=
  [l2wbvRawBody (base+1) (base+2+Bd.entry) (base+2+(Bd.lib (base+2)).length+G.entry)
    (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length+F.entry),
    l2wbvDivBody] ++
    Bd.lib (base+2) ++ G.lib (base+2+(Bd.lib (base+2)).length) ++
    F.lib (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length)

theorem l2wbvRawLib_installed {ps : PlanStage} (Bd : L2WBVRawBands ps) (G : L2WBVRawGates ps)
    (F : L2WBVRawFill ps) {P : Program} {base : ℕ} (h : Installed P base (l2wbvRawLib Bd G F base)) :
    P[base+0]? = some (l2wbvRawBody (base+1) (base+2+Bd.entry) (base+2+(Bd.lib (base+2)).length+G.entry)
      (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length+F.entry)) ∧
    P[base+1]? = some l2wbvDivBody ∧
    Installed P (base+2) (Bd.lib (base+2)) ∧
    Installed P (base+2+(Bd.lib (base+2)).length) (G.lib (base+2+(Bd.lib (base+2)).length)) ∧
    Installed P (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length)
      (F.lib (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length)) := by
  set a := (Bd.lib (base+2)).length
  set b := (G.lib (base+2+a)).length
  refine ⟨by rw [h 0 (by simp [l2wbvRawLib])]; simp [l2wbvRawLib,a,b],
    by rw [h 1 (by simp [l2wbvRawLib])]; simp [l2wbvRawLib],?_,?_,?_⟩
  · intro i hi
    have := h (2+i) (by simp [l2wbvRawLib,a,b] at hi ⊢; omega)
    rw [show base+(2+i) = base+2+i by omega] at this
    rw [this,l2wbvRawLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 2+i-(0+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (2+a+i) (by simp [l2wbvRawLib,a,b] at hi ⊢; omega)
    rw [show base+(2+a+i) = base+2+a+i by omega] at this
    rw [this,l2wbvRawLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 2+a+i-(0+1+1)-(Bd.lib (base+2)).length = i by simp only [a]; omega,
      List.getElem?_append_left hi]
  · intro i hi
    have := h (2+a+b+i) (by simp [l2wbvRawLib,a,b] at hi ⊢; omega)
    rw [show base+(2+a+b+i) = base+2+a+b+i by omega] at this
    rw [this,l2wbvRawLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

/-! ## The composition -/

@[simp] theorem l2wbv_toNat_ofNat (a n : ℕ) [n.AtLeastTwo] :
    ((a : ℤ)+(OfNat.ofNat n : ℤ)).toNat = a+OfNat.ofNat n := by
  have h : ((a : ℤ)+(OfNat.ofNat n : ℤ)) = ((a+OfNat.ofNat n : ℕ) : ℤ) := by push_cast; rfl
  rw [h, Int.toNat_natCast]

@[simp] theorem l2wbv_toNat_one (a : ℕ) : ((a : ℤ)+1).toNat = a+1 := by omega

theorem l2wbvRaw_pow_le (x : OracleInst) (hp : 0 < x.p) :
    4^mid x hp ≤ l2wbvRootLine x hp ∧ 4^mid x hp*4^mid x hp ≤ 16^(mid x hp+outer x hp) := by
  have a : 4^mid x hp ≤ 12^(mid x hp+outer x hp) :=
    (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have b : 12^(mid x hp+outer x hp) ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨a.trans b,?_⟩
  rw [← mul_pow]
  exact (Nat.pow_le_pow_right (by norm_num) (by omega))

set_option maxHeartbeats 16000000 in
/-- (glue) The raw table from the bands, the gates and the fill. -/
theorem frontierL2WBV_raw_of (ps : PlanStage) (hBd : Nonempty (L2WBVRawBands ps))
    (hG : Nonempty (L2WBVRawGates ps)) (hF : Nonempty (L2WBVRawFill ps))
    (hPoly : stub_pi% @frontierL2WBV_rawPoly.stmt) (hKey : stub_pi% @frontierL2WBV_rawKey.stmt) :
    Nonempty (L2WBVRaw ps) := by
  obtain ⟨Bd⟩ := hBd
  obtain ⟨G⟩ := hG
  obtain ⟨F⟩ := hF
  obtain ⟨s1,k1,h1⟩ := Bd.scratch_poly
  obtain ⟨s2,k2,h2⟩ := G.scratch_poly
  obtain ⟨s3,k3,h3⟩ := F.scratch_poly
  obtain ⟨w1,l1,g1⟩ := Bd.word_poly
  obtain ⟨w2,l2,g2⟩ := G.word_poly
  obtain ⟨w3,l3,g3⟩ := F.word_poly
  obtain ⟨w0,l0,g0⟩ := hPoly
  refine ⟨{
    lib := l2wbvRawLib Bd G F
    entry := 0
    C := Bd.C+G.C+F.C+400
    depth := Bd.depth+G.depth+F.depth+1
    scratch := fun pars => Bd.scratch pars+G.scratch pars+F.scratch pars
    scratch_poly := ?_
    word := fun pars => Bd.word pars+G.word pars+F.word pars+2*polyBound w0 l0 pars+2
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+s3+1+1,k1+k2+k3,fun pars => ?_⟩
    show Bd.scratch pars+G.scratch pars+F.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2+s3 by omega) (show k1 ≤ k1+k2+k3 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2+s3 by omega) (show k2 ≤ k1+k2+k3 by omega) pars
    have a3 := polyBound_mono (show s3 ≤ s1+s2+s3 by omega) (show k3 ≤ k1+k2+k3 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2+s3) (k1+k2+k3) pars
    have e2 := h2Q_polyBound_succ (s1+s2+s3+1) (k1+k2+k3) pars
    have := h1 pars; have := h2 pars; have := h3 pars
    omega
  · refine ⟨w0+w1+w2+w3+4,l0+l1+l2+l3,fun pars => ?_⟩
    show Bd.word pars+G.word pars+F.word pars+2*polyBound w0 l0 pars+2 ≤ _
    have a0 := polyBound_mono (show w0 ≤ w0+w1+w2+w3 by omega) (show l0 ≤ l0+l1+l2+l3 by omega) pars
    have a1 := polyBound_mono (show w1 ≤ w0+w1+w2+w3 by omega) (show l1 ≤ l0+l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w0+w1+w2+w3 by omega) (show l2 ≤ l0+l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w0+w1+w2+w3 by omega) (show l3 ≤ l0+l1+l2+l3 by omega) pars
    have e1 : polyBound (w0+w1+w2+w3+1) (l0+l1+l2+l3) pars = 2*polyBound (w0+w1+w2+w3) (l0+l1+l2+l3) pars :=
      h2Q_polyBound_succ _ _ _
    have e2 : polyBound (w0+w1+w2+w3+2) (l0+l1+l2+l3) pars = 2*polyBound (w0+w1+w2+w3+1) (l0+l1+l2+l3) pars :=
      h2Q_polyBound_succ _ _ _
    have e3 : polyBound (w0+w1+w2+w3+3) (l0+l1+l2+l3) pars = 2*polyBound (w0+w1+w2+w3+2) (l0+l1+l2+l3) pars :=
      h2Q_polyBound_succ _ _ _
    have e4 : polyBound (w0+w1+w2+w3+4) (l0+l1+l2+l3) pars = 2*polyBound (w0+w1+w2+w3+3) (l0+l1+l2+l3) pars :=
      h2Q_polyBound_succ _ _ _
    have := g1 pars; have := g2 pars; have := g3 pars
    have := h2Q_polyBound_pos (w0+w1+w2+w3) (l0+l1+l2+l3) pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord
    sb s g π bd D hCtx hs heg hDep hSp hsw hWd
  beta_reduce
  obtain ⟨hb0,hb1,hIB,hIG,hIF⟩ := l2wbvRawLib_installed Bd G F hInst
  have hCtx' := hCtx
  obtain ⟨hLaid,hLay,hOut,hPlan,hfe,hDir,hSeg,hPre,hf1pg,hfprt,hRes,hB⟩ := hCtx'
  have hbd := l2wbvCtx_bounds hCtx
  obtain ⟨dsp,-,-,-,hdkf,dksp⟩ := l2wbDirAt_seg hDir hSeg
  have hB' := hB
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,-,-⟩ := hB'
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  have hbs : bd s < m := by have := b16 s hs; have := hbm (s+1) (by omega); omega
  set i := π (bd s) with hi
  have him : i < m := (b11 (bd s) hbs).2
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  set cb := dk+15*i with hcb
  have hcbm : cb+15 ≤ dk+15*m := by omega
  have hW0 : 16^(mid x hp+outer x hp) ≤ polyBound w0 l0 (foldedScratchOracleTask.pars x) := g0 x hp
  obtain ⟨hRL4,h16⟩ := l2wbvRaw_pow_le x hp
  -- the plan words
  obtain ⟨v_stop,l_stop,v_free,l_free,v_lenL,l_lenL,v_lenR,l_lenR,hL0,hR0,hL2,hR2,hstl,hfst⟩ :=
    l2wbvRaw_lens hLaid
  set lenL := plan.shiftsL.length with hlenL
  set lenR := plan.shiftsR.length with hlenR
  set free := freeBase x hp gh.fr₀ with hfree
  have hsh4 : sh ≤ 4^mid x hp := by
    rw [show 4^mid x hp = 2^mid x hp*2^mid x hp by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul hL2 hR2
  -- the prelude words
  obtain ⟨G1,G2,SC,hPS,hPL,hpf,hG1,hG2,hSC⟩ := hPre
  have v_g1 : mem (pg+1) = (G1 : ℤ) := by simpa using hPS 1 (by simp)
  have v_g2 : mem (pg+2) = (G2 : ℤ) := by simpa using hPS 2 (by simp)
  have v_sc : mem (pg+3) = (SC : ℤ) := by simpa using hPS 3 (by simp)
  have l_g1 : (pg : ℤ)+1 ∈ live := hPL 1 (by norm_num) (by norm_num)
  have l_g2 : (pg : ℤ)+2 ∈ live := hPL 2 (by norm_num) (by norm_num)
  have l_sc : (pg : ℤ)+3 ∈ live := hPL 3 (by norm_num) (by norm_num)
  -- the good count
  obtain ⟨tab,hrS,hrL,hrt,htf,-⟩ := hPlan
  have v_B : mem (r+4) = (pcB x hp : ℤ) := by simpa using hrS 4 (by simp)
  have l_B : (r : ℤ)+4 ∈ live := hrL 4 (by norm_num) (by norm_num)
  -- the bucket words
  have v_dk : mem (d₁+2) = (dk : ℤ) := by simpa using hSeg 2 (by simp)
  have l_dk : (d₁ : ℤ)+2 ∈ live := by have := dsp 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_sb : mem (so+3) = (sb : ℤ) := by simpa using b1 3 (by simp)
  have l_sb : (so : ℤ)+3 ∈ live := by have := b2 3 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_ord : mem (so+2) = (ord : ℤ) := by simpa using b1 2 (by simp)
  have l_ord : (so : ℤ)+2 ∈ live := by have := b2 2 (by norm_num) (by norm_num); push_cast at this; exact this
  have v_bd : mem (sb+s) = (bd s : ℤ) := b13 s hs.le
  have l_bd : (sb : ℤ)+s ∈ live := by
    have := b10 s (by omega) (by omega); push_cast at this; exact this
  have v_i : mem (ord+bd s) = (i : ℤ) := (b11 (bd s) hbs).1
  have l_i : (ord : ℤ)+(bd s : ℕ) ∈ live := by
    have := b7 (bd s) (by omega) (by omega); push_cast at this; exact this
  -- the cell words
  obtain ⟨hnat,c11,hc11,hc11lt⟩ := hKey hCtx him
  have l_cw : ∀ t : ℕ, t < 15 → (cb : ℤ)+(t : ℤ) ∈ live := fun t ht => by
    have := dksp (15*(i:ℤ)+(t:ℤ)) (by omega) (by have := him; omega)
    rw [hcb]; push_cast; rwa [add_assoc]
  obtain ⟨c0,v_c0⟩ := hnat 0 (by norm_num)
  obtain ⟨c1,v_c1⟩ := hnat 1 (by norm_num)
  obtain ⟨c2,v_c2⟩ := hnat 2 (by norm_num)
  obtain ⟨c3,v_c3⟩ := hnat 3 (by norm_num)
  obtain ⟨c4,v_c4⟩ := hnat 4 (by norm_num)
  obtain ⟨c5,v_c5⟩ := hnat 5 (by norm_num)
  obtain ⟨c10,v_c10⟩ := hnat 10 (by norm_num)
  rw [← hcb] at v_c1 v_c2 v_c3 v_c4 v_c5 v_c10 hc11
  simp only [Nat.add_zero] at v_c0
  rw [← hcb] at v_c0
  -- the clocks and words
  have hrl1 : 1 ≤ l2wbvRootLine x hp := le_trans (Nat.one_le_pow _ _ (by norm_num)) hRL4
  have hWall : ((Bd.word (foldedScratchOracleTask.pars x)+G.word (foldedScratchOracleTask.pars x)+F.word (foldedScratchOracleTask.pars x)+2*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 : ℕ) : ℤ) ≤ lim.word := hWd
  have hWB : (Bd.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWG : (G.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWF : (F.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hW16 : ((2*16^(mid x hp+outer x hp)+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show 2*16^(mid x hp+outer x hp)+2 ≤
      Bd.word (foldedScratchOracleTask.pars x)+G.word (foldedScratchOracleTask.pars x)+F.word (foldedScratchOracleTask.pars x)+2*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 by omega)) hWall
  have hd : d < lim.depth := by omega
  have hgsp : g+(Bd.scratch (foldedScratchOracleTask.pars x)+G.scratch (foldedScratchOracleTask.pars x)+F.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  have hTX : (Bd.C+G.C+F.C+400)*l2wbvRootLine x hp = Bd.C*l2wbvRootLine x hp+G.C*l2wbvRootLine x hp+F.C*l2wbvRootLine x hp+400*l2wbvRootLine x hp := by ring
  have h4M1 : 1 ≤ 4^mid x hp := Nat.one_le_pow _ _ (by norm_num)
  have h44 : 4^mid x hp ≤ 4^mid x hp*4^mid x hp := Nat.le_mul_of_pos_right _ h4M1
  have hc11W : c11+sh+1 ≤ 2*16^(mid x hp+outer x hp)+1 := by
    have : c11 ≤ 4^mid x hp*4^mid x hp := le_trans hc11lt.le (Nat.mul_le_mul_left _ hsh4)
    omega
  have hshw : (sh : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show sh ≤ 2*16^(mid x hp+outer x hp)+2 by
    omega)) hW16
  have hfr : fr ≤ e₀ := hfe
  have hpgf : pg+4 ≤ fp := hpf
  refine IMeets.of_body hb0 ?_
  unfold l2wbvRawBody
  refine IEnds.setToThen (dk : ℤ) ⟨by lp_side_rm [], by simp [Expr.val,Op.eval,frame]; rw [show ((d₁:ℤ)+2).toNat = d₁+2 from Int.toNat_natCast (d₁+2)]; exact v_dk⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,l_dk]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (sb : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+3).toNat = so+3 from Int.toNat_natCast (so+3)]; exact v_sb⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_sb]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (bd s : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; exact v_bd⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_bd]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (ord : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+2).toNat = so+2 from Int.toNat_natCast (so+2)]; exact v_ord⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_ord]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (i : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; exact v_i⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_i]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (cb : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal,hcb]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal]) (by simp [Expr.cost]; omega) ?_
  have hrt1 : rt+1+2*(x.n*x.n) ≤ e₁ := hRes.2.1
  have l_stop' : (gh.lay : ℤ)+10 ∈ live := by exact_mod_cast l_stop
  have l_free' : (gh.stop : ℤ)+12 ∈ live := by exact_mod_cast l_free
  have l_lenR' : (free : ℤ)+1 ∈ live := by exact_mod_cast l_lenR
  refine IEnds.setToThen (G1 : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal,v_g1]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_g1]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (G2 : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((pg:ℤ)+2).toNat = pg+2 from Int.toNat_natCast (pg+2)]; exact v_g2⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_g2]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (SC : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((pg:ℤ)+3).toNat = pg+3 from Int.toNat_natCast (pg+3)]; exact v_sc⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_sc]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (pcB x hp : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((r:ℤ)+4).toNat = r+4 from Int.toNat_natCast (r+4)]; exact v_B⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_B]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (gh.stop : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((gh.lay:ℤ)+10).toNat = gh.lay+10 from Int.toNat_natCast (gh.lay+10)]; exact v_stop⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_stop']) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (free : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((gh.stop:ℤ)+12).toNat = gh.stop+12 from Int.toNat_natCast (gh.stop+12)]; exact v_free⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_free']) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (lenL : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal,v_lenL]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_lenL]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (lenR : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal,v_lenR]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_lenR']) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (sh : ℤ) ⟨⟨trivial,trivial,by simp [Expr.val,Op.eval,frame,setLocal]; have h := hshw; rw [hsh] at h; push_cast at h; exact h⟩,
      by simp [Expr.val,Op.eval,frame,setLocal,hsh]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal]) (by simp [Expr.cost]; omega) ?_
  -- the shift pair
  have l_c0 : (cb : ℤ) ∈ live := by simpa using l_cw 0 (by norm_num)
  have l_c1 : (cb : ℤ)+1 ∈ live := by exact_mod_cast l_cw 1 (by norm_num)
  have l_c2 : (cb : ℤ)+2 ∈ live := by exact_mod_cast l_cw 2 (by norm_num)
  have l_c3 : (cb : ℤ)+3 ∈ live := by exact_mod_cast l_cw 3 (by norm_num)
  have l_c4 : (cb : ℤ)+4 ∈ live := by exact_mod_cast l_cw 4 (by norm_num)
  have l_c5 : (cb : ℤ)+5 ∈ live := by exact_mod_cast l_cw 5 (by norm_num)
  have l_c10 : (cb : ℤ)+10 ∈ live := by exact_mod_cast l_cw 10 (by norm_num)
  have l_c11 : (cb : ℤ)+11 ∈ live := by exact_mod_cast l_cw 11 (by norm_num)
  have t1 : ((cb:ℤ)+1).toNat = cb+1 := Int.toNat_natCast (cb+1)
  have t2 : ((cb:ℤ)+2).toNat = cb+2 := Int.toNat_natCast (cb+2)
  have t3 : ((cb:ℤ)+3).toNat = cb+3 := Int.toNat_natCast (cb+3)
  have t4 : ((cb:ℤ)+4).toNat = cb+4 := Int.toNat_natCast (cb+4)
  have t5 : ((cb:ℤ)+5).toNat = cb+5 := Int.toNat_natCast (cb+5)
  have t10 : ((cb:ℤ)+10).toNat = cb+10 := Int.toNat_natCast (cb+10)
  have t11 : ((cb:ℤ)+11).toNat = cb+11 := Int.toNat_natCast (cb+11)
  obtain ⟨q,hq⟩ : ∃ q, c11/sh = q := ⟨_,rfl⟩
  obtain ⟨b,hbq⟩ : ∃ b, c11%sh = b := ⟨_,rfl⟩
  have hsh0 : 0 < sh := Nat.mul_pos hL0 hR0
  have hbsh : b < sh := by rw [← hbq]; exact Nat.mod_lt _ hsh0
  have hqsh : sh*q+b = c11 := by rw [← hq, ← hbq]; exact Nat.div_add_mod c11 sh
  have hq4 : q < 4^mid x hp := by
    rw [← hq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc11lt)
  have hqZ : (q:ℤ)*(sh:ℤ) = (c11:ℤ)-(b:ℤ) := by
    have h : ((sh*q+b : ℕ) : ℤ) = c11 := by rw [hqsh]
    push_cast at h; linear_combination h
  have hqZ' : (sh:ℤ)*(q:ℤ) = (c11:ℤ)-(b:ℤ) := by rw [mul_comm]; exact hqZ
  have hdw1 : ((c11+sh+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show c11+sh+1 ≤ 2*16^(mid x hp+outer x hp)+2 by omega)) hW16
  have h24 : 2^mid x hp ≤ 4^mid x hp := Nat.pow_le_pow_left (by norm_num) _
  have hdw2 : ((b+lenR+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show b+lenR+1 ≤ 2*16^(mid x hp+outer x hp)+2 by omega)) hW16
  obtain ⟨i',hi'q⟩ : ∃ i', b/lenR = i' := ⟨_,rfl⟩
  obtain ⟨j',hj'q⟩ : ∃ j', b%lenR = j' := ⟨_,rfl⟩
  have hi' : i' < lenL := by
    rw [← hi'q]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hbsh)
  have hj' : j' < lenR := by rw [← hj'q]; exact Nat.mod_lt _ hR0
  have hijZ : (i':ℤ)*(lenR:ℤ) = (b:ℤ)-(j':ℤ) := by
    have h : ((lenR*i'+j' : ℕ) : ℤ) = b := by rw [← hi'q, ← hj'q, Nat.div_add_mod]
    push_cast at h; linear_combination h
  have hijZ' : (lenR:ℤ)*(i':ℤ) = (b:ℤ)-(j':ℤ) := by rw [mul_comm]; exact hijZ
  have hjb : j' ≤ b := by rw [← hj'q]; exact Nat.mod_le _ _
  have hbc : b ≤ c11 := by rw [← hbq]; exact Nat.mod_le _ _
  have v_c11 : mem (cb+11) = (c11:ℤ) := hc11
  have hD1 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live) (a := c11)
    (dv := sh) hb1 hdw1
  rw [hq] at hD1
  have ht1 : l2wbvDivTime q ≤ 14*l2wbvRootLine x hp+20 := by unfold l2wbvDivTime; omega
  refine IEnds.callToThen hD1 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side_rm [setLocal]
  · simp [Expr.val,frame,setLocal,t11,v_c11]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_c11]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  refine IEnds.setToThen (b : ℤ) ⟨by lp_side_rm [setLocal,t11,v_c11],
      by simp [Expr.val,Op.eval,frame,setLocal,t11,v_c11] <;> omega⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_c11]) (by simp [Expr.cost]; omega) ?_
  have hD2 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live) (a := b)
    (dv := lenR) hb1 hdw2
  rw [hi'q] at hD2
  have ht2 : l2wbvDivTime i' ≤ 14*l2wbvRootLine x hp+20 := by unfold l2wbvDivTime; omega
  refine IEnds.callToThen hD2 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side_rm [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  refine IEnds.setToThen (j' : ℤ) ⟨by lp_side_rm [setLocal], by simp [Expr.val,Op.eval,frame,setLocal] <;> omega⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal]) (by simp [Expr.cost]; omega) ?_
  -- the bands
  have hBd := Bd.spec (base+2) P hIB lim (d+1) x hp source plan gh mem live rt f₁ e₁ SC fp g (c5:ℤ) c0 c1 c10
    hLaid (by omega) hRes (by omega) hSC (by omega) (by omega) (by omega) hsw hWB
  refine IEnds.callToThen hBd ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side_rm [setLocal]
  · simp [Expr.val,frame,setLocal,t1,t5,t10,v_c0,v_c1,v_c5,v_c10]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_c0,l_c1,l_c5,l_c10]
  rintro _ μ1 live1 ⟨bt,fb,rfl,hgbt,hbtf,hfbs,hL1,hK1,hBT⟩
  have hK1' : ∀ z < g, μ1 z = mem z := fun z hz => hK1 z (Or.inl hz)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hK1' z (by omega)) hL1
  have hG1a := l2wbvG1_mono hG1 (fun z hz => hK1' z (by omega)) hL1
  have hG2a := l2wbvG2_mono hG2 (fun z hz => hK1' z (by omega)) hL1
  have hSCa := l2wbvSorted_mono hSC (fun z hz => hK1' z (by omega)) hL1
  have v1_c2 : μ1 (cb+2) = (c2:ℤ) := by rw [hK1' _ (by omega)]; exact v_c2
  have v1_c3 : μ1 (cb+3) = (c3:ℤ) := by rw [hK1' _ (by omega)]; exact v_c3
  have v1_c4 : μ1 (cb+4) = (c4:ℤ) := by rw [hK1' _ (by omega)]; exact v_c4
  have v1_c5 : μ1 (cb+5) = (c5:ℤ) := by rw [hK1' _ (by omega)]; exact v_c5
  have v_bt : μ1 bt = (fb:ℤ) := hBT.2.1
  have l_bt : (bt:ℤ) ∈ live1 := by simpa using hBT.2.2.1 0 le_rfl (by omega)
  have hbt1 := hBT.1
  -- the gates
  have hGt := G.spec (base+2+(Bd.lib (base+2)).length) P hIG lim (d+1) x hp source plan gh μ1 live1 G1 SC fp fb
    (c5:ℤ) i' j' hLaid1 (by omega) hG1a hSCa (by omega) hi' hj' (by omega) (by omega) hsw hWG
  refine IEnds.callToThen hGt ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side_rm [setLocal]
  · simp [Expr.val,frame,setLocal,t5,v1_c5,v_bt]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hL1 l_c5,l_bt]
  rintro _ μ2 live2 ⟨gt,fg,rfl,hgt,hgtf,hfgs,hL2,hK2,hGT⟩
  have hK2' : ∀ z < fb, μ2 z = μ1 z := fun z hz => hK2 z (Or.inl hz)
  have hLaid2 := frontierL2Bd_laidTransport hLaid1 (fun z hz => hK2' z (by omega)) hL2
  have hG1b := l2wbvG1_mono hG1a (fun z hz => hK2' z (by omega)) hL2
  have hG2b := l2wbvG2_mono hG2a (fun z hz => hK2' z (by omega)) hL2
  have hSCb := l2wbvSorted_mono hSCa (fun z hz => hK2' z (by omega)) hL2
  have hBT2 := l2wbvBandTab_mono hBT (fun z hz => hK2' z hz) hL2
  have v2_c2 : μ2 (cb+2) = (c2:ℤ) := by rw [hK2' _ (by omega)]; exact v1_c2
  have v2_c3 : μ2 (cb+3) = (c3:ℤ) := by rw [hK2' _ (by omega)]; exact v1_c3
  have v2_c4 : μ2 (cb+4) = (c4:ℤ) := by rw [hK2' _ (by omega)]; exact v1_c4
  have v2_c5 : μ2 (cb+5) = (c5:ℤ) := by rw [hK2' _ (by omega)]; exact v1_c5
  have v_gt : μ2 gt = (fg:ℤ) := hGT.2.1
  have l_gt : (gt:ℤ) ∈ live2 := by simpa using hGT.2.2.1 0 le_rfl (Int.add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by norm_num) _)))
  have hgt1 := hGT.1
  -- the fill
  have hFl := F.spec (base+2+(Bd.lib (base+2)).length+(G.lib (base+2+(Bd.lib (base+2)).length)).length) P hIF
    lim (d+1) x hp source plan gh μ2 live2 _ G1 G2 SC fp bt fb gt fg fg (c5:ℤ) c4 i' j' c2 c3 hi' hj'
    hLaid2 (by omega) hG1b hG2b hSCb (by omega) hBT2 (by omega) hGT le_rfl (by omega) (by omega) hsw hWF
  refine IEnds.callToThen hFl ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side_rm [setLocal]
  · simp [Expr.val,frame,setLocal,t2,t3,t4,t5,v2_c2,v2_c3,v2_c4,v2_c5,v_gt]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hL2 (hL1 l_c2),hL2 (hL1 l_c3),
        hL2 (hL1 l_c4),hL2 (hL1 l_c5),l_gt]
  rintro _ μ3 live3 ⟨tb,f,rfl,hfgtb,htbf,hfs,hL3,hK3,hFA⟩
  refine IEnds.setTo (tb:ℤ) ⟨trivial,by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  refine ⟨tb,f,by simp [frame,setLocal],by omega,htbf,by omega,hL1.trans (hL2.trans hL3),?_,?_⟩
  · intro z hz
    show μ3 z = mem z
    rcases hz with hz|hz
    · rw [hK3 z (Or.inl (by omega)),hK2 z (Or.inl (by omega)),hK1 z (Or.inl hz)]
    · rw [hK3 z (Or.inr hz),hK2 z (Or.inr (by omega)),hK1 z (Or.inr (by omega))]
  dsimp only
  obtain ⟨hA1,hA2,hA3,hA4,hA5⟩ := hFA
  have hbound : 4^(mid x hp+outer x hp) ≤ l2wbvRawBound x hp := by
    unfold l2wbvRawBound
    exact (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
  refine ⟨hA1,hA2,hA3,fun c hc => (hA4 c hc).trans (by exact_mod_cast hbound),?_⟩
  intro blockL blockR hsh' hBl a
  obtain ⟨hBL,hBR⟩ := hBl
  have g0 : ((l2wbvCellAt sh mem dk i).getD 0 0).toNat = c0 := by simp [l2wbvCellAt,← hcb,v_c0]
  have g1 : ((l2wbvCellAt sh mem dk i).getD 1 0).toNat = c1 := by simp [l2wbvCellAt,← hcb,v_c1]
  have g2 : (l2wbvCellAt sh mem dk i).getD 2 0 = (c2:ℤ) := by simp [l2wbvCellAt,← hcb,v_c2]
  have g3 : (l2wbvCellAt sh mem dk i).getD 3 0 = (c3:ℤ) := by simp [l2wbvCellAt,← hcb,v_c3]
  have g4 : ((l2wbvCellAt sh mem dk i).getD 4 0).toNat = c10 := by simp [l2wbvCellAt,← hcb,v_c10]
  have g5 : ((l2wbvCellAt sh mem dk i).getD 5 0).toNat = c4 := by simp [l2wbvCellAt,← hcb,v_c4]
  have g7 : (l2wbvCellAt sh mem dk i).getD 7 0 = (c5:ℤ) := by simp [l2wbvCellAt,← hcb,v_c5]
  have hshift : l2wbvShift (l2wbvCellAt sh mem dk i) = b := by
    simp only [l2wbvShift,l2wbvCellAt,← hcb,List.getD_cons_succ,List.getD_cons_zero,v_c11]
    rw [← Int.natCast_mod,Int.toNat_natCast,hbq]
  have hmL : siteMask blockL.val = c2 := by rw [g2] at hBL; exact_mod_cast hBL
  have hmR : siteMask blockR.val = c3 := by rw [g3] at hBR; exact_mod_cast hBR
  have hfp1 : (finProdFinEquiv.symm ⟨l2wbvShift (l2wbvCellAt sh mem dk i),hsh'⟩).1 = ⟨i',hi'⟩ := by
    ext; simp [finProdFinEquiv,hshift,← hi'q]; rfl
  have hfp2 : (finProdFinEquiv.symm ⟨l2wbvShift (l2wbvCellAt sh mem dk i),hsh'⟩).2 = ⟨j',hj'⟩ := by
    ext; simp [finProdFinEquiv,hshift,← hj'q]; rfl
  rw [hA5 blockL blockR hmL hmR a]
  unfold l2wbvCellRaw
  rw [l2bkRawAt_eq_fill,hfp1,hfp2,g7,g4,g5,g0,g1]
  simp only [decide_eq_true_eq]

end

end Frontier
end APSPResearch


end
