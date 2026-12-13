import Submission.M112
import Submission.M124
import Submission.M127
import Submission.M129
import Submission.M4
import Submission.M6
import Submission.M75
import Submission.M76
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the stage `frontierH2Q3WT_tags`

`frontierH2Q3WT_tags_done : type_of% @frontierH2Q3WT_tags`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wzNeed (a b : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (a+b+60) (a+10) pars, cells := polyBound 24 5 pars, depth := 6 }

theorem h2q3wzNeed_poly (a b : ℕ) : PolyNeedN (h2q3wzNeed a b) := by
  have hP : ∀ pars : List ℕ, 1 ≤ (pars.map (·+1)).prod := fun pars => List.prod_pos (fun i hi => by obtain ⟨j,-,rfl⟩ := List.mem_map.mp hi; exact Nat.succ_pos j)
  refine ⟨a+b+60,a+10,fun pars => ⟨le_rfl,?_,?_⟩⟩
  · unfold polyBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right (hP pars) (by omega))
  · unfold polyBound
    show 6 ≤ _
    have h1 : 2^60 ≤ 2^(a+b+60) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ (pars.map (·+1)).prod^(a+10) := Nat.one_le_pow _ _ (hP pars)
    have : 2^60 ≤ 2^(a+b+60)*(pars.map (·+1)).prod^(a+10) := h1.trans (Nat.le_mul_of_pos_right _ h2)
    have : 6 ≤ 2^60 := by norm_num
    omega

theorem h2q3wz_cells {n s p len T mid W a b : ℕ} (hz : ZSz n s p len T mid W a b) (hg : (s*p)^4 ≤ n)
    (hl : len = (n+s-1)/s*(n*n)) :
    4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1) ≤ 2^24*n^5 := by
  have hn := hz.n1
  have hN : zNN len T ≤ 2^18*n^5 := by
    calc zNN len T = len*(T*2+1) := rfl
      _ ≤ n^3*(131073*n^2) := Nat.mul_le_mul hz.len hz.T
      _ = 131073*n^5 := by ring
      _ ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
  have hbb := (zsz_bb hz hg hl).trans (hz.len.trans (zsz_pw hn (by norm_num : 3 ≤ 5)))
  have h1 : 1 ≤ n^5 := Nat.one_le_pow _ _ hn
  have : 2*(2^18*n^5)+13+n^5 ≤ 2^24*n^5 := by nlinarith
  omega

theorem h2q3wz_stage (a b : ℕ) (hb : 0 < b) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3WIds ps) (H2Q3WTagsX a b ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := fun base => h2q3wzLib a b base
    entry := 0
    K := (2300000+2500*(a+b))*Cenv+1
    N := Nenv
    g := fun pars => (2300000+2500*(a+b))*l2LayEnv 2 pars+1
    need := h2q3wzNeed a b
    need_poly := h2q3wzNeed_poly a b
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan bb hbb mem live r fr hPre hOk
  obtain ⟨hE,hSet,hPow,hMark,hScan,hFin,hZero,hClog,hCeil,-,-⟩ := h2q3wzLib_get hInst
  obtain ⟨r₁,qw,rc,frc,wid,hHead,hfrc,hCat,hQw,hWid⟩ := hPre
  have hCat' := hCat
  have hHead' := hHead
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead'
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  obtain ⟨r₁c,pl,pr,nGood,cat,mat,rkL,rkR,hHeadC,hNG,hcatT,hmatF,hmatS,hmatle,hrkLT,hrkRT,hTl,hTr⟩ := hCat'
  obtain ⟨frC,hSegC,hSpanC,hfC1,hfC2,-⟩ := hHeadC
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hg4 : (x.s*x.p)^4 ≤ x.n := hIn.guard.2.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hWd : ((polyBound (a+b+60) (a+10) pars : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hD : d+6 ≤ lim.depth := hOk.depth
  have hz := zx_sz a b x hp hn hs hFit
  have hlen : x.len = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wi_get_le pars 0
  have hword0 : 0 ≤ lim.word := le_trans (by positivity) hsw
  set B := lim.word.toNat with hBdef
  have hB : (B : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ B := by omega
  have hX : 2^(a+b+60)*x.n^(a+10) ≤ B := by
    have h1 : x.n^(a+10) ≤ ((pars.map (·+1)).prod)^(a+10) := Nat.pow_le_pow_left (by omega) _
    have h2 : 2^(a+b+60)*x.n^(a+10) ≤ polyBound (a+b+60) (a+10) pars :=
      Nat.mul_le_mul_left _ h1
    omega
  have hcl := h2q3wz_cells hz hg4 hlen
  have hn5 : 2^24*x.n^5 ≤ polyBound 24 5 pars := by
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hsp : fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8+
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1) ≤ lim.space := by omega
  have hrfr' : r+5 ≤ fr := by simpa using hrfr
  have hrc9 : rc+9 ≤ frc := by simpa using hfC2
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = qw := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = rc := by simpa using hSeg 3 (by simp)
  have m4 : mem (r+4) = wid := by simpa using hSeg 4 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have g2 : mem (rc+2) = pl := by simpa using hSegC 2 (by simp)
  have g3 : mem (rc+3) = pr := by simpa using hSegC 3 (by simp)
  have lrr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have lg : ∀ i < 9, ((rc+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpanC i (by positivity) (by simp; omega); push_cast; simpa using this
  have c0 : mem ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have s0 : mem (rc+4) = (pcB x hp : ℤ) := by
    have e : (nGood : ℤ) = (pcB x hp : ℤ) := by rw [hNG]
    rw [← e]; simpa using hSegC 4 (by simp)
  obtain ⟨hl1,hl2,hl3⟩ := hTl
  obtain ⟨hr1,hr2,hr3⟩ := hTr
  have hpl : ∀ q < x.len, mem (pl+q) = ((h2q3wPos x hp source hn q).1 : ℤ) ∧ ((pl+q : ℕ) : ℤ) ∈ live :=
    fun q hq => ⟨hl3 q hq, by
      have := hl2 q (by positivity) (by exact_mod_cast hq); push_cast; simpa using this⟩
  have hpr : ∀ q < x.len, mem (pr+q) = ((h2q3wPos x hp source hn q).2 : ℤ) ∧ ((pr+q : ℕ) : ℤ) ∈ live :=
    fun q hq => ⟨hr3 q hq, by
      have := hr2 q (by positivity) (by exact_mod_cast hq); push_cast; simpa using this⟩
  have hspd := hOk.space
  have h100 : (100 : ℤ) ≤ lim.word := by
    have : 2^132 ≤ (2*x.n)^132 := Nat.pow_le_pow_left (by omega) 132
    have h' : ((2^132 : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast this
    have : (100 : ℤ) ≤ ((2^132 : ℕ) : ℤ) := by norm_num
    omega
  have hfr4 : fr+4 ≤ lim.space := by omega
  have rd : ∀ z, z < fr → zHdrMem mem fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) z = mem z :=
    fun z hz => zhdr_low hz
  have hld : ∀ r' : Set ℤ, live ⊆ r' → (∀ i < 4, ((fr+i : ℕ) : ℤ) ∈ r') →
      ZLd (zHdrMem mem fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp)) r' lim.space r fr r₁ qw rc wid ctx pl
        pr x.n x.s x.p (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) := by
    intro r' hsub hf4
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [rd _ (by omega)]; exact m1
    · rw [rd _ (by omega)]; exact m2
    · rw [rd _ (by omega)]; exact m3
    · rw [rd _ (by omega)]; exact m4
    · rw [rd _ (by omega)]; exact f1
    · rw [rd _ (by omega)]; exact g2
    · rw [rd _ (by omega)]; exact g3
    · rw [rd _ (by omega)]; exact c0
    · rw [rd _ (by omega)]; exact c5
    · rw [rd _ (by omega)]; exact c6
    · simp [zHdrMem]
    · simp [zHdrMem]
    · simp [zHdrMem]
    · simp [zHdrMem]
    · intro a' ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by omega, hsub (lrr 1 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 2 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 3 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 4 (by omega))⟩
      · exact ⟨by omega, hsub lr₁⟩
      · exact ⟨by omega, hsub (lg 2 (by omega))⟩
      · exact ⟨by omega, hsub (lg 3 (by omega))⟩
      · exact ⟨by omega, by simpa using hsub (lc 0 (by omega))⟩
      · exact ⟨by omega, hsub (lc 5 (by omega))⟩
      · exact ⟨by omega, hsub (lc 6 (by omega))⟩
      · exact ⟨by omega, by simpa using hf4 0 (by omega)⟩
      · exact ⟨by omega, hf4 1 (by omega)⟩
      · exact ⟨by omega, hf4 2 (by omega)⟩
      · exact ⟨by omega, hf4 3 (by omega)⟩
  have hpre := fun (r' : Set ℤ) (hsub : live ⊆ r') =>
    zx_mkpre (hp := hp) (hn := hn) (source := source) (fr := fr) a b hz hpl hpr (by omega) (by omega) r' hsub
  have hbv : ∀ q < x.len, ∀ v, (v = (h2q3wPos x hp source hn q).1 ∨ v = (h2q3wPos x hp source hn q).2) →
      4*v+4*h2q3wWidth x hp ≤ B ∧ v/h2q3wWidth x hp*zBands x.n x.p (h2q3wWidth x hp) ≤ B := by
    intro q hq v hv
    have hlt : v < x.n*2^Nat.clog 4 x.p := by
      rcases hv with rfl | rfl
      · exact (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).1
      · exact (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).2
    exact zsz_val hz hX hlt (zx_div_lt v hlt)
  obtain ⟨y1,y2,y3,y4⟩ := zsz_Y hz
  have hbig := zsz_big (fr := fr) hz hX (by omega)
  set W := h2q3wWidth x hp with hWdef
  set NN := zNN x.len (pcW x hp) with hNN
  have hNr : NN = x.len*runs x hp := by rw [hNN, zx_runs]; rfl
  have hW1 : 1 ≤ W := hz.W1
  have hTle : pcW x hp ≤ 11*mid x hp := by
    obtain ⟨-,hWM,-⟩ := pcLayout_size x hp hn hs hFit
    omega
  have hdv1 : zDivOk lim P (d+1) base := zDivOk_of hInst (by omega) h100
  have hdv2 : zDivOk lim P (d+2) base := zDivOk_of hInst (by omega) h100
  have hkb : 1 ≤ b := hb
  have hIE := h2q3wz_main_iends (lim := lim) (P := P) (d := d) (base := base) a b hSet hClog hCeil hPow hZero hMark
    hScan hFin hdv1 hdv2 hn hs hFit hWord (by omega) hsw (b := bb) (r := r) (fr := fr) (r₁ := r₁) (qw := qw)
    (rc := rc) (wid := wid) (ctx := ctx) (pl := pl) (pr := pr) (mem0 := mem) (live := live)
    m1 f1 m3 c0 c5 c6 s0 (lrr 1 (by omega)) (lrr 3 (by omega)) lr₁ (by simpa using lc 0 (by omega))
    (lc 5 (by omega)) (lc 6 (by omega)) (lg 4 (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) hB hsB hkb hbig hsp hW1 _ y1 y2 y3 y4 hld hpre
    (fun q hq => by
      rw [rd _ (by omega), (hpl q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inl rfl)).1)
    (fun q hq => by
      rw [rd _ (by omega), (hpr q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inr rfl)).1)
    (fun q hq => by
      rw [rd _ (by omega), (hpl q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inl rfl)).2)
  obtain ⟨σ',t,live',hExec,ht,o0,omem,osub,orec,oreq,ojob⟩ := hIE
  have hxin : ZXIn x hp source hn (zHdrMem mem fr W x.len (pcW x hp) (mid x hp))
      (live ∪ m3cells (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)) pl pr fr a b :=
    ⟨zmain_zero (hpre live subset_rfl),
      fun q hq => by rw [rd _ (by omega), (hpl q hq).1],
      fun q hq => by rw [rd _ (by omega), (hpr q hq).1]⟩
  have hreqv : ∀ i < NN, σ'.mem (fr+4+i) = ((h2q3wReqF a b x hp source hn i : ℕ) : ℤ) := fun i hi => by
    rw [omem]; exact zx_req a b hxin i hi
  have hjobv : ∀ i < NN, σ'.mem (fr+4+NN+i) = ((h2q3wJobF a b x hp i : ℕ) : ℤ) := fun i hi => by
    rw [omem]; exact (zx_job a b i).resolve_right (by omega)
  have hlowv : ∀ z < fr, σ'.mem z = mem z := fun z hz => by
    rw [omem, zfinal_low z (by omega), zhdr_low hz]
  have hrecv := fun i (hi : i < 8) => zfinal_rec (μ0 := zHdrMem mem fr W x.len (pcW x hp) (mid x hp)) (pl := pl) (pr := pr) (fr := fr)
      (r₁ := r₁) (qw := qw) (wid := wid) (n := x.n) (sv := x.s) (p := x.p) (W := W) (len := x.len)
      (T := pcW x hp) (mid := mid x hp) (ka := a) (kb := b) i hi
  have htg := zx_tags a b hxin
  have hcols : zCols (mid x hp) a b = h2q3wCols a b x hp := rfl
  have hcl2 : fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W+1) ≤ fr+polyBound 24 5 pars := by omega
  have hdense : ∀ (A L : ℕ), m3cells A L ⊆ live' → oracleLightDenseSpan live' A L := fun A L h i h0 h1 => by
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    apply h; simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega
  refine ⟨_,hE,σ',t,live',fr+4+NN+NN,fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W+1),?_,hExec,by simpa using o0,
    by omega,by omega,hcl2,?_,?_,hlowv,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) := rfl
    have hmain : t ≤ (2300000+2500*(a+b))*l2LayEnv 2 pars := by
      have := zsz_clock hz hg4 hlen hTle (lowChannelCount (mid x hp)) hc
      rw [hEq]; exact le_trans ht this
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : (2300000+2500*(a+b))*l2LayEnv 2 pars ≤ ((2300000+2500*(a+b))*Cenv+1)*(h2Env pars+1) :=
        calc _ ≤ (2300000+2500*(a+b))*(Cenv*(h2Env pars+1)) := Nat.mul_le_mul_left _ hb
          _ = ((2300000+2500*(a+b))*Cenv)*(h2Env pars+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · rw [omem]
    have := hrecv 0 (by norm_num); simpa using this
  · simpa using orec 0 (by norm_num)
  · refine h2q3wz_post a b hHead hQw hWid hlowv osub (reqT := fr+4) (jobT := fr+4+NN)
      (tags := (zScanMem (zMarkMem (m3zeroMem (zHdrMem mem fr W x.len (pcW x hp) (mid x hp))
        (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)) pl pr W (zBands x.n x.p W)
        (fr+4+NN+NN+8) x.len) (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)
        (fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W))).toNat*zChunks x.n x.s (pcW x hp) (mid x hp) a b)
      (cols := zCols (mid x hp) a b) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ htg hcols
    · intro i hi
      have hi8 : i < 8 := by simpa using hi
      rw [omem]; refine (hrecv i hi8).trans ?_
      exact List.getD_eq_getElem _ _ hi
    · intro i h0 h1
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have := orec j (by exact_mod_cast h1); push_cast at this ⊢; exact this
    · intro i hi; exact hreqv i (by omega)
    · intro i hi; exact hjobv i (by omega)
    · have e : (x.len:ℤ)*(runs x hp:ℤ) = (NN:ℤ) := by rw [hNr]; push_cast; ring
      rw [e]; exact hdense _ _ oreq
    · have e : (x.len:ℤ)*(runs x hp:ℤ) = (NN:ℤ) := by rw [hNr]; push_cast; ring
      rw [e]; exact hdense _ _ ojob

/-- `frontierH2Q3WT_tags`, proved. -/
theorem frontierH2Q3WT_tags_done : stub_pi% @frontierH2Q3WT_tags.stmt := h2q3wz_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: `frontierH2Q3W_tags_done`

The composition of `frontierH2Q3W_tags_of_parts` with the proved stages and math parts.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem frontierH2Q3W_tags_done : stub_pi% @frontierH2Q3W_tags.stmt := fun ps => by
  obtain ⟨Cp,hCp,hF⟩ := h2q3w_tags_facts_done
  refine ⟨Cp,hCp,fun Q hQp hU0 hU1 ⟨q,hq⟩ => ?_⟩
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hq ▸ hU0 : (0 : ℝ) ≤ (q : ℝ))
  have hU : Q.U = ((q.num.toNat : ℕ) : ℝ)/(q.den : ℕ) := by
    rw [hq]
    have hn : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    have : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast hn
    rw [this]
    exact_mod_cast (Rat.num_div_den q).symm
  obtain ⟨N₀,hN⟩ := hF q.num.toNat q.den q.den_pos (hU ▸ hU1)
  refine ⟨N₀,fun N hN₀ => ?_⟩
  obtain ⟨S₁⟩ := frontierH2Q3WT_ids_done ps
  obtain ⟨S₂⟩ := frontierH2Q3WT_tags_done q.num.toNat q.den q.den_pos ps
  refine ⟨S₁.seq (S₂.postMono fun lim x _ hp hn source plan b hb mem live r fr h => ?_)⟩
  obtain ⟨r₁,qw,wid,reqT,jobT,hH,hQw,⟨w1,w2,w3⟩,⟨q1,q2,q3⟩,⟨j1,j2,j3⟩⟩ := h
  have hgd : x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
    obtain ⟨-,-,-,-,-,ctx,-,-,-,-,-,⟨fr0,stop,hF,-⟩,-⟩ := hH
    have hg := hF.1.guard
    exact ⟨hg.1.1.1, hg.2.2⟩
  refine ⟨r₁,qw,wid,reqT,jobT,_,_,hH,hQw,w1,w2,w3,q2,q1,j2,j1,fun z => ?_,fun z z' h1 h2 => ?_,
    h2q3wt_volume_done q.num.toNat q.den q.den_pos (hU ▸ hU1) x hp source hn hgd.1 hgd.2,fun hR => ?_⟩
  · have hz := h2q3wt_req_lt_done q.num.toNat q.den x hp source hn z.val z.isLt
    rw [q3 z.val z.isLt,j3 z.val z.isLt]
    refine ⟨by positivity,by simp only []; exact_mod_cast hz.1,by positivity,by simp only []; exact_mod_cast hz.2⟩
  · rw [q3 z.val z.isLt,q3 z'.val z'.isLt] at h1
    rw [j3 z.val z.isLt,j3 z'.val z'.isLt] at h2
    simp only [] at h1 h2
    exact h2q3wt_obs_col_done q.num.toNat q.den x hp source hn plan b hb z z' (by exact_mod_cast h1)
      (by exact_mod_cast h2)
  · have hF' := hN x hp hn source (h2Regular_mono hN₀ hR)
    have e1 : (fun z : Fin (x.len*runs x hp) => (mem (reqT+z.val)).toNat) =
        fun z => h2q3wReqF q.num.toNat q.den x hp source hn z.val := by
      funext z; rw [q3 z.val z.isLt]; simp
    have e2 : (fun z : Fin (x.len*runs x hp) => (mem (jobT+z.val)).toNat) =
        fun z => h2q3wJobF q.num.toNat q.den x hp z.val := by
      funext z; rw [j3 z.val z.isLt]; simp
    rw [e1,e2,hU,hQp]
    exact hF'

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the site-table loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Sites

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop invariant after `j` stores. -/
def H2Q3WVInv (σ0 : State) (r0 : Set ℤ) (fr S j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 12 → σ.loc y = σ0.loc y) ∧ r0 ⊆ r ∧
  (∀ y, (y < fr+10 ∨ fr+10+j ≤ y) → σ.mem y = σ0.mem y) ∧
  ∀ i < j, σ.mem (fr+10+i) = 1 ∧ ((fr+10+i : ℕ) : ℤ) ∈ r

theorem h2q3wv_sites_iends {σ : State} {r : Set ℤ} {fr S : ℕ} (hS : Std lim)
    (h8 : σ.loc 8 = S) (h21 : σ.loc 21 = ((fr+10 : ℕ) : ℤ)) (hsp : fr+10+S ≤ lim.space) :
    IEnds lim P d h2q3wvSites σ r (S*20+10) fun σ' r' =>
      (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ y, (y < fr+10 ∨ fr+10+S ≤ y) → σ'.mem y = σ.mem y) ∧
      ∀ i < S, σ'.mem (fr+10+i) = 1 ∧ ((fr+10+i : ℕ) : ℤ) ∈ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wvSites
  refine IEnds.for (H2Q3WVInv σ r fr S) S 8 ?_ ?_ ?_ ?_ (hw _ (by omega)) (by simp [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply,hy],fun _ h => h,fun y _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro j σ' r' hj h12 hI
    obtain ⟨i1,i2,i3,i4⟩ := hI
    have a8 : σ'.loc 8 = S := by rw [i1 8 (by norm_num),h8]
    have a21 : σ'.loc 21 = ((fr+10 : ℕ) : ℤ) := by rw [i1 21 (by norm_num),h21]
    refine IEnds.storeLP (b := fr+10+j) (z := 1) (IPR.addN (IPR.var a21) (IPR.var h12)
      (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.const (hw 1 (by omega))) (by omega)
      (by simp [Expr.cost]) ?_
    intro σ'' hl hm hk
    refine ⟨by rw [hl]; exact h12,fun y hy => ?_,i2.trans (Set.subset_insert _ _),
      fun y hy => ?_,fun i hi => ?_⟩
    · simp only [Function.update_apply,hy,ite_false]; rw [hl]; exact i1 y hy
    · have hne : y ≠ fr+10+j := by omega
      rw [hk y hne]; exact i3 y (by omega)
    · by_cases hij : i = j
      · subst hij; exact ⟨by rw [hm],by simp⟩
      · have hne : fr+10+i ≠ fr+10+j := by omega
        refine ⟨by rw [hk _ hne]; exact (i4 i (by omega)).1,Set.mem_insert_of_mem _ (i4 i (by omega)).2⟩
  · intro σ' r' h12 hI
    exact ⟨hI.1,hI.2.1,hI.2.2.1,hI.2.2.2⟩
  · intro j σ' r' hj h12 hI
    have a8 : σ'.loc 8 = S := by rw [hI.1 8 (by norm_num),h8]
    exact ⟨trivial,by simp [Expr.val,a8],trivial⟩

end Sites

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the loads and the calls (`M`, `T`, anchor, cap)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Pre

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The loads and the calls of `clog₄` and `ceil`. -/
theorem h2q3wv_ab_iends {pClog pCeil : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) (hd : d < lim.depth) (hS : Std lim)
    {s p Mi Tw Bb : ℕ} (hMi : Nat.clog 4 (s*p) = Mi) (hT : ∀ j, j < Tw ↔ 1000*j < 10107*Mi)
    (hMT : Mi ≤ Tw) (hB : (Bb : ℤ) ≤ lim.word) (hB1 : 4^Mi ≤ Bb) (hB2 : 10107 ≤ Bb)
    (hBT : 1000*Tw+1000 ≤ Bb) (hBN : 10107*Mi ≤ Bb)
    {σ : State} {r : Set ℤ} {R fr r₁ ctx : ℕ} (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (R+1) = r₁) (f1 : σ.mem (r₁+1) = ctx) (c5 : σ.mem (ctx+5) = s)
    (c6 : σ.mem (ctx+6) = p) (l1 : ((R+1 : ℕ) : ℤ) ∈ r) (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ r)
    (k5 : ((ctx+5 : ℕ) : ℤ) ∈ r) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ r)
    (hR : R+1 < lim.space) (hr₁ : r₁+1 < lim.space) (hctx : ctx+6 < lim.space)
    {cont : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop} (hT0 : 22*Tw+200 ≤ T)
    (hk : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = R → σ'.loc 2 = fr → σ'.loc 3 = r₁ → σ'.loc 6 = Mi →
      σ'.loc 7 = Tw → σ'.mem = σ.mem → r ⊆ r' → IEnds lim P d cont σ' r' (T-(22*Tw+200)) Q) :
    IEnds lim P d (h2q3wvAB pClog pCeil cont) σ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hBw : ∀ y : ℕ, y ≤ Bb → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hB
  unfold h2q3wvAB
  refine IEnds.setI (z := (r₁ : ℤ)) (IPR.load (IPR.addN (IPR.var h1) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega))) (by omega) m1 l1) (by dcost) fun σ1 a3 g1 e1 => ?_
  refine IEnds.setI (z := (ctx : ℤ)) (IPR.load (IPR.addN (IPR.var a3)
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (by omega) (by rw [e1,f1]) lr₁) (by dcost)
    fun σ2 a4 g2 e2 => ?_
  have q4 : σ2.loc 4 = ctx := a4
  refine IEnds.setI (z := (s : ℤ)) (IPR.load (IPR.addN (IPR.var a4) (IPR.const (hw 5 (by omega)))
    (hw _ (by omega))) (by omega) (by rw [e2,e1,c5]) k5) (by dcost) fun σ3 a13 g3 e3 => ?_
  refine IEnds.setI (z := (p : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [g3 4 (by omega),a4]))
    (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega) (by rw [e3,e2,e1,c6]) k6) (by dcost)
    fun σ4 a14 g4 e4 => ?_
  have o13 : σ4.loc 13 = s := by rw [g4 13 (by omega),a13]
  have o3 : σ4.loc 3 = r₁ := by rw [g4 3 (by omega),g3 3 (by omega),g2 3 (by omega),a3]
  have o1 : σ4.loc 1 = R := by rw [g4 1 (by omega),g3 1 (by omega),g2 1 (by omega),g1 1 (by omega),h1]
  have o2 : σ4.loc 2 = fr := by rw [g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2]
  have em : σ4.mem = σ.mem := by rw [e4,e3,e2,e1]
  refine IEnds.callI (vals := [(s : ℤ),(p : ℤ)])
    (l2wp_clog_imeets (d := d+1) (s := s) (q := p) (B := Bb) (μ := σ4.mem) (r := r) hClog hB
      (by rw [hMi]; exact hB1) (by omega)) (List.Forall₂.cons (IPR.var o13)
      (List.Forall₂.cons (IPR.var a14) List.Forall₂.nil)) hd (by dcost) ?_
  intro ret μ' r' ⟨hret,hμ,hr⟩ σ5 a6 g5 m5
  rw [hMi] at hret
  refine IEnds.callI (vals := [(Mi : ℤ)])
    (l2wp_ceil_imeets (d := d+1) (M := Mi) (T := Tw) (B := Bb) (μ := σ5.mem) (r := r') hCeil hB hT hBT
      hBN hB2) (List.Forall₂.cons (IPR.var (by rw [a6,hret])) List.Forall₂.nil) hd (by dcost) ?_
  intro ret2 μ2 r2 ⟨hret2,hμ2,hr2⟩ σ6 a7 g6 m6
  refine (hk σ6 r2 ?_ ?_ ?_ ?_ (a7.trans hret2) ?_ (hr.trans hr2)).mono (by dcost) (fun _ _ h => h)
  · rw [g6 1 (by omega),g5 1 (by omega),o1]
  · rw [g6 2 (by omega),g5 2 (by omega),o2]
  · rw [g6 3 (by omega),g5 3 (by omega),o3]
  · rw [g6 6 (by omega),a6,hret]
  · rw [m6,hμ2,m5,hμ,em]

/-- The anchor `⌈C·2M/D⌉`. -/
def h2q3wvAnch (Mi : ℕ) : ℕ := (8024864471460624*(Mi+Mi)+99999999999999999)/100000000000000000

set_option maxHeartbeats 8000000 in
/-- The anchor (one call of `div`), the cap, and the table addresses. -/
theorem h2q3wv_cc_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {Mi Tw R fr r₁ : ℕ} (hMT : Mi ≤ Tw)
    (hW : ((4*(100000000000000000*2^Tw) : ℕ) : ℤ) ≤ lim.word)
    (hsp : fr+10+(Tw+Tw)+5 ≤ lim.space) {σ : State} {r : Set ℤ} (h1 : σ.loc 1 = R)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁) (h6 : σ.loc 6 = Mi) (h7 : σ.loc 7 = Tw)
    {cont : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop} (hT0 : 40*Tw+200 ≤ T)
    (hk : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = R → σ'.loc 2 = fr → σ'.loc 3 = r₁ → σ'.loc 8 = ((Tw+Tw : ℕ) : ℤ) →
      σ'.loc 18 = ((h2q3wvAnch Mi : ℕ) : ℤ) → σ'.loc 19 = ((Mi+Mi-h2q3wvAnch Mi : ℕ) : ℤ) →
      σ'.loc 20 = ((fr+9 : ℕ) : ℤ) → σ'.loc 21 = ((fr+10 : ℕ) : ℤ) →
      σ'.loc 22 = ((fr+10+(Tw+Tw) : ℕ) : ℤ) → σ'.mem = σ.mem → r ⊆ r' →
      IEnds lim P d cont σ' r' (T-(40*Tw+200)) Q) :
    IEnds lim P d (h2q3wvCC pDiv cont) σ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hP : Tw < 2^Tw := Nat.lt_two_pow_self
  have hP2 : 2^(Tw+1) = 2*2^Tw := by rw [pow_succ]; ring
  set P2 := 2^Tw with hP2d
  have hWd : ∀ y : ℕ, y ≤ 4*(100000000000000000*P2) → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hNlt : 8024864471460624*(Mi+Mi)+99999999999999999 < 100000000000000000*2^(Tw+1) := by
    rw [hP2]; omega
  unfold h2q3wvCC
  refine IEnds.setI (z := ((Tw+Tw : ℕ) : ℤ)) (IPR.addN (IPR.var h7) (IPR.var h7)
    (hw _ (by omega))) (by dcost) fun σ1 a8 g1 e1 => ?_
  refine IEnds.setI (z := ((Mi+Mi : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g1 6 (by omega),h6]))
    (IPR.var (by rw [g1 6 (by omega),h6])) (hw _ (by omega))) (by dcost) fun σ2 a15 g2 e2 => ?_
  refine IEnds.setI (z := ((8024864471460624*(Mi+Mi)+99999999999999999 : ℕ) : ℤ))
    (IPR.addN (IPR.mulN (IPR.const (hWd _ (by omega))) (IPR.var a15) (hWd _ (by omega)))
      (IPR.const (hWd _ (by omega))) (hWd _ (by omega))) (by dcost) fun σ3 a16 g3 e3 => ?_
  refine IEnds.setI (z := ((Tw+1 : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g3 7 (by omega),g2 7 (by omega),
    g1 7 (by omega),h7])) (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (by dcost)
    fun σ4 a17 g4 e4 => ?_
  have hm4 : σ4.mem = σ.mem := by rw [e4,e3,e2,e1]
  refine IEnds.callI (vals := [((8024864471460624*(Mi+Mi)+99999999999999999 : ℕ) : ℤ),
    ((100000000000000000 : ℕ) : ℤ),((Tw+1 : ℕ) : ℤ)])
    (h2q3bDiv_imeets (d := d) (μ := σ4.mem) (r := r) hS (by norm_num) hPd (by exact hNlt)
      (by rw [hP2]; exact hWd _ (by omega)) (hWd _ (by have := hP; omega)))
    (List.Forall₂.cons (IPR.var (by rw [g4 16 (by omega),a16])) (List.Forall₂.cons
      (IPR.const (hWd _ (by omega))) (List.Forall₂.cons (IPR.var a17) List.Forall₂.nil))) hd
    (by dcost) ?_
  intro ret μ' r' ⟨hret,hμ,hr⟩ σ5 a18 g5 m5
  have hA : ret = ((h2q3wvAnch Mi : ℕ) : ℤ) := by rw [hret]; rfl
  have b15 : σ5.loc 15 = ((Mi+Mi : ℕ) : ℤ) := by rw [g5 15 (by omega),g4 15 (by omega),g3 15 (by omega),a15]
  have hAle : h2q3wvAnch Mi ≤ Mi+Mi := by unfold h2q3wvAnch; omega
  refine IEnds.setI (z := ((Mi+Mi-h2q3wvAnch Mi : ℕ) : ℤ)) (IPR.subN (IPR.var b15)
    (IPR.var (by rw [a18,hA])) hAle (hw _ (by omega))) (by dcost) fun σ6 a19 g6 e6 => ?_
  refine IEnds.setI (z := ((fr+9 : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g6 2 (by omega),g5 2 (by omega),
    g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2])) (IPR.const (hw 9 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ7 a20 g7 e7 => ?_
  have b2 : σ7.loc 2 = fr := by rw [g7 2 (by omega),g6 2 (by omega),g5 2 (by omega),
    g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2]
  refine IEnds.setI (z := ((fr+10 : ℕ) : ℤ)) (IPR.addN (IPR.var b2) (IPR.const (hw 10 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ8 a21 g8 e8 => ?_
  have b8 : σ8.loc 8 = ((Tw+Tw : ℕ) : ℤ) := by rw [g8 8 (by omega),g7 8 (by omega),g6 8 (by omega),
    g5 8 (by omega),g4 8 (by omega),g3 8 (by omega),g2 8 (by omega),a8]
  refine IEnds.setI (z := ((fr+10+(Tw+Tw) : ℕ) : ℤ)) (IPR.addN (IPR.var a21) (IPR.var b8)
    (hw _ (by omega))) (by dcost) fun σ9 a22 g9 e9 => ?_
  have hall := (hk σ9 r' (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h1])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h2])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h3])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,a8])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,a18,hA])
    (by simp (disch := omega) only [g9,g8,g7,a19])
    (by simp (disch := omega) only [g9,g8,a20])
    (by simp (disch := omega) only [g9,a21]) a22
    (by simp only [e9,e8,e7,e6,m5,hμ,e4,e3,e2,e1]) (by rw [hr]))
  exact hall.mono (by dcost) (fun _ _ h => h)

end Pre

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the final record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Rec

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- The record `[fr+S+15, r₁, fr, tags, cols]` at `fr+10+S`. -/
theorem h2q3wv_rec_iends (hS : Std lim) {σ : State} {r live : Set ℤ}
    {R fr r₁ qw wid reqT jobT tags cols S A cap : ℕ} {mem0 : ℕ → ℤ}
    (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁)
    (h22 : σ.loc 22 = ((fr+10+S : ℕ) : ℤ)) (m6 : mem0 (R+6) = tags) (m7 : mem0 (R+7) = cols)
    (l6 : ((R+6 : ℕ) : ℤ) ∈ live) (l7 : ((R+7 : ℕ) : ℤ) ∈ live) (hsub : live ⊆ r)
    (hkeep : ∀ z < fr, σ.mem z = mem0 z) (hR8 : R+8 ≤ fr)
    (hHdr : H2Q3WVHdr σ.mem r fr S A cap qw wid reqT jobT) (hsp : fr+10+S+5 ≤ lim.space)
    {T : ℕ} (hT : 100 ≤ T) :
    IEnds lim P d h2q3wvRec σ r T fun σ' r' =>
      σ'.loc 0 = ((fr+10+S : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr S A cap r₁ qw wid reqT jobT tags cols := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hd1,hd2,hd3,hd4⟩ := hHdr
  unfold h2q3wvRec
  refine IEnds.setI (z := ((fr+10+S+5 : ℕ) : ℤ)) (IPR.addN (IPR.var h22) (IPR.const (hw 5 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ1 a24 g1 e1 => ?_
  have b22 : σ1.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [g1 22 (by omega),h22]
  refine IEnds.storeI (b := fr+10+S) (z := ((fr+10+S+5 : ℕ) : ℤ)) (IPR.var b22) (IPR.var a24)
    (by omega) (by dcost) fun σ2 l2 m2' k2 => ?_
  have c22 : σ2.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l2,b22]
  have c3 : σ2.loc 3 = r₁ := by rw [l2,g1 3 (by omega),h3]
  have c2 : σ2.loc 2 = fr := by rw [l2,g1 2 (by omega),h2]
  have c1 : σ2.loc 1 = R := by rw [l2,g1 1 (by omega),h1]
  refine IEnds.storeI (b := fr+10+S+1) (z := (r₁ : ℤ)) (IPR.addN (IPR.var c22) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.var c3) (by omega) (by dcost)
    fun σ3 l3 m3' k3 => ?_
  have d22 : σ3.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l3,c22]
  have d2 : σ3.loc 2 = fr := by rw [l3,c2]
  have d1 : σ3.loc 1 = R := by rw [l3,c1]
  refine IEnds.storeI (b := fr+10+S+2) (z := (fr : ℤ)) (IPR.addN (IPR.var d22) (IPR.const (hw 2 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.var d2) (by omega) (by dcost)
    fun σ4 l4 m4' k4 => ?_
  have e22 : σ4.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l4,d22]
  have e1' : σ4.loc 1 = R := by rw [l4,d1]
  have mm4 : ∀ y < fr+10+S, σ4.mem y = σ.mem y := fun y hy => by
    rw [k4 y (by omega),k3 y (by omega),k2 y (by omega)]
    have : σ1.mem = σ.mem := e1
    rw [this]
  refine IEnds.storeI (b := fr+10+S+3) (z := (tags : ℤ)) (IPR.addN (IPR.var e22) (IPR.const (hw 3 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.load (IPR.addN (IPR.var e1')
      (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega)
      (by rw [mm4 _ (by omega),hkeep _ (by omega),m6]) (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (hsub l6))))) (by omega) (by dcost)
    fun σ5 l5 m5' k5 => ?_
  have f22 : σ5.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l5,e22]
  have f1' : σ5.loc 1 = R := by rw [l5,e1']
  have mm5 : ∀ y < fr+10+S, σ5.mem y = σ.mem y := fun y hy => by
    rw [k5 y (by omega),mm4 y hy]
  refine IEnds.storeI (b := fr+10+S+4) (z := (cols : ℤ)) (IPR.addN (IPR.var f22) (IPR.const (hw 4 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.load (IPR.addN (IPR.var f1')
      (IPR.const (hw 7 (by omega))) (hw _ (by omega))) (by omega)
      (by rw [mm5 _ (by omega),hkeep _ (by omega),m7]) (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (hsub l7)))))) (by omega) (by dcost)
    fun σ6 l6' m6' k6 => ?_
  have g22 : σ6.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l6',f22]
  refine IEnds.setLP (z := ((fr+10+S : ℕ) : ℤ)) (IPR.var g22) (by dcost) fun σ7 a0 g7 e7 => ?_
  have mm6 : ∀ y < fr+10+S, σ6.mem y = σ.mem y := fun y hy => by
    rw [k6 y (by omega),mm5 y hy]
  have mm7 : ∀ y < fr+10+S, σ7.mem y = σ.mem y := fun y hy => by rw [e7,mm6 y hy]
  refine ⟨a0,fun z hz => ?_,?_,?_⟩
  · rw [mm7 z (by omega),hkeep z hz]
  · exact hsub.trans (by
      intro z hz; simp only [Set.mem_insert_iff]; right; right; right; right; right; exact hz)
  · refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro i hi; have : i < 9 := by simpa using hi
      rw [mm7 _ (by omega)]; exact hd1 i hi
    · rw [mm7 _ (by omega)]; exact hd2
    · intro i hi; rw [mm7 _ (by omega)]; exact hd3 i hi
    · intro i h0 h1
      have := hd4 i h0 h1
      simp only [Set.mem_insert_iff]; right; right; right; right; right; exact this
    · intro i hi
      have : i < 5 := by simpa using hi
      rw [e7]
      interval_cases i
      · simp (disch := omega) [k6,k5,k4,k3,m2']
      · simp (disch := omega) [k6,k5,k4,m3']
      · simp (disch := omega) [k6,k5,m4']
      · simp (disch := omega) [k6,m5']
      · simp [m6']
    · apply h2q3wv_span_of; intro i hi
      by_cases h : i < S+10
      · have := h2q3wv_span hd4 h
        simp only [Set.mem_insert_iff]; right; right; right; right; right; exact this
      · simp only [Set.mem_insert_iff]; push_cast; omega
end Rec

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the cap, the site table and the header
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Hdr

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3wv_hdr_iends (hS : Std lim) {σ : State} {r live : Set ℤ}
    {R fr r₁ qw wid reqT jobT tags cols S A cap : ℕ} {mem0 : ℕ → ℤ}
    (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁) (h8 : σ.loc 8 = S)
    (h18 : σ.loc 18 = A) (h19 : σ.loc 19 = cap) (h20 : σ.loc 20 = ((fr+9 : ℕ) : ℤ))
    (h21 : σ.loc 21 = ((fr+10 : ℕ) : ℤ)) (h22 : σ.loc 22 = ((fr+10+S : ℕ) : ℤ))
    (m2 : mem0 (R+2) = qw) (m3 : mem0 (R+3) = wid) (m4 : mem0 (R+4) = reqT)
    (m5 : mem0 (R+5) = jobT) (m6 : mem0 (R+6) = tags) (m7 : mem0 (R+7) = cols)
    (lv : ∀ i, 2 ≤ i → i ≤ 7 → ((R+i : ℕ) : ℤ) ∈ live) (hsub : live ⊆ r)
    (hkeep : ∀ z < fr, σ.mem z = mem0 z) (hR8 : R+8 ≤ fr) (hsp : fr+10+S+5 ≤ lim.space)
    {T : ℕ} (hT : S*20+500 ≤ T) :
    IEnds lim P d h2q3wvHdr σ r T fun σ' r' =>
      σ'.loc 0 = ((fr+10+S : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr S A cap r₁ qw wid reqT jobT tags cols := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wvHdr
  refine IEnds.storeI (b := fr+9) (z := (cap : ℤ)) (IPR.var h20) (IPR.var h19) (by omega) (by dcost)
    fun σ1 l1 m1' k1 => ?_
  refine IEnds.thenI (S*20+10) (h2q3wv_sites_iends (σ := σ1) (r := insert ((fr+9 : ℕ) : ℤ) r) (fr := fr)
    (S := S) hS (by rw [l1,h8]) (by rw [l1,h21]) (by omega)) (by dcost) ?_
  rintro σ2 r2 ⟨s1,s2,s3,s4⟩
  have n1 : σ2.loc 1 = R := by rw [s1 1 (by omega),l1,h1]
  have n2 : σ2.loc 2 = fr := by rw [s1 2 (by omega),l1,h2]
  have n3 : σ2.loc 3 = r₁ := by rw [s1 3 (by omega),l1,h3]
  have n8 : σ2.loc 8 = S := by rw [s1 8 (by omega),l1,h8]
  have n18 : σ2.loc 18 = A := by rw [s1 18 (by omega),l1,h18]
  have n20 : σ2.loc 20 = ((fr+9 : ℕ) : ℤ) := by rw [s1 20 (by omega),l1,h20]
  have n21 : σ2.loc 21 = ((fr+10 : ℕ) : ℤ) := by rw [s1 21 (by omega),l1,h21]
  have n22 : σ2.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [s1 22 (by omega),l1,h22]
  have hr2 : ∀ z, z ∈ r → z ∈ r2 := fun z hz => s2 (Set.mem_insert_of_mem _ hz)
  have n9 : ((fr+9 : ℕ) : ℤ) ∈ r2 := s2 (Set.mem_insert _ _)
  have mk2 : ∀ y, y < fr+9 → σ2.mem y = σ.mem y := fun y hy => by
    rw [s3 y (Or.inl (by omega)),k1 y (by omega)]
  have mk2' : σ2.mem (fr+9) = cap := by rw [s3 (fr+9) (Or.inl (by omega)),m1']
  have b2 : ∀ y < fr, σ2.mem y = mem0 y := fun y hy => by
    rw [s3 y (Or.inl (by omega)),k1 y (by omega),hkeep y hy]
  have hL2 : σ2.loc = σ2.loc := rfl
  refine IEnds.storeI (b := fr) (z := (S : ℤ)) (IPR.var (by rw [hL2]; exact n2))
    (IPR.var (by rw [hL2]; exact n8)) (by omega) (by dcost)
    fun σ3 l3 w3 k3 => ?_
  have hL3 : σ3.loc = σ2.loc := by rw [l3,hL2]
  have b3 : ∀ y < fr, σ3.mem y = mem0 y := fun y hy => by rw [k3 y (by omega),b2 y hy]
  refine IEnds.storeI (b := fr+1) (z := 1) ((IPR.addN (IPR.var (by rw [hL3]; exact n2)) (IPR.const (hw 1 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    ((IPR.const (n := 1) (hw 1 (by omega))).eq (by norm_num)) (by omega) (by dcost)
    fun σ4 l4 w4 k4 => ?_
  have hL4 : σ4.loc = σ2.loc := by rw [l4,hL3]
  have b4 : ∀ y < fr, σ4.mem y = mem0 y := fun y hy => by rw [k4 y (by omega),b3 y hy]
  refine IEnds.storeI (b := fr+2) (z := ((fr+10 : ℕ) : ℤ)) ((IPR.addN (IPR.var (by rw [hL4]; exact n2)) (IPR.const (hw 2 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL4]; exact n21)) (by omega) (by dcost)
    fun σ5 l5 w5 k5 => ?_
  have hL5 : σ5.loc = σ2.loc := by rw [l5,hL4]
  have b5 : ∀ y < fr, σ5.mem y = mem0 y := fun y hy => by rw [k5 y (by omega),b4 y hy]
  refine IEnds.storeI (b := fr+3) (z := ((fr+9 : ℕ) : ℤ)) ((IPR.addN (IPR.var (by rw [hL5]; exact n2)) (IPR.const (hw 3 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL5]; exact n20)) (by omega) (by dcost)
    fun σ6 l6 w6 k6 => ?_
  have hL6 : σ6.loc = σ2.loc := by rw [l6,hL5]
  have b6 : ∀ y < fr, σ6.mem y = mem0 y := fun y hy => by rw [k6 y (by omega),b5 y hy]
  refine IEnds.storeI (b := fr+4) (z := (A : ℤ)) ((IPR.addN (IPR.var (by rw [hL6]; exact n2)) (IPR.const (hw 4 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL6]; exact n18)) (by omega) (by dcost)
    fun σ7 l7 w7 k7 => ?_
  have hL7 : σ7.loc = σ2.loc := by rw [l7,hL6]
  have b7 : ∀ y < fr, σ7.mem y = mem0 y := fun y hy => by rw [k7 y (by omega),b6 y hy]
  refine IEnds.storeI (b := fr+5) (z := (reqT : ℤ)) ((IPR.addN (IPR.var (by rw [hL7]; exact n2)) (IPR.const (hw 5 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL7]; exact n1)) (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (by omega) (by rw [b7 _ (by omega),m4]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 4 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ8 l8 w8 k8 => ?_
  have hL8 : σ8.loc = σ2.loc := by rw [l8,hL7]
  have b8 : ∀ y < fr, σ8.mem y = mem0 y := fun y hy => by rw [k8 y (by omega),b7 y hy]
  refine IEnds.storeI (b := fr+6) (z := (jobT : ℤ)) ((IPR.addN (IPR.var (by rw [hL8]; exact n2)) (IPR.const (hw 6 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL8]; exact n1)) (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (by omega) (by rw [b8 _ (by omega),m5]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 5 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ9 l9 w9 k9 => ?_
  have hL9 : σ9.loc = σ2.loc := by rw [l9,hL8]
  have b9 : ∀ y < fr, σ9.mem y = mem0 y := fun y hy => by rw [k9 y (by omega),b8 y hy]
  refine IEnds.storeI (b := fr+7) (z := (qw : ℤ)) ((IPR.addN (IPR.var (by rw [hL9]; exact n2)) (IPR.const (hw 7 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL9]; exact n1)) (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (by omega) (by rw [b9 _ (by omega),m2]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 2 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ10 l10 w10 k10 => ?_
  have hL10 : σ10.loc = σ2.loc := by rw [l10,hL9]
  have b10 : ∀ y < fr, σ10.mem y = mem0 y := fun y hy => by rw [k10 y (by omega),b9 y hy]
  refine IEnds.storeI (b := fr+8) (z := (wid : ℤ)) ((IPR.addN (IPR.var (by rw [hL10]; exact n2)) (IPR.const (hw 8 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL10]; exact n1)) (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (by omega) (by rw [b10 _ (by omega),m3]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 3 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ11 l11 w11 k11 => ?_
  have hL11 : σ11.loc = σ2.loc := by rw [l11,hL10]
  have b11 : ∀ y < fr, σ11.mem y = mem0 y := fun y hy => by rw [k11 y (by omega),b10 y hy]
  have hhi : ∀ y, fr+9 ≤ y → σ11.mem y = σ2.mem y := fun y hy => by
    rw [k11 y (by omega),k10 y (by omega),k9 y (by omega),k8 y (by omega),k7 y (by omega),k6 y (by omega),k5 y (by omega),k4 y (by omega),k3 y (by omega)]
  refine IEnds.mono (h2q3wv_rec_iends hS (σ := σ11) (r := _) (live := live) (R := R) (fr := fr) (r₁ := r₁)
    (qw := qw) (wid := wid) (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols) (S := S) (A := A)
    (cap := cap) (mem0 := mem0) (by rw [hL11]; exact n1) (by rw [hL11]; exact n2)
    (by rw [hL11]; exact n3) (by rw [hL11]; exact n22) m6 m7 (lv 6 (by omega) (by omega))
    (lv 7 (by omega) (by omega)) ?_ b11 hR8 ?_ hsp (T := 100) le_rfl) (by dcost) (fun _ _ h => h)
  · intro z hz
    have := hr2 _ (hsub hz)
    simp only [Set.mem_insert_iff]; tauto
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have hi9 : i < 9 := by simpa using hi
      interval_cases i
      · show σ11.mem (fr+0) = (S : ℤ)
        rw [Nat.add_zero]; rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega),k5 _ (by omega),k4 _ (by omega)]; exact w3
      · show σ11.mem (fr+1) = 1
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega),k5 _ (by omega)]; exact w4
      · show σ11.mem (fr+2) = ((fr+10 : ℕ) : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega)]; exact w5
      · show σ11.mem (fr+3) = ((fr+9 : ℕ) : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega)]; exact w6
      · show σ11.mem (fr+4) = (A : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega)]; exact w7
      · show σ11.mem (fr+5) = (reqT : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega)]; exact w8
      · show σ11.mem (fr+6) = (jobT : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega)]; exact w9
      · show σ11.mem (fr+7) = (qw : ℤ)
        rw [k11 _ (by omega)]; exact w10
      · show σ11.mem (fr+8) = (wid : ℤ)
        exact w11

    · rw [hhi _ (by omega)]; exact mk2'
    · intro i hi; rw [hhi _ (by omega)]; exact (s4 i hi).1
    · intro i h0 h1
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have hj : j < S+10 := by exact_mod_cast h1
      by_cases h9 : j < 9
      · simp only [Set.mem_insert_iff]; push_cast; omega
      · by_cases h10 : j < 10
        · have := n9
          have e : j = 9 := by omega
          subst e
          simp only [Set.mem_insert_iff]; push_cast at this ⊢; tauto
        · have := (s4 (j-10) (by omega)).2
          rw [show fr+10+(j-10) = fr+j by omega] at this
          simp only [Set.mem_insert_iff]; right; right; right; right; right; right; right; right; right
          exact_mod_cast this

end Hdr

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the body. -/
def h2q3wvTime (Tw : ℕ) : ℕ := 120*Tw+1200

set_option maxHeartbeats 8000000 in
theorem h2q3wv_run {pClog pCeil pDiv : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hS : Std lim) {s p Mi Tw Bb : ℕ} (hMi : Nat.clog 4 (s*p) = Mi)
    (hT : ∀ j, j < Tw ↔ 1000*j < 10107*Mi) (hMT : Mi ≤ Tw) (hB : (Bb : ℤ) ≤ lim.word)
    (hB1 : 4^Mi ≤ Bb) (hB2 : 10107 ≤ Bb) (hBT : 1000*Tw+1000 ≤ Bb) (hBN : 10107*Mi ≤ Bb)
    (hW : ((4*(100000000000000000*2^Tw) : ℕ) : ℤ) ≤ lim.word)
    {b R fr r₁ ctx qw wid reqT jobT tags cols : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (m1 : mem0 (R+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (c5 : mem0 (ctx+5) = s)
    (c6 : mem0 (ctx+6) = p) (m2 : mem0 (R+2) = qw) (m3 : mem0 (R+3) = wid)
    (m4 : mem0 (R+4) = reqT) (m5 : mem0 (R+5) = jobT) (m6 : mem0 (R+6) = tags)
    (m7 : mem0 (R+7) = cols) (lv : ∀ i, 1 ≤ i → i ≤ 7 → ((R+i : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (hR8 : R+8 ≤ fr) (hr₁ : r₁+1 < lim.space)
    (hctx : ctx+6 < lim.space) (hsp : fr+10+(Tw+Tw)+5 ≤ lim.space) :
    IEnds lim P d (h2q3wvBody pClog pCeil pDiv) ⟨frame [(b : ℤ),(R : ℤ),(fr : ℤ)],mem0⟩ live
      (h2q3wvTime Tw) fun σ' r' =>
      σ'.loc 0 = ((fr+10+(Tw+Tw) : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr (Tw+Tw) (h2q3wvAnch Mi) (Mi+Mi-h2q3wvAnch Mi) r₁ qw wid reqT jobT
        tags cols := by
  unfold h2q3wvBody
  refine h2q3wv_ab_iends hClog hCeil hd hS hMi hT hMT hB hB1 hB2 hBT hBN
    (σ := ⟨frame [(b : ℤ),(R : ℤ),(fr : ℤ)],mem0⟩) (r := live) (R := R) (fr := fr) (r₁ := r₁) (ctx := ctx)
    (by simp [frame]) (by simp [frame]) m1 f1 c5 c6
    (by simpa using lv 1 le_rfl (by norm_num)) lr₁ k5 k6 (by omega) hr₁ hctx
    (by unfold h2q3wvTime; omega) ?_
  intro σ1 r1 a1 a2 a3 a6 a7 am hr1
  refine h2q3wv_cc_iends hPd hd hS hMT hW hsp a1 a2 a3 a6 a7 (by unfold h2q3wvTime; omega) ?_
  intro σ2 r2 b1 b2 b3 b8 b18 b19 b20 b21 b22 bm hr2
  have hmem : ∀ z, σ2.mem z = mem0 z := fun z => by rw [bm,am]
  refine (h2q3wv_hdr_iends hS (σ := σ2) (r := r2) (live := live) (fr := fr) (R := R) (r₁ := r₁)
    (qw := qw) (wid := wid) (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols)
    (S := Tw+Tw) (A := h2q3wvAnch Mi) (cap := Mi+Mi-h2q3wvAnch Mi) (mem0 := mem0)
    b1 b2 b3 b8 b18 b19 b20 b21 b22 m2 m3 m4 m5 m6 m7 (fun i h1 h2 => lv i (by omega) h2)
    (fun z hz => hr2 (hr1 hz)) (fun z _ => hmem z) hR8 hsp
    (T := h2q3wvTime Tw - (22*Tw+200) - (40*Tw+200)) ?_)
  unfold h2q3wvTime; omega

end Run

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the stage `frontierH2Q3W_desc`

`frontierH2Q3W_desc_done : type_of% @frontierH2Q3W_desc`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wvNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wvNeed_poly : PolyNeedN h2q3wvNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

/-- The anchor of the native stage is the anchor of the dictionary. -/
theorem h2q3wv_anch (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2q3wvAnch (mid x hp) = h2q3wAnchor 8024864471460624 (10^17) 0 x hp := by
  unfold h2q3wvAnch h2q3wAnchor
  have e1 : (10:ℕ)^17 = 100000000000000000 := by norm_num
  rw [e1]
  congr 1
  omega

theorem h2q3wv_cap (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    mid x hp + mid x hp - h2q3wvAnch (mid x hp) = h2q3wCap x hp := by
  rw [h2q3wd_cap_done x hp,h2q3wv_anch]
  unfold h2q3wAnchor
  have e1 : (10:ℕ)^17 = 100000000000000000 := by norm_num
  rw [e1]
  have e2 : (mid x hp + mid x hp) * (100000000000000000 - 8024864471460624) / 100000000000000000
      = (mid x hp + mid x hp) * 91975135528539376 / 100000000000000000 := rfl
  omega

theorem h2q3wv_seg_eq {mem : ℕ → ℤ} {r fr a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℕ}
    (h : Seg mem r [(fr : ℤ),(a₁ : ℤ),(a₂ : ℤ),(a₃ : ℤ),(a₄ : ℤ),(a₅ : ℤ),(a₆ : ℤ),(a₇ : ℤ)])
    (h' : Seg mem r [(fr : ℤ),(b₁ : ℤ),(b₂ : ℤ),(b₃ : ℤ),(b₄ : ℤ),(b₅ : ℤ),(b₆ : ℤ),(b₇ : ℤ)]) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ ∧ a₆ = b₆ ∧ a₇ = b₇ := by
  have e : ∀ i (hi : i < 8), mem (r+i) = [(fr : ℤ),(a₁ : ℤ),(a₂ : ℤ),(a₃ : ℤ),(a₄ : ℤ),(a₅ : ℤ),
    (a₆ : ℤ),(a₇ : ℤ)][i] := fun i hi => h i hi
  have e' : ∀ i (hi : i < 8), mem (r+i) = [(fr : ℤ),(b₁ : ℤ),(b₂ : ℤ),(b₃ : ℤ),(b₄ : ℤ),(b₅ : ℤ),
    (b₆ : ℤ),(b₇ : ℤ)][i] := fun i hi => h' i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h1 : ((a₁ : ℕ) : ℤ) = (b₁ : ℤ) := (e 1 (by norm_num)).symm.trans (e' 1 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₂ : ℕ) : ℤ) = (b₂ : ℤ) := (e 2 (by norm_num)).symm.trans (e' 2 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₃ : ℕ) : ℤ) = (b₃ : ℤ) := (e 3 (by norm_num)).symm.trans (e' 3 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₄ : ℕ) : ℤ) = (b₄ : ℤ) := (e 4 (by norm_num)).symm.trans (e' 4 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₅ : ℕ) : ℤ) = (b₅ : ℤ) := (e 5 (by norm_num)).symm.trans (e' 5 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₆ : ℕ) : ℤ) = (b₆ : ℤ) := (e 6 (by norm_num)).symm.trans (e' 6 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₇ : ℕ) : ℤ) = (b₇ : ℤ) := (e 7 (by norm_num)).symm.trans (e' 7 (by norm_num))
    exact_mod_cast h1

theorem h2q3wv_clk (len mid T Lq c : ℕ) (hT : T ≤ 11*mid) (hL : mid+1 ≤ Lq) (hc : 1 ≤ c) :
    120*T+1200 ≤ 3000*((len+1)*(Lq^2*c)) := by
  have h5 : Lq ≤ Lq^2 := Nat.le_self_pow (by norm_num) Lq
  have h6 : 1 ≤ Lq := by omega
  have h7 : Lq^2*1 ≤ Lq^2*c := Nat.mul_le_mul_left _ hc
  have h8 : 1*(Lq^2*c) ≤ (len+1)*(Lq^2*c) := Nat.mul_le_mul_right _ (by omega)
  have h9 : Lq^2*c ≤ (len+1)*(Lq^2*c) := Nat.le_mul_of_pos_left _ (by omega)
  linarith only [hT,hL,h5,h6,h7,h8,h9]

set_option maxHeartbeats 16000000 in
theorem h2q3wv_stage (ps : PlanStage) (Q : H2MDictReq) (hC : H2Q3WCountHyp Q) :
    Nonempty (H2QStage (H2Q3WTags Q ps) (H2Q3DWords Q ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wvLib
    entry := 0
    K := 3000*Cenv+1
    N := Nenv
    g := fun pars => 3000*l2LayEnv 2 pars+1
    need := h2q3wvNeed
    need_poly := h2q3wvNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hClog,hCeil,hPd⟩ := h2q3wvLib_get hInst
  have hPre' := hPre
  obtain ⟨r₁,qw,wid,reqT,jobT,tags,cols,hHead,-⟩ := hPre
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wvNeed] at this; omega
  obtain ⟨-,hWM,hMW,h4M,h2T,-,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hOut' : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hSS : h2QSites x hp = pcW x hp+pcW x hp := by unfold h2QSites; omega
  have hrfr' : r+8 ≤ fr := by simpa using hrfr
  have hS : Std lim := ⟨hsw,by
    have : 2^132 ≤ (2*x.n)^132 := Nat.pow_le_pow_left (by omega) 132
    have h' : ((2^132 : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast this
    have : (100 : ℤ) ≤ ((2^132 : ℕ) : ℤ) := by norm_num
    omega⟩
  -- sizes
  have hM2n : mid x hp ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4M
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wi_get_le pars 0
  have hPB : 2*pcW x hp+15 ≤ polyBound 24 5 pars := by
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q' at hQ
    have q5 : x.n^5 ≤ Q'^5 := Nat.pow_le_pow_left (by omega) 5
    have q1 : x.n ≤ x.n^5 := Nat.le_self_pow (by norm_num) _
    have q0 : 1 ≤ x.n^5 := Nat.one_le_pow _ _ hn
    omega
  have hsp : fr+10+(pcW x hp+pcW x hp)+5 ≤ lim.space := by omega
  have hP4 : 2*x.n ≤ (2*x.n)^4 := by
    calc 2*x.n = (2*x.n)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  set P4 := (2*x.n)^4 with hP4d
  have hBw : ((4*100000000000000000*P4 : ℕ) : ℤ) ≤ lim.word := by
    have h59 : 4*100000000000000000 ≤ (2*x.n)^59 :=
      calc 4*100000000000000000 ≤ 2^59 := by norm_num
        _ ≤ (2*x.n)^59 := Nat.pow_le_pow_left (by omega) 59
    have : 4*100000000000000000*P4 ≤ (2*x.n)^132 :=
      calc 4*100000000000000000*P4 ≤ (2*x.n)^59*(2*x.n)^4 := Nat.mul_le_mul h59 le_rfl
        _ = (2*x.n)^63 := by rw [← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : ((4*100000000000000000*P4 : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2 ⊢
    exact h2.trans hWord
  have hW : ((4*(100000000000000000*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hBw
    exact_mod_cast (by omega : 4*(100000000000000000*2^pcW x hp) ≤ 4*100000000000000000*P4)
  -- the input record
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = qw := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = wid := by simpa using hSeg 3 (by simp)
  have m4 : mem (r+4) = reqT := by simpa using hSeg 4 (by simp)
  have m5 : mem (r+5) = jobT := by simpa using hSeg 5 (by simp)
  have m6 : mem (r+6) = tags := by simpa using hSeg 6 (by simp)
  have m7 : mem (r+7) = cols := by simpa using hSeg 7 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lv : ∀ i, 1 ≤ i → i ≤ 7 → ((r+i : ℕ) : ℤ) ∈ live := fun i h1 h2 => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have hRun := h2q3wv_run (b := b) (R := r) (fr := fr) (r₁ := r₁) (ctx := ctx) (qw := qw) (wid := wid)
    (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols) (mem0 := mem) (live := live)
    (P := P) (d := d) (s := x.s) (p := x.p) (Mi := mid x hp) (Tw := pcW x hp)
    (Bb := 4*100000000000000000*P4) hClog hCeil hPd hD hS rfl hTiff hMW hBw
    (by omega) (by omega) (by omega) (by omega) hW m1 f1 c5 c6 m2 m3 m4 m5 m6 m7 lv lr₁
    (lc 5 (by norm_num)) (lc 6 (by norm_num)) hrfr' (by omega) (by omega) hsp
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,hsub,hOutRun⟩ := hRun
  have hOutR := hOutRun
  rw [h2q3wv_cap x hp,← hSS] at hOutRun
  have hrec := hOutR.2.1
  have hspn := hOutR.2.2
  refine ⟨_,by simpa using hE,σ',t,live',fr+10+(pcW x hp+pcW x hp),
    fr+10+(pcW x hp+pcW x hp)+5,?_,hExec,o0,by omega,by omega,?_,
    (by have h := hrec 0 (by simp); rw [Nat.add_zero] at h; exact h),
    (by have h := h2q3wv_span hspn (i := 10+(pcW x hp+pcW x hp)) (by omega)
        rw [show fr+(10+(pcW x hp+pcW x hp)) = fr+10+(pcW x hp+pcW x hp) by omega] at h
        exact h),okeep,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 3000*l2LayEnv 2 pars := by
      have := h2q3wv_clk x.len (mid x hp) (pcW x hp) (Nat.log 2 x.n+mid x hp+1)
        (lowChannelCount (mid x hp)) hWM (by omega) hc
      rw [hEq]
      exact le_trans ht (by unfold h2q3wvTime; exact this)
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 3000*l2LayEnv 2 pars ≤ (3000*Cenv+1)*(h2Env pars+1) := by
        have := Nat.mul_le_mul_left 3000 hb
        linarith only [this, Nat.zero_le (h2Env pars+1)]
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · show fr+10+(pcW x hp+pcW x hp)+5 ≤ fr+polyBound 24 5 pars
    omega
  · -- the postcondition
    have hP := h2q3wv_post ps Q hC lim x hp hn source plan b hb mem σ'.mem live live' r fr
      (h2q3wvAnch (mid x hp)) (h2q3wv_anch x hp) hPre' okeep hsub
      (fun r₁' qw' wid' reqT' jobT' tags' cols' hseg => by
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h2q3wv_seg_eq hSeg hseg
        exact hOutRun)
    rw [hSS] at hP
    exact hP

/-- `frontierH2Q3W_desc`, proved. -/
theorem frontierH2Q3W_desc_done : stub_pi% @frontierH2Q3W_desc.stmt :=
  fun aNum aDen N₁ ps Q hA hC => h2q3wv_stage ps Q hC

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): what each call block of a tick does (as a state transformer)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (b : ℕ) (s : SlSt)

theorem m2Z_run : smRun (m2E b) (h2q3m2MnZ b) s =
    ⟨Function.update s.ρ 24 (s.ρ 22), m3zeroMem s.μ (s.ρ 22) (s.ρ 23), s.r ∪ m3cells (s.ρ 22) (s.ρ 23)⟩ := by
  simp [smRun, h2q3m2MnZ, Sm.step, slEv, m2E]

theorem m2W_run : smRun (m2E b) (h2q3m2MnW b) s =
    ⟨Function.update s.ρ 24 (s.ρ 15), m2put s.μ (s.ρ 22) (s.ρ 23)
      (h2q3m2RwIt (h2q3m2LamM s.μ (s.ρ 14)) (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8) (s.ρ 8 * s.ρ 21)), s.r⟩ := by
  simp [smRun, h2q3m2MnW, Sm.step, slEv, m2E]

theorem m2P_run : smRun (m2E b) (h2q3m2MnP b) s =
    ⟨Function.update (Function.update s.ρ 25 ((1 - (h2q3m2PosIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 21)).2) * s.ρ 21)) 19
      (s.ρ 19 + s.ρ 21),
     m2put s.μ (s.ρ 15) (s.ρ 8) (h2q3m2PosIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 21)).1, s.r⟩ := by
  simp [smRun, h2q3m2MnP, Sm.step, slEv, m2E, Function.update_apply]

theorem m2C_run : smRun (m2E b) (h2q3m2MnC b) s =
    ⟨Function.update s.ρ 26 ((1 - (h2q3m2CsIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 18)).2) * s.ρ 18),
     m2put s.μ (s.ρ 15) (s.ρ 8) (h2q3m2CsIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 18)).1, s.r⟩ := by
  simp [smRun, h2q3m2MnC, Sm.step, slEv, m2E, Function.update_apply]

theorem m2V_run : smRun (m2E b) (h2q3m2MnV b) s =
    ⟨Function.update s.ρ 27 (h2q3m2VlVal s.μ (s.ρ 15) (s.ρ 10) (s.ρ 11) (s.ρ 8) (s.ρ 9 * s.ρ 18)), s.μ, s.r⟩ := by
  simp [smRun, h2q3m2MnV, Sm.step, slEv, m2E, Function.update_apply]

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
# H2 / Q3, marg `bases` (M2): one tick of `Main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The tick parameters of a configuration. -/
def m2P (μ0 : ℕ → ℤ) (st ct n nG F count : ℕ) (part : ℕ → ℕ) : TkP :=
  ⟨n, F, count, part, fun lam => decide (∀ g < nG, h2q3m2Cnt lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g)⟩

/-- The invariant of the loop. -/
def M2Inv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (S : TkS) (s : SlSt) : Prop :=
  s.ρ 2 = bw ∧ s.ρ 7 = count ∧ s.ρ 8 = n ∧ s.ρ 9 = nG ∧ s.ρ 10 = st ∧ s.ρ 11 = ct ∧ s.ρ 12 = F ∧
  s.ρ 14 = pt ∧ s.ρ 15 = bw+count*F ∧ s.ρ 17 = S.em ∧ s.ρ 18 = S.se ∧ s.ρ 19 = S.ridx ∧
  s.μ = m2Mem μ0 bw (bw+count*F) n F S ∧
  r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s.r

theorem m3cells_add (a n m : ℕ) : m3cells a (n+m) ⊆ m3cells a n ∪ m3cells (a+n) m := by
  intro z hz
  simp only [m3cells, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
  omega

theorem m2_g_eq (p : TkP) (S : TkS) :
    (if S.em = 1 then (if p.count < S.ridx+1 then 0 else 1) else 0) = p.g S := by
  simp only [TkP.g]; split_ifs <;> first | rfl | omega

theorem smCost_append' (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smCost, smRun, smCost_append' E l l2, add_assoc]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (b : ℕ)

/-- The cells of a configuration are read through the tick memory. -/
theorem m2Mem_low (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S : TkS) (z : ℕ) (hz : z < bw) (hb : bw ≤ lamA) :
    m2Mem μ0 bw lamA n F S z = μ0 z := by
  simp only [m2Mem]; rw [if_neg (by omega), if_neg (by omega)]

theorem m2_tick_ZW (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (hcB : count + 1 ≤ B)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S)
    (s1 : SlSt) (g : ℕ) (hg : g = (m2P μ0 st ct n nG F count part).g S)
    (h22 : s1.ρ 22 = bw + S.ridx*F) (h23 : s1.ρ 23 = F*g) (h21 : s1.ρ 21 = g)
    (h15 : s1.ρ 15 = bw+count*F) (h14 : s1.ρ 14 = pt) (h8 : s1.ρ 8 = n)
    (hμ : s1.μ = m2Mem μ0 bw (bw+count*F) n F S)
    (hr : r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s1.r) :
    smOk (m2E b) lim P d B (h2q3m2MnZ b ++ h2q3m2MnW b) s1 := by
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hgr : g = 1 → S.ridx < count := by
    intro h; rw [hgd] at h; split_ifs at h with hh; exact hh.2
  have hFg : F*g ≤ F := by nlinarith
  have hFge : S.ridx*F + F*g ≤ count*F := by
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · simpa using Nat.mul_le_mul_right F gr
    · have := Nat.mul_le_mul_right F (hgr rfl); nlinarith
  have hFB : F ≤ B := by have := cfg.Fn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hFgB : ((F*g : ℕ) : ℤ) ≤ lim.word := by
    have h1 : F*g ≤ B := by omega
    have h2 : ((F*g : ℕ) : ℤ) ≤ B := by exact_mod_cast h1
    linarith
  rw [smOk_append]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · exact m2ok_zero b hZ hB hd s1 22 23 24 (bw + S.ridx*F) (F*g) h22 h23
      (by nlinarith [cfg.space, cfg.spB]) cfg.spB hFgB
  · rw [m2Z_run]
    simp only [h2q3m2MnW, smOk]
    refine ⟨?_, trivial⟩
    have hr0 : r0 ⊆ s1.r := fun z hz => hr (Or.inl (Or.inl hz))
    have hrl : m3cells (bw+count*F) n ⊆ s1.r := fun z hz => hr (Or.inl (Or.inr hz))
    have hμz : ∀ z, (m3zeroMem s1.μ (s1.ρ 22) (s1.ρ 23)) z = if bw+S.ridx*F ≤ z ∧ z < bw+S.ridx*F+F*g then 0
        else m2Mem μ0 bw (bw+count*F) n F S z := by
      intro z; simp only [m3zeroMem, h22, h23, hμ]
    refine m2ok_rw b hRw hB hd _ 15 14 22 8 21 23 24 (bw+count*F) pt (bw+S.ridx*F) n g (F*g) part S.lam
      (by simp [h15]) (by simp [h14]) (by simp [h22]) (by simp [h8]) (by simp [h21]) (by simp [h23]) ?_ ?_ g4 ?_
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cfg.hw cfg.B5 ?_
    · intro k hk
      have := cfg.part k hk
      simp only [hμz, m2Mem_low μ0 bw (bw+count*F) n F S (pt+k) (by have := cfg.dp; omega) (by omega)]
      rw [if_neg (by have := cfg.dp; omega)]
      refine ⟨by rw [(cfg.part k hk).1], fun h1 => ?_⟩
      have := (cfg.part k hk).2
      subst h1; simpa using this
    · intro k hk
      simp only [hμz]
      have : ¬ (bw+S.ridx*F ≤ bw+count*F+k ∧ bw+count*F+k < bw+S.ridx*F+F*g) := by omega
      rw [if_neg this]; simp [m2Mem, hk]
    · intro f hf; simp only [hμz]; rw [if_pos (by omega)]
    · exact fun z hz => Or.inl (hr0 (cfg.lp hz))
    · exact fun z hz => Or.inl (hrl hz)
    · intro z hz; right; simpa [h22, h23] using hz
    · have := cfg.dp; omega
    · right; omega
    · exact cfg.sp
    · exact cfg.space.trans' (by omega)
    · nlinarith [cfg.space]
    · exact cfg.spB
    · have h2 : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
      linarith

theorem m2_tick_P (hPs : P[b+1]? = some h2q3m2Ps) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (μ0 : ℕ → ℤ) (bw count n F lamA : ℕ) (T : TkS) (g : ℕ) (hg : g ≤ 1)
    (s : SlSt) (h8 : s.ρ 8 = n) (h15 : s.ρ 15 = lamA) (h21 : s.ρ 21 = g) (h19 : s.ρ 19 + g ≤ B)
    (hlamA : lamA = bw+count*F) (hμ : s.μ = m2Mem μ0 bw lamA n F T) (g4 : ∀ k, T.lam k ≤ 4)
    (hlive : m3cells lamA n ⊆ s.r) (hsp : lamA+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) (hnB : n ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnP b) s ∧
    (smRun (m2E b) (h2q3m2MnP b) s).μ = m2Mem μ0 bw lamA n F { T with lam := (h2q3m2PosIt T.lam (n*g)).1 } ∧
    (smRun (m2E b) (h2q3m2MnP b) s).r = s.r := by
  have hlam : ∀ k < n, s.μ (lamA+k) = ((T.lam k : ℕ) : ℤ) := fun k hk => by simp [hμ, m2Mem, hk]
  refine ⟨?_, ?_, by simp [m2P_run, smRun]⟩
  · simp only [h2q3m2MnP, smOk]
    refine ⟨?_, ?_, trivial⟩
    · exact m2ok_ps b hPs hB hd s 15 8 21 25 lamA n g T.lam h15 h8 h21 hlam g4 hg hlive hsp hsB hB5 hn
    · simp only [Sm.step, slEv, Sm.ok, slRok, Function.update_apply]
      simp [h19, h21]
  · rw [m2P_run]
    simp only [h8, h15, h21]
    rw [hμ]
    exact m2_posStage μ0 bw lamA n F T (n*g) (by nlinarith)

theorem m2_tick_C (hCs : P[b+2]? = some h2q3m2Cs) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (μ0 : ℕ → ℤ) (bw count n F lamA : ℕ) (T : TkS) (se : ℕ) (hse : se ≤ 1)
    (s : SlSt) (h8 : s.ρ 8 = n) (h15 : s.ρ 15 = lamA) (h18 : s.ρ 18 = se)
    (hμ : s.μ = m2Mem μ0 bw lamA n F T) (g1 : se = 1 → ∀ k, T.lam k ≤ 1)
    (hlive : m3cells lamA n ⊆ s.r) (hsp : lamA+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) (hnB : n ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnC b) s ∧
    (smRun (m2E b) (h2q3m2MnC b) s).μ = m2Mem μ0 bw lamA n F { T with lam := (h2q3m2CsIt T.lam (n*se)).1 } ∧
    (smRun (m2E b) (h2q3m2MnC b) s).r = s.r := by
  have hlam : ∀ k < n, s.μ (lamA+k) = ((T.lam k : ℕ) : ℤ) := fun k hk => by simp [hμ, m2Mem, hk]
  refine ⟨?_, ?_, by simp [m2C_run, smRun]⟩
  · simp only [h2q3m2MnC, smOk]
    exact ⟨m2ok_cs b hCs hB hd s 15 8 18 26 lamA n se T.lam h15 h8 h18 hlam g1 hse hlive hsp hsB hB5 hn, trivial⟩
  · rw [m2C_run]
    simp only [h8, h15, h18]
    rw [hμ]
    exact m2_csStage μ0 bw lamA n F T (n*se) (by nlinarith)

theorem m2_tick_V (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hCt : P[b+3]? = some h2q3m2Ct)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (T : TkS) (se : ℕ) (hse : se ≤ 1)
    (s : SlSt) (h15 : s.ρ 15 = bw+count*F) (h10 : s.ρ 10 = st) (h11 : s.ρ 11 = ct) (h8 : s.ρ 8 = n)
    (h9 : s.ρ 9 = nG) (h18 : s.ρ 18 = se)
    (hμ : s.μ = m2Mem μ0 bw (bw+count*F) n F T)
    (hr : r0 ∪ m3cells (bw+count*F) n ⊆ s.r) (hnB : n ≤ B) (hnGB : nG ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnV b) s := by
  have hb : bw ≤ bw+count*F := by omega
  simp only [h2q3m2MnV, smOk]
  refine ⟨?_, trivial⟩
  have hr0 : r0 ⊆ s.r := fun z hz => hr (Or.inl hz)
  have h1 : ((n : ℕ) : ℤ) ≤ lim.word := by
    have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
    linarith
  have h2 : ((nG : ℕ) : ℤ) ≤ lim.word := by
    have : ((nG : ℕ) : ℤ) ≤ B := by exact_mod_cast hnGB
    linarith
  refine m2ok_vl b hVl hCt hB hd s 15 10 11 8 9 18 27 (bw+count*F) st ct n nG se h15 h10 h11 h8 h9 h18 hse
    (fun k hk => by simp [hμ, m2Mem, hk]) ?_ ?_ (fun z hz => hr (Or.inr hz))
    (fun z hz => hr0 (cfg.ls hz)) (fun z hz => hr0 (cfg.lc hz)) cfg.space cfg.ss cfg.sc cfg.spB cfg.B5 h1 h2
  · intro g hg k hk
    have : st+g*n+k < bw := by
      have : (g+1)*n ≤ nG*n := Nat.mul_le_mul_right n hg
      have := cfg.ds; nlinarith
    rw [hμ, m2Mem_low μ0 bw _ n F T _ this hb]; exact cfg.sites g hg k hk
  · intro g hg
    have : ct+g < bw := by have := cfg.dc; omega
    rw [hμ, m2Mem_low μ0 bw _ n F T _ this hb]; exact cfg.caps g hg

theorem m2_tick_ZWstate (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S)
    (s1 : SlSt) (g : ℕ) (hg : g = (m2P μ0 st ct n nG F count part).g S)
    (h22 : s1.ρ 22 = bw + S.ridx*F) (h23 : s1.ρ 23 = F*g) (h15 : s1.ρ 15 = bw+count*F) (h14 : s1.ρ 14 = pt)
    (h8 : s1.ρ 8 = n) (h21 : s1.ρ 21 = g)
    (hμ : s1.μ = m2Mem μ0 bw (bw+count*F) n F S) :
    (smRun (m2E b) (h2q3m2MnZ b ++ h2q3m2MnW b) s1).μ =
      m2Mem μ0 bw (bw+count*F) n F { tk (m2P μ0 st ct n nG F count part) S with lam := S.lam } := by
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hgr : g = 1 → S.ridx < count := by
    intro h; rw [hgd] at h; split_ifs at h with hh; exact hh.2
  rw [smRun_append, m2Z_run, m2W_run]
  simp (config := {decide := true}) only [h22, h23, h15, h14, h8, h21, Function.update_apply, hμ, if_false]
  exact m2_zwStage μ0 bw count n F pt S _ g part hg01 hgr gr cfg.dp (fun k hk => (cfg.part k hk).1) rfl
    (by subst hg; rfl) (by subst hg; rfl)

theorem h2q3m2Cnt_cong (lam lam' sv sv' : ℕ → ℕ) (n : ℕ) (hl : ∀ k < n, lam k = lam' k)
    (hs : ∀ k < n, sv k = sv' k) : h2q3m2Cnt lam sv n = h2q3m2Cnt lam' sv' n := by
  unfold h2q3m2Cnt
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk := Finset.mem_range.mp hk
  rw [hl k hk, hs k hk]

theorem m2_vl_val (μ0 : ℕ → ℤ) (bw lamA n F st ct nG : ℕ) (T : TkS) (hb : bw ≤ lamA)
    (hds : st + nG*n ≤ bw) (hdc : ct + nG ≤ bw) :
    h2q3m2VlVal (m2Mem μ0 bw lamA n F T) lamA st ct n nG =
      if (∀ g < nG, h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g) then 1 else 0 := by
  unfold h2q3m2VlVal
  have hgood : ∀ g < nG, h2q3m2Good (m2Mem μ0 bw lamA n F T) lamA st ct n g ↔
      h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g := by
    intro g hg
    unfold h2q3m2Good
    have e1 : h2q3m2Cnt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) (h2q3m2SvRow (m2Mem μ0 bw lamA n F T) st n g) n =
        h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n := by
      refine h2q3m2Cnt_cong _ _ _ _ n (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) (fun k hk => ?_)
      have : st + g*n + k < bw := by
        have : (g+1)*n ≤ nG*n := Nat.mul_le_mul_right n hg
        nlinarith
      simp only [h2q3m2SvRow]; rw [m2Mem_low μ0 bw lamA n F T _ this hb]
    have e2 : h2q3m2CapM (m2Mem μ0 bw lamA n F T) ct g = h2q3m2CapM μ0 ct g := by
      have : ct + g < bw := by omega
      simp only [h2q3m2CapM]; rw [m2Mem_low μ0 bw lamA n F T _ this hb]
    rw [e1, e2]
  by_cases h : ∀ g < nG, h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g
  · rw [if_pos h, if_pos]; exact fun g hg => (hgood g hg).2 (h g hg)
  · rw [if_neg h, if_neg]; intro h'; exact h fun g hg => (hgood g hg).1 (h' g hg)

set_option maxHeartbeats 1600000 in
theorem m2_tick (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (hcB : count + 1 ≤ B)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S) (s : SlSt)
    (hI : M2Inv μ0 r0 bw count n nG st ct F pt S s) :
    smOk (m2E b) lim P d B (h2q3m2MnBody b) s ∧ smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 ∧
    M2Inv μ0 r0 bw count n nG st ct F pt (tk (m2P μ0 st ct n nG F count part) S) (smRun (m2E b) (h2q3m2MnBody b) s) := by
  obtain ⟨i2, i7, i8, i9, i10, i11, i12, i14, i15, i17, i18, i19, iμ, ir⟩ := hI
  have hFB : F ≤ B := by have := cfg.Fn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnGB : nG ≤ B := by have := cfg.nGn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  set p := m2P μ0 st ct n nG F count part with hp
  have hG : TkG p S := ⟨g4, gem, gse, gsum, g1, gr0, gz⟩
  obtain ⟨a21, a22, a23, aoth, aμ, ar⟩ := m2A_run (m2E b) s bw count F S.em S.ridx i2 i7 i12 i17 i19 gem
  have hgq : (if S.em = 1 then (if count < S.ridx+1 then 0 else 1) else 0) = p.g S := m2_g_eq p S
  rw [hgq] at a21 a23
  set g := p.g S with hg
  set s1 := smRun (m2E b) h2q3m2MnA s with hs1
  have hB4 : 4 ≤ B := by have := cfg.B5; omega
  obtain ⟨okA, costA⟩ := m2A_ok (m2E b) (lim := lim) (P := P) (d := d) (B := B) s bw count F S.em S.ridx i2 i7 i12 i17 i19
    (by omega) (by omega) (by have := cfg.spB; have := cfg.space; nlinarith) hFB (by omega) gem
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hs1ρ : ∀ x, x ≠ 21 → x ≠ 22 → x ≠ 23 → s1.ρ x = s.ρ x := fun x h1 h2 h3 => aoth x h1 h2 h3
  have hr1 : r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s1.r := by rw [hs1, ar]; exact ir
  have hμ1 : s1.μ = m2Mem μ0 bw (bw+count*F) n F S := by rw [hs1, aμ]; exact iμ
  have hZWok := m2_tick_ZW (lim := lim) (P := P) (d := d) (B := B) b hZ hRw hB (by omega) μ0 r0 bw count n nG st ct F pt part
    cfg hcB S hG s1 g hg a22 a23 a21
    (by rw [hs1ρ 15 (by omega) (by omega) (by omega), i15]) (by rw [hs1ρ 14 (by omega) (by omega) (by omega), i14])
    (by rw [hs1ρ 8 (by omega) (by omega) (by omega), i8]) hμ1 hr1
  have hZWst := m2_tick_ZWstate (lim := lim) (P := P) (B := B) b hZ hRw μ0 r0 bw count n nG st ct F pt part
    cfg S hG s1 g hg a22 a23 (by rw [hs1ρ 15 (by omega) (by omega) (by omega), i15])
    (by rw [hs1ρ 14 (by omega) (by omega) (by omega), i14]) (by rw [hs1ρ 8 (by omega) (by omega) (by omega), i8]) a21 hμ1
  have hbody : h2q3m2MnBody b = h2q3m2MnA ++ ((h2q3m2MnZ b ++ h2q3m2MnW b) ++ (h2q3m2MnP b ++ (h2q3m2MnC b ++
      (h2q3m2MnV b ++ h2q3m2MnU)))) := by simp [h2q3m2MnBody, List.append_assoc]
  set T : TkS := { tk p S with lam := S.lam } with hT
  set s3 := smRun (m2E b) (h2q3m2MnZ b ++ h2q3m2MnW b) s1 with hs3
  have hs3ρ : ∀ x, x ≠ 24 → s3.ρ x = s1.ρ x := by
    intro x hx; rw [hs3, smRun_append, m2Z_run, m2W_run]; simp [Function.update_apply, hx]
  have hs3r : s1.r ⊆ s3.r := by
    rw [hs3, smRun_append, m2Z_run, m2W_run]; exact Set.subset_union_left
  have h3_8 : s3.ρ 8 = n := by rw [hs3ρ 8 (by omega), hs1ρ 8 (by omega) (by omega) (by omega), i8]
  have h3_15 : s3.ρ 15 = bw+count*F := by rw [hs3ρ 15 (by omega), hs1ρ 15 (by omega) (by omega) (by omega), i15]
  have h3_18 : s3.ρ 18 = S.se := by rw [hs3ρ 18 (by omega), hs1ρ 18 (by omega) (by omega) (by omega), i18]
  have h3_19 : s3.ρ 19 = S.ridx := by rw [hs3ρ 19 (by omega), hs1ρ 19 (by omega) (by omega) (by omega), i19]
  have h3_21 : s3.ρ 21 = g := by rw [hs3ρ 21 (by omega), a21]
  have hPok := m2_tick_P (lim := lim) (P := P) (d := d) (B := B) b hPs hB (by omega) μ0 bw count n F (bw+count*F) T g hg01 s3
    h3_8 h3_15 h3_21 (by rw [h3_19]; have : g ≤ 1 := hg01; omega) rfl hZWst g4
    (fun z hz => hs3r (hr1 (Or.inl (Or.inr hz)))) cfg.space cfg.spB cfg.B5
    (by have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
        linarith) hnB
  obtain ⟨hPok1, hPμ, hPr⟩ := hPok
  set s4 := smRun (m2E b) (h2q3m2MnP b) s3 with hs4
  have hs4ρ : ∀ x, x ≠ 25 → x ≠ 19 → s4.ρ x = s3.ρ x := by
    intro x h1 h2; rw [hs4, m2P_run]; simp [Function.update_apply, h1, h2]
  have h4_25 : s4.ρ 25 = (1 - (h2q3m2PosIt (h2q3m2LamM s3.μ (s3.ρ 15)) (s3.ρ 8 * s3.ρ 21)).2) * s3.ρ 21 := by
    rw [hs4, m2P_run]; simp [Function.update_apply]
  have h4_19 : s4.ρ 19 = S.ridx + g := by rw [hs4, m2P_run]; simp [Function.update_apply, h3_19, h3_21]
  set T1 : TkS := { T with lam := (h2q3m2PosIt T.lam (n*g)).1 } with hT1
  have h4_8 : s4.ρ 8 = n := by rw [hs4ρ 8 (by omega) (by omega), h3_8]
  have h4_15 : s4.ρ 15 = bw+count*F := by rw [hs4ρ 15 (by omega) (by omega), h3_15]
  have h4_18 : s4.ρ 18 = S.se := by rw [hs4ρ 18 (by omega) (by omega), h3_18]
  have hse1 : S.se = 1 → ∀ k, T1.lam k ≤ 1 := by
    intro h k
    have he : S.em = 0 := by omega
    have : g = 0 := by rw [hgd]; simp [he]
    simp only [hT1, hT, this, mul_zero, h2q3m2PosIt]
    exact g1 h k
  have hCok := m2_tick_C (lim := lim) (P := P) (d := d) (B := B) b hCs hB (by omega) μ0 bw count n F (bw+count*F) T1 S.se gse
    s4 h4_8 h4_15 h4_18 hPμ hse1 (by rw [hs4, hPr]; exact fun z hz => hs3r (hr1 (Or.inl (Or.inr hz)))) cfg.space cfg.spB cfg.B5
    (by have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
        linarith) hnB
  obtain ⟨hCok1, hCμ, hCr⟩ := hCok
  set s5 := smRun (m2E b) (h2q3m2MnC b) s4 with hs5
  set T2 : TkS := { T1 with lam := (h2q3m2CsIt T1.lam (n*S.se)).1 } with hT2
  have hs5ρ : ∀ x, x ≠ 26 → s5.ρ x = s4.ρ x := by
    intro x h1; rw [hs5, m2C_run]; simp [Function.update_apply, h1]
  have h5_26 : s5.ρ 26 = (1 - (h2q3m2CsIt (h2q3m2LamM s4.μ (s4.ρ 15)) (s4.ρ 8 * s4.ρ 18)).2) * s4.ρ 18 := by
    rw [hs5, m2C_run]; simp [Function.update_apply]
  have hVok := m2_tick_V (lim := lim) (P := P) (d := d) (B := B) b hVl hCt hB hd μ0 r0 bw count n nG st ct F pt part cfg T2 S.se gse
    s5 (by rw [hs5ρ 15 (by omega), h4_15]) (by rw [hs5ρ 10 (by omega), hs4ρ 10 (by omega) (by omega), hs3ρ 10 (by omega),
      hs1ρ 10 (by omega) (by omega) (by omega), i10])
    (by rw [hs5ρ 11 (by omega), hs4ρ 11 (by omega) (by omega), hs3ρ 11 (by omega),
      hs1ρ 11 (by omega) (by omega) (by omega), i11]) (by rw [hs5ρ 8 (by omega), h4_8])
    (by rw [hs5ρ 9 (by omega), hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega),
      hs1ρ 9 (by omega) (by omega) (by omega), i9]) (by rw [hs5ρ 18 (by omega), h4_18]) hCμ
    (by rw [hs5, hCr, hs4, hPr]; exact fun z hz => hs3r (hr1 (by
          rcases hz with hz | hz
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)))) hnB hnGB
  set s6 := smRun (m2E b) (h2q3m2MnV b) s5 with hs6
  have hs6ρ : ∀ x, x ≠ 27 → s6.ρ x = s5.ρ x := by
    intro x h1; rw [hs6, m2V_run]; simp [Function.update_apply, h1]
  have hs6μ : s6.μ = s5.μ := by rw [hs6, m2V_run]
  have hs6r : s6.r = s5.r := by rw [hs6, m2V_run]
  have h6_27 : s6.ρ 27 = h2q3m2VlVal s5.μ (s5.ρ 15) (s5.ρ 10) (s5.ρ 11) (s5.ρ 8) (s5.ρ 9 * s5.ρ 18) := by
    rw [hs6, m2V_run]; simp [Function.update_apply]
  have hs5μ : s5.μ = m2Mem μ0 bw (bw+count*F) n F T2 := hCμ
  have hsd := cfg.ds
  have hdc := cfg.dc
  -- the numbers of the tick
  have hl3 : ∀ k < n, h2q3m2LamM s3.μ (s3.ρ 15) k = S.lam k := by
    intro k hk; rw [h3_15, hZWst]; exact m2_lamM_mem μ0 bw _ n F _ k hk
  have hng : n*g ≤ n := (Nat.mul_le_mul_left n hg01).trans (le_of_eq (mul_one n))
  have hl4 : ∀ k < n, h2q3m2LamM s4.μ (bw+count*F) k = (h2q3m2PosIt S.lam (n*g)).1 k := by
    intro k hk; rw [hPμ]; exact m2_lamM_mem μ0 bw _ n F T1 k hk
  have e25 : s6.ρ 25 = (1 - (h2q3m2PosIt S.lam (n*g)).2) * g := by
    rw [hs6ρ 25 (by omega), hs5ρ 25 (by omega), h4_25, h3_21, h3_8]
    have := (h2q3m2PosIt_cong n _ S.lam hl3 (n*g) hng).1
    rw [h3_8] at *; rw [this]
  have hnse : n*S.se ≤ n := (Nat.mul_le_mul_left n gse).trans (le_of_eq (mul_one n))
  have e26 : s6.ρ 26 = (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) * S.se := by
    rw [hs6ρ 26 (by omega), h5_26, h4_15, h4_8, h4_18]
    have := (h2q3m2CsIt_cong n (h2q3m2LamM s4.μ (bw+count*F)) (h2q3m2PosIt S.lam (n*g)).1 hl4 (n*S.se) hnse).1
    rw [this]
  have hv1 : h2q3m2VlVal s5.μ (s5.ρ 15) (s5.ρ 10) (s5.ρ 11) (s5.ρ 8) (s5.ρ 9 * s5.ρ 18) ≤ 1 := by
    unfold h2q3m2VlVal; split_ifs <;> omega
  have e27 : S.se = 1 → s6.ρ 27 = if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0 := by
    intro hse
    rw [h6_27, hs5μ, hs5ρ 15 (by omega), h4_15, hs5ρ 10 (by omega), hs4ρ 10 (by omega) (by omega), hs3ρ 10 (by omega),
      hs1ρ 10 (by omega) (by omega) (by omega), i10, hs5ρ 11 (by omega), hs4ρ 11 (by omega) (by omega), hs3ρ 11 (by omega),
      hs1ρ 11 (by omega) (by omega) (by omega), i11, hs5ρ 8 (by omega), h4_8, hs5ρ 9 (by omega),
      hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega), hs1ρ 9 (by omega) (by omega) (by omega), i9,
      hs5ρ 18 (by omega), h4_18, hse, mul_one]
    rw [m2_vl_val μ0 bw (bw+count*F) n F st ct nG T2 (by omega) cfg.ds cfg.dc]
    simp only [hp, m2P, decide_eq_true_eq, mul_one]
    have hT2l : T2.lam = (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 n).1 := by simp only [hT2, hT1, hT, hse, mul_one]
    rw [hT2l]
  have e25' : s6.ρ 25 ≤ 1 := by
    rw [e25]
    exact (Nat.mul_le_mul (show (1 - (h2q3m2PosIt S.lam (n*g)).2) ≤ 1 by omega) hg01).trans (le_of_eq rfl)
  have e26' : s6.ρ 26 ≤ 1 := by
    rw [e26]
    exact (Nat.mul_le_mul (show (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) ≤ 1 by omega) gse).trans
      (le_of_eq rfl)
  have e27' : s6.ρ 27 ≤ 1 := by
    rw [h6_27]; unfold h2q3m2VlVal; split_ifs <;> omega
  have h6_17 : s6.ρ 17 = S.em := by
    rw [hs6ρ 17 (by omega), hs5ρ 17 (by omega), hs4ρ 17 (by omega) (by omega), hs3ρ 17 (by omega),
      hs1ρ 17 (by omega) (by omega) (by omega), i17]
  have h6_18 : s6.ρ 18 = S.se := by
    rw [hs6ρ 18 (by omega), hs5ρ 18 (by omega), h4_18]
  have hce : (1 - (h2q3m2PosIt S.lam (n*g)).2) * g ≤ S.em := by
    have : g ≤ S.em := by rw [hgd]; split_ifs with h <;> omega
    exact (Nat.mul_le_mul_right g (show (1 - (h2q3m2PosIt S.lam (n*g)).2) ≤ 1 by omega)).trans (by omega)
  have hos : (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) * S.se ≤ S.se :=
    (Nat.mul_le_mul_right _ (show (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) ≤ 1 by omega)).trans
      (by omega)
  have hUok := m2U_ok (m2E b) (lim := lim) (P := P) (d := d) (B := B) s6 S.em S.se _ _ _ h6_17 h6_18 e25 e26 rfl gem gse
    (by rw [e25] at e25'; exact e25') (by rw [e26] at e26'; exact e26') e27' hce hos (by omega)
  have hmain : smOk (m2E b) lim P d B (h2q3m2MnBody b) s := by
    rw [hbody, smOk_append]; refine ⟨okA, ?_⟩
    rw [smOk_append]; refine ⟨hZWok, ?_⟩
    rw [smOk_append]; refine ⟨hPok1, ?_⟩
    rw [smOk_append]; refine ⟨hCok1, ?_⟩
    rw [smOk_append]; refine ⟨hVok, ?_⟩
    exact hUok.1
  have hcZ : smCost (m2E b) (h2q3m2MnZ b) s1 ≤ 13*(F*g)+10 := by
    simp [smCost, h2q3m2MnZ, Sm.cost, Expr.cost, slEv, m2E, a22, a23]
    omega
  have hcW : smCost (m2E b) (h2q3m2MnW b) (smRun (m2E b) (h2q3m2MnZ b) s1) ≤ 70*(n*g)+68 := by
    rw [m2Z_run]
    simp [smCost, h2q3m2MnW, Sm.cost, Expr.cost, slEv, m2E, Function.update_apply, hs1ρ 8 (by omega) (by omega) (by omega), i8, a21]
    omega
  have hcP : smCost (m2E b) (h2q3m2MnP b) s3 ≤ 90*(n*g)+80 := by
    simp [smCost, h2q3m2MnP, Sm.cost, Expr.cost, slEv, m2E, Sm.step, h3_8, h3_21, Function.update_apply]
    omega
  have hcC : smCost (m2E b) (h2q3m2MnC b) s4 ≤ 90*(n*S.se)+80 := by
    simp [smCost, h2q3m2MnC, Sm.cost, Expr.cost, slEv, m2E, h4_8, h4_18]
    omega
  have hcV : smCost (m2E b) (h2q3m2MnV b) s5 ≤ nG*S.se*(50*n+140)+80 := by
    simp [smCost, h2q3m2MnV, Sm.cost, Expr.cost, slEv, m2E, Sm.step, h4_8, hs5ρ 8 (by omega), hs5ρ 9 (by omega),
      hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega), hs1ρ 9 (by omega) (by omega) (by omega), i9,
      hs5ρ 18 (by omega), h4_18, Function.update_apply]
    omega
  have hcU : smCost (m2E b) h2q3m2MnU s6 ≤ 90 := hUok.2
  have hcost : smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 := by
    rw [hbody, smCost_append' _ h2q3m2MnA, smCost_append' _ (h2q3m2MnZ b ++ h2q3m2MnW b), smCost_append' _ (h2q3m2MnP b),
      smCost_append' _ (h2q3m2MnC b), smCost_append' _ (h2q3m2MnV b), smCost_append' _ (h2q3m2MnZ b)]
    have hF1 : F*g ≤ n := (Nat.mul_le_mul_left F hg01).trans (by have := cfg.Fn; omega)
    have h1 : n*g ≤ n := hng
    have h2 : n*S.se ≤ n := hnse
    have h3 : nG*S.se*(50*n+140) ≤ (n+1)*(50*n+140) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul cfg.nGn gse).trans (by omega))
    have h4 : 0 ≤ n^2 := Nat.zero_le _
    linarith [costA, hcZ, hcW, hcP, hcC, hcV, hcU]
  refine ⟨hmain, hcost, ?_⟩
  have hrun : smRun (m2E b) (h2q3m2MnBody b) s = smRun (m2E b) h2q3m2MnU s6 := by
    rw [hbody, smRun_append, smRun_append, smRun_append, smRun_append, smRun_append]
  rw [hrun]
  obtain ⟨u17, u18, uoth, uμ, ur⟩ := m2U_run (m2E b) s6 S.em S.se _ _ _ h6_17 h6_18 e25 e26 rfl
  have hall : ∀ x, x ≤ 16 → s6.ρ x = s.ρ x := by
    intro x hx
    rw [hs6ρ x (by omega), hs5ρ x (by omega), hs4ρ x (by omega) (by omega), hs3ρ x (by omega),
      hs1ρ x (by omega) (by omega) (by omega)]
  have hem : (tk p S).em = S.em - g*(1 - (h2q3m2PosIt S.lam (n*g)).2) + S.se*(1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) := rfl
  have hse' : (tk p S).se = S.se - S.se*(S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) -
      S.se*(1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) + g*(1 - (h2q3m2PosIt S.lam (n*g)).2) := rfl
  have hridx : (tk p S).ridx = S.ridx + g := rfl
  have hv_se : S.se * (1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) * s6.ρ 27 =
      S.se * (1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) := by
    rcases (by omega : S.se = 0 ∨ S.se = 1) with h | h
    · simp [h]
    · rw [e27 h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uoth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 2 (by omega), i2]
  · rw [uoth 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 7 (by omega), i7]
  · rw [uoth 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 8 (by omega), i8]
  · rw [uoth 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 9 (by omega), i9]
  · rw [uoth 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 10 (by omega), i10]
  · rw [uoth 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 11 (by omega), i11]
  · rw [uoth 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 12 (by omega), i12]
  · rw [uoth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 14 (by omega), i14]
  · rw [uoth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 15 (by omega), i15]
  · rw [u17, hem, Nat.mul_comm (1 - _) g, Nat.mul_comm (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) S.se, hv_se]
  · rw [u18, hse', Nat.mul_comm (1 - _) g, Nat.mul_comm (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) S.se, hv_se]
  · rw [uoth 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs6ρ 19 (by omega),
      hs5ρ 19 (by omega), h4_19, hridx]
  · rw [uμ, hs6μ, hs5μ]; rfl
  · rw [ur, hs6r, hs5, hCr, hs4, hPr]
    have hs3r2 : m3cells (bw+S.ridx*F) (F*g) ⊆ s3.r := by
      rw [hs3, smRun_append, m2Z_run, m2W_run]
      intro z hz; right; simpa [a22, a23, hs1ρ] using hz
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact hs3r (hr1 (Or.inl (Or.inl hz)))
    · exact hs3r (hr1 (Or.inl (Or.inr hz)))
    · have h1 : (tk p S).ridx * F = S.ridx*F + F*g := by rw [hridx]; ring
      rw [h1] at hz
      rcases m3cells_add bw (S.ridx*F) (F*g) hz with hz | hz
      · exact hs3r (hr1 (Or.inr hz))
      · exact hs3r2 hz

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
# H2 / Q3, marg `bases` (M2): the main procedure runs `2*count` ticks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The initial letters: all ones on the `n` sites. -/
def m2Lam0 (n : ℕ) : ℕ → ℕ := fun k => if k < n then 1 else 0

theorem tkG_iter (p : TkP) (lam0 : ℕ → ℕ) (h4 : ∀ k, lam0 k ≤ 4) (hz : ∀ k, p.n ≤ k → lam0 k = 0) :
    ∀ j, TkG p ((tk p)^[j] (tkInit lam0))
  | 0 => by simpa using tkG_init p lam0 h4 hz
  | j+1 => by
    rw [Function.iterate_succ_apply']; exact tkG_step p _ (tkG_iter p lam0 h4 hz j)

theorem M2Inv_upd (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (S : TkS) (s : SlSt) (v : ℕ) :
    M2Inv μ0 r0 bw count n nG st ct F pt S { s with ρ := Function.update s.ρ 20 v } ↔
      M2Inv μ0 r0 bw count n nG st ct F pt S s := by
  simp [M2Inv, Function.update_apply]

theorem m2Mn_dest (b : ℕ) : ∀ a ∈ h2q3m2MnBody b, a.dest ≠ some 20 := by
  simp [h2q3m2MnBody, h2q3m2MnA, h2q3m2MnZ, h2q3m2MnW, h2q3m2MnP, h2q3m2MnC, h2q3m2MnV, h2q3m2MnU,
    List.forall_mem_append, List.forall_mem_cons, Sm.dest]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem m2Mn_init (b : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ)
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT) :
    M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n) (tkInit (m2Lam0 n))
      (smRun (m2E b) (h2q3m2MnPre b) (m3init [r0a, τ, bw] μ0 r0)) := by
  obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e17, e18, e19, eoth, eμ, er⟩ :=
    m2Pre_regs b (m3init [r0a, τ, bw] μ0 r0) r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H
  refine ⟨?_, e7, e8, e9, e10, e11, e12, e14, e15, e17, e18, e19, ?_, ?_⟩
  · rw [eoth 2 (by omega)]; rfl
  · rw [eμ]
    funext z
    simp only [m2put, m2Mem, tkInit, m2Lam0, m3init]
    by_cases h : bw + count*F ≤ z ∧ z < bw+count*F+n
    · simp [h]; omega
    · simp [h]
  · rw [er]
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl hz
    · exact Or.inr hz
    · simp [m3cells] at hz; simp [tkInit] at hz; omega

set_option maxHeartbeats 800000 in
theorem h2q3m2Mn_imeets (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ) (part : ℕ → ℕ)
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F (pT+τ*n) part)
    (hr : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], ((a : ℕ) : ℤ) ∈ r0)
    (hsp : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], a < lim.space)
    (hnn : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], 0 ≤ μ0 a)
    (hvB : max (max rd ra) (max (max dsc geo) (max (max count n) (max (max nG st) (max (max ct F) pT)))) ≤ B)
    (hrB : r0a+1 ≤ B ∧ rd+3 ≤ B ∧ dsc+3 ≤ B ∧ geo+4 ≤ B ∧ ra+5 ≤ B ∧ pT+τ*n ≤ B ∧ bw+count*F ≤ B)
    (hcB : 2*count+1 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P b d [(r0a : ℤ), (τ : ℤ), (bw : ℤ)] μ0 r0 (30*n+200 + (2*count*(700*(n+1)^2+30)+30))
      fun _ μ' r' => ∃ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[2*count] (tkInit (m2Lam0 n))) s ∧ μ' = s.μ ∧ s.r ⊆ r' := by
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hl4 : ∀ k, m2Lam0 n k ≤ 4 := fun k => by unfold m2Lam0; split_ifs <;> omega
  have hlz : ∀ k, (m2P μ0 st ct n nG F count part).n ≤ k → m2Lam0 n k = 0 := fun k hk => by
    unfold m2Lam0; rw [if_neg (by simp [m2P] at hk; omega)]
  have hstep : ∀ j < 2*count, ∀ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s →
      smOk (m2E b) lim P d B (h2q3m2MnBody b) s ∧ smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 ∧
      M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j+1] (tkInit (m2Lam0 n)))
        { smRun (m2E b) (h2q3m2MnBody b) s with ρ := Function.update (smRun (m2E b) (h2q3m2MnBody b) s).ρ 20 (j+1) } := by
    intro j hj s hs
    obtain ⟨ok, c, inv⟩ := m2_tick (lim := lim) (P := P) (d := d) (B := B) b hPs hCs hCt hVl hZ hRw hB hd μ0 r0 bw count n nG st ct F
      (pT+τ*n) part cfg (by omega) _ (tkG_iter _ _ hl4 hlz j) s hs
    refine ⟨ok, c, ?_⟩
    rw [M2Inv_upd, Function.iterate_succ_apply']; exact inv
  have hhi : ∀ j ≤ 2*count, ∀ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s →
      slRok s.ρ B (k 2 *' v 7) ∧ slEv s.ρ (k 2 *' v 7) = 2*count := by
    intro j hj s hs
    have i7 := hs.2.1
    simp [slRok, slEv, i7]; omega
  have hn2 : ((2*count : ℕ) : ℤ) ≤ lim.word := by
    have : ((2*count : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega)
    linarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) (lim := lim) (m2E b) (p := b) hB (h2q3m2MnPre b) []
    (h2q3m2MnBody b) 20 (k 2 *' v 7) (2*count) [r0a, τ, bw] μ0 r0 hMn
    (fun j s => M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s)
    (30*n+200) (700*(n+1)^2) 0
    (m2Pre_ok b hFl hB (by omega) _ r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H hr hsp hnn hvB hrB
      cfg.space cfg.spB cfg.B5 hn)
    (m2Pre_cost b _ r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H)
    (by rw [M2Inv_upd]; simpa using m2Mn_init b μ0 r0 r0a τ bw rd ra dsc geo count n nG st ct F pT H)
    (m2Mn_dest b) hstep hhi (fun s _ => ⟨by simp [smOk], by simp [smCost]⟩) hn2
  refine hI.mono ?_ ?_
  · simp [Expr.cost]; nlinarith [Nat.zero_le count]
  · rintro ret μ' r' ⟨s, hs, _, h2, h3⟩
    exact ⟨_, hs, h2, h3⟩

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
# H2 / Q3, marg `bases` (M2): the odometer sequence of the ranked bases and the final rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

section

variable {I G : Type*} [Fintype I] [LinearOrder I] {n : ℕ} (sites : G → Finset I) (cap : G → ℕ)
  [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]

/-- The number of capped bases. -/
abbrev m2Cnt : ℕ := ∑ code : Fin (2^(Fintype.card I)), alignedMaskBlockSize sites cap code

/-- The letter array of the base of rank `r`. -/
def m2Seq (e : I ≃ Fin n) (r : ℕ) : ℕ → ℕ :=
  if h : r < m2Cnt sites cap then
    h2q3m2LamOf e ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm ⟨r, h⟩).val
  else m2Lam0 n

theorem m2Seq_rank (e : I ≃ Fin n) (β : {base // AlignedBaseWithinCaps sites cap base}) :
    m2Seq sites cap e (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val =
      h2q3m2LamOf e β.val := by
  unfold m2Seq
  rw [dif_pos (Fin.is_lt _)]
  simp

theorem m2Seq_bounds (e : I ≃ Fin n) (r : ℕ) : ∀ k, m2Seq sites cap e r k ≤ 4 := by
  intro k
  unfold m2Seq
  split_ifs
  · exact (h2q3m2_arr_base e _).1 k
  · unfold m2Lam0; split_ifs <;> omega

theorem m2Seq_next (e : I ≃ Fin n) (he : StrictMono e) (hn : Fintype.card I = n)
    (V : (ℕ → ℕ) → Bool) (hV : ∀ lam, V lam = decide (h2q3m2Val e sites cap lam)) (r : ℕ)
    (hr : r + 1 < m2Cnt sites cap) :
    (if (h2q3m2PosInc (m2Seq sites cap e r) 0 n).2 then
        h2q3m2Search n V (2^n) (h2q3m2PosInc (m2Seq sites cap e r) 0 n).1
      else ((h2q3m2PosInc (m2Seq sites cap e r) 0 n).1, true)) = (m2Seq sites cap e (r+1), true) := by
  have hr0 : r < m2Cnt sites cap := by omega
  set rk := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl with hrk
  set β := rk.symm ⟨r, hr0⟩ with hβ
  have hrb : (rk β).val = r := by simp [hβ]
  obtain ⟨β', h1, h2⟩ := h2q3m2_next_spec sites cap e he hn β (by rw [hrb]; exact hr)
  have hs : m2Seq sites cap e r = h2q3m2LamOf e β.val := by
    rw [← hrb]; exact m2Seq_rank sites cap e β
  have hs' : m2Seq sites cap e (r+1) = h2q3m2LamOf e β'.val := by
    rw [← m2Seq_rank sites cap e β', h2, hrb]
  have hVf : V = fun l => decide (h2q3m2Val e sites cap l) := funext hV
  rw [hs, hs', hVf]
  unfold h2q3m2Next at h1
  exact h1

theorem m2Seq_zero (e : I ≃ Fin n) (he : StrictMono e) : m2Seq sites cap e 0 = m2Lam0 n := by
  obtain ⟨β, h1, h2⟩ := h2q3m2_init sites cap e he
  have := m2Seq_rank sites cap e β
  rw [h2] at this
  rw [this, h1]; rfl

theorem m2Cnt_pos (e : I ≃ Fin n) (he : StrictMono e) : 1 ≤ m2Cnt sites cap := by
  obtain ⟨β, h1, h2⟩ := h2q3m2_init sites cap e he
  have := (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).isLt
  unfold m2Cnt; omega

theorem m2Cnt_ge (hn : Fintype.card I = n) : 2^n ≤ m2Cnt sites cap := by
  rw [← hn]; exact alignedMaskScan_le_blocks sites cap

theorem m2Cnt_le : m2Cnt sites cap ≤ 5^(Fintype.card I) := by
  have h := Fintype.card_congr (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl)
  simp only [Fintype.card_fin] at h
  have h2 : Fintype.card {base // AlignedBaseWithinCaps sites cap base} ≤
      Fintype.card (I → Option (Bool × Bool)) := Fintype.card_subtype_le _
  simp at h2
  unfold m2Cnt; rw [← h]; simpa using h2

end

section

variable (p : TkP)

theorem tk_ridx_stable (hc : p.count ≤ s.ridx) : (tk p s).ridx = s.ridx := by
  have : p.g s = 0 := by simp [TkP.g]; omega
  simp [tk, this]

theorem tk_iter_ridx (t : ℕ) : ∀ s : TkS, p.count ≤ s.ridx → ((tk p)^[t] s).ridx = s.ridx := by
  induction t with
  | zero => intro s _; rfl
  | succ t ih =>
    intro s h
    rw [Function.iterate_succ_apply, ih _ (by rw [tk_ridx_stable p h]; exact h), tk_ridx_stable p h]

theorem tk_final_ridx (seq : ℕ → ℕ → ℕ)
    (h4 : ∀ r < p.count, ∀ k, seq r k ≤ 4)
    (hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (seq r) 0 p.n).2 then h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (seq r) 0 p.n).1
        else ((h2q3m2PosInc (seq r) 0 p.n).1, true)) = (seq (r+1), true))
    (hc0 : h2q3m2Code (seq 0) 0 p.n = 0) (hc : 1 ≤ p.count) (T : ℕ) (hT : 2*p.count ≤ T)
    (h2n : 2^p.n ≤ p.count) :
    ((tk p)^[T] (tkInit (seq 0))).ridx = p.count := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := tk_sim p seq h4 hnext hc0 hc (p.count-1) (by omega)
  set s := (tk p)^[(p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n] (tkInit (seq 0)) with hs
  have hcl := h2q3m2_code_lt (seq (p.count-1)) p.n 0
  have te := tk_emit p s i2 i3 (by omega)
  rw [i1] at te
  have hT' : (p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1 ≤ T := by omega
  obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le hT'
  have e : T = t' + ((p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_succ_apply', ← hs]
  have hr1 : (tk p s).ridx = p.count := by rw [te]; simp only [i4]; omega
  rw [tk_iter_ridx p t' _ (by omega), hr1]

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
# H2 / Q3, marg `bases` (M2): the machine's validity test is the abstract one
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

theorem m2_cnt_eq {I : Type*} [Fintype I] {n : ℕ} (e : I ≃ Fin n) (S : Finset I) (lam : ℕ → ℕ)
    (sv : ℕ → ℕ) (hsv : ∀ x, sv (e x).val = if x ∈ S then 1 else 0) :
    h2q3m2Cnt lam sv n = (S.filter (fun x => lam (e x).val = 0)).card := by
  unfold h2q3m2Cnt
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun k => if lam k = 0 then sv k else 0) n,
    ← Equiv.sum_comp e (fun k => if lam k = 0 then sv k else 0), ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ S), (if lam (e x).val = 0 then sv (e x).val else 0) =
      ∑ x ∈ S, (if lam (e x).val = 0 then 1 else 0) := by
    have : Finset.univ.filter (· ∈ S) = S := by ext x; simp
    rw [this]
    exact Finset.sum_congr rfl fun x hx => by rw [hsv x, if_pos hx]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ S), (if lam (e x).val = 0 then sv (e x).val else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hx' : x ∉ S := (Finset.mem_filter.mp hx).2
      rw [hsv x, if_neg hx']; simp
  rw [h1, h2, add_zero]

theorem m2_V_bridge {I G : Type*} [Fintype I] [LinearOrder I] {n nG : ℕ} (e : I ≃ Fin n)
    (sites : G → Finset I) (cap : G → ℕ) (eG : G ≃ Fin nG) (μ : ℕ → ℤ) (st ct : ℕ)
    (hs : ∀ g i, μ (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ (ct + (eG g).val) = (cap g : ℤ)) (lam : ℕ → ℕ) :
    (∀ g' < nG, h2q3m2Cnt lam (h2q3m2SvRow μ st n g') n ≤ h2q3m2CapM μ ct g') ↔
      h2q3m2Val e sites cap lam := by
  constructor
  · intro h g
    have := h (eG g).val (eG g).isLt
    rw [m2_cnt_eq e (sites g) lam _ (fun x => by
      simp only [h2q3m2SvRow]; rw [hs g x]; split_ifs <;> simp)] at this
    simpa [h2q3m2CapM, hc g] using this
  · intro h g' hg'
    obtain ⟨g, hg⟩ := eG.surjective ⟨g', hg'⟩
    have hg2 : (eG g).val = g' := by rw [hg]
    rw [← hg2]
    have := h g
    rw [← m2_cnt_eq e (sites g) lam (h2q3m2SvRow μ st n (eG g).val) (fun x => by
      simp only [h2q3m2SvRow]; rw [hs g x]; split_ifs <;> simp)] at this
    simpa [h2q3m2CapM, hc g] using this

theorem m2_V_decide {I G : Type*} [Fintype I] [LinearOrder I] {n nG : ℕ} (e : I ≃ Fin n)
    (sites : G → Finset I) (cap : G → ℕ) (eG : G ≃ Fin nG) (μ : ℕ → ℤ) (st ct : ℕ)
    (hs : ∀ g i, μ (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ (ct + (eG g).val) = (cap g : ℤ)) (lam : ℕ → ℕ) :
    decide (∀ g' < nG, h2q3m2Cnt lam (h2q3m2SvRow μ st n g') n ≤ h2q3m2CapM μ ct g') =
      decide (h2q3m2Val e sites cap lam) :=
  decide_eq_decide.2 (m2_V_bridge e sites cap eG μ st ct hs hc lam)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the accumulation scan is the base-5 Horner sum of a unit's letters
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The Horner fold of a list of indices. -/
def m2Horner (lam : ℕ → ℕ) (l : List ℕ) : ℕ := l.foldr (fun i acc => lam i + 5*acc) 0

theorem m2RwIt_horner (part lam : ℕ → ℕ) (n f : ℕ) : ∀ j, j ≤ n →
    h2q3m2RwIt part lam n j f = m2Horner lam ((List.range' (n-j) j).filter (fun i => part i = f))
  | 0, _ => by simp [h2q3m2RwIt, m2Horner]
  | j+1, hj => by
    have ih := m2RwIt_horner part lam n f j (by omega)
    have hr : List.range' (n-(j+1)) (j+1) = (n-1-j) :: List.range' (n-j) j := by
      rw [List.range'_succ, show n-(j+1)+1 = n-j by omega, show n-1-j = n-(j+1) by omega]
    simp only [h2q3m2RwIt, Function.update_apply, hr, List.filter_cons]
    by_cases h : f = part (n-1-j)
    · subst h
      simp only [ite_true, decide_true, m2Horner, List.foldr_cons]
      have ih' : h2q3m2RwIt part lam n j (part (n-1-j)) = m2Horner lam (List.filter (fun i => decide (part i = part (n-1-j))) (List.range' (n-j) j)) := ih
      rw [ih']; unfold m2Horner; omega
    · have h' : ¬ part (n-1-j) = f := fun e => h e.symm
      simp only [h, ite_false, h', decide_false, Bool.false_eq_true]
      rw [ih]

theorem m2Horner_eq (lam : ℕ → ℕ) : ∀ (l : List ℕ),
    m2Horner lam l = ∑ j : Fin l.length, lam (l[j.val]) * 5^j.val
  | [] => by simp [m2Horner]
  | a :: l => by
    show m2Horner lam (a :: l) = ∑ j : Fin (l.length+1), _
    rw [Fin.sum_univ_succ]
    have ih := m2Horner_eq lam l
    simp only [m2Horner, List.foldr_cons] at ih ⊢
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

theorem m2Horner_code (lam : ℕ → ℕ) (l : List ℕ) (nf : ℕ) (hl : l.length = nf) (c : Fin nf → ℕ)
    (hc : ∀ j : Fin nf, ∃ i, l[j.val]? = some i ∧ c j = lam i) :
    m2Horner lam l = ∑ j : Fin nf, c j * 5^j.val := by
  subst hl
  rw [m2Horner_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i, hi, hcj⟩ := hc j
  rw [hcj]
  have : l[j.val] = i := by simpa [List.getElem?_eq_getElem j.isLt] using hi
  rw [this]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the core assembly in abstract form

The main procedure writes `RwIt part (seq r) n n f` at `bw + r*F + f` for the base of rank `r`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

theorem m2_cost_le (n count : ℕ) :
    30*n+200 + (2*count*(700*(n+1)^2+30)+30) ≤ 2000*((count+1)*(n+1)^2) := by
  have h1 : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : n ≤ (n+1)^2 := by nlinarith
  have h3 : count ≤ count*(n+1)^2 := by nlinarith
  nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxHeartbeats 800000 in
theorem m2_core {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    {n nG : ℕ} (e : I ≃ Fin n) (he : StrictMono e) (hcard : Fintype.card I = n) (eG : G ≃ Fin nG)
    (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (r0a τ bw rd ra dsc geo count st ct F pT : ℕ) (part : ℕ → ℕ)
    (hcnt : count = m2Cnt sites cap)
    (hs : ∀ g i, μ0 (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ0 (ct + (eG g).val) = (cap g : ℤ))
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F (pT+τ*n) part)
    (hr : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], ((a : ℕ) : ℤ) ∈ r0)
    (hsp : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], a < lim.space)
    (hnn : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], 0 ≤ μ0 a)
    (hvB : max (max rd ra) (max (max dsc geo) (max (max count n) (max (max nG st) (max (max ct F) pT)))) ≤ B)
    (hrB : r0a+1 ≤ B ∧ rd+3 ≤ B ∧ dsc+3 ≤ B ∧ geo+4 ≤ B ∧ ra+5 ≤ B ∧ pT+τ*n ≤ B ∧ bw+count*F ≤ B)
    (hcB : 2*count+1 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P b d [(r0a : ℤ), (τ : ℤ), (bw : ℤ)] μ0 r0 (2000*((count+1)*(n+1)^2))
      fun _ μ' r' => SameOutside μ0 μ' bw (count*F+n) ∧ r0 ⊆ r' ∧
        H2Q3SIn r' 0 (bw+count*F) bw (count*F) ∧
        ∀ r < count, ∀ f < F, μ' (bw+r*F+f) = (h2q3m2RwIt part (m2Seq sites cap e r) n n f : ℤ) := by
  have hI := h2q3m2Mn_imeets (lim := lim) (P := P) (d := d) (B := B) b hMn hPs hCs hCt hVl hZ hRw hFl hB hd μ0 r0
    r0a τ bw rd ra dsc geo count n nG st ct F pT part H cfg hr hsp hnn hvB hrB hcB hn
  refine hI.mono (m2_cost_le n count) ?_
  rintro ret μ' r' ⟨s, hinv, rfl, hsr⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmem, hsub⟩ := hinv
  set p := m2P μ0 st ct n nG F count part with hp
  set S := (tk p)^[2*count] (tkInit (m2Lam0 n)) with hS
  have hV : ∀ lam, p.V lam = decide (h2q3m2Val e sites cap lam) := fun lam =>
    m2_V_decide e sites cap eG μ0 st ct hs hc lam
  have hc1 : 1 ≤ p.count := by simp only [hp, m2P]; exact cfg.count1
  have h0 : m2Seq sites cap e 0 = m2Lam0 n := m2Seq_zero sites cap e he
  have hpc : p.count = m2Cnt sites cap := by simp [hp, m2P, hcnt]
  have h4 : ∀ r < p.count, ∀ k, m2Seq sites cap e r k ≤ 4 := fun r _ k => m2Seq_bounds sites cap e r k
  have hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).2 then
        h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).1
        else ((h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).1, true)) = (m2Seq sites cap e (r+1), true) := by
    intro r hr'
    rw [hpc] at hr'
    have := m2Seq_next sites cap e he hcard p.V hV r hr'
    simpa [hp, m2P] using this
  have hc0 : h2q3m2Code (m2Seq sites cap e 0) 0 p.n = 0 := by
    rw [h0]
    rw [h2q3m2_code_sum_range]
    exact Finset.sum_eq_zero fun t ht => by
      have h' : t < n := Finset.mem_range.mp ht
      simp [m2Lam0, h']
  have h2n : 2^p.n ≤ p.count := by
    rw [hpc]; simp only [hp, m2P]; rw [← hcard]; exact m2Cnt_ge sites cap rfl
  have hrows := tk_final p (m2Seq sites cap e) h4 hnext hc0 hc1 h2n (2*count) (by simp [hp, m2P])
  have hridx := tk_final_ridx p (m2Seq sites cap e) h4 hnext hc0 hc1 (2*count) (by simp [hp, m2P]) h2n
  rw [h0] at hrows hridx
  have hrc : S.ridx = count := by rw [hS]; simpa [hp, m2P] using hridx
  rw [hmem]
  refine ⟨?_, fun z hz => hsr (hsub (Or.inl (Or.inl hz))), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · intro y hy
    simp only [m2Mem]
    rw [if_neg, if_neg]
    · intro h
      have : S.ridx ≤ count := hrc.le
      have := Nat.mul_le_mul_right F this
      rcases hy with hy | hy <;> omega
    · rcases hy with hy | hy <;> omega
  · intro i hi0 hi
    apply hsr
    apply hsub
    right
    simp only [m3cells, Set.mem_ofPred_eq, hrc]
    omega
  · intro r hr' f hf
    simp only [m2Mem]
    have hlt : bw+r*F+f < bw+count*F := by nlinarith
    rw [if_neg (by omega), if_pos ⟨by omega, by rw [hrc]; omega⟩]
    have := hrows r hr' f hf
    have e1 : bw+r*F+f-bw = r*F+f := by omega
    rw [e1]
    simp only [hp, m2P] at this
    rw [hS]; exact_mod_cast this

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
# H2 / Q3, marg `bases` (M2): unpacking the dictionary descriptor and the geometry tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m2_dense_mem {live : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan live a l) {i : ℕ} (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by omega) (by exact_mod_cast hi)
  simpa using this

theorem m2_cells_sub {live : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan live a l) :
    m3cells a l ⊆ live := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  have := h (z - a) (by omega) (by omega)
  simpa using this

theorem m2_cells_sub' {live : Set ℤ} {a l a' l' : ℕ} (h : oracleLightDenseSpan live a l)
    (h1 : a ≤ a') (h2 : a'+l' ≤ a+l) : m3cells a' l' ⊆ live := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  have := h (z - a) (by omega) (by omega)
  simpa using this

theorem m2_dn_unpack {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ) (live : Set ℤ) (dsc fr : ℕ)
    (h : H2ADictNat D e mem live dsc fr) :
    ∃ (nG st ct : ℕ) (eG : D.SG ≃ Fin nG),
      mem dsc = (h2QSites x hp : ℕ) ∧ mem (dsc+1) = nG ∧ mem (dsc+2) = st ∧ mem (dsc+3) = ct ∧
      oracleLightDenseSpan live dsc 9 ∧ dsc+9 ≤ fr ∧
      (letI := D.ord; StrictMono e) ∧
      (letI := D.ord; ∀ g i, mem (st+(eG g).val*h2QSites x hp+(e i).val) = if i ∈ D.sites g then 1 else 0) ∧
      (∀ g, mem (ct+(eG g).val) = (D.cap g : ℤ)) ∧
      st+nG*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live st (nG*h2QSites x hp) ∧
      ct+nG ≤ fr ∧ oracleLightDenseSpan live ct nG ∧ nG ≤ h2QSites x hp+1 := by
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hseg, hd9, hf9, hmono, -, hsite, hcap,
    -, -, -, hst, hsd, hct, hcd, -, -, -, -, -, -, -, -, hnG, -⟩ := h
  refine ⟨nG, siteTab, capTab, eG, ?_, ?_, ?_, ?_, hd9, hf9, hmono, hsite, hcap, hst, hsd, hct, hcd, hnG⟩
  · simpa using hseg 0 (by simp)
  · simpa using hseg 1 (by simp)
  · simpa using hseg 2 (by simp)
  · simpa using hseg 3 (by simp)

theorem m2_gm_unpack {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (live : Set ℤ) (geo fr : ℕ) (h : H2MGeomAt G e mem live geo fr) :
    ∃ pT : ℕ, mem geo = F ∧ mem (geo+4) = pT ∧ oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ fr ∧
      (∀ (τ : Fin T) (i : Fin (h2QSites x hp)), ∃ f : Fin F,
        mem (pT+τ.val*h2QSites x hp+i.val) = (f.val : ℤ)) ∧
      pT+T*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live pT (T*h2QSites x hp) ∧
      (∀ (τ : Fin T) (f : Fin F),
      (h2MUnitSites (h2QSites x hp) (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val).length =
        ((G.fam τ).U f).n ∧
      ∀ j : Fin ((G.fam τ).U f).n, ∃ i : Fin (h2QSites x hp),
        (h2MUnitSites (h2QSites x hp) (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val)[j.val]? =
          some i.val ∧
        (∀ w, G.qword τ w f j = w (e.symm i)) ∧ ∀ β, G.bw τ β f j = β.val (e.symm i)) := by
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hseg, hd7, hf7, -, hpart, hunit, -, -, hpt, hptd, -⟩ := h
  refine ⟨partTab, ?_, ?_, hd7, hf7, hpart, hpt, hptd, hunit⟩
  · simpa using hseg 0 (by simp)
  · simpa using hseg 4 (by simp)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): decoding the record, and the spec of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

open Classical

noncomputable section

theorem m2_unit_list (n f : ℕ) (row : ℕ → ℤ) (part : ℕ → ℕ) (hpart : ∀ k < n, row k = (part k : ℤ)) :
    (List.range' 0 n).filter (fun i => decide (part i = f)) = h2MUnitSites n row f := by
  unfold h2MUnitSites
  rw [← List.range_eq_range']
  refine List.filter_congr fun i hi => ?_
  have := hpart i (List.mem_range.mp hi)
  simp [this]

/-- The word code of a base is the Horner sum the machine computes. -/
theorem m2_code_eq (n nf f : ℕ) (row : ℕ → ℤ) (part : ℕ → ℕ) (hpart : ∀ k < n, row k = (part k : ℤ))
    (lam : ℕ → ℕ) (c : Fin nf → ℕ) (hl : (h2MUnitSites n row f).length = nf)
    (hc : ∀ j : Fin nf, ∃ i, (h2MUnitSites n row f)[j.val]? = some i ∧ c j = lam i) :
    h2q3m2RwIt part lam n n f = ∑ j : Fin nf, c j * 5^j.val := by
  rw [m2RwIt_horner part lam n f n le_rfl, Nat.sub_self, m2_unit_list n f row part hpart]
  exact m2Horner_code lam _ nf hl c hc

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the specification of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

open Classical

noncomputable section

set_option maxHeartbeats 1600000 in
theorem m2_bases_meets (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (P : Program) (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl) (A : H2Q3MAddr) (hA : A.bases = b) :
    H2Q3MBasesSpec C Q Nb M ε ps 2000 A P := by
  intro lim d x _ hp o mem live τ bw henv std hd hfr hsp hw
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := henv
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, hgcap, -, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨nG, st, ct, eG, c6, c7, c8, c9, hd9, hf9, hmono, hs, hc, hst, hsd, hct, hcd, hnG⟩ :=
    m2_dn_unpack o.D e mem live dsc o.rd hDN
  obtain ⟨pT, c10, c11, hd7, hf7, hpart, hpt, hptd, hunit⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c3 : mem (o.rd+2) = (dsc : ℤ) := by simpa using hsegr 2 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5 : mem (ra+5) = (o.D.count : ℤ) := by simpa using hsegA 5 (by simp)
  subst hA
  letI := o.D.fin
  letI := o.D.ord
  have hcnt : o.D.count = m2Cnt o.D.sites o.D.cap := rfl
  have hcard : Fintype.card o.D.I = h2QSites x hp := by simpa using Fintype.card_congr e
  have hcnt1 : 1 ≤ o.D.count := by rw [hcnt]; exact m2Cnt_pos _ _ e hmono
  have hcle : o.D.count ≤ 5^(h2QSites x hp) := by
    rw [hcnt]; have := m2Cnt_le o.D.sites o.D.cap; rwa [hcard] at this
  have hF : o.F ≤ h2QSites x hp := hgcap.1
  have hcF : o.D.count ≤ o.D.count*o.F := Nat.le_mul_of_pos_right _ hF0
  have hτn : τ.val*h2QSites x hp + h2QSites x hp ≤ o.T*h2QSites x hp := by
    have := Nat.mul_le_mul_right (h2QSites x hp) (Nat.succ_le_of_lt τ.isLt)
    rw [Nat.succ_mul] at this; exact this
  have hBe : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg (by linarith [std.const_le])
  have h100 : (100:ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact std.const_le
  have h5 : 5^(h2QSites x hp+1) ≤ lim.word.toNat := by
    have : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact hw
    exact_mod_cast this
  have hspB : lim.space ≤ lim.word.toNat := by
    have : (lim.space : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact std.space_le
    exact_mod_cast this
  have h5n : 5^(h2QSites x hp) ≤ lim.word.toNat :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) h5
  have h5pos : 1 ≤ 5^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
  have h5s : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
  have hpartP : ∀ k < h2QSites x hp, mem (pT+τ.val*h2QSites x hp+k) =
      (((mem (pT+τ.val*h2QSites x hp+k)).toNat : ℕ) : ℤ) ∧ (mem (pT+τ.val*h2QSites x hp+k)).toNat < o.F := by
    intro k hk
    obtain ⟨f, hf⟩ := hpart τ ⟨k, hk⟩
    simp only at hf
    rw [hf]
    simp
  have hsitesP : ∀ g < nG, ∀ k < h2QSites x hp, 0 ≤ mem (st+g*h2QSites x hp+k) ∧
      mem (st+g*h2QSites x hp+k) ≤ 1 := by
    intro g hg k hk
    have := hs (eG.symm ⟨g, hg⟩) (e.symm ⟨k, hk⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; split_ifs <;> simp
  have hcapsP : ∀ g < nG, 0 ≤ mem (ct+g) := by
    intro g hg
    have := hc (eG.symm ⟨g, hg⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; positivity
  have lp : m3cells (pT+τ.val*h2QSites x hp) (h2QSites x hp) ⊆ live :=
    m2_cells_sub' (a := pT) (l := o.T*h2QSites x hp) (by simpa only [Nat.cast_mul] using hptd) (by omega) (by omega)
  have ls : m3cells st (nG*h2QSites x hp) ⊆ live := m2_cells_sub (a := st) (l := nG*h2QSites x hp) (by simpa only [Nat.cast_mul] using hsd)
  have lc : m3cells ct nG ⊆ live := m2_cells_sub hcd
  have cfg : M2Cfg lim lim.word.toNat mem live bw o.D.count (h2QSites x hp) nG st ct o.F
      (pT+τ.val*h2QSites x hp) (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat) :=
    ⟨hsp.trans' (by omega), hspB, by omega, h5n, hF, hnG, hcnt1, hpartP, hsitesP, hcapsP, lp, ls, lc,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  have H : M2Hdr mem o.r₀ o.rd ra dsc geo o.D.count (h2QSites x hp) nG st ct o.F pT :=
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
  have hr : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      ((a : ℕ) : ℤ) ∈ live := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2_dense_mem (l := 11) hd11 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 2) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 3) (by norm_num)
    · exact m2_dense_mem (l := 6) hdA (i := 5) (by norm_num)
    · simpa using m2_dense_mem (l := 9) hd9 (i := 0) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 2) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 3) (by norm_num)
    · simpa using m2_dense_mem (l := 7) hd7 (i := 0) (by norm_num)
    · exact m2_dense_mem (l := 7) hd7 (i := 4) (by norm_num)
  have hsp' : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      a < lim.space := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hnn : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      0 ≤ mem a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]; positivity)
  have hvB : max (max o.rd ra) (max (max dsc geo) (max (max o.D.count (h2QSites x hp))
      (max (max nG st) (max (max ct o.F) pT)))) ≤ lim.word.toNat := by omega
  have hrB : o.r₀+1 ≤ lim.word.toNat ∧ o.rd+3 ≤ lim.word.toNat ∧ dsc+3 ≤ lim.word.toNat ∧
      geo+4 ≤ lim.word.toNat ∧ ra+5 ≤ lim.word.toNat ∧ pT+τ.val*h2QSites x hp ≤ lim.word.toNat ∧
      bw+o.D.count*o.F ≤ lim.word.toNat := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hcB : 2*o.D.count+1 ≤ lim.word.toNat := by omega
  have hnw : ((h2QSites x hp : ℕ) : ℤ) ≤ lim.word := by
    have : (lim.space : ℤ) ≤ lim.word := std.space_le
    omega
  have hBle : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := hBe.le
  have hd' : d+1 < lim.depth := by omega
  have hcore := m2_core (lim := lim) (P := P) (d := d) (B := lim.word.toNat) o.D.sites o.D.cap e hmono hcard eG
    A.bases hMn hPs hCs hCt hVl hZ hRw hFl hBle hd' mem live o.r₀ τ.val bw o.rd ra dsc geo o.D.count st ct o.F pT
    (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat) hcnt hs hc H cfg hr hsp' hnn hvB hrB hcB hnw
  refine hcore.mono le_rfl ?_
  rintro ret μ' r' ⟨hso, hlr, hIn, hrows⟩
  refine ⟨hso, hlr, hIn, ?_⟩
  intro β f
  have hrk := hrows (o.D.rank β).val (o.D.rank β).isLt f.val f.isLt
  rw [hrk]
  have hq : m2Seq o.D.sites o.D.cap e (o.D.rank β).val = h2q3m2LamOf e β.val := m2Seq_rank _ _ e β
  rw [hq]
  obtain ⟨hlen, hj⟩ := hunit τ f
  have hc' : ∀ j : Fin ((o.G.fam τ).U f).n, ∃ i, (h2MUnitSites (h2QSites x hp)
      (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val)[j.val]? = some i ∧
      h2QLetter (o.G.bw τ β f j) = h2q3m2LamOf e β.val i := by
    intro j
    obtain ⟨i, hi, -, hb⟩ := hj j
    refine ⟨i.val, hi, ?_⟩
    rw [hb β]
    have := h2q3m2_lamOf_e e β.val (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  have key := m2_code_eq (h2QSites x hp) ((o.G.fam τ).U f).n f.val
    (fun i => mem (pT+τ.val*h2QSites x hp+i)) (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat)
    (fun k hk => (hpartP k hk).1) (h2q3m2LamOf e β.val) (fun j => h2QLetter (o.G.bw τ β f j)) hlen hc'
  rw [key]
  unfold h2Q3WordCode
  rfl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the part and `h2Q3M_m2_bases_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The procedure with its callees at `b+1..b+7`; the constant is `2000`. -/
def h2q3m2Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3MPart 1 (fun A _ => A.bases) (fun _ _ => True) (H2Q3MBasesSpec C Q Nb M ε ps 2000) where
  lib A := [h2q3m2Mn A.bases, h2q3m2Ps, h2q3m2Cs, h2q3m2Ct, h2q3m2Vl (A.bases+3), h2q3m3Zero,
    h2q3m2Rw, h2q3m2Fl]
  len := 8
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.bases = base := by simpa using hown 0
    subst hA
    exact m2_bases_meets C Q Nb M ε ps P A.bases (by simpa using hinst 0 (by simp))
      (by simpa using hinst 1 (by simp)) (by simpa using hinst 2 (by simp))
      (by simpa using hinst 3 (by simp)) (by simpa using hinst 4 (by simp))
      (by simpa using hinst 5 (by simp)) (by simpa using hinst 6 (by simp))
      (by simpa using hinst 7 (by simp)) A rfl

/-- (M2, M) -/
theorem h2Q3M_m2_bases_done : stub_pi% @h2Q3M_m2_bases.stmt := fun C Q Nb M ε ps =>
  ⟨2000, ⟨h2q3m2Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: the digit search loop of `dec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The largest `t < b` with `t·pwv ≤ rem` (registers `1 b, 5 rem, 8 pwv, 9 dig, 10 t`). -/
def h2q3m5DecIn : Stmt :=
  Stmt.for 10 (v 1) (.ite (v 15 <' v 10 *' v 8) .skip (.set 9 (v 10)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_decIn_iends {σ : State} {r : Set ℤ} {b rem pwv : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = b) (l5 : σ.loc 15 = rem) (l8 : σ.loc 8 = pwv) (l9 : σ.loc 9 = 0)
    (hp : 0 < pwv) (hrem : rem < b*pwv) (hbw : ((b*pwv : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m5DecIn σ r (30*b+30) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → σ'.loc x = σ.loc x) ∧ σ'.loc 9 = ((rem / pwv : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hq : rem / pwv < b := by
    rw [Nat.div_lt_iff_lt_mul hp]; linarith
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → σ1.loc x = σ.loc x) ∧
      σ1.loc 9 = ((min (j-1) (rem / pwv) : ℕ) : ℤ) ∧ σ1.mem = σ.mem ∧ r1 = r) b 20 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h9 h10 => by simp [Function.update_apply, h10], ?_, rfl, rfl⟩
    simp [l9]
  · rintro j σ1 r1 hj hl10 ⟨hloc, h9, hm, hr⟩
    have a5 : σ1.loc 15 = rem := by rw [hloc 15 (by omega) (by omega)]; exact l5
    have a8 : σ1.loc 8 = pwv := by rw [hloc 8 (by omega) (by omega)]; exact l8
    have hjw : ((j*pwv : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.mul_le_mul_right pwv hj.le) hbw
    have hjw' : (j : ℤ) * pwv ≤ lim.word := by exact_mod_cast hjw
    have hrw : (rem : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hrem.le) hbw
    have hjj : (j : ℤ) ≤ lim.word := by
      have : j ≤ j*pwv := Nat.le_mul_of_pos_right j hp
      exact le_trans (by exact_mod_cast this) hjw
    have hfin : ∀ y : ℕ, σ1.loc 9 = ((y : ℕ) : ℤ) → σ1.loc 9 = ((y : ℕ) : ℤ) := fun _ h => h
    refine IEnds.ite (by m5s [a5, a8, hl10, hjw'])
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · simp [Cond.Holds, Expr.val, Op.eval, a5, a8, hl10] at hc
      have : rem / pwv < j := by rw [Nat.div_lt_iff_lt_mul hp]; exact_mod_cast hc
      have e : min (j+1-1) (rem/pwv) = min (j-1) (rem/pwv) := by omega
      refine IEnds.skip ⟨hl10, fun x h9' h10' => ?_, ?_, hm, hr⟩
      · simp [Function.update_apply, h10', hloc x h9' h10']
      · simp only [Function.update_apply]; rw [if_neg (by omega), h9, e]
    · simp [Cond.Holds, Expr.val, Op.eval, a5, a8, hl10] at hc
      have : j ≤ rem / pwv := by rw [Nat.le_div_iff_mul_le hp]; exact_mod_cast hc
      have e : min (j+1-1) (rem/pwv) = j := by omega
      refine h2q3m5_lastSet ?_ ?_ (by simp [Expr.cost]) ?_
      · simp [Expr.Safe] <;> omega
      · simp [OracleNativeExpressionReads]
      · refine ⟨by simp [Function.update_apply, hl10], fun x h9' h10' => ?_, ?_, hm, hr⟩
        · simp [Function.update_apply, h10', h9', hloc x h9' h10']
        · rw [e]; simp [Function.update_apply, Expr.val, hl10]
  · intro σ1 r1 hl10 ⟨hloc, h9, hm, hr⟩
    exact ⟨hloc, by rw [h9, show min (b-1) (rem/pwv) = rem/pwv by omega], hm, hr⟩
  · intro j σ1 r1 hj hl10 ⟨hloc, h9, hm, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega)).trans l1, trivial⟩
  · exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_right b hp) hbw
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
# H2 / Q3, digit library: one round of `dec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Round `i` of `dec`: the digit of weight `pw[n-1-i]` (registers `5 rem, 6 i, 7 idx, 8 pwv,
9 dig, 10 t, 11 acc, 12 tmp`; frame `[x, b, n, pw, out]`). -/
def h2q3m5DecRound : Stmt :=
  .set 7 (v 2 -' k 1 -' v 6) ;; .set 8 (M (v 3 +' v 7)) ;; .set 13 (M (v 3 +' v 6)) ;; .set 9 (k 0) ;;
  h2q3m5DecIn ;;
  .set 14 (M (v 5 +' v 9)) ;;
  .set 15 (v 15 -' v 9 *' v 8) ;;
  .store (v 4 +' v 7) (v 9) ;;
  .set 12 (v 9 *' v 8) ;;
  .store (v 4 +' v 2 +' v 2 +' v 7) (v 12) ;;
  .set 11 (v 11 +' v 14 *' v 13) ;;
  .ite (v 9 <' k 1) (.store (v 4 +' v 2 +' v 7) (k 0)) (.store (v 4 +' v 2 +' v 7) (k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 3000000 in
theorem h2q3m5_decCore {σ : State} {r : Set ℤ} {b n pw out i acc idx W V R D R' perm PD : ℕ}
    (hS : Std lim)
    (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = n) (l3 : σ.loc 3 = pw)
    (l4 : σ.loc 4 = out) (l6 : σ.loc 6 = i) (l11 : σ.loc 11 = acc)
    (lperm : σ.loc 5 = perm) (hPD : PD < b) (hpe1 : σ.mem (perm+D) = PD)
    (hpe2 : ((perm+D : ℕ) : ℤ) ∈ r) (hpel : perm+D < lim.space) (hpeW : (perm : ℤ) + D ≤ lim.word)
    (l5 : σ.loc 15 = R) (hn : n = idx+1+i) (hb : 2 ≤ b) (hWp : 0 < W)
    (hR : R = W*D+R') (hR' : R' < W) (hDb : D < b)
    (hmul : ((b*W : ℕ) : ℤ) ≤ lim.word) (hnW : (n : ℤ) ≤ lim.word)
    (hVW : (V : ℤ) ≤ lim.word) (hDV : ((PD*V : ℕ) : ℤ) ≤ lim.word)
    (hAcc : ((acc+PD*V : ℕ) : ℤ) ≤ lim.word) (hDW : ((D*W : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+3*n ≤ lim.space)
    (hpw1 : σ.mem (pw+idx) = W) (hpw2 : ((pw+idx : ℕ) : ℤ) ∈ r)
    (hpi1 : σ.mem (pw+i) = V) (hpi2 : ((pw+i : ℕ) : ℤ) ∈ r)
    (hpl : pw+n < lim.space) (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) :
    IEnds lim P d h2q3m5DecRound σ r (30*b+200) fun σ' r' =>
      σ'.loc 6 = i ∧ σ'.loc 15 = R' ∧ σ'.loc 11 = ((acc + PD*V : ℕ) : ℤ) ∧
      (∀ y, y ≠ 15 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if z = out+idx then (D : ℤ)
        else if z = out+n+idx then (if D = 0 then 0 else 1)
        else if z = out+2*n+idx then ((D*W : ℕ) : ℤ)
        else σ.mem z) ∧
      r ⊆ r' ∧ ((out+idx : ℕ) : ℤ) ∈ r' ∧ ((out+n+idx : ℕ) : ℤ) ∈ r' ∧
      ((out+2*n+idx : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have e7 : (n : ℤ) - 1 - (i : ℤ) = (idx : ℤ) := by omega
  have hpw2' : (pw : ℤ) + (idx : ℤ) ∈ r := by exact_mod_cast hpw2
  have hpi2' : (pw : ℤ) + (i : ℤ) ∈ r := by exact_mod_cast hpi2
  have htn7 : ((pw : ℤ) + (idx : ℤ)).toNat = pw + idx := by omega
  have htn6 : ((pw : ℤ) + (i : ℤ)).toNat = pw + i := by omega
  have hq : R / W = D := by
    rw [hR, Nat.add_comm, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hR', zero_add]
  have hRlt : R < b*W := by
    have h3 : (D+1)*W ≤ b*W := Nat.mul_le_mul_right _ hDb
    have h4 := hR; rw [Nat.mul_comm W D] at h4; rw [Nat.add_mul, Nat.one_mul] at h3
    clear * - h3 h4 hR'; omega
  have hRW : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hRlt.le) hmul
  have hWW : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_mul_of_pos_left W (by omega : 0 < b)) hmul
  unfold h2q3m5DecRound
  refine h2q3m5_seqSet (T := 30*b+200) (by m5s [l2, l6, e7, hnW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [l3, l2, l6, e7, hpw2', hpw1, htn7, hWW]) (by m5s [l3, l2, l6, e7, hpw2']) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [l3, l6, hpi2', hpi1, htn6, hpl, hVW]) (by m5s [l3, l6, hpi2']) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*b+30) (h2q3m5_decIn_iends (σ := _) (r := r) (b := b) (rem := R) (pwv := W) hS (by m5s [l1]) (by m5s [l5]) (by m5s [l3, l2, l6, e7, hpw1, htn7]) (by m5s []) hWp hRlt hmul) ?_ (by simp [Expr.cost])
  rintro σ2 r2 ⟨hloc2, h9, hm2, hr2⟩
  have s2 : σ2.loc 2 = n := by rw [hloc2 2 (by norm_num) (by norm_num)]; try simp [l2]
  have s3 : σ2.loc 3 = pw := by rw [hloc2 3 (by norm_num) (by norm_num)]; try simp [l3]
  have s4 : σ2.loc 4 = out := by rw [hloc2 4 (by norm_num) (by norm_num)]; try simp [l4]
  have s5 : σ2.loc 15 = R := by rw [hloc2 15 (by norm_num) (by norm_num)]; try simp [l5]
  have s6 : σ2.loc 6 = i := by rw [hloc2 6 (by norm_num) (by norm_num)]; try simp [l6]
  have s7 : σ2.loc 7 = idx := by rw [hloc2 7 (by norm_num) (by norm_num)]; try simp [l2, l6, e7]
  have s8 : σ2.loc 8 = W := by rw [hloc2 8 (by norm_num) (by norm_num)]; try simp [l3, l2, l6, e7, hpw1, htn7]
  have s13 : σ2.loc 13 = V := by rw [hloc2 13 (by norm_num) (by norm_num)]; try simp [l3, l6, hpi1, htn6]
  have s5p : σ2.loc 5 = perm := by rw [hloc2 5 (by norm_num) (by norm_num)]; try simp [lperm]
  have s11 : σ2.loc 11 = acc := by rw [hloc2 11 (by norm_num) (by norm_num)]; try simp [l11]
  have s9 : σ2.loc 9 = D := by rw [h9, hq]
  have hmm : σ2.mem = σ.mem := by rw [hm2]
  have hpe2' : (perm : ℤ) + (D : ℤ) ∈ r := by exact_mod_cast hpe2
  have htnp : ((perm : ℤ) + (D : ℤ)).toNat = perm + D := by omega
  have hPDW : (PD : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (hPD.le.trans (Nat.le_mul_of_pos_right b hWp))) hmul
  have h5 : (R : ℤ) - (D : ℤ) * (W : ℤ) = (R' : ℤ) := by have := hR; zify at this; linarith
  have hn0 : 0 < n := by omega
  have hoW : ((out+3*n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  have hiW : (i : ℤ) ≤ lim.word := by omega
  have hq' : ((out+idx : ℕ) : ℤ) = (out : ℤ)+(idx : ℤ) := by push_cast; ring
  subst hr2
  have hmpe : σ2.mem (perm+D) = PD := by rw [hmm]; exact hpe1
  refine h2q3m5_seqSet (by m5s [s5p, s9, htnp, hmpe, hpe2', hpel, hPDW, hpeW]) (by m5s [s5p, s9, hpe2']) (by simp [Expr.cost]) ?_
  have h14v : Expr.val σ2 (M (v 5 +' v 9)) = (PD : ℤ) := by simp [Expr.val, s5p, s9, htnp, hmpe]
  refine h2q3m5_seqSet (by m5s [s5, s9, s8, h5, hRW, hDW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqStore (by m5s [s4, s7, hoW]) (by m5s []) (by m5s [s4, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [s9, s8, hDW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqStore (by m5s [s4, s2, s7, hoW]) (by m5s [s9, s8, hDW]) (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [s11, s9, s13, hDV, hAcc, s5p, htnp, hmpe]) (by m5s []) (by simp [Expr.cost]) ?_
  have hidxn : idx < n := by omega
  have hA1 : (out : ℤ) + (idx : ℤ) < lim.space := by omega
  refine IEnds.ite (by m5s [s9]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
  all_goals
    refine h2q3m5_lastStore (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
    by_cases hD0 : D = 0
    all_goals
      have hq5 : σ2.loc 15 - σ2.loc 9 * σ2.loc 8 = (R' : ℤ) := by rw [s5, s8, s9]; exact h5
      have hk7 : (out : ℤ) + (idx : ℤ) = ((out+idx : ℕ) : ℤ) := by push_cast; ring
      have hk8 : (out : ℤ) + (n : ℤ) + (idx : ℤ) = ((out+n+idx : ℕ) : ℤ) := by push_cast; ring
      have hk9 : (out : ℤ) + (n : ℤ) + (n : ℤ) + (idx : ℤ) = ((out+2*n+idx : ℕ) : ℤ) := by push_cast; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, s6]
      · simp [Function.update_apply, hq5]
      · simp [Function.update_apply, s9, s8, s11, s13, s5p, htnp, hmpe]
      · intro y h5' h7 h8 h9' h10 h11 h12 h13 h14
        simp only [Function.update_of_ne h5', Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h9', Function.update_of_ne h10, Function.update_of_ne h11,
          Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h14]
        rw [hloc2 y h9' h10]
        simp only [Function.update_of_ne h5', Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h9', Function.update_of_ne h10, Function.update_of_ne h11,
          Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h14]
      · intro z
        have t1 : ((out : ℤ)+(idx : ℤ)).toNat = out+idx := by omega
        have t2 : ((out : ℤ)+(n : ℤ)+(idx : ℤ)).toNat = out+n+idx := by omega
        have t3 : ((out : ℤ)+(n : ℤ)+(n : ℤ)+(idx : ℤ)).toNat = out+2*n+idx := by omega
        simp [Function.update_apply, hmm, s2, s4, s7, s9, s8, t1, t2, t3]
        split_ifs <;> try (first | rfl | (exfalso; omega))
        all_goals (simp [Cond.Holds, Expr.val, Op.eval, s9] at hc; omega)
      · intro w hw; simp [hw]
      · simp [s2, s4, s7]
      · simp [s2, s4, s7]
      · simp [s2, s4, s7]; ring_nf; simp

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
# H2 / Q3, digit library: `dec(x, b, n, pw, out)`

`out[k] = x / b^k % b`, `out[n+k] = [that ≠ 0]`, `out[2n+k] = (x / b^k % b)·b^k` for `k < n`, and
the result `Σ_k (x / b^(n-1-k) % b)·b^k` (the digits read from the top, weighted ascending).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[x, b, n, pw, out]`. -/
def h2q3m5DecBody : Stmt :=
  .set 15 (v 0) ;; .set 11 (k 0) ;; Stmt.for 6 (v 2) h2q3m5DecRound ;; .set 0 (v 11)

/-- The digit `k` of `x` in base `b`. -/
def h2q3m5Dg (x b k : ℕ) : ℕ := x / b^k % b

/-- The reversed weighted sum of the first `j` digits from the top. -/
def h2q3m5Acc (π : ℕ → ℕ) (x b n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, π (h2q3m5Dg x b (n-1-i)) * b^i

theorem h2q3m5Acc_succ (π : ℕ → ℕ) (x b n j : ℕ) :
    h2q3m5Acc π x b n (j+1) = h2q3m5Acc π x b n j + π (h2q3m5Dg x b (n-1-j)) * b^j := by
  unfold h2q3m5Acc; rw [Finset.sum_range_succ]

theorem h2q3m5Acc_lt (π : ℕ → ℕ) (x b n : ℕ) (hb : 2 ≤ b) (hπ : ∀ t < b, π t < b) :
    ∀ j, h2q3m5Acc π x b n j < b^j := by
  intro j
  induction j with
  | zero => simp [h2q3m5Acc]
  | succ j ih =>
    rw [h2q3m5Acc_succ]
    have hD : π (h2q3m5Dg x b (n-1-j)) < b := hπ _ (Nat.mod_lt _ (by omega))
    have : (π (h2q3m5Dg x b (n-1-j))+1)*b^j ≤ b*b^j := Nat.mul_le_mul_right _ hD
    rw [pow_succ]; nlinarith

/-- The invariant of the loop before round `j`. -/
def h2q3m5DecI (π : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (x b n out : ℕ) (j : ℕ) (σ1 : State) (r1 : Set ℤ) : Prop :=
  (∀ y, y ≠ 15 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 →
    σ1.loc y = σ0.loc y) ∧
  σ1.loc 15 = ((x % b^(n-j) : ℕ) : ℤ) ∧ σ1.loc 11 = ((h2q3m5Acc π x b n j : ℕ) : ℤ) ∧
  (∀ z, (z < out ∨ out+3*n ≤ z) → σ1.mem z = σ0.mem z) ∧
  (∀ k, n-j ≤ k → k < n →
    σ1.mem (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) ∧
    σ1.mem (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) ∧
    σ1.mem (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) ∧
    ((out+k : ℕ) : ℤ) ∈ r1 ∧ ((out+n+k : ℕ) : ℤ) ∈ r1 ∧ ((out+2*n+k : ℕ) : ℤ) ∈ r1) ∧
  r0 ⊆ r1

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 3000000 in
theorem h2q3m5_dec_loop {σ : State} {r : Set ℤ} {x b n pw out perm : ℕ} (π : ℕ → ℕ) (hS : Std lim)
    (lperm : σ.loc 5 = perm) (hπ : ∀ t < b, π t < b)
    (hperm : ∀ t < b, σ.mem (perm+t) = ((π t : ℕ) : ℤ) ∧ ((perm+t : ℕ) : ℤ) ∈ r)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space)
    (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = n) (l3 : σ.loc 3 = pw) (l4 : σ.loc 4 = out)
    (l5 : σ.loc 15 = x) (l11 : σ.loc 11 = 0) (hb : 2 ≤ b) (hx : x < b^n)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, σ.mem (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ r)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space) :
    IEnds lim P d (Stmt.for 6 (v 2) h2q3m5DecRound) σ r (n*(30*b+210)+10)
      fun σ' r' => h2q3m5DecI π σ r x b n out n σ' r' := by
  have hsw := hS.space_le
  have hbpos : 0 < b := by omega
  refine IEnds.for (h2q3m5DecI π σ r x b n out) n (30*b+200) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun y h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by simp [Function.update_apply, h6],
      ?_, ?_, fun z _ => rfl, fun k hk hk' => by omega, subset_rfl⟩
    · simp [l5, Nat.mod_eq_of_lt hx]
    · simp [l11, h2q3m5Acc]
  · rintro j σ1 r1 hj hl6 ⟨hloc, h5, h11, hout, hcell, hr⟩
    obtain ⟨idx, hidx⟩ : ∃ idx, n-1-j = idx := ⟨_, rfl⟩
    have hn : n = idx+1+j := by omega
    have hni : n-j = idx+1 := by omega
    have hni' : n-(j+1) = idx := by omega
    rw [hni] at h5
    have hpwpos : 0 < b^idx := by positivity
    have hdiv := Nat.mod_pow_succ (b := b) (x := x) (k := idx)
    have hDdef : h2q3m5Dg x b idx = x / b^idx % b := rfl
    have hDb : h2q3m5Dg x b idx < b := Nat.mod_lt _ hbpos
    have hlow : x % b^idx < b^idx := Nat.mod_lt _ hpwpos
    have hR : x % b^(idx+1) = b^idx * h2q3m5Dg x b idx + x % b^idx := by rw [hdiv, hDdef]; ring
    have hbi : b^j ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hbidx : b^idx ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hbnn : b^(idx+1) ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hmul : ((b*b^idx : ℕ) : ℤ) ≤ lim.word := by
      rw [mul_comm, ← pow_succ]; exact le_trans (by exact_mod_cast hbnn) hbn
    have hnW : (n : ℤ) ≤ lim.word := by
      have : n ≤ b^n := (Nat.lt_pow_self (by omega)).le
      exact le_trans (by exact_mod_cast this) hbn
    have hVW : ((b^j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbi) hbn
    have hacc := h2q3m5Acc_lt π x b n hb hπ j
    have hacc' := h2q3m5Acc_lt π x b n hb hπ (j+1)
    have hPDb : π (h2q3m5Dg x b idx) < b := hπ _ hDb
    have hDV : ((π (h2q3m5Dg x b idx) * b^j : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hbn
      calc π (h2q3m5Dg x b idx) * b^j ≤ b * b^j := Nat.mul_le_mul_right _ hPDb.le
        _ = b^(j+1) := by rw [pow_succ]; ring
        _ ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hAcc : ((h2q3m5Acc π x b n j + π (h2q3m5Dg x b idx) * b^j : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hbn
      have := h2q3m5Acc_succ π x b n j
      rw [hidx] at this
      rw [← this]
      exact (hacc'.trans_le (Nat.pow_le_pow_right hbpos (by omega))).le
    have hDW : ((h2q3m5Dg x b idx * b^idx : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hmul
      exact Nat.mul_le_mul_right _ hDb.le
    have hp1 : σ1.mem (pw+idx) = ((b^idx : ℕ) : ℤ) := by
      rw [hout _ (by omega)]; exact (hpm idx (by omega)).1
    have hp2 : ((pw+idx : ℕ) : ℤ) ∈ r1 := hr (hpm idx (by omega)).2
    have hi1 : σ1.mem (pw+j) = ((b^j : ℕ) : ℤ) := by
      rw [hout _ (by omega)]; exact (hpm j (by omega)).1
    have hi2 : ((pw+j : ℕ) : ℤ) ∈ r1 := hr (hpm j (by omega)).2
    have hpe1 : σ1.mem (perm + h2q3m5Dg x b idx) = (π (h2q3m5Dg x b idx) : ℤ) := by
      rw [hout _ (by omega)]; exact (hperm _ hDb).1
    have hpe2 : ((perm + h2q3m5Dg x b idx : ℕ) : ℤ) ∈ r1 := hr (hperm _ hDb).2
    have hpel : perm + h2q3m5Dg x b idx < lim.space := by omega
    have hpeW : (perm : ℤ) + (h2q3m5Dg x b idx : ℤ) ≤ lim.word := by
      have : perm + h2q3m5Dg x b idx ≤ lim.space := by omega
      have h := le_trans (by exact_mod_cast this : ((perm + h2q3m5Dg x b idx : ℕ) : ℤ) ≤ lim.space) hsw
      push_cast at h; exact h
    have a5 : σ1.loc 5 = perm := by rw [hloc 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lperm
    have a1 : σ1.loc 1 = b := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
    have a2 : σ1.loc 2 = n := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = pw := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
    have a4 : σ1.loc 4 = out := by rw [hloc 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
    have key := h2q3m5_decCore (σ := σ1) (r := r1) (b := b) (n := n) (pw := pw) (out := out) (i := j)
      (acc := h2q3m5Acc π x b n j) (perm := perm) (PD := π (h2q3m5Dg x b idx)) (idx := idx) (W := b^idx) (V := b^j) (R := x % b^(idx+1))
      (D := h2q3m5Dg x b idx) (R' := x % b^idx) (lim := lim) (P := P) (d := d) hS a1 a2 a3 a4 hl6 h11 a5 hPDb hpe1 hpe2 hpel hpeW h5 hn hb hpwpos hR hlow hDb hmul hnW hVW hDV hAcc hDW hsp hp1 hp2 hi1 hi2 hpl hpo
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨e6, e5, e11, eo, em, er, c1, c2, c3⟩
    have hidx' : h2q3m5Dg x b idx = x / b^idx % b := rfl
    refine ⟨e6, ?_, ?_, ?_, ?_, ?_, hr.trans er⟩
    · intro y h5' h6 h7 h8 h9 h10 h11' h12 h13 h14
      show Function.update σ'.loc 6 ((j:ℤ)+1) y = _
      rw [Function.update_of_ne h6, eo y h5' h7 h8 h9 h10 h11' h12 h13 h14]
      exact hloc y h5' h6 h7 h8 h9 h10 h11' h12 h13 h14
    · show Function.update σ'.loc 6 ((j:ℤ)+1) 15 = _
      rw [Function.update_of_ne (by norm_num), e5, hni']
    · show Function.update σ'.loc 6 ((j:ℤ)+1) 11 = _
      rw [Function.update_of_ne (by norm_num), e11, h2q3m5Acc_succ, hidx]
    · intro z hz
      show σ'.mem z = _
      rw [em z]
      split_ifs <;> first | (exfalso; omega) | exact hout z hz
    · intro k hk1 hk2
      by_cases hkk : k = idx
      · subst hkk
        refine ⟨?_, ?_, ?_, c1, c2, c3⟩ <;> (rw [em]; split_ifs <;> first | (exfalso; omega) | rfl | (push_cast; ring))
      · have hk3 : n-j ≤ k := by omega
        obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hcell k hk3 hk2
        refine ⟨?_, ?_, ?_, er m4, er m5, er m6⟩ <;> (rw [em]; split_ifs <;> first | (exfalso; omega) | assumption | (rw [m2]; simp [*]))
  · intro σ1 r1 hl6 h; exact h
  · intro j σ1 r1 hj hl6 h
    have a2 : σ1.loc 2 = n := by rw [h.1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    exact ⟨trivial, by simpa [Expr.val] using a2, trivial⟩
  · exact le_trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < b)).le) hbn
  · simp [Expr.cost]; nlinarith

theorem h2q3m5_dec_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5DecBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (x b n pw out perm : ℕ) (π : ℕ → ℕ) (hS : Std lim) (hb : 2 ≤ b)
    (hx : x < b^n) (hπ : ∀ t < b, π t < b)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, mem (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ live)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space)
    (hperm : ∀ t < b, mem (perm+t) = ((π t : ℕ) : ℤ) ∧ ((perm+t : ℕ) : ℤ) ∈ live)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space) :
    IMeets lim P addr d [(x : ℤ),(b : ℤ),(n : ℤ),(pw : ℤ),(out : ℤ),(perm : ℤ)] mem live (n*(30*b+210)+40)
      (fun ret μ' r' => ret = ((h2q3m5Acc π x b n n : ℕ) : ℤ) ∧
        (∀ z, (z < out ∨ out+3*n ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
        ∀ k < n, μ' (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) ∧
          μ' (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) ∧
          μ' (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) ∧
          ((out+k : ℕ) : ℤ) ∈ r' ∧ ((out+n+k : ℕ) : ℤ) ∈ r' ∧ ((out+2*n+k : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5DecBody
  have hsw := hS.space_le
  have hnW : (x : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hx.le) hbn
  refine h2q3m5_seqSet (by m5s [frame, hnW]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [frame]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine IEnds.seq (n*(30*b+210)+10) (h2q3m5_dec_loop (σ := _) (r := live) (x := x) (b := b) (n := n)
    (pw := pw) (out := out) (perm := perm) π hS (by simp [frame]) hπ (by simpa using hperm) hpoo hpeS (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame, Expr.val]) (by simp [frame, Expr.val]) hb hx hbn hsp (by simpa using hpm) hpo hpl) ?_ (by simp [Expr.cost])
  intro σ' r' hI
  obtain ⟨hl, h5, h11, hout, hcell, hr⟩ := hI
  refine h2q3m5_lastSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine ⟨?_, fun z hz => ?_, hr, fun k hk => ?_⟩
  · simp [Expr.val, h11]
  · simpa using hout z hz
  · have := hcell k (by omega) hk
    simpa using this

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
# H2 / Q3, marg `umap` (M5): masks, counts and the dot products of the shell checks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The indicator of position `k` in a set. -/
def m5in {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (if (⟨k, h⟩ : Fin n) ∈ s then 1 else 0) else 0

/-- The indicator that position `k` of `w` is ordinary. -/
def m5nz {n : ℕ} (w : Word n) (k : ℕ) : ℕ := if h2q3m5Ltr w k = 0 then 0 else 1

theorem m5in_le {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : m5in s k ≤ 1 := by
  unfold m5in; split_ifs <;> omega

theorem m5in_lt {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : m5in s k < 2 := by
  have := m5in_le s k; omega


theorem m5mask_eq {n : ℕ} (s : Finset (Fin n)) :
    h2Q3Mask s = ∑ k ∈ Finset.range n, m5in s k * 2^k := by
  unfold h2Q3Mask
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5in s k * 2^k) n]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ s), m5in s x.val * 2^x.val = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [m5in, x.2, (Finset.mem_filter.mp hx).2]
  rw [this, add_zero]
  have e : Finset.univ.filter (· ∈ s) = s := by ext x; simp
  rw [e]
  exact Finset.sum_congr rfl fun x hx => by simp [m5in, x.2, hx]

theorem m5mask_lt {n : ℕ} (s : Finset (Fin n)) : h2Q3Mask s < 2^n := by
  rw [m5mask_eq]
  exact h2q3m5_sum_lt 2 n (by norm_num) _ (fun k _ => m5in_lt s k)

theorem m5mask_dg {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    h2q3m5Dg (h2Q3Mask s) 2 k = m5in s k := by
  unfold h2q3m5Dg
  rw [m5mask_eq]
  exact h2q3m5_sum_digit 2 n (by norm_num) _ (fun k _ => m5in_lt s k) k hk


/-- `m5nz` is the ordinary indicator. -/
theorem m5nz_eq {n : ℕ} (w : Word n) (i : Fin n) : m5nz w i.val = if w i = none then 0 else 1 := by
  unfold m5nz h2q3m5Ltr
  simp only [i.2, dif_pos]
  rw [show (⟨i.val, i.2⟩ : Fin n) = i from rfl]
  by_cases h : w i = none <;> simp [h, h2q3m5_letter_zero]

/-- The dot product of two masks with the ordinary indicator. -/
theorem m5cnt_dot {n : ℕ} (A B : Finset (Fin n)) (w : Word n) :
    ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in B k =
      ((A ∩ B).filter fun i => w i ≠ none).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5nz w k * m5in A k * m5in B k) n]
  rw [Finset.card_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A ∩ B)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ A ∩ B), m5nz w x.val * m5in A x.val * m5in B x.val = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_inter, not_and_or] at this
    rcases this with h | h <;> simp [m5in, x.2, h]
  rw [h0, add_zero]
  have e : Finset.univ.filter (· ∈ A ∩ B) = A ∩ B := by ext x; simp
  rw [e]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hA := (Finset.mem_inter.mp hx).1
  have hB := (Finset.mem_inter.mp hx).2
  simp only [m5nz_eq, m5in, x.2, dif_pos, hA, hB, if_true, mul_one]
  by_cases h : w x = none <;> simp [h]

/-- Resolved sites of a set difference. -/
theorem m5resolved_sdiff {n : ℕ} (A B : Finset (Fin n)) (w : Word n) :
    resolvedIn (A \ B) w =
      ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in A k -
        ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in B k := by
  rw [m5cnt_dot, m5cnt_dot, Finset.inter_self]
  unfold resolvedIn
  have h1 : (A.filter fun i => w i ≠ none) =
      ((A \ B).filter fun i => w i ≠ none) ∪ ((A ∩ B).filter fun i => w i ≠ none) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h2 : Disjoint ((A \ B).filter fun i => w i ≠ none) ((A ∩ B).filter fun i => w i ≠ none) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    exact hx.1.2 hx'.1.2
  rw [h1, Finset.card_union_of_disjoint h2]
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
# H2 / Q3, marg `umap` (M5): the map entry from the slot table, and the key code
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

open Classical in
theorem m5_slots_mem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔
      ∃ ω ∈ S p, Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ) := by
  unfold h2Q3MSlots
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨p', γ', ⟨-, h⟩, h1, h2⟩
    have hp : p' = p := Fin.ext h1
    have hγ : γ' = γ := h2q3m5_code_inj h2
    subst hp; subst hγ
    simpa using h
  · intro h
    exact ⟨p, γ, ⟨mem_allWords γ, by simpa using h⟩, rfl, rfl⟩

/-- The key fits iff the erased counts are those of the profile and the outside word fits. -/
theorem m5_keyFits_iff (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (ω w : Word U.n) :
    Ac.KeyFits ρ p ω (Ac.rawKey p w) ↔
      (∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        Ac.KeyFits ρ p ω ((Ac.rawKey p w).1, Ac.canonKey ρ) := by
  unfold UnitAct.KeyFits
  have hc : ∀ d : Fin (U.L+1), d.val < Ac.j → ((Ac.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hc0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → Ac.canonKey ρ d = 0 := by
    intro d hd; simp [UnitAct.canonKey, show ¬ d.val < Ac.j by omega]
  have hr : ∀ d : Fin (U.L+1), d.val < Ac.j → (((Ac.rawKey p w).2 d : Fin (U.n+1)) : ℕ) =
      resolvedIn (Ac.pshell p d) w := by
    intro d hd; simp [UnitAct.rawKey, hd]
  have hr0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → (Ac.rawKey p w).2 d = 0 := by
    intro d hd; simp [UnitAct.rawKey, show ¬ d.val < Ac.j by omega]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun d hd => ((hr d hd).symm.trans (h4 d hd)), h1, h2, h3, fun d hd => hc d hd, hc0⟩
  · rintro ⟨h0, h1, h2, h3, -, -⟩
    exact ⟨h1, h2, h3, fun d hd => (hr d hd).trans (h0 d hd), hr0⟩

open Classical in
/-- The map entry. -/
theorem m5_map_eq (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (hb : H2Q3SBnd U Ac ρ) (mem : ℕ → ℤ) (kt : ℕ) (hkt : H2Q3MKeyTab U Ac ρ S mem kt)
    (w : Word U.n) (p : Ac.Pre) :
    h2Q3MMap U Ac ρ S w p =
      if ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d then
        mem (kt+p.val*5^U.n+h2Q3WordCode (Ac.rawKey p w).1) else -1 := by
  unfold h2Q3MMap
  by_cases hcnt : ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d
  · rw [if_pos hcnt, hkt p (Ac.rawKey p w).1]
    have e : (∃ ω ∈ S p, Ac.KeyFits ρ p ω (Ac.rawKey p w)) ↔
        (p.val, h2Q3WordCode (Ac.rawKey p w).1) ∈ h2Q3MSlots U Ac ρ S := by
      rw [m5_slots_mem]
      refine exists_congr fun ω => and_congr_right fun _ => ?_
      rw [m5_keyFits_iff U Ac ρ hb]
      exact ⟨fun h => h.2, fun h => ⟨hcnt, h⟩⟩
    by_cases hm : (p.val, h2Q3WordCode (Ac.rawKey p w).1) ∈ h2Q3MSlots U Ac ρ S
    · rw [if_pos (e.mpr hm), if_pos hm]
    · rw [if_neg (fun h => hm (e.mp h)), if_neg hm]
  · rw [if_neg hcnt, if_neg]
    rintro ⟨ω, -, h⟩
    exact hcnt ((m5_keyFits_iff U Ac ρ hb p ω w).mp h).1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the privacy count and the outside code of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem m5nz3 {n : ℕ} (w : Word n) :
    ∑ k ∈ Finset.range n, m5nz w k * m5nz w k * m5nz w k = n - (privSet w).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5nz w k * m5nz w k * m5nz w k) n]
  have h1 : ∀ i : Fin n, m5nz w i.val * m5nz w i.val * m5nz w i.val = if w i = none then 0 else 1 := by
    intro i; rw [m5nz_eq]; split_ifs <;> simp
  simp only [h1]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have e : ∑ i : Fin n, (if w i = none then 0 else 1) = (Finset.univ.filter fun i => ¬ w i = none).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  rw [e]
  unfold privSet
  omega

/-- The word with the sites of `E` erased. -/
def m5erase {n : ℕ} (E : Finset (Fin n)) (w : Word n) : Word n := fun i => if i ∈ E then none else w i

theorem m5_gamma {n : ℕ} (E : Finset (Fin n)) (w : Word n) :
    h2Q3WordCode w = h2Q3WordCode (m5erase E w) +
      ∑ k ∈ Finset.range n, m5in E k * m5in E k * (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5in E k * m5in E k * (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k)) n]
  unfold h2Q3WordCode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : h2q3m5Dg (∑ j : Fin n, h2QLetter (w j) * 5^j.val) 5 i.val = h2QLetter (w i) := by
    have := h2q3m5_code_digit w i.val i.2
    unfold h2Q3WordCode at this
    simp only [h2q3m5Dg, this, h2q3m5Ltr, i.2, dif_pos]
  rw [hd]
  simp only [m5in, i.2, dif_pos, m5erase]
  by_cases h : i ∈ E <;> simp [h, h2QLetter]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the mask words and the slot membership
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The word `ω` kept on the set bits of `m`. -/
def m4keep {n : ℕ} (ω : Word n) (m : ℕ) : Word n := fun i => if m / 2^i.val % 2 = 1 then ω i else none

/-- The number of ordinary sites of `ω`. -/
def m4nn {n : ℕ} (ω : Word n) : ℕ := ∑ k ∈ Finset.range n, m5nz ω k

/-- The code of `keep ω m`, as the program computes it. -/
def m4code {n : ℕ} (ω : Word n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Ltr ω k * 5^k)

/-- The program's test on `(p, ω, m)`. -/
def m4Cond {n : ℕ} (E : Finset (Fin n)) (W : ℕ) (ω : Word n) (m : ℕ) : Prop :=
  ∑ k ∈ Finset.range n, m5in E k * m5nz ω k = 0 ∧
    m4nn ω - ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k = W

theorem m4_dg2_le (m k : ℕ) : h2q3m5Dg m 2 k ≤ 1 := by
  have : m / 2^k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold h2q3m5Dg; omega

theorem m4_code_keep {n : ℕ} (ω : Word n) (m : ℕ) : h2Q3WordCode (m4keep ω m) = m4code ω m := by
  unfold m4code
  rw [← Fin.sum_univ_eq_sum_range (fun k => h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Ltr ω k * 5^k)) n]
  unfold h2Q3WordCode
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := m4_dg2_le m i.val
  simp only [m4keep, h2q3m5Dg, h2q3m5Ltr, i.2, dif_pos] at h1 ⊢
  by_cases h : m / 2^i.val % 2 = 1
  · simp [h]
  · have : m / 2^i.val % 2 = 0 := by omega
    simp [this, h2QLetter]

theorem m4_erased {n : ℕ} (E : Finset (Fin n)) (ω : Word n) :
    ∑ k ∈ Finset.range n, m5in E k * m5nz ω k = 0 ↔ ∀ i ∈ E, ω i = none := by
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have := h i.val (Finset.mem_range.mpr i.2)
    simp only [m5in, i.2, dif_pos, hi, if_true, one_mul, m5nz_eq] at this
    by_contra hc; simp [hc] at this
  · intro h k hk
    have hk' := Finset.mem_range.mp hk
    simp only [m5in, hk', dif_pos]
    by_cases hm : (⟨k, hk'⟩ : Fin n) ∈ E
    · have := h _ hm
      have e := m5nz_eq ω ⟨k, hk'⟩
      simp [hm, this] at e ⊢; exact e
    · simp [hm]

theorem m4_count {n : ℕ} (ω : Word n) (m : ℕ) :
    (Finset.univ.filter fun i : Fin n => m4keep ω m i = none ∧ ω i ≠ none).card +
      ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k = m4nn ω := by
  unfold m4nn
  rw [← Fin.sum_univ_eq_sum_range (fun k => h2q3m5Dg m 2 k * m5nz ω k) n,
    ← Fin.sum_univ_eq_sum_range (fun k => m5nz ω k) n, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := m5nz_eq ω i
  have h1 := m4_dg2_le m i.val
  simp only [m4keep, h2q3m5Dg] at h1 ⊢
  by_cases h : m / 2^i.val % 2 = 1
  · by_cases hw : ω i = none <;> simp [h, hw] at e ⊢ <;> omega
  · have : m / 2^i.val % 2 = 0 := by omega
    by_cases hw : ω i = none <;> simp [this, hw] at e ⊢ <;> omega

theorem m4_keyFits_iff (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (ω γ : Word U.n) :
    Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ) ↔
      (∀ i ∈ Ac.erased p, γ i = none ∧ ω i = none) ∧ (∀ i l, γ i = some l → ω i = some l) ∧
      (Finset.univ.filter fun i => γ i = none ∧ ω i ≠ none).card = ∑ d, Ac.w d := by
  unfold UnitAct.KeyFits
  have hc : ∀ d : Fin (U.L+1), d.val < Ac.j → ((Ac.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hc0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → Ac.canonKey ρ d = 0 := by
    intro d hd; simp [UnitAct.canonKey, show ¬ d.val < Ac.j by omega]
  constructor
  · rintro ⟨h1, h2, h3, -, -⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, fun d hd => hc d hd, hc0⟩

open Classical in
theorem m4_slots_mem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔
      ∃ ω ∈ S p, ∃ m < 2^U.n, m4Cond (Ac.erased p) (∑ d, Ac.w d) ω m ∧
        h2Q3WordCode γ = m4code ω m := by
  rw [m5_slots_mem]
  refine exists_congr fun ω => and_congr_right fun _ => ?_
  rw [m4_keyFits_iff U Ac ρ hb]
  constructor
  · rintro ⟨h1, h2, h3⟩
    let T : Finset (Fin U.n) := Finset.univ.filter fun i => γ i ≠ none
    have hm : h2Q3Mask T < 2^U.n := m5mask_lt T
    have hdg : ∀ k, k < U.n → h2q3m5Dg (h2Q3Mask T) 2 k = m5in T k := fun k hk => m5mask_dg T k hk
    have hγ : γ = m4keep ω (h2Q3Mask T) := by
      funext i
      have := hdg i.val i.2
      simp only [m4keep]
      have e : h2q3m5Dg (h2Q3Mask T) 2 i.val = (h2Q3Mask T) / 2^i.val % 2 := rfl
      rw [e] at this
      rw [this]
      by_cases hi : γ i = none
      · simp [m5in, i.2, T, hi]
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hi
        simp [m5in, i.2, T, hi, hl, h2 i l hl]
    refine ⟨h2Q3Mask T, hm, ⟨?_, ?_⟩, by rw [hγ, m4_code_keep]⟩
    · rw [m4_erased]; exact fun i hi => (h1 i hi).2
    · have := m4_count ω (h2Q3Mask T)
      rw [← hγ, h3] at this; omega
  · rintro ⟨m, hm, ⟨c1, c2⟩, hc⟩
    have hγ := h2q3m5_code_inj (hc.trans (m4_code_keep ω m).symm)
    subst hγ
    refine ⟨fun i hi => ⟨?_, (m4_erased _ ω |>.mp c1) i hi⟩, fun i l hl => ?_, ?_⟩
    · simp [m4keep, (m4_erased _ ω |>.mp c1) i hi]
    · simp only [m4keep] at hl; split_ifs at hl; exact hl
    · have := m4_count ω m; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the row index of the profile words in a list
-/

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The number of selected elements among the first `r`. -/
def m5row {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : ℕ := ((l.take r).filter P).length

/-- The indicator of a selected element at `r`. -/
def m5ind {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : ℕ :=
  match l[r]? with
  | some x => if P x then 1 else 0
  | none => 0

theorem m5row_succ {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length) :
    m5row l P (r+1) = m5row l P r + (if P l[r] then 1 else 0) := by
  unfold m5row
  rw [List.take_succ, List.getElem?_eq_getElem h, List.filter_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil, List.length_append]
  split_ifs <;> simp

theorem m5ind_eq {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length) :
    m5ind l P r = if P l[r] then 1 else 0 := by
  unfold m5ind; rw [List.getElem?_eq_getElem h]

theorem m5row_sum {α : Type} (l : List α) (P : α → Bool) :
    ∀ N, N ≤ l.length → ∑ r ∈ Finset.range N, m5ind l P r = m5row l P N
  | 0, _ => by simp [m5row]
  | N+1, h => by
    rw [Finset.sum_range_succ, m5row_sum l P N (by omega), m5row_succ l P N (by omega),
      m5ind_eq l P N (by omega)]

theorem m5row_le {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : m5row l P r ≤ r := by
  unfold m5row
  exact (List.length_filter_le _ _).trans (by simp)

theorem m5row_full {α : Type} (l : List α) (P : α → Bool) : m5row l P l.length = (l.filter P).length := by
  unfold m5row; rw [List.take_length]

theorem m5row_get {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length)
    (hp : P l[r] = true) :
    ∃ hi : m5row l P r < (l.filter P).length, (l.filter P)[m5row l P r] = l[r] := by
  have hl : l = l.take r ++ l[r] :: l.drop (r+1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have hf : l.filter P = (l.take r).filter P ++ l[r] :: (l.drop (r+1)).filter P := by
    conv_lhs => rw [hl]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  have hi : m5row l P r < (l.filter P).length := by
    rw [hf]; simp [m5row]
  refine ⟨hi, ?_⟩
  simp only [hf, m5row]
  rw [List.getElem_append_right (by simp)]
  simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the slot index of a cell is the running count
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Rows of a flat map over `range cat`: the index of an element is the lengths of the earlier
rows plus its index in its row. -/
theorem m4_idx_flat {β : Type} [BEq β] [LawfulBEq β] (row : ℕ → List β) (hdis : ∀ q q', q ≠ q' → ∀ x ∈ row q, x ∉ row q') :
    ∀ (cat p : ℕ) (x : β), p < cat → x ∈ row p →
      ((List.range cat).flatMap row).idxOf x =
        ((List.range p).map fun q => (row q).length).sum + (row p).idxOf x := by
  intro cat
  induction cat with
  | zero => intro p x hp; omega
  | succ cat ih =>
    intro p x hp hx
    rw [List.range_succ, List.flatMap_append]
    by_cases hpc : p < cat
    · have hm : x ∈ (List.range cat).flatMap row :=
        List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hpc, hx⟩
      rw [List.idxOf_append_of_mem hm]; exact ih p x hpc hx
    · have hpe : p = cat := by omega
      subst hpe
      have hn : x ∉ (List.range p).flatMap row := by
        intro h
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp h
        exact hdis q p (by have := List.mem_range.mp hq; omega) x hxq hx
      rw [List.idxOf_append_of_notMem hn]
      simp [List.length_flatMap]

theorem m4_idx_filter {α : Type} [BEq α] [LawfulBEq α] (P : α → Bool) :
    ∀ (l : List α), l.Nodup → ∀ (k : ℕ) (hk : k < l.length), P l[k] = true →
      (l.filter P).idxOf l[k] = ((l.take k).filter P).length := by
  intro l
  induction l with
  | nil => intro _ k hk; simp at hk
  | cons a t ih =>
    intro hnd k hk hP
    have hnd' := List.nodup_cons.mp hnd
    cases k with
    | zero =>
      have hP' : P a = true := by simpa using hP
      simp [List.filter_cons, hP']
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have hne : t[k] ≠ a := fun h => hnd'.1 (h ▸ List.getElem_mem hk')
      have := ih hnd'.2 k hk' (by simpa using hP)
      by_cases ha : P a = true
      · simp only [List.getElem_cons_succ, List.filter_cons, ha, if_true, List.take_succ_cons]
        rw [List.idxOf_cons_ne _ hne.symm, this]; simp
      · simp only [List.getElem_cons_succ, List.filter_cons, ha, if_false, List.take_succ_cons]
        simpa using this

theorem m4_idx_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => by simp
  | b :: t => by
    by_cases h : b = a
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h,
        m4_idx_map f hf a t]

open Classical in
/-- Row `q` of the slot predicate. -/
def m4pp (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ)
    (γ : Word U.n) : Bool :=
  if h : q < (U.catalog Ac.j).length then
    decide (∃ ω ∈ S ⟨q, h⟩, Ac.KeyFits ρ ⟨q, h⟩ ω (γ, Ac.canonKey ρ)) else false

def m4row (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) :
    List (ℕ × ℕ) := ((allWords U.n).filter (m4pp U Ac ρ S q)).map fun γ => (q, h2Q3WordCode γ)

def m4off (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) : ℕ :=
  ((List.range q).map fun q' => (m4row U Ac ρ S q').length).sum

theorem m4_off_succ (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) :
    m4off U Ac ρ S (q+1) = m4off U Ac ρ S q + (m4row U Ac ρ S q).length := by
  unfold m4off; rw [List.range_succ]; simp

open Classical in
theorem m4_slots_eq (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    h2Q3MSlots U Ac ρ S = (List.range (U.catalog Ac.j).length).flatMap (m4row U Ac ρ S) := by
  unfold h2Q3MSlots
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  unfold m4row m4pp
  simp only [p.2, dif_pos]

theorem m4_row_dis (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (q q' : ℕ) (h : q ≠ q') : ∀ x ∈ m4row U Ac ρ S q, x ∉ m4row U Ac ρ S q' := by
  intro x hx hx'
  unfold m4row at hx hx'
  obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨γ', -, e⟩ := List.mem_map.mp hx'
  exact h (by simpa using (Prod.ext_iff.mp e).1.symm)

theorem m4_slots_idx (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (p r : ℕ) (hp : p < (U.catalog Ac.j).length) (hr : r < (allWords U.n).length)
    (hP : m4pp U Ac ρ S p (allWords U.n)[r] = true) :
    (h2Q3MSlots U Ac ρ S).idxOf (p, h2Q3WordCode (allWords U.n)[r]) =
      m4off U Ac ρ S p + m5row (allWords U.n) (m4pp U Ac ρ S p) r := by
  have hmem : (p, h2Q3WordCode (allWords U.n)[r]) ∈ m4row U Ac ρ S p := by
    unfold m4row
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.getElem_mem hr, hP⟩, rfl⟩
  rw [m4_slots_eq]
  refine (m4_idx_flat (m4row U Ac ρ S) (m4_row_dis U Ac ρ S) _ p _ hp hmem).trans ?_
  congr 1
  unfold m4row m5row
  have hf : Function.Injective fun γ : Word U.n => (p, h2Q3WordCode γ) := fun a b e =>
    h2q3m5_code_inj (by simpa using (Prod.ext_iff.mp e).2)
  rw [m4_idx_map (fun γ : Word U.n => (p, h2Q3WordCode γ)) hf]
  exact m4_idx_filter _ _ (nodup_allWords U.n) r hr hP

theorem m4_slots_len (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    (h2Q3MSlots U Ac ρ S).length = m4off U Ac ρ S (U.catalog Ac.j).length := by
  rw [m4_slots_eq]; simp [List.length_flatMap, m4off]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): Hoare triples over the `Sm` blocks

`HT S pre T post`: from every state satisfying `pre`, `S` runs within `T s` steps to a state
related by `post`. Rules for blocks, sequences, tests, counted loops and cell copies.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (lim : Limits) (P : Program) (d : ℕ)

def HT (S : Stmt) (pre : SlSt → Prop) (T : SlSt → ℕ) (post : SlSt → SlSt → Prop) : Prop :=
  ∀ (s : SlSt) (r0 : Set ℤ), s.r ⊆ r0 → pre s →
    IEnds lim P d S s.σ r0 (T s) fun σ' r' => ∃ s', post s s' ∧ σ' = s'.σ ∧ s'.r ⊆ r'

variable {lim P d}

theorem HT.mono {S : Stmt} {pre pre' : SlSt → Prop} {T T' : SlSt → ℕ} {post post' : SlSt → SlSt → Prop}
    (h : HT lim P d S pre T post) (hp : ∀ s, pre' s → pre s) (hT : ∀ s, pre' s → T s ≤ T' s)
    (hq : ∀ s s', pre' s → post s s' → post' s s') : HT lim P d S pre' T' post' := by
  intro s r0 hr hs
  refine (h s r0 hr (hp s hs)).mono (hT s hs) ?_
  rintro σ' r' ⟨s', h1, h2, h3⟩
  exact ⟨s', hq s s' hs h1, h2, h3⟩

theorem HT.skip {pre : SlSt → Prop} : HT lim P d .skip pre (fun _ => 0) (fun s s' => s' = s) :=
  fun s r0 hr _ => IEnds.skip ⟨s, rfl, rfl, hr⟩

theorem HT.seq {S1 S2 : Stmt} {pre1 pre2 pre : SlSt → Prop} {T1 T2 T : SlSt → ℕ}
    {post1 post2 post : SlSt → SlSt → Prop}
    (h1 : HT lim P d S1 pre1 T1 post1) (h2 : HT lim P d S2 pre2 T2 post2)
    (hpre : ∀ s, pre s → pre1 s) (hmid : ∀ s s1, pre s → post1 s s1 → pre2 s1)
    (hT1 : ∀ s, pre s → T1 s ≤ T s) (hT : ∀ s s1, pre s → post1 s s1 → T2 s1 ≤ T s - T1 s)
    (hpost : ∀ s s1 s2, pre s → post1 s s1 → post2 s1 s2 → post s s2) :
    HT lim P d (S1 ;; S2) pre T post := by
  intro s r0 hr hs
  refine IEnds.seq (T1 s) (h1 s r0 hr (hpre s hs)) ?_ (hT1 s hs)
  rintro σ' r' ⟨s1, hq1, rfl, hr1⟩
  refine (h2 s1 r' hr1 (hmid s s1 hs hq1)).mono (hT s s1 hs hq1) ?_
  rintro σ'' r'' ⟨s2, hq2, rfl, hr2⟩
  exact ⟨s2, hpost s s1 s2 hs hq1 hq2, rfl, hr2⟩

variable {B : ℕ}


theorem HT.ite (hB : (B : ℤ) ≤ lim.word) (c : Cn) {S1 S2 : Stmt} {pre : SlSt → Prop}
    {T : SlSt → ℕ} {post : SlSt → SlSt → Prop} (hc : ∀ s, pre s → c.ok s.ρ B)
    (h1 : HT lim P d S1 (fun s => pre s ∧ c.b s.ρ = true) T post)
    (h2 : HT lim P d S2 (fun s => pre s ∧ c.b s.ρ = false) T post) :
    HT lim P d (.ite c.cond S1 S2) pre (fun s => c.cost+1+T s) post := by
  intro s r0 hr hs
  obtain ⟨hsf, hrd, hh⟩ := Cn.iends_ite (r := r0) (σ := s.σ) (ρ := s.ρ) c hB (fun x => rfl) (hc s hs)
  refine IEnds.ite hsf hrd (fun ht => ?_) (fun ht => ?_) (by rw [Cn.cond_cost]; show _ ≤ c.cost+1+T s; omega)
  · rw [Cn.cond_cost, Nat.add_sub_cancel_left]
    exact h1 s r0 hr ⟨hs, hh.mp ht⟩
  · rw [Cn.cond_cost, Nat.add_sub_cancel_left]
    refine h2 s r0 hr ⟨hs, ?_⟩
    cases hb : c.b s.ρ
    · rfl
    · exact absurd (hh.mpr hb) ht

/-- Counted loops: the invariant `inv j` holds before round `j`; the counter is not written. -/
theorem HT.for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (inv : ℕ → SlSt → Prop) (Tb : ℕ → ℕ)
    (hhi : ∀ j ≤ n, ∀ s, inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hbody : ∀ j < n, HT lim P d body (fun s => inv j s ∧ s.ρ i = j) (fun _ => Tb j)
      (fun _ s' => s'.ρ i = j ∧ inv (j+1) ⟨Function.update s'.ρ i (j+1), s'.μ, s'.r⟩))
    (hn : (n : ℤ) ≤ lim.word) :
    HT lim P d (Stmt.for i hi body) (fun s => inv 0 ⟨Function.update s.ρ i 0, s.μ, s.r⟩)
      (fun _ => (∑ j ∈ Finset.range n, (hi.cost+Tb j+7))+hi.cost+5)
      (fun _ s' => s'.ρ i = n ∧ inv n s') := by
  intro s r0 hr hs
  refine IEnds.forVar (fun j σ r => ∃ s', inv j s' ∧ σ = s'.σ ∧ s'.r ⊆ r) n Tb ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨_, hs, ?_, hr⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s i 0
  · rintro j σ r hj hc ⟨s', hI, rfl, hr'⟩
    have hci : s'.ρ i = j := by simpa [SlSt.σ] using hc
    refine (hbody j hj s' r hr' ⟨hI, hci⟩).mono le_rfl ?_
    rintro σ' r' ⟨s'', ⟨h1, h2⟩, rfl, hr''⟩
    refine ⟨by simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) h1, _, h2, ?_, hr''⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s'' i (j+1)
  · rintro σ r hc ⟨s', hI, rfl, hr'⟩
    have hci : s'.ρ i = n := by simpa [SlSt.σ] using hc
    exact ⟨s', ⟨hci, hI⟩, rfl, hr'⟩
  · rintro j σ r hj hc ⟨s', hI, rfl, hr'⟩
    have := slEsr (r := r) (lim := lim) (σ := s'.σ) (fun x => rfl) hB hi (hhi j hj s' hI).1
    rw [(hhi j hj s' hI).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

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
# H2 / Q3, digit library: `pw(b, n, tab)`, the table `tab[i] = b^i` for `i ≤ n`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, n, tab, i]`. -/
def h2q3m5PwBody : Stmt :=
  .store (v 2) (k 1) ;;
  Stmt.for 3 (v 1) (.store (v 2 +' v 3 +' k 1) (v 0 *' M (v 2 +' v 3)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_pw_loop {σ : State} {r : Set ℤ} {b n tab : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = b) (l1 : σ.loc 1 = n) (l2 : σ.loc 2 = tab) (hb : 1 ≤ b)
    (hsp : tab+n+1 ≤ lim.space) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word)
    (m0 : σ.mem tab = 1) (r0 : (tab : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 3 (v 1) (.store (v 2 +' v 3 +' k 1) (v 0 *' M (v 2 +' v 3))))
      σ r (40*n+40) fun σ' r' =>
      (∀ x, x ≠ 3 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ i ≤ n, σ'.mem (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < tab ∨ tab+n+1 ≤ z) → σ'.mem z = σ.mem z := by
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hpow : ∀ i ≤ n, b^i ≤ b^n := fun i hi => Nat.pow_le_pow_right hb hi
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 3 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ i ≤ j, σ1.mem (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < tab ∨ tab+j+1 ≤ z) → σ1.mem z = σ.mem z) n 30 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], subset_rfl, fun i hi => ?_,
      fun z _ => rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨by simpa using m0, by simpa using r0⟩
  · rintro j σ1 r1 hj hl3 ⟨hloc, hr, hc, hout⟩
    have a0 : σ1.loc 0 = b := by rw [hloc 0 (by omega)]; exact l0
    have a2 : σ1.loc 2 = tab := by rw [hloc 2 (by omega)]; exact l2
    obtain ⟨hcj, hlj⟩ := hc j le_rfl
    have hbj : ((b^(j+1) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hpow (j+1) (by omega)) hbn
    have hbj' : ((b^j : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hpow j (by omega)) hbn
    have hbw : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.le_self_pow (by omega) b)) hbn
    have e1 : (b : ℤ) * ((b^j : ℕ) : ℤ) = ((b^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have hT : tab+j < lim.space := by omega
    have hT' : tab+j+1 < lim.space := by omega
    have c1 := cS (tab+j) (by omega)
    have c2 := cS (tab+j+1) (by omega)
    have e2 : (b : ℤ) * (b : ℤ)^j = ((b^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have hbj'' : (b : ℤ)^(j+1) ≤ lim.word := by exact_mod_cast hbj
    have hlj' : (tab : ℤ)+(j : ℤ) ∈ r1 := by exact_mod_cast hlj
    have htn : ((tab : ℤ)+(j : ℤ)).toNat = tab+j := by omega
    have e3 : ((b^j : ℕ) : ℤ) = (b : ℤ)^j := by push_cast; ring
    refine h2q3m5_lastStore (a := v 2 +' v 3 +' k 1) (e := v 0 *' M (v 2 +' v 3)) ?_ ?_ ?_ ?_ ?_
      (by simp [Expr.cost]) ?_
    · m5s [a2, hl3]
    · m5s [a0, a2, hl3, hcj, e2, e3, htn, hbj'', hlj']
    · m5s [a2, hl3]
    · m5s [a2, hl3]
    · m5s [a0, a2, hl3, hcj, e2, e3, htn]
    · simp only [Expr.val, Op.eval, a0, a2, hl3, hcj, htn]
      have hadr : ((tab : ℤ)+(j : ℤ)+((1:ℕ):ℤ)).toNat = tab+j+1 := by omega
      have hadr' : ((tab : ℤ)+(j : ℤ)+((1:ℕ):ℤ)) = ((tab+j+1 : ℕ) : ℤ) := by push_cast; ring
      rw [hadr, hadr']
      refine ⟨trivial, fun x hx => ?_, hr.trans (Set.subset_insert _ _), fun i hi => ?_, fun z hz => ?_⟩
      · simp [Function.update_apply, hx, hloc x hx]
      · by_cases hij : i = j+1
        · subst hij
          rw [show tab+(j+1) = tab+j+1 by omega, Function.update_self, ← e1]
          exact ⟨rfl, Set.mem_insert _ _⟩
        · rw [Function.update_of_ne (by omega)]
          obtain ⟨h1, h2⟩ := hc i (by omega)
          exact ⟨h1, Set.mem_insert_of_mem _ h2⟩
      · rw [Function.update_of_ne (by omega)]
        exact hout z (by omega)
  · intro σ1 r1 hl3 ⟨hloc, hr, hc, hout⟩
    exact ⟨hloc, hr, hc, hout⟩
  · intro j σ1 r1 hj hl3 ⟨hloc, hr, hc, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega)).trans l1, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; omega

theorem h2q3m5_pw_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5PwBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (b n tab : ℕ) (hS : Std lim) (hb : 1 ≤ b)
    (hsp : tab+n+1 ≤ lim.space) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(b : ℤ),(n : ℤ),(tab : ℤ)] mem live (40*n+60)
      (fun ret μ' r' => ret = (b : ℤ) ∧ (∀ z, (z < tab ∨ tab+n+1 ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
        ∀ i ≤ n, μ' (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5PwBody
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have c1 := cS tab (by omega)
  refine IEnds.seq 10 (h2q3m5_lastStore (Q := fun σ' r' =>
      σ' = { (⟨frame [(b : ℤ),(n : ℤ),(tab : ℤ)], mem⟩ : State) with
        mem := Function.update mem tab 1 } ∧ r' = insert (tab : ℤ) live)
    (a := v 2) (e := k 1) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_) ?_ (by omega)
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · simp [Expr.val, frame]
  · rintro _ _ ⟨rfl, rfl⟩
    refine (h2q3m5_pw_loop (σ := { (⟨frame [(b : ℤ),(n : ℤ),(tab : ℤ)], mem⟩ : State) with
        mem := Function.update mem tab 1 }) (r := insert (tab : ℤ) live) hS (by simp [frame])
      (by simp [frame]) (by simp [frame]) hb hsp hbn (by simp) (Set.mem_insert _ _)).mono
      (by omega) ?_
    rintro σ' r' ⟨hl, hr, hc, hout⟩
    refine ⟨by rw [hl 0 (by omega)]; simp [frame], fun z hz => ?_, fun z hz => hr (Set.mem_insert_of_mem _ hz), hc⟩
    rw [hout z hz]; simp only [Function.update_apply]; rw [if_neg (by omega)]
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
# H2 / Q3, digit library: `dot(a, b, c, n) = Σ_{i<n} a[i]·b[i]·c[i]`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[a, b, c, n]`; registers `4 i, 5 acc, 6 tmp`. -/
def h2q3m5DotBody : Stmt :=
  .set 5 (k 0) ;;
  Stmt.for 4 (v 3) (.set 6 (M (v 0 +' v 4) *' M (v 1 +' v 4)) ;;
    .set 5 (v 5 +' v 6 *' M (v 2 +' v 4))) ;;
  .set 0 (v 5)

/-- The loop invariant. -/
def h2q3m5DotI (a b c n : ℕ) (A B C : ℕ → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ1 : State)
    (r1 : Set ℤ) : Prop :=
  (∀ y, y ≠ 4 → y ≠ 5 → y ≠ 6 → σ1.loc y = (frame [(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)]) y) ∧
  σ1.loc 5 = ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) ∧ σ1.mem = mem ∧ r1 = live

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_dot_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5DotBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (a b c n : ℕ) (A B C : ℕ → ℕ) (hS : Std lim)
    (hA : ∀ i < n, mem (a+i) = (A i : ℤ) ∧ ((a+i : ℕ) : ℤ) ∈ live)
    (hB : ∀ i < n, mem (b+i) = (B i : ℤ) ∧ ((b+i : ℕ) : ℤ) ∈ live)
    (hC : ∀ i < n, mem (c+i) = (C i : ℤ) ∧ ((c+i : ℕ) : ℤ) ∈ live)
    (hsp : a+n ≤ lim.space ∧ b+n ≤ lim.space ∧ c+n ≤ lim.space)
    (hAB : ∀ i < n, ((A i * B i : ℕ) : ℤ) ≤ lim.word)
    (hsum : ((∑ i ∈ Finset.range n, A i * B i * C i : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)] mem live (60*n+40)
      (fun ret μ' r' => ret = ((∑ i ∈ Finset.range n, A i * B i * C i : ℕ) : ℤ) ∧ μ' = mem ∧ r' = live) := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5DotBody
  have hsw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hsa, hsb, hsc⟩ := hsp
  have hpart : ∀ j ≤ n, ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono hj)) hsum
  refine h2q3m5_seqSet (by m5s [frame]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine IEnds.seq (60*n+30) (IEnds.for (Q := h2q3m5DotI a b c n A B C mem live n) (h2q3m5DotI a b c n A B C mem live)
    n 50 ?_ ?_ ?_ ?_ (cS _ (by omega)) ?_) ?_ (by simp [Expr.cost])
  · refine ⟨fun y h4 h5 h6 => by simp [Function.update_apply, h4, h5], by simp, rfl, rfl⟩
  · rintro j σ1 r1 hj hl4 ⟨hloc, h5, hm, hr⟩
    subst hr
    have e0 : σ1.loc 0 = a := by rw [hloc 0 (by omega) (by omega) (by omega)]; simp [frame]
    have e1 : σ1.loc 1 = b := by rw [hloc 1 (by omega) (by omega) (by omega)]; simp [frame]
    have e2 : σ1.loc 2 = c := by rw [hloc 2 (by omega) (by omega) (by omega)]; simp [frame]
    have ma := hA j hj
    have mb := hB j hj
    have mc := hC j hj
    have hma : σ1.mem (a+j) = (A j : ℤ) := by rw [hm]; exact ma.1
    have hmb : σ1.mem (b+j) = (B j : ℤ) := by rw [hm]; exact mb.1
    have hmc : σ1.mem (c+j) = (C j : ℤ) := by rw [hm]; exact mc.1
    have la : (a : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast ma.2
    have lb : (b : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast mb.2
    have lc : (c : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast mc.2
    have ta : ((a : ℤ) + (j : ℤ)).toNat = a + j := by omega
    have tb : ((b : ℤ) + (j : ℤ)).toNat = b + j := by omega
    have tc : ((c : ℤ) + (j : ℤ)).toNat = c + j := by omega
    have hab := hAB j hj
    have hp1 := hpart (j+1) (by omega)
    have hp0 := hpart j (by omega)
    have hsucc : ((∑ i ∈ Finset.range (j+1), A i * B i * C i : ℕ) : ℤ) =
        ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) + (A j : ℤ) * B j * C j := by
      rw [Finset.sum_range_succ]; push_cast; ring
    have hab' : (A j : ℤ) * (B j : ℤ) ≤ lim.word := by exact_mod_cast hab
    have hn1 : (0 : ℤ) ≤ (A j : ℤ) * (B j : ℤ) := by positivity
    have hn2 : (0 : ℤ) ≤ (A j : ℤ) * (B j : ℤ) * (C j : ℤ) := by positivity
    have hsm0 : (0 : ℤ) ≤ ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) := by positivity
    have hABC : (A j : ℤ) * (B j : ℤ) * (C j : ℤ) ≤ lim.word := by linarith
    have hacc' : ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) + (A j : ℤ) * (B j : ℤ) * (C j : ℤ) ≤ lim.word := by linarith
    have hacc2 := hacc'
    push_cast at hacc2
    have hsm0' : (0 : ℤ) ≤ ∑ x ∈ Finset.range j, (A x : ℤ) * (B x : ℤ) * (C x : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have s0 : (a : ℤ) ≤ lim.word := cS a (by omega)
    have s1 : (b : ℤ) ≤ lim.word := cS b (by omega)
    have s2 : (c : ℤ) ≤ lim.word := cS c (by omega)
    have s0j : (a : ℤ) + (j : ℤ) < lim.space := by omega
    have s1j : (b : ℤ) + (j : ℤ) < lim.space := by omega
    have s2j : (c : ℤ) + (j : ℤ) < lim.space := by omega
    refine h2q3m5_seqSet (by m5s [e0, e1, hl4, ta, tb, hma, hmb, la, lb, hab', hn1, s0, s1])
      (by m5s [e0, e1, hl4, ta, tb, hma, hmb, la, lb]) (by simp [Expr.cost]) ?_
    refine h2q3m5_lastSet (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, e0, e1, e2, hl4, h5, tc, hmc, lc, hma, hmb, la, lb, ta, tb, hn2, hABC, hacc2, hsm0', hp0]; (try constructorm* _ ∧ _) <;> first | omega | linarith)
      (by m5s [e0, e1, e2, hl4, lc, tc, la, lb, ta, tb, hma, hmb]) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Function.update_apply, hl4], fun y h4 h5' h6 => ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h4, h5', h6, hloc y h4 h5' h6]
    · simp [Function.update_apply, Expr.val, h5, e0, e1, e2, hl4, hmc, tc, hma, hmb, ta, tb, Finset.sum_range_succ]
    · simpa using hm
    · rfl
  · intro σ1 r1 hl4 h; exact h
  · intro j σ1 r1 hj hl4 h
    have e3 : σ1.loc 3 = n := by rw [h.1 3 (by omega) (by omega) (by omega)]; simp [frame]
    exact ⟨trivial, by simpa [Expr.val] using e3, trivial⟩
  · simp [Expr.cost]; nlinarith
  · intro σ1 r1 ⟨hloc, h5, hm, hr⟩
    subst hr
    refine h2q3m5_lastSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Expr.val, h5], hm, rfl⟩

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
# H2 / Q3, marg `umap` (M5): the call environment (`pw`, `dec`, `dot`) of the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after `dec`: digits, nonzero flags, digit weights. -/
def m5DecMem (μ : ℕ → ℤ) (x b n out : ℕ) : ℕ → ℤ := fun z =>
  if out ≤ z ∧ z < out+n then ((h2q3m5Dg x b (z-out) : ℕ) : ℤ)
  else if out+n ≤ z ∧ z < out+2*n then (if h2q3m5Dg x b (z-out-n) = 0 then 0 else 1)
  else if out+2*n ≤ z ∧ z < out+3*n then (((h2q3m5Dg x b (z-out-2*n))*b^(z-out-2*n) : ℕ) : ℤ)
  else μ z

/-- The memory after `pw`. -/
def m5PwMem (μ : ℕ → ℤ) (b n tab : ℕ) : ℕ → ℤ := fun z =>
  if tab ≤ z ∧ z < tab+n+1 then ((b^(z-tab) : ℕ) : ℤ) else μ z

/-- The calls: `a+1 = pw`, `a+2 = dec`, `a+3 = dot`. -/
def m5E (a : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = a+1 then args.getD 0 0
    else if p = a+2 then h2q3m5Acc (fun t => (μ (args.getD 5 0+t)).toNat) (args.getD 0 0)
      (args.getD 1 0) (args.getD 2 0) (args.getD 2 0)
    else ∑ i ∈ Finset.range (args.getD 3 0), (μ (args.getD 0 0+i)).toNat *
      (μ (args.getD 1 0+i)).toNat * (μ (args.getD 2 0+i)).toNat
  Mf := fun p args μ =>
    if p = a+1 then m5PwMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
    else if p = a+2 then m5DecMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)
    else μ
  Rf := fun p args r =>
    if p = a+1 then r ∪ m3cells (args.getD 2 0) (args.getD 1 0+1)
    else if p = a+2 then r ∪ m3cells (args.getD 4 0) (3*args.getD 2 0)
    else r
  Tc := fun p args =>
    if p = a+1 then 40*args.getD 1 0+60
    else if p = a+2 then args.getD 2 0*(30*args.getD 1 0+210)+40
    else 60*args.getD 3 0+40

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

theorem m5_ok_pw (hP : P[a+1]? = some h2q3m5PwBody) (es : List Expr) (x : ℕ) (s : SlSt)
    (b n tab : ℕ) (hes : es.map (slEv s.ρ) = [b, n, tab]) (hrok : ∀ e ∈ es, slRok s.ρ B e)
    (hd : d < lim.depth) (hS : Std lim) (hb : 1 ≤ b) (hsp : tab+n+1 ≤ lim.space)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (m5E a) lim P d B (.call (a+1) es x) s := by
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, ite_true, List.getD_cons_zero, List.getD_cons_succ]
    exact Set.subset_union_left
  · simp only [hes, m5E, ite_true, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_pw_meets (d := d+1) hP s.μ r0 b n tab hS hb hsp hbn).mono le_rfl ?_
    rintro ret μ' r' ⟨hret, hout, hlive, hcell⟩
    refine ⟨hret, ?_, Set.union_subset (hr0.trans hlive) ?_⟩
    · funext z
      unfold m5PwMem
      split_ifs with h
      · have := (hcell (z-tab) (by omega)).1
        rwa [show tab + (z-tab) = z by omega] at this
      · exact hout z (by omega)
    · intro z ⟨h1, h2⟩
      have := (hcell (z.toNat-tab) (by omega)).2
      have e : ((tab+(z.toNat-tab) : ℕ) : ℤ) = z := by omega
      rwa [e] at this

theorem m5_ok_dec (hP : P[a+2]? = some h2q3m5DecBody) (es : List Expr) (x' : ℕ) (s : SlSt)
    (x b n pw out perm : ℕ) (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm])
    (hrok : ∀ e ∈ es, slRok s.ρ B e) (hd : d < lim.depth) (hS : Std lim) (hb : 2 ≤ b)
    (hx : x < b^n) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, s.μ (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ s.r)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space)
    (hperm : ∀ t < b, ∃ y : ℕ, s.μ (perm+t) = (y : ℤ) ∧ y < b ∧ ((perm+t : ℕ) : ℤ) ∈ s.r)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space) :
    Sm.ok (m5E a) lim P d B (.call (a+2) es x') s := by
  have hne : a+2 ≠ a+1 := by omega
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, hne, ite_true, ite_false, List.getD_cons_zero, List.getD_cons_succ]
    exact Set.subset_union_left
  · simp only [hes, m5E, hne, ite_true, ite_false, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_dec_meets (d := d+1) hP s.μ r0 x b n pw out perm
      (fun t => (s.μ (perm+t)).toNat) hS hb hx (fun t ht => ?_) hbn hsp
      (fun k hk => ⟨(hpm k hk).1, hr0 (hpm k hk).2⟩) hpo hpl
      (fun t ht => ?_) hpoo hpeS).mono le_rfl ?_
    · obtain ⟨y, h1, h2, -⟩ := hperm t ht; simp only [h1, Int.toNat_natCast]; exact h2
    · obtain ⟨y, h1, h2, h3⟩ := hperm t ht
      exact ⟨by simp [h1], hr0 h3⟩
    rintro ret μ' r' ⟨hret, hout, hlive, hcell⟩
    refine ⟨hret, ?_, Set.union_subset (hr0.trans hlive) ?_⟩
    · funext z
      unfold m5DecMem
      by_cases h1 : out ≤ z ∧ z < out+n
      · rw [if_pos h1]
        have := (hcell (z-out) (by omega)).1
        rwa [show out + (z-out) = z by omega] at this
      rw [if_neg h1]
      by_cases h2 : out+n ≤ z ∧ z < out+2*n
      · rw [if_pos h2]
        have := (hcell (z-out-n) (by omega)).2.1
        rwa [show out + n + (z-out-n) = z by omega] at this
      rw [if_neg h2]
      by_cases h3 : out+2*n ≤ z ∧ z < out+3*n
      · rw [if_pos h3]
        have := (hcell (z-out-2*n) (by omega)).2.2.1
        rwa [show out + 2*n + (z-out-2*n) = z by omega] at this
      rw [if_neg h3]
      exact hout z (by omega)
    · intro z ⟨h1, h2⟩
      have hz : z = ((z.toNat : ℕ) : ℤ) := by omega
      rw [hz]
      by_cases g1 : z.toNat < out+n
      · have := (hcell (z.toNat-out) (by omega)).2.2.2.1
        rwa [show out + (z.toNat-out) = z.toNat by omega] at this
      by_cases g2 : z.toNat < out+2*n
      · have := (hcell (z.toNat-out-n) (by omega)).2.2.2.2.1
        rwa [show out + n + (z.toNat-out-n) = z.toNat by omega] at this
      · have := (hcell (z.toNat-out-2*n) (by omega)).2.2.2.2.2
        rwa [show out + 2*n + (z.toNat-out-2*n) = z.toNat by omega] at this

theorem m5_ok_dot (hP : P[a+3]? = some h2q3m5DotBody) (es : List Expr) (x' : ℕ) (s : SlSt)
    (pa pb pc n : ℕ) (hes : es.map (slEv s.ρ) = [pa, pb, pc, n])
    (hrok : ∀ e ∈ es, slRok s.ρ B e) (hd : d < lim.depth) (hS : Std lim)
    (hA : ∀ i < n, 0 ≤ s.μ (pa+i) ∧ ((pa+i : ℕ) : ℤ) ∈ s.r)
    (hB' : ∀ i < n, 0 ≤ s.μ (pb+i) ∧ ((pb+i : ℕ) : ℤ) ∈ s.r)
    (hC : ∀ i < n, 0 ≤ s.μ (pc+i) ∧ ((pc+i : ℕ) : ℤ) ∈ s.r)
    (hsp : pa+n ≤ lim.space ∧ pb+n ≤ lim.space ∧ pc+n ≤ lim.space)
    (hAB : ∀ i < n, (((s.μ (pa+i)).toNat * (s.μ (pb+i)).toNat : ℕ) : ℤ) ≤ lim.word)
    (hsum : ((∑ i ∈ Finset.range n, (s.μ (pa+i)).toNat * (s.μ (pb+i)).toNat *
      (s.μ (pc+i)).toNat : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (m5E a) lim P d B (.call (a+3) es x') s := by
  have hne1 : a+3 ≠ a+1 := by omega
  have hne2 : a+3 ≠ a+2 := by omega
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, hne1, hne2, ite_true, ite_false]
    exact subset_rfl
  · simp only [hes, m5E, hne1, hne2, ite_true, ite_false, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_dot_meets (d := d+1) hP s.μ r0 pa pb pc n (fun i => (s.μ (pa+i)).toNat)
      (fun i => (s.μ (pb+i)).toNat) (fun i => (s.μ (pc+i)).toNat) hS
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hA i hi).1], hr0 (hA i hi).2⟩)
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hB' i hi).1], hr0 (hB' i hi).2⟩)
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hC i hi).1], hr0 (hC i hi).2⟩) hsp hAB hsum).mono
      le_rfl ?_
    rintro ret μ' r' ⟨hret, rfl, rfl⟩
    exact ⟨hret, rfl, hr0⟩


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
# H2 / Q3, marg `umap` (M5): the program

Frame `[u, kt, um, ws]`. Registers: `4 n, 5 h, 6 L, 7 j, 8 catJ, 9 cat, 10 Σρ, 11 pw2, 12 perm5,
13 id5, 14 id2, 15 ltr, 16 ba, 17 bb, 18 5^n, 19 rank, 20 row, 21 code, 22 Σnz, 23 prefix,
24 shell, 25 flag, 26 outside code, 27 junk, 28 catalog row, 29.. temporaries`.
Scratch at `ws`: `pw5 (n+1)`, `pw2 (n+1)`, `perm5 (5)`, `id5 (5)`, `id2 (2)`, then the three arrays
`ltr`, `ba`, `bb` of `3n` cells (digits, nonzero flags, digit weights).
Callees: `a+1 = pw`, `a+2 = dec`, `a+3 = dot`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- One shell of a prefix of a word: the resolved count of the shell against `ρ_d`. -/
def m5ShellBody (a : ℕ) : List Sm :=
  [.ld 29 (((v 28 +' v 7) -' v 24) -' k 1), .ld 30 ((v 28 +' v 7) -' v 24),
   .call (a+2) [v 29, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+2) [v 30, k 2, v 4, v 11, v 17, v 14] 27,
   .call (a+3) [v 15 +' v 4, v 16, v 16, v 4] 31,
   .call (a+3) [v 15 +' v 4, v 16, v 17, v 4] 32,
   .set 31 (v 31 -' v 32),
   .ld 33 ((v 0 +' k 11) +' v 24),
   .cset (.lt (v 31) (v 33)) 25 (k 1), .cset (.lt (v 33) (v 31)) 25 (k 1)]

/-- Start of a prefix: clear the flag, the catalog row. -/
def m5PreP : List Sm := [.set 25 (k 0), .set 28 (v 8 +' ((v 6 +' k 2) *' v 23))]

/-- End of a prefix: the outside code of the word. -/
def m5PostP (a : ℕ) : List Sm :=
  [.ld 30 (v 28), .call (a+2) [v 30, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+3) [v 15 +' (k 2 *' v 4), v 16, v 16, v 4] 31, .set 26 (v 21 -' v 31)]

/-- The address of the entry of the current row and prefix. -/
def m5Cell : Expr := (v 2 +' (v 20 *' v 9)) +' v 23

/-- The slot table address of the current prefix and outside code. -/
def m5KtAddr : Expr := (v 1 +' (v 23 *' v 18)) +' v 26

/-- The store of the entry. -/
def m5Store : Stmt :=
  .ite (Cn.eq (v 25) (k 0)).cond (.store m5Cell (M m5KtAddr)) (smStmt [.stm1 m5Cell (k 0)])

/-- One prefix of a word. -/
def m5PBody (a : ℕ) : Stmt :=
  smStmt m5PreP ;; (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)) ;; (smStmt (m5PostP a) ;; m5Store))

/-- The word-level pass: all prefixes, then the next row. -/
def m5Pass (a : ℕ) : Stmt :=
  Stmt.for 23 (v 9) (m5PBody a) ;; smStmt [.set 20 (v 20 +' k 1)]

/-- The decoding of word `r` and its test. -/
def m5W1 (a : ℕ) : List Sm :=
  [.call (a+2) [v 19, k 5, v 4, v 3, v 15, v 12] 21,
   .call (a+2) [v 21, k 5, v 4, v 3, v 15, v 13] 27,
   .call (a+3) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 22]

/-- The test: the word is a profile word. -/
def m5Test : Cn := .eq (v 4 +' v 10) (v 5 +' v 22)

/-- One rank. -/
def m5RBody (a : ℕ) : Stmt := smStmt (m5W1 a) ;; Stmt.ite m5Test.cond (m5Pass a) .skip

/-- The sum of `ρ`. -/
def m5SumBody : List Sm := [.ld 27 ((v 0 +' k 11) +' v 24), .set 10 (v 10 +' v 27)]

/-- The setup: context, addresses, tables. -/
def m5Setup (a : ℕ) : List Sm :=
  [.ld 4 (v 0), .ld 5 (v 0 +' k 1), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 0 +' k 4),
   .ld 9 (v 0 +' k 5),
   .set 11 ((v 3 +' v 4) +' k 1), .set 12 (((v 3 +' (k 2 *' v 4)) +' k 2)),
   .set 13 (v 12 +' k 5), .set 14 (v 13 +' k 5), .set 15 (v 14 +' k 2),
   .set 16 (v 15 +' (k 3 *' v 4)), .set 17 (v 16 +' (k 3 *' v 4)),
   .st (v 12) (k 0), .st (v 12 +' k 1) (k 1), .st (v 12 +' k 2) (k 3), .st (v 12 +' k 3) (k 2),
   .st (v 12 +' k 4) (k 4),
   .st (v 13) (k 0), .st (v 13 +' k 1) (k 1), .st (v 13 +' k 2) (k 2), .st (v 13 +' k 3) (k 3),
   .st (v 13 +' k 4) (k 4), .st (v 14) (k 0), .st (v 14 +' k 1) (k 1),
   .call (a+1) [k 5, v 4, v 3] 27, .call (a+1) [k 2, v 4, v 11] 27,
   .ld 18 (v 3 +' v 4), .set 10 (k 0)]

/-- The procedure. -/
def m5Main (a : ℕ) : Stmt :=
  smStmt (m5Setup a) ;; (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody) ;; Stmt.for 19 (v 18) (m5RBody a))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the configuration, register and table predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The numbers of a run. -/
structure M5C (lim : Limits) (B : ℕ) where
  u : ℕ
  kt : ℕ
  um : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L : ℕ
  j : ℕ
  catJ : ℕ
  cat : ℕ
  top : ℕ
  din : ℕ
  hS : Std lim
  hBw : (B : ℤ) ≤ lim.word
  hBs : lim.space ≤ B
  h5B : 5^n ≤ B
  hnB : n*(L+3)+200 ≤ B
  hj : j ≤ L
  hkt : kt+cat*5^n ≤ top
  hctx : u+11+3*(L+1) ≤ top
  hcat : catJ+(L+2)*cat ≤ top
  htop : top ≤ um
  hum : um+din*cat ≤ ws
  hws : ws+((n+2)^2+4*(n+L+4)+16) ≤ lim.space

namespace M5C

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The addresses of the scratch. -/
def pw2 : ℕ := c.ws+c.n+1
def pm5 : ℕ := c.ws+2*c.n+2
def i5 : ℕ := c.ws+2*c.n+7
def i2 : ℕ := c.ws+2*c.n+12
def ltr : ℕ := c.ws+2*c.n+14
def ba : ℕ := c.ws+5*c.n+14
def bb : ℕ := c.ws+8*c.n+14
def en : ℕ := c.ws+11*c.n+14

theorem en_le : c.en ≤ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) := by
  unfold en; nlinarith [Nat.zero_le c.L, Nat.zero_le c.n]

theorem en_sp : c.en ≤ lim.space := by
  have := c.en_le; have := c.hws; omega

end M5C

/-- The registers of the run (all but the loop variables and temporaries). -/
def M5Regs {lim : Limits} {B : ℕ} (c : M5C lim B) (s : SlSt) : Prop :=
  s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.ρ 4 = c.n ∧ s.ρ 5 = c.h ∧
  s.ρ 6 = c.L ∧ s.ρ 7 = c.j ∧ s.ρ 8 = c.catJ ∧ s.ρ 9 = c.cat ∧ s.ρ 11 = c.pw2 ∧ s.ρ 12 = c.pm5 ∧
  s.ρ 13 = c.i5 ∧ s.ρ 14 = c.i2 ∧ s.ρ 15 = c.ltr ∧ s.ρ 16 = c.ba ∧ s.ρ 17 = c.bb ∧
  s.ρ 18 = 5^c.n

/-- The tables of the scratch: powers of `5` and `2`, the permutation and the identities. -/
def M5Tabs {lim : Limits} {B : ℕ} (c : M5C lim B) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ k ≤ c.n, μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ r) ∧
  (∀ k ≤ c.n, μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 2, μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ r)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): step lemmas for the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section



theorem m5DecMem_out {μ : ℕ → ℤ} {x b n out z : ℕ} (h : z < out ∨ out+3*n ≤ z) :
    m5DecMem μ x b n out z = μ z := by
  unfold m5DecMem; split_ifs <;> first | omega | rfl

theorem m5DecMem_dg {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) := by
  unfold m5DecMem; rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]

theorem m5DecMem_nz {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) := by
  unfold m5DecMem; rw [if_neg (by omega), if_pos (by omega)]
  simp only [show out+n+k-out-n = k by omega]

theorem m5DecMem_dp {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) := by
  unfold m5DecMem; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show out+2*n+k-out-2*n = k by omega]

theorem m5PwMem_out {μ : ℕ → ℤ} {b n tab z : ℕ} (h : z < tab ∨ tab+n+1 ≤ z) :
    m5PwMem μ b n tab z = μ z := by
  unfold m5PwMem; rw [if_neg (by omega)]

theorem m5PwMem_val {μ : ℕ → ℤ} {b n tab k : ℕ} (hk : k ≤ n) :
    m5PwMem μ b n tab (tab+k) = ((b^k : ℕ) : ℤ) := by
  unfold m5PwMem; rw [if_pos (by omega)]; simp

theorem m3cells_mem {a l z : ℕ} : ((z : ℕ) : ℤ) ∈ m3cells a l ↔ a ≤ z ∧ z < a+l := by
  simp only [m3cells, Set.mem_setOf_eq]; constructor <;> intro h <;> omega


theorem m5E_Odec (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).O (a+2) args μ =
    h2q3m5Acc (fun t => (μ (args.getD 5 0+t)).toNat) (args.getD 0 0) (args.getD 1 0)
      (args.getD 2 0) (args.getD 2 0) := by
  simp [m5E]

theorem m5E_Odot (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).O (a+3) args μ =
    ∑ i ∈ Finset.range (args.getD 3 0), (μ (args.getD 0 0+i)).toNat *
      (μ (args.getD 1 0+i)).toNat * (μ (args.getD 2 0+i)).toNat := by
  simp [m5E]

theorem m5E_Mpw (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+1) args μ =
    m5PwMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) := by
  simp [m5E]

theorem m5E_Mdec (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+2) args μ =
    m5DecMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 4 0) := by
  simp [m5E]

theorem m5E_Mdot (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+3) args μ = μ := by
  simp [m5E]

theorem m5E_Tdec (a : ℕ) (args : List ℕ) : (m5E a).Tc (a+2) args =
    args.getD 2 0*(30*args.getD 1 0+210)+40 := by
  simp [m5E]

theorem m5E_Tdot (a : ℕ) (args : List ℕ) : (m5E a).Tc (a+3) args = 60*args.getD 3 0+40 := by
  simp [m5E]

theorem m5E_Rpw (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+1) args r =
    r ∪ m3cells (args.getD 2 0) (args.getD 1 0+1) := by
  simp [m5E]

theorem m5E_Rdec (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+2) args r =
    r ∪ m3cells (args.getD 4 0) (3*args.getD 2 0) := by
  simp [m5E]

theorem m5E_Rdot (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+3) args r = r := by
  simp [m5E]

/-- Bounds of a dot product of indicator-like arrays. -/
theorem m5_dotbnd (n : ℕ) (A B C : ℕ → ℕ) (hA : ∀ i < n, A i ≤ 1) (hB : ∀ i < n, B i ≤ 1)
    (hC : ∀ i < n, C i ≤ 1) :
    (∀ i < n, A i * B i ≤ 1) ∧ ∑ i ∈ Finset.range n, A i * B i * C i ≤ n := by
  refine ⟨fun i hi => by have := hA i hi; have := hB i hi; nlinarith, ?_⟩
  calc ∑ i ∈ Finset.range n, A i * B i * C i ≤ ∑ i ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have := hA i hi'; have := hB i hi'; have := hC i hi'
          calc A i * B i * C i ≤ 1*1*1 := Nat.mul_le_mul (Nat.mul_le_mul ‹_› ‹_›) ‹_›
            _ = 1 := rfl
    _ = n := by simp

section QT

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

/-- A block is safe, within `T` steps, and ends in a state with `Q`. -/
def smOkQT (l : List Sm) (s : SlSt) (T : ℕ) (Q : SlSt → Prop) : Prop :=
  smOk E lim P d B l s ∧ smCost E l s ≤ T ∧ Q (smRun E l s)

theorem smOkQT_nil {s : SlSt} {T : ℕ} {Q : SlSt → Prop} (h : Q s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E [] s T Q := ⟨trivial, Nat.zero_le _, h⟩

theorem smOkQT_cons {a : Sm} {l : List Sm} {s : SlSt} {T T1 T2 : ℕ} {Q : SlSt → Prop}
    (hok : a.ok E lim P d B s) (hc : a.cost E s ≤ T1)
    (hrest : ∀ s', s' = a.step E s → smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s' T2 Q)
    (hT : T1 + T2 ≤ T) : smOkQT (lim := lim) (P := P) (d := d) (B := B) E (a :: l) s T Q := by
  obtain ⟨h1, h2, h3⟩ := hrest _ rfl
  exact ⟨⟨hok, h1⟩, by simp only [smCost]; omega, h3⟩

theorem HT.smQT (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (pre : SlSt → Prop) (T : ℕ)
    (Q : SlSt → SlSt → Prop)
    (h : ∀ s, pre s → smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T (Q s)) :
    HT lim P d (smStmt l) pre (fun _ => T) Q := by
  intro s r0 hr hs
  obtain ⟨h1, h2, h3⟩ := h s hs
  refine (smIEnds E hB l s r0 hr h1).mono h2 ?_
  rintro σ' r' ⟨rfl, hr'⟩
  exact ⟨_, h3, rfl, hr'⟩

end QT

/-- The side conditions of the checks. -/
macro "m5ok" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Sm.ok, slEv, slRok, Function.update_apply, $ts,*] <;>
    (try (constructorm* _ ∧ _)) <;> first | omega | assumption))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): one shell of a prefix of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Everything installed: the three leaves. -/
structure M5Inst (P : Program) (a : ℕ) : Prop where
  pw : P[a+1]? = some h2q3m5PwBody
  dec : P[a+2]? = some h2q3m5DecBody
  dot : P[a+3]? = some h2q3m5DotBody

/-- The state at the start of the shell `dd`. -/
structure M5ShIn {lim : Limits} {B : ℕ} (c : M5C lim B) (s : SlSt) (dd row m1 m0 rho : ℕ)
    (nzv : ℕ → ℕ) : Prop where
  regs : M5Regs c s
  tabs : M5Tabs c s.μ s.r
  r24 : s.ρ 24 = dd
  r28 : s.ρ 28 = row
  hdd : dd < c.j
  hrow : row+c.L+2 ≤ c.top
  mk1 : s.μ (row+c.j-dd-1) = (m1 : ℤ) ∧ ((row+c.j-dd-1 : ℕ) : ℤ) ∈ s.r ∧ m1 < 2^c.n
  mk0 : s.μ (row+c.j-dd) = (m0 : ℤ) ∧ ((row+c.j-dd : ℕ) : ℤ) ∈ s.r ∧ m0 < 2^c.n
  hrho : s.μ (c.u+11+dd) = (rho : ℤ) ∧ ((c.u+11+dd : ℕ) : ℤ) ∈ s.r
  nz : ∀ k < c.n, s.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ nzv k ≤ 1 ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r

/-- The two dot products of a shell. -/
def m5Dot (n : ℕ) (nzv : ℕ → ℕ) (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, nzv k * h2q3m5Dg x 2 k * h2q3m5Dg y 2 k


section

variable {lim : Limits} {P : Program} {d B a : ℕ}

set_option maxHeartbeats 4000000 in
theorem m5_shell (c : M5C lim B) (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (dd row m1 m0 rho : ℕ) (nzv : ℕ → ℕ) (h : M5ShIn c s dd row m1 m0 rho nzv) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5ShellBody a) s (700*c.n+500) (fun s' =>
      (∀ y, y ≠ 25 → y ≠ 27 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
      s'.ρ 25 = (if m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 = rho then s.ρ 25 else 1) ∧
      (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → (z < c.bb ∨ c.bb+3*c.n ≤ z) → s'.μ z = s.μ z) ∧
      s.r ⊆ s'.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩, ⟨tw5, tw2, tpm, ti5, ti2⟩,
    r24, r28, hdd, hrow, ⟨hm1, hl1, hx1⟩, ⟨hm0, hl0, hx0⟩, ⟨hrh, hlr⟩, hnz⟩ := h
  have hB := c.hBs; have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum
  have hctx := c.hctx; have hws := c.hws; have hsp0 := c.en_sp; have hnB := c.hnB; have h5B := c.h5B
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) h5B
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) c.hBw
  unfold m5ShellBody
  -- step 1
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · m5ok [r28, r7, r24, hm1, hl1]
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 29 m1 := by
    rw [e1]; simp [Sm.step, slEv, r28, r7, r24, hm1]
  have μ1 : s1.μ = s.μ := by rw [e1]; rfl
  have rr1 : s1.r = s.r := by rw [e1]; rfl
  -- step 2
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · m5ok [ρ1, μ1, rr1, r28, r7, r24, hm0, hl0]
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update (Function.update s.ρ 29 m1) 30 m0 := by
    rw [e2, ← ρ1]; simp [Sm.step, slEv, ρ1, Function.update_apply, r28, r7, r24, hm0, μ1]
  have μ2 : s2.μ = s.μ := by rw [e2]; exact μ1
  have rr2 : s2.r = s.r := by rw [e2]; exact rr1
  have hbit : ∀ x k, h2q3m5Dg x 2 k ≤ 1 := fun x k => by
    have := Nat.mod_lt (x / 2^k) (by norm_num : 0 < 2); unfold h2q3m5Dg; omega
  -- step 3: the first mask
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 700*c.n+500-10-10-(c.n*270+50)) ?_ ?_
    (fun s3 e3 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 29, k 2, v 4, v 11, v 16, v 14] 27 s2 m1 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, ρ2, Function.update_apply, r4, r11, r14, r16])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hx1 hword (by omega)
      (fun k hk => by rw [μ2, rr2]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ2]; exact (ti2 t ht).1, ht, by rw [rr2]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨v3, ρ3⟩ : ∃ v, s3.ρ = Function.update s2.ρ 27 v := ⟨_, by rw [e3]; rfl⟩
  have μ3 : s3.μ = m5DecMem s.μ m1 2 c.n c.ba := by
    rw [e3]; simp [Sm.step, m5E_Mdec, slEv, ρ2, Function.update_apply, r4, r11, r14, r16, μ2]
  have rr3 : s3.r = s.r ∪ m3cells c.ba (3*c.n) := by
    rw [e3]; simp [Sm.step, m5E_Rdec, slEv, ρ2, Function.update_apply, r4, r11, r14, r16, rr2]

  have hr3 : s.r ⊆ s3.r := by rw [rr3]; exact Set.subset_union_left
  -- step 4: the second mask
  have μ3o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s3.μ z = s.μ z := fun z hz => by
    rw [μ3]; exact m5DecMem_out hz
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)) ?_ ?_
    (fun s4 e4 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 30, k 2, v 4, v 11, v 17, v 14] 27 s3 m0 2 c.n c.pw2 c.bb c.i2
      (by simp [slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hx0 hword (by omega)
      (fun k hk => by rw [μ3o _ (by omega), rr3]; exact ⟨(tw2 k hk).1, Or.inl (tw2 k hk).2⟩)
      (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ3o _ (by omega)]; exact (ti2 t ht).1, ht,
        by rw [rr3]; exact Or.inl (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨v4, ρ4⟩ : ∃ v, s4.ρ = Function.update s3.ρ 27 v := ⟨_, by rw [e4]; rfl⟩
  have μ4 : s4.μ = m5DecMem s3.μ m0 2 c.n c.bb := by
    rw [e4]; simp [Sm.step, m5E_Mdec, slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17]
  have rr4 : s4.r = s3.r ∪ m3cells c.bb (3*c.n) := by
    rw [e4]; simp [Sm.step, m5E_Rdec, slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17]
  have hμ4 : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → (z < c.bb ∨ c.bb+3*c.n ≤ z) → s4.μ z = s.μ z :=
    fun z h1 h2 => by rw [μ4, m5DecMem_out h2]; exact μ3o z h1
  have hba : ∀ k < c.n, s4.μ (c.ba+k) = ((h2q3m5Dg m1 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ4, m5DecMem_out (by omega), μ3, m5DecMem_dg hk]
  have hbb : ∀ k < c.n, s4.μ (c.bb+k) = ((h2q3m5Dg m0 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ4, m5DecMem_dg hk]
  have hr4 : s.r ⊆ s4.r := by rw [rr4]; exact hr3.trans Set.subset_union_left
  have hlba : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s4.r := fun k hk => by
    rw [rr4, rr3]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hlbb : ∀ k < c.n, ((c.bb+k : ℕ) : ℤ) ∈ s4.r := fun k hk => by
    rw [rr4]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnz4 : ∀ k < c.n, s4.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s4.r :=
    fun k hk => ⟨by rw [hμ4 _ (by omega) (by omega)]; exact (hnz k hk).1, hr4 (hnz k hk).2.2⟩
  have hdotsp : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.bb+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hdsp1 : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hdsp2 : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.bb+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hd1 := m5_dotbnd c.n nzv (fun i => h2q3m5Dg m1 2 i) (fun i => h2q3m5Dg m1 2 i)
    (fun i hi => (hnz i hi).2.1) (fun i _ => hbit _ _) (fun i _ => hbit _ _)
  have hd2 := m5_dotbnd c.n nzv (fun i => h2q3m5Dg m1 2 i) (fun i => h2q3m5Dg m0 2 i)
    (fun i hi => (hnz i hi).2.1) (fun i _ => hbit _ _) (fun i _ => hbit _ _)
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  -- step 5: the first dot product
  have e5v : ∑ i ∈ Finset.range c.n, (s4.μ (c.ltr+c.n+i)).toNat * (s4.μ (c.ba+i)).toNat *
      (s4.μ (c.ba+i)).toNat = m5Dot c.n nzv m1 m1 := by
    unfold m5Dot
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hnz4 i hi').1, hba i hi']; simp

  have e5hes : ∀ x : ℕ, ([v 15 +' v 4, v 16, v 16, v 4] : List Expr).map (slEv s4.ρ) =
      [c.ltr+c.n, c.ba, c.ba, c.n] := fun x => by
    simp [slEv, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16]
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60))
    ?_ ?_ (fun s5 e5 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 16, v 16, v 4] 31 s4 (c.ltr+c.n) c.ba c.ba c.n
      (e5hes 0) ?_ hd c.hS ?_ ?_ ?_ hdsp1 ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16] <;> omega
    · intro i hi; rw [(hnz4 i hi).1]; exact ⟨by positivity, (hnz4 i hi).2⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [(hnz4 i hi).1, hba i hi]
      have := hd1.1 i hi
      simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast this) h1W
    · have := hd1.2
      rw [e5v]; exact le_trans (by exact_mod_cast this) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ4, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨ρ5⟩ : Nonempty (s5.ρ = Function.update s4.ρ 31 (m5Dot c.n nzv m1 m1)) := ⟨by
    rw [e5]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e5hes 0, List.getD_cons_zero, List.getD_cons_succ]
    exact e5v⟩
  have μ5 : s5.μ = s4.μ := by rw [e5]; simp [Sm.step, m5E_Mdot]
  have rr5 : s5.r = s4.r := by rw [e5]; simp [Sm.step, m5E_Rdot]

  have e6v : ∑ i ∈ Finset.range c.n, (s5.μ (c.ltr+c.n+i)).toNat * (s5.μ (c.ba+i)).toNat *
      (s5.μ (c.bb+i)).toNat = m5Dot c.n nzv m1 m0 := by
    unfold m5Dot
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [μ5, (hnz4 i hi').1, hba i hi', hbb i hi']; simp
  have e6hes : ([v 15 +' v 4, v 16, v 17, v 4] : List Expr).map (slEv s5.ρ) =
      [c.ltr+c.n, c.ba, c.bb, c.n] := by
    simp [slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16, r17]
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60))
    ?_ ?_ (fun s6 e6 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 16, v 17, v 4] 32 s5 (c.ltr+c.n) c.ba c.bb c.n
      e6hes ?_ hd c.hS ?_ ?_ ?_ hdsp2 ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16, r17] <;> omega
    · intro i hi; rw [μ5, (hnz4 i hi).1, rr5]; exact ⟨by positivity, (hnz4 i hi).2⟩
    · intro i hi; rw [μ5, hba i hi, rr5]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [μ5, hbb i hi, rr5]; exact ⟨by positivity, hlbb i hi⟩
    · intro i hi; rw [μ5, (hnz4 i hi).1, hba i hi]
      have := hd1.1 i hi
      simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast this) h1W
    · have := hd2.2
      rw [e6v]; exact le_trans (by exact_mod_cast this) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨ρ6⟩ : Nonempty (s6.ρ = Function.update s5.ρ 32 (m5Dot c.n nzv m1 m0)) := ⟨by
    rw [e6]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e6hes, List.getD_cons_zero, List.getD_cons_succ]
    exact e6v⟩
  have μ6 : s6.μ = s4.μ := by rw [e6]; simp [Sm.step, m5E_Mdot, μ5]
  have rr6 : s6.r = s4.r := by rw [e6]; simp [Sm.step, m5E_Rdot, rr5]
  -- step 7: the count
  have hle : m5Dot c.n nzv m1 m0 ≤ m5Dot c.n nzv m1 m1 := by
    unfold m5Dot
    refine Finset.sum_le_sum fun i hi => ?_
    have hb1 := hbit m1 i; have hb0 := hbit m0 i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h | h <;> rw [h]
    · simp
    · simpa using Nat.mul_le_mul_left (nzv i) hb0
  have hdm : m5Dot c.n nzv m1 m1 ≤ c.n := hd1.2
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10)
    ?_ ?_ (fun s7 e7 => ?_) (by omega)
  · m5ok [ρ6, ρ5]
  · simp [Sm.cost, Expr.cost]
  have ρ7 : s7.ρ = Function.update s6.ρ 31 (m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0) := by
    rw [e7]; simp [Sm.step, slEv, ρ6, ρ5, Function.update_apply]
  have μ7 : s7.μ = s4.μ := by rw [e7, ← μ6]; rfl
  have rr7 : s7.r = s4.r := by rw [e7, ← rr6]; rfl
  -- step 8: the profile entry
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10-10)
    ?_ ?_ (fun s8 e8 => ?_) (by omega)
  · have hz := hμ4 (c.u+11+dd) (by omega) (by omega)
    have hlr' : ((c.u:ℤ) + 11 + dd) ∈ s4.r := by exact_mod_cast hr4 hlr
    m5ok [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, r0, r24, μ7, rr7, hz, hrh, hlr']
  · simp [Sm.cost, Expr.cost]
  have ρ8 : s8.ρ = Function.update s7.ρ 33 rho := by
    rw [e8]; simp only [Sm.step]; congr 1
    simp [slEv, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r0, r24, μ7, hμ4 (c.u+11+dd) (by omega) (by omega), hrh]
  have μ8 : s8.μ = s4.μ := by rw [e8, ← μ7]; rfl
  have rr8 : s8.r = s4.r := by rw [e8, ← rr7]; rfl

  have hρ8 : ∀ y, y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 27 → y ≠ 29 → y ≠ 30 → s8.ρ y = s.ρ y := by
    intro y h1 h2 h3 h4 h5 h6
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, Function.update_apply, h1, h2, h3, h4, h5, h6]
  have h8_31 : s8.ρ 31 = m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 := by
    simp [ρ8, ρ7, Function.update_apply]
  have h8_33 : s8.ρ 33 = rho := by simp [ρ8, Function.update_apply]
  have h1B : 1 ≤ B := by omega
  -- steps 9 and 10: the flag
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10-10-10)
    ?_ ?_ (fun s9 e9 => ?_) (by omega)
  · simp [Sm.ok, Cn.ok, Cn.b, slEv, slRok, h8_31, h8_33, h1B]
  · simp [Sm.cost, Cn.cost, Expr.cost]
  have ρ9 : s9.ρ = if m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 < rho then Function.update s8.ρ 25 1
      else s8.ρ := by
    rw [e9]; simp [Sm.step, Cn.b, slEv, h8_31, h8_33]
  have μ9 : s9.μ = s4.μ := by rw [e9, ← μ8]; rfl
  have rr9 : s9.r = s4.r := by rw [e9, ← rr8]; rfl
  have h9_31 : s9.ρ 31 = m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 := by
    rw [ρ9]; split_ifs <;> simp [h8_31, Function.update_apply]
  have h9_33 : s9.ρ 33 = rho := by
    rw [ρ9]; split_ifs <;> simp [h8_33, Function.update_apply]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s10 e10 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, Cn.ok, Cn.b, slEv, slRok, h9_31, h9_33, h1B]
  · simp [Sm.cost, Cn.cost, Expr.cost]
  have ρ10 : s10.ρ = if rho < m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 then Function.update s9.ρ 25 1
      else s9.ρ := by
    rw [e10]; simp [Sm.step, Cn.b, slEv, h9_31, h9_33]
  have μ10 : s10.μ = s4.μ := by rw [e10, ← μ9]; rfl
  have rr10 : s10.r = s4.r := by rw [e10, ← rr9]; rfl
  refine ⟨fun y h25 h27 h29 h30 h31 h32 h33 => ?_, ?_, fun z h1 h2 => ?_, ?_⟩
  · rw [ρ10, ρ9]
    have := hρ8 y h31 h32 h33 h27 h29 h30
    split_ifs <;> simp [Function.update_apply, h25, this]
  · rw [ρ10, ρ9]
    have h8_25 : s8.ρ 25 = s.ρ 25 := hρ8 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    split_ifs <;> simp [Function.update_apply, h8_25] <;> omega
  · rw [μ10]; exact hμ4 z h1 h2
  · rw [rr10]; exact hr4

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
# H2 / Q3, marg `umap` (M5): the invariants shared by the loops, and the static facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The static part of the state: registers, tables, agreement with the original memory outside
the map table and the scratch, and the original live set. -/
def M5St (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt) : Prop :=
  M5Regs c s ∧ M5Tabs c s.μ s.r ∧
  (∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) →
    s.μ z = mem0 z) ∧ live0 ⊆ s.r

/-- The indicator array of the word at `ltr+n`. -/
def M5Nz (s : SlSt) (nzv : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ nzv k ≤ 1 ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r

theorem M5St.frame {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s s' : SlSt} (h : M5St c mem0 live0 s)
    (lo : ℕ) (hlo : c.ltr ≤ lo)
    (hμ : ∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < lo ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r)
    (hρ : ∀ y, (y ≤ 9 ∨ (11 ≤ y ∧ y ≤ 18)) → s'.ρ y = s.ρ y) : M5St c mem0 live0 s' := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, hag, hl⟩ := h
  have hen := c.en_le
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hws := c.hws
  have hμ' : ∀ z, c.ws ≤ z → z < c.ltr → s'.μ z = s.μ z := fun z h1 h2 => by
    refine hμ z (Or.inr ?_) (Or.inl (by omega))
    have := c.hum; omega
  refine ⟨⟨by rw [hρ 0 (by omega)]; exact r0, by rw [hρ 1 (by omega)]; exact r1,
    by rw [hρ 2 (by omega)]; exact r2, by rw [hρ 3 (by omega)]; exact r3,
    by rw [hρ 4 (by omega)]; exact r4, by rw [hρ 5 (by omega)]; exact r5,
    by rw [hρ 6 (by omega)]; exact r6, by rw [hρ 7 (by omega)]; exact r7,
    by rw [hρ 8 (by omega)]; exact r8, by rw [hρ 9 (by omega)]; exact r9,
    by rw [hρ 11 (by omega)]; exact r11, by rw [hρ 12 (by omega)]; exact r12,
    by rw [hρ 13 (by omega)]; exact r13, by rw [hρ 14 (by omega)]; exact r14,
    by rw [hρ 15 (by omega)]; exact r15, by rw [hρ 16 (by omega)]; exact r16,
    by rw [hρ 17 (by omega)]; exact r17, by rw [hρ 18 (by omega)]; exact r18⟩,
    ⟨fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw5 k hk).1, hr (tw5 k hk).2⟩,
     fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw2 k hk).1, hr (tw2 k hk).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tpm t ht).1, hr (tpm t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti5 t ht).1, hr (ti5 t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti2 t ht).1, hr (ti2 t ht).2⟩⟩,
    fun z h1 h2 => by
      rw [hμ z h1 (by rcases h2 with h | h; exacts [Or.inl (by omega), Or.inr (by omega)])]; exact hag z h1 h2,
    hl.trans hr⟩

theorem M5Nz.frame {s s' : SlSt} {nzv : ℕ → ℕ} (h : M5Nz c s nzv)
    (hμ : ∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) (hr : s.r ⊆ s'.r) : M5Nz c s' nzv := by
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  intro k hk
  obtain ⟨h1, h2, h3⟩ := h k hk
  exact ⟨by rw [hμ (c.ltr+c.n+k) (Or.inl (by omega))]; exact h1, h2, hr h3⟩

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
# H2 / Q3, marg `umap` (M5): the loop over the shells of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The flag after `n` shells: `1` once a count differs. -/
def m5fl (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if f d = g d then m5fl f g d else 1

theorem m5fl_eq_zero (f g : ℕ → ℕ) : ∀ n, m5fl f g n = 0 ↔ ∀ d < n, f d = g d
  | 0 => by simp [m5fl]
  | n+1 => by
    rw [m5fl]
    by_cases h : f n = g n
    · rw [if_pos h, m5fl_eq_zero f g n]
      constructor
      · intro h1 d hd; rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h2 | rfl
        exacts [h1 d h2, h]
      · intro h1 d hd; exact h1 d (by omega)
    · rw [if_neg h]
      simp only [one_ne_zero, false_iff, not_forall]
      exact ⟨n, by omega, h⟩

/-- The resolved count of shell `d` of prefix `p` in `w`. -/
def m5cnt {U : UnitSpec} (Ac : UnitAct U) (p : Ac.Pre) (w : Word U.n) (d : ℕ) : ℕ :=
  if h : d < U.L+1 then resolvedIn (Ac.pshell p ⟨d, h⟩) w else 0

/-- The profile entry `d`. -/
def m5rho {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (d : ℕ) : ℕ := if h : d < U.L+1 then ρ ⟨d, h⟩ else 0

section

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The static facts of a unit and its run. -/
structure M5Sem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem0 : ℕ → ℤ) (live0 : Set ℤ) : Prop where
  hn : c.n = U.n
  hL : c.L = U.L
  hj : c.j = Ac.j
  hcat : c.cat = (U.catalog Ac.j).length
  hbnd : H2Q3SBnd U Ac ρ
  lvl : ∀ (p : Ac.Pre) (t : ℕ), t ≤ Ac.j →
    mem0 (c.catJ+(c.L+2)*p.val+(Ac.j-t)) = (h2Q3Mask (histLevel Ac.j (Ac.pre p) t) : ℤ) ∧
      ((c.catJ+(c.L+2)*p.val+(Ac.j-t) : ℕ) : ℤ) ∈ live0
  rho : ∀ d : Fin (U.L+1), mem0 (c.u+11+d.val) = (ρ d : ℤ) ∧ ((c.u+11+d.val : ℕ) : ℤ) ∈ live0
  ktv : H2Q3MKeyTab U Ac ρ S mem0 c.kt
  ktl : ∀ z < c.cat*5^c.n, ((c.kt+z : ℕ) : ℤ) ∈ live0

variable {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample}
  {mem0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The dot-product count of a shell is the resolved count. -/
theorem m5_dot_cnt (A B' : Finset (Fin U.n)) (w : Word U.n) :
    m5Dot U.n (m5nz w) (h2Q3Mask A) (h2Q3Mask A) - m5Dot U.n (m5nz w) (h2Q3Mask A) (h2Q3Mask B') =
      resolvedIn (A \ B') w := by
  rw [m5resolved_sdiff]
  unfold m5Dot
  congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_ <;> have hk' := Finset.mem_range.mp hk <;>
    rw [m5mask_dg _ _ hk'] <;> try rw [m5mask_dg _ _ hk']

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
# H2 / Q3, marg `umap` (M5): the shell loop of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem smOkQT_mono {E : SmEnv} {lim : Limits} {P : Program} {d B : ℕ} {l : List Sm} {s : SlSt}
    {T : ℕ} {Q Q' : SlSt → Prop} (h : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T Q)
    (hQ : ∀ s', Q s' → Q' s') : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T Q' :=
  ⟨h.1, h.2.1, hQ _ h.2.2⟩

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The invariant of the shell loop at round `dd`. -/
def M5ShInv (hI : M5Inst P a) (w : Word U.n) (p : Ac.Pre) (row : ℕ) (s0 : SlSt) (dd : ℕ)
    (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ s.ρ 28 = row ∧
  s.ρ 25 = m5fl (m5cnt Ac p w) (m5rho ρ) dd ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → s.μ z = s0.μ z) ∧ s0.r ⊆ s.r ∧
  (∀ y, y ≤ 23 ∨ y = 28 → s.ρ y = s0.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_shell_step (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (p : Ac.Pre) (row : ℕ) (hrow : row = c.catJ+(c.L+2)*p.val) (s0 : SlSt) (dd : ℕ)
    (hdd : dd < c.j) (s : SlSt) (hinv : M5ShInv c ρ mem0 live0 hI w p row s0 dd s) (hr24 : s.ρ 24 = dd) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5ShellBody a) s (700*c.n+500)
      (fun s' => s'.ρ 24 = dd ∧
        M5ShInv c ρ mem0 live0 hI w p row s0 (dd+1) ⟨Function.update s'.ρ 24 (dd+1), s'.μ, s'.r⟩) := by
  obtain ⟨hst, hnz, h28, hfl, hμ0, hr0, hρ0⟩ := hinv
  have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hctx := c.hctx; have hkt := c.hkt
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow2 : row+c.L+2 ≤ c.top := by
    have : (c.L+2)*(p.val+1) ≤ (c.L+2)*c.cat := Nat.mul_le_mul_left _ hpc
    nlinarith
  have hddL : dd < U.L+1 := by rw [← sem.hL]; omega
  have hddj : dd < Ac.j := by rw [← sem.hj]; exact hdd
  have lv1 := sem.lvl p (dd+1) (by omega)
  have lv0 := sem.lvl p dd (by omega)
  have hrh := sem.rho ⟨dd, hddL⟩
  have ag := hst.2.2.1
  have e1 : row+c.j-dd-1 = c.catJ+(c.L+2)*p.val+(Ac.j-(dd+1)) := by rw [hrow, sem.hj]; omega
  have e0 : row+c.j-dd = c.catJ+(c.L+2)*p.val+(Ac.j-dd) := by rw [hrow, sem.hj]; omega
  have hsp1 : row+c.j-dd-1 < c.um := by omega
  have hsp0 : row+c.j-dd < c.um := by omega
  have hspu : c.u+11+dd < c.um := by omega
  have hin : M5ShIn c s dd row (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1)))
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) dd)) (ρ ⟨dd, hddL⟩) (m5nz w) :=
    { regs := hst.1, tabs := hst.2.1, r24 := hr24, r28 := h28, hdd := hdd, hrow := hrow2
      mk1 := ⟨by rw [ag _ (Or.inl hsp1) (Or.inl (by omega)), e1]; exact lv1.1,
        by rw [e1]; exact hst.2.2.2 lv1.2, by rw [sem.hn]; exact m5mask_lt _⟩
      mk0 := ⟨by rw [ag _ (Or.inl hsp0) (Or.inl (by omega)), e0]; exact lv0.1,
        by rw [e0]; exact hst.2.2.2 lv0.2, by rw [sem.hn]; exact m5mask_lt _⟩
      hrho := ⟨by rw [ag _ (Or.inl hspu) (Or.inl (by omega))]; exact hrh.1, hst.2.2.2 hrh.2⟩
      nz := hnz }
  refine smOkQT_mono (m5_shell c hI hd s dd row _ _ _ (m5nz w) hin) ?_
  rintro s' ⟨h1, h2, h3, h4⟩
  have hdot : m5Dot c.n (m5nz w) (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1)))
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1))) - m5Dot c.n (m5nz w)
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1))) (h2Q3Mask (histLevel Ac.j (Ac.pre p) dd)) =
      m5cnt Ac p w dd := by
    rw [sem.hn, m5_dot_cnt]
    simp [m5cnt, hddL, UnitAct.pshell]
  have hrr : ρ ⟨dd, hddL⟩ = m5rho ρ dd := by simp [m5rho, hddL]
  have e24 : s'.ρ 24 = dd := by rw [h1 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]; exact hr24
  refine ⟨e24, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) ?_ h4 ?_
    · intro z _ hz; exact h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
        (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact h1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) |>.trans (by rfl)
  · refine M5Nz.frame c hnz ?_ h4
    intro z hz
    exact h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
      (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; rw [h1 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact h28
  · simp only [Function.update_apply]
    rw [if_neg (by omega), h2, hdot, hrr, hfl, m5fl]
  · intro z hz
    rw [h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
      (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)]
    exact hμ0 z hz
  · exact hr0.trans h4
  · intro y hy
    simp only [Function.update_apply]
    rw [if_neg (by omega)]
    rw [h1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hρ0 y hy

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
# H2 / Q3, marg `umap` (M5): the shell loop as a triple
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m5fl_le (f g : ℕ → ℕ) : ∀ n, m5fl f g n ≤ 1
  | 0 => by simp [m5fl]
  | n+1 => by rw [m5fl]; split_ifs; exacts [m5fl_le f g n, le_rfl]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_shloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (p : Ac.Pre) (row : ℕ)
    (hrow : row = c.catJ+(c.L+2)*p.val) :
    HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)))
      (fun s => M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ s.ρ 28 = row ∧ s.ρ 25 = 0)
      (fun _ => c.j*(700*c.n+520)+10)
      (fun s s' => M5St c mem0 live0 s' ∧ M5Nz c s' (m5nz w) ∧ s'.ρ 28 = row ∧
        (s'.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        s'.ρ 25 ≤ 1 ∧ (∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, y ≤ 23 ∨ y = 28 → s'.ρ y = s.ρ y)) := by
  intro s0 r0 hr hs0
  obtain ⟨hst, hnz, h28, h25⟩ := hs0
  have hjL := c.hj; have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hjB : c.j ≤ B := by omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 7) c.j
    (smStmt (m5ShellBody a)) (M5ShInv c ρ mem0 live0 hI w p row s0) (fun _ => 700*c.n+500)
    (fun j hj s hinv => by
      refine ⟨by simp [slRok], ?_⟩
      simp only [slEv, hinv.1.1.2.2.2.2.2.2.2.1])
    (fun dd hdd => by
      refine HT.smQT (m5E a) hB _ _ (700*c.n+500) _ ?_
      rintro s ⟨hinv, hr24⟩
      exact m5_shell_step c ρ mem0 live0 hI hd sem w p row hrow s0 dd hdd s hinv hr24)
    (le_trans (by exact_mod_cast hjB) c.hBw)
  refine (key s0 r0 hr ?_).mono (by
    have h7 : (v 7).cost = 1 := by simp [Expr.cost]
    simp only [h7, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, fun y hy => ?_⟩
    · refine M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl) subset_rfl ?_
      intro y hy; simp only [Function.update_apply]; rw [if_neg (by omega)]
    · exact hnz
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h28
    · simp only [Function.update_apply]; rw [if_neg (by omega), h25]; rfl
    · intro z _; rfl
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · rintro σ' r' ⟨s', hpost, rfl, hr'⟩
    obtain ⟨-, hst', hnz', h28', hfl, hμ, hr0, hρ⟩ := hpost
    refine ⟨s', ⟨hst', hnz', h28', ?_, ?_, hμ, hr0, hρ⟩, rfl, hr'⟩
    · rw [hfl, m5fl_eq_zero]
      constructor
      · intro h d hd'
        have := h d.val (by rw [sem.hj]; exact hd')
        simpa [m5cnt, m5rho, d.2] using this
      · intro h d hd'
        have hd2 : d < U.L+1 := by rw [← sem.hL]; omega
        have := h ⟨d, hd2⟩ (by rw [← sem.hj]; exact hd')
        simpa [m5cnt, m5rho, hd2] using this
    · rw [hfl]; exact m5fl_le _ _ _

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
# H2 / Q3, marg `umap` (M5): the outside code of a word at the end of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The weight array of the word at `ltr+2n`. -/
def M5Dp (s : SlSt) (dpv : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+2*c.n+k) = (dpv k : ℤ) ∧ ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s.r


theorem m5_dg2_le (x k : ℕ) : h2q3m5Dg x 2 k ≤ 1 := by
  have := Nat.mod_lt (x / 2^k) (by norm_num : 0 < 2); unfold h2q3m5Dg; omega

set_option maxHeartbeats 4000000 in
theorem m5_postp (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (p : Ac.Pre) (row : ℕ) (hrow : row = c.catJ+(c.L+2)*p.val) (s : SlSt)
    (hst : M5St c mem0 live0 s) (h28 : s.ρ 28 = row) (h21 : s.ρ 21 = h2Q3WordCode w)
    (hdp : M5Dp c s (fun k => h2q3m5Ltr w k * 5^k)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5PostP a) s (400*c.n+200) (fun s' =>
      s'.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
      (∀ y, y ≠ 26 → y ≠ 27 → y ≠ 30 → y ≠ 31 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum
  have hws := c.hws; have hsp0 := c.en_sp; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hctx := c.hctx
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) h5B
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow2 : row+c.L+2 ≤ c.top := by
    have : (c.L+2)*(p.val+1) ≤ (c.L+2)*c.cat := Nat.mul_le_mul_left _ hpc
    nlinarith
  have lvj := sem.lvl p Ac.j le_rfl
  have e0 : row = c.catJ+(c.L+2)*p.val+(Ac.j-Ac.j) := by rw [hrow]; omega
  set E : Finset (Fin U.n) := histLevel Ac.j (Ac.pre p) Ac.j with hE
  have hmx : h2Q3Mask E < 2^c.n := by rw [sem.hn]; exact m5mask_lt _
  have hmem : s.μ row = (h2Q3Mask E : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega)), e0]; exact lvj.1
  have hmeml : ((row : ℕ) : ℤ) ∈ s.r := by rw [e0]; exact hl0 lvj.2
  have hcodeB : h2Q3WordCode w < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt w
  unfold m5PostP
  -- step 1
  refine smOkQT_cons _ (T1 := 10) (T2 := 400*c.n+200-10) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · m5ok [h28, hmem, hmeml]
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 30 (h2Q3Mask E) := by
    rw [e1]; simp [Sm.step, slEv, h28, hmem]
  have μ1 : s1.μ = s.μ := by rw [e1]; rfl
  have rr1 : s1.r = s.r := by rw [e1]; rfl
  -- step 2: the bits of the erased mask
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 400*c.n+200-10-(c.n*270+50)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 30, k 2, v 4, v 11, v 16, v 14] 27 s1 (h2Q3Mask E) 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, ρ1, Function.update_apply, r4, r11, r14, r16])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hmx hword (by omega)
      (fun k hk => by rw [μ1, rr1]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ1]; exact (ti2 t ht).1, ht, by rw [rr1]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5DecMem s.μ (h2Q3Mask E) 2 c.n c.ba := by
    rw [e2]; simp [Sm.step, m5E_Mdec, slEv, ρ1, Function.update_apply, r4, r11, r14, r16, μ1]
  have rr2 : s2.r = s.r ∪ m3cells c.ba (3*c.n) := by
    rw [e2]; simp [Sm.step, m5E_Rdec, slEv, ρ1, Function.update_apply, r4, r11, r14, r16, rr1]
  have hμ2o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2]; exact m5DecMem_out hz
  have hba : ∀ k < c.n, s2.μ (c.ba+k) = ((h2q3m5Dg (h2Q3Mask E) 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5DecMem_dg hk]
  have hlba : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact Set.subset_union_left
  have hdp2 : ∀ k < c.n, s2.μ (c.ltr+2*c.n+k) = ((h2q3m5Ltr w k * 5^k : ℕ) : ℤ) ∧
      ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s2.r := fun k hk =>
    ⟨by rw [hμ2o _ (Or.inl (by omega))]; exact (hdp k hk).1, hr2 (hdp k hk).2⟩
  -- the sum
  have hdpb : ∀ k, h2q3m5Ltr w k * 5^k ≤ h2Q3WordCode w := fun k => by
    by_cases hk : k < U.n
    · rw [h2q3m5_code_eq]
      exact Finset.single_le_sum (f := fun k => h2q3m5Ltr w k * 5^k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    · simp [h2q3m5Ltr, hk]
  have hsum : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k = h2Q3WordCode w := by
    rw [sem.hn, h2q3m5_code_eq]
  have hsum2 : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k *
      h2q3m5Dg (h2Q3Mask E) 2 k ≤ h2Q3WordCode w := by
    rw [← hsum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := m5_dg2_le (h2Q3Mask E) k
    calc h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k
        ≤ h2q3m5Ltr w k * 5^k * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl this) this
      _ = _ := by ring
  have e3v : ∑ i ∈ Finset.range c.n, (s2.μ (c.ltr+2*c.n+i)).toNat * (s2.μ (c.ba+i)).toNat *
      (s2.μ (c.ba+i)).toNat = ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k *
        h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hdp2 i hi').1, hba i hi']; simp only [Int.toNat_natCast]

  have hdsp : c.ltr+2*c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have e3hes : ([v 15 +' (k 2 *' v 4), v 16, v 16, v 4] : List Expr).map (slEv s2.ρ) =
      [c.ltr+2*c.n, c.ba, c.ba, c.n] := by
    simp [slEv, ρ2, ρ1, Function.update_apply, r4, r15, r16]
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hcB : (h2Q3WordCode w : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (hcodeB.le.trans h5B)) c.hBw
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 400*c.n+200-10-(c.n*270+50)-(c.n*60+60))
    ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' (k 2 *' v 4), v 16, v 16, v 4] 31 s2
      (c.ltr+2*c.n) c.ba c.ba c.n e3hes ?_ hd c.hS ?_ ?_ ?_ hdsp ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ2, ρ1, Function.update_apply, r4, r15, r16] <;> omega
    · intro i hi; rw [(hdp2 i hi).1]; exact ⟨by positivity, (hdp2 i hi).2⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [(hdp2 i hi).1, hba i hi]
      simp only [Int.toNat_natCast]
      have := m5_dg2_le (h2Q3Mask E) i
      refine le_trans (by exact_mod_cast (Nat.mul_le_mul_left (h2q3m5Ltr w i * 5^i) this |>.trans (by
        simpa using hdpb i))) hcB
    · rw [e3v]; exact le_trans (by exact_mod_cast hsum2) hcB
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ2, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨ρ3⟩ : Nonempty (s3.ρ = Function.update s2.ρ 31 (∑ k ∈ Finset.range c.n,
      h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k)) := ⟨by
    rw [e3]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e3hes, List.getD_cons_zero, List.getD_cons_succ]
    exact e3v⟩
  have μ3 : s3.μ = s2.μ := by rw [e3]; simp [Sm.step, m5E_Mdot]
  have rr3 : s3.r = s2.r := by rw [e3]; simp [Sm.step, m5E_Rdot]
  have hSE : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k *
      h2q3m5Dg (h2Q3Mask E) 2 k = ∑ k ∈ Finset.range U.n, m5in E k * m5in E k *
        (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k) := by
    rw [sem.hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hdg : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [m5mask_dg E k hk', hdg]; ring
  have hgam := m5_gamma E w
  -- step 4: the outside code
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · have := hsum2
    m5ok [ρ3, ρ2, ρ1, h21]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 26 (h2Q3WordCode w - ∑ k ∈ Finset.range c.n,
      h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k) := by
    rw [e4]; simp [Sm.step, slEv, ρ3, ρ2, ρ1, Function.update_apply, h21]
  have μ4 : s4.μ = s2.μ := by rw [e4, ← μ3]; rfl
  have rr4 : s4.r = s2.r := by rw [e4, ← rr3]; rfl
  have hrk : (Ac.rawKey p w).1 = m5erase E w := by
    funext i; simp [UnitAct.rawKey, m5erase, UnitAct.erased, hE, histLevel]; by_cases h : i ∈ (Ac.pre p).1 <;> simp [h]
  refine ⟨?_, fun y h26 h27 h30 h31 => ?_, fun z hz => ?_, ?_⟩
  · rw [ρ4, hrk]; simp only [Function.update_apply, if_true]
    rw [← hSE] at hgam; omega
  · rw [ρ4]; simp only [Function.update_apply, if_neg h26]
    rw [ρ3]; simp only [Function.update_apply, if_neg h31]
    rw [ρ2]; simp only [Function.update_apply, if_neg h27]
    rw [ρ1]; simp only [Function.update_apply, if_neg h30]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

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
# H2 / Q3, marg `umap` (M5): the store of the map entry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

/-- Copy a cell: `mem[ea] := mem[eb]`. -/
theorem HT.cp (hB : (B : ℤ) ≤ lim.word) (ea eb : Expr) (pre : SlSt → Prop)
    (hpre : ∀ s, pre s → slRok s.ρ B ea ∧ slRok s.ρ B eb ∧ slEv s.ρ ea < lim.space ∧
      slEv s.ρ eb < lim.space ∧ ((slEv s.ρ eb : ℕ) : ℤ) ∈ s.r) :
    HT lim P d (.store ea (M eb)) pre (fun _ => ea.cost+(M eb).cost+1)
      (fun s s' => s' = ⟨s.ρ, Function.update s.μ (slEv s.ρ ea) (s.μ (slEv s.ρ eb)),
        insert ((slEv s.ρ ea : ℕ) : ℤ) s.r⟩) := by
  intro s r0 hr hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpre s hs
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  have hea := slEsr (r := r0) hσ hB ea h1
  have heb := slEsr (r := r0) hσ hB eb h2
  have hM := ESR.load heb h4 rfl (hr h5)
  refine IEnds.storeL (b := slEv s.ρ ea) hea hM h3 le_rfl ?_
  intro σ' hl hm hm'
  refine ⟨_, rfl, ?_, Set.insert_subset_insert hr⟩
  rcases σ' with ⟨l', m'⟩
  simp only [SlSt.σ, State.mk.injEq] at hl hm hm' ⊢
  refine ⟨hl, ?_⟩
  funext y
  by_cases hy : y = slEv s.ρ ea
  · subst hy; simp [hm]
  · simp [Function.update_apply, hy, hm' y hy]

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The entry of word `w` at prefix `p` is the slot or `-1`. -/
def M5StoreOut (S : Ac.Sample) (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s s' : SlSt) : Prop :=
  s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧ ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
  s'.ρ = s.ρ ∧ (∀ z, z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m5_store (hB : (B : ℤ) ≤ lim.word) (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n)
    (p : Ac.Pre) (i : ℕ) :
    HT lim P d m5Store
      (fun s => M5St c mem0 live0 s ∧ s.ρ 20 = i ∧ i < c.din ∧ s.ρ 23 = p.val ∧
        s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 100) (M5StoreOut c ρ S w p i) := by
  have hkt := c.hkt; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have h5B := c.h5B
  have hcell : c.um+i*c.cat+p.val < c.um+c.din*c.cat → True := fun _ => trivial
  have hpk : p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1 < c.cat*5^c.n := by
    have h1 : h2Q3WordCode (Ac.rawKey p w).1 < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt _
    have : (p.val+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hpc
    nlinarith
  refine HT.mono (HT.ite hB (Cn.eq (v 25) (k 0)) (fun s _ => by simp [Cn.ok, slRok])
    (S1 := .store m5Cell (M m5KtAddr)) (S2 := smStmt [.stm1 m5Cell (k 0)])
    (pre := fun s => M5St c mem0 live0 s ∧ s.ρ 20 = i ∧ i < c.din ∧ s.ρ 23 = p.val ∧
        s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
    (T := fun _ => 90) (post := M5StoreOut c ρ S w p i) ?_ ?_) (fun s hs => hs)
    (fun s _ => by simp [Cn.cost, Expr.cost]) (fun s s' _ h => h)
  · -- then branch: the counts agree
    refine HT.mono (HT.cp hB m5Cell m5KtAddr _ (fun s hs => ?_)) (fun s hs => hs.1)
      (fun s _ => by simp [Expr.cost, m5Cell, m5KtAddr]) (fun s s' hs h => ?_)
    · obtain ⟨hst, h20, hi, h23, h26, hiff⟩ := hs
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
        ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
      have hdin : (i+1)*c.cat ≤ c.din*c.cat := Nat.mul_le_mul_right _ hi
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by rw [Nat.add_mul, one_mul] at hdin; exact hdin
      have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
        simp [m5Cell, slEv, r2, r9, h20, h23]
      have eK : slEv s.ρ m5KtAddr = c.kt+(p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1) := by
        simp [m5KtAddr, slEv, r1, r18, h23, h26]; ring
      have hlsp : lim.space ≤ B := c.hBs
      have hk := sem.ktl _ hpk
      rw [eA, eK]
      refine ⟨?_, ?_, ?_, ?_, hl hk⟩
      · simp [slRok, m5Cell, slEv, r2, r9, h20, h23]; omega
      · simp [slRok, m5KtAddr, slEv, r1, r18, h23, h26]; omega
      · omega
      · omega
    · obtain ⟨⟨hst, h20, hi, h23, h26, hiff⟩, hb⟩ := hs
      have h25 : s.ρ 25 = 0 := by have h := hb; simp [Cn.b, Cn.eq, slEv] at h; exact decide_eq_true_iff.mp h
      have hcnt := hiff.mp h25
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
        ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; exact this
      have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
        simp [m5Cell, slEv, r2, r9, h20, h23]
      have eK : slEv s.ρ m5KtAddr = c.kt+(p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1) := by
        simp [m5KtAddr, slEv, r1, r18, h23, h26]; ring
      have hme := m5_map_eq U Ac ρ S sem.hbnd mem0 c.kt sem.ktv w p
      rw [if_pos hcnt] at hme
      subst h
      rw [eA, eK]
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · simp only [Function.update_self]
        rw [ag _ (Or.inl (by omega)) (Or.inl (by omega)), hme, sem.hn]
        congr 1; omega
      · simp
      · intro z hz; simp [Function.update_apply, hz]
      · exact Set.subset_insert _ _
  · -- else branch: the counts differ
    refine HT.smQT (m5E 0) hB _ _ 90 _ ?_
    rintro s ⟨⟨hst, h20, hi, h23, h26, hiff⟩, hb⟩
    have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
      have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this; exact this
    have h25 : s.ρ 25 ≠ 0 := fun h => by
      have h' := hb; simp [Cn.b, Cn.eq, slEv, h] at h'
    have hcnt : ¬ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d :=
      fun h => h25 (hiff.mpr h)
    have hme := m5_map_eq U Ac ρ S sem.hbnd mem0 c.kt sem.ktv w p
    rw [if_neg hcnt] at hme
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
      simp [m5Cell, slEv, r2, r9, h20, h23]
    refine smOkQT_cons _ (T1 := 30) (T2 := 60) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [slRok, m5Cell, slEv, r2, r9, h20, h23]; omega
      · simp [slRok, slEv]
      · rw [eA]; omega
      · simp [slEv]
      · omega
    · simp [Sm.cost, Expr.cost, m5Cell]
    · rw [e1]; simp only [Sm.step, eA]
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · simp [hme, slEv]
      · simp
      · intro z hz; simp [Function.update_apply, hz]
      · exact Set.subset_insert _ _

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
# H2 / Q3, marg `umap` (M5): the body of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state at the start of a prefix of a word. -/
def M5PIn (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 20 = i ∧ i < c.din ∧ s.ρ 21 = h2Q3WordCode w ∧ s.ρ 23 = p.val

theorem m5_prep (sem : M5Sem c U Ac ρ S mem0 live0) (p : Ac.Pre) (s : SlSt)
    (h23 : s.ρ 23 = p.val) (hst : M5St c mem0 live0 s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) m5PreP s 30 (fun s' =>
      s'.ρ = Function.update (Function.update s.ρ 25 0) 28 (c.catJ+(c.L+2)*p.val) ∧
      s'.μ = s.μ ∧ s'.r = s.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
  have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow : c.catJ+(c.L+2)*p.val + c.L + 2 ≤ c.top := by
    have := Nat.mul_le_mul_left (c.L+2) (Nat.succ_le_of_lt hpc)
    rw [Nat.mul_succ] at this
    omega
  unfold m5PreP
  refine smOkQT_cons _ (T1 := 5) (T2 := 25) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  refine smOkQT_cons _ (T1 := 25) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, e1, Sm.step, Function.update_apply, r8, r6, h23]; omega
  · simp [Sm.cost, Expr.cost]
  · rw [e2, e1]; simp [Sm.step, slEv, Function.update_apply, r8, r6, h23]

theorem M5PIn.frame {w : Word U.n} {p : Ac.Pre} {i : ℕ} {s s' : SlSt}
    (h : M5PIn c mem0 live0 w p i s)
    (hμ : ∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r) (hρ : ∀ y, y ≤ 23 → s'.ρ y = s.ρ y) : M5PIn c mem0 live0 w p i s' := by
  obtain ⟨hst, hnz, hdp, h20, hi, h21, h23⟩ := h
  have hum := c.hum
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) hμ hr
    (fun y hy => hρ y (by omega)), ?_, ?_, by rw [hρ 20 (by omega)]; exact h20, hi,
    by rw [hρ 21 (by omega)]; exact h21, by rw [hρ 23 (by omega)]; exact h23⟩
  · intro k hk
    obtain ⟨h1, h2, h3⟩ := hnz k hk
    exact ⟨by rw [hμ _ (Or.inr (by omega)) (Or.inl (by omega))]; exact h1, h2, hr h3⟩
  · intro k hk
    obtain ⟨h1, h3⟩ := hdp k hk
    exact ⟨by rw [hμ _ (Or.inr (by omega)) (Or.inl (by omega))]; exact h1, hr h3⟩

/-- The postcondition of a prefix. -/
def M5PPost (S : Ac.Sample) (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s s' : SlSt) : Prop :=
  M5PIn c mem0 live0 w p i s' ∧ s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧
  ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
  (∀ y, y ≤ 23 → s'.ρ y = s.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_pbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (p : Ac.Pre) (i : ℕ) :
    HT lim P d (m5PBody a) (M5PIn c mem0 live0 w p i)
      (fun _ => c.j*(700*c.n+520)+400*c.n+400) (M5PPost c ρ mem0 live0 S w p i) := by
  have hrow := c.hBs
  set row := c.catJ+(c.L+2)*p.val with hrowdef
  -- the pieces
  have hA : HT lim P d (smStmt m5PreP) (M5PIn c mem0 live0 w p i) (fun _ => 30)
      (fun s s1 => s1.ρ = Function.update (Function.update s.ρ 25 0) 28 row ∧ s1.μ = s.μ ∧
        s1.r = s.r) :=
    HT.smQT (m5E a) hB m5PreP _ 30 _ (fun s hs =>
      m5_prep c ρ mem0 live0 sem p s hs.2.2.2.2.2.2 hs.1)
  have hL : HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 25 = 0 ∧ s.ρ 28 = row)
      (fun _ => c.j*(700*c.n+520)+10)
      (fun s s' => M5PIn c mem0 live0 w p i s' ∧ s'.ρ 28 = row ∧
        (s'.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        (∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, y ≤ 23 → s'.ρ y = s.ρ y)) := by
    refine HT.mono (m5_shloop c ρ mem0 live0 hB hI hd sem w p row rfl) (fun s hs => ?_)
      (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · exact ⟨hs.1.1, hs.1.2.1, hs.2.2, hs.2.1⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      have hfr := hs.1.frame c mem0 live0 (s' := s') (fun z _ hz => h6 z hz) h7
        (fun y hy => h8 y (Or.inl hy))
      exact ⟨hfr, h3, h4, h6, h7, fun y hy => h8 y (Or.inl hy)⟩
  have hP : HT lim P d (smStmt (m5PostP a))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 28 = row)
      (fun _ => 400*c.n+200)
      (fun s s3 => s3.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧ s3.ρ 25 = s.ρ 25 ∧
        M5PIn c mem0 live0 w p i s3 ∧ (∀ z, (z < c.ba ∨ c.en ≤ z) → s3.μ z = s.μ z) ∧
        s.r ⊆ s3.r ∧ (∀ y, y ≤ 23 → s3.ρ y = s.ρ y)) := by
    refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
    obtain ⟨hin, h28⟩ := hs
    refine smOkQT_mono (m5_postp c ρ mem0 live0 hI hd sem w p row rfl s hin.1 h28 hin.2.2.2.2.2.1
      hin.2.2.1) ?_
    rintro s3 ⟨h1, h2, h3, h4⟩
    have hμ : ∀ z, (z < c.ba ∨ c.en ≤ z) → s3.μ z = s.μ z := fun z hz =>
      h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.en] at * <;> omega)
    refine ⟨h1, h2 25 (by omega) (by omega) (by omega) (by omega), ?_, hμ, h4, fun y hy =>
      h2 y (by omega) (by omega) (by omega) (by omega)⟩
    exact hin.frame c mem0 live0 (fun z _ hz => hμ z hz) h4
      (fun y hy => h2 y (by omega) (by omega) (by omega) (by omega))
  have hS : HT lim P d m5Store
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 100) (fun s s' => M5PIn c mem0 live0 w p i s' ∧
        s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧
        ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
        (∀ z, z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, s'.ρ y = s.ρ y)) := by
    refine HT.mono (m5_store c ρ mem0 live0 hB sem w p i) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨hin, h26, hiff⟩ := hs
      exact ⟨hin.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.2, h26, hiff⟩
    · obtain ⟨hin, h26, hiff⟩ := hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hin.2.2.2.2.1)
        rw [Nat.succ_mul] at this; exact this
      have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
      refine ⟨hin.frame c mem0 live0 (fun z hz _ => h4 z (by omega)) h5 (fun y _ => by rw [h3]),
        h1, h2, h4, h5, fun y => by rw [h3]⟩
  have hST : HT lim P d (smStmt (m5PostP a) ;; m5Store)
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 28 = row ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 400*c.n+300) (M5PPost c ρ mem0 live0 S w p i) := by
    refine HT.seq hP hS (fun s hs => ⟨hs.1, hs.2.1⟩) (fun s s3 hs hq => ⟨hq.2.2.1, hq.1, ?_⟩)
      (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
    · rw [hq.2.1]; exact hs.2.2
    · have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hs.1.2.2.2.2.1)
        rw [Nat.succ_mul] at this; exact this
      have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
      refine ⟨t1, t2, t3, fun z hz hne => ?_, q5.trans t5, fun y hy => ?_⟩
      · rw [t4 z hne]; exact q4 z hz
      · rw [t6 y, q6 y hy]
  have hLS : HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)) ;;
      (smStmt (m5PostP a) ;; m5Store))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 25 = 0 ∧ s.ρ 28 = row)
      (fun _ => c.j*(700*c.n+520)+400*c.n+310) (M5PPost c ρ mem0 live0 S w p i) := by
    refine HT.seq hL hST (fun s hs => hs) (fun s s1 hs hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩)
      (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
    refine ⟨t1, t2, t3, fun z hz hne => ?_, q5.trans t5, fun y hy => ?_⟩
    · rw [t4 z hz hne]; exact q4 z hz
    · rw [t6 y hy, q6 y hy]
  refine HT.seq hA hLS (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
  · obtain ⟨q1, q2, q3⟩ := hq
    refine ⟨hs.frame c mem0 live0 (fun z _ _ => by rw [q2]) (by rw [q3]) (fun y hy => ?_), ?_, ?_⟩
    · rw [q1]; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]
    · rw [q1]; simp
    · rw [q1]; simp
  · obtain ⟨q1, q2, q3⟩ := hq
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
    refine ⟨t1, t2, t3, fun z hz hne => ?_, (show s.r ⊆ s1.r by rw [q3]).trans t5, fun y hy => ?_⟩
    · rw [t4 z hz hne, q2]
    · rw [t6 y hy, q1]; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]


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
# H2 / Q3, marg `umap` (M5): the loop over the prefixes of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state of a word (before or after its prefixes) at row `i`. -/
def M5WIn (w : Word U.n) (i : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 20 = i ∧ s.ρ 21 = h2Q3WordCode w

/-- The cell of row `i`, prefix `t`. -/
def m5cell (i t : ℕ) : ℕ := c.um+i*c.cat+t

/-- The invariant of the prefix loop at round `t`. -/
def M5PLInv (w : Word U.n) (i : ℕ) (s0 : SlSt) (t : ℕ) (s : SlSt) : Prop :=
  M5WIn c mem0 live0 w i s ∧ i < c.din ∧
  (∀ t' (h : t' < (U.catalog Ac.j).length), t' < t →
    s.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧
    ((m5cell c i t' : ℕ) : ℤ) ∈ s.r) ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s.μ z = s0.μ z) ∧
  s0.r ⊆ s.r ∧ (∀ y, y ≤ 22 → s.ρ y = s0.ρ y)

theorem M5WIn.upd23 {w : Word U.n} {i : ℕ} {s : SlSt} (h : M5WIn c mem0 live0 w i s) (x : ℕ) :
    M5WIn c mem0 live0 w i ⟨Function.update s.ρ 23 x, s.μ, s.r⟩ := by
  obtain ⟨hst, hnz, hdp, h20, h21⟩ := h
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
    subset_rfl (fun y hy => ?_), hnz, hdp, ?_, ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h20
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h21

theorem M5PIn.of_WIn {w : Word U.n} {p : Ac.Pre} {i : ℕ} {s : SlSt}
    (h : M5WIn c mem0 live0 w i s) (hi : i < c.din) (h23 : s.ρ 23 = p.val) :
    M5PIn c mem0 live0 w p i s := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hi, h.2.2.2.2, h23⟩

set_option maxHeartbeats 4000000 in
theorem m5_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (i : ℕ) :
    HT lim P d (Stmt.for 23 (v 9) (m5PBody a))
      (fun s => M5WIn c mem0 live0 w i s ∧ i < c.din)
      (fun _ => c.cat*(c.j*(700*c.n+520)+400*c.n+410)+10)
      (fun s s' => s'.ρ 23 = c.cat ∧ M5WIn c mem0 live0 w i s' ∧ i < c.din ∧
        (∀ t' (h : t' < (U.catalog Ac.j).length),
          s'.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧ ((m5cell c i t' : ℕ) : ℤ) ∈ s'.r) ∧
        (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s'.μ z = s.μ z) ∧
        s.r ⊆ s'.r ∧ (∀ y, y ≤ 22 → s'.ρ y = s.ρ y)) := by
  intro s0 r0 hr hs0
  obtain ⟨hw0, hi0⟩ := hs0
  have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hcB : c.cat ≤ B := by
    have := Nat.le_mul_of_pos_left c.cat (show 0 < c.L+2 by omega); omega
  have hlen : (U.catalog Ac.j).length = c.cat := sem.hcat.symm
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 23 (v 9) c.cat (m5PBody a)
    (M5PLInv c ρ mem0 live0 w i s0) (fun _ => c.j*(700*c.n+520)+400*c.n+400)
    (fun t ht s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := hinv.1.1.1
      refine ⟨by simp [slRok, r9], by simp [slEv, r9]⟩)
    (fun t ht => by
      have htl : t < (U.catalog Ac.j).length := by omega
      refine HT.mono (m5_pbody c ρ mem0 live0 hB hI hd sem w ⟨t, htl⟩ i) (fun s hs => ?_)
        (fun s _ => le_rfl) (fun s s' hs h => ?_)
      · exact M5PIn.of_WIn c mem0 live0 hs.1.1 hs.1.2.1 hs.2
      · obtain ⟨⟨hin, hi, hprev, hmem, hr1, hρ1⟩, h23⟩ := hs
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h
        have hcell : ∀ t'', t'' < c.cat → m5cell c i t'' < c.ba := by
          intro t'' ht''
          unfold m5cell
          have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
            have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
            rw [Nat.succ_mul] at this; exact this
          have : c.ws ≤ c.ba := by simp [M5C.ba]; omega
          omega
        have h23' : s'.ρ 23 = t := by rw [q6 23 le_rfl, h23]
        refine ⟨h23', ?_⟩
        have hW : M5WIn c mem0 live0 w i s' :=
          ⟨q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1, q1.2.2.2.2.2.1⟩
        refine ⟨hW.upd23 c mem0 live0 (t+1), q1.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro t' ht' hlt
          by_cases he : t' = t
          · subst he; exact ⟨q2, q3⟩
          · have hne : m5cell c i t' ≠ m5cell c i t := by unfold m5cell; omega
            obtain ⟨e1, e2⟩ := hprev t' ht' (by omega)
            refine ⟨?_, q5 e2⟩
            rw [q4 _ (Or.inl (hcell t' (by omega))) hne]; exact e1
        · intro z hz hne
          show s'.μ z = _
          rw [q4 z hz (hne t (by omega))]; exact hmem z hz hne
        · exact hr1.trans q5
        · intro y hy
          show Function.update s'.ρ 23 (t+1) y = _
          rw [Function.update_apply, if_neg (by omega), q6 y (by omega)]; exact hρ1 y hy)
    (by exact le_trans (by exact_mod_cast hcB) hB)
  refine (key s0 r0 hr ?_).mono (by
    have h1 : (v 9).cost = 1 := by simp [Expr.cost]
    simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith) ?_
  · refine ⟨hw0.upd23 c mem0 live0 0, hi0, fun t' _ ht' => absurd ht' (by omega),
      fun z _ _ => rfl, subset_rfl, fun y hy => ?_⟩
    show Function.update s0.ρ 23 0 y = _
    rw [Function.update_apply, if_neg (by omega)]
  · rintro σ' r' ⟨s', ⟨h23, hinv⟩, rfl, hr'⟩
    obtain ⟨hW, hi, hprev, hmem, hr1, hρ1⟩ := hinv
    exact ⟨s', ⟨h23, hW, hi, fun t' h => hprev t' h (by omega), hmem, hr1, hρ1⟩, rfl, hr'⟩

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
# H2 / Q3, marg `umap` (M5): the pass over one profile word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The result of a pass over word `w` at row `i`. -/
def M5PassPost (S : Ac.Sample) (w : Word U.n) (i : ℕ) (s s' : SlSt) : Prop :=
  M5WIn c mem0 live0 w (i+1) s' ∧
  (∀ t' (h : t' < (U.catalog Ac.j).length),
    s'.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧ ((m5cell c i t' : ℕ) : ℤ) ∈ s'.r) ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s'.μ z = s.μ z) ∧
  s.r ⊆ s'.r ∧ (∀ y, y ≤ 19 → s'.ρ y = s.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_pass (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (i : ℕ) (hiB : i+1 ≤ B) :
    HT lim P d (m5Pass a) (fun s => M5WIn c mem0 live0 w i s ∧ i < c.din)
      (fun _ => c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) (M5PassPost c ρ mem0 live0 S w i) := by
  unfold m5Pass
  have hset : HT lim P d (smStmt [.set 20 (v 20 +' k 1)]) (fun s => s.ρ 20 = i) (fun _ => 20)
      (fun s s' => s' = ⟨Function.update s.ρ 20 (i+1), s.μ, s.r⟩) := by
    refine HT.smQT (m5E a) hB _ _ 20 _ (fun s hs => ?_)
    refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp [Sm.ok, slRok, slEv, hs]; omega
    · simp [Sm.cost, Expr.cost]
    · rw [e1]; simp [Sm.step, slEv, hs]
  refine HT.seq (m5_ploop c ρ mem0 live0 hB hI hd sem w i) hset
    (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => by omega) (fun s s1 _ _ => by omega)
    (fun s s1 s2 hs hq hq2 => ?_)
  · rw [hq.2.2.2.2.2.2 20 (by omega)]; exact hs.1.2.2.2.1
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
    rw [hq2]
    refine ⟨⟨?_, q2.2.1, q2.2.2.1, ?_, ?_⟩, q4, q5, q6, fun y hy => ?_⟩
    · exact (M5St.frame c q2.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
        subset_rfl (fun y hy => by
          show Function.update s1.ρ 20 (i+1) y = _
          rw [Function.update_apply, if_neg (by omega)]))
    · simp
    · show Function.update s1.ρ 20 (i+1) 21 = _
      rw [Function.update_apply, if_neg (by omega)]; exact q2.2.2.2.2
    · show Function.update s1.ρ 20 (i+1) y = _
      rw [Function.update_apply, if_neg (by omega), q7 y (by omega)]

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
# H2 / Q3, marg `umap` (M5): the decoding of a rank into a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m5_acc_congr (π π' : ℕ → ℕ) (x b n j : ℕ) (hb : 0 < b) (h : ∀ t < b, π t = π' t) :
    h2q3m5Acc π x b n j = h2q3m5Acc π' x b n j := by
  unfold h2q3m5Acc
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (by unfold h2q3m5Dg; exact Nat.mod_lt _ hb)]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_w1 (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (r : ℕ) (hr : r < 5^c.n)
    (hcode : h2q3m5Acc h2q3m5Pi r 5 c.n c.n = h2Q3WordCode w) (s : SlSt)
    (hst : M5St c mem0 live0 s) (h19 : s.ρ 19 = r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5W1 a) s (800*c.n+400) (fun s' =>
      M5St c mem0 live0 s' ∧ M5Nz c s' (m5nz w) ∧ M5Dp c s' (fun k => h2q3m5Ltr w k * 5^k) ∧
      s'.ρ 21 = h2Q3WordCode w ∧ s'.ρ 22 = c.n - (privSet w).card ∧
      (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have hPi : ∀ t < 5, h2q3m5Pi t < 5 := fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega
  unfold m5W1
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 800*c.n+400-(c.n*360+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 19, k 5, v 4, v 3, v 15, v 12] 21 s r 5 c.n c.ws c.ltr c.pm5
      (by simp [slEv, h19, r4, r3, r15, r12])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hr hword (by omega) (fun k hk => tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨h2q3m5Pi t, (tpm t ht).1, hPi t ht, (tpm t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, h19, r4] <;> omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 21 v := ⟨_, by rw [e1]; rfl⟩
  have hv1 : s1.ρ 21 = h2Q3WordCode w := by
    rw [e1]; simp only [Sm.step, m5E_Odec]
    simp [slEv, h19, r4, r3, r15, r12]
    rw [← hcode]
    refine m5_acc_congr _ _ _ _ _ _ (by norm_num) (fun t ht => ?_)
    rw [tpm t ht |>.1]; simp
  have hvv : v1 = h2Q3WordCode w := by
    have := hv1; rw [ρ1] at this; simpa using this
  subst hvv
  have μ1 : s1.μ = m5DecMem s.μ r 5 c.n c.ltr := by
    rw [e1]; simp [Sm.step, m5E_Mdec, slEv, h19, r4, r3, r15, r12]
  have rr1 : s1.r = s.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e1]; simp [Sm.step, m5E_Rdec, slEv, h19, r4, r3, r15, r12]
  have hμ1o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hcodeB : h2Q3WordCode w < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt w
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 800*c.n+400-(c.n*360+100)-(c.n*360+100))
    ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 21, k 5, v 4, v 3, v 15, v 13] 27 s1 (h2Q3WordCode w) 5 c.n
      c.ws c.ltr c.i5 (by simp [slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ1, Function.update_apply, r4, r3, r15, r13] <;> omega)
      hd c.hS (by norm_num) hcodeB hword (by omega)
      (fun k hk => by rw [hμ1o _ (Or.inl (by omega))]; exact ⟨(tw5 k hk).1, hr1 (tw5 k hk).2⟩)
      (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [hμ1o _ (Or.inl (by omega))]; exact (ti5 t ht).1, ht,
        hr1 (ti5 t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5DecMem s1.μ (h2Q3WordCode w) 5 c.n c.ltr := by
    rw [e2]; simp [Sm.step, m5E_Mdec, slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13]
  have rr2 : s2.r = s1.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e2]; simp [Sm.step, m5E_Rdec, slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13]
  have hμ2o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5DecMem_out hz]; exact hμ1o z hz
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hdg : ∀ k < c.n, s2.μ (c.ltr+k) = ((h2q3m5Ltr w k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_dg hk, this]
  have hnz : ∀ k < c.n, s2.μ (c.ltr+c.n+k) = ((m5nz w k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have e : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_nz hk, e]; unfold m5nz; split_ifs <;> simp
  have hdpv : ∀ k < c.n, s2.μ (c.ltr+2*c.n+k) = ((h2q3m5Ltr w k * 5^k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have e : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_dp hk, e]
  have hlr : ∀ k < 3*c.n, ((c.ltr+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hlr' : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    have := hlr (c.n+k) (by omega); rwa [← add_assoc] at this
  have hnz1 : ∀ k, m5nz w k ≤ 1 := fun k => by unfold m5nz; split_ifs <;> omega
  have e3hes : ([v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s2.ρ) =
      [c.ltr+c.n, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, ρ2, ρ1, Function.update_apply, r4, r15]
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hsum : ∑ i ∈ Finset.range c.n, (s2.μ (c.ltr+c.n+i)).toNat * (s2.μ (c.ltr+c.n+i)).toNat *
      (s2.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, m5nz w k * m5nz w k * m5nz w k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hnz i (Finset.mem_range.mp hi)]; simp only [Int.toNat_natCast]
  have hsum_le : ∑ k ∈ Finset.range c.n, m5nz w k * m5nz w k * m5nz w k ≤ c.n := by
    calc _ ≤ ∑ k ∈ Finset.range c.n, 1 := Finset.sum_le_sum fun k _ => by
          have := hnz1 k
          calc m5nz w k * m5nz w k * m5nz w k ≤ 1 * 1 * 1 :=
            Nat.mul_le_mul (Nat.mul_le_mul this this) this
            _ = 1 := by norm_num
      _ = c.n := by simp
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 800*c.n+400-(c.n*360+100)-(c.n*360+100)-(c.n*60+60))
    ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 22 s2
      (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n e3hes ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, ρ2, ρ1, Function.update_apply, r4, r15] <;> omega
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; simp only [Int.toNat_natCast]
      have := hnz1 i
      exact le_trans (by exact_mod_cast (Nat.mul_le_mul this this)) h1W
    · rw [hsum]; exact le_trans (by exact_mod_cast hsum_le) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ2, ρ1, Function.update_apply, r4] <;> omega
  have ρ3 : s3.ρ = Function.update s2.ρ 22 (∑ k ∈ Finset.range c.n,
      m5nz w k * m5nz w k * m5nz w k) := by
    rw [e3]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e3hes, List.getD_cons_zero, List.getD_cons_succ]
    exact hsum
  have μ3 : s3.μ = s2.μ := by rw [e3]; simp [Sm.step, m5E_Mdot]
  have rr3 : s3.r = s2.r := by rw [e3]; simp [Sm.step, m5E_Rdot]
  have hρ3 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → s3.ρ y = s.ρ y := fun y h1 h2 h3 => by
    rw [ρ3]; simp only [Function.update_apply, if_neg h2]
    rw [ρ2]; simp only [Function.update_apply, if_neg h3]
    rw [ρ1]; simp only [Function.update_apply, if_neg h1]
  have hμ3 : s3.μ = s2.μ := μ3
  refine ⟨?_, ?_, ?_, ?_, ?_, hρ3, fun z hz => by rw [μ3]; exact hμ2o z hz, by rw [rr3]; exact hr2⟩
  · refine M5St.frame c hst0 c.ltr le_rfl (fun z _ hz => by rw [μ3]; exact hμ2o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)]))
      (by rw [rr3]; exact hr2) (fun y hy => hρ3 y (by omega) (by omega) (by omega))
  · intro k hk; rw [μ3, rr3, hnz k hk]
    exact ⟨rfl, hnz1 k, hlr' k hk⟩
  · intro k hk; rw [μ3, rr3, hdpv k hk]
    exact ⟨rfl, by have := hlr (2*c.n+k) (by omega); rwa [← add_assoc] at this⟩
  · rw [ρ3]; simp only [Function.update_apply, if_neg (show (21:ℕ) ≠ 22 by norm_num)]
    rw [ρ2]; simp only [Function.update_apply, if_neg (show (21:ℕ) ≠ 27 by norm_num)]
    rw [ρ1]; simp
  · rw [ρ3]; simp only [Function.update_apply, if_true]
    rw [sem.hn, m5nz3]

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
# H2 / Q3, marg `umap` (M5): the invariant of the rank loop and its body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The profile filter. -/
def m5pred {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (w : Word U.n) : Bool :=
  decide ((privSet w).card+∑ d, ρ d = U.h)

theorem m5_prof {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) :
    h2Q3MProf U ρ = (allWords U.n).filter (m5pred ρ) := rfl

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The filled rows. -/
def M5Cells (S : Ac.Sample) (s : SlSt) (k : ℕ) : Prop :=
  ∀ i p (hi : i < (h2Q3MProf U ρ).length) (hp : p < (U.catalog Ac.j).length), i < k →
    s.μ (m5cell c i p) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get ⟨i, hi⟩) ⟨p, hp⟩ ∧
      ((m5cell c i p : ℕ) : ℤ) ∈ s.r

/-- The invariant of the rank loop before rank `r`. -/
def M5RInv (S : Ac.Sample) (r : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = m5row (allWords U.n) (m5pred ρ) r ∧
  M5Cells c ρ S s (m5row (allWords U.n) (m5pred ρ) r)

theorem M5Cells.frame {s s' : SlSt} {k : ℕ} (h : M5Cells c ρ S s k) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hcat : c.cat = (U.catalog Ac.j).length)
    (hμ : ∀ z, z < c.ltr → s'.μ z = s.μ z) (hr : s.r ⊆ s'.r) : M5Cells c ρ S s' k := by
  intro i p hi hp hik
  obtain ⟨h1, h2⟩ := h i p hi hp hik
  have hum := c.hum
  have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
    have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt (hdin ▸ hi))
    rw [Nat.succ_mul] at this; exact this
  have : c.ws ≤ c.ltr := by simp [M5C.ltr]; omega
  refine ⟨by rw [hμ _ (by unfold m5cell; omega)]; exact h1, hr h2⟩

theorem m5_test_b (n h priv sρ : ℕ) (hp : priv ≤ n) :
    (decide (n + sρ = h + (n - priv)) = decide (priv + sρ = h)) := by
  by_cases e : priv + sρ = h
  · simp [e]; omega
  · simp [e]; omega

theorem m5_acc_rank (U : UnitSpec) (r : ℕ) (hr : r < 5^U.n) (hW : r < (allWords U.n).length) :
    h2q3m5Acc h2q3m5Pi r 5 U.n U.n = h2Q3WordCode ((allWords U.n)[r]'hW) := by
  rw [h2q3m5_rank_code U.n r hr hW]; rfl

/-- The state after decoding the rank. -/
def M5Mid (S : Ac.Sample) (r : ℕ) (w : Word U.n) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 21 = h2Q3WordCode w ∧ s.ρ 22 = c.n - (privSet w).card ∧ s.ρ 19 = r ∧
  s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = m5row (allWords U.n) (m5pred ρ) r ∧
  M5Cells c ρ S s (m5row (allWords U.n) (m5pred ρ) r)

set_option maxHeartbeats 4000000 in
theorem m5_rbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B) (r : ℕ) (hr : r < 5^c.n) :
    HT lim P d (m5RBody a) (fun s => M5RInv c ρ mem0 live0 S r s ∧ s.ρ 19 = r)
      (fun _ => 800*c.n+430 + m5ind (allWords U.n) (m5pred ρ) r *
        (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
      (fun s s' => M5RInv c ρ mem0 live0 S (r+1) s' ∧ s'.ρ 19 = r) := by
  have hr' : r < 5^U.n := by rw [← sem.hn]; exact hr
  have hW : r < (allWords U.n).length := by rw [h2q3m5_len_allWords]; exact hr'
  set w : Word U.n := (allWords U.n)[r]'hW with hw
  have hA : HT lim P d (smStmt (m5W1 a)) (fun s => M5RInv c ρ mem0 live0 S r s ∧ s.ρ 19 = r)
      (fun _ => 800*c.n+400) (fun s s1 => M5Mid c ρ mem0 live0 S r w s1) := by
    refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
    obtain ⟨⟨hst, h10, h20, hcl⟩, h19⟩ := hs
    refine smOkQT_mono (m5_w1 c ρ mem0 live0 hI hd sem w r hr ?_ s hst h19) ?_
    · rw [sem.hn]; exact m5_acc_rank U r hr' hW
    rintro s1 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    refine ⟨q1, q2, q3, q4, q5, ?_, ?_, ?_, hcl.frame c ρ hdin sem.hcat (fun z hz => q7 z (Or.inl hz)) q8⟩
    · rw [q6 19 (by omega) (by omega) (by omega)]; exact h19
    · rw [q6 10 (by omega) (by omega) (by omega)]; exact h10
    · rw [q6 20 (by omega) (by omega) (by omega)]; exact h20
  have hbeq : ∀ s : SlSt, M5Mid c ρ mem0 live0 S r w s → m5Test.b s.ρ = m5pred ρ w := by
    intro s hs
    obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, -⟩, -⟩, -, -, -, h22, -, h10, -⟩ := hs
    simp only [m5Test, Cn.b, Cn.eq, slEv, m5pred, r4, r5, h22, h10]
    rw [hh, sem.hn]
    exact m5_test_b _ _ _ _ (by have := Finset.card_le_univ (privSet w); simpa [sem.hn] using this)
  have hI2 : HT lim P d (Stmt.ite m5Test.cond (m5Pass a) .skip) (M5Mid c ρ mem0 live0 S r w)
      (fun _ => 30 + m5ind (allWords U.n) (m5pred ρ) r * (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
      (fun s s' => M5RInv c ρ mem0 live0 S (r+1) s' ∧ s'.ρ 19 = r) := by
    refine HT.mono (HT.ite hB m5Test (T := fun s => if m5Test.b s.ρ = true then
      (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) else 0) (fun s hs => ?_) ?_ ?_)
      (fun s hs => hs) (fun s hs => ?_) (fun s s' _ h => h)
    · obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, -⟩, -⟩, -, -, -, h22, -, h10, -⟩ := hs
      simp only [Cn.ok, m5Test, slRok, slEv, r4, r5, h22, h10]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [true_and, and_true] <;> first | trivial | omega
    · -- the word is a profile word
      have hrowlt : m5row (allWords U.n) (m5pred ρ) r < r+1 := by
        have := m5row_le (allWords U.n) (m5pred ρ) r; omega
      refine HT.mono (m5_pass c ρ mem0 live0 hB hI hd sem w (m5row (allWords U.n) (m5pred ρ) r)
        (by have := m5row_le (allWords U.n) (m5pred ρ) r
            have := c.h5B; omega)) (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => ?_)
      · obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
        have hp : m5pred ρ w = true := by rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; exact hb
        obtain ⟨hlt, -⟩ := m5row_get (allWords U.n) (m5pred ρ) r hW hp
        exact ⟨⟨hst, hnz, hdp, h20, h21⟩, by rw [hdin, m5_prof]; exact hlt⟩
      · obtain ⟨hm, hb⟩ := hs
        rw [if_pos hb]
      · obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
        have hp : m5pred ρ w = true := by rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; exact hb
        obtain ⟨hlt, hget⟩ := m5row_get (allWords U.n) (m5pred ρ) r hW hp
        obtain ⟨q1, q2, q3, q4, q5⟩ := h
        have hrs := m5row_succ (allWords U.n) (m5pred ρ) r hW
        rw [← hw, hp] at hrs
        refine ⟨⟨q1.1, ?_, ?_, ?_⟩, ?_⟩
        · rw [q5 10 (by omega)]; exact h10
        · rw [q1.2.2.2.1, hrs]; simp
        · intro i' p hi hp' hik
          have hik' : i' < m5row (allWords U.n) (m5pred ρ) r + 1 := by rw [hrs] at hik; simpa using hik
          by_cases he : i' = m5row (allWords U.n) (m5pred ρ) r
          · subst he
            obtain ⟨hmap, hmem⟩ := q2 p hp'
            have hgw : (h2Q3MProf U ρ).get ⟨_, hi⟩ = w := by
              simpa [m5_prof, hw] using hget
            exact ⟨by rw [hmap, hgw], hmem⟩
          · obtain ⟨e1, e2⟩ := hcl i' p hi hp' (by omega)
            have hlt' : i' < m5row (allWords U.n) (m5pred ρ) r := by omega
            have hum := c.hum
            have hm1 : (i'+1)*c.cat ≤ c.din*c.cat :=
              Nat.mul_le_mul_right _ (by rw [hdin]; exact hi)
            have hm2 : (i'+1)*c.cat ≤ (m5row (allWords U.n) (m5pred ρ) r)*c.cat :=
              Nat.mul_le_mul_right _ hlt'
            rw [Nat.succ_mul] at hm1 hm2
            have hws : c.ws ≤ c.ba := by simp [M5C.ba]; omega
            have hpc : p < c.cat := by rw [sem.hcat]; exact hp'
            refine ⟨?_, q4 e2⟩
            rw [q3 _ (Or.inl (by unfold m5cell; omega)) (fun t' ht' => by unfold m5cell; omega)]
            exact e1
        · rw [q5 19 (by omega)]; exact h19
    · -- the word is not a profile word
      refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s _ => trivial) (fun s _ => Nat.zero_le _)
        (fun s s' hs h => ?_)
      obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
      have hp : m5pred ρ w = false := by
        rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; simpa using hb
      have hrs := m5row_succ (allWords U.n) (m5pred ρ) r hW
      rw [← hw, hp] at hrs
      simp only [Bool.false_eq_true, if_false, add_zero] at hrs
      subst h
      exact ⟨⟨hst, h10, by rw [hrs]; exact h20, by rw [hrs]; exact hcl⟩, h19⟩
    · have hb := hbeq s hs
      have hc : m5Test.cost ≤ 28 := by simp [Cn.cost, m5Test, Expr.cost]
      have hind := m5ind_eq (allWords U.n) (m5pred ρ) r hW
      rw [← hw] at hind
      rw [hb]
      by_cases hp : m5pred ρ w = true
      · rw [if_pos hp, hind, if_pos hp]; omega
      · rw [if_neg hp, hind, if_neg hp]; omega
  unfold m5RBody
  exact HT.seq hA hI2 (fun s hs => hs) (fun s s1 _ hq => hq) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 _ _ hq2 => hq2)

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
# H2 / Q3, marg `umap` (M5): the loop over the ranks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M5RInv.upd19 {r : ℕ} {s : SlSt} (h : M5RInv c ρ mem0 live0 S r s) (x : ℕ) :
    M5RInv c ρ mem0 live0 S r ⟨Function.update s.ρ 19 x, s.μ, s.r⟩ := by
  obtain ⟨hst, h10, h20, hcl⟩ := h
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
    subset_rfl (fun y hy => ?_), ?_, ?_, hcl⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h10
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h20

set_option maxHeartbeats 4000000 in
theorem m5_rloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B) :
    HT lim P d (Stmt.for 19 (v 18) (m5RBody a))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = 0)
      (fun _ => 5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10)
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') := by
  have h5B := c.h5B
  have hlen : (allWords U.n).length = 5^c.n := by rw [h2q3m5_len_allWords, sem.hn]
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 18) (5^c.n) (m5RBody a)
    (M5RInv c ρ mem0 live0 S)
    (fun r => 800*c.n+430 + m5ind (allWords U.n) (m5pred ρ) r *
        (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
    (fun r hr s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩ :=
        hinv.1.1
      exact ⟨by simp [slRok, r18], by simp [slEv, r18]⟩)
    (fun r hr => by
      refine HT.mono (m5_rbody c ρ mem0 live0 hB hI hd sem hh hdin hsB hhB r hr) (fun s hs => hs)
        (fun s _ => le_rfl) (fun s s' hs h => ⟨h.2, h.1.upd19 c ρ mem0 live0 (r+1)⟩))
    (le_trans (by exact_mod_cast h5B) hB)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' _ h => h.2)
  · refine ⟨M5St.frame c hs.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
      subset_rfl (fun y hy => ?_), ?_, ?_, ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hs.2.1
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.2]; simp [m5row]
    · intro i p hi hp hik; simp [m5row] at hik
  · have h1 : (v 18).cost = 1 := by simp [Expr.cost]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.sum_mul, m5row_sum (allWords U.n) (m5pred ρ) (5^c.n) hlen.ge]
    rw [← hlen, m5row_full, ← m5_prof, ← hdin]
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
# H2 / Q3, marg `umap` (M5): the setup block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem smCost_append (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
    simp only [List.cons_append, smCost, smRun, smCost_append E l l2]; omega

theorem smOkQT_append (E : SmEnv) (l1 l2 : List Sm) (s : SlSt) (T1 T2 : ℕ) (Q : SlSt → Prop)
    (h : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l1 s T1 (fun s1 =>
      smOkQT (lim := lim) (P := P) (d := d) (B := B) E l2 s1 T2 Q)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E (l1 ++ l2) s (T1+T2) Q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(smOk_append E l1 l2 s).mpr ⟨h1, h3⟩, ?_, by rw [smRun_append]; exact h5⟩
  rw [smCost_append]; omega

end

/-- The first part of the setup: the context and the addresses. -/
def m5SR : List Sm :=
  [.ld 4 (v 0), .ld 5 (v 0 +' k 1), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 0 +' k 4),
   .ld 9 (v 0 +' k 5),
   .set 11 ((v 3 +' v 4) +' k 1), .set 12 (((v 3 +' (k 2 *' v 4)) +' k 2)),
   .set 13 (v 12 +' k 5), .set 14 (v 13 +' k 5), .set 15 (v 14 +' k 2),
   .set 16 (v 15 +' (k 3 *' v 4)), .set 17 (v 16 +' (k 3 *' v 4))]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupR (E : SmEnv) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.kt) (h2 : s.ρ 2 = c.um) (h3 : s.ρ 3 = c.ws)
    (hv : ∀ k < 6, s.μ (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ s.r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5SR s 300 (fun s' =>
      s'.ρ 0 = c.u ∧ s'.ρ 1 = c.kt ∧ s'.ρ 2 = c.um ∧ s'.ρ 3 = c.ws ∧ s'.ρ 4 = c.n ∧ s'.ρ 5 = c.h ∧
      s'.ρ 6 = c.L ∧ s'.ρ 7 = c.j ∧ s'.ρ 8 = c.catJ ∧ s'.ρ 9 = c.cat ∧ s'.ρ 11 = c.pw2 ∧
      s'.ρ 12 = c.pm5 ∧ s'.ρ 13 = c.i5 ∧ s'.ρ 14 = c.i2 ∧ s'.ρ 15 = c.ltr ∧ s'.ρ 16 = c.ba ∧
      s'.ρ 17 = c.bb ∧ (∀ y, (y < 4 ∨ 18 ≤ y) → s'.ρ y = s.ρ y) ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5SR
  have hvk : ∀ k < 6, (s.μ (c.u+k)).toNat = [c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 := fun k hk => by
    rw [(hv k hk).1]; simp
  have hv0 := hv 0 (by norm_num); have hv1 := hv 1 (by norm_num); have hv2 := hv 2 (by norm_num)
  have hv3 := hv 3 (by norm_num); have hv4 := hv 4 (by norm_num); have hv5 := hv 5 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.add_zero] at hv0 hv1 hv2 hv3 hv4 hv5
  have hm0 := hv0.2; have hm1 := hv1.2; have hm2 := hv2.2; have hm3 := hv3.2; have hm4 := hv4.2
  have hm5 := hv5.2
  push_cast at hm0 hm1 hm2 hm3 hm4 hm5
  have e0 : s.μ c.u = (c.n : ℤ) := hv0.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, h0, h3]
    simp (config := {decide := true}) [e0, hv0, hv1, hv2, hv3, hv4, hv5]
    and_intros <;> try omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, e0]
    simp (config := {decide := true}) [hv1, hv2, hv3, hv4, hv5, ep, epm, ei5, ei2, el, eb, ebb]
    refine ⟨by omega, by omega, fun y hy => ?_⟩
    rcases hy with hy | hy <;> simp only [show y ≠ 17 by omega, show y ≠ 16 by omega, show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega, show y ≠ 9 by omega, show y ≠ 8 by omega, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 5 by omega, show y ≠ 4 by omega, if_false]

end

/-- The second part of the setup: the small tables. -/
def m5ST : List Sm :=
  [.st (v 12) (k 0), .st (v 12 +' k 1) (k 1), .st (v 12 +' k 2) (k 3), .st (v 12 +' k 3) (k 2),
   .st (v 12 +' k 4) (k 4),
   .st (v 13) (k 0), .st (v 13 +' k 1) (k 1), .st (v 13 +' k 2) (k 2), .st (v 13 +' k 3) (k 3),
   .st (v 13 +' k 4) (k 4), .st (v 14) (k 0), .st (v 14 +' k 1) (k 1)]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupT (E : SmEnv) (s : SlSt)
    (h12 : s.ρ 12 = c.pm5) (h13 : s.ρ 13 = c.i5) (h14 : s.ρ 14 = c.i2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5ST s 200 (fun s' =>
      s'.ρ = s.ρ ∧ (∀ t < 5, s'.μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 5, s'.μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 2, s'.μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ z, (z < c.pm5 ∨ c.i2+2 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hBs := c.hBs; have hsp0 := c.en_sp
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5ST
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, h12, h13, h14, Function.update_apply]
    simp (config := {decide := true}) []
    and_intros <;> omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, h12, h13, h14]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; interval_cases t <;> simp [Function.update_apply, h2q3m5Pi] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro z hz
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · intro x hx; simp [hx]

end

/-- The third part of the setup: the power tables, `5^n`, the sum. -/
def m5SP (a : ℕ) : List Sm :=
  [.call (a+1) [k 5, v 4, v 3] 27, .call (a+1) [k 2, v 4, v 11] 27,
   .ld 18 (v 3 +' v 4), .set 10 (k 0)]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupP (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (h3 : s.ρ 3 = c.ws) (h4 : s.ρ 4 = c.n) (h11 : s.ρ 11 = c.pw2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SP a) s (160*c.n+400) (fun s' =>
      (∀ k ≤ c.n, s'.μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ k ≤ c.n, s'.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ s'.r) ∧
      s'.ρ 18 = 5^c.n ∧ s'.ρ 10 = 0 ∧ (∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have h5W : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h2W : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) h5W
  unfold m5SP
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 5, v 4, v 3] 27 s 5 c.n c.ws
      (by simp [slEv, h4, h3]) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h3, h4] <;> omega) hd c.hS (by norm_num) (by omega) h5W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4]; omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 27 v := ⟨_, by rw [e1]; rfl⟩
  have μ1 : s1.μ = m5PwMem s.μ 5 c.n c.ws := by
    rw [e1]; simp [Sm.step, m5E_Mpw, slEv, h4, h3]
  have rr1 : s1.r = s.r ∪ m3cells c.ws (c.n+1) := by
    rw [e1]; simp [Sm.step, m5E_Rpw, slEv, h4, h3]
  have hμ1v : ∀ k ≤ c.n, s1.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1]; exact m5PwMem_val hk
  have hμ1o : ∀ z, (z < c.ws ∨ c.ws+c.n+1 ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5PwMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have h11' : s1.ρ 11 = c.pw2 := by rw [ρ1]; simp [Function.update_apply, h11]
  have h4' : s1.ρ 4 = c.n := by rw [ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)-(40*c.n+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 2, v 4, v 11] 27 s1 2 c.n c.pw2
      (by simp [slEv, h4', h11']) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h11', h4'] <;> omega) hd c.hS (by norm_num) (by omega) h2W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4']; omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5PwMem s1.μ 2 c.n c.pw2 := by
    rw [e2]; simp [Sm.step, m5E_Mpw, slEv, h4', h11']
  have rr2 : s2.r = s1.r ∪ m3cells c.pw2 (c.n+1) := by
    rw [e2]; simp [Sm.step, m5E_Rpw, slEv, h4', h11']
  have hμ2o1 : ∀ k ≤ c.n, s2.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5PwMem_out (Or.inl (by omega))]; exact hμ1v k hk
  have hμ2v : ∀ k ≤ c.n, s2.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2]; exact m5PwMem_val hk
  have hμ2o : ∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5PwMem_out (by omega : z < c.pw2 ∨ c.pw2+c.n+1 ≤ z)]; exact hμ1o z (by omega)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hc1 : ∀ k ≤ c.n, ((c.ws+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2, rr1]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hc2 : ∀ k ≤ c.n, ((c.pw2+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have h3' : s2.ρ 3 = c.ws := by
    rw [ρ2, ρ1]; simp [Function.update_apply, h3]
  have h4'' : s2.ρ 4 = c.n := by rw [ρ2, ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h3', h4'']
    and_intros
    all_goals try omega
    all_goals first | trivial | (have := hc1 c.n le_rfl; simpa using this) | (rw [hμ2o1 c.n le_rfl]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 18 (5^c.n) := by
    rw [e3]; simp only [Sm.step, slEv, h3', h4'']
    rw [hμ2o1 c.n le_rfl, Int.toNat_natCast]
  have μ3 : s3.μ = s2.μ := by rw [e3]; rfl
  have rr3 : s3.r = s2.r := by rw [e3]; rfl
  refine smOkQT_cons _ (T1 := 10) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 10 0 := by rw [e4]; simp [Sm.step, slEv]
  have μ4 : s4.μ = s2.μ := by rw [e4]; exact μ3
  have rr4 : s4.r = s2.r := by rw [e4]; exact rr3
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun y h18 h10 h27 => ?_, fun z hz => ?_, ?_⟩
  · rw [μ4, rr4]; exact ⟨hμ2o1 k hk, hc1 k hk⟩
  · rw [μ4, rr4]; exact ⟨hμ2v k hk, hc2 k hk⟩
  · rw [ρ4, ρ3]; simp [Function.update_apply]
  · rw [ρ4]; simp
  · rw [ρ4, ρ3, ρ2, ρ1]; simp [Function.update_apply, h18, h10, h27]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B)

theorem m5Setup_eq : m5Setup a = m5SR ++ m5ST ++ m5SP a := rfl

set_option maxHeartbeats 4000000 in
theorem m5_setup (hI : M5Inst P a) (hd : d < lim.depth) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.kt) (h2 : s.ρ 2 = c.um) (h3 : s.ρ 3 = c.ws)
    (hμ : s.μ = mem0) (hr : s.r = live0)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5Setup a) s (160*c.n+900) (fun s' =>
      M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) := by
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  rw [m5Setup_eq]
  have := smOkQT_append (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SR ++ m5ST) (m5SP a) s
    500 (160*c.n+400) (fun s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) ?_
  · simpa [show 500 + (160*c.n+400) = 160*c.n+900 by omega] using this
  subst hμ hr
  have hR := m5_setupR (P := P) (d := d) c (m5E a) s.μ s.r s h0 h1 h2 h3 hv
  refine smOkQT_append _ _ _ s 300 200 _ (smOkQT_mono hR (fun s1 hq => ?_))
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q11, q12, q13, q14, q15, q16, q17, qρ, qμ, qr⟩ := hq
  refine smOkQT_mono (m5_setupT (P := P) (d := d) c (m5E a) s1 q12 q13 q14) (fun s2 qt => ?_)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := qt
  have h3' : s2.ρ 3 = c.ws := by rw [t1]; exact q3
  have h4' : s2.ρ 4 = c.n := by rw [t1]; exact q4
  have h11' : s2.ρ 11 = c.pw2 := by rw [t1]; exact q11
  refine smOkQT_mono (m5_setupP (P := P) (d := d) c hI hd s2 h3' h4' h11') (fun s3 qp => ?_)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := qp
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hρ : ∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s3.ρ y = s1.ρ y := fun y a b c' => by
    rw [p5 y a b c', t1]
  have hr3 : s.r ⊆ s3.r := (qr.symm ▸ subset_rfl : s.r ⊆ s1.r).trans (t6.trans p7)
  have hr1 : s1.r = s.r := qr
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨p1, p2, ?_, ?_, ?_⟩, ?_, hr3⟩, p4, by rw [hρ 20 (by omega) (by omega) (by omega), qρ 20 (Or.inr (by omega))]⟩
  · rw [hρ 0 (by omega) (by omega) (by omega)]; exact q0
  · rw [hρ 1 (by omega) (by omega) (by omega)]; exact q1
  · rw [hρ 2 (by omega) (by omega) (by omega)]; exact q2
  · rw [hρ 3 (by omega) (by omega) (by omega)]; exact q3
  · rw [hρ 4 (by omega) (by omega) (by omega)]; exact q4
  · rw [hρ 5 (by omega) (by omega) (by omega)]; exact q5
  · rw [hρ 6 (by omega) (by omega) (by omega)]; exact q6
  · rw [hρ 7 (by omega) (by omega) (by omega)]; exact q7
  · rw [hρ 8 (by omega) (by omega) (by omega)]; exact q8
  · rw [hρ 9 (by omega) (by omega) (by omega)]; exact q9
  · rw [hρ 11 (by omega) (by omega) (by omega)]; exact q11
  · rw [hρ 12 (by omega) (by omega) (by omega)]; exact q12
  · rw [hρ 13 (by omega) (by omega) (by omega)]; exact q13
  · rw [hρ 14 (by omega) (by omega) (by omega)]; exact q14
  · rw [hρ 15 (by omega) (by omega) (by omega)]; exact q15
  · rw [hρ 16 (by omega) (by omega) (by omega)]; exact q16
  · rw [hρ 17 (by omega) (by omega) (by omega)]; exact q17
  · exact p3
  · intro t ht
    obtain ⟨e1, e2⟩ := (t2 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t3 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t4 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro z _ hz
    rw [p6 z (by omega), t5 z (by omega), qμ]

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
# H2 / Q3, marg `keyTab` (M4): the configuration, register and table predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The numbers of a run. -/
structure M4C (lim : Limits) (B : ℕ) where
  u : ℕ
  sb : ℕ
  kt : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L : ℕ
  j : ℕ
  catJ : ℕ
  cat : ℕ
  top : ℕ
  hS : Std lim
  hBw : (B : ℤ) ≤ lim.word
  hBs : lim.space ≤ B
  h5B : 5^n ≤ B
  hnB : n*(L+3)+200 ≤ B
  hj : j ≤ L
  hsb : sb+2*cat ≤ top
  hctx : u+11+3*(L+1) ≤ top
  hcat : catJ+(L+2)*cat ≤ top
  htop : top ≤ kt
  hum : kt+cat*5^n ≤ ws
  hws : ws+((n+2)^2+4*(n+L+4)+16) ≤ lim.space

namespace M4C

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The addresses of the scratch. -/
def pw2 : ℕ := c.ws+c.n+1
def pm5 : ℕ := c.ws+2*c.n+2
def i5 : ℕ := c.ws+2*c.n+7
def i2 : ℕ := c.ws+2*c.n+12
def ltr : ℕ := c.ws+2*c.n+14
def ba : ℕ := c.ws+5*c.n+14
def bb : ℕ := c.ws+8*c.n+14
def en : ℕ := c.ws+11*c.n+14

theorem en_le : c.en ≤ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) := by
  unfold en; nlinarith [Nat.zero_le c.L, Nat.zero_le c.n]

theorem en_sp : c.en ≤ lim.space := by
  have := c.en_le; have := c.hws; omega

end M4C

/-- The registers of the run (all but the loop variables and temporaries). -/
def M4Regs {lim : Limits} {B : ℕ} (c : M4C lim B) (s : SlSt) : Prop :=
  s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.ρ 4 = c.n ∧ s.ρ 5 = c.h ∧
  s.ρ 6 = c.L ∧ s.ρ 7 = c.j ∧ s.ρ 8 = c.catJ ∧ s.ρ 9 = c.cat ∧ s.ρ 11 = c.pw2 ∧ s.ρ 12 = c.pm5 ∧
  s.ρ 13 = c.i5 ∧ s.ρ 14 = c.i2 ∧ s.ρ 15 = c.ltr ∧ s.ρ 16 = c.ba ∧ s.ρ 17 = c.bb ∧
  s.ρ 18 = 5^c.n

/-- The tables of the scratch: powers of `5` and `2`, the permutation and the identities. -/
def M4Tabs {lim : Limits} {B : ℕ} (c : M4C lim B) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ k ≤ c.n, μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ r) ∧
  (∀ k ≤ c.n, μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 2, μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ r)

section
variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The static part of the state: registers, tables, agreement with the original memory outside
the map table and the scratch, and the original live set. -/
def M4St (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt) : Prop :=
  M4Regs c s ∧ M4Tabs c s.μ s.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) →
    s.μ z = mem0 z) ∧ live0 ⊆ s.r

theorem M4St.frame {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s s' : SlSt} (h : M4St c mem0 live0 s)
    (lo : ℕ) (hlo : c.ltr ≤ lo)
    (hμ : ∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < lo ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r)
    (hρ : ∀ y, (y ≤ 9 ∨ (11 ≤ y ∧ y ≤ 18)) → s'.ρ y = s.ρ y) : M4St c mem0 live0 s' := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, hag, hl⟩ := h
  have hen := c.en_le
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hws := c.hws
  have hμ' : ∀ z, c.ws ≤ z → z < c.ltr → s'.μ z = s.μ z := fun z h1 h2 => by
    refine hμ z (Or.inr ?_) (Or.inl (by omega))
    have := c.hum; omega
  refine ⟨⟨by rw [hρ 0 (by omega)]; exact r0, by rw [hρ 1 (by omega)]; exact r1,
    by rw [hρ 2 (by omega)]; exact r2, by rw [hρ 3 (by omega)]; exact r3,
    by rw [hρ 4 (by omega)]; exact r4, by rw [hρ 5 (by omega)]; exact r5,
    by rw [hρ 6 (by omega)]; exact r6, by rw [hρ 7 (by omega)]; exact r7,
    by rw [hρ 8 (by omega)]; exact r8, by rw [hρ 9 (by omega)]; exact r9,
    by rw [hρ 11 (by omega)]; exact r11, by rw [hρ 12 (by omega)]; exact r12,
    by rw [hρ 13 (by omega)]; exact r13, by rw [hρ 14 (by omega)]; exact r14,
    by rw [hρ 15 (by omega)]; exact r15, by rw [hρ 16 (by omega)]; exact r16,
    by rw [hρ 17 (by omega)]; exact r17, by rw [hρ 18 (by omega)]; exact r18⟩,
    ⟨fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw5 k hk).1, hr (tw5 k hk).2⟩,
     fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw2 k hk).1, hr (tw2 k hk).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tpm t ht).1, hr (tpm t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti5 t ht).1, hr (ti5 t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti2 t ht).1, hr (ti2 t ht).2⟩⟩,
    fun z h1 h2 => by
      rw [hμ z h1 (by rcases h2 with h | h; exacts [Or.inl (by omega), Or.inr (by omega)])]; exact hag z h1 h2,
    hl.trans hr⟩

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
# H2 / Q3, marg `keyTab` (M4): the program, and one-call block rules
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The sum of `w`: the shell `d = v 24`. -/
def m4SumBody : List Sm := [.ld 27 (((v 0 +' k 12) +' v 6) +' v 24), .set 10 (v 10 +' v 27)]

/-- The fill of the table by zeros. -/
def m4Fill : List Sm := [.st (v 2 +' v 19) (k 0)]

/-- The start of a prefix: sample pointer and length, the erased mask digits. -/
def m4PreP (a : ℕ) : List Sm :=
  [.ld 23 (v 1 +' (k 2 *' v 20)), .ld 24 ((v 1 +' (k 2 *' v 20)) +' k 1),
   .set 28 (v 8 +' ((v 6 +' k 2) *' v 20)), .ld 29 (v 28),
   .call (a+2) [v 29, k 2, v 4, v 11, v 17, v 14] 27]

/-- The start of a sample: the digits of the owner word, `nn`, the erased test. -/
def m4PreS (a : ℕ) : List Sm :=
  [.ld 37 (v 23 +' v 21), .call (a+2) [v 37, k 5, v 4, v 3, v 15, v 13] 27,
   .call (a+3) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25,
   .call (a+3) [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26]

/-- One mask: the bit digits, the bit count, the code. -/
def m4PreM (a : ℕ) : List Sm :=
  [.call (a+2) [v 22, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+3) [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32,
   .call (a+3) [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33]

/-- The cell of the current prefix and code `v 33`. -/
def m4Cell : Expr := (v 2 +' (v 20 *' v 18)) +' v 33

def m4MBody (a : ℕ) : Stmt :=
  smStmt (m4PreM a) ;; Stmt.ite (Cn.eq (v 25 -' v 32) (v 10)).cond (smStmt [.st m4Cell (k 1)]) .skip

def m4SBody (a : ℕ) : Stmt :=
  smStmt (m4PreS a) ;; Stmt.ite (Cn.eq (v 26) (k 0)).cond (Stmt.for 22 (v 31) (m4MBody a)) .skip

def m4PBody (a : ℕ) : Stmt :=
  smStmt (m4PreP a) ;; Stmt.for 21 (v 24) (m4SBody a)

/-- One rank of the walk. -/
def m4RPre (a : ℕ) : List Sm :=
  [.call (a+2) [v 19, k 5, v 4, v 3, v 15, v 12] 21, .set 35 ((v 2 +' (v 20 *' v 18)) +' v 21),
   .ld 36 (v 35)]

def m4RBody (a : ℕ) : Stmt :=
  smStmt (m4RPre a) ;; Stmt.ite (Cn.eq (v 36) (k 1)).cond
    (smStmt [.st (v 35) (v 34), .set 34 (v 34 +' k 1)]) (smStmt [.stm1 (v 35) (k 0)])

def m4Main (a : ℕ) : Stmt :=
  smStmt (m5Setup a) ;; (smStmt [.ld 31 (v 11 +' v 4), .set 34 (k 0)] ;;
  (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody) ;;
  (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill) ;;
  (Stmt.for 20 (v 9) (m4PBody a) ;;
  (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)) ;; smStmt [.set 0 (v 34)])))))

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

/-- The step of a `dec` call. -/
theorem m4_step_dec (es : List Expr) (x' : ℕ) (s : SlSt) (x b n pw out perm : ℕ)
    (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm]) :
    (Sm.call (a+2) es x').step (m5E a) s =
      ⟨Function.update s.ρ x' (h2q3m5Acc (fun t => (s.μ (perm+t)).toNat) x b n n),
        m5DecMem s.μ x b n out, s.r ∪ m3cells out (3*n)⟩ := by
  simp [Sm.step, m5E_Odec, m5E_Mdec, m5E_Rdec, hes]

theorem m4_step_dot (es : List Expr) (x' : ℕ) (s : SlSt) (pa pb pc n : ℕ)
    (hes : es.map (slEv s.ρ) = [pa, pb, pc, n]) :
    (Sm.call (a+3) es x').step (m5E a) s =
      ⟨Function.update s.ρ x' (∑ i ∈ Finset.range n, (s.μ (pa+i)).toNat *
        (s.μ (pb+i)).toNat * (s.μ (pc+i)).toNat), s.μ, s.r⟩ := by
  simp [Sm.step, m5E_Odot, m5E_Mdot, m5E_Rdot, hes]

theorem m4_cost_dec (es : List Expr) (x' : ℕ) (s : SlSt) (x b n pw out perm : ℕ)
    (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm]) :
    (Sm.call (a+2) es x').cost (m5E a) s = (es.map Expr.cost).sum + 2 + (n*(30*b+210)+40) := by
  simp [Sm.cost, m5E_Tdec, hes]

theorem m4_cost_dot (es : List Expr) (x' : ℕ) (s : SlSt) (pa pb pc n : ℕ)
    (hes : es.map (slEv s.ρ) = [pa, pb, pc, n]) :
    (Sm.call (a+3) es x').cost (m5E a) s = (es.map Expr.cost).sum + 2 + (60*n+40) := by
  simp [Sm.cost, m5E_Tdot, hes]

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
# H2 / Q3, marg `keyTab` (M4): the marks written so far (a lexicographic prefix of the triples)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The indicator of a nonzero letter. -/
def m4nzf (t : ℕ) : ℕ := if t = 0 then 0 else 1

/-- The code of the owner word `x` kept on the set bits of `m`. -/
def m4codeX (n x m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Dg x 5 k * 5^k)

/-- The number of ordinary sites of the owner word `x`. -/
def m4nnX (n x : ℕ) : ℕ := ∑ k ∈ Finset.range n, m4nzf (h2q3m5Dg x 5 k)

/-- The program's test and target code of the triple `(·, x, m)` (erased digits `E`). -/
def m4hit (n : ℕ) (E : ℕ → ℕ) (W x m cc : ℕ) : Prop :=
  ∑ k ∈ Finset.range n, E k * m4nzf (h2q3m5Dg x 5 k) = 0 ∧
  m4nnX n x - ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧
  cc = m4codeX n x m

/-- The cells marked after the triples before `(p, s, m)`. -/
def m4mk (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p s m q cc : ℕ) : Prop :=
  (q < p ∧ ∃ x ∈ L q, ∃ m' < 2^n, m4hit n (E q) W x m' cc) ∨
  (q = p ∧ ((∃ x ∈ (L p).take s, ∃ m' < 2^n, m4hit n (E p) W x m' cc) ∨
    ∃ x, (L p)[s]? = some x ∧ ∃ m' < m, m4hit n (E p) W x m' cc))

section

variable (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ)



theorem m4mk_p_succ (p q cc : ℕ) :
    m4mk n W E L p (L p).length 0 q cc ↔ m4mk n W E L (p+1) 0 0 q cc := by
  unfold m4mk
  simp only [List.take_length, List.getElem?_eq_none (le_refl (L p).length), List.take_zero,
    List.not_mem_nil, false_and, exists_false, Nat.not_lt_zero, and_false, or_false,
    reduceCtorEq, Option.some_ne_none, false_or, List.getElem?_eq_none, exists_const]
  constructor
  · rintro (h | ⟨hq, h⟩)
    · exact ⟨by omega, h.2⟩
    · subst hq; exact ⟨by omega, h⟩
  · rintro ⟨hq, h⟩
    by_cases hqp : q < p
    · exact Or.inl ⟨hqp, h⟩
    · have : q = p := by omega
      subst this; exact Or.inr ⟨rfl, h⟩

theorem m4mk_zero (q cc : ℕ) : ¬ m4mk n W E L 0 0 0 q cc := by
  unfold m4mk; simp

theorem m4mk_final (cat q cc : ℕ) :
    m4mk n W E L cat 0 0 q cc ↔ q < cat ∧ ∃ x ∈ L q, ∃ m' < 2^n, m4hit n (E q) W x m' cc := by
  unfold m4mk; simp

end

/-- The test of the program on the owner word `ω` is that of `m4Cond`. -/
theorem m4_hit_iff {n : ℕ} (Es : Finset (Fin n)) (W : ℕ) (ω : Word n) (m cc : ℕ) :
    m4hit n (m5in Es) W (h2Q3WordCode ω) m cc ↔
      m4Cond Es W ω m ∧ cc = m4code ω m := by
  have hd : ∀ k ∈ Finset.range n, h2q3m5Dg (h2Q3WordCode ω) 5 k = h2q3m5Ltr ω k := fun k hk =>
    h2q3m5_code_digit ω k (Finset.mem_range.mp hk)
  have e1 : ∀ k, m4nzf (h2q3m5Ltr ω k) = m5nz ω k := fun k => by unfold m4nzf m5nz; rfl
  have s1 : ∑ k ∈ Finset.range n, m5in Es k * m4nzf (h2q3m5Dg (h2Q3WordCode ω) 5 k) =
      ∑ k ∈ Finset.range n, m5in Es k * m5nz ω k :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s2 : ∀ m, ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg (h2Q3WordCode ω) 5 k) =
      ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k := fun m =>
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s3 : m4nnX n (h2Q3WordCode ω) = m4nn ω :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s4 : m4codeX n (h2Q3WordCode ω) m = m4code ω m :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk]
  unfold m4hit m4Cond
  rw [s1, s2, s3, s4]; tauto

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the shared invariants and arithmetic of the loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4nzf_le (t : ℕ) : m4nzf t ≤ 1 := by unfold m4nzf; split_ifs <;> omega

theorem m4_bits_le (n x m : ℕ) :
    ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ≤ m4nnX n x := by
  unfold m4nnX
  refine Finset.sum_le_sum fun k _ => ?_
  have := m4_dg2_le m k
  calc _ ≤ 1 * m4nzf (h2q3m5Dg x 5 k) := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

theorem m4nnX_le (n x : ℕ) : m4nnX n x ≤ n := by
  unfold m4nnX
  calc _ ≤ ∑ k ∈ Finset.range n, 1 := Finset.sum_le_sum fun k _ => m4nzf_le _
    _ = n := by simp

theorem m4codeX_lt (n x m : ℕ) : m4codeX n x m < 5^n := by
  unfold m4codeX
  have := h2q3m5_sum_lt 5 n (by norm_num) (fun k => h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * h2q3m5Dg x 5 k)
    (fun k _ => by
      have h1 := m4_dg2_le m k
      have h2 : h2q3m5Dg x 5 k < 5 := Nat.mod_lt _ (by norm_num)
      calc _ ≤ 1 * 1 * h2q3m5Dg x 5 k := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) le_rfl
        _ < 5 := by omega)
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k _ => by ring) this


section

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

open Classical in
/-- The table cells hold the marks `tb`. -/
def M4Tab (s : SlSt) (tb : ℕ → ℕ → Prop) : Prop :=
  ∀ q < c.cat, ∀ cc < 5^c.n, s.μ (c.kt+q*5^c.n+cc) = (if tb q cc then 1 else 0) ∧
    ((c.kt+q*5^c.n+cc : ℕ) : ℤ) ∈ s.r

/-- The arrays of the owner word `x`: the indicators and the weighted digits. -/
def M4Arr (s : SlSt) (x : ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r ∧
    s.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) ∧ ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s.r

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
# H2 / Q3, marg `keyTab` (M4): one mask of one owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state before the three calls of a mask. -/
def M4MPre (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 22 = m ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧
  p < c.cat ∧ m < 2^c.n ∧ x < 5^c.n ∧ W ≤ B ∧ M4Arr c s x ∧ M4Tab c s tb

open Classical in
/-- After the three calls: the registers `32`, `33` hold the bit count and the code. -/
def M4MMid (x m : ℕ) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧
  s1.ρ 32 = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ∧
  s1.ρ 33 = m4codeX c.n x m ∧ (∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s1.ρ y = s.ρ y) ∧
  (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s1.μ z = s.μ z) ∧ s.r ⊆ s1.r ∧
  (∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s1.r)

set_option maxHeartbeats 4000000 in
theorem m4_pre (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) (hs : M4MPre c mem0 live0 x m p W tb s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreM a) s (400*c.n+300)
      (fun s1 => M4MMid c mem0 live0 x m s s1) := by
  obtain ⟨hst, h20, h22, h25, h10, hp, hm, hx, hWB, hArr, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n.trans h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  unfold m4PreM
  refine smOkQT_cons _ (T1 := c.n*270+100) (T2 := 400*c.n+300-(c.n*270+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 22, k 2, v 4, v 11, v 16, v 14] 27 s m 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, h22, r4, r11, r16, r14])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hm hword (by omega) (fun k hk => tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, (ti2 t ht).1, ht, (ti2 t ht).2⟩) (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ m 2 c.n c.pw2 c.ba c.i2 (by simp [slEv, h22, r4, r11, r16, r14])]
    simp [Expr.cost]; omega
  have es1 := m4_step_dec (a := a) [v 22, k 2, v 4, v 11, v 16, v 14] 27 s m 2 c.n c.pw2 c.ba c.i2
    (by simp [slEv, h22, r4, r11, r16, r14])
  rw [← e1] at es1
  have ρ1 : s1.ρ = Function.update s.ρ 27 (h2q3m5Acc (fun t => (s.μ (c.i2+t)).toNat) m 2 c.n c.n) := by
    rw [es1]
  have μ1 : s1.μ = m5DecMem s.μ m 2 c.n c.ba := by rw [es1]
  have rr1 : s1.r = s.r ∪ m3cells c.ba (3*c.n) := by rw [es1]
  have hμ1o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hbit : ∀ k < c.n, s1.μ (c.ba+k) = ((h2q3m5Dg m 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_dg hk]
  have hbr : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    rw [rr1]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnz1 : ∀ k < c.n, s1.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inl (by omega))]; exact (hArr k hk).1
  have hnzr : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hArr k hk).2.1
  have hwt1 : ∀ k < c.n, s1.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inl (by omega))]; exact (hArr k hk).2.2.1
  have hwtr : ∀ k < c.n, ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hArr k hk).2.2.2
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hsum2 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ba+i)).toNat * (s1.μ (c.ltr+c.n+i)).toNat *
      (s1.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbit i hi', hnz1 i hi']; simp only [Int.toNat_natCast]
    have : m4nzf (h2q3m5Dg x 5 i) * m4nzf (h2q3m5Dg x 5 i) = m4nzf (h2q3m5Dg x 5 i) := by
      unfold m4nzf; split_ifs <;> simp
    rw [mul_assoc, this]
  have hsum3 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ba+i)).toNat * (s1.μ (c.ba+i)).toNat *
      (s1.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbit i hi', hwt1 i hi']; simp only [Int.toNat_natCast]
  have hb2 : ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ≤ c.n :=
    (m4_bits_le c.n x m).trans (m4nnX_le c.n x)
  have hcodeW : ((m4codeX c.n x m : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (m4codeX_lt c.n x m).le.trans h5B) c.hBw
  have hδ : ∀ y, y ≠ 27 → s1.ρ y = s.ρ y := fun y hy => by
    rw [ρ1]; simp [Function.update_apply, hy]
  have hρ1 : ∀ y, s1.ρ y = s.ρ y ∨ y = 27 := fun y => by
    by_cases hy : y = 27
    · exact Or.inr hy
    · exact Or.inl (hδ y hy)
  have he2 : ([v 16, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s1.ρ) =
      [c.ba, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ 16 (by norm_num), hδ 15 (by norm_num), hδ 4 (by norm_num), r16, r15, r4]
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 400*c.n+300-(c.n*270+100)-(c.n*60+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32 s1
      c.ba (c.ltr+c.n) (c.ltr+c.n) c.n he2 ?_ hd c.hS ?_ ?_ ?_ ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ 16 (by norm_num), hδ 15 (by norm_num), hδ 4 (by norm_num), r16, r15, r4] <;> omega
    · intro i hi; rw [hbit i hi]; exact ⟨by positivity, hbr i hi⟩
    · intro i hi; rw [hnz1 i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz1 i hi]; exact ⟨by positivity, hnzr i hi⟩
    · omega
    · intro i hi; rw [hbit i hi, hnz1 i hi]; simp only [Int.toNat_natCast]
      have := m4_dg2_le m i
      exact le_trans (by exact_mod_cast (show h2q3m5Dg m 2 i * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from by
        have h1 := m4_dg2_le m i; have h2 := m4nzf_le (h2q3m5Dg x 5 i)
        exact (Nat.mul_le_mul h1 h2))) h1W
    · rw [hsum2]; exact le_trans (by exact_mod_cast hb2) hnW
  · rw [m4_cost_dot _ _ _ c.ba (c.ltr+c.n) (c.ltr+c.n) c.n he2]
    simp [Expr.cost]; omega
  have es2 := m4_step_dot (a := a) [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32 s1 c.ba (c.ltr+c.n)
    (c.ltr+c.n) c.n he2
  rw [← e2] at es2
  have ρ2 : s2.ρ = Function.update s1.ρ 32 (∑ k ∈ Finset.range c.n,
      h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k)) := by rw [es2, hsum2]
  have μ2 : s2.μ = s1.μ := by rw [es2]
  have rr2 : s2.r = s1.r := by rw [es2]
  have he3 : ([v 16, v 16, v 15 +' (k 2 *' v 4), v 4] : List Expr).map (slEv s2.ρ) =
      [c.ba, c.ba, c.ltr+2*c.n, c.n] := by
    simp [slEv, ρ2, Function.update_apply, hδ 16 (by norm_num), hδ 15 (by norm_num),
      hδ 4 (by norm_num), r16, r15, r4]
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33 s2
      c.ba c.ba (c.ltr+2*c.n) c.n he3 ?_ hd c.hS ?_ ?_ ?_ ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, ρ2, Function.update_apply, hδ 16 (by norm_num), hδ 15 (by norm_num),
          hδ 4 (by norm_num), r16, r15, r4] <;> omega
    · intro i hi; rw [μ2, hbit i hi]; exact ⟨by positivity, by rw [rr2]; exact hbr i hi⟩
    · intro i hi; rw [μ2, hbit i hi]; exact ⟨by positivity, by rw [rr2]; exact hbr i hi⟩
    · intro i hi; rw [μ2, hwt1 i hi]; exact ⟨by positivity, by rw [rr2]; exact hwtr i hi⟩
    · omega
    · intro i hi; rw [μ2, hbit i hi]; simp only [Int.toNat_natCast]
      have := m4_dg2_le m i
      exact le_trans (by exact_mod_cast (show h2q3m5Dg m 2 i * h2q3m5Dg m 2 i ≤ 1 from Nat.mul_le_mul (m4_dg2_le m i) (m4_dg2_le m i))) h1W
    · have : ∑ i ∈ Finset.range c.n, (s2.μ (c.ba+i)).toNat * (s2.μ (c.ba+i)).toNat *
          (s2.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by rw [μ2]; exact hsum3
      rw [this]; exact hcodeW
  · rw [m4_cost_dot _ _ _ c.ba c.ba (c.ltr+2*c.n) c.n he3]
    simp [Expr.cost]; omega
  have es3 := m4_step_dot (a := a) [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33 s2 c.ba c.ba
    (c.ltr+2*c.n) c.n he3
  rw [← e3] at es3
  have hs3 : ∑ i ∈ Finset.range c.n, (s2.μ (c.ba+i)).toNat * (s2.μ (c.ba+i)).toNat *
          (s2.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by rw [μ2]; exact hsum3
  have ρ3 : s3.ρ = Function.update s2.ρ 33 (m4codeX c.n x m) := by rw [es3, hs3]
  have μ3 : s3.μ = s1.μ := by rw [es3, μ2]
  have rr3 : s3.r = s1.r := by rw [es3, rr2]
  have hδ3 : ∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s3.ρ y = s.ρ y := fun y h1 h2 h3 => by
    rw [ρ3, ρ2]; simp [Function.update_apply, h1, h2, h3, hδ y h1]
  refine ⟨?_, ?_, ?_, hδ3, fun z hz => by rw [μ3]; exact hμ1o z hz, by rw [rr3]; exact hr1,
    fun k hk => by rw [rr3]; exact hbr k hk⟩
  · refine M4St.frame c hst0 c.ba (by simp [M4C.ba, M4C.ltr] <;> omega)
      (fun z _ hz => by rw [μ3]; exact hμ1o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)]))
      (by rw [rr3]; exact hr1) (fun y hy => hδ3 y (by omega) (by omega) (by omega))
  · rw [ρ3, ρ2]; simp [Function.update_apply]
  · rw [ρ3]; simp

open Classical in
/-- The state at the test of a mask. -/
def M4MP2 (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧ p < c.cat ∧ W ≤ B ∧
  s.ρ 32 = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ∧
  s.ρ 33 = m4codeX c.n x m ∧ M4Arr c s x ∧ M4Tab c s tb

open Classical in
def M4MPost (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧ (∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧ M4Arr c s' x ∧
  M4Tab c s' (fun q cc => tb q cc ∨ (q = p ∧ m4nnX c.n x - ∑ k ∈ Finset.range c.n,
    h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX c.n x m)) ∧ s.r ⊆ s'.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z)

theorem m4_mid_p2 (hB : (B : ℤ) ≤ lim.word) (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt)
    (hs : M4MPre c mem0 live0 x m p W tb s) (hm : M4MMid c mem0 live0 x m s s1) :
    M4MP2 c mem0 live0 x m p W tb s1 := by
  obtain ⟨hst, h20, h22, h25, h10, hp, hm', hx, hWB, hArr, hTab⟩ := hs
  obtain ⟨hst1, h32, h33, hδ, hμo, hr, hbr⟩ := hm
  have hws := c.hws; have hum := c.hum
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have hcell : ∀ q < c.cat, ∀ cc < 5^c.n, c.kt+q*5^c.n+cc < c.ba := fun q hq cc hcc => by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at this
    clear * - this hcc hum hws eb
    omega
  refine ⟨hst1, by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num), h20], by rw [hδ 25 (by norm_num) (by norm_num) (by norm_num), h25],
    by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num), h10], hp, hWB, h32, h33, ?_, ?_⟩
  · intro k hk
    obtain ⟨a1, a2, a3, a4⟩ := hArr k hk
    have hl : c.ltr+2*c.n+k < c.ba := by simp [M4C.ltr, M4C.ba]; omega
    have hl' : c.ltr+c.n+k < c.ba := by simp [M4C.ltr, M4C.ba]; omega
    exact ⟨by rw [hμo _ (Or.inl hl')]; exact a1, hr a2, by rw [hμo _ (Or.inl hl)]; exact a3, hr a4⟩
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    exact ⟨by rw [hμo _ (Or.inl (hcell q hq cc hcc))]; exact b1, hr b2⟩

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
# H2 / Q3, marg `keyTab` (M4): the start of a sample (decode, `nn`, the erased test)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The erased-mask digits at `bb`. -/
def M4Bb (s : SlSt) (E : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.bb+k) = (E k : ℤ) ∧ ((c.bb+k : ℕ) : ℤ) ∈ s.r ∧ E k ≤ 1

def M4SPreC (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 21 = sI ∧ s.ρ 23 = ptr ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
  s.μ (ptr+sI) = (x : ℤ) ∧ ((ptr+sI : ℕ) : ℤ) ∈ s.r ∧ ptr+sI < lim.space ∧ x < 5^c.n ∧
  p < c.cat ∧ W ≤ B ∧ M4Bb c s E ∧ M4Tab c s tb

def M4SMid (x : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧ s1.ρ 37 = x ∧ s1.ρ 25 = m4nnX c.n x ∧
  s1.ρ 26 = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ∧
  (∀ y, y ≠ 27 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s1.ρ y = s.ρ y) ∧
  (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z) ∧ s.r ⊆ s1.r ∧
  M4Arr c s1 x ∧ M4Bb c s1 E ∧ M4Tab c s1 tb

set_option maxHeartbeats 4000000 in
theorem m4_preS (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt)
    (hs : M4SPreC c mem0 live0 x sI p ptr W E tb s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreS a) s (500*c.n+400)
      (fun s1 => M4SMid c mem0 live0 x E tb s s1) := by
  obtain ⟨hst, h20, h21, h23, h10, h31, hxm, hxr, hsp, hx, hp, hWB, hBb, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hxB : x ≤ B := by have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (le_refl c.n); omega
  have hnz1 : ∀ i, m4nzf i * m4nzf i = m4nzf i := fun i => by unfold m4nzf; split_ifs <;> simp
  unfold m4PreS
  refine smOkQT_cons _ (T1 := 20) (T2 := 500*c.n+400-20) ?_ ?_ (fun s0 e0 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h23, h21]
    refine ⟨⟨trivial, trivial, by omega⟩, hsp, hxr, by rw [hxm]; positivity⟩
  · simp [Sm.cost, Expr.cost]
  have ρ0 : s0.ρ = Function.update s.ρ 37 x := by
    rw [e0]; simp [Sm.step, slEv, h23, h21, hxm]
  have μ0 : s0.μ = s.μ := by rw [e0]; rfl
  have rr0 : s0.r = s.r := by rw [e0]; rfl
  have es1 := fun (es : List Expr) (hes : es.map (slEv s0.ρ) = [x, 5, c.n, c.ws, c.ltr, c.i5]) =>
    m4_step_dec (a := a) es 27 s0 x 5 c.n c.ws c.ltr c.i5 hes
  have hes1 : ([v 37, k 5, v 4, v 3, v 15, v 13] : List Expr).map (slEv s0.ρ) =
      [x, 5, c.n, c.ws, c.ltr, c.i5] := by
    simp [slEv, ρ0, Function.update_apply, r4, r3, r15, r13]
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 500*c.n+400-20-(c.n*360+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 37, k 5, v 4, v 3, v 15, v 13] 27 s0 x 5 c.n c.ws c.ltr c.i5
      hes1 (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ0, Function.update_apply, r4, r3, r15, r13] <;> omega)
      hd c.hS (by norm_num) hx hword (by omega)
      (fun k hk => by rw [μ0, rr0]; exact tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ0]; exact (ti5 t ht).1, ht, by rw [rr0]; exact (ti5 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ x 5 c.n c.ws c.ltr c.i5 hes1]
    simp [Expr.cost]; omega
  have es1' := m4_step_dec (a := a) [v 37, k 5, v 4, v 3, v 15, v 13] 27 s0 x 5 c.n c.ws c.ltr c.i5 hes1
  rw [← e1] at es1'
  have ρ1 : s1.ρ = Function.update s0.ρ 27 (h2q3m5Acc (fun t => (s0.μ (c.i5+t)).toNat) x 5 c.n c.n) := by
    rw [es1']
  have μ1 : s1.μ = m5DecMem s0.μ x 5 c.n c.ltr := by rw [es1']
  have rr1 : s1.r = s0.r ∪ m3cells c.ltr (3*c.n) := by rw [es1']
  have hμ1o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1, m5DecMem_out hz, μ0]
  have hr1 : s.r ⊆ s1.r := by rw [rr1, rr0]; exact Set.subset_union_left
  have hnz : ∀ k < c.n, s1.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_nz hk]; unfold m4nzf; split_ifs <;> simp
  have hdp : ∀ k < c.n, s1.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_dp hk]
  have hlr : ∀ k < 3*c.n, ((c.ltr+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    rw [rr1]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnzr : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    have := hlr (c.n+k) (by omega); rwa [← add_assoc] at this
  have hdpr : ∀ k < c.n, ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    have := hlr (2*c.n+k) (by omega); rwa [← add_assoc] at this
  have hδ1 : ∀ y, y ≠ 27 → y ≠ 37 → s1.ρ y = s.ρ y := fun y h1 h2 => by
    rw [ρ1, ρ0]; simp [Function.update_apply, h1, h2]
  have hρ37 : s1.ρ 37 = x := by rw [ρ1, ρ0]; simp [Function.update_apply]
  have hbb1 : ∀ k < c.n, s1.μ (c.bb+k) = (E k : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inr (by omega))]; exact (hBb k hk).1
  have hbbr : ∀ k < c.n, ((c.bb+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hBb k hk).2.1
  have he2 : ([v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s1.ρ) =
      [c.ltr+c.n, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ1 15 (by norm_num) (by norm_num), hδ1 4 (by norm_num) (by norm_num), r15, r4]
  have hsum2 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ltr+c.n+i)).toNat * (s1.μ (c.ltr+c.n+i)).toNat *
      (s1.μ (c.ltr+c.n+i)).toNat = m4nnX c.n x := by
    unfold m4nnX
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hnz i (Finset.mem_range.mp hi)]; simp only [Int.toNat_natCast]
    rw [hnz1, hnz1]
  have hnn : m4nnX c.n x ≤ c.n := m4nnX_le c.n x
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 500*c.n+400-20-(c.n*360+100)-(c.n*60+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25 s1
      (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n he2 ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ1 15 (by norm_num) (by norm_num), hδ1 4 (by norm_num) (by norm_num), r15, r4] <;> omega
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; simp only [Int.toNat_natCast]
      have := m4nzf_le (h2q3m5Dg x 5 i)
      exact le_trans (by exact_mod_cast (show m4nzf (h2q3m5Dg x 5 i) * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from (hnz1 _).le.trans (m4nzf_le _))) h1W
    · rw [hsum2]; exact le_trans (by exact_mod_cast hnn) hnW
  · rw [m4_cost_dot _ _ _ (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n he2]
    simp [Expr.cost]; omega
  have es2 := m4_step_dot (a := a) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25 s1 (c.ltr+c.n)
    (c.ltr+c.n) (c.ltr+c.n) c.n he2
  rw [← e2] at es2
  have ρ2 : s2.ρ = Function.update s1.ρ 25 (m4nnX c.n x) := by rw [es2, hsum2]
  have μ2 : s2.μ = s1.μ := by rw [es2]
  have rr2 : s2.r = s1.r := by rw [es2]
  have hδ2 : ∀ y, y ≠ 25 → s2.ρ y = s1.ρ y := fun y h => by rw [ρ2]; simp [Function.update_apply, h]
  have he3 : ([v 17, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s2.ρ) =
      [c.bb, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ2 17 (by norm_num), hδ2 15 (by norm_num), hδ2 4 (by norm_num),
      hδ1 17 (by norm_num) (by norm_num), hδ1 15 (by norm_num) (by norm_num),
      hδ1 4 (by norm_num) (by norm_num), r17, r15, r4]
  have hsum3 : ∑ i ∈ Finset.range c.n, (s2.μ (c.bb+i)).toNat * (s2.μ (c.ltr+c.n+i)).toNat *
      (s2.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [μ2, hbb1 i hi', hnz i hi']; simp only [Int.toNat_natCast]
    rw [mul_assoc, hnz1]
  have hsb : ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ≤ c.n := by
    calc _ ≤ ∑ k ∈ Finset.range c.n, 1 := Finset.sum_le_sum fun k hk => by
          exact le_trans (Nat.mul_le_mul (hBb k (Finset.mem_range.mp hk)).2.2 (m4nzf_le (h2q3m5Dg x 5 k))) (by norm_num)
      _ = c.n := by simp
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26 s2
      c.bb (c.ltr+c.n) (c.ltr+c.n) c.n he3 ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ2 17 (by norm_num), hδ2 15 (by norm_num), hδ2 4 (by norm_num),
          hδ1 17 (by norm_num) (by norm_num), hδ1 15 (by norm_num) (by norm_num),
          hδ1 4 (by norm_num) (by norm_num), r17, r15, r4] <;> omega
    · intro i hi; rw [μ2, hbb1 i hi]; exact ⟨by positivity, by rw [rr2]; exact hbbr i hi⟩
    · intro i hi; rw [μ2, hnz i hi]; exact ⟨by positivity, by rw [rr2]; exact hnzr i hi⟩
    · intro i hi; rw [μ2, hnz i hi]; exact ⟨by positivity, by rw [rr2]; exact hnzr i hi⟩
    · intro i hi; rw [μ2, hbb1 i hi, hnz i hi]; simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast (show E i * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from
        le_trans (Nat.mul_le_mul (hBb i hi).2.2 (m4nzf_le (h2q3m5Dg x 5 i))) (by norm_num))) h1W
    · rw [hsum3]; exact le_trans (by exact_mod_cast hsb) hnW
  · rw [m4_cost_dot _ _ _ c.bb (c.ltr+c.n) (c.ltr+c.n) c.n he3]
    simp [Expr.cost]; omega
  have es3 := m4_step_dot (a := a) [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26 s2 c.bb (c.ltr+c.n)
    (c.ltr+c.n) c.n he3
  rw [← e3] at es3
  have ρ3 : s3.ρ = Function.update s2.ρ 26 (∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k)) := by
    rw [es3, hsum3]
  have μ3 : s3.μ = s1.μ := by rw [es3, μ2]
  have rr3 : s3.r = s1.r := by rw [es3, rr2]
  have hδ3 : ∀ y, y ≠ 27 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s3.ρ y = s.ρ y := fun y h1 h2 h3 h4 => by
    rw [ρ3]; simp only [Function.update_apply, if_neg h3]
    rw [hδ2 y h2, hδ1 y h1 h4]
  refine ⟨?_, ?_, ?_, ?_, hδ3, fun z hz => by rw [μ3]; exact hμ1o z hz, by rw [rr3]; exact hr1, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl
      (fun z _ hz => by rw [μ3]; exact hμ1o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)])) (by rw [rr3]; exact hr1)
      (fun y hy => hδ3 y (by omega) (by omega) (by omega) (by omega))
  · rw [ρ3, ρ2]; simp [Function.update_apply, hρ37]
  · rw [ρ3, ρ2]; simp [Function.update_apply]
  · rw [ρ3]; simp
  · intro k hk
    rw [μ3, rr3]
    exact ⟨hnz k hk, hnzr k hk, hdp k hk, hdpr k hk⟩
  · intro k hk
    rw [μ3, rr3]
    exact ⟨hbb1 k hk, hbbr k hk, (hBb k hk).2.2⟩
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    have : c.kt+q*5^c.n+cc < c.ltr := by
      have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
      have := c.hum
      rw [Nat.succ_mul] at *
      omega
    rw [μ3, rr3, hμ1o _ (Or.inl this)]
    exact ⟨b1, hr1 b2⟩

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
# H2 / Q3, marg `keyTab` (M4): the test and the mark of a mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_mark (hB : (B : ℤ) ≤ lim.word) (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) :
    HT lim P d (Stmt.ite (Cn.eq (v 25 -' v 32) (v 10)).cond (smStmt [.st m4Cell (k 1)]) .skip)
      (M4MP2 c mem0 live0 x m p W tb) (fun _ => 60) (M4MPost c mem0 live0 x m p W tb · ·) := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs; have h5B := c.h5B
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  refine HT.mono (HT.ite (B := B) hB (Cn.eq (v 25 -' v 32) (v 10))
    (S1 := smStmt [.st m4Cell (k 1)]) (S2 := .skip) (pre := M4MP2 c mem0 live0 x m p W tb)
    (T := fun _ => 40) (post := M4MPost c mem0 live0 x m p W tb) (fun s hs => ?_) ?_ ?_)
    (fun s hs => hs) (fun s _ => by simp [Cn.cost, Expr.cost]) (fun s s' _ h => h)
  · obtain ⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩ := hs
    have hnle : c.n ≤ B := by
      have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
    have hle : s.ρ 32 ≤ s.ρ 25 := by rw [h32, h25]; exact m4_bits_le c.n x m
    simp only [Cn.ok, slRok, slEv]
    have h25le : s.ρ 25 ≤ c.n := by rw [h25]; exact m4nnX_le c.n x
    refine ⟨⟨trivial, trivial, hle, by omega⟩, trivial⟩
  · refine HT.smQT (m5E 0) hB _ _ 40 _ ?_
    rintro s ⟨⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩, hb⟩
    have hst0 := hst
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    have hcl : m4codeX c.n x m < 5^c.n := m4codeX_lt c.n x m
    have hcell : p*5^c.n+m4codeX c.n x m < c.cat*5^c.n := by
      have : (p+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hp
      nlinarith
    have eA : slEv s.ρ m4Cell = c.kt+p*5^c.n+m4codeX c.n x m := by
      simp [m4Cell, slEv, r2, r18, h20, h33]
    have hcond : s.ρ 25 - s.ρ 32 = s.ρ 10 := by
      have h := hb; simp [Cn.b, Cn.eq, slEv] at h; first | exact h | exact decide_eq_true_iff.mp h
    refine smOkQT_cons _ (T1 := 30) (T2 := 10) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok]
      refine ⟨?_, ?_, ?_⟩
      · simp [slRok, m4Cell, slEv, r2, r18, h20, h33]; omega
      · simp [slRok]; exact le_trans (by norm_num) (show 1 ≤ B by omega)
      · rw [eA]; omega
    · simp [Sm.cost, Expr.cost, m4Cell]
    · have es : s1 = ⟨s.ρ, Function.update s.μ (slEv s.ρ m4Cell) (slEv s.ρ (k 1)),
          insert ((slEv s.ρ m4Cell : ℕ) : ℤ) s.r⟩ := by rw [e1]; rfl
      have hcellN : c.kt+p*5^c.n+m4codeX c.n x m < c.kt+c.cat*5^c.n := by omega
      refine ⟨?_, fun y _ _ _ => by rw [es], ?_, ?_, ?_, ?_⟩
      · refine M4St.frame c hst0 c.ba (by simp [M4C.ba, M4C.ltr] <;> omega) (fun z hz _ => ?_)
          (by rw [es]; exact Set.subset_insert _ _) (fun y hy => by rw [es])
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; rw [eA]; omega
      · intro k hk
        obtain ⟨a1, a2, a3, a4⟩ := hArr k hk
        rw [es]
        simp only [Function.update_apply]
        rw [if_neg (by rw [eA]; simp [M4C.ltr] at *; omega), if_neg (by rw [eA]; simp [M4C.ltr] at *; omega)]
        exact ⟨a1, Set.mem_insert_of_mem _ a2, a3, Set.mem_insert_of_mem _ a4⟩
      · intro q hq cc hcc
        obtain ⟨b1, b2⟩ := hTab q hq cc hcc
        rw [es]
        simp only [Function.update_apply]
        have hq1 : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
        by_cases hq' : q = p ∧ cc = m4codeX c.n x m
        · obtain ⟨rfl, rfl⟩ := hq'
          have : c.kt+q*5^c.n+m4codeX c.n x m = slEv s.ρ m4Cell := by rw [eA]
          rw [this, if_pos rfl]
          refine ⟨?_, Set.mem_insert _ _⟩
          rw [if_pos (Or.inr ⟨rfl, by simpa [h25, h32, h10] using hcond, rfl⟩)]
          simp [slEv]
        · have hne : c.kt+q*5^c.n+cc ≠ slEv s.ρ m4Cell := by
            rw [eA]; intro h
            have : q*5^c.n+cc = p*5^c.n+m4codeX c.n x m := by omega
            apply hq'
            have hq5 : 0 < 5^c.n := by positivity
            have e1 : (q*5^c.n+cc)/5^c.n = q := by
              rw [Nat.mul_comm, Nat.mul_add_div hq5, Nat.div_eq_of_lt hcc, add_zero]
            have e2 : (p*5^c.n+m4codeX c.n x m)/5^c.n = p := by
              rw [Nat.mul_comm, Nat.mul_add_div hq5, Nat.div_eq_of_lt hcl, add_zero]
            have hqp : q = p := by rw [← e1, ← e2, this]
            refine ⟨hqp, ?_⟩
            subst hqp; omega
          rw [if_neg hne]
          refine ⟨?_, Set.mem_insert_of_mem _ b2⟩
          rw [b1]
          have : ¬ (q = p ∧ s.ρ 25 - s.ρ 32 = s.ρ 10 ∧ cc = m4codeX c.n x m) := fun h => hq' ⟨h.1, h.2.2⟩
          simp only [h25, h32, h10] at this
          by_cases ht : tb q cc
          · simp [ht]
          · simpa [ht] using this
      · rw [es]; exact Set.subset_insert _ _
      · intro z hz _
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; rw [eA]; omega
  · -- skip branch
    refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s hs => hs.1) (fun s _ => by omega)
      (fun s s' hs h => ?_)
    obtain ⟨⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩, hb⟩ := hs
    have hcond : ¬ (s.ρ 25 - s.ρ 32 = s.ρ 10) := by
      intro h; simp [Cn.b, Cn.eq, slEv, h] at hb
    subst h
    refine ⟨hst, fun y _ _ _ => rfl, hArr, fun q hq cc hcc => ?_, subset_rfl, fun z _ _ => rfl⟩
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    refine ⟨?_, b2⟩
    rw [b1]
    have : ¬ (q = p ∧ m4nnX c.n x - ∑ k ∈ Finset.range c.n,
        h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX c.n x m) := fun h => by
      apply hcond; rw [h25, h32, h10]; exact h.2.1
    by_cases ht : tb q cc
    · simp [ht]
    · simpa [ht] using this

set_option maxHeartbeats 4000000 in
theorem m4_mbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) :
    HT lim P d (m4MBody a) (M4MPre c mem0 live0 x m p W tb)
      (fun _ => 400*c.n+360) (M4MPost c mem0 live0 x m p W tb) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreM a) (M4MPre c mem0 live0 x m p W tb) (400*c.n+300)
    (fun s s1 => M4MMid c mem0 live0 x m s s1) (fun s hs => m4_pre c mem0 live0 hB hI hd x m p W tb s hs))
    (m4_mark c mem0 live0 hB x m p W tb hx) (fun s hs => hs)
    (fun s s1 hs hq => m4_mid_p2 c mem0 live0 hB x m p W tb s s1 hs hq) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq h2 => ?_)
  obtain ⟨hst2, hρ2, hA2, hT2, hr2, hF2⟩ := h2
  obtain ⟨-, -, -, hδ, hμo, hr1, -⟩ := hq
  refine ⟨hst2, fun y h1 h2 h3 => ?_, hA2, hT2, hr1.trans hr2, fun z hz1 hz2 => ?_⟩
  · rw [hρ2 y h1 h2 h3, hδ y h1 h2 h3]
  · rw [hF2 z hz1 hz2, hμo z hz2]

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
# H2 / Q3, marg `keyTab` (M4): the loop over the masks of one owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M4Tab.congr {s : SlSt} {tb tb' : ℕ → ℕ → Prop} (h : M4Tab c s tb)
    (e : ∀ q cc, tb q cc ↔ tb' q cc) : M4Tab c s tb' := by
  intro q hq cc hcc
  obtain ⟨h1, h2⟩ := h q hq cc hcc
  refine ⟨?_, h2⟩
  rw [h1]
  by_cases t : tb q cc
  · simp [t, (e q cc).mp t]
  · have : ¬ tb' q cc := fun h => t ((e q cc).mpr h)
    simp [t, this]

/-- The marks of the masks below `j`. -/
def m4tbj (n W p x : ℕ) (tb : ℕ → ℕ → Prop) (j : ℕ) : ℕ → ℕ → Prop := fun q cc =>
  tb q cc ∨ (q = p ∧ ∃ m' < j, m4nnX n x - ∑ k ∈ Finset.range n,
    h2q3m5Dg m' 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX n x m')

def M4MInv (R : ℕ → ℕ) (r0 : Set ℤ) (μ0 : ℕ → ℤ) (x p W : ℕ) (tb : ℕ → ℕ → Prop) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s.ρ y = R y) ∧
  M4Arr c s x ∧ M4Tab c s (m4tbj c.n W p x tb j) ∧ r0 ⊆ s.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s.μ z = μ0 z)

theorem M4St.upd22 {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s : SlSt} (h : M4St c mem0 live0 s) (v : ℕ) :
    M4St c mem0 live0 ⟨Function.update s.ρ 22 v, s.μ, s.r⟩ :=
  M4St.frame c h c.ltr le_rfl (fun z _ _ => rfl) subset_rfl (fun y hy => by
    simp only [Function.update_apply]; rw [if_neg (by omega)])

set_option maxHeartbeats 4000000 in
theorem m4_mloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (μ0 : ℕ → ℤ) (x p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B)
    (h20 : R 20 = p) (h25 : R 25 = m4nnX c.n x) (h10 : R 10 = W) (h31 : R 31 = 2^c.n) :
    HT lim P d (Stmt.for 22 (v 31) (m4MBody a))
      (fun s => M4MInv c mem0 live0 R r0 μ0 x p W tb 0 s)
      (fun _ => (2^c.n)*(400*c.n+360+10)+20)
      (fun _ s' => M4MInv c mem0 live0 R r0 μ0 x p W tb (2^c.n) s') := by
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h5B := c.h5B
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 22 (v 31) (2^c.n) (m4MBody a)
    (fun j s => M4MInv c mem0 live0 R r0 μ0 x p W tb j s) (fun _ => 400*c.n+360)
    (fun j hj s hinv => by
      have := hinv.2.1 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨by simp [slRok], by simp [slEv, this, h31]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast h2n.trans h5B) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
      refine ⟨M4St.upd22 c h1 0, fun y hy1 hy2 hy3 hy4 => ?_, ?_, ?_, h5, h6⟩
      · simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4
      · exact h3
      · exact h4
    · have hc : (v 31 : Expr).cost ≤ 3 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize 2^c.n = N
      nlinarith
  · refine HT.mono (m4_mbody c mem0 live0 hB hI hd x j p W (m4tbj c.n W p x tb j) hx)
      (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hA, hT, hr0, hF0⟩, h22⟩ := hs
      refine ⟨hst, by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20], h22,
        by rw [hR 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h25],
        by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10], hp, hj, hx, hWB, hA, hT⟩
    · obtain ⟨⟨hst, hR, hA, hT, hr0, hF0⟩, h22⟩ := hs
      obtain ⟨hst', hρ, hA', hT', hr', hF'⟩ := h
      have hρ22 : s'.ρ 22 = j := by
        rw [hρ 22 (by norm_num) (by norm_num) (by norm_num)]; exact h22
      refine ⟨hρ22, M4St.upd22 c hst' (j+1), fun y h1 h2 h3 h4 => ?_, hA', ?_, hr0.trans hr', fun z hz1 hz2 => by rw [hF' z hz1 hz2, hF0 z hz1 hz2]⟩
      · simp only [Function.update_apply]; rw [if_neg h1, hρ y h2 h3 h4, hR y h1 h2 h3 h4]
      · refine M4Tab.congr c hT' (fun q cc => ?_)
        unfold m4tbj
        constructor
        · rintro ((h | ⟨hq, m', hm', hh⟩) | ⟨hq, hh1, hh2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', by omega, hh⟩
          · exact Or.inr ⟨hq, j, by omega, hh1, hh2⟩
        · rintro (h | ⟨hq, m', hm', hh⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hmj : m' < j
            · exact Or.inl (Or.inr ⟨hq, m', hmj, hh⟩)
            · have : m' = j := by omega
              subst this; exact Or.inr ⟨hq, hh⟩
/-- The mask loop from any state satisfying the pre-conditions. -/
theorem m4_mloop' (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B) :
    HT lim P d (Stmt.for 22 (v 31) (m4MBody a))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧
        s.ρ 31 = 2^c.n ∧ M4Arr c s x ∧ M4Tab c s tb)
      (fun _ => (2^c.n)*(400*c.n+360+10)+20)
      (fun s s' => M4St c mem0 live0 s' ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
        M4Arr c s' x ∧ M4Tab c s' (m4tbj c.n W p x tb (2^c.n)) ∧ s.r ⊆ s'.r ∧
        (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z)) := by
  intro s r0 hr hs
  obtain ⟨h1, h20, h25, h10, h31, hA, hT⟩ := hs
  have := m4_mloop c mem0 live0 hB hI hd s.ρ s.r s.μ x p W tb hx hp hWB h20 h25 h10 h31
    s r0 hr ⟨h1, fun y _ _ _ _ => rfl, hA, ?_, subset_rfl, fun z _ _ => rfl⟩
  · exact this
  · exact hT.congr c (fun q cc => by unfold m4tbj; simp)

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
# H2 / Q3, marg `keyTab` (M4): one sample of one prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The marks after the sample `x`. -/
def m4tbS (n W p x : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := fun q cc =>
  tb q cc ∨ (q = p ∧ ∃ m' < 2^n, m4hit n E W x m' cc)

/-- The state between the decode and the test. -/
def M4S2 (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 25 = m4nnX c.n x ∧
  s.ρ 26 = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ∧ s.ρ 10 = W ∧
  s.ρ 31 = 2^c.n ∧ s.ρ 20 = p ∧ M4Arr c s x ∧ M4Bb c s E ∧ M4Tab c s tb ∧
  p < c.cat ∧ x < 5^c.n ∧ W ≤ B

def M4SPost2 (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
  M4Bb c s' E ∧ M4Tab c s' (m4tbS c.n W p x E tb) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m4_stest (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B) :
    HT lim P d (Stmt.ite (Cn.eq (v 26) (k 0)).cond (Stmt.for 22 (v 31) (m4MBody a)) .skip)
      (M4S2 c mem0 live0 x p W E tb)
      (fun _ => (2^c.n)*(400*c.n+360+10)+40) (M4SPost2 c mem0 live0 x p W E tb) := by
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); have := c.hnB; omega
  refine HT.ite (B := B) hB (Cn.eq (v 26) (k 0)) (S1 := Stmt.for 22 (v 31) (m4MBody a)) (S2 := .skip)
    (pre := M4S2 c mem0 live0 x p W E tb) (T := fun _ => (2^c.n)*(400*c.n+360+10)+20)
    (post := M4SPost2 c mem0 live0 x p W E tb) (fun s hs => ?_) ?_ ?_ |>.mono (fun s hs => hs)
    (fun s _ => by simp [Cn.cost, Expr.cost]; omega) (fun s s' _ h => h)
  · simp only [Cn.ok, slRok]
    exact ⟨trivial, by omega⟩
  · refine HT.mono (m4_mloop' c mem0 live0 hB hI hd x p W tb hx hp hWB) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
      exact ⟨hst, h20, h25, h10, h31, hA, hT⟩
    · obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
      obtain ⟨hst', hρ, hA', hT', hr', hF'⟩ := h
      have h26z : s.ρ 26 = 0 := by
        have h := hb; simp [Cn.b, Cn.eq, slEv] at h; first | exact h | exact decide_eq_true_iff.mp h
      have hz : ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) = 0 := by rw [← h26, h26z]
      refine ⟨hst', hρ, fun k hk => ?_, ?_, hr'⟩
      · obtain ⟨b1, b2, b3⟩ := hBb k hk
        have hk1 : c.bb + k < c.kt ∨ c.kt + c.cat*5^c.n ≤ c.bb + k := Or.inr (by have := c.hum; have : c.ws ≤ c.bb := (by simp [M4C.bb]; omega); omega)
        refine ⟨by rw [hF' _ hk1 (Or.inr (by simp [M4C.bb, M4C.ba]; omega))]; exact b1, hr' b2, b3⟩
      · refine hT'.congr c (fun q cc => ?_)
        unfold m4tbj m4tbS m4hit
        constructor
        · rintro (h | ⟨hq, m', hm', hh⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', hm', by rw [hz]; exact ⟨rfl, hh⟩⟩
        · rintro (h | ⟨hq, m', hm', hh1, hh⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', hm', hh⟩
  · refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s hs => hs.1) (fun s _ => by omega)
      (fun s s' hs h => ?_)
    obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
    subst h
    have hnz : ¬ (∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) = 0) := by
      rw [← h26]; intro h; simp [Cn.b, Cn.eq, slEv, h] at hb
    refine ⟨hst, fun y _ _ _ _ => rfl, hBb, hT.congr c (fun q cc => ?_), subset_rfl⟩
    unfold m4tbS m4hit
    constructor
    · exact Or.inl
    · rintro (h | ⟨hq, m', hm', hh, -⟩)
      · exact h
      · exact absurd hh hnz

def M4SPost (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧
  (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s'.ρ y = s.ρ y) ∧
  M4Bb c s' E ∧ M4Tab c s' (m4tbS c.n W p x E tb) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m4_sbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat)
    (hWB : W ≤ B) :
    HT lim P d (m4SBody a) (M4SPreC c mem0 live0 x sI p ptr W E tb)
      (fun _ => 500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)) (M4SPost c mem0 live0 x p W E tb) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreS a) (M4SPreC c mem0 live0 x sI p ptr W E tb) (500*c.n+400)
    (fun s s1 => M4SMid c mem0 live0 x E tb s s1)
    (fun s hs => m4_preS c mem0 live0 hB hI hd x sI p ptr W E tb s hs))
    (m4_stest c mem0 live0 hB hI hd x p W E tb hx hp hWB) (fun s hs => hs)
    (fun s s1 hs hq => ?_) (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq h2 => ?_)
  · obtain ⟨-, h20, -, -, h10, h31, -⟩ := hs
    obtain ⟨hst1, h37, h25, h26, hδ, -, -, hA, hBb, hT⟩ := hq
    exact ⟨hst1, h25, h26, by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
      by rw [hδ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31],
      by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20], hA, hBb, hT, hp, hx, hWB⟩
  · obtain ⟨hst2, hρ2, hB2, hT2, hr2⟩ := h2
    obtain ⟨-, -, -, -, hδ, -, hr1, -⟩ := hq
    exact ⟨hst2, fun y h1 h2 h3 h4 h5 h6 h7 => by rw [hρ2 y h1 h2 h3 h4, hδ y h2 h5 h6 h7],
      hB2, hT2, hr1.trans hr2⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2


end APSPResearch

end
