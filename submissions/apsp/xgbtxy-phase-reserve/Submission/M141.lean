import Submission.M114
import Submission.M115
import Submission.M116
import Submission.M128
import Submission.M139
import Submission.M140
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M77
import Submission.M78
import Submission.M8
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: the pairs part `frontierL2WI_pairs`

`frontierL2WI_pairs_done : type_of% @frontierL2WI_pairs`.

The entry reads the setup record `[fr, srt, xi, lay, B]` and the
pass context at `stop = mem (lay+10)`, computes the layout (`M`, `W`, `k`, `side`, `4^k`,
`width`, `l2Win`, `LP`), writes the powers table at `fr`, runs the pair procedure for every
`q = i·n+j < n²` and writes the record `[E, srt, xi, lay, B, pt]`. The pair procedure
 reduces `μ(ab+q)` mod `p` (`emod`, charged to `h2EnvU`), splits the
residue into the two positions, decodes both sides (bands, sorted rank → mask, label bits,
complement columns), computes the GF(2) signs and the `4k` key codes by Horner's rule. The
model `L2wpGeo` is the specification by `l2wp_rowMath`.

## Parts

| part | file | content |
|---|---|---|
| `l2wp_mskFacts`, `l2wp_rowMath` | `IPairsMath` | math: the model is `l2wPairWords` / `l2wKeyAt` |
| `l2wp_emod_imeets`, `l2wp_div_imeets`, `l2wp_bits_imeets`, `l2wp_cols_imeets`, `l2wp_signs_imeets`, `l2wp_key_imeets` | `IPairsProcs` | leaf procedures |
| `l2wp_keys_imeets`, `l2wp_dec_imeets`, `l2wp_pair_imeets` | `IPairsDec` | keys, side decoder, one pair |
| `l2wp_ok`, `l2wp_entry_iends`, `l2wpNeed_poly`, `l2wip_time_le`, `l2wp_time_env` | `IPairsEntry` | sizes, entry, need, clock |

The composition `l2wp_stage` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 4000000 in
/-- (composition) The pairs stage from the parts. -/
theorem l2wp_stage (ps : PlanStage) : Nonempty (L2Stage (L2WISetup ps) (L2WIPairs ps)) := by
  obtain ⟨C,N,hEnv⟩ := l2wp_time_env
  refine ⟨{
    lib := l2wipLib
    entry := 0
    K := C
    N := N
    g := l2wpTime
    need := l2wpNeed
    need_poly := l2wpNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hlay,srt,xi,hRec,hRecL,hrfr,hsrt,hxi,hS,hG⟩ := hPre
  have hE := (l2wipLib_get hInst).1
  obtain ⟨σ',t,r',hExec,ht,o0,okeep,olive,oseg,ospan,orows,otabL⟩ :=
    l2wp_entry_iends (hn := hn) hInst hLaid hlay hRec hRecL hrfr hS hG hOk
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,-,hFree⟩,-,-,hStop,-⟩ := hLaid'
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hab : x.ab+x.n*x.n ≤ fr := by
    have := hIn.pre.1.belowAB
    simp only [freeBase,descBase,powersBase,loBase] at hFree
    omega
  obtain ⟨sl,sv,stop',sspan⟩ := hS
  obtain ⟨gv,gtop,gspan⟩ := hG
  obtain ⟨ok,hcells⟩ := l2wp_ok (srt := srt) (xi := xi) hn hIn hab (by omega) (by omega) hOk
  set c := l2wpCfgOf x hp fr srt xi with hc
  have hpw : c.pw = fr := rfl
  have hrc : c.rc = c.pt+x.n*x.n*c.S := rfl
  have hE6 : c.E = c.rc+6 := rfl
  have hpt : fr ≤ c.pt := by
    simp only [L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,L2wpCfg.A1,hpw]; omega
  have hS4 : c.S = l2wPairStride x hp := rfl
  have hcG : c.G = l2wpGeoOf x hp := rfl
  refine ⟨_,hE,σ',t,r',c.rc,c.E,?_,hExec,o0,by omega,by omega,by omega,?_,?_,okeep,?_⟩
  · -- the clock
    have h1 := l2wip_time_le hp hn hs hIn.guard.2
    unfold h2Clock
    split_ifs with hreg
    · have := hEnv _ hreg; omega
    · omega
  · simpa using oseg 0 (by simp)
  · simpa using ospan 0 le_rfl (by norm_num)
  -- the postcondition
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => okeep z (by omega)) olive,by omega,
    srt,xi,c.pt,oseg,ospan,by omega,hsrt,hxi,by omega,
    ⟨sl,fun j hj => by rw [okeep _ (by omega)]; exact sv j hj,by omega,
      fun i a b => olive (sspan i a b)⟩,
    ⟨fun i q => ?_,by omega,fun i a b => olive (gspan i a b)⟩,?_⟩
  · have hi := i.isLt; have hq := q.isLt
    have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
      calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
        _ = (i.val+1)*pcW x hp := by ring
        _ ≤ outer x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    rw [okeep _ (by omega)]
    exact gv i q
  · refine ⟨fun q hq => ?_,by rw [← hS4]; omega,fun i h0 h1 => ?_⟩
    · obtain ⟨w0,w1,w2,w3,wk⟩ := orows q hq
      obtain ⟨m1,m2⟩ := l2wp_rowMath x hp hn source hq
      refine ⟨fun i hi => ?_,fun side opp start hst => ?_⟩
      · rw [m1]
        simp only [List.length_cons,List.length_nil] at hi
        rw [← hS4]
        interval_cases i
        · simpa [L2wpCfg.row,hcG] using w0
        · simpa [L2wpCfg.row,hcG] using w1
        · simpa [L2wpCfg.row,hcG,Nat.add_assoc] using w2
        · simpa [L2wpCfg.row,hcG,Nat.add_assoc] using w3
      · rw [m2 side opp start hst,← hS4]
        exact wk side opp start hst
    · have h1' : i < ((x.n*x.n*c.S : ℕ) : ℤ) := by rw [hS4]; exact h1
      have := otabL i.toNat (by omega)
      rwa [show ((c.pt+i.toNat : ℕ) : ℤ) = (c.pt : ℤ)+i by push_cast; omega] at this

theorem frontierL2WI_pairs_done : stub_pi% @APSPResearch.Frontier.frontierL2WI_pairs.stmt :=
  l2wp_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the stage `frontierL2WI_jobs`

The body walks the classes `rem ≤ M/2`, the rounds `τ < 4k`, the buckets of the round and the
runs, and writes per item the grid chunks of `(rows, cols)` as table rows `[rp, #rows, cp, #cols,
depth, gp, 0, 0]`. The row and column pointers point into the bucket permutation and the class
lists (nothing is copied); only the ten group words of an item are written, at a slot of
`[gbase, tab)`. The record is `[tab+8·#jobs, tab, #jobs, lay, B]`.

The table rows are the plan `l2wIxPlan` of the items `l2wjItems` (`l2wj_allJobs_eq`), which form a
grid (`l2wjItems_grid`). The need is `polyBound (30+pairC) 10` cells, the word
`inner¹¹·2¹¹·(2n)⁴⁴` (the depth search compares `(inner·2^W)^11`) and depth 2; the clock is
`10⁷·(pairC+1)·l2LayEnv 6`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Need of the jobs stage. -/
def l2wjNeed (pc : ℕ) (pars : List ℕ) : Need :=
  ⟨l2wAction.inner^11*2^11*(2*parN pars)^44,polyBound (30+pc) 10 pars,2⟩

theorem l2wjNeed_poly (pc : ℕ) : PolyNeedN (l2wjNeed pc) := by
  obtain ⟨S0,hS0⟩ : ∃ S0, S0 = l2wAction.inner^11*2^11 := ⟨_,rfl⟩
  refine ⟨S0+44+30+pc,44,fun pars => ⟨?_,?_,?_⟩⟩
  · show l2wAction.inner^11*2^11*(2*parN pars)^44 ≤ _
    rw [← hS0]
    have hP := oracleParam_le_prod pars 0
    have hN : parN pars = pars[0]?.getD 0 := rfl
    set P := (pars.map (·+1)).prod
    have h1 : S0 ≤ 2^S0 := (Nat.lt_two_pow_self).le
    have h2 : (2*parN pars)^44 ≤ 2^44*P^44 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 44
    calc S0*(2*parN pars)^44 ≤ 2^S0*(2^44*P^44) := Nat.mul_le_mul h1 h2
      _ = 2^(S0+44)*P^44 := by rw [pow_add]; ring
      _ ≤ polyBound (S0+44+30+pc) 44 pars := by
          unfold polyBound
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact polyBound_mono (by omega) (by norm_num) pars
  · show 2 ≤ polyBound _ _ pars
    unfold polyBound
    have : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (oracleParam_le_prod pars 0)
    have h1 : 1 ≤ (pars.map (·+1)).prod^44 := Nat.one_le_pow _ _ this
    have h2 : 2 ≤ 2^(S0+44+30+pc) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h2 (Nat.le_mul_of_pos_right _ h1)

theorem l2wj_cells_arith {P pc W Mh k runs N Cm n J : ℕ} (hP : 1 ≤ P) (hW : W ≤ 5*P)
    (hMh : Mh+1 ≤ 3*P) (hk : k ≤ 21*P) (hr : runs ≤ 47*P) (hN : N ≤ P^2) (hn : n+1 ≤ P)
    (hCm : Cm ≤ 6*pc*P^5) (hJ : J ≤ (Mh+1)*(4*k*(runs*(N*Cm)))) :
    W+7+10*((Mh+1)*(4*k)*N*runs)+8*J+2^20*(n+1)^2 ≤ 2^(30+pc)*P^10 := by
  have p1 : (Mh+1)*(4*k)*N*runs ≤ (3*P)*(4*(21*P))*(P^2)*(47*P) := by gcongr
  have p2 : J ≤ (3*P)*(4*(21*P)*((47*P)*(P^2*(6*pc*P^5)))) := hJ.trans (by gcongr)
  have e1 : (3*P)*(4*(21*P))*(P^2)*(47*P) = 11844*P^5 := by ring
  have e2 : (3*P)*(4*(21*P)*((47*P)*(P^2*(6*pc*P^5)))) = 71064*(pc*P^10) := by ring
  rw [e1] at p1; rw [e2] at p2
  have q1 : P^5 ≤ P^10 := Nat.pow_le_pow_right hP (by norm_num)
  have q2 : P ≤ P^10 := Nat.le_self_pow (by norm_num) _
  have q3 : P^2 ≤ P^10 := Nat.pow_le_pow_right hP (by norm_num)
  have q4 : (n+1)^2 ≤ P^2 := Nat.pow_le_pow_left hn 2
  have h2pc : pc+1 ≤ 2^pc := Nat.lt_two_pow_self
  have q5 : (pc+1)*P^10 ≤ 2^pc*P^10 := Nat.mul_le_mul_right _ h2pc
  have e3 : (pc+1)*P^10 = pc*P^10+P^10 := by ring
  have e4 : 2^(30+pc)*P^10 = 2^30*(2^pc*P^10) := by rw [pow_add]; ring
  rw [e4]
  omega

theorem l2wj_sm_arith (W : ℕ) : W*W+10*W+2 ≤ (W+2)^4 := by
  have e1 : (W+2)^4 = W^4+8*W^3+24*W^2+32*W+16 := by ring
  have e2 : W*W = W^2 := (sq W).symm
  omega

set_option maxHeartbeats 32000000 in
theorem l2wj_main (ps : PlanStage) : Nonempty (L2Stage (L2WIBuckets ps) (L2WIOut ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 6
  refine ⟨{
    lib := l2wjLib
    entry := 0
    K := 10^7*(ps.pairC+1)*Cenv
    N := Nenv
    g := fun pars => 10^7*(ps.pairC+1)*l2LayEnv 6 pars
    need := l2wjNeed ps.pairC
    need_poly := l2wjNeed_poly ps.pairC
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3⟩ := l2wjLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,ct,bt,hseg,hspan,hrfr,hsrt,hxi,hpt,hct,hbt,hSorted,hGamma,hTab,hCols,
    hBk⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨hSI,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  obtain ⟨hI,-,hGood,-⟩ := hSI
  obtain ⟨-,hs1,hsn,hp1⟩ := hI.pre
  have hFit := hI.guard.2
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨h3M,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1 hFit
  have hSW : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hcellsOk : fr+polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x) ≤ lim.space :=
    hOk.cells
  have hdepthOk : d+2 ≤ lim.depth := hOk.depth
  have hwordOk : ((l2wAction.inner^11*2^11*(2*x.n)^44 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hI.word
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : ((2 : ℕ) : ℤ)^132 ≤ ((2*x.n : ℕ) : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by push_cast; omega) 132
    have h2' : (100 : ℤ) ≤ ((2 : ℕ) : ℤ)^132 := by norm_num
    linarith
  have std : Std lim := ⟨hSW,h100⟩
  -- the scalars
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  have hpcW : pcW x hp = M+k := rfl
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts M (pcW x hp) (pcW_eq x hp)
  set c := l2wjCfgOf x hp r fr gh.lay gh.stop pt ct bt with hc
  have cr : c.r = r := rfl
  have cfr : c.fr = fr := rfl
  have clay : c.lay = gh.lay := rfl
  have cst : c.stop = gh.stop := rfl
  have cn : c.n = x.n := rfl
  have cpt : c.pt = pt := rfl
  have cct : c.ct = ct := rfl
  have cbt : c.bt = bt := rfl
  have cM : c.M = M := rfl
  have ck : c.k = k := rfl
  have cW : c.W = (36*M+24)/25 := rfl
  have cMh : c.Mh = M/2 := rfl
  have cN : c.N = x.n*x.n := rfl
  have cruns : c.runs = 2*(M+k)+1 := rfl
  have hk10 : k ≤ 10*M := by omega
  have hWM : c.W ≤ 2*M+1 := by rw [cW]; omega
  have hMhW : c.Mh ≤ c.W := by rw [cMh,cW]; omega
  have hWk : 0 < c.k → c.W ≤ c.k := fun h => l2wWin_le_proof h
  -- the class lists
  set S := l2wSlabs x with hSdef
  set E := lowChannelCount M with hEdef
  set T := plan.shiftsL.length*plan.shiftsR.length with hTdef
  set cut := selectorLowFullFoldCutoff M with hcutdef
  set Cm := S*(l2Copies x hp plan*cut) with hCmdef
  have hcps : l2Copies x hp plan = E*T := l2wc_copies_eq
  have hcut : cut ≤ M+1 := selectorLowFullFoldCutoff_le M
  have hT : T ≤ ps.pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  have hclen : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen mem rem u ≤ Cm := l2wj_clen_le hCols
  have inp : 0 < c.k → c.InOk mem live := fun _ => l2wj_inOk hBk hCols hTab (by omega)
  -- the number of jobs
  have hJ : (c.jobsOut mem).length ≤ (c.Mh+1)*(4*c.k*(c.runs*(c.N*Cm))) := by
    unfold L2wjCfg.jobsOut
    split_ifs with h
    · simp
    · exact L2wjCfg.allJobs_len_le (inp (by omega)) hclen
  -- the cells
  obtain ⟨Pp,hPp⟩ : ∃ Pp, Pp = (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := ⟨_,rfl⟩
  have hpb : polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x) = 2^(30+ps.pairC)*Pp^10 := by
    rw [hPp]; unfold polyBound; rfl
  have hns : (x.n+1)*(x.s+1) ≤ Pp := by
    rw [hPp,mul_one]; apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hns' : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
  have hP1 : 1 ≤ Pp := by omega
  have hPn : x.n+1 ≤ Pp := by omega
  have hMP : M ≤ 2*Pp := by
    have := (Nat.lt_pow_self (by norm_num : 1 < 4) : M < 4^M); omega
  have hSP : S ≤ Pp := by
    have := Nat.div_le_self (x.n+x.s-1) x.s
    rw [hSdef]; unfold l2wSlabs; omega
  have hE2 : E ≤ 2*Pp := by have := l2wj_channelCount_le M; omega
  have hlog : Nat.log 2 x.n+1 ≤ x.n := Nat.log_lt_self 2 (by omega)
  have hTP : T ≤ ps.pairC*Pp^2 :=
    hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hcut3 : cut ≤ 3*Pp := by omega
  have hCmP : Cm ≤ 6*ps.pairC*Pp^5 := by
    calc Cm = S*((E*T)*cut) := by rw [hCmdef,hcps]
      _ ≤ Pp*(((2*Pp)*(ps.pairC*Pp^2))*(3*Pp)) :=
          Nat.mul_le_mul hSP (Nat.mul_le_mul (Nat.mul_le_mul hE2 hTP) hcut3)
      _ = 6*ps.pairC*Pp^5 := by ring
  have hWP : c.W ≤ 5*Pp := by omega
  have hMhP : c.Mh+1 ≤ 3*Pp := by rw [cMh]; omega
  have hkP : c.k ≤ 21*Pp := by rw [ck]; omega
  have hrP : c.runs ≤ 47*Pp := by rw [cruns]; omega
  have hNP : c.N ≤ Pp^2 := by
    rw [cN,pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hcells := l2wj_cells_arith hP1 hWP hMhP hkP hrP hNP hPn hCmP hJ
  have hcells' := hcells.trans (le_of_eq hpb.symm)
  have htabE : c.tab = fr+c.W+7+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := by
    show c.rc+5+10*c.Imax = _
    show fr+c.W+2+5+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) = _
    omega
  have hroom : c.tab+8*(c.jobsOut mem).length+2^20*(c.n+1)^2 ≤ lim.space := by
    rw [cn,htabE]; omega
  -- the word
  have h4n : 4^M ≤ 2*x.n := h4Mx
  have h2Wn : 2^c.W ≤ (2*x.n)^2 := by
    calc 2^c.W ≤ 2^(2*M+1) := Nat.pow_le_pow_right (by norm_num) hWM
      _ = 2*4^M := by rw [pow_succ,pow_mul]; norm_num; ring
      _ ≤ 2*(2*x.n) := by omega
      _ = 4*x.n := by ring
      _ ≤ 4*(x.n*x.n) := Nat.mul_le_mul_left _ (Nat.le_mul_self _)
      _ = (2*x.n)^2 := by ring
  have hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word := by
    have hle : c.Bw ≤ l2wAction.inner^11*2^11*(2*x.n)^44 := by
      unfold L2wjCfg.Bw
      calc (l2wAction.inner*2^c.W)^11 ≤ (l2wAction.inner*(2*x.n)^2)^11 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2Wn) 11
        _ = l2wAction.inner^11*(2*x.n)^22 := by ring
        _ ≤ l2wAction.inner^11*2^11*(2*x.n)^44 := by
            have : (2*x.n)^22 ≤ (2*x.n)^44 := Nat.pow_le_pow_right (by omega) (by norm_num)
            have h2 : 1 ≤ 2^11 := Nat.one_le_two_pow
            calc l2wAction.inner^11*(2*x.n)^22 ≤ l2wAction.inner^11*(2*x.n)^44 :=
                  Nat.mul_le_mul_left _ this
              _ = l2wAction.inner^11*1*(2*x.n)^44 := by ring
              _ ≤ _ := by gcongr
    exact le_trans (by exact_mod_cast hle) hwordOk
  have hsm : c.Mh*c.W+c.k+1 ≤ c.Bw := by
    have q : c.W+2 ≤ 2^(c.W+1) := Nat.lt_two_pow_self
    have q2 : 2^(c.W+1) ≤ l2wAction.inner*2^c.W := by
      rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_right _ l2wj_inner_ge
    have q3 : (c.W+2)^4 ≤ c.Bw := by
      unfold L2wjCfg.Bw
      calc (c.W+2)^4 ≤ (l2wAction.inner*2^c.W)^4 := Nat.pow_le_pow_left (q.trans q2) 4
        _ ≤ (l2wAction.inner*2^c.W)^11 :=
            Nat.pow_le_pow_right (Nat.mul_pos (by have := l2wj_inner_ge; omega) (Nat.two_pow_pos _)) (by norm_num)
    have q4 : c.Mh*c.W ≤ c.W*c.W := Nat.mul_le_mul_right _ hMhW
    have q5 : c.k ≤ 10*c.W+1 := by rw [ck,cW]; omega
    have q6 := l2wj_sm_arith c.W
    omega
  -- the context words
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have lv (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi)
    push_cast; exact this
  have lr : ∀ i < 8, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrec : ∀ i (hi : i < 8), mem (r+i) =
      [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ),(bt : ℤ)][i]'(by
        simpa using hi) :=
    fun i hi => hseg i _
  -- run
  have hRun := l2wjBody_iends (P := P) (d := d) (b := base)
    (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live) c (s := x.s) (p := x.p) (K := pcW x hp)
    (Bz := ((pcB x hp : ℕ) : ℤ)) hb1 hb2 hb3 std (by omega)
    (by show frame [0,(r : ℤ),(fr : ℤ)] 1 = (r : ℤ); simp [frame])
    (by show frame [0,(r : ℤ),(fr : ℤ)] 2 = (fr : ℤ); simp [frame])
    (by show mem (r+3) = ((gh.lay : ℕ) : ℤ); simpa using hrec 3 (by norm_num))
    (by show mem (r+4) = ((pcB x hp : ℕ) : ℤ); simpa using hrec 4 (by norm_num))
    (by exact h10) (by exact e0) (by exact e5) (by exact e6)
    (by show mem (r+5) = ((pt : ℕ) : ℤ); simpa using hrec 5 (by norm_num))
    (by show mem (r+6) = ((ct : ℕ) : ℤ); simpa using hrec 6 (by norm_num))
    (by show mem (r+7) = ((bt : ℕ) : ℤ); simpa using hrec 7 (by norm_num)) lr
    (by
      have := hLayL 10 (by omega) (by norm_num)
      push_cast; exact this)
    (by show ((gh.stop : ℕ) : ℤ) ∈ live; simpa using lv 0 (by norm_num)) (lv 5 (by norm_num)) (lv 6 (by norm_num))
    (by rw [cr,cfr]; omega) (by rw [clay,cfr]; omega) (by rw [cst,cfr]; omega) (by rw [cn]; exact hn1)
    rfl (by rw [cM,cn]; exact h4Mx) (by rw [cM]; exact hKiff) (by rw [cM]; omega) (by rw [cM]; omega)
    (by rw [ck,cM,hpcW]; omega) cW cMh hWk hMhW inp hroom hBw hsm
  obtain ⟨out,t,live',hExec,ht,g0,gseg,glive,gtab,gmem,gsub⟩ := hRun
  -- the clock
  have hLg : l2Lg (foldedScratchOracleTask.pars x) = Nat.log 2 x.n+M+1 := rfl
  set G := l2Lg (foldedScratchOracleTask.pars x) with hGdef
  have hG1 : 1 ≤ G := by rw [hLg]; omega
  have hE1 : 1 ≤ E := lowChannelCount_pos M
  have hS1 : 1 ≤ S := by
    rw [hSdef]; unfold l2wSlabs
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hCmG : Cm ≤ S*(E*(ps.pairC*G^2))*G := by
    calc Cm = S*((E*T)*cut) := by rw [hCmdef,hcps]
      _ ≤ S*((E*(ps.pairC*G^2))*G) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
            (hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) (by omega))
      _ = _ := by ring
  have hPost : l2wjPostTime ≤ 1000 := by
    simp [l2wjPostTime,l2wjStoresTime,Expr.cost]
  have hloop : (if c.k = 0 then 0 else c.loopTime mem) ≤
      (c.Mh+1)*(100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70)+8 := by
    split_ifs with h
    · omega
    · exact L2wjCfg.loopTime_le (inp (by omega)) (by rw [cMh,ck]; omega) hclen (by rw [cruns]; omega)
  have hTime : t ≤ 10^7*(ps.pairC+1)*((S*(x.n*x.n)+1)*(G^6*E)) := by
    refine ht.trans (le_trans ?_ (l2wj_clock_arith (N := x.n*x.n) (M := M) (K := pcW x hp) (W := c.W)
      (Mh := c.Mh) (k := c.k) (runs := c.runs) (Cm := Cm) (Post := l2wjPostTime) hG1 hE1 hS1
      (by rw [hLg]; omega) (by rw [hLg]; omega) (by rw [hLg]; omega) (by rw [hLg,cMh]; omega)
      (by rw [hLg,ck]; omega) (by rw [hLg,cruns]; omega) hCmG hPost))
    unfold l2wjBodyTime l2wjPreTime
    dsimp only
    rw [cN] at hloop
    rw [cM]
    omega
  have hEnvB : (S*(x.n*x.n)+1)*(G^6*E) = l2LayEnv 6 (foldedScratchOracleTask.pars x) := rfl
  have htime : t ≤ 10^7*(ps.pairC+1)*l2LayEnv 6 (foldedScratchOracleTask.pars x) := by
    rw [← hEnvB]; exact hTime
  -- the output
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hgE : c.gbase = c.rc+5 := rfl
  have hrcE : c.rc = fr+c.W+2 := rfl
  have hkeep : ∀ z < fr, out.mem z = mem z := gmem
  refine ⟨_,hb0,out,t,live',c.rc,c.tab+8*(c.jobsOut mem).length,?_,hExec,g0,by omega,by omega,
    ?_,?_,?_,hkeep,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : 10^7*(ps.pairC+1)*l2LayEnv 6 (foldedScratchOracleTask.pars x) ≤
          10^7*(ps.pairC+1)*Cenv*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        rw [mul_assoc _ Cenv]; exact Nat.mul_le_mul_left _ hb
      omega
    · rw [if_neg hreg]; beta_reduce; omega
  · show c.tab+8*(c.jobsOut mem).length ≤ fr+polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x)
    rw [htabE]; omega
  · simpa using gseg 0 (by simp)
  · simpa using glive 0 (by norm_num)
  -- the post
  refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hkeep z (by omega)) gsub,by omega,?_⟩
  by_cases hk0 : outer x hp = 0
  · left
    refine ⟨hk0,?_⟩
    have hj : c.jobsOut mem = ([] : List (L2WJob (mid x hp) (outer x hp))).map l2wjToRaw := by
      have hk0' : c.k = 0 := hk0
      unfold L2wjCfg.jobsOut; rw [if_pos hk0']; rfl
    rw [hj] at gseg gtab ⊢
    exact l2wj_planAt c _ gseg glive gtab
  · right
    have hNZ : NeZero (outer x hp) := ⟨hk0⟩
    have hW : l2Win x hp ≤ outer x hp := l2wWin_le_proof (by omega)
    refine ⟨hNZ,hW,l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2),
      l2wjItems_grid hBk hCols,?_⟩
    have hj : c.jobsOut mem = (l2wIxPlan x hp hn source plan hW
        (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2))).map l2wjToRaw := by
      have : c.jobsOut mem = c.allJobs mem := by
        have hk0' : c.k ≠ 0 := hk0
        unfold L2wjCfg.jobsOut; rw [if_neg hk0']
      rw [this]
      exact l2wj_allJobs_eq hW hBk hCols hTab
    rw [hj] at gseg gtab ⊢
    exact l2wj_planAt c _ gseg glive gtab

/-- The jobs stage. -/
theorem frontierL2WI_jobs_done : stub_pi% @APSPResearch.Frontier.frontierL2WI_jobs.stmt := l2wj_main

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (1/3): the entries line with a log factor; `l2w_bitsFits`

`l2wc_entries_gen`: `F·k·l2WidthMax ≤ C·(env+1)` on the regular set for any factor
`F ≤ c·L·n^δ`. The exponent is `3-b+(b+φ)ψ+7·10⁻¹⁴+δ`, and the read margin
`(b+φ)(reads-ψ) ≥ b·67·10⁻⁹ ≥ 2.9·10⁻⁹` (`l2w_reads_lower`, `savedFullFoldLowEntropy_upper`)
pays for `δ ≤ 2.9·10⁻⁹-7·10⁻¹⁴`. With `F = h2WMax+1 ≤ 133·L` this is `l2w_bitsFits`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The entries bound `k·l2WidthMax` times a factor `F ≤ c·L·n^δ`, paid by the read margin
`(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`. -/
theorem l2wc_entries_gen (pairC c : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hδm : 7/10^14+δ ≤ 29/10^10)
    (F : List ℕ → ℝ) (hF : ∀ pars, h2Regular 2 pars → 0 ≤ F pars ∧
      F pars ≤ (c : ℝ)*((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^δ) :
    ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    F pars*(((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      (C : ℝ)*((h2Env pars : ℝ)+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := (c : ℝ)*(540*((pairC : ℝ)+1)*2*A^7*8)
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hF0,hF1⟩ := hF pars hReg
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW0 : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hkL : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M ≤ 10*L := by
    have := outer_le M; omega
  have hW : (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
      540*(pairC+1)*(u*(L^5*chan)) := by
    calc (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
          (10*L)*(54*(pairC+1)*(u*(L^4*chan))) := Nat.mul_le_mul hkL hW0
      _ = _ := by ring
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+7*ε₁+δ
  have hReal : F pars*(((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      K*(n : ℝ)^X := by
    have hW' : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^5 ≤ (A*(n : ℝ)^ε₁)^5 := pow_le_pow_left₀ (by positivity) hL 5
    have hF2 : F pars ≤ (c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ := by
      refine hF1.trans ?_
      have : ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ) = (L : ℝ) := rfl
      rw [this]; gcongr
    calc _ ≤ ((c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ)*
          (540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ)))) :=
          mul_le_mul hF2 hW' (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ)*(540*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*
            ((A*(n : ℝ)^ε₁)^5*((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ)))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(6+1)*((n : ℝ)^((b+φ)*ψ)*(n : ℝ)^δ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0,
              ← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent] at h
    have hr := l2w_reads_lower
    have hψu : ψ ≤ 40305471/10^8 := by
      have h := savedFullFoldLowEntropy_upper
      have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
      rw [h3] at h
      exact h.le
    have hgap : (29/10^10 : ℝ) ≤ (b+φ)*(savedHighSparseReadBudget-ψ) := by
      have h1 : (67/10^9 : ℝ) ≤ savedHighSparseReadBudget-ψ := by linarith
      have h2 : (4460277595135337/10^17 : ℝ) ≤ b+φ := by
        simp only [b]; unfold fullFoldWitnessBlockExponent; linarith
      calc (29/10^10 : ℝ) ≤ (4460277595135337/10^17)*(67/10^9) := by norm_num
        _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by linarith)
    have hsl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
    have hX : X = 3-b+(b+φ)*savedHighSparseReadBudget-((b+φ)*(savedHighSparseReadBudget-ψ))+
        (7*ε₁+δ) := by simp only [X]; ring
    rw [hX]
    simp only [ε₁] at hX ⊢
    unfold fullFoldWitnessBlockExponent at h
    simp only [b] at hgap ⊢
    unfold fullFoldWitnessBlockExponent at hgap ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have h1 := hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
  have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  nlinarith

/-- The off-regular clock of the batch-read term, for any writer width `Wc`. -/
def l2wcBitsClock (Wc pairC : ℕ) (pars : List ℕ) : ℕ :=
  (h2WMax Wc pars+1)*l2wpEntriesClock pairC pars

/-- `l2w_bitsFits` for any writer width `Wc` (`h2WMax Wc+1 ≤ (2·Wc+1)·L`). -/
theorem l2wc_bits (Wc pairC : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    (h2WMax Wc (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      h2Clock K N g (foldedScratchOracleTask.pars x) := by
  obtain ⟨C,N,hC⟩ := l2wc_entries_gen pairC (2*Wc+1) 0 le_rfl (by norm_num)
    (fun pars => ((h2WMax Wc pars+1 : ℕ) : ℝ)) (fun pars _ => by
      refine ⟨Nat.cast_nonneg _,?_⟩
      rw [Real.rpow_zero,mul_one]
      have : h2WMax Wc pars+1 ≤ (2*Wc+1)*(Nat.log 2 (parN pars)+h2Mid pars+1) := by
        unfold h2WMax
        have := Nat.mul_le_mul_left Wc (show Nat.log 2 (parN pars)+2 ≤
          2*(Nat.log 2 (parN pars)+h2Mid pars+1) by omega)
        nlinarith
      exact_mod_cast this)
  refine ⟨C,N,l2wcBitsClock Wc pairC,fun x _ hp plan hG => ?_⟩
  have hP := frontierL2P_packed_done pairC x hp plan hG
  have hle : (h2WMax Wc (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
  unfold h2Clock
  split_ifs with hR
  · have h := hC _ hR
    have h' : ((l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) : ℕ) : ℝ) ≤
        (C : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
      unfold l2wcBitsClock l2wpEntriesClock; push_cast at h ⊢; exact h
    have h'' : l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) ≤
        C*(h2Env (foldedScratchOracleTask.pars x)+1) := by exact_mod_cast h'
    simpa using hle.trans h''
  · exact hle.trans (Nat.le_add_left _ _)

theorem l2w_bitsFits_done : stub_pi% @l2w_bitsFits.stmt := fun pairC W => l2wc_bits W pairC

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (2/3): the startup count at ball exponent `11/10` fits

`l2wStartupCount (11/10)` is the Yates line of `l2wBankWork` with `ball^{11/10}` in place of
`ball`; `frontierL2P_levelStartup` bounds it directly: `Σ_a C(2M,a)·ball^{11/10}·2^M ≤
cutoff·#ch·2^W`. The proof is `l2w_bank_regular` without the root line, times a factor
`F ≤ c·L·n^{3·10⁻¹¹}`. The exponent is `3-b+(b+φ)ψ+(φ-b)/2+8·10⁻¹⁵+3·10⁻¹¹`, paid by the read
margin `(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The Yates sum at ball exponent `11/10`: `Σ_a C(2M,a)·ball^{11/10}·2^M ≤ cutoff·#ch·2^W`. -/
theorem l2wc_yates_sum : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      ((2*M).choose a : ℝ)*(binaryBallVolume ((36*M+24)/25)
        ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)^(11/10 : ℝ))*2^M ≤
      (selectorLowFullFoldCutoff M : ℝ)*((lowChannelCount M : ℝ)*2^((36*M+24)/25)) := by
  obtain ⟨M₀, h⟩ := frontierL2P_levelStartup_done
  refine ⟨M₀, fun M hM => ?_⟩
  have hsq : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [Finset.sum_mul]
  calc _ ≤ ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
        (lowChannelCount M : ℝ)*2^((36*M+24)/25) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hc := selectorLowFullFoldCutoff_le M
        have hb := h M hM a ha' ((M-a)/2) (by omega)
        rw [hsq] at hb
        refine le_trans (le_of_eq ?_) hb
        ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- The regular case: `F·l2wStartupCount (11/10) ≤ K·(h2Env+1)` for `n ≥ N` and
`0 ≤ F ≤ c·L·n^{3·10⁻¹¹}`. -/
theorem l2wc_startup_regular (pairC c : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → h2Regular N (foldedScratchOracleTask.pars x) →
    ∀ F : ℝ, 0 ≤ F → F ≤ (c : ℝ)*((Nat.log 2 x.n+mid x hp+1 : ℕ) : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ) →
    F*l2wStartupCount x hp plan (11/10) ≤ K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  obtain ⟨M₀, hY⟩ := l2wc_yates_sum
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let γ := Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)
  let ε₁ : ℝ := 1/10^15
  let A : ℝ := 2*(2/ε₁+1)
  let C1 : ℝ := 10^6*((pairC : ℝ)+1)
  let K : ℝ := (c : ℝ)*(10^5*((pairC : ℝ)+1))*A^8*2
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψh : ψ ≤ 1/2 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    simp only [ψ]; linarith
  have hγ := l2w_gamma_le
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 1 ≤ A := by simp only [A]; have : 0 ≤ 2/ε₁ := by positivity
                        linarith
  have hC1 : 0 ≤ C1 := by positivity
  have hK : 0 ≤ K := by positivity
  have hEv1 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)*4^1000)^12 ≤ (n : ℝ)^(88/10^14 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hEv2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ)^M₀ ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (eventually_ge_atTop 2)))
  refine ⟨⌈K⌉₊, N₀, fun x hp plan hG hReg F hF0 hF => ?_⟩
  obtain ⟨hN, hs, hp2, hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hReserve0, hM0n, hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hsLo,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsLo hsHi hs1 hsn
  have hp0 : (0 : ℝ) < pv := by exact_mod_cast (show 0 < pv by omega)
  set φ := Real.logb n pv with hφdef
  have hφ0 : 0 ≤ φ := Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ pv by omega))
  have hpφ : (pv : ℝ) = (n : ℝ)^φ := (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  have hφb : φ ≤ b+1/10^14 := (Real.logb_le_iff_le_rpow hn1R hp0).mpr hpb
  -- geometry
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set W := l2Win x hp with hWdef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hM4' : sv*pv ≤ 4^M := hMc ▸ Nat.le_pow_clog (by norm_num) _
  have hspR : (n : ℝ)^(b+φ) ≤ (4 : ℝ)^M := by
    have h1 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
    push_cast at h1
    calc (n : ℝ)^(b+φ) = (n : ℝ)^b*(n : ℝ)^φ := Real.rpow_add hn0 _ _
      _ ≤ (sv : ℝ)*pv := by rw [← hpφ]; gcongr
      _ ≤ _ := h1
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpn : pv ≤ n := by
      have h1 : (pv : ℝ) ≤ n := hpb.trans (by
        calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = n := Real.rpow_one _)
      exact_mod_cast h1
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(sv*pv) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hMM₀ : M₀ ≤ M := by
    have h1 : (4 : ℝ)^M₀ ≤ (4 : ℝ)^M := by
      have h2 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
      push_cast at h2
      have h3 : (sv : ℝ) ≤ (sv : ℝ)*pv := le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ pv by omega))
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp h1
  have hkceil := outer_le M
  have hkc : k = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := rfl
  have hkle : k ≤ 10*M+1 := by omega
  have hk : (9107/1000 : ℝ)*M ≤ k := by
    have h1 : (10107/1000 : ℝ)*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := Nat.le_ceil _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
      have : (M : ℝ) ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by linarith
      exact_mod_cast this
    rw [hkc, Nat.cast_sub h2]
    linarith
  -- the band fit `width ≤ n·side`
  have hfit : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) ≤ n*oracleUnitSide pv := by
    have hA1 : (1 : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    have hUp : (pv : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent := by
      rw [← Real.rpow_add hn0]; simpa [add_comm] using hpb
    have hRes : (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^savedFullFoldBandRate ≤
        (n : ℝ)^(1/10^12 : ℝ) := by
      have hbase : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ) := by
        have : (1 : ℝ) ≤ 2*(4 : ℝ)^1000 :=
          one_le_two.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
        exact one_le_mul_of_one_le_of_one_le this hA1
      have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
      calc _ ≤ (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hT
        _ = (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = ((2 : ℝ)*4^1000)^12*((n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by rw [mul_pow]
        _ = ((2 : ℝ)*4^1000)^12*(n : ℝ)^(12/10^14 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ)^(1/10^14 : ℝ)) 12, ← Real.rpow_mul hn0.le]; norm_num
        _ ≤ (n : ℝ)^(88/10^14 : ℝ)*(n : ℝ)^(12/10^14 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    exact selectorPhysicalBands_witnessFit_rounded (index := 0) hp (by omega) hn1 hs
      fullFoldWitnessBlockExponent _ hb0.le le_rfl hA1 hUp hRes _
  -- names of the count
  obtain ⟨good, hgood⟩ : ∃ v : ℕ, v = (selectorPhysicalGoodCatalog M k).card := ⟨_, rfl⟩
  obtain ⟨side, hside⟩ : ∃ v : ℕ, v = oracleUnitSide pv := ⟨_, rfl⟩
  obtain ⟨bands, hbands⟩ : ∃ v : ℕ, v = n*side/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1 := ⟨_, rfl⟩
  obtain ⟨slabs, hslabs⟩ : ∃ v : ℕ, v = (n+sv-1)/sv := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ v : ℕ, v = plan.shiftsL.length*plan.shiftsR.length := ⟨_, rfl⟩
  obtain ⟨cut, hcut⟩ : ∃ v : ℕ, v = selectorLowFullFoldCutoff M := ⟨_, rfl⟩
  obtain ⟨chan, hchan⟩ : ∃ v : ℕ, v = lowChannelCount M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v : ℕ, v = 4^(2*k)/2^W := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v : ℝ, v = ∑ a ∈ Finset.range cut,
      ((2*M).choose a : ℝ)*(binaryBallVolume W ((M-a)/2*W/k) : ℝ)^(11/10 : ℝ) := ⟨_, rfl⟩
  have hform : l2wStartupCount x hp plan (11/10) = (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*((4*k : ℕ) : ℝ)*
      (sh : ℝ)*(cut : ℝ)*((((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S)) := by
    simp only [l2wStartupCount, runs, hbands, hgood, hslabs, hsh, hcut, hD, hS, hside, hMdef, hkdef,
      hWdef, hndef, hsdef, hpdef]
    ring
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hwidth : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) = good*4^k := by
    rw [hgood]; rfl
  have hsq := (oracleUnitSide_bounds hp).2.2.2
  rw [← hside] at hsq hfit
  have hX : bands*good*4^k ≤ 2*(n*side) := by
    have h1 : n*side/(good*4^k)*(good*4^k) ≤ n*side := Nat.div_mul_le_self _ _
    rw [hwidth] at hfit
    have e : bands*good*4^k = n*side/(good*4^k)*(good*4^k)+good*4^k := by
      rw [hbands, hwidth]; ring
    omega
  have e16 : (16 : ℝ)^k = ((4 : ℝ)^k)^2 := by rw [← pow_mul, pow_mul']; norm_num
  have hX2 : (((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k ≤ 16*((n : ℝ)^2*pv) := by
    have h1 : ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k ≤ 2*((n : ℝ)*side) := by exact_mod_cast hX
    have h2 : ((side*side : ℕ) : ℝ) ≤ 4*(pv : ℝ) := by exact_mod_cast hsq.le
    push_cast at h2
    have h0 : (0 : ℝ) ≤ ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    rw [e16]
    calc (((bands*good : ℕ) : ℝ))^2*((4 : ℝ)^k)^2 = (((bands*good : ℕ) : ℝ)*(4 : ℝ)^k)^2 := by ring
      _ ≤ (2*((n : ℝ)*side))^2 := pow_le_pow_left₀ h0 h1 2
      _ = 4*(n : ℝ)^2*((side : ℝ)*side) := by ring
      _ ≤ 4*(n : ℝ)^2*(4*pv) := by gcongr
      _ = _ := by ring
  -- yates
  have hWc : W = (36*M+24)/25 := rfl
  have hW4 : W ≤ 4*k := by
    have : 9*M ≤ k := by
      have h : ((9*M : ℕ) : ℝ) ≤ k := by push_cast; linarith only [hk, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      exact_mod_cast h
    omega
  have hDle : (D : ℝ)+1 ≤ 2*(16 : ℝ)^k/2^W := by
    have h1 : (D : ℝ) ≤ ((4^(2*k) : ℕ) : ℝ)/((2^W : ℕ) : ℝ) := by rw [hD]; exact Nat.cast_div_le
    have h2 : (2 : ℝ)^W ≤ (16 : ℝ)^k := by
      calc (2 : ℝ)^W ≤ (2 : ℝ)^(4*k) := pow_le_pow_right₀ (by norm_num) hW4
        _ = (16 : ℝ)^k := by rw [pow_mul]; norm_num
    have h3 : (1 : ℝ) ≤ (16 : ℝ)^k/2^W := (one_le_div (by positivity)).mpr h2
    push_cast at h1
    rw [show (4 : ℝ)^(2*k) = 16^k by rw [pow_mul]; norm_num] at h1
    rw [mul_div_assoc]
    linarith
  have hsq2 : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hchanR : (chan : ℝ) ≤ cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M) := by
    have h := lowChannelCount_le M
    have e : ((2 : ℝ)^(2*M))^ψ = ((4 : ℝ)^M)^(ψ-1/2)*2^M := by
      rw [show (2 : ℝ)^(2*M) = 4^M by rw [pow_mul]; norm_num, ← hsq2,
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [e] at h; rw [hchan, hcut]; exact h
  have hSb : S ≤ (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W := by
    have h := hY M hMM₀
    have h' : S*2^M ≤ cut*((chan : ℝ)*2^W) := by rw [hS, hchan, hcut]; exact h
    have h2 : S*2^M ≤ ((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)*2^M := by
      calc S*2^M ≤ cut*((chan : ℝ)*2^W) := h'
        _ ≤ cut*((cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M))*2^W) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hyates : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤ 32*((n : ℝ)^2*pv)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
    calc (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
          (((bands*good : ℕ) : ℝ))^2*((2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)) := by gcongr
      _ = 2*((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
          have h2W : (2 : ℝ)^W ≠ 0 := by positivity
          have e : (2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W) =
              2*(16 : ℝ)^k*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
            rw [div_mul_eq_mul_div, div_eq_iff h2W]; ring
          rw [e]; ring
      _ ≤ 2*(16*((n : ℝ)^2*pv))*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by gcongr
      _ = _ := by ring
  -- polylog factors
  have hcutL : cut ≤ L := by rw [hcut]; have := selectorLowFullFoldCutoff_le M; omega
  have hshL : sh ≤ pairC*L^2 := by
    have h : sh ≤ pairC*(ℓ+1)^2 := hsh ▸ hG.2.2.1
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hrunsL : 2*(M+k)+1 ≤ 27*L := by omega
  have hk2L : 2*k+1 ≤ 27*L := by omega
  have hkL : k ≤ 10*L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLr1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hrunsR : ((2*(M+k)+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hrunsL
  have hk2R : ((2*k+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hk2L
  have hkR : (k : ℝ) ≤ 10*(L : ℝ) := by exact_mod_cast hkL
  have hcutR : (cut : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcutL
  have hshR : (sh : ℝ) ≤ (pairC : ℝ)*(L : ℝ)^2 := by exact_mod_cast hshL
  have h4kR : ((4*k : ℕ) : ℝ) ≤ 40*(L : ℝ) := by push_cast; linarith
  have hP : l2wStartupCount x hp plan (11/10) ≤
      34560*((pairC : ℝ)+1)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2)) := by
    clear_value n sv M k W ℓ L ψ b
    rw [hform]
    have hyL : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
        32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := hyates.trans (by gcongr)
    calc _ ≤ (slabs : ℝ)*(27*(L : ℝ))*(40*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*(L : ℝ)*
          (32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2))) := by gcongr
      _ = 34560*(pairC : ℝ)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2)) := by ring
      _ ≤ _ := by gcongr; linarith
  -- the powers of `n`
  have hslabs : (slabs : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
    have h1 : (slabs : ℝ) ≤ ((n+sv-1 : ℕ) : ℝ)/(sv : ℝ) := hslabs ▸ Nat.cast_div_le
    have h2 : ((n+sv-1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
      have : n+sv-1 ≤ 2*n := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) < (n : ℝ)^b := by positivity
    calc (slabs : ℝ) ≤ 2*(n : ℝ)/(sv : ℝ) := h1.trans (by gcongr)
      _ ≤ 2*(n : ℝ)/(n : ℝ)^b := by gcongr
      _ = 2*(n : ℝ)^(1-b) := by rw [Real.rpow_sub hn0, Real.rpow_one]; ring
  have hLn : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hbφ : 0 < (n : ℝ)^(b+φ) := by positivity
  have hG2n : ((4 : ℝ)^M)^(ψ-1/2) ≤ (n : ℝ)^((b+φ)*(ψ-1/2)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by linarith)
  have hsplit : ∀ e : ℝ, ((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*(n : ℝ)^e =
      2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+e) := by
    intro e
    rw [← Real.rpow_natCast ((n : ℝ)^ε₁) 8, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 2]
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
    push_cast
    rw [mul_comm ε₁ 8]
    ring
  set R := savedHighSparsePerTrialReadExponent φ+h2EnvSlack with hR
  have hInc := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ0
    le_rfl (by norm_num)
  simp only [savedHighSparseIncidenceExponent] at hInc
  have hψu : ψ ≤ 40305471/10^8 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    exact h.le
  have hgap : (29/10^10 : ℝ) ≤ (b+φ)*(savedHighSparseReadBudget-ψ) := by
    have hr := l2w_reads_lower
    have h1 : (67/10^9 : ℝ) ≤ savedHighSparseReadBudget-ψ := by linarith
    have h2 : (4460277595135337/10^17 : ℝ) ≤ b+φ := by
      simp only [b]; unfold fullFoldWitnessBlockExponent; linarith
    calc (29/10^10 : ℝ) ≤ (4460277595135337/10^17)*(67/10^9) := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by linarith)
  have hsl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
  have hE2 : 8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11) ≤ R := by
    have e1 : 8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11) = 3-b+(b+φ)*savedHighSparseReadBudget-
        (b+φ)*(savedHighSparseReadBudget-ψ)+(φ-b)/2+(8*ε₁+3/10^11) := by ring
    rw [e1, hR]
    simp only [ε₁] at hφb ⊢
    simp only [b] at hInc hgap hφb ⊢
    unfold fullFoldWitnessBlockExponent at hInc hgap hφb ⊢
    linarith
  have hFn : F ≤ (c : ℝ)*(L : ℝ)*(n : ℝ)^(3/10^11 : ℝ) := hF
  have hReal : F*l2wStartupCount x hp plan (11/10) ≤ K*(n : ℝ)^R := by
    clear_value n sv M k W ℓ L ψ b
    have hnR' : ∀ e, e ≤ R → (n : ℝ)^e ≤ (n : ℝ)^R := fun e he =>
      Real.rpow_le_rpow_of_exponent_le hnR he
    have hst0 : 0 ≤ l2wStartupCount x hp plan (11/10) := by rw [hform]; positivity
    calc F*l2wStartupCount x hp plan (11/10) ≤ ((c : ℝ)*(L : ℝ)*(n : ℝ)^(3/10^11 : ℝ))*
          (34560*((pairC : ℝ)+1)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2))) :=
          mul_le_mul hFn hP hst0 (by positivity)
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*((L : ℝ)^8*(slabs : ℝ)*((n : ℝ)^2*pv)*
          (((4 : ℝ)^M)^(ψ-1/2)*(n : ℝ)^(3/10^11 : ℝ))) := by ring
      _ ≤ (c : ℝ)*34560*((pairC : ℝ)+1)*((A*(n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          ((n : ℝ)^((b+φ)*(ψ-1/2))*(n : ℝ)^(3/10^11 : ℝ))) := by
          rw [← hpφ]; gcongr
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*(ψ-1/2)+3/10^11)) := by rw [Real.rpow_add hn0]; ring
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11))) := by
          rw [hsplit]
      _ ≤ (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^R) := by
          gcongr
      _ ≤ K*(n : ℝ)^R := by
          simp only [K]
          have : (0 : ℝ) ≤ (c : ℝ)*((pairC : ℝ)+1)*A^8*(n : ℝ)^R := by positivity
          linarith only [mul_le_mul_of_nonneg_right (show (34560 : ℝ) ≤ 10^5 by norm_num) this]
  have hph : h2Phase (foldedScratchOracleTask.pars x) = φ := rfl
  have hEnv : (n : ℝ)^R ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hph]
    have : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    change (n : ℝ)^R ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+(n : ℝ)^R
    linarith
  have h0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by positivity
  have h1 := hReal.trans (mul_le_mul_of_nonneg_left hEnv hK)
  have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  have h4 : (0 : ℝ) ≤ (⌈K⌉₊ : ℝ) := Nat.cast_nonneg _
  linarith only [h1, h3, h4]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (3/3): `l2w_fuelSumFits`

Per group `g` (depth `d`, `ι = a.inner^d ≤ a.inner·I`, `ρ = a.rows^d = ι^{11/10}`,
`κ = a.cols^d`, `ρκ = ι^{121/10}`) every job costs `coef(d)·ρκ·ι^ε`. Charging as in the grid
bound: `ρκ ≤ ab+[b<κ]κa+[a<ρ]ρb+[both]ρκ`, so with wide groups (`κ ≤ C`)
`Σ_{j∈g} ρκ ≤ 2·E_g+2·ρ·C_g` and

  `Σ fuel ≤ Γ·(2·entries+2·a.inner²·Σ_g C_g·I_g^{11/10})`,
  `Γ = coef(1)·(W+2)·(a.inner·2^W)^ε ≤ c·L·n^{3·10⁻¹¹}`.

The entries line fits by `l2wc_entries_gen`, the inventory (`l2w_inventory` at `e = 11/10`) by
`l2wc_startup_regular`. Off the regular set: at most `entries` jobs, each
`≤ coef(1)·(W+2)·a.inner^{13(W+1)}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-- The fuel coefficient is affine in the depth. -/
theorem l2wc_coef_le (d : ℕ) : l2wFuelCoef d ≤ l2wFuelCoef 1*(d+1) := by
  have key : ∀ b : ℕ, SelectorGeneratorConfig.machineCoefficient b d ≤ SelectorGeneratorConfig.machineCoefficient b 1*(d+1) := by
    intro b
    unfold SelectorGeneratorConfig.machineCoefficient
    have h0 := Nat.zero_le (b*d)
    ring_nf
    linarith
  have k1 := key (l2wAction.rows*l2wAction.inner)
  have k2 := key (l2wAction.inner*l2wAction.cols)
  have k3 := key l2wAction.rank
  unfold l2wFuelCoef selectorBilinearMachineCoefficient
  linarith

theorem l2wc_two_rpow (m : ℕ) (r : ℝ) : ((2 : ℝ)^m)^r = (2 : ℝ)^((m : ℝ)*r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- `ι^{121/10+ε} = ρκ·ι^ε`. -/
theorem l2wc_rpow_eq (d : ℕ) :
    (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) =
      ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*(((l2wAction.inner : ℕ) : ℝ)^d)^l2wEps := by
  obtain ⟨t,-,hr,hi,hc⟩ := l2wp_shape
  rw [Real.rpow_add (by rw [hi]; positivity)]
  congr 1
  rw [hr,hi,hc]
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, l2wc_two_rpow, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- `ρ = ι^{11/10}`. -/
theorem l2wc_rows_eq (d : ℕ) :
    ((l2wAction.rows^d : ℕ) : ℝ) = (((l2wAction.inner : ℕ) : ℝ)^d)^(11/10 : ℝ) := by
  obtain ⟨t,-,hr,hi,-⟩ := l2wp_shape
  rw [hr,hi]
  push_cast
  rw [← pow_mul, ← pow_mul, l2wc_two_rpow, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- Per-job arithmetic of the fuel charge. -/
theorem l2wc_job_arith {ρ κ a b : ℕ} (ha : a ≤ ρ) (hb : b ≤ κ) :
    ρ*κ ≤ a*b+(if b < κ then κ*a else 0)+(if a < ρ then ρ*b else 0)+
      (if a < ρ ∧ b < κ then ρ*κ else 0) := by
  by_cases ca : a < ρ <;> by_cases cb : b < κ <;> simp only [ca,cb,and_self,and_true,and_false,
    ite_true,ite_false]
  · omega
  · obtain rfl : b = κ := by omega
    omega
  · obtain rfl : a = ρ := by omega
    rw [mul_comm κ a]; omega
  · obtain rfl : a = ρ := by omega
    obtain rfl : b = κ := by omega
    omega

section Fuel

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- The fuel charge of one group: `Σ_{j∈g} ρκ ≤ 2·E_g+2·ρ·C_g`. -/
theorem l2wc_group_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (hWide : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        l2wAction.rows^(l2wDepth x hp hW g)*l2wAction.cols^(l2wDepth x hp hW g) ≤
      2*(∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        D[j].rows.length*D[j].cols.length)+
        2*(l2wAction.rows^(l2wDepth x hp hW g)*(l2wGroupCols D g).card) := by
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g) with hJ
  set d := l2wDepth x hp hW g
  set ρ := l2wAction.rows^d
  set κ := l2wAction.cols^d
  set R := (l2wGroupRows D g).card
  set C := (l2wGroupCols D g).card
  set E := ∑ j ∈ J, D[j].rows.length*D[j].cols.length
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  have hjob : ∀ j ∈ J, ρ*κ ≤ D[j].rows.length*D[j].cols.length+
      (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
      (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
      (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) := by
    intro j hj
    obtain ⟨-,-,ha,-,hb⟩ := h.2.2.1 j
    rw [hdep j hj] at ha hb
    exact l2wc_job_arith ha hb
  have hpart : ∀ i ∈ J, ∀ j ∈ J,
      (D[i].cols.length < κ → D[j].cols.length < κ → D[i].cols = D[j].cols) ∧
      (D[i].rows.length < ρ → D[j].rows.length < ρ → D[i].rows = D[j].rows) := by
    intro i hi j hj
    obtain ⟨-,-,hr,hc⟩ := h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)
    rw [hdep i hi,hdep j hj] at hr hc
    exact ⟨hc,hr⟩
  have hS1 : ∑ j ∈ J, (if D[j].cols.length < κ then κ*D[j].rows.length else 0) ≤ κ*R := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_rows_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hc := (hpart i hi j hj).1 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).1 with hr|hr
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hr
  have hS2 : ∑ j ∈ J, (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0) ≤ ρ*C := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_cols_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hr := (hpart i hi j hj).2 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).2.1 with hc|hc
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hc
  have hS3 : ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) ≤
      ρ*κ := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have : (J.filter fun j => D[j].rows.length < ρ ∧ D[j].cols.length < κ).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,hi1,hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj1,hj2⟩ := Finset.mem_filter.mp hj
      exact l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) ((hpart i hi j hj).2 hi1 hj1)
        ((hpart i hi j hj).1 hi2 hj2)
    calc _ ≤ 1*(ρ*κ) := Nat.mul_le_mul_right _ this
      _ = _ := one_mul _
  have hRC : R*C ≤ E := by
    have hE : E = (J.sigma fun j => (Finset.univ :
        Finset (Fin D[j].rows.length × Fin D[j].cols.length))).card := by
      rw [Finset.card_sigma]
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,E]
    rw [hE,← Finset.card_product]
    apply Finset.card_le_card_of_surjOn
      (fun e : L2WSlot x hp D => (D[e.1].rows[e.2.1],D[e.1].cols[e.2.2]))
    rintro ⟨r,c⟩ hrc
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hrc
    obtain ⟨e,hg,he1,he2⟩ := l2wp_product h hr hc
    refine ⟨e,?_,?_⟩
    · simp only [Finset.coe_sigma,Set.mem_sigma_iff,Finset.mem_coe,Finset.mem_univ,and_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    · simp only [he1,he2]
  have hκC : κ ≤ C := hWide
  have hsum : ∑ j ∈ J, ρ*κ ≤ E+κ*R+ρ*C+ρ*κ := by
    calc ∑ j ∈ J, ρ*κ ≤ ∑ j ∈ J, (D[j].rows.length*D[j].cols.length+
          (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
          (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
          (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0)) :=
          Finset.sum_le_sum hjob
      _ = E+∑ j ∈ J, (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hS1,hS2,hS3]
  have h1 : κ*R ≤ R*C := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hκC
  have h3 : ρ*κ ≤ ρ*C := Nat.mul_le_mul_left _ hκC
  omega

/-- The fuel bound of a good plan with wide groups. -/
theorem l2wc_fuel_le (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    (D.map l2wFuelTerm).sum ≤ ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*
      (((l2wAction.inner : ℕ) : ℝ)*2^(l2Win x hp))^l2wEps*
      (2*(l2wEntries D : ℝ)+2*((l2wAction.inner : ℕ) : ℝ)^2*
        ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^(11/10 : ℝ)) := by
  set Γ := ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(((l2wAction.inner : ℕ) : ℝ)*2^(l2Win x hp))^l2wEps
    with hΓ
  set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
  have hA1 : (1 : ℝ) ≤ A := by
    have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
  have hε : (0 : ℝ) ≤ l2wEps := by unfold l2wEps; positivity
  have hΓ0 : 0 ≤ Γ := by positivity
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin D.length)), D[j].grp ∈ l2wGroupsOf D :=
    fun j _ => l2wp_mem_groups.mpr ⟨j,rfl⟩
  have hE : (l2wEntries D : ℝ) = ∑ g ∈ l2wGroupsOf D, ((∑ j ∈ Finset.univ.filter
      (fun j : Fin D.length => D[j].grp = g), D[j].rows.length*D[j].cols.length : ℕ) : ℝ) := by
    unfold l2wEntries
    rw [l2wp_sum_map,← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Nat.cast_sum _ _
  rw [← Fin.sum_univ_fun_getElem D l2wFuelTerm,← Finset.sum_fiberwise_of_maps_to hmaps,hE,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g)
  set d := l2wDepth x hp hW g
  set I := l2wInner x hp hW g
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  -- per job
  have hι : ((l2wAction.inner^d : ℕ) : ℝ) ≤ A*(I : ℝ) := by
    have := l2wp_innerPow_le (hW := hW) g
    rw [hAdef]; exact_mod_cast this
  have hιW : A^d ≤ A*2^(l2Win x hp) := by
    have h1 : (I : ℝ) ≤ 2^(l2Win x hp) := by exact_mod_cast l2wp_inner_le (hW := hW) g
    have : A^d ≤ A*(I : ℝ) := by rw [hAdef]; push_cast at hι ⊢; exact hι
    exact this.trans (by gcongr)
  have hcoef : (l2wFuelCoef d : ℝ) ≤ ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ) := by
    have h1 := l2wc_coef_le d
    have h2 := l2wp_depth_le (hW := hW) g
    have : l2wFuelCoef d ≤ l2wFuelCoef 1*(l2Win x hp+2) :=
      h1.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hjob : ∀ j ∈ J, l2wFuelTerm D[j] ≤ Γ*((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) := by
    intro j hj
    unfold l2wFuelTerm
    rw [hdep j hj, l2wc_rpow_eq]
    have hp0 : (0 : ℝ) ≤ A^d := by positivity
    have h2 : (A^d)^l2wEps ≤ (A*2^(l2Win x hp))^l2wEps := Real.rpow_le_rpow hp0 hιW hε
    rw [hΓ]
    calc (l2wFuelCoef d : ℝ)*(((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*(A^d)^l2wEps) ≤
        ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*
          (A*2^(l2Win x hp))^l2wEps) := by gcongr
      _ = _ := by ring
  have hgrp := l2wc_group_le h g (hWide g hg)
  have hgrpR : (∑ j ∈ J, ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)) ≤
      2*((∑ j ∈ J, D[j].rows.length*D[j].cols.length : ℕ) : ℝ)+
        2*(((l2wAction.rows^d : ℕ) : ℝ)*((l2wGroupCols D g).card : ℝ)) := by
    have : ((∑ j ∈ J, l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) ≤
        ((2*(∑ j ∈ J, D[j].rows.length*D[j].cols.length)+
          2*(l2wAction.rows^d*(l2wGroupCols D g).card) : ℕ) : ℝ) := by exact_mod_cast hgrp
    push_cast at this ⊢
    exact this
  have hρ : ((l2wAction.rows^d : ℕ) : ℝ) ≤ A^2*(I : ℝ)^(11/10 : ℝ) := by
    rw [l2wc_rows_eq]
    have h0 : (0 : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ)^d := by positivity
    have hι' : ((l2wAction.inner : ℕ) : ℝ)^d ≤ A*(I : ℝ) := by push_cast at hι; exact hι
    calc (((l2wAction.inner : ℕ) : ℝ)^d)^(11/10 : ℝ) ≤ (A*(I : ℝ))^(11/10 : ℝ) :=
          Real.rpow_le_rpow h0 hι' (by norm_num)
      _ = A^(11/10 : ℝ)*(I : ℝ)^(11/10 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ A^2*(I : ℝ)^(11/10 : ℝ) := by
          gcongr
          calc A^(11/10 : ℝ) ≤ A^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
            _ = A^2 := by norm_num
  calc ∑ j ∈ J, l2wFuelTerm D[j] ≤ ∑ j ∈ J, Γ*((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) :=
        Finset.sum_le_sum hjob
    _ = Γ*∑ j ∈ J, ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Γ*(2*((∑ j ∈ J, D[j].rows.length*D[j].cols.length : ℕ) : ℝ)+
        2*(A^2*(I : ℝ)^(11/10 : ℝ)*((l2wGroupCols D g).card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hΓ0
        refine hgrpR.trans ?_
        gcongr
    _ = _ := by ring

/-- The crude bound: every job is at most `coef(1)·(W+2)·a.inner^{13(W+1)}`. -/
theorem l2wc_fuel_crude (h : L2WPlanGood x hp hn source plan hW D) :
    (D.map l2wFuelTerm).sum ≤ ((l2wEntries D*(l2wFuelCoef 1*(l2Win x hp+2))*
      l2wAction.inner^(13*(l2Win x hp+1)) : ℕ) : ℝ) := by
  set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
  have hA1 : (1 : ℝ) ≤ A := by
    have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
  rw [← Fin.sum_univ_fun_getElem D l2wFuelTerm,l2wEntries,l2wp_sum_map,Finset.sum_mul,
    Finset.sum_mul]
  push_cast
  apply Finset.sum_le_sum
  intro j _
  have hd := l2wp_depth_le (hW := hW) D[j].grp
  rw [← (h.2.2.1 j).1] at hd
  have hcoef : (l2wFuelCoef D[j].depth : ℝ) ≤ (l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2) := by
    have : l2wFuelCoef D[j].depth ≤ l2wFuelCoef 1*(l2Win x hp+2) :=
      (l2wc_coef_le _).trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hpow : (A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤ A^(13*(l2Win x hp+1)) := by
    have h1 : (1 : ℝ) ≤ A^D[j].depth := one_le_pow₀ hA1
    calc (A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤ (A^D[j].depth)^(13 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by unfold l2wEps; norm_num)
      _ = A^(13*D[j].depth) := by
          rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm]
      _ ≤ A^(13*(l2Win x hp+1)) := pow_le_pow_right₀ hA1 (by omega)
  have hE1 : (1 : ℝ) ≤ ((D[j].rows.length*D[j].cols.length : ℕ) : ℝ) := by
    exact_mod_cast l2wp_job_entries h j
  unfold l2wFuelTerm
  calc (l2wFuelCoef D[j].depth : ℝ)*(A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤
      ((l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2))*A^(13*(l2Win x hp+1)) := by gcongr
    _ ≤ ((D[j].rows.length*D[j].cols.length : ℕ) : ℝ)*
        (((l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2))*A^(13*(l2Win x hp+1))) :=
        le_mul_of_one_le_left (by positivity) hE1
    _ = _ := by push_cast; ring

end Fuel

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (3/3 b): `l2w_fuelSumFits`

On the regular set (`n ≥ N`): `W ≤ 2M`, `2^W ≤ 4^M ≤ 4sp ≤ 4n²`, so
`Γ = coef(1)·(W+2)·(a.inner·2^W)^ε ≤ 8·coef(1)·a.inner·L·n^{2ε}`, and the two lines of
`l2wc_fuel_le` fit by `l2wc_entries_gen` and `l2wc_startup_regular`. Off the regular set the
clock is the crude bound `l2wc_fuel_crude`, a function of `pars`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The off-regular clock of the fuel sum. -/
def l2wcFuelClock (pairC : ℕ) (pars : List ℕ) : ℕ :=
  l2wpEntriesClock pairC pars*(l2wFuelCoef 1*((36*h2Mid pars+24)/25+2))*
    l2wAction.inner^(13*((36*h2Mid pars+24)/25+1))

set_option maxHeartbeats 1000000 in
theorem l2w_fuelSumFits_done : stub_pi% @l2w_fuelSumFits.stmt := by
  intro pairC
  obtain ⟨Nw,hWide⟩ := l2w_cols_wide_done
  obtain ⟨CB,NB,hB⟩ := l2wc_entries_gen pairC (2*(8*l2wFuelCoef 1*l2wAction.inner)) (3/10^11)
    (by norm_num) (by norm_num)
    (fun pars => ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
      ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ))
    (fun pars _ => ⟨by positivity, le_rfl⟩)
  obtain ⟨KC,NC,hC⟩ := l2wc_startup_regular pairC
    (2*l2wAction.inner^2*(8*l2wFuelCoef 1*l2wAction.inner))
  refine ⟨CB+KC,max Nw (max NB NC),l2wcFuelClock pairC,?_⟩
  intro x _ hp hn source plan _ hW D hG h
  set pars := foldedScratchOracleTask.pars x with hpars
  have hPk : outer x hp*l2Packed x hp plan ≤ l2wpEntriesClock pairC pars :=
    Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG)
  have hEnt : l2wEntries D ≤ outer x hp*l2Packed x hp plan := l2wp_entries_le h
  unfold h2Clock
  split_ifs with hR
  · obtain ⟨hN,hs,hp2,hpb⟩ := id hR
    have hRw : h2Regular Nw pars := by
      unfold h2Regular; exact ⟨le_trans (le_max_left _ _) hN,hs,hp2,hpb⟩
    have hRB : h2Regular NB pars := by
      unfold h2Regular; exact ⟨le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN,hs,hp2,hpb⟩
    have hRC : h2Regular NC pars := by
      unfold h2Regular; exact ⟨le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN,hs,hp2,hpb⟩
    have hFuel := l2wc_fuel_le h (hWide x hp hn source plan hW D hRw h)
    have hInv := l2wp_inventory h (11/10 : ℝ) (by norm_num)
    have hBx := hB pars hRB
    beta_reduce at hBx
    have hCx := hC x hp plan hG hRC
    -- the regular geometry
    change x.s = fullFoldWitnessBlock x.n at hs
    change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
    change 2 ≤ x.p at hp2
    have hN2 : 2 ≤ x.n := by
      have : max Nw (max NB NC) ≤ x.n := hN
      by_contra hc
      -- regular forces `p ≤ n^{b+ε}` with `p ≥ 2`
      have hn1 : x.n ≤ 1 := by omega
      have h1 : (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ 1 := by
        rcases Nat.eq_zero_or_pos x.n with h0|h0
        · rw [h0]; push_cast
          rw [Real.zero_rpow (by unfold fullFoldWitnessBlockExponent; norm_num)]; norm_num
        · have : x.n = 1 := by omega
          rw [this]; simp
      have : (2 : ℝ) ≤ x.p := by exact_mod_cast hp2
      linarith
    have hn1 : 1 ≤ x.n := by omega
    have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < x.n := by linarith
    obtain ⟨-,-,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
    rw [← hs] at hs1 hsn
    have hpn : x.p ≤ x.n := by
      have h1 : (x.p : ℝ) ≤ x.n := hpb.trans (by
        calc (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (x.n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = x.n := Real.rpow_one _)
      exact_mod_cast h1
    have hMc : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
    have hsp : 1 ≤ x.s*x.p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 : 4^(mid x hp) ≤ 4*(x.s*x.p) := hMc ▸ four_pow_clog_le _ hsp
    have hWM : l2Win x hp ≤ 2*mid x hp := by unfold l2Win; omega
    have h2W : (2 : ℝ)^(l2Win x hp) ≤ 4*(x.n : ℝ)^2 := by
      have h1 : 2^(l2Win x hp) ≤ 4*(x.n*x.n) := by
        calc 2^(l2Win x hp) ≤ 2^(2*mid x hp) := Nat.pow_le_pow_right (by norm_num) hWM
          _ = 4^(mid x hp) := by rw [pow_mul]; norm_num
          _ ≤ 4*(x.s*x.p) := hM4
          _ ≤ 4*(x.n*x.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
      have : ((2^(l2Win x hp) : ℕ) : ℝ) ≤ ((4*(x.n*x.n) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; nlinarith
    set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
    have hA1 : (1 : ℝ) ≤ A := by
      have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
    set L : ℕ := Nat.log 2 x.n+mid x hp+1 with hL
    have hε : (0 : ℝ) ≤ l2wEps := by unfold l2wEps; positivity
    have hGpow : (A*2^(l2Win x hp))^l2wEps ≤ 4*A*(x.n : ℝ)^(3/10^11 : ℝ) := by
      have h1 : (A*2^(l2Win x hp))^l2wEps ≤ ((4*A)*(x.n : ℝ)^2)^l2wEps :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) hε
      have h1' : ((4*A)*(x.n : ℝ)^2)^l2wEps = (4*A)^l2wEps*((x.n : ℝ)^2)^l2wEps :=
        Real.mul_rpow (by positivity) (by positivity)
      have h2 : (4*A)^l2wEps ≤ 4*A := by
        calc (4*A)^l2wEps ≤ (4*A)^(1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold l2wEps; norm_num)
          _ = 4*A := Real.rpow_one _
      have h3 : ((x.n : ℝ)^2)^l2wEps ≤ (x.n : ℝ)^(3/10^11 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by unfold l2wEps; norm_num)
      calc _ ≤ _ := h1
        _ = _ := h1'
        _ ≤ (4*A)*(x.n : ℝ)^(3/10^11 : ℝ) := mul_le_mul h2 h3 (by positivity) (by positivity)
    have hcoefL : ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ) ≤ (l2wFuelCoef 1 : ℝ)*(2*(L : ℝ)) := by
      have : l2wFuelCoef 1*(l2Win x hp+2) ≤ l2wFuelCoef 1*(2*L) :=
        Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast this
    set Γ := ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(A*2^(l2Win x hp))^l2wEps with hΓ
    have hA0 : (0 : ℝ) ≤ A := by linarith
    have hAW0 : (0 : ℝ) ≤ A*2^(l2Win x hp) := mul_nonneg hA0 (pow_nonneg (by norm_num) _)
    have hΓ0 : 0 ≤ Γ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hAW0 _)
    have hA2 : (0 : ℝ) ≤ 2*A^2 := mul_nonneg (by norm_num) (sq_nonneg A)
    have hΓ : Γ ≤ ((8*l2wFuelCoef 1*l2wAction.inner : ℕ) : ℝ)*(L : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ) := by
      calc Γ ≤ ((l2wFuelCoef 1 : ℝ)*(2*(L : ℝ)))*(4*A*(x.n : ℝ)^(3/10^11 : ℝ)) :=
            mul_le_mul hcoefL hGpow (Real.rpow_nonneg hAW0 _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        _ = _ := by rw [hAdef]; push_cast; ring
    -- the entries line
    have hE1 : 2*Γ*(l2wEntries D : ℝ) ≤ ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
        ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ)*
        (((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) := by
      have hW1 : (l2wEntries D : ℝ) ≤
          (((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) := by
        have : l2wEntries D ≤ (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*
            l2WidthMax pairC pars :=
          hEnt.trans (Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG))
        exact_mod_cast this
      have h2 : 2*Γ ≤ ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
          ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ) := by
        have e : ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ) = (L : ℝ) := rfl
        have e2 : (parN pars : ℝ) = (x.n : ℝ) := rfl
        rw [e,e2]; push_cast at hΓ ⊢; linarith
      exact mul_le_mul h2 hW1 (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    -- the startup line
    have hE2 := hCx (2*A^2*Γ) (mul_nonneg hA2 hΓ0) (by
      have : 2*A^2*Γ ≤ 2*A^2*(((8*l2wFuelCoef 1*l2wAction.inner : ℕ) : ℝ)*(L : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ)) :=
        mul_le_mul_of_nonneg_left hΓ hA2
      refine this.trans (le_of_eq ?_)
      rw [hAdef]; push_cast; ring)
    have hInvR : 2*A^2*Γ*∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*
        (l2wInner x hp hW g : ℝ)^(11/10 : ℝ) ≤ 2*A^2*Γ*l2wStartupCount x hp plan (11/10) :=
      mul_le_mul_of_nonneg_left hInv (mul_nonneg hA2 hΓ0)
    have hsum : (D.map l2wFuelTerm).sum ≤ ((CB : ℝ)+KC)*((h2Env pars : ℝ)+1) := by
      calc _ ≤ _ := hFuel
        _ = 2*Γ*(l2wEntries D : ℝ)+2*A^2*Γ*∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*
            (l2wInner x hp hW g : ℝ)^(11/10 : ℝ) := by ring
        _ ≤ _ := by linarith
    push_cast
    linarith
  · have h1 := l2wc_fuel_crude h
    have h2 : l2wEntries D*(l2wFuelCoef 1*(l2Win x hp+2))*l2wAction.inner^(13*(l2Win x hp+1)) ≤
        l2wcFuelClock pairC pars := by
      unfold l2wcFuelClock
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hEnt.trans hPk))
    have h3 : l2wcFuelClock pairC pars ≤ (CB+KC)*(h2Env pars+1)+l2wcFuelClock pairC pars :=
      Nat.le_add_left _ _
    have h4 := h2.trans h3
    refine h1.trans ?_
    exact_mod_cast h4

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the code (clone of the IPairs entry with a label pair body)

The library is `l2wipLib b ++ [l2wlEntry b, l2wlPairBody b]` (entry at `b+14`, pair at `b+15`).
The pair body is `l2wpPairBody` up to the signs; then, instead of the `4k` keys, it stores the two
label codes `l2wpKeyOf F S k 0 false 0` (side `false`, `true`) at `E+2q+side` (the dense table
`lt = c.E`). The emod scratch moves to `E+2n²`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The label code of the pair `(za, zb)` on side `sd` in the model. -/
def L2wpGeo.lab (G : L2wpGeo) (za zb : ℕ) (sd : Bool) : ℕ :=
  l2wpKeyOf (G.fst za zb sd) (G.snd za zb sd) G.k 0 false 0

/-- The emod scratch of the label pairs: above the label table. -/
def L2wpCfg.EL (c : L2wpCfg) : ℕ := c.E+2*(c.G.n*c.G.n)

/-- The pair body of the labels. -/
def l2wlPairBody (b : ℕ) : Stmt :=
  .set 24 (v 0 *' v 2 +' v 1) ;;
  .set 25 (M (v 3 +' v 24)) ;;
  .call (b+5) [v 25,v 4,v 23 +' k 2 *' (v 2 *' v 2)] 26 ;;
  .call (b+6) [v 26,v 5,v 13,v 12] 27 ;;
  .set 28 (v 26 -' v 5 *' v 27 +' v 5 *' v 1) ;;
  .set 29 (v 27 +' v 5 *' v 0) ;;
  .set 30 (v 21 +' v 24 *' v 22) ;;
  .call (b+12) [v 28,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16,v 16 +' k 2 *' v 9,
    v 18,v 19,v 20,v 30,v 30 +' k 2] 31 ;;
  .call (b+12) [v 29,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16 +' v 9,v 16 +' v 9,
    v 18 +' v 9,v 19 +' v 10,v 20 +' v 9,v 30 +' k 1,v 30 +' k 3] 31 ;;
  .call (b+9) [v 15,v 10,v 9,v 20,v 18 +' v 9,v 17,v 17 +' k 2 *' v 9] 31 ;;
  .call (b+9) [v 15,v 10,v 9,v 20 +' v 9,v 18,v 17 +' v 9,v 17 +' v 9] 31 ;;
  .ite (v 9 =' k 0)
    (.store (v 23 +' k 2 *' v 24) (k 0) ;; .store (v 23 +' k 2 *' v 24 +' k 1) (k 0))
    (.call (b+10) [v 16,v 17,v 9,k 0,k 0,k 0,k 0] 31 ;;
      .store (v 23 +' k 2 *' v 24) (v 31) ;;
      .call (b+10) [v 16,v 17,v 9,k 0,k 1,k 0,k 0] 31 ;;
      .store (v 23 +' k 2 *' v 24 +' k 1) (v 31)) ;;
  .set 0 (k 0)

/-- The record words `[R+6, pr, bt, lay, B, lt]` (register `38 = pr`, `39 = bt`). -/
def l2wlRecExprs : List Expr := [v 41 +' k 6,v 38,v 39,v 3,v 7,v 33]

/-- The entry (frame `[0, r, fr]`, `r` the record `[fr', srt, xi, lay, B, pr, bt]`). -/
def l2wlEntry (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 1 +' k 1)) ;;
  .set 6 (M (v 1 +' k 2)) ;;
  .set 7 (M (v 1 +' k 4)) ;;
  .set 8 (M (v 4)) ;;
  .set 9 (M (v 4 +' k 2)) ;;
  .set 10 (M (v 4 +' k 5)) ;;
  .set 11 (M (v 4 +' k 6)) ;;
  .call (b+1) [v 10,v 11] 12 ;;
  .call (b+2) [v 12] 13 ;;
  .set 14 (v 13 -' v 12) ;;
  .call (b+1) [k 1,v 11] 15 ;;
  .call (b+3) [v 15] 16 ;;
  .call (b+3) [v 14] 17 ;;
  .set 18 (v 17 *' v 17) ;;
  .set 19 (v 7 *' v 18) ;;
  .set 20 (k 0) ;;
  .while (k 25 *' v 20 +' k 25 <' k 36 *' v 12 +' k 25) (.set 20 (v 20 +' k 1)) ;;
  .call (b+4) [v 8] 21 ;;
  .set 22 (v 13 +' v 15 +' v 21) ;;
  .set 23 (v 2) ;;
  .set 24 (v 23 +' v 22) ;;
  .set 25 (v 24 +' k 3 *' v 14) ;;
  .set 26 (v 25 +' k 3 *' v 14) ;;
  .set 27 (v 26 +' k 2 *' v 14) ;;
  .set 28 (v 27 +' k 2 *' v 13) ;;
  .set 29 (v 28 +' v 14 +' v 13) ;;
  .set 30 (k 4 +' k 4 *' v 14) ;;
  .set 31 (v 8 *' v 8) ;;
  .set 32 (v 29 +' v 31 *' v 30) ;;
  .set 33 (v 32 +' k 6) ;;
  .set 34 (k 1) ;;
  .for 35 (v 22) (.store (v 23 +' v 35) (v 34) ;; .set 34 (v 34 +' v 34)) ;;
  .for 36 (v 8) (.for 37 (v 8) (.call (b+15) l2wpPairArgs 38)) ;;
  .set 38 (M (v 1 +' k 5)) ;;
  .set 39 (M (v 1 +' k 6)) ;;
  .set 41 (v 33 +' k 2 *' v 31) ;;
  selectorArenaEmit (v 41) 0 l2wlRecExprs ;;
  .set 0 (v 41)

/-- The library. -/
def l2wlLib (b : ℕ) : Program := l2wipLib b ++ [l2wlEntry b,l2wlPairBody b]

theorem l2wlLib_inst {P : Program} {b : ℕ} (h : Installed P b (l2wlLib b)) :
    Installed P b (l2wipLib b) := fun i hi => by
  rw [h i (by simp [l2wlLib]; omega)]
  simp only [l2wlLib]
  rw [List.getElem?_append_left hi]

theorem l2wlLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wlLib b)) :
    P[b+14]? = some (l2wlEntry b) ∧ P[b+15]? = some (l2wlPairBody b) := by
  refine ⟨?_,?_⟩ <;> (rw [h _ (by simp [l2wlLib,l2wipLib])]; simp [l2wlLib,l2wipLib])

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the model is the specification
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem l2wlm_lab (x : OracleInst) (hp : 0 < x.p)
    (lab : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool) (F S : ℕ → ℕ)
    (hF : ∀ t : Fin (outer x hp), F t.val = if (lab (.inl t)).1 then 1 else 0)
    (hF' : ∀ t : Fin (outer x hp), F (outer x hp+t.val) = if (lab (.inr t)).1 then 1 else 0)
    (hS : ∀ t : Fin (outer x hp), S t.val = if (lab (.inl t)).2 then 1 else 0)
    (hS' : ∀ t : Fin (outer x hp), S (outer x hp+t.val) = if (lab (.inr t)).2 then 1 else 0) :
    l2wKeyCode lab = l2wpKeyOf F S (outer x hp) 0 false 0 := by
  unfold l2wKeyCode l2wpKeyOf
  rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type,two_mul,Finset.sum_range_add]
  simp only [Equiv.symm_apply_apply]
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := t.isLt
    have e1 := hF t
    have e2 := hS t
    have hd : l2wpDig F S (outer x hp) 0 false 0 t.val = F t+2*S t := by
      simp only [l2wpDig,h,if_true,Nat.not_lt_zero,decide_false,Bool.and_false,Bool.false_eq_true,
        if_false]
    rw [hd,e1,e2]
    cases (lab (.inl t)).1 <;> cases (lab (.inl t)).2 <;> simp
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := t.isLt
    have e1 := hF' t
    have e2 := hS' t
    have hd : l2wpDig F S (outer x hp) 0 false 0 (outer x hp+t.val) =
        F (outer x hp+t.val)+2*S (outer x hp+t.val) := by
      simp only [l2wpDig,if_neg (show ¬ outer x hp+t.val < outer x hp by omega),
        Bool.false_and,Bool.false_eq_true,if_false]
    rw [hd,e1,e2]
    cases (lab (.inr t)).1 <;> cases (lab (.inr t)).2 <;> simp

set_option maxHeartbeats 1000000 in
/-- The label code of pair `q` in the model. -/
theorem l2wl_labMath (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {q : ℕ} (hq : q < x.n*x.n) (side : Bool) :
    l2weLab x hp hn source q side =
      (l2wpGeoOf x hp).lab ((l2wpGeoOf x hp).zl (l2wpRes x source q) q)
        ((l2wpGeoOf x hp).zr (l2wpRes x source q) q) side := by
  obtain ⟨p1,p2⟩ := l2wpm_pos x hp hn source hq
  have hw := selectorPhysicalBandWidth_pos (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp))
  obtain ⟨dL1,dL2,dL3⟩ := l2wpm_decode x hp
    ⟨(finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).1).val %
      selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)),
      Nat.mod_lt _ hw⟩ ((l2wpGeoOf x hp).zl (l2wpRes x source q) q) (by rw [← p1]; rfl)
  obtain ⟨dR1,dR2,dR3⟩ := l2wpm_decode x hp
    ⟨(finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).2).val %
      selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)),
      Nat.mod_lt _ hw⟩ ((l2wpGeoOf x hp).zr (l2wpRes x source q) q) (by rw [← p2]; rfl)
  unfold l2weLab L2wpGeo.lab
  refine l2wlm_lab x hp _ _ _ (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · have h := t.isLt
    simp only [L2wpGeo.fst,show t.val < (l2wpGeoOf x hp).k from h,if_true,l2wpBit]
    cases side
    · show _ = if (l2wSuffixAt x hp hn source q).1.2.1 t then 1 else 0
      rw [show (l2wSuffixAt x hp hn source q).1.2.1 t = _ from dL2 t]; simp
    · show _ = if (l2wSuffixAt x hp hn source q).2.2.1 t then 1 else 0
      rw [show (l2wSuffixAt x hp hn source q).2.2.1 t = _ from dR2 t]; simp
  · have h := t.isLt
    simp only [L2wpGeo.fst,show ¬ (outer x hp+t.val < (l2wpGeoOf x hp).k) from
      fun h' => absurd h' (by show ¬ outer x hp+t.val < outer x hp; omega),if_false,l2wpBit,
      show outer x hp+t.val-(l2wpGeoOf x hp).k = t.val from by show outer x hp+t.val-outer x hp = _; omega]
    cases side
    · show _ = if (l2wSuffixAt x hp hn source q).2.2.1 t then 1 else 0
      rw [show (l2wSuffixAt x hp hn source q).2.2.1 t = _ from dR2 t]; simp
    · show _ = if (l2wSuffixAt x hp hn source q).1.2.1 t then 1 else 0
      rw [show (l2wSuffixAt x hp hn source q).1.2.1 t = _ from dL2 t]; simp
  · have h := t.isLt
    simp only [L2wpGeo.snd,show t.val < (l2wpGeoOf x hp).k from h,if_true]
    cases side
    · exact l2wpm_sgn x hp _ _ _ _ dL1 dR3 t
    · exact l2wpm_sgn x hp _ _ _ _ dR1 dL3 t
  · have h := t.isLt
    simp only [L2wpGeo.snd,show ¬ (outer x hp+t.val < (l2wpGeoOf x hp).k) from
      fun h' => absurd h' (by show ¬ outer x hp+t.val < outer x hp; omega),if_false,
      show outer x hp+t.val-(l2wpGeoOf x hp).k = t.val from by show outer x hp+t.val-outer x hp = _; omega]
    cases side
    · exact l2wpm_sgn x hp _ _ _ _ dR1 dL3 t
    · exact l2wpm_sgn x hp _ _ _ _ dL1 dR3 t

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the tail of one pair (decoders, signs, labels)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The tail of the pair body: the decoders, the signs and the keys. -/
theorem l2wl_pair_tail {b : ℕ} (hInst : Installed P b (l2wlLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r r7 : Set ℤ} {i j res zl zr : ℕ} {σ7 : State}
    (hi : i < c.G.n) (hj : j < c.G.n) (hM7 : c.Mem σ7.mem r7)
    (l7 : ∀ y < 24, σ7.loc y = frame (c.pairVals i j) y)
    (g28 : σ7.loc 28 = zl) (g29 : σ7.loc 29 = zr)
    (g30 : σ7.loc 30 = ((c.pt+(i*c.G.n+j)*c.S : ℕ) : ℤ))
    (hzlq : c.G.zl res (i*c.G.n+j) = zl) (hzrq : c.G.zr res (i*c.G.n+j) = zr)
    (hzl' : zl < c.G.n*c.G.side) (hzr' : zr < c.G.n*c.G.side)
    (hq24 : σ7.loc 24 = ((i*c.G.n+j : ℕ) : ℤ)) (hroomL : c.EL+(Nat.log 2 (c.U+1)+2) ≤ lim.space)
    (hk : ∀ y < c.EL, σ7.mem y = μ y) (hs : r ⊆ r7) {T : ℕ}
    (hT : 2*l2wpDecTime c.LP+2*l2wpSignsTime c.G.k+2*l2wpKeyTime c.G.k+300 ≤ T) :
    IEnds lim P d
      (.call (b+12) [v 28,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16,v 16 +' k 2 *' v 9,
        v 18,v 19,v 20,v 30,v 30 +' k 2] 31 ;;
      .call (b+12) [v 29,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16 +' v 9,v 16 +' v 9,
        v 18 +' v 9,v 19 +' v 10,v 20 +' v 9,v 30 +' k 1,v 30 +' k 3] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20,v 18 +' v 9,v 17,v 17 +' k 2 *' v 9] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20 +' v 9,v 18,v 17 +' v 9,v 17 +' v 9] 31 ;;
      .ite (v 9 =' k 0)
        (.store (v 23 +' k 2 *' v 24) (k 0) ;; .store (v 23 +' k 2 *' v 24 +' k 1) (k 0))
        (.call (b+10) [v 16,v 17,v 9,k 0,k 0,k 0,k 0] 31 ;;
          .store (v 23 +' k 2 *' v 24) (v 31) ;;
          .call (b+10) [v 16,v 17,v 9,k 0,k 1,k 0,k 0] 31 ;;
          .store (v 23 +' k 2 *' v 24 +' k 1) (v 31)) ;;
      .set 0 (k 0)) σ7 r7 T (fun σ' r' =>
      (∀ sdd : Bool, σ'.mem (c.E+2*(i*c.G.n+j)+l2wpSn sdd) = (c.G.lab zl zr sdd : ℤ)) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.EL ∧ Outside (c.row (i*c.G.n+j)) c.S y ∧
        Outside (c.E+2*(i*c.G.n+j)) 2 y)) → σ'.mem y = μ y) ∧
      r ⊆ r' ∧ ∀ t < 2, ((c.E+2*(i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  have hInst0 := l2wlLib_inst hInst
  obtain ⟨-,-,-,-,-,-,-,-,-,hSigns,hKey',hKeys,hDec,-⟩ := l2wipLib_get hInst0
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  simp only [l2wpDecTime] at hT
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hrowv : rw = c.pt+q*c.S := rfl
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  replace g28 : True → σ7.loc 28 = zl := fun _ => g28
  replace g29 : True → σ7.loc 29 = zr := fun _ => g29
  replace g30 : True → σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := fun _ => g30
  replace l7 : ∀ y < 24, σ7.loc y = σ0.loc y := l7
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((c.G.k : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have hA1rw : c.A1 ≤ rw := by omega
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r7 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy]; exact h)
  have hk2 : ((2*c.G.k : ℕ) : ℤ) ≤ lim.word := hsps _ (by omega)
  -- the left decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst0 hd c ok hM7 false hzl' hq)
    (.cons (IPR.var (g28 trivial)) (.cons (L7 6 (by decide) _ (f6 trivial)) (.cons (L7 7 (by decide) _ (f7 trivial))
    (.cons (L7 8 (by decide) _ (f8 trivial)) (.cons (L7 13 (by decide) _ (f13 trivial)) (.cons (L7 12 (by decide) _ (f12 trivial))
    (.cons (L7 14 (by decide) _ (f14 trivial)) (.cons (L7 10 (by decide) _ (f10 trivial)) (.cons (L7 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L7 16 (by decide) _ (f16 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L7 16 (by decide) _ (f16 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L7 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    (.cons (IPR.eq (L7 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L7 19 (by decide) _ (f19 trivial)) (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (L7 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.var (g30 trivial)) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (g30 trivial)) (IPR.const (n := 2) (hsps _ (by omega)))
      (hsps _ (by omega))) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ8 r8 ⟨d1b,d1m,d1a,d1b2,d1mb,d1c,d1f,d1s,d1l⟩ σ8 _ o8 n8 => ?_
  have hM8 : c.Mem μ8 r8 := hM7.mono ok (fun y hy => d1f y (by rw [c.decW_false]; omega)) d1s
  rw [← n8] at hM8
  have L8 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ8 r8 (v y) z := fun y hy z h =>
    IPR.var (by rw [o8 y (by omega),l7 y hy,h])
  -- the right decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst0 hd c ok hM8 true hzr' hq)
    (.cons (IPR.var (by rw [o8 29 (by decide),(g29 trivial)])) (.cons (L8 6 (by decide) _ (f6 trivial))
    (.cons (L8 7 (by decide) _ (f7 trivial))
    (.cons (L8 8 (by decide) _ (f8 trivial)) (.cons (L8 13 (by decide) _ (f13 trivial)) (.cons (L8 12 (by decide) _ (f12 trivial))
    (.cons (L8 14 (by decide) _ (f14 trivial)) (.cons (L8 10 (by decide) _ (f10 trivial)) (.cons (L8 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    (.cons (IPR.eq (IPR.addN (L8 18 (by decide) _ (f18 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 19 (by decide) _ (f19 trivial)) (L8 10 (by decide) _ (f10 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (IPR.addN (L8 20 (by decide) _ (f20 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 1) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 3) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]; omega))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ9 r9 ⟨d2b,d2m,d2a,d2b2,d2mb,d2c,d2f,d2s,d2l⟩ σ9 _ o9 n9 => ?_
  rw [n8] at d2f
  have hM9 : c.Mem μ9 r9 := hM8.mono ok (fun y hy => by
    rw [d2f y (by rw [c.decW_true]; omega),n8]) d2s
  rw [← n9] at hM9
  have L9 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ9 r9 (v y) z := fun y hy z h =>
    IPR.var (by rw [o9 y (by omega),o8 y (by omega),l7 y hy,h])
  have hsk0 : c.sk false = 0 := rfl
  have hsk1 : c.sk true = c.G.k := rfl
  have hsW0 : c.sW false = 0 := rfl
  have hsW1 : c.sW true = c.G.W := rfl
  have hsk1' : c.sk (!false) = c.G.k := rfl
  have hsk0' : c.sk (!true) = 0 := rfl
  have hsW1' : c.sW (!false) = c.G.W := rfl
  have hsW0' : c.sW (!true) = 0 := rfl
  -- values of the decoders after both
  have hlen : ∀ z, z < nn*sd → (c.G.cols (c.G.mask z)).length = c.G.k := fun z hz => by
    have hrk : c.G.rank z < c.Bc := by
      have hK2 : 0 < c.G.K2 := by rw [ok.K2]; exact Nat.two_pow_pos _
      have hK4 : 0 < c.G.K4 := by rw [ok.K4]; exact Nat.mul_pos hK2 hK2
      have hwd : 0 < c.G.width := by rw [ok.width]; exact Nat.mul_pos (by have := ok.Bc1; omega) hK4
      have hm : z%c.G.width < c.G.width := Nat.mod_lt _ hwd
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,← ok.width]; exact hm)
    exact (ok.msk _ hrk).2
  -- the left signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM9 false
    (fun t => (c.G.cols (c.G.mask zl)).getD t 0) (fun t => l2wpBit (c.G.w2 zr) t)
    (fun t ht => ⟨by
        rw [n9,d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using d1c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zl hzl']; exact ht),
      d2s (d1l _ (c.decW_C false rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by rw [n9]; simpa [hsk1] using d2b2 t ht,
      by unfold l2wpBit; split <;> omega,d2l _ (c.decW_B true rw _ (by omega) (by omega))⟩))
    (.cons (L9 15 (by decide) _ (f15 trivial)) (.cons (L9 10 (by decide) _ (f10 trivial)) (.cons (L9 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L9 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 18 (by decide) _ (f18 trivial)) (L9 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L9 17 (by decide) _ (f17 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 17 (by decide) _ (f17 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L9 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ10 r10 ⟨s1v,s1f,s1s,s1l⟩ σ10 _ o10 n10 => ?_
  rw [n9] at s1f
  have hM10 : c.Mem μ10 r10 := hM9.mono ok (fun y hy => by
    rw [s1f y (by rw [c.sgnW_false]; omega),n9]) s1s
  rw [← n10] at hM10
  have L10 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ10 r10 (v y) z := fun y hy z h =>
    IPR.var (by rw [o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the right signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM10 true
    (fun t => (c.G.cols (c.G.mask zr)).getD t 0) (fun t => l2wpBit (c.G.w2 zl) t)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega)]; simpa [hsk1] using d2c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zr hzr']; exact ht),
      s1s (d2l _ (c.decW_C true rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega),d2f _ (by rw [c.decW_true]; omega)]
        simpa [hsk0] using d1b2 t ht,
      by unfold l2wpBit; split <;> omega,
      s1s (d2s (d1l _ (c.decW_B false rw _ (by omega) (by omega))))⟩))
    (.cons (L10 15 (by decide) _ (f15 trivial)) (.cons (L10 10 (by decide) _ (f10 trivial)) (.cons (L10 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L10 20 (by decide) _ (f20 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L10 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ11 r11 ⟨s2v,s2f,s2s,s2l⟩ σ11 _ o11 n11 => ?_
  rw [n10] at s2f
  have L11 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ11 r11 (v y) z := fun y hy z h =>
    IPR.var (by rw [o11 y (by omega),o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the A1 and A2 arrays
  have mA : ∀ y, c.A1 ≤ y → y < c.A2 → μ11 y = μ9 y := fun y h1 h2 => by
    rw [s2f y (by rw [c.sgnW_true]; omega),s1f y (by rw [c.sgnW_false]; omega)]
  have hF : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A1+c.sk sdd+t) = (c.G.fst zl zr sdd t : ℤ) ∧
      c.G.fst zl zr sdd t ≤ 1 ∧ ((c.A1+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hb1 : ∀ v' u, l2wpBit v' u ≤ 1 := fun v' u => by unfold l2wpBit; split <;> omega
    refine ⟨?_,?_,?_⟩
    · rw [mA _ (by omega) (by cases sdd <;> simp [L2wpCfg.sk] <;> omega)]
      cases sdd
      · simp only [hsk0,L2wpGeo.fst,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using (d1a t h).1
        · have := (d2a (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rwa [show c.A1+c.G.k+(t-c.G.k) = c.A1+0+t by omega] at this
      · simp only [hsk1,L2wpGeo.fst,if_true]
        split_ifs with h
        · simpa [hsk1] using (d2a t h).1
        · rw [d2f _ (by rw [c.decW_true]; omega)]
          have := (d1a (t-c.G.k) (by omega)).2 rfl
          rwa [show c.A1+2*c.G.k+(t-c.G.k) = c.A1+c.G.k+t by omega] at this
    · cases sdd <;> simp only [L2wpGeo.fst] <;> split_ifs <;> exact hb1 _ _
    · refine s2s (s1s ?_)
      cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact d2s (d1l _ (c.decW_A false rw _ (by simp [hsk0]) (by simp [hsk0]; omega)))
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]; omega) (by simp [hsk1]; omega))
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]) (by simp [hsk1]; omega))
        · exact d2s (d1l _ (c.decW_A' false rw _ (by simp; omega) (by simp; omega)))
  have hS : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A2+c.sk sdd+t) = (c.G.snd zl zr sdd t : ℤ) ∧
      c.G.snd zl zr sdd t ≤ 1 ∧ ((c.A2+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hsg : ∀ za zb u, c.G.sgn za zb u ≤ 1 := fun za zb u => by
      unfold L2wpGeo.sgn; omega
    refine ⟨?_,?_,?_⟩
    · cases sdd
      · simp only [hsk0,L2wpGeo.snd,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]; simpa [L2wpGeo.sgn,hsk0] using (s1v t h).1
        · have := (s2v (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rw [show c.A2+0+t = c.A2+c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
      · simp only [hsk1,L2wpGeo.snd,if_true]
        split_ifs with h
        · simpa [hsk1,L2wpGeo.sgn] using (s2v t h).1
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]
          have := (s1v (t-c.G.k) (by omega)).2 rfl
          rw [show c.A2+c.G.k+t = c.A2+2*c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
    · cases sdd <;> simp only [L2wpGeo.snd] <;> split_ifs <;> exact hsg _ _ _
    · cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
        · have := s2l (c.A2+0+t) (by rw [c.sgnW_true]; omega); exact this
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact s2l _ (by rw [c.sgnW_true]; omega)
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
  -- the labels
  rw [← n11] at hF hS
  have hq24' : σ11.loc 24 = ((i*c.G.n+j : ℕ) : ℤ) := by
    rw [o11 24 (by decide),o10 24 (by decide),o9 24 (by decide),o8 24 (by decide),hq24]
  have hs11 : r ⊆ r11 := (((hs.trans d1s).trans d2s).trans s1s).trans s2s
  have base : ∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.EL ∧ Outside rw c.S y)) → σ11.mem y = μ y := by
    intro y hy
    have hyE : y < c.EL := by
      rcases hy with h|⟨-,h,-⟩
      · simp only [L2wpCfg.EL]; omega
      · exact h
    have hyr : y < rw ∨ rw+c.S ≤ y := by
      rcases hy with h|⟨-,-,h⟩
      · omega
      · exact h
    rw [n11,s2f y (by rw [c.sgnW_true]; omega),s1f y (by rw [c.sgnW_false]; omega),
      d2f y (by rw [c.decW_true]; omega),d1f y (by rw [c.decW_false]; omega)]
    exact hk y hyE
  have hEL : c.E+2*(nn*nn) = c.EL := rfl
  have hEq : c.E+2*q+2 ≤ c.EL := by
    have : q+1 ≤ nn*nn := hq
    rw [← hEL]; omega
  have hEs : c.EL ≤ lim.space := by omega
  have hq2 : ∀ sdd : Bool, l2wpSn sdd ≤ 1 := fun sdd => by cases sdd <;> simp [l2wpSn]
  -- the postcondition from the two stored cells
  have Fin : ∀ (σ' : State) (r' : Set ℤ), σ'.mem (c.E+2*q) = (c.G.lab zl zr false : ℤ) →
      σ'.mem (c.E+2*q+1) = (c.G.lab zl zr true : ℤ) →
      (∀ y, y ≠ c.E+2*q → y ≠ c.E+2*q+1 → σ'.mem y = σ11.mem y) → r11 ⊆ r' →
      ((c.E+2*q : ℕ) : ℤ) ∈ r' → ((c.E+2*q+1 : ℕ) : ℤ) ∈ r' →
      (∀ sdd : Bool, σ'.mem (c.E+2*q+l2wpSn sdd) = (c.G.lab zl zr sdd : ℤ)) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.EL ∧ Outside (c.row q) c.S y ∧
        Outside (c.E+2*q) 2 y)) → σ'.mem y = μ y) ∧
      r ⊆ r' ∧ ∀ t < 2, ((c.E+2*q+t : ℕ) : ℤ) ∈ r' := by
    intro σ' r' m0 m1 hf hr h0 h1
    refine ⟨fun sdd => ?_,fun y hy => ?_,hs11.trans hr,fun t ht => ?_⟩
    · cases sdd
      · simpa [l2wpSn] using m0
      · simpa [l2wpSn] using m1
    · have hy' : y ≠ c.E+2*q ∧ y ≠ c.E+2*q+1 := by
        rcases hy with h|⟨-,-,-,h⟩
        · simp only [L2wpCfg.EL] at *; omega
        · unfold Outside at h; omega
      rw [hf y hy'.1 hy'.2]
      exact base y (by
        rcases hy with h|⟨h1,h2,h3,-⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1,h2,h3⟩)
    · have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl|rfl
      · simpa using h0
      · simpa using h1
  have aE : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 23 = (c.E : ℤ) → σ'.loc 24 = ((q : ℕ) : ℤ) →
      IPR lim σ' r' (v 23 +' k 2 *' v 24) ((c.E+2*q : ℕ) : ℤ) :=
    fun σ' r' h23 h24 => IPR.addN (IPR.var h23)
      (IPR.mulN (IPR.const (n := 2) (hsps _ (by omega))) (IPR.var h24)
        (hsps _ (by omega))) (hsps _ (by omega))
  have hlab0 : c.G.k = 0 → c.G.lab zl zr false = 0 ∧ c.G.lab zl zr true = 0 := fun hk0 => by
    simp [L2wpGeo.lab,l2wpKeyOf,hk0]
  have c0 : (0 : ℤ) ≤ lim.word := by
    have := hsps 0 (by omega); simpa using this
  refine IEnds.iteI (T₁ := 2*l2wpKeyTime c.G.k+70) (t := ((c.G.k : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
    (Q₁ := fun σ' r' => (∀ sdd : Bool, σ'.mem (c.E+2*q+l2wpSn sdd) = (c.G.lab zl zr sdd : ℤ)) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.EL ∧ Outside (c.row q) c.S y ∧
        Outside (c.E+2*q) 2 y)) → σ'.mem y = μ y) ∧
      r ⊆ r' ∧ ∀ t < 2, ((c.E+2*q+t : ℕ) : ℤ) ∈ r')
    (ICR.eq (L11 9 (by decide) _ (f9 trivial)) (IPR.const (n := 0) (hsps 0 (by omega))))
    (fun ht => ?_) (fun ht => ?_) (by dtg) ?_
  · -- k = 0
    have hk0 : c.G.k = 0 := by exact_mod_cast ht
    obtain ⟨l0,l1⟩ := hlab0 hk0
    refine IEnds.storeI (b := c.E+2*q) (aE σ11 r11 (by rw [o11 23 (by decide),o10 23 (by decide),o9 23 (by decide),o8 23 (by decide),l7 23 (by decide)]; rfl) hq24') (IPR.const (n := 0) (hsps 0 (by omega)))
      (by omega) (by dtg) fun σa la ma fa => ?_
    refine IEnds.storeLP (b := c.E+2*q+1) (IPR.addN (aE σa _ (by rw [la,o11 23 (by decide),o10 23 (by decide),o9 23 (by decide),o8 23 (by decide),l7 23 (by decide)]; rfl) (by rw [la]; exact hq24'))
      (IPR.const (n := 1) (hsps 1 (by omega))) (hsps _ (by omega))) (IPR.const (n := 0) (hsps 0 (by omega)))
      (by omega) (by dtg) fun σb lb mb fb => ?_
    refine Fin σb _ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fb _ (by omega),ma,l0]
    · rw [mb,l1]
    · intro y h1 h2; rw [fb y h2,fa y h1]
    · exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  · -- k ≠ 0
    have hk0 : 0 < c.G.k := by
      by_contra h
      exact ht (by have : c.G.k = 0 := by omega
                   rw [this])
    have hroomK : c.A1+3*c.G.k ≤ lim.space ∧ c.A2+3*c.G.k ≤ lim.space := by
      constructor <;> (simp only [L2wpCfg.A2,L2wpCfg.B2,L2wpCfg.A1] at *; omega)
    have hl12 : ∀ y < 24, ∀ σ' : State, (∀ y', y' ≠ 31 → σ'.loc y' = σ11.loc y') →
        σ'.loc y = σ0.loc y := fun y hy σ' h => by
      rw [h y (by omega),o11 y (by omega),o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy]
    have hc4 : (4 : ℤ) ≤ lim.word := le_trans (by norm_num) ok.big
    have hFk : ∀ (sdd : Bool), ∀ t < 2*c.G.k, σ11.mem (c.A1+(if sdd then c.G.k else 0)+t) =
        (c.G.fst zl zr sdd t : ℤ) ∧ c.G.fst zl zr sdd t ≤ 1 ∧
        ((c.A1+(if sdd then c.G.k else 0)+t : ℕ) : ℤ) ∈ r11 := fun sdd t ht => hF sdd t ht
    have hSk : ∀ (sdd : Bool), ∀ t < 2*c.G.k, σ11.mem (c.A2+(if sdd then c.G.k else 0)+t) =
        (c.G.snd zl zr sdd t : ℤ) ∧ c.G.snd zl zr sdd t ≤ 1 ∧
        ((c.A2+(if sdd then c.G.k else 0)+t : ℕ) : ℤ) ∈ r11 := fun sdd t ht => hS sdd t ht
    -- the left label
    refine IEnds.callI (l2wp_key_imeets (d := d+1) (st := 0) (Win := 0) hKey' false false
      (c.G.fst zl zr false) (c.G.snd zl zr false) (hFk false) (hSk false) hk0 hroomK hsp ok.wKey hc4)
      (.cons (L11 16 (by decide) _ (f16 trivial)) (.cons (L11 17 (by decide) _ (f17 trivial))
      (.cons (L11 9 (by decide) _ (f9 trivial)) (.cons (IPR.const (n := 0) (hsps 0 (by omega)))
      (.cons (IPR.eq (IPR.const (n := 0) (hsps 0 (by omega))) (by simp))
      (.cons (IPR.eq (IPR.const (n := 0) (hsps 0 (by omega))) (by simp))
      (.cons (IPR.const (n := 0) (hsps 0 (by omega))) .nil)))))))
      (by omega) (by dtg) fun ret μ12 r12 ⟨kv,kμ,kr⟩ σ12 _ o12 n12 => ?_
    subst r12
    have n12' : σ12.mem = σ11.mem := by rw [n12,kμ]
    have a12 : σ12.loc 31 = ret := by assumption
    have hv31 : σ12.loc 31 = ((c.G.lab zl zr false : ℕ) : ℤ) := by rw [a12]; exact kv
    have h23 : σ12.loc 23 = (c.E : ℤ) := by rw [hl12 23 (by decide) σ12 o12]; rfl
    have h24 : σ12.loc 24 = ((q : ℕ) : ℤ) := by rw [o12 24 (by decide)]; exact hq24'
    refine IEnds.storeI (b := c.E+2*q) (aE σ12 r11 h23 h24) (IPR.var hv31) (by omega) (by dtg)
      fun σa la ma fa => ?_
    -- the right label
    have hFa : ∀ (t : ℕ), t < 2*c.G.k → σa.mem (c.A1+(if true then c.G.k else 0)+t) =
        (c.G.fst zl zr true t : ℤ) ∧ c.G.fst zl zr true t ≤ 1 ∧
        ((c.A1+(if true then c.G.k else 0)+t : ℕ) : ℤ) ∈ insert ((c.E+2*q : ℕ) : ℤ) r11 :=
      fun t ht => by
        obtain ⟨h1,h2,h3⟩ := hFk true t ht
        refine ⟨?_,h2,Set.mem_insert_of_mem _ h3⟩
        rw [fa _ (by simp only [L2wpCfg.A2,L2wpCfg.B2] at *; simp; omega),n12']; exact h1
    have hSa : ∀ (t : ℕ), t < 2*c.G.k → σa.mem (c.A2+(if true then c.G.k else 0)+t) =
        (c.G.snd zl zr true t : ℤ) ∧ c.G.snd zl zr true t ≤ 1 ∧
        ((c.A2+(if true then c.G.k else 0)+t : ℕ) : ℤ) ∈ insert ((c.E+2*q : ℕ) : ℤ) r11 :=
      fun t ht => by
        obtain ⟨h1,h2,h3⟩ := hSk true t ht
        refine ⟨?_,h2,Set.mem_insert_of_mem _ h3⟩
        rw [fa _ (by simp only [L2wpCfg.A2,L2wpCfg.B2] at *; simp; omega),n12']; exact h1
    have lA : ∀ y < 24, σa.loc y = σ0.loc y := fun y hy => by
      rw [la]; exact hl12 y hy σ12 o12
    refine IEnds.callI (l2wp_key_imeets (d := d+1) (st := 0) (Win := 0) hKey' true false
      (c.G.fst zl zr true) (c.G.snd zl zr true) hFa hSa hk0 hroomK hsp ok.wKey hc4)
      (.cons (IPR.var (by rw [lA 16 (by decide)]; exact f16 trivial))
      (.cons (IPR.var (by rw [lA 17 (by decide)]; exact f17 trivial))
      (.cons (IPR.var (by rw [lA 9 (by decide)]; exact f9 trivial))
      (.cons (IPR.const (n := 0) (hsps 0 (by omega)))
      (.cons (IPR.eq (IPR.const (n := 1) (hsps 1 (by omega))) (by simp))
      (.cons (IPR.eq (IPR.const (n := 0) (hsps 0 (by omega))) (by simp))
      (.cons (IPR.const (n := 0) (hsps 0 (by omega))) .nil)))))))
      (by omega) (by dtg) fun ret' μ13 r13 ⟨kv',kμ',kr'⟩ σ13 _ o13 n13 => ?_
    subst r13
    have n13' : σ13.mem = σa.mem := by rw [n13,kμ']
    have a13 : σ13.loc 31 = ret' := by assumption
    have hv31' : σ13.loc 31 = ((c.G.lab zl zr true : ℕ) : ℤ) := by rw [a13]; exact kv'
    have h23' : σ13.loc 23 = (c.E : ℤ) := by rw [o13 23 (by decide),la]; exact h23
    have h24' : σ13.loc 24 = ((q : ℕ) : ℤ) := by rw [o13 24 (by decide),la]; exact h24
    refine IEnds.storeLP (b := c.E+2*q+1) (IPR.addN (aE σ13 _ h23' h24')
      (IPR.const (n := 1) (hsps 1 (by omega))) (hsps _ (by omega))) (IPR.var hv31')
      (by omega) (by dtg) fun σb lb mb fb => ?_
    refine Fin σb _ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fb _ (by omega),n13']; exact ma
    · rw [mb]
    · intro y h1 h2; rw [fb y h2,n13',fa y h1,n12']
    · exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  · intro σ' r' hQ
    refine IEnds.setLP (IPR.const (n := 0) (hsps 0 (by omega))) (by dtg) fun σf _ _ nf => ?_
    rw [nf]; exact hQ

end Procs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: one pair
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- One label pair: `emod`, the residue split, two decoders, two sign blocks, two keys. -/
def l2wlPairTime (U LP k : ℕ) : ℕ :=
  43*(Nat.log 2 (U+1)+1)+34+l2wpDivTime LP+2*l2wpDecTime LP+2*l2wpSignsTime k+2*l2wpKeyTime k+600

macro "dtl" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
  l2wpKeyTime,l2wlPairTime,emodTime]; omega))

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- (part) One pair: row `q = i·n+j` of the table. -/
theorem l2wl_pair_imeets {b : ℕ} (hInst : Installed P b (l2wlLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) {i j : ℕ}
    (hroomL : c.EL+(Nat.log 2 (c.U+1)+2) ≤ lim.space)
    (hi : i < c.G.n) (hj : j < c.G.n) (hV : |μ (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ)) :
    IMeets lim P (b+15) d (c.pairVals i j) μ r (l2wlPairTime c.U c.LP c.G.k) (fun _ μ' r' =>
      (∀ sdd : Bool, μ' (c.E+2*(i*c.G.n+j)+l2wpSn sdd) =
        (c.G.lab (c.G.zl ((μ (c.ab+(i*c.G.n+j))%(c.p : ℤ)).toNat) (i*c.G.n+j))
          (c.G.zr ((μ (c.ab+(i*c.G.n+j))%(c.p : ℤ)).toNat) (i*c.G.n+j)) sdd : ℤ)) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.EL ∧ Outside (c.row (i*c.G.n+j)) c.S y ∧
        Outside (c.E+2*(i*c.G.n+j)) 2 y)) → μ' y = μ y) ∧
      r ⊆ r' ∧ ∀ t < 2, ((c.E+2*(i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,hEmod,hDiv,-,-,hSigns,hKey',hKeys,hDec,-⟩ := l2wipLib_get (l2wlLib_inst hInst)
  refine IMeets.of_body (l2wlLib_get hInst).2 ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  have hps := ok.pside
  have hp1 := ok.p1
  have hab := ok.ab
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set kk := c.G.k with hkk
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  have hqn : q%nn = j := by
    rw [hqd,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have hqd' : q/nn = i := by
    rw [hqd,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  have hEL : c.EL = c.E+2*(nn*nn) := rfl
  have h2LP : 1 ≤ 2^c.LP := Nat.one_le_two_pow
  have hns : nn*sd ≤ 2^c.LP := ok.nside
  have hsLP : sd ≤ 2^c.LP := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hns
  have hwdW : ((sd*2^c.LP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) ok.wDiv
  have hsL : ∀ y : ℕ, y ≤ sd*2^c.LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwdW
  have hssL : sd*sd ≤ sd*2^c.LP := Nat.mul_le_mul_left _ hsLP
  have hLPs : 2^c.LP ≤ sd*2^c.LP := Nat.le_mul_of_pos_left _ (by omega)
  -- the frame
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  have f0 : True → σ0.loc 0 = ((i : ℕ) : ℤ) := fun _ => rfl
  have f1 : True → σ0.loc 1 = ((j : ℕ) : ℤ) := fun _ => rfl
  have f2 : True → σ0.loc 2 = ((nn : ℕ) : ℤ) := fun _ => rfl
  have f3 : True → σ0.loc 3 = ((c.ab : ℕ) : ℤ) := fun _ => rfl
  have f4 : True → σ0.loc 4 = ((c.p : ℕ) : ℤ) := fun _ => rfl
  have f5 : True → σ0.loc 5 = ((sd : ℕ) : ℤ) := fun _ => rfl
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((kk : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have f21 : True → σ0.loc 21 = ((c.pt : ℕ) : ℤ) := fun _ => rfl
  have f22 : True → σ0.loc 22 = ((c.S : ℕ) : ℤ) := fun _ => rfl
  have f23 : True → σ0.loc 23 = ((c.E : ℕ) : ℤ) := fun _ => rfl
  unfold l2wlPairBody
  -- q and the AB entry
  have eq : IPR lim σ0 r (v 0 *' v 2 +' v 1) ((q : ℕ) : ℤ) :=
    IPR.addN (IPR.mulN (IPR.var (f0 trivial)) (IPR.var (f2 trivial)) (hsps _ (by
      have : i*nn ≤ q := Nat.le_add_right _ _
      omega))) (IPR.var (f1 trivial)) (hsps _ (by omega))
  refine IEnds.setI eq (by dtl) fun σ1 a1 o1 n1 => ?_
  replace a1 : True → _ := fun _ => a1
  set xv := μ (c.ab+q) with hxv
  refine IEnds.setI (IPR.load (w := xv) (IPR.addN (IPR.var (by rw [o1 3 (by decide),(f3 trivial)]))
    (IPR.var (a1 trivial)) (hsps _ (by omega))) (by omega) (by rw [n1]) (hM.2.2.2 q hq)) (by dtl)
    fun σ2 a2 o2 n2 => ?_
  replace a2 : True → _ := fun _ => a2
  have l2 : ∀ y < 24, σ2.loc y = σ0.loc y := fun y hy => by rw [o2 y (by omega),o1 y (by omega)]
  -- the residue
  have F : Emod.Pre lim c.p c.U c.EL := ⟨hp1,hsp,ok.wEmod,hroomL⟩
  have hER : emodRounds xv.natAbs c.p ≤ Nat.log 2 (c.U+1)+1 :=
    emodRounds_le (Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hV))
  refine IEnds.callI (l2wp_emod_imeets (d := d+1) hEmod F hV)
    (.cons (IPR.var (a2 trivial)) (.cons (IPR.var (by rw [l2 4 (by decide),(f4 trivial)]))
      (.cons (IPR.addN (IPR.var (by rw [l2 23 (by decide),(f23 trivial)]))
        (IPR.mulN (IPR.const (n := 2) (hsps 2 (by omega))) (IPR.mulN (IPR.var (by rw [l2 2 (by decide),(f2 trivial)]))
          (IPR.var (by rw [l2 2 (by decide),(f2 trivial)])) (hsps (nn*nn) (by omega))) (hsps (2*(nn*nn)) (by omega)))
        (hsps (c.E+2*(nn*nn)) (by omega))) .nil))) (by omega) (by dtl)
    fun ret μ3 r3 ⟨hret,hk3,hs3⟩ σ3 a3 o3 n3 => ?_
  replace a3 : True → _ := fun _ => a3
  rw [n2,n1] at hk3
  set res := (xv%(c.p : ℤ)).toNat with hres
  have hres' : xv%(c.p : ℤ) = (res : ℤ) := by
    rw [hres,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hresp : res < c.p := by
    have := Int.emod_lt_of_pos xv (show (0 : ℤ) < c.p by omega)
    omega
  have a3' : σ3.loc 26 = res := by rw [(a3 trivial),hret,hres']
  replace a3' : True → _ := fun _ => a3'
  have l3 : ∀ y < 24, σ3.loc y = σ0.loc y := fun y hy => by rw [o3 y (by omega),l2 y hy]
  have hM3 : c.Mem μ3 r3 := hM.mono ok (fun y hy => hk3 y (by omega)) hs3
  rw [← n3] at hM3
  -- the two positions
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := res) (m := sd) (pw := c.pw)
    (L := c.LP) hs1 (by omega) hM3.2.2.1 (by omega) hsp hwdW)
    (.cons (IPR.var (a3' trivial)) (.cons (IPR.var (by rw [l3 5 (by decide),(f5 trivial)]))
      (.cons (IPR.var (by rw [l3 13 (by decide),(f13 trivial)]))
      (.cons (IPR.var (by rw [l3 12 (by decide),(f12 trivial)])) .nil)))) (by omega) (by dtl)
    fun ret μ4 r4 ⟨hret,hμ4,hr4⟩ σ4 a4 o4 n4 => ?_
  replace a4 : True → _ := fun _ => a4
  rw [hμ4] at n4; subst r4
  have a4' : σ4.loc 27 = (res/sd : ℕ) := by rw [(a4 trivial),hret]
  replace a4' : True → _ := fun _ => a4'
  have l4 : ∀ y < 24, σ4.loc y = σ0.loc y := fun y hy => by rw [o4 y (by omega),l3 y hy]
  have hrs : res/sd < sd := Nat.div_lt_of_lt_mul (by omega)
  set zl := res%sd+sd*j with hzl
  set zr := res/sd+sd*i with hzr
  have hzl' : zl < nn*sd := by
    have := Nat.mod_lt res (show 0 < sd by omega)
    have : sd*(j+1) ≤ sd*nn := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hzr' : zr < nn*sd := by
    have : sd*(i+1) ≤ sd*nn := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hsj : sd*j ≤ nn*sd := by
    have : sd*j ≤ sd*nn := Nat.mul_le_mul_left _ hj.le
    rw [Nat.mul_comm nn]; exact this
  have hsi : sd*i ≤ nn*sd := by
    have : sd*i ≤ sd*nn := Nat.mul_le_mul_left _ hi.le
    rw [Nat.mul_comm nn]; exact this
  have hzlv : res - sd*(res/sd) + sd*j = zl := by rw [hzl, Nat.mod_def]
  refine IEnds.setI (IPR.eq (IPR.addN (IPR.subN (IPR.var (by rw [o4 26 (by decide),(a3' trivial)]))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (a4' trivial)) (hsL _ (by
      have := Nat.mul_div_le res sd; omega))) (Nat.mul_div_le res sd) (hsL _ (by omega)))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (by rw [l4 1 (by decide),(f1 trivial)]))
      (hsL _ (by omega))) (hsL _ (by have := Nat.sub_le res (sd*(res/sd)); omega)))
    (show (((res-sd*(res/sd))+sd*j : ℕ) : ℤ) = (zl : ℤ) by rw [hzl,Nat.mod_def]))
    (by dtl) fun σ5 a5 o5 n5 => ?_
  replace a5 : True → _ := fun _ => a5
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o5 27 (by decide),(a4' trivial)]))
    (IPR.mulN (IPR.var (by rw [o5 5 (by decide),l4 5 (by decide),(f5 trivial)]))
      (IPR.var (by rw [o5 0 (by decide),l4 0 (by decide),(f0 trivial)])) (hsL _ (by omega)))
    (hsL _ (by omega))) (by dtl) fun σ6 a6 o6 n6 => ?_
  replace a6 : True → _ := fun _ => a6
  have l6 : ∀ y < 24, σ6.loc y = σ0.loc y := fun y hy => by
    rw [o6 y (by omega),o5 y (by omega),l4 y hy]
  have hqS : q*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq.le
  refine IEnds.setI (IPR.addN (IPR.var (by rw [l6 21 (by decide),(f21 trivial)]))
    (IPR.mulN (IPR.var (by rw [o6 24 (by decide),o5 24 (by decide),o4 24 (by decide),
      o3 24 (by decide),o2 24 (by decide),(a1 trivial)])) (IPR.var (by rw [l6 22 (by decide),(f22 trivial)]))
      (hsps _ (by omega))) (hsps _ (by omega))) (by dtl) fun σ7 a7 o7 n7 => ?_
  replace a7 : True → _ := fun _ => a7
  have l7 : ∀ y < 24, σ7.loc y = σ0.loc y := fun y hy => by rw [o7 y (by omega),l6 y hy]
  have g28 : σ7.loc 28 = zl := by rw [o7 28 (by decide),o6 28 (by decide),(a5 trivial)]
  replace g28 : True → _ := fun _ => g28
  have g29 : σ7.loc 29 = zr := by rw [o7 29 (by decide),(a6 trivial)]
  replace g29 : True → _ := fun _ => g29
  have g30 : σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := (a7 trivial)
  replace g30 : True → _ := fun _ => g30
  have hmem7 : σ7.mem = σ3.mem := by rw [n7,n6,n5,n4]
  have hA1rw : c.A1 ≤ rw := by omega
  have hM7 : c.Mem σ7.mem r3 := by rw [hmem7]; exact hM3
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r3 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy,h])
  have hzlq : c.G.zl res q = zl := by show res%sd+sd*(q%nn) = zl; rw [hqn,hzl]
  have hzrq : c.G.zr res q = zr := by show res/sd+sd*(q/nn) = zr; rw [hqd',hzr]
  have hq24 : σ7.loc 24 = ((q : ℕ) : ℤ) := by
    rw [o7 24 (by decide),o6 24 (by decide),o5 24 (by decide),o4 24 (by decide),
      o3 24 (by decide),o2 24 (by decide),(a1 trivial)]
  refine (l2wl_pair_tail (T := 2*l2wpDecTime c.LP+2*l2wpSignsTime c.G.k+2*l2wpKeyTime c.G.k+300)
    hInst hd c ok hi hj hM7 l7 (g28 trivial) (g29 trivial) (g30 trivial) hzlq hzrq hzl' hzr'
    hq24 hroomL (fun y hy => by rw [hmem7,n3]) hs3 (le_refl _)).mono
    (by rw [← hkk]; dtl) (fun σ' r' h => ?_)
  rw [hzlq,hzrq]
  refine ⟨h.1,fun y hy => ?_,h.2.2⟩
  rw [h.2.1 y hy]
  refine hk3 y ?_
  rcases hy with h1|⟨-,h1,-⟩
  · simp only [L2wpCfg.EL]; omega
  · exact h1

end Procs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the pair loops
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the pair loops. -/
def l2wlLoopTime (c : L2wpCfg) : ℕ :=
  c.G.n*(1+(c.G.n*(1+(l2wlPairTime c.U c.LP c.G.k+26)+7)+1+5)+7)+1+5

set_option maxHeartbeats 4000000 in
/-- The pair loops: row `q` of the table for every `q < n²`. -/
theorem l2wl_pairs {b : ℕ} (hInst : Installed P b (l2wlLib b)) (hd : d+2 < lim.depth)
    {c : L2wpCfg} (ok : c.Ok lim) (hroomL : c.EL+(Nat.log 2 (c.U+1)+2) ≤ lim.space) {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ.loc) (hM : c.Mem σ.mem r0)
    (hV : ∀ q < c.G.n*c.G.n, |σ.mem (c.ab+q)| ≤ (c.U : ℤ)) (hT : l2wlLoopTime c ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc →
      (∀ y < c.A1, σ'.mem y = σ.mem y) → r0 ⊆ r' →
      (∀ q < c.G.n*c.G.n, ∀ sdd : Bool, σ'.mem (c.E+2*q+l2wpSn sdd) =
        (c.G.lab (c.G.zl ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat) q)
          (c.G.zr ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat) q) sdd : ℤ)) →
      (∀ q < c.G.n*c.G.n, ∀ t < 2, ((c.E+2*q+t : ℕ) : ℤ) ∈ r') →
      IEnds lim P d rest σ' r' (T-l2wlLoopTime c) Q) :
    IEnds lim P d (.for 36 (v 8) (.for 37 (v 8) (.call (b+15) l2wpPairArgs 38)) ;; rest)
      σ r0 T Q := by
  have hroom := ok.room
  have hsp := ok.sp
  have hab := ok.ab
  have hn1 := ok.n1
  have hA : c.A1 = c.pw+c.LP := rfl
  have hnn : c.G.n ≤ c.G.n*c.G.n := Nat.le_mul_of_pos_left _ (by omega)
  have hpwE : c.pw ≤ c.E := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1]; omega
  have hnw : ((c.G.n : ℕ) : ℤ) ≤ lim.word := by
    have : ((c.G.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show c.G.n ≤ lim.space by omega)
    omega
  have hd' : d+1+1 < lim.depth := by omega
  -- the invariant shared by both loops: rows `q < m` are done
  let I : ℕ → State → Set ℤ → Prop := fun m σ' r' =>
    L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc ∧ (∀ y < c.A1, σ'.mem y = σ.mem y) ∧
      r0 ⊆ r' ∧ (∀ q < m, ∀ sdd : Bool, σ'.mem (c.E+2*q+l2wpSn sdd) =
        (c.G.lab (c.G.zl ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat) q)
          (c.G.zr ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat) q) sdd : ℤ)) ∧
      (∀ q < m, ∀ t < 2, ((c.E+2*q+t : ℕ) : ℤ) ∈ r')
  refine IEnds.thenI (l2wlLoopTime c) (IEnds.for (i := 36) (hi := v 8) (n := c.G.n)
    (b := c.G.n*(1+(l2wlPairTime c.U c.LP c.G.k+26)+7)+1+5)
    (Q := fun σ' r' => I (c.G.n*c.G.n) σ' r')
    (fun i σ' r' => I (i*c.G.n) σ' r') ?_ ?_ ?_ ?_ hnw (by simp only [l2wlLoopTime,Expr.cost]; omega))
    hT ?_
  · refine ⟨hR.frame fun y hy => ?_,fun y _ => rfl,subset_rfl,fun q hq => absurd hq (by omega),
      fun q hq => absurd hq (by omega)⟩
    simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
  · rintro i σi ri hi l36 Ii
    refine (IEnds.for (i := 37) (hi := v 8) (n := c.G.n)
      (b := l2wlPairTime c.U c.LP c.G.k+26)
      (Q := fun σ' r' => σ'.loc 36 = i ∧
        I ((i+1)*c.G.n) { σ' with loc := Function.update σ'.loc 36 ((i : ℤ)+1) } r')
      (fun j σ' r' => σ'.loc 36 = i ∧ I (i*c.G.n+j) σ' r') ?_ ?_ ?_ ?_ hnw
      (by simp only [Expr.cost]; omega))
    · obtain ⟨Rq,hf,hs,hok,hlv⟩ := Ii
      refine ⟨by simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]; exact l36,
        Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by omega),fun q hq => hlv q (by omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 37 by omega)]
    · rintro j σj rj hj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      have hp : i*c.G.n+j < c.G.n*c.G.n := by
        have := Nat.mul_le_mul_right c.G.n (show i+1 ≤ c.G.n by omega)
        rw [Nat.succ_mul] at this; omega
      have hab' : c.ab+(i*c.G.n+j) < c.A1 := by omega
      have hM' : c.Mem σj.mem rj := hM.frame ok hf hs
      have hV' : |σj.mem (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ) := by rw [hf _ hab']; exact hV _ hp
      have hargs := IPR.args (lim := lim) (σ := σj) (r := rj) (es := l2wpPairArgs)
        (zs := c.pairVals i j) (.cons (IPR.var l36') (.cons (IPR.var l37) (.cons (Rq.ipr 8 (by decide) (by decide) (w := c.G.n) rfl) (.cons (Rq.ipr 9 (by decide) (by decide) (w := c.ab) rfl) (.cons (Rq.ipr 11 (by decide) (by decide) (w := c.p) rfl) (.cons (Rq.ipr 16 (by decide) (by decide) (w := c.G.side) rfl) (.cons (Rq.ipr 19 (by decide) (by decide) (w := c.G.width) rfl) (.cons (Rq.ipr 18 (by decide) (by decide) (w := c.G.K4) rfl) (.cons (Rq.ipr 17 (by decide) (by decide) (w := c.G.K2) rfl) (.cons (Rq.ipr 14 (by decide) (by decide) (w := c.G.k) rfl) (.cons (Rq.ipr 13 (by decide) (by decide) (w := c.G.W) rfl) (.cons (Rq.ipr 20 (by decide) (by decide) (w := c.G.Win) rfl) (.cons (Rq.ipr 22 (by decide) (by decide) (w := c.LP) rfl) (.cons (Rq.ipr 23 (by decide) (by decide) (w := c.pw) rfl) (.cons (Rq.ipr 5 (by decide) (by decide) (w := c.srt) rfl) (.cons (Rq.ipr 6 (by decide) (by decide) (w := c.xi) rfl) (.cons (Rq.ipr 24 (by decide) (by decide) (w := c.A1) rfl) (.cons (Rq.ipr 25 (by decide) (by decide) (w := c.A2) rfl) (.cons (Rq.ipr 26 (by decide) (by decide) (w := c.B2) rfl) (.cons (Rq.ipr 27 (by decide) (by decide) (w := c.MB) rfl) (.cons (Rq.ipr 28 (by decide) (by decide) (w := c.CB) rfl) (.cons (Rq.ipr 29 (by decide) (by decide) (w := c.pt) rfl) (.cons (Rq.ipr 30 (by decide) (by decide) (w := c.S) rfl) (.cons (Rq.ipr 33 (by decide) (by decide) (w := c.E) rfl) .nil))))))))))))))))))))))))
      refine IEnds.call (l2wl_pair_imeets (d := d+1) hInst hd' c ok hM' hroomL hi hj hV') hargs.1
        hargs.2.1 hargs.2.2 (by omega) (by simp only [l2wpPairArgs,Expr.cost,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
      rintro ret μ' r' ⟨hrow,hfr,hsr,hlr⟩
      have e38 : ∀ y, y ≠ 38 → Function.update σj.loc 38 ret y = σj.loc y := fun y hy => by
        simp only [Function.update_apply,if_neg hy]
      refine ⟨by simp only; rw [e38 _ (by decide)]; exact l37,?_,Rq.frame fun y hy => ?_,
        fun y hy => ?_,hs.trans hsr,fun q hq => ?_,fun q hq t ht => ?_⟩
      · simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]
        simpa using l36'
      · simp only [Function.update_apply,if_neg (show y ≠ 37 by omega),if_neg (show y ≠ 38 by omega)]
      · simp only; rw [hfr y (Or.inl hy),hf y hy]
      · intro sdd
        simp only
        by_cases hqe : q = i*c.G.n+j
        · subst hqe; rw [← hf _ hab']; exact hrow sdd
        · have hqlt : q < i*c.G.n+j := by omega
          have hS4 : 4 ≤ c.S := by simp only [L2wpCfg.S]; omega
          have hrowE := c.row_E hp (show c.S-1 < c.S by omega)
          have hptE : c.pt ≤ c.E := by simp only [L2wpCfg.E,L2wpCfg.rc]; omega
          have hsn : l2wpSn sdd ≤ 1 := by cases sdd <;> simp [l2wpSn]
          have hrl := c.row_lt hp (show c.S-1 < c.S by omega)
          rw [hfr _ (Or.inr ⟨by omega,by simp only [L2wpCfg.EL]; omega,Or.inr (by omega),
            Or.inl (by omega)⟩)]
          exact hok q hqlt sdd
      · by_cases hqe : q = i*c.G.n+j
        · subst hqe; exact hlr t ht
        · exact hsr (hlv q (by omega) t ht)
    · rintro σj rj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      refine ⟨l36',Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by rw [Nat.succ_mul] at hq; omega),
        fun q hq => hlv q (by rw [Nat.succ_mul] at hq; omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
    · rintro j σj rj - - ⟨-,Rq,-⟩
      exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σi ri - Ii
    exact Ii
  · rintro i σi ri - - ⟨Rq,-⟩
    exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σ' r' ⟨Rq,hf,hs,hok,hlv⟩
    exact h σ' r' Rq hf hs hok hlv


end Loops

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the output record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Emit

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- The record `[R+6, pr, bt, lay, B, E]` at `R = loc 41`, and `loc 0 = R`. -/
theorem l2wl_emit {σ : State} {r0 : Set ℤ} {R pr bt lay B E : ℕ}
    (h41 : σ.loc 41 = (R : ℤ)) (h38 : σ.loc 38 = (pr : ℤ)) (h39 : σ.loc 39 = (bt : ℤ))
    (h3 : σ.loc 3 = (lay : ℤ)) (h7 : σ.loc 7 = (B : ℤ)) (h33 : σ.loc 33 = (E : ℤ))
    (hR : R+6 ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (selectorArenaEmit (v 41) 0 l2wlRecExprs ;; .set 0 (v 41)) σ r0 60
      (fun σ' r' => σ'.loc 0 = (R : ℤ) ∧ (∀ y < R, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
        Seg σ'.mem R [((R+6 : ℕ) : ℤ),(pr : ℤ),(bt : ℤ),(lay : ℤ),(B : ℤ),(E : ℤ)] ∧
        oracleLightDenseSpan r' R 6) := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have a41 : ∀ (σ' : State) (n : ℕ), σ'.loc = σ.loc → n ≤ 5 →
      IPR lim σ' r0 (v 41 +' k n) ((R+n : ℕ) : ℤ) := fun σ' n hl hn =>
    IPR.addN (IPR.var (by rw [hl]; exact h41)) (IPR.const (hw n (by omega))) (hw _ (by omega))
  have key : ∀ σ' : State, σ'.loc = σ.loc → σ'.loc 41 = (R : ℤ) ∧ σ'.loc 38 = (pr : ℤ) ∧
      σ'.loc 39 = (bt : ℤ) ∧ σ'.loc 3 = (lay : ℤ) ∧ σ'.loc 7 = (B : ℤ) ∧ σ'.loc 33 = (E : ℤ) :=
    fun σ' hl => by rw [hl]; exact ⟨h41,h38,h39,h3,h7,h33⟩
  simp only [selectorArenaEmit,l2wlRecExprs,Nat.reduceAdd]
  refine IEnds.thenI 50 (Q₁ := fun σ' r' => σ'.loc 41 = (R : ℤ) ∧
    (∀ y < R, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
    Seg σ'.mem R [((R+6 : ℕ) : ℤ),(pr : ℤ),(bt : ℤ),(lay : ℤ),(B : ℤ),(E : ℤ)] ∧
    oracleLightDenseSpan r' R 6) ?_ (by norm_num) ?_
  refine IEnds.storeI (b := R+0) (a41 σ 0 rfl (by omega)) (IPR.addN (IPR.var h41)
    (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega) (by simp only [Expr.cost]; omega)
    fun σ1 l1 m1 f1 => ?_
  obtain ⟨k41,k38,k39,k3,k7,k33⟩ := key σ1 l1
  refine IEnds.storeI (b := R+1) (a41 σ1 1 l1 (by omega)) (IPR.var k38)
    (by omega) (by simp only [Expr.cost]; omega) fun σ2 l2 m2 f2 => ?_
  obtain ⟨k41,k38,k39,k3,k7,k33⟩ := key σ2 (l2.trans l1)
  refine IEnds.storeI (b := R+2) (a41 σ2 2 (l2.trans l1) (by omega)) (IPR.var k39)
    (by omega) (by simp only [Expr.cost]; omega) fun σ3 l3 m3 f3 => ?_
  obtain ⟨k41,k38,k39,k3,k7,k33⟩ := key σ3 (l3.trans (l2.trans l1))
  refine IEnds.storeI (b := R+3) (a41 σ3 3 (l3.trans (l2.trans l1)) (by omega)) (IPR.var k3)
    (by omega) (by simp only [Expr.cost]; omega) fun σ4 l4 m4 f4 => ?_
  obtain ⟨k41,k38,k39,k3,k7,k33⟩ := key σ4 (l4.trans (l3.trans (l2.trans l1)))
  refine IEnds.storeI (b := R+4) (a41 σ4 4 (l4.trans (l3.trans (l2.trans l1))) (by omega)) (IPR.var k7)
    (by omega) (by simp only [Expr.cost]; omega) fun σ5 l5 m5 f5 => ?_
  obtain ⟨k41,k38,k39,k3,k7,k33⟩ := key σ5 (l5.trans (l4.trans (l3.trans (l2.trans l1))))
  refine IEnds.storeI (b := R+5) (a41 σ5 5 (l5.trans (l4.trans (l3.trans (l2.trans l1)))) (by omega))
    (IPR.var k33) (by omega) (by simp only [Expr.cost]; omega) fun σ6 l6 m6 f6 => ?_
  have l6' : σ6.loc = σ.loc := l6.trans (l5.trans (l4.trans (l3.trans (l2.trans l1))))
  refine IEnds.setLP (IPR.const (n := 0) (hw 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ7 a7 o7 n7 => ⟨by rw [o7 41 (by omega),l6']; exact h41,fun y hy => ?_,?_,
      fun i hi => ?_,fun i h0 h1 => ?_⟩
  · rw [n7,f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),
      f1 _ (by omega)]
  · intro z hz
    simp only [Set.mem_insert_iff]; tauto
  · rw [n7]
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · show σ6.mem (R+0) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),m1]; push_cast; rfl
    · show σ6.mem (R+1) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),m2]; rfl
    · show σ6.mem (R+2) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),m3]; rfl
    · show σ6.mem (R+3) = _; rw [f6 _ (by omega),f5 _ (by omega),m4]; rfl
    · show σ6.mem (R+4) = _; rw [f6 _ (by omega),m5]; rfl
    · show σ6.mem (R+5) = _; rw [m6]; rfl
  · have : i.toNat < 6 := by omega
    rw [show R+i = ((R+i.toNat : ℕ) : ℤ) by push_cast; omega]
    simp only [Set.mem_insert_iff]
    interval_cases h : i.toNat <;> simp
  rintro σ' r' ⟨R',hf,hs,hseg,hsp'⟩
  refine IEnds.setLP (IPR.var R') (by simp only [Expr.cost]; omega) fun σ8 a8 o8 n8 =>
    ⟨a8,fun y hy => by rw [n8,hf y hy],hs,by rw [n8]; exact hseg,hsp'⟩

end Emit

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the room of the label table
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The label table and the `emod` scratch above it fit in the need's cells. -/
theorem l2wl_room {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr₀ fr srt xi d : ℕ}
    (hIn : InputFacts x hp lim source mem live fr₀)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    (l2wpCfgOf x hp fr srt xi).EL+(Nat.log 2 (x.U+1)+2)+6 ≤ fr+(l2wpNeed (foldedScratchOracleTask.pars x)).cells := by
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨hMid,hWM,hMW,-,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hIn.guard.2
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hcl : (l2wpNeed (foldedScratchOracleTask.pars x)).cells = 2^24*(x.n+1)^4+x.U+2 := rfl
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  have hlogU : Nat.log 2 (x.U+1) ≤ x.U := by
    have := Nat.log_lt_self 2 (show x.U+1 ≠ 0 by omega); omega
  have hlogn : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have hE : (l2wpCfgOf x hp fr srt xi).EL =
      fr+(pcW x hp+l2wpA x+(Nat.log 2 x.n+1))+9*outer x hp+3*pcW x hp+
        x.n*x.n*(4+4*outer x hp)+6+2*(x.n*x.n) := by
    simp only [L2wpCfg.EL,L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,
      L2wpCfg.A2,L2wpCfg.A1,L2wpCfg.S,l2wpCfgOf,l2wpGeoOf,hLP]
    ring
  have hm1 : 1 ≤ x.n+1 := by omega
  have hk4 : outer x hp ≤ 4*(x.n+1) := by omega
  have hcube : x.n*x.n*(4+4*outer x hp) ≤ 20*(x.n+1)^4 := by
    have h1 : x.n*x.n*(4+4*outer x hp) ≤ (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) = 4*(x.n+1)^2+16*(x.n+1)^3 := by ring
    have p2 : (x.n+1)^2 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    have p3 : (x.n+1)^3 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    omega
  have p1 : x.n+1 ≤ (x.n+1)^4 := by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ 4 by norm_num)
  have p2 : (x.n+1)^2 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hnn : x.n*x.n ≤ (x.n+1)^2 := by nlinarith
  rw [hE,hcl]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the entry
-/

private theorem el_loop_aux (n P : ℕ) (hn : 1 ≤ n) :
    n*(1+(n*(1+(P+26)+7)+1+5)+7)+1+5 ≤ n*(n*(P+40)+20) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ring_nf
  omega

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The clock of the label entry. -/
def l2wlEntryTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  2000*(pcW x hp+l2wpLP x hp+10)+x.n*(x.n*(l2wlPairTime x.U (l2wpLP x hp) (outer x hp)+40)+20)+200

set_option maxHeartbeats 8000000 in
/-- The label entry. -/
theorem l2wl_entry_iends {ps : PlanStage} {base : ℕ} {P : Program}
    (hInst : Installed P base (l2wlLib base)) {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr srt xi pr bt : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ r)
    (hRec : Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pr : ℤ),(bt : ℤ)])
    (hRecL : oracleLightDenseSpan live r 7) (hrfr : r+7 ≤ fr)
    (hS : L2WSortedAt x hp mem live srt r) (hG : L2WGammaAt x hp mem live xi r)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IEnds lim P d (l2wlEntry base) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live (l2wlEntryTime x hp)
      (fun σ' r' =>
        σ'.loc 0 = ((l2wpCfgOf x hp fr srt xi).EL : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        live ⊆ r' ∧
        Seg σ'.mem (l2wpCfgOf x hp fr srt xi).EL
          [(((l2wpCfgOf x hp fr srt xi).EL+6 : ℕ) : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),
            ((l2wpCfgOf x hp fr srt xi).E : ℤ)] ∧
        oracleLightDenseSpan r' (l2wpCfgOf x hp fr srt xi).EL 6 ∧
        (∀ q < x.n*x.n, ∀ sdd : Bool, σ'.mem ((l2wpCfgOf x hp fr srt xi).E+2*q+(if sdd then 1 else 0)) =
          (l2weLab x hp hn source q sdd : ℤ)) ∧
        ∀ q < x.n*x.n, ∀ t < 2, ((((l2wpCfgOf x hp fr srt xi).E+2*q+t : ℕ)) : ℤ) ∈ r') := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid
  obtain ⟨hF,-,-,hFree⟩ := hIn
  have hTri := hF.pre.1
  have hs1 : 1 ≤ x.s := hF.pre.2.1
  have hFit := hF.guard.2
  have hab0 := hTri.belowAB
  simp only [freeBase,descBase,powersBase,loBase] at hFree
  -- the pass context
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c0 : mem gh.stop = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 0 (by norm_num)
  have c2 : mem (gh.stop+2) = (x.ab : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 2 (by norm_num)
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by first | pos_lite | positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- the record
  have m1 : mem (r+1) = (srt : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (xi : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = (pcB x hp : ℤ) := by simpa using hRec 4 (by simp)
  have lr : ∀ i < 7, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hRecL i (by first | pos_lite | positivity) (by exact_mod_cast hi); push_cast; exact this
  obtain ⟨sl,sv,stop',sspan⟩ := hS
  obtain ⟨gv,gtop,gspan⟩ := hG
  have hab : x.ab+x.n*x.n ≤ fr := by omega
  have m5 : mem (r+5) = (pr : ℤ) := by simpa using hRec 5 (by simp)
  have m6 : mem (r+6) = (bt : ℤ) := by simpa using hRec 6 (by simp)
  have lr5 : ((r+5 : ℕ) : ℤ) ∈ live := by have := hRecL 5 (by first | pos_lite | positivity) (by norm_num); push_cast; exact this
  have lr6 : ((r+6 : ℕ) : ℤ) ∈ live := by have := hRecL 6 (by first | pos_lite | positivity) (by norm_num); push_cast; exact this
  have hroomL' := l2wl_room hn hF hOk (srt := srt) (xi := xi)
  have hroomL : (l2wpCfgOf x hp fr srt xi).EL+(Nat.log 2 (x.U+1)+2)+6 ≤ lim.space := le_trans hroomL' hOk.cells
  obtain ⟨ok,hcells⟩ := l2wp_ok (srt := srt) (xi := xi) hn hF hab (by omega) (by omega) hOk
  have hdep := hOk.depth
  have hcl := hOk.cells
  simp only [l2wpNeed] at hdep
  have hroom := ok.room
  have hsp := ok.sp
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hF.word
  set c := l2wpCfgOf x hp fr srt xi with hc
  have hpw : c.pw = fr := rfl
  have hA1 : c.A1 = c.pw+c.LP := rfl
  have hE6 : c.E = c.rc+6 := rfl
  have hrc : c.rc = c.pt+c.G.n*c.G.n*c.S := rfl
  have hptA : c.A1 ≤ c.pt := by
    simp only [L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2]; omega
  have hWc : c.G.W = pcW x hp := rfl
  have hLc : c.LP = l2wpLP x hp := rfl
  have hnc : c.G.n = x.n := rfl
  have hnnc : c.G.n*c.G.n = x.n*x.n := rfl
  have hBc : c.Bc = pcB x hp := rfl
  have hcab : c.ab = x.ab := rfl
  have hcsrt : c.srt = srt := rfl
  have hcxi : c.xi = xi := rfl
  have hkWc : c.G.k*c.G.W = outer x hp*pcW x hp := rfl
  have hn1 := ok.n1
  have hwP : ((2^c.LP : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ ok.wDiv
    have h1 := ok.side1
    exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
  -- the clock
  have hloop : l2wlLoopTime c ≤ c.G.n*(c.G.n*(l2wlPairTime c.U c.LP c.G.k+40)+20) := by
    unfold l2wlLoopTime; exact el_loop_aux _ _ hn1
  have hTe : l2wlEntryTime x hp = 2000*(pcW x hp+l2wpLP x hp+10)+
      c.G.n*(c.G.n*(l2wlPairTime c.U c.LP c.G.k+40)+20)+200 := rfl
  rw [hTe]
  unfold l2wlEntry
  have R0 : L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 3
      (frame [0,(r : ℤ),(fr : ℤ)]) := by
    intro y h1 h2; interval_cases y <;> rfl
  refine l2wp_pre_loads (c := c) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) R0 m1 m2 m3 m4 h10 c0 c2 c5 c6
    (lr 1 (by norm_num)) (lr 2 (by norm_num)) (lr 3 (by norm_num)) (lr 4 (by norm_num)) l10
    (by simpa using lc 0 (by norm_num)) (lc 2 (by norm_num)) (lc 5 (by norm_num))
    (lc 6 (by norm_num)) (by omega) (by omega) (by omega) hw (by omega) fun σ1 R1 n1 => ?_
  refine l2wp_pre_calls (l2wlLib_inst hInst) (by omega) hn hs1 hFit ok hwN R1 (by omega) fun σ2 r2 R2 n2 s2 => ?_
  refine l2wp_pre_arith (c := c) R2 rfl (by omega) hw (by omega) fun σ3 R3 n3 => ?_
  refine l2wp_powers (c := c) R3 rfl rfl (by omega) hsp hwP (by omega) fun σ4 r4 R4 hpw4 hf4 s4 => ?_
  have e4 : ∀ y < fr, σ4.mem y = mem y := fun y hy => by
    rw [hf4 y (Or.inl hy),n3,n2,n1]
  have hM : c.Mem σ4.mem r4 := by
    refine ⟨fun t ht => ⟨by rw [e4 _ (by omega)]; exact sv t ht,s4 (s2 ?_)⟩,
      fun i hi j hj => ?_,hpw4,fun q hq => s4 (s2 (hF.input_live ⟨by positivity,?_⟩))⟩
    · have := sspan t (by first | pos_lite | positivity) (by exact_mod_cast ht); push_cast; exact this
    · have hij : i*c.G.W+j < c.G.k*c.G.W := by
        have := Nat.mul_le_mul_right c.G.W (show i+1 ≤ c.G.k by omega)
        rw [Nat.succ_mul] at this; omega
      refine ⟨?_,s4 (s2 ?_)⟩
      · rw [e4 _ (by omega)]
        have := gv ⟨i,hi⟩ ⟨j,hj⟩
        simp only at this
        rw [show c.xi+i*c.G.W+j = xi+i*pcW x hp+j from rfl,this]
        show _ = (((if h : i < outer x hp ∧ j < pcW x hp then ((pcΓ x hp).2 ⟨i,h.1⟩ ⟨j,h.2⟩).val
          else 0 : ℕ)) : ℤ)
        rw [dif_pos ⟨hi,hj⟩]
      · have := gspan (i*c.G.W+j) (by first | pos_lite | positivity) (by exact_mod_cast hij)
        push_cast at this ⊢; rw [add_assoc]; exact this
    · have : x.ab+q < gh.fr₀ := by omega
      exact_mod_cast this
  have hV : ∀ q < c.G.n*c.G.n, |σ4.mem (c.ab+q)| ≤ (c.U : ℤ) := by
    intro q hq
    have hl : q < x.AB.length := by rw [hTri.lenAB]; exact hq
    rw [hcab,e4 _ (by omega),hF.kept _ (by simp only [loBase]; omega),hTri.segAB q hl]
    exact hTri.leAB _ (List.getElem_mem hl)
  refine l2wl_pairs (c := c) hInst (by omega) ok (by have h : c.U = x.U := rfl; rw [h]; omega) R4 hM hV (by omega)
    fun σ5 r5 R5 hf5 s5 hrows hlv => ?_
  have rg : ∀ (σ' : State), L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x)
      (Nat.log 2 x.n+1)) 34 σ'.loc → ∀ (y w : ℕ), 1 ≤ y → y < 34 →
      (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)).getD y 0 = w →
      σ'.loc y = (w : ℤ) := fun σ' R y w h1 h2 h => by rw [R y h1 h2,h]
  have hfA : fr ≤ c.A1 := by omega
  have hEL : c.EL = c.E+2*(c.G.n*c.G.n) := rfl
  have g5 : ∀ y < fr, σ5.mem y = mem y := fun y hy => by rw [hf5 y (by omega),e4 y hy]
  have mp5 : σ5.mem (r+5) = (pr : ℤ) := by rw [g5 _ (by omega)]; exact m5
  have mp6 : σ5.mem (r+6) = (bt : ℤ) := by rw [g5 _ (by omega)]; exact m6
  have hr1 : IPR lim σ5 r5 (v 1) (r : ℤ) := R5.ipr 1 (by decide) (by decide) (w := r) rfl
  refine IEnds.setI (IPR.load (IPR.addN hr1 (IPR.const (hw 5 (by omega))) (hw _ (by omega)))
    (by omega) mp5 (s5 (s4 (s2 lr5)))) (by simp only [Expr.cost]; omega) fun σ6 a6 o6 n6 => ?_
  have R6 : L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 34
      σ6.loc := fun y h1 h2 => by rw [o6 y (by omega)]; exact R5 y h1 h2
  refine IEnds.setI (IPR.load (IPR.addN (R6.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega) (w := (bt : ℤ)) (by rw [n6]; exact mp6)
    (s5 (s4 (s2 lr6)))) (by simp only [Expr.cost]; omega) fun σ7 a7 o7 n7 => ?_
  have R7 : L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 34
      σ7.loc := fun y h1 h2 => by rw [o7 y (by omega)]; exact R6 y h1 h2
  refine IEnds.setI (IPR.addN (R7.ipr 33 (by decide) (by decide) (w := c.E) rfl)
    (IPR.mulN (IPR.const (n := 2) (hw 2 (by omega))) (R7.ipr 31 (by decide) (by decide)
      (w := c.G.n*c.G.n) rfl) (hw _ (by omega))) (hw _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ8 a8 o8 n8 => ?_
  have hm8 : σ8.mem = σ5.mem := by rw [n8,n7,n6]
  refine (l2wl_emit (σ := σ8) (R := c.EL) (pr := pr) (bt := bt) (lay := gh.lay) (B := pcB x hp)
    (E := c.E) a8 (by rw [o8 38 (by omega),o7 38 (by omega)]; exact a6)
    (by rw [o8 39 (by omega)]; exact a7)
    (by rw [o8 3 (by omega),o7 3 (by omega),o6 3 (by omega)]; exact rg σ5 R5 3 gh.lay (by omega) (by omega) rfl)
    (by rw [o8 7 (by omega),o7 7 (by omega),o6 7 (by omega)]; exact rg σ5 R5 7 (pcB x hp) (by omega) (by omega) rfl)
    (by rw [o8 33 (by omega),o7 33 (by omega),o6 33 (by omega)]; exact rg σ5 R5 33 c.E (by omega) (by omega) rfl)
    (by omega) hsp).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨a',f',s',seg',sp'⟩
  refine ⟨a',fun z hz => by rw [f' z (by omega),hm8,g5 z hz],fun z hz => s' (s5 (s4 (s2 hz))),seg',sp',
    fun q hq sdd => ?_,fun q hq t ht => s' (hlv q hq t ht)⟩
  · have hq2 : q < c.G.n*c.G.n := hq
    have hy : c.E+2*q+(if sdd then 1 else 0) < c.EL := by cases sdd <;> simp <;> omega
    rw [f' _ hy,hm8]
    have h1 := hrows q hq2 sdd
    have hsn : l2wpSn sdd = (if sdd then 1 else 0) := by cases sdd <;> rfl
    rw [hsn] at h1
    rw [h1]
    have hq' : x.ab+q < loBase x gh.fr₀ := by simp only [loBase]; omega
    have hsrc : σ4.mem (c.ab+q) = source (x.ab+q) := by
      rw [hcab,e4 _ (by omega),hF.kept _ hq']
    rw [hsrc,l2wl_labMath x hp hn source hq sdd]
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
# L2 emit, labels: the wrapper body and library

The wrapper (frame `[0,r,fr]`, `r` the banked record `[fr, pr, bt, lay, B]`) runs the prelude at
`e = fr`, copies the plan header and the job table above its scratch (so the plan record of the
labeled stage is fresh), writes the label entry's record, runs the entry and fixes the first
word of the new plan header to the new record.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The wrapper body: registers `3 pr, 4 lay, 5 B, 6 bt, 7 pg, 8 f, 9 xi, 10 srt, 11 tab, 12 nD,
13 h, 14 t', 15 fr1, 16 ret`. -/
def l2wlWrapBody (pQ pC pE : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 4)) ;;
  .set 6 (M (v 1 +' k 2)) ;;
  .call pQ [v 4,v 2] 7 ;;
  .set 8 (M (v 7)) ;; .set 9 (M (v 7 +' k 2)) ;; .set 10 (M (v 7 +' k 3)) ;;
  .set 11 (M (v 3 +' k 1)) ;; .set 12 (M (v 3 +' k 2)) ;;
  .set 13 (v 8 +' k 7) ;; .set 14 (v 8 +' k 12) ;; .set 15 (v 14 +' k 8 *' v 12) ;;
  .call pC [v 3,v 13,k 5] 16 ;;
  .store (v 13 +' k 1) (v 14) ;;
  .call pC [v 11,v 14,k 8 *' v 12] 16 ;;
  .store (v 8) (v 15) ;; .store (v 8 +' k 1) (v 10) ;; .store (v 8 +' k 2) (v 9) ;;
  .store (v 8 +' k 3) (v 4) ;; .store (v 8 +' k 4) (v 5) ;; .store (v 8 +' k 5) (v 13) ;;
  .store (v 8 +' k 6) (v 6) ;;
  .call pE [k 0,v 8,v 15] 16 ;;
  .store (v 13) (v 16) ;;
  .set 0 (v 16)

def l2wlWLib {ps : PlanStage} (Q : L2WBVPre ps) (base : ℕ) : Program :=
  [l2wlWrapBody (base+2+Q.entry) (base+1) (base+2+(Q.lib (base+2)).length+14),copyBody] ++
    Q.lib (base+2) ++ l2wlLib (base+2+(Q.lib (base+2)).length)

theorem l2wlWLib_installed {ps : PlanStage} (Q : L2WBVPre ps) {P : Program} {base : ℕ}
    (h : Installed P base (l2wlWLib Q base)) :
    P[base+0]? = some (l2wlWrapBody (base+2+Q.entry) (base+1)
      (base+2+(Q.lib (base+2)).length+14)) ∧
    P[base+1]? = some copyBody ∧ Installed P (base+2) (Q.lib (base+2)) ∧
    Installed P (base+2+(Q.lib (base+2)).length) (l2wlLib (base+2+(Q.lib (base+2)).length)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h 0 (by simp [l2wlWLib])]; simp [l2wlWLib]
  · rw [h 1 (by simp [l2wlWLib])]; simp [l2wlWLib]
  · intro i hi
    have := h (2+i) (by simp [l2wlWLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wlWLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 2+i-(0+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (2+(Q.lib (base+2)).length+i) (by simp [l2wlWLib]; omega)
    rw [show base+(2+(Q.lib (base+2)).length+i) = base+2+(Q.lib (base+2)).length+i by omega] at this
    rw [this,l2wlWLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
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
# L2 emit, labels: the wrapper (IEnds)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The result of the wrapper: the fresh plan copy, the labels and the record. -/
def L2wlWrapPost (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (lay bt fr nD tab : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (f srt xi : ℕ) (σ' : State)
    (r' : Set ℤ) : Prop :=
  let c := l2wpCfgOf x hp (f+12+8*nD) srt xi
  σ'.loc 0 = (c.EL : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧ live ⊆ r' ∧
  Seg σ'.mem c.EL [((c.EL+6 : ℕ) : ℤ),((f+7 : ℕ) : ℤ),(bt : ℤ),(lay : ℤ),(pcB x hp : ℤ),(c.E : ℤ)] ∧
  oracleLightDenseSpan r' c.EL 6 ∧
  (∀ q < x.n*x.n, ∀ sdd : Bool, σ'.mem (c.E+2*q+(if sdd then 1 else 0)) =
    (l2weLab x hp hn source q sdd : ℤ)) ∧
  (∀ q < x.n*x.n, ∀ t < 2, ((c.E+2*q+t : ℕ) : ℤ) ∈ r') ∧
  Seg σ'.mem (f+7) [(c.EL : ℤ),((f+12 : ℕ) : ℤ),(nD : ℤ),(lay : ℤ),(pcB x hp : ℤ)] ∧
  (∀ i < 8*nD, σ'.mem (f+12+i) = mem (tab+i)) ∧
  oracleLightDenseSpan r' ((f+7 : ℕ) : ℤ) 5 ∧ oracleLightDenseSpan r' ((f+12 : ℕ) : ℤ) (8*nD) ∧
  f+12+8*nD ≤ c.EL

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the depth-first subset visitor (native)

`l2weaDfsBody p` (procedure number `p`, recursive), frame `[lo, m, f, c, A, W]`: writes
`l2weaDfs W act lo m f` at `c` (`act y = μ(A+y)`, a `0/1` table of `W` cells) and returns the
next free cell. Register `6` is the first element `x`.

```
if m = 0 then  M(c) := f ; return c+1
else  x := lo
      while x+m < W+1:  c := p(x+1, m-1, f·M(A+x), c, A, W) ; x := x+1
      return c
```
The time is `l2weaTime 12 16 29 (W-lo) m` (`O(C(W-lo+1, m))` by `l2weaTime_le`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The visitor body. -/
def l2weaDfsBody (p : ℕ) : Stmt :=
  .ite (v 1 =' k 0)
    (.store (v 3) (v 2) ;; .set 0 (v 3 +' k 1))
    (.set 6 (v 0) ;;
      .while (v 6 +' v 1 <' v 5 +' k 1)
        (.call p [v 6 +' k 1,v 1 -' k 1,v 2 *' M (v 4 +' v 6),v 3,v 4,v 5] 3 ;;
          .set 6 (v 6 +' k 1)) ;;
      .set 0 (v 3))

/-- The time of the visitor. -/
abbrev l2weaDfsTime (N m : ℕ) : ℕ := l2weaTime 12 16 29 N m


section

variable {lim : Limits} {P : Program}

theorem ESR.ltC {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

theorem ESR.eqC {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a =' b) ∧ (Cond.Holds σ (a =' b) ↔ za = zb) ∧
      OracleNativeConditionReads σ r (a =' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- The prefix of the first `i` children. -/
abbrev l2weaPre (W : ℕ) (act : ℕ → ℤ) (lo m : ℕ) (f : ℤ) (i : ℕ) : List ℤ :=
  (List.range i).flatMap fun i' => l2weaDfs W act (lo+i'+1) m (f*act (lo+i'))

theorem l2weaPre_succ (W : ℕ) (act : ℕ → ℤ) (lo m : ℕ) (f : ℤ) (i : ℕ) :
    l2weaPre W act lo m f (i+1) = l2weaPre W act lo m f i ++ l2weaDfs W act (lo+i+1) m (f*act (lo+i)) := by
  simp [l2weaPre, List.range_succ, List.flatMap_append]

theorem l2weaPre_length_le (W : ℕ) (act : ℕ → ℤ) (lo m : ℕ) (f : ℤ) {i j : ℕ} (hij : i ≤ j) :
    (l2weaPre W act lo m f i).length ≤ (l2weaPre W act lo m f j).length := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h|h
    · rw [l2weaPre_succ, List.length_append]; have := ih (by omega); omega
    · rw [h]

set_option maxHeartbeats 16000000 in
/-- (visitor) The run of the depth-first visitor. -/
theorem l2weaDfs_imeets {p W A : ℕ} {act : ℕ → ℤ} (hP : P[p]? = some (l2weaDfsBody p))
    (hact01 : ∀ y, act y = 0 ∨ act y = 1) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hAsp : A+W ≤ lim.space) (m : ℕ) :
    ∀ (lo : ℕ) (f : ℤ) (c : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (d : ℕ),
      (f = 0 ∨ f = 1) → lo ≤ W → ((W+m+2 : ℕ) : ℤ) ≤ lim.word → d+m ≤ lim.depth →
      c+(W-lo).choose m ≤ lim.space → (c+(W-lo).choose m ≤ A ∨ A+W ≤ c) →
      (0 < m → ∀ y < W, μ (A+y) = act y ∧ ((A+y : ℕ) : ℤ) ∈ r) →
      IMeets lim P p d [(lo : ℤ),(m : ℤ),f,(c : ℤ),(A : ℤ),(W : ℤ)] μ r (l2weaDfsTime (W-lo) m)
        (fun ret μ' r' => ret = ((c+(W-lo).choose m : ℕ) : ℤ) ∧
          (∀ q (h : q < (l2weaDfs W act lo m f).length), μ' (c+q) = (l2weaDfs W act lo m f)[q]) ∧
          (∀ z, (z < c ∨ c+(W-lo).choose m ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
          ∀ q < (W-lo).choose m, ((c+q : ℕ) : ℤ) ∈ r') := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  induction m with
  | zero =>
    intro lo f c μ r d hf hlo hw hd hcsp hsep hA
    refine IMeets.of_body hP ?_
    have h1 : ESR lim ⟨frame [(lo : ℤ),((0 : ℕ) : ℤ),f,(c : ℤ),(A : ℤ),(W : ℤ)],μ⟩ r (v 1) 0 :=
      ESR.var (by simp [frame])
    obtain ⟨c1,c2,c3⟩ := ESR.eqC h1 (ESR.const (n := 0) (by omega))
    simp only [Nat.choose_zero_right] at hcsp ⊢
    refine IEnds.ite c1 c3 (fun _ => ?_) (fun h => absurd (c2.mpr (by simp)) h)
      (by simp [Cond.cost,Expr.cost,l2weaDfsTime,l2weaTime])
    have hf1 : |f| ≤ lim.word := by rcases hf with rfl|rfl <;> simp <;> omega
    refine IEnds.storeThen c f trivial (by simp [Expr.val,frame]) (by simp [Expr.Safe]) (by simp [Expr.val,frame])
      (by omega) trivial trivial (by simp [Cond.cost,Expr.cost,l2weaDfsTime,l2weaTime]) ?_
    refine IEnds.set ⟨trivial,by simp [Expr.Safe]; omega,?_⟩ ⟨trivial,trivial⟩
      (by simp [Cond.cost,Expr.cost,l2weaTime]) ⟨?_,?_,?_,Set.subset_insert _ _,?_⟩
    · simp only [Expr.val,Op.eval,frame]; simp
      rw [abs_of_nonneg (by omega)]; exact hspw (c+1) (by omega)
    · simp [Expr.val,Op.eval,frame]
    · intro q hq
      simp only [l2weaDfs, List.length_singleton] at hq
      obtain rfl : q = 0 := by omega
      simp [l2weaDfs]
    · intro z hz
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
    · intro q hq
      obtain rfl : q = 0 := by omega
      simp
  | succ m ih =>
    intro lo f c μ r d hf hlo hw hd hcsp hsep hA
    refine IMeets.of_body hP ?_
    set l := [(lo : ℤ),((m+1 : ℕ) : ℤ),f,(c : ℤ),(A : ℤ),(W : ℤ)] with hl
    have h1 : ESR lim ⟨frame l,μ⟩ r (v 1) ((m+1 : ℕ) : ℤ) := ESR.var (by simp [frame,hl])
    obtain ⟨c1,c2,c3⟩ := ESR.eqC h1 (ESR.const (n := 0) (by omega))
    -- the loop data
    set n := W-m-lo with hn
    set g : ℕ → List ℤ := fun i' => l2weaDfs W act (lo+i'+1) m (f*act (lo+i')) with hg
    set len := (W-lo).choose (m+1) with hlen
    have hfull : l2weaPre W act lo m f n = l2weaDfs W act lo (m+1) f := rfl
    have hlenfull : (l2weaPre W act lo m f n).length = len := by
      rw [hfull, l2weaDfs_length]
    have hTime : l2weaDfsTime (W-lo) (m+1) =
        16+∑ i ∈ Finset.range n, (29+l2weaDfsTime (W-(lo+i+1)) m) := by
      simp only [l2weaDfsTime, l2weaTime]
      rw [show W-lo-m = n by omega]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [show W-lo-i-1 = W-(lo+i+1) by omega]
    rw [hTime]
    refine IEnds.ite c1 c3 (fun h => absurd (c2.mp h) (by push_cast; omega)) (fun _ => ?_)
      (by simp only [Cond.cost,Expr.cost]; omega)
    refine IEnds.setThen (lo : ℤ) trivial (by simp [Expr.val,frame,hl]) trivial
      (by simp only [Cond.cost,Expr.cost]; omega) ?_
    -- the invariant
    let σ₀ : State := { (⟨frame l,μ⟩ : State) with loc := Function.update (frame l) 6 (lo : ℤ) }
    let I : ℕ → State → Set ℤ → Prop := fun i σ r' =>
      (∀ y, y ≠ 3 → y ≠ 6 → σ.loc y = σ₀.loc y) ∧
      σ.loc 3 = ((c+(l2weaPre W act lo m f i).length : ℕ) : ℤ) ∧ σ.loc 6 = ((lo+i : ℕ) : ℤ) ∧
      r ⊆ r' ∧
      (∀ q (h : q < (l2weaPre W act lo m f i).length),
        σ.mem (c+q) = (l2weaPre W act lo m f i)[q] ∧ ((c+q : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < c ∨ c+(l2weaPre W act lo m f i).length ≤ z) → σ.mem z = μ z)
    have s0 : ∀ y, σ₀.loc y = (frame l) y ∨ y = 6 := by
      intro y; by_cases hy : y = 6 <;> simp [σ₀,Function.update_apply,hy]
    have l0 : σ₀.loc 0 = lo := by simp [σ₀,Function.update_apply,frame,hl]
    have l1 : σ₀.loc 1 = ((m+1 : ℕ) : ℤ) := by simp [σ₀,Function.update_apply,frame,hl]
    have l2 : σ₀.loc 2 = f := by simp [σ₀,Function.update_apply,frame,hl]
    have l4 : σ₀.loc 4 = A := by simp [σ₀,Function.update_apply,frame,hl]
    have l5 : σ₀.loc 5 = W := by simp [σ₀,Function.update_apply,frame,hl]
    have hcc : (v 6 +' v 1 <' v 5 +' k 1).cost = 7 := by simp [Cond.cost,Expr.cost]
    have hsrc : ∀ y < W, μ (A+y) = act y ∧ ((A+y : ℕ) : ℤ) ∈ r := hA (by omega)
    refine IEnds.seq (Q₁ := I n) ((∑ i ∈ Finset.range n, (29+l2weaDfsTime (W-(lo+i+1)) m))+8) ?_ ?_
      (by simp only [Cond.cost,Expr.cost]; omega)
    · have hW := IEnds.whileVar (lim := lim) (P := P) (d := d) (c := v 6 +' v 1 <' v 5 +' k 1)
        (s := .call p [v 6 +' k 1,v 1 -' k 1,v 2 *' M (v 4 +' v 6),v 3,v 4,v 5] 3 ;; .set 6 (v 6 +' k 1))
        (Q := I n) (σ := σ₀) (r := r) I n (fun i => 21+l2weaDfsTime (W-(lo+i+1)) m) ?_ ?_ ?_
      · refine hW.mono ?_ (fun _ _ h => h)
        rw [hcc]
        have : ∑ i ∈ Finset.range n, (7+1+(21+l2weaDfsTime (W-(lo+i+1)) m)) =
            ∑ i ∈ Finset.range n, (29+l2weaDfsTime (W-(lo+i+1)) m) :=
          Finset.sum_congr rfl fun i _ => by omega
        omega
      · refine ⟨fun y _ _ => rfl,by simp [σ₀,Function.update_apply,frame,hl],
          by simp [σ₀,Function.update_apply],le_rfl,fun q h => absurd h (by simp),fun z _ => rfl⟩
      · rintro i σ r' hi ⟨iy,i3,i6,ir,iw,io⟩
        have g0 : σ.loc 0 = lo := by rw [iy 0 (by omega) (by omega),l0]
        have g1 : σ.loc 1 = ((m+1 : ℕ) : ℤ) := by rw [iy 1 (by omega) (by omega),l1]
        have g2 : σ.loc 2 = f := by rw [iy 2 (by omega) (by omega),l2]
        have g4 : σ.loc 4 = A := by rw [iy 4 (by omega) (by omega),l4]
        have g5 : σ.loc 5 = W := by rw [iy 5 (by omega) (by omega),l5]
        have hPi := l2weaPre_length_le W act lo m f (show i+1 ≤ n by omega)
        rw [hlenfull,l2weaPre_succ,List.length_append] at hPi
        have hcl : (l2weaDfs W act (lo+i+1) m (f*act (lo+i))).length = (W-(lo+i+1)).choose m :=
          l2weaDfs_length _ _ _ _ _
        set P0 := (l2weaPre W act lo m f i).length with hP0
        have hx : lo+i < W := by omega
        have hcond := ESR.ltC (r := r')
          (ESR.addN (lim := lim) (ESR.var i6) (ESR.var g1) (le_trans (by push_cast; omega) hw))
          (ESR.addN (lim := lim) (ESR.var g5) (ESR.const (n := 1) (le_trans (by push_cast; omega) hw))
            (le_trans (by push_cast; omega) hw))
        refine ⟨hcond.1,hcond.2.1.mpr (by push_cast; omega),hcond.2.2,?_⟩
        -- the act cell
        have hAx : σ.mem (A+(lo+i)) = act (lo+i) := by
          rw [io _ (by omega)]; exact (hsrc (lo+i) hx).1
        have hAl : ((A+(lo+i) : ℕ) : ℤ) ∈ r' := ir (hsrc (lo+i) hx).2
        have hf' : f*act (lo+i) = 0 ∨ f*act (lo+i) = 1 := by
          rcases hf with rfl|rfl <;> rcases hact01 (lo+i) with h|h <;> simp [h]
        have hargs : List.Forall₂ (ESR lim σ r') [v 6 +' k 1,v 1 -' k 1,v 2 *' M (v 4 +' v 6),v 3,v 4,v 5]
            [((lo+i+1 : ℕ) : ℤ),((m : ℕ) : ℤ),f*act (lo+i),((c+P0 : ℕ) : ℤ),(A : ℤ),(W : ℤ)] := by
          refine .cons (ESR.addN (ESR.var i6) (ESR.const (n := 1) (le_trans (by push_cast; omega) hw))
            (le_trans (by push_cast; omega) hw)) (.cons ?_ (.cons ?_ (.cons (ESR.var i3)
            (.cons (ESR.var g4) (.cons (ESR.var g5) .nil)))))
          · have := ESR.subN (lim := lim) (r := r') (ESR.var g1) (ESR.const (n := 1) (le_trans (by push_cast; omega) hw))
              (by omega) (le_trans (by push_cast; omega) hw)
            simpa using this
          · refine ESR.mul (ESR.var g2) (ESR.load (ESR.addN (ESR.var g4) (ESR.var i6) (hspw _ (by omega)))
              (by omega) hAx hAl) ?_
            rcases hf' with h|h <;> rw [h] <;> simp <;> omega
        obtain ⟨ha1,ha2,ha3⟩ := ESR.args hargs
        have hcall := ih (lo+i+1) (f*act (lo+i)) (c+P0) σ.mem r' (d+1) hf' (by omega)
          (le_trans (by push_cast; omega) hw) (by omega) (by omega) (by omega)
          (fun _ y hy => ⟨by rw [io _ (by omega)]; exact (hsrc y hy).1,ir (hsrc y hy).2⟩)
        refine IEnds.callThen hcall ha1 ha2 ha3 (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
        rintro ret μ' r'' ⟨hret,hwr,hout,hsub,hlive⟩
        refine IEnds.set ⟨trivial,by simp [Expr.Safe]; omega,?_⟩ ⟨trivial,trivial⟩
          (by simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ⟨?_,?_,?_,ir.trans hsub,?_,?_⟩
        · simp only [Expr.val,Op.eval,Function.update_apply]
          simp only [show (6 : ℕ) ≠ 3 by omega,if_false,i6]
          rw [abs_of_nonneg (by omega)]
          exact le_trans (by push_cast; omega) hw
        · intro y h1 h2
          simp only [Function.update_apply,h1,h2,if_false]
          exact iy y h1 h2
        · simp only [Function.update_apply,show (3 : ℕ) ≠ 6 by omega,if_false,if_true,hret]
          rw [l2weaPre_succ,List.length_append,hcl]; push_cast; ring
        · simp only [Expr.val,Op.eval,Function.update_apply,if_true,
            show (6 : ℕ) ≠ 3 by omega,if_false,i6]
          push_cast; ring
        · intro q hq
          have hq2 : q < (l2weaPre W act lo m f i ++ l2weaDfs W act (lo+i+1) m (f*act (lo+i))).length := by
            rw [← l2weaPre_succ]; exact hq
          have e : (l2weaPre W act lo m f (i+1))[q] =
              (l2weaPre W act lo m f i ++ l2weaDfs W act (lo+i+1) m (f*act (lo+i)))[q] := by
            simp only [l2weaPre_succ]
          rw [e]
          show μ' (c+q) = _ ∧ _
          rw [List.length_append] at hq2
          by_cases hq0 : q < P0
          · rw [List.getElem_append_left hq0]
            refine ⟨?_,hsub (iw q hq0).2⟩
            rw [hout _ (by omega)]; exact (iw q hq0).1
          · rw [List.getElem_append_right (by omega)]
            have hq' : q-P0 < (l2weaDfs W act (lo+i+1) m (f*act (lo+i))).length := by omega
            have := hwr (q-P0) hq'
            rw [show c+P0+(q-P0) = c+q by omega] at this
            refine ⟨this,?_⟩
            have := hlive (q-P0) (by omega)
            rw [show c+P0+(q-P0) = c+q by omega] at this
            exact this
        · intro z hz
          rw [l2weaPre_succ,List.length_append] at hz
          show μ' z = μ z
          rw [hout z (by omega)]
          exact io z (by omega)
      · rintro σ r' ⟨iy,i3,i6,ir,iw,io⟩
        have g1 : σ.loc 1 = ((m+1 : ℕ) : ℤ) := by rw [iy 1 (by omega) (by omega),l1]
        have g5 : σ.loc 5 = W := by rw [iy 5 (by omega) (by omega),l5]
        have hcond := ESR.ltC (r := r')
          (ESR.addN (lim := lim) (ESR.var i6) (ESR.var g1) (le_trans (by push_cast; omega) hw))
          (ESR.addN (lim := lim) (ESR.var g5) (ESR.const (n := 1) (le_trans (by push_cast; omega) hw))
            (le_trans (by push_cast; omega) hw))
        refine ⟨hcond.1,fun h => ?_,hcond.2.2,iy,i3,i6,ir,iw,io⟩
        have := hcond.2.1.mp h
        push_cast at this; omega
    · rintro σ r' ⟨iy,i3,i6,ir,iw,io⟩
      refine IEnds.set trivial trivial (by simp only [Cond.cost,Expr.cost]; omega) ⟨?_,?_,?_,ir,?_⟩
      · simp only [Expr.val,i3,hlenfull,Function.update_self]
      · intro q hq
        simp only [hfull] at iw
        exact (iw q hq).1
      · intro z hz
        exact io z (by rw [hlenfull]; exact hz)
      · intro q hq
        exact (iw q (by rw [hlenfull]; exact hq)).2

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
# L2 emit, A panels: the entries from the label code (pure)

For a slot `(a, 0)` of a good plan, the selector entry `l2wAEntry J a c` (`c < l2wInner`) is the
`c`-th value of the row list `l2weaRow W cap act`: the depth-first visits of sizes `0 … cap`
(`l2weaDfs`) over the window positions, with the `0/1` activity `act t = l2weaActOf …` read from
the base-4 label code `l2weLab rows[a] side` at site `(start+t) mod k` of the group's axis.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Finset

noncomputable section

/-! ## Base-4 digits -/

theorem l2wea_digit_sum (d : ℕ → ℕ) (hd : ∀ i, d i < 4) (j : ℕ) :
    ∀ n, j < n → (∑ i ∈ range n, d i*4^i)/4^j%4 = d j := by
  induction j generalizing d with
  | zero =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have : ∑ i ∈ range n, d (i+1)*4^(i+1) = 4*∑ i ∈ range n, d (i+1)*4^i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; have := hd 0; omega
  | succ j ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
    rw [sum_range_succ']
    have : ∑ i ∈ range n, d (i+1)*4^(i+1) = 4*∑ i ∈ range n, d (i+1)*4^i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, pow_succ, mul_comm (4^j) 4, ← Nat.div_div_eq_div_mul]
    have h4 : (4*∑ i ∈ range n, d (i+1)*4^i+d 0*4^0)/4 = ∑ i ∈ range n, d (i+1)*4^i := by
      rw [pow_zero, mul_one, Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt (hd 0), zero_add]
    rw [h4]
    exact ih (fun i => d (i+1)) (fun i => hd _) n (by omega)

/-- The digit of a key at a site. -/
def l2weaDig {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) (u : Fin k ⊕ Fin k) : ℕ :=
  (if (key u).1 then 1 else 0)+(if (key u).2 then 2 else 0)

theorem l2wKeyCode_digit {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) (u : Fin k ⊕ Fin k) :
    l2wKeyCode key/4^(finSumFinEquiv u).val%4 = l2weaDig key u := by
  let d : ℕ → ℕ := fun i => if h : i < k+k then l2weaDig key (finSumFinEquiv.symm ⟨i,h⟩) else 0
  have hd : ∀ i, d i < 4 := by
    intro i; simp only [d]; split_ifs
    · unfold l2weaDig; split_ifs <;> omega
    · omega
  have hcode : l2wKeyCode key = ∑ i ∈ range (k+k), d i*4^i := by
    unfold l2wKeyCode
    rw [← Fin.sum_univ_eq_sum_range (fun i => d i*4^i)]
    refine sum_congr rfl fun i _ => ?_
    simp only [d, dif_pos i.isLt, l2weaDig]
  rw [hcode, l2wea_digit_sum d hd _ _ (finSumFinEquiv u).isLt]
  simp only [d, dif_pos (finSumFinEquiv u).isLt, Fin.eta, Equiv.symm_apply_apply]

/-! ## The activity of a window position -/

/-- The `0/1` activity of window position `t` (site `(st+t) mod k` of the axis `opp`) for the
label code `code`: `!sign` on the left axis, the pair bit on the right one. -/
def l2weaActOf (k code : ℕ) (opp : Bool) (st t : ℕ) : ℤ :=
  if opp then (if code/4^(k+(st+t)%k)%4%2 = 1 then 1 else 0)
  else (if code/4^((st+t)%k)%4 < 2 then 1 else 0)

theorem l2weaActOf_01 (k code : ℕ) (opp : Bool) (st t : ℕ) :
    l2weaActOf k code opp st t = 0 ∨ l2weaActOf k code opp st t = 1 := by
  unfold l2weaActOf; split_ifs <;> simp

/-- The row values of an A panel row: the visits of sizes `0 … cap`. -/
def l2weaRow (W cap : ℕ) (act : ℕ → ℤ) : List ℤ :=
  (List.range (cap+1)).flatMap fun j => l2weaDfs W act 0 j 1

theorem l2weaRow_length (W cap : ℕ) (act : ℕ → ℤ) :
    (l2weaRow W cap act).length = ∑ j : Fin (cap+1), W.choose j.val := by
  unfold l2weaRow
  rw [l2wea_flatMap_length, ← Fin.sum_univ_eq_sum_range (fun j => (l2weaDfs W act 0 j 1).length)]
  exact sum_congr rfl fun j _ => by rw [l2weaDfs_length, Nat.sub_zero]

theorem l2wea_flatMap_getElem {α : Type*} (B : ℕ → List α) (n j : ℕ) (hj : j < n) (t : ℕ)
    (ht : t < (B j).length) :
    ∃ h : (∑ i ∈ range j, (B i).length)+t < ((List.range n).flatMap B).length,
      ((List.range n).flatMap B)[(∑ i ∈ range j, (B i).length)+t] = (B j)[t] := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl : ((List.range n).flatMap B).length = ∑ i ∈ range n, (B i).length :=
      l2wea_flatMap_length n B
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · obtain ⟨h, he⟩ := ih hj
      refine ⟨by rw [List.range_succ, List.flatMap_append, List.length_append]; omega, ?_⟩
      simp only [List.range_succ, List.flatMap_append]
      rw [List.getElem_append_left h]; exact he
    · refine ⟨by rw [List.range_succ, List.flatMap_append, List.length_append, hl]; simp; omega, ?_⟩
      simp only [List.range_succ, List.flatMap_append]
      rw [List.getElem_append_right (by omega)]
      simp [hl]

/-! ## The entry -/

section Entry

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wea_headD3 (l : List (ℕ × ℕ × ℕ)) (h : 0 < l.length) : l.headD (0,0,0) = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => simp

theorem l2wea_labelsOf_of [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) (ρ : L2Req x hp plan)
    (h : ρ.1 = l2wReqOf x hp plan g row col) :
    l2wLabelsOf x hp hn source plan g row col = l2Labels x hp hn source plan ρ := by
  have hd : l2wDec x hp plan g row col = some ρ := by
    unfold l2wDec
    dsimp only
    rw [dif_pos (by rw [← h]; exact ρ.2)]
    exact congrArg some (Subtype.ext h.symm)
  simp only [l2wLabelsOf, hd]
  rfl

theorem l2wea_prod01 (act : ℕ → ℤ) (h01 : ∀ y, act y = 0 ∨ act y = 1) (s : List ℕ) :
    (s.map act).prod = if ∀ y ∈ s, act y = 1 then 1 else 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    rcases h01 a with h|h <;> simp [h]

/-- The activity of a window position is the mixed activity of its site. -/
theorem l2wea_act_iff {k : ℕ} [NeZero k] (labels : Fin k ⊕ Fin k → Bool × Bool) (opp : Bool)
    (st : ℕ) (t : ℕ) (idx : Fin k) (hidx : idx.val = (st+t)%k) :
    l2weaActOf k (l2wKeyCode labels) opp st t = 1 ↔
      lowWindowMixedActive labels (selectorLowCyclicAxis opp idx) = true := by
  cases opp
  · have hd := l2wKeyCode_digit labels (.inl idx)
    rw [finSumFinEquiv_apply_left, Fin.val_castAdd, hidx] at hd
    simp only [l2weaActOf, hd, selectorLowCyclicAxis, lowWindowMixedActive, l2weaDig,
      Bool.false_eq_true, if_false]
    cases (labels (.inl idx)).1 <;> cases (labels (.inl idx)).2 <;> simp
  · have hd := l2wKeyCode_digit labels (.inr idx)
    rw [finSumFinEquiv_apply_right, Fin.val_natAdd, hidx] at hd
    simp only [l2weaActOf, hd, selectorLowCyclicAxis, lowWindowMixedActive, l2weaDig, if_true]
    cases (labels (.inr idx)).1 <;> cases (labels (.inr idx)).2 <;> simp

theorem l2wea_getElem_congr {α : Type*} (L : List α) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (h : i = j) : L[i] = L[j] := by subst h; rfl

/-- The act row of entry `a` of job `J`. -/
def l2weaActRow (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (J : L2WJob (mid x hp) (outer x hp)) (a : ℕ) : ℕ → ℤ :=
  l2weaActOf (outer x hp) (l2weLab x hp hn source (J.rows.getD a 0) J.grp.side) J.grp.opp J.grp.start

theorem l2weaRow_length_inner [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (act : ℕ → ℤ) :
    (l2weaRow (l2Win x hp) (l2wCapOf x hp g.rem) act).length = l2wInner x hp hW g := by
  rw [l2weaRow_length]; rfl

/-- (entry) In a good plan, the selector entry `(a, c)` is the `c`-th row value. -/
theorem l2wea_entry [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hG : L2WPlanGood x hp hn source plan hW D)
    (j : Fin D.length) {a c : ℕ} (ha : a < D[j].rows.length) (hc : c < l2wInner x hp hW D[j].grp) :
    l2wAEntry x hp hn source plan hW D[j] a c =
      (l2weaRow (l2Win x hp) (l2wCapOf x hp D[j].grp.rem) (l2weaActRow x hp hn source D[j] a))[c]'(by
        rw [l2weaRow_length_inner hW]; exact hc) := by
  have hr0 := hG.2.2.1 j
  have hcol : 0 < D[j].cols.length := hr0.2.2.2.1
  obtain ⟨ρ,s,e1,e2,e3,-⟩ := hG.2.1 ⟨j,(⟨a,ha⟩,⟨0,hcol⟩)⟩
  set g := D[j].grp with hg
  have e1' : ρ.1 = l2wReqOf x hp plan g D[j].rows[a] D[j].cols[0] := e1
  have e2' : g = l2wGroupOf x hp hn source plan hW ρ s := e2
  have e3' : D[j].rows[a] = ρ.pair := e3
  set cap := l2wCapOf x hp g.rem
  set labels := l2wLabelsAt x hp hn source D[j].rows[a] g.side with hlabels
  have hlab : l2wLabelsOf x hp hn source plan g D[j].rows[a] (D[j].cols.headD (0,0,0)) = labels := by
    rw [l2wea_headD3 _ hcol, l2wea_labelsOf_of (hn := hn) (source := source) hW _ _ _ ρ e1',
      l2Labels_eq_at, hlabels, e3', e2']
    rfl
  set act := l2weaActRow x hp hn source D[j] a with hact
  have hact' : act = l2weaActOf (outer x hp) (l2wKeyCode labels) g.opp g.start := by
    simp only [hact, l2weaActRow, List.getD_eq_getElem _ _ ha]; rfl
  -- the graded split of `c`
  set p := (finSigmaFinEquiv.symm (⟨c,hc⟩ : Fin (∑ i : Fin (cap+1), (l2Win x hp).choose i.val)) :
    (i : Fin (cap+1)) × Fin ((l2Win x hp).choose i.val)) with hp'
  have hcS : c = (∑ i ∈ Finset.range p.1.val, (l2Win x hp).choose i)+p.2.val := by
    have h1 := finSigmaFinEquiv_apply p
    have h2 : (finSigmaFinEquiv p : ℕ) = c := by
      rw [hp']
      exact congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply
        (⟨c,hc⟩ : Fin (∑ i : Fin (cap+1), (l2Win x hp).choose i.val)))
    rw [← Fin.sum_univ_eq_sum_range (fun i => (l2Win x hp).choose i), ← h2, h1]
    rfl
  have hact01 : ∀ y, act y = 0 ∨ act y = 1 := fun y => by rw [hact']; exact l2weaActOf_01 _ _ _ _ _
  -- the right side
  have hjj := p.1.isLt
  have ht : p.2.val < (l2weaDfs (l2Win x hp) act 0 p.1.val 1).length := by
    rw [l2weaDfs_length, Nat.sub_zero]; exact p.2.isLt
  obtain ⟨hlt, he⟩ := l2wea_flatMap_getElem (fun jj => l2weaDfs (l2Win x hp) act 0 jj 1) (cap+1)
    p.1.val hjj p.2.val ht
  have hsum : ∑ i ∈ Finset.range p.1.val, (l2weaDfs (l2Win x hp) act 0 i 1).length =
      ∑ i ∈ Finset.range p.1.val, (l2Win x hp).choose i :=
    Finset.sum_congr rfl fun i _ => by rw [l2weaDfs_length, Nat.sub_zero]
  have hL : (l2weaRow (l2Win x hp) cap act)[c]'(by rw [l2weaRow_length_inner hW]; exact hc) =
      (l2weaDfs (l2Win x hp) act 0 p.1.val 1)[p.2.val] := by
    rw [← he]
    exact l2wea_getElem_congr _ _ _ (by rw [hsum, ← hcS])
  have hsl : p.2.val < (l2weaSubs (l2Win x hp) 0 p.1.val).length := by
    rw [l2weaSubs_length, Nat.sub_zero]; exact p.2.isLt
  have hR : (l2weaDfs (l2Win x hp) act 0 p.1.val 1)[p.2.val] =
      if ∀ y ∈ (l2weaSubs (l2Win x hp) 0 p.1.val)[p.2.val], act y = 1 then 1 else 0 := by
    have e := l2weaDfs_eq (l2Win x hp) act p.1.val 0 1
    rw [List.getElem_of_eq e, List.getElem_map, one_mul, l2wea_prod01 act hact01]
  rw [hL, hR]
  -- the left side
  unfold l2wAEntry
  rw [dif_pos ⟨ha,hc⟩]
  show lowWindowSelectorRow cap (Finset.univ.filter fun u : {u // l2wInside x hp hW g u} =>
      lowWindowMixedActive (l2wLabelsOf x hp hn source plan g D[j].rows[a] (D[j].cols.headD (0,0,0)))
        u.val = true) (l2wCoord x hp hW g ⟨c,hc⟩) = _
  rw [hlab]
  unfold lowWindowSelectorRow
  have hco : (l2wCoord x hp hW g ⟨c,hc⟩).val =
      (selectorSubsetPackedRoute (l2wSiteDecode hW g.opp (l2wStart x hp g)) p.1.val p.2).val := rfl
  rw [hco, selectorSubsetPackedRoute_apply]
  set E := SelectorSubset.enumerate (l2Win x hp) p.1.val p.2 with hE
  have hiff : (∀ y ∈ (l2weaSubs (l2Win x hp) 0 p.1.val)[p.2.val], act y = 1) ↔
      ∀ i : Fin p.1.val, act (ofLex E.val i).val = 1 := by
    have hlen : (l2weaSubs (l2Win x hp) 0 p.1.val)[p.2.val].length = p.1.val :=
      (l2weaSubs_mem _ _ 0 _ (List.getElem_mem _)).1
    have hco : ∀ i : Fin p.1.val, (ofLex E.val i).val =
        (l2weaSubs (l2Win x hp) 0 p.1.val)[p.2.val][i.val]'(by omega) := fun i => by
      rw [← List.getD_eq_getElem _ 0, l2weaSubs_enum p.2 i.isLt]
      simp [SelectorSubset.coords, i.isLt, hE]
    constructor
    · intro h i
      rw [hco]; exact h _ (List.getElem_mem _)
    · intro h y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := h ⟨i, by omega⟩
      rwa [hco] at this
  have hone : ∀ i : Fin p.1.val, act (ofLex E.val i).val = 1 ↔
      lowWindowMixedActive labels (l2wSiteEmbed hW g.opp (l2wStart x hp g) (ofLex E.val i)) = true :=
    fun i => by
      rw [hact']
      refine l2wea_act_iff labels g.opp g.start _ _ ?_
      simp only [selectorLowCyclicWindowIndex, l2wStart, Fin.val_add]
      exact Nat.mod_add_mod _ _ _
  by_cases h : ∀ i : Fin p.1.val, act (ofLex E.val i).val = 1
  · rw [if_pos (hiff.mpr h), if_pos]
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    have h1 := (hone i).mp (h i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg]
    intro hsub
    apply h
    intro i
    refine (hone i).mpr ?_
    have := hsub (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ i)))
    exact (Finset.mem_filter.mp this).2

end Entry

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: one panel row (native)

* `l2weaDigBody`, frame `[code, n, pw, dig]`: the `n` base-4 digits `dig[i] = code/4^i % 4`
  (top-down, by subtracting `pw[i] = 4^i`);
* `l2weaActBody`, frame `[dig, opp, st, k, W, act]`: `act[t] = l2weaActOf k code opp st t`
  (`t < W`), the site index `(st+t) mod k` kept incrementally;
* `l2weaRowBody`, frame `[cell, code, cap, opp, st, k, W, pw, dig, act]`: if `cap ≠ 0` the digits
  and the activity, then the visits of sizes `0 … cap` from `cell`; returns the next cell.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The digits body. -/
def l2weaDigBody : Stmt :=
  .set 4 (v 0) ;;
  Stmt.for 5 (v 1) (
    .set 6 (v 1 -' k 1 -' v 5) ;;
    .set 7 (k 0) ;;
    .while (M (v 2 +' v 6) <' v 4 +' k 1) (.set 4 (v 4 -' M (v 2 +' v 6)) ;; .set 7 (v 7 +' k 1)) ;;
    .store (v 3 +' v 6) (v 7)) ;;
  .set 0 (k 0)

/-- The activity body. -/
def l2weaActBody : Stmt :=
  .set 7 (v 2) ;;
  .set 9 (v 1 *' v 3) ;;
  Stmt.for 6 (v 4) (
    .set 8 (M (v 0 +' v 9 +' v 7)) ;;
    .ite (v 1 =' k 0)
      (.ite (v 8 <' k 2) (.store (v 5 +' v 6) (k 1)) (.store (v 5 +' v 6) (k 0)))
      (.ite (v 8 =' k 1) (.store (v 5 +' v 6) (k 1))
        (.ite (v 8 =' k 3) (.store (v 5 +' v 6) (k 1)) (.store (v 5 +' v 6) (k 0)))) ;;
    .set 7 (v 7 +' k 1) ;;
    .ite (v 7 =' v 3) (.set 7 (k 0)) .skip) ;;
  .set 0 (k 0)

/-- The row body. -/
def l2weaRowBody (pDig pAct pDfs : ℕ) : Stmt :=
  .ite (v 2 =' k 0) .skip
    (.call pDig [v 1,v 5 +' v 5,v 7,v 8] 10 ;;
     .call pAct [v 8,v 3,v 4,v 5,v 6,v 9] 10) ;;
  Stmt.for 11 (v 2 +' k 1) (.call pDfs [k 0,v 11,k 1,v 0,v 9,v 6] 0)

section

variable {lim : Limits} {P : Program}

/-! ## Digits -/

/-- A terminal store through `ESR` facts. -/
theorem IEnds.storeV {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (b : ℕ) (z : ℤ) (ha : ESR lim σ r a b) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨by positivity,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1]; simpa using h

/-- A set through `ESR`, generic in the next state. -/
theorem IEnds.setA {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- A terminal set through `ESR`. -/
theorem IEnds.setA' {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (by
    rw [he.2.1]; exact h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

theorem l2wea_mod_pow_succ (code i : ℕ) :
    code%4^(i+1) = code%4^i+4^i*(code/4^i%4) := Nat.mod_pow_succ

/-- The inner subtraction loop: `rem < 4·Q` leaves `rem % Q` and counts `rem / Q`. -/
theorem l2weaSub_iends {σ : State} {r : Set ℤ} {pw i rem Q : ℕ} (d : ℕ) (hQ : 0 < Q)
    (h2 : σ.loc 2 = pw) (h6 : σ.loc 6 = i) (h4 : σ.loc 4 = rem) (h7 : σ.loc 7 = 0)
    (hpw : σ.mem (pw+i) = (Q : ℤ)) (hpwl : ((pw+i : ℕ) : ℤ) ∈ r)
    (hsp : pw+i < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hrem : rem < 4*Q)
    (hw : ((4*Q : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.while (M (v 2 +' v 6) <' v 4 +' k 1) (.set 4 (v 4 -' M (v 2 +' v 6)) ;; .set 7 (v 7 +' k 1)))
      σ r 100 (fun σ' r' => σ'.loc 4 = ((rem%Q : ℕ) : ℤ) ∧ σ'.loc 7 = ((rem/Q : ℕ) : ℤ) ∧
        (∀ y, y ≠ 4 → y ≠ 7 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hq : rem/Q < 4 := by rw [Nat.div_lt_iff_lt_mul hQ]; linarith
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwz : ∀ z : ℕ, z ≤ 4*Q → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have hdm := Nat.div_add_mod rem Q
  have key := IEnds.while (lim := lim) (P := P) (d := d) (c := M (v 2 +' v 6) <' v 4 +' k 1)
    (s := .set 4 (v 4 -' M (v 2 +' v 6)) ;; .set 7 (v 7 +' k 1)) (σ := σ) (r := r)
    (Q := fun σ' r' => σ'.loc 4 = ((rem%Q : ℕ) : ℤ) ∧ σ'.loc 7 = ((rem/Q : ℕ) : ℤ) ∧
        (∀ y, y ≠ 4 → y ≠ 7 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (fun u σ' r' => σ'.loc 4 = ((rem-u*Q : ℕ) : ℤ) ∧ σ'.loc 7 = (u : ℤ) ∧
        (∀ y, y ≠ 4 → y ≠ 7 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) (rem/Q) 12
    ⟨by simp [h4],by simp [h7],fun _ _ _ => rfl,rfl,rfl⟩ ?_ ?_
  · refine key.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost,Expr.cost]; omega
  · rintro u σ' r' hu ⟨a4,a7,ay,am,rfl⟩
    have g2 : σ'.loc 2 = pw := by rw [ay 2 (by omega) (by omega),h2]
    have g6 : σ'.loc 6 = i := by rw [ay 6 (by omega) (by omega),h6]
    have hm : σ'.mem (pw+i) = (Q : ℤ) := by rw [am]; exact hpw
    have hle : u*Q+Q ≤ rem := by
      have : (u+1)*Q ≤ rem/Q*Q := Nat.mul_le_mul_right _ hu
      have e : (u+1)*Q = u*Q+Q := by ring
      have e2 : rem/Q*Q = Q*(rem/Q) := by ring
      omega
    have hL := ESR.load (lim := lim) (r := r') (ESR.addN (ESR.var g2) (ESR.var g6) (hspw _ (by omega)))
      (by omega) hm hpwl
    have hR := ESR.addN (lim := lim) (r := r') (ESR.var a4) (ESR.const (n := 1) (hwz 1 (by omega)))
      (hwz _ (by omega))
    obtain ⟨c1,c2,c3⟩ := ESR.ltC hL hR
    refine ⟨c1,c2.mpr ?_,c3,?_⟩
    · have : Q < rem-u*Q+1 := by omega
      exact_mod_cast this
    have hS := ESR.subN (lim := lim) (r := r') (ESR.var a4) hL (by omega) (hwz _ (by omega))
    refine IEnds.setA hS (by simp [Expr.cost]) fun σ₂ b4 by2 bm2 => ?_
    have hS7 := ESR.addN (lim := lim) (r := r') (ESR.var (σ := σ₂) (x := 7) (z := u)
        (by rw [by2 7 (by omega),a7])) (ESR.const (n := 1) (hwz 1 (by omega))) (hwz _ (by omega))
    refine IEnds.setA' hS7 (by simp [Expr.cost]) fun σ₃ c7 cy cm => ⟨?_,?_,?_,by rw [cm,bm2,am],rfl⟩
    · rw [cy 4 (by omega),b4]
      congr 1
      have : (u+1)*Q = u*Q+Q := by ring
      omega
    · rw [c7]
    · intro y h1 h2'
      rw [cy y h2',by2 y h1,ay y h1 h2']
  · rintro σ' r' ⟨a4,a7,ay,am,rfl⟩
    have g2 : σ'.loc 2 = pw := by rw [ay 2 (by omega) (by omega),h2]
    have g6 : σ'.loc 6 = i := by rw [ay 6 (by omega) (by omega),h6]
    have hm : σ'.mem (pw+i) = (Q : ℤ) := by rw [am]; exact hpw
    have hmod : rem-rem/Q*Q = rem%Q := by
      have e2 : rem/Q*Q = Q*(rem/Q) := by ring
      omega
    have hL := ESR.load (lim := lim) (r := r') (ESR.addN (ESR.var g2) (ESR.var g6) (hspw _ (by omega)))
      (by omega) hm hpwl
    have hR := ESR.addN (lim := lim) (r := r') (ESR.var a4) (ESR.const (n := 1) (hwz 1 (by omega)))
      (hwz _ (by omega))
    obtain ⟨c1,c2,c3⟩ := ESR.ltC hL hR
    refine ⟨c1,fun h => ?_,c3,by rw [a4,hmod],a7,ay,am,rfl⟩
    have := c2.mp h
    rw [hmod] at this
    have : rem%Q < Q := Nat.mod_lt _ hQ
    push_cast at *; omega

set_option maxHeartbeats 16000000 in
/-- (digits) The run of the digits body. -/
theorem l2weaDig_imeets {p code n pw dig d : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some l2weaDigBody)
    (hpw : ∀ i < n, μ (pw+i) = ((4^i : ℕ) : ℤ) ∧ ((pw+i : ℕ) : ℤ) ∈ r)
    (hcode : code < 4^n) (hsep : pw+n ≤ dig ∨ dig+n ≤ pw)
    (hsp : pw+n ≤ lim.space) (hdsp : dig+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((4^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(code : ℤ),(n : ℤ),(pw : ℤ),(dig : ℤ)] μ r (n*130+20)
      (fun _ μ' r' => (∀ i < n, μ' (dig+i) = ((code/4^i%4 : ℕ) : ℤ)) ∧
        (∀ z, (z < dig ∨ dig+n ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ i < n, ((dig+i : ℕ) : ℤ) ∈ r') := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hn4 : n < 4^n := Nat.lt_pow_self (by norm_num)
  have hpow : ∀ i ≤ n, ((4^i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi) hw
  refine IMeets.of_body hP ?_
  unfold l2weaDigBody
  set l : List ℤ := [(code : ℤ),(n : ℤ),(pw : ℤ),(dig : ℤ)] with hl
  refine IEnds.setThen (code : ℤ) trivial (by simp [Expr.val,frame,hl]) trivial (by simp [Expr.cost]) ?_
  let σ₀ : State := { (⟨frame l,μ⟩ : State) with loc := Function.update (frame l) 4 (code : ℤ) }
  let J : ℕ → State → Set ℤ → Prop := fun i σ r' =>
    (∀ y, y < 4 → σ.loc y = (frame l) y) ∧ σ.loc 4 = ((code%4^(n-i) : ℕ) : ℤ) ∧ r ⊆ r' ∧
    (∀ i', n-i ≤ i' → i' < n → σ.mem (dig+i') = ((code/4^i'%4 : ℕ) : ℤ) ∧ ((dig+i' : ℕ) : ℤ) ∈ r') ∧
    (∀ z, (z < dig+(n-i) ∨ dig+n ≤ z) → σ.mem z = μ z)
  refine IEnds.seq (Q₁ := J n) (n*(1+120+7)+1+5) ?_ ?_ (by simp [Expr.cost]; omega)
  · refine IEnds.for J n 120 ?_ ?_ (fun σ r h h' => h') ?_ (hspw n (by omega)) (by simp [Expr.cost])
    · refine ⟨fun y hy => by simp [σ₀,Function.update_apply]; omega,?_,le_rfl,
        fun i' h1 h2 => by omega,fun z _ => rfl⟩
      simp [σ₀,Function.update_apply,Nat.mod_eq_of_lt hcode]
    · rintro i σ r' hi h5 ⟨jy,j4,jr,jw,jo⟩
      have g1 : σ.loc 1 = n := by rw [jy 1 (by omega)]; simp [frame,hl]
      have g2 : σ.loc 2 = pw := by rw [jy 2 (by omega)]; simp [frame,hl]
      have g3 : σ.loc 3 = dig := by rw [jy 3 (by omega)]; simp [frame,hl]
      set ii := n-1-i with hii
      have h6 := ESR.subN (lim := lim) (r := r')
        (ESR.subN (ESR.var g1) (ESR.const (n := 1) (hspw 1 (by omega))) (by omega) (hspw n (by omega)))
        (ESR.var h5) (by omega) (hspw _ (by omega))
      refine IEnds.setThen _ h6.1 h6.2.1 h6.2.2 (by simp [Expr.cost]) ?_
      refine IEnds.setThen 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
        (by simp [Expr.cost]) ?_
      have e6 : n-1-i = ii := rfl
      have hpwi := hpw ii (by omega)
      have hpm : σ.mem (pw+ii) = ((4^ii : ℕ) : ℤ) := by
        rw [jo _ (by omega)]; exact hpwi.1
      have h41 : 4^(ii+1) = 4*4^ii := by rw [pow_succ]; ring
      have hrem : code%4^(n-i) < 4*4^ii := by
        rw [← h41, show ii+1 = n-i by omega]; exact Nat.mod_lt _ (by positivity)
      refine IEnds.seq 100 (l2weaSub_iends (rem := code%4^(n-i)) (pw := pw) (i := ii) (Q := 4^ii) d
        (by positivity)
        (by simp [Function.update_apply,g2]) (by simp [Function.update_apply,e6])
        (by simp [Function.update_apply,j4]) (by simp [Function.update_apply])
        hpm (jr hpwi.2) (by omega) hsw hrem (by rw [← h41]; exact hpow _ (by omega))) ?_ (by simp [Expr.cost])
      rintro σ₂ r₂ ⟨a4,a7,ay,am,rfl⟩
      have hmod : code%4^(n-i)%4^ii = code%4^ii := by
        rw [show n-i = ii+1 by omega]
        exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 4 (by omega))
      have hdiv : code%4^(n-i)/4^ii = code/4^ii%4 := by
        rw [show n-i = ii+1 by omega, l2wea_mod_pow_succ, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
      have b3 : σ₂.loc 3 = dig := by
        rw [ay 3 (by omega) (by omega)]; simp [Function.update_apply,g3]
      have b6 : σ₂.loc 6 = ii := by
        rw [ay 6 (by omega) (by omega)]; simp [Function.update_apply,e6]
      have hA := ESR.addN (lim := lim) (r := r₂) (ESR.var b3) (ESR.var b6) (hspw _ (by omega))
      have hq : code/4^ii%4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [hdiv] at a7
      have h7 := ESR.var (lim := lim) (r := r₂) a7
      refine IEnds.storeV (dig+ii) _ hA h7 (by omega) (by simp [Expr.cost]) ⟨?_,?_⟩
      · rw [ay 5 (by omega) (by omega)]; simp [Function.update_apply,h5]
      refine ⟨fun y hy => ?_,?_,?_,?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,if_false]
        rw [ay y (by omega) (by omega)]
        simp only [Function.update_apply,show y ≠ 6 by omega,show y ≠ 7 by omega,if_false]
        exact jy y hy
      · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,if_false,a4,hmod]
        congr 3; omega
      · exact jr.trans (Set.subset_insert _ _)
      · intro i' h1 h2
        simp only [am]
        by_cases hi' : i' = ii
        · subst hi'; simp
        · refine ⟨?_,Set.mem_insert_of_mem _ (jw i' (by omega) h2).2⟩
          rw [Function.update_of_ne (by omega)]
          exact (jw i' (by omega) h2).1
      · intro z hz
        simp only [am]
        rw [Function.update_of_ne (by omega)]
        exact jo z (by omega)
    · rintro j σ r' hj h5 ⟨jy,-,-,-,-⟩
      have g1 : σ.loc 1 = n := by rw [jy 1 (by omega)]; simp [frame,hl]
      exact ⟨trivial,g1,trivial⟩
  · rintro σ r' ⟨jy,-,jr,jw,jo⟩
    refine IEnds.setA' (ESR.const (n := 0) (hspw 0 (by omega))) (by simp [Expr.cost]; omega)
      fun σ' _ _ m' => ⟨fun i hi => by rw [m']; exact (jw i (by omega) hi).1,
      fun z hz => by rw [m']; exact jo z (by omega),jr,fun i hi => (jw i (by omega) hi).2⟩


/-! ## Activity -/

theorem l2wea_succ_mod {a k : ℕ} (hk : 0 < k) :
    (if a%k+1 = k then 0 else a%k+1) = (a+1)%k := by
  have := Nat.mod_lt a hk
  have e : (a+1)%k = (a%k+1)%k := (Nat.mod_add_mod a k 1).symm
  rw [e]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (show a%k+1 < k by omega)).symm

/-- The stored activity of a site digit. -/
theorem l2weaActOf_eq (kk code : ℕ) (o : Bool) (st t : ℕ) :
    l2weaActOf kk code o st t =
      if o then (if code/4^((if o then 1 else 0)*kk+(st+t)%kk)%4%2 = 1 then 1 else 0)
      else (if code/4^((if o then 1 else 0)*kk+(st+t)%kk)%4 < 2 then 1 else 0) := by
  cases o <;> simp [l2weaActOf]

set_option maxHeartbeats 16000000 in
/-- (activity) The run of the activity body. -/
theorem l2weaAct_imeets {p dg st kk W ac code d : ℕ} {o : Bool} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some l2weaActBody)
    (hdig : ∀ i < 2*kk, μ (dg+i) = ((code/4^i%4 : ℕ) : ℤ) ∧ ((dg+i : ℕ) : ℤ) ∈ r)
    (hst : st < kk) (hsep : ac+W ≤ dg ∨ dg+2*kk ≤ ac)
    (hdsp : dg+2*kk ≤ lim.space) (hasp : ac+W ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dg : ℤ),((if o then 1 else 0 : ℕ) : ℤ),(st : ℤ),(kk : ℤ),(W : ℤ),(ac : ℤ)] μ r
      (W*60+20)
      (fun _ μ' r' => (∀ t < W, μ' (ac+t) = l2weaActOf kk code o st t ∧ ((ac+t : ℕ) : ℤ) ∈ r') ∧
        (∀ z, (z < ac ∨ ac+W ≤ z) → μ' z = μ z) ∧ r ⊆ r') := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hc4 : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  set ov : ℕ := if o then 1 else 0 with hov
  have hov1 : ov ≤ 1 := by rw [hov]; split <;> omega
  refine IMeets.of_body hP ?_
  unfold l2weaActBody
  set l : List ℤ := [(dg : ℤ),(ov : ℤ),(st : ℤ),(kk : ℤ),(W : ℤ),(ac : ℤ)] with hl
  have f1 : (⟨frame l,μ⟩ : State).loc 1 = ov := by simp [frame,hl]
  have f2 : (⟨frame l,μ⟩ : State).loc 2 = st := by simp [frame,hl]
  have f3 : (⟨frame l,μ⟩ : State).loc 3 = kk := by simp [frame,hl]
  refine IEnds.setA (ESR.var f2) (by simp [Expr.cost]) fun σ₁ a7 ay1 am1 => ?_
  have hm9 := ESR.mulN (lim := lim) (r := r) (ESR.var (σ := σ₁) (by rw [ay1 1 (by omega),f1]))
    (ESR.var (by rw [ay1 3 (by omega),f3])) (hspw (ov*kk) (by nlinarith))
  refine IEnds.setA hm9 (by simp [Expr.cost]) fun σ₂ a9 ay2 am2 => ?_
  let J : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    (∀ y < 6, σ.loc y = (frame l) y) ∧ σ.loc 9 = ((ov*kk : ℕ) : ℤ) ∧ σ.loc 7 = (((st+t)%kk : ℕ) : ℤ) ∧
    (∀ t' < t, σ.mem (ac+t') = l2weaActOf kk code o st t' ∧ ((ac+t' : ℕ) : ℤ) ∈ r') ∧
    (∀ z, (z < ac ∨ ac+t ≤ z) → σ.mem z = μ z) ∧ r ⊆ r'
  refine IEnds.seq (Q₁ := J W) (W*(1+40+7)+1+5) ?_ ?_ (by simp [Expr.cost]; omega)
  · refine IEnds.for J W 40 ?_ ?_ (fun σ r h h' => h') ?_ (hspw W (by omega)) (by simp [Expr.cost])
    · refine ⟨fun y hy => ?_,?_,?_,fun t' h => absurd h (Nat.not_lt_zero _),fun z _ => ?_,le_rfl⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,if_false]
        rw [ay2 y (by omega),ay1 y (by omega)]
      · simp only [Function.update_apply,show (9 : ℕ) ≠ 6 by omega,if_false]; exact a9
      · simp only [Function.update_apply,show (7 : ℕ) ≠ 6 by omega,if_false]
        rw [ay2 7 (by omega),a7,Nat.add_zero,Nat.mod_eq_of_lt hst]
      · show σ₂.mem z = μ z
        rw [am2,am1]
    · rintro t σ r' ht h6 ⟨jy,j9,j7,jw,jo,jr⟩
      have g0 : σ.loc 0 = dg := by rw [jy 0 (by omega)]; simp [frame,hl]
      have g1 : σ.loc 1 = ov := by rw [jy 1 (by omega)]; simp [frame,hl]
      have g3 : σ.loc 3 = kk := by rw [jy 3 (by omega)]; simp [frame,hl]
      have g5 : σ.loc 5 = ac := by rw [jy 5 (by omega)]; simp [frame,hl]
      have hkk : 0 < kk := by omega
      set q := (st+t)%kk with hq
      have hqk : q < kk := Nat.mod_lt _ hkk
      have hidx : ov*kk+q < 2*kk := by nlinarith
      have hdv := hdig (ov*kk+q) hidx
      have hmem : σ.mem (dg+(ov*kk+q)) = ((code/4^(ov*kk+q)%4 : ℕ) : ℤ) := by
        rw [jo _ (by omega)]; exact hdv.1
      have hA := ESR.addN (lim := lim) (r := r') (ESR.addN (ESR.var g0) (ESR.var j9) (hspw _ (by omega)))
        (ESR.var j7) (hspw _ (by omega))
      have hL := ESR.load hA (by omega) (by simpa only [Nat.add_assoc] using hmem)
        (by have := jr hdv.2; push_cast at this ⊢; rw [← add_assoc] at this; exact this)
      refine IEnds.setA hL (by simp [Expr.cost]) fun σ₃ a8 ay3 am3 => ?_
      set dv := code/4^(ov*kk+q)%4 with hdvdef
      have hdv4 : dv < 4 := Nat.mod_lt _ (by norm_num)
      have b1 : σ₃.loc 1 = ov := by rw [ay3 1 (by omega),g1]
      have b5 : σ₃.loc 5 = ac := by rw [ay3 5 (by omega),g5]
      have b6 : σ₃.loc 6 = t := by rw [ay3 6 (by omega),h6]
      have hAc := ESR.addN (lim := lim) (r := r') (ESR.var b5) (ESR.var b6) (hspw _ (by omega))
      have hval : l2weaActOf kk code o st t = if o then (if dv%2 = 1 then 1 else 0)
          else (if dv < 2 then 1 else 0) := by
        rw [l2weaActOf_eq, hdvdef, hq]
      refine IEnds.seq (Q₁ := fun σ' r'' => σ'.loc = σ₃.loc ∧
          σ'.mem = Function.update σ₃.mem (ac+t) (l2weaActOf kk code o st t) ∧
          r'' = insert ((ac+t : ℕ) : ℤ) r') 20 ?_ ?_ (by simp [Expr.cost,Cond.cost])
      · have c0 := ESR.eqC (ESR.var b1) (ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 0) (hc4 0 (by omega)))
        have c8l := ESR.ltC (ESR.var a8) (ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 2) (hc4 2 (by omega)))
        have c8e1 := ESR.eqC (ESR.var a8) (ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 1) (hc4 1 (by omega)))
        have c8e3 := ESR.eqC (ESR.var a8) (ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 3) (hc4 3 (by omega)))
        have k1 := ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 1) (hc4 1 (by omega))
        have k0 := ESR.const (lim := lim) (σ := σ₃) (r := r') (n := 0) (hc4 0 (by omega))
        have fin : ∀ z : ℕ, z = l2weaActOf kk code o st t →
            (fun σ' r'' => σ'.loc = σ₃.loc ∧
              σ'.mem = Function.update σ₃.mem (ac+t) (l2weaActOf kk code o st t) ∧
              r'' = insert ((ac+t : ℕ) : ℤ) r')
              { σ₃ with mem := Function.update σ₃.mem (ac+t) (z : ℤ) } (insert ((ac+t : ℕ) : ℤ) r') := by
          intro z hz; exact ⟨rfl,by rw [hz],rfl⟩
        refine IEnds.ite c0.1 c0.2.2 (fun h0 => ?_) (fun h0 => ?_) (by simp [Cond.cost,Expr.cost])
        · have ho : o = false := by
            have := c0.2.1.mp h0; cases o <;> simp_all [hov]
          refine IEnds.ite c8l.1 c8l.2.2 (fun h1 => ?_) (fun h1 => ?_) (by simp [Cond.cost,Expr.cost])
          · refine IEnds.storeV (ac+t) _ hAc k1 (by omega) (by simp [Expr.cost]) (fin 1 ?_)
            have h' : dv < 2 := by exact_mod_cast c8l.2.1.mp h1
            rw [hval,ho]; simp [h']
          · refine IEnds.storeV (ac+t) _ hAc k0 (by omega) (by simp [Expr.cost]) (fin 0 ?_)
            have h' : ¬ dv < 2 := fun h => h1 (c8l.2.1.mpr (by exact_mod_cast h))
            rw [hval,ho]; simp [h']
        · have ho : o = true := by
            have := c0.2.1.not.mp h0; cases o <;> simp_all [hov]
          refine IEnds.ite c8e1.1 c8e1.2.2 (fun h1 => ?_) (fun h1 => ?_) (by simp [Cond.cost,Expr.cost])
          · refine IEnds.storeV (ac+t) _ hAc k1 (by omega) (by simp [Expr.cost]) (fin 1 ?_)
            have h' : dv = 1 := by exact_mod_cast c8e1.2.1.mp h1
            rw [hval,ho]; simp [h']
          · refine IEnds.ite c8e3.1 c8e3.2.2 (fun h3 => ?_) (fun h3 => ?_) (by simp [Cond.cost,Expr.cost])
            · refine IEnds.storeV (ac+t) _ hAc k1 (by omega) (by simp [Expr.cost]) (fin 1 ?_)
              have h' : dv = 3 := by exact_mod_cast c8e3.2.1.mp h3
              rw [hval,ho]; simp [h']
            · refine IEnds.storeV (ac+t) _ hAc k0 (by omega) (by simp [Expr.cost]) (fin 0 ?_)
              have h1' : dv ≠ 1 := fun h => h1 (c8e1.2.1.mpr (by exact_mod_cast h))
              have h3' : dv ≠ 3 := fun h => h3 (c8e3.2.1.mpr (by exact_mod_cast h))
              have h' : dv%2 ≠ 1 := by omega
              rw [hval,ho]; simp [h']
      rintro σ₄ r₄ ⟨al4,am4,rfl⟩
      have c7 : σ₄.loc 7 = ((q : ℕ) : ℤ) := by rw [al4,ay3 7 (by omega),j7]
      have hq1 : q+1 ≤ kk := hqk
      have hS := ESR.addN (lim := lim) (r := insert ((ac+t : ℕ) : ℤ) r') (ESR.var c7)
        (ESR.const (n := 1) (hc4 1 (by omega))) (hspw _ (by omega))
      refine IEnds.setA hS (by simp [Expr.cost]) fun σ₅ a75 ay5 am5 => ?_
      have c3 : σ₅.loc 3 = kk := by rw [ay5 3 (by omega),al4,ay3 3 (by omega),g3]
      have ce := ESR.eqC (ESR.var a75) (ESR.var (lim := lim) (r := insert ((ac+t : ℕ) : ℤ) r') c3)
      have post : ∀ σ₆ : State, σ₆.mem = σ₅.mem → σ₆.loc 7 = (((st+(t+1))%kk : ℕ) : ℤ) →
          (∀ y, y ≠ 7 → σ₆.loc y = σ₅.loc y) →
          σ₆.loc 6 = t ∧ J (t+1) { σ₆ with loc := Function.update σ₆.loc 6 ((t : ℤ)+1) }
            (insert ((ac+t : ℕ) : ℤ) r') := by
        intro σ₆ m6 l7 ly
        refine ⟨by rw [ly 6 (by omega),ay5 6 (by omega),al4,b6],fun y hy => ?_,?_,?_,?_,?_,?_⟩
        · simp only [Function.update_apply,show y ≠ 6 by omega,if_false]
          rw [ly y (by omega),ay5 y (by omega),al4,ay3 y (by omega)]
          exact jy y hy
        · simp only [Function.update_apply,show (9 : ℕ) ≠ 6 by omega,if_false]
          rw [ly 9 (by omega),ay5 9 (by omega),al4,ay3 9 (by omega)]; exact j9
        · simp only [Function.update_apply,show (7 : ℕ) ≠ 6 by omega,if_false]; exact l7
        · intro t' ht'
          show σ₆.mem (ac+t') = _ ∧ _
          rw [m6,am5,am4]
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht'|rfl
          · rw [Function.update_of_ne (by omega),am3]
            exact ⟨(jw t' ht').1,Set.mem_insert_of_mem _ (jw t' ht').2⟩
          · simp
        · intro z hz
          show σ₆.mem z = μ z
          rw [m6,am5,am4,Function.update_of_ne (by omega),am3]
          exact jo z (by omega)
        · exact jr.trans (Set.subset_insert _ _)
      have hmodq : (if q+1 = kk then 0 else q+1) = (st+(t+1))%kk := by
        rw [hq, ← Nat.add_assoc]; exact l2wea_succ_mod hkk
      refine IEnds.ite ce.1 ce.2.2 (fun he => ?_) (fun he => ?_) (by simp [Cond.cost,Expr.cost])
      · have he' := ce.2.1.mp he
        have hqe : q+1 = kk := by push_cast at he'; omega
        refine IEnds.setA' (ESR.const (n := 0) (hc4 0 (by omega))) (by simp [Expr.cost])
          fun σ₆ l7 ly m6 => post σ₆ m6 (by rw [l7, ← hmodq, if_pos hqe]) ly
      · have he' := ce.2.1.not.mp he
        have hqe : q+1 ≠ kk := by push_cast at he'; omega
        refine IEnds.skip (post σ₅ rfl (by rw [a75, ← hmodq, if_neg hqe]) (fun _ _ => rfl))
    · rintro t σ r' ht h6 ⟨jy,-⟩
      exact ⟨trivial,by simp only [Expr.val]; rw [jy 4 (by omega)]; simp [frame,hl],trivial⟩
  · rintro σ r' ⟨jy,-,-,jw,jo,jr⟩
    refine IEnds.setA' (ESR.const (n := 0) (hc4 0 (by omega))) (by simp [Expr.cost]; omega)
      fun σ' l0 ly m' => ⟨fun t ht => by rw [m']; exact jw t ht,
        fun z hz => by rw [m']; exact jo z (by omega),jr⟩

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
# L2 emit, A panels: the run of one panel row
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section

variable {lim : Limits} {P : Program}


/-! ## The row -/

/-- The visits of the sizes `< j`. -/
def l2weaRowPre (W : ℕ) (act : ℕ → ℤ) (j : ℕ) : List ℤ :=
  (List.range j).flatMap fun i => l2weaDfs W act 0 i 1

theorem l2weaRowPre_length (W : ℕ) (act : ℕ → ℤ) (j : ℕ) :
    (l2weaRowPre W act j).length = ∑ i ∈ Finset.range j, W.choose i := by
  unfold l2weaRowPre
  rw [l2wea_flatMap_length]
  exact Finset.sum_congr rfl fun i _ => by rw [l2weaDfs_length, Nat.sub_zero]

theorem l2weaRowPre_succ (W : ℕ) (act : ℕ → ℤ) (j : ℕ) :
    l2weaRowPre W act (j+1) = l2weaRowPre W act j ++ l2weaDfs W act 0 j 1 := by
  simp [l2weaRowPre, List.range_succ, List.flatMap_append]


/-- The row time. -/
def l2weaRowTime (kk W cap : ℕ) : ℕ :=
  ((if cap = 0 then 0 else 2*kk*130+20+(W*60+20))+40)+
    (∑ j ∈ Finset.range (cap+1), (l2weaDfsTime W j+30))+10

set_option maxHeartbeats 32000000 in
/-- (row) The run of the row body: the row `l2weaRow W cap act` at `cell`. -/
theorem l2weaRow_imeets {p pDig pAct pDfs cell code cap st kk W pw dg ac d : ℕ} {o : Bool}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (l2weaRowBody pDig pAct pDfs))
    (hPd : P[pDig]? = some l2weaDigBody) (hPa : P[pAct]? = some l2weaActBody)
    (hPf : P[pDfs]? = some (l2weaDfsBody pDfs))
    (hpw : ∀ i < 2*kk, μ (pw+i) = ((4^i : ℕ) : ℤ) ∧ ((pw+i : ℕ) : ℤ) ∈ r)
    (hcode : code < 4^(2*kk)) (hst : st < kk)
    (h1 : pw+2*kk ≤ dg) (h2 : dg+2*kk ≤ ac) (h3 : ac+W ≤ cell ∨ cell+∑ j ∈ Finset.range (cap+1), W.choose j ≤ dg)
    (hasp : ac+W ≤ lim.space)
    (hsp : cell+∑ j ∈ Finset.range (cap+1), W.choose j ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((4^(2*kk) : ℕ) : ℤ) ≤ lim.word) (hwW : ((W+cap+2 : ℕ) : ℤ) ≤ lim.word)
    (hw4 : (4 : ℤ) ≤ lim.word) (hd : d+1+cap ≤ lim.depth) :
    IMeets lim P p d [(cell : ℤ),(code : ℤ),(cap : ℤ),((if o then 1 else 0 : ℕ) : ℤ),(st : ℤ),(kk : ℤ),
        (W : ℤ),(pw : ℤ),(dg : ℤ),(ac : ℤ)] μ r (l2weaRowTime kk W cap)
      (fun ret μ' r' => ret = ((cell+∑ j ∈ Finset.range (cap+1), W.choose j : ℕ) : ℤ) ∧
        (∀ c (h : c < (l2weaRow W cap (l2weaActOf kk code o st)).length),
          μ' (cell+c) = (l2weaRow W cap (l2weaActOf kk code o st))[c]) ∧
        (∀ z, (z < dg ∨ ac+W ≤ z) → (z < cell ∨ cell+∑ j ∈ Finset.range (cap+1), W.choose j ≤ z) →
          μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ c < ∑ j ∈ Finset.range (cap+1), W.choose j, ((cell+c : ℕ) : ℤ) ∈ r') := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwz : ∀ z : ℕ, z ≤ W+cap+2 → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hwW
  set act := l2weaActOf kk code o st with hact
  have hact01 : ∀ y, act y = 0 ∨ act y = 1 := fun y => l2weaActOf_01 _ _ _ _ _
  set S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, W.choose i with hS
  have hSL : ∀ j ≤ cap+1, S j ≤ S (cap+1) := fun j hj =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)
  have hSc : S (cap+1) = ∑ i ∈ Finset.range (cap+1), W.choose i := rfl
  have hSs : ∀ j, S (j+1) = S j+W.choose j := fun j => Finset.sum_range_succ _ _
  refine IMeets.of_body hP ?_
  unfold l2weaRowBody
  set l : List ℤ := [(cell : ℤ),(code : ℤ),(cap : ℤ),((if o then 1 else 0 : ℕ) : ℤ),(st : ℤ),(kk : ℤ),(W : ℤ),(pw : ℤ),
    (dg : ℤ),(ac : ℤ)] with hl
  refine IEnds.seq (Q₁ := fun σ r₁ => (∀ y, y ≠ 10 → σ.loc y = frame l y) ∧
      (0 < cap → ∀ y < W, σ.mem (ac+y) = act y ∧ ((ac+y : ℕ) : ℤ) ∈ r₁) ∧
      (∀ z, (z < dg ∨ ac+W ≤ z) → σ.mem z = μ z) ∧ r ⊆ r₁)
    ((if cap = 0 then 0 else 2*kk*130+20+(W*60+20))+40) ?_ ?_ (by unfold l2weaRowTime; omega)
  · have c0 := ESR.eqC (ESR.var (σ := ⟨frame l,μ⟩) (r := r) (lim := lim) (x := 2) (z := ((cap : ℕ) : ℤ))
      (by simp [frame,hl])) (ESR.const (n := 0) (hspw 0 (by omega)))
    refine IEnds.ite c0.1 c0.2.2 (fun h0 => ?_) (fun h0 => ?_) (by simp [Cond.cost,Expr.cost])
    · have : cap = 0 := by exact_mod_cast c0.2.1.mp h0
      exact IEnds.skip ⟨fun y _ => rfl,fun h => absurd h (by omega),fun z _ => rfl,le_rfl⟩
    · have hcap : cap ≠ 0 := fun h => h0 (c0.2.1.mpr (by simp [h]))
      rw [if_neg hcap]
      have hdig := l2weaDig_imeets (lim := lim) (P := P) (d := d+1) (p := pDig) (code := code)
        (n := 2*kk) (pw := pw) (dig := dg) (μ := μ) (r := r) hPd hpw hcode (Or.inl h1)
        (by omega) (by omega) hsw hw
      have e2 : ((kk+kk : ℕ) : ℤ) = ((2*kk : ℕ) : ℤ) := by push_cast; ring
      have a5 : ESR lim ⟨frame l,μ⟩ r (v 5 +' v 5) ((2*kk : ℕ) : ℤ) :=
        e2 ▸ ESR.addN (ESR.var (by simp [frame,hl])) (ESR.var (by simp [frame,hl])) (hspw _ (by omega))
      have hargs := ESR.args (lim := lim) (σ := ⟨frame l,μ⟩) (r := r)
        (es := [v 1,v 5 +' v 5,v 7,v 8]) (zs := [(code : ℤ),((2*kk : ℕ) : ℤ),(pw : ℤ),(dg : ℤ)])
        (.cons (ESR.var (by simp [frame,hl])) (.cons a5 (.cons (ESR.var (by simp [frame,hl]))
          (.cons (ESR.var (by simp [frame,hl])) .nil))))
      refine IEnds.callThen (x := 10) hdig hargs.1 hargs.2.1 hargs.2.2 (by omega)
        (by simp [Expr.cost]; omega) ?_
      rintro ret₁ μ₂ r₂ ⟨d1,d2,d3,d4⟩
      have hdig' : ∀ i < 2*kk, μ₂ (dg+i) = ((code/4^i%4 : ℕ) : ℤ) ∧ ((dg+i : ℕ) : ℤ) ∈ r₂ :=
        fun i hi => ⟨d1 i hi,d4 i hi⟩
      have hact := l2weaAct_imeets (lim := lim) (P := P) (d := d+1) (p := pAct) (dg := dg) (st := st)
        (kk := kk) (W := W) (ac := ac) (code := code) (o := o) (μ := μ₂) (r := r₂) hPa hdig' hst
        (Or.inr h2) (by omega) (by omega) hsw hw4
      set σ₂ : State := ⟨Function.update (frame l) 10 ret₁,μ₂⟩
      have g : ∀ y, y ≠ 10 → σ₂.loc y = frame l y := fun y hy => by
        simp [σ₂,Function.update_apply,hy]
      have hargs2 := ESR.args (lim := lim) (σ := σ₂) (r := r₂)
        (es := [v 8,v 3,v 4,v 5,v 6,v 9])
        (zs := [(dg : ℤ),((if o then 1 else 0 : ℕ) : ℤ),(st : ℤ),(kk : ℤ),(W : ℤ),(ac : ℤ)])
        (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl]))
          (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl]))
          (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl]))
          (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl]))
          (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl]))
          (.cons (ESR.var (by simp [σ₂,Function.update_apply,frame,hl])) .nil))))))
      refine IEnds.call (x := 10) hact hargs2.1 hargs2.2.1 hargs2.2.2 (by omega)
        (by simp [Expr.cost]; omega) ?_
      rintro ret₂ μ₃ r₃ ⟨a1,a2,a3⟩
      refine ⟨fun y hy => ?_,fun _ y hy => a1 y hy,fun z hz => ?_,d3.trans a3⟩
      · show Function.update σ₂.loc 10 ret₂ y = _
        rw [Function.update_of_ne hy]; exact g y hy
      · show μ₃ z = μ z
        rw [a2 z (by omega),d2 z (by omega)]
  rintro σ₁ r₁ ⟨q1,q2,q3,q4⟩
  let K : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = ((cell+S j : ℕ) : ℤ) ∧ (∀ y, 1 ≤ y → y < 10 → σ.loc y = frame l y) ∧
    (∀ q (h : q < (l2weaRowPre W act j).length), σ.mem (cell+q) = (l2weaRowPre W act j)[q]) ∧
    (∀ z, (z < cell ∨ cell+S j ≤ z) → σ.mem z = σ₁.mem z) ∧ r₁ ⊆ r' ∧
    (∀ q < S j, ((cell+q : ℕ) : ℤ) ∈ r')
  refine IEnds.forVar K (cap+1) (fun j => l2weaDfsTime W j+20) ?_ ?_ ?_ ?_ (hwz _ (by omega)) ?_
  · refine ⟨?_,fun y h1 h2 => ?_,fun q h => ?_,fun z _ => rfl,le_rfl,fun q h => ?_⟩
    · simp only [Function.update_apply,show (0 : ℕ) ≠ 11 by omega,if_false]
      rw [q1 0 (by omega)]; simp [frame,hl,S]
    · simp only [Function.update_apply,show y ≠ 11 by omega,if_false]
      exact q1 y (by omega)
    · simp [l2weaRowPre] at h
    · simp [S] at h
  · rintro j σ r' hj h11 ⟨k0,ky,kw,ko,kr,kl⟩
    have b6 : σ.loc 6 = W := by rw [ky 6 (by omega) (by omega)]; simp [frame,hl]
    have b9 : σ.loc 9 = ac := by rw [ky 9 (by omega) (by omega)]; simp [frame,hl]
    have hSj := hSL (j+1) hj
    rw [hSs] at hSj
    have hdfs := l2weaDfs_imeets (lim := lim) (P := P) (p := pDfs) (W := W) (A := ac) (act := act)
      hPf hact01 hsw (by omega) j 0 1 (cell+S j) σ.mem r' (d+1) (Or.inr rfl) (Nat.zero_le _)
      (hwz _ (by omega)) (by omega) (by rw [Nat.sub_zero]; omega) (h3.elim (fun h => Or.inr (by omega))
        (fun h => Or.inl (by simp only [Nat.sub_zero]; omega)))
      (fun hj0 y hy => by
        have := q2 (by omega) y hy
        rw [ko _ (by rcases h3 with h3 | h3 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact ⟨this.1,kr this.2⟩)
    have k1 : ESR lim σ r' (k 1) 1 := by
      have := ESR.const (lim := lim) (σ := σ) (r := r') (n := 1) (hwz 1 (by omega))
      simpa using this
    have hargs := ESR.args (lim := lim) (σ := σ) (r := r')
      (es := [k 0,v 11,k 1,v 0,v 9,v 6])
      (zs := [((0 : ℕ) : ℤ),(j : ℤ),1,((cell+S j : ℕ) : ℤ),(ac : ℤ),(W : ℤ)])
      (.cons (ESR.const (hwz 0 (by omega))) (.cons (ESR.var h11) (.cons k1 (.cons (ESR.var k0)
        (.cons (ESR.var b9) (.cons (ESR.var b6) .nil))))))
    refine IEnds.call (x := 0) hdfs hargs.1 hargs.2.1 hargs.2.2 (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret μ' r'' ⟨e1,e2,e3,e4,e5⟩
    rw [Nat.sub_zero] at e1 e3 e5
    refine ⟨by simp [Function.update_apply,h11],?_,fun y h1 h2 => ?_,fun q h => ?_,fun z hz => ?_,
      kr.trans e4,fun q h => ?_⟩
    · simp only [Function.update_apply,show (0 : ℕ) ≠ 11 by omega,if_false,if_true,e1,hSs]
      push_cast; ring
    · simp only [Function.update_apply,show y ≠ 11 by omega,show y ≠ 0 by omega,if_false]
      exact ky y h1 h2
    · have hq2 : q < (l2weaRowPre W act j ++ l2weaDfs W act 0 j 1).length := by
        rw [← l2weaRowPre_succ]; exact h
      have e : (l2weaRowPre W act (j+1))[q] = (l2weaRowPre W act j ++ l2weaDfs W act 0 j 1)[q] := by
        simp only [l2weaRowPre_succ]
      rw [e]
      show μ' (cell+q) = _
      have hP0 : (l2weaRowPre W act j).length = S j := l2weaRowPre_length W act j
      rw [List.length_append] at hq2
      by_cases hq0 : q < (l2weaRowPre W act j).length
      · rw [List.getElem_append_left hq0,e3 _ (Or.inl (by omega))]
        exact kw q hq0
      · rw [List.getElem_append_right (by omega)]
        have := e2 (q-(l2weaRowPre W act j).length) (by omega)
        rw [show cell+S j+(q-(l2weaRowPre W act j).length) = cell+q by
          simp only [S] at hP0 ⊢; omega] at this
        simpa using this
    · show μ' z = σ₁.mem z
      rw [hSs] at hz
      rw [e3 z (by omega)]
      exact ko z (by omega)
    · rw [hSs] at h
      by_cases hq0 : q < S j
      · exact e4 (kl q hq0)
      · have := e5 (q-S j) (by omega)
        rw [show cell+S j+(q-S j) = cell+q by omega] at this
        exact this
  · rintro σ r' h11 ⟨k0,ky,kw,ko,kr,kl⟩
    refine ⟨k0,fun c h => ?_,fun z hz1 hz2 => ?_,q4.trans kr,kl⟩
    · exact kw c h
    · rw [ko z hz2]; exact q3 z hz1
  · rintro j σ r' hj h11 ⟨k0,ky,-⟩
    have b2 : σ.loc 2 = cap := by rw [ky 2 (by omega) (by omega)]; simp [frame,hl]
    have := ESR.addN (lim := lim) (r := r') (ESR.var b2) (ESR.const (n := 1) (hwz 1 (by omega)))
      (hwz _ (by omega))
    exact ⟨this.1,by rw [this.2.1],this.2.2⟩
  · simp only [Expr.cost,l2weaRowTime]
    have : ∑ j ∈ Finset.range (cap+1), (1+1+1+(l2weaDfsTime W j+20)+7) =
        ∑ j ∈ Finset.range (cap+1), (l2weaDfsTime W j+30) :=
      Finset.sum_congr rfl fun j _ => by ring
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
# L2 emit, A panels: the job/row loop (definitions)

`l2weajBody pRow pCopy`, a procedure with frame
`[tab, nJ, src, lt, ct, kk, W, pw, dg, ac, inn]` (locals `0 … 10`); for each job `j < nJ`
and row `a < nr j` it builds the row `l2weaRow W cap act` (`l2weaRowBody`) at `aPtr j + a*inn^dep j`.  Reads: the job table row `tab+8j`
(`[rp, nr, _, _, dep, gp, 0, 0]`), `aPtr j = mem (src+4j)`, `cap j = mem (ct+j)`,
the pair id `mem (rp+a)`, the group words `gp+5, +6, +8` and the label `mem (lt+2*pair+side)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- One row: pair id, label code, the row at `dst` (local 19), `dst += stride`. -/
def l2weajRowBody (pRow : ℕ) : Stmt :=
  .set 25 (M (v 13 +' v 24)) ;;
  .set 26 (M ((v 3 +' (v 25 *' k 2)) +' v 21)) ;;
  .call pRow [v 19,v 26,v 20,v 22,v 23,v 5,v 6,v 7,v 8,v 9] 27 ;;
  .set 19 (v 19 +' v 17)

/-- One job: the row of the table, the stride `inn^dep`, the group, then its rows. -/
def l2weajJobBody (pRow : ℕ) : Stmt :=
  .set 12 (v 0 +' (v 11 *' k 8)) ;;
  .set 13 (M (v 12)) ;;
  .set 14 (M (v 12 +' k 1)) ;;
  .set 15 (M (v 12 +' k 4)) ;;
  .set 16 (M (v 12 +' k 5)) ;;
  .set 17 (k 1) ;;
  Stmt.for 18 (v 15) (.set 17 (v 17 *' v 10)) ;;
  .set 19 (M (v 2 +' (v 11 *' k 4))) ;;
  .set 20 (M (v 4 +' v 11)) ;;
  .set 21 (M (v 16 +' k 5)) ;;
  .set 22 (M (v 16 +' k 6)) ;;
  .set 23 (M (v 16 +' k 8)) ;;
  Stmt.for 24 (v 14) (l2weajRowBody pRow)

/-- The loop procedure, frame `[tab, nJ, src, lt, ct, kk, W, pw, dg, ac, inn]`. -/
def l2weajBody (pRow : ℕ) : Stmt :=
  Stmt.for 11 (v 1) (l2weajJobBody pRow) ;; .set 0 (k 0)

/-- The abstract data of the loop: scalars, the job table fields and the labels. -/
structure L2weaJobs where
  nJ : ℕ
  tab : ℕ
  src : ℕ
  lt : ℕ
  ct : ℕ
  kk : ℕ
  W : ℕ
  pw : ℕ
  dg : ℕ
  ac : ℕ
  inn : ℕ
  rp : ℕ → ℕ
  nr : ℕ → ℕ
  dep : ℕ → ℕ
  gp : ℕ → ℕ
  aP : ℕ → ℕ
  cap : ℕ → ℕ
  st : ℕ → ℕ
  pid : ℕ → ℕ → ℕ
  side : ℕ → Bool
  opp : ℕ → Bool
  lab : ℕ → Bool → ℕ

namespace L2weaJobs

variable (c : L2weaJobs)

/-- The stride of the panel rows. -/
def S (j : ℕ) : ℕ := c.inn^c.dep j
/-- The length of a row. -/
def len (j : ℕ) : ℕ := ∑ i ∈ Finset.range (c.cap j+1), c.W.choose i
/-- The destination of row `a` of job `j`. -/
def dst (j a : ℕ) : ℕ := c.aP j+a*c.S j
/-- The activity of the row. -/
def act (j a : ℕ) : ℕ → ℤ := l2weaActOf c.kk (c.lab (c.pid j a) (c.side j)) (c.opp j) (c.st j)
/-- The values of the row. -/
def vals (j a : ℕ) : List ℤ := l2weaRow c.W (c.cap j) (c.act j a)
/-- The panel zone of job `j`. -/
def Zone (j z : ℕ) : Prop := c.aP j ≤ z ∧ z < c.aP j+c.nr j*c.S j
/-- The cells of row `a` of job `j`. -/
def RR (j a z : ℕ) : Prop := c.dst j a ≤ z ∧ z < c.dst j a+c.len j
/-- Outside of the scratch of the row. -/
def NS (z : ℕ) : Prop := z < c.dg ∨ c.ac+c.W ≤ z
/-- Cells that a later write cannot touch. -/
def Fr (z : ℕ) : Prop := c.NS z ∧ ∀ j < c.nJ, ¬ c.Zone j z

/-- The time of one row (the row, the copy, and the loads). -/
def rowT (j : ℕ) : ℕ := l2weaRowTime c.kk c.W (c.cap j)+200

/-- The time of one job. -/
def jobT (j : ℕ) : ℕ := 400+60*c.dep j+c.nr j*(c.rowT j+60)

/-- The time of the loop. -/
def time : ℕ := ∑ j ∈ Finset.range c.nJ, (c.jobT j+20)+40

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the time of one row is linear in its length
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2weapg_pascal (W m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (W+1).choose i =
      ∑ i ∈ Finset.range (m+1), W.choose i + ∑ i ∈ Finset.range m, W.choose i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ (m+1),Finset.sum_range_succ _ m,Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega

theorem l2weapg_sum_le (W m : ℕ) : ∑ i ∈ Finset.range m, W.choose i ≤ ∑ i ∈ Finset.range (m+1), W.choose i :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ m))

theorem l2weapg_card_le (W cap : ℕ) (h : cap ≤ W) :
    cap+1 ≤ ∑ i ∈ Finset.range (cap+1), W.choose i := by
  calc cap+1 = ∑ i ∈ Finset.range (cap+1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.choose_pos (by simp at hi; omega)

theorem l2weapg_rowTime_le (kk W cap : ℕ) (h : cap ≤ W) :
    l2weaRowTime kk W cap ≤ 260*kk+60*W+100+144*∑ i ∈ Finset.range (cap+1), W.choose i := by
  unfold l2weaRowTime
  have h1 : ∑ j ∈ Finset.range (cap+1), (l2weaDfsTime W j+30) ≤
      57*∑ i ∈ Finset.range (cap+1), (W+1).choose i + 30*(cap+1) := by
    have : ∀ j ∈ Finset.range (cap+1), l2weaDfsTime W j+30 ≤ 57*(W+1).choose j+30 := fun j hj => by
      have := l2weaTime_le 12 16 29 j W (by simp at hj; omega)
      unfold l2weaDfsTime; omega
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp [mul_comm]
  have h2 := l2weapg_pascal W cap
  have h3 := l2weapg_sum_le W cap
  have h4 := l2weapg_card_le W cap h
  split_ifs <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the job loop, hypotheses and the invariant
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable (c : L2weaJobs)

/-- A frozen read: the cell is untouched by the loop, live, in range and holds `v`. -/
def Rd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (z : ℕ) (v : ℤ) : Prop :=
  c.Fr z ∧ z < lim.space ∧ ((z : ℕ) : ℤ) ∈ r ∧ μ z = v

/-- The hypotheses of the loop: memory facts and the layout. -/
structure Ok (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  hw4 : (4 : ℤ) ≤ lim.word
  hw8 : (8 : ℤ) ≤ lim.word
  hw : ((4^(2*c.kk) : ℕ) : ℤ) ≤ lim.word
  hwW : ∀ j < c.nJ, ((c.W+c.cap j+2 : ℕ) : ℤ) ≤ lim.word
  hinn : 1 ≤ c.inn
  hpwdg : c.pw+2*c.kk ≤ c.dg
  hdgac : c.dg+2*c.kk ≤ c.ac
  hpwsp : c.pw ≤ lim.space
  hasp : c.ac+c.W ≤ lim.space
  hpan : ∀ j < c.nJ, c.aP j+c.nr j*c.S j ≤ c.pw
  hlenS : ∀ j < c.nJ, c.len j ≤ c.S j
  hSw : ∀ j < c.nJ, (c.S j : ℤ) ≤ lim.word
  hdisj : ∀ i < c.nJ, ∀ j < c.nJ, i ≠ j →
    c.aP i+c.nr i*c.S i ≤ c.aP j ∨ c.aP j+c.nr j*c.S j ≤ c.aP i
  hcode : ∀ j < c.nJ, ∀ a < c.nr j, c.lab (c.pid j a) (c.side j) < 4^(2*c.kk)
  hst : ∀ j < c.nJ, c.st j < c.kk
  hpw : ∀ i < 2*c.kk, c.Rd lim μ r (c.pw+i) ((4^i : ℕ) : ℤ)
  hnJ : c.tab+8*c.nJ ≤ lim.space
  hdepw : ∀ j < c.nJ, ((c.dep j : ℕ) : ℤ) ≤ lim.word
  hnJw : ((c.nJ : ℕ) : ℤ) ≤ lim.word
  rTab : ∀ j < c.nJ, c.Rd lim μ r (c.tab+8*j) (c.rp j) ∧ c.Rd lim μ r (c.tab+8*j+1) (c.nr j) ∧
    c.Rd lim μ r (c.tab+8*j+4) (c.dep j) ∧ c.Rd lim μ r (c.tab+8*j+5) (c.gp j)
  rSrc : ∀ j < c.nJ, c.Rd lim μ r (c.src+4*j) (c.aP j)
  rCap : ∀ j < c.nJ, c.Rd lim μ r (c.ct+j) (c.cap j)
  rGrp : ∀ j < c.nJ, c.Rd lim μ r (c.gp j+5) (if c.side j then 1 else 0) ∧
    c.Rd lim μ r (c.gp j+6) (if c.opp j then 1 else 0) ∧ c.Rd lim μ r (c.gp j+8) (c.st j)
  rPid : ∀ j < c.nJ, ∀ a < c.nr j, c.Rd lim μ r (c.rp j+a) (c.pid j a)
  rLab : ∀ j < c.nJ, ∀ a < c.nr j, c.Rd lim μ r (c.lt+c.pid j a*2+(if c.side j then 1 else 0))
    (c.lab (c.pid j a) (c.side j))

variable {c}

theorem dst_succ (j a : ℕ) : c.dst j (a+1) = c.dst j a+c.S j := by
  unfold dst; ring

theorem RR_zone {j a z : ℕ} (ho : c.len j ≤ c.S j) (ha : a < c.nr j) (h : c.RR j a z) :
    c.Zone j z := by
  obtain ⟨h1, h2⟩ := h
  have e : c.dst j a = c.aP j+a*c.S j := rfl
  have : (a+1)*c.S j ≤ c.nr j*c.S j := Nat.mul_le_mul_right _ ha
  constructor
  · omega
  · nlinarith

theorem Zone_NS {lim μ r} (hO : c.Ok lim μ r) {j z : ℕ} (hj : j < c.nJ) (h : c.Zone j z) :
    c.NS z := by
  have := hO.hpan j hj
  have h1 := hO.hpwdg
  have h2 := hO.hdgac
  obtain ⟨-, h4⟩ := h
  exact Or.inl (by omega)

theorem RR_disj {lim μ r} (hO : c.Ok lim μ r) {j a j' a' z : ℕ} (hj : j < c.nJ) (hj' : j' < c.nJ)
    (ha : a < c.nr j) (ha' : a' < c.nr j') (hne : j ≠ j' ∨ a ≠ a') (h : c.RR j a z) :
    ¬ c.RR j' a' z := by
  intro h'
  have z1 := RR_zone (hO.hlenS j hj) ha h
  have z2 := RR_zone (hO.hlenS j' hj') ha' h'
  rcases Classical.em (j = j') with rfl | hjj
  · have hne' : a ≠ a' := hne.resolve_left (fun h => h rfl)
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := h'
    have e : c.dst j a = c.aP j+a*c.S j := rfl
    have e' : c.dst j a' = c.aP j+a'*c.S j := rfl
    have hl := hO.hlenS j hj
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have : (a+1)*c.S j ≤ a'*c.S j := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (a'+1)*c.S j ≤ a*c.S j := Nat.mul_le_mul_right _ hlt
      nlinarith
  · rcases hO.hdisj j hj j' hj' hjj with d | d
    · have := z1.2; have := z2.1; omega
    · have := z1.1; have := z2.2; omega

theorem dst_len_le {lim μ r} (hO : c.Ok lim μ r) {j a : ℕ} (hj : j < c.nJ) (ha : a < c.nr j) :
    c.dst j a+c.len j ≤ c.pw := by
  have e : c.dst j a = c.aP j+a*c.S j := rfl
  have h1 := hO.hlenS j hj
  have h2 := hO.hpan j hj
  have : (a+1)*c.S j ≤ c.nr j*c.S j := Nat.mul_le_mul_right _ ha
  nlinarith

/-- The invariant of the loop after the rows `Dn`: the rest of memory is as at the start, the
done rows hold their values, live. -/
def Inv (c : L2weaJobs) (Dn : ℕ → ℕ → Prop) (μ0 μ' : ℕ → ℤ) (r0 r' : Set ℤ) : Prop :=
  (∀ z, c.NS z → (∀ j a, Dn j a → j < c.nJ → a < c.nr j → ¬ c.RR j a z) → μ' z = μ0 z) ∧
  (∀ j a, Dn j a → j < c.nJ → a < c.nr j → ∀ i (h : i < (c.vals j a).length),
    μ' (c.dst j a+i) = (c.vals j a)[i]) ∧
  r0 ⊆ r' ∧
  (∀ j a, Dn j a → j < c.nJ → a < c.nr j → ∀ i < c.len j, ((c.dst j a+i : ℕ) : ℤ) ∈ r')

theorem vals_length (j a : ℕ) : (c.vals j a).length = c.len j := by
  unfold vals len; rw [l2weaRow_length]
  exact Fin.sum_univ_eq_sum_range (fun i => c.W.choose i) (c.cap j+1)

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the setup of the job loop (layout facts)

`L2weaJobs.Setup c lim mem live fr E ds rem` collects the facts about the original memory and the
layout `fr | src' | apt | panels | E | record | pw | dg | ac | ct` from which the hypotheses
`L2weaJobs.Ok` of the loop are derived (`Setup.toOk`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2weaJobs

/-- A read of an original cell: below `fr`, in range, live, holds `v`. -/
def Rd0 (fr : ℕ) (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (z : ℕ) (v : ℤ) : Prop :=
  z < fr ∧ z < lim.space ∧ ((z : ℕ) : ℤ) ∈ r ∧ μ z = v

/-- The setup. -/
structure Setup (c : L2weaJobs) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (fr E : ℕ)
    (ds : List ℕ) (rem : ℕ → ℕ) : Prop where
  hlen : ds.length = c.nJ
  hds : ∀ j (h : j < ds.length), ds[j] = c.dep j
  hsrc : c.src = fr
  haP : ∀ j, c.aP j = l2wbAPtr l2weL ds (fr+4*c.nJ) j
  hE : E = l2wbAPtr l2weL ds (fr+4*c.nJ) c.nJ
  hpw : c.pw = E+8
  hdg : c.dg = c.pw+2*c.kk
  hac : c.ac = c.dg+2*c.kk
  hct : c.ct = c.ac+c.W
  hcap : ∀ j, c.cap j = rem j*c.W/c.kk
  hnr : ∀ j < c.nJ, c.nr j*c.S j ≤ l2weL^c.dep j
  hkk : 0 < c.kk
  hWk : c.W ≤ c.kk
  hrem : ∀ j < c.nJ, rem j ≤ c.kk
  hsw : (lim.space : ℤ) ≤ lim.word
  hw8 : (8 : ℤ) ≤ lim.word
  hw : ((4^(2*c.kk) : ℕ) : ℤ) ≤ lim.word
  hwC : ((c.W+c.kk*c.W+c.kk+4 : ℕ) : ℤ) ≤ lim.word
  hinn : 1 ≤ c.inn
  hspace : c.ct+c.nJ ≤ lim.space
  hlenS : ∀ j < c.nJ, c.len j ≤ c.S j
  hSw : ∀ j < c.nJ, (c.S j : ℤ) ≤ lim.word
  hcode : ∀ j < c.nJ, ∀ a < c.nr j, c.lab (c.pid j a) (c.side j) < 4^(2*c.kk)
  hst : ∀ j < c.nJ, c.st j < c.kk
  hdepw : ∀ j < c.nJ, ((c.dep j : ℕ) : ℤ) ≤ lim.word
  hnJw : ((c.nJ : ℕ) : ℤ) ≤ lim.word
  hfr : c.tab+8*c.nJ ≤ fr
  rTab : ∀ j < c.nJ, Rd0 fr lim mem live (c.tab+8*j) (c.rp j) ∧ Rd0 fr lim mem live (c.tab+8*j+1) (c.nr j) ∧
    Rd0 fr lim mem live (c.tab+8*j+4) (c.dep j) ∧ Rd0 fr lim mem live (c.tab+8*j+5) (c.gp j)
  rRem : ∀ j < c.nJ, Rd0 fr lim mem live (c.gp j+7) (rem j)
  rGrp : ∀ j < c.nJ, Rd0 fr lim mem live (c.gp j+5) (if c.side j then 1 else 0) ∧
    Rd0 fr lim mem live (c.gp j+6) (if c.opp j then 1 else 0) ∧ Rd0 fr lim mem live (c.gp j+8) (c.st j)
  rPid : ∀ j < c.nJ, ∀ a < c.nr j, Rd0 fr lim mem live (c.rp j+a) (c.pid j a)
  rLab : ∀ j < c.nJ, ∀ a < c.nr j, Rd0 fr lim mem live (c.lt+c.pid j a*2+(if c.side j then 1 else 0))
    (c.lab (c.pid j a) (c.side j))

variable {c : L2weaJobs} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr E : ℕ} {ds : List ℕ}
  {rem : ℕ → ℕ}

/-! ## The layout of the panels -/

theorem Setup.aP_succ (h : c.Setup lim mem live fr E ds rem) {j : ℕ} (hj : j < c.nJ) :
    c.aP (j+1) = c.aP j+l2weL^c.dep j := by
  rw [h.haP (j+1),h.haP j,l2wbAPtr_succ _ _ _ _ (by rw [h.hlen]; exact hj)]
  rw [h.hds j (by rw [h.hlen]; exact hj)]

theorem Setup.aP_mono (h : c.Setup lim mem live fr E ds rem) {i j : ℕ} (hij : i ≤ j) :
    c.aP i ≤ c.aP j := by
  rw [h.haP i,h.haP j]; exact l2wbAPtr_mono _ _ _ hij

theorem Setup.aP_ge (h : c.Setup lim mem live fr E ds rem) (j : ℕ) : fr+5*c.nJ ≤ c.aP j := by
  have := h.aP_mono (Nat.zero_le j)
  have e : c.aP 0 = fr+4*c.nJ+c.nJ := by rw [h.haP 0]; simp [l2wbAPtr,h.hlen]
  omega

theorem Setup.aP_le (h : c.Setup lim mem live fr E ds rem) {j : ℕ} (hj : j < c.nJ) :
    c.aP j+l2weL^c.dep j ≤ E := by
  have e : c.aP c.nJ = E := by rw [h.haP c.nJ,h.hE]
  have h1 := h.aP_mono (show j+1 ≤ c.nJ by omega)
  have := h.aP_succ hj
  omega

theorem Setup.aP_apart (h : c.Setup lim mem live fr E ds rem) {i j : ℕ} (hi : i < c.nJ) (hij : i < j) :
    c.aP i+l2weL^c.dep i ≤ c.aP j := by
  have := h.aP_succ hi
  have := h.aP_mono (show i+1 ≤ j by omega)
  omega

theorem Setup.pan_le (h : c.Setup lim mem live fr E ds rem) {j : ℕ} (hj : j < c.nJ) :
    c.aP j+c.nr j*c.S j ≤ E := by
  have := h.hnr j hj
  have := h.aP_le hj
  omega

theorem Setup.fr_le (h : c.Setup lim mem live fr E ds rem) : fr+5*c.nJ ≤ E := by
  have e : c.aP c.nJ = E := by rw [h.haP c.nJ,h.hE]
  have e0 : c.aP 0 = fr+4*c.nJ+c.nJ := by rw [h.haP 0]; simp [l2wbAPtr,h.hlen]
  have := h.aP_mono (Nat.zero_le c.nJ)
  omega

theorem Setup.layout (h : c.Setup lim mem live fr E ds rem) :
    fr+5*c.nJ ≤ E ∧ E+8 = c.pw ∧ c.pw+2*c.kk = c.dg ∧ c.dg+2*c.kk = c.ac ∧ c.ac+c.W = c.ct :=
  ⟨h.fr_le,h.hpw.symm,h.hdg.symm,h.hac.symm,h.hct.symm⟩

theorem Setup.frozen (h : c.Setup lim mem live fr E ds rem) {z : ℕ}
    (hz : z < fr+5*c.nJ ∨ (E ≤ z ∧ z < c.dg) ∨ c.ct ≤ z) : c.Fr z := by
  have hl := h.layout
  refine ⟨?_,fun j hj hZ => ?_⟩
  · unfold NS; omega
  · have := h.pan_le hj
    have := h.aP_ge j
    unfold Zone at hZ
    omega

theorem Setup.cap_le (h : c.Setup lim mem live fr E ds rem) {j : ℕ} (hj : j < c.nJ) :
    c.cap j ≤ c.W := by
  rw [h.hcap j]
  have := h.hrem j hj
  have := h.hkk
  refine Nat.div_le_of_le_mul ?_
  nlinarith

theorem Setup.toOk (h : c.Setup lim mem live fr E ds rem) {μ : ℕ → ℤ} {r' : Set ℤ}
    (hlow : ∀ z < fr, μ z = mem z) (hlive : live ⊆ r')
    (hsrc : ∀ j < c.nJ, μ (fr+4*j) = (c.aP j : ℤ) ∧ ((fr+4*j : ℕ) : ℤ) ∈ r')
    (hpwt : ∀ i < 2*c.kk, μ (c.pw+i) = ((4^i : ℕ) : ℤ) ∧ ((c.pw+i : ℕ) : ℤ) ∈ r')
    (hctt : ∀ j < c.nJ, μ (c.ct+j) = (c.cap j : ℤ) ∧ ((c.ct+j : ℕ) : ℤ) ∈ r') :
    c.Ok lim μ r' := by
  have hl := h.layout
  have hsp := h.hspace
  have hfrr := h.hfr
  have hfrct : fr ≤ c.ct := by omega
  have hRd0 : ∀ {z : ℕ} {v : ℤ}, Rd0 fr lim mem live z v → c.Rd lim μ r' z v := by
    intro z v ⟨a,b,c',d⟩
    exact ⟨h.frozen (Or.inl (by omega)),b,hlive c',by rw [hlow z a]; exact d⟩
  refine ⟨h.hsw,by have := h.hw8; omega,h.hw8,h.hw,fun j hj => ?_,h.hinn,by omega,by omega,by omega,
    by omega,fun j hj => ?_,h.hlenS,h.hSw,fun i hi j hj hne => ?_,h.hcode,h.hst,fun i hi => ?_,
    by have := h.hfr; omega,h.hdepw,h.hnJw,fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,
    fun j hj a ha => ?_,fun j hj a ha => ?_⟩
  · have := h.cap_le hj
    have := h.hWk
    have := h.hwC
    have h3 : c.W ≤ c.kk*c.W := Nat.le_mul_of_pos_left _ h.hkk
    push_cast at this ⊢
    have h4 : (c.W : ℤ) ≤ c.kk*c.W := by exact_mod_cast h3
    omega
  · have := h.pan_le hj; omega
  · rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
    · left
      have := h.aP_apart hi hlt
      have := h.hnr i hi
      omega
    · right
      have := h.aP_apart hj hlt
      have := h.hnr j hj
      omega
  · exact ⟨h.frozen (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,(hpwt i hi).2,(hpwt i hi).1⟩
  · obtain ⟨a,b,c',d⟩ := h.rTab j hj
    exact ⟨hRd0 a,hRd0 b,hRd0 c',hRd0 d⟩
  · rw [h.hsrc]
    exact ⟨h.frozen (Or.inl (by omega)),by omega,(hsrc j hj).2,(hsrc j hj).1⟩
  · exact ⟨h.frozen (Or.inr (Or.inr (by omega))),by omega,(hctt j hj).2,(hctt j hj).1⟩
  · obtain ⟨a,b,c'⟩ := h.rGrp j hj
    exact ⟨hRd0 a,hRd0 b,hRd0 c'⟩
  · exact hRd0 (h.rPid j hj a ha)
  · exact hRd0 (h.rLab j hj a ha)

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the scalar prelude

Frame `[0, r, fr]`, `r` the placed record `[fr₀, pr, bt, lay, B, lt, src, w]`. Registers
`3 pr, 4 bt, 5 lay, 6 B, 7 lt, 8 src, 9 w, 10 tab, 11 nD, 12 stop, 13 s, 14 p, 15 M, 16 W,
17 kk (= outer), 18 Win (= l2Win)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The registers `0 … 18`. -/
def l2weapVals (r fr pr bt lay B lt src w tab nD stop s p Mm W kk Win : ℕ) : List ℕ :=
  [0,r,fr,pr,bt,lay,B,lt,src,w,tab,nD,stop,s,p,Mm,W,kk,Win]

/-- The loads of registers `3 … 14`. -/
def l2weapLoads (rest : Stmt) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 1 +' k 5)) ;; .set 8 (M (v 1 +' k 6)) ;;
  .set 9 (M (v 1 +' k 7)) ;; .set 10 (M (v 3 +' k 1)) ;; .set 11 (M (v 3 +' k 2)) ;;
  .set 12 (M (v 5 +' k 10)) ;; .set 13 (M (v 12 +' k 5)) ;; .set 14 (M (v 12 +' k 6)) ;; rest

/-- The geometry: `M`, `W`, `kk = W - M` and the window `Win = (36 M+24)/25`. -/
def l2weapGeo (b : ℕ) (rest : Stmt) : Stmt :=
  .call (b+1) [v 13,v 14] 15 ;; .call (b+2) [v 15] 16 ;; .set 17 (v 16 -' v 15) ;;
  .set 18 (k 0) ;;
  .while (k 25 *' v 18 +' k 25 <' k 36 *' v 15 +' k 25) (.set 18 (v 18 +' k 1)) ;; rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem l2weap_loads {r fr pr bt lay B lt src w tab nD stop s p : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hl1 : σ.loc 1 = r) (hl2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = pr) (m2 : σ.mem (r+2) = bt) (m3 : σ.mem (r+3) = lay)
    (m4 : σ.mem (r+4) = B) (m5 : σ.mem (r+5) = lt) (m6 : σ.mem (r+6) = src)
    (m7 : σ.mem (r+7) = w) (p1 : σ.mem (pr+1) = tab) (p2 : σ.mem (pr+2) = nD)
    (y10 : σ.mem (lay+10) = stop) (c5 : σ.mem (stop+5) = s) (c6 : σ.mem (stop+6) = p)
    (L1 : ((r+1 : ℕ) : ℤ) ∈ r0) (L2 : ((r+2 : ℕ) : ℤ) ∈ r0) (L3 : ((r+3 : ℕ) : ℤ) ∈ r0)
    (L4 : ((r+4 : ℕ) : ℤ) ∈ r0) (L5 : ((r+5 : ℕ) : ℤ) ∈ r0) (L6 : ((r+6 : ℕ) : ℤ) ∈ r0)
    (L7 : ((r+7 : ℕ) : ℤ) ∈ r0) (Lp1 : ((pr+1 : ℕ) : ℤ) ∈ r0) (Lp2 : ((pr+2 : ℕ) : ℤ) ∈ r0)
    (Ly : ((lay+10 : ℕ) : ℤ) ∈ r0) (Lc5 : ((stop+5 : ℕ) : ℤ) ∈ r0) (Lc6 : ((stop+6 : ℕ) : ℤ) ∈ r0)
    (hs1 : r+7 < lim.space) (hs2 : pr+2 < lim.space) (hs3 : lay+10 < lim.space)
    (hs4 : stop+6 < lim.space) (hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word)
    (hs12 : 12 ≤ lim.space) (hT : 130 ≤ T) (Mm W kk Win : ℕ)
    (h : ∀ σ' : State, L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop s p Mm W kk Win) 15
        σ'.loc → σ'.mem = σ.mem → IEnds lim P d rest σ' r0 (T-130) Q) :
    IEnds lim P d (l2weapLoads rest) σ r0 T Q := by
  have hc (n : ℕ) (hn : n ≤ 12) : (n : ℤ) ≤ lim.word := hw n (by omega)
  have R0 : L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop s p Mm W kk Win) 3 σ.loc := by
    intro y h1 h2; interval_cases y <;> simp [l2weapVals,hl1,hl2]
  unfold l2weapLoads
  refine l2wp_setR (w := pr) R0 (IPR.load (IPR.addN (R0.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) m1 L1) rfl
    (by simp only [Expr.cost]; omega) fun σ1 R1 n1 => ?_
  refine l2wp_setR (w := bt) R1 (IPR.load (IPR.addN (R1.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n1]; exact m2) L2) rfl
    (by simp only [Expr.cost]; omega) fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := lay) R2 (IPR.load (IPR.addN (R2.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n2,n1]; exact m3) L3) rfl
    (by simp only [Expr.cost]; omega) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := B) R3 (IPR.load (IPR.addN (R3.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 4 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n3,n2,n1]; exact m4) L4) rfl
    (by simp only [Expr.cost]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := lt) R4 (IPR.load (IPR.addN (R4.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 5 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n4,n3,n2,n1]; exact m5) L5) rfl
    (by simp only [Expr.cost]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := src) R5 (IPR.load (IPR.addN (R5.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n5,n4,n3,n2,n1]; exact m6) L6) rfl
    (by simp only [Expr.cost]; omega) fun σ6 R6 n6 => ?_
  refine l2wp_setR (w := w) R6 (IPR.load (IPR.addN (R6.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 7 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n6,n5,n4,n3,n2,n1]; exact m7) L7) rfl
    (by simp only [Expr.cost]; omega) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := tab) R7 (IPR.load (IPR.addN (R7.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n7,n6,n5,n4,n3,n2,n1]; exact p1) Lp1) rfl
    (by simp only [Expr.cost]; omega) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := nD) R8 (IPR.load (IPR.addN (R8.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n8,n7,n6,n5,n4,n3,n2,n1]; exact p2) Lp2) rfl
    (by simp only [Expr.cost]; omega) fun σ9 R9 n9 => ?_
  refine l2wp_setR (w := stop) R9 (IPR.load (IPR.addN (R9.ipr 5 (by decide) (by decide) (w := lay) rfl)
    (IPR.const (hc 10 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n9,n8,n7,n6,n5,n4,n3,n2,n1]; exact y10) Ly) rfl
    (by simp only [Expr.cost]; omega) fun σ10 R10 n10 => ?_
  refine l2wp_setR (w := s) R10 (IPR.load (IPR.addN (R10.ipr 12 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 5 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n10,n9,n8,n7,n6,n5,n4,n3,n2,n1]; exact c5) Lc5) rfl
    (by simp only [Expr.cost]; omega) fun σ11 R11 n11 => ?_
  refine l2wp_setR (w := p) R11 (IPR.load (IPR.addN (R11.ipr 12 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1]; exact c6) Lc6) rfl
    (by simp only [Expr.cost]; omega) fun σ12 R12 n12 => ?_
  refine (h σ12 R12 (by rw [n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1])).mono (by simp only [Expr.cost]; omega) (fun _ _ h => h)

set_option maxHeartbeats 4000000 in
/-- Registers `15 … 18`: `M`, `W`, `kk`, `Win`. -/
theorem l2weap_geo {b : ℕ} {r fr pr bt lay B lt src w tab nD stop : ℕ}
    (hClog : P[b+1]? = some pcClog4Body) (hCeil : P[b+2]? = some pcCeilBody) (hd : d < lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word)
    {σ : State} {r0 : Set ℤ} {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop x.s x.p
      (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp)) 15 σ.loc)
    (hT : 200*(pcW x hp+10) ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop x.s x.p
      (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp)) 19 σ'.loc → σ'.mem = σ.mem → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-200*(pcW x hp+10)) Q) :
    IEnds lim P d (l2weapGeo b rest) σ r0 T Q := by
  obtain ⟨hMid,hWM,hMW,h4M,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hmidE : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have hmid4 : mid x hp < 4^mid x hp := Nat.lt_pow_self (by norm_num)
  have hWin : l2Win x hp = (36*mid x hp+24)/25 := rfl
  have hWink : l2Win x hp ≤ outer x hp := by omega
  have hNB1 : 2^20*(2*x.n) ≤ (2*x.n)^132 := by
    calc 2^20*(2*x.n) ≤ (2*x.n)^20*(2*x.n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 20)
      _ = (2*x.n)^21 := by ring
      _ ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hwN' : ∀ y : ℕ, y ≤ (2*x.n)^132 → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwN
  unfold l2weapGeo
  -- `M`
  refine l2wp_callR (w := mid x hp) hR (l2wp_clog_imeets (d := d+1) hClog hwN
    (by rw [hmidE]; omega) (by omega)) (fun _ _ _ h => h)
    (.cons (hR.ipr 13 (by decide) (by decide) (w := x.s) rfl)
      (.cons (hR.ipr 14 (by decide) (by decide) (w := x.p) rfl) .nil)) hd rfl (by pcost)
    fun σ1 r1 R1 n1 s1 => ?_
  -- `W`
  refine l2wp_callR (w := pcW x hp) R1 (l2wp_ceil_imeets (d := d+1) hCeil hwN hTiff
    (by omega) (by omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R1.ipr 15 (by decide) (by decide) (w := mid x hp) rfl) .nil) hd rfl (by pcost)
    fun σ2 r2 R2 n2 s2 => ?_
  -- `kk`
  refine l2wp_setR (w := outer x hp) R2 (IPR.eq (IPR.subN (R2.ipr 16 (by decide) (by decide)
    (w := pcW x hp) rfl) (R2.ipr 15 (by decide) (by decide) (w := mid x hp) rfl) hMW
    (hwN' _ (by omega))) (by rw [hWk,Nat.add_sub_cancel_left])) rfl (by pcost) fun σ3 R3 n3 => ?_
  -- `Win`
  refine IEnds.setI (IPR.const (n := 0) (hwN' 0 (by omega))) (by pcost) fun σ9 a9 o9 n9 => ?_
  have R9 : L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop x.s x.p
      (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp)) 18 σ9.loc := R3.frame fun y hy => o9 y (by omega)
  have h25 : ((25 : ℕ) : ℤ) ≤ lim.word := hwN' 25 (by omega)
  have h36 : ((36 : ℕ) : ℤ) ≤ lim.word := hwN' 36 (by omega)
  refine IEnds.thenI (16*l2Win x hp+12) ((IEnds.while (lim := lim) (P := P) (d := d)
    (Q := fun σ' r' => L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop x.s x.p
      (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp)) 19 σ'.loc ∧ σ'.mem = σ.mem ∧ r' = r2)
    (fun j σ' r' => L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w tab nD stop x.s x.p
      (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp)) 18 σ'.loc ∧ σ'.loc 18 = ((j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r2)
    (l2Win x hp) 4 ⟨R9,by rw [a9],by rw [n9,n3,n2,n1],rfl⟩ ?_ ?_).mono
    (by pcost) (fun _ _ h => h)) (by pcost) ?_
  · rintro j σw rw' hj ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 15 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,hc.2.1.mpr (by push_cast; omega),hc.2.2,?_⟩
    refine IEnds.setLP (IPR.addN (IPR.var lw) (IPR.const (n := 1) (hwN' 1 (by omega)))
      (hwN' _ (by omega))) (by pcost) fun σb ab ob nb => ?_
    exact ⟨Rw.frame fun y hy => ob y (by omega),by rw [ab],by rw [nb,mw],hr6⟩
  · rintro σw rw' ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 15 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,fun hh => ?_,hc.2.2,Rw.step (by rw [lw]; rfl) (fun _ _ => rfl),mw,hr6⟩
    have := hc.2.1.mp hh
    push_cast at this
    omega
  rintro σw rw' ⟨Rw,mw,rfl⟩
  refine (h σw rw' Rw mw (s1.trans s2)).mono (by pcost) (fun _ _ h => h)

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
# L2 emit, A panels: the table `mem (pw+i) = 4^i`, `i < 2·kk`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The power table: `pw` in register 19, `kk` in register 17. -/
def l2weapPow (rest : Stmt) : Stmt :=
  .set 20 (k 1) ;;
  Stmt.for 21 (k 2 *' v 17) (.store (v 19 +' v 21) (v 20) ;; .set 20 (k 4 *' v 20)) ;; rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2weap_pow {vals : List ℕ} {kk pw : ℕ} {σ : State} {r0 : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 20 σ.loc)
    (h17 : vals.getD 17 0 = kk) (h19 : vals.getD 19 0 = pw)
    (hroom : pw+2*kk ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hwP : ((4^(2*kk) : ℕ) : ℤ) ≤ lim.word) (hw4c : (4 : ℤ) ≤ lim.word) (hT : 45*kk+40 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 20 σ'.loc →
      (∀ t < 2*kk, σ'.mem (pw+t) = ((4^t : ℕ) : ℤ) ∧ ((pw+t : ℕ) : ℤ) ∈ r') →
      (∀ y, (y < pw ∨ pw+2*kk ≤ y) → σ'.mem y = σ.mem y) → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-(45*kk+40)) Q) :
    IEnds lim P d (l2weapPow rest) σ r0 T Q := by
  have hk2 : 2*kk < 4^(2*kk) := Nat.lt_pow_self (by norm_num)
  have hw4 : ∀ y : ℕ, y ≤ 4^(2*kk) → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwP
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  unfold l2weapPow
  refine IEnds.setI (IPR.const (n := 1) (hw4 1 (Nat.one_le_pow _ _ (by norm_num)))) (by pcost)
    fun σ1 a1 o1 n1 => ?_
  have R1 : L2wpRegsAt vals 20 σ1.loc := hR.frame fun y hy => o1 y (by omega)
  refine IEnds.thenI (40*kk+20) (IEnds.for (i := 21) (hi := k 2 *' v 17) (n := 2*kk) (b := 9)
    (Q := fun σ' r' => L2wpRegsAt vals 20 σ'.loc ∧
      (∀ t < 2*kk, σ'.mem (pw+t) = ((4^t : ℕ) : ℤ) ∧ ((pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < pw ∨ pw+2*kk ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r')
    (fun j σ' r' => L2wpRegsAt vals 20 σ'.loc ∧ σ'.loc 20 = ((4^j : ℕ) : ℤ) ∧
      (∀ t < j, σ'.mem (pw+t) = ((4^t : ℕ) : ℤ) ∧ ((pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < pw ∨ pw+j ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r') ?_ ?_ ?_ ?_
    (hw4 _ hk2.le) (by pcost)) (by pcost) ?_
  · refine ⟨R1.frame fun y hy => ?_,?_,fun t ht => absurd ht (by omega),
      fun y _ => by simp only; rw [n1],subset_rfl⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 21 by omega)]
    · simp only [Function.update_apply,if_neg (show (20 : ℕ) ≠ 21 by decide),a1]; norm_num
  · rintro j σ' r' hj h21 ⟨Rj,l20,hv,hf,hs⟩
    refine IEnds.storeI (b := pw+j) (IPR.addN (Rj.ipr 19 (by decide) (by decide) h19)
      (IPR.var h21) (hws _ (by omega))) (IPR.var l20) (by omega) (by pcost)
      fun σa la ma fa => ?_
    have l20' : σa.loc 20 = ((4^j : ℕ) : ℤ) := by rw [la]; exact l20
    have h4j : 4^(j+1) ≤ 4^(2*kk) := Nat.pow_le_pow_right (by norm_num) hj
    have h4j' : 4*4^j ≤ 4^(2*kk) := by rw [pow_succ] at h4j; omega
    refine IEnds.setLP (IPR.eq (IPR.mulN (IPR.const (n := 4) (by exact_mod_cast hw4c)) (IPR.var l20')
      (hw4 _ h4j')) (z' := ((4^(j+1) : ℕ) : ℤ))
      (by rw [pow_succ]; push_cast; ring)) (by pcost) fun σb lb ob mb => ?_
    refine ⟨by rw [ob 21 (by decide),la]; exact h21,Rj.frame fun y hy => ?_,?_,
      fun t ht => ?_,fun y hy => ?_,hs.trans (Set.subset_insert _ _)⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 21 by omega)]
      rw [ob y (by omega),la]
    · simp only [Function.update_apply,if_neg (show (20 : ℕ) ≠ 21 by decide)]; exact lb
    · simp only
      rw [mb]
      by_cases htj : t = j
      · subst htj; exact ⟨ma,Set.mem_insert _ _⟩
      · rw [fa _ (by omega)]
        exact ⟨(hv t (by omega)).1,Set.mem_insert_of_mem _ (hv t (by omega)).2⟩
    · simp only
      rw [mb,fa _ (by omega)]
      exact hf y (by omega)
  · rintro σ' r' - ⟨Rj,-,hv,hf,hs⟩
    exact ⟨Rj,hv,hf,hs⟩
  · rintro j σ' r' hj h21 ⟨Rj,-⟩
    exact IPR.mulN (IPR.const (n := 2) (by push_cast; omega)) (Rj.ipr 17 (by decide) (by decide) h17)
      (hw4 _ (by omega))
  · rintro σ' r' ⟨Rq,hv,hf,hs⟩
    refine (h σ' r' Rq hv (fun y hy => by rw [hf y hy]) hs).mono (by pcost) (fun _ _ h => h)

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
# L2 emit, A panels: the cap `rem·Win/kk` by repeated subtraction
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `q := ⌊v 28 / v 17⌋` (at most `v 18+1` rounds); `28` holds the numerator, `29` the quotient. -/
def l2weapDiv (rest : Stmt) : Stmt :=
  .set 29 (k 0) ;;
  Stmt.for 30 (v 18 +' k 1) (.ite (v 28 <' v 17) .skip (.set 28 (v 28 -' v 17) ;; .set 29 (v 29 +' k 1))) ;;
  rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2weap_div {vals : List ℕ} {kk Win num : ℕ} {σ : State} {r0 : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 28 σ.loc)
    (h17 : vals.getD 17 0 = kk) (h18 : vals.getD 18 0 = Win) (h28 : σ.loc 28 = num)
    (hk : 0 < kk) (hc : num/kk ≤ Win+1) (hnum : num ≤ Win*kk+kk+kk)
    (hw : ((Win+num+kk+4 : ℕ) : ℤ) ≤ lim.word) (hT : 50*Win+80 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt vals 28 σ'.loc → σ'.loc 29 = ((num/kk : ℕ) : ℤ) →
      σ'.mem = σ.mem → IEnds lim P d rest σ' r0 (T-(50*Win+80)) Q) :
    IEnds lim P d (l2weapDiv rest) σ r0 T Q := by
  have hw' : ∀ y : ℕ, y ≤ Win+num+kk+4 → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hw
  have hlt := Nat.lt_mul_div_succ num hk
  have hle := Nat.div_mul_le_self num kk
  unfold l2weapDiv
  refine IEnds.setI (IPR.const (n := 0) (hw' 0 (by omega))) (by pcost) fun σ1 a1 o1 n1 => ?_
  have R1 : L2wpRegsAt vals 28 σ1.loc := hR.frame fun y hy => o1 y (by omega)
  have l28 : σ1.loc 28 = num := by rw [o1 28 (by omega)]; exact h28
  refine IEnds.thenI (50*Win+60) (IEnds.for (i := 30) (hi := v 18 +' k 1) (n := Win+1) (b := 30)
    (Q := fun σ' r' => L2wpRegsAt vals 28 σ'.loc ∧ σ'.loc 29 = ((num/kk : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r0)
    (fun j σ' r' => L2wpRegsAt vals 28 σ'.loc ∧ σ'.loc 28 = ((num-(min j (num/kk))*kk : ℕ) : ℤ) ∧
      σ'.loc 29 = ((min j (num/kk) : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r0) ?_ ?_ ?_ ?_
    (hw' (Win+1) (by omega)) (by pcost)) (by pcost) ?_
  · refine ⟨R1.frame fun y hy => ?_,?_,?_,by first | rfl | simpa using n1,rfl⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 30 by omega)]
    · simp only [Function.update_apply,if_neg (show (28 : ℕ) ≠ 30 by decide)]; rw [l28]; simp
    · simp only [Function.update_apply,if_neg (show (29 : ℕ) ≠ 30 by decide),a1]; simp
  · rintro j σ' r' hj h30 ⟨Rj,l28j,l29j,mj,rfl⟩
    have hjk : (j+1)*kk = j*kk+kk := by ring
    have hck : kk*(num/kk+1) = (num/kk)*kk+kk := by ring
    have hmono : j+1 ≤ num/kk → (j+1)*kk ≤ (num/kk)*kk := fun h => Nat.mul_le_mul_right _ h
    have hdec : (num-(min j (num/kk))*kk < kk) ↔ num/kk ≤ j := by
      by_cases hjc : j < num/kk
      · rw [min_eq_left hjc.le]; have := hmono hjc; constructor <;> intro h <;> omega
      · rw [min_eq_right (by omega)]; constructor <;> intro h <;> omega
    have hc := ICR.lt (σ := σ') (r := r') (lim := lim) (IPR.var l28j)
      (Rj.ipr 17 (by decide) (by decide) h17)
    have F : ∀ y, y < 28 → σ'.loc y = σ'.loc y := fun _ _ => rfl
    refine IEnds.ite hc.1 hc.2.2 (fun hh => ?_) (fun hh => ?_) (by pcost)
    · have h1 : num-(min j (num/kk))*kk < kk := by exact_mod_cast hc.2.1.mp hh
      have hcj := hdec.mp h1
      refine IEnds.skip ⟨h30,Rj.frame fun y hy => ?_,?_,?_,mj,rfl⟩
      · simp only [Function.update_apply,if_neg (show y ≠ 30 by omega)]
      · simp only [Function.update_apply,if_neg (show (28 : ℕ) ≠ 30 by decide)]
        rw [l28j, min_eq_right (by omega : num/kk ≤ j), min_eq_right (by omega : num/kk ≤ j+1)]
      · simp only [Function.update_apply,if_neg (show (29 : ℕ) ≠ 30 by decide)]
        rw [l29j, min_eq_right (by omega : num/kk ≤ j), min_eq_right (by omega : num/kk ≤ j+1)]
    · have h1 : ¬ (num-(min j (num/kk))*kk < kk) := fun h => hh (by
        have : ((num-(min j (num/kk))*kk : ℕ) : ℤ) < kk := by exact_mod_cast h
        exact hc.2.1.mpr this)
      have hcj : j < num/kk := by by_contra h; exact h1 (hdec.mpr (by omega))
      have hm : min j (num/kk) = j := min_eq_left hcj.le
      have hm' : min (j+1) (num/kk) = j+1 := min_eq_left (by omega)
      have := hmono hcj
      rw [hm] at l28j l29j
      have e28 : σ'.loc 28 = ((num-j*kk : ℕ) : ℤ) := l28j
      refine IEnds.setI (IPR.eq (IPR.subN (IPR.var e28) (Rj.ipr 17 (by decide) (by decide) h17)
        (by omega) (hw' _ (by omega))) (z' := ((num-(j+1)*kk : ℕ) : ℤ)) (by congr 1; omega))
        (by pcost) fun σa aa oa na => ?_
      refine IEnds.setLP (IPR.addN (IPR.var (by rw [oa 29 (by decide)]; exact l29j))
        (IPR.const (n := 1) (hw' 1 (by omega))) (hw' _ (by omega))) (by pcost) fun σb ab ob nb => ?_
      refine ⟨by rw [ob 30 (by decide),oa 30 (by decide)]; exact h30,?_,?_,?_,by rw [nb,na]; exact mj,rfl⟩
      · exact Rj.frame fun y hy => by
          simp only [Function.update_apply,if_neg (show y ≠ 30 by omega)]
          rw [ob y (by omega),oa y (by omega)]
      · simp only [Function.update_apply,if_neg (show (28 : ℕ) ≠ 30 by decide)]
        rw [ob 28 (by decide),aa,hm']
      · simp only [Function.update_apply,if_neg (show (29 : ℕ) ≠ 30 by decide)]
        rw [ab,hm']
  · rintro σ' r' - ⟨Rj,l28j,l29j,mj,rfl⟩
    refine ⟨Rj,?_,mj,rfl⟩
    rw [l29j]; congr 2; omega
  · rintro j σ' r' hj h30 ⟨Rj,-⟩
    exact IPR.addN (Rj.ipr 18 (by decide) (by decide) h18) (IPR.const (n := 1) (hw' 1 (by omega)))
      (hw' _ (by omega))
  · rintro σ' r' ⟨Rq,l29,mq,rfl⟩
    refine (h σ' Rq l29 mq).mono (by pcost) (fun _ _ h => h)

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
# L2 emit, A panels: the cap table `mem (ct+j) = rem_j·Win/kk`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The cap table: `tab` in register 10, `nD` in 11, `kk` in 17, `Win` in 18, `ct` in 24. -/
def l2weapCap (rest : Stmt) : Stmt :=
  Stmt.for 25 (v 11) (
    .set 26 (M (v 10 +' k 8 *' v 25 +' k 5)) ;; .set 27 (M (v 26 +' k 7)) ;;
    .set 28 (v 27 *' v 18) ;;
    l2weapDiv (.store (v 24 +' v 25) (v 29))) ;; rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem l2weap_cap {vals : List ℕ} {kk Win tab nD ct : ℕ} {gp rem : ℕ → ℕ} {σ : State}
    {r0 : Set ℤ} {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hl : vals.length = 25) (hR : L2wpRegsAt vals 25 σ.loc)
    (h10 : vals.getD 10 0 = tab) (h11 : vals.getD 11 0 = nD) (h17 : vals.getD 17 0 = kk)
    (h18 : vals.getD 18 0 = Win) (h24 : vals.getD 24 0 = ct) (hk : 0 < kk)
    (hg : ∀ j < nD, σ.mem (tab+8*j+5) = gp j ∧ ((tab+8*j+5 : ℕ) : ℤ) ∈ r0 ∧ tab+8*j+5 < lim.space ∧
      σ.mem (gp j+7) = rem j ∧ ((gp j+7 : ℕ) : ℤ) ∈ r0 ∧ gp j+7 < lim.space ∧
      (tab+8*j+5 < ct ∨ ct+nD ≤ tab+8*j+5) ∧ (gp j+7 < ct ∨ ct+nD ≤ gp j+7) ∧
      rem j*Win/kk ≤ Win+1 ∧ rem j*Win ≤ Win*kk+kk+kk ∧
      ((Win+rem j*Win+kk+4 : ℕ) : ℤ) ≤ lim.word)
    (hroom : ct+nD ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word) (hnD : (nD : ℤ) ≤ lim.word)
    (hT : nD*(50*Win+600)+20 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 25 σ'.loc →
      (∀ j < nD, σ'.mem (ct+j) = ((rem j*Win/kk : ℕ) : ℤ) ∧ ((ct+j : ℕ) : ℤ) ∈ r') →
      (∀ y, (y < ct ∨ ct+nD ≤ y) → σ'.mem y = σ.mem y) → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-(nD*(50*Win+600)+20)) Q) :
    IEnds lim P d (l2weapCap rest) σ r0 T Q := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hg' : ∀ y, y < 25 → ∀ j gj rj nj, (vals ++ [j,gj,rj,nj]).getD y 0 = vals.getD y 0 := fun y hy j gj rj nj =>
    List.getD_append _ _ _ _ (by omega)
  have hmul : ∀ n W : ℕ, n*(1+(50*W+500)+7) ≤ n*(50*W+600) := fun n W => Nat.mul_le_mul (le_refl n) (by omega)
  have hmul0 : ∀ n W : ℕ, n*(0+(50*W+500)+7) ≤ n*(50*W+600) := fun n W => Nat.mul_le_mul (le_refl n) (by omega)
  unfold l2weapCap
  refine IEnds.thenI (nD*(50*Win+600)+10) (IEnds.for (i := 25) (hi := v 11) (n := nD) (b := 50*Win+500)
    (Q := fun σ' r' => L2wpRegsAt vals 25 σ'.loc ∧
      (∀ t < nD, σ'.mem (ct+t) = ((rem t*Win/kk : ℕ) : ℤ) ∧ ((ct+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < ct ∨ ct+nD ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r')
    (fun j σ' r' => L2wpRegsAt vals 25 σ'.loc ∧
      (∀ t < j, σ'.mem (ct+t) = ((rem t*Win/kk : ℕ) : ℤ) ∧ ((ct+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < ct ∨ ct+j ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r') ?_ ?_ ?_ ?_ hnD
    (by simp only [Expr.cost]; have e1 := hmul nD Win; have e2 := hmul0 nD Win; linarith)) (by linarith) ?_
  · refine ⟨hR.frame fun y hy => ?_,fun t ht => absurd ht (by omega),fun y _ => rfl,subset_rfl⟩
    simp only [Function.update_apply,if_neg (show y ≠ 25 by omega)]
  · rintro j σ' r' hj h25 ⟨Rj,hv,hf,hs⟩
    obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := hg j hj
    have f1 : σ'.mem (tab+8*j+5) = gp j := by rw [hf _ (by omega)]; exact g1
    have R0 : L2wpRegsAt (vals ++ [j,gp j,rem j,rem j*Win]) 26 σ'.loc := by
      intro y h1 h2
      by_cases hy : y < 25
      · rw [hg' y hy j (gp j) (rem j) (rem j*Win)]; exact Rj y h1 hy
      · have : y = 25 := by omega
        subst this; simp [hl,h25]
    have hvj : ∀ y, y < 25 → (vals ++ [j,gp j,rem j,rem j*Win]).getD y 0 = vals.getD y 0 := fun y hy => hg' y hy j _ _ _
    have hword : ∀ y : ℕ, y ≤ Win+rem j*Win+kk+4 → (y : ℤ) ≤ lim.word := fun y hy =>
      le_trans (by exact_mod_cast hy) g11
    have c8 : ((8 : ℕ) : ℤ) ≤ lim.word := hws 8 (by omega)
    have c5 : ((5 : ℕ) : ℤ) ≤ lim.word := hws 5 (by omega)
    have c7 : ((7 : ℕ) : ℤ) ≤ lim.word := hws 7 (by omega)
    refine l2wp_setR (w := gp j) R0 (IPR.load (IPR.addN (IPR.addN (R0.ipr 10 (by decide) (by decide)
      (w := tab) (by rw [hvj 10 (by omega)]; exact h10)) (IPR.mulN (IPR.const (n := 8) c8)
      (R0.ipr 25 (by decide) (by decide) (w := j) (by simp [hl])) (hws _ (by omega))) (hws _ (by omega)))
      (IPR.const (n := 5) c5) (hws _ (by omega))) (by omega) f1 (hs g2)) (by simp [hl])
      (by simp only [Expr.cost]; omega) fun σ1 R1 n1 => ?_
    have f2 : σ1.mem (gp j+7) = rem j := by
      rw [n1,hf _ (by omega)]; exact g4
    refine l2wp_setR (w := rem j) R1 (IPR.load (IPR.addN (R1.ipr 26 (by decide) (by decide) (w := gp j)
      (by simp [hl])) (IPR.const (n := 7) c7) (hws _ (by omega))) (by omega) f2 (hs g5)) (by simp [hl])
      (by simp only [Expr.cost]; omega) fun σ2 R2 n2 => ?_
    refine l2wp_setR (w := rem j*Win) R2 (IPR.mulN (R2.ipr 27 (by decide) (by decide) (w := rem j)
      (by simp [hl])) (R2.ipr 18 (by decide) (by decide) (w := Win) (by rw [hvj 18 (by omega)]; exact h18))
      (hword _ (by omega))) (by simp [hl]) (by simp only [Expr.cost]; omega) fun σ3 R3 n3 => ?_
    have l28 : σ3.loc 28 = ((rem j*Win : ℕ) : ℤ) := R3.reg 28 (by decide) (by omega) (by simp [hl])
    refine l2weap_div (vals := vals ++ [j,gp j,rem j,rem j*Win]) (kk := kk) (Win := Win) (num := rem j*Win)
      (R3.mono (by omega)) (by rw [hvj 17 (by omega)]; exact h17) (by rw [hvj 18 (by omega)]; exact h18) l28 hk g9 g10
      (hword _ le_rfl) (by simp only [Expr.cost]; omega) fun σ4 R4 l29 n4 => ?_
    have l24 : σ4.loc 24 = ct := by
      have := R4.reg 24 (by decide) (by decide) (w := ct) (by rw [hvj 24 (by omega)]; exact h24); exact_mod_cast this
    have l25 : σ4.loc 25 = j := by
      have := R4.reg 25 (by decide) (by decide) (w := j) (by simp [hl]); exact_mod_cast this
    have m4 : σ4.mem = σ'.mem := by rw [n4,n3,n2,n1]
    refine IEnds.storeLP (b := ct+j) (IPR.addN (IPR.var (σ := σ4) (by rw [l24])) (IPR.var (by rw [l25]))
      (hws _ (by omega))) (IPR.var l29) (by omega) (by simp only [Expr.cost]; omega)
      fun σa la ma fa => ?_
    refine ⟨by rw [la]; exact l25,?_,?_,?_,hs.trans (Set.subset_insert _ _)⟩
    · intro y h1 h2
      simp only [Function.update_apply,if_neg (show y ≠ 25 by omega)]
      rw [la]
      have := R4 y h1 (by omega)
      rw [this,hvj y h2]
    · intro t ht
      by_cases htj : t = j
      · subst htj; exact ⟨ma,Set.mem_insert _ _⟩
      · rw [fa _ (by omega),m4]
        exact ⟨(hv t (by omega)).1,Set.mem_insert_of_mem _ (hv t (by omega)).2⟩
    · intro y hy
      simp only
      rw [fa _ (by omega),m4]
      exact hf y (by omega)
  · rintro σ' r' - ⟨Rj,hv,hf,hs⟩
    exact ⟨Rj,hv,hf,hs⟩
  · rintro j σ' r' hj h25 ⟨Rj,-⟩
    exact Rj.ipr 11 (by decide) (by decide) h11
  · rintro σ' r' ⟨Rq,hv,hf,hs⟩
    exact (h σ' r' Rq hv hf hs).mono (by omega) (fun _ _ h => h)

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
# L2 emit, A panels: the job loop, invariant lemmas and `IEnds` helpers
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`, from an `ESR` fact. -/
theorem IEnds.setEThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq (e.cost+1) (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he.1 he.2.2 le_rfl (by rw [he.2.1]; exact ⟨rfl, rfl⟩)) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `x := e`, from an `ESR` fact. -/
theorem IEnds.setEJ {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : Q ⟨Function.update σ.loc x z, σ.mem⟩ r) : IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (by rw [he.2.1]; exact h)

end

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {μ0 μ' : ℕ → ℤ} {r0 r' : Set ℤ} {Dn : ℕ → ℕ → Prop}

/-- A frozen read is still there. -/
theorem Inv.rd (hI : c.Inv Dn μ0 μ' r0 r') (hO : c.Ok lim μ0 r0) {z : ℕ} {v : ℤ}
    (h : c.Rd lim μ0 r0 z v) : μ' z = v ∧ z < lim.space ∧ ((z : ℕ) : ℤ) ∈ r' := by
  obtain ⟨⟨hns, hz⟩, hsp, hl, hm⟩ := h
  refine ⟨?_, hsp, hI.2.2.1 hl⟩
  rw [hI.1 z hns (fun j a _ hj ha hRR => hz j hj (RR_zone (hO.hlenS j hj) ha hRR)), hm]

theorem Inv.start : c.Inv (fun _ _ => False) μ0 μ0 r0 r0 :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h.elim, subset_rfl, fun _ _ h => h.elim⟩

theorem Inv.congr {Dn' : ℕ → ℕ → Prop} (hI : c.Inv Dn μ0 μ' r0 r')
    (h : ∀ j a, j < c.nJ → a < c.nr j → (Dn j a ↔ Dn' j a)) : c.Inv Dn' μ0 μ' r0 r' :=
  ⟨fun z hz hn => hI.1 z hz (fun j a hd hj ha => hn j a ((h j a hj ha).1 hd) hj ha),
   fun j a hd hj ha => hI.2.1 j a ((h j a hj ha).2 hd) hj ha, hI.2.2.1,
   fun j a hd hj ha => hI.2.2.2 j a ((h j a hj ha).2 hd) hj ha⟩

/-- One more row done. -/
theorem Inv.step (hO : c.Ok lim μ0 r0) {Dn' : ℕ → ℕ → Prop} {μ'' : ℕ → ℤ} {r'' : Set ℤ}
    (hI : c.Inv Dn μ0 μ' r0 r') {j a : ℕ} (hj : j < c.nJ) (ha : a < c.nr j) (hnd : ¬ Dn j a)
    (hD : ∀ j' a', Dn' j' a' ↔ (Dn j' a' ∨ (j' = j ∧ a' = a)))
    (hv : ∀ i (h : i < (c.vals j a).length), μ'' (c.dst j a+i) = (c.vals j a)[i])
    (hfr : ∀ z, c.NS z → (z < c.dst j a ∨ c.dst j a+c.len j ≤ z) → μ'' z = μ' z)
    (hr : r' ⊆ r'') (hl : ∀ i < c.len j, ((c.dst j a+i : ℕ) : ℤ) ∈ r'') :
    c.Inv Dn' μ0 μ'' r0 r'' := by
  have hout : ∀ z, c.NS z → ¬ c.RR j a z → μ'' z = μ' z := fun z hz hn => hfr z hz (by
    by_contra hc; push_neg at hc; exact hn ⟨hc.1, hc.2⟩)
  have hold : ∀ j' a', Dn j' a' → j' < c.nJ → a' < c.nr j' → ∀ z, c.RR j' a' z → c.NS z ∧ ¬ c.RR j a z :=
    fun j' a' hd hj' ha' z hz => ⟨Zone_NS hO hj' (RR_zone (hO.hlenS j' hj') ha' hz),
      RR_disj hO hj' hj ha' ha (by
        by_contra hc; push_neg at hc; obtain ⟨rfl, rfl⟩ := hc; exact hnd hd) hz⟩
  refine ⟨fun z hz hn => ?_, fun j' a' hd hj' ha' i h => ?_, hI.2.2.1.trans hr, fun j' a' hd hj' ha' i hi => ?_⟩
  · rw [hout z hz (hn j a ((hD _ _).2 (Or.inr ⟨rfl, rfl⟩)) hj ha)]
    exact hI.1 z hz (fun j' a' hd' hj' ha' => hn j' a' ((hD _ _).2 (Or.inl hd')) hj' ha')
  · rcases (hD _ _).1 hd with hd | ⟨rfl, rfl⟩
    · have hr' := hold j' a' hd hj' ha' (c.dst j' a'+i) ⟨le_add_right le_rfl, by
        have := hO.hlenS j' hj'; have := c.vals_length j' a'; simp only [this] at h; omega⟩
      rw [hout _ hr'.1 hr'.2]
      exact hI.2.1 j' a' hd hj' ha' i h
    · exact hv i h
  · rcases (hD _ _).1 hd with hd | ⟨rfl, rfl⟩
    · exact hr (hI.2.2.2 j' a' hd hj' ha' i hi)
    · exact hl i hi

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the memory before the power table (`MemMid`)

After the allocation, the copy and the record, the memory below `E+8` is described by `MemMid`
(`c` has the panels at `aP j`, the new `src'` at `fr`, the record at `E`); the power table and the
cap table lie above it and keep it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2weaJobs

/-- The memory below `E+8` before the tables. -/
structure MemMid (c : L2weaJobs) (fr E : ℕ) (rec : List ℕ) (bP rq off : ℕ → ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (μ : ℕ → ℤ) (r' : Set ℤ) : Prop where
  hlive : live ⊆ r'
  low : ∀ z < fr, μ z = mem z
  src : ∀ j < c.nJ, μ (fr+4*j) = (c.aP j : ℤ) ∧ μ (fr+4*j+1) = (bP j : ℤ) ∧
    μ (fr+4*j+2) = (rq j : ℤ) ∧ μ (fr+4*j+3) = (off j : ℤ) ∧
    ((fr+4*j : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+2 : ℕ) : ℤ) ∈ r' ∧
    ((fr+4*j+3 : ℕ) : ℤ) ∈ r'
  span : ∀ j < c.nJ, oracleLightDenseSpan r' (c.aP j) (l2weL^c.dep j)
  zero : ∀ j < c.nJ, ∀ q < l2weL^c.dep j, μ (c.aP j+q) = 0
  rcd : ∀ i < 8, μ (E+i) = ((rec.getD i 0 : ℕ) : ℤ) ∧ ((E+i : ℕ) : ℤ) ∈ r'

theorem MemMid.frame {c : L2weaJobs} {fr E : ℕ} {rec : List ℕ} {bP rq off : ℕ → ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} {μ μ' : ℕ → ℤ} {r' r'' : Set ℤ} (h : c.MemMid fr E rec bP rq off mem live μ r')
    (hμ : ∀ z, z < E+8 → μ' z = μ z) (hr : r' ⊆ r'') (hE : fr+5*c.nJ ≤ E)
    (hP : ∀ j < c.nJ, c.aP j+l2weL^c.dep j ≤ E) :
    c.MemMid fr E rec bP rq off mem live μ' r'' := by
  refine ⟨h.hlive.trans hr,fun z hz => by rw [hμ z (by omega)]; exact h.low z hz,fun j hj => ?_,
    fun j hj => fun i h1 h2 => hr (h.span j hj i h1 h2),fun j hj q hq => ?_,fun i hi => ?_⟩
  · obtain ⟨a,b,c',d,e,f,g,h'⟩ := h.src j hj
    rw [hμ _ (by omega),hμ _ (by omega),hμ _ (by omega),hμ _ (by omega)]
    exact ⟨a,b,c',d,hr e,hr f,hr g,hr h'⟩
  · have := hP j hj
    rw [hμ _ (by omega)]; exact h.zero j hj q hq
  · rw [hμ _ (by omega)]
    exact ⟨(h.rcd i hi).1,hr (h.rcd i hi).2⟩

theorem MemMid.build {c : L2weaJobs} {lim : Limits} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ}
    {rec : List ℕ} {bP rq off : ℕ → ℕ} {mem μA μC μR : ℕ → ℤ} {live rA rC rR : Set ℤ}
    (h : c.Setup lim mem live fr E ds rem) (hlive : live ⊆ rA)
    (hA1 : ∀ z, (z < fr+4*ds.length ∨ l2wbAPtr l2weL ds (fr+4*ds.length) ds.length ≤ z) → μA z = mem z)
    (hA2 : ∀ j (hj : j < ds.length), μA (fr+4*ds.length+j) =
          (l2wbAPtr l2weL ds (fr+4*ds.length) j : ℤ) ∧ ((fr+4*ds.length+j : ℕ) : ℤ) ∈ rA ∧
        oracleLightDenseSpan rA (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
        ∀ q < l2weL^ds[j], μA (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0)
    (hrA : rA ⊆ rC) (hC1 : ∀ z, (z < fr ∨ fr+4*c.nJ ≤ z) → μC z = μA z)
    (hC2 : ∀ j < c.nJ, μC (fr+4*j) = (c.aP j : ℤ) ∧ μC (fr+4*j+1) = (bP j : ℤ) ∧
        μC (fr+4*j+2) = (rq j : ℤ) ∧ μC (fr+4*j+3) = (off j : ℤ) ∧
        ((fr+4*j : ℕ) : ℤ) ∈ rC ∧ ((fr+4*j+1 : ℕ) : ℤ) ∈ rC ∧ ((fr+4*j+2 : ℕ) : ℤ) ∈ rC ∧
        ((fr+4*j+3 : ℕ) : ℤ) ∈ rC)
    (hrC : rC ⊆ rR) (hR1 : ∀ z, μR z = if E ≤ z ∧ z < E+8 then ((rec.getD (z-E) 0 : ℕ) : ℤ) else μC z)
    (hR3 : ∀ i < 8, ((E+i : ℕ) : ℤ) ∈ rR) :
    c.MemMid fr E rec bP rq off mem live μR rR := by
  have hl := h.layout
  have hn := h.hlen
  have hE' : l2wbAPtr l2weL ds (fr+4*ds.length) ds.length = E := by rw [h.hE,hn]
  have hP : ∀ j < c.nJ, c.aP j+l2weL^c.dep j ≤ E := fun j hj => h.aP_le hj
  have hg := h.aP_ge
  have hcj : ∀ j (hj : j < c.nJ), l2wbAPtr l2weL ds (fr+4*ds.length) j = c.aP j := fun j hj => by
    rw [h.haP j,hn]
  have hdj : ∀ j (hj : j < c.nJ), l2weL^(ds[j]'(by omega)) = l2weL^c.dep j := fun j hj => by
    rw [h.hds j (by omega)]
  have hR : ∀ z, (z < E ∨ E+8 ≤ z) → μR z = μC z := fun z hz => by
    rw [hR1 z,if_neg (by omega)]
  refine ⟨hlive.trans (hrA.trans hrC),fun z hz => ?_,fun j hj => ?_,fun j hj i h1 h2 => ?_,
    fun j hj q hq => ?_,fun i hi => ?_⟩
  · rw [hR z (Or.inl (by omega)),hC1 z (Or.inl hz),hA1 z (Or.inl (by omega))]
  · obtain ⟨a,b,c',d,e,f,g,h'⟩ := hC2 j hj
    rw [hR _ (Or.inl (by omega)),hR _ (Or.inl (by omega)),hR _ (Or.inl (by omega)),
      hR _ (Or.inl (by omega))]
    exact ⟨a,b,c',d,hrC e,hrC f,hrC g,hrC h'⟩
  · have sp := (hA2 j (by omega)).2.2.1
    rw [hcj j hj,h.hds j (by omega)] at sp
    exact hrC (hrA (sp i h1 h2))
  · have := hP j hj
    have hq' := hq
    rw [← hdj j hj] at hq'
    rw [hR _ (Or.inl (by omega)),hC1 _ (Or.inr (by have := hg j; omega))]
    have := (hA2 j (by omega)).2.2.2 q hq'
    rw [hcj j hj] at this
    exact this
  · rw [hR1 (E+i),if_pos (by omega),Nat.add_sub_cancel_left]
    exact ⟨rfl,hR3 i hi⟩

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the postcondition of the body (from the loop invariant)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2weaJobs

/-- What the body leaves in memory. -/
def Post (c : L2weaJobs) (fr E : ℕ) (rec : List ℕ) (bP rq off : ℕ → ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (μ : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  live ⊆ r' ∧ (∀ z < fr, μ z = mem z) ∧
  (∀ i < 8, μ (E+i) = ((rec.getD i 0 : ℕ) : ℤ) ∧ ((E+i : ℕ) : ℤ) ∈ r') ∧
  (∀ j < c.nJ, μ (fr+4*j) = (c.aP j : ℤ) ∧ μ (fr+4*j+1) = (bP j : ℤ) ∧
    μ (fr+4*j+2) = (rq j : ℤ) ∧ μ (fr+4*j+3) = (off j : ℤ) ∧
    ((fr+4*j : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+2 : ℕ) : ℤ) ∈ r' ∧
    ((fr+4*j+3 : ℕ) : ℤ) ∈ r') ∧
  (∀ j < c.nJ, oracleLightDenseSpan r' (c.aP j) (l2weL^c.dep j)) ∧
  (∀ j < c.nJ, ∀ q < l2weL^c.dep j, (∀ a < c.nr j, ¬ c.RR j a (c.aP j+q)) → μ (c.aP j+q) = 0) ∧
  (∀ j < c.nJ, ∀ a < c.nr j, ∀ i < c.len j, μ (c.dst j a+i) = (c.vals j a).getD i 0)

theorem Setup.post {c : L2weaJobs} {lim : Limits} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ}
    {rec : List ℕ} {bP rq off : ℕ → ℕ} {mem μ0 μ' : ℕ → ℤ} {live r0 r' : Set ℤ}
    (h : c.Setup lim mem live fr E ds rem) (hM : c.MemMid fr E rec bP rq off mem live μ0 r0)
    (hO : c.Ok lim μ0 r0) (hI : c.Inv (fun j _ => j < c.nJ) μ0 μ' r0 r') :
    c.Post fr E rec bP rq off mem live μ' r' := by
  obtain ⟨i1,i2,i3,i4⟩ := hI
  have hl := h.layout
  have hg := h.aP_ge
  have hrr : ∀ {j a z}, j < c.nJ → a < c.nr j → c.RR j a z → c.Zone j z := fun hj ha hr =>
    RR_zone (hO.hlenS _ hj) ha hr
  have hnoRR : ∀ z, z < fr+5*c.nJ ∨ (E ≤ z ∧ z < c.dg) →
      ∀ j a, j < c.nJ → a < c.nr j → ¬ c.RR j a z := by
    intro z hz j a hj ha hr
    have := hrr hj ha hr
    have := h.pan_le hj
    have := hg j
    unfold Zone at *
    omega
  have hNS : ∀ z, z < c.dg → c.NS z := fun z hz => Or.inl hz
  have hlen : ∀ j < c.nJ, ∀ a < c.nr j, ∀ z, c.RR j a z → c.aP j ≤ z ∧ z < E := by
    intro j hj a ha z hz
    have := hrr hj ha hz
    have := h.pan_le hj
    unfold Zone at *
    omega
  have hμ : ∀ z, z < fr+5*c.nJ ∨ (E ≤ z ∧ z < c.dg) → μ' z = μ0 z := fun z hz =>
    i1 z (hNS z (by omega)) (fun j a _ hj ha => hnoRR z hz j a hj ha)
  refine ⟨hM.hlive.trans i3,fun z hz => ?_,fun i hi => ?_,fun j hj => ?_,fun j hj i hi hi' => ?_,
    fun j hj q hq hq' => ?_,fun j hj a ha i hi => ?_⟩
  · rw [hμ z (Or.inl (by omega)),hM.low z hz]
  · rw [hμ (E+i) (Or.inr ⟨by omega,by omega⟩)]
    exact ⟨(hM.rcd i hi).1,i3 (hM.rcd i hi).2⟩
  · obtain ⟨a,b,c',d,e,f,g,h'⟩ := hM.src j hj
    rw [hμ _ (Or.inl (by omega)),hμ _ (Or.inl (by omega)),hμ _ (Or.inl (by omega)),
      hμ _ (Or.inl (by omega))]
    exact ⟨a,b,c',d,i3 e,i3 f,i3 g,i3 h'⟩
  · exact i3 (hM.span j hj i hi hi')
  · have := h.aP_le hj
    have hz : c.aP j+q < E := by omega
    rw [i1 _ (hNS _ (by omega)) ?_,hM.zero j hj q hq]
    intro j' a' _ hj' ha' hr'
    have hz' := hlen j' hj' a' ha' _ hr'
    have hZ := hrr hj' ha' hr'
    rcases Nat.lt_trichotomy j j' with hlt|heq|hgt
    · have := h.aP_apart hj hlt; omega
    · subst heq; exact hq' a' ha' hr'
    · have := h.aP_apart hj' hgt
      have := h.hnr j' hj'
      unfold Zone at hZ; omega
  · have := i2 j a (by simpa using hj) hj ha i (by rw [vals_length]; exact hi)
    rw [this]
    exact (List.getD_eq_getElem _ _ _).symm

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the job record built from the plan `D`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Per-job getter of the plan (default for out of range jobs). -/
def l2weapGet {M k : ℕ} {α : Type} (D : List (L2WJob M k)) (f : L2WJob M k → α) (a : α) (j : ℕ) : α :=
  (D[j]?.map f).getD a

/-- The remaining budget of job `j`. -/
def l2weapRem {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := l2weapGet D (·.grp.rem) 0 j

/-- The end `E` of the panels. -/
def l2weapE {M k : ℕ} (D : List (L2WJob M k)) (src : ℕ) : ℕ :=
  l2wbAPtr l2weL (D.map (·.depth)) (src+4*D.length) D.length

/-- The job record built from the plan `D` (`rp`, `gp` are the row and group pointers read from the
table at `tab`, `lab` the label table at `lt`). -/
def l2weapJobsOf {M k : ℕ} (D : List (L2WJob M k)) (tab src lt kk W inn : ℕ) (rp gp : ℕ → ℕ)
    (lab : ℕ → Bool → ℕ) : L2weaJobs where
  nJ := D.length
  tab := tab
  src := src
  lt := lt
  ct := l2weapE D src+8+2*kk+2*kk+W
  kk := kk
  W := W
  pw := l2weapE D src+8
  dg := l2weapE D src+8+2*kk
  ac := l2weapE D src+8+2*kk+2*kk
  inn := inn
  rp := rp
  nr := l2weapGet D (·.rows.length) 0
  dep := l2weapGet D (·.depth) 0
  gp := gp
  aP := l2wbAPtr l2weL (D.map (·.depth)) (src+4*D.length)
  cap := fun j => l2weapRem D j*W/kk
  st := l2weapGet D (·.grp.start) 0
  pid := fun j a => l2weapGet D (·.rows.getD a 0) 0 j
  side := l2weapGet D (·.grp.side) false
  opp := l2weapGet D (·.grp.opp) false
  lab := lab

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the plan facts used by the setup
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix Polynomial

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- Every entry of a job comes from a request and a start. -/
theorem l2weaps_slot (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length)
    {a : ℕ} (ha : a < D[j].rows.length) :
    ∃ (ρ : L2Req x hp plan) (s : Fin (outer x hp)),
      D[j].grp = l2wGroupOf x hp hn source plan hW ρ s ∧ D[j].rows[a] = ρ.pair := by
  have hc0 : 0 < D[j].cols.length := (hG.2.2.1 ⟨j,hj⟩).2.2.2.1
  obtain ⟨ρ,s,-,e2,e3,-⟩ := hG.2.1 ⟨⟨j,hj⟩,(⟨a,ha⟩,⟨0,hc0⟩)⟩
  exact ⟨ρ,s,e2,e3⟩

theorem l2weaps_rem_le (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length) :
    l2weapRem D j ≤ outer x hp := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 ⟨j,hj⟩).2.1
  obtain ⟨ρ,s,e,-⟩ := l2weaps_slot hG hj hr0
  have hm := (l2bk_outer_bounds x hp).1
  have : l2weapRem D j = D[j].grp.rem := by simp [l2weapRem,l2weapGet,List.getElem?_eq_getElem hj]
  rw [this,e]
  simp only [l2wGroupOf,l2Rem]
  have := Nat.div_le_self (mid x hp) 2
  omega

theorem l2weaps_st_lt (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length) :
    l2weapGet D (·.grp.start) 0 j < outer x hp := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 ⟨j,hj⟩).2.1
  obtain ⟨ρ,s,e,-⟩ := l2weaps_slot hG hj hr0
  have : l2weapGet D (·.grp.start) 0 j = D[j].grp.start := by
    simp [l2weapGet,List.getElem?_eq_getElem hj]
  rw [this,e]
  exact s.isLt

theorem l2weaps_pair_lt (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length)
    {a : ℕ} (ha : a < D[j].rows.length) : D[j].rows[a] < x.n*x.n := by
  obtain ⟨ρ,s,-,e⟩ := l2weaps_slot hG hj ha
  rw [e]
  exact Nat.mod_lt _ (Nat.mul_pos hn hn)

/-- The length of a row is at most the stride. -/
theorem l2weaps_len_le (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length) :
    ∑ i ∈ Finset.range (l2weapRem D j*l2Win x hp/outer x hp+1), (l2Win x hp).choose i ≤
      l2wAction.inner^D[j].depth := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 ⟨j,hj⟩).2.1
  have hd := (hG.2.2.1 ⟨j,hj⟩).1
  have hrem : l2weapRem D j = D[j].grp.rem := by simp [l2weapRem,l2weapGet,List.getElem?_eq_getElem hj]
  have hin : l2wInner x hp hW D[j].grp =
      ∑ i ∈ Finset.range (l2weapRem D j*l2Win x hp/outer x hp+1), (l2Win x hp).choose i := by
    unfold l2wInner l2wCapOf
    rw [Fin.sum_univ_eq_sum_range (fun i => (l2Win x hp).choose i),hrem]
  rw [← hin]
  have hdep : D[j].depth = max 1 (Nat.clog l2wAction.inner (l2wInner x hp hW D[j].grp)) := hd
  have h2 := ev_inner_ge
  have h1 := Nat.le_pow_clog (b := l2wAction.inner) (by omega) (l2wInner x hp hW D[j].grp)
  rw [hdep]
  exact h1.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem l2weaps_nr_le (hG : L2WPlanGood x hp hn source plan hW D) {j : ℕ} (hj : j < D.length) :
    l2weapGet D (·.rows.length) 0 j*l2wAction.inner^D[j].depth ≤
      (l2wAction.rows*l2wAction.inner)^D[j].depth := by
  have := (hG.2.2.1 ⟨j,hj⟩).2.2.1
  have e : l2weapGet D (·.rows.length) 0 j = D[j].rows.length := by
    simp [l2weapGet,List.getElem?_eq_getElem hj]
  rw [e,mul_pow]
  exact Nat.mul_le_mul_right _ this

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
# L2 emit, A panels: the pointers of the plan table, as functions of the job
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix Polynomial

noncomputable section

/-- The reads of the plan table of job `j` (row pointer `rp`, group pointer `gp`). -/
def L2weapPtrs {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (live : Set ℤ) (top tab : ℕ)
    (j rp gp : ℕ) : Prop :=
  ∀ _ : j < D.length,
    (mem (tab+8*j) = rp ∧ ((tab+8*j : ℕ) : ℤ) ∈ live) ∧
    (mem (tab+8*j+1) = (l2weapGet D (·.rows.length) 0 j : ℕ) ∧ ((tab+8*j+1 : ℕ) : ℤ) ∈ live) ∧
    (mem (tab+8*j+4) = (l2weapGet D (·.depth) 0 j : ℕ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live) ∧
    (mem (tab+8*j+5) = gp ∧ ((tab+8*j+5 : ℕ) : ℤ) ∈ live) ∧
    (∀ a < l2weapGet D (·.rows.length) 0 j, mem (rp+a) = (l2weapGet D (·.rows.getD a 0) 0 j : ℕ) ∧
      ((rp+a : ℕ) : ℤ) ∈ live ∧ rp+a < top) ∧
    (mem (gp+5) = (if l2weapGet D (·.grp.side) false j then 1 else 0) ∧ ((gp+5 : ℕ) : ℤ) ∈ live ∧ gp+5 < top) ∧
    (mem (gp+6) = (if l2weapGet D (·.grp.opp) false j then 1 else 0) ∧ ((gp+6 : ℕ) : ℤ) ∈ live ∧ gp+6 < top) ∧
    (mem (gp+7) = (l2weapRem D j : ℕ) ∧ ((gp+7 : ℕ) : ℤ) ∈ live ∧ gp+7 < top) ∧
    (mem (gp+8) = (l2weapGet D (·.grp.start) 0 j : ℕ) ∧ ((gp+8 : ℕ) : ℤ) ∈ live ∧ gp+8 < top)

private theorem span_pt {L : Set ℤ} {a : ℕ} {len : ℤ} (h : oracleLightDenseSpan L a len) {z : ℕ}
    (h1 : a ≤ z) (h2 : (z : ℤ) < a+len) : (z : ℤ) ∈ L := by
  have := h ((z : ℤ)-a) (by omega) (by omega)
  rwa [show (a : ℤ)+((z : ℤ)-a) = z by ring] at this

theorem l2weaps_ptrs {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ} {lay B pr top : ℕ}
    (h : L2WPlanAt D lay B mem live pr top) :
    ∃ tab : ℕ, mem (pr+1) = (tab : ℤ) ∧ ((pr+1 : ℕ) : ℤ) ∈ live ∧ tab+8*D.length ≤ top ∧ ∃ rp gp : ℕ → ℕ, ∀ j, L2weapPtrs D mem live top tab j (rp j) (gp j) := by
  obtain ⟨tab,hSg5,hSp5,-,htr,hSpT,hJ⟩ := h
  refine ⟨tab,by simpa using hSg5 1 (by simp),by simpa using span_pt hSp5 (z := pr+1) (by omega) (by push_cast; omega),htr,?_⟩
  have hex : ∀ j, ∃ rp gp : ℕ, L2weapPtrs D mem live top tab j rp gp := by
    intro j
    by_cases hj : j < D.length
    · obtain ⟨rp,cp,gp,hS,hR,-,hGp,hr,-,hgt,hSr,-,hSg⟩ := hJ ⟨j,hj⟩
      refine ⟨rp,gp,fun _ => ?_⟩
      have e0 := hS 0 (by simp)
      have e1 := hS 1 (by simp)
      have e4 := hS 4 (by simp)
      have e5 := hS 5 (by simp)
      simp only [Nat.add_zero,Nat.add_assoc,List.getElem_cons_zero,List.getElem_cons_succ] at e0 e1 e4 e5
      have l : ∀ i < 8, ((tab+8*j+i : ℕ) : ℤ) ∈ live := fun i hi =>
        span_pt hSpT (by omega) (by push_cast; omega)
      have gl : ∀ i < 10, ((gp+i : ℕ) : ℤ) ∈ live := fun i hi =>
        span_pt hSg (by omega) (by push_cast; omega)
      have g5 := hGp 5 (by simp [l2wGroupWords])
      have g6 := hGp 6 (by simp [l2wGroupWords])
      have g7 := hGp 7 (by simp [l2wGroupWords])
      have g8 := hGp 8 (by simp [l2wGroupWords])
      simp only [l2wGroupWords,List.getElem_cons_zero,List.getElem_cons_succ] at g5 g6 g7 g8
      simp only [Fin.getElem_fin] at e1 e4 g5 g6 g7 g8 hr hR hSr
      have hg : ∀ {α : Type} (f : L2WJob M k → α) (a : α), l2weapGet D f a j = f D[j] := by
        intro α f a; simp [l2weapGet,List.getElem?_eq_getElem hj]
      have hgr : l2weapRem D j = D[j].grp.rem := hg (·.grp.rem) 0
      rw [hg (·.rows.length) 0,hg (·.depth) 0,hg (·.grp.side) false,hg (·.grp.opp) false,hgr,
        hg (·.grp.start) 0]
      refine ⟨⟨e0,by simpa using l 0 (by norm_num)⟩,⟨e1,by simpa [add_assoc] using l 1 (by norm_num)⟩,
        ⟨e4,by simpa [add_assoc] using l 4 (by norm_num)⟩,⟨e5,by simpa [add_assoc] using l 5 (by norm_num)⟩,
        fun a ha => ?_,⟨g5,gl 5 (by norm_num),by omega⟩,⟨g6,gl 6 (by norm_num),by omega⟩,
        ⟨g7,gl 7 (by norm_num),by omega⟩,⟨g8,gl 8 (by norm_num),by omega⟩⟩
      rw [hg (fun x => x.rows.getD a 0) 0]
      refine ⟨?_,span_pt hSr (by omega) (by push_cast; omega),by omega⟩
      have := hR ⟨a,ha⟩
      simpa [List.getElem?_eq_getElem ha] using this
    · exact ⟨0,0,fun h => absurd h hj⟩
  choose rp gp hP using hex
  exact ⟨rp,gp,hP⟩

end

end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
theorem frontierH2_C2L_loads_done : stub_pi% @frontierH2_C2L_loads.stmt := by
  intro w hw jobs base total tracked layout m last hb hc hPrep _hSteps
  have hK : H2C2LKernel := frontierH2_C2L_kernel_done frontierH2_C2L_relay_done frontierH2_C2L_gather_done
    (frontierH2_C2L_core_done (frontierH2_C2L_transform_done frontierH2_C2L_eval_done) frontierH2_C2L_pointwise_done)
    frontierH2_C2L_batchRead_done frontierH2_C2L_scatter_done
  exact (frontierH2_C2L_dispatch_done hK hw jobs base total tracked layout m hb hc hPrep).covered _
    subset_rfl
/-- C2 with C2L discharged by the phases above. -/
theorem frontierH2_C2_dispatchTrace_final : stub_pi% @frontierH2_C2_dispatchTrace.stmt :=
  frontierH2_C2_of_loads frontierH2_C2L_loads_done
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- (glue) The bank procedure meets `LowBankProgram.spec`. -/
theorem frontierL2B_spec {ps : PlanStage} (prep : L2BPrep ps) :
    ∀ (base : ℕ) (P : Program), Installed P base (l2bLib prep base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (l2bNeed prep (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr ragged lengths : ℕ),
        t ≤ l2bTime prep (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ stop ≤ hdr ∧
        LowBankReady x hp hn source plan lim out.mem live' hdr ragged lengths ∧
        ∀ z < stop, out.mem z = mem z := by
  intro base P hInst lim d x _ hp hn source mem live fr plan stop hIn hNeed
  set pars := foldedScratchOracleTask.pars x with hpars
  have hNeedPrep : (prep.need pars).Ok lim stop (d+1) :=
    hNeed.mono le_rfl le_rfl (by change d+1+_ ≤ d+((prep.need pars).depth+6); omega)
  have hDepth : d+6 ≤ lim.depth := by
    have := hNeed.depth
    change d+((prep.need pars).depth+6) ≤ lim.depth at this
    omega
  have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hNeed.space
  obtain ⟨body₁,hBody₁,out₁,t₁,live₁,rec,ht₁,hExec₁,hRet₁,hFrame₁,hReady⟩ :=
    prep.spec (base+14) P (l2bLib_prep hInst) lim (d+1) x hp hn source mem live fr plan stop
      hIn hNeedPrep
  obtain ⟨hdrL,ragged,lengths,packed,target,hStopHdr,hStopRag,hRagRec,hPackMax,hRecSeg,hRecLive,
    hRagZero,hRagLive,hTransfer,hTile⟩ := hReady
  obtain ⟨w,V,bias,lower,bound,total,jobs,base',stage,init,hw1,hw12,hwMax,hPre,hV,hLowHdr,hHdrLower,
    hLowerBias,hBiasBound,hSeg,hHdrLive,hStage81,hStageTop,hInitMap,hFoot,hLayout,hBaseC,hCountC,
    hPrepd,hZero,hSum,hRange,hStepsLe⟩ := hTile
  obtain ⟨n,last,final,hnLe,hRun,hTrace,hInitFinal,hTracked⟩ :=
    frontierH2_C2_dispatchTrace_final (by omega) jobs base' total (h2Tracked stage packed) init hLayout
      (h2RawMem w bias out₁.mem) hBaseC hCountC hPrepd hFoot
  have hw0 : 0 < w := by omega
  have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
  have hPow12 : (2 : ℤ)^11 ≤ (2 : ℤ)^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLinked := l2b_linked hInst
  have hDispatch : P[base+2]? = some (oracleLightWordDispatchBody (h2Procs base) h2Raw) := by
    simpa [l2bLib] using l2bLib_get hInst 2 (by omega)
  have hUntil : P[base+1]? = some (oracleLightWordUntilBody (base+2)) := by
    simpa [l2bLib] using l2bLib_get hInst 1 (by omega)
  have hBack : P[base+13]? = some h2ReadbackBody := by
    simpa [l2bLib] using l2bLib_get hInst 13 (by omega)
  have hWordPre : (4*V+4*2^w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
  have hBiasWord : (bias : ℤ) ≤ lim.word := by
    have : (bias : ℤ) ≤ lim.space := by
      exact_mod_cast (Nat.le_add_right _ _).trans (hBiasBound.trans hBoundSpace)
    omega
  have hCodeWord : (h2Raw.length : ℤ) ≤ lim.word := by
    rw [h2Raw_length]
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hJumpWord : ∀ i target, EndStatement.Instr.bltz i target ∈ h2Raw → (target : ℤ) ≤ lim.word :=
    fun i target h => (by exact_mod_cast frontierH2_C2_jumps i target h : (target : ℤ) ≤ h2Raw.length).trans
      hCodeWord
  have hHeap₁ : OracleWordTrackedHeap bias lower bound init out₁.mem (h2RawMem w bias out₁.mem) := by
    intro z _ _ _ hz
    obtain ⟨_,hlo,hhi⟩ := hInitMap z hz
    exact (BitVec.toInt_ofInt_eq_self hw0 hlo hhi).symm
  have hSafe : OracleWordSafeTrace h2Raw bias lower bound V n
      (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w) ⟨h2Raw.length,last⟩ :=
    OracleWordSafeTrace.of_static hw0 hLowerBias hBiasBound hV
      (fun ins hins a ha => h2_valid hLowerBias hBiasBound
        (lt_of_lt_of_le (frontierH2_C4_literals ins hins a ha) hPow12)) hRun
  have hBefore := OracleWordBeforeExit.of_steps (raw := h2Raw)
    (last := (⟨h2Raw.length,last⟩ : Cfg w)) le_rfl hRun
  obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hHeap₂,hKept₂,hLive₂⟩ :=
    frontierH2_C1_untilInitialized (live := live₁) (d := d+1) (h2Procs base) hLinked hDispatch (by omega) hw1 hPre
      hBiasWord hCodeWord hJumpWord hHeap₁ hTrace hSafe hBefore
      (fun z hz _ => (hInitMap z hz).1)
  -- layout facts
  set stageL := oracleWordAddress bias stage with hstageL
  have hStageNN : -(bias : ℤ) ≤ stage := by omega
  have hStageCast : (stageL : ℤ) = bias+stage := oracleWordAddress_cast hStageNN
  have hHalfLe : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
  have hLowerBias' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by rw [hHalfLe]; exact_mod_cast hLowerBias
  have hBiasBound' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by rw [hHalfLe]; exact_mod_cast hBiasBound
  have hBoundSpace' : (bound : ℤ) ≤ lim.space := by exact_mod_cast hBoundSpace
  have hStageAddr (c : ℕ) (hc : c < packed) : oracleWordAddress bias (stage+c) = stageL+c := by
    have h := oracleWordAddress_cast (bias := bias) (z := stage+c) (by omega)
    have : ((oracleWordAddress bias (stage+c) : ℕ) : ℤ) = ((stageL+c : ℕ) : ℤ) := by
      push_cast; rw [h,hStageCast]; ring
    exact_mod_cast this
  have hStageValid (c : ℕ) (hc : c < packed) : OracleWordAddressValid bias lower bound (stage+c) := by
    refine h2_valid hLowerBias hBiasBound ?_
    rw [abs_lt]; constructor <;> omega
  have hStageFinal (c : ℕ) (hc : c < packed) : stage+c ∈ final :=
    hInitFinal (hFoot (Or.inl (Or.inr ⟨c,hc,rfl⟩)))
  have hStageVal (c : ℕ) (hc : c < packed) : out₂.mem (stageL+c) = target c := by
    obtain ⟨hz,hzb,hzl⟩ := hStageValid c hc
    have hv := hHeap₂ (stage+c) hz hzb hzl (hStageFinal c hc)
    rw [hStageAddr c hc] at hv
    rw [hv]
    change (last (stage+c)).toInt = _
    rw [hTracked _ ⟨c,hc,rfl⟩,hSum c hc]
    have h0 : h2RawMem w bias out₁.mem (stage+c) = 0 := by
      simp [h2RawMem,hZero c hc]
    rw [h0]
    simpa using BitVec.toInt_ofInt_eq_self hw0 (hRange c hc).1 (hRange c hc).2
  have hRecLower : rec+8 ≤ lower := by omega
  have hRagVal (c : ℕ) (hc : c < packed) : out₂.mem (ragged+c) = 0 := by
    rw [hKept₂ (ragged+c) (by omega)]
    exact hRagZero c hc
  have hKeep₁ := hExec₁.keeps
  have hKeep₂ := hExec₂.keeps
  obtain ⟨out₃,t₃,live₃,ht₃,hExec₃,hBackVal,hBackFrame⟩ :=
    frontierH2_C3_readback_done (P := P) (d := d+1) (mem := out₂.mem) (live := live₂) (hi := ragged)
      (stage := stageL) (width := packed)
      (by have : (ragged : ℤ)+packed ≤ stageL := by omega
          exact_mod_cast this)
      (by have : (stageL : ℤ)+packed ≤ lim.space := by omega
          exact_mod_cast this)
      hSpaceWord
      (fun i h0 h1 => hKeep₂ (hRagLive i h0 h1))
      (by
        intro i h0 h1
        obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have hc : c < packed := by exact_mod_cast h1
        have := hLive₂ _ (hStageFinal c hc) (hStageValid c hc)
        rw [hStageAddr c hc] at this
        exact_mod_cast this)
      (by
        intro c hc
        rw [hRagVal c hc,hStageVal c hc,zero_add]
        obtain ⟨h1,h2⟩ := hRange c hc
        have h3 : (2 : ℤ)^(w-1) ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [abs_le]; constructor <;> omega)
  have hKeep₃ := hExec₃.keeps
  -- record and header words
  have hR0 : out₁.mem rec = (hdrL : ℤ) := hRecSeg 0 (by simp)
  have hR1 : out₁.mem (rec+1) = (ragged : ℤ) := hRecSeg 1 (by simp)
  have hSeg' (i : ℕ) (hi6 : i < 6) := hSeg i (by simp; omega)
  have hH0 : out₁.mem (rec+2) = bias := hSeg' 0 (by omega)
  have hH1 : out₁.mem (rec+2+1) = bound := hSeg' 1 (by omega)
  have hH2 : out₁.mem (rec+2+2) = ((2^(w-1) : ℕ) : ℤ) := hSeg' 2 (by omega)
  have hH3 : out₁.mem (rec+2+3) = ((2^w : ℕ) : ℤ) := hSeg' 3 (by omega)
  have hH4 : out₁.mem (rec+2+4) = (stageL : ℤ) := hSeg' 4 (by omega)
  have hH5 : out₁.mem (rec+2+5) = (packed : ℤ) := hSeg' 5 (by omega)
  have hRecSpace : rec+8 ≤ lim.space := by omega
  have hHdrLive' (i : ℕ) (hi6 : i < 6) : ((rec+2 : ℕ) : ℤ)+i ∈ live₁ :=
    hHdrLive i (by omega) (by exact_mod_cast hi6)
  have hRecLive' (i : ℕ) (hi2 : i < 2) : (rec : ℤ)+i ∈ live₁ :=
    hRecLive i (by omega) (by exact_mod_cast hi2)
  have h2wWord : ((2^w : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have h1083 : (1083 : ℤ) ≤ lim.word := by
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hRecWord : (rec : ℤ)+8 ≤ lim.word := by
    have : ((rec+8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRecSpace
    push_cast at this
    omega
  -- the four statements
  let L := slabArgVals x hp fr ++ [(stop : ℤ)]
  let σ₀ : State := ⟨frame L,mem⟩
  let σ₁ : State := ⟨Function.update σ₀.loc 14 (out₁.loc 0),out₁.mem⟩
  let σ₂ : State := ⟨Function.update σ₁.loc 15 (out₂.loc 0),out₂.mem⟩
  let σ₃ : State := ⟨Function.update σ₂.loc 15 (out₃.loc 0),out₃.mem⟩
  have hE1 : OracleNativeInitializedExec lim P d (.call (base+14+prep.entry) (slabArgs ++ [v 13]) 14)
      σ₀ σ₁ (((slabArgs ++ [v 13]).map Expr.cost).sum+2+t₁) live live₁ := by
    refine .call (slabArgs13_safe lim σ₀) (slabArgs13_reads σ₀ live) hBody₁ (by omega) ?_
    rw [slabArgs13_map σ₀ L (by simp [L,slabArgVals_length]) (fun _ _ => rfl)]
    exact hExec₁
  have hLoc14₁ : σ₁.loc 14 = rec := by simp [σ₁,hRet₁]
  have hE2 : OracleNativeInitializedExec lim P d
      (.call (base+1) [k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] 15)
      σ₁ σ₂ (18+2+t₂) live₁ live₂ := by
    refine .call ?_ ?_ hUntil (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc14₁] <;> (try omega) <;>
        exact ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc14₁]
      · simpa using hHdrLive' 0 (by omega)
      · have := hHdrLive' 1 (by omega); push_cast at this ⊢; convert this using 1; ring
      · have := hHdrLive' 2 (by omega); push_cast at this ⊢; convert this using 1; ring
      · have := hHdrLive' 3 (by omega); push_cast at this ⊢; convert this using 1; ring
    · have hArgs : ([k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] :
          List Expr).map (·.val σ₁) =
          oracleLightWordHandlerLocals (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w).pc bias bound w ++
            [((⟨h2Raw.length,last⟩ : Cfg w).pc : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc14₁,
          oracleLightWordHandlerLocals,h2Raw_length,List.cons_append,List.nil_append]
        have e2 : ((rec : ℤ)+(2 : ℕ)).toNat = rec+2 := by omega
        have e3 : ((rec : ℤ)+(3 : ℕ)).toNat = rec+2+1 := by omega
        have e4 : ((rec : ℤ)+(4 : ℕ)).toNat = rec+2+2 := by omega
        have e5 : ((rec : ℤ)+(5 : ℕ)).toNat = rec+2+3 := by omega
        change [((0 : ℕ) : ℤ),out₁.mem ((rec : ℤ)+(2 : ℕ)).toNat,out₁.mem ((rec : ℤ)+(3 : ℕ)).toNat,
          out₁.mem ((rec : ℤ)+(4 : ℕ)).toNat,out₁.mem ((rec : ℤ)+(5 : ℕ)).toNat,((1083 : ℕ) : ℤ)] = _
        rw [e2,e3,e4,e5,hH0,hH1,hH2,hH3]
      rw [hArgs]
      exact hExec₂
  have hKeptRec (i : ℕ) (hi8 : i < 8) : out₂.mem (rec+i) = out₁.mem (rec+i) := hKept₂ _ (by omega)
  have hLoc14₂ : σ₂.loc 14 = rec := by simp [σ₂,σ₁,hRet₁]
  have hE3 : OracleNativeInitializedExec lim P d
      (.call (base+13) [M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] 15) σ₂ σ₃ (12+2+t₃)
      live₂ live₃ := by
    refine .call ?_ ?_ hBack (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc14₂] <;>
        exact ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc14₂]
      · exact_mod_cast hKeep₂ (hRecLive' 1 (by omega))
      · have := hKeep₂ (hHdrLive' 4 (by omega)); push_cast at this ⊢; convert this using 1; ring
      · have := hKeep₂ (hHdrLive' 5 (by omega)); push_cast at this ⊢; convert this using 1; ring
    · have hArgs : ([M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] : List Expr).map (·.val σ₂) =
          [(ragged : ℤ),(stageL : ℤ),(packed : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc14₂]
        have e1 : ((rec : ℤ)+(1 : ℕ)).toNat = rec+1 := by omega
        have e6 : ((rec : ℤ)+(6 : ℕ)).toNat = rec+(2+4) := by omega
        have e7 : ((rec : ℤ)+(7 : ℕ)).toNat = rec+(2+5) := by omega
        change [out₂.mem ((rec : ℤ)+(1 : ℕ)).toNat,out₂.mem ((rec : ℤ)+(6 : ℕ)).toNat,
          out₂.mem ((rec : ℤ)+(7 : ℕ)).toNat] = _
        rw [e1,e6,e7,hKeptRec 1 (by omega),hKeptRec (2+4) (by omega),hKeptRec (2+5) (by omega),
          ← Nat.add_assoc,← Nat.add_assoc,hR1,hH4,hH5]
      rw [hArgs]
      exact hExec₃
  have hLoc14₃ : σ₃.loc 14 = rec := by simp [σ₃,σ₂,σ₁,hRet₁]
  have hRecOut : out₃.mem rec = (hdrL : ℤ) := by
    rw [hBackFrame rec (Or.inr (by omega)),hKept₂ rec (by omega),hR0]
  have hE4 : OracleNativeInitializedExec lim P d (.set 0 (M (v 14))) σ₃
      { σ₃ with loc := Function.update σ₃.loc 0 ((M (v 14)).val σ₃) } (2+1) live₃ live₃ := by
    refine .set ?_ ?_
    · simp [Expr.Safe,Expr.val,Limits.Addr,hLoc14₃]; omega
    · simp only [OracleNativeExpressionReads,Expr.val,hLoc14₃]
      exact ⟨trivial,by simpa using hKeep₃ (hKeep₂ (hRecLive' 0 (by omega)))⟩
  refine ⟨l2bBody (base+14+prep.entry) (base+1) (base+13),
    by simpa [l2bLib] using l2bLib_get hInst 0 (by omega),_,_,live₃,hdrL,ragged,lengths,?_,
    .seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,hStopHdr,?_,?_⟩
  · have hc : ((slabArgs ++ [v 13]).map Expr.cost).sum = 14 := by decide +kernel
    have hRunLe : t₂ ≤ h2RunTime (prep.wMax pars) (prep.steps pars) := by
      have ht₂' : t₂ ≤ oracleLightWordUntilTime w 1083 n := h2Raw_length ▸ ht₂
      exact ht₂'.trans (h2_untilTime_mono hwMax (hnLe.trans hStepsLe))
    have hBackLe : t₃ ≤ h2BackTime (prep.widthMax pars) := by
      refine ht₃.trans ?_
      unfold h2BackTime
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 30 hPackMax) 30
    rw [← hpars] at ht₁
    rw [hc]
    unfold l2bTime
    omega
  · change ((M (v 14)).val σ₃) = _
    simp only [Expr.val,hLoc14₃]
    simpa using hRecOut
  · refine hTransfer out₃.mem live₃ (hKeep₂.trans hKeep₃) ?_ ?_
    · intro z hz hOut
      rw [hBackFrame z hOut,hKept₂ z (by omega)]
    · intro c hc
      rw [hBackVal c hc,hRagVal c hc,hStageVal c hc,zero_add]
  · intro z hz
    change out₃.mem z = mem z
    rw [hBackFrame z (Or.inl (by omega)),hKept₂ z (by omega)]
    exact hFrame₁ z hz
/-- The bank program from the preparation. -/
theorem frontierL2_bankProgram_of_prep {ps : PlanStage} (prep : L2BPrep ps) :
    Nonempty (LowBankProgram ps) :=
  ⟨{ lib := l2bLib prep, entry := 0, time := l2bTime prep, need := l2bNeed prep,
     need_poly := l2bNeed_poly prep, charge := l2b_charge prep,
     spec := frontierL2B_spec prep }⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Polynomial
noncomputable section
theorem l2wbr_step_cell (right : Bool) (D t H inB : ℕ) (W μ : ℕ → ℤ) (hD : 1 ≤ D)
    (hW : ∀ j < 12*H*(2^t*2^t*D), μ (inB+j) = W j) (h b a g : ℕ) (hh : h < H) (hb : b < 2*2^t)
    (ha : a < 2*2^t) (hg : g < D) :
    l2wbrStep right D t W (((h*(2*2^t)+b)*(2*2^t)+a)*D+g) =
      l2wbrCell right (decide (2^t ≤ a)) (decide (2^t ≤ b)) (2^t*2^t*D)
        (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D) g μ := by
  have hP : 0 < 2^t := Nat.two_pow_pos t
  obtain ⟨d1, d2⟩ := l2wbr_divmod (k := (h*(2*2^t)+b)*(2*2^t)+a) hg
  have hm : 0 < 2*2^t := by omega
  obtain ⟨e1, e2⟩ := l2wbr_divmod (D := 2*2^t) (k := h*(2*2^t)+b) (g := a) ha
  obtain ⟨f1, f2⟩ := l2wbr_divmod (D := 2*2^t) (k := h) (g := b) hb
  have hbl : b%2^t < 2^t := Nat.mod_lt _ hP
  have hal : a%2^t < 2^t := Nat.mod_lt _ hP
  have key : ∀ δ g' : ℕ, δ < 12 → g' < D →
      μ (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D+g'+δ*(2^t*2^t*D)) =
      W (l2wbrEnc (2^t) D (12*h+δ) (b%2^t) (a%2^t) g') := by
    intro δ g' hδ hg'
    have hlt : l2wbrEnc (2^t) D (12*h+δ) (b%2^t) (a%2^t) g' < 12*H*(2^t*2^t*D) := by
      unfold l2wbrEnc
      have hx : 12*h+δ < 12*H := by omega
      have := l2wbr_enc_lt hx hbl hal hg'
      calc _ < 12*H*2^t*2^t*D := this
        _ = 12*H*(2^t*2^t*D) := by ring
    rw [← hW _ hlt]
    congr 1
    unfold l2wbrEnc
    ring
  have hcell : l2wbrCell right (decide (2^t ≤ a)) (decide (2^t ≤ b)) (2^t*2^t*D)
        (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D) g μ =
      ∑ d : Fin 12, (l2wbrC0 right (decide (2^t ≤ a)) (decide (2^t ≤ b)) d *
          μ (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D+g+d.val*(2^t*2^t*D)) +
        if 1 ≤ g then l2wbrC1 right (decide (2^t ≤ a)) (decide (2^t ≤ b)) d *
          μ (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D+(g-1)+d.val*(2^t*2^t*D)) else 0) :=
    (l2wbr_prog_eq_done right (decide (2^t ≤ a)) (decide (2^t ≤ b))
      (fun δ => μ (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D+g+δ*(2^t*2^t*D)))
      (fun δ => μ (inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D+(a%2^t)*D+(g-1)+δ*(2^t*2^t*D))) g).symm
  rw [hcell]
  unfold l2wbrStep
  simp only [d1, d2, e1, e2, f1, f2]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [key d.val g d.isLt hg]
  by_cases h1 : 1 ≤ g
  · rw [if_pos h1, if_pos h1, key d.val (g-1) d.isLt (by omega)]
  · rw [if_neg h1, if_neg h1]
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
open Classical
noncomputable section
section Groups
variable {M k : ℕ}
end Groups
section Parts
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}
end Parts
/-- (composition, proved) `frontierL2W_panelFits` from the parts. -/
theorem frontierL2W_panelFits_of_parts : stub_pi% @frontierL2W_panelFits.stmt := by
  intro pairC
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits_done pairC
  obtain ⟨KB,NB,gB,hB⟩ := frontierL2W_bankFits_done pairC
  obtain ⟨Nw,hWide⟩ := l2w_cols_wide_done
  refine ⟨8*l2wAction.inner*(KE+KB),max (max NE NB) Nw,l2wPanelCrude pairC,?_⟩
  intro x _ hp hn source plan _ hW D hG hD
  have hEnt := l2w_entries_le_done hD
  unfold h2Clock
  split_ifs with hR
  · have hRE : h2Regular NE (foldedScratchOracleTask.pars x) :=
      h2Regular_mono ((le_max_left _ _).trans (le_max_left _ _)) hR
    have hRB : h2Regular NB (foldedScratchOracleTask.pars x) :=
      h2Regular_mono ((le_max_right _ _).trans (le_max_left _ _)) hR
    have hRw : h2Regular Nw (foldedScratchOracleTask.pars x) := h2Regular_mono (le_max_right _ _) hR
    have h1 := l2w_grid_le_done hD (hWide x hp hn source plan hW D hRw hD)
    have hInv := l2w_inventory_done hD 1 zero_le_one
    simp only [Real.rpow_one] at hInv
    have hInvN : ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g ≤
        l2wBankWork x hp plan := by
      have h := hInv.trans (l2w_startupCount_le_bank x hp plan)
      exact_mod_cast h
    have hE' := hE x hp plan hG
    have hB' := hB x hp plan hG
    simp only [h2Clock,hRE,hRB,ite_true,Nat.add_zero] at hE' hB'
    calc (D.map l2wPanelWork).sum ≤ _ := h1
      _ ≤ 8*l2wAction.inner*(KE*(h2Env (foldedScratchOracleTask.pars x)+1)+
          KB*(h2Env (foldedScratchOracleTask.pars x)+1)) := by
          gcongr
          · exact hEnt.trans hE'
          · exact hInvN.trans hB'
      _ = _ := by ring
  · have hc := l2w_panel_crude_done hD
    have hEp : l2wEntries D ≤ (⌈(10107/1000 : ℝ)*((h2Mid (foldedScratchOracleTask.pars x) : ℕ) : ℝ)⌉₊-
        h2Mid (foldedScratchOracleTask.pars x))*l2WidthMax pairC (foldedScratchOracleTask.pars x) :=
      hEnt.trans (Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG))
    refine hc.trans (le_trans ?_ (Nat.le_add_left _ _))
    unfold l2wPanelCrude
    exact Nat.mul_le_mul hEp (Nat.add_le_add_left (Nat.mul_le_mul_left _ hEp) _)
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
noncomputable section
/-- (dispatch, proved from the two math parts) `7+Σ charge ≤ Σ fuelTerm+154·(w_max+1)·entries+7`. -/
theorem l2w_dispatchFits (pairC W : ℕ) : L2WCostFits pairC W (fun T =>
    7+∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) := by
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits_done pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits_done pairC W
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin 1 154 7 KF NF KB NB 0 0 gF gB (fun _ => 0)
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · simp only [h0,Finset.range_zero,Finset.sum_empty]
    omega
  · have hTot := hR.1
    have hFS := hF x hp hn source plan hW D hG hD
    have hBS := hB x hp plan hG
    have hEnt := l2w_entries_le_done hD
    set S := ∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel
    have hjob : ∀ i : Fin D.length,
        ((selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel : ℕ) : ℝ) ≤
          l2wFuelTerm D[i]+(((16*T.w+154)*(D[i].rows.length*D[i].cols.length) : ℕ) : ℝ) := by
      intro i
      obtain ⟨-,-,-,-,-,-,hCount,-⟩ := hR.2 i
      obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 i
      have hpos : 1 ≤ D[i].rows.length*D[i].cols.length := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
      have hb := hbits i (by rw [hTot]; exact i.2)
      have h1 := l2w_job_fuel_le hD hR i
      have h2 : (16*(T.jobs i).d.bits+52)*(T.jobs i).b.count+73+29 ≤
          (16*T.w+154)*(D[i].rows.length*D[i].cols.length) := by
        rw [hCount]
        have := Nat.mul_le_mul_right (D[i].rows.length*D[i].cols.length)
          (show 16*(T.jobs i).d.bits+52 ≤ 16*T.w+52 by omega)
        nlinarith
      have h3 := l2w_charge_le (T.jobs i).b.count (T.jobs i).fuel
      have h3' : ((selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel : ℕ) : ℝ) ≤
          (((T.jobs i).fuel : ℕ) : ℝ)+29 := by exact_mod_cast h3
      have h2' : ((((16*(T.jobs i).d.bits+52)*(T.jobs i).b.count+73 : ℕ)) : ℝ)+29 ≤
          (((16*T.w+154)*(D[i].rows.length*D[i].cols.length) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hSum : (S : ℝ) ≤ (D.map l2wFuelTerm).sum+(((16*T.w+154)*l2wEntries D : ℕ) : ℝ) := by
      have eS : S = ∑ i : Fin D.length,
          selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel := by
        simp only [S]; rw [hTot,Finset.sum_range]
      rw [eS,Nat.cast_sum,← Fin.sum_univ_fun_getElem D l2wFuelTerm,l2wEntries,
        ← Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length),Finset.mul_sum,
        Nat.cast_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hjob i
    have hE2 : (16*T.w+154)*l2wEntries D ≤ 154*h2Clock KB NB gB pars := by
      calc (16*T.w+154)*l2wEntries D ≤ 154*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) := by
            have := Nat.mul_le_mul (show 16*T.w+154 ≤ 154*(h2WMax W pars+1) by omega) hEnt
            linarith
        _ ≤ _ := Nat.mul_le_mul_left _ hBS
    have hReal : ((7+S : ℕ) : ℝ) ≤ ((1*h2Clock KF NF gF pars+154*h2Clock KB NB gB pars+
        h2Clock 0 0 (fun _ => 0) pars+7 : ℕ) : ℝ) := by
      have hE2' : (((16*T.w+154)*l2wEntries D : ℕ) : ℝ) ≤ ((154*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        exact_mod_cast hE2
      push_cast at hE2' hSum ⊢
      have : (0 : ℝ) ≤ (h2Clock 0 0 (fun _ => 0) pars : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast hReal
/-- The entries term: `(w+66)·entries ≤ 66·(h2WMax+1)·outer·l2Packed`. -/
theorem l2w_wEntries_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hD : L2WPlanGood x hp hn source plan hW D)
    {w W : ℕ} (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    (w+66)*l2wEntries D ≤
      66*((h2WMax W (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan)) := by
  have hEnt := l2w_entries_le_done hD
  have := Nat.mul_le_mul (show w+66 ≤ 66*(h2WMax W (foldedScratchOracleTask.pars x)+1) by omega) hEnt
  linarith
/-- (dense, proved from the panel, fuel and bits parts)
`h2QDenseTime ≤ K·Σ fuelTerm+Σ panelWork+66·(w_max+1)·entries+1`. -/
theorem l2w_denseFits (pairC W : ℕ) : L2WCostFits pairC W h2QDenseTime := by
  obtain ⟨KP,NP,gP,hP⟩ := frontierL2W_panelFits_of_parts pairC
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits_done pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits_done pairC W
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin l2wArenaK 66 1 KF NF KB NB KP NP gF gB gP
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hReg : T.hi-T.lo ≤ l2wRegion T := hL.2.2.2.2.2.2.2.2.2.2.1
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · unfold h2QDenseTime
    unfold l2wRegion at hReg
    rw [h0] at hReg ⊢
    simp only [Finset.range_zero,Finset.sum_empty] at hReg ⊢
    omega
  · have hTot := hR.1
    have hPan : (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars := hP x hp hn source plan hW D hG hD
    have hFS : (D.map l2wFuelTerm).sum ≤ (h2Clock KF NF gF pars : ℝ) := hF x hp hn source plan hW D hG hD
    have hBS : (h2WMax W pars+1)*(outer x hp*l2Packed x hp plan) ≤ h2Clock KB NB gB pars :=
      hB x hp plan hG
    have hCells := l2w_cellsSum_le hD hR hbits
    have hWE : (T.w+66)*l2wEntries D ≤ 66*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) :=
      l2w_wEntries_le hD hw
    have hrest : h2QDenseTime T ≤ l2wRegion T+1+((D.map l2wPanelWork).sum+22*l2wEntries D) := by
      unfold h2QDenseTime
      dsimp only
      rw [hTot,Finset.sum_range]
      have h1 : ∑ i : Fin D.length, (((T.jobs i).p.rows*(T.jobs i).p.inner)^(T.jobs i).p.depth+
          ((T.jobs i).p.inner*(T.jobs i).p.cols)^(T.jobs i).p.depth+2*(T.jobs i).b.count+20) ≤
          ∑ i : Fin D.length, (l2wPanelWork D[i]+22*(D[i].rows.length*D[i].cols.length)) :=
        Finset.sum_le_sum fun i _ => l2w_job_dense_le hD hR i
      have e1 : ∑ i : Fin D.length, (l2wPanelWork D[i]+22*(D[i].rows.length*D[i].cols.length)) =
          (D.map l2wPanelWork).sum+22*l2wEntries D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,l2wEntries]
        congr 1
        · exact Fin.sum_univ_fun_getElem D l2wPanelWork
        · congr 1; exact Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length)
      omega
    have hReal : (h2QDenseTime T : ℝ) ≤ ((l2wArenaK*h2Clock KF NF gF pars+
        66*h2Clock KB NB gB pars+h2Clock KP NP gP pars+1 : ℕ) : ℝ) := by
      have a1 : (h2QDenseTime T : ℝ) ≤ (l2wRegion T : ℝ)+1+((D.map l2wPanelWork).sum : ℝ)+
          ((22*l2wEntries D : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hrest; push_cast at this ⊢; linarith
      have a2 : ((D.map l2wPanelWork).sum : ℝ) ≤ (h2Clock KP NP gP pars : ℝ) := by exact_mod_cast hPan
      have a3 : (((T.w+44)*l2wEntries D : ℕ) : ℝ)+((22*l2wEntries D : ℕ) : ℝ) ≤
          ((66*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        have : (T.w+44)*l2wEntries D+22*l2wEntries D ≤ 66*h2Clock KB NB gB pars := by
          have h1 := Nat.mul_le_mul_left 66 hBS
          have h2 : (T.w+44)*l2wEntries D+22*l2wEntries D = (T.w+66)*l2wEntries D := by ring
          omega
        exact_mod_cast this
      have a4 : (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum ≤
          (l2wArenaK : ℝ)*(h2Clock KF NF gF pars : ℝ) :=
        mul_le_mul_of_nonneg_left hFS (Nat.cast_nonneg _)
      push_cast at hCells a1 a2 a3 ⊢
      linarith
    exact_mod_cast hReal
/-- (tile, proved from the panel, fuel and bits parts)
`h2QTileTime ≤ K·Σ fuelTerm+106·Σ panelWork+c·entries+w+2`. -/
theorem l2w_tileFits (pairC W : ℕ) : L2WCostFits pairC W h2QTileTime := by
  obtain ⟨KP,NP,gP,hP⟩ := frontierL2W_panelFits_of_parts pairC
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits_done pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits_done pairC W
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits_done pairC
  obtain ⟨K₁,N₁,g₁,hc₁⟩ := l2w_clock_lin l2wArenaK 66 2 KF NF KB NB (2*W) 1 gF gB (h2WMax W)
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin 106 l2wTileC 0 KP NP KE NE K₁ N₁ gP gE g₁
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hReg : T.hi-T.lo ≤ l2wRegion T := hL.2.2.2.2.2.2.2.2.2.2.1
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  have hwC : T.w ≤ h2Clock (2*W) 1 (h2WMax W) pars := hw.trans (l2w_wMax_clock W pars)
  have hc1 := hc₁ pars
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · unfold h2QTileTime
    unfold l2wRegion at hReg
    rw [h0] at hReg ⊢
    simp only [Finset.range_zero,Finset.sum_empty] at hReg ⊢
    omega
  · have hTot := hR.1
    have hPan : (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars := hP x hp hn source plan hW D hG hD
    have hFS : (D.map l2wFuelTerm).sum ≤ (h2Clock KF NF gF pars : ℝ) := hF x hp hn source plan hW D hG hD
    have hBS : (h2WMax W pars+1)*(outer x hp*l2Packed x hp plan) ≤ h2Clock KB NB gB pars :=
      hB x hp plan hG
    have hEnt : l2wEntries D ≤ h2Clock KE NE gE pars := (l2w_entries_le_done hD).trans (hE x hp plan hG)
    have hCells := l2w_cellsSum_le hD hR hbits
    have hWE : (T.w+66)*l2wEntries D ≤ 66*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) :=
      l2w_wEntries_le hD hw
    have hrest : h2QTileTime T ≤ l2wRegion T+2+T.w+
        (106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D) := by
      unfold h2QTileTime
      rw [hTot,Finset.sum_range]
      have h1 : ∑ i : Fin D.length, h2QJobDescTime (T.jobs i) ≤
          ∑ i : Fin D.length, (106*l2wPanelWork D[i]+l2wTileC*(D[i].rows.length*D[i].cols.length)) :=
        Finset.sum_le_sum fun i _ => l2w_job_tile_le hD hR i
      have e1 : ∑ i : Fin D.length, (106*l2wPanelWork D[i]+l2wTileC*(D[i].rows.length*
          D[i].cols.length)) = 106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,l2wEntries]
        congr 1
        · congr 1; exact Fin.sum_univ_fun_getElem D l2wPanelWork
        · congr 1; exact Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length)
      omega
    have hReal : (h2QTileTime T : ℝ) ≤ ((l2wArenaK*h2Clock KF NF gF pars+66*h2Clock KB NB gB pars+
        h2Clock (2*W) 1 (h2WMax W) pars+2+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars)
        : ℕ) : ℝ) := by
      have a1 : (h2QTileTime T : ℝ) ≤ (l2wRegion T : ℝ)+2+(T.w : ℝ)+
          ((106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hrest; push_cast at this ⊢; linarith
      have a2 : 106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D ≤
          106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars := by gcongr
      have a2' : ((106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D : ℕ) : ℝ) ≤
          ((106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars : ℕ) : ℝ) := by exact_mod_cast a2
      have a3 : (((T.w+44)*l2wEntries D : ℕ) : ℝ) ≤ ((66*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        have : (T.w+44)*l2wEntries D ≤ 66*h2Clock KB NB gB pars := by
          have h1 := Nat.mul_le_mul_left 66 hBS
          have h2 : (T.w+44)*l2wEntries D ≤ (T.w+66)*l2wEntries D := Nat.mul_le_mul_right _ (by omega)
          omega
        exact_mod_cast this
      have a4 : (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum ≤
          (l2wArenaK : ℝ)*(h2Clock KF NF gF pars : ℝ) :=
        mul_le_mul_of_nonneg_left hFS (Nat.cast_nonneg _)
      have a5 : (T.w : ℝ) ≤ (h2Clock (2*W) 1 (h2WMax W) pars : ℝ) := by exact_mod_cast hwC
      push_cast at hCells a1 a2' a3 ⊢
      linarith
    have hNat : h2QTileTime T ≤ l2wArenaK*h2Clock KF NF gF pars+66*h2Clock KB NB gB pars+
        h2Clock (2*W) 1 (h2WMax W) pars+2+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars) := by
      exact_mod_cast hReal
    calc h2QTileTime T ≤ _ := hNat
      _ ≤ h2Clock K₁ N₁ g₁ pars+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars) := by
          have := hc1; omega
      _ = 106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars+h2Clock K₁ N₁ g₁ pars+0 := by ring
/-- (composition, proved) `frontierL2W_cost` from the four parts. -/
theorem frontierL2W_cost_of_parts : stub_pi% @frontierL2W_cost.stmt := by
  intro pairC W
  obtain ⟨K₁,N₁,g₁,h₁⟩ := l2w_dispatchFits pairC W
  obtain ⟨K₂,N₂,g₂,h₂⟩ := l2w_tileFits pairC W
  obtain ⟨K₃,N₃,g₃,h₃⟩ := l2w_widthFits pairC W
  obtain ⟨K₄,N₄,g₄,h₄⟩ := l2w_denseFits pairC W
  let Ka := K₁+K₂
  let Na := max N₁ N₂
  let ga := fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p
  let Kb := K₃+K₄
  let Nb := max N₃ N₄
  let gb := fun p => h2Clock K₃ N₃ g₃ p+h2Clock K₄ N₄ g₄ p
  refine ⟨Ka+Kb,max Na Nb,fun p => h2Clock Ka Na ga p+h2Clock Kb Nb gb p,?_⟩
  intro x _ hp hn source plan T hP hG hOut hL
  set pars := foldedScratchOracleTask.pars x
  have hA := l2w_clock_merge K₁ N₁ K₂ N₂ g₁ g₂ pars
  have hB := l2w_clock_merge K₃ N₃ K₄ N₄ g₃ g₄ pars
  have hAB := l2w_clock_merge Ka Na Kb Nb ga gb pars
  exact ⟨(h₁ x hp hn source plan T hP hG hOut hL).trans (hA.1.trans hAB.1),
    (h₂ x hp hn source plan T hP hG hOut hL).trans (hA.2.trans hAB.1),
    (h₃ x hp hn source plan T hP hG hOut hL).trans (hB.1.trans hAB.2),
    (h₄ x hp hn source plan T hP hG hOut hL).trans (hB.2.trans hAB.2)⟩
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
noncomputable section
theorem h2_spec {ps : PlanStage} (prep : H2Prep ps) :
    ∀ (base : ℕ) (P : Program), Installed P base (h2Lib prep base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    StageInput ps x hp lim source mem live fr plan stop →
    (∀ (q : Fin x.len) (r : Fin (runs x hp)), mem (hiBase x hp fr+q.val*runs x hp+r.val) =
      ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r) →
    stop ≤ ctx → Seg mem ctx (passContext x hp fr stop) → oracleLightDenseSpan live ctx 14 →
    OracleWalshInitializedRange live (hiBase x hp fr) (slabWidth x hp) →
    (h2Need prep (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2PassTime prep (foldedScratchOracleTask.pars x) b ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        (∀ z < ctx+14, Outside (hiBase x hp fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        ∀ q r, out.mem (hiBase x hp fr+q.val*runs x hp+r.val) =
          mem (hiBase x hp fr+q.val*runs x hp+r.val)+
            highTerm x hp hn source plan q (finProdFinEquiv.symm ⟨b,hb⟩).1
              (finProdFinEquiv.symm ⟨b,hb⟩).2 r := by
  intro base P hInst lim d x _ hp hn source mem live fr plan stop ctx b hb hIn hPrefix hStop hCtx
    hCtxLive hSlab hNeed
  set pars := foldedScratchOracleTask.pars x with hpars
  set hi := hiBase x hp fr with hhi
  set slab := slabWidth x hp with hslab
  have hNeedPrep : (prep.need pars).Ok lim (ctx+14) (d+1) :=
    hNeed.mono le_rfl le_rfl (by change d+1+_ ≤ d+((prep.need pars).depth+6); omega)
  have hDepth : d+6 ≤ lim.depth := by
    have := hNeed.depth
    change d+((prep.need pars).depth+6) ≤ lim.depth at this
    omega
  have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hNeed.space
  obtain ⟨body₁,hBody₁,out₁,t₁,live₁,hdr,width,ctarget,ht₁,hExec₁,hRet₁,hFrame₁,hReady,hFold⟩ :=
    prep.spec (base+14) P (h2Lib_prep hInst) lim (d+1) x hp hn source mem live fr plan stop ctx b hb
      ⟨hIn,hPrefix,hStop,hCtx,hCtxLive,hSlab⟩ hNeedPrep
  obtain ⟨w,V,bias,lower,bound,total,jobs,base',stage,init,hw1,hw12,hwMax,hPre,hV,hLowHdr,hHdrLower,
    hLowerBias,hBiasBound,hSeg,hHdrLive,hStage81,hStageTop,hInitMap,hFoot,hLayout,hBaseC,hCountC,
    hPrepd,hZero,hSum,hRange,hStepsLe⟩ := hReady
  obtain ⟨n,last,final,hnLe,hRun,hTrace,hInitFinal,hTracked⟩ :=
    frontierH2_C2_dispatchTrace_final (by omega) jobs base' total (h2Tracked stage width) init hLayout
      (h2RawMem w bias out₁.mem) hBaseC hCountC hPrepd hFoot
  have hw0 : 0 < w := by omega
  have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
  have hPow12 : (2 : ℤ)^11 ≤ (2 : ℤ)^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLinked := h2_linked hInst
  have hDispatch : P[base+2]? = some (oracleLightWordDispatchBody (h2Procs base) h2Raw) := by
    simpa [h2Lib] using h2Lib_get hInst 2 (by omega)
  have hUntil : P[base+1]? = some (oracleLightWordUntilBody (base+2)) := by
    simpa [h2Lib] using h2Lib_get hInst 1 (by omega)
  have hBack : P[base+13]? = some h2FoldBody := by
    simpa [h2Lib] using h2Lib_get hInst 13 (by omega)
  have hWordPre : (4*V+4*2^w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
  have hBiasWord : (bias : ℤ) ≤ lim.word := by
    have : (bias : ℤ) ≤ lim.space := by
      exact_mod_cast (Nat.le_add_right _ _).trans (hBiasBound.trans hBoundSpace)
    omega
  have hCodeWord : (h2Raw.length : ℤ) ≤ lim.word := by
    rw [h2Raw_length]
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hJumpWord : ∀ i target, EndStatement.Instr.bltz i target ∈ h2Raw → (target : ℤ) ≤ lim.word :=
    fun i target h => (by exact_mod_cast frontierH2_C2_jumps i target h : (target : ℤ) ≤ h2Raw.length).trans
      hCodeWord
  have hHeap₁ : OracleWordTrackedHeap bias lower bound init out₁.mem (h2RawMem w bias out₁.mem) := by
    intro z _ _ _ hz
    obtain ⟨_,hlo,hhi⟩ := hInitMap z hz
    exact (BitVec.toInt_ofInt_eq_self hw0 hlo hhi).symm
  have hSafe : OracleWordSafeTrace h2Raw bias lower bound V n
      (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w) ⟨h2Raw.length,last⟩ :=
    OracleWordSafeTrace.of_static hw0 hLowerBias hBiasBound hV
      (fun ins hins a ha => h2_valid hLowerBias hBiasBound
        (lt_of_lt_of_le (frontierH2_C4_literals ins hins a ha) hPow12)) hRun
  have hBefore := OracleWordBeforeExit.of_steps (raw := h2Raw)
    (last := (⟨h2Raw.length,last⟩ : Cfg w)) le_rfl hRun
  obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hHeap₂,hKept₂,hLive₂⟩ :=
    frontierH2_C1_untilInitialized (live := live₁) (d := d+1) (h2Procs base) hLinked hDispatch (by omega) hw1 hPre
      hBiasWord hCodeWord hJumpWord hHeap₁ hTrace hSafe hBefore
      (fun z hz _ => (hInitMap z hz).1)
  -- layout facts
  have hFreeStop : freeBase x hp fr ≤ stop := hIn.2.2.2
  have hHiEnd : hi+slab ≤ freeBase x hp fr := h2_hiEnd x hp fr
  obtain ⟨zl,⟨zp,hZpLow,hZpHdr,hPtr,hPtrLive,hTabLive,hTab⟩,hZlLt,hMono,hLink⟩ := hFold
  set stageL := oracleWordAddress bias stage with hstageL
  have hStageNN : -(bias : ℤ) ≤ stage := by omega
  have hStageCast : (stageL : ℤ) = bias+stage := oracleWordAddress_cast hStageNN
  have hHalfLe : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
  have hLowerBias' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by rw [hHalfLe]; exact_mod_cast hLowerBias
  have hBiasBound' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by rw [hHalfLe]; exact_mod_cast hBiasBound
  have hBoundSpace' : (bound : ℤ) ≤ lim.space := by exact_mod_cast hBoundSpace
  have hStageAddr (c : ℕ) (hc : c < width) : oracleWordAddress bias (stage+c) = stageL+c := by
    have h := oracleWordAddress_cast (bias := bias) (z := stage+c) (by omega)
    have : ((oracleWordAddress bias (stage+c) : ℕ) : ℤ) = ((stageL+c : ℕ) : ℤ) := by
      push_cast; rw [h,hStageCast]; ring
    exact_mod_cast this
  have hStageValid (c : ℕ) (hc : c < width) : OracleWordAddressValid bias lower bound (stage+c) := by
    refine h2_valid hLowerBias hBiasBound ?_
    rw [abs_lt]; constructor <;> omega
  have hStageFinal (c : ℕ) (hc : c < width) : stage+c ∈ final :=
    hInitFinal (hFoot (Or.inl (Or.inr ⟨c,hc,rfl⟩)))
  have hStageVal (c : ℕ) (hc : c < width) : out₂.mem (stageL+c) = ctarget c := by
    obtain ⟨hz,hzb,hzl⟩ := hStageValid c hc
    have hv := hHeap₂ (stage+c) hz hzb hzl (hStageFinal c hc)
    rw [hStageAddr c hc] at hv
    rw [hv]
    change (last (stage+c)).toInt = _
    rw [hTracked _ ⟨c,hc,rfl⟩,hSum c hc]
    have h0 : h2RawMem w bias out₁.mem (stage+c) = 0 := by
      simp [h2RawMem,hZero c hc]
    rw [h0]
    simpa using BitVec.toInt_ofInt_eq_self hw0 (hRange c hc).1 (hRange c hc).2
  have hSlabVal (c : ℕ) (hc : c < slab) : out₂.mem (hi+c) = mem (hi+c) := by
    rw [hKept₂ (hi+c) (by omega)]
    exact hFrame₁ (hi+c) (by omega)
  have hStageLower : stageL ≥ lower := by
    have : (lower : ℤ) ≤ stageL := by omega
    exact_mod_cast this
  have hTabVal (c : ℕ) (hc : c < width) : out₂.mem (zp+c) = zl c ∧ zl c < slab :=
    ⟨(hKept₂ (zp+c) (by omega)).trans (hTab c hc),hZlLt c hc⟩
  have hSumVal (z : ℕ) (hz : z < slab) :
      ∑ c ∈ (Finset.range width).filter (fun c => zl c = z), out₂.mem (stageL+c) =
        h2Target x hp hn source plan b z := by
    rw [← hLink z hz]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [Finset.mem_filter,Finset.mem_range] at hc
    exact hStageVal c hc.1
  have hKeep₁ := hExec₁.keeps
  have hKeep₂ := hExec₂.keeps
  have hWordIn : (2*x.n : ℤ)^132 ≤ lim.word := hIn.1.word
  have hWidthHalf : width < 2^(w-1) := by
    have : ((width : ℕ) : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by rw [← hHalfLe]; omega
    exact_mod_cast this
  have hBWord : ((width*2^(w-1) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : width*2^(w-1) ≤ 2^(w-1)*2^(w-1) := Nat.mul_le_mul_right _ hWidthHalf.le
    have h2 : 2^(w-1)*2^(w-1) ≤ (2^w)^2 := by
      rw [sq]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : ((width*2^(w-1) : ℕ) : ℤ) ≤ (V : ℤ) := by exact_mod_cast (h1.trans h2).trans hV
    have h4 : (0 : ℤ) ≤ 4*2^w+16 := by positivity
    omega
  obtain ⟨out₃,t₃,live₃,ht₃,hExec₃,hBackVal,hBackFrame⟩ :=
    frontierH2_C3_fold_done (P := P) (d := d+1) (mem := out₂.mem) (live := live₂) (hi := hi)
      (stage := stageL) (width := width) (zp := zp) (slab := slab) (B := 2^(w-1)) (zl := zl)
      (by omega) (by omega)
      (by have : (stageL : ℤ)+width ≤ lim.space := by omega
          exact_mod_cast this)
      hSpaceWord
      (fun i h0 h1 => hKeep₂ (hKeep₁ (hSlab i h0 h1)))
      (by
        intro i h0 h1
        obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have hc : c < width := by exact_mod_cast h1
        have := hLive₂ _ (hStageFinal c hc) (hStageValid c hc)
        rw [hStageAddr c hc] at this
        exact_mod_cast this)
      (fun i h0 h1 => hKeep₂ (hTabLive i h0 h1))
      hTabVal hMono
      (by
        intro c hc
        rw [hStageVal c hc,abs_le,← hHalfLe]
        exact ⟨(hRange c hc).1,(hRange c hc).2.le⟩)
      hBWord
      (by
        intro c hc
        rw [hSlabVal c hc,hSumVal c hc]
        obtain ⟨q,r,rfl⟩ := h2_decomp x hp c hc
        rw [← Nat.add_assoc,hPrefix q r,h2Target_cell,← Finset.sum_range_succ]
        exact (frontierH2_C3_prefixWord_done ps x hp hn lim source mem live fr plan stop hIn (b+1) q r).trans
          hWordIn)
  -- header words
  have hSeg' (i : ℕ) (hi6 : i < 6) := hSeg i (by simp; omega)
  have hH0 : out₁.mem hdr = bias := hSeg' 0 (by omega)
  have hH1 : out₁.mem (hdr+1) = bound := hSeg' 1 (by omega)
  have hH2 : out₁.mem (hdr+2) = ((2^(w-1) : ℕ) : ℤ) := hSeg' 2 (by omega)
  have hH3 : out₁.mem (hdr+3) = ((2^w : ℕ) : ℤ) := hSeg' 3 (by omega)
  have hH4 : out₁.mem (hdr+4) = (stageL : ℤ) := hSeg' 4 (by omega)
  have hH5 : out₁.mem (hdr+5) = (width : ℤ) := hSeg' 5 (by omega)
  have hHdrSpace : hdr+6 ≤ lim.space := by omega
  have hHdrSpace' : (hdr : ℤ)+6 ≤ lim.space := by exact_mod_cast hHdrSpace
  have hHdrLive' (i : ℕ) (hi6 : i < 6) : (hdr : ℤ)+i ∈ live₁ :=
    hHdrLive i (by omega) (by exact_mod_cast hi6)
  have h2wWord : ((2^w : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have h1083 : (1083 : ℤ) ≤ lim.word := by
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  -- the four statements
  let σ₀ : State := ⟨frame [(ctx : ℤ),b,hi],mem⟩
  let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
  let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
  let σ₃ : State := ⟨Function.update σ₂.loc 4 (out₃.loc 0),out₃.mem⟩
  have hE1 : OracleNativeInitializedExec lim P d (.call (base+14+prep.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
      (3+2+t₁) live live₁ := by
    refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
    exact hExec₁
  have hE2 : OracleNativeInitializedExec lim P d
      (.call (base+1) [k 0,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),k 1083] 4) σ₁ σ₂
      (16+2+t₂) live₁ live₂ := by
    have hLoc3 : σ₁.loc 3 = hdr := by simp [σ₁,hRet₁]
    refine .call ?_ ?_ hUntil (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc3] <;> (try omega) <;>
        exact ⟨⟨by omega,by rw [abs_of_nonneg (by omega)]; omega⟩,by omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc3]
      · simpa using hHdrLive' 0 (by omega)
      · exact_mod_cast hHdrLive' 1 (by omega)
      · exact_mod_cast hHdrLive' 2 (by omega)
      · exact_mod_cast hHdrLive' 3 (by omega)
    · have hArgs : ([k 0,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),k 1083] : List Expr).map
          (·.val σ₁) = oracleLightWordHandlerLocals (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w).pc bias bound w ++
            [((⟨h2Raw.length,last⟩ : Cfg w).pc : ℤ)] := by
        simp [Expr.val,Op.eval,oracleLightWordHandlerLocals,h2Raw_length,σ₁,hRet₁]
        refine ⟨?_,?_,?_,?_⟩
        · exact hH0
        · exact_mod_cast hH1
        · exact_mod_cast hH2
        · exact_mod_cast hH3
      rw [hArgs]
      exact hExec₂
  have hKeptHdr (i : ℕ) (hi6 : i < 6) : out₂.mem (hdr+i) = out₁.mem (hdr+i) := hKept₂ _ (by omega)
  have hPtr₂ : out₂.mem (hdr-1) = zp := (hKept₂ _ (by omega)).trans hPtr
  have hE3 : OracleNativeInitializedExec lim P d
      (.call (base+13) [v 2,M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 -' k 1)] 4) σ₂ σ₃
      ((([v 2,M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 -' k 1)] : List Expr).map Expr.cost).sum+2+t₃)
      live₂ live₃ := by
    have hLoc3 : σ₂.loc 3 = hdr := by simp [σ₂,σ₁,hRet₁]
    have hLoc2 : σ₂.loc 2 = hi := by simp [σ₂,σ₁,σ₀,frame]
    refine .call ?_ ?_ hBack (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc3] <;>
        exact ⟨⟨by omega,by rw [abs_of_nonneg (by omega)]; omega⟩,by omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc3]
      · exact_mod_cast hKeep₂ (hHdrLive' 4 (by omega))
      · exact_mod_cast hKeep₂ (hHdrLive' 5 (by omega))
      · have h := hKeep₂ hPtrLive
        have e : ((hdr-1 : ℕ) : ℤ) = (hdr : ℤ)-1 := by omega
        rw [e] at h
        exact h
    · have hArgs : ([v 2,M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 -' k 1)] : List Expr).map (·.val σ₂) =
          [(hi : ℤ),(stageL : ℤ),(width : ℤ),(zp : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc3,hLoc2]
        have e4 : ((hdr : ℤ)+(4 : ℕ)).toNat = hdr+4 := by omega
        have e5 : ((hdr : ℤ)+(5 : ℕ)).toNat = hdr+5 := by omega
        have e1 : ((hdr : ℤ)-(1 : ℕ)).toNat = hdr-1 := by omega
        change [(hi : ℤ),out₂.mem ((hdr : ℤ)+(4 : ℕ)).toNat,out₂.mem ((hdr : ℤ)+(5 : ℕ)).toNat,
          out₂.mem ((hdr : ℤ)-(1 : ℕ)).toNat] = _
        rw [e4,e5,e1,hKeptHdr 4 (by omega),hKeptHdr 5 (by omega),hH4,hH5,hPtr₂]
      rw [hArgs]
      exact hExec₃
  have hE4 : OracleNativeInitializedExec lim P d (.set 0 (k 0)) σ₃
      { σ₃ with loc := Function.update σ₃.loc 0 ((k 0).val σ₃) } (1+1) live₃ live₃ :=
    .set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  refine ⟨h2PassBody (base+14+prep.entry) (base+1) (base+13),
    by simpa [h2Lib] using h2Lib_get hInst 0 (by omega),_,_,live₃,?_,
    .seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,?_⟩
  · have hRunLe : t₂ ≤ h2RunTime (prep.wMax pars) (prep.steps pars b) := by
      have ht₂' : t₂ ≤ oracleLightWordUntilTime w 1083 n := h2Raw_length ▸ ht₂
      exact ht₂'.trans (h2_untilTime_mono hwMax (hnLe.trans hStepsLe))
    have hc : (([v 2,M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 -' k 1)] : List Expr).map Expr.cost).sum ≤ 30 := by
      simp [Expr.cost]
    rw [← hpars] at ht₁
    unfold h2PassTime
    omega
  · intro z hz hOut
    change out₃.mem z = mem z
    have hzl : z < lower := lt_of_lt_of_le hz (by omega)
    rw [hBackFrame z hOut,hKept₂ z hzl]
    exact hFrame₁ z hz
  · intro q r
    have hc := h2_cell_lt x hp q r
    change out₃.mem (hi+q.val*runs x hp+r.val) = _
    rw [Nat.add_assoc,hBackVal _ hc,hSlabVal _ hc,hSumVal _ hc,h2Target_cell]
    simp [pairTerm,hb]
/-- (glue) -/
theorem frontierH2_pass {ps : PlanStage} (prep : H2Prep ps) : Nonempty (PairPass ps) :=
  ⟨{ lib := h2Lib prep
     entry := 0
     passTime := h2PassTime prep
     need := h2Need prep
     need_poly := h2Need_poly prep
     charge := h2_charge prep
     spec := h2_spec prep }⟩
end
end Frontier
end APSPResearch

end
