import Submission.M29
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M71
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M82
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: sub-skeleton of `frontierH2Q3W_cat`

`frontierH2Q3W_cat_of_parts : type_of% @frontierH2Q3W_cat` from two native stages and three
math parts.

| part | statement | size |
|---|---|---|
| `frontierH2Q3WC_setup` | `H2Q3WPos → H2Q3WCatA`. Reads `r₁ = M(r+1)` and `ctx = M(r₁+1)`, calls the cover setup main procedure (`l2wsLib`, as in `l2wp_main_imeets`) on the 12 context words at `ctx` with `ptr = fr`. That gives `Γ.1` then `Γ.2` at `pcMatBase`, the sorted masks and `B`. Computes `M+k` (`pcClog4Body`, `pcCeilBody`), `W = B·4^k` and `len = ⌈n/s⌉·n²` (a counting loop), then writes `[fr',r₁,pl,pr,B,srt,mat,W,len,M+k]`. `mat = xi − M·(M+k)`. | M/L |
| `frontierH2Q3WC_rank` | `H2Q3WCatA → H2Q3WCat`. `rkL[q·runs+ρ] = pl[q] % W` and `rkR[q·runs+ρ] = pr[q] % W` (`emod`, one per block and side). | M |
| `h2q3wc_rankL`, `h2q3wc_rankR` | math: the rank of `QL z` is `pl[z/runs] % W` (`order (order.symm a) = a`). | S |
| `h2q3wc_sorted` | math: `l2wSorted` is the sorted mask list. | S |
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The band width `W = B·4^k`. -/
abbrev h2q3wWidth (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*4^outer x hp

/-- W2a: the catalog before the ranks. Record `[fr,r₁,pl,pr,nGood,cat,mat,W,len,M+k]`. -/
def H2Q3WCatA (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ pl pr nGood cat mat : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁
      [(pl : ℤ),(pr : ℤ),(nGood : ℤ),(cat : ℤ),(mat : ℤ),(h2q3wWidth x hp : ℤ),(x.len : ℤ),
        (mid x hp+outer x hp : ℤ)] ∧
    H2Q3WTab mem live pl x.len r (fun q => ((h2q3wPos x hp source hn q).1 : ℤ)) ∧
    H2Q3WTab mem live pr x.len r (fun q => ((h2q3wPos x hp source hn q).2 : ℤ)) ∧
    nGood = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card ∧
    H2Q3WTab mem live cat nGood r (fun i =>
      (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort.getD
        i 0 : ℕ)) ∧
    (∀ i j : ℕ, i < mid x hp+outer x hp → j < mid x hp+outer x hp →
      (i < mid x hp → mem (mat+i*(mid x hp+outer x hp)+j) =
        if h : i < mid x hp ∧ j < mid x hp+outer x hp then
          (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
            ⟨i,h.1⟩ ⟨j,h.2⟩ : ZMod 2).val : ℤ) else 0) ∧
      (mid x hp ≤ i → mem (mat+i*(mid x hp+outer x hp)+j) =
        if h : i-mid x hp < outer x hp ∧ j < mid x hp+outer x hp then
          (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
            ⟨i-mid x hp,h.1⟩ ⟨j,h.2⟩ : ZMod 2).val : ℤ) else 0)) ∧
    oracleLightDenseSpan live mat ((mid x hp+outer x hp)*(mid x hp+outer x hp)) ∧
    mat+(mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ r

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (setup, native M/L) The catalog, the locator matrices and `W`. -/
def frontierH2Q3WC_setup.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WPos ps) (H2Q3WCatA ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (rank, native M) The rank tables. -/
def frontierH2Q3WC_rank.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WCatA ps) (H2Q3WCat ps))) :
    Prop := True

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (math S) The rank of the left suffix of request `z` is `ℓ(q) % W` for `q = z / runs`. -/
def h2q3wc_rankL.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (_ :
    h2q3wRankL x hp source hn z = (h2q3wPos x hp source hn (z.val/runs x hp)).1 % h2q3wWidth x hp) :
    Prop := True

set_option linter.unusedVariables false in
/-- (math S) The rank of the right suffix of request `z` is `r(q) % W` for `q = z / runs`. -/
def h2q3wc_rankR.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (_ :
    h2q3wRankR x hp source hn z = (h2q3wPos x hp source hn (z.val/runs x hp)).2 % h2q3wWidth x hp) :
    Prop := True


/-! ## Composition -/


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: frame lemmas of the intermediate formats

Each format only reads cells below its free pointer and grows with `live`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem H2Q3DRed.frame {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2Q3DRed ps lim x hp hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3DRed ps lim x hp hn source plan b hb mem' live' r fr := by
  obtain ⟨ctx,red,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨ctx,red,fun i hi => ?_,h2q3_dense_mono hLive h2,h3,h4,
    frontierH2C5Q_passFrame_done h5 (fun z hz => hSame z (by omega)) hLive,
    H2Q3RedAt.frame h6 hSame hLive⟩
  have : i < 3 := by simpa using hi
  rw [hSame _ (by omega)]; exact h1 i hi

theorem H2Q3WTab.frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {t n bnd : ℕ} {f : ℕ → ℤ}
    (h : H2Q3WTab mem live t n bnd f) (hSame : ∀ z < bnd, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3WTab mem' live' t n bnd f := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1,h2q3_dense_mono hLive h2,fun i hi => by rw [hSame _ (by omega)]; exact h3 i hi⟩

theorem H2Q3WHead.frame {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr r₁ : ℕ} {L : List ℤ} (h : H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁ L)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3WHead ps lim x hp hn source plan b hb mem' live' r fr r₁ L := by
  obtain ⟨fr₁,h1,h2,h3,h4,h5⟩ := h
  refine ⟨fr₁,fun i hi => ?_,h2q3_dense_mono hLive h2,h3,h4,
    H2Q3DRed.frame h5 (fun z hz => hSame z (by omega)) hLive⟩
  have : i < L.length+2 := by simp at hi; omega
  rw [hSame _ (by omega)]; exact h1 i hi

theorem H2Q3WCat.frame {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr : ℕ} (h : H2Q3WCat ps lim x hp hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3WCat ps lim x hp hn source plan b hb mem' live' r fr := by
  obtain ⟨r₁,pl,pr,nGood,cat,mat,rkL,rkR,hH,hN,hC,hM,hMs,hMb,hL,hR,hPl,hPr⟩ := h
  have hr : r < fr := by obtain ⟨_,_,_,_,h4,_⟩ := hH; simp at h4; omega
  refine ⟨r₁,pl,pr,nGood,cat,mat,rkL,rkR,hH.frame hSame hLive,hN,
    hC.frame (fun z hz => hSame z (by omega)) hLive,fun i j hi hj => ?_,h2q3_dense_mono hLive hMs,hMb,
    hL.frame (fun z hz => hSame z (by omega)) hLive,hR.frame (fun z hz => hSame z (by omega)) hLive,
    hPl.frame (fun z hz => hSame z (by omega)) hLive,hPr.frame (fun z hz => hSame z (by omega)) hLive⟩
  have hij : i*(mid x hp+outer x hp)+j < (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
    h2q3_idx_lt hi hj
  rw [hSame (mat+i*(mid x hp+outer x hp)+j) (by omega)]
  exact hM i j hi hj

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: sub-skeleton of `frontierH2Q3W_words`

`frontierH2Q3W_words_of_parts : type_of% @frontierH2Q3W_words` from two native stages and one
math part.

| part | statement | size |
|---|---|---|
| `frontierH2Q3WW_dec` | `H2Q3WCat → H2Q3WDec`. Per request `z` the six decoded fields `[maskL,nL,tL,maskR,nR,tR]` (`h2q3wDecVal`): `mask = cat[rk / 4^k]`, `n = rk % 4^k / 2^k`, `t = rk % 2^k`. `M` and `k` are recomputed (`pcClog4Body`, `pcCeilBody`). Record `[fr',r₁,rc,dt,M,k]`, where `rc` is the input record. | S/M |
| `frontierH2Q3WW_letters` | `H2Q3WDec → H2Q3WWords`. The `2(M+k)` letters of every request by `h2q3wLetterAt`, reading `Γ.2` from the catalog's `mat` (row `M+t`). Record `[fr',r₁,qw,rc]`. | M/L |
| `h2q3ww_letter` | math: `h2QLetter (query z a) = h2q3wLetterAt z a`. It unfolds `h2AQueryWord`, `highWalshQueryHalf`, `binaryLocatorIndex` and `walshOuterRestriction`, and uses `selectorPhysicalSortedSuffixRank_decode`. Note that `retainedIndices` is **descending**, so the outer index of a site `i ∉ Q` is the number of sites `i < i' < M+k` with `i' ∉ Q`. | M/L |
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The letter formula -/

/-- Bit `i` of `a`. -/
def h2q3wBit (a i : ℕ) : ℕ := a/2^i%2

/-- The letter of site `i < W` of one half: `0` on the inner sites (`i ∈ Q`, bit `i` of `mask`),
else `1 + normal_j + 2·sign_j`. Here `j` counts the outer sites above `i`, and
`sign_j = Σ_t Ξ t i · u_t mod 2`. -/
def h2q3wLetterOf (W k : ℕ) (Xi : ℕ → ℕ → ℕ) (mask nrm u i : ℕ) : ℕ :=
  if h2q3wBit mask i = 1 then 0 else
    1+h2q3wBit nrm (∑ i' ∈ Finset.Ioo i W, (1-h2q3wBit mask i'))+
      2*((∑ t ∈ Finset.range k, Xi t i*h2q3wBit u t)%2)

/-- The outer locator matrix `Γ.2` as numbers (`0` off range). -/
def h2q3wXi (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (t i : ℕ) : ℕ :=
  if h : t < outer x hp ∧ i < mid x hp+outer x hp then
    ((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 ⟨t,h.1⟩ ⟨i,h.2⟩).val
  else 0

/-- The block mask of rank `rk`. -/
def h2q3wMaskOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (rk : ℕ) : ℕ :=
  (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort.getD
    (rk/4^outer x hp) 0 : ℕ)

/-- The decoded fields of request `z` (`c = 6z+f`): `[maskL,nL,tL,maskR,nR,tR]`. -/
def h2q3wDecVal (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (c : ℕ) : ℕ :=
  if h : c/6 < x.len*runs x hp then
    let rL := h2q3wRankL x hp source hn ⟨c/6,h⟩
    let rR := h2q3wRankR x hp source hn ⟨c/6,h⟩
    let k := outer x hp
    match c%6 with
    | 0 => h2q3wMaskOf x hp rL
    | 1 => rL%4^k/2^k
    | 2 => rL%2^k
    | 3 => h2q3wMaskOf x hp rR
    | 4 => rR%4^k/2^k
    | _ => rR%2^k
  else 0

/-- The letter of site `a < 2(M+k)` of request `z`. -/
def h2q3wLetterAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (a : ℕ) : ℕ :=
  let W := mid x hp+outer x hp
  let k := outer x hp
  let rL := h2q3wRankL x hp source hn z
  let rR := h2q3wRankR x hp source hn z
  if a < W then h2q3wLetterOf W k (h2q3wXi x hp) (h2q3wMaskOf x hp rL) (rL%4^k/2^k) (rR%2^k) a
  else h2q3wLetterOf W k (h2q3wXi x hp) (h2q3wMaskOf x hp rR) (rR%4^k/2^k) (rL%2^k) (a-W)

/-! ## The intermediate format -/

/-- W2b: the decoded requests. Record `[fr,r₁,rc,dt,M,k]`. `rc` is the `H2Q3WCat` record. -/
def H2Q3WDec (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ rc frc dt : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁
      [(rc : ℤ),(dt : ℤ),(mid x hp : ℤ),(outer x hp : ℤ)] ∧
    frc ≤ r ∧ H2Q3WCat ps lim x hp hn source plan b hb mem live rc frc ∧
    H2Q3WTab mem live dt (6*(x.len*runs x hp)) r (fun c => (h2q3wDecVal x hp source hn c : ℤ))

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (dec, native S/M) -/
def frontierH2Q3WW_dec.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WCat ps) (H2Q3WDec ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (letters, native M/L) -/
def frontierH2Q3WW_letters.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WDec ps) (H2Q3WWords ps))) :
    Prop := True

/-! ## The math part -/

set_option linter.unusedVariables false in
/-- (letter, math M/L) The query letters by the explicit formula. -/
def h2q3ww_letter.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (a : Fin (h2QSites x hp)) (_ :
    h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z a) =
      h2q3wLetterAt x hp source hn z a.val) :
    Prop := True

/-! ## Composition -/


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # Prelude: the setup main procedure, also exporting `Γ.1` at `pcMatBase`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 8000000 in
theorem l2wp_main_imeets (L : LocatorPhase) (Cg : CatalogPhase) {base : ℕ} {P : Program}
    (hInst : Installed P base (l2wsLib L Cg base)) {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) {source mem : ℕ → ℤ} {live : Set ℤ} {fr₀ fr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr₀) (hPtr : freeBase x hp fr₀ ≤ fr)
    (hOk : (l2wsNeed L Cg (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IMeets lim P (base+1) (d+1) (coverArgVals x hp fr₀ fr) mem live (l2wsMainTime L Cg x hp)
      (fun ret μ r => L2WSMainOut x hp fr mem live ret μ r ∧
        L2WGamma1At x hp μ r (pcMatBase x fr) (l2wsRec x hp fr)) := by
  obtain ⟨-,hMn,hLay,hPow,hFill,hLi,hCi⟩ := l2wsLib_get hInst
  refine IMeets.of_body hMn ?_
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨sz1,sz2,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
  have hCells := hOk.cells
  have hDep := hOk.depth
  have hpN : parN pars = x.n := rfl
  simp only [l2wsNeed,hpN] at hCells hDep
  have okL : (L.need pars).Ok lim fr (d+2) := hOk.mono (by simp [l2wsNeed])
    (by simp only [l2wsNeed]; omega) (by simp only [l2wsNeed]; omega)
  have okC : (Cg.need pars).Ok lim fr (d+2) := hOk.mono (by simp [l2wsNeed])
    (by simp only [l2wsNeed]; omega) (by simp only [l2wsNeed]; omega)
  have hBc := pcB_le_cap x hp
  have hScr : pcScrBase x hp fr ≤ lim.space := by
    simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase] at sz1 ⊢; omega
  -- word bounds
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hIn.word
  have hWB := l2Lay_word_le (lim := lim) (x := x) hn hWord
  have std : Std lim := ⟨hIn.space,hWB 100 (by
    have : 1 ≤ (2*x.n)^2 := Nat.one_le_pow _ _ (by omega)
    calc 100 ≤ 2^100*1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ this)⟩
  have hNW : ((2^pcW x hp+2 : ℕ) : ℤ) ≤ lim.word := hWB _ (by
    have : x.n^2 ≤ (2*x.n)^2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ (2*x.n)^2 := Nat.one_le_pow _ _ (by omega)
    calc 2^pcW x hp+2 ≤ 65536*(2*x.n)^2+2*(2*x.n)^2 := by nl_lite
      _ ≤ 2^100*(2*x.n)^2 := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num))
  -- prelude
  obtain ⟨loc1,t0,live0,ht0,e0,regs⟩ := pcLayoutPre_exec (d := d+1) (b := base+2) (ptr := fr) hn hLay
    hIn (fun i _ => rfl) hScr (by omega)
  obtain ⟨rg0,rg13,rg14,_,_,_,_,rg19,rg20,rg21,_⟩ := regs
  have hIn0 := frontierP_inputFacts_mono hIn (fun z _ => rfl) e0.keeps
  -- the two phases
  obtain ⟨o1,t1,l1,ht1,hE1,hP1,hK1⟩ := pc_phase_call L hLi hn hIn0 hPtr okL trivial (by omega) rg0 23
  have hIn1 := frontierP_inputFacts_mono hIn0 (fun z hz => hK1 z (Or.inl (by omega))) hE1.keeps
  obtain ⟨o2,t2,l2,ht2,hE2,hP2,hK2⟩ := pc_phase_call Cg hCi hn hIn1 hPtr okC hP1 (by omega)
    (loc := Function.update loc1 23 (o1.loc 0))
    (fun i hi => by rw [Function.update_of_ne (by omega)]; exact rg0 i hi) 23
  have hLoc2 := hP1.mono (fun z h1 h2 => hK2 z (Or.inr ⟨h1,h2⟩)) hE2.keeps
  obtain ⟨hcnt,⟨blockAt,hAt,hOnto⟩,hcatL⟩ := hP2
  -- the tail
  set S := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask with hSdef
  have hu (i : ℕ) (hi : i ≠ 23) : Function.update (Function.update loc1 23 (o1.loc 0)) 23 (o2.loc 0) i =
      loc1 i := by rw [Function.update_of_ne hi,Function.update_of_ne hi]
  have hTail := l2ws_tail_iends (lim := lim) (P := P) (d := d+1) (b := base) hPow hFill std
    (by omega) (loc := Function.update (Function.update loc1 23 (o1.loc 0)) 23 (o2.loc 0))
    (μ := o2.mem) (r := l2) (Mm := mid x hp) (W := pcW x hp) (mat := pcMatBase x fr)
    (cat := pcCatBase x hp fr) (tab := pcTabBase x hp fr) (B := pcB x hp)
    (fun j => selectorPhysicalGoodMask (blockAt j)) S
    (by rw [hu 13 (by omega),rg13]) (by rw [hu 14 (by omega),rg14])
    (by rw [hu 19 (by omega),rg19]) (by rw [hu 20 (by omega),rg20]) (by rw [hu 21 (by omega),rg21])
    hcnt (fun j hj => (hAt j hj).2) (fun j _ => l2ws_mask_lt _)
    (fun u => by
      rw [hSdef,Finset.mem_map]
      constructor
      · rintro ⟨j,hj,rfl⟩; exact ⟨_,(hAt j hj).1,rfl⟩
      · rintro ⟨Q,hQ,rfl⟩
        obtain ⟨j,hj,rfl⟩ := hOnto Q hQ
        exact ⟨j,hj,rfl⟩)
    (by rw [hSdef,Finset.card_map])
    hcatL (by simp only [pcTabBase]; omega) (hBc.trans hcapN)
    (by simp only [pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega) hNW
    (by
      have : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by simp [pcW])
      simp only [pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega)
  obtain ⟨σ',c,r',eT,hc,q0,qkeep,qseg,qval,qspan,qrec,qsub⟩ := hTail
  refine ⟨σ',_,r',.seq e0 (.seq hE1 (.seq hE2 eT)),?_,?_⟩
  · unfold l2wsMainTime
    omega
  -- the result
  have hlenF : (l2wsF S (2^pcW x hp)).length = pcB x hp := by
    rw [hSdef,l2wSorted_eq,l2wSorted_length]
  have hkeepF (z : ℕ) (hz : z < fr) : σ'.mem z = mem z := by
    rw [qkeep z (by simp only [pcTabBase,pcCatBase,pcMatBase]; omega),hK2 z (Or.inl hz),
      hK1 z (Or.inl hz)]
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  refine ⟨⟨q0,hkeepF,qseg,⟨l2wSorted_length x hp,fun j hj => ?_,le_rfl,?_⟩,⟨fun i q => ?_,?_,?_⟩,
    qrec,?_⟩,?_⟩
  · have hj' : j < (l2wsF S (2^pcW x hp)).length := by omega
    rw [qval j hj',← List.getD_eq_getElem _ 0 hj',List.getD_eq_getElem?_getD,hSdef,l2wSorted_eq]
  · rw [← hlenF]; exact qspan
  · have hi := i.isLt; have hq := q.isLt
    have hlt : mid x hp*pcW x hp+i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
      calc mid x hp*pcW x hp+i.val*pcW x hp+q.val < mid x hp*pcW x hp+i.val*pcW x hp+pcW x hp := by
            omega
        _ = (mid x hp+i.val+1)*pcW x hp := by ring
        _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    rw [show l2wsXi x hp fr+i.val*pcW x hp+q.val = pcMatBase x fr+mid x hp*pcW x hp+i.val*pcW x hp+q.val
      by simp only [l2wsXi]]
    rw [qkeep _ (by simp only [pcTabBase,pcCatBase]; omega)]
    exact hLoc2.2.1 i q
  · have : (mid x hp+outer x hp)*pcW x hp = pcW x hp*pcW x hp := by rw [← hW]
    simp only [l2wsRec,l2wsSrt,l2wsXi,pcTabBase,pcCatBase]
    nl_lite
  · intro i h0 h1
    apply qsub
    have hMW : (mid x hp : ℤ)*(pcW x hp)+(outer x hp)*(pcW x hp) = (pcW x hp : ℤ)*(pcW x hp) := by
      rw [hW]; push_cast; ring
    have h2 := hLoc2.2.2 ((mid x hp : ℤ)*(pcW x hp)+i) (by first | pos_lite | positivity) (by linarith)
    simp only [l2wsXi]; push_cast
    convert h2 using 1
    push_cast; ring
  · exact e0.keeps.trans (hE1.keeps.trans (hE2.keeps.trans qsub))
  · have hMW : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by simp [pcW])
    refine ⟨fun i q => ?_,?_,?_⟩
    · have hi := i.isLt; have hq := q.isLt
      have hlt : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
        calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
          _ = (i.val+1)*pcW x hp := by ring
          _ ≤ mid x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
      rw [qkeep _ (by simp only [pcTabBase,pcCatBase]; nl_lite)]
      exact hLoc2.1 i q
    · simp only [l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase] at hMW ⊢; omega
    · intro i h0 h1
      apply qsub
      have h2 := hLoc2.2.2 i h0 (by
        have : ((mid x hp : ℕ) : ℤ)*(pcW x hp : ℕ) ≤ ((pcW x hp : ℕ) : ℤ)*(pcW x hp : ℕ) := by
          exact_mod_cast hMW
        exact lt_of_lt_of_le h1 this)
      exact h2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: the setup part `frontierL2WI_setup`

`frontierL2WI_setup_done : type_of% @frontierL2WI_setup`.

The entry body (frame `[0, lay, fr]`) loads `stop = mem (lay+10)`, calls the main procedure on the
cover frame `coverArgVals fr₀ fr` read from the pass context (`ptr = fr`), stores `lay` into word 3
of the returned record and returns it. The main procedure runs
the layout prelude, the proved locator and catalog phases, and sorts the catalog masks by a
presence table. `Γ.2` is used in place: `xi = matBase+M·W`.
Clock: `cheapTime` of the prelude and the phases plus `O(2^W+B+W) ≤ O(n²)`, inside `h2Clock`
through `l2LayEnv_le 2`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

/-! ## Transport of the fact predicates -/

theorem L2WSortedAt.mono {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {srt top : ℕ} (h : L2WSortedAt x hp mem live srt top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') : L2WSortedAt x hp mem' live' srt top := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hK _ (by omega)]; exact h2 j hj,h3,fun i a b => hL (h4 i a b)⟩

theorem L2WGammaAt.mono {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {xi top : ℕ} (h : L2WGammaAt x hp mem live xi top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') : L2WGammaAt x hp mem' live' xi top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,h2,fun i a b => hL (h3 i a b)⟩
  have hi := i.isLt; have hq := q.isLt
  have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
      _ = (i.val+1)*pcW x hp := by ring
      _ ≤ outer x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  rw [hK _ (by omega)]
  exact h1 i q

/-! ## The cover frame from the pass context -/

theorem l2ws_args_val {x : OracleInst} {hp : 0 < x.p} {fr₀ stop fr : ℕ} {mem : ℕ → ℤ}
    (hCtx : Seg mem stop (passContext x hp fr₀ stop)) :
    ((List.range 12).map fun i => mem (stop+i)) ++ [(fr : ℤ)] = coverArgVals x hp fr₀ fr := by
  have hlen : (passContext x hp fr₀ stop).length = 14 := by
    simp [passContext,slabArgVals,foldedScratchOracleTask]
  apply List.ext_getElem
  · simp [coverArgVals,foldedScratchOracleTask]
  · intro i h1 h2
    have hi : i < 13 := by simpa using h1
    by_cases h12 : i < 12
    · rw [List.getElem_append_left (by simpa using h12)]
      simp only [List.getElem_map,List.getElem_range]
      rw [hCtx i (by omega)]
      interval_cases i <;> simp [passContext,slabArgVals,coverArgVals,foldedScratchOracleTask]
    · obtain rfl : i = 12 := by omega
      simp [coverArgVals,foldedScratchOracleTask]

/-! ## The clock -/

theorem l2ws_cheap_le_env (x : OracleInst) (hn : 0 < x.n) (hs : 1 ≤ x.s) :
    x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2LayEnv 2 (foldedScratchOracleTask.pars x) := by
  have hu : x.n*x.n ≤ l2Req (foldedScratchOracleTask.pars x) := by
    change x.n*x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    have : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.le_mul_of_pos_left _ this
  have hL : Nat.log 2 x.n+1 ≤ l2Lg (foldedScratchOracleTask.pars x) := by
    change _ ≤ Nat.log 2 x.n+_+1; omega
  have hc := lowChannelCount_pos (h2Mid (foldedScratchOracleTask.pars x))
  unfold l2LayEnv
  calc x.n^2*(Nat.log 2 x.n+1)^2 ≤ (l2Req (foldedScratchOracleTask.pars x)+1)*
        (l2Lg (foldedScratchOracleTask.pars x)^2*1) := by
        rw [Nat.mul_one,sq]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

/-! ## The stage -/

def l2wsC (L : LocatorPhase) (Cg : CatalogPhase) : ℕ := pcLayoutC+L.C+Cg.C+2^24

set_option maxHeartbeats 8000000 in
theorem l2ws_stage (L : LocatorPhase) (Cg : CatalogPhase) (ps : PlanStage) :
    Nonempty (L2Stage (L2DPre ps) (L2WISetup ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := l2wsLib L Cg
    entry := 0
    K := l2wsC L Cg*(Cenv+1)
    N := Nenv
    g := cheapTime (l2wsC L Cg)
    need := l2wsNeed L Cg
    need_poly := l2wsNeed_poly L Cg
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hE,-⟩ := l2wsLib_get hInst
  obtain ⟨rfl,hLaid,hfr⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,-,hFree⟩,hCtx,hCtxL,hStop,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨-,sz2,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
  have hBc := pcB_le_cap x hp
  have hCells := hOk.cells
  have hDep := hOk.depth
  have hSW := hOk.space
  simp only [l2wsNeed] at hCells hDep
  have hpN : parN pars = x.n := rfl
  rw [hpN] at hCells
  have hlayZ : ((gh.lay+11 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show gh.lay+11 ≤ lim.space by omega)
  push_cast at hlayZ
  -- the main procedure
  have hMain := l2ws_main_imeets L Cg hInst (d := d) hn hIn (show freeBase x hp gh.fr₀ ≤ fr by omega) hOk
  -- the entry run
  have hStopLive : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast at this ⊢; exact this
  have hCtxLive (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi); push_cast at this ⊢; exact this
  set rec := l2wsRec x hp fr with hrec
  have hRec : rec+5 ≤ fr+2^24*(x.n+1)^4 := by
    simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega
  have hfrRec : fr ≤ rec := by simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase]; omega
  have hRun : IEnds lim P d (l2wsEntry (base+1)) ⟨frame [0,(gh.lay : ℤ),(fr : ℤ)],mem⟩ live
      (200+l2wsMainTime L Cg x hp) (fun σ' r' =>
        σ'.loc 0 = rec ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        Seg σ'.mem rec [((rec+5 : ℕ) : ℤ),(l2wsSrt x hp fr : ℤ),(l2wsXi x hp fr : ℤ),(gh.lay : ℤ),
          (pcB x hp : ℤ)] ∧
        L2WSortedAt x hp σ'.mem r' (l2wsSrt x hp fr) rec ∧
        L2WGammaAt x hp σ'.mem r' (l2wsXi x hp fr) rec ∧
        oracleLightDenseSpan r' rec 5 ∧ live ⊆ r') := by
    unfold l2wsEntry
    refine l2ws_set_then (gh.stop : ℤ) ⟨⟨trivial,?_,?_⟩,?_⟩ ⟨⟨trivial,trivial⟩,?_⟩ ?_
      (by norm_num [Expr.cost] <;> omega) ?_
    · change ((10 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · change |(v 1 +' k 10).val _| ≤ lim.word
      simp only [Expr.val,Op.eval,frame]; norm_num; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val,Op.eval,frame,Limits.Addr]; norm_num; constructor <;> omega
    · simp only [Expr.val,Op.eval,frame]; norm_num; push_cast at hStopLive; exact hStopLive
    · simp only [Expr.val,Op.eval,frame]; norm_num
      rw [show (gh.lay : ℤ)+10 = ((gh.lay+10 : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast,h10]
    set σ₁ : State := ⟨Function.update (frame [0,(gh.lay : ℤ),(fr : ℤ)]) 3 (gh.stop : ℤ),mem⟩
      with hσ₁
    have l1 : σ₁.loc 1 = gh.lay := by simp [hσ₁,frame,Function.update_apply]
    have l2 : σ₁.loc 2 = fr := by simp [hσ₁,frame,Function.update_apply]
    have l3 : σ₁.loc 3 = gh.stop := by simp [hσ₁]
    have hStopW : ((gh.stop+14 : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show gh.stop+14 ≤ lim.space by omega)
    push_cast at hStopW
    have hArgSafe : ∀ e ∈ l2wsMainArgs, e.Safe lim σ₁ := by
      intro e he
      simp only [l2wsMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
      rcases he with ⟨i,hi,rfl⟩|rfl
      · refine ⟨⟨trivial,?_,?_⟩,?_⟩
        · change ((i : ℕ) : ℤ) ≤ lim.word; push_cast; omega
        · change |(v 3 +' k i).val σ₁| ≤ lim.word
          simp only [Expr.val,Op.eval,l3]; rw [abs_le]; constructor <;> omega
        · simp only [Expr.val,Op.eval,l3,Limits.Addr]; constructor <;> omega
      · trivial
    have hArgVal : l2wsMainArgs.map (·.val σ₁) = coverArgVals x hp gh.fr₀ fr := by
      rw [← l2ws_args_val (fr := fr) hCtx]
      simp only [l2wsMainArgs,List.map_append,List.map_map,List.map_cons,List.map_nil]
      congr 1
      all_goals first
        | (apply List.map_congr_left
           intro i _
           simp only [Function.comp_apply,Expr.val,Op.eval,l3]
           rw [show (gh.stop : ℤ)+(i : ℤ) = ((gh.stop+i : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast])
        | simp [Expr.val,l2]
    have hArgRead : ∀ e ∈ l2wsMainArgs, OracleNativeExpressionReads σ₁ live e := by
      intro e he
      simp only [l2wsMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
      rcases he with ⟨i,hi,rfl⟩|rfl
      · refine ⟨⟨trivial,trivial⟩,?_⟩
        simp only [Expr.val,Op.eval,l3]
        have := hCtxLive i (by omega); push_cast at this; exact this
      · trivial
    have hArgCost : (l2wsMainArgs.map Expr.cost).sum ≤ 100 := by
      simp [l2wsMainArgs,Expr.cost,List.range_succ]
    refine IEnds.seq (100+2+l2wsMainTime L Cg x hp) (IEnds.call (x := 4) hMain hArgSafe hArgVal
      hArgRead (by omega) (by omega) (Q := fun σ' r' => σ'.loc 1 = gh.lay ∧
        σ'.loc 4 = rec ∧ L2WSMainOut x hp fr mem live (σ'.loc 4) σ'.mem r') ?_) ?_ (by norm_num [Expr.cost] <;> omega)
    · intro ret μ' r' hR
      refine ⟨by simp [Function.update_apply,l1],by simp [hR.1,hrec],by simpa using hR⟩
    rintro ⟨loc2,μ2⟩ r2 ⟨q1,q4,-,hkeep,hseg,hsrt,hgam,hspan,hsub⟩
    simp only at q1 q4 hkeep hseg hsrt hgam hspan hsub
    have hRecS : ((rec+5 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show rec+5 ≤ lim.space by omega)
    push_cast at hRecS
    have hA : (v 4 +' k 3).val ⟨loc2,μ2⟩ = ((rec+3 : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,q4]
    refine IEnds.seq ((v 4 +' k 3).cost+(v 1).cost+1) (IEnds.store (Q := fun σ' r' =>
        σ' = ⟨loc2,Function.update μ2 (rec+3) (gh.lay : ℤ)⟩ ∧ r' = insert ((rec+3 : ℕ) : ℤ) r2)
      ⟨trivial,?_,?_⟩ trivial ?_ ⟨trivial,trivial⟩ trivial le_rfl ?_) ?_ (by norm_num [Expr.cost] <;> omega)
    · change ((3 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · change |(v 4 +' k 3).val _| ≤ lim.word
      rw [hA,abs_le]; constructor <;> omega
    · rw [hA]; constructor <;> omega
    · rw [hA,Int.toNat_natCast]; exact ⟨by simp [Expr.val,q1],rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine IEnds.set (by simp [Expr.Safe]) trivial (by norm_num [Expr.cost] <;> omega) ?_
    have hK3 (z : ℕ) (hz : z < rec) : Function.update μ2 (rec+3) (gh.lay : ℤ) z = μ2 z :=
      Function.update_of_ne (by omega) _ _
    refine ⟨by simp [Expr.val,q4],fun z hz => ?_,fun i hi => ?_,
      hsrt.mono hK3 (Set.subset_insert _ _),hgam.mono hK3 (Set.subset_insert _ _),
      fun i h0 h1 => Set.mem_insert_of_mem _ (hspan i h0 h1),
      hsub.trans (Set.subset_insert _ _)⟩
    · simp only; rw [hK3 z (by omega)]; exact hkeep z hz
    · simp only
      have hi5 : i < 5 := by simpa using hi
      by_cases h3 : i = 3
      · subst h3; simp
      · rw [Function.update_of_ne (by omega)]
        have := hseg i (by simpa using hi5)
        rw [this]
        interval_cases i <;> simp_all
  obtain ⟨σ',t,r',hExec,ht,o0,okeep,oseg,osrt,ogam,ospan,osub⟩ := hRun
  -- the clock
  have hTail : l2wsTailTime (pcW x hp) (pcB x hp)+300 ≤ cheapTime (2^24) pars := by
    unfold l2wsTailTime cheapTime
    rw [hpN]
    have hWN : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hcheap (a b : ℕ) : cheapTime a pars+cheapTime b pars = cheapTime (a+b) pars := by
    unfold cheapTime; ring
  have htC : t ≤ cheapTime (l2wsC L Cg) pars := by
    unfold l2wsMainTime at ht
    rw [← hpars] at ht
    have e : cheapTime (l2wsC L Cg) pars = cheapTime pcLayoutC pars+cheapTime L.C pars+
        cheapTime Cg.C pars+cheapTime (2^24) pars := by
      unfold l2wsC; rw [hcheap,hcheap,hcheap]
    omega
  refine ⟨_,hE,σ',t,r',rec,rec+5,?_,hExec,o0,hfrRec,by omega,?_,?_,?_,okeep,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have hc : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2LayEnv 2 pars := l2ws_cheap_le_env x hn hs
      set e := h2Env pars
      have h1 : cheapTime (l2wsC L Cg) pars ≤ l2wsC L Cg*(Cenv*(e+1)+1) := by
        unfold cheapTime; rw [hpN]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : l2wsC L Cg*(Cenv*(e+1)+1) ≤ l2wsC L Cg*(Cenv+1)*(e+1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
      omega
    · rw [if_neg hreg]; omega
  · show rec+5 ≤ fr+((L.need pars).cells+(Cg.need pars).cells+2^24*(parN pars+1)^4)
    rw [hpN]; omega
  · simpa using oseg 0 (by simp)
  · simpa using ospan 0 le_rfl (by norm_num)
  -- the postcondition
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => okeep z (by omega)) osub,by omega,
    l2wsSrt x hp fr,l2wsXi x hp fr,oseg,ospan,le_rfl,?_,?_,osrt,ogam⟩
  · simp only [l2wsSrt,pcTabBase,pcCatBase,pcMatBase]; omega
  · simp only [l2wsXi,pcMatBase]; omega

theorem frontierL2WI_setup_done : stub_pi% @APSPResearch.Frontier.frontierL2WI_setup.stmt := fun ps => by
  obtain ⟨L⟩ := frontierPC_locators_of_parts frontierPC_locTable_done
    (frontierPC_locLeft_of_pass_done frontierPC_locPass_done) frontierPC_locAct_done
    (frontierPC_locRight_of_pass_done frontierPC_locPass_done)
  obtain ⟨Cg⟩ := frontierPC_catalog_done
  exact l2ws_stage L Cg ps

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Prelude: the entry body and its generic run

Frame `[lay, e]`. The entry reads `stop = mem (lay+10)`, calls the setup main procedure on the cover
frame `coverArgVals fr₀ e` (`ptr = e`), then rewrites the record `rec = [rec+5, srt, xi, 0, B]` into
the header `[rec+5, g1, xi, srt]` with `g1 = e+18·(log n+1)` (`pcLogBody`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

def l2wpMainArgs : List Expr := ((List.range 12).map fun i => M (v 3 +' k i)) ++ [v 1]

def l2wpEntry (pMain pLog : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 10)) ;;
  .call pMain l2wpMainArgs 4 ;;
  .set 5 (M (v 4 +' k 1)) ;;
  .store (v 4 +' k 3) (v 5) ;;
  .set 8 (M (v 3 +' k 0)) ;;
  .call pLog [v 8] 6 ;;
  .set 7 (v 1 +' (k 18 *' v 6)) ;;
  .store (v 4 +' k 1) (v 7) ;;
  .set 0 (v 4)

def l2wpLib (L : LocatorPhase) (Cg : CatalogPhase) (base : ℕ) : Program :=
  [l2wpEntry (base+2) (base+6)] ++ l2wsLib L Cg (base+1)

theorem l2wpLib_get {L : LocatorPhase} {Cg : CatalogPhase} {P : Program} {base : ℕ}
    (h : Installed P base (l2wpLib L Cg base)) :
    P[base]? = some (l2wpEntry (base+2) (base+6)) ∧
    Installed P (base+1) (l2wsLib L Cg (base+1)) := by
  obtain ⟨h1,h2⟩ := frontierP_installed_append h
  exact ⟨by simpa using h1 0 (by simp),by simpa using h2⟩

section Helpers

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wp_set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : e.Gives lim σ z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z,σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq (e.cost+1) (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z,σ.mem⟩ ∧ r' = r)
    he.1 hr le_rfl (by rw [he.2]; exact ⟨rfl,rfl⟩))
    (by rintro _ _ ⟨rfl,rfl⟩; exact h) hT

theorem l2wp_store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : a.Gives lim σ b) (he : e.Gives lim σ z)
    (hb : b < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc,Function.update σ.mem b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq (a.cost+e.cost+1) (IEnds.storeG (Q := fun σ' r' =>
      σ' = ⟨σ.loc,Function.update σ.mem b z⟩ ∧ r' = insert (b : ℤ) r) b z ha he hb hra hre le_rfl
    ⟨rfl,rfl⟩) (by rintro _ _ ⟨rfl,rfl⟩; exact h) hT

theorem l2wp_gM {σ : State} {i c a : ℕ} {z : ℤ} (hi : σ.loc i = a) (hc : (c : ℤ) ≤ lim.word)
    (hab : ((a+c : ℕ) : ℤ) ≤ lim.word) (hs : a+c < lim.space) (hm : σ.mem (a+c) = z) :
    (M (v i +' k c)).Gives lim σ z :=
  gload (gnat (gadd (gv i) (gk hc) (by
    rw [hi,abs_of_nonneg (by positivity)]; push_cast at hab ⊢; exact hab)) (by rw [hi]; push_cast; rfl))
    hs hm

theorem l2wp_gA {σ : State} {i c a : ℕ} (hi : σ.loc i = a) (hc : (c : ℤ) ≤ lim.word)
    (hab : ((a+c : ℕ) : ℤ) ≤ lim.word) : (v i +' k c).Gives lim σ ((a+c : ℕ) : ℤ) :=
  gnat (gadd (gv i) (gk hc) (by
    rw [hi,abs_of_nonneg (by positivity)]; push_cast at hab ⊢; exact hab)) (by rw [hi]; push_cast; rfl)

theorem l2wp_rM {σ : State} {r : Set ℤ} {i c a : ℕ} (hi : σ.loc i = a)
    (hl : ((a+c : ℕ) : ℤ) ∈ r) : OracleNativeExpressionReads σ r (M (v i +' k c)) :=
  rload (rop (rv i) (rk c)) (by simp [Expr.val,Op.eval,hi]) hl

end Helpers

/-! ## The run -/

theorem L2WSortedAt.top_mono {x : OracleInst} {hp : 0 < x.p} {mem : ℕ → ℤ} {live : Set ℤ}
    {srt top top' : ℕ} (h : L2WSortedAt x hp mem live srt top) (ht : top ≤ top') :
    L2WSortedAt x hp mem live srt top' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,h2,by omega,h4⟩

theorem L2WGammaAt.top_mono {x : OracleInst} {hp : 0 < x.p} {mem : ℕ → ℤ} {live : Set ℤ}
    {xi top top' : ℕ} (h : L2WGammaAt x hp mem live xi top) (ht : top ≤ top') :
    L2WGammaAt x hp mem live xi top' := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1,by omega,h3⟩

theorem L2WGamma1At.top_mono {x : OracleInst} {hp : 0 < x.p} {mem : ℕ → ℤ} {live : Set ℤ}
    {g top top' : ℕ} (h : L2WGamma1At x hp mem live g top) (ht : top ≤ top') :
    L2WGamma1At x hp mem live g top' := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1,by omega,h3⟩

theorem L2WGamma1At.mono {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {g top : ℕ} (h : L2WGamma1At x hp mem live g top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') : L2WGamma1At x hp mem' live' g top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,h2,fun i a b => hL (h3 i a b)⟩
  have hi := i.isLt; have hq := q.isLt
  have : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
    calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
      _ = (i.val+1)*pcW x hp := by ring
      _ ≤ mid x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  rw [hK _ (by omega)]
  exact h1 i q

open H2QS in
set_option maxHeartbeats 8000000 in
theorem l2wp_entry_ends (L : LocatorPhase) (Cg : CatalogPhase) {ps : PlanStage} {base : ℕ}
    {P : Program} (hInst : Installed P base (l2wpLib L Cg base)) {lim : Limits} {d : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) {source : ℕ → ℤ}
    {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ} {fr : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hfr : gh.lay+11 ≤ fr)
    (hOk : (l2wsNeed L Cg (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IEnds lim P d (l2wpEntry (base+2) (base+6)) ⟨frame [(gh.lay : ℤ),(fr : ℤ)],mem⟩ live
      (1000+l2wsMainTime L Cg x hp+14*(Nat.log 2 x.n+1)+20)
      (fun σ' r' => σ'.loc 0 = (l2wsRec x hp fr : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        L2WBVPreAt x hp σ'.mem r' (l2wsRec x hp fr) (l2wsRec x hp fr+5) ∧ live ⊆ r') := by
  obtain ⟨hE,hInst'⟩ := l2wpLib_get hInst
  obtain ⟨-,hMn,hLay,hPow,hFill,hLi,hCi⟩ := l2wsLib_get hInst'
  have hLog : P[base+6]? = some pcLogBody := by
    simpa [pcLayoutLib] using hLay 3 (by simp [pcLayoutLib])
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,-,hFree⟩,hCtx,hCtxL,hStop,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨-,sz2,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
  have hBc := pcB_le_cap x hp
  have hCells := hOk.cells
  have hSW := hOk.space
  simp only [l2wsNeed] at hCells
  have hpN : parN pars = x.n := rfl
  rw [hpN] at hCells
  have hMain := l2wp_main_imeets L Cg hInst' (d := d) hn hIn
    (show freeBase x hp gh.fr₀ ≤ fr by omega) hOk
  have hStopLive : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast at this ⊢; exact this
  have hCtxLive (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi); push_cast at this ⊢; exact this
  set rec := l2wsRec x hp fr with hrec
  have hRec : rec+5 ≤ fr+2^24*(x.n+1)^4 := by
    simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega
  have hfrRec : fr ≤ rec := by simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase]; omega
  have hRecSp : rec+5 ≤ lim.space := hRec.trans (by omega)
  have hRecZ : ((rec+5 : ℕ) : ℤ) ≤ lim.word := by
    have : ((rec+5 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRecSp
    omega
  have hW : ∀ n : ℕ, n ≤ rec+5 → (n : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ ((rec+5 : ℕ) : ℤ) := by exact_mod_cast hn
    omega
  have hD : d < lim.depth := by
    have := hOk.depth; simp only [l2wsNeed] at this; omega
  have hlayrec : gh.lay+11 ≤ rec := by omega
  have hstoprec : gh.stop+14 ≤ rec := by omega
  -- the pass context
  have c0 : mem gh.stop = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  set σ₀ : State := ⟨frame [(gh.lay : ℤ),(fr : ℤ)],mem⟩ with hσ₀
  have l0 : σ₀.loc 0 = gh.lay := by simp [hσ₀,frame]
  have hA0 : (M (v 0 +' k 10)).Gives lim σ₀ (gh.stop : ℤ) :=
    l2wp_gM l0 (hW 10 (by omega)) (hW _ (by omega)) (by omega) h10
  have hR0 : OracleNativeExpressionReads σ₀ live (M (v 0 +' k 10)) :=
    l2wp_rM l0 hStopLive
  have hcost0 : (M (v 0 +' k 10)).cost ≤ 10 := by norm_num [Expr.cost]
  refine l2wp_set hA0 hR0 (by omega) ?_
  set σ₁ : State := ⟨Function.update σ₀.loc 3 (gh.stop : ℤ),mem⟩ with hσ₁
  have l1 : σ₁.loc 1 = fr := by simp [hσ₁,hσ₀,frame,Function.update_apply]
  have l3 : σ₁.loc 3 = gh.stop := by simp [hσ₁]
  have hArgSafe : ∀ e ∈ l2wpMainArgs, e.Safe lim σ₁ := by
    intro e he
    simp only [l2wpMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
    rcases he with ⟨i,hi,rfl⟩|rfl
    · refine ⟨⟨trivial,?_,?_⟩,?_⟩
      · change ((i : ℕ) : ℤ) ≤ lim.word; push_cast; have := hW i (by omega); exact_mod_cast this
      · change |(v 3 +' k i).val σ₁| ≤ lim.word
        simp only [Expr.val,Op.eval,l3]; rw [abs_le]
        have := hW (gh.stop+i) (by omega); push_cast at this; constructor <;> omega
      · simp only [Expr.val,Op.eval,l3,Limits.Addr]; constructor <;> omega
    · trivial
  have hArgVal : l2wpMainArgs.map (·.val σ₁) = coverArgVals x hp gh.fr₀ fr := by
    rw [← l2ws_args_val (fr := fr) hCtx]
    simp only [l2wpMainArgs,List.map_append,List.map_map,List.map_cons,List.map_nil]
    congr 1
    all_goals first
      | (apply List.map_congr_left
         intro i _
         simp only [Function.comp_apply,Expr.val,Op.eval,l3]
         rw [show (gh.stop : ℤ)+(i : ℤ) = ((gh.stop+i : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast])
      | simp [Expr.val,l1]
  have hArgRead : ∀ e ∈ l2wpMainArgs, OracleNativeExpressionReads σ₁ live e := by
    intro e he
    simp only [l2wpMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
    rcases he with ⟨i,hi,rfl⟩|rfl
    · refine ⟨⟨trivial,trivial⟩,?_⟩
      simp only [Expr.val,Op.eval,l3]
      have := hCtxLive i (by omega); push_cast at this; exact this
    · trivial
  have hArgCost : (l2wpMainArgs.map Expr.cost).sum ≤ 100 := by
    simp [l2wpMainArgs,Expr.cost,List.range_succ]
  refine IEnds.seq (100+2+l2wsMainTime L Cg x hp) (IEnds.call (x := 4) hMain hArgSafe hArgVal
    hArgRead (by omega) (by omega) (Q := fun σ' r' => σ'.loc 0 = gh.lay ∧ σ'.loc 1 = fr ∧
      σ'.loc 3 = gh.stop ∧ σ'.loc 4 = rec ∧ σ'.loc 5 = σ₁.loc 5 ∧ σ'.loc 8 = σ₁.loc 8 ∧
      L2WSMainOut x hp fr mem live (σ'.loc 4) σ'.mem r' ∧
      L2WGamma1At x hp σ'.mem r' (pcMatBase x fr) (l2wsRec x hp fr)) ?_) ?_ (by omega)
  · intro ret μ' r' ⟨hR,hG⟩
    refine ⟨by simp [Function.update_apply,hσ₁,hσ₀,frame],by simp [Function.update_apply,hσ₁,hσ₀,frame],
      by simp [Function.update_apply,hσ₁],by simp [hR.1,hrec],by simp [Function.update_apply],
      by simp [Function.update_apply],by simpa using hR,by simpa using hG⟩
  rintro ⟨loc2,μ2⟩ r2 ⟨q0,q1,q3,q4,-,-,⟨-,hkeep,hseg,hsrt,hgam,hspan,hsub⟩,hg1⟩
  simp only at q0 q1 q3 q4 hkeep hseg hsrt hgam hspan hsub hg1
  have hlive : ∀ i < 5, ((rec+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    have := hspan (i : ℤ) (by positivity) (by exact_mod_cast hi)
    push_cast; exact this
  have hs0 : μ2 rec = ((rec+5 : ℕ) : ℤ) := hseg 0 (by simp)
  have hs1 : μ2 (rec+1) = (l2wsSrt x hp fr : ℤ) := hseg 1 (by simp)
  have hs2 : μ2 (rec+2) = (l2wsXi x hp fr : ℤ) := hseg 2 (by simp)
  -- set 5 := srt
  set σ₂ : State := ⟨loc2,μ2⟩ with hσ₂
  have hcost1 : (M (v 4 +' k 1)).cost ≤ 10 := by norm_num [Expr.cost]
  have h5 : (M (v 4 +' k 1)).Gives lim σ₂ (l2wsSrt x hp fr : ℤ) :=
    l2wp_gM q4 (hW 1 (by omega)) (hW _ (by omega)) (by omega) hs1
  refine l2wp_set h5 (l2wp_rM q4 (hlive 1 (by norm_num))) (by omega) ?_
  set σ₃ : State := ⟨Function.update loc2 5 (l2wsSrt x hp fr : ℤ),μ2⟩ with hσ₃
  have q4' : σ₃.loc 4 = rec := by simp [hσ₃,Function.update_apply,q4]
  have q5 : σ₃.loc 5 = (l2wsSrt x hp fr : ℤ) := by simp [hσ₃]
  have hcost2 : (v 4 +' k 3).cost ≤ 10 ∧ (v 5).cost ≤ 10 := by norm_num [Expr.cost]
  refine l2wp_store (b := rec+3) (z := (l2wsSrt x hp fr : ℤ))
    (l2wp_gA q4' (hW 3 (by omega)) (hW _ (by omega)))
    (by have := gv (lim := lim) (σ := σ₃) 5; rwa [q5] at this) (by omega)
    (rop (rv 4) (rk 3)) (rv 5) (by omega) ?_
  -- set 8 := n
  set μ3 : ℕ → ℤ := Function.update μ2 (rec+3) (l2wsSrt x hp fr : ℤ) with hμ3
  have hn3 : μ3 (gh.stop+0) = x.n := by
    rw [hμ3,Function.update_of_ne (by omega),hkeep _ (by omega)]; simpa using c0
  set σ₄ : State := ⟨σ₃.loc,Function.update σ₃.mem (rec+3) (l2wsSrt x hp fr : ℤ)⟩ with hσ₄
  have q3' : σ₄.loc 3 = gh.stop := by simp [hσ₄,hσ₃,Function.update_apply,q3]
  have hcost3 : (M (v 3 +' k 0)).cost ≤ 10 := by norm_num [Expr.cost]
  have h8 : (M (v 3 +' k 0)).Gives lim σ₄ (x.n : ℤ) :=
    l2wp_gM q3' (hW 0 (by omega)) (hW _ (by omega)) (by omega) hn3
  refine l2wp_set h8 (l2wp_rM q3' (Set.mem_insert_of_mem _ (hsub (hCtxLive 0 (by norm_num)))))
    (by omega) ?_
  set σ₅ : State := ⟨Function.update σ₄.loc 8 (x.n : ℤ),σ₄.mem⟩ with hσ₅
  have q8 : σ₅.loc 8 = x.n := by simp [hσ₅]
  have hc8 : ([v 8].map Expr.cost).sum ≤ 10 := by norm_num [Expr.cost]
  have hWordN : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hIn.word
  have hB1 : 2*x.n+2 ≤ (2*x.n)^132 := by
    have h1 : (2*x.n)^2 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 2*x.n+2 ≤ (2*x.n)^2 := by
      have e : (2*x.n)^2 = 4*(x.n*x.n) := by ring
      have h3 : x.n ≤ x.n*x.n := Nat.le_mul_self _
      omega
    exact h2.trans h1
  obtain ⟨t6,r6,ht6,e6⟩ := pc_regcall (loc := σ₅.loc) (mem := σ₅.mem) (x := 6) (live := Set.insert (((rec+3 : ℕ) : ℤ)) r2)
    (res := ((Nat.log 2 x.n+1 : ℕ) : ℤ)) (vals := [(x.n : ℤ)]) (args := [v 8]) (d := d) hLog
    pcLayout_noHeap.2.2.2.1 hD
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,q8]) (pcLog_ends (B := (2*x.n)^132) hn (by exact_mod_cast hWordN) hB1)
  have hk6 := e6.keeps
  refine IEnds.seq (12+14*(Nat.log 2 x.n+1)+20) (Q₁ := fun σ' r' =>
    σ' = ⟨Function.update σ₅.loc 6 ((Nat.log 2 x.n+1 : ℕ) : ℤ),σ₅.mem⟩ ∧
      Set.insert (((rec+3 : ℕ) : ℤ)) r2 ⊆ r') ⟨_,t6,r6,e6,by omega,rfl,hk6⟩ ?_ (by omega)
  rintro _ r6' ⟨rfl,hsub3⟩
  set σ₆ : State := ⟨Function.update σ₅.loc 6 ((Nat.log 2 x.n+1 : ℕ) : ℤ),σ₅.mem⟩ with hσ₆
  have l6 : σ₆.loc 6 = ((Nat.log 2 x.n+1 : ℕ) : ℤ) := by simp [hσ₆]
  have l1' : σ₆.loc 1 = fr := by simp [hσ₆,hσ₅,hσ₄,hσ₃,Function.update_apply,q1]
  have hmat : fr+18*(Nat.log 2 x.n+1) ≤ rec := by
    simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase,pcRoom]; omega
  have hg : (v 1 +' (k 18 *' v 6)).Gives lim σ₆ ((pcMatBase x fr : ℕ) : ℤ) := by
    have a1 := gk (lim := lim) (σ := σ₆) (n := 18) (hW 18 (by omega))
    have a2 : (v 6).Gives lim σ₆ ((Nat.log 2 x.n+1 : ℕ) : ℤ) := gnat (gv 6) l6
    have a0 : (v 1).Gives lim σ₆ (fr : ℤ) := gnat (gv 1) l1'
    have a3 := gmul a1 a2 (by
      have := hW (18*(Nat.log 2 x.n+1)) (by omega)
      rw [abs_of_nonneg (by positivity)]; push_cast at this ⊢; linarith)
    have a4 := gadd a0 a3 (by
      have := hW (fr+18*(Nat.log 2 x.n+1)) (by omega)
      rw [abs_of_nonneg (by positivity)]; push_cast at this ⊢; linarith)
    exact gnat a4 (by simp only [pcMatBase,pcRoom]; push_cast; ring)
  have hcost7 : (v 1 +' (k 18 *' v 6)).cost ≤ 10 := by norm_num [Expr.cost]
  refine l2wp_set hg (rop (rv 1) (rop (rk 18) (rv 6))) (by omega) ?_
  set σ₇ : State := ⟨Function.update σ₆.loc 7 ((pcMatBase x fr : ℕ) : ℤ),σ₆.mem⟩ with hσ₇
  have q4'' : σ₇.loc 4 = rec := by
    simp [hσ₇,hσ₆,hσ₅,hσ₄,hσ₃,Function.update_apply,q4]
  have q7 : σ₇.loc 7 = ((pcMatBase x fr : ℕ) : ℤ) := by simp [hσ₇]
  have hcost8 : (v 4 +' k 1).cost ≤ 10 ∧ (v 7).cost ≤ 10 := by norm_num [Expr.cost]
  refine l2wp_store (b := rec+1) (z := ((pcMatBase x fr : ℕ) : ℤ))
    (l2wp_gA q4'' (hW 1 (by omega)) (hW _ (by omega)))
    (by have := gv (lim := lim) (σ := σ₇) 7; rwa [q7] at this) (by omega)
    (rop (rv 4) (rk 1)) (rv 7) (by omega) ?_
  have hcost9 : (v 4).cost ≤ 10 := by norm_num [Expr.cost]
  set μ4 : ℕ → ℤ := Function.update σ₇.mem (rec+1) ((pcMatBase x fr : ℕ) : ℤ) with hμ4
  have g4 : (v 4).Gives lim ⟨σ₇.loc,μ4⟩ (rec : ℤ) := gnat (gv 4) q4''
  refine IEnds.set g4.1 (rv 4) ?_ ?_
  · omega
  rw [g4.2]
  have hK4 : ∀ z < rec, μ4 z = μ2 z := fun z hz => by
    simp only [hμ4,hσ₇,hσ₆,hσ₅,hσ₄,hσ₃]
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  have hsub2 : r2 ⊆ Set.insert (((rec+1 : ℕ) : ℤ)) r6' := fun a ha =>
    Set.mem_insert_of_mem _ (hsub3 (Set.mem_insert_of_mem _ ha))
  refine ⟨by simp,fun z hz => ?_,?_,hsub.trans hsub2⟩
  · simp only
    rw [hK4 z (by omega),hkeep z hz]
  · refine ⟨pcMatBase x fr,l2wsXi x hp fr,l2wsSrt x hp fr,?_,?_,by omega,?_,?_,?_⟩
    · intro t ht
      have ht4 : t < 4 := by simpa using ht
      have hE : ∀ z, z ≠ rec+1 → z ≠ rec+3 → μ4 z = μ2 z := fun z h1 h3 => by
        simp only [hμ4,hσ₇,hσ₆,hσ₅,hσ₄,hσ₃]
        rw [Function.update_of_ne h1,Function.update_of_ne h3]
      have e1 : μ4 (rec+1) = ((pcMatBase x fr : ℕ) : ℤ) := by simp [hμ4]
      have e3 : μ4 (rec+3) = (l2wsSrt x hp fr : ℤ) := by
        simp only [hμ4,hσ₇,hσ₆,hσ₅,hσ₄,hσ₃]
        rw [Function.update_of_ne (by omega)]; simp
      dsimp only
      interval_cases t
      · show μ4 (rec+0) = ((rec+5 : ℕ) : ℤ)
        rw [hE _ (by omega) (by omega)]; exact hs0
      · exact e1
      · show μ4 (rec+2) = (l2wsXi x hp fr : ℤ)
        rw [hE _ (by omega) (by omega)]; exact hs2
      · exact e3
    · intro i h0 h1
      exact hsub2 (hspan i h0 (by omega))
    · exact (hg1.mono hK4 hsub2).top_mono (by omega)
    · exact (hgam.mono hK4 hsub2).top_mono (by omega)
    · exact (hsrt.mono hK4 hsub2).top_mono (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 vector: the prelude `frontierL2WBV_prelude`

`frontierL2WBV_prelude_done : type_of% @frontierL2WBV_prelude`. The entry
runs the setup main procedure (locator and catalog phases, sorted catalog) and rewrites its record
into the header `[f, g1, g2, sc]`. Clock `C·(l2wbvPreWork + n²(log n+1)² + 1)`: the reused
procedures cost `O(n²(log n+1)²)`. Memory above `f` is not framed, scratch of the phases lies there.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wp_time_le (L : LocatorPhase) (Cg : CatalogPhase) (x : OracleInst) (hp : 0 < x.p)
    (hn : 0 < x.n) (hBc : pcB x hp ≤ pcCap x hp) (hcapN : pcCap x hp ≤ 2^pcW x hp)
    (hNn : 2^pcW x hp ≤ 65536*x.n^2) :
    1000+l2wsMainTime L Cg x hp+14*(Nat.log 2 x.n+1)+20 ≤
      cheapTime (l2wsC L Cg+2000) (foldedScratchOracleTask.pars x) := by
  set pars := foldedScratchOracleTask.pars x with hpars
  have hpN : parN pars = x.n := rfl
  have hcheap (a b : ℕ) : cheapTime a pars+cheapTime b pars = cheapTime (a+b) pars := by
    unfold cheapTime; ring
  have hTail : l2wsTailTime (pcW x hp) (pcB x hp)+300 ≤ cheapTime (2^24) pars := by
    unfold l2wsTailTime cheapTime
    rw [hpN]
    have hWN : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have htC : 200+l2wsMainTime L Cg x hp ≤ cheapTime (l2wsC L Cg) pars := by
    unfold l2wsMainTime
    rw [← hpars]
    have e : cheapTime (l2wsC L Cg) pars = cheapTime pcLayoutC pars+cheapTime L.C pars+
        cheapTime Cg.C pars+cheapTime (2^24) pars := by
      unfold l2wsC; rw [hcheap,hcheap,hcheap]
    omega
  have hY : Nat.log 2 x.n+1 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := by
    have h1 : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    calc Nat.log 2 x.n+1 ≤ (Nat.log 2 x.n+1)^2 := Nat.le_self_pow (by norm_num) _
      _ ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_left _ (by omega)
  have h2000 : cheapTime 2000 pars = 2000*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
    unfold cheapTime; rw [hpN]
  have hs : cheapTime (l2wsC L Cg+2000) pars = cheapTime (l2wsC L Cg) pars+cheapTime 2000 pars := by
    rw [hcheap]
  rw [hs,h2000]
  omega

set_option maxHeartbeats 8000000 in
theorem frontierL2WBV_prelude_of (ps : PlanStage) : Nonempty (L2WBVPre ps) := by
  obtain ⟨L⟩ := frontierPC_locators_of_parts frontierPC_locTable_done
    (frontierPC_locLeft_of_pass_done frontierPC_locPass_done) frontierPC_locAct_done
    (frontierPC_locRight_of_pass_done frontierPC_locPass_done)
  obtain ⟨Cg⟩ := frontierPC_catalog_done
  obtain ⟨s,k,hpoly⟩ := l2wsNeed_poly L Cg
  refine ⟨{
    lib := l2wpLib L Cg
    entry := 0
    C := l2wsC L Cg+2000
    depth := fun pars => (l2wsNeed L Cg pars).depth
    depth_poly := ⟨s,k,fun pars => (hpoly pars).2.2⟩
    scratch := fun pars => (l2wsNeed L Cg pars).cells
    scratch_poly := ⟨s,k,fun pars => (hpoly pars).2.1⟩
    word := fun pars => (l2wsNeed L Cg pars).word
    word_poly := ⟨s,k,fun pars => (hpoly pars).1⟩
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live e hLaid hle hdep hsp hsw hw
  have hOk : (l2wsNeed L Cg (foldedScratchOracleTask.pars x)).Ok lim e d :=
    ⟨hw,hsp,hsw,hdep⟩
  obtain ⟨hE,-⟩ := l2wpLib_get hInst
  have hIn : InputFacts x hp lim source mem live gh.fr₀ := by
    obtain ⟨⟨hIn,-,-,-⟩,-⟩ := hLaid
    exact hIn
  have hn : 0 < x.n := hIn.pre.1.n_pos
  have key := l2wp_entry_ends L Cg hInst hn hLaid hle hOk
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨-,-,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
  have hBc := pcB_le_cap x hp
  have hT := l2wp_time_le L Cg x hp hn hBc hcapN hNn
  have hcs : cheapTime (l2wsC L Cg+2000) (foldedScratchOracleTask.pars x) =
      (l2wsC L Cg+2000)*(x.n^2*(Nat.log 2 x.n+1)^2+1) := rfl
  have hCl : (l2wsC L Cg+2000)*(x.n^2*(Nat.log 2 x.n+1)^2+1) ≤
      (l2wsC L Cg+2000)*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1) :=
    Nat.mul_le_mul_left _ (by omega)
  refine IMeets.of_body (p := base+0) (by simpa using hE) (key.mono (by omega) ?_)
  rintro σ' r' ⟨h0,hkeep,hpre,hsub⟩
  have hrec : e ≤ l2wsRec x hp e := by
    simp only [l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase]; omega
  have hf : l2wsRec x hp e+5 ≤ e+(l2wsNeed L Cg (foldedScratchOracleTask.pars x)).cells := by
    have hCells := hOk.cells
    obtain ⟨-,sz2,-,-⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
    simp only [l2wsNeed,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase] at sz2 hBc hcapN ⊢
    have : parN (foldedScratchOracleTask.pars x) = x.n := rfl
    rw [this]; omega
  exact ⟨l2wsRec x hp e,l2wsRec x hp e+5,h0,hrec,by omega,hf,hsub,hkeep,hpre⟩

/-- `frontierL2WBV_prelude`, proved. -/
theorem frontierL2WBV_prelude_done : stub_pi% @frontierL2WBV_prelude.stmt := frontierL2WBV_prelude_of

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, cat: the setup stage `frontierH2Q3WC_setup`

`frontierH2Q3WC_setup_done : type_of% @frontierH2Q3WC_setup`.

Body (frame `[b, r, fr]`, `r` the `H2Q3WPos` record `[fr,r₁,pl,pr]`):
```
v3 := M(r+1) ; v4 := M(v3+1)                      -- r₁, ctx
v5 := main(M(ctx+0..11), fr)                       -- rec = [rec+5, srt, xi, 0, B]
v13 := s ; v14 := p ; v6 := clog₄(s,p) ; v7 := ceil(v6)    -- M, T = M+k
v8 := 4^(T-M) ; v10 := M(rec+4)·v8                 -- 4^k, W
v14 := n ; (v11, v12) := counting loop ; v11 := v11·n·n    -- len = ⌈n/s⌉·n²
v15 := rec+5 ; M(v15..v15+9) := [v15+10, r₁, pl, pr, B, srt, xi − M·T, W, len, T]
v0 := v15
```
The main procedure is the cover setup main procedure of the low bank prelude
(`l2wp_main_imeets`); the clock is the one of `l2ws_stage`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def h2q3wcMainArgs : List Expr := ((List.range 12).map fun i => M (v 4 +' k i)) ++ [v 2]

/-- One round of the block count: `J += [c = 0]`, `c := (c+1) mod s`. -/
def h2q3wcCountStep : Stmt :=
  .ite (v 12 =' k 0) (.set 11 (v 11 +' k 1)) (.set 11 (v 11)) ;;
  .set 12 (v 12 +' k 1) ;;
  .ite (v 12 =' v 13) (.set 12 (k 0)) (.set 12 (v 12))

def h2q3wcA (pMain : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;;
  .set 4 (M (v 3 +' k 1)) ;;
  .call pMain h2q3wcMainArgs 5

def h2q3wcB (pClog pCeil : ℕ) : Stmt :=
  .set 13 (M (v 4 +' k 5)) ;;
  .set 14 (M (v 4 +' k 6)) ;;
  .call pClog [v 13,v 14] 6 ;;
  .call pCeil [v 6] 7 ;;
  .set 8 (k 1) ;;
  Stmt.for 9 (v 7 -' v 6) (.set 8 (v 8 *' k 4)) ;;
  .set 10 (M (v 5 +' k 4) *' v 8) ;;
  .set 14 (M (v 4)) ;;
  .set 11 (k 0) ;;
  .set 12 (k 0) ;;
  Stmt.for 9 (v 14) h2q3wcCountStep ;;
  .set 11 ((v 11 *' v 14) *' v 14)

def h2q3wcStores : Stmt :=
  .store (v 15) (v 15 +' k 10) ;;
  .store (v 15 +' k 1) (v 3) ;;
  .store (v 15 +' k 2) (v 16) ;;
  .store (v 15 +' k 3) (v 17) ;;
  .store (v 15 +' k 4) (v 18) ;;
  .store (v 15 +' k 5) (v 19) ;;
  .store (v 15 +' k 6) (v 20) ;;
  .store (v 15 +' k 7) (v 10) ;;
  .store (v 15 +' k 8) (v 11) ;;
  .store (v 15 +' k 9) (v 7) ;;
  .set 0 (v 15)

def h2q3wcC : Stmt :=
  .set 15 (v 5 +' k 5) ;;
  .set 16 (M (v 1 +' k 2)) ;;
  .set 17 (M (v 1 +' k 3)) ;;
  .set 18 (M (v 5 +' k 4)) ;;
  .set 19 (M (v 5 +' k 1)) ;;
  .set 20 (M (v 5 +' k 2) -' (v 6 *' v 7)) ;;
  h2q3wcStores

def h2q3wcSetupBody (pMain pClog pCeil : ℕ) : Stmt :=
  h2q3wcA pMain ;; h2q3wcB pClog pCeil ;; h2q3wcC

/-- The library: the body, then the cover setup library (main at `base+2`, `clog₄` at `base+3`,
`ceil` at `base+4`). -/
def h2q3wcSetupLib (L : LocatorPhase) (Cg : CatalogPhase) (base : ℕ) : Program :=
  [h2q3wcSetupBody (base+2) (base+3) (base+4)] ++ l2wsLib L Cg (base+1)

theorem h2q3wcSetupLib_get {L : LocatorPhase} {Cg : CatalogPhase} {P : Program} {base : ℕ}
    (h : Installed P base (h2q3wcSetupLib L Cg base)) :
    P[base]? = some (h2q3wcSetupBody (base+2) (base+3) (base+4)) ∧
    Installed P (base+1) (l2wsLib L Cg (base+1)) ∧
    P[base+3]? = some pcClog4Body ∧ P[base+4]? = some pcCeilBody := by
  obtain ⟨h1,h2⟩ := frontierP_installed_append h
  have h2' : Installed P (base+1) (l2wsLib L Cg (base+1)) := by simpa using h2
  obtain ⟨-,-,hLay,-⟩ := l2wsLib_get h2'
  refine ⟨by simpa using h1 0 (by simp),h2',?_,?_⟩
  · simpa [pcLayoutLib] using hLay 0 (by simp [pcLayoutLib])
  · simpa [pcLayoutLib,Nat.add_assoc] using hLay 1 (by simp [pcLayoutLib])

/-! ## Arithmetic -/

theorem h2q3wc_step_math (s j : ℕ) (hs : 1 ≤ s) :
    (j+1+s-1)/s = (j+s-1)/s+(if j%s = 0 then 1 else 0) ∧
    (j+1)%s = (if j%s+1 = s then 0 else j%s+1) := by
  have hj := Nat.div_add_mod j s
  have hr := Nat.mod_lt j (show s > 0 by omega)
  set q := j/s with hq
  set r := j%s with hrd
  have e1 : (q+1)*s = s*q+s := by ring
  have e2 : (q+2)*s = s*q+s+s := by ring
  have e0 : q*s = s*q := by ring
  refine ⟨?_,?_⟩
  · by_cases h0 : r = 0
    · rw [if_pos h0]
      have a1 : (j+1+s-1)/s = q+1 := Nat.div_eq_of_lt_le (by rw [e1]; omega) (by rw [e2]; omega)
      have a2 : (j+s-1)/s = q := Nat.div_eq_of_lt_le (by rw [e0]; omega) (by rw [e1]; omega)
      omega
    · rw [if_neg h0]
      have a1 : (j+1+s-1)/s = q+1 := Nat.div_eq_of_lt_le (by rw [e1]; omega) (by rw [e2]; omega)
      have a2 : (j+s-1)/s = q+1 := Nat.div_eq_of_lt_le (by rw [e1]; omega) (by rw [e2]; omega)
      omega
  · have : j+1 = (r+1)+s*q := by omega
    rw [this,Nat.add_mul_mod_self_left]
    by_cases h1 : r+1 = s
    · rw [if_pos h1,h1,Nat.mod_self]
    · rw [if_neg h1]; exact Nat.mod_eq_of_lt (by omega)

/-- The cover frame from a pass context stored at `ctx`. -/
theorem h2q3wc_args_val {x : OracleInst} {hp : 0 < x.p} {fr₀ stop ctx fr : ℕ} {mem : ℕ → ℤ}
    (hCtx : Seg mem ctx (passContext x hp fr₀ stop)) :
    ((List.range 12).map fun i => mem (ctx+i)) ++ [(fr : ℤ)] = coverArgVals x hp fr₀ fr := by
  apply List.ext_getElem
  · simp [coverArgVals,foldedScratchOracleTask]
  · intro i h1 h2
    have hi : i < 13 := by simpa using h1
    by_cases h12 : i < 12
    · rw [List.getElem_append_left (by simpa using h12)]
      simp only [List.getElem_map,List.getElem_range]
      rw [hCtx i (by simp [passContext,slabArgVals,foldedScratchOracleTask]; omega)]
      interval_cases i <;> simp [passContext,slabArgVals,coverArgVals,foldedScratchOracleTask]
    · obtain rfl : i = 12 := by omega
      simp [coverArgVals,foldedScratchOracleTask]

/-! ## The loops -/

section Loops

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wc_pow_iends {σ : State} {r : Set ℤ} {t : ℕ} {hi : Expr} (ha : σ.loc 8 = 1)
    (hhi : ∀ σ' : State, σ'.mem = σ.mem → (∀ y, y ≠ 8 → y ≠ 9 → σ'.loc y = σ.loc y) →
      hi.Safe lim σ' ∧ hi.val σ' = t ∧ OracleNativeExpressionReads σ' r hi)
    (hw : ((4^t : ℕ) : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 9 hi (.set 8 (v 8 *' k 4))) σ r (t*(hi.cost+11)+hi.cost+5) fun σ' r' =>
      σ'.loc 8 = ((4^t : ℕ) : ℤ) ∧ (∀ y, y ≠ 8 → y ≠ 9 → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have hpow : ∀ u ≤ t, ((4^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hu) hw
  refine IEnds.for (fun u σ' r' => σ'.loc 8 = ((4^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 4
    ⟨by dsimp only; rw [Function.update_of_ne (by norm_num),ha]; simp,
      fun y h1 h2 => by simp [h2],rfl,rfl⟩ ?_ ?_ ?_ htw (le_of_eq (by ring))
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
      ⟨?_,?_,?_,?_,rfl⟩
    · have := hpow 1 (by omega); simpa using this
    · simp only [Expr.val,Op.eval,a7]
      rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]
      have := hpow (u+1) hu
      push_cast at this ⊢; rw [pow_succ] at this; exact this
    · simp [Function.update_apply,hloc]
    · dsimp only; rw [Function.update_of_ne (by norm_num)]; simp [Expr.val,Op.eval,a7,pow_succ]
    · intro y h1 h2
      simp [Function.update_apply,h1,h2,aloc y h1 h2]
    · simp [amem]
  · rintro σ' r' hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨a7,aloc,amem,rfl⟩
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    exact hhi σ' amem aloc

/-- `x := e` on an arbitrary state, from a `Gives`. -/
theorem h2q3wc_setLast {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : e.Gives lim σ z) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q ⟨Function.update σ.loc x z,σ.mem⟩ r) : IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 hr hT (by rw [he.2]; exact h)

/-- After `j` rounds: `J = (j+s-1)/s` and `c = j % s`. -/
theorem h2q3wc_count_iends {σ : State} {r : Set ℤ} {n s : ℕ} (hs : 1 ≤ s)
    (h13 : σ.loc 13 = s) (h14 : σ.loc 14 = n) (h11 : σ.loc 11 = 0) (h12 : σ.loc 12 = 0)
    (hw : ((n+s+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 9 (v 14) h2q3wcCountStep) σ r (40*n+10) fun σ' r' =>
      σ'.loc 11 = (((n+s-1)/s : ℕ) : ℤ) ∧
      (∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hW : ∀ z : ℕ, z ≤ n+s+1 → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  refine IEnds.for (fun j σ' r' => σ'.loc 11 = (((j+s-1)/s : ℕ) : ℤ) ∧
      σ'.loc 12 = ((j%s : ℕ) : ℤ) ∧
      (∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) n 30
    ⟨?_,?_,fun y h9 _ _ => by simp [Function.update_of_ne h9],rfl,rfl⟩ ?_ ?_ ?_ (hW n (by omega))
    (by simp only [Expr.cost]; omega)
  · simp only [Function.update_of_ne (show (11 : ℕ) ≠ 9 by omega),h11]
    have : (0+s-1)/s = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; rfl
  · simp [Function.update_of_ne (show (12 : ℕ) ≠ 9 by omega),h12]
  · rintro j τ r' hj h9 ⟨a11,a12,ao,am,rfl⟩
    obtain ⟨e1,e2⟩ := h2q3wc_step_math s j hs
    have hjs : j%s < s := Nat.mod_lt _ (by omega)
    have hB : (j+1+s-1)/s ≤ n+s := (Nat.div_le_self _ _).trans (by omega)
    have a13 : τ.loc 13 = s := (ao 13 (by omega) (by omega) (by omega)).trans h13
    set A := (j+s-1)/s with hA
    set B := (j+1+s-1)/s with hBd
    set c := j%s with hc
    set D := (j+1)%s with hD
    clear_value A B c D
    have hDs : D ≤ s := by split_ifs at e2 <;> omega
    refine IEnds.seq 10 (Q₁ := fun σ' r'' => σ' = ⟨Function.update τ.loc 11 (B : ℤ),τ.mem⟩ ∧
      r'' = r') ?_ ?_ (by norm_num)
    · refine IEnds.ite ⟨trivial,(gk (hW 0 (by omega))).1⟩ (condReads_reg rfl rfl).2 (fun hc0 => ?_)
        (fun hc0 => ?_) (by simp [Cond.cost,Expr.cost])
      · have h0 : c = 0 := by
          simp only [Cond.Holds,Expr.val,a12] at hc0; exact_mod_cast hc0
        rw [if_pos h0] at e1
        exact h2q3wc_setLast (gnat (gadd (gv 11) (gk (hW 1 (by omega)))
          (by rw [a11]; exact gabs (by positivity) (by push_cast; omega) (hW B (by omega))))
          (by rw [a11]; push_cast; omega)) (rop (rv 11) (rk 1)) (by simp [Expr.cost]) ⟨rfl,rfl⟩
      · have h0 : c ≠ 0 := by
          simp only [Cond.Holds,Expr.val,a12] at hc0; exact_mod_cast hc0
        rw [if_neg h0,Nat.add_zero] at e1
        exact h2q3wc_setLast (gnat (gv 11) (by rw [a11,e1])) (rv 11) (by simp [Expr.cost]) ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    set τ₁ : State := ⟨Function.update τ.loc 11 (B : ℤ),τ.mem⟩ with hτ₁
    have b12 : τ₁.loc 12 = (c : ℤ) := by simp [hτ₁,Function.update_apply,a12]
    refine l2wp_set (z := ((c+1 : ℕ) : ℤ)) (gnat (gadd (gv 12) (gk (hW 1 (by omega)))
      (by rw [b12]; exact gabs (by positivity) (by push_cast; omega) (hW (c+1) (by omega))))
      (by rw [b12]; push_cast; ring)) (rop (rv 12) (rk 1)) (by simp [Expr.cost]) ?_
    set τ₂ : State := ⟨Function.update τ₁.loc 12 ((c+1 : ℕ) : ℤ),τ₁.mem⟩ with hτ₂
    have c12 : τ₂.loc 12 = ((c+1 : ℕ) : ℤ) := by simp [hτ₂]
    have c13 : τ₂.loc 13 = s := by simp [hτ₂,hτ₁,Function.update_apply,a13]
    refine IEnds.ite ⟨trivial,trivial⟩ (condReads_reg rfl rfl).2 (fun hc1 => ?_) (fun hc1 => ?_)
      (by simp [Cond.cost,Expr.cost])
    · have h1 : c+1 = s := by
        simp only [Cond.Holds,Expr.val,c12,c13] at hc1; exact_mod_cast hc1
      rw [if_pos h1] at e2
      refine h2q3wc_setLast (z := ((0 : ℕ) : ℤ)) (gk (hW 0 (by omega))) (rk 0) (by simp [Expr.cost]) ?_
      refine ⟨by simp [hτ₂,hτ₁,Function.update_apply,h9],?_,?_,fun y h9' h11 h12 => ?_,
        by simp [hτ₂,hτ₁,am],rfl⟩
      · simp [hτ₂,hτ₁,Function.update_apply]
      · simp [e2]
      · simp [hτ₂,hτ₁,Function.update_apply,h9',h11,h12,ao y h9' h11 h12]
    · have h1 : c+1 ≠ s := by
        simp only [Cond.Holds,Expr.val,c12,c13] at hc1; exact_mod_cast hc1
      rw [if_neg h1] at e2
      refine h2q3wc_setLast (z := ((c+1 : ℕ) : ℤ)) (gnat (gv 12) c12) (rv 12) (by simp [Expr.cost]) ?_
      refine ⟨by simp [hτ₂,hτ₁,Function.update_apply,h9],?_,?_,fun y h9' h11 h12 => ?_,
        by simp [hτ₂,hτ₁,am],rfl⟩
      · simp [hτ₂,hτ₁,Function.update_apply]
      · simp [e2]
      · simp [hτ₂,hτ₁,Function.update_apply,h9',h11,h12,ao y h9' h11 h12]
  · rintro σ' r' h9 ⟨a11,-,ao,am,rfl⟩
    exact ⟨a11,ao,am,rfl⟩
  · rintro j σ' r' hj h9 ⟨-,-,ao,-,-⟩
    have := ao 14 (by omega) (by omega) (by omega)
    exact ⟨trivial,by simp [Expr.val,this,h14],trivial⟩

set_option maxHeartbeats 4000000 in
/-- The register part: `M`, `T = M+k`, `W = B·4^k` and `len`. -/
theorem h2q3wc_partB_iends {pClog pCeil : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d < lim.depth) {σ : State} {r : Set ℤ}
    {ctx rec : ℕ} (h4 : σ.loc 4 = ctx) (h5 : σ.loc 5 = rec)
    (m0 : σ.mem ctx = x.n) (m5 : σ.mem (ctx+5) = x.s) (m6 : σ.mem (ctx+6) = x.p)
    (m4 : σ.mem (rec+4) = (pcB x hp : ℤ))
    (l0 : ((ctx : ℕ) : ℤ) ∈ r) (l5 : ((ctx+5 : ℕ) : ℤ) ∈ r) (l6 : ((ctx+6 : ℕ) : ℤ) ∈ r)
    (l4 : ((rec+4 : ℕ) : ℤ) ∈ r) (hsp : ctx+6 < lim.space) (hsp' : rec+4 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3wcB pClog pCeil) σ r (60*pcW x hp+50*x.n+200) fun σ' r' =>
      σ'.loc 6 = (mid x hp : ℤ) ∧ σ'.loc 7 = (pcW x hp : ℤ) ∧ σ'.loc 10 = (h2q3wWidth x hp : ℤ) ∧
      σ'.loc 11 = (x.len : ℤ) ∧ (∀ y < 6, σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  obtain ⟨nh0,nh1,-,-,-⟩ := pcLayout_noHeap
  obtain ⟨hMid,hT11,hMT,h4M,h2T,_,_,h2T'⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,_,_⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  obtain ⟨-,-,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  set Mi := mid x hp with hMi
  set T := pcW x hp with hT
  have hTiff' : ∀ j, j < T ↔ 1000*j < 10107*Mi := hTiff
  set N := (2*x.n)^4 with hN
  have hN1 : 2*x.n ≤ N := by
    calc 2*x.n = (2*x.n)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN132 : ∀ e ≤ 132, (2*x.n)^e ≤ (2*x.n)^132 := fun e he => Nat.pow_le_pow_right (by omega) he
  have hWv : ∀ z : ℕ, z ≤ (2*x.n)^132 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hz
    push_cast at this; exact this.trans hWord
  set Bb := 20000*N*N with hBdef
  have hBw : (Bb : ℤ) ≤ lim.word := by
    have h15 : 20000 ≤ (2*x.n)^15 :=
      calc 20000 ≤ 2^15 := by norm_num
        _ ≤ (2*x.n)^15 := Nat.pow_le_pow_left (by omega) 15
    have : Bb ≤ (2*x.n)^132 := by
      calc Bb ≤ (2*x.n)^15*N*N := by rw [hBdef]; gcongr
        _ = (2*x.n)^23 := by rw [hN, ← pow_add, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact hWv _ this
  have hNN : N ≤ N*N := Nat.le_mul_of_pos_right _ (by omega)
  have hBN : 20000*N ≤ Bb := by rw [hBdef, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hNN
  have hM2n : Mi ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4M
  have hsW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hTn : T ≤ 22*x.n := by omega
  have hsn : x.s ≤ 2*x.n := by
    obtain ⟨-,-,-,-,-,h6,-,-⟩ := pcLayout_size x hp hn hs hFit
    exact (Nat.le_mul_of_pos_right _ hp).trans h6
  have hMi' : Nat.clog 4 (x.s*x.p) = Mi := rfl
  have h32 : 32*x.n ≤ (2*x.n)^132 := by
    have h1 : x.n ≤ x.n^5 := Nat.le_self_pow (by norm_num) _
    have h2 : 32*x.n ≤ (2*x.n)^5 := by
      calc 32*x.n ≤ 32*x.n^5 := Nat.mul_le_mul_left _ h1
        _ = (2*x.n)^5 := by ring
    exact h2.trans (hN132 5 (by norm_num))
  have hTw : (T : ℤ) ≤ lim.word := hWv T (by omega)
  have hk4 : 4^outer x hp ≤ (2*x.n)^8 := by
    calc 4^outer x hp ≤ 4^T := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^T)^2 := by rw [← pow_mul, show (4 : ℕ) = 2^2 by norm_num, ← pow_mul, mul_comm]
      _ ≤ ((2*x.n)^4)^2 := Nat.pow_le_pow_left h2T 2
      _ = (2*x.n)^8 := by rw [← pow_mul]
  have hBT : pcB x hp ≤ (2*x.n)^4 := hBc.trans (hcapN.trans h2T)
  have hW132 : h2q3wWidth x hp ≤ (2*x.n)^132 := by
    calc h2q3wWidth x hp = pcB x hp*4^outer x hp := rfl
      _ ≤ (2*x.n)^4*(2*x.n)^8 := Nat.mul_le_mul hBT hk4
      _ = (2*x.n)^12 := by rw [← pow_add]
      _ ≤ _ := hN132 12 (by norm_num)
  -- step 1: v13 := s
  refine l2wp_set (l2wp_gM h4 (hsW 5 (by omega)) (hsW (ctx+5) (by omega)) (by omega) m5)
    (l2wp_rM h4 l5) (by norm_num [Expr.cost]) ?_
  set σ₁ : State := ⟨Function.update σ.loc 13 (x.s : ℤ),σ.mem⟩ with hσ₁
  have q4 : σ₁.loc 4 = ctx := by simp [hσ₁,Function.update_apply,h4]
  -- step 2: v14 := p
  refine l2wp_set (l2wp_gM q4 (hsW 6 (by omega)) (hsW (ctx+6) (by omega)) (by omega) m6)
    (l2wp_rM q4 l6) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₂ : State := ⟨Function.update σ₁.loc 14 (x.p : ℤ),σ₁.mem⟩ with hσ₂
  -- step 3: v6 := M
  obtain ⟨t1,r1,ht1,e1⟩ := pc_regcall (loc := σ₂.loc) (mem := σ₂.mem) (x := 6) (live := r)
    (res := (Mi : ℤ)) (vals := [(x.s : ℤ),(x.p : ℤ)]) (args := [v 13,v 14]) (d := d) hClog nh0 hD
    (by intro e he; simp at he; rcases he with rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hσ₂,hσ₁,Function.update_apply])
    (pcClog4_ends (B := Bb) hBw (by change 4^Mi ≤ Bb; omega) (by omega))
  refine IEnds.seq (([v 13,v 14].map Expr.cost).sum+2+(12*Nat.clog 4 (x.s*x.p)+20))
    (Q₁ := fun σ' r' => σ' = ⟨Function.update σ₂.loc 6 (Mi : ℤ),σ₂.mem⟩ ∧ r ⊆ r')
    ⟨_,t1,r1,e1,ht1,rfl,e1.keeps⟩ ?_ (by rw [hMi']; norm_num [Expr.cost] <;> omega)
  rintro _ r1' ⟨rfl,hr1⟩
  set σ₃ : State := ⟨Function.update σ₂.loc 6 (Mi : ℤ),σ₂.mem⟩ with hσ₃
  -- step 4: v7 := T
  obtain ⟨t2,r2,ht2,e2⟩ := pc_regcall (loc := σ₃.loc) (mem := σ₃.mem) (x := 7) (live := r1')
    (res := (T : ℤ)) (vals := [((Mi : ℕ) : ℤ)]) (args := [v 6]) (d := d) hCeil nh1 hD
    (by intro e he; simp at he; subst he; simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,hσ₃])
    (pcCeil_ends (B := Bb) hBw hTiff' (by omega) (by omega) (by omega))
  refine IEnds.seq (([v 6].map Expr.cost).sum+2+(10*T+20))
    (Q₁ := fun σ' r' => σ' = ⟨Function.update σ₃.loc 7 (T : ℤ),σ₃.mem⟩ ∧ r1' ⊆ r')
    ⟨_,t2,r2,e2,ht2,rfl,e2.keeps⟩ ?_ (by norm_num [Expr.cost] <;> omega)
  rintro _ r2' ⟨rfl,hr2⟩
  set σ₄ : State := ⟨Function.update σ₃.loc 7 (T : ℤ),σ₃.mem⟩ with hσ₄
  -- step 5: v8 := 1
  refine l2wp_set (gk (hsW 1 (by omega))) (rk 1) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₅ : State := ⟨Function.update σ₄.loc 8 ((1 : ℕ) : ℤ),σ₄.mem⟩ with hσ₅
  have f7 : σ₅.loc 7 = T := by simp [hσ₅,hσ₄,Function.update_apply]
  have f6 : σ₅.loc 6 = Mi := by simp [hσ₅,hσ₄,hσ₃,Function.update_apply]
  -- step 6: v8 := 4^k
  refine IEnds.seq _ (h2q3wc_pow_iends (σ := σ₅) (t := outer x hp) (hi := v 7 -' v 6)
    (by simp [hσ₅]) (fun σ' hm hloc => ?_) (hWv _ (hk4.trans (hN132 8 (by norm_num))))
    (hWv _ (show outer x hp ≤ (2*x.n)^132 by omega)))
    ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  · have a7 : σ'.loc 7 = T := (hloc 7 (by norm_num) (by norm_num)).trans f7
    have a6 : σ'.loc 6 = Mi := (hloc 6 (by norm_num) (by norm_num)).trans f6
    refine ⟨⟨trivial,trivial,?_⟩,?_,⟨trivial,trivial⟩⟩
    · simp only [Expr.val,Op.eval,a7,a6]
      rw [abs_le]; constructor <;> omega
    · simp only [Expr.val,Op.eval,a7,a6]; rw [hOut]; push_cast [hMT]; ring
  rintro σ₆ r6 ⟨a8,ao,am,rfl⟩
  have g5 : σ₆.loc 5 = rec := (ao 5 (by norm_num) (by norm_num)).trans
    (by simp [hσ₅,hσ₄,hσ₃,hσ₂,hσ₁,Function.update_apply,h5])
  have g4 : σ₆.loc 4 = ctx := (ao 4 (by norm_num) (by norm_num)).trans
    (by simp [hσ₅,hσ₄,hσ₃,hσ₂,q4,Function.update_apply])
  have gm : σ₆.mem = σ.mem := am
  have rr : r ⊆ r6 := hr1.trans hr2
  -- step 7: v10 := W
  refine l2wp_set (z := (h2q3wWidth x hp : ℤ)) (gnat (gmul (l2wp_gM (z := (pcB x hp : ℤ)) g5 (hsW 4 (by omega))
      (hsW (rec+4) (by omega)) hsp' (by rw [gm]; exact m4)) (gv 8) (by
        rw [a8,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]
        have := hWv _ hW132; push_cast at this ⊢; exact this)) (by rw [a8]; push_cast; ring))
    (rop (l2wp_rM g5 (rr l4)) (rv 8)) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₇ : State := ⟨Function.update σ₆.loc 10 (h2q3wWidth x hp : ℤ),σ₆.mem⟩ with hσ₇
  have k4 : σ₇.loc 4 = ctx := by simp [hσ₇,Function.update_apply,g4]
  -- step 8: v14 := n
  refine l2wp_set (z := (x.n : ℤ)) (gload (n := ctx) (gnat (gv 4) k4) (by omega) (by rw [gm]; exact m0))
    (rload (rv 4) (by simp [Expr.val,k4]) (rr l0)) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₈ : State := ⟨Function.update σ₇.loc 14 (x.n : ℤ),σ₇.mem⟩ with hσ₈
  -- steps 9, 10: v11 := 0, v12 := 0
  refine l2wp_set (gk (hsW 0 (by omega))) (rk 0) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₉ : State := ⟨Function.update σ₈.loc 11 ((0 : ℕ) : ℤ),σ₈.mem⟩ with hσ₉
  refine l2wp_set (gk (hsW 0 (by omega))) (rk 0) (by norm_num [Expr.cost] <;> omega) ?_
  set σ₁₀ : State := ⟨Function.update σ₉.loc 12 ((0 : ℕ) : ℤ),σ₉.mem⟩ with hσ₁₀
  have p13 : σ₁₀.loc 13 = x.s := by
    simp [hσ₁₀,hσ₉,hσ₈,hσ₇,Function.update_apply,ao 13 (by norm_num) (by norm_num),hσ₅,hσ₄,hσ₃,
      hσ₂,hσ₁]
  have p14 : σ₁₀.loc 14 = x.n := by simp [hσ₁₀,hσ₉,hσ₈]
  -- step 11: the count
  have hns : x.n+x.s+1 ≤ (2*x.n)^132 := by
    have : x.n+x.s+1 ≤ (2*x.n)^2 := by
      have h1 : x.n ≤ x.n*x.n := Nat.le_mul_self _
      have h2 : (2*x.n)^2 = 4*(x.n*x.n) := by ring
      clear * - hn hsn h1 h2; omega
    exact this.trans (hN132 2 (by norm_num))
  refine IEnds.seq (40*x.n+10) (h2q3wc_count_iends (σ := σ₁₀) hs p13 p14 (by simp [hσ₁₀,hσ₉])
    (by simp [hσ₁₀]) (hWv _ hns)) ?_ (by norm_num [Expr.cost] <;> omega)
  rintro σ₁₁ r11 ⟨c11,co,cm,rfl⟩
  have c14 : σ₁₁.loc 14 = x.n := (co 14 (by norm_num) (by norm_num) (by norm_num)).trans p14
  -- step 12: v11 := len
  have hJn : (x.n+x.s-1)/x.s ≤ x.n := by
    refine Nat.div_le_of_le_mul ?_
    have e : x.s*x.n = x.s*(x.n-1)+x.s := by rw [← Nat.mul_succ]; congr 1; omega
    have f : x.n-1 ≤ x.s*(x.n-1) := Nat.le_mul_of_pos_left _ hs
    omega
  have hlen : x.len = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
  have hl3 : x.len ≤ (2*x.n)^132 := by
    have : x.len ≤ (2*x.n)^3 := by
      rw [hlen]
      refine (Nat.mul_le_mul hJn (le_refl (x.n*x.n))).trans ?_
      have h2 : (2*x.n)^3 = 8*(x.n*(x.n*x.n)) := by ring
      rw [h2]; omega
    exact this.trans (hN132 3 (by norm_num))
  set J := (x.n+x.s-1)/x.s with hJ
  clear_value J
  have hJn2 : J*x.n ≤ (2*x.n)^132 := by
    have : J*x.n ≤ x.len := by rw [hlen]; exact Nat.mul_le_mul_left _ (Nat.le_mul_self _)
    omega
  refine h2q3wc_setLast (z := (x.len : ℤ)) (gnat (gmul (gmul (gv 11) (gv 14) ?_) (gv 14) ?_) ?_)
    (rop (rop (rv 11) (rv 14)) (rv 14)) (by norm_num [Expr.cost] <;> omega) ?_
  · rw [c11,c14,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]
    have := hWv _ hJn2; push_cast at this; exact this
  · rw [c11,c14,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]
    have := hWv _ hl3; rw [hlen] at this; push_cast at this ⊢; linarith
  · rw [c11,c14,hlen]; push_cast; ring
  have co' : ∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → σ₁₁.loc y = σ₁₀.loc y := co
  refine ⟨?_,?_,?_,?_,fun y hy => ?_,?_,rr⟩
  · simp only [Function.update_apply,show (6 : ℕ) ≠ 11 by norm_num,if_false]
    rw [co' 6 (by norm_num) (by norm_num) (by norm_num)]
    simp [hσ₁₀,hσ₉,hσ₈,hσ₇,Function.update_apply,ao 6 (by norm_num) (by norm_num),hσ₅,hσ₄,hσ₃]
  · simp only [Function.update_apply,show (7 : ℕ) ≠ 11 by norm_num,if_false]
    rw [co' 7 (by norm_num) (by norm_num) (by norm_num)]
    simp [hσ₁₀,hσ₉,hσ₈,hσ₇,Function.update_apply,ao 7 (by norm_num) (by norm_num),hσ₅,hσ₄]
  · simp only [Function.update_apply,show (10 : ℕ) ≠ 11 by norm_num,if_false]
    rw [co' 10 (by norm_num) (by norm_num) (by norm_num)]
    simp [hσ₁₀,hσ₉,hσ₈,hσ₇]
  · simp
  · simp only [Function.update_apply,show y ≠ 11 by omega,if_false]
    rw [co' y (by omega) (by omega) (by omega)]
    simp [hσ₁₀,hσ₉,hσ₈,hσ₇,Function.update_apply,show y ≠ 12 by omega,show y ≠ 11 by omega,
      show y ≠ 14 by omega,show y ≠ 10 by omega,ao y (by omega) (by omega),hσ₅,hσ₄,hσ₃,hσ₂,hσ₁,
      show y ≠ 8 by omega,show y ≠ 7 by omega,show y ≠ 6 by omega,show y ≠ 13 by omega]
  · simp only; rw [cm]; exact gm


/-- One register store `M(v15+i) := v ρ`, then `s`. -/
theorem h2q3wc_storeReg {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T i ρ bs : ℕ} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h15 : L 15 = bs) (hρ : L ρ = z) (hi : (i : ℤ) ≤ lim.word)
    (hw : ((bs+i : ℕ) : ℤ) ≤ lim.word) (hsp : bs+i < lim.space) (hT : 5 ≤ T)
    (h : IEnds lim P d s ⟨L,Function.update μ (bs+i) z⟩ (insert ((bs+i : ℕ) : ℤ) r) (T-5) Q) :
    IEnds lim P d (.store (v 15 +' k i) (v ρ) ;; s) ⟨L,μ⟩ r T Q := by
  have g := l2wp_gA (σ := ⟨L,μ⟩) (i := 15) (c := i) h15 hi hw
  have gρ : (v ρ).Gives lim (⟨L,μ⟩ : State) z := by
    have := gv (lim := lim) (σ := (⟨L,μ⟩ : State)) ρ
    simp only at this; rwa [hρ] at this
  refine l2wp_store g gρ hsp (rop (rv 15) (rk i)) (rv ρ) (by simp [Expr.cost]; omega) ?_
  exact h.mono (by simp [Expr.cost]) (fun _ _ h => h)

set_option maxHeartbeats 4000000 in
/-- The ten stores and the return. -/
theorem h2q3wc_stores_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {V bs : ℕ}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ} (hV : ∀ z : ℕ, z ≤ V → (z : ℤ) ≤ lim.word)
    (h15 : L 15 = bs) (h3 : L 3 = a1) (h16 : L 16 = a2) (h17 : L 17 = a3) (h18 : L 18 = a4)
    (h19 : L 19 = a5) (h20 : L 20 = a6) (h10 : L 10 = a7) (h11 : L 11 = a8) (h7 : L 7 = a9)
    (ha0 : a0 = bs+10) (hsp : bs+10 ≤ lim.space) (hbV : bs+10 ≤ V) :
    IEnds lim P d h2q3wcStores ⟨L,μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = (bs : ℤ) ∧ (∀ z < bs, σ'.mem z = μ z) ∧
      Seg σ'.mem bs [(a0 : ℤ),(a1 : ℤ),(a2 : ℤ),(a3 : ℤ),(a4 : ℤ),(a5 : ℤ),(a6 : ℤ),(a7 : ℤ),
        (a8 : ℤ),(a9 : ℤ)] ∧ oracleLightDenseSpan r' bs 10 ∧ r ⊆ r' := by
  have hw : ∀ i ≤ 10, ((bs+i : ℕ) : ℤ) ≤ lim.word := fun i hi => hV _ (by omega)
  have hi : ∀ i ≤ 10, ((i : ℕ) : ℤ) ≤ lim.word := fun i hi => hV _ (by omega)
  unfold h2q3wcStores
  -- store 0 (address `v 15`)
  have g0 : (v 15).Gives lim (⟨L,μ⟩ : State) ((bs : ℕ) : ℤ) := gnat (gv 15) h15
  have g10 : (v 15 +' k 10).Gives lim (⟨L,μ⟩ : State) ((a0 : ℕ) : ℤ) := by
    have h := gadd (gv (lim := lim) (σ := (⟨L,μ⟩ : State)) 15) (gk (hi 10 le_rfl)) (by
      show |L 15+((10 : ℕ) : ℤ)| ≤ lim.word
      rw [h15,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; have := hw 10 le_rfl; push_cast at this ⊢; exact this)
    exact gnat h (by show L 15+((10 : ℕ) : ℤ) = _; rw [h15,ha0]; push_cast; ring)
  refine l2wp_store g0 g10 (by omega) (rv 15) (rop (rv 15) (rk 10)) (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 1) h15 h3 (hi 1 (by norm_num)) (hw 1 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 2) h15 h16 (hi 2 (by norm_num)) (hw 2 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 3) h15 h17 (hi 3 (by norm_num)) (hw 3 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 4) h15 h18 (hi 4 (by norm_num)) (hw 4 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 5) h15 h19 (hi 5 (by norm_num)) (hw 5 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 6) h15 h20 (hi 6 (by norm_num)) (hw 6 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 7) h15 h10 (hi 7 (by norm_num)) (hw 7 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 8) h15 h11 (hi 8 (by norm_num)) (hw 8 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_storeReg (i := 9) h15 h7 (hi 9 (by norm_num)) (hw 9 (by norm_num)) (by omega)
    (by simp [Expr.cost]) ?_
  refine h2q3wc_setLast (gnat (gv 15) h15) (rv 15) (by simp [Expr.cost]) ?_
  refine ⟨by simp,fun z hz => ?_,fun i hi' => ?_,fun i h0 h1 => ?_,fun z hz => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · have : i < 10 := by simpa using hi'
    interval_cases i <;> simp [Function.update_apply]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 10 := by exact_mod_cast h1
    interval_cases j <;> simp
  · simp only [Set.mem_insert_iff]; tauto

set_option maxHeartbeats 4000000 in
/-- The record part: load the values, then store the record `[bs+10, r₁, pl, pr, B, srt, mat, W,
len, T]` at `bs = rec+5`. -/
theorem h2q3wc_partC_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {V rr r₁ rec pl pr B srt mat Mi T W len : ℕ} (hV : ∀ z : ℕ, z ≤ V → (z : ℤ) ≤ lim.word)
    (l1 : L 1 = rr) (l3 : L 3 = r₁) (l5 : L 5 = rec) (l6 : L 6 = Mi) (l7 : L 7 = T)
    (l10 : L 10 = W) (l11 : L 11 = len)
    (m2 : μ (rr+2) = pl) (m3 : μ (rr+3) = pr) (m4 : μ (rec+4) = B) (m1 : μ (rec+1) = srt)
    (mx : μ (rec+2) = ((mat+Mi*T : ℕ) : ℤ))
    (v2 : ((rr+2 : ℕ) : ℤ) ∈ r) (v3 : ((rr+3 : ℕ) : ℤ) ∈ r) (v4 : ((rec+4 : ℕ) : ℤ) ∈ r)
    (v1 : ((rec+1 : ℕ) : ℤ) ∈ r) (vx : ((rec+2 : ℕ) : ℤ) ∈ r)
    (hsp : rec+15 ≤ lim.space) (hrr : rr+3 < lim.space)
    (bV : rec+15 ≤ V ∧ rr+3 ≤ V ∧ mat+Mi*T ≤ V) :
    IEnds lim P d h2q3wcC ⟨L,μ⟩ r 200 fun σ' r' =>
      σ'.loc 0 = ((rec+5 : ℕ) : ℤ) ∧ (∀ z < rec+5, σ'.mem z = μ z) ∧
      Seg σ'.mem (rec+5) [((rec+15 : ℕ) : ℤ),(r₁ : ℤ),(pl : ℤ),(pr : ℤ),(B : ℤ),(srt : ℤ),(mat : ℤ),
        (W : ℤ),(len : ℤ),(T : ℤ)] ∧ oracleLightDenseSpan r' (rec+5) 10 ∧ r ⊆ r' := by
  obtain ⟨b1,b2,b3⟩ := bV
  unfold h2q3wcC
  refine l2wp_set (l2wp_gA l5 (hV 5 (by omega)) (hV (rec+5) (by omega))) (rop (rv 5) (rk 5))
    (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (pl : ℤ)) (l2wp_gM (by simp [Function.update_apply,l1])
    (hV 2 (by omega)) (hV (rr+2) (by omega)) (by omega) m2)
    (l2wp_rM (by simp [Function.update_apply,l1]) v2) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (pr : ℤ)) (l2wp_gM (by simp [Function.update_apply,l1])
    (hV 3 (by omega)) (hV (rr+3) (by omega)) (by omega) m3)
    (l2wp_rM (by simp [Function.update_apply,l1]) v3) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (B : ℤ)) (l2wp_gM (by simp [Function.update_apply,l5])
    (hV 4 (by omega)) (hV (rec+4) (by omega)) (by omega) m4)
    (l2wp_rM (by simp [Function.update_apply,l5]) v4) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (srt : ℤ)) (l2wp_gM (by simp [Function.update_apply,l5])
    (hV 1 (by omega)) (hV (rec+1) (by omega)) (by omega) m1)
    (l2wp_rM (by simp [Function.update_apply,l5]) v1) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (mat : ℤ)) (gnat (gsub (l2wp_gM (z := ((mat+Mi*T : ℕ) : ℤ))
    (by simp [Function.update_apply,l5]) (hV 2 (by omega)) (hV (rec+2) (by omega)) (by omega) mx)
    (gmul (gv 6) (gv 7) ?_) ?_) ?_) (rop (l2wp_rM (by simp [Function.update_apply,l5]) vx)
      (rop (rv 6) (rv 7))) (by simp [Expr.cost]) ?_
  rotate_right
  · refine (h2q3wc_stores_iends (bs := rec+5) (a0 := rec+15) (a1 := r₁) (a2 := pl) (a3 := pr)
      (a4 := B) (a5 := srt) (a6 := mat) (a7 := W) (a8 := len) (a9 := T) hV (by simp) (by simp [l3])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [l10]) (by simp [l11])
      (by simp [l7]) (by omega) (by omega) (by omega)).mono (by simp [Expr.cost]) ?_
    rintro σ' r' ⟨q0,q1,q2,q3,q4⟩
    refine ⟨q0,q1,?_,q3,q4⟩
    simpa using q2
  · simp only [Function.update_apply]; simp [l6,l7]
    have := hV (Mi*T) (by omega); push_cast at this ⊢
    first | exact this | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact this)
  · simp only [Function.update_apply]; simp [l6,l7]
    have := hV mat (by omega); push_cast at this ⊢
    first | exact this | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact this) | linarith
  · simp only [Function.update_apply]; simp [l6,l7]


end Loops

/-! ## The stage -/

def h2q3wcNeed (L : LocatorPhase) (Cg : CatalogPhase) (pars : List ℕ) : Need :=
  { l2wsNeed L Cg pars with cells := (l2wsNeed L Cg pars).cells+16 }

theorem h2q3wcNeed_poly (L : LocatorPhase) (Cg : CatalogPhase) : PolyNeedN (h2q3wcNeed L Cg) := by
  obtain ⟨s,k,h⟩ := l2wsNeed_poly L Cg
  refine ⟨max s 16+1,k,fun pars => ?_⟩
  have m : polyBound s k pars ≤ polyBound (max s 16) k pars := polyBound_mono (by omega) le_rfl pars
  have g := h2Q_polyBound_ge (max s 16) k pars
  have e := h2Q_polyBound_succ (max s 16) k pars
  obtain ⟨a1,a2,a3⟩ := h pars
  refine ⟨?_,?_,?_⟩
  · show (l2wsNeed L Cg pars).word ≤ _; omega
  · show (l2wsNeed L Cg pars).cells+16 ≤ _; omega
  · show (l2wsNeed L Cg pars).depth ≤ _; omega

def h2q3wcC0 (L : LocatorPhase) (Cg : CatalogPhase) : ℕ := l2wsC L Cg+2000+2^23

theorem h2q3wc_time_le (L : LocatorPhase) (Cg : CatalogPhase) (x : OracleInst) (hp : 0 < x.p)
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    l2wsMainTime L Cg x hp+60*pcW x hp+50*x.n+700 ≤
      cheapTime (h2q3wcC0 L Cg) (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,-,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hT := l2wp_time_le L Cg x hp hn hBc hcapN hNn
  have hcheap (a b : ℕ) : cheapTime a (foldedScratchOracleTask.pars x)+
      cheapTime b (foldedScratchOracleTask.pars x) = cheapTime (a+b) (foldedScratchOracleTask.pars x) := by
    unfold cheapTime; ring
  have hW : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
  have h2 : cheapTime (2^23) (foldedScratchOracleTask.pars x) = 2^23*(x.n^2*(Nat.log 2 x.n+1)^2+1) := rfl
  have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  have hn2 : x.n ≤ x.n^2 := Nat.le_self_pow (by norm_num) _
  have : 60*pcW x hp+50*x.n ≤ cheapTime (2^23) (foldedScratchOracleTask.pars x) := by
    rw [h2]; clear * - hW hNn hX hn2 hn; omega
  unfold h2q3wcC0
  rw [← hcheap]
  omega

set_option maxHeartbeats 16000000 in
theorem h2q3wc_stage (L : LocatorPhase) (Cg : CatalogPhase) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3WPos ps) (H2Q3WCatA ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wcSetupLib L Cg
    entry := 0
    K := h2q3wcC0 L Cg*(Cenv+1)
    N := Nenv
    g := cheapTime (h2q3wcC0 L Cg)
    need := h2q3wcNeed L Cg
    need_poly := h2q3wcNeed_poly L Cg
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hInst',hClog,hCeil⟩ := h2q3wcSetupLib_get hInst
  obtain ⟨r₁,pl,pr,hHead,hTl,hTr⟩ := hPre
  have hHead' := hHead
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead'
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  obtain ⟨-,sz2,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hpN : parN pars = x.n := rfl
  have hCells : fr+((l2wsNeed L Cg pars).cells+16) ≤ lim.space := hOk.cells
  have hSW := hOk.space
  have hDep : d+(l2wsNeed L Cg pars).depth ≤ lim.depth := hOk.depth
  simp only [l2wsNeed,hpN] at hCells hDep
  have hD : d < lim.depth := by omega
  have hOkL : (l2wsNeed L Cg pars).Ok lim fr d :=
    ⟨hOk.word,by simp only [l2wsNeed,hpN]; omega,hOk.space,by simp only [l2wsNeed]; omega⟩
  have hMain := l2wp_main_imeets L Cg hInst' hn hIn (show freeBase x hp fr0 ≤ fr by omega) hOkL
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  set rec := l2wsRec x hp fr with hrec
  have hRec : rec+5 ≤ fr+2^24*(x.n+1)^4 := by
    simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega
  have hfrRec : fr ≤ rec := by simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase,pcMatBase]; omega
  have hcat : pcMatBase x fr+pcW x hp*pcW x hp ≤ rec := by
    simp only [hrec,l2wsRec,l2wsSrt,pcTabBase,pcCatBase]; omega
  have hsW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  -- memory and live facts of the input
  have hrfr' : r+4 ≤ fr := by simpa using hrfr
  have e1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have e2 : mem (r+2) = pl := by simpa using hSeg 2 (by simp)
  have e3 : mem (r+3) = pr := by simpa using hSeg 3 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lr : ∀ i < 4, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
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
  -- the run
  set σ₀ : State := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ with hσ₀
  have l1 : σ₀.loc 1 = r := by simp [hσ₀,frame]
  have hRun : IEnds lim P d (h2q3wcSetupBody (base+2) (base+3) (base+4)) σ₀ live
      (l2wsMainTime L Cg x hp+60*pcW x hp+50*x.n+700) (fun σ' r' =>
        σ'.loc 0 = ((rec+5 : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        Seg σ'.mem (rec+5) [((rec+15 : ℕ) : ℤ),(r₁ : ℤ),(pl : ℤ),(pr : ℤ),(pcB x hp : ℤ),
          (l2wsSrt x hp fr : ℤ),(pcMatBase x fr : ℤ),(h2q3wWidth x hp : ℤ),(x.len : ℤ),
          (pcW x hp : ℤ)] ∧ oracleLightDenseSpan r' (rec+5) 10 ∧ live ⊆ r' ∧
        L2WSortedAt x hp σ'.mem r' (l2wsSrt x hp fr) rec ∧
        L2WGammaAt x hp σ'.mem r' (l2wsXi x hp fr) rec ∧
        L2WGamma1At x hp σ'.mem r' (pcMatBase x fr) rec) := by
    unfold h2q3wcSetupBody
    refine IEnds.seq (200+l2wsMainTime L Cg x hp) (Q₁ := fun σ' r' => σ'.loc 1 = r ∧
      σ'.loc 3 = r₁ ∧ σ'.loc 4 = ctx ∧ σ'.loc 5 = rec ∧
      L2WSMainOut x hp fr mem live (σ'.loc 5) σ'.mem r' ∧
      L2WGamma1At x hp σ'.mem r' (pcMatBase x fr) (l2wsRec x hp fr)) ?_ ?_ (by omega)
    · unfold h2q3wcA
      refine l2wp_set (z := (r₁ : ℤ)) (l2wp_gM l1 (hsW 1 (by omega)) (hsW (r+1) (by omega)) (by omega) e1)
        (l2wp_rM l1 (lr 1 (by norm_num))) (by norm_num [Expr.cost] <;> omega) ?_
      set σ₁ : State := ⟨Function.update σ₀.loc 3 (r₁ : ℤ),σ₀.mem⟩ with hσ₁
      have k3 : σ₁.loc 3 = r₁ := by simp [hσ₁]
      refine l2wp_set (z := (ctx : ℤ)) (l2wp_gM k3 (hsW 1 (by omega)) (hsW (r₁+1) (by omega))
        (by omega) f1) (l2wp_rM k3 lr₁) (by norm_num [Expr.cost] <;> omega) ?_
      set σ₂ : State := ⟨Function.update σ₁.loc 4 (ctx : ℤ),σ₁.mem⟩ with hσ₂
      have k4 : σ₂.loc 4 = ctx := by simp [hσ₂]
      have k2 : σ₂.loc 2 = fr := by simp [hσ₂,hσ₁,hσ₀,Function.update_apply,frame]
      have hArgSafe : ∀ e ∈ h2q3wcMainArgs, e.Safe lim σ₂ := by
        intro e he
        simp only [h2q3wcMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
        rcases he with ⟨i,hi,rfl⟩|rfl
        · exact (l2wp_gM (z := mem (ctx+i)) k4 (hsW i (by omega)) (hsW (ctx+i) (by omega))
            (by omega) rfl).1
        · trivial
      have hArgVal : h2q3wcMainArgs.map (·.val σ₂) = coverArgVals x hp fr0 fr := by
        rw [← h2q3wc_args_val (fr := fr) hCtx]
        simp only [h2q3wcMainArgs,List.map_append,List.map_map,List.map_cons,List.map_nil]
        congr 1
        all_goals first
          | (apply List.map_congr_left
             intro i _
             simp only [Function.comp_apply,Expr.val,Op.eval,k4]
             rw [show (ctx : ℤ)+(i : ℤ) = ((ctx+i : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast])
          | simp [Expr.val,k2]
      have hArgRead : ∀ e ∈ h2q3wcMainArgs, OracleNativeExpressionReads σ₂ live e := by
        intro e he
        simp only [h2q3wcMainArgs,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at he
        rcases he with ⟨i,hi,rfl⟩|rfl
        · exact l2wp_rM k4 (lc i (by omega))
        · trivial
      have hArgCost : (h2q3wcMainArgs.map Expr.cost).sum ≤ 100 := by
        simp [h2q3wcMainArgs,Expr.cost,List.range_succ]
      refine IEnds.call (x := 5) hMain hArgSafe hArgVal hArgRead hD (by norm_num [Expr.cost] at *; omega)
        fun ret μ' r' ⟨hR,hG⟩ => ⟨?_,?_,?_,?_,?_,?_⟩
      · simp [Function.update_apply,hσ₂,hσ₁,hσ₀,frame]
      · simp [Function.update_apply,hσ₂,hσ₁]
      · simp [Function.update_apply,hσ₂]
      · simp [hR.1,hrec]
      · simpa using hR
      · simpa using hG
    rintro ⟨loc2,μ2⟩ r2 ⟨q1,q3,q4,q5,⟨-,hkeep,hseg,hsrt,hgam,hspan,hsub⟩,hg1⟩
    simp only at q1 q3 q4 q5 hkeep hseg hsrt hgam hspan hsub hg1
    have hl : ∀ i < 5, ((rec+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
      have := hspan (i : ℤ) (by positivity) (by exact_mod_cast hi)
      push_cast; exact this
    have s0 : μ2 (rec+4) = (pcB x hp : ℤ) := by simpa using hseg 4 (by simp)
    have s1 : μ2 (rec+1) = (l2wsSrt x hp fr : ℤ) := by simpa using hseg 1 (by simp)
    have s2 : μ2 (rec+2) = (l2wsXi x hp fr : ℤ) := by simpa using hseg 2 (by simp)
    refine IEnds.seq (60*pcW x hp+50*x.n+200) (h2q3wc_partB_iends hClog hCeil hn hs hFit hWord hD
      (σ := ⟨loc2,μ2⟩) (ctx := ctx) (rec := rec) q4 q5
      (by show μ2 ctx = _; rw [hkeep _ (by omega)]; exact c0)
      (by show μ2 (ctx+5) = _; rw [hkeep _ (by omega)]; exact c5)
      (by show μ2 (ctx+6) = _; rw [hkeep _ (by omega)]; exact c6) s0
      (hsub (by simpa using lc 0 (by norm_num))) (hsub (lc 5 (by norm_num)))
      (hsub (lc 6 (by norm_num))) (hl 4 (by norm_num)) (by omega) (by omega) hSW) ?_ (by omega)
    rintro ⟨LB,μB⟩ rB ⟨b6,b7,b10,b11,bo,bm,brr⟩
    simp only at b6 b7 b10 b11 bo bm
    subst bm
    have hx : μB (rec+2) = ((pcMatBase x fr+mid x hp*pcW x hp : ℕ) : ℤ) := s2
    refine (h2q3wc_partC_iends (V := lim.space) (rr := r) (r₁ := r₁) (rec := rec) (pl := pl)
      (pr := pr) (B := pcB x hp) (srt := l2wsSrt x hp fr) (mat := pcMatBase x fr) (Mi := mid x hp)
      (T := pcW x hp) (W := h2q3wWidth x hp) (len := x.len) hsW
      ((bo 1 (by norm_num)).trans q1) ((bo 3 (by norm_num)).trans q3) ((bo 5 (by norm_num)).trans q5)
      b6 b7 b10 b11
      (by rw [hkeep _ (by omega)]; exact e2) (by rw [hkeep _ (by omega)]; exact e3) s0 s1 hx
      (brr (hsub (lr 2 (by norm_num)))) (brr (hsub (lr 3 (by norm_num)))) (brr (hl 4 (by norm_num)))
      (brr (hl 1 (by norm_num))) (brr (hl 2 (by norm_num))) (by omega) (by omega)
      ⟨by omega,by omega,by
        have := Nat.mul_le_mul_right (pcW x hp) (show mid x hp ≤ pcW x hp by simp only [pcW]; omega)
        omega⟩).mono (by omega) ?_
    rintro σ' r' ⟨o0,okeep,oseg,ospan,osub⟩
    have hK : ∀ z < rec, σ'.mem z = μB z := fun z hz => okeep z (by omega)
    refine ⟨o0,fun z hz => ?_,oseg,ospan,hsub.trans (brr.trans osub),
      (hsrt.mono hK (brr.trans osub)),(hgam.mono hK (brr.trans osub)),(hg1.mono hK (brr.trans osub))⟩
    rw [okeep z (by omega)]; exact hkeep z hz
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,osrt,ogam,og1⟩ := hRun
  have hTime : l2wsMainTime L Cg x hp+60*pcW x hp+50*x.n+700 ≤ cheapTime (h2q3wcC0 L Cg) pars :=
    h2q3wc_time_le L Cg x hp hn hs hFit
  refine ⟨_,by simpa using hE,σ',t,live',rec+5,rec+15,?_,hExec,o0,by omega,by omega,?_,
    by simpa using oseg 0 (by simp),by simpa using ospan 0 le_rfl (by norm_num),okeep,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have hc : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2LayEnv 2 pars := l2ws_cheap_le_env x hn hs
      set e := h2Env pars
      have h1 : cheapTime (h2q3wcC0 L Cg) pars ≤ h2q3wcC0 L Cg*(Cenv*(e+1)+1) := by
        unfold cheapTime; rw [hpN]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : h2q3wcC0 L Cg*(Cenv*(e+1)+1) ≤ h2q3wcC0 L Cg*(Cenv+1)*(e+1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      omega
    · rw [if_neg hreg]; omega
  · show rec+15 ≤ fr+((l2wsNeed L Cg pars).cells+16)
    simp only [l2wsNeed,hpN]; omega
  -- the postcondition
  have hK : ∀ z < fr, σ'.mem z = mem z := okeep
  refine ⟨r₁,pl,pr,pcB x hp,l2wsSrt x hp fr,pcMatBase x fr,⟨fr₁,?_,?_,by omega,by simp,
    hRed.frame (fun z hz => hK z (by omega)) osub⟩,?_,?_,rfl,?_,?_,?_,le_trans hcat (by omega)⟩
  · intro i hi
    have hi' : i < 10 := by simpa using hi
    have := oseg i (by simpa using hi')
    interval_cases i <;> simpa using this
  · intro i h0 h1
    exact ospan i h0 (by simpa using h1)
  · obtain ⟨t1,t2,t3⟩ := hTl
    exact ⟨by omega,h2q3_dense_mono osub t2,fun i hi => by rw [hK _ (by omega)]; exact t3 i hi⟩
  · obtain ⟨t1,t2,t3⟩ := hTr
    exact ⟨by omega,h2q3_dense_mono osub t2,fun i hi => by rw [hK _ (by omega)]; exact t3 i hi⟩
  · obtain ⟨s1,s2,s3,s4⟩ := osrt
    refine ⟨by omega,s4,fun j hj => ?_⟩
    beta_reduce
    rw [s2 j hj,List.getD_eq_getElem?_getD]; rfl
  · intro i j hi hj
    refine ⟨fun hiM => ?_,fun hiM => ?_⟩
    · rw [dif_pos ⟨hiM,hj⟩]
      exact og1.1 ⟨i,hiM⟩ ⟨j,hj⟩
    · rw [dif_pos ⟨by omega,hj⟩]
      have key := ogam.1 ⟨i-mid x hp,by omega⟩ ⟨j,hj⟩
      have e : i*(mid x hp+outer x hp) = mid x hp*(mid x hp+outer x hp)+(i-mid x hp)*(mid x hp+outer x hp) := by
        rw [← Nat.add_mul,Nat.add_sub_cancel' hiM]
      rw [show pcMatBase x fr+i*(mid x hp+outer x hp)+j =
        l2wsXi x hp fr+(i-mid x hp)*pcW x hp+j by simp only [l2wsXi,pcW]; rw [e]; ring]
      exact key
  · have s1 := og1.2.2
    have s2 := ogam.2.2
    simp only [l2wsXi,pcW] at s1 s2
    push_cast at s1 s2 ⊢
    intro i h0 h1
    by_cases hlt : i < (mid x hp : ℤ)*((mid x hp : ℤ)+outer x hp)
    · exact s1 i h0 hlt
    · have := s2 (i-(mid x hp : ℤ)*((mid x hp : ℤ)+outer x hp)) (by linarith) (by
      have e : ((mid x hp : ℤ)+outer x hp)*((mid x hp : ℤ)+outer x hp) =
          (mid x hp : ℤ)*((mid x hp : ℤ)+outer x hp)+(outer x hp : ℤ)*((mid x hp : ℤ)+outer x hp) := by ring
      linarith)
      convert this using 1; ring


/-- `frontierH2Q3WC_setup`, proved. -/
theorem frontierH2Q3WC_setup_done : stub_pi% @frontierH2Q3WC_setup.stmt := fun ps => by
  obtain ⟨L⟩ := frontierPC_locators_of_parts frontierPC_locTable_done
    (frontierPC_locLeft_of_pass_done frontierPC_locPass_done) frontierPC_locAct_done
    (frontierPC_locRight_of_pass_done frontierPC_locPass_done)
  obtain ⟨Cg⟩ := frontierPC_catalog_done
  exact h2q3wc_stage L Cg ps

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, cat: the math parts

`h2q3wc_sorted`, `h2q3wc_rankL`, `h2q3wc_rankR`: the sorted masks are the setup list by
definition, and the rank of `order.symm a` is `a`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam


theorem h2q3wc_rankL_proof : stub_pi% @h2q3wc_rankL.stmt := by
  intro x _ hp source hn z
  unfold h2q3wRankL h2q3wDict
  simp only [OraclePackedLayout.h2ALeft]
  erw [Equiv.apply_symm_apply]
  rfl

theorem h2q3wc_rankR_proof : stub_pi% @h2q3wc_rankR.stmt := by
  intro x _ hp source hn z
  unfold h2q3wRankR h2q3wDict
  simp only [OraclePackedLayout.h2ARight]
  erw [Equiv.apply_symm_apply]
  rfl

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, cat: the rank stage `frontierH2Q3WC_rank`

Body (frame `[b, r, fr]`; `r` is the `H2Q3WCatA` record `[fr₀,r₁,pl,pr,nGood,cat,mat,W,len,T]`):
```
v5 := M(r+2) ; v6 := M(r+3) ; v7 := M(r+7) ; v8 := M(r+8) ; v9 := M(r+9)·2+1   -- pl pr W len runs
v11 := v8·v9 ; v15 := fr ; v16 := fr+N ; v17 := fr+2N ; v10 := v17+9 ; v18 := 0   -- N = len·runs
for v12 < len:
  v13 := emod(M(pl+q), W, efr) ; M(fr+q·runs) := v13
  v14 := emod(M(pr+q), W, efr) ; M(fr+N+q·runs) := v14
  for v19 < runs: M(fr+q·runs+ρ) := M(fr+q·runs) ; M(fr+N+q·runs+ρ) := M(fr+N+q·runs)
  v18 := v18+runs
M(fr+2N..) := [fr+2N+9, r₁, pl, pr, nGood, cat, mat, fr, fr+N] ; v0 := fr+2N
```
The `emod` scratch starts at `efr = fr+2N+9`, the new free pointer, so the run changes only
cells from `fr` on.  `rkL[t] = pl[t/runs] % W` is the rank of the left suffix of request `t`
(`h2q3wc_rankL_proof`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def h2q3wrFill : Stmt :=
  .store (v 15 +' v 18 +' v 19) (M (v 15 +' v 18)) ;; .store (v 16 +' v 18 +' v 19) (M (v 16 +' v 18))

def h2q3wrRound (pMod : ℕ) : Stmt :=
  l2wbvResHalf pMod 5 13 (v 15 +' v 18) ;; l2wbvResHalf pMod 6 14 (v 16 +' v 18) ;;
  Stmt.for 19 (v 9) h2q3wrFill ;; .set 18 (v 18 +' v 9)

def h2q3wrA : Stmt :=
  .set 5 (M (v 1 +' k 2)) ;; .set 6 (M (v 1 +' k 3)) ;; .set 7 (M (v 1 +' k 7)) ;;
  .set 8 (M (v 1 +' k 8)) ;; .set 9 ((M (v 1 +' k 9) *' k 2) +' k 1) ;; .set 11 (v 8 *' v 9) ;;
  .set 15 (v 2) ;; .set 16 (v 2 +' v 11) ;; .set 17 (v 16 +' v 11) ;; .set 10 (v 17 +' k 9) ;;
  .set 18 (k 0)

def h2q3wrStores : Stmt :=
  .store (v 17) (v 10) ;; .store (v 17 +' k 1) (M (v 1 +' k 1)) ;; .store (v 17 +' k 2) (v 5) ;;
  .store (v 17 +' k 3) (v 6) ;; .store (v 17 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 17 +' k 5) (M (v 1 +' k 5)) ;; .store (v 17 +' k 6) (M (v 1 +' k 6)) ;;
  .store (v 17 +' k 7) (v 15) ;; .store (v 17 +' k 8) (v 16) ;; .set 0 (v 17)

def h2q3wrBody (pMod : ℕ) : Stmt :=
  h2q3wrA ;; Stmt.for 12 (v 8) (h2q3wrRound pMod) ;; h2q3wrStores

/-- The library `[body, emod]`. -/
def h2q3wrLib (base : ℕ) : Program := [h2q3wrBody (base+1), emodBody]

theorem h2q3wrLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wrLib base)) :
    P[base]? = some (h2q3wrBody (base+1)) ∧ P[base+1]? = some emodBody :=
  ⟨by simpa [h2q3wrLib] using h 0 (by simp [h2q3wrLib]),
   by simpa [h2q3wrLib] using h 1 (by simp [h2q3wrLib])⟩

/-! ## Invariants -/

/-- The registers of the loops. -/
def H2Q3RRegs (σ : State) (rr fr pl pr W len runs N : ℕ) : Prop :=
  σ.loc 1 = rr ∧ σ.loc 2 = fr ∧ σ.loc 5 = pl ∧ σ.loc 6 = pr ∧ σ.loc 7 = W ∧ σ.loc 8 = len ∧
  σ.loc 9 = runs ∧ σ.loc 10 = ((fr+2*N+9 : ℕ) : ℤ) ∧ σ.loc 15 = fr ∧
  σ.loc 16 = ((fr+N : ℕ) : ℤ) ∧ σ.loc 17 = ((fr+2*N : ℕ) : ℤ)

theorem H2Q3RRegs.of_loc {σ σ' : State} {rr fr pl pr W len runs N : ℕ}
    (h : H2Q3RRegs σ rr fr pl pr W len runs N)
    (hl : ∀ y, y ≠ 0 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y) :
    H2Q3RRegs σ' rr fr pl pr W len runs N := by
  have e : ∀ y ∈ ({1,2,5,6,7,8,9,10,15,16,17} : Finset ℕ), σ'.loc y = σ.loc y := by
    intro y hy; simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    apply hl <;> omega
  simp only [H2Q3RRegs] at h ⊢
  rw [e 1 (by decide),e 2 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide),
    e 8 (by decide),e 9 (by decide),e 10 (by decide),e 15 (by decide),e 16 (by decide),
    e 17 (by decide)]
  exact h

/-- The first `c` cells of both rank tables are written. -/
def H2Q3RFill (mem0 : ℕ → ℤ) (fr N runs W : ℕ) (A B : ℕ → ℤ) (c : ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) : Prop :=
  (∀ z < fr, μ z = mem0 z) ∧ ∀ t < c, μ (fr+t) = A (t/runs) % (W : ℤ) ∧ ((fr+t : ℕ) : ℤ) ∈ r ∧
    μ (fr+N+t) = B (t/runs) % (W : ℤ) ∧ ((fr+N+t : ℕ) : ℤ) ∈ r

section Run

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wr_g2 {σ : State} {i j a b : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) : (v i +' v j).Gives lim σ ((a+b : ℕ) : ℤ) :=
  gnat (gadd (gv i) (gv j) (by rw [hi,hj,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast at hw ⊢; omega))
    (by rw [hi,hj]; push_cast; ring)

theorem h2q3wr_g3 {σ : State} {i j l a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hl : σ.loc l = c) (hw : ((a+b+c : ℕ) : ℤ) ≤ lim.word) :
    (v i +' v j +' v l).Gives lim σ ((a+b+c : ℕ) : ℤ) :=
  gnat (gadd (h2q3wr_g2 hi hj (le_trans (by push_cast; omega) hw)) (gv l)
    (by rw [hl,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast at hw ⊢; omega)) (by rw [hl]; push_cast; ring)

/-- One fill round: `M(fr+q·runs+ρ) := M(fr+q·runs)`, `M(fr+N+q·runs+ρ) := M(fr+N+q·runs)`. -/
theorem h2q3wr_fill_iends {τ : State} {r : Set ℤ} {mem0 : ℕ → ℤ}
    {rr fr pl pr W len runs N q ρ : ℕ} {A B : ℕ → ℤ}
    (hR : H2Q3RRegs τ rr fr pl pr W len runs N) (h18 : τ.loc 18 = ((q*runs : ℕ) : ℤ))
    (h19 : τ.loc 19 = ρ) (hm1 : τ.mem (fr+q*runs) = A q % (W : ℤ))
    (hm2 : τ.mem (fr+N+q*runs) = B q % (W : ℤ)) (hl1 : ((fr+q*runs : ℕ) : ℤ) ∈ r)
    (hl2 : ((fr+N+q*runs : ℕ) : ℤ) ∈ r)
    (hF : H2Q3RFill mem0 fr N runs W A B (q*runs+ρ) τ.mem r)
    (hρ : ρ < runs) (hq : q*runs+runs ≤ N) (hsp : fr+2*N < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wrFill τ r 30 fun τ' r' => τ'.loc = τ.loc ∧ r ⊆ r' ∧
      H2Q3RFill mem0 fr N runs W A B (q*runs+ρ+1) τ'.mem r' ∧
      τ'.mem (fr+q*runs) = A q % (W : ℤ) ∧ τ'.mem (fr+N+q*runs) = B q % (W : ℤ) := by
  obtain ⟨-,-,-,-,-,-,-,-,a15,a16,-⟩ := hR
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have g1 := h2q3wr_g3 (lim := lim) a15 h18 h19 (hw _ (by omega))
  have g2 := h2q3wr_g3 (lim := lim) a16 h18 h19 (hw _ (by omega))
  have e1 := gload (h2q3wr_g2 (lim := lim) a15 h18 (hw _ (by omega))) (by omega) hm1
  unfold h2q3wrFill
  refine l2wp_store g1 e1 (by omega) (rop (rop (rv 15) (rv 18)) (rv 19))
    (rload (rop (rv 15) (rv 18)) (by simp [Expr.val,Op.eval,a15,h18]) hl1)
    (by simp [Expr.cost]) ?_
  have hm2' : (Function.update τ.mem (fr+q*runs+ρ) (A q % (W : ℤ))) (fr+N+q*runs) = B q % (W : ℤ) := by
    rw [Function.update_of_ne (by omega)]; exact hm2
  have e2 := gload (σ := ⟨τ.loc,Function.update τ.mem (fr+q*runs+ρ) (A q % (W : ℤ))⟩)
    (h2q3wr_g2 (lim := lim) a16 h18 (hw _ (by omega))) (by omega) hm2'
  refine IEnds.storeG (fr+N+q*runs+ρ) (B q % (W : ℤ)) g2 e2 (by omega)
    (rop (rop (rv 16) (rv 18)) (rv 19))
    (rload (rop (rv 16) (rv 18)) (by simp [Expr.val,Op.eval,a16,h18])
      (Set.mem_insert_of_mem _ hl2)) (by simp [Expr.cost]) ?_
  obtain ⟨f0,f1⟩ := hF
  have hdiv : (q*runs+ρ)/runs = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hρ,Nat.zero_add]
  refine ⟨rfl,fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz),⟨fun z hz => ?_,
    fun t ht => ?_⟩,?_,?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega),if_neg (by omega)]; exact f0 z hz
  · simp only [Function.update_apply,Set.mem_insert_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht|rfl
    · obtain ⟨b1,b2,b3,b4⟩ := f1 t ht
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact ⟨b1,Or.inr (Or.inr b2),b3,Or.inr (Or.inr b4)⟩
    · rw [if_neg (by omega),if_pos (by omega),if_pos (by omega),hdiv]
      refine ⟨rfl,Or.inr (Or.inl (by push_cast; ring)),rfl,Or.inl (by push_cast; ring)⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]
    split_ifs <;> first | rfl | exact hm1
  · simp only [Function.update_apply]
    split_ifs <;> first | rfl | exact hm2 | omega

/-- The fill loop. -/
theorem h2q3wr_fillLoop_iends {τ : State} {r : Set ℤ} {mem0 : ℕ → ℤ}
    {rr fr pl pr W len runs N q : ℕ} {A B : ℕ → ℤ}
    (hR : H2Q3RRegs τ rr fr pl pr W len runs N) (h18 : τ.loc 18 = ((q*runs : ℕ) : ℤ))
    (hm1 : τ.mem (fr+q*runs) = A q % (W : ℤ)) (hm2 : τ.mem (fr+N+q*runs) = B q % (W : ℤ))
    (hl1 : ((fr+q*runs : ℕ) : ℤ) ∈ r) (hl2 : ((fr+N+q*runs : ℕ) : ℤ) ∈ r)
    (hF : H2Q3RFill mem0 fr N runs W A B (q*runs) τ.mem r)
    (hq : q*runs+runs ≤ N) (hsp : fr+2*N < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (v 9) h2q3wrFill) τ r (runs*40+10) fun τ' r' =>
      (∀ y, y ≠ 19 → τ'.loc y = τ.loc y) ∧ r ⊆ r' ∧
      H2Q3RFill mem0 fr N runs W A B (q*runs+runs) τ'.mem r' := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  refine IEnds.for (fun ρ τ' r' => (∀ y, y ≠ 19 → τ'.loc y = τ.loc y) ∧ r ⊆ r' ∧
      H2Q3RFill mem0 fr N runs W A B (q*runs+ρ) τ'.mem r' ∧
      τ'.mem (fr+q*runs) = A q % (W : ℤ) ∧ τ'.mem (fr+N+q*runs) = B q % (W : ℤ)) runs 30
    ⟨fun y hy => by simp [Function.update_of_ne hy],fun z hz => hz,hF,hm1,hm2⟩ ?_ ?_ ?_
    (hw runs (by omega)) (by simp only [Expr.cost]; omega)
  · rintro ρ τ' r' hρ h19 ⟨lo,sub,fill,n1,n2⟩
    have hR' : H2Q3RRegs τ' rr fr pl pr W len runs N :=
      hR.of_loc fun y _ _ _ _ _ h => lo y h
    refine (h2q3wr_fill_iends hR' (by rw [lo 18 (by omega),h18]) h19 n1 n2 (sub hl1) (sub hl2)
      fill hρ hq hsp hsw).mono le_rfl ?_
    rintro τ'' r'' ⟨l2,s2,f2,o1,o2⟩
    refine ⟨by rw [l2]; exact h19,fun y hy => ?_,sub.trans s2,by simpa [Nat.add_assoc] using f2,
      o1,o2⟩
    simp only [Function.update_of_ne hy,l2]; exact lo y hy
  · rintro τ' r' h19 ⟨lo,sub,fill,-,-⟩
    exact ⟨lo,sub,fill⟩
  · rintro ρ τ' r' hρ h19 ⟨lo,-,-⟩
    refine ⟨trivial,?_,trivial⟩
    simp only [Expr.val]; rw [lo 9 (by omega)]; exact hR.2.2.2.2.2.2.1

/-- The outer invariant before block `q`. -/
def H2Q3ROuter (mem0 : ℕ → ℤ) (live : Set ℤ) (rr fr pl pr W len runs N : ℕ) (A B : ℕ → ℤ)
    (q : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2Q3RRegs σ rr fr pl pr W len runs N ∧ σ.loc 18 = ((q*runs : ℕ) : ℤ) ∧ live ⊆ r ∧
  H2Q3RFill mem0 fr N runs W A B (q*runs) σ.mem r

set_option maxHeartbeats 4000000 in
/-- One block: two `emod`s, the fill loop, `v18 += runs`. -/
theorem h2q3wr_round_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {σ : State} {r live : Set ℤ} {mem0 : ℕ → ℤ} {rr fr pl pr W len runs N U q : ℕ}
    {A B : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim W U (fr+2*N+9))
    (hA : ∀ q < len, mem0 (pl+q) = A q ∧ ((pl+q : ℕ) : ℤ) ∈ live ∧ pl+q < fr ∧ |A q| ≤ U)
    (hB : ∀ q < len, mem0 (pr+q) = B q ∧ ((pr+q : ℕ) : ℤ) ∈ live ∧ pr+q < fr ∧ |B q| ≤ U)
    (hq : q < len) (hN : q*runs+runs ≤ N) (hru : 0 < runs) (h12 : σ.loc 12 = q)
    (hI : H2Q3ROuter mem0 live rr fr pl pr W len runs N A B q σ r) :
    IEnds lim P d (h2q3wrRound pMod) σ r (86*Nat.log 2 (U+1)+40*runs+220) fun σ' r' =>
      σ'.loc 12 = q ∧ H2Q3ROuter mem0 live rr fr pl pr W len runs N A B (q+1)
        { σ' with loc := Function.update σ'.loc 12 ((q : ℤ)+1) } r' := by
  obtain ⟨hR,h18,hlive,f0,f1⟩ := hI
  have hR0 := hR
  obtain ⟨r1,r2,r5,r6,r7,r8,r9,r10,r15,r16,r17⟩ := hR0
  obtain ⟨a1,a2,a3,a4⟩ := hA q hq
  obtain ⟨b1,b2,b3,b4⟩ := hB q hq
  have hfree := F.free
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  set Lg := Nat.log 2 (U+1) with hLg
  unfold h2q3wrRound
  refine IEnds.seq ((v 15 +' v 18).cost+43*Lg+87)
    (l2wbvResHalf_iends (dst := fr+q*runs) hP hd hsw r5 h12 r7 r10
      (by rw [f0 _ a3]; exact a1) (hlive a2) (by omega) a4 F ?_ rfl (by omega)) ?_
    (by simp only [Expr.cost]; omega)
  · intro σ1 h1
    exact h2q3wr_g2 (by rw [h1 15 (by omega),r15]) (by rw [h1 18 (by omega),h18]) (hw _ (by omega))
  rintro σ1 q1 ⟨lo1,mo1,md1,sub1,dl1⟩
  refine IEnds.seq ((v 16 +' v 18).cost+43*Lg+87)
    (l2wbvResHalf_iends (dst := fr+N+q*runs) hP hd hsw (by rw [lo1 6 (by omega)]; exact r6)
      (by rw [lo1 12 (by omega)]; exact h12) (by rw [lo1 7 (by omega)]; exact r7)
      (by rw [lo1 10 (by omega)]; exact r10)
      (by rw [mo1 (pr+q) (by omega) (Or.inl (by omega)),f0 _ b3]; exact b1) (sub1 (hlive b2))
      (by omega) b4 F ?_ rfl (by omega)) ?_ (by simp only [Expr.cost]; omega)
  · intro σ2 h2
    exact h2q3wr_g2 (by rw [h2 16 (by omega),lo1 16 (by omega),r16])
      (by rw [h2 18 (by omega),lo1 18 (by omega),h18]) (hw _ (by omega))
  rintro σ2 q2 ⟨lo2,mo2,md2,sub2,dl2⟩
  have hR2 : H2Q3RRegs σ2 rr fr pl pr W len runs N :=
    hR.of_loc fun y _ _ h13 h14 _ _ => by rw [lo2 y h14,lo1 y h13]
  have h18' : σ2.loc 18 = ((q*runs : ℕ) : ℤ) := by rw [lo2 18 (by omega),lo1 18 (by omega),h18]
  have hm1 : σ2.mem (fr+q*runs) = A q % (W : ℤ) := by
    rw [mo2 (fr+q*runs) (by omega) (Or.inl (by omega))]; exact md1
  have hF2 : H2Q3RFill mem0 fr N runs W A B (q*runs) σ2.mem q2 := by
    refine ⟨fun z hz => ?_,fun t ht => ?_⟩
    · rw [mo2 z (by omega) (Or.inl (by omega)),mo1 z (by omega) (Or.inl (by omega))]
      exact f0 z hz
    · obtain ⟨c1,c2,c3,c4⟩ := f1 t ht
      refine ⟨?_,sub2 (sub1 c2),?_,sub2 (sub1 c4)⟩
      · rw [mo2 (fr+t) (by omega) (Or.inl (by omega)),mo1 (fr+t) (by omega) (Or.inl (by omega))]
        exact c1
      · rw [mo2 (fr+N+t) (by omega) (Or.inl (by omega)),
          mo1 (fr+N+t) (by omega) (Or.inl (by omega))]
        exact c3
  refine IEnds.seq (runs*40+10) (h2q3wr_fillLoop_iends hR2 h18' hm1 md2 (sub2 dl1) dl2 hF2 hN
    (by omega) hsw) ?_ (by simp only [Expr.cost]; omega)
  rintro σ3 q3 ⟨lo3,sub3,fill3⟩
  have h18'' : σ3.loc 18 = ((q*runs : ℕ) : ℤ) := by rw [lo3 18 (by omega),h18']
  have h9 : σ3.loc 9 = runs := by rw [lo3 9 (by omega)]; exact hR2.2.2.2.2.2.2.1
  have g := h2q3wr_g2 (lim := lim) h18'' h9 (hw _ (by omega))
  refine IEnds.set g.1 (rop (rv 18) (rv 9)) (by simp only [Expr.cost]; omega) ?_
  rw [g.2]
  refine ⟨by simp [Function.update_apply,lo3 12 (by omega),lo2 12 (by omega),lo1 12 (by omega),h12],
    hR2.of_loc fun y h0 h12' h13 h14 h18 h19 => ?_,?_,hlive.trans (sub1.trans (sub2.trans sub3)),?_⟩
  · simp only [Function.update_apply,if_neg h12',if_neg h18]; exact lo3 y h19
  · simp only [Function.update_apply]; simp; push_cast; ring
  · have e : (q+1)*runs = q*runs+runs := by ring
    rw [e]; exact fill3

private theorem cr_arith (len a b : ℕ) : len*(1+(a+b+220)+7)+1+5 ≤ len*(a+b+230)+10 := by
  have := Nat.mul_le_mul_left len (show 1+(a+b+220)+7 ≤ a+b+230 by omega)
  omega

/-- The block loop. -/
theorem h2q3wr_outer_iends {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {σ : State} {live : Set ℤ} {mem0 : ℕ → ℤ} {rr fr pl pr W len runs N U : ℕ}
    {A B : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim W U (fr+2*N+9))
    (hA : ∀ q < len, mem0 (pl+q) = A q ∧ ((pl+q : ℕ) : ℤ) ∈ live ∧ pl+q < fr ∧ |A q| ≤ U)
    (hB : ∀ q < len, mem0 (pr+q) = B q ∧ ((pr+q : ℕ) : ℤ) ∈ live ∧ pr+q < fr ∧ |B q| ≤ U)
    (hN : len*runs = N) (hru : 0 < runs) (hlen : len ≤ lim.space) (hR : H2Q3RRegs σ rr fr pl pr W len runs N)
    (h18 : σ.loc 18 = 0) (hmem : ∀ z < fr, σ.mem z = mem0 z) :
    IEnds lim P d (Stmt.for 12 (v 8) (h2q3wrRound pMod)) σ live
      (len*(86*Nat.log 2 (U+1)+40*runs+230)+10) fun σ' r' =>
      H2Q3RRegs σ' rr fr pl pr W len runs N ∧ live ⊆ r' ∧
      H2Q3RFill mem0 fr N runs W A B N σ'.mem r' := by
  have hfree := F.free
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  refine IEnds.for (H2Q3ROuter mem0 live rr fr pl pr W len runs N A B) len
    (86*Nat.log 2 (U+1)+40*runs+220) ⟨hR.of_loc fun y _ h _ _ _ _ => by
      simp [Function.update_of_ne h],by simp [Function.update_apply,h18],fun z hz => hz,
      fun z hz => hmem z hz,fun t ht => by simp at ht⟩ ?_ ?_ ?_ (hw len hlen)
    (by simp only [Expr.cost]; exact cr_arith len (86*Nat.log 2 (U+1)) (40*runs))
  · intro q σ' r' hq h12 hI
    have : q*runs+runs ≤ N := by
      rw [← hN]; have := Nat.mul_le_mul_right runs (show q+1 ≤ len by omega); linarith [this]
    exact h2q3wr_round_iends hP hd hsw F hA hB hq this hru h12 hI
  · rintro σ' r' h12 ⟨o1,-,o3,o4⟩
    rw [hN] at o4
    exact ⟨o1,o3,o4⟩
  · rintro q σ' r' hq h12 ⟨o1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; exact o1.2.2.2.2.2.1,trivial⟩

theorem h2q3wr_gmul {σ : State} {i j a b : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hw : ((a*b : ℕ) : ℤ) ≤ lim.word) : (v i *' v j).Gives lim σ ((a*b : ℕ) : ℤ) :=
  gnat (gmul (gv i) (gv j) (by rw [hi,hj,abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast at hw ⊢; exact hw))
    (by rw [hi,hj]; push_cast; ring)

set_option maxHeartbeats 4000000 in
/-- The registers. -/
theorem h2q3wr_partA_iends {b rr fr pl pr W len T N : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (m2 : mem0 (rr+2) = pl) (m3 : mem0 (rr+3) = pr) (m7 : mem0 (rr+7) = W)
    (m8 : mem0 (rr+8) = len) (m9 : mem0 (rr+9) = T) (hl : ∀ i < 10, ((rr+i : ℕ) : ℤ) ∈ live)
    (hrr : rr+10 ≤ lim.space) (hN : len*(2*T+1) = N) (hT : 2*T+1 ≤ lim.space)
    (hsp : fr+2*N+9 ≤ lim.space) :
    IEnds lim P d h2q3wrA ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)],mem0⟩ live 80 fun σ r =>
      H2Q3RRegs σ rr fr pl pr W len (2*T+1) N ∧ σ.loc 18 = 0 ∧ σ.mem = mem0 ∧ r = live := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wrA
  refine l2wp_set (z := (pl : ℤ)) (l2wp_gM (by simp [frame]) (hw 2 (by omega)) (hw _ (by omega))
    (by omega) m2) (l2wp_rM (by simp [frame]) (hl 2 (by norm_num))) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (pr : ℤ)) (l2wp_gM (by simp [Function.update_apply,frame]) (hw 3 (by omega))
    (hw _ (by omega)) (by omega) m3)
    (l2wp_rM (by simp [Function.update_apply,frame]) (hl 3 (by norm_num))) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (W : ℤ)) (l2wp_gM (by simp [Function.update_apply,frame]) (hw 7 (by omega))
    (hw _ (by omega)) (by omega) m7)
    (l2wp_rM (by simp [Function.update_apply,frame]) (hl 7 (by norm_num))) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (len : ℤ)) (l2wp_gM (by simp [Function.update_apply,frame])
    (hw 8 (by omega)) (hw _ (by omega)) (by omega) m8)
    (l2wp_rM (by simp [Function.update_apply,frame]) (hl 8 (by norm_num))) (by simp [Expr.cost]) ?_
  have b2T : ((2*T : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  have b2T1 : ((2*T+1 : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  push_cast at b2T b2T1
  refine l2wp_set (z := ((2*T+1 : ℕ) : ℤ)) (gnat (gadd (gmul (l2wp_gM (z := (T : ℤ))
    (by simp [Function.update_apply,frame]) (hw 9 (by omega)) (hw _ (by omega)) (by omega) m9)
    (gk (hw 2 (by omega))) (by rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast; linarith))
    (gk (hw 1 (by omega))) (by rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast; linarith))
    (by push_cast; ring))
    (rop (rop (l2wp_rM (by simp [Function.update_apply,frame]) (hl 9 (by norm_num))) (rk 2)) (rk 1))
    (by simp [Expr.cost]) ?_
  refine l2wp_set (h2q3wr_gmul (a := len) (b := 2*T+1) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by rw [hN]; exact hw _ (by omega)))
    (rop (rv 8) (rv 9)) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := ((fr : ℕ) : ℤ)) (gnat (gv 2) (by simp [Function.update_apply,frame]))
    (rv 2) (by simp [Expr.cost]) ?_
  refine l2wp_set (h2q3wr_g2 (a := fr) (b := len*(2*T+1)) (by simp [Function.update_apply,frame])
    (by simp [Function.update_apply]) (by rw [hN]; exact hw _ (by omega)))
    (rop (rv 2) (rv 11)) (by simp [Expr.cost]) ?_
  refine l2wp_set (gnat (h2q3wr_g2 (a := fr+len*(2*T+1)) (b := len*(2*T+1))
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by rw [hN]; exact hw _ (by omega))) (show _ = ((fr+2*N : ℕ) : ℤ) by rw [hN]; push_cast; ring))
    (rop (rv 16) (rv 11)) (by simp [Expr.cost]) ?_
  refine l2wp_set (l2wp_gA (c := 9) (a := fr+2*N) (by simp [Function.update_apply])
    (hw 9 (by omega)) (hw _ (by omega))) (rop (rv 17) (rk 9)) (by simp [Expr.cost]) ?_
  refine IEnds.set (gk (hw 0 (by omega))).1 (rk 0) (by simp [Expr.cost]) ?_
  rw [(gk (lim := lim) (hw 0 (by omega))).2]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl,rfl⟩ <;>
    simp [Function.update_apply,frame,hN]

/-- One record store `M(v17+i) := e`, then `s`. -/
theorem h2q3wr_st {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T i bs : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h17 : L 17 = bs) (he : e.Gives lim ⟨L,μ⟩ z)
    (hre : OracleNativeExpressionReads ⟨L,μ⟩ r e) (hec : e.cost ≤ 5)
    (hw : ((bs+i : ℕ) : ℤ) ≤ lim.word) (hsp : bs+i < lim.space) (hT : 10 ≤ T)
    (h : IEnds lim P d s ⟨L,Function.update μ (bs+i) z⟩ (insert ((bs+i : ℕ) : ℤ) r) (T-10) Q) :
    IEnds lim P d (.store (v 17 +' k i) e ;; s) ⟨L,μ⟩ r T Q := by
  have hi : ((i : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  refine l2wp_store (l2wp_gA h17 hi hw) he hsp (rop (rv 17) (rk i)) hre
    (by simp only [Expr.cost] at *; omega) ?_
  exact h.mono (by simp only [Expr.cost] at *; omega) (fun _ _ h => h)

set_option maxHeartbeats 8000000 in
/-- The record `[fr+2N+9, r₁, pl, pr, nGood, cat, mat, fr, fr+N]` at `fr+2N`. -/
theorem h2q3wr_stores_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rr fr pl pr W len runs N r₁ nG cat mat : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hR : H2Q3RRegs ⟨L,μ⟩ rr fr pl pr W len runs N)
    (m1 : μ (rr+1) = r₁) (m4 : μ (rr+4) = nG) (m5 : μ (rr+5) = cat) (m6 : μ (rr+6) = mat)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ r) (l4 : ((rr+4 : ℕ) : ℤ) ∈ r) (l5 : ((rr+5 : ℕ) : ℤ) ∈ r)
    (l6 : ((rr+6 : ℕ) : ℤ) ∈ r) (hrr : rr+10 ≤ fr) (hsp : fr+2*N+9 ≤ lim.space) :
    IEnds lim P d h2q3wrStores ⟨L,μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = ((fr+2*N : ℕ) : ℤ) ∧ (∀ z < fr+2*N, σ'.mem z = μ z) ∧
      Seg σ'.mem (fr+2*N) [((fr+2*N+9 : ℕ) : ℤ),(r₁ : ℤ),(pl : ℤ),(pr : ℤ),(nG : ℤ),(cat : ℤ),
        (mat : ℤ),(fr : ℤ),((fr+N : ℕ) : ℤ)] ∧ oracleLightDenseSpan r' (fr+2*N) 9 ∧ r ⊆ r' := by
  obtain ⟨r1,-,r5,r6,-,-,-,r10,r15,r16,r17⟩ := hR
  simp only at r1 r5 r6 r10 r15 r16 r17
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wrStores
  refine l2wp_store (gnat (gv 17) r17) (gnat (gv 10) r10) (by omega) (rv 17) (rv 10)
    (by simp [Expr.cost]) ?_
  refine h2q3wr_st (i := 1) r17 (l2wp_gM (z := (r₁ : ℤ)) r1 (hw 1 (by omega)) (hw _ (by omega))
    (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact m1))
    (l2wp_rM r1 (Set.mem_insert_of_mem _ l1)) (by simp [Expr.cost]) (hw _ (by omega)) (by omega)
    (by norm_num) ?_
  refine h2q3wr_st (i := 2) r17 (gnat (gv 5) r5) (rv 5) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 3) r17 (gnat (gv 6) r6) (rv 6) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 4) r17 (l2wp_gM (z := (nG : ℤ)) r1 (hw 4 (by omega)) (hw _ (by omega))
    (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact m4))
    (l2wp_rM r1 (by simp only [Set.mem_insert_iff]; tauto)) (by simp [Expr.cost])
    (hw _ (by omega)) (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 5) r17 (l2wp_gM (z := (cat : ℤ)) r1 (hw 5 (by omega)) (hw _ (by omega))
    (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact m5))
    (l2wp_rM r1 (by simp only [Set.mem_insert_iff]; tauto)) (by simp [Expr.cost])
    (hw _ (by omega)) (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 6) r17 (l2wp_gM (z := (mat : ℤ)) r1 (hw 6 (by omega)) (hw _ (by omega))
    (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact m6))
    (l2wp_rM r1 (by simp only [Set.mem_insert_iff]; tauto)) (by simp [Expr.cost])
    (hw _ (by omega)) (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 7) r17 (gnat (gv 15) r15) (rv 15) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wr_st (i := 8) r17 (gnat (gv 16) r16) (rv 16) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine IEnds.set (gnat (lim := lim) (gv 17) r17).1 (rv 17) (by simp [Expr.cost]) ?_
  rw [(gnat (lim := lim) (gv 17) r17).2]
  refine ⟨by simp,fun z hz => ?_,fun i hi' => ?_,fun i h0 h1 => ?_,fun z hz => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have : i < 9 := by simpa using hi'
    interval_cases i <;> simp [Function.update_apply]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 9 := by exact_mod_cast h1
    interval_cases j <;> simp
  · simp only [Set.mem_insert_iff]; tauto

set_option maxHeartbeats 8000000 in
/-- The whole body. -/
theorem h2q3wr_run {pMod : ℕ} (hP : P[pMod]? = some emodBody) (hd : d < lim.depth)
    {b rr fr r₁ pl pr nG cat mat W len T N U : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ} {A B : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (F : Emod.Pre lim W U (fr+2*N+9))
    (m1 : mem0 (rr+1) = r₁) (m2 : mem0 (rr+2) = pl) (m3 : mem0 (rr+3) = pr)
    (m4 : mem0 (rr+4) = nG) (m5 : mem0 (rr+5) = cat) (m6 : mem0 (rr+6) = mat)
    (m7 : mem0 (rr+7) = W) (m8 : mem0 (rr+8) = len) (m9 : mem0 (rr+9) = T)
    (hl : ∀ i < 10, ((rr+i : ℕ) : ℤ) ∈ live) (hrr : rr+10 ≤ fr) (hN : len*(2*T+1) = N)
    (hlen : len ≤ lim.space) (hT : 2*T+1 ≤ lim.space)
    (hA : ∀ q < len, mem0 (pl+q) = A q ∧ ((pl+q : ℕ) : ℤ) ∈ live ∧ pl+q < fr ∧ |A q| ≤ U)
    (hB : ∀ q < len, mem0 (pr+q) = B q ∧ ((pr+q : ℕ) : ℤ) ∈ live ∧ pr+q < fr ∧ |B q| ≤ U) :
    IEnds lim P d (h2q3wrBody pMod) ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)],mem0⟩ live
      (len*(86*Nat.log 2 (U+1)+40*(2*T+1)+230)+200) fun σ' r' =>
      σ'.loc 0 = ((fr+2*N : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧
      Seg σ'.mem (fr+2*N) [((fr+2*N+9 : ℕ) : ℤ),(r₁ : ℤ),(pl : ℤ),(pr : ℤ),(nG : ℤ),(cat : ℤ),
        (mat : ℤ),(fr : ℤ),((fr+N : ℕ) : ℤ)] ∧ oracleLightDenseSpan r' (fr+2*N) 9 ∧ live ⊆ r' ∧
      ∀ t < N, σ'.mem (fr+t) = A (t/(2*T+1)) % (W : ℤ) ∧ ((fr+t : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (fr+N+t) = B (t/(2*T+1)) % (W : ℤ) ∧ ((fr+N+t : ℕ) : ℤ) ∈ r' := by
  have hfree := F.free
  unfold h2q3wrBody
  refine IEnds.seq 80 (h2q3wr_partA_iends hsw m2 m3 m7 m8 m9 hl (by omega) hN hT (by omega)) ?_
    (by omega)
  rintro σ1 r1 ⟨hR,h18,hm,rfl⟩
  refine IEnds.seq (len*(86*Nat.log 2 (U+1)+40*(2*T+1)+230)+10)
    (h2q3wr_outer_iends hP hd hsw F hA hB hN (by omega) hlen hR h18 (fun z _ => by rw [hm])) ?_
    (by omega)
  rintro ⟨L2,μ2⟩ r2 ⟨hR2,hsub,f0,f1⟩
  refine (h2q3wr_stores_iends (r₁ := r₁) (nG := nG) (cat := cat) (mat := mat) hsw hR2
    ((f0 (rr+1) (by omega)).trans m1) ((f0 (rr+4) (by omega)).trans m4)
    ((f0 (rr+5) (by omega)).trans m5) ((f0 (rr+6) (by omega)).trans m6)
    (hsub (hl 1 (by norm_num))) (hsub (hl 4 (by norm_num))) (hsub (hl 5 (by norm_num)))
    (hsub (hl 6 (by norm_num))) hrr (by omega)).mono (by omega) ?_
  rintro σ' r' ⟨o0,okeep,oseg,ospan,osub⟩
  refine ⟨o0,fun z hz => by rw [okeep z (by omega)]; exact f0 z hz,oseg,ospan,hsub.trans osub,
    fun t ht => ?_⟩
  obtain ⟨c1,c2,c3,c4⟩ := f1 t ht
  exact ⟨by rw [okeep _ (by omega)]; exact c1,osub c2,by rw [okeep _ (by omega)]; exact c3,osub c4⟩

end Run


/-! ## Sizes -/

theorem h2q3wr_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons a ps ih =>
    have hpos : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.prod_cons]
      exact Nat.le_mul_of_pos_right _ hpos
    | succ i =>
      simp only [List.getElem?_cons_succ, List.map_cons, List.prod_cons]
      exact (ih i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- The `emod` bound: a power of two minus one above `2n²`. -/
def h2q3wrU (n : ℕ) : ℕ := 2^(2*Nat.log 2 n+3)-1

theorem h2q3wrU_log (n : ℕ) : Nat.log 2 (h2q3wrU n+1) = 2*Nat.log 2 n+3 := by
  unfold h2q3wrU; rw [Nat.sub_add_cancel Nat.one_le_two_pow,Nat.log_pow (by norm_num)]

theorem h2q3wrU_pow (n : ℕ) :
    2^(2*Nat.log 2 n+3) = 8*(2^Nat.log 2 n*2^Nat.log 2 n) := by
  rw [show 2*Nat.log 2 n+3 = Nat.log 2 n+Nat.log 2 n+3 by ring,pow_add,pow_add]; ring

theorem h2q3wrU_ge (n : ℕ) : 2*n*n ≤ h2q3wrU n := by
  have h : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n*n < 2^(Nat.log 2 n+1)*2^(Nat.log 2 n+1) := Nat.mul_lt_mul'' h h
  have e := h2q3wrU_pow n
  rw [pow_succ] at h2
  have h3 : n*n < 4*(2^Nat.log 2 n*2^Nat.log 2 n) := by
    have : 2^Nat.log 2 n*2*(2^Nat.log 2 n*2) = 4*(2^Nat.log 2 n*2^Nat.log 2 n) := by ring
    omega
  unfold h2q3wrU
  rw [Nat.mul_assoc]
  omega

theorem h2q3wrU_le {n : ℕ} (hn : 0 < n) : h2q3wrU n ≤ 8*(n*n) := by
  have h : 2^Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have e := h2q3wrU_pow n
  have := Nat.mul_le_mul h h
  unfold h2q3wrU
  omega

theorem h2q3wr_pos_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    (h2q3wPos x hp source hn q).1 < x.n*oracleUnitSide x.p ∧
      (h2q3wPos x hp source hn q).2 < x.n*oracleUnitSide x.p :=
  ⟨(finProdFinEquiv _).isLt,(finProdFinEquiv _).isLt⟩

theorem h2q3wr_len_le {x : OracleInst} (hn : 0 < x.n) (hs : 1 ≤ x.s) : x.len ≤ x.n^3 := by
  have h1 : (x.n+x.s-1)/x.s ≤ x.n := by
    apply Nat.div_le_of_le_mul
    obtain ⟨a,ha⟩ : ∃ a, x.s = a+1 := ⟨x.s-1,by omega⟩
    obtain ⟨c,hc⟩ : ∃ c, x.n = c+1 := ⟨x.n-1,by omega⟩
    rw [ha,hc,show c+1+(a+1)-1 = c+a+1 by omega]
    have e : (a+1)*(c+1) = a*c+a+c+1 := by ring
    omega
  show (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n^3
  calc (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n*(x.n*x.n) := Nat.mul_le_mul_right _ h1
    _ = x.n^3 := by ring

/-! ## The stage -/

def h2q3wrNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wrNeed_poly : PolyNeedN h2q3wrNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

set_option maxHeartbeats 16000000 in
theorem h2q3wr_stage (ps : PlanStage) : Nonempty (H2QStage (H2Q3WCatA ps) (H2Q3WCat ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wrLib
    entry := 0
    K := 880*Cenv+200
    N := Nenv
    g := fun pars => 880*l2LayEnv 2 pars+200
    need := h2q3wrNeed
    need_poly := h2q3wrNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hMod⟩ := h2q3wrLib_get hInst
  obtain ⟨r₁,pl,pr,nG,cat,mat,hHead,hTl,hTr,hnG,hTc,hMat,hMatL,hMatB⟩ := hPre
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hRed' := hRed
  obtain ⟨ctx,red,-,-,-,-,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,-⟩,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨-,-,hcap,-⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hrfr' : r+10 ≤ fr := by simpa using hrfr
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wrNeed] at this; omega
  -- sizes
  set W := h2q3wWidth x hp with hWdef
  set U := h2q3wrU x.n with hUdef
  have hWM' : mid x hp+outer x hp ≤ 11*mid x hp := hWM
  have hruns : runs x hp = 2*(mid x hp+outer x hp)+1 := rfl
  have hW1 : 1 ≤ W := selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have hlen3 := h2q3wr_len_le hn hs
  have hX : 2^pcW x hp ≤ 65536*x.n^2 := h2W
  have hTX : mid x hp+outer x hp < 2^pcW x hp := Nat.lt_two_pow_self
  have hrunsX : 2*(mid x hp+outer x hp)+1 ≤ 131073*x.n^2 := by
    have : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    omega
  have hNle : x.len*runs x hp ≤ 131073*x.n^5 := by
    calc x.len*runs x hp = x.len*(2*(mid x hp+outer x hp)+1) := rfl
      _ ≤ x.n^3*(131073*x.n^2) := Nat.mul_le_mul hlen3 hrunsX
      _ = 131073*x.n^5 := by ring
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wr_get_le pars 0
  have hPB : 2*(x.len*runs x hp)+9+(Nat.log 2 (U+1)+2) ≤ polyBound 24 5 pars := by
    rw [hUdef,h2q3wrU_log]
    have hl : Nat.log 2 x.n ≤ x.n := (Nat.log_lt_self 2 hn.ne').le
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q at hQ
    have q5 : x.n^5 ≤ Q^5 := Nat.pow_le_pow_left (by omega) 5
    have q1 : x.n ≤ x.n^5 := Nat.le_self_pow (by norm_num) _
    have q0 : 1 ≤ x.n^5 := Nat.one_le_pow _ _ hn
    omega
  have hWX : W ≤ 65536^3*x.n^6 := by
    have h4 : 4^outer x hp ≤ 4^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by simp [pcW])
    have e4 : 4^pcW x hp = 2^pcW x hp*2^pcW x hp := by
      rw [show (4 : ℕ) = 2*2 by rfl,mul_pow]
    have hc : pcB x hp ≤ 2^pcW x hp := hBc.trans hcap
    calc W = pcB x hp*4^outer x hp := rfl
      _ ≤ 2^pcW x hp*(2^pcW x hp*2^pcW x hp) := Nat.mul_le_mul hc (h4.trans e4.le)
      _ ≤ (65536*x.n^2)*((65536*x.n^2)*(65536*x.n^2)) :=
          Nat.mul_le_mul hX (Nat.mul_le_mul hX hX)
      _ = 65536^3*x.n^6 := by ring
  have hU8 := h2q3wrU_le hn
  have hWordN : 4*U+4*W+16 ≤ (2*x.n)^132 := by
    have e : (2*x.n)^132 = 2^132*x.n^132 := mul_pow _ _ _
    have h6 : x.n^6 ≤ x.n^132 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : x.n*x.n ≤ x.n^6 := by
      rw [← sq]; exact Nat.pow_le_pow_right hn (by norm_num)
    have h1 : 1 ≤ x.n^6 := Nat.one_le_pow _ _ hn
    omega
  have F : Emod.Pre lim W U (fr+2*(x.len*runs x hp)+9) :=
    ⟨hW1,hsw,le_trans (by exact_mod_cast hWordN) hWord,by omega⟩
  -- the input record
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = pl := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = pr := by simpa using hSeg 3 (by simp)
  have m4 : mem (r+4) = nG := by simpa using hSeg 4 (by simp)
  have m5 : mem (r+5) = cat := by simpa using hSeg 5 (by simp)
  have m6 : mem (r+6) = mat := by simpa using hSeg 6 (by simp)
  have m7 : mem (r+7) = W := by simpa using hSeg 7 (by simp)
  have m8 : mem (r+8) = x.len := by simpa using hSeg 8 (by simp)
  have m9 : mem (r+9) = ((mid x hp+outer x hp : ℕ) : ℤ) := by
    have := hSeg 9 (by simp); simp at this; rw [this]; push_cast; ring
  have hl : ∀ i < 10, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have hpU : ∀ q, (h2q3wPos x hp source hn q).1 ≤ U ∧ (h2q3wPos x hp source hn q).2 ≤ U := by
    intro q
    obtain ⟨a1,a2⟩ := h2q3wr_pos_lt x hp source hn q
    have hside := (oracleUnitSide_bounds hp).2.1
    have hp2 : x.p ≤ 2*x.n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsp2
    have h3 : x.n*oracleUnitSide x.p ≤ x.n*(2*x.n) := Nat.mul_le_mul_left _ (hside.trans hp2)
    have h4 := h2q3wrU_ge x.n
    have e : x.n*(2*x.n) = 2*x.n*x.n := by ring
    constructor <;> omega
  have hA : ∀ q < x.len, mem (pl+q) = ((h2q3wPos x hp source hn q).1 : ℤ) ∧
      ((pl+q : ℕ) : ℤ) ∈ live ∧ pl+q < fr ∧ |((h2q3wPos x hp source hn q).1 : ℤ)| ≤ U := by
    intro q hq
    obtain ⟨t1,t2,t3⟩ := hTl
    refine ⟨t3 q hq,?_,by omega,?_⟩
    · have := t2 q (by positivity) (by exact_mod_cast hq); push_cast; exact this
    · rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (hpU q).1
  have hB : ∀ q < x.len, mem (pr+q) = ((h2q3wPos x hp source hn q).2 : ℤ) ∧
      ((pr+q : ℕ) : ℤ) ∈ live ∧ pr+q < fr ∧ |((h2q3wPos x hp source hn q).2 : ℤ)| ≤ U := by
    intro q hq
    obtain ⟨t1,t2,t3⟩ := hTr
    refine ⟨t3 q hq,?_,by omega,?_⟩
    · have := t2 q (by positivity) (by exact_mod_cast hq); push_cast; exact this
    · rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (hpU q).2
  have hRun := h2q3wr_run (b := b) (rr := r) (fr := fr) (r₁ := r₁) (pl := pl) (pr := pr) (nG := nG)
    (cat := cat) (mat := mat) (W := W) (len := x.len) (T := mid x hp+outer x hp)
    (N := x.len*runs x hp) (U := U) (mem0 := mem)
    (live := live) hMod hD hsw F m1 m2 m3 m4 m5 m6 m7 m8 m9
    hl hrfr' rfl (by have : x.len ≤ x.len*runs x hp := Nat.le_mul_of_pos_right _ (by omega); omega)
    (by have : runs x hp ≤ x.len*runs x hp := Nat.le_mul_of_pos_left _ (show 0 < x.len by
          show 0 < (x.n+x.s-1)/x.s*(x.n*x.n)
          exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (Nat.mul_pos hn hn))
        omega) hA hB
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,ofill⟩ := hRun
  refine ⟨_,by simpa using hE,σ',t,live',fr+2*(x.len*runs x hp),fr+2*(x.len*runs x hp)+9,?_,hExec,
    o0,by omega,by omega,
    by simp only [h2q3wrNeed]; omega,by simpa using oseg 0 (by simp),
    by simpa using ospan 0 le_rfl (by norm_num),okeep,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hLg : Nat.log 2 (U+1) = 2*Nat.log 2 x.n+3 := h2q3wrU_log x.n
    have hper : 86*Nat.log 2 (U+1)+40*(2*(mid x hp+outer x hp)+1)+230 ≤ 880*(Nat.log 2 x.n+mid x hp+1) := by
      rw [hLg]; omega
    set Lq := Nat.log 2 x.n+mid x hp+1
    set c := lowChannelCount (mid x hp)
    have hLq : Lq ≤ Lq^2*c := by
      rw [sq]; calc Lq = Lq*1*1 := by ring
        _ ≤ Lq*Lq*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc
    have hmain : t ≤ 880*l2LayEnv 2 pars+200 := by
      have h1 : x.len*(86*Nat.log 2 (U+1)+40*(2*(mid x hp+outer x hp)+1)+230) ≤ x.len*(880*Lq) :=
        Nat.mul_le_mul_left _ hper
      have h2 : x.len*(880*Lq) ≤ 880*((x.len+1)*(Lq^2*c)) := by
        have h3 := Nat.mul_le_mul (Nat.le_succ x.len) hLq
        have e1 : x.len*(880*Lq) = 880*(x.len*Lq) := by ring
        rw [Nat.succ_eq_add_one] at h3
        rw [e1]; exact Nat.mul_le_mul_left 880 h3
      rw [hEq]; omega
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 880*l2LayEnv 2 pars+200 ≤ (880*Cenv+200)*(h2Env pars+1) := by
        have e : (880*Cenv+200)*(h2Env pars+1) = 880*(Cenv*(h2Env pars+1))+200*(h2Env pars+1) := by ring
        omega
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · -- the postcondition
    have hK : ∀ z < fr, σ'.mem z = mem z := okeep
    refine ⟨r₁,pl,pr,nG,cat,mat,fr,fr+x.len*runs x hp,⟨fr₁,?_,?_,by omega,by simp,
      hRed.frame (fun z hz => hK z (by omega)) osub⟩,hnG,?_,?_,h2q3_dense_mono osub hMatL,
      le_trans hMatB (by omega),?_,?_,?_,?_⟩
    · exact oseg
    · intro i h0 h1; exact ospan i h0 (by simpa using h1)
    · obtain ⟨t1,t2,t3⟩ := hTc
      exact ⟨by omega,h2q3_dense_mono osub t2,fun i hi => by rw [hK _ (by omega)]; exact t3 i hi⟩
    · intro i j hi hj
      have hij : i*(mid x hp+outer x hp)+j < (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        calc i*(mid x hp+outer x hp)+j < i*(mid x hp+outer x hp)+(mid x hp+outer x hp) := by omega
          _ = (i+1)*(mid x hp+outer x hp) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hi
      refine ⟨fun h => ?_,fun h => ?_⟩
      · rw [hK (mat+i*(mid x hp+outer x hp)+j) (by omega)]; exact (hMat i j hi hj).1 h
      · rw [hK (mat+i*(mid x hp+outer x hp)+j) (by omega)]; exact (hMat i j hi hj).2 h
    · refine ⟨by omega,fun i h0 h1 => ?_,fun i hi => ?_⟩
      · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
        have := (ofill j (by exact_mod_cast h1)).2.1; push_cast at this; exact this
      · beta_reduce; rw [dif_pos hi,(ofill i hi).1,h2q3wc_rankL_proof]; push_cast; rfl
    · refine ⟨by omega,fun i h0 h1 => ?_,fun i hi => ?_⟩
      · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
        have := (ofill j (by exact_mod_cast h1)).2.2.2; push_cast at this; exact this
      · beta_reduce; rw [dif_pos hi,(ofill i hi).2.2.1,h2q3wc_rankR_proof]; push_cast; rfl
    · obtain ⟨t1,t2,t3⟩ := hTl
      exact ⟨by omega,h2q3_dense_mono osub t2,fun i hi => by rw [hK _ (by omega)]; exact t3 i hi⟩
    · obtain ⟨t1,t2,t3⟩ := hTr
      exact ⟨by omega,h2q3_dense_mono osub t2,fun i hi => by rw [hK _ (by omega)]; exact t3 i hi⟩

/-- `frontierH2Q3WC_rank`, proved. -/
theorem frontierH2Q3WC_rank_done : stub_pi% @frontierH2Q3WC_rank.stmt := h2q3wr_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: the cat stage `frontierH2Q3W_cat`, proved

`setup ; rank` (`frontierH2Q3WC_setup_done`, `frontierH2Q3WC_rank_done`).
-/

namespace APSPResearch
namespace Frontier

theorem frontierH2Q3W_cat_done : stub_pi% @frontierH2Q3W_cat.stmt := fun ps => by
  obtain ⟨S₁⟩ := frontierH2Q3WC_setup_done ps
  obtain ⟨S₂⟩ := frontierH2Q3WC_rank_done ps
  exact ⟨S₁.seq S₂⟩

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters math: the outer index of a site

For a site `j ∉ Q` the outer index `t` (`binaryLocatorIndex (inr t) = j`) is the number of sites
`j < i' < M+k` with `i' ∉ Q`, as `retainedIndices` is descending.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3wlet_list_idx : ∀ (L : List ℕ), L.Pairwise (· > ·) → ∀ (t : ℕ) (h : t < L.length),
    (L.filter (fun c => decide (L[t] < c))).length = t
  | [], _, t, h => by simp at h
  | a::L, hP, t, h => by
    rw [List.pairwise_cons] at hP
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_irrefl, decide_false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        decide_eq_true_eq, not_lt]
      exact fun c hc => (hP.1 c hc).le
    | succ t =>
      have ht : t < L.length := by simpa using h
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hlt : L[t] < a := hP.1 _ (List.getElem_mem ht)
      rw [if_pos (by simpa using hlt)]
      simp only [List.length_cons]
      rw [h2q3wlet_list_idx L hP.2 t ht]

theorem h2q3wlet_cols_idx (M k : ℕ) (Q : WalshBandBlock M k) (t : Fin k) :
    t.val = ∑ i' ∈ Finset.Ioo (binaryLocatorIndex M k Q (.inr t)).val (M+k),
      (if (siteMask Q.val).testBit i' then 0 else 1) := by
  let G : L2wpGeo := ⟨0,0,0,0,0,0,M+k,0,fun _ => 0,fun _ _ => 0⟩
  have hc := l2wpm_cols G rfl Q
  have hlen := l2wpm_cols_length G rfl Q
  have hget := l2wpm_cols_getD G rfl Q t
  set m := siteMask Q.val with hm
  set j := (binaryLocatorIndex M k Q (.inr t)).val with hj
  set L := G.cols m with hL
  have hP : L.Pairwise (· > ·) := by
    simp only [hL, L2wpGeo.cols, G]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    simpa using List.pairwise_lt_range (n := M+k)
  have ht : t.val < L.length := by rw [hlen]; exact t.isLt
  have hLt : L[t.val] = j := by
    rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
  have key := h2q3wlet_list_idx L hP t.val ht
  rw [hLt] at key
  rw [← key]
  have : L.filter (fun c => decide (j < c)) =
      (((List.range (M+k)).filter (fun c => !m.testBit c && decide (j < c)))).reverse := by
    simp only [hL, L2wpGeo.cols, G]
    simp only [List.filter_reverse, List.filter_filter]
    congr 2
    funext c
    exact Bool.and_comm _ _
  rw [this, List.length_reverse]
  have e1 : ((List.range (M+k)).filter (fun c => !m.testBit c && decide (j < c))).length =
      ((Finset.range (M+k)).filter (fun c => !m.testBit c && decide (j < c))).card := by
    simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe]
  rw [e1]
  have e2 : (Finset.range (M+k)).filter (fun c => !m.testBit c && decide (j < c)) =
      (Finset.Ioo j (M+k)).filter (fun c => !m.testBit c) := by
    ext c
    by_cases hc : m.testBit c <;> simp [hc] <;> omega
  rw [e2, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases m.testBit c <;> simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters math: `h2q3ww_letter`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem h2q3wlet_bit (a i : ℕ) : h2q3wBit a i = if a.testBit i then 1 else 0 := by
  unfold h2q3wBit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : a/2^i%2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : a/2^i%2 = 1 <;> simp [h] <;> omega

theorem h2q3wlet_half (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (L R : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
    (j : Fin (mid x hp+outer x hp)) :
    h2QLetter (highWalshQueryHalf L.1.val L.2.1
      ((walshVectorEquiv (outer x hp)).symm ((walshOuterRestriction (pcΓ x hp).2 L.1.val)ᵀ *ᵥ
        walshVectorEquiv (outer x hp) R.2.2)) j) =
    h2q3wLetterOf (mid x hp+outer x hp) (outer x hp) (h2q3wXi x hp)
      (h2q3wMaskOf x hp (selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) L).val)
      ((selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) L).val%4^outer x hp/2^outer x hp)
      ((selectorPhysicalSortedSuffixRank
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) R).val%2^outer x hp) j.val := by
  set ord := selectorPhysicalSortedSuffixRank (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    with hord
  set rL := ord L with hrL
  set rR := ord R with hrR
  set G := l2wpGeoOf x hp with hG
  have hLs : ord.symm rL = L := Equiv.symm_apply_apply _ _
  have hRs : ord.symm rR = R := Equiv.symm_apply_apply _ _
  have hwL : rL.val = rL.val % G.width := (Nat.mod_eq_of_lt (show rL.val < G.width from rL.isLt)).symm
  have hwR : rR.val = rR.val % G.width := (Nat.mod_eq_of_lt (show rR.val < G.width from rR.isLt)).symm
  obtain ⟨dL1,dL2,dL3⟩ := l2wpm_decode x hp rL rL.val hwL
  obtain ⟨dR1,dR2,dR3⟩ := l2wpm_decode x hp rR rR.val hwR
  rw [hLs] at dL1 dL2 dL3
  rw [hRs] at dR1 dR2 dR3
  have hmask : G.mask rL.val = h2q3wMaskOf x hp rL.val := by
    have hlt : rL.val < pcB x hp*4^outer x hp := rL.isLt
    simp only [L2wpGeo.mask, L2wpGeo.rank, hG, l2wpGeoOf, l2wSorted, h2q3wMaskOf,
      Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD]
  have hw2 : G.w2 rR.val = rR.val % 2^outer x hp := by
    have hlt : rR.val < pcB x hp*4^outer x hp := rR.isLt
    have hd : 2^outer x hp ∣ 4^outer x hp := by
      rw [show (4 : ℕ)^outer x hp = 2^outer x hp*2^outer x hp by rw [← mul_pow]; rfl]
      exact Dvd.intro _ rfl
    simp only [L2wpGeo.w2, hG, l2wpGeoOf, Nat.mod_eq_of_lt hlt]
    exact Nat.mod_mod_of_dvd _ hd
  have hw1 : G.w1 rL.val = rL.val % 4^outer x hp/2^outer x hp := by
    have hlt : rL.val < pcB x hp*4^outer x hp := rL.isLt
    simp only [L2wpGeo.w1, hG, l2wpGeoOf, Nat.mod_eq_of_lt hlt]
  set Q := L.1.val with hQ
  have hQm : siteMask Q.val = h2q3wMaskOf x hp rL.val := dL1.trans hmask
  unfold highWalshQueryHalf
  simp only [Function.comp_apply]
  have hj := (binaryLocatorIndex (mid x hp) (outer x hp) Q).apply_symm_apply j
  rcases hs : (binaryLocatorIndex (mid x hp) (outer x hp) Q).symm j with i | t
  · rw [hs] at hj
    have hmem : j ∈ Q.val := by
      rw [← hj]; exact binaryLocatorIndex_left _ _ _ _
    have htb : (siteMask Q.val).testBit j.val = true := by
      rw [l2wpm_testBit]; simp only [decide_eq_true_eq]; exact ⟨j.isLt, hmem⟩
    rw [hQm] at htb
    simp only [h2q3wLetterOf, h2q3wlet_bit, htb, h2QLetter]
    simp
  · rw [hs] at hj
    have hmem : j ∉ Q.val := by
      rw [← hj]; exact binaryLocatorIndex_right _ _ _ _
    have htb : (siteMask Q.val).testBit j.val = false := by
      rw [l2wpm_testBit]; simp only [decide_eq_false_iff_not, not_exists]; exact fun h => hmem
    have hidx := h2q3wlet_cols_idx (mid x hp) (outer x hp) Q t
    have hjv : (binaryLocatorIndex (mid x hp) (outer x hp) Q (.inr t)).val = j.val := by
      rw [hj]
    rw [hjv] at hidx
    have hsg := l2wpm_sgn x hp (L.1.val) (R.2.2) rL.val rR.val dL1.symm.symm
      (fun i => by rw [dR3 i]) t
    have hcol := l2wpm_cols_getD G rfl Q t
    rw [hjv] at hcol
    have hsgn : G.sgn rL.val rR.val t.val = (∑ i ∈ Finset.range (outer x hp),
        h2q3wXi x hp i j.val * h2q3wBit (rR.val % 2^outer x hp) i) % 2 := by
      unfold L2wpGeo.sgn
      rw [← dL1, hcol, hw2]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h2q3wlet_bit]
      simp only [l2wpBit]
      rfl
    have hsum : ∑ i' ∈ Finset.Ioo j.val (mid x hp+outer x hp),
        (1 - h2q3wBit (h2q3wMaskOf x hp rL.val) i') = t.val := by
      rw [hidx, hQm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2q3wlet_bit]; split_ifs <;> simp
    have hnrm : h2q3wBit (rL.val % 4^outer x hp/2^outer x hp) t.val =
        if L.2.1 t then 1 else 0 := by
      rw [h2q3wlet_bit, dL2, hw1]
    have hs2 := hsgn.symm.trans hsg
    simp only [Sum.elim_inr, h2QLetter, h2q3wLetterOf]
    rw [hsum, hnrm, hs2, ← hQm, h2q3wlet_bit, htb]
    generalize L.2.1 t = a
    generalize (walshVectorEquiv (outer x hp)).symm
      ((walshOuterRestriction (pcΓ x hp).2 Q)ᵀ *ᵥ (walshVectorEquiv (outer x hp)) R.2.2) t = b
    cases a <;> cases b <;> simp

theorem h2q3wlet_main : stub_pi% @h2q3ww_letter.stmt := by
  intro x _ hp source hn z a
  obtain ⟨a,ha⟩ := a
  show h2QLetter (h2AQueryWord finSumFinEquiv _ _ ⟨a,ha⟩) = _
  unfold h2AQueryWord h2q3wLetterAt
  simp only [Function.comp_apply]
  by_cases h : a < mid x hp+outer x hp
  · have e : (⟨a,ha⟩ : Fin ((mid x hp+outer x hp)+(mid x hp+outer x hp))) =
        Fin.castAdd (mid x hp+outer x hp) ⟨a,h⟩ := rfl
    rw [e, finSumFinEquiv_symm_apply_castAdd, if_pos h]
    exact h2q3wlet_half x hp _ _ ⟨a,h⟩
  · have ha' : a < (mid x hp+outer x hp)+(mid x hp+outer x hp) := ha
    have h' : a-(mid x hp+outer x hp) < mid x hp+outer x hp := by omega
    have e : (⟨a,ha⟩ : Fin ((mid x hp+outer x hp)+(mid x hp+outer x hp))) =
        Fin.natAdd (mid x hp+outer x hp) ⟨a-(mid x hp+outer x hp),h'⟩ :=
      Fin.ext (by simp; omega)
    rw [e, finSumFinEquiv_symm_apply_natAdd, if_neg (by simpa using h)]
    exact h2q3wlet_half x hp _ _ ⟨a-(mid x hp+outer x hp),h'⟩

theorem h2q3ww_letter_done : stub_pi% @h2q3ww_letter.stmt := h2q3wlet_main

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Horner value of the first `c` digits of `f`. -/
def h2q3wiH (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => h2q3wiH f c*5+f c

theorem h2q3wiH_lt {f : ℕ → ℕ} (hf : ∀ i, f i < 5) (c : ℕ) : h2q3wiH f c < 5^c := by
  induction c with
  | zero => simp [h2q3wiH]
  | succ c ih =>
    have := hf c
    simp only [h2q3wiH, pow_succ]
    omega

theorem h2q3wiH_inj {f g : ℕ → ℕ} (hf : ∀ i, f i < 5) (hg : ∀ i, g i < 5) (c : ℕ)
    (h : h2q3wiH f c = h2q3wiH g c) : ∀ i < c, f i = g i := by
  induction c with
  | zero => intro i hi; omega
  | succ c ih =>
    simp only [h2q3wiH] at h
    have h1 := hf c
    have h2 := hg c
    have e1 : f c = g c := by omega
    have e2 : h2q3wiH f c = h2q3wiH g c := by omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih e2 i hi
    · exact e1

theorem h2QLetter_lt (o : Option (Bool × Bool)) : h2QLetter o < 5 := by
  rcases o with _ | ⟨a, b⟩
  · simp [h2QLetter]
  · cases a <;> cases b <;> simp [h2QLetter]

theorem h2QLetter_inj {o o' : Option (Bool × Bool)} (h : h2QLetter o = h2QLetter o') : o = o' := by
  rcases o with _ | ⟨a, b⟩ <;> rcases o' with _ | ⟨a', b'⟩
  · rfl
  · cases a' <;> cases b' <;> simp [h2QLetter] at h
  · cases a <;> cases b <;> simp [h2QLetter] at h
  · cases a <;> cases b <;> cases a' <;> cases b' <;> simp [h2QLetter] at h ⊢

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: sub-skeleton of `frontierH2Q3W_tags`

`frontierH2Q3W_tags_of_parts : type_of% @frontierH2Q3W_tags` from two native stages and two math
parts. For `U = a/b` (`a = q.num.toNat`, `b = q.den`) the stage writes the explicit tables of
`h2q3wTagCount`, `h2q3wCols`, `h2q3wReqF` and `h2q3wJobF`. The tag facts are math.

**Numbering.** A request `z = q·runs+ρ` has the block `κ = q / n²`, the seed index
`s = κ·runs+ρ < J·runs` and the band pair `π(q) = (ℓ(q)/W)·bands + r(q)/W < bands²`. Only the
band pairs that occur get numbers (`h2q3wPairRank`, in increasing order). With
`chunks = ⌈J·runs/cols⌉`:
* `tags = #occurring · chunks`;
* `req z = rank(π(q))·chunks + s/cols`;
* `job z = s % cols`.

| part | statement | size |
|---|---|---|
| `frontierH2Q3WT_ids` | `H2Q3WWords → H2Q3WIds`. Word ids `wid[z] = Σ_a letter(z,a)·5^a`, so equal ids iff equal words (letters `< 5`, `5^(2(M+k)) ≤ word`). Record `[fr',r₁,qw,rc,wid]`. | S/M |
| `frontierH2Q3WT_tags` | `H2Q3WIds → H2Q3WTagsX a b`. The band pairs from `pl, pr, W` of the catalog record `rc`, a presence table of size `bands²` (`bands ≤ n+1`), the prefix ranks, `cols = 2^⌊2·mid·a/b⌋`, the tag count, and the `req` and `job` tables. | M/L |
| `h2q3wt_req_lt` | math: `req z < tags` and `job z < cols` (`x.len = J·n²`). | S |
| `h2q3w_tags_facts` | math: `H2Q3WTagFacts` for the explicit tables on the regular set. Covered: the column window, `tags·cols ≤ 2·reqs` (at most `n²` band pairs occur, because positions depend only on `q mod n²`), distinct `(word,tag)` pairs `≤ 2·reqs·runs/cols`, `cols ≤ J·runs` (asymptotic, from `U ≤ h2MUCap`) and `tags·cols ≤ 2·J·bands²·runs`. | L |
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Post-condition weakening of a stage -/

/-- A stage with a weaker post-condition (same program). -/
def H2QStage.postMono {Pre Post Post' : H2QPred} (S : H2QStage Pre Post)
    (h : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
      Post lim x hp hn source plan b hb mem live r fr → Post' lim x hp hn source plan b hb mem live r fr) :
    H2QStage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need := S.need
  need_poly := S.need_poly
  spec base P hI lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨body,hbody,out,t,live',r',fr',h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :=
      S.spec base P hI lim d x hp hn source plan b hb mem live r fr hPre hNeed
    exact ⟨body,hbody,out,t,live',r',fr',h1,h2,h3,h4,h5,h6,h7,h8,h9,h _ _ _ _ _ _ _ _ _ _ _ _ h10⟩

/-! ## The explicit tables -/

/-- `cols = 2^⌊2·mid·a/b⌋`. -/
def h2q3wCols (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ := 2^(2*mid x hp*a/b)

/-- The band pair code of block `q`. -/
def h2q3wBandPair (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (q : ℕ) : ℕ :=
  (h2q3wPos x hp source hn q).1/h2q3wWidth x hp*h2q3wBands x hp+
    (h2q3wPos x hp source hn q).2/h2q3wWidth x hp

open Classical in
/-- The number of occurring band pairs below `c`. -/
def h2q3wPairRank (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (c : ℕ) : ℕ :=
  ((Finset.range c).filter fun c' => ∃ q < x.len, h2q3wBandPair x hp source hn q = c').card

/-- `chunks = ⌈J·runs/cols⌉`. -/
def h2q3wChunks (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (walshNativeBlockCount x.n x.s*runs x hp+h2q3wCols a b x hp-1)/h2q3wCols a b x hp

/-- `tags = #occurring band pairs · chunks`. -/
def h2q3wTagCount (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) : ℕ :=
  h2q3wPairRank x hp source hn (h2q3wBands x hp*h2q3wBands x hp)*h2q3wChunks a b x hp

/-- The seed index `s = (q / n²)·runs + ρ` of request `z = q·runs+ρ`. -/
def h2q3wSeed (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : ℕ) : ℕ :=
  z/runs x hp/(x.n*x.n)*runs x hp+z%runs x hp

/-- The tag of request `z`. -/
def h2q3wReqF (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (z : ℕ) : ℕ :=
  h2q3wPairRank x hp source hn (h2q3wBandPair x hp source hn (z/runs x hp))*h2q3wChunks a b x hp+
    h2q3wSeed x hp z/h2q3wCols a b x hp

/-- The column of request `z`. -/
def h2q3wJobF (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : ℕ) : ℕ :=
  h2q3wSeed x hp z%h2q3wCols a b x hp

/-! ## The intermediate formats -/

/-- The query word table (as in `H2Q3WWords`). -/
def H2Q3WQwTab (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (mem : ℕ → ℤ) (live : Set ℤ) (qw r : ℕ) : Prop :=
  H2Q3WTab mem live qw (x.len*runs x hp*h2QSites x hp) r (fun a =>
    if h : a/h2QSites x hp < x.len*runs x hp ∧ a%h2QSites x hp < h2QSites x hp then
      (h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
        ⟨a/h2QSites x hp,h.1⟩ ⟨a%h2QSites x hp,h.2⟩) : ℤ) else 0)

/-- The word id table (as in `H2Q3WTags`). -/
def H2Q3WWidTab (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (mem : ℕ → ℤ) (live : Set ℤ) (wid r : ℕ) : Prop :=
  oracleLightDenseSpan live wid (x.len*runs x hp) ∧ wid+x.len*runs x hp ≤ r ∧
    ∀ z z' : Fin (x.len*runs x hp), 0 ≤ mem (wid+z.val) ∧
      (mem (wid+z.val) = mem (wid+z'.val) ↔
        (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z =
          (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z')

/-- W3': the words with ids. Record `[fr,r₁,qw,rc,wid]`. -/
def H2Q3WIds (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ qw rc frc wid : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁ [(qw : ℤ),(rc : ℤ),(wid : ℤ)] ∧
    frc ≤ r ∧ H2Q3WCat ps lim x hp hn source plan b hb mem live rc frc ∧
    H2Q3WQwTab x hp source hn mem live qw r ∧ H2Q3WWidTab x hp source hn mem live wid r

/-- W4 with the explicit tables, for `U = aU/bU`. Record `[fr,r₁,qw,wid,reqT,jobT,tags,cols]`. -/
def H2Q3WTagsX (aU bU : ℕ) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ r₁ qw wid reqT jobT : ℕ,
    H2Q3WHead ps lim x hp hn source plan b hb mem live r fr r₁
      [(qw : ℤ),(wid : ℤ),(reqT : ℤ),(jobT : ℤ),(h2q3wTagCount aU bU x hp source hn : ℤ),
        (h2q3wCols aU bU x hp : ℤ)] ∧
    H2Q3WQwTab x hp source hn mem live qw r ∧ H2Q3WWidTab x hp source hn mem live wid r ∧
    H2Q3WTab mem live reqT (x.len*runs x hp) r (fun z => (h2q3wReqF aU bU x hp source hn z : ℤ)) ∧
    H2Q3WTab mem live jobT (x.len*runs x hp) r (fun z => (h2q3wJobF aU bU x hp z : ℤ))

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (ids, native S/M) -/
def frontierH2Q3WT_ids.stmt (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WWords ps) (H2Q3WIds ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (tags, native M/L) One program per `U = a/b`. -/
def frontierH2Q3WT_tags.stmt (a b : ℕ) (hb : 0 < b) (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3WIds ps) (H2Q3WTagsX a b ps))) :
    Prop := True

/-! ## The math parts -/

set_option linter.unusedVariables false in
/-- (req, math S) -/
def h2q3wt_req_lt.stmt (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (z : ℕ) (hz : z < x.len*runs x hp) (_ :
    h2q3wReqF a b x hp source hn z < h2q3wTagCount a b x hp source hn ∧
      h2q3wJobF a b x hp z < h2q3wCols a b x hp) :
    Prop := True

set_option linter.unusedVariables false in
/-- (tag facts, math L) -/
def h2q3w_tags_facts.stmt (_ : ∃ Cp : ℝ, 0 < Cp ∧ ∀ a b : ℕ, 0 < b → ((a : ℝ)/b) ≤ h2MUCap →
    ∃ N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      H2Q3WTagFacts x hp source hn ((a : ℝ)/b) Cp (h2q3wTagCount a b x hp source hn)
        (h2q3wCols a b x hp) (fun z => h2q3wReqF a b x hp source hn z.val)
        (fun z => h2q3wJobF a b x hp z.val)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (column consistency, math M) Equal `(req, job)` give equal observations, on every input.
`req z = rank(π(q))·chunks + s/cols` and `job z = s % cols` with `s/cols < chunks` (when `cols ≥ 1`,
which holds as `cols` is a power of two) determine the band pair `π(q)` (rank is injective on the
occurring pairs) and the seed index `s = κ·runs+ρ`, so the block `κ = q/n²` and the run `ρ`.
`h2AObserve` reads `q` only through the block indices of `κ` and the bands `ℓ(q)/W`, `r(q)/W`
(`physicalWalshBand`), and the run only through `ρ`. -/
def h2q3wt_obs_col.stmt (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (plan : Plan x hp) (bb : ℕ) (hbb : bb < plan.shiftsL.length*plan.shiftsR.length)
    (z z' : Fin (x.len*runs x hp)) (hr : h2q3wReqF a b x hp source hn z.val = h2q3wReqF a b x hp source hn z'.val)
    (hj : h2q3wJobF a b x hp z.val = h2q3wJobF a b x hp z'.val) (_ :
    h2Q3DObs hn source plan bb hbb finSumFinEquiv z = h2Q3DObs hn source plan bb hbb finSumFinEquiv z') :
    Prop := True

set_option linter.unusedVariables false in
/-- (volume, math M) The bank volume on **every** input: `tags ≤ bands²·chunks`,
`chunks·cols ≤ J·runs+cols`, `cols = 2^⌊2·mid·a/b⌋ ≤ (4sp)^{a/b+1}` with `a/b ≤ h2MUCap`,
`count ≤ 5^sites` (words over `sites` letters `none, (±,±)`), `sites ≤ 2·⌈10.107·mid⌉`,
`mid = clog₄(s·p)`, `bands ≤ n·side+1`, `J·runs ≤ poly`. Everything is at most
`2^{O(1)}·((n+1)(s+1)(p+1))^{c}` with `c ≪ 4096`. -/
def h2q3wt_volume.stmt (a b : ℕ) (hb : 0 < b) (hU : ((a : ℝ)/b) ≤ h2MUCap) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) (_ :
    h2q3wTagCount a b x hp source hn*(h2q3wCols a b x hp*
      (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count) ≤
      polyBound h2Q3ValK h2Q3ValK [x.n]) :
    Prop := True

/-! ## Composition -/


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3wiH_congr {f g : ℕ → ℕ} (c : ℕ) (h : ∀ i < c, f i = g i) :
    h2q3wiH f c = h2q3wiH g c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [h2q3wiH]
    rw [ih fun i hi => h i (by omega), h c (by omega)]

/-- The id of request `z`. -/
def h2q3wiId (ℓ : ℕ → ℕ) (sites z : ℕ) : ℕ := h2q3wiH (fun a => ℓ (z*sites+a)) sites

/-- The flat letter table of the query words. -/
def h2q3wiL (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (a : ℕ) : ℕ :=
  if h : a/h2QSites x hp < x.len*runs x hp ∧ a%h2QSites x hp < h2QSites x hp then
    h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
      ⟨a/h2QSites x hp,h.1⟩ ⟨a%h2QSites x hp,h.2⟩) else 0

theorem h2q3wiL_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (a : ℕ) : h2q3wiL x hp source hn a < 5 := by
  unfold h2q3wiL; split_ifs
  · exact h2QLetter_lt _
  · omega

theorem h2q3wiL_at (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (a : Fin (h2QSites x hp)) :
    h2q3wiL x hp source hn (z.val*h2QSites x hp+a.val) =
      h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z a) := by
  have h1 : (z.val*h2QSites x hp+a.val)/h2QSites x hp = z.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := a.isLt; omega), Nat.div_eq_of_lt a.isLt]
    simp
  have h2 : (z.val*h2QSites x hp+a.val)%h2QSites x hp = a.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  unfold h2q3wiL
  rw [dif_pos ⟨by rw [h1]; exact z.isLt, by rw [h2]; exact a.isLt⟩]
  congr 2 <;> apply Fin.ext <;> simp [h1,h2]

theorem h2q3wi_id_iff (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (z z' : Fin (x.len*runs x hp)) :
    h2q3wiId (h2q3wiL x hp source hn) (h2QSites x hp) z.val =
      h2q3wiId (h2q3wiL x hp source hn) (h2QSites x hp) z'.val ↔
      (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z =
        (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z' := by
  constructor
  · intro h
    have hi := h2q3wiH_inj (fun i => h2q3wiL_lt x hp source hn _) (fun i => h2q3wiL_lt x hp source hn _)
      _ h
    funext a
    have := hi a.val a.isLt
    rw [h2q3wiL_at x hp source hn z a, h2q3wiL_at x hp source hn z' a] at this
    exact h2QLetter_inj this
  · intro h
    unfold h2q3wiId
    apply h2q3wiH_congr
    intro a ha
    have e1 := h2q3wiL_at x hp source hn z ⟨a,ha⟩
    have e2 := h2q3wiL_at x hp source hn z' ⟨a,ha⟩
    simp only [] at e1 e2
    rw [e1,e2,h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, ids: the loops of `frontierH2Q3WT_ids`

Registers: `v2 = fr` (the table `wid`), `v17 = sites`, `v18 = qw`, `v22 = z*sites`, `v13 = id`.
```
for v12 < N:  v13 := 0 ; for v14 < sites: v13 := v13*5 + M(v18+v22+v14) ;
              M(v2+v12) := v13 ; v22 := v22+v17
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wiStep : Stmt := .set 13 ((v 13 *' k 5) +' M (v 18 +' v 22 +' v 14))

def h2q3wiRound : Stmt :=
  .set 13 (k 0) ;; Stmt.for 14 (v 17) h2q3wiStep ;; .store (v 2 +' v 12) (v 13) ;;
  .set 22 (v 22 +' v 17)

section Run

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wi_g2 {σ : State} {i j a b : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) : (v i +' v j).Gives lim σ ((a+b : ℕ) : ℤ) :=
  gnat (gadd (gv i) (gv j) (by rw [hi,hj,abs_of_nonneg (by positivity)]; push_cast at hw ⊢; omega))
    (by rw [hi,hj]; push_cast; ring)

theorem h2q3wi_gmul {σ : State} {i j a b : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hw : ((a*b : ℕ) : ℤ) ≤ lim.word) : (v i *' v j).Gives lim σ ((a*b : ℕ) : ℤ) :=
  gnat (gmul (gv i) (gv j) (by rw [hi,hj,abs_of_nonneg (by positivity)]; push_cast at hw ⊢; exact hw))
    (by rw [hi,hj]; push_cast; ring)

theorem h2q3wi_g3 {σ : State} {i j l a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hl : σ.loc l = c) (hw : ((a+b+c : ℕ) : ℤ) ≤ lim.word) :
    (v i +' v j +' v l).Gives lim σ ((a+b+c : ℕ) : ℤ) :=
  gnat (gadd (h2q3wi_g2 hi hj (le_trans (by push_cast; omega) hw)) (gv l)
    (by rw [hl,abs_of_nonneg (by positivity)]; push_cast at hw ⊢; omega)) (by rw [hl]; push_cast; ring)

/-- The registers of the loops. -/
def H2Q3IRegs (σ : State) (fr sites qw N r₁ rc : ℕ) : Prop :=
  σ.loc 2 = fr ∧ σ.loc 17 = sites ∧ σ.loc 18 = qw ∧ σ.loc 16 = N ∧ σ.loc 3 = r₁ ∧ σ.loc 5 = rc

theorem H2Q3IRegs.of_loc {σ σ' : State} {fr sites qw N r₁ rc : ℕ} (h : H2Q3IRegs σ fr sites qw N r₁ rc)
    (hl : ∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 22 → σ'.loc y = σ.loc y) :
    H2Q3IRegs σ' fr sites qw N r₁ rc := by
  obtain ⟨a,b,c,e,f,g⟩ := h
  exact ⟨by rw [hl 2 (by omega) (by omega) (by omega) (by omega)]; exact a,
    by rw [hl 17 (by omega) (by omega) (by omega) (by omega)]; exact b,
    by rw [hl 18 (by omega) (by omega) (by omega) (by omega)]; exact c,
    by rw [hl 16 (by omega) (by omega) (by omega) (by omega)]; exact e,
    by rw [hl 3 (by omega) (by omega) (by omega) (by omega)]; exact f,
    by rw [hl 5 (by omega) (by omega) (by omega) (by omega)]; exact g⟩

/-- One inner step. -/
theorem h2q3wi_step_iends {τ : State} {r : Set ℤ} {fr sites qw N r₁ rc zs a : ℕ} {h dg : ℕ}
    (hR : H2Q3IRegs τ fr sites qw N r₁ rc) (h22 : τ.loc 22 = zs) (h14 : τ.loc 14 = a)
    (h13 : τ.loc 13 = h) (hm : τ.mem (qw+zs+a) = dg) (hl : ((qw+zs+a : ℕ) : ℤ) ∈ r)
    (hsp : qw+zs+a < lim.space) (hw : ((h*5+dg : ℕ) : ℤ) ≤ lim.word)
    (h5 : (5 : ℤ) ≤ lim.word) (hw2 : ((qw+zs+a : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wiStep τ r 30 fun τ' r' =>
      τ'.mem = τ.mem ∧ r' = r ∧ τ'.loc 13 = ((h*5+dg : ℕ) : ℤ) ∧
      ∀ y, y ≠ 13 → τ'.loc y = τ.loc y := by
  obtain ⟨-,-,r18,-,-,-⟩ := hR
  have g1 : (v 13 *' k 5).Gives lim τ ((h*5 : ℕ) : ℤ) :=
    gnat (gmul (gv 13) (gk (by exact_mod_cast h5 : ((5 : ℕ) : ℤ) ≤ lim.word)) (by
      rw [h13]; push_cast at hw ⊢; rw [abs_of_nonneg (by positivity)]; omega)) (by rw [h13]; push_cast; ring)
  have g2 := h2q3wi_g3 (lim := lim) r18 h22 h14 hw2
  have g3 := gload g2 hsp hm
  unfold h2q3wiStep
  refine IEnds.set (gadd g1 g3 (by push_cast at hw ⊢; rw [abs_of_nonneg (by positivity)]; exact hw)).1
    (rop (rop (rv 13) (rk 5)) (rload (rop (rop (rv 18) (rv 22)) (rv 14))
      (by simp [Expr.val,Op.eval,r18,h22,h14]) hl)) (by simp [Expr.cost]) ?_
  rw [(gadd g1 g3 (by push_cast at hw ⊢; rw [abs_of_nonneg (by positivity)]; exact hw)).2]
  refine ⟨rfl,rfl,by simp,fun y hy => by simp [Function.update_apply,hy]⟩

/-- The inner loop: `v13 := Horner of the digits`. -/
theorem h2q3wi_inner_iends {τ : State} {r : Set ℤ} {fr sites qw N r₁ rc zs : ℕ} {dg : ℕ → ℕ}
    (hR : H2Q3IRegs τ fr sites qw N r₁ rc) (h22 : τ.loc 22 = zs) (h13 : τ.loc 13 = 0)
    (hm : ∀ a < sites, τ.mem (qw+zs+a) = dg a) (hl : ∀ a < sites, ((qw+zs+a : ℕ) : ℤ) ∈ r)
    (hsp : qw+zs+sites ≤ lim.space) (hd5 : ∀ a, dg a < 5) (hpow : ((5^sites : ℕ) : ℤ) ≤ lim.word)
    (h5 : (5 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 14 (v 17) h2q3wiStep) τ r (sites*40+10) fun τ' r' =>
      τ'.loc 13 = ((h2q3wiH dg sites : ℕ) : ℤ) ∧ (∀ y, y ≠ 13 → y ≠ 14 → τ'.loc y = τ.loc y) ∧
      τ'.mem = τ.mem ∧ r' = r := by
  have hs0 : (sites : ℤ) ≤ lim.word := by
    have : sites ≤ 5^sites := (Nat.lt_pow_self (by norm_num)).le
    have h' : (sites : ℤ) ≤ ((5^sites : ℕ) : ℤ) := by exact_mod_cast this
    omega
  refine IEnds.for (fun j σ' r' => σ'.loc 13 = ((h2q3wiH dg j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 13 → y ≠ 14 → σ'.loc y = τ.loc y) ∧ σ'.mem = τ.mem ∧ r' = r) sites 30
    ⟨by simp [h2q3wiH,h13],fun y h1 h2 => by simp [Function.update_of_ne h2],rfl,rfl⟩ ?_ ?_ ?_
    hs0 (by simp only [Expr.cost]; omega)
  · rintro j σ' r' hj h14 ⟨o13,olo,omem,orr⟩
    subst orr
    have hR' : H2Q3IRegs σ' fr sites qw N r₁ rc := hR.of_loc fun y _ h13' h14' _ => olo y h13' h14'
    have hH := h2q3wiH_lt hd5 (j+1)
    have hpj : 5^(j+1) ≤ 5^sites := Nat.pow_le_pow_right (by norm_num) hj
    have hwj : ((h2q3wiH dg j*5+dg j : ℕ) : ℤ) ≤ lim.word := by
      have : h2q3wiH dg j*5+dg j = h2q3wiH dg (j+1) := rfl
      rw [this]
      have : h2q3wiH dg (j+1) ≤ 5^sites := by omega
      have h' : ((h2q3wiH dg (j+1) : ℕ) : ℤ) ≤ ((5^sites : ℕ) : ℤ) := by exact_mod_cast this
      omega
    have h22' : σ'.loc 22 = zs := by rw [olo 22 (by omega) (by omega)]; exact h22
    refine (h2q3wi_step_iends (h := h2q3wiH dg j) (dg := dg j) hR' h22' h14
      (by rw [o13]) (by rw [omem]; exact hm j hj) (hl j hj) (by omega) hwj h5
      (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨m1,r1,v13,lo⟩
    refine ⟨by rw [lo 14 (by omega)]; exact h14,?_,fun y h1 h2 => ?_,by rw [m1,omem],r1⟩
    · simp [Function.update_apply]; rw [v13]; rfl
    · show Function.update σ''.loc 14 _ y = _
      rw [Function.update_of_ne h2,lo y h1]; exact olo y h1 h2
  · intro σ' r' h14 ⟨o13,olo,omem,orr⟩
    exact ⟨o13,olo,omem,orr⟩
  · rintro j σ' r' hj h14 ⟨o13,olo,omem,orr⟩
    refine ⟨trivial,?_,trivial⟩
    simp only [Expr.val]; rw [olo 17 (by omega) (by omega)]; exact hR.2.1

/-- The outer invariant before request `z`. -/
def H2Q3IOuter (mem0 : ℕ → ℤ) (live : Set ℤ) (fr sites qw N r₁ rc : ℕ) (ℓ : ℕ → ℕ) (z : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  H2Q3IRegs σ fr sites qw N r₁ rc ∧ σ.loc 22 = ((z*sites : ℕ) : ℤ) ∧ live ⊆ r ∧
  (∀ y < fr, σ.mem y = mem0 y) ∧
  ∀ i < z, σ.mem (fr+i) = ((h2q3wiId ℓ sites i : ℕ) : ℤ) ∧ ((fr+i : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 4000000 in
/-- One request. -/
theorem h2q3wi_round_iends {σ : State} {r live : Set ℤ} {mem0 : ℕ → ℤ} {fr sites qw N r₁ rc z : ℕ}
    {ℓ : ℕ → ℕ} (hz : z < N) (h12 : σ.loc 12 = z)
    (hI : H2Q3IOuter mem0 live fr sites qw N r₁ rc ℓ z σ r)
    (hm : ∀ i < N*sites, mem0 (qw+i) = ℓ i) (hlv : ∀ i < N*sites, ((qw+i : ℕ) : ℤ) ∈ live)
    (hqf : qw+N*sites ≤ fr) (hfN : fr+N < lim.space) (hd5 : ∀ i, ℓ i < 5)
    (hpow : ((5^sites : ℕ) : ℤ) ≤ lim.word) (h5 : (5 : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wiRound σ r (sites*40+80) fun σ' r' =>
      σ'.loc 12 = z ∧ H2Q3IOuter mem0 live fr sites qw N r₁ rc ℓ (z+1)
        { σ' with loc := Function.update σ'.loc 12 ((z : ℤ)+1) } r' := by
  obtain ⟨hR,h22,hsub,hbelow,hdone⟩ := hI
  have hR0 := hR
  obtain ⟨r2,r17,r18,r16,r3,r5⟩ := hR0
  have hzs : (z+1)*sites ≤ N*sites := Nat.mul_le_mul_right _ hz
  have hzs' : (z+1)*sites = z*sites+sites := by ring
  have hw : ∀ w : ℕ, w ≤ lim.space → (w : ℤ) ≤ lim.word := fun w hw => le_trans (by exact_mod_cast hw) hsw
  have hs0 : sites ≤ N*sites := Nat.le_mul_of_pos_left _ (by omega)
  have hzs2 : z*sites+sites ≤ N*sites := by rw [← hzs']; exact hzs
  unfold h2q3wiRound
  refine l2wp_set (z := 0) (gk (by omega)) (rk 0) (by simp [Expr.cost]) ?_
  set σ1 : State := ⟨Function.update σ.loc 13 0,σ.mem⟩ with hσ1
  have hR1 : H2Q3IRegs σ1 fr sites qw N r₁ rc := hR.of_loc fun y _ h13 _ _ => by
    simp [hσ1,Function.update_of_ne h13]
  have h22' : σ1.loc 22 = ((z*sites : ℕ) : ℤ) := by simp [hσ1,h22]
  refine IEnds.seq (sites*40+10) (h2q3wi_inner_iends (dg := fun a => ℓ (z*sites+a)) (zs := z*sites)
    hR1 h22' (by simp [hσ1]) (fun a ha => ?_) (fun a ha => ?_) (by omega) (fun a => hd5 _) hpow h5 hsw) ?_
    (by simp only [Expr.cost]; omega)
  · have e : qw+z*sites+a = qw+(z*sites+a) := by ring
    simp only [hσ1]; rw [e,hbelow _ (by omega),hm _ (by omega)]
  · have e : qw+z*sites+a = qw+(z*sites+a) := by ring
    rw [e]; exact hsub (hlv _ (by omega))
  rintro σ2 r2' ⟨o13,olo,omem,orr⟩
  subst orr
  have hR2 : H2Q3IRegs σ2 fr sites qw N r₁ rc := hR1.of_loc fun y _ h13 h14 _ => by rw [olo y h13 h14]
  have h12' : σ2.loc 12 = z := by rw [olo 12 (by omega) (by omega)]; simp [hσ1,h12]
  have ga := h2q3wi_g2 (lim := lim) (i := 2) (j := 12) hR2.1 h12' (hw _ (by omega))
  refine l2wp_store ga (gnat (gv 13) o13) (by omega) (rop (rv 2) (rv 12)) (rv 13)
    (by simp only [Expr.cost]; omega) ?_
  have hwz : (((z+1)*sites : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  have hwz' : ((z*sites+sites : ℕ) : ℤ) ≤ lim.word := by rw [← hzs']; exact hwz
  set hv : ℤ := ((h2q3wiH (fun a => ℓ (z*sites+a)) sites : ℕ) : ℤ) with hhv
  set σ3 : State := ⟨σ2.loc,Function.update σ2.mem (fr+z) hv⟩ with hσ3
  have g22 : (v 22 +' v 17).Gives lim σ3 (((z+1)*sites : ℕ) : ℤ) :=
    gnat (h2q3wi_g2 (σ := σ3) (i := 22) (j := 17)
      (by simp only [hσ3]; rw [olo 22 (by omega) (by omega)]; exact h22') hR2.2.1 hwz') (by rw [hzs'])
  refine IEnds.set g22.1 (rop (rv 22) (rv 17)) (by simp [Expr.cost]) ?_
  rw [g22.2]
  have hfz : fr+z < lim.space := by omega
  refine ⟨by simp [hσ3,Function.update_apply,h12'],⟨hR2.of_loc fun y h12y h13 h14 h22y => ?_,?_,?_,?_,?_⟩⟩
  · simp only [hσ3,Function.update_apply,if_neg h12y,if_neg h22y]
  · simp [hσ3,Function.update_apply]
  · exact hsub.trans (fun a ha => by simp only [Set.mem_insert_iff]; exact Or.inr ha)
  · intro y hy
    simp only [hσ3,Function.update_apply]
    rw [if_neg (by omega),omem]
    simp only [hσ1]; exact hbelow y hy
  · intro i hi
    simp only [hσ3,Function.update_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [if_neg (by omega),omem]
      obtain ⟨c1,c2⟩ := hdone i hi
      exact ⟨c1,Set.mem_insert_of_mem _ c2⟩
    · rw [if_pos rfl]
      exact ⟨by simp only [hhv]; rfl,Set.mem_insert _ _⟩

/-- The request loop. -/
theorem h2q3wi_outer_iends {σ : State} {live r0 : Set ℤ} {mem0 : ℕ → ℤ} {fr sites qw N r₁ rc : ℕ}
    {ℓ : ℕ → ℕ} (hR : H2Q3IRegs σ fr sites qw N r₁ rc) (h22 : σ.loc 22 = 0) (hsub : live ⊆ r0)
    (hmem : ∀ y < fr, σ.mem y = mem0 y)
    (hm : ∀ i < N*sites, mem0 (qw+i) = ℓ i) (hlv : ∀ i < N*sites, ((qw+i : ℕ) : ℤ) ∈ live)
    (hqf : qw+N*sites ≤ fr) (hfN : fr+N < lim.space) (hd5 : ∀ i, ℓ i < 5)
    (hpow : ((5^sites : ℕ) : ℤ) ≤ lim.word) (h5 : (5 : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 12 (v 16) h2q3wiRound) σ r0 (N*(sites*40+100)+10) fun σ' r' =>
      H2Q3IRegs σ' fr sites qw N r₁ rc ∧ live ⊆ r' ∧ (∀ y < fr, σ'.mem y = mem0 y) ∧
      ∀ i < N, σ'.mem (fr+i) = ((h2q3wiId ℓ sites i : ℕ) : ℤ) ∧ ((fr+i : ℕ) : ℤ) ∈ r' := by
  refine IEnds.for (H2Q3IOuter mem0 live fr sites qw N r₁ rc ℓ) N (sites*40+80)
    ⟨hR.of_loc fun y h _ _ _ => by simp [Function.update_of_ne h],by simp [Function.update_apply,h22],
      hsub,fun y hy => hmem y hy,fun i hi => by simp at hi⟩ ?_ ?_ ?_ (by
        have : N ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw) (by
        simp only [Expr.cost]
        have : N*(1+(sites*40+80)+7) ≤ N*(sites*40+100) := Nat.mul_le_mul_left _ (by omega)
        omega)
  · intro z σ' r' hz h12 hI
    exact h2q3wi_round_iends hz h12 hI hm hlv hqf hfN hd5 hpow h5 hsw
  · rintro σ' r' h12 ⟨o1,-,o3,o4,o5⟩
    exact ⟨o1,o3,o4,o5⟩
  · rintro z σ' r' hz h12 ⟨o1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; exact o1.2.2.2.1,trivial⟩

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
# H2 / Q3, a2' words, ids: the program and the record stores of `frontierH2Q3WT_ids`

Body (frame `[b, r, fr]`; `r` is the `H2Q3WWords` record `[fr₀,r₁,qw,rc]`):
```
v3 := M(r+1) ; v4 := M(v3+1) ; v5 := M(r+3)           -- r₁, ctx, rc
(M, T, W, len) := partB                                -- as the cat setup (reads `nGood = M(rc+4)`)
v15 := 2T+1 ; v16 := len·v15 ; v17 := T+T ; v18 := M(r+2) ; v22 := 0
for v12 < v16: (ids of the requests)                   -- `h2q3wiRound`
v19 := fr+N ; M(v19..v19+4) := [v19+5, r₁, qw, rc, fr] ; v0 := v19
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wiA : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 1 +' k 3))

def h2q3wiRegs : Stmt :=
  .set 15 ((v 7 *' k 2) +' k 1) ;; .set 16 (v 11 *' v 15) ;; .set 17 (v 7 +' v 7) ;;
  .set 18 (M (v 1 +' k 2)) ;; .set 22 (k 0)

def h2q3wiStores : Stmt :=
  .set 19 (v 2 +' v 16) ;;
  .store (v 19) (v 19 +' k 5) ;; .store (v 19 +' k 1) (v 3) ;; .store (v 19 +' k 2) (v 18) ;;
  .store (v 19 +' k 3) (v 5) ;; .store (v 19 +' k 4) (v 2) ;; .set 0 (v 19)

def h2q3wiBody (pClog pCeil : ℕ) : Stmt :=
  h2q3wiA ;; h2q3wcB pClog pCeil ;; h2q3wiRegs ;; Stmt.for 12 (v 16) h2q3wiRound ;; h2q3wiStores

/-- The library: the body, `clog₄` at `base+1`, `ceil` at `base+2`. -/
def h2q3wiLib (base : ℕ) : Program := [h2q3wiBody (base+1) (base+2),pcClog4Body,pcCeilBody]

theorem h2q3wiLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wiLib base)) :
    P[base]? = some (h2q3wiBody (base+1) (base+2)) ∧ P[base+1]? = some pcClog4Body ∧
      P[base+2]? = some pcCeilBody :=
  ⟨by simpa [h2q3wiLib] using h 0 (by simp [h2q3wiLib]),
   by simpa [h2q3wiLib] using h 1 (by simp [h2q3wiLib]),
   by simpa [h2q3wiLib] using h 2 (by simp [h2q3wiLib])⟩

section Run

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One record store `M(v19+i) := e`, then `s`. -/
theorem h2q3wi_st {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T i bs : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h19 : L 19 = bs) (he : e.Gives lim ⟨L,μ⟩ z)
    (hre : OracleNativeExpressionReads ⟨L,μ⟩ r e) (hec : e.cost ≤ 5)
    (hw : ((bs+i : ℕ) : ℤ) ≤ lim.word) (hsp : bs+i < lim.space) (hT : 10 ≤ T)
    (h : IEnds lim P d s ⟨L,Function.update μ (bs+i) z⟩ (insert ((bs+i : ℕ) : ℤ) r) (T-10) Q) :
    IEnds lim P d (.store (v 19 +' k i) e ;; s) ⟨L,μ⟩ r T Q := by
  have hi : ((i : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  refine l2wp_store (l2wp_gA h19 hi hw) he hsp (rop (rv 19) (rk i)) hre
    (by simp only [Expr.cost] at *; omega) ?_
  exact h.mono (by simp only [Expr.cost] at *; omega) (fun _ _ h => h)

set_option maxHeartbeats 8000000 in
/-- The record `[fr+N+5, r₁, qw, rc, fr]` at `fr+N`. -/
theorem h2q3wi_stores_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {fr N r₁ qw rc : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (l2 : L 2 = fr) (l16 : L 16 = N) (l3 : L 3 = r₁)
    (l18 : L 18 = qw) (l5 : L 5 = rc) (hsp : fr+N+5 ≤ lim.space) :
    IEnds lim P d h2q3wiStores ⟨L,μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = ((fr+N : ℕ) : ℤ) ∧ (∀ z < fr+N, σ'.mem z = μ z) ∧
      Seg σ'.mem (fr+N) [((fr+N+5 : ℕ) : ℤ),(r₁ : ℤ),(qw : ℤ),(rc : ℤ),(fr : ℤ)] ∧
      oracleLightDenseSpan r' (fr+N) 5 ∧ r ⊆ r' := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wiStores
  have g19 : (v 2 +' v 16).Gives lim ⟨L,μ⟩ ((fr+N : ℕ) : ℤ) :=
    h2q3wi_g2 (σ := ⟨L,μ⟩) l2 l16 (hw _ (by omega))
  refine l2wp_set g19 (rop (rv 2) (rv 16)) (by simp [Expr.cost]) ?_
  set L1 : ℕ → ℤ := Function.update L 19 ((fr+N : ℕ) : ℤ) with hL1
  have k19 : L1 19 = ((fr+N : ℕ) : ℤ) := by simp [hL1]
  have k3 : L1 3 = r₁ := by simp [hL1,l3]
  have k18 : L1 18 = qw := by simp [hL1,l18]
  have k5 : L1 5 = rc := by simp [hL1,l5]
  have k2 : L1 2 = fr := by simp [hL1,l2]
  have h5w : ((5 : ℕ) : ℤ) ≤ lim.word := hw 5 (by omega)
  refine l2wp_store (gnat (gv 19) k19) (l2wp_gA k19 h5w (hw _ (by omega)))
    (by omega) (rv 19) (rop (rv 19) (rk 5)) (by simp [Expr.cost]) ?_
  refine h2q3wi_st (i := 1) k19 (gnat (gv 3) k3) (rv 3) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wi_st (i := 2) k19 (gnat (gv 18) k18) (rv 18) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wi_st (i := 3) k19 (gnat (gv 5) k5) (rv 5) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine h2q3wi_st (i := 4) k19 (gnat (gv 2) k2) (rv 2) (by simp [Expr.cost]) (hw _ (by omega))
    (by omega) (by norm_num) ?_
  refine IEnds.set (gnat (lim := lim) (gv 19) k19).1 (rv 19) (by simp [Expr.cost]) ?_
  rw [(gnat (lim := lim) (gv 19) k19).2]
  refine ⟨by simp,fun z hz => ?_,fun i hi' => ?_,fun i h0 h1 => ?_,fun z hz => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have : i < 5 := by simpa using hi'
    interval_cases i <;> simp [Function.update_apply]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 5 := by exact_mod_cast h1
    interval_cases j <;> simp
  · simp only [Set.mem_insert_iff]; tauto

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
# H2 / Q3, a2' words, ids: the run of `frontierH2Q3WT_ids`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The first three loads. -/
theorem h2q3wi_partA_iends {b r fr r₁ ctx rc : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (m1 : mem0 (r+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (m3 : mem0 (r+3) = rc)
    (lr1 : ((r+1 : ℕ) : ℤ) ∈ live) (lr3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) :
    IEnds lim P d h2q3wiA ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live 80 fun σ r' =>
      σ.loc 1 = r ∧ σ.loc 2 = fr ∧ σ.loc 3 = r₁ ∧ σ.loc 4 = ctx ∧ σ.loc 5 = rc ∧
      σ.mem = mem0 ∧ r' = live := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wiA
  refine l2wp_set (z := (r₁ : ℤ)) (l2wp_gM (by simp [frame]) (hw 1 (by omega)) (hw _ (by omega))
    (by omega) m1) (l2wp_rM (by simp [frame]) lr1) (by simp [Expr.cost]) ?_
  refine l2wp_set (z := (ctx : ℤ)) (l2wp_gM (by simp [Function.update_apply,frame])
    (hw 1 (by omega)) (hw _ (by omega)) (by omega) f1)
    (l2wp_rM (by simp [Function.update_apply,frame]) lr₁) (by simp [Expr.cost]) ?_
  refine IEnds.set (l2wp_gM (z := (rc : ℤ)) (by simp [Function.update_apply,frame]) (hw 3 (by omega))
    (hw _ (by omega)) (by omega) m3).1
    (l2wp_rM (by simp [Function.update_apply,frame]) lr3) (by simp [Expr.cost]) ?_
  rw [(l2wp_gM (z := (rc : ℤ)) (σ := ⟨Function.update (Function.update (frame [(b : ℤ),(r : ℤ),(fr : ℤ)]) 3 (r₁ : ℤ)) 4 (ctx : ℤ),mem0⟩) (i := 1) (c := 3) (a := r)
    (by simp [Function.update_apply,frame]) (hw 3 (by omega)) (hw _ (by omega)) (by omega) m3).2]
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl⟩ <;> simp [Function.update_apply,frame]

set_option maxHeartbeats 4000000 in
/-- The registers of the loops. -/
theorem h2q3wi_regs_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {rr T len qw : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (l1 : L 1 = rr) (l7 : L 7 = T) (l11 : L 11 = len)
    (m2 : μ (rr+2) = qw) (lq : ((rr+2 : ℕ) : ℤ) ∈ r) (hrr : rr+2 < lim.space)
    (hT : 2*T+1 ≤ lim.space) (hN : len*(2*T+1) ≤ lim.space) :
    IEnds lim P d h2q3wiRegs ⟨L,μ⟩ r 100 fun σ' r' =>
      σ'.loc 15 = ((2*T+1 : ℕ) : ℤ) ∧ σ'.loc 16 = ((len*(2*T+1) : ℕ) : ℤ) ∧
      σ'.loc 17 = ((T+T : ℕ) : ℤ) ∧ σ'.loc 18 = qw ∧ σ'.loc 22 = 0 ∧ σ'.mem = μ ∧ r' = r ∧
      ∀ y, y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 22 → σ'.loc y = L y := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wiRegs
  have T2 : T ≤ lim.space := by omega
  have l7' : (⟨L,μ⟩ : State).loc 7 = T := l7
  have g15 : ((v 7 *' k 2) +' k 1).Gives lim ⟨L,μ⟩ ((2*T+1 : ℕ) : ℤ) :=
    gnat (gadd (gmul (gv 7) (gk (hw 2 (by omega))) (by
        rw [l7']; rw [abs_of_nonneg (by positivity)]
        have := hw (T*2) (by omega); push_cast at this ⊢; linarith))
      (gk (hw 1 (by omega))) (by
        rw [l7']; rw [abs_of_nonneg (by positivity)]
        have := hw (2*T+1) hT; push_cast at this ⊢; linarith))
      (by rw [l7']; push_cast; ring)
  refine l2wp_set g15 (rop (rop (rv 7) (rk 2)) (rk 1)) (by simp [Expr.cost]) ?_
  set L1 := Function.update L 15 ((2*T+1 : ℕ) : ℤ) with hL1
  have k15 : L1 15 = ((2*T+1 : ℕ) : ℤ) := by simp [hL1]
  have k11 : L1 11 = len := by simp [hL1,l11]
  refine l2wp_set (z := ((len*(2*T+1) : ℕ) : ℤ)) (h2q3wi_gmul (σ := ⟨L1,μ⟩) k11 k15 (hw _ hN))
    (rop (rv 11) (rv 15)) (by simp [Expr.cost]) ?_
  set L2 := Function.update L1 16 ((len*(2*T+1) : ℕ) : ℤ) with hL2
  have k7 : L2 7 = T := by simp [hL2,hL1,l7]
  refine l2wp_set (z := ((T+T : ℕ) : ℤ)) (h2q3wi_g2 (σ := ⟨L2,μ⟩) k7 k7 (hw _ (by omega)))
    (rop (rv 7) (rv 7)) (by simp [Expr.cost]) ?_
  set L3 := Function.update L2 17 ((T+T : ℕ) : ℤ) with hL3
  have k1 : L3 1 = rr := by simp [hL3,hL2,hL1,l1]
  refine l2wp_set (z := (qw : ℤ)) (l2wp_gM (σ := ⟨L3,μ⟩) k1 (hw 2 (by omega)) (hw _ (by omega))
    (by omega) m2) (l2wp_rM k1 lq) (by simp [Expr.cost]) ?_
  refine IEnds.set (gk (lim := lim) (σ := ⟨Function.update L3 18 (qw : ℤ),μ⟩) (n := 0)
    (by omega)).1 (rk 0) (by simp [Expr.cost]) ?_
  rw [(gk (lim := lim) (σ := ⟨Function.update L3 18 (qw : ℤ),μ⟩) (n := 0) (by omega)).2]
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,fun y h15 h16 h17 h18 h22 => ?_⟩ <;>
    simp [Function.update_apply,hL3,hL2,hL1, *]

set_option maxHeartbeats 8000000 in
/-- The whole body. -/
theorem h2q3wi_run {pClog pCeil : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    {b r fr r₁ ctx rc qw : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ} {ℓ : ℕ → ℕ}
    (m1 : mem0 (r+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (m2 : mem0 (r+2) = qw) (m3 : mem0 (r+3) = rc)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (s0 : mem0 (rc+4) = (pcB x hp : ℤ))
    (lr1 : ((r+1 : ℕ) : ℤ) ∈ live) (lr2 : ((r+2 : ℕ) : ℤ) ∈ live) (lr3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (lc0 : ((ctx : ℕ) : ℤ) ∈ live)
    (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (l4 : ((rc+4 : ℕ) : ℤ) ∈ live)
    (hr : r+4 ≤ fr) (hctx : ctx+6 < lim.space) (hrc : rc+4 < lim.space) (hr₁ : r₁+1 < lim.space)
    (hfN : fr+x.len*runs x hp+5 ≤ lim.space) (hlen : 1 ≤ x.len)
    (hm : ∀ i < x.len*runs x hp*h2QSites x hp, mem0 (qw+i) = ℓ i)
    (hlv : ∀ i < x.len*runs x hp*h2QSites x hp, ((qw+i : ℕ) : ℤ) ∈ live)
    (hqf : qw+x.len*runs x hp*h2QSites x hp ≤ fr) (hd5 : ∀ i, ℓ i < 5)
    (hpow : ((5^h2QSites x hp : ℕ) : ℤ) ≤ lim.word) (h5 : (5 : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3wiBody pClog pCeil) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live
      (60*pcW x hp+50*x.n+x.len*runs x hp*(h2QSites x hp*40+100)+700) fun σ' r' =>
      σ'.loc 0 = ((fr+x.len*runs x hp : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧
      Seg σ'.mem (fr+x.len*runs x hp) [((fr+x.len*runs x hp+5 : ℕ) : ℤ),(r₁ : ℤ),(qw : ℤ),(rc : ℤ),
        (fr : ℤ)] ∧ oracleLightDenseSpan r' (fr+x.len*runs x hp) 5 ∧ live ⊆ r' ∧
      ∀ i < x.len*runs x hp, σ'.mem (fr+i) = ((h2q3wiId ℓ (h2QSites x hp) i : ℕ) : ℤ) ∧
        ((fr+i : ℕ) : ℤ) ∈ r' := by
  have hsW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  set N := x.len*runs x hp with hN
  have hRunsN : runs x hp ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hrun1 : runs x hp = 2*pcW x hp+1 := rfl
  have hN' : x.len*(2*pcW x hp+1) = N := rfl
  have hT : 2*pcW x hp+1 ≤ lim.space := by omega
  unfold h2q3wiBody
  refine IEnds.seq 80 (h2q3wi_partA_iends (b := b) (fr := fr) hsw m1 f1 m3 lr1 lr3 lr₁ (by omega)
    hr₁) ?_ (by omega)
  rintro σ1 r1 ⟨a1,a2,a3,a4,a5,a6,a7⟩
  subst r1
  refine IEnds.seq (60*pcW x hp+50*x.n+200)
    (h2q3wc_partB_iends hClog hCeil hn hs hFit hWord hD (σ := σ1) (ctx := ctx) (rec := rc) a4 a5
      (by rw [a6]; exact c0) (by rw [a6]; exact c5) (by rw [a6]; exact c6) (by rw [a6]; exact s0)
      lc0 lc5 lc6 l4 hctx hrc hsw) ?_ (by omega)
  rintro σ2 r2 ⟨b6,b7,b10,b11,bo,bm,brr⟩
  have hb : ∀ i, σ2.mem i = mem0 i := fun i => by rw [bm, a6]
  refine IEnds.seq 100 (h2q3wi_regs_iends (L := σ2.loc) (μ := σ2.mem) (rr := r) (T := pcW x hp)
    (len := x.len) (qw := qw) hsw ((bo 1 (by norm_num)).trans a1) b7 b11
    (by rw [hb]; exact m2) (brr lr2) (by omega) hT (by rw [hN'] ; omega)) ?_ (by omega)
  rintro σ3 r3 ⟨g15,g16,g17,g18,g22,gm,gr,go⟩
  subst gr
  have e3 : ∀ y, y < 6 → σ3.loc y = σ1.loc y := fun y hy => by
    rw [go y (by omega) (by omega) (by omega) (by omega) (by omega)]; exact bo y hy
  have hR : H2Q3IRegs σ3 (fr) (h2QSites x hp) qw N r₁ rc := by
    refine ⟨?_,?_,g18,?_,?_,?_⟩
    · rw [e3 2 (by omega)]; exact a2
    · rw [g17]
    · rw [g16]
    · rw [e3 3 (by omega)]; exact a3
    · rw [e3 5 (by omega)]; exact a5
  have hm3 : ∀ y < fr, σ3.mem y = mem0 y := fun y _ => by rw [gm, hb]
  refine IEnds.seq (N*(h2QSites x hp*40+100)+10) (h2q3wi_outer_iends (σ := σ3) (live := live) (r0 := r3)
    (mem0 := mem0) (ℓ := ℓ) hR g22 brr hm3 hm hlv hqf (by omega) hd5 hpow h5 hsw) ?_ (by omega)
  rintro σ4 r4 ⟨o1,o2,o3,o4⟩
  obtain ⟨q2,q17,q18,q16,q3,q5⟩ := o1
  refine (h2q3wi_stores_iends (L := σ4.loc) (μ := σ4.mem) (r := r4) (fr := fr) (N := N) (r₁ := r₁)
    (qw := qw) (rc := rc) hsw q2 q16 q3 q18 q5 (by omega)).mono (by omega) ?_
  rintro σ5 r5 ⟨p0,pk,pseg,pspan,psub⟩
  refine ⟨p0,fun z hz => ?_,pseg,pspan,o2.trans psub,fun i hi => ?_⟩
  · rw [pk z (by omega)]; exact o3 z hz
  · obtain ⟨u1,u2⟩ := o4 i hi
    exact ⟨by rw [pk _ (by omega)]; exact u1,psub u2⟩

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
# H2 / Q3, a2' words, ids: the stage `frontierH2Q3WT_ids`

`frontierH2Q3WT_ids_done : type_of% @frontierH2Q3WT_ids`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wiNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wiNeed_poly : PolyNeedN h2q3wiNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

theorem h2q3wi_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons a ps ih =>
    have hpos : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.prod_cons]
      exact Nat.le_mul_of_pos_right _ hpos
    | succ i =>
      simp only [List.getElem?_cons_succ, List.map_cons, List.prod_cons]
      exact (ih i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))

theorem h2q3wi_len_le {x : OracleInst} (hn : 0 < x.n) (hs : 1 ≤ x.s) : x.len ≤ x.n^3 := by
  have h1 : (x.n+x.s-1)/x.s ≤ x.n := by
    apply Nat.div_le_of_le_mul
    obtain ⟨a,ha⟩ : ∃ a, x.s = a+1 := ⟨x.s-1,by omega⟩
    obtain ⟨c,hc⟩ : ∃ c, x.n = c+1 := ⟨x.n-1,by omega⟩
    rw [ha,hc,show c+1+(a+1)-1 = c+a+1 by omega]
    linarith only [Nat.zero_le (a*c)]
  show (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n^3
  calc (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n*(x.n*x.n) := Nat.mul_le_mul_right _ h1
    _ = x.n^3 := by ring

theorem h2q3wi_len_ge {x : OracleInst} (hn : 0 < x.n) (hs : 1 ≤ x.s) : x.n ≤ x.len := by
  show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
  have h1 : 1 ≤ (x.n+x.s-1)/x.s := Nat.div_pos (by omega) (by omega)
  calc x.n ≤ 1*(x.n*x.n) := by rw [one_mul]; exact Nat.le_mul_self _
    _ ≤ _ := Nat.mul_le_mul_right _ h1

set_option maxHeartbeats 16000000 in
theorem h2q3wi_stage (ps : PlanStage) : Nonempty (H2QStage (H2Q3WWords ps) (H2Q3WIds ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wiLib
    entry := 0
    K := 23000*Cenv+1
    N := Nenv
    g := fun pars => 23000*l2LayEnv 2 pars+1
    need := h2q3wiNeed
    need_poly := h2q3wiNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hClog,hCeil⟩ := h2q3wiLib_get hInst
  obtain ⟨r₁,qw,rc,frc,hHead,hfrc,hCat,hQw⟩ := hPre
  have hCat' := hCat
  have hHead' := hHead
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead'
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  obtain ⟨r₁c,pl,pr,nGood,cat,mat,rkL,rkR,hHeadC,hNG,-⟩ := hCat'
  obtain ⟨frC,hSegC,hSpanC,hfC1,hfC2,-⟩ := hHeadC
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wiNeed] at this; omega
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hrfr' : r+4 ≤ fr := by simpa using hrfr
  have hrc9 : rc+9 ≤ frc := by simpa using hfC2
  have hsW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  -- sizes
  set N := x.len*runs x hp with hNdef
  have hlen1 : x.n ≤ x.len := h2q3wi_len_ge hn hs
  have hlen3 := h2q3wi_len_le hn hs
  have hrunsX : runs x hp ≤ 131073*x.n^2 := by
    have hTX : mid x hp+outer x hp < 2^pcW x hp := Nat.lt_two_pow_self
    have : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    show 2*(mid x hp+outer x hp)+1 ≤ _
    have : 2^pcW x hp ≤ 65536*x.n^2 := h2W
    have h' : mid x hp+outer x hp < 2^pcW x hp := hTX
    omega
  have hNle : N ≤ 131073*x.n^5 := by
    calc N = x.len*runs x hp := rfl
      _ ≤ x.n^3*(131073*x.n^2) := Nat.mul_le_mul hlen3 hrunsX
      _ = 131073*x.n^5 := by ring
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wi_get_le pars 0
  have hPB : N+5 ≤ polyBound 24 5 pars := by
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q at hQ
    have q5 : x.n^5 ≤ Q^5 := Nat.pow_le_pow_left (by omega) 5
    have q1 : x.n ≤ x.n^5 := Nat.le_self_pow (by norm_num) _
    have q0 : 1 ≤ x.n^5 := Nat.one_le_pow _ _ hn
    omega
  have hfN : fr+N+5 ≤ lim.space := by omega
  -- the input record
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = qw := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = rc := by simpa using hSeg 3 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lrr : ∀ i < 4, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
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
  have s0 : mem (rc+4) = (pcB x hp : ℤ) := by
    have e : (nGood : ℤ) = (pcB x hp : ℤ) := by rw [hNG]
    rw [← e]; simpa using hSegC 4 (by simp)
  have l4 : ((rc+4 : ℕ) : ℤ) ∈ live := by
    have := hSpanC 4 (by norm_num) (by norm_num); push_cast; simpa using this
  -- the letters
  obtain ⟨t1,t2,t3⟩ := hQw
  have t1' : qw+N*h2QSites x hp ≤ r := t1
  have hqf : qw+N*h2QSites x hp ≤ fr := by omega
  have hm : ∀ i < N*h2QSites x hp, mem (qw+i) = (h2q3wiL x hp source hn i : ℤ) := by
    intro i hi
    rw [t3 i hi]
    unfold h2q3wiL
    by_cases h : i/h2QSites x hp < x.len*runs x hp ∧ i%h2QSites x hp < h2QSites x hp
    · simp [h]
    · simp [h]
  have hlv : ∀ i < N*h2QSites x hp, ((qw+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := t2 i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have hpow : ((5^h2QSites x hp : ℕ) : ℤ) ≤ lim.word := by
    have := h2q3wi_pw x.n (pcW x hp) hn h2W
    have h2 : 5^h2QSites x hp ≤ (2*x.n)^132 := this
    have : ((5^h2QSites x hp : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast h2
    omega
  have h5 : (5 : ℤ) ≤ lim.word := by
    have : 2^132 ≤ (2*x.n)^132 := Nat.pow_le_pow_left (by omega) 132
    have h' : ((2^132 : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast this
    have : (5 : ℤ) ≤ ((2^132 : ℕ) : ℤ) := by norm_num
    omega
  have hlen : 1 ≤ x.len := by omega
  have hRun := h2q3wi_run (b := b) (r := r) (fr := fr) (r₁ := r₁) (ctx := ctx) (rc := rc) (qw := qw)
    (mem0 := mem) (live := live) (ℓ := h2q3wiL x hp source hn) (P := P) (d := d) hClog hCeil hn hs hFit
    hWord hD hsw m1 f1 m2 m3 c0 c5 c6 s0 (lrr 1 (by norm_num)) (lrr 2 (by norm_num))
    (lrr 3 (by norm_num)) lr₁ (by simpa using lc 0 (by norm_num)) (lc 5 (by norm_num))
    (lc 6 (by norm_num)) l4 hrfr' (by omega) (by omega) (by omega) hfN hlen
    (fun i hi => by rw [hm i hi]) hlv hqf (fun i => h2q3wiL_lt x hp source hn i) hpow h5
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,otab⟩ := hRun
  have hKeep : ∀ z < fr, σ'.mem z = mem z := okeep
  refine ⟨_,by simpa using hE,σ',t,live',fr+N,fr+N+5,?_,hExec,o0,by omega,by omega,?_,
    (by have h := oseg 0 (by simp); rw [Nat.add_zero] at h; exact h),
    (by have h := ospan 0 le_rfl (by norm_num); rw [add_zero] at h; exact_mod_cast h),okeep,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 23000*l2LayEnv 2 pars := by
      have := h2q3wi_clk x.n x.len (mid x hp) (pcW x hp) (Nat.log 2 x.n+mid x hp+1)
        (lowChannelCount (mid x hp)) hWM (by omega) hc hlen1
      rw [hEq]
      refine le_trans ht (le_trans (le_of_eq ?_) this)
      rfl
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 23000*l2LayEnv 2 pars ≤ (23000*Cenv+1)*(h2Env pars+1) := by
        have := Nat.mul_le_mul_left 23000 hb
        linarith only [this, Nat.zero_le (h2Env pars+1)]
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · show fr+N+5 ≤ fr+polyBound 24 5 pars
    omega
  · -- the postcondition
    have hRfr : r ≤ fr := by omega
    refine ⟨r₁,qw,rc,frc,fr,⟨fr₁,oseg,?_,by omega,by simp,
      hRed.frame (fun z hz => hKeep z (by omega)) osub⟩,by omega,
      hCat.frame (fun z hz => hKeep z (by omega)) osub,?_,?_⟩
    · intro i h0 h1; exact ospan i h0 (by simpa using h1)
    · refine ⟨by omega,h2q3_dense_mono osub t2,fun i hi => ?_⟩
      rw [hKeep _ (by omega)]; exact t3 i hi
    · refine ⟨fun i h0 h1 => ?_,by omega,fun z z' => ⟨by rw [(otab z.val z.isLt).1]; positivity,?_⟩⟩
      · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
        have := (otab j (by exact_mod_cast h1)).2; push_cast at this; exact this
      · rw [(otab z.val z.isLt).1,(otab z'.val z'.isLt).1,Nat.cast_inj]
        exact h2q3wi_id_iff x hp source hn z z'


/-- `frontierH2Q3WT_ids`, proved. -/
theorem frontierH2Q3WT_ids_done : stub_pi% @frontierH2Q3WT_ids.stmt := h2q3wi_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

private theorem h2q3wx_pos_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    (h2q3wPos x hp source hn q).1 < x.n*oracleUnitSide x.p ∧
      (h2q3wPos x hp source hn q).2 < x.n*oracleUnitSide x.p :=
  ⟨(finProdFinEquiv _).isLt, (finProdFinEquiv _).isLt⟩

private theorem h2q3wx_pair_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    h2q3wBandPair x hp source hn q < h2q3wBands x hp*h2q3wBands x hp := by
  have hW : 0 < h2q3wWidth x hp :=
    selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have hpad := selectorPhysicalBandCount_pad (N := x.n*oracleUnitSide x.p) hW
  obtain ⟨h1,h2⟩ := h2q3wx_pos_lt x hp source hn q
  have a1 : (h2q3wPos x hp source hn q).1/h2q3wWidth x hp < h2q3wBands x hp :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le h1 hpad.1)
  have a2 : (h2q3wPos x hp source hn q).2/h2q3wWidth x hp < h2q3wBands x hp :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le h2 hpad.1)
  unfold h2q3wBandPair
  nlinarith

private theorem h2q3wx_rank_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) (hq : q < x.len) :
    h2q3wPairRank x hp source hn (h2q3wBandPair x hp source hn q) <
      h2q3wPairRank x hp source hn (h2q3wBands x hp*h2q3wBands x hp) := by
  classical
  unfold h2q3wPairRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨h2q3wBandPair x hp source hn q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨h2q3wx_pair_lt x hp source hn q, q, hq, rfl⟩
    · simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
    exact ⟨lt_trans hc.1 (h2q3wx_pair_lt x hp source hn q), hc.2⟩

theorem h2q3wt_req_lt_done : stub_pi% @h2q3wt_req_lt.stmt := fun a b x _ hp source hn z hz => by
  have hc : 0 < h2q3wCols a b x hp := by unfold h2q3wCols; positivity
  have hr : 0 < runs x hp := by unfold runs; omega
  refine ⟨?_, Nat.mod_lt _ hc⟩
  have hq : z/runs x hp < x.len := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hz)
  have hk := h2q3wx_rank_lt x hp source hn _ hq
  have hseed : h2q3wSeed x hp z < walshNativeBlockCount x.n x.s*runs x hp := by
    unfold h2q3wSeed
    have h1 : z/runs x hp/(x.n*x.n) < walshNativeBlockCount x.n x.s :=
      Nat.div_lt_of_lt_mul (by
        have : x.len = walshNativeBlockCount x.n x.s*(x.n*x.n) := rfl
        rw [this] at hq; rw [mul_comm]; exact hq)
    have h2 : z%runs x hp < runs x hp := Nat.mod_lt _ hr
    have h3 : (z/runs x hp/(x.n*x.n)+1)*runs x hp ≤ walshNativeBlockCount x.n x.s*runs x hp :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  have hch : h2q3wSeed x hp z/h2q3wCols a b x hp < h2q3wChunks a b x hp := by
    unfold h2q3wChunks
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
    have := Nat.div_mul_le_self (h2q3wSeed x hp z) (h2q3wCols a b x hp)
    rw [Nat.add_mul, one_mul]
    omega
  unfold h2q3wReqF h2q3wTagCount
  calc _ < (h2q3wPairRank x hp source hn (h2q3wBandPair x hp source hn (z/runs x hp))+1) *
        h2q3wChunks a b x hp := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hk

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: `h2q3wt_obs_col_done`

Column consistency of the explicit tags and jobs. The observation depends on a request only
through its block `q / n^2`, its two bands and its run (`h2q3wyObs`); equal `(req, job)` give the
same seed, hence the same block and run, and (rank injectivity) the same band pair.
-/
set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

/-- The band source with the block `κ` in place of `index / n²`. -/
def h2q3wyBandG (x : OracleInst) [NeZero x.p] (κ : ℕ) (right : Bool) (μ : ℕ → ℤ)
    {k : ℕ} (good : Finset (WalshBandBlock (Nat.clog 4 (x.s*x.p)) k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    WalshBandTransform ℤ (Nat.clog 4 (x.s*x.p)) k :=
  fun Q normal a h => if hQ : Q ∈ good then
    (let decode : SelectorPhysicalSuffix good → Option (Fin x.n × Fin (oracleUnitSide x.p)) :=
      fun s => (selectorPhysicalBandDecode (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
        band (e s).val).map finProdFinEquiv.symm
    let blk : Finset ℕ := (Finset.range x.n).filter (fun j => κ*x.s ≤ j ∧ j < (κ+1)*x.s)
    let middle : FoldMiddle (Nat.clog 4 (x.s*x.p)) → Option (blk × ZMod x.p) :=
      decodeWalshAddress (walshMiddleRank (blockMajorMiddleRank x.n x.s κ))
        (walshMiddleLayout (Nat.clog 4 (x.s*x.p)))
    if right then
      fullFoldWalshRightOperand blk (oraclePackedRight x μ) x.p (oracleUnitSide x.p)
        (oracleUnitSide x.p) middle decode h (⟨Q,hQ⟩,normal,a)
    else
      fullFoldWalshLeftOperand blk (oraclePackedLeft x μ) x.p (oracleUnitSide x.p)
        middle decode h (⟨Q,hQ⟩,normal,a)) else 0

theorem h2q3wy_band_eq {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (i : ℕ) (right : Bool)
    (μ : ℕ → ℤ) {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x i hp).middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    (oracleUnitPackedLayout x i hp).physicalWalshBand right μ good e band =
      h2q3wyBandG x (i/(x.n*x.n)) right μ good e band := by
  funext Q normal a h
  unfold OraclePackedLayout.physicalWalshBand h2q3wyBandG
  split_ifs <;> first | rfl | (cases right <;> rfl) | (exfalso; tauto)

/-- The observation as a function of the block, the two bands and the run. -/
def h2q3wyObs {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (plan : Plan x hp)
    (bb : ℕ) (hbb : bb < plan.shiftsL.length*plan.shiftsR.length) (κ lb rb : ℕ) (ρ : ℤ) :
    (Fin (mid x hp+outer x hp+(mid x hp+outer x hp)) → Option (Bool × Bool)) → ℤ :=
  let good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  let order := selectorPhysicalSortedSuffixRank good
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (h2q3wyBandG x κ false source good order lb) (h2q3wyBandG x κ true source good order rb)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR
    (finProdFinEquiv.symm ⟨bb,hbb⟩).1 (finProdFinEquiv.symm ⟨bb,hbb⟩).2 ρ
  fun word => highWalshLeftDictionary operands.1 (word ∘ finSumFinEquiv) *
    highWalshRightDictionary operands.2 (word ∘ finSumFinEquiv)

theorem h2q3wy_obs_form {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : Plan x hp) (bb : ℕ) (hbb : bb < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (x.len*runs x hp)) :
    h2Q3DObs hn source plan bb hbb finSumFinEquiv z =
      h2q3wyObs hp source plan bb hbb ((finProdFinEquiv.symm z).1.val/(x.n*x.n))
        ((h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val).1/h2q3wWidth x hp)
        ((h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val).2/h2q3wWidth x hp)
        (((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) := by
  unfold h2Q3DObs OraclePackedLayout.h2AObserve
  simp only [h2q3wy_band_eq hp]
  rfl

theorem h2q3wy_obs_eq {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : Plan x hp) (bb : ℕ) (hbb : bb < plan.shiftsL.length*plan.shiftsR.length)
    (z z' : Fin (x.len*runs x hp))
    (hk : (finProdFinEquiv.symm z).1.val/(x.n*x.n) = (finProdFinEquiv.symm z').1.val/(x.n*x.n))
    (hl : (h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val).1/h2q3wWidth x hp =
      (h2q3wPos x hp source hn (finProdFinEquiv.symm z').1.val).1/h2q3wWidth x hp)
    (hr : (h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val).2/h2q3wWidth x hp =
      (h2q3wPos x hp source hn (finProdFinEquiv.symm z').1.val).2/h2q3wWidth x hp)
    (hrun : (finProdFinEquiv.symm z).2 = (finProdFinEquiv.symm z').2) :
    h2Q3DObs hn source plan bb hbb finSumFinEquiv z = h2Q3DObs hn source plan bb hbb finSumFinEquiv z' := by
  rw [h2q3wy_obs_form, h2q3wy_obs_form, hk, hl, hr, hrun]


theorem h2q3wy_divmod_inj {a b a' b' B : ℕ} (hb : b < B) (hb' : b' < B) (h : a*B+b = a'*B+b') :
    a = a' ∧ b = b' := by
  have hB : 0 < B := by omega
  have e1 : (a*B+b)/B = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (a'*B+b')/B = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb', Nat.zero_add]
  have e3 : (a*B+b)%B = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e4 : (a'*B+b')%B = b' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
  rw [h] at e1 e3
  exact ⟨e1.symm.trans e2, e3.symm.trans e4⟩

private theorem h2q3wy_pair_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    (h2q3wPos x hp source hn q).1/h2q3wWidth x hp < h2q3wBands x hp ∧
    (h2q3wPos x hp source hn q).2/h2q3wWidth x hp < h2q3wBands x hp := by
  have hW : 0 < h2q3wWidth x hp :=
    selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have hpad := selectorPhysicalBandCount_pad (N := x.n*oracleUnitSide x.p) hW
  have h1 := (finProdFinEquiv (m := x.n) (n := oracleUnitSide x.p)
    ((oracleUnitPackedLayout x q hp).positions source hn).1).isLt
  have h2 := (finProdFinEquiv (m := x.n) (n := oracleUnitSide x.p)
    ((oracleUnitPackedLayout x q hp).positions source hn).2).isLt
  exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le h1 hpad.1),
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le h2 hpad.1)⟩

theorem h2q3wy_pair_inj (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q q' : ℕ) (h : h2q3wBandPair x hp source hn q = h2q3wBandPair x hp source hn q') :
    (h2q3wPos x hp source hn q).1/h2q3wWidth x hp = (h2q3wPos x hp source hn q').1/h2q3wWidth x hp ∧
    (h2q3wPos x hp source hn q).2/h2q3wWidth x hp = (h2q3wPos x hp source hn q').2/h2q3wWidth x hp := by
  obtain ⟨a1,a2⟩ := h2q3wy_pair_lt x hp source hn q
  obtain ⟨b1,b2⟩ := h2q3wy_pair_lt x hp source hn q'
  unfold h2q3wBandPair at h
  exact h2q3wy_divmod_inj a2 b2 h

open Classical in
theorem h2q3wy_rank_inj (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) {c c' : ℕ} (hc : ∃ q < x.len, h2q3wBandPair x hp source hn q = c)
    (hc' : ∃ q < x.len, h2q3wBandPair x hp source hn q = c')
    (h : h2q3wPairRank x hp source hn c = h2q3wPairRank x hp source hn c') : c = c' := by
  have key : ∀ d d', (∃ q < x.len, h2q3wBandPair x hp source hn q = d) → d < d' →
      h2q3wPairRank x hp source hn d < h2q3wPairRank x hp source hn d' := by
    intro d d' hd hdd
    unfold h2q3wPairRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hdd, hd⟩
      · simp
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
      exact ⟨lt_trans he.1 hdd, he.2⟩
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h (ne_of_lt (key c c' hc hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (key c' c hc' hgt))

theorem h2q3wy_seed_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : ℕ)
    (hz : z < x.len*runs x hp) :
    h2q3wSeed x hp z < walshNativeBlockCount x.n x.s*runs x hp := by
  have hr : 0 < runs x hp := by unfold runs; omega
  have hq : z/runs x hp < x.len := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hz)
  unfold h2q3wSeed
  have h1 : z/runs x hp/(x.n*x.n) < walshNativeBlockCount x.n x.s :=
    Nat.div_lt_of_lt_mul (by
      have : x.len = walshNativeBlockCount x.n x.s*(x.n*x.n) := rfl
      rw [this] at hq; rw [mul_comm]; exact hq)
  have h2 : z%runs x hp < runs x hp := Nat.mod_lt _ hr
  have h3 : (z/runs x hp/(x.n*x.n)+1)*runs x hp ≤ walshNativeBlockCount x.n x.s*runs x hp :=
    Nat.mul_le_mul_right _ h1
  nlinarith

theorem h2q3wy_chunk_lt (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : ℕ)
    (hz : z < x.len*runs x hp) :
    h2q3wSeed x hp z/h2q3wCols a b x hp < h2q3wChunks a b x hp := by
  have hc : 0 < h2q3wCols a b x hp := by unfold h2q3wCols; positivity
  have hs := h2q3wy_seed_lt x hp z hz
  unfold h2q3wChunks
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
  have := Nat.div_mul_le_self (h2q3wSeed x hp z) (h2q3wCols a b x hp)
  rw [Nat.add_mul, one_mul]
  omega

theorem h2q3wy_obs_col (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (plan : Plan x hp) (bb : ℕ) (hbb : bb < plan.shiftsL.length*plan.shiftsR.length)
    (z z' : Fin (x.len*runs x hp)) (hr : h2q3wReqF a b x hp source hn z.val = h2q3wReqF a b x hp source hn z'.val)
    (hj : h2q3wJobF a b x hp z.val = h2q3wJobF a b x hp z'.val) :
    h2Q3DObs hn source plan bb hbb finSumFinEquiv z = h2Q3DObs hn source plan bb hbb finSumFinEquiv z' := by
  have hrun0 : 0 < runs x hp := by unfold runs; omega
  have hz1 := h2q3wy_chunk_lt a b x hp z.val z.isLt
  have hz2 := h2q3wy_chunk_lt a b x hp z'.val z'.isLt
  have hq1 : z.val/runs x hp < x.len :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.isLt (Nat.mul_comm _ _))
  have hq2 : z'.val/runs x hp < x.len :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z'.isLt (Nat.mul_comm _ _))
  unfold h2q3wReqF at hr
  unfold h2q3wJobF at hj
  obtain ⟨hrk, hsd⟩ := h2q3wy_divmod_inj hz1 hz2 hr
  have hseed : h2q3wSeed x hp z.val = h2q3wSeed x hp z'.val := by
    have e1 := Nat.div_add_mod (h2q3wSeed x hp z.val) (h2q3wCols a b x hp)
    have e2 := Nat.div_add_mod (h2q3wSeed x hp z'.val) (h2q3wCols a b x hp)
    rw [← e1, ← e2, hsd, hj]
  have hs1 : z.val%runs x hp < runs x hp := Nat.mod_lt _ hrun0
  have hs2 : z'.val%runs x hp < runs x hp := Nat.mod_lt _ hrun0
  obtain ⟨hκ, hρ⟩ := h2q3wy_divmod_inj hs1 hs2 hseed
  have hpair := h2q3wy_rank_inj x hp source hn ⟨_, hq1, rfl⟩ ⟨_, hq2, rfl⟩ hrk
  obtain ⟨hl, hrr⟩ := h2q3wy_pair_inj x hp source hn _ _ hpair
  have f1 : (finProdFinEquiv.symm z).1.val = z.val/runs x hp := by simp [finProdFinEquiv_symm_apply]
  have f2 : (finProdFinEquiv.symm z').1.val = z'.val/runs x hp := by simp [finProdFinEquiv_symm_apply]
  have f3 : (finProdFinEquiv.symm z).2 = (finProdFinEquiv.symm z').2 := by
    apply Fin.ext
    simp [finProdFinEquiv_symm_apply, hρ]
  refine h2q3wy_obs_eq hp source hn plan bb hbb z z' ?_ ?_ ?_ f3
  · rw [f1, f2]; exact hκ
  · rw [f1, f2]; exact hl
  · rw [f1, f2]; exact hrr


theorem h2q3wt_obs_col_done : stub_pi% @h2q3wt_obs_col.stmt := fun a b x _ hp source hn plan bb hbb z z' hr hj =>
  h2q3wy_obs_col a b x hp source hn plan bb hbb z z' hr hj

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: position dependence (for `h2q3w_tags_facts_done`)

The position of block `q` depends on `q mod n^2` only, hence so do the band pair and the query
word. Counting consequences: at most `n^2` band pairs occur, and the `(word, tag)` pairs are
parametrised by `(q mod n^2, s / cols)`.
-/
set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem h2q3wy_pos_mod (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    h2q3wPos x hp source hn q = h2q3wPos x hp source hn (q%(x.n*x.n)) := by
  have hr : oracleFoldRows x hn q = oracleFoldRows x hn (q%(x.n*x.n)) := by
    unfold oracleFoldRows oracleFoldPair
    simp only [Nat.mod_mod]
  unfold h2q3wPos OraclePackedLayout.positions
  simp only [hr]
  rfl

theorem h2q3wy_bandPair_mod (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (q : ℕ) :
    h2q3wBandPair x hp source hn q = h2q3wBandPair x hp source hn (q%(x.n*x.n)) := by
  unfold h2q3wBandPair
  rw [h2q3wy_pos_mod x hp source hn q]

theorem h2q3wy_query_pos (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (a b c : ℕ) (rq jb : Fin (x.len*runs x hp) → ℕ) (z z' : Fin (x.len*runs x hp))
    (h : h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val =
      h2q3wPos x hp source hn (finProdFinEquiv.symm z').1.val) :
    (h2q3wDict x hp source hn a b c rq jb).query z = (h2q3wDict x hp source hn a b c rq jb).query z' := by
  unfold H2ADict.query
  have e1 : (h2q3wDict x hp source hn a b c rq jb).QL z = (h2q3wDict x hp source hn a b c rq jb).QL z' := by
    show (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2ALeft (outer x hp) source hn =
      (oracleUnitPackedLayout x (finProdFinEquiv.symm z').1.val hp).h2ALeft (outer x hp) source hn
    unfold OraclePackedLayout.h2ALeft
    have := congrArg Prod.fst h
    unfold h2q3wPos at this
    simp only [] at this
    simp only [this]
    rfl
  have e2 : (h2q3wDict x hp source hn a b c rq jb).QR z = (h2q3wDict x hp source hn a b c rq jb).QR z' := by
    show (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).h2ARight (outer x hp) source hn =
      (oracleUnitPackedLayout x (finProdFinEquiv.symm z').1.val hp).h2ARight (outer x hp) source hn
    unfold OraclePackedLayout.h2ARight
    have := congrArg Prod.snd h
    unfold h2q3wPos at this
    simp only [] at this
    simp only [this]
    rfl
  rw [e1, e2]

open Classical in
theorem h2q3wy_rank_le_nn (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (c : ℕ) : h2q3wPairRank x hp source hn c ≤ x.n*x.n := by
  unfold h2q3wPairRank
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  calc _ ≤ ((Finset.range (x.n*x.n)).image (fun r => h2q3wBandPair x hp source hn r)).card := by
        apply Finset.card_le_card
        intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_range] at hc'
        obtain ⟨-, q, -, rfl⟩ := hc'
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨q%(x.n*x.n), Nat.mod_lt _ hnn, (h2q3wy_bandPair_mod x hp source hn q).symm⟩
    _ ≤ (Finset.range (x.n*x.n)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

theorem h2q3wy_tag_cols (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (hcJ : h2q3wCols a b x hp ≤ walshNativeBlockCount x.n x.s*runs x hp) :
    h2q3wChunks a b x hp*h2q3wCols a b x hp ≤ 2*(walshNativeBlockCount x.n x.s*runs x hp) := by
  have hc : 0 < h2q3wCols a b x hp := by unfold h2q3wCols; positivity
  have := Nat.div_mul_le_self (walshNativeBlockCount x.n x.s*runs x hp+h2q3wCols a b x hp-1)
    (h2q3wCols a b x hp)
  unfold h2q3wChunks
  omega

open Classical in
theorem h2q3wy_card_factor {α β γ : Type} [Fintype α] [DecidableEq β] [DecidableEq γ] (f : α → β) (g : α → γ)
    (h : ∀ z z', g z = g z' → f z = f z') :
    (Finset.univ.image f).card ≤ (Finset.univ.image g).card := by
  by_cases hne : Nonempty α
  · apply Finset.card_le_card_of_surjOn (fun w => f (Function.invFun g w))
    intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    obtain ⟨z, rfl⟩ := hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    refine ⟨g z, ⟨z, rfl⟩, ?_⟩
    exact h _ _ (Function.invFun_eq (f := g) ⟨z, rfl⟩)
  · rw [not_nonempty_iff] at hne
    simp [Finset.univ_eq_empty]

open Classical in
/-- The image of `(query, req)` is parametrised by `(q mod n², s / cols)`. -/
theorem h2q3wy_image_le (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (tags cols : ℕ) :
    ((Finset.univ : Finset (Fin (x.len*runs x hp))).image
      (fun z => ((h2q3wDict x hp source hn 0 tags cols
        (fun z => h2q3wReqF a b x hp source hn z.val) (fun z => h2q3wJobF a b x hp z.val)).query z,
        h2q3wReqF a b x hp source hn z.val))).card ≤ x.n*x.n*h2q3wChunks a b x hp := by
  set g : Fin (x.len*runs x hp) → ℕ × ℕ :=
    fun z => (z.val/runs x hp%(x.n*x.n), h2q3wSeed x hp z.val/h2q3wCols a b x hp) with hg
  set f := (fun z : Fin (x.len*runs x hp) => ((h2q3wDict x hp source hn 0 tags cols
        (fun z => h2q3wReqF a b x hp source hn z.val) (fun z => h2q3wJobF a b x hp z.val)).query z,
        h2q3wReqF a b x hp source hn z.val)) with hf
  have hfg : ∀ z z', g z = g z' → f z = f z' := by
    intro z z' h
    simp only [hg, Prod.mk.injEq] at h
    have hpos : h2q3wPos x hp source hn (finProdFinEquiv.symm z).1.val =
        h2q3wPos x hp source hn (finProdFinEquiv.symm z').1.val := by
      rw [h2q3wy_pos_mod x hp source hn, h2q3wy_pos_mod x hp source hn (finProdFinEquiv.symm z').1.val]
      have e1 : (finProdFinEquiv.symm z).1.val = z.val/runs x hp := by simp [finProdFinEquiv_symm_apply]
      have e2 : (finProdFinEquiv.symm z').1.val = z'.val/runs x hp := by simp [finProdFinEquiv_symm_apply]
      rw [e1, e2, h.1]
    simp only [hf, Prod.mk.injEq]
    refine ⟨h2q3wy_query_pos x hp source hn _ _ _ _ _ z z' hpos, ?_⟩
    unfold h2q3wReqF
    rw [h2q3wy_bandPair_mod x hp source hn (z.val/runs x hp),
      h2q3wy_bandPair_mod x hp source hn (z'.val/runs x hp), h.1, h.2]
  have hsub := h2q3wy_card_factor f g hfg
  refine hsub.trans ?_
  calc (Finset.univ.image g).card ≤ ((Finset.range (x.n*x.n)) ×ˢ (Finset.range (h2q3wChunks a b x hp))).card := by
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨z, rfl⟩ := hw
        simp only [Finset.mem_product, Finset.mem_range, hg]
        exact ⟨Nat.mod_lt _ (Nat.mul_pos hn hn), h2q3wy_chunk_lt a b x hp z.val z.isLt⟩
    _ = _ := by simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: helpers for `frontierH2Q3W_desc`

The descriptor stage stays one native part (L, about 700 lines). It writes the header
`[sites,1,siteTab,capTab,anchor,reqT,jobT,qw,wid]`. The site table is one row of `1`s and the cap
table is `[cap]`. The request, job, word and id tables are the tag stage's tables, used in place.
`e = Equiv.refl` and `eG = Equiv.equivPUnit`-style (`SG = Unit`). Its arithmetic:

| part | statement | size |
|---|---|---|
| `h2q3wd_cap` | math: the cap as a natural-number quotient. | S |
| `h2q3wd_anchor` | math: the anchor is the ceiling, as computed natively (a definitional unfolding). | S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (cap, math S) -/
def h2q3wd_cap.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_ :
    h2q3wCap x hp = 2*mid x hp*(10^17-8024864471460624)/10^17) :
    Prop := True


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3wd_cap_done : stub_pi% @h2q3wd_cap.stmt := fun x _ hp => by
  unfold h2q3wCap
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  push_cast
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
# H2 / Q3, a2' words, desc: the written cells and the descriptor `H2ADictNat`

`H2Q3WVOut` is what the native stage writes at `fr`: the header `[S,1,siteTab,capTab,anchor,reqT,
jobT,qw,wid]`, the cap table `[cap]` at `fr+9`, the site table (`S` ones) at `fr+10` and the
record `[fr',r₁,fr,tags,cols]` at `fr+10+S`. `h2q3wv_nat` turns it into `H2ADictNat` for the
dictionary `h2q3wDict` with the tag stage's tables.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The header, the cap and the site table. -/
def H2Q3WVHdr (μ : ℕ → ℤ) (r : Set ℤ) (fr S A cap qw wid reqT jobT : ℕ) : Prop :=
  Seg μ fr [(S : ℤ),1,((fr+10 : ℕ) : ℤ),((fr+9 : ℕ) : ℤ),(A : ℤ),(reqT : ℤ),(jobT : ℤ),(qw : ℤ),
    (wid : ℤ)] ∧
  μ (fr+9) = cap ∧ (∀ i < S, μ (fr+10+i) = 1) ∧ oracleLightDenseSpan r (fr : ℤ) ((S+10 : ℕ) : ℤ)

/-- The cells written by the descriptor stage. -/
def H2Q3WVOut (μ : ℕ → ℤ) (r : Set ℤ) (fr S A cap r₁ qw wid reqT jobT tags cols : ℕ) : Prop :=
  H2Q3WVHdr μ r fr S A cap qw wid reqT jobT ∧
  Seg μ (fr+10+S) [((fr+10+S+5 : ℕ) : ℤ),(r₁ : ℤ),(fr : ℤ),(tags : ℤ),(cols : ℤ)] ∧
  oracleLightDenseSpan r (fr : ℤ) ((S+15 : ℕ) : ℤ)

theorem h2q3wv_div (z i S : ℕ) (hi : i < S) : (z*S+i)/S = z ∧ (z*S+i)%S = i := by
  have hS : 0 < S := by omega
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem h2q3wv_idx {S N : ℕ} (z : Fin N) (i : Fin S) :
    z.val*S+i.val < N*S ∧ (z.val*S+i.val)/S = z.val ∧ (z.val*S+i.val)%S = i.val := by
  have hdm := h2q3wv_div z.val i.val S i.isLt
  refine ⟨?_,hdm.1,hdm.2⟩
  have : (z.val+1)*S ≤ N*S := Nat.mul_le_mul_right _ z.isLt
  nlinarith [i.isLt]

theorem h2q3wv_span {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r (a : ℤ) ((n : ℕ) : ℤ))
    {i : ℕ} (hi : i < n) : ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

theorem h2q3wv_span_of {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) ((n : ℕ) : ℤ) := by
  intro i h0 h1
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
  have := h j (by exact_mod_cast h1)
  push_cast at this; exact this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the descriptor `H2ADictNat` of the words dictionary
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The request table of the tag stage as a function. -/
def h2q3wvReq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem : ℕ → ℤ) (t : ℕ) :
    Fin (x.len*runs x hp) → ℕ := fun z => (mem (t+z.val)).toNat

set_option maxHeartbeats 4000000 in
theorem h2q3wv_nat (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (A cap tags cols r₁ qw wid reqT jobT fr r : ℕ) (mem mem' : ℕ → ℤ) (live live' : Set ℤ)
    (hkeep : ∀ z < fr, mem' z = mem z) (hsub : live ⊆ live') (hrfr : r ≤ fr)
    (hcap : cap = h2q3wCap x hp) (hAc : mid x hp + mid x hp - A = cap)
    (hOut : H2Q3WVOut mem' live' fr (h2QSites x hp) A cap r₁ qw wid reqT jobT tags cols)
    (hQw : ∀ a < x.len*runs x hp*h2QSites x hp, mem (qw+a) =
      if h : a/h2QSites x hp < x.len*runs x hp ∧ a%h2QSites x hp < h2QSites x hp then
        (h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
          ⟨a/h2QSites x hp,h.1⟩ ⟨a%h2QSites x hp,h.2⟩) : ℤ) else 0)
    (hQwS : oracleLightDenseSpan live (qw : ℤ) ((x.len*runs x hp*h2QSites x hp : ℕ) : ℤ))
    (hQwB : qw+x.len*runs x hp*h2QSites x hp ≤ r)
    (hWidS : oracleLightDenseSpan live (wid : ℤ) ((x.len*runs x hp : ℕ) : ℤ))
    (hWidB : wid+x.len*runs x hp ≤ r)
    (hWid : ∀ z z' : Fin (x.len*runs x hp), 0 ≤ mem (wid+z.val) ∧
      (mem (wid+z.val) = mem (wid+z'.val) ↔
        (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z =
          (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z'))
    (hReqS : oracleLightDenseSpan live (reqT : ℤ) ((x.len*runs x hp : ℕ) : ℤ))
    (hReqB : reqT+x.len*runs x hp ≤ r)
    (hJobS : oracleLightDenseSpan live (jobT : ℤ) ((x.len*runs x hp : ℕ) : ℤ))
    (hJobB : jobT+x.len*runs x hp ≤ r)
    (hBnd : ∀ z : Fin (x.len*runs x hp), 0 ≤ mem (reqT+z.val) ∧ mem (reqT+z.val) < tags ∧
      0 ≤ mem (jobT+z.val) ∧ mem (jobT+z.val) < cols) :
    H2ADictNat (h2q3wDict x hp source hn A tags cols (h2q3wvReq x hp mem reqT)
      (h2q3wvReq x hp mem jobT)) (Equiv.refl _) mem' live' fr (fr+10+h2QSites x hp) := by
  obtain ⟨⟨o1,o2,o3,-⟩,o4,o5⟩ := hOut
  have hN : h2QReqs x hp = x.len*runs x hp := rfl
  have hNS : h2QReqs x hp*h2QSites x hp = x.len*runs x hp*h2QSites x hp := rfl
  have hmono : ∀ {a n : ℕ}, oracleLightDenseSpan live (a : ℤ) ((n : ℕ) : ℤ) →
      oracleLightDenseSpan live' (a : ℤ) ((n : ℕ) : ℤ) := fun h i h0 h1 => hsub (h i h0 h1)
  have hsubs : ∀ k m : ℕ, k+m ≤ (h2QSites x hp+15) → oracleLightDenseSpan live' ((fr+k : ℕ) : ℤ) ((m : ℕ) : ℤ) := by
    intro k m hkm
    refine h2q3wv_span_of fun i hi => ?_
    have := h2q3wv_span o5 (i := k+i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hk : ∀ t n : ℕ, t+n ≤ r → ∀ i < n, mem' (t+i) = mem (t+i) := fun t n h i hi =>
    hkeep _ (by omega)
  have hqw : ∀ (z : Fin (x.len*runs x hp)) (i : Fin (h2QSites x hp)), mem' (qw+(z.val*(h2QSites x hp)+i.val)) =
      (h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query z i) : ℤ) := by
    intro z i
    obtain ⟨hlt,hd1,hd2⟩ := h2q3wv_idx z i
    rw [hkeep _ (by omega),hQw _ hlt,dif_pos ⟨by omega,by omega⟩]
    have e1 : (⟨(z.val*(h2QSites x hp)+i.val)/(h2QSites x hp),by omega⟩ : Fin (x.len*runs x hp)) = z := Fin.ext hd1
    have e2 : (⟨(z.val*(h2QSites x hp)+i.val)%(h2QSites x hp),by omega⟩ : Fin (h2QSites x hp)) = i := Fin.ext hd2
    rw [e1,e2]
  refine ⟨1,fr+10,fr+9,reqT,jobT,qw,wid,Equiv.ofUnique Unit (Fin 1),o1,?_,by omega,
    fun a b h => h,fun i => rfl,?_,?_,?_,?_,?_,by omega,?_,by omega,?_,by omega,?_,by omega,?_,
    by omega,?_,by omega,?_,by omega,?_⟩
  · simpa using hsubs 0 9 (by omega)
  · intro g i
    rw [Fin.val_eq_zero,Nat.zero_mul,Nat.add_zero]
    split_ifs with hh
    · exact o3 i.val i.isLt
    · exact absurd (Finset.mem_univ (α := Fin (h2QSites x hp)) i) hh
  · intro g
    rw [Fin.val_eq_zero,Nat.add_zero,o2,hcap]; rfl
  · intro z
    obtain ⟨b1,b2,b3,b4⟩ := hBnd z
    have e1 := hk reqT (x.len*runs x hp) hReqB z.val z.isLt
    have e2 := hk jobT (x.len*runs x hp) hJobB z.val z.isLt
    refine ⟨?_,?_,?_⟩
    · rw [e1]; show mem (reqT+z.val) = ((mem (reqT+z.val)).toNat : ℤ); omega
    · show (mem (reqT+z.val)).toNat < tags; omega
    · rw [e2]; show mem (jobT+z.val) = ((mem (jobT+z.val)).toNat : ℤ); omega
  · intro z i
    have := hqw z i
    rw [← Nat.add_assoc] at this
    exact this
  · intro z z'
    have := hWid z z'
    rw [hk wid (x.len*runs x hp) hWidB z.val z.isLt,hk wid (x.len*runs x hp) hWidB z'.val z'.isLt]
    exact this
  · rw [Nat.cast_one,one_mul]; exact hsubs 10 (h2QSites x hp) (by omega)
  · exact hsubs 9 1 (by omega)
  · exact hmono hReqS
  · exact hmono hJobS
  · exact hmono hWidS
  · have := hmono hQwS; push_cast at this ⊢; exact this
  · change ∀ b : Fin (h2QSites x hp) → Option (Bool × Bool),
      (Finset.univ.filter fun i => b i = none).card = 2*mid x hp - A →
      AlignedBaseWithinCaps (fun _ : Unit => (Finset.univ : Finset (Fin (h2QSites x hp))))
        (fun _ : Unit => h2q3wCap x hp) b
    intro b hb g
    have h1 : (Finset.univ.filter fun i => b i = none).card ≤ cap := by
      have : (Finset.univ.filter fun i => b i = none).card = mid x hp + mid x hp - A := by
        rw [show mid x hp + mid x hp = 2*mid x hp by omega]; exact hb
      omega
    rw [hcap] at h1
    exact h1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the postcondition of `frontierH2Q3W_desc`

`h2q3wv_post`: from the tag stage's postcondition, the cells written by the native stage
(`H2Q3WVOut`) and the volume hypothesis, the postcondition `H2Q3DWords`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The facts of the anchor of the descriptor. -/
theorem h2q3wv_anchor_facts (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) (A : ℕ)
    (hA : A = h2q3wAnchor 8024864471460624 (10^17) 0 x hp) :
    A ≤ selectorLowFullFoldCutoff (mid x hp) ∧ selectorLowFullFoldCutoff (mid x hp) ≤ A+1 ∧
      (h2q3wDict x hp source hn A tags cols req job).AnchorsCapped := by
  have hanc : A = (8024864471460624*(2*mid x hp)+10^17-1)/10^17 := by rw [hA]; simp only [h2q3wAnchor]
  refine ⟨hanc.trans_le (h2q3w_anchor_cutoff _),?_,?_⟩
  · rw [hanc]; exact h2q3w_cutoff_le _
  · refine h2q3w_capped_of_anchor x hp source hn tags cols req job _ ?_
    rw [hanc]; exact h2q3w_anchor_cap (mid x hp)

set_option maxHeartbeats 8000000 in
theorem h2q3wv_post (ps : PlanStage) (Q : H2MDictReq) (hC : H2Q3WCountHyp Q) (lim : Limits)
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem mem' : ℕ → ℤ)
    (live live' : Set ℤ) (r fr A : ℕ)
    (hA : A = h2q3wAnchor 8024864471460624 (10^17) 0 x hp)
    (hW4 : H2Q3WTags Q ps lim x hp hn source plan b hb mem live r fr)
    (hkeep : ∀ z < fr, mem' z = mem z) (hsub : live ⊆ live')
    (hOut : ∀ r₁ qw wid reqT jobT tags cols : ℕ,
      Seg mem r [(fr : ℤ),(r₁ : ℤ),(qw : ℤ),(wid : ℤ),(reqT : ℤ),(jobT : ℤ),(tags : ℤ),(cols : ℤ)] →
      H2Q3WVOut mem' live' fr (h2QSites x hp) A (h2q3wCap x hp) r₁ qw wid reqT jobT tags cols) :
    H2Q3DWords Q ps lim x hp hn source plan b hb mem' live' (fr+10+h2QSites x hp)
      (fr+10+h2QSites x hp+5) := by
  obtain ⟨r₁,qw,wid,reqT,jobT,tags,cols,hHead,hQwT,hWidS,hWidB,hWid,hReqS,hReqB,hJobS,hJobB,hBnd,
    hObs,hVol,hFacts⟩ := hW4
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hrfr' : r+8 ≤ fr := by simpa using hrfr
  have hO := hOut r₁ qw wid reqT jobT tags cols hSeg
  have hAc : mid x hp + mid x hp - A = h2q3wCap x hp := by
    rw [h2q3wd_cap_done x hp,hA]
    unfold h2q3wAnchor
    have e1 : (10:ℕ)^17 = 100000000000000000 := by norm_num
    rw [e1]
    have e2 : (mid x hp + mid x hp) * (100000000000000000 - 8024864471460624) / 100000000000000000
        = (mid x hp + mid x hp) * 91975135528539376 / 100000000000000000 := rfl
    omega
  have hNat := h2q3wv_nat x hp hn source A (h2q3wCap x hp) tags cols r₁ qw wid reqT jobT fr r mem mem'
    live live' hkeep hsub (by omega) rfl hAc hO hQwT.2.2 hQwT.2.1 hQwT.1 hWidS hWidB hWid hReqS hReqB
    hJobS hJobB hBnd
  obtain ⟨⟨o1,o2,o3,-⟩,o4,o5⟩ := hO
  obtain ⟨hcut1,hcut2,hcap⟩ := h2q3wv_anchor_facts x hp hn source tags cols (h2q3wvReq x hp mem reqT)
    (h2q3wvReq x hp mem jobT) A hA
  refine ⟨r₁,fr₁,fr,h2q3wDict x hp source hn A tags cols (h2q3wvReq x hp mem reqT)
    (h2q3wvReq x hp mem jobT),Equiv.refl _,o4,?_,by omega,by omega,?_,hNat,?_,?_,?_,?_⟩
  · intro i h0 h1
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have h := h2q3wv_span o5 (i := 10+(h2QSites x hp)+j) (by omega)
    rw [show fr+(10+(h2QSites x hp)+j) = fr+10+(h2QSites x hp)+j by omega] at h
    exact_mod_cast h
  · exact hRed.frame (fun z hz => hkeep z (by omega)) hsub
  · refine ⟨fun z => ⟨?_,?_⟩,hcut1,hcut2,hcap,fun q r' => ?_⟩
    · obtain ⟨b1,b2,b3,b4⟩ := hBnd z
      show (mem (reqT+z.val)).toNat < tags; omega
    · obtain ⟨b1,b2,b3,b4⟩ := hBnd z
      show (mem (jobT+z.val)).toNat < cols; omega
    · have e : (finProdFinEquiv.symm (finProdFinEquiv (q,r')) : Fin x.len × Fin (runs x hp)) = (q,r') :=
        Equiv.symm_apply_apply _ _
      refine ⟨?_,?_⟩
      · show (oracleUnitPackedLayout x (finProdFinEquiv.symm (finProdFinEquiv (q,r'))).1.val hp).h2ALeft
          (outer x hp) source hn = _
        rw [e]
      · show (oracleUnitPackedLayout x (finProdFinEquiv.symm (finProdFinEquiv (q,r'))).1.val hp).h2ARight
          (outer x hp) source hn = _
        rw [e]
  · intro z z' h1 h2
    obtain ⟨b1,b2,b3,b4⟩ := hBnd z
    obtain ⟨c1,c2,c3,c4⟩ := hBnd z'
    refine hObs z z' ?_ ?_
    · have : (mem (reqT+z.val)).toNat = (mem (reqT+z'.val)).toNat := h1
      omega
    · have : (mem (jobT+z.val)).toNat = (mem (jobT+z'.val)).toNat := h2
      omega
  · exact hVol
  · intro hreg
    have hF := hFacts hreg
    obtain ⟨f1,f2,f3,f4,f5,f6⟩ := hF
    refine ⟨f1,f2,f3,f4,?_,fun z => ?_⟩
    · exact hC x hp hn source tags cols (h2q3wvReq x hp mem reqT) (h2q3wvReq x hp mem jobT) hreg
        ⟨f1,f2,f3,f4,f5,f6⟩
    · obtain ⟨b1,b2,b3,b4⟩ := hBnd z
      show (mem (reqT+z.val)).toNat < tags; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the position odometer (pure model)

`lam : ℕ → ℕ` is the letter array (0 = masked, else `1..4`). `h2q3m2Pos lam i k` is the base-four
position of the ordinary letters in `[i, i+k)` (digit `h2q3m2Dig`, least significant first).
`h2q3m2PosInc` is the scan the machine runs: `4 → 1` and carry, `0` skipped, else advance `1→3→2→4`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

def h2q3m2Adv (l : ℕ) : ℕ := if l = 1 then 3 else if l = 3 then 2 else 4

def h2q3m2Pos (lam : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k+1 => if lam i = 0 then h2q3m2Pos lam (i+1) k else
      h2q3m2Dig (lam i) + 4 * h2q3m2Pos lam (i+1) k

def h2q3m2Ord (lam : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k+1 => (if lam i = 0 then 0 else 1) + h2q3m2Ord lam (i+1) k

def h2q3m2PosInc : (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ) × Bool
  | lam, _, 0 => (lam, true)
  | lam, i, k+1 =>
    if lam i = 0 then h2q3m2PosInc lam (i+1) k
    else if lam i = 4 then h2q3m2PosInc (Function.update lam i 1) (i+1) k
    else (Function.update lam i (h2q3m2Adv (lam i)), false)

theorem h2q3m2_pos_congr (lam lam' : ℕ → ℕ) : ∀ (k i : ℕ), (∀ j, i ≤ j → j < i+k → lam' j = lam j) →
    h2q3m2Pos lam' i k = h2q3m2Pos lam i k ∧ h2q3m2Ord lam' i k = h2q3m2Ord lam i k
  | 0, i, _ => ⟨rfl, rfl⟩
  | k+1, i, h => by
    have ih := h2q3m2_pos_congr lam lam' k (i+1) (fun j h1 h2 => h j (by omega) (by omega))
    have hi := h i le_rfl (by omega)
    simp [h2q3m2Pos, h2q3m2Ord, hi, ih.1, ih.2]


theorem h2q3m2_posInc_spec : ∀ (k i : ℕ) (lam : ℕ → ℕ), (∀ j, i ≤ j → j < i+k → lam j ≤ 4) →
    (∀ j, (j < i ∨ i+k ≤ j) → (h2q3m2PosInc lam i k).1 j = lam j) ∧
    (∀ j, i ≤ j → j < i+k → ((h2q3m2PosInc lam i k).1 j = 0 ↔ lam j = 0) ∧
      (h2q3m2PosInc lam i k).1 j ≤ 4) ∧
    ((h2q3m2PosInc lam i k).2 = false →
      h2q3m2Pos (h2q3m2PosInc lam i k).1 i k = h2q3m2Pos lam i k + 1) ∧
    ((h2q3m2PosInc lam i k).2 = true →
      h2q3m2Pos lam i k + 1 = 4^(h2q3m2Ord lam i k) ∧
      ∀ j, i ≤ j → j < i+k → lam j ≠ 0 → (h2q3m2PosInc lam i k).1 j = 1)
  | 0, i, lam, _ => by
    refine ⟨fun j _ => rfl, fun j h1 h2 => by omega, fun h => by simp [h2q3m2PosInc] at h, fun _ => ?_⟩
    exact ⟨by simp [h2q3m2Pos, h2q3m2Ord], fun j h1 h2 => by omega⟩
  | k+1, i, lam, h => by
    have hi := h i le_rfl (by omega)
    by_cases h0 : lam i = 0
    · have ih := h2q3m2_posInc_spec k (i+1) lam (fun j h1 h2 => h j (by omega) (by omega))
      have R : h2q3m2PosInc lam i (k+1) = h2q3m2PosInc lam (i+1) k := by
        simp only [h2q3m2PosInc, h0, ite_true]
      rw [R]
      obtain ⟨a, b, c, d⟩ := ih
      have e0 : (h2q3m2PosInc lam (i+1) k).1 i = lam i := a i (by omega)
      refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, fun hc => ?_, fun hc => ?_⟩
      · rcases hj with hj | hj
        · exact a j (by omega)
        · exact a j (by omega)
      · by_cases hji : j = i
        · rw [hji, e0]; simp [h0]
        · exact b j (by omega) (by omega)
      · have := c hc
        simp only [h2q3m2Pos, e0, h0, ite_true]; exact this
      · obtain ⟨d1, d2⟩ := d hc
        simp only [h2q3m2Pos, h2q3m2Ord, h0, ite_true, zero_add]
        refine ⟨d1, fun j h1 h2 hj => ?_⟩
        by_cases hji : j = i
        · exact absurd (hji ▸ h0) hj
        · exact d2 j (by omega) (by omega) hj
    · by_cases h4 : lam i = 4
      · have ih := h2q3m2_posInc_spec k (i+1) (Function.update lam i 1) (fun j h1 h2 => by
          rw [Function.update_of_ne (by omega)]; exact h j (by omega) (by omega))
        have R : h2q3m2PosInc lam i (k+1) = h2q3m2PosInc (Function.update lam i 1) (i+1) k := by
          rw [h2q3m2PosInc]; simp [h0, h4]
        rw [R]
        obtain ⟨a, b, c, d⟩ := ih
        have e1 : (h2q3m2PosInc (Function.update lam i 1) (i+1) k).1 i = 1 := by
          rw [a i (by omega)]; simp
        have cg := h2q3m2_pos_congr lam (Function.update lam i 1) k (i+1) (fun j h1 h2 => by
          rw [Function.update_of_ne (by omega)])
        refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, fun hc => ?_, fun hc => ?_⟩
        · rw [a j (by omega), Function.update_of_ne (by omega)]
        · by_cases hji : j = i
          · rw [hji, e1, h4]; simp
          · have := b j (by omega) (by omega)
            rw [Function.update_of_ne hji] at this; exact this
        · have := c hc
          have hp : h2q3m2Pos (h2q3m2PosInc (Function.update lam i 1) (i+1) k).1 i (k+1) =
              4 * h2q3m2Pos (h2q3m2PosInc (Function.update lam i 1) (i+1) k).1 (i+1) k := by
            simp [h2q3m2Pos, e1, h2q3m2Dig]
          have hP : h2q3m2Pos lam i (k+1) = 3 + 4 * h2q3m2Pos lam (i+1) k := by
            simp [h2q3m2Pos, h0, h4, h2q3m2Dig]
          rw [hp, this, cg.1, hP]; omega
        · obtain ⟨d1, d2⟩ := d hc
          rw [cg.1, cg.2] at d1
          refine ⟨?_, fun j h1 h2 hj => ?_⟩
          · have hP : h2q3m2Pos lam i (k+1) = 3 + 4 * h2q3m2Pos lam (i+1) k := by
              simp [h2q3m2Pos, h0, h4, h2q3m2Dig]
            have hO : h2q3m2Ord lam i (k+1) = 1 + h2q3m2Ord lam (i+1) k := by
              simp [h2q3m2Ord, h0]
            rw [hP, hO, pow_add, pow_one]; omega
          · by_cases hji : j = i
            · rw [hji, e1]
            · apply d2 j (by omega) (by omega)
              rw [Function.update_of_ne hji]; exact hj
      · have hl : lam i = 1 ∨ lam i = 2 ∨ lam i = 3 := by omega
        have R : h2q3m2PosInc lam i (k+1) = (Function.update lam i (h2q3m2Adv (lam i)), false) := by
          rw [h2q3m2PosInc]; simp [h0, h4]
        have hA : h2q3m2Adv (lam i) ≠ 0 := by unfold h2q3m2Adv; split_ifs <;> omega
        have hA4 : h2q3m2Adv (lam i) ≤ 4 := by unfold h2q3m2Adv; split_ifs <;> omega
        rw [R]
        refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, fun _ => ?_, fun hc => by simp at hc⟩
        · show Function.update lam i _ j = lam j
          rw [Function.update_of_ne (by omega)]
        · show (Function.update lam i _ j = 0 ↔ lam j = 0) ∧ Function.update lam i _ j ≤ 4
          by_cases hji : j = i
          · rw [hji]; simp [hA, h0, hA4]
          · rw [Function.update_of_ne hji]; exact ⟨Iff.rfl, h j h1 (by omega)⟩
        · show h2q3m2Pos (Function.update lam i _) i (k+1) = _
          have cg := h2q3m2_pos_congr lam (Function.update lam i (h2q3m2Adv (lam i))) k (i+1)
            (fun j h1 h2 => by rw [Function.update_of_ne (by omega)])
          simp only [h2q3m2Pos, hA, h0, Function.update_self, ite_false, cg.1]
          rcases hl with hl | hl | hl <;> simp [hl, h2q3m2Adv, h2q3m2Dig] <;> omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the mask-code odometer (pure model)

`h2q3m2Code lam i k` is the binary value of the mask bits `[lam j = 0]`, `j ∈ [i, i+k)`
(least significant first). `h2q3m2CodeInc` adds one: a masked site becomes ordinary (letter `1`) and
carries; an ordinary site becomes masked and stops. On `{0,1}`-valued arrays.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

def h2q3m2Code (lam : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k+1 => (if lam i = 0 then 1 else 0) + 2 * h2q3m2Code lam (i+1) k

def h2q3m2CodeInc : (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ) × Bool
  | lam, _, 0 => (lam, true)
  | lam, i, k+1 =>
    if lam i = 0 then h2q3m2CodeInc (Function.update lam i 1) (i+1) k
    else (Function.update lam i 0, false)

theorem h2q3m2_code_congr (lam lam' : ℕ → ℕ) : ∀ (k i : ℕ),
    (∀ j, i ≤ j → j < i+k → lam' j = lam j) → h2q3m2Code lam' i k = h2q3m2Code lam i k
  | 0, i, _ => rfl
  | k+1, i, h => by
    have ih := h2q3m2_code_congr lam lam' k (i+1) (fun j h1 h2 => h j (by omega) (by omega))
    simp [h2q3m2Code, h i le_rfl (by omega), ih]

theorem h2q3m2_code_lt (lam : ℕ → ℕ) : ∀ (k i : ℕ), h2q3m2Code lam i k < 2^k
  | 0, i => by simp [h2q3m2Code]
  | k+1, i => by
    have := h2q3m2_code_lt lam k (i+1)
    simp only [h2q3m2Code, pow_succ]; split_ifs <;> omega


theorem h2q3m2_codeInc_spec : ∀ (k i : ℕ) (lam : ℕ → ℕ), (∀ j, i ≤ j → j < i+k → lam j ≤ 1) →
    (∀ j, (j < i ∨ i+k ≤ j) → (h2q3m2CodeInc lam i k).1 j = lam j) ∧
    (∀ j, i ≤ j → j < i+k → (h2q3m2CodeInc lam i k).1 j ≤ 1) ∧
    ((h2q3m2CodeInc lam i k).2 = false →
      h2q3m2Code (h2q3m2CodeInc lam i k).1 i k = h2q3m2Code lam i k + 1) ∧
    ((h2q3m2CodeInc lam i k).2 = true → h2q3m2Code lam i k + 1 = 2^k)
  | 0, i, lam, _ => by
    refine ⟨fun j _ => rfl, fun j h1 h2 => by omega, fun h => by simp [h2q3m2CodeInc] at h, fun _ => ?_⟩
    simp [h2q3m2Code]
  | k+1, i, lam, h => by
    by_cases h0 : lam i = 0
    · have ih := h2q3m2_codeInc_spec k (i+1) (Function.update lam i 1) (fun j h1 h2 => by
        rw [Function.update_of_ne (by omega)]; exact h j (by omega) (by omega))
      have R : h2q3m2CodeInc lam i (k+1) = h2q3m2CodeInc (Function.update lam i 1) (i+1) k := by
        rw [h2q3m2CodeInc]; simp [h0]
      rw [R]
      obtain ⟨a, b, c, d⟩ := ih
      have cg := h2q3m2_code_congr lam (Function.update lam i 1) k (i+1) (fun j h1 h2 => by
        rw [Function.update_of_ne (by omega)])
      have e1 : (h2q3m2CodeInc (Function.update lam i 1) (i+1) k).1 i = 1 := by
        rw [a i (by omega)]; simp
      refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, fun hc => ?_, fun hc => ?_⟩
      · rw [a j (by omega), Function.update_of_ne (by omega)]
      · by_cases hji : j = i
        · rw [hji, e1]
        · have := b j (by omega) (by omega)
          exact this
      · have := c hc
        have hP : h2q3m2Code lam i (k+1) = 1 + 2 * h2q3m2Code lam (i+1) k := by
          simp [h2q3m2Code, h0]
        have hQ : h2q3m2Code (h2q3m2CodeInc (Function.update lam i 1) (i+1) k).1 i (k+1) =
            2 * h2q3m2Code (h2q3m2CodeInc (Function.update lam i 1) (i+1) k).1 (i+1) k := by
          simp [h2q3m2Code, e1]
        rw [hQ, this, cg, hP]; omega
      · have := d hc
        have hP : h2q3m2Code lam i (k+1) = 1 + 2 * h2q3m2Code lam (i+1) k := by
          simp [h2q3m2Code, h0]
        rw [cg] at this
        rw [hP, pow_succ]; omega
    · have R : h2q3m2CodeInc lam i (k+1) = (Function.update lam i 0, false) := by
        rw [h2q3m2CodeInc]; simp [h0]
      rw [R]
      refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, fun _ => ?_, fun hc => by simp at hc⟩
      · show Function.update lam i 0 j = lam j
        rw [Function.update_of_ne (by omega)]
      · show Function.update lam i 0 j ≤ 1
        by_cases hji : j = i
        · rw [hji]; simp
        · rw [Function.update_of_ne hji]; exact h j h1 (by omega)
      · show h2q3m2Code (Function.update lam i 0) i (k+1) = _
        have cg := h2q3m2_code_congr lam (Function.update lam i 0) k (i+1) (fun j h1 h2 => by
          rw [Function.update_of_ne (by omega)])
        simp [h2q3m2Code, h0, cg]; omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the Horner models as sums over sites
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3m2_card_shift (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ((Finset.range (t+1)).filter p).card =
      (if p 0 then 1 else 0) + ((Finset.range t).filter (fun s => p (s+1))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  omega

theorem h2q3m2_pos_sum_range (lam : ℕ → ℕ) : ∀ (k i : ℕ), h2q3m2Pos lam i k =
    ∑ t ∈ Finset.range k, if lam (i+t) = 0 then 0 else
      h2q3m2Dig (lam (i+t)) * 4^(((Finset.range t).filter (fun s => lam (i+s) ≠ 0)).card)
  | 0, i => by simp [h2q3m2Pos]
  | k+1, i => by
    rw [h2q3m2Pos, h2q3m2_pos_sum_range lam k (i+1), Finset.sum_range_succ']
    simp only [add_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one]
    have hc : ∀ t, ((Finset.range (t+1)).filter (fun s => lam (i+s) ≠ 0)).card =
        (if lam i ≠ 0 then 1 else 0) + ((Finset.range t).filter (fun s => lam (i+1+s) ≠ 0)).card := by
      intro t
      rw [h2q3m2_card_shift (fun s => lam (i+s) ≠ 0)]
      simp only [add_zero]
      congr 2
      ext s; simp [add_assoc, add_comm 1 s]
    by_cases h0 : lam i = 0
    · simp only [h0, ite_true, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hc t]; simp [h0, show i + (t+1) = i+1+t by omega]
    · simp only [h0, ite_false, ne_eq, not_false_eq_true, ite_true, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hc t]; simp [h0, show i + (t+1) = i+1+t by omega, pow_add, mul_assoc, mul_comm, mul_left_comm]

theorem h2q3m2_code_sum_range (lam : ℕ → ℕ) : ∀ (k i : ℕ), h2q3m2Code lam i k =
    ∑ t ∈ Finset.range k, if lam (i+t) = 0 then 2^t else 0
  | 0, i => by simp [h2q3m2Code]
  | k+1, i => by
    rw [h2q3m2Code, h2q3m2_code_sum_range lam k (i+1), Finset.sum_range_succ', Finset.mul_sum]
    simp only [add_zero, pow_zero]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [show i + (t+1) = i+1+t by omega, pow_succ, mul_comm]


/-! ## The letter array of a word -/

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

def h2q3m2LamOf (e : I ≃ Fin n) (β : I → Option (Bool × Bool)) : ℕ → ℕ :=
  fun j => if h : j < n then h2QLetter (β (e.symm ⟨j, h⟩)) else 0

theorem h2q3m2_lamOf_e (e : I ≃ Fin n) (β : I → Option (Bool × Bool)) (x : I) :
    h2q3m2LamOf e β (e x).val = h2QLetter (β x) := by
  simp [h2q3m2LamOf]

theorem h2q3m2_lamOf_ge (e : I ≃ Fin n) (β : I → Option (Bool × Bool)) (j : ℕ) (h : n ≤ j) :
    h2q3m2LamOf e β j = 0 := by
  simp [h2q3m2LamOf, show ¬ j < n by omega]

theorem h2q3m2_letter_zero (o : Option (Bool × Bool)) : h2QLetter o = 0 ↔ o = none := by
  cases o with
  | none => simp [h2QLetter]
  | some p => obtain ⟨a, b⟩ := p; cases a <;> cases b <;> simp [h2QLetter]

theorem h2q3m2_letter_le (o : Option (Bool × Bool)) : h2QLetter o ≤ 4 := by
  cases o with
  | none => simp [h2QLetter]
  | some p => obtain ⟨a, b⟩ := p; cases a <;> cases b <;> simp [h2QLetter]

theorem h2q3m2_lamOf_ne (e : I ≃ Fin n) (β : I → Option (Bool × Bool)) (x : I) :
    h2q3m2LamOf e β (e x).val ≠ 0 ↔ β x ≠ none := by
  rw [h2q3m2_lamOf_e]; exact not_congr (h2q3m2_letter_zero _)

theorem h2q3m2_card_lt (e : I ≃ Fin n) (he : StrictMono e) (x : I) :
    (Finset.univ.filter (· < x)).card = (e x).val := by
  have := h2q3m2_rank_card ({ e with map_rel_iff' := he.le_iff_le } : I ≃o Fin n) x
  exact this.symm

theorem h2q3m2_card_ord (e : I ≃ Fin n) (he : StrictMono e) (β : I → Option (Bool × Bool)) (x : I) :
    (Finset.univ.filter (fun x' => β x' ≠ none ∧ x' < x)).card =
      ((Finset.range (e x).val).filter (fun s => h2q3m2LamOf e β (0+s) ≠ 0)).card := by
  refine Finset.card_bij (fun x' _ => (e x').val) ?_ ?_ ?_
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    simp only [Finset.mem_filter, Finset.mem_range, zero_add]
    exact ⟨he hx'.2, (h2q3m2_lamOf_ne e β x').2 hx'.1⟩
  · intro a _ b _ h; exact e.injective (Fin.ext h)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hs
    have hn : s < n := lt_trans hs.1 (e x).isLt
    refine ⟨e.symm ⟨s, hn⟩, ?_, by simp⟩
    have h1 : e (e.symm ⟨s, hn⟩) = ⟨s, hn⟩ := e.apply_symm_apply _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, he.lt_iff_lt.mp (by rw [h1]; exact hs.1)⟩
    have := (h2q3m2_lamOf_ne e β (e.symm ⟨s, hn⟩)).1
    rw [h1] at this
    exact this hs.2

theorem h2q3m2_pos_eq (e : I ≃ Fin n) (he : StrictMono e) (β : I → Option (Bool × Bool)) :
    h2q3m2Pos (h2q3m2LamOf e β) 0 n =
      ∑ i ∈ Finset.univ.filter (fun i => β i ≠ none), h2q3m2Dig (h2QLetter (β i)) *
        4^((Finset.univ.filter (fun i' => β i' ≠ none ∧ i' < i)).card) := by
  rw [h2q3m2_pos_sum_range, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun t => if h2q3m2LamOf e β (0+t) = 0 then 0 else
      h2q3m2Dig (h2q3m2LamOf e β (0+t)) * 4^(((Finset.range t).filter
        (fun s => h2q3m2LamOf e β (0+s) ≠ 0)).card)) n]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (e (e.symm x)) = x := e.apply_symm_apply x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hco := h2q3m2_card_ord e he β y
  simp only [zero_add] at hco ⊢
  simp only [e.symm_apply_apply, h2q3m2_lamOf_e, hco]
  by_cases hb : β y = none
  · simp [hb, h2QLetter]
  · have : h2QLetter (β y) ≠ 0 := fun h => hb ((h2q3m2_letter_zero _).1 h)
    simp [hb, this]

theorem h2q3m2_code_eq (e : I ≃ Fin n) (he : StrictMono e) (β : I → Option (Bool × Bool)) :
    h2q3m2Code (h2q3m2LamOf e β) 0 n =
      ∑ i ∈ Finset.univ.filter (fun i => β i = none), 2^((Finset.univ.filter (· < i)).card) := by
  rw [h2q3m2_code_sum_range, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun t => if h2q3m2LamOf e β (0+t) = 0 then 2^t else 0) n]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [zero_add, e.symm_apply_apply, h2q3m2_lamOf_e, h2q3m2_card_lt e he]
  by_cases hb : β y = none
  · simp [hb, h2QLetter]
  · have : h2QLetter (β y) ≠ 0 := fun h => hb ((h2q3m2_letter_zero _).1 h)
    simp [hb, this]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): words from letter arrays; ranks of the odometer's states
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

/-- The letter `l ∈ 1..4` as an optional pair (inverse of `h2QLetter`), `0 ↦ none`. -/
def h2q3m2LetterOpt (l : ℕ) : Option (Bool × Bool) :=
  if l = 0 then none else some (decide ((l-1) % 2 = 1), decide ((l-1) / 2 = 1))

theorem h2q3m2_letter_opt (l : ℕ) (h : l ≤ 4) : h2QLetter (h2q3m2LetterOpt l) = l := by
  interval_cases l <;> simp [h2q3m2LetterOpt, h2QLetter]

def h2q3m2WordOf (e : I ≃ Fin n) (lam : ℕ → ℕ) : I → Option (Bool × Bool) :=
  fun x => h2q3m2LetterOpt (lam (e x).val)

theorem h2q3m2_lamOf_wordOf (e : I ≃ Fin n) (lam : ℕ → ℕ) (h4 : ∀ j, lam j ≤ 4)
    (hn : ∀ j, n ≤ j → lam j = 0) : h2q3m2LamOf e (h2q3m2WordOf e lam) = lam := by
  funext j
  by_cases hj : j < n
  · have := h2q3m2_lamOf_e e (h2q3m2WordOf e lam) (e.symm ⟨j, hj⟩)
    simp only [e.apply_symm_apply] at this
    rw [this]; simp only [h2q3m2WordOf, e.apply_symm_apply]
    exact h2q3m2_letter_opt _ (h4 _)
  · rw [h2q3m2_lamOf_ge e _ j (by omega), hn j (by omega)]

theorem h2q3m2_wordOf_none (e : I ≃ Fin n) (lam : ℕ → ℕ) (x : I) :
    h2q3m2WordOf e lam x = none ↔ lam (e x).val = 0 := by
  simp only [h2q3m2WordOf, h2q3m2LetterOpt]
  split_ifs with h <;> simp [h]

/-- Cap validity of a letter array (zero cells are the private sites). -/
def h2q3m2Val {G : Type*} (e : I ≃ Fin n) (sites : G → Finset I) (cap : G → ℕ) (lam : ℕ → ℕ) : Prop :=
  ∀ g, ((sites g).filter (fun x => lam (e x).val = 0)).card ≤ cap g

theorem h2q3m2_wordOf_caps {G : Type*} (e : I ≃ Fin n) (sites : G → Finset I) (cap : G → ℕ)
    (lam : ℕ → ℕ) : AlignedBaseWithinCaps sites cap (h2q3m2WordOf e lam) ↔ h2q3m2Val e sites cap lam := by
  unfold AlignedBaseWithinCaps h2q3m2Val
  simp only [h2q3m2_wordOf_none]

theorem h2q3m2_val_congr {G : Type*} (e : I ≃ Fin n) (sites : G → Finset I) (cap : G → ℕ)
    (lam lam' : ℕ → ℕ) (h : ∀ j, j < n → (lam' j = 0 ↔ lam j = 0)) :
    h2q3m2Val e sites cap lam' ↔ h2q3m2Val e sites cap lam := by
  unfold h2q3m2Val
  refine forall_congr' fun g => ?_
  have : (sites g).filter (fun x => lam' (e x).val = 0) = (sites g).filter (fun x => lam (e x).val = 0) :=
    Finset.filter_congr fun x _ => h _ (e x).isLt
  rw [this]

theorem h2q3m2_ord_eq (lam : ℕ → ℕ) : ∀ k i, h2q3m2Ord lam i k =
    ((Finset.range k).filter (fun t => lam (i+t) ≠ 0)).card
  | 0, i => by simp [h2q3m2Ord]
  | k+1, i => by
    rw [h2q3m2Ord, h2q3m2_ord_eq lam k (i+1), h2q3m2_card_shift (fun t => lam (i+t) ≠ 0)]
    have hf : (Finset.range k).filter (fun s => lam (i+(s+1)) ≠ 0) =
        (Finset.range k).filter (fun s => lam (i+1+s) ≠ 0) :=
      Finset.filter_congr fun s _ => by rw [show i+(s+1) = i+1+s by omega]
    rw [hf]
    simp only [add_zero]
    split_ifs <;> omega

theorem h2q3m2_ord_card (e : I ≃ Fin n) (he : StrictMono e) (β : I → Option (Bool × Bool)) :
    h2q3m2Ord (h2q3m2LamOf e β) 0 n = Fintype.card I - (alignedBasePrivateSites β).card := by
  rw [h2q3m2_ord_eq]
  have hc : Fintype.card I = n := by simpa using Fintype.card_congr e
  have : ((Finset.range n).filter (fun t => h2q3m2LamOf e β (0+t) ≠ 0)).card =
      (Finset.univ.filter (fun x => β x ≠ none)).card := by
    symm
    refine Finset.card_bij (fun x _ => (e x).val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_range, zero_add]
      exact ⟨(e x).isLt, (h2q3m2_lamOf_ne e β x).2 hx⟩
    · intro a _ b _ h; exact e.injective (Fin.ext h)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hs
      refine ⟨e.symm ⟨s, hs.1⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (h2q3m2_lamOf_ne e β (e.symm ⟨s, hs.1⟩)).1
      simp only [e.apply_symm_apply] at this
      exact this hs.2
  rw [this]
  have h2 : (Finset.univ.filter (fun x => β x = none)).card +
      (Finset.univ.filter (fun x => β x ≠ none)).card = Fintype.card I := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (fun x => β x = none)
    simpa [Finset.card_univ] using this
  have h3 : (alignedBasePrivateSites β) = Finset.univ.filter (fun x => β x = none) := rfl
  rw [h3]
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
# H2 / Q3, marg `bases` (M2): ranks of the odometer's states
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

variable {I G : Type*} [Fintype I] [LinearOrder I] {n : ℕ} (sites : G → Finset I) (cap : G → ℕ)
  [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]

/-- The block size of mask code `c` (`0` beyond the codes). -/
def h2q3m2Sz (c : ℕ) : ℕ :=
  if h : c < 2^(Fintype.card I) then alignedMaskBlockSize sites cap ⟨c, h⟩ else 0

theorem h2q3m2_code_lam (e : I ≃ Fin n) (he : StrictMono e) (β : I → Option (Bool × Bool)) :
    (alignedMaskCode (alignedBasePrivateSites β)).val = h2q3m2Code (h2q3m2LamOf e β) 0 n := by
  rw [h2q3m2_code_val, h2q3m2_code_eq e he]

theorem h2q3m2_rank_lam (e : I ≃ Fin n) (he : StrictMono e)
    (β : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val =
      ∑ c ∈ Finset.range (h2q3m2Code (h2q3m2LamOf e β.val) 0 n), h2q3m2Sz sites cap c +
        h2q3m2Pos (h2q3m2LamOf e β.val) 0 n := by
  rw [h2q3m2_rank_formula, h2q3m2_pos_eq e he, ← h2q3m2_code_lam e he]
  congr 1
  set K := (alignedMaskCode (alignedBasePrivateSites β.val)).val with hK
  have hKN : K < 2^(Fintype.card I) := (alignedMaskCode (alignedBasePrivateSites β.val)).isLt
  rw [Finset.sum_filter]
  calc _ = ∑ c' : Fin (2^(Fintype.card I)), (fun c => if c < K then h2q3m2Sz sites cap c else 0) c'.val := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [Fin.lt_def, h2q3m2Sz, dif_pos c'.isLt]; rfl
      _ = ∑ c ∈ Finset.range (2^(Fintype.card I)), (if c < K then h2q3m2Sz sites cap c else 0) :=
        Fin.sum_univ_eq_sum_range (fun c => if c < K then h2q3m2Sz sites cap c else 0) _
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- A letter array (letters `≤ 4`, zero beyond `n`). -/
def h2q3m2Arr (n : ℕ) (lam : ℕ → ℕ) : Prop := (∀ j, lam j ≤ 4) ∧ ∀ j, n ≤ j → lam j = 0

open Classical in
theorem h2q3m2_sz_code (e : I ≃ Fin n) (he : StrictMono e) (lam : ℕ → ℕ) (h : h2q3m2Arr n lam) :
    h2q3m2Sz sites cap (h2q3m2Code lam 0 n) =
      if h2q3m2Val e sites cap lam then 4^(h2q3m2Ord lam 0 n) else 0 := by
  have hl := h2q3m2_lamOf_wordOf e lam h.1 h.2
  have hc := h2q3m2_code_lam e he (h2q3m2WordOf e lam)
  rw [hl] at hc
  have hlt := (alignedMaskCode (alignedBasePrivateSites (h2q3m2WordOf e lam))).isLt
  have hord := h2q3m2_ord_card e he (h2q3m2WordOf e lam)
  rw [hl] at hord
  have hfin : (⟨h2q3m2Code lam 0 n, by rw [← hc]; exact hlt⟩ : Fin (2^(Fintype.card I))) =
      alignedMaskCode (alignedBasePrivateSites (h2q3m2WordOf e lam)) := Fin.ext hc.symm
  rw [h2q3m2Sz, dif_pos (by rw [← hc]; exact hlt), hfin]
  unfold alignedMaskBlockSize
  simp only [Equiv.symm_apply_apply]
  have hV : (∀ group, ((sites group).filter (· ∈ alignedBasePrivateSites (h2q3m2WordOf e lam))).card ≤
      cap group) ↔ h2q3m2Val e sites cap lam := by
    unfold h2q3m2Val
    refine forall_congr' fun g => ?_
    have : (sites g).filter (· ∈ alignedBasePrivateSites (h2q3m2WordOf e lam)) =
        (sites g).filter (fun x => lam (e x).val = 0) :=
      Finset.filter_congr fun x _ => by simp [alignedBasePrivateSites, h2q3m2_wordOf_none]
    rw [this]
  by_cases hv : h2q3m2Val e sites cap lam
  · rw [if_pos (hV.2 hv), if_pos hv, hord]
  · rw [if_neg (fun h' => hv (hV.1 h')), if_neg hv]

theorem h2q3m2_rank_of_lam (e : I ≃ Fin n) (he : StrictMono e) (lam : ℕ → ℕ) (h : h2q3m2Arr n lam)
    (hv : h2q3m2Val e sites cap lam) :
    ∃ β : {base // AlignedBaseWithinCaps sites cap base}, h2q3m2LamOf e β.val = lam ∧
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val =
        ∑ c ∈ Finset.range (h2q3m2Code lam 0 n), h2q3m2Sz sites cap c + h2q3m2Pos lam 0 n := by
  refine ⟨⟨h2q3m2WordOf e lam, (h2q3m2_wordOf_caps e sites cap lam).2 hv⟩,
    h2q3m2_lamOf_wordOf e lam h.1 h.2, ?_⟩
  rw [h2q3m2_rank_lam sites cap e he, h2q3m2_lamOf_wordOf e lam h.1 h.2]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): skipping invalid mask codes (pure model)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- Increment the mask code until the validity test `V` holds, with fuel; `(lam, true)` when found. -/
def h2q3m2Search (n : ℕ) (V : (ℕ → ℕ) → Bool) : ℕ → (ℕ → ℕ) → (ℕ → ℕ) × Bool
  | 0, lam => (lam, false)
  | f+1, lam =>
    if (h2q3m2CodeInc lam 0 n).2 then ((h2q3m2CodeInc lam 0 n).1, false)
    else if V (h2q3m2CodeInc lam 0 n).1 then ((h2q3m2CodeInc lam 0 n).1, true)
    else h2q3m2Search n V f (h2q3m2CodeInc lam 0 n).1

theorem h2q3m2_search_spec (n : ℕ) (V : (ℕ → ℕ) → Bool) (Vc : ℕ → Prop)
    (hV : ∀ lam, (∀ j, j < n → lam j ≤ 1) → (∀ j, n ≤ j → lam j = 0) → (V lam = true ↔ Vc (h2q3m2Code lam 0 n))) (c'' : ℕ)
    (hc'' : c'' < 2^n) (hVc : Vc c'') :
    ∀ (f : ℕ) (lam : ℕ → ℕ) (c : ℕ), (∀ j, j < n → lam j ≤ 1) → (∀ j, n ≤ j → lam j = 0) →
      h2q3m2Code lam 0 n = c → c < c'' →
      (∀ c', c < c' → c' < c'' → ¬ Vc c') → c'' - c ≤ f →
      ∃ lam'', h2q3m2Search n V f lam = (lam'', true) ∧ h2q3m2Code lam'' 0 n = c'' ∧
        (∀ j, j < n → lam'' j ≤ 1) ∧ ∀ j, n ≤ j → lam'' j = lam j
  | 0, lam, c, _, _, _, hlt, _, hf => by omega
  | f+1, lam, c, hl, hz, hc, hlt, hnone, hf => by
    obtain ⟨a, b, c1, d⟩ := h2q3m2_codeInc_spec n 0 lam (fun j _ h2 => hl j (by omega))
    have hnc : (h2q3m2CodeInc lam 0 n).2 = false := by
      by_contra hh
      have := d (by simpa using hh)
      have := h2q3m2_code_lt lam n 0
      omega
    have hc1 := c1 hnc
    rw [hc] at hc1
    have hl1 : ∀ j, j < n → (h2q3m2CodeInc lam 0 n).1 j ≤ 1 := fun j hj => b j (by omega) (by omega)
    have hz1 : ∀ j, n ≤ j → (h2q3m2CodeInc lam 0 n).1 j = 0 := fun j hj => by
      rw [a j (Or.inr (by omega))]; exact hz j hj
    have hVt := hV _ hl1 hz1
    rw [hc1] at hVt
    simp only [h2q3m2Search, hnc, Bool.false_eq_true, if_false]
    by_cases hcc : c + 1 = c''
    · have : V (h2q3m2CodeInc lam 0 n).1 = true := hVt.2 (hcc ▸ hVc)
      simp only [this, if_true]
      exact ⟨_, rfl, hc1.trans hcc, hl1, fun j hj => a j (Or.inr (by omega))⟩
    · have hnv : ¬ V (h2q3m2CodeInc lam 0 n).1 = true := fun h => hnone (c+1) (by omega) (by omega) (hVt.1 h)
      simp only [hnv, if_false]
      obtain ⟨l2, h1, h2, h3, h4⟩ := h2q3m2_search_spec n V Vc hV c'' hc'' hVc f
        (h2q3m2CodeInc lam 0 n).1 (c+1) hl1 hz1 hc1 (by omega)
        (fun c' h1 h2 => hnone c' (by omega) h2) (by omega)
      exact ⟨l2, h1, h2, h3, fun j hj => (h4 j hj).trans (a j (Or.inr (by omega)))⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the odometer's successor is the next rank
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3m2_code_zero_congr (lam lam' : ℕ → ℕ) (n : ℕ) (h : ∀ j, j < n → (lam' j = 0 ↔ lam j = 0)) :
    h2q3m2Code lam' 0 n = h2q3m2Code lam 0 n := by
  rw [h2q3m2_code_sum_range, h2q3m2_code_sum_range]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := h t (Finset.mem_range.mp ht)
  simp only [zero_add]
  by_cases h0 : lam t = 0
  · simp [h0, this.2 h0]
  · have : ¬ lam' t = 0 := fun h' => h0 (this.1 h')
    simp [h0, this]

theorem h2q3m2_pos_ones (lam : ℕ → ℕ) : ∀ k i, (∀ j, i ≤ j → j < i+k → lam j ≠ 0 → lam j = 1) →
    h2q3m2Pos lam i k = 0
  | 0, i, _ => rfl
  | k+1, i, h => by
    have ih := h2q3m2_pos_ones lam k (i+1) (fun j h1 h2 => h j (by omega) (by omega))
    simp only [h2q3m2Pos, ih]
    by_cases h0 : lam i = 0
    · simp [h0]
    · simp [h0, h i le_rfl (by omega) h0, h2q3m2Dig]

variable {I G : Type*} [Fintype I] [LinearOrder I] {n : ℕ} (sites : G → Finset I) (cap : G → ℕ)
  [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]

theorem h2q3m2_arr_base (e : I ≃ Fin n) (β : I → Option (Bool × Bool)) :
    h2q3m2Arr n (h2q3m2LamOf e β) := by
  refine ⟨fun j => ?_, fun j hj => h2q3m2_lamOf_ge e β j hj⟩
  by_cases hj : j < n
  · have := h2q3m2_lamOf_e e β (e.symm ⟨j, hj⟩)
    simp only [e.apply_symm_apply] at this
    rw [this]; exact h2q3m2_letter_le _
  · rw [h2q3m2_lamOf_ge e β j (by omega)]; omega

theorem h2q3m2_val_base (e : I ≃ Fin n) (β : {base // AlignedBaseWithinCaps sites cap base}) :
    h2q3m2Val e sites cap (h2q3m2LamOf e β.val) := by
  intro g
  have := β.property g
  have h : (sites g).filter (fun x => h2q3m2LamOf e β.val (e x).val = 0) =
      (sites g).filter (fun i => β.val i = none) :=
    Finset.filter_congr fun x _ => by rw [h2q3m2_lamOf_e]; exact h2q3m2_letter_zero _
  rw [h]; exact this

open Classical in
/-- One odometer step: position increment, and on carry the search for the next valid mask code. -/
def h2q3m2Next (e : I ≃ Fin n) (lam : ℕ → ℕ) : (ℕ → ℕ) × Bool :=
  if (h2q3m2PosInc lam 0 n).2 then
    h2q3m2Search n (fun l => decide (h2q3m2Val e sites cap l)) (2^n) (h2q3m2PosInc lam 0 n).1
  else ((h2q3m2PosInc lam 0 n).1, true)

theorem h2q3m2_count_eq :
    ∑ code : Fin (2^(Fintype.card I)), alignedMaskBlockSize sites cap code =
      ∑ c ∈ Finset.range (2^(Fintype.card I)), h2q3m2Sz sites cap c := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => h2q3m2Sz sites cap c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [h2q3m2Sz, dif_pos c.isLt]

theorem h2q3m2_next_nocarry (e : I ≃ Fin n) (he : StrictMono e)
    (β : {base // AlignedBaseWithinCaps sites cap base})
    (hcar : (h2q3m2PosInc (h2q3m2LamOf e β.val) 0 n).2 = false) :
    ∃ β' : {base // AlignedBaseWithinCaps sites cap base},
      h2q3m2Next sites cap e (h2q3m2LamOf e β.val) = (h2q3m2LamOf e β'.val, true) ∧
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β').val =
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 := by
  generalize hlam : h2q3m2LamOf e β.val = lam at *
  have harr := hlam ▸ h2q3m2_arr_base e β.val
  have hvb := hlam ▸ h2q3m2_val_base sites cap e β
  have hrl := hlam ▸ h2q3m2_rank_lam sites cap e he β
  obtain ⟨a, b, c, d⟩ := h2q3m2_posInc_spec n 0 lam (fun j _ _ => harr.1 j)
  have harr1 : h2q3m2Arr n (h2q3m2PosInc lam 0 n).1 := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j < n
      · exact (b j (by omega) (by omega)).2
      · rw [a j (Or.inr (by omega))]; exact harr.1 j
    · rw [a j (Or.inr (by omega))]; exact harr.2 j hj
  have hv1 : h2q3m2Val e sites cap (h2q3m2PosInc lam 0 n).1 :=
    (h2q3m2_val_congr e sites cap lam _ (fun j hj => (b j (by omega) (by omega)).1)).2
      hvb
  obtain ⟨β', hl, hrk⟩ := h2q3m2_rank_of_lam sites cap e he _ harr1 hv1
  refine ⟨β', ?_, ?_⟩
  · rw [hl]; simp [h2q3m2Next, hcar]
  · rw [hrk, hrl,
      h2q3m2_code_zero_congr lam _ n (fun j hj => (b j (by omega) (by omega)).1), c hcar]
    omega

open Classical in
theorem h2q3m2_next_carry (e : I ≃ Fin n) (he : StrictMono e) (hn : Fintype.card I = n)
    (β : {base // AlignedBaseWithinCaps sites cap base})
    (hcar : (h2q3m2PosInc (h2q3m2LamOf e β.val) 0 n).2 = true)
    (hr : (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 <
      ∑ code : Fin (2^(Fintype.card I)), alignedMaskBlockSize sites cap code) :
    ∃ β' : {base // AlignedBaseWithinCaps sites cap base},
      h2q3m2Next sites cap e (h2q3m2LamOf e β.val) = (h2q3m2LamOf e β'.val, true) ∧
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β').val =
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 := by
  generalize hlam : h2q3m2LamOf e β.val = lam at *
  have harr := hlam ▸ h2q3m2_arr_base e β.val
  have hvb := hlam ▸ h2q3m2_val_base sites cap e β
  have hrl := hlam ▸ h2q3m2_rank_lam sites cap e he β
  have hr' : (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 <
      ∑ c ∈ Finset.range (2^n), h2q3m2Sz sites cap c :=
    lt_of_lt_of_eq hr (by rw [h2q3m2_count_eq, hn])
  obtain ⟨a, b, c, d⟩ := h2q3m2_posInc_spec n 0 lam (fun j _ _ => harr.1 j)
  obtain ⟨d1, d2⟩ := d hcar
  have hsz := h2q3m2_sz_code sites cap e he lam harr
  rw [if_pos hvb] at hsz
  have hclt := h2q3m2_code_lt lam n 0
  have hcz : ∀ j, j < n → (h2q3m2PosInc lam 0 n).1 j = 0 → lam j = 0 :=
    fun j hj h => ((b j (by omega) (by omega)).1).1 h
  have hl1 : ∀ j, j < n → (h2q3m2PosInc lam 0 n).1 j ≤ 1 := by
    intro j hj
    by_cases h0 : lam j = 0
    · have := ((b j (by omega) (by omega)).1).2 h0; omega
    · rw [d2 j (by omega) (by omega) h0]
  have hz1 : ∀ j, n ≤ j → (h2q3m2PosInc lam 0 n).1 j = 0 := fun j hj => by
    rw [a j (Or.inr (by omega))]; exact harr.2 j hj
  have hcode1 : h2q3m2Code (h2q3m2PosInc lam 0 n).1 0 n = h2q3m2Code lam 0 n :=
    h2q3m2_code_zero_congr lam _ n (fun j hj => (b j (by omega) (by omega)).1)
  -- the next valid code
  have hex : ∃ c', h2q3m2Code lam 0 n < c' ∧ c' < 2^n ∧ h2q3m2Sz sites cap c' ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have h1 := Finset.sum_range_add_sum_Ico (fun c => h2q3m2Sz sites cap c)
      (show h2q3m2Code lam 0 n + 1 ≤ 2^n by omega)
    have h2 : ∑ c ∈ Finset.Ico (h2q3m2Code lam 0 n + 1) (2^n), h2q3m2Sz sites cap c = 0 :=
      Finset.sum_eq_zero fun c hc => by
        simp only [Finset.mem_Ico] at hc
        exact hno c (by omega) hc.2
    rw [Finset.sum_range_succ] at h1
    have hz : ∑ c ∈ Finset.Ico (h2q3m2Code lam 0 n + 1) (2^n), h2q3m2Sz sites cap c = 0 := h2
    omega
  classical
  let c'' := Nat.find hex
  obtain ⟨hc1, hc2, hc3⟩ := Nat.find_spec hex
  have hmin : ∀ c', h2q3m2Code lam 0 n < c' → c' < c'' → ¬ (h2q3m2Sz sites cap c' ≠ 0) := by
    intro c' h1 h2 h3
    exact Nat.find_min hex h2 ⟨h1, by omega, h3⟩
  have hV : ∀ l, (∀ j, j < n → l j ≤ 1) → (∀ j, n ≤ j → l j = 0) →
      (decide (h2q3m2Val e sites cap l) = true ↔ h2q3m2Sz sites cap (h2q3m2Code l 0 n) ≠ 0) := by
    intro l h1 h2
    rw [h2q3m2_sz_code sites cap e he l ⟨fun j => by
      by_cases hj : j < n
      · have := h1 j hj; omega
      · rw [h2 j (by omega)]; omega, h2⟩]
    by_cases hv : h2q3m2Val e sites cap l <;> simp [hv]
  obtain ⟨l2, hs, hc2', hl2, hf2⟩ := h2q3m2_search_spec n
    (fun l => decide (h2q3m2Val e sites cap l)) (fun c => h2q3m2Sz sites cap c ≠ 0) hV c'' hc2 hc3
    (2^n) (h2q3m2PosInc lam 0 n).1 (h2q3m2Code lam 0 n) hl1 hz1 hcode1 hc1 hmin (by omega)
  have harr2 : h2q3m2Arr n l2 := ⟨fun j => by
      by_cases hj : j < n
      · have := hl2 j hj; omega
      · rw [hf2 j (by omega), hz1 j (by omega)]; omega,
    fun j hj => by rw [hf2 j hj, hz1 j hj]⟩
  have hv2 : h2q3m2Val e sites cap l2 := by
    have hh := (hV l2 hl2 (fun j hj => by rw [hf2 j hj, hz1 j hj])).2
    rw [hc2'] at hh
    exact of_decide_eq_true (hh hc3)
  obtain ⟨β', hl, hrk⟩ := h2q3m2_rank_of_lam sites cap e he l2 harr2 hv2
  refine ⟨β', ?_, ?_⟩
  · rw [hl]; simp only [h2q3m2Next, hcar, if_true]; exact hs
  · have hp2 : h2q3m2Pos l2 0 n = 0 := h2q3m2_pos_ones l2 n 0 (fun j _ hj hne => by
      have := hl2 j (by omega); omega)
    have h1 := Finset.sum_range_add_sum_Ico (fun c => h2q3m2Sz sites cap c)
      (show h2q3m2Code lam 0 n + 1 ≤ c'' by omega)
    have h2 : ∑ c ∈ Finset.Ico (h2q3m2Code lam 0 n + 1) c'', h2q3m2Sz sites cap c = 0 :=
      Finset.sum_eq_zero fun c hc => by
        simp only [Finset.mem_Ico] at hc
        have := hmin c (by omega) hc.2
        simpa using this
    rw [Finset.sum_range_succ] at h1
    rw [hrk, hc2', hp2]
    omega

theorem h2q3m2_next_spec (e : I ≃ Fin n) (he : StrictMono e) (hn : Fintype.card I = n)
    (β : {base // AlignedBaseWithinCaps sites cap base})
    (hr : (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 <
      ∑ code : Fin (2^(Fintype.card I)), alignedMaskBlockSize sites cap code) :
    ∃ β' : {base // AlignedBaseWithinCaps sites cap base},
      h2q3m2Next sites cap e (h2q3m2LamOf e β.val) = (h2q3m2LamOf e β'.val, true) ∧
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β').val =
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val + 1 := by
  by_cases hcar : (h2q3m2PosInc (h2q3m2LamOf e β.val) 0 n).2 = true
  · exact h2q3m2_next_carry sites cap e he hn β hcar hr
  · exact h2q3m2_next_nocarry sites cap e he β (by simpa using hcar)

/-- The initial state: every site ordinary with letter `1`; it is the base of rank `0`. -/
def h2q3m2Lam0 (n : ℕ) : ℕ → ℕ := fun j => if j < n then 1 else 0

theorem h2q3m2_init (e : I ≃ Fin n) (he : StrictMono e) :
    ∃ β : {base // AlignedBaseWithinCaps sites cap base}, h2q3m2LamOf e β.val = h2q3m2Lam0 n ∧
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val = 0 := by
  have harr : h2q3m2Arr n (h2q3m2Lam0 n) := ⟨fun j => by simp only [h2q3m2Lam0]; split_ifs <;> omega,
    fun j hj => by simp [h2q3m2Lam0, show ¬ j < n by omega]⟩
  have hv : h2q3m2Val e sites cap (h2q3m2Lam0 n) := by
    intro g
    have : (sites g).filter (fun x => h2q3m2Lam0 n (e x).val = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ => by simp [h2q3m2Lam0, (e x).isLt]
    rw [this]; simp
  obtain ⟨β, hl, hr⟩ := h2q3m2_rank_of_lam sites cap e he _ harr hv
  refine ⟨β, hl, ?_⟩
  have hc : h2q3m2Code (h2q3m2Lam0 n) 0 n = 0 := by
    rw [h2q3m2_code_sum_range]
    exact Finset.sum_eq_zero fun t ht => by
      simp [h2q3m2Lam0, Finset.mem_range.mp ht]
  have hp : h2q3m2Pos (h2q3m2Lam0 n) 0 n = 0 :=
    h2q3m2_pos_ones _ n 0 (fun j _ hj hne => by simp [h2q3m2Lam0, show j < n by omega])
  rw [hr, hc, hp]; simp

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): generic `pre ; for ; post` procedure lemma with a state invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2_iter_inv (body : List Sm) (i n : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s →
      Inv (j+1) { smRun E body s with ρ := Function.update (smRun E body s).ρ i (j+1) }) :
    ∀ j ≤ n, Inv j (smIter E body i s0 j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact hstep j (by omega) _ (ih (by omega))

/-- The generic procedure lemma: the loop invariant `Inv` carries all the facts. -/
theorem h2q3m2_proc_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre post body : List Sm) (i : ℕ)
    (hi : Expr) (n : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre ;; (Stmt.for i hi (smStmt body) ;; smStmt post)))
    (Inv : ℕ → SlSt → Prop) (cpre cb cpost : ℕ)
    (hpre : smOk E lim P d B pre (m3init vals μ r0))
    (hcpre : smCost E pre (m3init vals μ r0) ≤ cpre)
    (h0 : Inv 0 { smRun E pre (m3init vals μ r0) with
      ρ := Function.update (smRun E pre (m3init vals μ r0)).ρ i 0 })
    (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hstep : ∀ j < n, ∀ s, Inv j s → smOk E lim P d B body s ∧ smCost E body s ≤ cb ∧
      Inv (j+1) { smRun E body s with ρ := Function.update (smRun E body s).ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hpost : ∀ s, Inv n s → smOk E lim P d B post s ∧ smCost E post s ≤ cpost)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (cpre+(n*(hi.cost+cb+7)+hi.cost+5)+cpost)
      fun ret μ' r' => ∃ s, Inv n s ∧ ret = (((smRun E post s).ρ 0 : ℕ) : ℤ) ∧
        μ' = (smRun E post s).μ ∧ (smRun E post s).r ⊆ r' := by
  have hI := h2q3m2_iter_inv E body i n (smRun E pre (m3init vals μ r0)) Inv h0
    (fun j hj s h => (hstep j hj s h).2.2)
  refine (m3proc3_imeets (d := d) E hB pre post body i hi n vals μ r0 hp hpre hbody
    (fun j hj => hhi j hj _ (hI j hj))
    (fun j hj => (hstep j hj _ (hI j hj.le)).1)
    (hpost _ (hI n le_rfl)).1 hn).mono ?_ ?_
  · unfold m3cost
    have h1 : ∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i (smRun E pre (m3init vals μ r0)) j)+7)
        ≤ ∑ j ∈ Finset.range n, (hi.cost+cb+7) :=
      Finset.sum_le_sum fun j hj => by
        have := (hstep j (Finset.mem_range.mp hj) _ (hI j (Finset.mem_range.mp hj).le)).2.1
        omega
    have h2 := (hpost _ (hI n le_rfl)).2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨_, hI n le_rfl, h1, h2, h3⟩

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
# H2 / Q3, marg `bases` (M2): the position increment scan (machine)

Frame `[a, n, en, j, d, t, act, nw, cand, s]`; loop `j < n*en`. `d = 1` once the scan has stopped.
Returns `en*(1-d)` (the carry out); the letter array `lam` is at `a` (`n` cells).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory with the array `[a,a+n)` replaced by `lam`. -/
def m2put (μ : ℕ → ℤ) (a n : ℕ) (lam : ℕ → ℕ) : ℕ → ℤ :=
  fun z => if a ≤ z ∧ z < a+n then ((lam (z-a) : ℕ) : ℤ) else μ z

def h2q3m2PsPre : List Sm := [.set 4 (k 0)]
def h2q3m2PsBody : List Sm :=
  [.ld 5 (v 0 +' v 3), .set 6 (k 1 -' v 4), .cset (.eq (v 5) (k 0)) 6 (k 0), .set 7 (v 5),
   .set 8 (k 4), .cset (.eq (v 5) (k 1)) 8 (k 3), .cset (.eq (v 5) (k 3)) 8 (k 2),
   .cset (.eq (v 5) (k 4)) 8 (k 1), .cset (.eq (v 6) (k 1)) 7 (v 8), .set 9 (v 6),
   .cset (.eq (v 5) (k 4)) 9 (k 0), .set 4 (v 4 +' v 9), .st (v 0 +' v 3) (v 7)]
def h2q3m2PsPost : List Sm := [.set 0 ((k 1 -' v 4) *' v 2)]
def h2q3m2Ps : Stmt :=
  smStmt h2q3m2PsPre ;; (Stmt.for 3 (v 1 *' v 2) (smStmt h2q3m2PsBody) ;; smStmt h2q3m2PsPost)

/-- One scan step on `(lam, d)`. -/
def h2q3m2PosStepM (j : ℕ) (st : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  if st.2 = 1 then st else if st.1 j = 0 then st else if st.1 j = 4 then (Function.update st.1 j 1, 0)
  else (Function.update st.1 j (h2q3m2Adv (st.1 j)), 1)

def h2q3m2PosIt (lam : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (lam, 0)
  | j+1 => h2q3m2PosStepM j (h2q3m2PosIt lam j)

theorem h2q3m2PosIt_inv (lam : ℕ → ℕ) (hl : ∀ k, lam k ≤ 4) :
    ∀ j, (∀ k, (h2q3m2PosIt lam j).1 k ≤ 4) ∧ (h2q3m2PosIt lam j).2 ≤ 1
  | 0 => ⟨hl, by simp [h2q3m2PosIt]⟩
  | j+1 => by
    obtain ⟨h1, h2⟩ := h2q3m2PosIt_inv lam hl j
    simp only [h2q3m2PosIt, h2q3m2PosStepM]
    split_ifs with c1 c2 c3
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = j
      · subst hk; simp
      · show Function.update (h2q3m2PosIt lam j).1 j (1:ℕ) k ≤ 4
        rw [Function.update_of_ne hk]; exact h1 k
    · refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]; unfold h2q3m2Adv; split_ifs <;> omega
      · show Function.update (h2q3m2PosIt lam j).1 j (h2q3m2Adv ((h2q3m2PosIt lam j).1 j)) k ≤ 4
        rw [Function.update_of_ne hk]; exact h1 k

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Ps_body (s : SlSt) (a n en j dd : ℕ) (l : ℕ → ℕ)
    (h0 : s.ρ 0 = a) (h2 : s.ρ 2 = en) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = dd) (hd : dd ≤ 1)
    (ht : l j ≤ 4) (hld : s.μ (a+j) = (l j : ℕ)) :
    (smRun E h2q3m2PsBody s).ρ 0 = a ∧ (smRun E h2q3m2PsBody s).ρ 1 = s.ρ 1 ∧
    (smRun E h2q3m2PsBody s).ρ 2 = en ∧ (smRun E h2q3m2PsBody s).ρ 3 = j ∧
    (smRun E h2q3m2PsBody s).ρ 4 = (h2q3m2PosStepM j (l, dd)).2 ∧
    (smRun E h2q3m2PsBody s).μ = Function.update s.μ (a+j) (((h2q3m2PosStepM j (l, dd)).1 j : ℕ) : ℤ) ∧
    (smRun E h2q3m2PsBody s).r = insert ((a+j : ℕ) : ℤ) s.r := by
  have hld' : (s.μ (a+j)).toNat = l j := by rw [hld]; exact Int.toNat_natCast _
  simp only [h2q3m2PosStepM]
  generalize hlj : l j = t at *

  interval_cases t <;> interval_cases dd <;>
    simp (config := {decide := true}) [smRun, h2q3m2PsBody, Sm.step, slEv, Cn.b, h0, h2, h3, h4, hld',
      Function.update_apply, h2q3m2Adv, hlj]

theorem h2q3m2Ps_body_ok (s : SlSt) (a n j dd : ℕ) (l : ℕ → ℕ)
    (h0 : s.ρ 0 = a) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = dd) (hd : dd ≤ 1)
    (ht : l j ≤ 4) (hld : s.μ (a+j) = (l j : ℕ)) (hB5 : 5 ≤ B) (haB : a+j ≤ B)
    (hsp : a+j < lim.space) (hr : ((a+j : ℕ) : ℤ) ∈ s.r) :
    smOk E lim P d B h2q3m2PsBody s ∧ smCost E h2q3m2PsBody s ≤ 80 := by
  have hld' : (s.μ (a+j)).toNat = l j := by rw [hld]; exact Int.toNat_natCast _
  have hnn : 0 ≤ s.μ (a+j) := by rw [hld]; positivity
  have hr' : (a:ℤ)+j ∈ s.r := by push_cast at hr; exact hr
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m2PsBody]⟩
  generalize hlj : l j = t at *
  interval_cases t <;> interval_cases dd <;>
    simp (config := {decide := true}) [smOk, h2q3m2PsBody, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h0, h3, h4,
      hld', Function.update_apply, hlj, hsp, hr', hnn, haB, hB1, hB2, hB3, hB4]

theorem m2put_self (μ : ℕ → ℤ) (a n : ℕ) (lam : ℕ → ℕ) (h : ∀ k < n, μ (a+k) = (lam k : ℕ)) :
    m2put μ a n lam = μ := by
  funext z
  simp only [m2put]
  split_ifs with hz
  · have := h (z-a) (by omega)
    rw [show a+(z-a) = z by omega] at this; exact this.symm
  · rfl

theorem m2put_update (μ : ℕ → ℤ) (a n j : ℕ) (l l' : ℕ → ℕ) (hj : j < n) (h : ∀ k, k ≠ j → l' k = l k) :
    Function.update (m2put μ a n l) (a+j) ((l' j : ℕ) : ℤ) = m2put μ a n l' := by
  funext z
  by_cases hz : z = a+j
  · subst hz; simp [m2put, hj]
  · rw [Function.update_of_ne hz]
    simp only [m2put]
    split_ifs with h1
    · rw [h _ (by omega)]
    · rfl

theorem h2q3m2PosStepM_ne (j : ℕ) (st : (ℕ → ℕ) × ℕ) (k : ℕ) (hk : k ≠ j) :
    (h2q3m2PosStepM j st).1 k = st.1 k := by
  unfold h2q3m2PosStepM
  split_ifs <;> simp [Function.update_of_ne hk]

theorem h2q3m2Ps_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m2Ps)
    (a n en : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (lam : ℕ → ℕ)
    (hμ : ∀ k < n, μ (a+k) = (lam k : ℕ)) (hl4 : ∀ k, lam k ≤ 4) (hen : en ≤ 1)
    (hlive : m3cells a n ⊆ r0) (hsp : a+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(n : ℤ),(en : ℤ)] μ r0 (90*(n*en)+60)
      fun ret μ' r' => ret = (((1 - (h2q3m2PosIt lam (n*en)).2)*en : ℕ) : ℤ) ∧
        μ' = m2put μ a n (h2q3m2PosIt lam (n*en)).1 ∧ r0 ⊆ r' := by
  have hNn : n*en ≤ n := by nlinarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB h2q3m2PsPre h2q3m2PsPost h2q3m2PsBody 3
    (v 1 *' v 2) (n*en) [a, n, en] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = n ∧ s.ρ 2 = en ∧ s.ρ 3 = j ∧ s.ρ 4 = (h2q3m2PosIt lam j).2 ∧
      s.μ = m2put μ a n (h2q3m2PosIt lam j).1 ∧ r0 ⊆ s.r) 10 80 20 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  rotate_left
  · simp [smOk, h2q3m2PsPre, Sm.ok, slRok]
  · simp [smCost, Sm.cost, Expr.cost, h2q3m2PsPre]
  · simp only [smRun, h2q3m2PsPre, Sm.step, m3init, slEv, h2q3m2PosIt, Function.update_apply]
    simp (config := {decide := true}) only [m2put_self μ a n lam hμ]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, Set.Subset.refl _⟩
  · simp [h2q3m2PsBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    obtain ⟨hl, hdd⟩ := h2q3m2PosIt_inv lam hl4 j
    have hjn : j < n := by omega
    have hld : s.μ (a+j) = (((h2q3m2PosIt lam j).1 j : ℕ) : ℤ) := by
      rw [im]; simp [m2put, hjn]
    have hlive' : ((a+j : ℕ) : ℤ) ∈ s.r := ir (hlive ⟨by push_cast; omega, by push_cast; omega⟩)
    obtain ⟨hok, hc⟩ := h2q3m2Ps_body_ok (d := d) (B := B) (P := P) (lim := lim) E s a n j _ _ i0 i3 i4 hdd
      (hl j) hld hB5 (by omega) (by omega) hlive'
    obtain ⟨b0, b1, b2, b3, b4, bm, br⟩ := h2q3m2Ps_body E s a n en j _ _ i0 i2 i3 i4 hdd (hl j) hld
    refine ⟨hok, hc, ?_⟩
    simp only [Function.update_apply]
    refine ⟨by simp [b0], by simp [b1, i1], by simp [b2], by simp, by rw [b4]; rfl, ?_, ?_⟩
    · rw [bm, im]
      have := m2put_update μ a n j (h2q3m2PosIt lam j).1 (h2q3m2PosIt lam (j+1)).1 hjn
        (fun k hk => h2q3m2PosStepM_ne j _ k hk)
      simpa [h2q3m2PosIt] using this
    · refine ?_
      rw [br]; exact ir.trans (Set.subset_insert _ _)
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    simp only [slRok, slEv, i1, i2]
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  · rintro s ⟨i0, i1, i2, i3, i4, im, ir⟩
    obtain ⟨hl, hdd⟩ := h2q3m2PosIt_inv lam hl4 (n*en)
    simp only [smOk, h2q3m2PsPost, Sm.ok, slRok, slEv, i2, i4, smCost, Sm.cost, Expr.cost, and_true]
    have hm : (1 - (h2q3m2PosIt lam (n*en)).2) * en ≤ 1*1 := Nat.mul_le_mul (by omega) hen
    exact ⟨⟨⟨by omega, trivial, hdd, by omega⟩, trivial, by omega⟩, by omega⟩
  refine hI.mono (by simp [Expr.cost]; nlinarith) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, i3, i4, im, ir⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3⟩
  · rw [h1]; simp only [smRun, h2q3m2PsPost, Sm.step, slEv, i2, i4]; simp
  · rw [h2]; simp [smRun, h2q3m2PsPost, Sm.step, im]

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
# H2 / Q3, marg `bases` (M2): the position increment scan (machine)

Frame `[a, n, en, j, d, t, act, nw, cand, s]`; loop `j < n*en`. `d = 1` once the scan has stopped.
Returns `en*(1-d)` (the carry out); the letter array `lam` is at `a` (`n` cells).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m2CsPre : List Sm := [.set 4 (k 0)]
def h2q3m2CsBody : List Sm :=
  [.ld 5 (v 0 +' v 3), .set 6 (k 1 -' v 4), .set 7 (v 5), .set 8 (k 1),
   .cset (.eq (v 5) (k 1)) 8 (k 0), .cset (.eq (v 6) (k 1)) 7 (v 8), .set 9 (v 6),
   .cset (.eq (v 5) (k 0)) 9 (k 0), .set 4 (v 4 +' v 9), .st (v 0 +' v 3) (v 7)]
def h2q3m2CsPost : List Sm := [.set 0 ((k 1 -' v 4) *' v 2)]
def h2q3m2Cs : Stmt :=
  smStmt h2q3m2CsPre ;; (Stmt.for 3 (v 1 *' v 2) (smStmt h2q3m2CsBody) ;; smStmt h2q3m2CsPost)

/-- One scan step on `(lam, d)`. -/
def h2q3m2CsStepM (j : ℕ) (st : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  if st.2 = 1 then st else if st.1 j = 0 then (Function.update st.1 j 1, 0)
  else (Function.update st.1 j 0, 1)

def h2q3m2CsIt (lam : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (lam, 0)
  | j+1 => h2q3m2CsStepM j (h2q3m2CsIt lam j)

theorem h2q3m2CsIt_d (lam : ℕ → ℕ) : ∀ j, (h2q3m2CsIt lam j).2 ≤ 1
  | 0 => by simp [h2q3m2CsIt]
  | j+1 => by
    have := h2q3m2CsIt_d lam j
    simp only [h2q3m2CsIt, h2q3m2CsStepM]
    split_ifs <;> simp_all

theorem h2q3m2CsIt_inv (lam : ℕ → ℕ) (hl : ∀ k, lam k ≤ 1) :
    ∀ j, (∀ k, (h2q3m2CsIt lam j).1 k ≤ 1) ∧ (h2q3m2CsIt lam j).2 ≤ 1
  | 0 => ⟨hl, by simp [h2q3m2CsIt]⟩
  | j+1 => by
    obtain ⟨h1, h2⟩ := h2q3m2CsIt_inv lam hl j
    simp only [h2q3m2CsIt, h2q3m2CsStepM]
    split_ifs with c1 c2
    · exact ⟨h1, h2⟩
    · refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = j
      · subst hk; simp
      · show Function.update (h2q3m2CsIt lam j).1 j (1:ℕ) k ≤ 1
        rw [Function.update_of_ne hk]; exact h1 k
    · refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = j
      · subst hk; simp
      · show Function.update (h2q3m2CsIt lam j).1 j (0:ℕ) k ≤ 1
        rw [Function.update_of_ne hk]; exact h1 k

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Cs_body (s : SlSt) (a n en j dd : ℕ) (l : ℕ → ℕ)
    (h0 : s.ρ 0 = a) (h2 : s.ρ 2 = en) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = dd) (hd : dd ≤ 1)
    (ht : l j ≤ 1) (hld : s.μ (a+j) = (l j : ℕ)) :
    (smRun E h2q3m2CsBody s).ρ 0 = a ∧ (smRun E h2q3m2CsBody s).ρ 1 = s.ρ 1 ∧
    (smRun E h2q3m2CsBody s).ρ 2 = en ∧ (smRun E h2q3m2CsBody s).ρ 3 = j ∧
    (smRun E h2q3m2CsBody s).ρ 4 = (h2q3m2CsStepM j (l, dd)).2 ∧
    (smRun E h2q3m2CsBody s).μ = Function.update s.μ (a+j) (((h2q3m2CsStepM j (l, dd)).1 j : ℕ) : ℤ) ∧
    (smRun E h2q3m2CsBody s).r = insert ((a+j : ℕ) : ℤ) s.r := by
  have hld' : (s.μ (a+j)).toNat = l j := by rw [hld]; exact Int.toNat_natCast _
  simp only [h2q3m2CsStepM]
  generalize hlj : l j = t at *

  interval_cases t <;> interval_cases dd <;>
    simp (config := {decide := true}) [smRun, h2q3m2CsBody, Sm.step, slEv, Cn.b, h0, h2, h3, h4, hld',
      Function.update_apply, h2q3m2Adv, hlj]

theorem h2q3m2Cs_body_ok (s : SlSt) (a n j dd : ℕ) (l : ℕ → ℕ)
    (h0 : s.ρ 0 = a) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = dd) (hd : dd ≤ 1)
    (ht : l j ≤ 1) (hld : s.μ (a+j) = (l j : ℕ)) (hB5 : 5 ≤ B) (haB : a+j ≤ B)
    (hsp : a+j < lim.space) (hr : ((a+j : ℕ) : ℤ) ∈ s.r) :
    smOk E lim P d B h2q3m2CsBody s ∧ smCost E h2q3m2CsBody s ≤ 80 := by
  have hld' : (s.μ (a+j)).toNat = l j := by rw [hld]; exact Int.toNat_natCast _
  have hnn : 0 ≤ s.μ (a+j) := by rw [hld]; positivity
  have hr' : (a:ℤ)+j ∈ s.r := by push_cast at hr; exact hr
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m2CsBody]⟩
  generalize hlj : l j = t at *
  interval_cases t <;> interval_cases dd <;>
    simp (config := {decide := true}) [smOk, h2q3m2CsBody, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h0, h3, h4,
      hld', Function.update_apply, hlj, hsp, hr', hnn, haB, hB1, hB2, hB3, hB4]

theorem h2q3m2CsStepM_ne (j : ℕ) (st : (ℕ → ℕ) × ℕ) (k : ℕ) (hk : k ≠ j) :
    (h2q3m2CsStepM j st).1 k = st.1 k := by
  unfold h2q3m2CsStepM
  split_ifs <;> simp [Function.update_of_ne hk]

theorem h2q3m2Cs_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m2Cs)
    (a n en : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (lam : ℕ → ℕ)
    (hμ : ∀ k < n, μ (a+k) = (lam k : ℕ)) (hl1 : en = 1 → ∀ k, lam k ≤ 1) (hen : en ≤ 1)
    (hlive : m3cells a n ⊆ r0) (hsp : a+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(n : ℤ),(en : ℤ)] μ r0 (90*(n*en)+60)
      fun ret μ' r' => ret = (((1 - (h2q3m2CsIt lam (n*en)).2)*en : ℕ) : ℤ) ∧
        μ' = m2put μ a n (h2q3m2CsIt lam (n*en)).1 ∧ r0 ⊆ r' := by
  have hNn : n*en ≤ n := by nlinarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB h2q3m2CsPre h2q3m2CsPost h2q3m2CsBody 3
    (v 1 *' v 2) (n*en) [a, n, en] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = n ∧ s.ρ 2 = en ∧ s.ρ 3 = j ∧ s.ρ 4 = (h2q3m2CsIt lam j).2 ∧
      s.μ = m2put μ a n (h2q3m2CsIt lam j).1 ∧ r0 ⊆ s.r) 10 80 20 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  rotate_left
  · simp [smOk, h2q3m2CsPre, Sm.ok, slRok]
  · simp [smCost, Sm.cost, Expr.cost, h2q3m2CsPre]
  · simp only [smRun, h2q3m2CsPre, Sm.step, m3init, slEv, h2q3m2CsIt, Function.update_apply]
    simp (config := {decide := true}) only [m2put_self μ a n lam hμ]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, Set.Subset.refl _⟩
  · simp [h2q3m2CsBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    have hen1 : en = 1 := by
      have : 0 < n*en := by omega
      have := Nat.pos_of_mul_pos_left this
      omega
    obtain ⟨hl, hdd⟩ := h2q3m2CsIt_inv lam (hl1 hen1) j
    have hjn : j < n := by omega
    have hld : s.μ (a+j) = (((h2q3m2CsIt lam j).1 j : ℕ) : ℤ) := by
      rw [im]; simp [m2put, hjn]
    have hlive' : ((a+j : ℕ) : ℤ) ∈ s.r := ir (hlive ⟨by push_cast; omega, by push_cast; omega⟩)
    obtain ⟨hok, hc⟩ := h2q3m2Cs_body_ok (d := d) (B := B) (P := P) (lim := lim) E s a n j _ _ i0 i3 i4 hdd
      (hl j) hld hB5 (by omega) (by omega) hlive'
    obtain ⟨b0, b1, b2, b3, b4, bm, br⟩ := h2q3m2Cs_body E s a n en j _ _ i0 i2 i3 i4 hdd (hl j) hld
    refine ⟨hok, hc, ?_⟩
    simp only [Function.update_apply]
    refine ⟨by simp [b0], by simp [b1, i1], by simp [b2], by simp, by rw [b4]; rfl, ?_, ?_⟩
    · rw [bm, im]
      have := m2put_update μ a n j (h2q3m2CsIt lam j).1 (h2q3m2CsIt lam (j+1)).1 hjn
        (fun k hk => h2q3m2CsStepM_ne j _ k hk)
      simpa [h2q3m2CsIt] using this
    · refine ?_
      rw [br]; exact ir.trans (Set.subset_insert _ _)
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    simp only [slRok, slEv, i1, i2]
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  · rintro s ⟨i0, i1, i2, i3, i4, im, ir⟩
    have hdd := h2q3m2CsIt_d lam (n*en)
    simp only [smOk, h2q3m2CsPost, Sm.ok, slRok, slEv, i2, i4, smCost, Sm.cost, Expr.cost, and_true]
    have hm : (1 - (h2q3m2CsIt lam (n*en)).2) * en ≤ 1*1 := Nat.mul_le_mul (by omega) hen
    exact ⟨⟨⟨by omega, trivial, hdd, by omega⟩, trivial, by omega⟩, by omega⟩
  refine hI.mono (by simp [Expr.cost]; nlinarith) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, i3, i4, im, ir⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3⟩
  · rw [h1]; simp only [smRun, h2q3m2CsPost, Sm.step, slEv, i2, i4]; simp
  · rw [h2]; simp [smRun, h2q3m2CsPost, Sm.step, im]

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
# H2 / Q3, marg `bases` (M2): the machine iterates are the pure scans
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

def h2q3m2PosStepC (l : ℕ → ℕ) (j : ℕ) : (ℕ → ℕ) × Bool :=
  if l j = 0 then (l, true) else if l j = 4 then (Function.update l j 1, true)
  else (Function.update l j (h2q3m2Adv (l j)), false)

theorem h2q3m2PosInc_snoc : ∀ (k i : ℕ) (lam : ℕ → ℕ), h2q3m2PosInc lam i (k+1) =
    if (h2q3m2PosInc lam i k).2 then h2q3m2PosStepC (h2q3m2PosInc lam i k).1 (i+k)
    else h2q3m2PosInc lam i k
  | 0, i, lam => by
    simp only [h2q3m2PosInc, h2q3m2PosStepC, add_zero, if_true]
  | k+1, i, lam => by
    by_cases h0 : lam i = 0
    · have e : h2q3m2PosInc lam i (k+1+1) = h2q3m2PosInc lam (i+1) (k+1) := by simp [h2q3m2PosInc, h0]
      have e2 : h2q3m2PosInc lam i (k+1) = h2q3m2PosInc lam (i+1) k := by simp [h2q3m2PosInc, h0]
      rw [e, e2, h2q3m2PosInc_snoc k (i+1) lam, show i+1+k = i+(k+1) by omega]
    · by_cases h4 : lam i = 4
      · have e : h2q3m2PosInc lam i (k+1+1) = h2q3m2PosInc (Function.update lam i 1) (i+1) (k+1) := by
          simp [h2q3m2PosInc, h0, h4]
        have e2 : h2q3m2PosInc lam i (k+1) = h2q3m2PosInc (Function.update lam i 1) (i+1) k := by
          simp [h2q3m2PosInc, h0, h4]
        rw [e, e2, h2q3m2PosInc_snoc k (i+1) _, show i+1+k = i+(k+1) by omega]
      · have e : h2q3m2PosInc lam i (k+1+1) = (Function.update lam i (h2q3m2Adv (lam i)), false) := by
          simp [h2q3m2PosInc, h0, h4]
        have e2 : h2q3m2PosInc lam i (k+1) = (Function.update lam i (h2q3m2Adv (lam i)), false) := by
          simp [h2q3m2PosInc, h0, h4]
        rw [e, e2]; simp

theorem h2q3m2PosIt_eq (lam : ℕ → ℕ) : ∀ k, h2q3m2PosIt lam k =
    ((h2q3m2PosInc lam 0 k).1, if (h2q3m2PosInc lam 0 k).2 then 0 else 1)
  | 0 => by simp [h2q3m2PosIt, h2q3m2PosInc]
  | k+1 => by
    rw [h2q3m2PosIt, h2q3m2PosIt_eq lam k, h2q3m2PosInc_snoc k 0 lam]
    simp only [zero_add]
    rcases hb : (h2q3m2PosInc lam 0 k).2 with _ | _
    · simp [h2q3m2PosStepM, hb]
    · simp only [if_true, h2q3m2PosStepM, h2q3m2PosStepC]
      by_cases h0 : (h2q3m2PosInc lam 0 k).1 k = 0
      · simp [h0]
      · by_cases h4 : (h2q3m2PosInc lam 0 k).1 k = 4 <;> simp [h0, h4]

def h2q3m2CodeStepC (l : ℕ → ℕ) (j : ℕ) : (ℕ → ℕ) × Bool :=
  if l j = 0 then (Function.update l j 1, true) else (Function.update l j 0, false)

theorem h2q3m2CodeInc_snoc : ∀ (k i : ℕ) (lam : ℕ → ℕ), h2q3m2CodeInc lam i (k+1) =
    if (h2q3m2CodeInc lam i k).2 then h2q3m2CodeStepC (h2q3m2CodeInc lam i k).1 (i+k)
    else h2q3m2CodeInc lam i k
  | 0, i, lam => by
    simp only [h2q3m2CodeInc, h2q3m2CodeStepC, add_zero, if_true]
  | k+1, i, lam => by
    by_cases h0 : lam i = 0
    · have e : h2q3m2CodeInc lam i (k+1+1) = h2q3m2CodeInc (Function.update lam i 1) (i+1) (k+1) := by
        simp [h2q3m2CodeInc, h0]
      have e2 : h2q3m2CodeInc lam i (k+1) = h2q3m2CodeInc (Function.update lam i 1) (i+1) k := by
        simp [h2q3m2CodeInc, h0]
      rw [e, e2, h2q3m2CodeInc_snoc k (i+1) _, show i+1+k = i+(k+1) by omega]
    · have e : h2q3m2CodeInc lam i (k+1+1) = (Function.update lam i 0, false) := by
        simp [h2q3m2CodeInc, h0]
      have e2 : h2q3m2CodeInc lam i (k+1) = (Function.update lam i 0, false) := by
        simp [h2q3m2CodeInc, h0]
      rw [e, e2]; simp

theorem h2q3m2CsIt_eq (lam : ℕ → ℕ) : ∀ k, h2q3m2CsIt lam k =
    ((h2q3m2CodeInc lam 0 k).1, if (h2q3m2CodeInc lam 0 k).2 then 0 else 1)
  | 0 => by simp [h2q3m2CsIt, h2q3m2CodeInc]
  | k+1 => by
    rw [h2q3m2CsIt, h2q3m2CsIt_eq lam k, h2q3m2CodeInc_snoc k 0 lam]
    simp only [zero_add]
    rcases hb : (h2q3m2CodeInc lam 0 k).2 with _ | _
    · simp [h2q3m2CsStepM, hb]
    · simp only [if_true, h2q3m2CsStepM, h2q3m2CodeStepC]
      by_cases h0 : (h2q3m2CodeInc lam 0 k).1 k = 0 <;> simp [h0]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the row accumulation (machine)

Frame `[a, pt, ra, n, en, j, i, f, l, c]`; loop `j < n*en`: `i = n-1-j`, `f = part[pt+i]`,
`row[ra+f] := 5*row[ra+f] + lam[a+i]`. The row cells are zero on entry.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m2RwBody : List Sm :=
  [.set 6 ((v 3 -' k 1) -' v 5), .ld 7 (v 1 +' v 6), .ld 8 (v 0 +' v 6), .ld 9 (v 2 +' v 7),
   .st (v 2 +' v 7) ((k 5 *' v 9) +' v 8)]
def h2q3m2Rw : Stmt :=
  smStmt [] ;; (Stmt.for 5 (v 3 *' v 4) (smStmt h2q3m2RwBody) ;; smStmt [])

/-- The row after `j` accumulation steps. -/
def h2q3m2RwIt (part lam : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | j+1 => Function.update (h2q3m2RwIt part lam n j) (part (n-1-j))
      (5 * h2q3m2RwIt part lam n j (part (n-1-j)) + lam (n-1-j))

theorem h2q3m2RwIt_lt (part lam : ℕ → ℕ) (n : ℕ) (hl : ∀ k, lam k ≤ 4) :
    ∀ j f, h2q3m2RwIt part lam n j f < 5^j
  | 0, f => by simp [h2q3m2RwIt]
  | j+1, f => by
    have ih := h2q3m2RwIt_lt part lam n hl j
    simp only [h2q3m2RwIt, Function.update_apply]
    have := hl (n-1-j)
    have := ih (part (n-1-j))
    have := ih f
    rw [pow_succ]
    split_ifs <;> omega

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Rw_body (s : SlSt) (a pt ra n j f l c : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = pt) (h2 : s.ρ 2 = ra) (h3 : s.ρ 3 = n) (h5 : s.ρ 5 = j) (hj : j < n)
    (hf : s.μ (pt + (n-1-j)) = (f : ℕ)) (hl : s.μ (a + (n-1-j)) = (l : ℕ)) (hc : s.μ (ra+f) = (c : ℕ)) :
    (∀ x, x ≤ 5 → (smRun E h2q3m2RwBody s).ρ x = s.ρ x) ∧
    (smRun E h2q3m2RwBody s).μ = Function.update s.μ (ra+f) ((5*c+l : ℕ) : ℤ) ∧
    (smRun E h2q3m2RwBody s).r = insert ((ra+f : ℕ) : ℤ) s.r := by
  have e1 : (s.μ (pt + (n-1-j))).toNat = f := by rw [hf]; exact Int.toNat_natCast _
  have e2 : (s.μ (a + (n-1-j))).toNat = l := by rw [hl]; exact Int.toNat_natCast _
  have e3 : (s.μ (ra+f)).toNat = c := by rw [hc]; exact Int.toNat_natCast _
  simp only [smRun, h2q3m2RwBody, Sm.step, slEv, h0, h1, h2, h3, h5, Function.update_apply]
  simp (config := {decide := true}) [e1, e2, e3]
  intro x hx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem h2q3m2Rw_body_ok (s : SlSt) (a pt ra n j f l c : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = pt) (h2 : s.ρ 2 = ra) (h3 : s.ρ 3 = n) (h5 : s.ρ 5 = j) (hj : j < n)
    (hf : s.μ (pt + (n-1-j)) = (f : ℕ)) (hl : s.μ (a + (n-1-j)) = (l : ℕ)) (hc : s.μ (ra+f) = (c : ℕ))
    (hB1 : 1 ≤ B) (hB5 : 5 ≤ B) (hnB : n ≤ B) (hpB : pt+n ≤ B) (haB : a+n ≤ B) (hrB : ra+f ≤ B)
    (hcl : 5*c+l ≤ B) (hsp1 : pt+n ≤ lim.space) (hsp2 : a+n ≤ lim.space) (hsp3 : ra+f < lim.space)
    (hr1 : ((pt+(n-1-j) : ℕ) : ℤ) ∈ s.r) (hr2 : ((a+(n-1-j) : ℕ) : ℤ) ∈ s.r) (hr3 : ((ra+f : ℕ) : ℤ) ∈ s.r) :
    smOk E lim P d B h2q3m2RwBody s ∧ smCost E h2q3m2RwBody s ≤ 60 := by
  have e1 : (s.μ (pt + (n-1-j))).toNat = f := by rw [hf]; exact Int.toNat_natCast _
  have e2 : (s.μ (a + (n-1-j))).toNat = l := by rw [hl]; exact Int.toNat_natCast _
  have e3 : (s.μ (ra+f)).toNat = c := by rw [hc]; exact Int.toNat_natCast _
  have n1 : 0 ≤ s.μ (pt + (n-1-j)) := by rw [hf]; positivity
  have n2 : 0 ≤ s.μ (a + (n-1-j)) := by rw [hl]; positivity
  have n3 : 0 ≤ s.μ (ra+f) := by rw [hc]; positivity
  have q1 : (pt:ℤ)+((n-1-j : ℕ) : ℤ) ∈ s.r := by push_cast at hr1; exact hr1
  have q2 : (a:ℤ)+((n-1-j : ℕ) : ℤ) ∈ s.r := by push_cast at hr2; exact hr2
  have q3 : (ra:ℤ)+f ∈ s.r := by push_cast at hr3; exact hr3
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, h2q3m2RwBody]⟩
  simp only [smOk, h2q3m2RwBody, Sm.ok, Sm.step, slEv, slRok, h0, h1, h2, h3, h5, Function.update_apply]
  simp (config := {decide := true}) [e1, e2, e3, n1, n2, n3, q1, q2, q3]
  and_intros <;> first | omega | trace_state

theorem h2q3m2Rw_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m2Rw)
    (a pt ra n F en : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (part lam : ℕ → ℕ)
    (hpart : ∀ k < n, μ (pt+k) = (part k : ℕ) ∧ (en = 1 → part k < F)) (hlam : ∀ k < n, μ (a+k) = (lam k : ℕ))
    (hl4 : ∀ k, lam k ≤ 4) (hrow : ∀ f < F, μ (ra+f) = 0) (hen : en ≤ 1)
    (hlp : m3cells pt n ⊆ r0) (hla : m3cells a n ⊆ r0) (hlr : m3cells ra F ⊆ r0)
    (hd1 : pt+n ≤ ra) (hd2 : a+n ≤ ra ∨ ra+F ≤ a)
    (hsp1 : pt+n ≤ lim.space) (hsp2 : a+n ≤ lim.space) (hsp3 : ra+F ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^n ≤ B) (hB5 : 5 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(pt : ℤ),(ra : ℤ),(n : ℤ),(en : ℤ),(F : ℤ)] μ r0 (70*(n*en)+60)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = m2put μ ra F (h2q3m2RwIt part lam n (n*en)) ∧ r0 ⊆ r' := by
  have hNn : n*en ≤ n := by nlinarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB [] [] h2q3m2RwBody 5
    (v 3 *' v 4) (n*en) [a, pt, ra, n, en, F] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = pt ∧ s.ρ 2 = ra ∧ s.ρ 3 = n ∧ s.ρ 4 = en ∧ s.ρ 5 = j ∧
      s.μ = m2put μ ra F (h2q3m2RwIt part lam n j) ∧ r0 ⊆ s.r) 10 60 10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by
        have : (n*en : ℤ) ≤ n := by exact_mod_cast hNn
        omega)
  rotate_left
  · simp [smOk]
  · simp [smCost]
  · simp only [smRun, m3init, slEv, Function.update_apply]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _⟩
    exact (m2put_self μ ra F _ (fun k hk => by simpa [h2q3m2RwIt] using hrow k hk)).symm
  · simp [h2q3m2RwBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, i5, im, ir⟩
    have hjn : j < n := by omega
    have hen1 : en = 1 := by
      have : 0 < n*en := by omega
      have := Nat.pos_of_mul_pos_left this
      omega
    have hpp := hpart (n-1-j) (by omega)
    have hpf := hpp.2 hen1
    have hf : s.μ (pt + (n-1-j)) = (part (n-1-j) : ℕ) := by
      rw [im]; simp only [m2put]; rw [if_neg (by omega)]; exact hpp.1
    have hl : s.μ (a + (n-1-j)) = (lam (n-1-j) : ℕ) := by
      rw [im]; simp only [m2put]; rw [if_neg (by omega)]; exact hlam _ (by omega)
    have hc : s.μ (ra + part (n-1-j)) = (h2q3m2RwIt part lam n j (part (n-1-j)) : ℕ) := by
      rw [im]; simp only [m2put]; rw [if_pos ⟨by omega, by omega⟩]; simp
    have hlt := h2q3m2RwIt_lt part lam n hl4 j (part (n-1-j))
    have hp5 : 5^(j+1) ≤ B := le_trans (Nat.pow_le_pow_right (by omega) hjn) hw
    have hl4' := hl4 (n-1-j)
    have hcl : 5 * h2q3m2RwIt part lam n j (part (n-1-j)) + lam (n-1-j) ≤ B := by
      rw [pow_succ] at hp5; omega
    obtain ⟨hok, hcost⟩ := h2q3m2Rw_body_ok (d := d) (B := B) (P := P) (lim := lim) E s a pt ra n j _ _ _
      i0 i1 i2 i3 i5 hjn hf hl hc (by omega) hB5 (by omega) (by omega) (by omega) (by omega) hcl hsp1 hsp2
      (by omega) (ir (hlp ⟨by push_cast; omega, by push_cast; omega⟩))
      (ir (hla ⟨by push_cast; omega, by push_cast; omega⟩)) (ir (hlr ⟨by push_cast; omega, by push_cast; omega⟩))
    obtain ⟨b0, b1, b2⟩ := h2q3m2Rw_body E s a pt ra n j _ _ _ i0 i1 i2 i3 i5 hjn hf hl hc
    refine ⟨hok, hcost, ?_⟩
    simp only [Function.update_apply]
    refine ⟨by simp [b0 0 (by omega), i0], by simp [b0 1 (by omega), i1], by simp [b0 2 (by omega), i2],
      by simp [b0 3 (by omega), i3], by simp [b0 4 (by omega), i4], by simp, ?_, by rw [b2]; exact ir.trans (Set.subset_insert _ _)⟩
    rw [b1, im]
    have := m2put_update μ ra F (part (n-1-j)) (h2q3m2RwIt part lam n j) (h2q3m2RwIt part lam n (j+1)) hpf
      (fun k hk => by simp [h2q3m2RwIt, Function.update_of_ne hk])
    rw [← this]
    simp [h2q3m2RwIt]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, i5, im, ir⟩
    simp [slRok, slEv, i3, i4]
    omega
  · rintro s ⟨i0, i1, i2, i3, i4, i5, im, ir⟩
    simp [smOk, smCost]
  refine hI.mono (by simp [Expr.cost]; nlinarith) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, i3, i4, i5, im, ir⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3⟩
  · rw [h1]; simp [smRun, i0]
  · rw [h2]; simpa [smRun] using im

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
# H2 / Q3, marg `bases` (M2): the pure tick model of the main loop

A tick is one step of a state machine `(lam, em, se, ridx, rows)`: `em = 1` emits row `ridx` and
increments the position; on carry the machine searches (`se = 1`): one mask-code increment and
one validity test per tick.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

structure TkP where
  n : ℕ
  F : ℕ
  count : ℕ
  part : ℕ → ℕ
  V : (ℕ → ℕ) → Bool

structure TkS where
  lam : ℕ → ℕ
  em : ℕ
  se : ℕ
  ridx : ℕ
  rows : ℕ → ℕ

def TkP.g (p : TkP) (s : TkS) : ℕ := if s.em = 1 ∧ s.ridx < p.count then 1 else 0

def tk (p : TkP) (s : TkS) : TkS :=
  let g := p.g s
  let ps := h2q3m2PosIt s.lam (p.n*g)
  let c := g * (1 - ps.2)
  let cs := h2q3m2CsIt ps.1 (p.n*s.se)
  let ov := s.se * (1 - cs.2)
  let v := if p.V cs.1 then 1 else 0
  let f2 := s.se*(1-ov)*v
  { lam := cs.1, em := s.em - c + f2, se := s.se - s.se*ov - f2 + c, ridx := s.ridx + g,
    rows := if g = 1 then fun z => if s.ridx*p.F ≤ z ∧ z < s.ridx*p.F+p.F
      then h2q3m2RwIt p.part s.lam p.n (p.n*g) (z - s.ridx*p.F) else s.rows z else s.rows }

def TkGood (p : TkP) (s : TkS) : Prop :=
  (∀ k, s.lam k ≤ 4) ∧ s.em ≤ 1 ∧ s.se ≤ 1 ∧ s.em + s.se ≤ 1 ∧ (s.se = 1 → ∀ k, s.lam k ≤ 1) ∧
    s.ridx ≤ p.count

/-- Emit tick. -/
theorem tk_emit (p : TkP) (s : TkS) (he : s.em = 1) (hs : s.se = 0) (hr : s.ridx < p.count) :
    tk p s = ⟨(h2q3m2PosInc s.lam 0 p.n).1, (if (h2q3m2PosInc s.lam 0 p.n).2 then 0 else 1),
      (if (h2q3m2PosInc s.lam 0 p.n).2 then 1 else 0), s.ridx+1,
      fun z => if s.ridx*p.F ≤ z ∧ z < s.ridx*p.F+p.F
        then h2q3m2RwIt p.part s.lam p.n p.n (z - s.ridx*p.F) else s.rows z⟩ := by
  have hg : p.g s = 1 := by simp [TkP.g, he, hr]
  have hc := h2q3m2PosIt_eq s.lam p.n
  simp only [tk, hg, hs, mul_one, mul_zero, h2q3m2CsIt, zero_mul, he, if_true]
  rw [hc]
  rcases hb : (h2q3m2PosInc s.lam 0 p.n).2 <;> simp [hb]

/-- Idle or finished tick (no emit, no search). -/
theorem tk_idle (p : TkP) (s : TkS) (hg : p.g s = 0) (hs : s.se = 0) :
    tk p s = s := by
  simp only [tk, hg, hs, mul_zero, zero_mul, h2q3m2PosIt, h2q3m2CsIt, Nat.zero_sub, Nat.sub_zero]
  cases s; simp_all

theorem TkP.g_search (p : TkP) (s : TkS) (he : s.em = 0) : p.g s = 0 := by simp [TkP.g, he]

/-- Search tick. -/
theorem tk_search (p : TkP) (s : TkS) (he : s.em = 0) (hs : s.se = 1) :
    tk p s = ⟨(h2q3m2CodeInc s.lam 0 p.n).1,
      (if ¬ (h2q3m2CodeInc s.lam 0 p.n).2 ∧ p.V (h2q3m2CodeInc s.lam 0 p.n).1 = true then 1 else 0),
      (if (h2q3m2CodeInc s.lam 0 p.n).2 ∨ p.V (h2q3m2CodeInc s.lam 0 p.n).1 = true then 0 else 1),
      s.ridx, s.rows⟩ := by
  have hg := p.g_search s he
  have hc := h2q3m2CsIt_eq s.lam p.n
  simp only [tk, hg, hs, he, mul_one, mul_zero, zero_mul, h2q3m2PosIt, Nat.sub_zero, add_zero, Nat.zero_sub,
    if_false, Nat.zero_sub]
  rw [hc]
  rcases hb : (h2q3m2CodeInc s.lam 0 p.n).2 <;> rcases hv : p.V (h2q3m2CodeInc s.lam 0 p.n).1 <;>
    simp [hb, hv]

theorem tk_rows_mono (p : TkP) (s : TkS) (z : ℕ) (hz : z < s.ridx*p.F) :
    (tk p s).rows z = s.rows z ∧ s.ridx ≤ (tk p s).ridx := by
  simp only [tk]
  refine ⟨?_, by omega⟩
  split_ifs with h
  · show (if s.ridx * p.F ≤ z ∧ z < s.ridx * p.F + p.F then _ else s.rows z) = s.rows z
    rw [if_neg (by omega)]
  · rfl

theorem tk_iter_mono (p : TkP) (z : ℕ) : ∀ (t : ℕ) (s : TkS), z < s.ridx*p.F →
    z < ((tk p)^[t] s).ridx*p.F ∧ ((tk p)^[t] s).rows z = s.rows z
  | 0, s, h => ⟨h, rfl⟩
  | t+1, s, h => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := tk_rows_mono p s z h
    obtain ⟨h3, h4⟩ := tk_iter_mono p z t (tk p s) (lt_of_lt_of_le h (Nat.mul_le_mul_right _ h2))
    exact ⟨h3, h4.trans h1⟩

theorem tk_search_ticks (p : TkP) : ∀ (f : ℕ) (lam lam'' : ℕ → ℕ) (s : TkS), s.lam = lam → s.em = 0 →
    s.se = 1 → (∀ j < p.n, lam j ≤ 1) → h2q3m2Search p.n p.V f lam = (lam'', true) →
    ∃ k, 1 ≤ k ∧ k ≤ f ∧ (tk p)^[k] s = ⟨lam'', 1, 0, s.ridx, s.rows⟩ ∧
      h2q3m2Code lam'' 0 p.n = h2q3m2Code lam 0 p.n + k
  | 0, lam, lam'', s, _, _, _, _, h => by simp [h2q3m2Search] at h
  | f+1, lam, lam'', s, hl, he, hse, h1, h => by
    obtain ⟨a, b, c, d⟩ := h2q3m2_codeInc_spec p.n 0 lam (fun j _ h2 => h1 j (by omega))
    have ts := tk_search p s he hse
    rw [hl] at ts
    by_cases hov : (h2q3m2CodeInc lam 0 p.n).2 = true
    · simp [h2q3m2Search, hov] at h
    · have hov' : (h2q3m2CodeInc lam 0 p.n).2 = false := by simpa using hov
      have hc := c hov'
      by_cases hv : p.V (h2q3m2CodeInc lam 0 p.n).1 = true
      · have hs : h2q3m2Search p.n p.V (f+1) lam = ((h2q3m2CodeInc lam 0 p.n).1, true) := by
          simp [h2q3m2Search, hov', hv]
        rw [hs] at h
        have hl'' : (h2q3m2CodeInc lam 0 p.n).1 = lam'' := by simpa using congrArg Prod.fst h
        refine ⟨1, le_rfl, by omega, ?_, by rw [← hl'']; omega⟩
        rw [Function.iterate_one, ts, hov', hv]
        simp [hl'']
      · have hs : h2q3m2Search p.n p.V (f+1) lam = h2q3m2Search p.n p.V f (h2q3m2CodeInc lam 0 p.n).1 := by
          simp [h2q3m2Search, hov', hv]
        rw [hs] at h
        have ts' : tk p s = ⟨(h2q3m2CodeInc lam 0 p.n).1, 0, 1, s.ridx, s.rows⟩ := by
          rw [ts, hov']; simp [hv]
        obtain ⟨k, hk1, hk2, hk3, hk4⟩ := tk_search_ticks p f _ lam'' (tk p s) (by rw [ts']) (by rw [ts'])
          (by rw [ts']) (fun j hj => b j (by omega) (by omega)) h
        refine ⟨k+1, by omega, by omega, ?_, by rw [hk4, hc]; omega⟩
        rw [Function.iterate_succ_apply, hk3, ts']

def tkInit (lam0 : ℕ → ℕ) : TkS := ⟨lam0, 1, 0, 0, fun _ => 0⟩

theorem tk_sim (p : TkP) (seq : ℕ → ℕ → ℕ)
    (h4 : ∀ r < p.count, ∀ k, seq r k ≤ 4)
    (hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (seq r) 0 p.n).2 then h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (seq r) 0 p.n).1
        else ((h2q3m2PosInc (seq r) 0 p.n).1, true)) = (seq (r+1), true))
    (hc0 : h2q3m2Code (seq 0) 0 p.n = 0) (hc : 1 ≤ p.count) :
    ∀ r < p.count, ((tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0))).lam = seq r ∧
      ((tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0))).em = 1 ∧
      ((tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0))).se = 0 ∧
      ((tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0))).ridx = r ∧
      ∀ r' < r, ∀ f < p.F, ((tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0))).rows (r'*p.F+f) =
        h2q3m2RwIt p.part (seq r') p.n p.n f
  | 0, h => by
    rw [hc0]; simp [tkInit]
  | r+1, h => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := tk_sim p seq h4 hnext hc0 hc r (by omega)
    set s := (tk p)^[r + h2q3m2Code (seq r) 0 p.n] (tkInit (seq 0)) with hs
    have te := tk_emit p s i2 i3 (by omega)
    rw [i1] at te
    obtain ⟨a, b, c, d⟩ := h2q3m2_posInc_spec p.n 0 (seq r) (fun j _ _ => h4 r (by omega) j)
    have hcode : h2q3m2Code (h2q3m2PosInc (seq r) 0 p.n).1 0 p.n = h2q3m2Code (seq r) 0 p.n :=
      h2q3m2_code_zero_congr (seq r) _ p.n (fun j hj => (b j (by omega) (by omega)).1)
    have hn := hnext r (by omega)
    have rows_ok : ∀ r' < r+1, ∀ f < p.F,
        (fun z => if s.ridx*p.F ≤ z ∧ z < s.ridx*p.F+p.F
          then h2q3m2RwIt p.part (seq r) p.n p.n (z - s.ridx*p.F) else s.rows z) (r'*p.F+f) =
        h2q3m2RwIt p.part (seq r') p.n p.n f := by
      intro r' hr' f hf
      by_cases hrr : r' = r
      · subst hrr
        simp only [i4]
        rw [if_pos ⟨by nlinarith, by nlinarith⟩]
        congr 1; omega
      · simp only [i4]
        have : r'*p.F+f < r*p.F := by
          have : r'+1 ≤ r := by omega
          nlinarith
        rw [if_neg (by omega)]
        exact i5 r' (by omega) f hf
    rcases hb : (h2q3m2PosInc (seq r) 0 p.n).2 with _ | _
    · rw [hb] at hn
      simp only [Bool.false_eq_true, if_false, Prod.mk.injEq, and_true] at hn
      have e : r+1 + h2q3m2Code (seq (r+1)) 0 p.n = (r + h2q3m2Code (seq r) 0 p.n) + 1 := by
        rw [← hn, hcode]; omega
      rw [e, Function.iterate_succ_apply', ← hs, te]
      simp only [hb, Bool.false_eq_true, if_false, i4]
      refine ⟨hn, by simp, by simp, by simp, fun r' hr' f hf => ?_⟩
      simpa only [i4] using rows_ok r' hr' f hf
    · rw [hb] at hn
      simp only [if_true] at hn
      have key : tk p s = ⟨(h2q3m2PosInc (seq r) 0 p.n).1, 0, 1, r+1, fun z =>
          if s.ridx*p.F ≤ z ∧ z < s.ridx*p.F+p.F
          then h2q3m2RwIt p.part (seq r) p.n p.n (z - s.ridx*p.F) else s.rows z⟩ := by
        rw [te]; simp [hb, i4]
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := tk_search_ticks p (2^p.n) (h2q3m2PosInc (seq r) 0 p.n).1 (seq (r+1))
        (tk p s) (by rw [key]) (by rw [key]) (by rw [key])
        (fun j hj => by
          by_cases h0 : seq r j = 0
          · have := ((b j (by omega) (by omega)).1).2 h0; omega
          · rw [(d hb).2 j (by omega) (by omega) h0]) hn
      have e : r+1 + h2q3m2Code (seq (r+1)) 0 p.n = k + ((r + h2q3m2Code (seq r) 0 p.n) + 1) := by
        rw [hk4, hcode]; omega
      rw [e, Function.iterate_add_apply, Function.iterate_succ_apply', ← hs, hk3]
      refine ⟨rfl, rfl, rfl, by rw [key], fun r' hr' f hf => ?_⟩
      rw [key]
      simpa only [i4] using rows_ok r' hr' f hf

theorem tk_final (p : TkP) (seq : ℕ → ℕ → ℕ)
    (h4 : ∀ r < p.count, ∀ k, seq r k ≤ 4)
    (hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (seq r) 0 p.n).2 then h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (seq r) 0 p.n).1
        else ((h2q3m2PosInc (seq r) 0 p.n).1, true)) = (seq (r+1), true))
    (hc0 : h2q3m2Code (seq 0) 0 p.n = 0) (hc : 1 ≤ p.count) (h2n : 2^p.n ≤ p.count) (T : ℕ)
    (hT : 2*p.count ≤ T) :
    ∀ r < p.count, ∀ f < p.F, ((tk p)^[T] (tkInit (seq 0))).rows (r*p.F+f) = h2q3m2RwIt p.part (seq r) p.n p.n f := by
  intro r hr f hf
  obtain ⟨i1, i2, i3, i4, i5⟩ := tk_sim p seq h4 hnext hc0 hc (p.count-1) (by omega)
  set s := (tk p)^[(p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n] (tkInit (seq 0)) with hs
  have hcl := h2q3m2_code_lt (seq (p.count-1)) p.n 0
  have te := tk_emit p s i2 i3 (by omega)
  rw [i1] at te
  have hT' : (p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1 ≤ T := by omega
  obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le hT'
  have e : T = t' + ((p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_succ_apply', ← hs]
  have hz : r*p.F+f < (tk p s).ridx*p.F := by
    rw [te]; simp only [i4]
    have : r+1 ≤ p.count := by omega
    have : (p.count-1)+1 = p.count := by omega
    rw [this]; nlinarith
  rw [(tk_iter_mono p _ t' _ hz).2, te]
  simp only [i4]
  by_cases hrr : r = p.count-1
  · subst hrr
    rw [if_pos ⟨by nlinarith, by nlinarith⟩]
    congr 1; omega
  · rw [if_neg (by
      have h1 : r+1 ≤ p.count-1 := by omega
      have := Nat.mul_le_mul_right p.F h1
      rw [Nat.add_mul] at this
      omega)]
    exact i5 r (by omega) f hf

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the tick model keeps its invariants
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3m2PosIt_far (lam : ℕ → ℕ) (n k : ℕ) (hk : n ≤ k) : ∀ j ≤ n, (h2q3m2PosIt lam j).1 k = lam k
  | 0, _ => by simp [h2q3m2PosIt]
  | j+1, hj => by
    have ih := h2q3m2PosIt_far lam n k hk j (by omega)
    simp only [h2q3m2PosIt, h2q3m2PosStepM]
    split_ifs <;> simp [Function.update_of_ne (show k ≠ j by omega), ih]

theorem h2q3m2CsIt_far (lam : ℕ → ℕ) (n k : ℕ) (hk : n ≤ k) : ∀ j ≤ n, (h2q3m2CsIt lam j).1 k = lam k
  | 0, _ => by simp [h2q3m2CsIt]
  | j+1, hj => by
    have ih := h2q3m2CsIt_far lam n k hk j (by omega)
    simp only [h2q3m2CsIt, h2q3m2CsStepM]
    split_ifs <;> simp [Function.update_of_ne (show k ≠ j by omega), ih]

/-- No carry left: all the scanned digits are `≤ 1`. -/
theorem h2q3m2PosIt_overflow (lam : ℕ → ℕ) (hl : ∀ k, lam k ≤ 4) :
    ∀ j, (h2q3m2PosIt lam j).2 = 0 → ∀ k < j, (h2q3m2PosIt lam j).1 k ≤ 1
  | 0, h, k, hk => by omega
  | j+1, h, k, hk => by
    have ih := h2q3m2PosIt_overflow lam hl j
    have hd := (h2q3m2PosIt_inv lam hl j).2
    simp only [h2q3m2PosIt, h2q3m2PosStepM] at h ⊢
    by_cases c1 : (h2q3m2PosIt lam j).2 = 1
    · simp [c1] at h
    · have h0 : (h2q3m2PosIt lam j).2 = 0 := by omega
      by_cases c2 : (h2q3m2PosIt lam j).1 j = 0
      · simp only [c1, c2, if_true, if_false] at h ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact ih h0 k hk
        · rw [c2]; omega
      · by_cases c3 : (h2q3m2PosIt lam j).1 j = 4
        · simp only [c1, c2, c3, if_true, if_false, show (4:ℕ) ≠ 0 by decide] at h ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · simp only [Function.update_of_ne (show k ≠ j by omega)]; exact ih h0 k hk
          · simp
        · simp [c1, c2, c3] at h

def TkG (p : TkP) (s : TkS) : Prop :=
  (∀ k, s.lam k ≤ 4) ∧ s.em ≤ 1 ∧ s.se ≤ 1 ∧ s.em + s.se ≤ 1 ∧ (s.se = 1 → ∀ k, s.lam k ≤ 1) ∧
    s.ridx ≤ p.count ∧ (∀ k, p.n ≤ k → s.lam k = 0)

theorem tkG_init (p : TkP) (lam0 : ℕ → ℕ) (h4 : ∀ k, lam0 k ≤ 4) (hz : ∀ k, p.n ≤ k → lam0 k = 0) :
    TkG p (tkInit lam0) := by
  refine ⟨h4, by simp [tkInit], by simp [tkInit], by simp [tkInit], by simp [tkInit], by simp [tkInit], hz⟩

theorem tkG_step (p : TkP) (s : TkS) (hG : TkG p s) : TkG p (tk p s) := by
  obtain ⟨g4, gem, gse, gsum, g1, gr, gz⟩ := hG
  by_cases hg : p.g s = 1
  · have he : s.em = 1 := by simp only [TkP.g] at hg; split_ifs at hg with h; exact h.1
    have hr : s.ridx < p.count := by simp only [TkP.g] at hg; split_ifs at hg with h; exact h.2
    have hs : s.se = 0 := by omega
    obtain ⟨i4, i2⟩ := h2q3m2PosIt_inv s.lam g4 p.n
    have key : ∃ rw, tk p s = ⟨(h2q3m2PosIt s.lam p.n).1, 1 - (1 - (h2q3m2PosIt s.lam p.n).2),
        1 - (h2q3m2PosIt s.lam p.n).2, s.ridx+1, rw⟩ := by
      refine ⟨fun z => if s.ridx*p.F ≤ z ∧ z < s.ridx*p.F+p.F
        then h2q3m2RwIt p.part s.lam p.n p.n (z - s.ridx*p.F) else s.rows z, ?_⟩
      simp only [tk, hg, hs, mul_one, mul_zero, h2q3m2CsIt, he, zero_mul, Nat.sub_zero, Nat.zero_sub, add_zero]
      simp
    obtain ⟨rw', key⟩ := key
    rw [key]
    have hov := h2q3m2PosIt_overflow s.lam g4
    refine ⟨i4, by simp only []; omega, by simp only []; omega, by simp only []; omega, ?_, by simp only []; omega, ?_⟩
    · intro h1 k
      have h0 : (h2q3m2PosIt s.lam p.n).2 = 0 := by simp only [] at h1; omega
      by_cases hk : k < p.n
      · exact hov p.n h0 k hk
      · simp only []; rw [h2q3m2PosIt_far s.lam p.n k (by omega) p.n le_rfl, gz k (by omega)]; omega
    · intro k hk; simp only []; rw [h2q3m2PosIt_far s.lam p.n k hk p.n le_rfl]; exact gz k hk
  · have hg0 : p.g s = 0 := by
      simp only [TkP.g] at hg ⊢; split_ifs at hg ⊢ <;> simp_all
    by_cases hs : s.se = 1
    · have he : s.em = 0 := by omega
      have hl1 := g1 hs
      obtain ⟨j4, j2⟩ := h2q3m2CsIt_inv s.lam hl1 p.n
      have hcd := h2q3m2CsIt_d s.lam p.n
      have hv : (if p.V (h2q3m2CsIt s.lam p.n).1 = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      simp only [tk, hg0, hs, mul_one, mul_zero, h2q3m2PosIt, he, zero_mul, Nat.sub_zero, Nat.zero_sub, add_zero,
        zero_add, Nat.zero_sub]
      generalize (if p.V (h2q3m2CsIt s.lam p.n).1 = true then 1 else 0) = v at hv ⊢
      generalize hcs : (h2q3m2CsIt s.lam p.n).2 = d at hcd
      refine ⟨fun k => by show (h2q3m2CsIt s.lam p.n).1 k ≤ 4; have := j4 k; omega, ?_, ?_, ?_, ?_, gr, ?_⟩
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
      · intro _ k; exact j4 k
      · intro k hk; show (h2q3m2CsIt s.lam p.n).1 k = 0
        rw [h2q3m2CsIt_far s.lam p.n k hk p.n le_rfl]; exact gz k hk
    · have hs0 : s.se = 0 := by omega
      have := tk_idle p s hg0 hs0
      rw [this]; exact ⟨g4, gem, gse, gsum, g1, gr, gz⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the count of masked sites of a group (machine)

Frame `[a, srow, n, j, c, l, s, z]`; returns `Σ_{k<n} [lam k = 0]·s k` with `lam` at `a`, `s` at `srow`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m2CtPre : List Sm := [.set 4 (k 0)]
def h2q3m2CtBody : List Sm :=
  [.ld 5 (v 0 +' v 3), .ld 6 (v 1 +' v 3), .set 7 (k 0), .cset (.eq (v 5) (k 0)) 7 (v 6),
   .set 4 (v 4 +' v 7)]
def h2q3m2CtPost : List Sm := [.set 0 (v 4)]
def h2q3m2Ct : Stmt :=
  smStmt h2q3m2CtPre ;; (Stmt.for 3 (v 2) (smStmt h2q3m2CtBody) ;; smStmt h2q3m2CtPost)

/-- The count. -/
def h2q3m2Cnt (lam sv : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, if lam k = 0 then sv k else 0

theorem h2q3m2Cnt_le (lam sv : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, sv k ≤ 1) : h2q3m2Cnt lam sv n ≤ n := by
  unfold h2q3m2Cnt
  calc _ ≤ ∑ k ∈ Finset.range n, 1 := Finset.sum_le_sum fun k hk => by
        have := h k (Finset.mem_range.mp hk); split_ifs <;> omega
    _ = n := by simp

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Ct_body (s : SlSt) (a srow j c t sk : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = srow) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = c)
    (hld : s.μ (a+j) = (t : ℕ)) (hls : s.μ (srow+j) = (sk : ℕ)) :
    (smRun E h2q3m2CtBody s).ρ 0 = a ∧ (smRun E h2q3m2CtBody s).ρ 1 = srow ∧
    (smRun E h2q3m2CtBody s).ρ 2 = s.ρ 2 ∧ (smRun E h2q3m2CtBody s).ρ 3 = j ∧
    (smRun E h2q3m2CtBody s).ρ 4 = c + (if t = 0 then sk else 0) ∧
    (smRun E h2q3m2CtBody s).μ = s.μ ∧ (smRun E h2q3m2CtBody s).r = s.r := by
  have e1 : (s.μ (a+j)).toNat = t := by rw [hld]; exact Int.toNat_natCast _
  have e2 : (s.μ (srow+j)).toNat = sk := by rw [hls]; exact Int.toNat_natCast _
  by_cases ht : t = 0
  · simp (config := {decide := true}) [smRun, h2q3m2CtBody, Sm.step, slEv, Cn.b, h0, h1, h3, h4, e1, e2,
      Function.update_apply, ht]
  · simp (config := {decide := true}) [smRun, h2q3m2CtBody, Sm.step, slEv, Cn.b, h0, h1, h3, h4, e1, e2,
      Function.update_apply, ht]

theorem h2q3m2Ct_body_ok (s : SlSt) (a srow j c t sk : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = srow) (h3 : s.ρ 3 = j) (h4 : s.ρ 4 = c)
    (hld : s.μ (a+j) = (t : ℕ)) (hls : s.μ (srow+j) = (sk : ℕ)) (hsk : sk ≤ 1) (hB5 : 5 ≤ B)
    (haB : a+j ≤ B) (hsB : srow+j ≤ B) (hcB : c+1 ≤ B) (hsp : a+j < lim.space) (hsp2 : srow+j < lim.space)
    (hr : ((a+j : ℕ) : ℤ) ∈ s.r) (hr2 : ((srow+j : ℕ) : ℤ) ∈ s.r) :
    smOk E lim P d B h2q3m2CtBody s ∧ smCost E h2q3m2CtBody s ≤ 40 := by
  have e1 : (s.μ (a+j)).toNat = t := by rw [hld]; exact Int.toNat_natCast _
  have e2 : (s.μ (srow+j)).toNat = sk := by rw [hls]; exact Int.toNat_natCast _
  have hn1 : 0 ≤ s.μ (a+j) := by rw [hld]; positivity
  have hn2 : 0 ≤ s.μ (srow+j) := by rw [hls]; positivity
  have hr' : (a:ℤ)+j ∈ s.r := by push_cast at hr; exact hr
  have hr2' : (srow:ℤ)+j ∈ s.r := by push_cast at hr2; exact hr2
  have hB1 : 1 ≤ B := by omega
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m2CtBody]⟩
  by_cases ht : t = 0
  · simp (config := {decide := true}) [smOk, h2q3m2CtBody, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h0, h1, h3, h4,
      e1, e2, Function.update_apply, ht, hr', hr2', hn1, hn2, haB, hsB, hsp, hsp2, hB1, hcB, hsk]
    omega
  · simp (config := {decide := true}) [smOk, h2q3m2CtBody, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h0, h1, h3, h4,
      e1, e2, Function.update_apply, ht, hr', hr2', hn1, hn2, haB, hsB, hsp, hsp2, hB1, hcB, hsk]
    omega

theorem h2q3m2Ct_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m2Ct)
    (a srow n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (lam sv : ℕ → ℕ)
    (hμ : ∀ k < n, μ (a+k) = (lam k : ℕ)) (hs : ∀ k < n, μ (srow+k) = (sv k : ℕ))
    (hs1 : ∀ k < n, sv k ≤ 1) (hlive : m3cells a n ⊆ r0) (hlive2 : m3cells srow n ⊆ r0)
    (hsp : a+n ≤ lim.space) (hsp2 : srow+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(srow : ℤ),(n : ℤ)] μ r0 (50*n+40)
      fun ret μ' r' => ret = ((h2q3m2Cnt lam sv n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB h2q3m2CtPre h2q3m2CtPost h2q3m2CtBody 3
    (v 2) n [a, srow, n] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = srow ∧ s.ρ 2 = n ∧ s.ρ 3 = j ∧ s.ρ 4 = h2q3m2Cnt lam sv j ∧
      s.μ = μ ∧ r0 ⊆ s.r) 10 40 20 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn
  rotate_left
  · simp [smOk, h2q3m2CtPre, Sm.ok, slRok]
  · simp [smCost, Sm.cost, Expr.cost, h2q3m2CtPre]
  · simp only [smRun, h2q3m2CtPre, Sm.step, m3init, slEv, Function.update_apply]
    exact ⟨by simp, by simp, by simp, by simp, by simp [h2q3m2Cnt], by simp, Set.Subset.refl _⟩
  · simp [h2q3m2CtBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    have hld : s.μ (a+j) = (lam j : ℕ) := by rw [im]; exact hμ j hj
    have hls : s.μ (srow+j) = (sv j : ℕ) := by rw [im]; exact hs j hj
    have hc := h2q3m2Cnt_le lam sv j (fun k hk => hs1 k (by omega))
    have hl1 : ((a+j : ℕ) : ℤ) ∈ s.r := ir (hlive ⟨by push_cast; omega, by push_cast; omega⟩)
    have hl2 : ((srow+j : ℕ) : ℤ) ∈ s.r := ir (hlive2 ⟨by push_cast; omega, by push_cast; omega⟩)
    obtain ⟨hok, hcost⟩ := h2q3m2Ct_body_ok (d := d) (B := B) (P := P) (lim := lim) E s a srow j _ _ _ i0 i1 i3 i4
      hld hls (hs1 j hj) hB5 (by omega) (by omega) (by omega) (by omega) (by omega) hl1 hl2
    obtain ⟨b0, b1, b2, b3, b4, bm, br⟩ := h2q3m2Ct_body E s a srow j _ _ _ i0 i1 i3 i4 hld hls
    refine ⟨hok, hcost, ?_⟩
    simp only [Function.update_apply]
    refine ⟨by simp [b0], by simp [b1], by simp [b2, i2], by simp, ?_, by simp [bm, im], by simp [br, ir]⟩
    simp only [b4, if_neg (show (4:ℕ) ≠ 3 by omega), Finset.sum_range_succ, h2q3m2Cnt, ← i4]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, im, ir⟩
    simp [slRok, slEv, i2]
  · rintro s ⟨i0, i1, i2, i3, i4, im, ir⟩
    simp [smOk, h2q3m2CtPost, Sm.ok, slRok, smCost, Sm.cost, Expr.cost]
  refine hI.mono (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, i3, i4, im, ir⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3⟩
  · rw [h1]; simp [smRun, h2q3m2CtPost, Sm.step, slEv, i4]
  · rw [h2]; simp [smRun, h2q3m2CtPost, Sm.step, im]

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
# H2 / Q3, marg `bases` (M2): the validity scan (machine)

Frame `[a, siteTab, capTab, n, nG, en, g, ok, c, cp, srow]`; loop `g < nG*en`; the body calls the
count procedure `pc` on the group's site row. Returns `1` iff every group `g < nG*en` has
`#{k<n : lam k = 0 ∧ site k = 1} ≤ cap g`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m2VlPre : List Sm := [.set 7 (k 1)]
def h2q3m2VlBody (pc : ℕ) : List Sm :=
  [.set 10 (v 1 +' (v 6 *' v 3)), .call pc [v 0, v 10, v 3] 8, .ld 9 (v 2 +' v 6),
   .cset (.lt (v 9) (v 8)) 7 (k 0)]
def h2q3m2VlPost : List Sm := [.set 0 (v 7)]
def h2q3m2Vl (pc : ℕ) : Stmt :=
  smStmt h2q3m2VlPre ;; (Stmt.for 6 (v 4 *' v 5) (smStmt (h2q3m2VlBody pc)) ;; smStmt h2q3m2VlPost)

def h2q3m2LamM (μ : ℕ → ℤ) (a : ℕ) : ℕ → ℕ := fun k => (μ (a+k)).toNat
def h2q3m2SvRow (μ : ℕ → ℤ) (siteTab n g : ℕ) : ℕ → ℕ := fun k => (μ (siteTab+g*n+k)).toNat
def h2q3m2CapM (μ : ℕ → ℤ) (capTab g : ℕ) : ℕ := (μ (capTab+g)).toNat

/-- Group `g` respects its cap. -/
def h2q3m2Good (μ : ℕ → ℤ) (a siteTab capTab n g : ℕ) : Prop :=
  h2q3m2Cnt (h2q3m2LamM μ a) (h2q3m2SvRow μ siteTab n g) n ≤ h2q3m2CapM μ capTab g

instance (μ : ℕ → ℤ) (a siteTab capTab n g : ℕ) : Decidable (h2q3m2Good μ a siteTab capTab n g) := by
  unfold h2q3m2Good; infer_instance

/-- The scan's value after `g` groups. -/
def h2q3m2VlVal (μ : ℕ → ℤ) (a siteTab capTab n g : ℕ) : ℕ :=
  if ∀ g' < g, h2q3m2Good μ a siteTab capTab n g' then 1 else 0

/-- What the environment says of the count procedure. -/
structure M2CtEnv (E : SmEnv) (pc : ℕ) : Prop where
  O : ∀ (x y z : ℕ) (μ : ℕ → ℤ), E.O pc [x, y, z] μ = h2q3m2Cnt (h2q3m2LamM μ x) (h2q3m2LamM μ y) z
  Mf : ∀ (x y z : ℕ) (μ : ℕ → ℤ), E.Mf pc [x, y, z] μ = μ
  Rf : ∀ (x y z : ℕ) (r : Set ℤ), E.Rf pc [x, y, z] r = r
  Tc : ∀ (x y z : ℕ), E.Tc pc [x, y, z] = 50*z+40

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Vl_body (pc : ℕ) (hE : M2CtEnv E pc) (s : SlSt) (a st ct n g okv : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = st) (h2 : s.ρ 2 = ct) (h3 : s.ρ 3 = n) (h6 : s.ρ 6 = g)
    (h7 : s.ρ 7 = okv) :
    (smRun E (h2q3m2VlBody pc) s).ρ 0 = a ∧ (smRun E (h2q3m2VlBody pc) s).ρ 1 = st ∧
    (smRun E (h2q3m2VlBody pc) s).ρ 2 = ct ∧ (smRun E (h2q3m2VlBody pc) s).ρ 3 = n ∧
    (smRun E (h2q3m2VlBody pc) s).ρ 4 = s.ρ 4 ∧ (smRun E (h2q3m2VlBody pc) s).ρ 5 = s.ρ 5 ∧
    (smRun E (h2q3m2VlBody pc) s).ρ 6 = g ∧
    (smRun E (h2q3m2VlBody pc) s).ρ 7 = (if h2q3m2Good s.μ a st ct n g then okv else 0) ∧
    (smRun E (h2q3m2VlBody pc) s).μ = s.μ ∧ (smRun E (h2q3m2VlBody pc) s).r = s.r := by
  have hg : h2q3m2Good s.μ a st ct n g ↔ ¬ ((s.μ (ct + g)).toNat < h2q3m2Cnt (h2q3m2LamM s.μ a)
      (h2q3m2LamM s.μ (st + g * n)) n) := by
    simp only [h2q3m2Good, h2q3m2CapM, not_lt]
    rfl
  by_cases hc : (s.μ (ct + g)).toNat < h2q3m2Cnt (h2q3m2LamM s.μ a) (h2q3m2LamM s.μ (st + g * n)) n
  · have : ¬ h2q3m2Good s.μ a st ct n g := fun h => (hg.mp h) hc
    simp [smRun, h2q3m2VlBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h6, h7, Function.update_apply, hE.O, hE.Mf,
      hE.Rf, hc, this]
  · have : h2q3m2Good s.μ a st ct n g := hg.mpr hc
    simp [smRun, h2q3m2VlBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h6, h7, Function.update_apply, hE.O, hE.Mf,
      hE.Rf, hc, this]


theorem h2q3m2Vl_body_ok (pc : ℕ) (hE : M2CtEnv E pc) (hpc : P[pc]? = some h2q3m2Ct) (hB : (B : ℤ) ≤ lim.word)
    (s : SlSt) (a st ct n nG g okv : ℕ)
    (h0 : s.ρ 0 = a) (h1 : s.ρ 1 = st) (h2 : s.ρ 2 = ct) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = nG) (h6 : s.ρ 6 = g)
    (h7 : s.ρ 7 = okv) (hg : g < nG) (hd : d < lim.depth) (hB5 : 5 ≤ B) (hsB : lim.space ≤ B)
    (hμa : ∀ k < n, 0 ≤ s.μ (a+k)) (hμs : ∀ k < n, 0 ≤ s.μ (st+g*n+k) ∧ s.μ (st+g*n+k) ≤ 1)
    (hcap : 0 ≤ s.μ (ct+g)) (hspa : a+n ≤ lim.space) (hsps : st+nG*n ≤ lim.space) (hspc : ct+nG ≤ lim.space)
    (hn : (n : ℤ) ≤ lim.word)
    (hla : m3cells a n ⊆ s.r) (hls : m3cells (st+g*n) n ⊆ s.r) (hlc : ((ct+g : ℕ) : ℤ) ∈ s.r) :
    smOk E lim P d B (h2q3m2VlBody pc) s ∧ smCost E (h2q3m2VlBody pc) s ≤ 50*n+120 := by
  have hgn : g*n+n ≤ nG*n := by nlinarith
  refine ⟨?_, ?_⟩
  · simp only [smOk, Sm.ok, smRun, Sm.step, h2q3m2VlBody, slEv, slRok, Cn.ok, Cn.b, h0, h1, h2, h3, h6,
      Function.update_apply, List.map_cons, List.map_nil, hE.O, hE.Mf, hE.Rf, hE.Tc]
    simp (config := {decide := true})
    have hgB : g*n+n ≤ B := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨⟨trivial, trivial, trivial⟩, hd, ?_⟩, by omega, by omega,
      by push_cast; exact hlc, hcap⟩
    intro r0 hr0
    have hC := h2q3m2Ct_imeets (d := d+1) (B := B) (P := P) E hB hpc a (st+g*n) n s.μ r0 (h2q3m2LamM s.μ a)
      (h2q3m2LamM s.μ (st+g*n))
      (fun k hk => by simp only [h2q3m2LamM]; exact (Int.toNat_of_nonneg (hμa k hk)).symm)
      (fun k hk => by simp only [h2q3m2LamM]; exact (Int.toNat_of_nonneg (hμs k hk).1).symm)
      (fun k hk => by simp only [h2q3m2LamM]; have := hμs k hk; omega)
      (hla.trans hr0) (hls.trans hr0) (by omega) (by omega) hsB hB5 hn
    simpa using hC.mono le_rfl (fun _ _ _ h => ⟨h.1, h.2.1, hr0.trans h.2.2⟩)
  · simp [smCost, Sm.cost, Sm.step, slEv, Expr.cost, Cn.cost, h2q3m2VlBody, hE.Tc, h0, h1, h2, h3, h6,
      Function.update_apply, List.map_cons, List.map_nil]
    omega

theorem h2q3m2VlVal_succ (μ : ℕ → ℤ) (a st ct n g : ℕ) :
    h2q3m2VlVal μ a st ct n (g+1) = if h2q3m2Good μ a st ct n g then h2q3m2VlVal μ a st ct n g else 0 := by
  unfold h2q3m2VlVal
  by_cases hg : h2q3m2Good μ a st ct n g
  · by_cases hv : ∀ g' < g, h2q3m2Good μ a st ct n g'
    · rw [if_pos (fun g' hg' => by rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with h | h
                                   · exact hv g' h
                                   · exact h ▸ hg), if_pos hg, if_pos hv]
    · rw [if_neg (fun h => hv fun g' hg' => h g' (by omega)), if_pos hg, if_neg hv]
  · rw [if_neg (fun h => hg (h g (by omega))), if_neg hg]

theorem h2q3m2Vl_imeets (E : SmEnv) {p pc : ℕ} (hE : M2CtEnv E pc) (hpc : P[pc]? = some h2q3m2Ct)
    (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (h2q3m2Vl pc)) (hd : d < lim.depth)
    (a st ct n nG en : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hen : en ≤ 1)
    (hμa : ∀ k < n, 0 ≤ μ (a+k)) (hμs : ∀ g < nG, ∀ k < n, 0 ≤ μ (st+g*n+k) ∧ μ (st+g*n+k) ≤ 1)
    (hcap : ∀ g < nG, 0 ≤ μ (ct+g))
    (hla : m3cells a n ⊆ r0) (hls : m3cells st (nG*n) ⊆ r0) (hlc : m3cells ct nG ⊆ r0)
    (hspa : a+n ≤ lim.space) (hsps : st+nG*n ≤ lim.space) (hspc : ct+nG ≤ lim.space)
    (hsB : lim.space ≤ B) (hB5 : 5 ≤ B) (hn : (n : ℤ) ≤ lim.word) (hnG : (nG : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(st : ℤ),(ct : ℤ),(n : ℤ),(nG : ℤ),(en : ℤ)] μ r0 ((nG*en)*(50*n+140)+60)
      fun ret μ' r' => ret = ((h2q3m2VlVal μ a st ct n (nG*en) : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hNn : nG*en ≤ nG := by nlinarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB h2q3m2VlPre h2q3m2VlPost (h2q3m2VlBody pc) 6
    (v 4 *' v 5) (nG*en) [a, st, ct, n, nG, en] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = st ∧ s.ρ 2 = ct ∧ s.ρ 3 = n ∧ s.ρ 4 = nG ∧ s.ρ 5 = en ∧ s.ρ 6 = j ∧
      s.ρ 7 = h2q3m2VlVal μ a st ct n j ∧ s.μ = μ ∧ r0 ⊆ s.r) 10 (50*n+120) 20 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by
        have : (nG*en : ℤ) ≤ nG := by exact_mod_cast hNn
        omega)
  rotate_left
  · simp [smOk, h2q3m2VlPre, Sm.ok, slRok]; omega
  · simp [smCost, Sm.cost, Expr.cost, h2q3m2VlPre]
  · simp only [smRun, h2q3m2VlPre, Sm.step, m3init, slEv, Function.update_apply]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp [h2q3m2VlVal], by simp,
      Set.Subset.refl _⟩
  · simp [h2q3m2VlBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, i5, i6, i7, im, ir⟩
    have hjG : j < nG := by omega
    have hgn : j*n+n ≤ nG*n := by nlinarith
    have hsμ : s.μ = μ := im
    obtain ⟨hok, hcost⟩ := h2q3m2Vl_body_ok (d := d) (B := B) (P := P) (lim := lim) E pc hE hpc hB s a st ct n nG j _
      i0 i1 i2 i3 i4 i6 i7 hjG hd hB5 hsB (fun k hk => by rw [im]; exact hμa k hk)
      (fun k hk => by rw [im]; exact hμs j hjG k hk) (by rw [im]; exact hcap j hjG) hspa hsps hspc hn
      (fun z hz => ir (hla hz)) (fun z hz => ir (hls ⟨by have := hz.1; push_cast at this ⊢; nlinarith,
        by have := hz.2; push_cast at this ⊢; nlinarith⟩))
      (ir (hlc ⟨by push_cast; omega, by push_cast; omega⟩))
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, bm, br⟩ := h2q3m2Vl_body E pc hE s a st ct n j _ i0 i1 i2 i3 i6 i7
    refine ⟨hok, hcost, ?_⟩
    simp only [Function.update_apply]
    refine ⟨by simp [b0], by simp [b1], by simp [b2], by simp [b3], by simp [b4, i4], by simp [b5, i5],
      by simp, ?_, by simp [bm, im], by simp [br, ir]⟩
    simp only [b7, if_neg (show (7:ℕ) ≠ 6 by omega), h2q3m2VlVal_succ, i7, hsμ]
  · rintro j hj s ⟨i0, i1, i2, i3, i4, i5, i6, i7, im, ir⟩
    simp only [slRok, slEv, i4, i5]
    refine ⟨⟨trivial, trivial, by omega⟩, by simp⟩
  · rintro s ⟨i0, i1, i2, i3, i4, i5, i6, i7, im, ir⟩
    simp [smOk, h2q3m2VlPost, Sm.ok, slRok, smCost, Sm.cost, Expr.cost]
  refine hI.mono (by simp [Expr.cost]; nlinarith) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, i3, i4, i5, i6, i7, im, ir⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3⟩
  · rw [h1]; simp [smRun, h2q3m2VlPost, Sm.step, slEv, i7]
  · rw [h2]; simp [smRun, h2q3m2VlPost, Sm.step, im]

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
# H2 / Q3, marg `bases` (M2): fill the letter array with ones (machine)

Frame `[a, n, j]`; `mem[a..a+n) := 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m2FlBody : List Sm := [.st (v 0 +' v 2) (k 1)]
def h2q3m2Fl : Stmt := smStmt [] ;; (Stmt.for 2 (v 1) (smStmt h2q3m2FlBody) ;; smStmt [])

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3m2Fl_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m2Fl)
    (a n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : a+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(n : ℤ)] μ r0 (30*n+30)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = m2put μ a n (fun _ => 1) ∧ r0 ⊆ r' ∧ m3cells a n ⊆ r' := by
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) E hB [] [] h2q3m2FlBody 2 (v 1) n [a, n] μ r0 hp
    (fun j s => s.ρ 0 = a ∧ s.ρ 1 = n ∧ s.ρ 2 = j ∧ s.μ = m2put μ a j (fun _ => 1) ∧ r0 ⊆ s.r ∧
      m3cells a j ⊆ s.r) 10 20 10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn
  rotate_left
  · simp [smOk]
  · simp [smCost]
  · simp only [smRun, m3init, slEv, Function.update_apply]
    refine ⟨by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m2put]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  · simp [h2q3m2FlBody, Sm.dest]
  · rintro j hj s ⟨i0, i1, i2, im, ir, ic⟩
    simp only [smOk, h2q3m2FlBody, Sm.ok, Sm.step, smRun, slEv, slRok, i0, i2, Function.update_apply]
    refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost], ?_⟩
    · and_intros <;> first | omega | trivial
    refine ⟨by simp [i0], by simp [i1], by simp, ?_, ir.trans (Set.subset_insert _ _), ?_⟩
    · rw [im]; funext z
      by_cases hz : z = a+j
      · subst hz; simp [m2put]
      · rw [Function.update_of_ne hz]; simp only [m2put]
        by_cases h3 : a ≤ z ∧ z < a+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((a+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (ic ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
  · rintro j hj s ⟨i0, i1, i2, im, ir, ic⟩
    simp [slRok, slEv, i1]
  · rintro s ⟨i0, i1, i2, im, ir, ic⟩
    simp [smOk, smCost]
  refine hI.mono (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨s, ⟨i0, i1, i2, im, ir, ic⟩, h1, h2, h3⟩
  refine ⟨?_, ?_, ir.trans h3, ?_⟩
  · rw [h1]; simp [smRun, i0]
  · rw [h2]; simpa [smRun] using im
  · intro z hz; exact h3 (ic hz)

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
# H2 / Q3, marg `bases` (M2): the environment of the calls of `Main`

Procedure offsets from the library base `b`: `b+1` position scan, `b+2` code scan, `b+3` group count,
`b+4` validity scan, `b+5` zeroing, `b+6` row accumulation, `b+7` fill with ones.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def m2E (b : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = b+1 then (1 - (h2q3m2PosIt (h2q3m2LamM μ (args.getD 0 0)) (args.getD 1 0 * args.getD 2 0)).2) * args.getD 2 0
    else if p = b+2 then (1 - (h2q3m2CsIt (h2q3m2LamM μ (args.getD 0 0)) (args.getD 1 0 * args.getD 2 0)).2) * args.getD 2 0
    else if p = b+3 then h2q3m2Cnt (h2q3m2LamM μ (args.getD 0 0)) (h2q3m2LamM μ (args.getD 1 0)) (args.getD 2 0)
    else if p = b+4 then h2q3m2VlVal μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0)
      (args.getD 4 0 * args.getD 5 0)
    else args.getD 0 0
  Mf := fun p args μ =>
    if p = b+1 then m2put μ (args.getD 0 0) (args.getD 1 0)
      (h2q3m2PosIt (h2q3m2LamM μ (args.getD 0 0)) (args.getD 1 0 * args.getD 2 0)).1
    else if p = b+2 then m2put μ (args.getD 0 0) (args.getD 1 0)
      (h2q3m2CsIt (h2q3m2LamM μ (args.getD 0 0)) (args.getD 1 0 * args.getD 2 0)).1
    else if p = b+5 then m3zeroMem μ (args.getD 0 0) (args.getD 1 0)
    else if p = b+6 then m2put μ (args.getD 2 0) (args.getD 5 0)
      (h2q3m2RwIt (h2q3m2LamM μ (args.getD 1 0)) (h2q3m2LamM μ (args.getD 0 0)) (args.getD 3 0)
        (args.getD 3 0 * args.getD 4 0))
    else if p = b+7 then m2put μ (args.getD 0 0) (args.getD 1 0) (fun _ => 1)
    else μ
  Rf := fun p args r =>
    if p = b+5 then r ∪ m3cells (args.getD 0 0) (args.getD 1 0)
    else if p = b+7 then r ∪ m3cells (args.getD 0 0) (args.getD 1 0) else r
  Tc := fun p args =>
    if p = b+1 then 90*(args.getD 1 0 * args.getD 2 0)+60
    else if p = b+2 then 90*(args.getD 1 0 * args.getD 2 0)+60
    else if p = b+3 then 50*args.getD 2 0+40
    else if p = b+4 then (args.getD 4 0 * args.getD 5 0)*(50*args.getD 3 0+140)+60
    else if p = b+5 then 13*args.getD 1 0+6
    else if p = b+6 then 70*(args.getD 3 0 * args.getD 4 0)+60
    else if p = b+7 then 30*args.getD 1 0+30 else 0

theorem m2E_ct (b : ℕ) : M2CtEnv (m2E b) (b+3) where
  O := fun x y z μ => by simp [m2E]
  Mf := fun x y z μ => by simp [m2E]
  Rf := fun x y z r => by simp [m2E]
  Tc := fun x y z => by simp [m2E]

theorem h2q3m2PosIt_cong (n : ℕ) (l l' : ℕ → ℕ) (h : ∀ k < n, l k = l' k) : ∀ j ≤ n,
    (h2q3m2PosIt l j).2 = (h2q3m2PosIt l' j).2 ∧ ∀ k < n, (h2q3m2PosIt l j).1 k = (h2q3m2PosIt l' j).1 k
  | 0, _ => ⟨by simp [h2q3m2PosIt], fun k hk => by simpa [h2q3m2PosIt] using h k hk⟩
  | j+1, hj => by
    obtain ⟨ih1, ih2⟩ := h2q3m2PosIt_cong n l l' h j (by omega)
    have e := ih2 j (by omega)
    simp only [h2q3m2PosIt, h2q3m2PosStepM, ih1, e]
    refine ⟨?_, fun k hk => ?_⟩
    · split_ifs <;> first | rfl | exact ih1
    · by_cases hkj : k = j
      · subst hkj; split_ifs <;> simp_all
      · split_ifs <;> simp [Function.update_of_ne hkj, ih2 k hk]

theorem h2q3m2CsIt_cong (n : ℕ) (l l' : ℕ → ℕ) (h : ∀ k < n, l k = l' k) : ∀ j ≤ n,
    (h2q3m2CsIt l j).2 = (h2q3m2CsIt l' j).2 ∧ ∀ k < n, (h2q3m2CsIt l j).1 k = (h2q3m2CsIt l' j).1 k
  | 0, _ => ⟨by simp [h2q3m2CsIt], fun k hk => by simpa [h2q3m2CsIt] using h k hk⟩
  | j+1, hj => by
    obtain ⟨ih1, ih2⟩ := h2q3m2CsIt_cong n l l' h j (by omega)
    have e := ih2 j (by omega)
    simp only [h2q3m2CsIt, h2q3m2CsStepM, ih1, e]
    refine ⟨?_, fun k hk => ?_⟩
    · split_ifs <;> first | rfl | exact ih1
    · by_cases hkj : k = j
      · subst hkj; split_ifs <;> simp_all
      · split_ifs <;> simp [Function.update_of_ne hkj, ih2 k hk]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the `Sm.ok` of every call of `Main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (b : ℕ)

theorem m2put_congr (μ : ℕ → ℤ) (a n : ℕ) (l l' : ℕ → ℕ) (h : ∀ k < n, l k = l' k) :
    m2put μ a n l = m2put μ a n l' := by
  funext z; simp only [m2put]
  split_ifs with hz
  · rw [h _ (by omega)]
  · rfl

theorem m2ok_ps (hP : P[b+1]? = some h2q3m2Ps) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (i j k x a n en : ℕ) (lam : ℕ → ℕ) (hi : s.ρ i = a) (hj : s.ρ j = n) (hk : s.ρ k = en)
    (hμ : ∀ k < n, s.μ (a+k) = (lam k : ℕ)) (hl4 : ∀ k, lam k ≤ 4) (hen : en ≤ 1)
    (hlive : m3cells a n ⊆ s.r) (hsp : a+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    Sm.ok (m2E b) lim P d B (.call (b+1) [v i, v j, v k] x) s := by
  have hl : ∀ k < n, h2q3m2LamM s.μ a k = lam k := fun k hk => by
    simp only [h2q3m2LamM]; rw [hμ k hk]; exact Int.toNat_natCast _
  have hc := h2q3m2PosIt_cong n (h2q3m2LamM s.μ a) lam hl
  refine ⟨fun e he => ?_, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> trivial
  · simp [m2E, hi, hj, hk, slEv]
  · have hm : List.map (slEv s.ρ) [v i, v j, v k] = [a, n, en] := by simp [slEv, hi, hj, hk]
    rw [hm]
    have := h2q3m2Ps_imeets (d := d+1) (B := B) (P := P) (m2E b) hB hP a n en s.μ r0 lam hμ hl4 hen
      (hlive.trans hr0) hsp hsB hB5 hn
    simp only [m2E, List.getD_cons_zero, List.getD_cons_succ, if_true, List.map, show b+1 ≠ b+5 by omega,
      show b+1 ≠ b+7 by omega, if_false]
    have hNn : n*en ≤ n := by nlinarith
    obtain ⟨c1, c2⟩ := hc (n*en) hNn
    refine this.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by rw [h1, c1], ?_, hr0.trans h3⟩
    rw [h2]; exact m2put_congr _ _ _ _ _ (fun k hk => (c2 k hk).symm)

theorem m2ok_cs (hP : P[b+2]? = some h2q3m2Cs) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (i j k x a n en : ℕ) (lam : ℕ → ℕ) (hi : s.ρ i = a) (hj : s.ρ j = n) (hk : s.ρ k = en)
    (hμ : ∀ k < n, s.μ (a+k) = (lam k : ℕ)) (hl1 : en = 1 → ∀ k, lam k ≤ 1) (hen : en ≤ 1)
    (hlive : m3cells a n ⊆ s.r) (hsp : a+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) :
    Sm.ok (m2E b) lim P d B (.call (b+2) [v i, v j, v k] x) s := by
  have hl : ∀ k < n, h2q3m2LamM s.μ a k = lam k := fun k hk => by
    simp only [h2q3m2LamM]; rw [hμ k hk]; exact Int.toNat_natCast _
  have hc := h2q3m2CsIt_cong n (h2q3m2LamM s.μ a) lam hl
  refine ⟨fun e he => ?_, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> trivial
  · simp [m2E, hi, hj, hk, slEv]
  · have hm : List.map (slEv s.ρ) [v i, v j, v k] = [a, n, en] := by simp [slEv, hi, hj, hk]
    rw [hm]
    have := h2q3m2Cs_imeets (d := d+1) (B := B) (P := P) (m2E b) hB hP a n en s.μ r0 lam hμ hl1 hen
      (hlive.trans hr0) hsp hsB hB5 hn
    simp only [m2E, List.getD_cons_zero, List.getD_cons_succ, if_true, List.map, show b+2 ≠ b+1 by omega,
      show b+2 ≠ b+5 by omega, show b+2 ≠ b+7 by omega, if_false]
    have hNn : n*en ≤ n := by nlinarith
    obtain ⟨c1, c2⟩ := hc (n*en) hNn
    refine this.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by rw [h1, c1], ?_, hr0.trans h3⟩
    rw [h2]; exact m2put_congr _ _ _ _ _ (fun k hk => (c2 k hk).symm)

theorem m2ok_zero (hP : P[b+5]? = some h2q3m3Zero) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (i j x a len : ℕ) (hi : s.ρ i = a) (hj : s.ρ j = len) (hsp : a+len ≤ lim.space) (hsB : lim.space ≤ B)
    (hn : (len : ℤ) ≤ lim.word) :
    Sm.ok (m2E b) lim P d B (.call (b+5) [v i, v j] x) s := by
  refine ⟨fun e he => ?_, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · simp [m2E, hi, hj, slEv]
  · have hm : List.map (slEv s.ρ) [v i, v j] = [a, len] := by simp [slEv, hi, hj]
    rw [hm]
    have := h2q3m3Zero_imeets (d := d+1) (B := B) (P := P) (m2E b) hB hP a len s.μ r0 hsp hsB hn
    simp [m2E]
    refine this.mono (by simp [m2E]) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    exact ⟨hr0.trans h3, h4⟩


theorem h2q3m2RwIt_cong (n : ℕ) (p p' l l' : ℕ → ℕ) (hp : ∀ k < n, p k = p' k) (hl : ∀ k < n, l k = l' k) :
    ∀ j ≤ n, h2q3m2RwIt p l n j = h2q3m2RwIt p' l' n j
  | 0, _ => rfl
  | j+1, hj => by
    have ih := h2q3m2RwIt_cong n p p' l l' hp hl j (by omega)
    simp only [h2q3m2RwIt, ih, hp (n-1-j) (by omega), hl (n-1-j) (by omega)]

theorem m2ok_rw (hP : P[b+6]? = some h2q3m2Rw) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (i1 i2 i3 i4 i5 i6 x a pt ra n en F : ℕ) (part lam : ℕ → ℕ)
    (h1 : s.ρ i1 = a) (h2 : s.ρ i2 = pt) (h3 : s.ρ i3 = ra) (h4 : s.ρ i4 = n) (h5 : s.ρ i5 = en)
    (h6 : s.ρ i6 = F)
    (hpart : ∀ k < n, s.μ (pt+k) = (part k : ℕ) ∧ (en = 1 → part k < F)) (hlam : ∀ k < n, s.μ (a+k) = (lam k : ℕ))
    (hl4 : ∀ k, lam k ≤ 4) (hrow : ∀ f < F, s.μ (ra+f) = 0) (hen : en ≤ 1)
    (hlp : m3cells pt n ⊆ s.r) (hla : m3cells a n ⊆ s.r) (hlr : m3cells ra F ⊆ s.r)
    (hd1 : pt+n ≤ ra) (hd2 : a+n ≤ ra ∨ ra+F ≤ a)
    (hsp1 : pt+n ≤ lim.space) (hsp2 : a+n ≤ lim.space) (hsp3 : ra+F ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^n ≤ B) (hB5 : 5 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    Sm.ok (m2E b) lim P d B (.call (b+6) [v i1, v i2, v i3, v i4, v i5, v i6] x) s := by
  have hl : ∀ k < n, h2q3m2LamM s.μ a k = lam k := fun k hk => by
    simp only [h2q3m2LamM]; rw [hlam k hk]; exact Int.toNat_natCast _
  have hpp : ∀ k < n, h2q3m2LamM s.μ pt k = part k := fun k hk => by
    simp only [h2q3m2LamM]; rw [(hpart k hk).1]; exact Int.toNat_natCast _
  refine ⟨fun e he => ?_, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [m2E, h1, h2, h3, h4, h5, h6, slEv]
  · have hm : List.map (slEv s.ρ) [v i1, v i2, v i3, v i4, v i5, v i6] = [a, pt, ra, n, en, F] := by
      simp [slEv, h1, h2, h3, h4, h5, h6]
    rw [hm]
    have := h2q3m2Rw_imeets (d := d+1) (B := B) (P := P) (m2E b) hB hP a pt ra n F en s.μ r0 part lam hpart hlam
      hl4 hrow hen (hlp.trans hr0) (hla.trans hr0) (hlr.trans hr0) hd1 hd2 hsp1 hsp2 hsp3 hsB hw hB5 hn
    simp [m2E]
    have hNn : n*en ≤ n := by nlinarith
    refine this.mono (by simp) ?_
    rintro ret μ' r' ⟨c1, c2, c3⟩
    refine ⟨c1, ?_, hr0.trans c3⟩
    rw [c2]
    exact m2put_congr _ _ _ _ _ (fun k hk => by
      rw [h2q3m2RwIt_cong n (h2q3m2LamM s.μ pt) part (h2q3m2LamM s.μ a) lam hpp hl _ hNn])

theorem m2ok_vl (hP : P[b+4]? = some (h2q3m2Vl (b+3))) (hPc : P[b+3]? = some h2q3m2Ct)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (s : SlSt)
    (i1 i2 i3 i4 i5 i6 x a st ct n nG en : ℕ) (h1 : s.ρ i1 = a) (h2 : s.ρ i2 = st) (h3 : s.ρ i3 = ct)
    (h4 : s.ρ i4 = n) (h5 : s.ρ i5 = nG) (h6 : s.ρ i6 = en) (hen : en ≤ 1)
    (hμa : ∀ k < n, 0 ≤ s.μ (a+k)) (hμs : ∀ g < nG, ∀ k < n, 0 ≤ s.μ (st+g*n+k) ∧ s.μ (st+g*n+k) ≤ 1)
    (hcap : ∀ g < nG, 0 ≤ s.μ (ct+g))
    (hla : m3cells a n ⊆ s.r) (hls : m3cells st (nG*n) ⊆ s.r) (hlc : m3cells ct nG ⊆ s.r)
    (hspa : a+n ≤ lim.space) (hsps : st+nG*n ≤ lim.space) (hspc : ct+nG ≤ lim.space)
    (hsB : lim.space ≤ B) (hB5 : 5 ≤ B) (hn : (n : ℤ) ≤ lim.word) (hnG : (nG : ℤ) ≤ lim.word) :
    Sm.ok (m2E b) lim P d B (.call (b+4) [v i1, v i2, v i3, v i4, v i5, v i6] x) s := by
  refine ⟨fun e he => ?_, by omega, ?_, fun r0 hr0 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [m2E, h1, h2, h3, h4, h5, h6, slEv]
  · have hm : List.map (slEv s.ρ) [v i1, v i2, v i3, v i4, v i5, v i6] = [a, st, ct, n, nG, en] := by
      simp [slEv, h1, h2, h3, h4, h5, h6]
    rw [hm]
    have := h2q3m2Vl_imeets (d := d+1) (B := B) (P := P) (m2E b) (m2E_ct b) hPc hB hP hd a st ct n nG en s.μ r0 hen
      hμa hμs hcap (hla.trans hr0) (hls.trans hr0) (hlc.trans hr0) hspa hsps hspc hsB hB5 hn hnG
    simp [m2E]
    refine this.mono (by simp) ?_
    rintro ret μ' r' ⟨c1, c2, c3⟩
    exact ⟨c1, c2, hr0.trans c3⟩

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
# H2 / Q3, marg `bases` (M2): the main procedure (code) and its memory model
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Header decode, the fill of the letter array and the initial mode. -/
def h2q3m2MnPre (b : ℕ) : List Sm :=
  [.ld 3 (v 0 +' k 1), .ld 4 (v 3 +' k 1), .ld 5 (v 3 +' k 2), .ld 6 (v 3 +' k 3), .ld 7 (v 4 +' k 5),
   .ld 8 (v 5), .ld 9 (v 5 +' k 1), .ld 10 (v 5 +' k 2), .ld 11 (v 5 +' k 3), .ld 12 (v 6),
   .ld 13 (v 6 +' k 4), .set 14 (v 13 +' (v 1 *' v 8)), .set 15 (v 2 +' (v 7 *' v 12)),
   .call (b+7) [v 15, v 8] 16, .set 17 (k 1), .set 18 (k 0), .set 19 (k 0)]

def h2q3m2MnA : List Sm :=
  [.set 21 (v 17), .cset (.lt (v 7) (v 19 +' k 1)) 21 (k 0), .set 22 (v 2 +' (v 19 *' v 12)),
   .set 23 (v 12 *' v 21)]
def h2q3m2MnZ (b : ℕ) : List Sm := [.call (b+5) [v 22, v 23] 24]
def h2q3m2MnW (b : ℕ) : List Sm := [.call (b+6) [v 15, v 14, v 22, v 8, v 21, v 23] 24]
def h2q3m2MnP (b : ℕ) : List Sm := [.call (b+1) [v 15, v 8, v 21] 25, .set 19 (v 19 +' v 21)]
def h2q3m2MnC (b : ℕ) : List Sm := [.call (b+2) [v 15, v 8, v 18] 26]
def h2q3m2MnV (b : ℕ) : List Sm := [.call (b+4) [v 15, v 10, v 11, v 8, v 9, v 18] 27]
def h2q3m2MnU : List Sm :=
  [.set 28 (k 1 -' v 26), .set 28 (v 28 *' v 18), .set 28 (v 28 *' v 27), .set 29 (v 18 *' v 26),
   .set 30 (v 17 -' v 25), .set 17 (v 30 +' v 28), .set 31 (v 18 -' v 29), .set 31 (v 31 -' v 28),
   .set 18 (v 31 +' v 25)]
def h2q3m2MnBody (b : ℕ) : List Sm :=
  h2q3m2MnA ++ h2q3m2MnZ b ++ h2q3m2MnW b ++ h2q3m2MnP b ++ h2q3m2MnC b ++ h2q3m2MnV b ++ h2q3m2MnU

def h2q3m2Mn (b : ℕ) : Stmt :=
  smStmt (h2q3m2MnPre b) ;; (Stmt.for 20 (k 2 *' v 7) (smStmt (h2q3m2MnBody b)) ;; smStmt [])

/-- The static configuration of the loop. -/
structure M2Cfg (lim : Limits) (B : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ)
    (part : ℕ → ℕ) : Prop where
  space : bw+count*F+n ≤ lim.space
  spB : lim.space ≤ B
  B5 : 5 ≤ B
  hw : 5^n ≤ B
  Fn : F ≤ n
  nGn : nG ≤ n+1
  count1 : 1 ≤ count
  part : ∀ k < n, μ0 (pt+k) = (part k : ℕ) ∧ part k < F
  sites : ∀ g < nG, ∀ k < n, 0 ≤ μ0 (st+g*n+k) ∧ μ0 (st+g*n+k) ≤ 1
  caps : ∀ g < nG, 0 ≤ μ0 (ct+g)
  lp : m3cells pt n ⊆ r0
  ls : m3cells st (nG*n) ⊆ r0
  lc : m3cells ct nG ⊆ r0
  dp : pt+n ≤ bw
  ds : st+nG*n ≤ bw
  dc : ct+nG ≤ bw
  sp : pt+n ≤ lim.space
  ss : st+nG*n ≤ lim.space
  sc : ct+nG ≤ lim.space

/-- The memory of a tick state. -/
def m2Mem (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S : TkS) : ℕ → ℤ := fun z =>
  if lamA ≤ z ∧ z < lamA+n then ((S.lam (z-lamA) : ℕ) : ℤ)
  else if bw ≤ z ∧ z < bw+S.ridx*F then ((S.rows (z-bw) : ℕ) : ℤ) else μ0 z

/-- The validity test of the search. -/
def m2V (μ0 : ℕ → ℤ) (st ct n nG : ℕ) (lam : ℕ → ℕ) : Bool :=
  decide (∀ g < nG, h2q3m2Cnt lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the blocks of one tick (A: gate, U: mode update)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m2A_run (s : SlSt) (bw count F em ridx : ℕ) (h2 : s.ρ 2 = bw) (h7 : s.ρ 7 = count) (h12 : s.ρ 12 = F)
    (h17 : s.ρ 17 = em) (h19 : s.ρ 19 = ridx) (hem : em ≤ 1) :
    (smRun E h2q3m2MnA s).ρ 21 = (if em = 1 then (if count < ridx+1 then 0 else 1) else 0) ∧
    (smRun E h2q3m2MnA s).ρ 22 = bw + ridx*F ∧
    (smRun E h2q3m2MnA s).ρ 23 = F * (if em = 1 then (if count < ridx+1 then 0 else 1) else 0) ∧
    (∀ x, x ≠ 21 → x ≠ 22 → x ≠ 23 → (smRun E h2q3m2MnA s).ρ x = s.ρ x) ∧
    (smRun E h2q3m2MnA s).μ = s.μ ∧ (smRun E h2q3m2MnA s).r = s.r := by
  rcases (by omega : em = 0 ∨ em = 1) with rfl | rfl <;> by_cases hc : count < ridx+1 <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (intro x h1 h2' h3
     simp (config := {decide := true}) [smRun, h2q3m2MnA, Sm.step, slEv, Cn.b, h2, h7, h12, h17, h19, hc,
       Function.update_apply, h1, h2', h3])
  | simp (config := {decide := true}) [smRun, h2q3m2MnA, Sm.step, slEv, Cn.b, h2, h7, h12, h17, h19, hc,
       Function.update_apply]

theorem m2A_ok (s : SlSt) (bw count F em ridx : ℕ) (h2 : s.ρ 2 = bw) (h7 : s.ρ 7 = count) (h12 : s.ρ 12 = F)
    (h17 : s.ρ 17 = em) (h19 : s.ρ 19 = ridx) (hB1 : 1 ≤ B) (hr1 : ridx+1 ≤ B) (hrB : bw+ridx*F ≤ B)
    (hF : F ≤ B) (hc : count ≤ B) (hem : em ≤ 1) :
    smOk E lim P d B h2q3m2MnA s ∧ smCost E h2q3m2MnA s ≤ 60 := by
  have h0 : 0 ≤ B := Nat.zero_le _
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m2MnA]⟩
  have hFg : ∀ g, g ≤ 1 → F*g ≤ B := fun g hg => by nlinarith
  have hem0 : em = 0 ∨ em = 1 := by omega
  have hrF : ridx*F ≤ B := by omega
  rcases hem0 with rfl | rfl <;> by_cases hc' : count < ridx+1 <;>
  simp (config := {decide := true}) [smOk, h2q3m2MnA, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h2, h7, h12, h17, h19,
    hc', Function.update_apply, hB1, hr1, hrB, hF, hc, hrF]

theorem m2U_run (s : SlSt) (em se c ov v : ℕ) (h17 : s.ρ 17 = em) (h18 : s.ρ 18 = se) (h25 : s.ρ 25 = c)
    (h26 : s.ρ 26 = ov) (h27 : s.ρ 27 = v) :
    (smRun E h2q3m2MnU s).ρ 17 = em - c + se*(1-ov)*v ∧
    (smRun E h2q3m2MnU s).ρ 18 = se - se*ov - se*(1-ov)*v + c ∧
    (∀ x, x ≠ 17 → x ≠ 18 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → (smRun E h2q3m2MnU s).ρ x = s.ρ x) ∧
    (smRun E h2q3m2MnU s).μ = s.μ ∧ (smRun E h2q3m2MnU s).r = s.r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [smRun, h2q3m2MnU, Sm.step, slEv, Cn.b, h17, h18, h25, h26, h27,
      Function.update_apply]
    left; ring
  · simp (config := {decide := true}) [smRun, h2q3m2MnU, Sm.step, slEv, Cn.b, h17, h18, h25, h26, h27,
      Function.update_apply]
    rw [Nat.mul_comm (1-ov) se]
  · intro x h1 h2 h3 h4 h5 h6
    simp (config := {decide := true}) [smRun, h2q3m2MnU, Sm.step, slEv, Cn.b, h17, h18, h25, h26, h27,
      Function.update_apply, h1, h2, h3, h4, h5, h6]
  · simp [smRun, h2q3m2MnU, Sm.step]
  · simp [smRun, h2q3m2MnU, Sm.step]

theorem m2U_ok (s : SlSt) (em se c ov v : ℕ) (h17 : s.ρ 17 = em) (h18 : s.ρ 18 = se) (h25 : s.ρ 25 = c)
    (h26 : s.ρ 26 = ov) (h27 : s.ρ 27 = v) (hem : em ≤ 1) (hse : se ≤ 1) (hc : c ≤ 1) (hov : ov ≤ 1)
    (hv : v ≤ 1) (hce : c ≤ em) (hos : ov ≤ se) (hB : 4 ≤ B) :
    smOk E lim P d B h2q3m2MnU s ∧ smCost E h2q3m2MnU s ≤ 90 := by
  refine ⟨?_, by simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m2MnU]⟩
  have h0 : 0 ≤ B := Nat.zero_le _
  interval_cases em <;> interval_cases se <;> interval_cases c <;> interval_cases ov <;> interval_cases v <;>
  first | omega | simp (config := {decide := true}) [smOk, h2q3m2MnU, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h17, h18, h25,
    h26, h27, Function.update_apply, hB]
  all_goals omega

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
# H2 / Q3, marg `bases` (M2): the header decode of `Main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

/-- Header cells read by `Main`. -/
structure M2Hdr (μ : ℕ → ℤ) (r0a : ℕ) (rd ra dsc geo count n nG st ct F pT : ℕ) : Prop where
  c1 : μ (r0a+1) = rd
  c2 : μ (rd+1) = ra
  c3 : μ (rd+2) = dsc
  c4 : μ (rd+3) = geo
  c5 : μ (ra+5) = count
  c6 : μ dsc = n
  c7 : μ (dsc+1) = nG
  c8 : μ (dsc+2) = st
  c9 : μ (dsc+3) = ct
  c10 : μ geo = F
  c11 : μ (geo+4) = pT

theorem m2Pre_regs (b : ℕ) (s : SlSt) (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ)
    (h0 : s.ρ 0 = r0a) (h1 : s.ρ 1 = τ) (h2 : s.ρ 2 = bw) (H : M2Hdr s.μ r0a rd ra dsc geo count n nG st ct F pT) :
    let s' := smRun (m2E b) (h2q3m2MnPre b) s
    s'.ρ 3 = rd ∧ s'.ρ 4 = ra ∧ s'.ρ 5 = dsc ∧ s'.ρ 6 = geo ∧ s'.ρ 7 = count ∧ s'.ρ 8 = n ∧ s'.ρ 9 = nG ∧
    s'.ρ 10 = st ∧ s'.ρ 11 = ct ∧ s'.ρ 12 = F ∧ s'.ρ 13 = pT ∧ s'.ρ 14 = pT + τ*n ∧ s'.ρ 15 = bw + count*F ∧
    s'.ρ 17 = 1 ∧ s'.ρ 18 = 0 ∧ s'.ρ 19 = 0 ∧ (∀ x, (x < 3 ∨ 19 < x) → s'.ρ x = s.ρ x) ∧
    s'.μ = m2put s.μ (bw+count*F) n (fun _ => 1) ∧ s'.r = s.r ∪ m3cells (bw+count*F) n := by
  intro s'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := H
  simp (config := {decide := true}) [s', smRun, h2q3m2MnPre, Sm.step, slEv, h0, h1, h2, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, c11, m2E, Function.update_apply]
  intro x hx
  rcases hx with hx | hx <;> simp [show x ≠ 19 by omega, show x ≠ 18 by omega, show x ≠ 17 by omega, show x ≠ 16 by omega,
    show x ≠ 15 by omega, show x ≠ 14 by omega, show x ≠ 13 by omega, show x ≠ 12 by omega, show x ≠ 11 by omega,
    show x ≠ 10 by omega, show x ≠ 9 by omega, show x ≠ 8 by omega, show x ≠ 7 by omega, show x ≠ 6 by omega,
    show x ≠ 5 by omega, show x ≠ 4 by omega, show x ≠ 3 by omega] <;> omega

theorem m2Pre_ok (b : ℕ) (hP : P[b+7]? = some h2q3m2Fl) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (s : SlSt) (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ)
    (h0 : s.ρ 0 = r0a) (h1 : s.ρ 1 = τ) (h2 : s.ρ 2 = bw) (H : M2Hdr s.μ r0a rd ra dsc geo count n nG st ct F pT)
    (hr : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], ((a : ℕ) : ℤ) ∈ s.r)
    (hsp : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], a < lim.space)
    (hnn : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], 0 ≤ s.μ a)
    (hvB : max (max rd ra) (max (max dsc geo) (max (max count n) (max (max nG st) (max (max ct F) pT)))) ≤ B)
    (hrB : r0a+1 ≤ B ∧ rd+3 ≤ B ∧ dsc+3 ≤ B ∧ geo+4 ≤ B ∧ ra+5 ≤ B ∧ pT+τ*n ≤ B ∧ bw+count*F ≤ B)
    (hsp2 : bw+count*F+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    smOk (m2E b) lim P d B (h2q3m2MnPre b) s := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := H
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hsp hnn
  obtain ⟨hB1, hB2, hB3, hB4, hB5', hB6, hB7⟩ := hrB
  simp only [max_le_iff] at hvB
  simp (config := {decide := true}) [smOk, h2q3m2MnPre, Sm.ok, Sm.step, slEv, slRok, Cn.b, Cn.ok, h0, h1, h2, c1, c2,
    c3, c4, c5, c6, c7, c8, c9, c10, c11, Function.update_apply, hr, hsp, hnn]
  push_cast at hr
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩ := hr
  and_intros
  all_goals first | omega | assumption | skip
  · simp [m2E]
  · intro r0 hr0
    have := h2q3m2Fl_imeets (d := d+1) (B := B) (P := P) (m2E b) hB hP (bw+count*F) n s.μ r0 hsp2 hsB hB5 hn
    simp [m2E]
    refine this.mono (by simp) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hr0.trans h3, h4⟩


theorem m2Pre_cost (b : ℕ) (s : SlSt) (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ)
    (h0 : s.ρ 0 = r0a) (h1 : s.ρ 1 = τ) (h2 : s.ρ 2 = bw) (H : M2Hdr s.μ r0a rd ra dsc geo count n nG st ct F pT) :
    smCost (m2E b) (h2q3m2MnPre b) s ≤ 30*n + 200 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := H
  simp (config := {decide := true}) [smCost, h2q3m2MnPre, Sm.cost, Sm.step, slEv, Expr.cost, Cn.cost, h0, h1, h2,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, Function.update_apply, m2E]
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
# H2 / Q3, marg `bases` (M2): the memory of a tick state through the blocks of a tick
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m2put_zero (μ : ℕ → ℤ) (a n : ℕ) (f : ℕ → ℕ) : m2put (m3zeroMem μ a n) a n f = m2put μ a n f := by
  funext z; simp only [m2put, m3zeroMem]; split_ifs <;> simp_all

theorem m2put_m2Mem (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S T : TkS) (l : ℕ → ℕ)
    (hl : T.lam = l) (hr : T.ridx = S.ridx) (hrw : T.rows = S.rows) :
    m2put (m2Mem μ0 bw lamA n F S) lamA n l = m2Mem μ0 bw lamA n F T := by
  funext z
  simp only [m2put, m2Mem, hl, hr, hrw]
  by_cases h : lamA ≤ z ∧ z < lamA+n
  · simp [h]
  · simp [h]

theorem m2Mem_rows (μ0 : ℕ → ℤ) (bw count n F : ℕ) (S T : TkS) (g : ℕ) (hg : g ≤ 1)
    (hgr : g = 1 → S.ridx < count) (hr : S.ridx ≤ count) (part : ℕ → ℕ)
    (hl : T.lam = S.lam) (hri : T.ridx = S.ridx + g)
    (hrw : T.rows = if g = 1 then (fun z => if S.ridx*F ≤ z ∧ z < S.ridx*F+F
        then h2q3m2RwIt part S.lam n (n*g) (z - S.ridx*F) else S.rows z) else S.rows)
    :
    m2put (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g) (h2q3m2RwIt part S.lam n (n*g)) =
      m2Mem μ0 bw (bw+count*F) n F T := by
  funext z
  simp only [m2put, m2Mem, hl, hri, hrw]
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
  · simp
  · have h1 := hgr rfl
    have h2 : (S.ridx+1)*F = S.ridx*F + F := by ring
    simp only [if_true, mul_one, one_mul, h2]
    by_cases hz1 : bw+count*F ≤ z ∧ z < bw+count*F+n
    · have : ¬ (bw + S.ridx*F ≤ z ∧ z < bw + S.ridx*F + F) := by
        have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
        intro h; nlinarith [h.2]
      simp [hz1, this]
    · by_cases hz2 : bw + S.ridx*F ≤ z ∧ z < bw + S.ridx*F + F
      · have : z < bw+count*F := by
          have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
          nlinarith [hz2.2]
        simp [hz1, hz2, show bw ≤ z by omega, show z < bw + (S.ridx*F+F) by omega,
          show S.ridx*F ≤ z - bw by omega, show z - bw < S.ridx*F+F by omega, show z - bw - S.ridx*F = z - (bw+S.ridx*F) by omega]
      · by_cases hz3 : bw ≤ z ∧ z < bw + S.ridx*F
        · simp [hz1, hz2, hz3, show bw ≤ z ∧ z < bw + (S.ridx*F+F) by omega,
            show ¬ (S.ridx*F ≤ z - bw) by omega]
        · simp [hz1, hz2, hz3, show ¬ (bw ≤ z ∧ z < bw + (S.ridx*F+F)) by omega]

theorem m2_lamM_mem (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S : TkS) (k : ℕ) (hk : k < n) :
    h2q3m2LamM (m2Mem μ0 bw lamA n F S) lamA k = S.lam k := by
  simp [h2q3m2LamM, m2Mem, hk]

theorem m2_posStage (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (T : TkS) (c : ℕ) (hc : c ≤ n) :
    m2put (m2Mem μ0 bw lamA n F T) lamA n (h2q3m2PosIt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) c).1 =
      m2Mem μ0 bw lamA n F { T with lam := (h2q3m2PosIt T.lam c).1 } := by
  rw [m2put_congr _ lamA n _ (h2q3m2PosIt T.lam c).1 (fun k hk =>
    ((h2q3m2PosIt_cong n _ T.lam (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) c hc).2 k hk))]
  exact m2put_m2Mem μ0 bw lamA n F T _ _ rfl rfl rfl

theorem m2_csStage (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (T : TkS) (c : ℕ) (hc : c ≤ n) :
    m2put (m2Mem μ0 bw lamA n F T) lamA n (h2q3m2CsIt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) c).1 =
      m2Mem μ0 bw lamA n F { T with lam := (h2q3m2CsIt T.lam c).1 } := by
  rw [m2put_congr _ lamA n _ (h2q3m2CsIt T.lam c).1 (fun k hk =>
    ((h2q3m2CsIt_cong n _ T.lam (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) c hc).2 k hk))]
  exact m2put_m2Mem μ0 bw lamA n F T _ _ rfl rfl rfl

theorem m2_zwStage (μ0 : ℕ → ℤ) (bw count n F pt : ℕ) (S T : TkS) (g : ℕ) (part : ℕ → ℕ) (hg : g ≤ 1)
    (hgr : g = 1 → S.ridx < count) (hr : S.ridx ≤ count) (hpt : pt + n ≤ bw)
    (hpart : ∀ k < n, μ0 (pt+k) = (part k : ℕ))
    (hl : T.lam = S.lam) (hri : T.ridx = S.ridx + g)
    (hrw : T.rows = if g = 1 then (fun z => if S.ridx*F ≤ z ∧ z < S.ridx*F+F
        then h2q3m2RwIt part S.lam n (n*g) (z - S.ridx*F) else S.rows z) else S.rows) :
    m2put (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) (bw + S.ridx*F) (F*g)
      (h2q3m2RwIt (h2q3m2LamM (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) pt)
        (h2q3m2LamM (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) (bw+count*F))
        n (n*g)) = m2Mem μ0 bw (bw+count*F) n F T := by
  rw [m2put_zero]
  rw [← m2Mem_rows μ0 bw count n F S T g hg hgr hr part hl hri hrw]
  have hng : n*g ≤ n := by nlinarith
  refine m2put_congr _ _ _ _ _ (fun k hk => ?_)
  refine congrFun (h2q3m2RwIt_cong n _ part _ S.lam (fun k hk => ?_) (fun k hk => ?_) (n*g) hng) k
  · simp only [h2q3m2LamM, m3zeroMem, m2Mem]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hpart k hk]; simp
  · simp only [h2q3m2LamM, m3zeroMem, m2Mem]
    have : ¬ (bw + S.ridx*F ≤ bw+count*F+k ∧ bw+count*F+k < bw + S.ridx*F + F*g) := by
      rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
      · simp
      · have h1 := hgr rfl
        have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
        intro h; nlinarith [h.2]
    rw [if_neg this, if_pos (by omega)]; simp

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kw_guard {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) :
    x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨fr0, stop, hF, -⟩ := h
  have hg := hF.1.guard
  exact ⟨hg.1.1.1, hg.2.2⟩

theorem h2Q3K_guard_done : stub_pi% @h2Q3K_guard.stmt := fun h => h2q3kw_guard h

end
end Frontier
end APSPResearch

end
