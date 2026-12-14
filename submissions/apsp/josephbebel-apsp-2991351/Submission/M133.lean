import Submission.M112
import Submission.M120
import Submission.M131
import Submission.M132
import Submission.M4
import Submission.M6
import Submission.M78
import Submission.M79
import Submission.M81
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the semantic data of a record, and the two call contracts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The routed group of a record: class, prefixes, words. -/
structure KRSem {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) where
  τ : Fin k.o.T
  c : (k.o.G.fam τ).Cls
  hv : (k.o.G.fam τ).ValidCls k.o.D.anchor c
  p : ∀ f, (k.o.act τ c f).Pre
  ω : ∀ f, Word ((k.o.G.fam τ).U f).n
  er : ∀ f, ∀ i ∈ (k.o.act τ c f).erased (p f), ω f i = none

namespace KRSem

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}
  (σ : KRSem k)

abbrev U (f : Fin k.o.F) : UnitSpec := (k.o.G.fam σ.τ).U f
abbrev A (f : Fin k.o.F) : UnitAct (σ.U f) := k.o.act σ.τ σ.c f
abbrev ρ (f : Fin k.o.F) : Fin ((σ.U f).L+1) → ℕ := (k.o.G.fam σ.τ).clsρ σ.c f
abbrev code : ℕ := h2Q3ClsCode _ σ.c

end KRSem

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- The `ctx` call of unit `f` of the group of `σ`. -/
theorem h2q3nkr_ctx_call {c7a : ℕ} {A : H2Q3NKAddr}
    (Hs : H2Q3SClassSpec C c7a A.toS P) (σ : KRSem k) (μ : ℕ → ℤ) (r : Set ℤ) (g top dg : ℕ)
    (hG : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC μ r g top) (hsp : top ≤ lim.space)
    (hcode : σ.code < k.o.NC)
    (hdig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
      μ (dg+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
        ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ))
    (hdIn : H2Q3SIn r 0 top dg (k.o.F*((k.o.G.fam σ.τ).L+1))) (hS : Std lim) (hd : d+4 ≤ lim.depth)
    (w1 : ((h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word)
    (w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word)
    (hn : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp)
    (w3 : ((∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (f : Fin k.o.F) (u sc : ℕ) (hu : top ≤ u) (hus : u+h2Q3SCtxW (k.o.G.fam σ.τ).L ≤ sc)
    (hsc : sc+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+8) ≤ lim.space) :
    IMeets lim P A.ctx d [(g : ℤ),(σ.τ.val : ℤ),(σ.code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)]
      μ r (c7a*((k.o.F+1)*((k.o.G.fam σ.τ).L+2)+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+2)^3))
      (fun _ μ' r' =>
        SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (k.o.G.fam σ.τ).L ≤ z) ∧
          (z < sc ∨ sc+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt (σ.U f) (σ.A f) (σ.ρ f) μ' r' u (u+h2Q3SCtxW (k.o.G.fam σ.τ).L) ∧
        H2Q3SBnd (σ.U f) (σ.A f) (σ.ρ f)) := by
  have e : h2Q3ClsOf (k.o.G.fam σ.τ) σ.code = σ.c := h2Q3S_clsOf_code_done _ _
  have h := (Hs lim d k.o.D k.o.hc k.o.G k.o.sel k.o.NC μ r g top σ.τ σ.code dg hG hsp hcode hdig
    hdIn hS hd w1 w2 hn w3).2 (by
      rw [e]; exact σ.hv) f u sc hu hus hsc
  rw [e] at h
  exact h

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the per-unit loop, definitions and the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The per-unit loop body: `ctx`, the owner word code, `kunit`, the item table entry. -/
def h2q3nkrBody (A : H2Q3NKAddr) : Stmt :=
  ((.call A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 ;; .set 23 (k 0)) ;;
    smStmt [.ld 25 (v 13 +' (k 4 +' (v 24 +' v 24)))]) ;;
  (.call A.kunit [v 20, v 25, v 22] 26 ;;
  smStmt [.st (v 21 +' (v 24 +' v 24)) (v 22),
    .st (v 21 +' ((v 24 +' v 24) +' k 1)) (v 26), .set 22 (v 22 +' (v 26 +' v 26))])

def h2q3nkrB4 : List Sm :=
  [.st (v 21 +' (v 24 +' v 24)) (v 22), .st (v 21 +' ((v 24 +' v 24) +' k 1)) (v 26),
    .set 22 (v 22 +' (v 26 +' v 26))]

def h2q3nkrB2 : List Sm := [.ld 25 (v 13 +' (k 4 +' (v 24 +' v 24)))]

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- `2^{n_f}` bound of the unit sizes, extended by zero. -/
def KRnn (σ : KRSem k) (f : ℕ) : ℕ := if h : f < k.o.F then ((k.o.G.fam σ.τ).U ⟨f, h⟩).n else 0

/-- The room of the first `j` option lists. -/
def KRSumB (σ : KRSem k) (j : ℕ) : ℕ := ∑ f ∈ Finset.range j, 2*(1+2^(KRnn σ f))

/-- The facts about one option list. -/
def KRProps (σ : KRSem k) (f : Fin k.o.F) (l : List (List ℤ)) : Prop :=
  l.Nodup ∧ (∀ kw ∈ l, kw.length = 2) ∧ l.length ≤ 1+2^((σ.U f).n) ∧
  ∀ kw, kw ∈ l ↔ H2Q3NOptW (σ.A f) (σ.ρ f) (σ.p f) (σ.ω f) kw

/-- Item `f` is stored at `ptr` and entered in the table at `tab`. -/
def KRItem (μ : ℕ → ℤ) (r : Set ℤ) (tab f ptr : ℕ) (l : List (List ℤ)) : Prop :=
  Seg μ (tab+2*f) [(ptr : ℤ), ((l.length : ℕ) : ℤ)] ∧ Seg μ ptr l.flatten ∧
    oracleLightDenseSpan r ptr (l.length*2) ∧ ((tab+2*f : ℕ) : ℤ) ∈ r ∧ ((tab+2*f+1 : ℕ) : ℤ) ∈ r

/-- The loop invariant after `j` units, with the option lists `ls` (the registers `1, 4, 8, 13, 14,
15, 20, 21` hold `g, ws, F, a, τ, code, u, tab`). -/
def KRInv (σ : KRSem k) (t0 : SlSt) (g ws a u tab out0 wsEnd : ℕ) (ls : ℕ → List (List ℤ))
    (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 24 = j ∧ t.ρ 1 = g ∧ t.ρ 4 = ws ∧ t.ρ 8 = k.o.F ∧ t.ρ 13 = a ∧ t.ρ 14 = σ.τ.val ∧
    t.ρ 15 = σ.code ∧ t.ρ 20 = u ∧ t.ρ 21 = tab ∧
    t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length ∧
    (∀ y, (y < u ∨ wsEnd ≤ y) → t.μ y = t0.μ y) ∧ t0.r ⊆ t.r ∧
    ∀ f : Fin k.o.F, f.val < j → KRProps σ f (ls f.val) ∧
      KRItem t.μ t.r tab f.val (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (ls f.val)

theorem h2q3nkr_uw_mono {n s : ℕ} (L : ℕ) (h : n ≤ s) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The static facts of the unit loop (about the state `t0` after the digits). -/
structure KRStat (lim : Limits) (σ : KRSem k) (t0 : SlSt) (g top ws a u tab out0 wsEnd : ℕ) : Prop where
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t0.μ t0.r g top
  hsp : wsEnd ≤ lim.space
  htop : top ≤ u
  code_lt : σ.code < k.o.NC
  dig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
    t0.μ (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) = ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ)
  digIn : H2Q3SIn t0.r 0 top ws (k.o.F*((k.o.G.fam σ.τ).L+1))
  hS : Std lim
  w1 : ((h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word
  hn : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp
  w3 : ((∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word
  desc : ∀ f : Fin k.o.F, t0.μ (a+(4+(f.val+f.val))) = (h2Q3WordCode (σ.ω f) : ℤ) ∧
    ((a+(4+(f.val+f.val)) : ℕ) : ℤ) ∈ t0.r ∧ a+(4+(f.val+f.val)) < ws
  hu : u = ws+k.o.F*((k.o.G.fam σ.τ).L+1)
  htab : tab = u+11+3*((k.o.G.fam σ.τ).L+1)
  hout0 : out0 = tab+(k.o.F+k.o.F)
  hcap : out0+KRSumB σ k.o.F+(h2QSites x hp+(k.o.G.fam σ.τ).L+8) ≤ wsEnd

theorem h2q3nkr_sum_le (σ : KRSem k) (ls : ℕ → List (List ℤ)) (j : ℕ)
    (h : ∀ f : Fin k.o.F, f.val < j → (ls f.val).length ≤ 1+2^((σ.U f).n)) (hj : j ≤ k.o.F) :
    2*∑ f ∈ Finset.range j, (ls f).length ≤ KRSumB σ j := by
  unfold KRSumB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have hf' := Finset.mem_range.1 hf
  have := h ⟨f, by omega⟩ hf'
  simp only at this
  have e : KRnn σ f = (σ.U ⟨f, by omega⟩).n := by simp [KRnn, dif_pos (show f < k.o.F by omega)]
  rw [e]; omega

theorem h2q3nkr_sumB_mono (σ : KRSem k) {j j' : ℕ} (h : j ≤ j') : KRSumB σ j ≤ KRSumB σ j' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem h2q3nkr_sumB_succ (σ : KRSem k) (j : ℕ) :
    KRSumB σ (j+1) = KRSumB σ j + 2*(1+2^(KRnn σ j)) := Finset.sum_range_succ _ _

theorem h2q3nkr_flatten_len (l : List (List ℤ)) (h : ∀ kw ∈ l, kw.length = 2) :
    l.flatten.length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun kw hk => h kw (by simp [hk]))]; ring

theorem h2q3nkr_item_pres {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {tab f ptr : ℕ} {l : List (List ℤ)}
    (h : KRItem μ r tab f ptr l) (hw : ∀ kw ∈ l, kw.length = 2) (hr : r ⊆ r')
    (h1 : μ' (tab+2*f) = μ (tab+2*f)) (h2 : μ' (tab+2*f+1) = μ (tab+2*f+1))
    (h3 : ∀ z, ptr ≤ z → z < ptr+2*l.length → μ' z = μ z) : KRItem μ' r' tab f ptr l := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, h2q3_dense_mono hr a3, hr a4, hr a5⟩
  · intro i hi
    have hi' : i < 2 := by simpa using hi
    have := a1 i hi
    interval_cases i
    · simpa [h1] using this
    · simpa [h2] using this
  · refine a2.congr fun i hi => ?_
    rw [h2q3nkr_flatten_len l hw] at hi
    exact h3 _ (by omega) (by omega)

theorem h2q3nkr_ctx_mono {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hr : r ⊆ r') :
    H2Q3SCtxAt U Ac ρ μ r' u top := by
  obtain ⟨catJ, catL, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨catJ, catL, h1, h2q3s7c_in_mono h2 hr le_rfl, h3, h2q3s7c_in_mono h4 hr le_rfl, h5, h6,
    h2q3s7c_in_mono h7 hr le_rfl, h8⟩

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): one unit, the `ctx` call and the owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

theorem h2q3nkr_it1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c7a : ℕ} {A : H2Q3NKAddr}
    (Hs : H2Q3SClassSpec C c7a A.toS P) (σ : KRSem kk) (t0 : SlSt)
    (g top ws a u tab out0 wsEnd : ℕ) (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd)
    (ls : ℕ → List (List ℤ)) (j : ℕ) (hj : j < kk.o.F) (t : SlSt)
    (hI : KRInv σ t0 g ws a u tab out0 wsEnd ls j t) (hd5 : d+5 ≤ lim.depth) (r1 : Set ℤ)
    (hr1 : t.r ⊆ r1) :
    IEnds lim P d ((.call A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 ;; .set 23 (k 0)) ;;
      smStmt h2q3nkrB2) t.σ r1
      (c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+(((kk.o.G.fam σ.τ).U ⟨j, hj⟩).n+
        ((kk.o.G.fam σ.τ).U ⟨j, hj⟩).L+2)^3)+60) fun σ' r' =>
      ∃ t2 : SlSt, σ' = t2.σ ∧ t2.r ⊆ r' ∧ t.r ⊆ t2.r ∧
        (∀ i, i ≠ 23 → i ≠ 25 → t2.ρ i = t.ρ i) ∧ t2.ρ 25 = h2Q3WordCode (σ.ω ⟨j, hj⟩) ∧
        (∀ z, (z < u ∨ tab ≤ z) → (z < t.ρ 22 ∨ t.ρ 22+(σ.U ⟨j, hj⟩).n+(σ.U ⟨j, hj⟩).L+8 ≤ z) →
          t2.μ z = t.μ z) ∧
        H2Q3SCtxAt (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) t2.μ t2.r u tab ∧
        H2Q3SBnd (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) := by
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  set f : Fin kk.o.F := ⟨j, hj⟩ with hf
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hsum := h2q3nkr_sum_le σ ls j (fun f hf => (hitems f hf).1.2.2.1) hj.le
  have hmono := h2q3nkr_sumB_mono σ (show j ≤ kk.o.F from hj.le)
  have hnS := hst.hn f
  have hn_ex : KRnn σ j = (σ.U f).n := by simp [KRnn, hf, dif_pos hj]
  have hLf : ((kk.o.G.fam σ.τ).U f).L = (kk.o.G.fam σ.τ).L := (kk.o.G.fam σ.τ).hL f
  have hcap := hst.hcap
  have htop := hst.htop
  have hsp := hst.hsp
  have hout : t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length := i22
  have hsucc := h2q3nkr_sumB_succ σ j
  have hFm := h2q3nkr_sumB_mono σ (show j+1 ≤ kk.o.F from hj)
  have hsc : t.ρ 22+((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+8 ≤ wsEnd := by
    rw [hLf]; have : (σ.U f).n = ((kk.o.G.fam σ.τ).U f).n := rfl
    have := KRnn σ j; omega
  have hvals : (([v 1, v 14, v 15, v 24, v 20, v 22, v 4].map (slEv t.ρ)).map
      (fun z : ℕ => (z : ℤ))) = [(g : ℤ), (σ.τ.val : ℤ), (σ.code : ℤ), (f.val : ℤ), (u : ℤ),
        ((t.ρ 22 : ℕ) : ℤ), (ws : ℤ)] := by
    simp [slEv, i1, i14, i15, i24, i20, i4, hf]
  have hr1' : t0.r ⊆ r1 := hr0.trans hr1
  have hlow : ∀ z, z < u → t.μ z = t0.μ z := fun z hz => hμ z (Or.inl hz)
  have hG : H2Q3SGlobAt C kk.o.G kk.o.sel kk.o.NC t.μ r1 g top :=
    h2q3s7c_globAt_frame C hst.glob (fun z hz => hlow z (by omega)) hr1' le_rfl
  have hdig : ∀ (f : Fin kk.o.F) (e : Fin ((kk.o.G.fam σ.τ).L+1)),
      t.μ (ws+f.val*((kk.o.G.fam σ.τ).L+1)+e.val) = ((h2Q3ClsOf (kk.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ) := by
    intro f' e
    have := h2q3_idx_lt f'.isLt e.isLt
    rw [hlow _ (by omega), hst.dig f' e]
  have hIn : H2Q3SIn r1 0 top ws (kk.o.F*((kk.o.G.fam σ.τ).L+1)) :=
    ⟨hst.digIn.1, hst.digIn.2.1, h2q3_dense_mono hr1' hst.digIn.2.2⟩
  have hctx := h2q3nkr_ctx_call (A := A) Hs σ t.μ r1 g top ws hG (by omega) hst.code_lt hdig hIn
    hst.hS (by omega) hst.w1 hst.w2 hst.hn hst.w3 f u (t.ρ 22) (by omega)
    (by unfold h2Q3SCtxW; omega) (by omega)
  have hcall := h2q3nkr_call_zero hB A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 t r1
    (by simp [slRok]) (by omega) (d := d) (T' := c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+
      (((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+2)^3)) (R := _) (by rw [hvals]; exact hctx)
  refine (h2q3nku_seq (T1 := (([v 1, v 14, v 15, v 24, v 20, v 22, v 4].map Expr.cost).sum+2+
    c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+
      (((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+2)^3)+2)) (T2 := 20) hcall ?_).mono
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  rintro σ' r' ⟨ret, μ1, ⟨hsame, hrr, hctxat, hbnd⟩, rfl⟩
  set t1 : SlSt := ⟨Function.update t.ρ 23 0, μ1, r'⟩ with ht1
  have hd0 := hst.desc f
  have hμ1 : ∀ z, z < u → μ1 z = t0.μ z := fun z hz => by
    rw [hsame z ⟨Or.inl hz, Or.inl (by omega)⟩]; exact hlow z hz
  have hd1 : t1.μ (a+(4+(f.val+f.val))) = (h2Q3WordCode (σ.ω f) : ℤ) := by
    rw [ht1]; simp only; rw [hμ1 _ (by omega)]; exact hd0.1
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrB2 t1 := by
    simp only [h2q3nkrB2, smOk, Sm.ok, slRok, slEv, ht1, Function.update_apply, Nat.reduceEqDiff,
      reduceIte, i13, i24, and_true, add_zero, hd1, Int.toNat_natCast]
    have hd1' : μ1 (a+(4+(j+j))) = (h2Q3WordCode (σ.ω f) : ℤ) := hd1
    have := hd0.2.2
    have hwsE : ws ≤ lim.space := by omega
    and_intros <;> first | trivial | omega | exact hrr (hr1 (hr0 hd0.2.1)) | (rw [hd1']; positivity)
  refine ((smIEnds h2q3nkuE0 hB h2q3nkrB2 t1 r' le_rfl hok).mono (by
    simp [smCost, h2q3nkrB2, Sm.cost, Expr.cost]) ?_)
  rintro σ'' r'' ⟨rfl, hr''⟩
  have hhd : μ1 (a+(4+(j+j))) = (h2Q3WordCode (σ.ω f) : ℤ) := hd1
  refine ⟨_, rfl, hr'', hr1.trans hrr, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h23 h25
    simp [smRun, h2q3nkrB2, Sm.step_ld', ht1, Function.update_apply, h23, h25]
  · simp [smRun, h2q3nkrB2, Sm.step_ld', ht1, Function.update_apply, slEv, i13, i24, hhd]
  · intro z hz1 hz2
    simp only [smRun, h2q3nkrB2, Sm.step_ld']
    refine hsame z ⟨?_, ?_⟩
    · rcases hz1 with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold h2Q3SCtxW; omega)
    · rcases hz2 with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Nat.add_assoc] using h)
  · simp only [smRun, h2q3nkrB2, Sm.step_ld']
    have e : u+h2Q3SCtxW (kk.o.G.fam σ.τ).L = tab := by unfold h2Q3SCtxW; omega
    rw [← e]
    exact hctxat
  · exact hbnd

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): one unit, the `kunit` call and the table entry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

set_option maxHeartbeats 4000000 in
theorem h2q3nkr_it2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c1 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKunitSpec c1 A P) (σ : KRSem kk) (t0 : SlSt)
    (g top ws a u tab out0 wsEnd : ℕ) (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd)
    (ls : ℕ → List (List ℤ)) (j : ℕ) (hj : j < kk.o.F) (t : SlSt)
    (hI : KRInv σ t0 g ws a u tab out0 wsEnd ls j t) (hd5 : d+5 ≤ lim.depth)
    (t2 : SlSt) (h2ρ : ∀ i, i ≠ 23 → i ≠ 25 → t2.ρ i = t.ρ i)
    (h25 : t2.ρ 25 = h2Q3WordCode (σ.ω ⟨j, hj⟩))
    (hμ2 : ∀ z, (z < u ∨ tab ≤ z) →
      (z < t.ρ 22 ∨ t.ρ 22+(σ.U ⟨j, hj⟩).n+(σ.U ⟨j, hj⟩).L+8 ≤ z) → t2.μ z = t.μ z)
    (hrt : t.r ⊆ t2.r)
    (hctx : H2Q3SCtxAt (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) t2.μ t2.r u tab)
    (hbnd : H2Q3SBnd (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩)) (r2 : Set ℤ) (hr2 : t2.r ⊆ r2) :
    IEnds lim P d (.call A.kunit [v 20, v 25, v 22] 26 ;;
      smStmt h2q3nkrB4) t2.σ r2
      (c1*((2^((σ.U ⟨j, hj⟩).n)+1)*((σ.U ⟨j, hj⟩).n+1)*((σ.U ⟨j, hj⟩).L+2))+60) fun σ' r' =>
      ∃ (t' : SlSt) (ls' : ℕ → List (List ℤ)), t'.ρ 24 = j ∧
        KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 → t'.ρ i = t.ρ i) ∧
        σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  set f : Fin kk.o.F := ⟨j, hj⟩ with hf
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hcap := hst.hcap
  have htop := hst.htop
  have hsp := hst.hsp
  have hsum := h2q3nkr_sum_le σ ls j (fun f hf => (hitems f hf).1.2.2.1) hj.le
  have hnS : (σ.U f).n ≤ h2QSites x hp := hst.hn f
  have hn_ex : KRnn σ j = (σ.U f).n := by simp [KRnn, hf, dif_pos hj]
  have hLf : ((kk.o.G.fam σ.τ).U f).L = (kk.o.G.fam σ.τ).L := (kk.o.G.fam σ.τ).hL f
  have hsucc := h2q3nkr_sumB_succ σ j
  rw [hn_ex] at hsucc
  have hFm := h2q3nkr_sumB_mono σ (show j+1 ≤ kk.o.F from hj)
  have hout : t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length := i22
  have e20 : t2.ρ 20 = u := by rw [h2ρ 20 (by omega) (by omega), i20]
  have e22 : t2.ρ 22 = t.ρ 22 := h2ρ 22 (by omega) (by omega)
  have hvals : (([v 20, v 25, v 22].map (slEv t2.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(u : ℤ), (h2Q3WordCode (σ.ω f) : ℤ), ((t.ρ 22 : ℕ) : ℤ)] := by
    simp [slEv, e20, h25, e22, hf]
  have hword : ((h2Q3SUnitWord (σ.U f).n (σ.U f).L : ℕ) : ℤ) ≤ lim.word := by
    have e : (σ.U f).L = (kk.o.G.fam σ.τ).L := hLf
    rw [e]
    exact le_trans (by exact_mod_cast h2q3nkr_uw_mono _ hnS) hst.w1
  have h1 : t.ρ 22 ≤ lim.space := by omega
  have hb1 : t.ρ 22 + 2*(1+2^(σ.U f).n) ≤ out0 + KRSumB σ (j+1) := by omega
  have hb2 : out0 + KRSumB σ (j+1) ≤ wsEnd := by
    have := Nat.zero_le (h2QSites x hp+(kk.o.G.fam σ.τ).L+8); omega
  have h2 : t.ρ 22 + 2*(1+2^(σ.U f).n) ≤ lim.space := by omega
  have hkun := Hk lim (d+1) (σ.U f) (σ.A f) (σ.ρ f) (σ.p f) (σ.ω f) t2.μ r2 u tab (t.ρ 22)
    (σ.U f).n (h2q3nkr_ctx_mono hctx hr2) hbnd (σ.er f) (by omega) le_rfl
    h2 hst.hS (by omega) hword
  have hcall := h2q3nkr_call_nat hB A.kunit [v 20, v 25, v 22] 26 t2 r2 (by simp [slRok]) (d := d) (by omega)
    (T' := c1*((2^((σ.U f).n)+1)*((σ.U f).n+1)*((σ.U f).L+2))) (R := _)
    (by rw [hvals]; exact hkun) (by
      rintro ret μ' r' ⟨l, rfl, -⟩; positivity)
  refine (h2q3nku_seq (T1 := ([v 20, v 25, v 22].map Expr.cost).sum+2+
    c1*((2^((σ.U f).n)+1)*((σ.U f).n+1)*((σ.U f).L+2))) (T2 := 40) hcall ?_).mono
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  rintro σ' r3 ⟨ret, μ3, ⟨l, rfl, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩, rfl⟩
  simp only [Int.toNat_natCast]
  have hL' : (σ.U f).L = (kk.o.G.fam σ.τ).L := hLf
  have hsc : t.ρ 22+(σ.U f).n+(σ.U f).L+8 ≤ wsEnd := by
    omega
  have hbl : t.ρ 22 + 2*l.length ≤ wsEnd := by omega
  set t3 : SlSt := ⟨Function.update t2.ρ 26 l.length, μ3, r3⟩ with ht3
  have r21 : t3.ρ 21 = tab := by simp [ht3, Function.update_apply, h2ρ 21 (by omega) (by omega), i21]
  have r24 : t3.ρ 24 = j := by simp [ht3, Function.update_apply, h2ρ 24 (by omega) (by omega), i24]
  have r22 : t3.ρ 22 = t.ρ 22 := by simp [ht3, Function.update_apply, h2ρ 22 (by omega) (by omega)]
  have r26 : t3.ρ 26 = l.length := by simp [ht3]
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrB4 t3 := by
    simp only [h2q3nkrB4, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, r21, r24, r22, r26,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega
  refine (smIEnds h2q3nkuE0 hB h2q3nkrB4 t3 r3 le_rfl hok).mono
    (by simp [smCost, h2q3nkrB4, Sm.cost, Expr.cost]) ?_
  rintro σ'' r'' ⟨rfl, hr''⟩
  have hrun : smRun h2q3nkuE0 h2q3nkrB4 t3 =
      ⟨Function.update t3.ρ 22 (t.ρ 22+(l.length+l.length)),
        Function.update (Function.update μ3 (tab+(j+j)) ((t.ρ 22 : ℕ) : ℤ)) (tab+((j+j)+1))
          ((l.length : ℕ) : ℤ),
        insert ((tab+((j+j)+1) : ℕ) : ℤ) (insert ((tab+(j+j) : ℕ) : ℤ) r3)⟩ := by
    simp only [smRun, h2q3nkrB4, Sm.step_st_nku, Sm.step_set', slEv, r21, r24, r22, r26]
    rfl
  have hρ : ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 →
      (smRun h2q3nkuE0 h2q3nkrB4 t3).ρ i = t.ρ i := by
    intro i h22 h23 h25 h26
    rw [hrun]; simp [ht3, Function.update_apply, h22, h26, h2ρ i h23 h25]
  have hsub : t0.r ⊆ (smRun h2q3nkuE0 h2q3nkrB4 t3).r := by
    rw [hrun]
    exact hr0.trans (hrt.trans (hr2.trans (hl6.trans (Set.subset_insert _ _ |>.trans
      (Set.subset_insert _ _)))))
  generalize smRun h2q3nkuE0 h2q3nkrB4 t3 = t' at hrun hρ hsub hr'' ⊢
  refine ⟨t', Function.update ls j l, ?_, ?_, hρ, rfl, hr''⟩
  · rw [hρ 24 (by omega) (by omega) (by omega) (by omega), i24]
  have hμ3 : ∀ y, (y < t.ρ 22 ∨ t.ρ 22+2*l.length ≤ y) → μ3 y = t2.μ y := fun y hy => hl5 y hy
  have hZa : ∀ y, y ≠ tab+(j+j) → y ≠ tab+((j+j)+1) → t'.μ y = μ3 y := by
    intro y h1 h2; rw [hrun]; simp [Function.update_apply, h1, h2]
  have hZ0 : t'.μ (tab+(j+j)) = ((t.ρ 22 : ℕ) : ℤ) := by
    rw [hrun]; simp [Function.update_apply]
  have hZ1 : t'.μ (tab+((j+j)+1)) = ((l.length : ℕ) : ℤ) := by
    rw [hrun]; simp [Function.update_apply]
  have hr' : t'.r = insert ((tab+((j+j)+1) : ℕ) : ℤ) (insert ((tab+(j+j) : ℕ) : ℤ) r3) := by
    rw [hrun]
  have hρ22 : t'.ρ 22 = t.ρ 22+(l.length+l.length) := by rw [hrun]; simp
  have hlow : ∀ y, y < tab+(j+j+1)+1 → u ≤ y → tab+(j+j+1) < wsEnd := by
    intro y _ _; omega
  have hsum' : ∑ f ∈ Finset.range j, (Function.update ls j l f).length =
      ∑ f ∈ Finset.range j, (ls f).length :=
    Finset.sum_congr rfl fun f hf => by
      rw [Function.update_of_ne (by have := Finset.mem_range.1 hf; omega)]
  have hsumS : ∑ f ∈ Finset.range (j+1), (Function.update ls j l f).length =
      ∑ f ∈ Finset.range j, (ls f).length + l.length := by
    rw [Finset.sum_range_succ, hsum']; simp
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub, ?_⟩
  · show Function.update t'.ρ 24 (j+1) 1 = _
    rw [Function.update_of_ne (by omega), hρ 1 (by omega) (by omega) (by omega) (by omega), i1]
  · show Function.update t'.ρ 24 (j+1) 4 = _
    rw [Function.update_of_ne (by omega), hρ 4 (by omega) (by omega) (by omega) (by omega), i4]
  · show Function.update t'.ρ 24 (j+1) 8 = _
    rw [Function.update_of_ne (by omega), hρ 8 (by omega) (by omega) (by omega) (by omega), i8]
  · show Function.update t'.ρ 24 (j+1) 13 = _
    rw [Function.update_of_ne (by omega), hρ 13 (by omega) (by omega) (by omega) (by omega), i13]
  · show Function.update t'.ρ 24 (j+1) 14 = _
    rw [Function.update_of_ne (by omega), hρ 14 (by omega) (by omega) (by omega) (by omega), i14]
  · show Function.update t'.ρ 24 (j+1) 15 = _
    rw [Function.update_of_ne (by omega), hρ 15 (by omega) (by omega) (by omega) (by omega), i15]
  · show Function.update t'.ρ 24 (j+1) 20 = _
    rw [Function.update_of_ne (by omega), hρ 20 (by omega) (by omega) (by omega) (by omega), i20]
  · show Function.update t'.ρ 24 (j+1) 21 = _
    rw [Function.update_of_ne (by omega), hρ 21 (by omega) (by omega) (by omega) (by omega), i21]
  · show Function.update t'.ρ 24 (j+1) 22 =
      out0+2*∑ f ∈ Finset.range (j+1), (Function.update ls j l f).length
    rw [Function.update_of_ne (by omega), hρ22, hsumS, hout]; ring
  · intro y hy
    have hne1 : y ≠ tab+(j+j) := by omega
    have hne2 : y ≠ tab+((j+j)+1) := by omega
    show t'.μ y = t0.μ y
    rw [hZa y hne1 hne2, hμ3 y (by omega), hμ2 y (by omega) (by omega), hμ y hy]
  · intro f' hf'
    have hkeep : ∀ z, tab ≤ z → z < t.ρ 22 → (z < tab+(j+j) ∨ out0 ≤ z) → t'.μ z = t.μ z := by
      intro z h1 h2 h3
      rw [hZa z (by omega) (by omega), hμ3 z (by omega), hμ2 z (by omega) (by omega)]
    have hsub3 : t.r ⊆ t'.r := by
      rw [hr']
      exact hrt.trans (hr2.trans (hl6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
    rcases Nat.lt_or_ge f'.val j with hlt | hge
    · have hls : Function.update ls j l f'.val = ls f'.val := Function.update_of_ne (by omega) _ _
      have hS : ∑ f'' ∈ Finset.range f'.val, (Function.update ls j l f'').length =
          ∑ f'' ∈ Finset.range f'.val, (ls f'').length :=
        Finset.sum_congr rfl fun f'' hf'' => by
          rw [Function.update_of_ne (by have := Finset.mem_range.1 hf''; omega)]
      obtain ⟨hpr, hit⟩ := hitems f' hlt
      rw [hls, hS]
      refine ⟨hpr, ?_⟩
      have hle : out0+2*∑ f'' ∈ Finset.range f'.val, (ls f'').length + 2*(ls f'.val).length ≤
          t.ρ 22 := by
        have h1 : ∑ f'' ∈ Finset.range (f'.val+1), (ls f'').length ≤
            ∑ f'' ∈ Finset.range j, (ls f'').length :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Finset.sum_range_succ] at h1
        omega
      have hge' : out0 ≤ out0+2*∑ f'' ∈ Finset.range f'.val, (ls f'').length := by omega
      refine h2q3nkr_item_pres hit hpr.2.1 hsub3 ?_ ?_ ?_
      · exact hkeep _ (by omega) (by omega) (Or.inl (by omega))
      · exact hkeep _ (by omega) (by omega) (Or.inl (by omega))
      · intro z h1 h2; exact hkeep z (by omega) (by omega) (Or.inr (by omega))
    · have hfj : f'.val = j := by omega
      have hf'f : f' = f := Fin.ext hfj
      subst hf'f
      show KRProps σ f (Function.update ls j l j) ∧ KRItem t'.μ t'.r tab j
        (out0+2*∑ f'' ∈ Finset.range j, (Function.update ls j l f'').length) (Function.update ls j l j)
      rw [Function.update_self, hsum', ← hout]
      refine ⟨⟨hl2, hl4, hl1, hl3⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < 2 := by simpa using hi
        interval_cases i
        · have e : tab+2*j+0 = tab+(j+j) := by omega
          rw [e, hZ0]; rfl
        · have e : tab+2*j+1 = tab+((j+j)+1) := by omega
          rw [e, hZ1]; rfl
      · intro i hi
        rw [h2q3nkr_flatten_len l hl4] at hi
        rw [hZa _ (by omega) (by omega)]
        exact hl8 i (by rw [h2q3nkr_flatten_len l hl4]; exact hi)
      · have h7' : oracleLightDenseSpan t'.r (t.ρ 22 : ℕ) ((2*l.length : ℕ) : ℤ) := by
          rw [hr']
          exact fun i h0 hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hl7 i h0 hi))
        intro i h0 hi
        exact h7' i h0 (by push_cast at hi ⊢; linarith)
      · rw [hr', show tab+2*j = tab+(j+j) by omega]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [hr', show tab+2*j+1 = tab+((j+j)+1) by omega]
        exact Set.mem_insert _ _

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the loop over the units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

/-- The time of round `j` of the unit loop. -/
def KRcost (σ : KRSem kk) (c7a c1 : ℕ) (j : ℕ) : ℕ :=
  if h : j < kk.o.F then
    c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+(((kk.o.G.fam σ.τ).U ⟨j, h⟩).n+
      ((kk.o.G.fam σ.τ).U ⟨j, h⟩).L+2)^3) +
    c1*((2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2)) + 120
  else 0

theorem h2q3nkr_loop (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c7a c1 : ℕ}
    {A : H2Q3NKAddr} (Hs : H2Q3SClassSpec C c7a A.toS P) (Hk : H2Q3NKunitSpec c1 A P)
    (σ : KRSem kk) (t0 : SlSt) (g top ws a u tab out0 wsEnd : ℕ)
    (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd) (hd5 : d+5 ≤ lim.depth)
    (e1 : t0.ρ 1 = g) (e4 : t0.ρ 4 = ws) (e8 : t0.ρ 8 = kk.o.F) (e13 : t0.ρ 13 = a)
    (e14 : t0.ρ 14 = σ.τ.val) (e15 : t0.ρ 15 = σ.code) (e20 : t0.ρ 20 = u) (e21 : t0.ρ 21 = tab)
    (e22 : t0.ρ 22 = out0) (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 24 (v 8) (h2q3nkrBody A)) t0.σ r0
      ((∑ j ∈ Finset.range kk.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)
      fun σ' r' => ∃ t, (∃ ls, KRInv σ t0 g ws a u tab out0 wsEnd ls kk.o.F t ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t.ρ i = t0.ρ i)) ∧ σ' = t.σ ∧
        t.r ⊆ r' := by
  have hsp := hst.hsp
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hcap := hst.hcap
  refine h2q3nkr_for hB 24 (v 8) kk.o.F (h2q3nkrBody A) t0 r0 hr0
    (fun j t => ∃ ls, KRInv σ t0 g ws a u tab out0 wsEnd ls j t ∧
      ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t.ρ i = t0.ρ i)
    (fun j t' => ∃ ls', t'.ρ 24 = j ∧
      KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
      ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t'.ρ i = t0.ρ i)
    (KRcost σ c7a c1) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun _ => [], ?_, fun i _ _ h24 _ _ => by simp [Function.update_apply, h24]⟩
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y _ => rfl, Set.Subset.refl _, ?_⟩
    · simpa [Function.update_apply] using e1
    · simpa [Function.update_apply] using e4
    · simpa [Function.update_apply] using e8
    · simpa [Function.update_apply] using e13
    · simpa [Function.update_apply] using e14
    · simpa [Function.update_apply] using e15
    · simpa [Function.update_apply] using e20
    · simpa [Function.update_apply] using e21
    · simpa [Function.update_apply] using e22
    · intro f hf; omega
  · rintro j t ⟨ls, hI, hk⟩; exact hI.1
  · rintro j hj t ⟨ls, hI, hk⟩ r1 hr1
    have hj' : j < kk.o.F := hj
    have h1 := h2q3nkr_it1 (d := d) hB hBsp Hs σ t0 g top ws a u tab out0 wsEnd hst ls j hj' t hI hd5 r1 hr1
    refine (h2q3nku_seq (Q := fun σ' r' => ∃ (t' : SlSt) (ls' : ℕ → List (List ℤ)), t'.ρ 24 = j ∧
        KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 → t'.ρ i = t.ρ i) ∧
        σ' = t'.σ ∧ t'.r ⊆ r') (T2 := c1*((2^((σ.U ⟨j, hj'⟩).n)+1)*((σ.U ⟨j, hj'⟩).n+1)*
      ((σ.U ⟨j, hj'⟩).L+2))+60) h1 ?_).mono ?_ ?_
    · rintro σ' r' ⟨t2, rfl, hrt2, hrt, h2ρ, h25, hμ2, hctx, hbnd⟩
      exact h2q3nkr_it2 (d := d) hB hBsp Hk σ t0 g top ws a u tab out0 wsEnd hst ls j hj' t hI hd5
        t2 h2ρ h25 hμ2 hrt hctx hbnd r' hrt2
    · simp only [KRcost, dif_pos hj']
      omega
    · rintro σ' r' ⟨t', ls', h1, h2, h2ρ, h3, h4⟩
      refine ⟨t', ⟨ls', h1, h2, fun i a b c d e => ?_⟩, h1, h3, h4⟩
      rw [h2ρ i a b d e, hk i a b c d e]
  · rintro j t ⟨ls', h24, hI, hk⟩ _
    refine ⟨ls', hI, fun i a b c d e => ?_⟩
    show Function.update t.ρ 24 (j+1) i = _
    rw [Function.update_of_ne c]; exact hk i a b c d e
  · rintro j hj t ⟨ls, hI, hk⟩
    refine ⟨by simp [slRok], ?_⟩
    simp [slEv, hI.2.2.2.1]
  · have hF : kk.o.F ≤ lim.space := by omega
    have h1 := hst.hS.space_le
    have h2 : ((kk.o.F : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hF
    linarith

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the descriptor copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPC : List Sm :=
  [.st (v 5) (v 14), .st (v 5 +' k 1) (v 15), .set 29 (v 5 +' (k 2 +' (v 8 +' v 8)))]

def h2q3nkrPD : List Sm :=
  [.ld 28 (v 13 +' (k 3 +' v 27)), .st (v 5 +' (k 2 +' v 27)) (v 28)]

/-- The memory after `j` copy rounds. -/
def KRcm (μ : ℕ → ℤ) (kp a j : ℕ) : ℕ → ℤ := fun y =>
  if kp+2 ≤ y ∧ y < kp+2+j then μ (a+3+(y-(kp+2))) else μ y

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_copy_loop (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (s1 : SlSt)
    (r0 : Set ℤ) (hr0 : s1.r ⊆ r0) (kp a F : ℕ) (h5 : s1.ρ 5 = kp) (h8 : s1.ρ 8 = F)
    (h13 : s1.ρ 13 = a) (hsep : a+3+(F+F) ≤ kp) (hsp : kp+2+(F+F) ≤ lim.space)
    (hlive : ∀ i < F+F, ((a+3+i : ℕ) : ℤ) ∈ s1.r) (hnn : ∀ i < F+F, 0 ≤ s1.μ (a+3+i))
    (hB5 : 5 ≤ B) (hFB : F+F ≤ B) :
    IEnds lim P d (Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) s1.σ r0
      ((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5) fun σ' r' =>
      ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ s1.r ⊆ t.r ∧ t.μ = KRcm s1.μ kp a (F+F) ∧
        (∀ i < F+F, ((kp+2+i : ℕ) : ℤ) ∈ t.r) ∧ (∀ i, i ≠ 27 → i ≠ 28 → t.ρ i = s1.ρ i) := by
  have hbody : ∀ x ∈ h2q3nkrPD, x.dest ≠ some 27 := by
    intro x hx
    simp only [h2q3nkrPD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Sm.dest]
  have hn : ((F+F : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hFB) hB
  have hFF : ∀ i < F+F, a+3+i < lim.space := fun i hi => by omega
  refine (h2q3nku_for_inv (E := h2q3nkuE0) (d := d) hB 27 (v 8 +' v 8) (F+F) h2q3nkrPD s1 r0 hr0 hbody
    (fun j s => s.ρ 27 = j ∧ s.ρ 5 = kp ∧ s.ρ 8 = F ∧ s.ρ 13 = a ∧ s.μ = KRcm s1.μ kp a j ∧
      s1.r ⊆ s.r ∧ (∀ i < j, ((kp+2+i : ℕ) : ℤ) ∈ s.r) ∧ (∀ i, i ≠ 27 → i ≠ 28 → s.ρ i = s1.ρ i))
    20 ?_ ?_ ?_ ?_ ?_ hn).mono le_rfl ?_
  · refine ⟨by simp [smIter], by simp [smIter, Function.update_apply, h5], by simp [smIter, Function.update_apply, h8],
      by simp [smIter, Function.update_apply, h13], ?_, by simp [smIter], by simp, ?_⟩
    · funext y; simp [smIter, KRcm]
    · intro i h1 h2; simp [smIter, Function.update_apply, h1]
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    have hrd : KRcm s1.μ kp a j (a+(3+j)) = s1.μ (a+(3+j)) := by
      simp only [KRcm]; rw [if_neg (by omega)]
    have hnj : 0 ≤ s1.μ (a+(3+j)) := by have := hnn j (by omega); rwa [← add_assoc]
    have hrun : smRun h2q3nkuE0 h2q3nkrPD s =
        ⟨Function.update (Function.update s.ρ 28 (s1.μ (a+(3+j))).toNat) 28 (s1.μ (a+(3+j))).toNat,
          Function.update (KRcm s1.μ kp a j) (kp+(2+j)) ((s1.μ (a+(3+j))).toNat : ℤ),
          insert ((kp+(2+j) : ℕ) : ℤ) s.r⟩ := by
      simp only [smRun, h2q3nkrPD, Sm.step_ld', Sm.step_st_nku, slEv, Function.update_apply, h27, h5',
        h13', hμ, hrd]
      simp
    rw [hrun]
    refine ⟨by simp, by simpa [Function.update_apply] using h5', by simpa [Function.update_apply] using h8',
      by simpa [Function.update_apply] using h13', ?_, ?_, ?_, ?_⟩
    · show Function.update (KRcm s1.μ kp a j) (kp+(2+j)) ((s1.μ (a+(3+j))).toNat : ℤ) =
        KRcm s1.μ kp a (j+1)
      funext y
      rw [Int.toNat_of_nonneg hnj]
      simp only [KRcm, Function.update_apply]
      by_cases h : y = kp+(2+j)
      · subst h; rw [if_pos rfl, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h]
        by_cases h2 : kp+2 ≤ y ∧ y < kp+2+j
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases h : i = j
      · subst h
        show ((kp+2+i : ℕ) : ℤ) ∈ insert ((kp+(2+i) : ℕ) : ℤ) s.r
        rw [show kp+2+i = kp+(2+i) by omega]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hlv i (by omega))
    · intro i h1 h2
      simp only [Function.update_apply, if_neg h1, if_neg h2]
      exact hρ i h1 h2
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    have hrd : KRcm s1.μ kp a j (a+(3+j)) = s1.μ (a+(3+j)) := by
      simp only [KRcm]; rw [if_neg (by omega)]
    have hnj : 0 ≤ s1.μ (a+(3+j)) := by have := hnn j (by omega); rwa [← add_assoc]
    have hl : ((a+(3+j) : ℕ) : ℤ) ∈ s.r := hr (by have := hlive j (by omega); rwa [← add_assoc])
    simp only [h2q3nkrPD, smOk, Sm.ok, Sm.step_ld', Sm.step_st_nku, slRok, slEv, h27, h5', h13', hμ, hrd,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega | exact hl | exact hnj
  · intro s
    simp [smCost, h2q3nkrPD, Sm.cost, Expr.cost]
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    simp only [slRok, slEv, h8']
    and_intros <;> first | trivial | omega
  · rintro σ' r' ⟨s, ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩, rfl, hr'⟩
    exact ⟨s, rfl, hr', hr, hμ, hlv, hρ⟩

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
# `h2Q3N_selChar`, the owner descriptor of an anchor
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nsm_ownD_iff {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (β : o.D.Base)
    (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
    (hpre : ∀ f, (o.act (o.tau z) c f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) = some (p f))
    (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) :
    h2Q3NOwnD o z β = h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) ↔
      (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β) = c ∧
      ∀ f, (o.act (o.tau z) c f).firstOwner (o.smp (o.tau z) c f) (p f)
        (o.G.qword (o.tau z) (o.D.query z) f)
        ((o.act (o.tau z) c f).rawKey (p f) (o.G.bw (o.tau z) β f)).1 = some (ω f) := by
  constructor
  · intro h
    unfold h2Q3NOwnD at h
    obtain ⟨-, -, hcode, -, hωv⟩ := h2q3nsm_descW_inj h
    have hc0 : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β) = c := by
      rw [← h2Q3S_clsOf_code_done _ ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β)), hcode, h2Q3S_clsOf_code_done]
    refine ⟨hc0, ?_⟩
    subst hc0
    intro f
    have := congrFun hωv f
    simp only [hpre f] at this
    rcases hfo : (o.act (o.tau z) _ f).firstOwner (o.smp (o.tau z) _ f) (p f)
      (o.G.qword (o.tau z) (o.D.query z) f)
      ((o.act (o.tau z) _ f).rawKey (p f) (o.G.bw (o.tau z) β f)).1 with _ | ω'
    · rw [hfo] at this; simp at this
    · rw [hfo] at this
      simp only at this
      have : ω' = ω f := h2q3s2a_code_inj _ _ (by exact_mod_cast this)
      rw [this]
  · rintro ⟨hc0, hfo⟩
    subst hc0
    unfold h2Q3NOwnD
    simp only [hpre, hfo]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Q3N_selChar`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3N_selChar_done : stub_pi% @h2Q3N_selChar.stmt := by
  intro C x _ hp o e mem live geo fr hgeo z c hv p hpre ω κ hκ
  classical
  let _ := o.D.fin
  let _ := o.D.ord
  obtain ⟨φ, hφ⟩ := h2q3nsm_geoEquiv o.G e mem live geo fr hgeo (o.tau z)
  constructor
  · rintro ⟨β, hβ, hown, hκβ⟩
    have hgi := (o.G.anch z β).mp hβ
    obtain ⟨hc0, hfo⟩ := (h2q3nsm_ownD_iff o z β c p hpre ω).mp hown
    intro f
    refine ⟨_, hκβ f, ?_, ?_⟩
    · refine (UnitAct.keyInc_iff _ _ (hpre f) _).mpr ?_
      have hρ : (o.G.fam (o.tau z)).clsρ c f =
          ((o.G.fam (o.tau z)).U f).profileOf (o.G.qword (o.tau z) (o.D.query z) f)
            (o.G.bw (o.tau z) β f) := by
        rw [← hc0]; funext d; rfl
      rw [hρ]
      exact ⟨(hgi.1 f).1, (hgi.1 f).2.1, (hgi.1 f).2.2, rfl⟩
    · exact hfo f
  · intro h
    choose κf hκf hsel using h
    have hreal : ∀ f, ∃ b : Word ((o.G.fam (o.tau z)).U f).n,
        ((o.G.fam (o.tau z)).U f).Inc ((o.G.fam (o.tau z)).clsρ c f)
          (o.G.qword (o.tau z) (o.D.query z) f) b ∧
          (o.act (o.tau z) c f).rawKey (p f) b = κf f := fun f =>
      (o.act (o.tau z) c f).h2q3nsm_realize _ (hv.2 f) (hpre f) (hκ f _ (hκf f)) (hsel f).1
    choose b0 hInc hRaw using hreal
    let B : o.D.I → Option (Bool × Bool) := fun s => b0 (φ.symm (e s)).1 (φ.symm (e s)).2
    have hB : ∀ f j, B (e.symm (φ ⟨f, j⟩)) = b0 f j := by
      intro f j
      have h1 : e (e.symm (φ ⟨f, j⟩)) = φ ⟨f, j⟩ := e.apply_symm_apply _
      show b0 (φ.symm (e (e.symm (φ ⟨f, j⟩)))).1 (φ.symm (e (e.symm (φ ⟨f, j⟩)))).2 = b0 f j
      rw [h1, φ.symm_apply_apply]
    have hqB : ∀ s : o.D.I, o.G.qword (o.tau z) (o.D.query z) (φ.symm (e s)).1 (φ.symm (e s)).2
        = o.D.query z s := by
      intro s
      have := (hφ (φ.symm (e s)).1 (φ.symm (e s)).2).1 (o.D.query z)
      rw [this]
      congr 1
      simp
    have hd : AlignedDescends (o.D.query z) B := by
      intro s l hs
      have h1 := (hInc (φ.symm (e s)).1).2.2.1 (φ.symm (e s)).2 l (by rw [hqB]; exact hs)
      exact h1
    have hcount : (ordinaryLeafSites B).card - (ordinaryLeafSites (o.D.query z)).card
        = o.D.anchor := by
      have hsub : ordinaryLeafSites (o.D.query z) ⊆ ordinaryLeafSites B := by
        intro s hs
        simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        cases h : o.D.query z s with
        | none => simp [h] at hs
        | some l => simp [hd s l h]
      rw [← Finset.card_sdiff_of_subset hsub]
      have e1 : ordinaryLeafSites B \ ordinaryLeafSites (o.D.query z) =
          Finset.univ.filter (fun s => o.D.query z s = none ∧ B s ≠ none) := by
        ext s
        simp only [ordinaryLeafSites, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        cases h : o.D.query z s <;> cases h' : B s <;> simp
      rw [e1]
      rw [Finset.card_equiv (e.trans φ.symm)
        (t := Finset.univ.filter (fun a : (Σ f : Fin o.F, Fin ((o.G.fam (o.tau z)).U f).n) =>
          o.G.qword (o.tau z) (o.D.query z) a.1 a.2 = none ∧ b0 a.1 a.2 ≠ none)) ?_]
      · rw [Finset.card_filter, Fintype.sum_sigma, ← hv.1]
        apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.card_filter, ← h2q3nsm_resolved_priv _ _ (hInc f)]
        unfold resolvedIn privSet
        rw [Finset.filter_filter]
      · intro s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        rw [hqB]
    have hl : (ordinaryLeafSites (alignedDescendantEquiv (o.D.query z) ⟨B, hd⟩)).card =
        o.D.anchor := (alignedDescendantEquiv_order _ ⟨B, hd⟩).trans hcount
    let k0 := alignedTargetOrderEquiv o.D.anchor
      ⟨alignedDescendantEquiv (o.D.query z) ⟨B, hd⟩, hl⟩
    let β := alignedAnchorCappedBase o.D.sites o.D.cap (o.D.query z) o.D.anchor (o.hc z) k0
    have hβB : β.val = B := by
      show ((alignedDescendantEquiv (o.D.query z)).symm
        ((alignedTargetOrderEquiv o.D.anchor).symm k0).val).val = B
      simp [k0]
    have hbw : o.G.bw (o.tau z) β = b0 := by
      funext f j; rw [(hφ f j).2 β, hβB, hB]
    refine ⟨β, ⟨k0, rfl⟩, ?_, ?_⟩
    · rw [h2q3nsm_ownD_iff o z β c p hpre ω, hbw]
      refine ⟨?_, ?_⟩
      · funext f d
        apply Fin.ext
        exact congrFun (hInc f).2.2.2 ((o.G.fam (o.tau z)).sh f d)
      · intro f; rw [hRaw f]; exact (hsel f).2
    · intro f; rw [hbw, hRaw f]; exact hκf f

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: key-word injectivity and slot extraction (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- Base-`B` digit sums are injective on digits `< B`. -/
theorem nsr_digits_inj (B : ℕ) : ∀ (m : ℕ) (a b : Fin m → ℕ), (∀ i, a i < B) → (∀ i, b i < B) →
    ∑ i, a i * B^i.val = ∑ i, b i * B^i.val → a = b
  | 0, a, b, _, _, _ => funext fun i => Fin.elim0 i
  | m+1, a, b, ha, hb, h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    have e : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i * B^(i.val+1) = B * ∑ i : Fin m, f i * B^i.val :=
      fun f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e (fun i => a i.succ), e (fun i => b i.succ)] at h
    have h0 : a 0 = b 0 := by
      have h1 := ha 0
      have h2 := hb 0
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    have h3 : ∑ i : Fin m, a i.succ * B^i.val = ∑ i : Fin m, b i.succ * B^i.val := by
      rw [h0] at h
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hB this
    have := nsr_digits_inj B m (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) h3
    funext i
    refine Fin.cases h0 (fun i => ?_) i
    exact congrFun this i

theorem nsr_rawKeyWords_inj (U : UnitSpec) (κ κ' : UnitAct.RawKey U)
    (h : h2Q3RawKeyWords U κ = h2Q3RawKeyWords U κ') : κ = κ' := by
  unfold h2Q3RawKeyWords at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : κ.1 = κ'.1 := h2q3s2a_code_inj _ _ (by exact_mod_cast h1)
  have e2 := nsr_digits_inj (U.n+1) (U.L+1) (fun d => (κ.2 d).val) (fun d => (κ'.2 d).val)
    (fun d => (κ.2 d).isLt) (fun d => (κ'.2 d).isLt) (by exact_mod_cast h2)
  refine Prod.ext e1 (funext fun d => Fin.ext (congrFun e2 d))

theorem nsr_keyW_inj (U : UnitSpec) (a b : Option (UnitAct.RawKey U))
    (h : h2Q3NKeyW U a = h2Q3NKeyW U b) : a = b := by
  cases a <;> cases b
  · rfl
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · rw [nsr_rawKeyWords_inj U _ _ h]

/-- A fixed-width flat map determines its pieces. -/
theorem nsr_flatMap_inj : ∀ (F w : ℕ) (g g' : Fin F → List ℤ),
    (∀ f, (g f).length = w) → (∀ f, (g' f).length = w) →
    (List.finRange F).flatMap g = (List.finRange F).flatMap g' → g = g'
  | 0, w, g, g', _, _, _ => funext fun f => Fin.elim0 f
  | F+1, w, g, g', hg, hg', h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map] at h
    have hl := List.append_inj h (by rw [hg 0, hg' 0])
    have ih := nsr_flatMap_inj F w (fun i => g i.succ) (fun i => g' i.succ) (fun i => hg _)
      (fun i => hg' _) (by simpa [Function.comp_def] using hl.2)
    funext f
    refine Fin.cases hl.1 (fun i => ?_) f
    exact congrFun ih i

theorem nsr_keyW_len (U : UnitSpec) (o : Option (UnitAct.RawKey U)) : (h2Q3NKeyW U o).length = 2 := by
  cases o <;> simp [h2Q3NKeyW, h2Q3RawKeyWords]

theorem nsr_keyflat_len {F : ℕ} (g : Fin F → List ℤ) (hg : ∀ f, (g f).length = 2) :
    ((List.finRange F).flatMap g).length = 2*F := by
  rw [List.length_flatMap]
  simp [hg, List.sum_const_nat, Nat.mul_comm]

/-- Two segments at the same address of equal length agree. -/
theorem nsr_seg_unique {μ : ℕ → ℤ} {a : ℕ} {l l' : List ℤ} (h : Seg μ a l) (h' : Seg μ a l')
    (hl : l.length = l'.length) : l = l' := by
  refine List.ext_getElem hl fun i hi hi' => ?_
  rw [← h i hi, ← h' i hi']

/-- The `k`-th slot of a list of equal-width lists. -/
theorem nsr_flatten_slot {μ : ℕ → ℤ} {a w : ℕ} : ∀ (kl : List (List ℤ)), (∀ e ∈ kl, e.length = w) →
    Seg μ a kl.flatten → ∀ (k : ℕ) (hk : k < kl.length), Seg μ (a+k*w) kl[k]
  | [], _, _, k, hk => absurd hk (by simp)
  | e :: kl, hl, hs, k, hk => by
    rw [List.flatten_cons, h2q3s_seg_append] at hs
    have he := hl e (by simp)
    cases k with
    | zero => simpa using hs.1
    | succ k =>
      have := nsr_flatten_slot kl (fun e' h' => hl e' (by simp [h'])) (by
        have h2 := hs.2
        rwa [he, show a + w = a + w from rfl] at h2) k (by simpa using hk)
      simpa [Nat.succ_mul, show a + w + k * w = a + (k * w + w) by ring, show a + (k+1) * w = a + (k * w + w) by ring] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the per-slot test is the selection condition (pure)

For a route record `s = (rl z)[t]` and a slot `k < keys`: the slot's words decode to a
`kk : ∀ f, Option RawKey` fitting `(p, ω)`, and the selection condition holds iff every
component is present and passes `h2Q3NUnitSel`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem nsr_rec_slot {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (e : o.D.I ≃ Fin (h2QSites x hp)) {ng : ℕ} (gd : Fin ng → List ℤ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ) (live : Set ℤ) (geo fr' grp fr : ℕ)
    (hgeo : H2MGeomAt o.G e mem live geo fr') (hrec : H2Q3NRecAt o gd mem live grp fr)
    (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length)
    (hrte : h2Q3NRte o z (gd ((rl z).get t))) :
    ∃ (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
      (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) (keys descPtr keyPtr : ℕ),
      (o.G.fam (o.tau z)).ValidCls o.D.anchor c ∧
      (∀ f, (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some (p f)) ∧
      gd ((rl z).get t) = h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
      mem (grp+5*((rl z).get t).val+2) = (keys : ℤ) ∧
      mem (grp+5*((rl z).get t).val+3) = (descPtr : ℤ) ∧
      mem (grp+5*((rl z).get t).val+4) = (keyPtr : ℤ) ∧
      Seg mem descPtr ((gd ((rl z).get t)).eraseIdx 2) ∧ H2Q3SIn live 0 fr descPtr (2+2*o.F) ∧
      H2Q3SIn live 0 fr keyPtr (keys*(2*o.F)) ∧
      ∀ k < keys, ∃ kk : ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f)),
        (∀ f κ, kk f = some κ → (o.act (o.tau z) c f).KeyFits ((o.G.fam (o.tau z)).clsρ c f) (p f)
          (ω f) κ) ∧
        Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) ∧
        (h2Q3NSelCond o gd rl mem grp z t k ↔ ∀ f, ∃ κf, kk f = some κf ∧
          h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f)
            (o.smp (o.tau z) c f) (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf) := by
  classical
  let _ := o.D.fin
  let _ := o.D.ord
  obtain ⟨-, hrs⟩ := hrec
  obtain ⟨t', τ, c0, p0, ω0, keys, descPtr, keyPtr, kl, hdesc, hseg, hdseg, hdin, hks, hnd, hkseg,
    hkin, hkl⟩ := hrs ((rl z).get t)
  obtain ⟨c, hv, p, ω, hrte1, hrte2⟩ := hrte
  obtain ⟨hv0, hd0⟩ := hdesc
  rw [hrte1] at hd0
  obtain ⟨-, hτ, hcode, hpv, hωv⟩ := h2q3nsm_descW_inj hd0
  have hτ' : τ = o.tau z := Fin.ext (by exact_mod_cast hτ.symm)
  subst hτ'
  have hcc : c0 = c := by
    calc c0 = _ := (h2Q3S_clsOf_code_done (o.G.fam (o.tau z)) c0).symm
      _ = _ := by rw [← hcode]
      _ = c := h2Q3S_clsOf_code_done (o.G.fam (o.tau z)) c
  subst hcc
  have hpp : p0 = p := funext fun f => Fin.ext (by exact_mod_cast (congrFun hpv f).symm)
  have hωω : ω0 = ω := funext fun f => h2q3s2a_code_inj _ _ (by exact_mod_cast (congrFun hωv f).symm)
  subst hpp hωω
  have hs := fun i (hi : i < 5) => hseg i (by simpa using hi)
  have m2 : mem (grp+5*((rl z).get t).val+2) = (keys : ℤ) := by simpa using hs 2 (by omega)
  have m3 : mem (grp+5*((rl z).get t).val+3) = (descPtr : ℤ) := by simpa using hs 3 (by omega)
  have m4 : mem (grp+5*((rl z).get t).val+4) = (keyPtr : ℤ) := by simpa using hs 4 (by omega)
  have hpre : ∀ f, (o.act (o.tau z) c0 f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) =
      some (p0 f) := fun f => (hrte2 f).1
  have hlen : ∀ kw ∈ kl, kw.length = 2*o.F := by
    intro kw hkw
    obtain ⟨kk, -, rfl⟩ := (hkl kw).mp hkw
    exact nsr_keyflat_len _ fun f => nsr_keyW_len _ _
  refine ⟨c0, p0, ω0, keys, descPtr, keyPtr, hv0, hpre, hrte1, m2, m3, m4, hdseg, hdin, hkin, ?_⟩
  intro k hk
  have hk' : k < kl.length := by rw [hks]; exact hk
  obtain ⟨kk, hfit, hkw⟩ := (hkl kl[k]).mp (List.getElem_mem hk')
  have hslot := nsr_flatten_slot kl hlen hkseg k hk'
  have hseg_kk : Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) :=
    hkw ▸ hslot
  refine ⟨kk, hfit, hseg_kk, ?_⟩
  have hcore : ∀ β : o.D.Base,
      (Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
        ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))) ↔
      ∀ f, kk f = some ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))) := by
    intro β
    have hl1 : ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)).length = 2*o.F :=
      nsr_keyflat_len _ fun f => nsr_keyW_len _ _
    have hl2 : ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
        ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))).length = 2*o.F :=
      nsr_keyflat_len _ fun f => by simp [h2Q3RawKeyWords]
    constructor
    · intro hs'
      have hu := nsr_seg_unique hseg_kk hs' (by rw [hl1, hl2])
      have hi := nsr_flatMap_inj o.F 2 _ _ (fun f => nsr_keyW_len _ _)
        (fun f => by simp [h2Q3RawKeyWords]) hu
      intro f
      exact nsr_keyW_inj _ _ _ (congrFun hi f)
    · intro h
      have hu : ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) =
          (List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
            ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f)) := by
        congr 1; funext f; rw [h f]; rfl
      rw [← hu]; exact hseg_kk
  constructor
  · rintro ⟨β, kp', hβ, hown, hkp, hlt, hseg'⟩
    have hkp' : kp' = keyPtr := by
      have := hkp.symm.trans m4
      exact_mod_cast this
    subst hkp'
    have hOwn : h2Q3NOwnD o z β = h2Q3NDescW o.F (o.D.request z) (o.tau z).val
        (h2Q3ClsCode _ c0) (fun f => ((p0 f).val : ℤ)) (fun f => (h2Q3WordCode (ω0 f) : ℤ)) :=
      hown.symm.trans hrte1
    obtain ⟨hcls, hfo⟩ := (h2q3nsm_ownD_iff o z β c0 p0 hpre ω0).mp hOwn
    dsimp only at hseg'
    generalize hcg : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β) = c' at hseg'
    have hc' : c0 = c' := (hcg.symm.trans hcls).symm
    subst hc'
    simp only [hpre] at hseg'
    have hk2 := (hcore β).mp hseg'
    exact (h2Q3N_selChar_done C o e mem live geo fr' hgeo z c0 hv0 p0 hpre ω0 kk hfit).mp
      ⟨β, hβ, hOwn, hk2⟩
  · intro hall
    obtain ⟨β, hβ, hOwn, hk2⟩ := (h2Q3N_selChar_done C o e mem live geo fr' hgeo z c0 hv0 p0 hpre
      ω0 kk hfit).mpr hall
    obtain ⟨hcls, hfo⟩ := (h2q3nsm_ownD_iff o z β c0 p0 hpre ω0).mp hOwn
    refine ⟨β, keyPtr, hβ, hrte1.trans hOwn.symm, m4, ?_, ?_⟩
    · rw [m2]; exact_mod_cast hk
    · dsimp only
      generalize hcg : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β) = c'
      have hc' : c0 = c' := (hcg.symm.trans hcls).symm
      subst hc'
      simp only [hpre]
      exact (hcore β).mpr hk2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: reading the descriptor words (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem nsr_pairs_get : ∀ (n : ℕ) (pv ωv : Fin n → ℤ) (f : Fin n),
    ((List.finRange n).flatMap fun f => [pv f, ωv f])[2*f.val]? = some (pv f) ∧
    ((List.finRange n).flatMap fun f => [pv f, ωv f])[2*f.val+1]? = some (ωv f)
  | 0, pv, ωv, f => Fin.elim0 f
  | n+1, pv, ωv, f => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun i => ?_) f
    · simp
    · have ih := nsr_pairs_get n (fun i => pv i.succ) (fun i => ωv i.succ) i
      have e1 : 2*(i.succ).val = 2*i.val+2 := by simp [Fin.val_succ]; ring
      rw [e1, show 2*i.val+2+1 = (2*i.val+1)+2 by ring]
      try simp only [Function.comp_def] at ih ⊢
      constructor
      · rw [List.getElem?_append_right (by simp) ]; simpa using ih.1
      · rw [List.getElem?_append_right (by simp) ]; simpa using ih.2

theorem nsr_desc_read {μ : ℕ → ℤ} {d F tag τ code : ℕ} {pv ωv : Fin F → ℤ}
    (h : Seg μ d ((h2Q3NDescW F tag τ code pv ωv).eraseIdx 2)) :
    μ d = τ ∧ μ (d+1) = code ∧ ∀ f : Fin F, μ (d+2+2*f.val) = pv f ∧ μ (d+3+2*f.val) = ωv f := by
  have e : (h2Q3NDescW F tag τ code pv ωv).eraseIdx 2 =
      [(τ : ℤ), (code : ℤ)] ++ (List.finRange F).flatMap fun f => [pv f, ωv f] := by
    simp [h2Q3NDescW, List.eraseIdx]
  rw [e, h2q3s_seg_append] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1 0 (by simp), by simpa using h1 1 (by simp), fun f => ?_⟩
  have hl : ((List.finRange F).flatMap fun f => [pv f, ωv f]).length = 2*F := by
    simp [List.length_flatMap]; ring
  obtain ⟨g1, g2⟩ := nsr_pairs_get F pv ωv f
  have i1 : 2*f.val < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  have i2 : 2*f.val+1 < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  rw [List.getElem?_eq_getElem i1] at g1
  rw [List.getElem?_eq_getElem i2] at g2
  have a1 := h2 (2*f.val) i1
  have a2 := h2 (2*f.val+1) i2
  have L : ([(τ : ℤ), (code : ℤ)] : List ℤ).length = 2 := rfl
  rw [L] at a1 a2
  exact ⟨a1.trans (Option.some.inj g1), by
    have := a2.trans (Option.some.inj g2)
    rwa [show d+2+(2*f.val+1) = d+3+2*f.val by ring] at this⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the finished `smpTab` entries
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_idx_inj {a a' f f' F : ℕ} (hf : f < F) (hf' : f' < F) (h : a*F+f = a'*F+f') :
    a = a' ∧ f = f' := by
  have hF : 0 < F := by omega
  have e1 : (a*F+f)/F = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hf, zero_add]
  have e2 : (a'*F+f')/F = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hf', zero_add]
  have e3 : (a*F+f)%F = f := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
  have e4 : (a'*F+f')%F = f' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf']
  refine ⟨?_, ?_⟩
  · rw [← e1, ← e2, h]
  · rw [← e3, ← e4, h]

section

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)

/-- The finished entry of `(τ, c, f)`: its base pointer at `smpTab`, its outputs in `[top, bump)`. -/
def H2q3s7cEntry (NC smpTab top : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bump : ℕ) (τ : Fin T)
    (c : (G.fam τ).Cls) (f : Fin F) : Prop :=
  ∃ base : ℕ, mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) = (base : ℤ) ∧ top ≤ base ∧
    base+2*(((G.fam τ).U f).catalog ((G.fam τ).uact (selPolicy C (sel τ)) c f).j).length ≤ bump ∧
    oracleLightDenseSpan live base
      (2*(((G.fam τ).U f).catalog ((G.fam τ).uact (selPolicy C (sel τ)) c f).j).length) ∧
    ∀ p : ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre, ∃ ptr : ℕ,
      Seg mem (base+2*p.val) [(ptr : ℤ),((h2Q3Smp C G sel τ c f p).length : ℤ)] ∧
      Seg mem ptr ((h2Q3Smp C G sel τ c f p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧
      base ≤ ptr ∧ ptr+(h2Q3Smp C G sel τ c f p).length ≤ bump ∧
      oracleLightDenseSpan live ptr (h2Q3Smp C G sel τ c f p).length

/-- All entries of index `< k`. -/
def H2q3s7cDone (NC smpTab top k : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bump : ℕ) : Prop :=
  ∀ (τ : Fin T) (c : (G.fam τ).Cls), (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
    (τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val < k →
    H2q3s7cEntry C G sel NC smpTab top mem live bump τ c f

variable {C G sel}

theorem H2q3s7cEntry.frame {NC smpTab top : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {bump bump' : ℕ} {τ : Fin T} {c : (G.fam τ).Cls} {f : Fin F}
    (h : H2q3s7cEntry C G sel NC smpTab top mem live bump τ c f)
    (hSame : ∀ z, top ≤ z → z < bump → mem' z = mem z)
    (hIdx : mem' (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) =
      mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val))
    (hLive : live ⊆ live') (hb : bump ≤ bump') :
    H2q3s7cEntry C G sel NC smpTab top mem' live' bump' τ c f := by
  obtain ⟨base, e1, e2, e3, e4, e5⟩ := h
  refine ⟨base, hIdx.trans e1, e2, by omega, h2q3_dense_mono hLive e4, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, s3, s4, s5⟩ := e5 p
  have hp := p.isLt
  refine ⟨ptr, s1.congr fun i hi => hSame _ (by omega) (by simp at hi; omega),
    s2.congr fun i hi => hSame _ (by omega) (by simp at hi; omega), s3, by omega,
    h2q3_dense_mono hLive s5⟩

theorem H2q3s7cDone.frame {NC smpTab top k : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {bump bump' : ℕ} (h : H2q3s7cDone C G sel NC smpTab top k mem live bump)
    (hSame : ∀ z, top ≤ z → z < bump → mem' z = mem z)
    (hIdx : ∀ i, i < k → mem' (smpTab+i) = mem (smpTab+i))
    (hLive : live ⊆ live') (hb : bump ≤ bump') :
    H2q3s7cDone C G sel NC smpTab top k mem' live' bump' := fun τ c hv f hk =>
  (h τ c hv f hk).frame hSame (by rw [Nat.add_assoc, hIdx _ hk, ← Nat.add_assoc]) hLive hb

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
# H2 / Q3, samples P7c: one unit of a valid class
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_cellsU_ge (U : UnitSpec) : U.n+U.L+8 ≤ h2Q3SCellsU U := by
  unfold h2Q3SCellsU
  have h1 : U.n < 25^U.n := Nat.lt_pow_self (by norm_num)
  have h2 : (U.L+4)*(64+16*25^U.n) ≤ (h2Q3SCatS U+2)*(U.L+4)*(64+16*25^U.n) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem h2q3s7c_glob_code {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {g top : ℕ} (h : H2Q3SGlobAt C G sel NC mem live g top)
    (τ : Fin T) (c : (G.fam τ).Cls) : h2Q3ClsCode (G.fam τ) c < NC := by
  obtain ⟨L, nmax, -, -, -, -, -, -, hfam, hNC, -⟩ := h
  have := h2q3s7c_clsCode_lt (G.fam τ) c
  rw [(hfam τ).1, (hfam τ).2, ← hNC] at this; exact this

theorem h2q3s7c_glob_clsCode {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {g top : ℕ} (h : H2Q3SGlobAt C G sel NC mem live g top)
    (τ : Fin T) {code : ℕ} (hcode : code < NC) :
    h2Q3ClsCode (G.fam τ) (h2Q3ClsOf (G.fam τ) code) = code := by
  obtain ⟨L, nmax, -, -, -, -, -, -, hfam, hNC, -⟩ := h
  exact h2q3s7a_clsCode_clsOf _ _ (by rw [(hfam τ).1, (hfam τ).2, ← hNC]; exact hcode)

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_unit {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump code : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (τ : Fin T) (eL : (G.fam τ).L = E.L)
    (hcode : code < E.NC) (hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) (f : Fin F)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.top)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      σ.mem (E.dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 E.top E.dg (F*((G.fam τ).L+1)))
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (h26 : σ.loc 26 = (code : ℤ)) (h27 : σ.loc 27 = (f.val : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+(h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW E.L) ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+f.val) σ.mem r bump) :
    IEnds lim P d (h2q3s7cUnit A.ctx A.unitRun) σ r
      (c1*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3)+
        c2*h2Q3SUW ((G.fam τ).U f)+60) fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y ≠ 24 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+(h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW E.L) ∧ r ⊆ r' ∧
        (∀ z, z < bump → z ≠ E.smpTab+((τ.val*E.NC+code)*F+f.val) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+f.val+1) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hUL : ((G.fam τ).U f).L = E.L := by rw [(G.fam τ).hL f, eL]
  have hCW : h2Q3SCtxW E.L = 3*E.L+14 := by unfold h2Q3SCtxW; ring
  have hcu := h2q3s7c_cellsU_ge ((G.fam τ).U f)
  rw [hUL] at hcu
  have htop := hb
  have hTop' : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hidx : (τ.val*E.NC+code)*F+f.val < E.T*E.F*E.NC := by
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt hcode) f.isLt
    rw [eT, eF, show T*F*E.NC = T*E.NC*F by ring]; exact this
  have l2 := hR.get 2 (z := E.fr) (by decide) rfl
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l14 := hR.get 14 (z := E.L) (by decide) rfl
  have l18 := hR.get 18 (z := E.NC) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  have l22 := hR.get 22 (z := E.smpTab) (by decide) rfl
  unfold h2q3s7cUnit
  refine IEnds.setI (IPR.var h24) (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.addN (IPR.var a1) (IPR.addN (IPR.mulN (IPR.var (by rw [o1 14 (by decide)]; exact l14))
    (IPR.const (n := 3) (by omega)) (cS _ (by omega))) (IPR.const (n := 14) (by omega)) (cS _ (by omega)))
    (cS _ (by omega))) (by simp [Expr.cost] <;> omega) fun σ2 a2' o2 m2 => ?_
  have a2 : σ2.loc 33 = ((bump+(3*E.L+14) : ℕ) : ℤ) := by rw [a2']; push_cast; ring
  have m12 : σ2.mem = σ.mem := m2.trans m1
  have q2 : ∀ y, y ≠ 32 → y ≠ 33 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  -- ctx
  have hctx := (hCl lim (d+1) D hc G sel E.NC σ2.mem r E.fr E.top τ code E.dg (by rw [m12]; exact hG)
    (by have := hS.space_le; omega) hcode (by rw [m12]; exact hdg) hdgIn hS (by omega) hUW hOW hnS
    hsum).2 hval f bump (bump+(3*E.L+14)) hb (by rw [eL, hCW]) (by rw [hUL]; omega)
  have l25 : σ2.loc 25 = (τ.val : ℤ) := by rw [q2 25 (by decide) (by decide)]; exact h25
  have l26 : σ2.loc 26 = (code : ℤ) := by rw [q2 26 (by decide) (by decide)]; exact h26
  have l27 : σ2.loc 27 = (f.val : ℤ) := by rw [q2 27 (by decide) (by decide)]; exact h27
  refine IEnds.callI hctx
    (.cons (IPR.var (by rw [q2 2 (by decide) (by decide)]; exact l2)) (.cons (IPR.var l25)
      (.cons (IPR.var l26) (.cons (IPR.var l27) (.cons (IPR.var (by rw [o2 32 (by decide)]; exact a1))
      (.cons (IPR.var a2) (.cons (IPR.var (by rw [q2 21 (by decide) (by decide)]; exact l21)) .nil)))))))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret3 μ3 r3 ⟨hSame3, hsub3, hAt3, hBnd3⟩ σ3 a3 o3 m3
  -- unitRun
  have hUWf : ((h2Q3SUnitWord ((G.fam τ).U f).n ((G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word := by
    rw [(G.fam τ).hL f]
    exact le_trans (by exact_mod_cast h2q3s7a_unitWord_mono _ (hnS f)) hUW
  have hrun := hUR lim (d+1) ((G.fam τ).U f)
    ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
    ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ3 r3 bump (bump+h2Q3SCtxW (G.fam τ).L)
    (bump+(3*E.L+14)) ⟨hS, by omega, hUWf⟩ hAt3 hBnd3 (by rw [eL, hCW]) (by omega)
  refine IEnds.callI (by rw [m3]; exact hrun)
    (.cons (IPR.var (by rw [o3 32 (by decide), o2 32 (by decide)]; exact a1))
      (.cons (IPR.var (by rw [o3 33 (by decide)]; exact a2)) .nil))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret4 μ4 r4 ⟨o', hret, ho', hSame4, hsub4, hOut⟩ σ4 a4 o4 m4
  have q4 : ∀ y, y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ4.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
    rw [o4 y h3, o3 y h4, q2 y h1 h2]
  have hkF : (τ.val*E.NC+code)*F+f.val < E.T*E.F*E.NC := hidx
  have hτN : τ.val*E.NC ≤ E.T*E.F*E.NC := by
    have := Nat.le_mul_of_pos_right ((τ.val*E.NC+code)) (show 0 < F by have := f.isLt; omega); omega
  have hsT : E.smpTab+E.T*E.F*E.NC ≤ lim.space := by omega
  have hF1 : τ.val*E.NC+code ≤ (τ.val*E.NC+code)*F :=
    Nat.le_mul_of_pos_right _ (by have := f.isLt; omega)
  have k22 : σ4.loc 22 = (E.smpTab : ℤ) := by
    rw [q4 22 (by decide) (by decide) (by decide) (by decide)]; exact l22
  have k25 : σ4.loc 25 = (τ.val : ℤ) := by
    rw [q4 25 (by decide) (by decide) (by decide) (by decide)]; exact h25
  have k18 : σ4.loc 18 = (E.NC : ℤ) := by
    rw [q4 18 (by decide) (by decide) (by decide) (by decide)]; exact l18
  have k26 : σ4.loc 26 = (code : ℤ) := by
    rw [q4 26 (by decide) (by decide) (by decide) (by decide)]; exact h26
  have k12 : σ4.loc 12 = (F : ℤ) := by
    rw [q4 12 (by decide) (by decide) (by decide) (by decide), ← eF]; exact l12
  have k27 : σ4.loc 27 = (f.val : ℤ) := by
    rw [q4 27 (by decide) (by decide) (by decide) (by decide)]; exact h27
  have hAddr : IPR lim σ4 r4 (v 22 +' ((((v 25 *' v 18) +' v 26) *' v 12) +' v 27))
      ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) :=
    IPR.addN (IPR.var k22) (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var k25) (IPR.var k18)
      (cS _ (by omega))) (IPR.var k26) (cS _ (by omega))) (IPR.var k12) (cS _ (by omega)))
      (IPR.var k27) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.storeI hAddr (IPR.var (by rw [o4 33 (by decide), o3 33 (by decide), a2]))
    (by omega) (by simp [Expr.cost] <;> omega) fun σ5 l5 m5 o5 => ?_
  refine IEnds.setL (IPR.var (by rw [l5, a4, hret])) (by simp [Expr.cost] <;> omega) fun σ6 a6 o6 m6 => ?_
  obtain ⟨hO1, hO2, hO3⟩ := hOut
  have hsame : ∀ z, z < bump → z ≠ E.smpTab+((τ.val*E.NC+code)*F+f.val) → σ6.mem z = σ.mem z := by
    intro z hz hne
    rw [m6, o5 z hne, m4, hSame4 z (Or.inl (by omega)), hSame3 z ⟨Or.inl hz, Or.inl (by omega)⟩, m12]
  have hup : ∀ z, bump+(3*E.L+14) ≤ z → σ6.mem z = μ4 z := fun z hz => by
    rw [m6, o5 z (by omega), m4]
  have hsub : r ⊆ insert ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) r4 :=
    fun z hz => Set.mem_insert_of_mem _ (hsub4 (hsub3 hz))
  have hcc := h2q3s7c_glob_clsCode hG τ hcode
  have hNew : H2q3s7cEntry C G sel E.NC E.smpTab E.top σ6.mem
      (insert ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) r4) o' τ (h2Q3ClsOf (G.fam τ) code) f := by
    refine ⟨bump+(3*E.L+14), ?_, by omega, hO1, h2q3_dense_mono (Set.subset_insert _ _) hO2, fun p => ?_⟩
    · rw [hcc, m6, Nat.add_assoc, m5]
    · obtain ⟨ptr, s1, s2, s3⟩ := hO3 p
      have hp := p.isLt
      refine ⟨ptr, s1.congr fun i hi => hup _ (by omega), s2.congr fun i hi => hup _ (by have := s3.1; omega),
        s3.1, s3.2.1, h2q3_dense_mono (Set.subset_insert _ _) s3.2.2⟩
  refine ⟨o', fun y h1 h2 h3 h4 h5 => ?_, by rw [a6], by omega, by rw [hCW]; omega, hsub, hsame, ?_⟩
  · rw [o6 y h1, l5]; exact q4 y h2 h3 h4 h5
  intro τ' c' hv' f' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
  · refine (hD τ' c' hv' f' hlt).frame (fun z hz1 hz2 => hsame z hz2 (by omega)) ?_ hsub (by omega)
    exact hsame _ (by omega) (by omega)
  · have hc' := h2q3s7c_glob_code hG τ' c'
    obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj f'.isLt f.isLt heq
    obtain ⟨e3, e4⟩ := h2q3s7c_idx_inj hc' hcode e1
    obtain rfl : τ' = τ := Fin.ext e3
    obtain rfl : f' = f := Fin.ext e2
    have hcls : c' = h2Q3ClsOf (G.fam τ') code := by
      rw [← e4, h2Q3S_clsOf_code_done]
    subst hcls
    exact hNew

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the semantic data of record `s` and reading the descriptor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Reading the descriptor words (with the tag). -/
theorem h2q3nkr_gd_read {μ : ℕ → ℤ} {d F tag τ code : ℕ} {pv ωv : Fin F → ℤ}
    (h : Seg μ d (h2Q3NDescW F tag τ code pv ωv)) :
    μ d = τ ∧ μ (d+1) = code ∧ μ (d+2) = tag ∧ Seg μ (d+3) ((List.finRange F).flatMap fun f => [pv f, ωv f]) ∧
      ∀ f : Fin F, μ (d+3+2*f.val) = pv f ∧ μ (d+4+2*f.val) = ωv f := by
  have e : h2Q3NDescW F tag τ code pv ωv =
      [(τ : ℤ), (code : ℤ), (tag : ℤ)] ++ (List.finRange F).flatMap fun f => [pv f, ωv f] := rfl
  rw [e, h2q3s_seg_append] at h
  obtain ⟨h1, h2⟩ := h
  have L : ([(τ : ℤ), (code : ℤ), (tag : ℤ)] : List ℤ).length = 3 := rfl
  rw [L] at h2
  refine ⟨by simpa using h1 0 (by simp), by simpa using h1 1 (by simp),
    by simpa using h1 2 (by simp), h2, fun f => ?_⟩
  have hl : ((List.finRange F).flatMap fun f => [pv f, ωv f]).length = 2*F := by
    simp [List.length_flatMap]; ring
  obtain ⟨g1, g2⟩ := nsr_pairs_get F pv ωv f
  have i1 : 2*f.val < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  have i2 : 2*f.val+1 < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  rw [List.getElem?_eq_getElem i1] at g1
  rw [List.getElem?_eq_getElem i2] at g2
  have a1 := h2 (2*f.val) i1
  have a2 := h2 (2*f.val+1) i2
  exact ⟨a1.trans (Option.some.inj g1), by
    have := a2.trans (Option.some.inj g2)
    rwa [show d+3+(2*f.val+1) = d+4+2*f.val by ring] at this⟩

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ}

/-- The semantic data of record `s`: a valid class with the prefixes and the words of its
descriptor, `ω` being none on the erased masks. -/
theorem h2q3nkr_sem (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    ∃ (σ : KRSem k) (t : ℕ), k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)) := by
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨τ, c, hv, p, ω, hω, t, hgd, hz⟩ := hd s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hall, -⟩ := hRec
  obtain ⟨z, hzs⟩ := hall s
  exact ⟨⟨τ, c, hv, p, ω, fun f i hi => ((hz z hzs).2.2 f).2.1 i hi⟩, t.val, hgd⟩

theorem h2q3nkr_seg_get {μ : ℕ → ℤ} {a i : ℕ} {l : List ℤ} {w : ℤ} (h : Seg μ a l)
    (hi : l[i]? = some w) : μ (a+i) = w := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h i hl, e]

theorem h2q3nkr_live {r : Set ℤ} {a n i : ℕ} (h : oracleLightDenseSpan r a n) (hi : i < n) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by positivity) (by exact_mod_cast hi)
  simpa using this

/-- The reads of the prelude. -/
theorem h2q3nkr_rd (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (g : ℕ) (s : Fin k.ng)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (hG : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F)))
    (hfr : k.fr₃ ≤ g) (hsp : g+(10+k.o.T*k.o.F) ≤ lim.space) :
    ∃ pol entTab, KRRd mem live lim.space k.r₃ g s.val k.o.r₀ k.gdT k.o.F
      ((k.o.G.fam σ.τ).L) k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  obtain ⟨hr0Seg, hr0span, hr07, -, hPol, -⟩ := ho
  obtain ⟨polTab, entTab, hPS, hPspan, hP3, hPNC, -, -, hE1, hE2, hEnt⟩ := hPol
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code hG σ.τ σ.c
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab', hgS, hgIn, hfam, hNC, -⟩ := hG
  obtain ⟨-, hgIn2, hgspan⟩ := hgIn
  have hLσ : (k.o.G.fam σ.τ).L = L := (hfam σ.τ).1
  have hgd2 := hgdSeg s
  rw [hgd] at hgd2
  obtain ⟨d1, d2, d3, -, -⟩ := h2q3nkr_gd_read hgd2
  have hsl : ∀ i, i < 3+2*k.o.F → ((k.gdT+s.val*(3+2*k.o.F)+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := h2q3nkr_live hgdIn.2.2 (i := s.val*(3+2*k.o.F)+i) (by
      have := h2q3_idx_lt s.isLt hi (b := i) (d := 3+2*k.o.F) (c := k.ng); nlinarith)
    simpa [add_assoc] using this
  have hgdb := hgdIn.2.1
  have hsb : s.val*(3+2*k.o.F)+(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := by nlinarith [s.isLt]
  have hz : s.val*(k.o.F+k.o.F+3) = s.val*(3+2*k.o.F) := by ring
  have e1 : mem (k.r₃+1) = (k.o.r₀ : ℤ) := h2q3nkr_seg_get hSeg (by simp)
  have e3 : mem (k.r₃+3) = (k.gdT : ℤ) := h2q3nkr_seg_get hSeg (by simp)
  have e8 : mem (k.o.r₀+5) = (k.o.pol : ℤ) := h2q3nkr_seg_get hr0Seg (by simp)
  have e9 : mem (k.o.pol+2) = (entTab : ℤ) := h2q3nkr_seg_get hPS (by simp)
  have e10 := (hEnt σ.τ σ.c σ.hv).1
  have e2 : mem (g+1) = (k.o.F : ℤ) := h2q3nkr_seg_get hgS (by simp)
  have e4 : mem (g+2) = (L : ℤ) := h2q3nkr_seg_get hgS (by simp)
  have e5 : mem (g+4) = (k.o.NC : ℤ) := h2q3nkr_seg_get hgS (by simp)
  refine ⟨k.o.pol, entTab, ⟨⟨e1, h2q3nkr_live hspan (i := 1) (by norm_num), by omega⟩,
    ⟨e3, h2q3nkr_live hspan (i := 3) (by norm_num), by omega⟩,
    ⟨e2, h2q3nkr_live hgspan (i := 1) (by norm_num), by omega⟩,
    ⟨by rw [hLσ]; exact e4, by simpa using h2q3nkr_live hgspan (i := 2) (by norm_num), by omega⟩,
    ⟨e5, h2q3nkr_live hgspan (i := 4) (by norm_num), by omega⟩,
    ⟨by rw [show k.gdT+s.val*(k.o.F+k.o.F+3) = k.gdT+s.val*(3+2*k.o.F)+0 by ring]; exact d1,
      by have := hsl 0 (by omega); simpa [show k.gdT+s.val*(k.o.F+k.o.F+3) = k.gdT+s.val*(3+2*k.o.F) by ring] using this, by omega⟩,
    ⟨by rw [show k.gdT+s.val*(k.o.F+k.o.F+3)+1 = k.gdT+s.val*(3+2*k.o.F)+1 by ring]; exact d2,
      by have := hsl 1 (by omega); simpa [show k.gdT+s.val*(k.o.F+k.o.F+3)+1 = k.gdT+s.val*(3+2*k.o.F)+1 by ring] using this, by omega⟩,
    ⟨e8, h2q3nkr_live hr0span (i := 5) (by norm_num), by omega⟩,
    ⟨e9, h2q3nkr_live hPspan (i := 2) (by norm_num), by omega⟩,
    ⟨e10, by
      have := h2q3nkr_live hE2 (i := σ.τ.val*k.o.NC+σ.code) (h2q3_idx_lt σ.τ.isLt hcode)
      simpa [add_assoc] using this, by
      have := h2q3_idx_lt σ.τ.isLt hcode (d := k.o.NC)
      have := Nat.zero_le (k.o.T*k.o.NC)
      omega⟩⟩⟩

/-- The descriptor cells of record `s`. -/
theorem h2q3nkr_desc (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ k.r₃ ∧
    mem (k.gdT+s.val*(k.o.F+k.o.F+3)+2) = (t : ℤ) ∧
    ((k.gdT+s.val*(k.o.F+k.o.F+3)+2 : ℕ) : ℤ) ∈ live ∧
    (∀ f : Fin k.o.F, mem (k.gdT+s.val*(k.o.F+k.o.F+3)+(4+(f.val+f.val))) =
      (h2Q3WordCode (σ.ω f) : ℤ) ∧
      ((k.gdT+s.val*(k.o.F+k.o.F+3)+(4+(f.val+f.val)) : ℕ) : ℤ) ∈ live) ∧
    (∀ i < k.o.F+k.o.F, ((k.gdT+s.val*(k.o.F+k.o.F+3)+3+i : ℕ) : ℤ) ∈ live ∧
      0 ≤ mem (k.gdT+s.val*(k.o.F+k.o.F+3)+3+i)) ∧
    Seg mem (k.gdT+s.val*(k.o.F+k.o.F+3)+3)
      ((List.finRange k.o.F).flatMap fun f => [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)]) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  have hgd2 := hgdSeg s
  rw [hgd] at hgd2
  obtain ⟨d1, d2, d3, d4, d5⟩ := h2q3nkr_gd_read hgd2
  have hz : s.val*(k.o.F+k.o.F+3) = s.val*(3+2*k.o.F) := by ring
  have hgdb := hgdIn.2.1
  have hsb : s.val*(3+2*k.o.F)+(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := by nlinarith [s.isLt]
  have hsl : ∀ i, i < 3+2*k.o.F → ((k.gdT+s.val*(3+2*k.o.F)+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := h2q3nkr_live hgdIn.2.2 (i := s.val*(3+2*k.o.F)+i) (by
      have := h2q3_idx_lt s.isLt hi (b := i) (d := 3+2*k.o.F) (c := k.ng); nlinarith)
    simpa [add_assoc] using this
  rw [hz]
  refine ⟨by omega, d3, by simpa using hsl 2 (by omega), fun f => ⟨?_, ?_⟩, fun i hi => ?_, d4⟩
  · have := (d5 f).2
    rwa [show k.gdT+s.val*(3+2*k.o.F)+4+2*f.val = k.gdT+s.val*(3+2*k.o.F)+(4+(f.val+f.val)) by ring] at this
  · have := hsl (4+2*f.val) (by omega)
    rw [show k.gdT+s.val*(3+2*k.o.F)+(4+(f.val+f.val)) = k.gdT+s.val*(3+2*k.o.F)+(4+2*f.val) by ring]
    exact this
  · refine ⟨by simpa [add_assoc] using hsl (3+i) (by omega), ?_⟩
    rcases Nat.even_or_odd' i with ⟨m, hm | hm⟩
    · have hmF : m < k.o.F := by omega
      have := (d5 ⟨m, hmF⟩).1
      subst hm
      simp only at this
      rw [this]; exact Int.natCast_nonneg _
    · have hmF : m < k.o.F := by omega
      have := (d5 ⟨m, hmF⟩).2
      subst hm
      simp only at this
      rw [show k.gdT+s.val*(3+2*k.o.F)+3+(2*m+1) = k.gdT+s.val*(3+2*k.o.F)+4+2*m by ring, this]
      exact Int.natCast_nonneg _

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the numeric facts of a record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkr_uw_ge (S L : ℕ) : 2^(14*S+10) ≤ h2Q3SUnitWord S L := by
  unfold h2Q3SUnitWord
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

theorem h2q3nkr_prodw (K F S : ℕ) (hK : K ≤ 2^(2*S)) (hF : F ≤ S) :
    K*(2*F+1)+F ≤ 2^(14*S+10) := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h2 : S ≤ 2^(2*S) := by
    have : 2^S ≤ 2^(2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : 2^(3*S+2) ≤ 2^(14*S+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2^(3*S+2) = 2^(2*S)*(2^S*4) := by
    rw [show 3*S+2 = 2*S+S+2 by ring, pow_add, pow_add]; ring
  have h5 : K*(2*F+1)+F ≤ 2^(2*S)*(2*S+1)+2^(2*S) := by
    have : K*(2*F+1) ≤ 2^(2*S)*(2*S+1) := Nat.mul_le_mul hK (by omega)
    omega
  have h6 : 2^(2*S)*(2*S+1)+2^(2*S) ≤ 2^(2*S)*(2^S*4) := by
    have : 2*S+2 ≤ 2^S*4 := by omega
    calc 2^(2*S)*(2*S+1)+2^(2*S) = 2^(2*S)*(2*S+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  omega

theorem h2q3nkr_sumw (S F : ℕ) (hF : F ≤ S) : S+F ≤ 2^(14*S+10) := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h3 : 2^(S+1) ≤ 2^(14*S+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h3
  omega

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ}

/-- The numeric facts of a record. -/
theorem h2q3nkr_facts (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    k.o.F ≤ h2QSites x hp ∧ (∀ τ f, ((k.o.G.fam τ).U f).n ≤ h2QSites x hp) ∧
    (∀ τ, (k.o.G.fam τ).L = k.o.L) ∧
    (∀ τ, k.o.NC*((k.o.G.fam τ).nmax+1) ≤ (x.n+h2QSites x hp+2)^2) ∧
    (∀ τ, ∑ f, ((k.o.G.fam τ).U f).n = h2QSites x hp) ∧
    (∀ s, h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*h2QSites x hp)) := by
  obtain ⟨hF0, hFS, hT0, -, -, -, hnS, -, -, hK⟩ := h2q3nkk_atoms k hRec
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts k.o ho
  refine ⟨hFS, hnS, fun τ => (hLn τ).1, fun τ => ?_, hsum, hK⟩
  have hNC := ho.2.2.2.2.2.2.2.2
  have hc2 := (hcap.2 τ).2
  rw [(hLn τ).1, (hLn τ).2] at hc2
  rw [(hLn τ).2]
  have hexp : 1 ≤ k.o.F*(k.o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : k.o.nmax+1 ≤ k.o.NC := by
    rw [hNC]
    calc k.o.nmax+1 = (k.o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hNC1 : k.o.NC ≤ x.n+h2QSites x hp+1 := by
    rw [hNC]
    calc (k.o.nmax+1)^(k.o.F*(k.o.L+1)) ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) :=
          Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hc2
  calc k.o.NC*(k.o.nmax+1) ≤ k.o.NC*k.o.NC := Nat.mul_le_mul_left _ hpow
    _ ≤ (x.n+h2QSites x hp+2)*(x.n+h2QSites x hp+2) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := (sq _).symm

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the hypotheses of the spec and the loop's static facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NKrecSpec` (without the depth). -/
structure KRHyp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g grp ws kp : ℕ) (s : Fin k.ng) : Prop where
  env : H2Q3NGEnv C Q Nb M ε ps lim k mem live
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F))
  fr : k.fr₃ ≤ g
  g_grp : g+(10+k.o.T*k.o.F) ≤ grp
  grp_ws : grp+5*k.ng ≤ ws
  ws_kp : ws+h2Q3NKWs k.o ≤ kp
  grpIn : oracleLightDenseSpan live grp (5*k.ng)
  sp : kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ lim.space
  std : Std lim
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}

theorem KRHyp.rec' (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
      k.Rec Q Nb M ε ps lim hn source plan b hb mem live := H.env

/-- The word bounds, as natural numbers. -/
theorem KRHyp.words (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    2^(14*h2QSites x hp+10) ≤ lim.word.toNat := by
  have h1 := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L :=
    Nat.le_mul_of_pos_left _ h2
  have := H.w2
  omega

theorem KRHyp.words' (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    ((2^(14*h2QSites x hp+10) : ℕ) : ℤ) ≤ lim.word := by
  have h1 := H.words
  have h2 := H.std.const_le
  calc ((2^(14*h2QSites x hp+10) : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by exact_mod_cast h1
    _ = lim.word := Int.toNat_of_nonneg (by omega)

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the static facts of the unit loop after the digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}

theorem h2q3nkr_sumB_le (σ : KRSem k) (hnS : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp) :
    KRSumB σ k.o.F ≤ k.o.F*(2*(1+2^(h2QSites x hp))) := by
  unfold KRSumB
  calc ∑ f ∈ Finset.range k.o.F, 2*(1+2^(KRnn σ f)) ≤
      ∑ f ∈ Finset.range k.o.F, 2*(1+2^(h2QSites x hp)) := by
        refine Finset.sum_le_sum fun f hf => ?_
        have : KRnn σ f ≤ h2QSites x hp := by
          unfold KRnn
          split_ifs with h
          · exact hnS _
          · omega
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
        omega
    _ = _ := by simp

theorem h2q3nkr_sumn (σ : KRSem k) (hs : ∑ f, ((k.o.G.fam σ.τ).U f).n = h2QSites x hp) :
    (∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1)) = h2QSites x hp + k.o.F := by
  rw [Finset.sum_add_distrib, hs]; simp

/-- The static facts after the digits. -/
theorem h2q3nkr_mkstat (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (t0 : SlSt)
    (hμ : ∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → t0.μ y = mem y)
    (hr : live ⊆ t0.r)
    (hdig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
      t0.μ (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
        ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ))
    (hdIn : H2Q3SIn t0.r 0 (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.o.F*((k.o.G.fam σ.τ).L+1))) :
    KRStat lim σ t0 g (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.gdT+s.val*(k.o.F+k.o.F+3))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F))
      (ws+h2Q3NKWs k.o) := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code H.glob σ.τ σ.c
  have hWw := H.words
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hLσ := hL σ.τ
  have hsumB := h2q3nkr_sumB_le σ (hnS σ.τ)
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hsp := H.sp
  have hws := H.ws_kp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L :=
    Nat.le_mul_of_pos_left _ h2
  refine ⟨?_, by omega, le_rfl, hcode, hdig, hdIn, H.std, ?_, ?_, hnS σ.τ, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact h2q3s7c_globAt_frame C H.glob (fun z hz => hμ z (Or.inl (by omega))) hr (by omega)
  · rw [hLσ]; exact le_trans (by exact_mod_cast h3) H.w2
  · rw [hLσ]; exact H.w2
  · rw [h2q3nkr_sumn σ (hsum σ.τ)]
    have := h2q3nkr_sumw (h2QSites x hp) k.o.F hFS
    have := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
    have h4 : (h2QSites x hp + k.o.F : ℕ) ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L := by omega
    exact le_trans (by exact_mod_cast h4) H.w2
  · intro f
    obtain ⟨c1, c2⟩ := hdc4 f
    refine ⟨?_, ?_, by omega⟩
    · rw [hμ _ (Or.inl (by omega))]; exact c1
    · exact hr c2
  · rw [hLσ]
    rw [hKW]
    unfold h2Q3SCtxW
    have e1 : k.o.F*(2*(1+2^(h2QSites x hp))) = k.o.F*(2*2^(h2QSites x hp))+2*k.o.F := by ring
    have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
    have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the head, the loads and the digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

/-- The state after the two preludes. -/
theorem h2q3nkr_pre (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    let s0 := m3init [k.r₃, g, grp, s.val, ws, kp] mem live
    smOk h2q3nkuE0 lim P d B h2q3nkrPA s0 ∧
    smOk h2q3nkuE0 lim P d B h2q3nkrPB (smRun h2q3nkuE0 h2q3nkrPA s0) ∧
    (let t2 := smRun h2q3nkuE0 h2q3nkrPB (smRun h2q3nkuE0 h2q3nkrPA s0)
     t2.μ = mem ∧ t2.r = live ∧ t2.ρ 1 = g ∧ t2.ρ 2 = grp ∧ t2.ρ 3 = s.val ∧ t2.ρ 4 = ws ∧
      t2.ρ 5 = kp ∧ t2.ρ 8 = k.o.F ∧ t2.ρ 9 = (k.o.G.fam σ.τ).L ∧
      t2.ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) ∧ t2.ρ 14 = σ.τ.val ∧ t2.ρ 15 = σ.code ∧
      t2.ρ 18 = k.o.entC σ.τ σ.c ∧ t2.ρ 20 = ws+k.o.F*((k.o.G.fam σ.τ).L+1) ∧
      t2.ρ 21 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) ∧
      t2.ρ 22 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) := by
  intro s0
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, -⟩ := h2q3nkr_desc k hR s σ t hgd
  have hgsp : g+(10+k.o.T*k.o.F) ≤ lim.space := by
    have h1 := H.g_grp; have h2 := H.grp_ws; have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)); omega
  obtain ⟨pol, entTab, hrd⟩ := h2q3nkr_rd k hR g s σ t hgd H.glob H.fr hgsp
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  have hs0 : ∀ x, s0.ρ x = [k.r₃, g, grp, s.val, ws, kp].getD x 0 := fun x => rfl
  have hs0μ : s0.μ = mem := rfl
  have hs0r : s0.r = live := rfl
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hws := H.ws_kp
  have hsp := H.sp
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hLσ := hL σ.τ
  have hdc1' : k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ lim.space := by
    have := H.g_grp; have := H.fr; have := hdc1; omega
  have hmul : s.val*(k.o.F+k.o.F+3)+k.gdT ≤ lim.space := by omega
  have hFB : k.o.F+k.o.F+3 ≤ B := by omega
  have hpa := h2q3nkr_pa_ok (E := h2q3nkuE0) (lim := lim) (P := P) (d := d) (B := B) s0 k.r₃ g s.val
    k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c)
    (hs0 0) (hs0 1) (hs0 3) hrd hBsp hB5 hmul hFB
  have hpr := h2q3nkr_pa_run h2q3nkuE0 s0 k.r₃ g s.val k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC
    σ.τ.val σ.code (hs0 0) (hs0 1) (hs0 3) hrd.h1.1 hrd.h2.1 hrd.h3.1 hrd.h4.1 hrd.h5.1 hrd.h6.1
    hrd.h7.1
  obtain ⟨q6, q7, q8, q9, q10, q12, q13, q14, q15, qo, qm, qr⟩ := hpr
  set t1 := smRun h2q3nkuE0 h2q3nkrPA s0 with ht1
  have hrd1 : KRRd t1.μ t1.r lim.space k.r₃ g s.val k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC
      σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) := by rw [qm, qr]; exact hrd
  have h4 : t1.ρ 4 = ws := by rw [qo 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)]; rfl
  have hend : ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F) ≤ B := by
    rw [hLσ]; rw [hKW] at hws
    unfold h2Q3SCtxW at hws
    have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
    have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
    omega
  have hpb := h2q3nkr_pb_ok (E := h2q3nkuE0) (lim := lim) (P := P) (d := d) (B := B) t1 k.r₃ g s.val
    k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) ws hrd1 h4 q6 q8 q9
    q10 q14 q15 hBsp hB5 hend
  obtain ⟨r16, r17, r18, r19, r20, r21, r22, ro, rm, rr⟩ := h2q3nkr_pb_run h2q3nkuE0 t1 k.o.r₀
    k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) ws h4 q6 q8 q9 q10
    q14 q15 hrd1.h8.1 hrd1.h9.1 hrd1.h10.1
  have hq : ∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
      x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 →
      (smRun h2q3nkuE0 h2q3nkrPB t1).ρ x = s0.ρ x := fun x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      a13 a14 a15 a16 => by
    rw [ro x a10 a11 a12 a13 a14 a15 a16, qo x a1 a2 a3 a4 a5 a6 a7 a8 a9]
  refine ⟨hpa, hpb, ?_⟩
  have o8 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 8 = k.o.F := by
    rw [ro 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q8
  have o9 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 9 = (k.o.G.fam σ.τ).L := by
    rw [ro 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q9
  have o13 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) := by
    rw [ro 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q13
  have o14 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 14 = σ.τ.val := by
    rw [ro 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q14
  have o15 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 15 = σ.code := by
    rw [ro 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q15
  show (smRun h2q3nkuE0 h2q3nkrPB t1).μ = mem ∧ _
  refine ⟨by rw [rm, qm]; rfl, by rw [rr, qr]; rfl, hq 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 2 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 4 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 5 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), o8, o9, o13, o14, o15, r18, r20, r21, r22⟩

/-- The head: the loads and the digits. -/
theorem h2q3nkr_head (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cd : ℕ}
    {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+3 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d (smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0))))
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      (220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)))
      fun σ' r' => ∃ t0 : SlSt, σ' = t0.σ ∧ t0.r ⊆ r' ∧
        KRStat lim σ t0 g (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.gdT+s.val*(k.o.F+k.o.F+3))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F))
          (ws+h2Q3NKWs k.o) ∧
        live ⊆ t0.r ∧ (∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → t0.μ y = mem y) ∧
        t0.ρ 1 = g ∧ t0.ρ 2 = grp ∧ t0.ρ 3 = s.val ∧ t0.ρ 4 = ws ∧ t0.ρ 5 = kp ∧
        t0.ρ 8 = k.o.F ∧ t0.ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) ∧ t0.ρ 14 = σ.τ.val ∧
        t0.ρ 15 = σ.code ∧ t0.ρ 18 = k.o.entC σ.τ σ.c ∧
        t0.ρ 20 = ws+k.o.F*((k.o.G.fam σ.τ).L+1) ∧
        t0.ρ 21 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) ∧
        t0.ρ 22 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F) := by
  obtain ⟨hok1, hok2, hμ2, hr2, e1, e2, e3, e4, e5, e8, e9, e13, e14, e15, e18, e20, e21, e22⟩ :=
    h2q3nkr_pre hB hBsp hB5 H σ t hgd
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code H.glob σ.τ σ.c
  set s0 := m3init [k.r₃, g, grp, s.val, ws, kp] mem live with hs0
  have hσ0 : s0.σ = ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ := by
    rw [hs0, m3init_σ]; rfl
  rw [← hσ0]
  set t1 := smRun h2q3nkuE0 h2q3nkrPA s0 with ht1
  set t2 := smRun h2q3nkuE0 h2q3nkrPB t1 with ht2
  refine IEnds.mono (T := 100+(100+(cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2))+8)))
    ?_ (by omega) (fun _ _ h => h)
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPA s0 live (Set.Subset.refl _) hok1).mono
    (by simp [smCost, h2q3nkrPA, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPB t1 r1 hr1 hok2).mono
    (by simp [smCost, h2q3nkrPB, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ2 r2 ⟨rfl, hr2'⟩
  have hr2l : live ⊆ r2 := by rw [← hr2]; exact hr2'
  have hgsp : g+(10+k.o.T*k.o.F) ≤ lim.space := by
    have h1 := H.g_grp; have h2 := H.grp_ws; have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)); omega
  have hLσ := hL σ.τ
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hdgsp : ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ lim.space := by
    have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))
    rw [hLσ]; rw [hKW] at h3; omega
  have hG2 : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem r2 g (g+(10+k.o.T*k.o.F)) :=
    h2q3s7c_globAt_frame C H.glob (fun z hz => rfl) hr2l le_rfl
  have hwd : ((k.o.NC*((k.o.G.fam σ.τ).nmax+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hNC σ.τ) H.w4
  have hcd := Hc lim (d+1) k.o.D k.o.hc k.o.G k.o.sel k.o.NC mem r2 g (g+(10+k.o.T*k.o.F)) σ.τ
    σ.code ws hG2 hcode (by have := H.g_grp; have := H.grp_ws; omega) hdgsp H.std (by omega) hwd
  have hvals : (([v 1, v 14, v 15, v 4] : List Expr).map (slEv t2.ρ)).map (fun z : ℕ => (z : ℤ)) =
      [(g : ℤ), (σ.τ.val : ℤ), (σ.code : ℤ), (ws : ℤ)] := by
    simp [slEv, e1, e14, e15, e4]
  have hcd' : IMeets lim P A.cdig (d+1) ((([v 1, v 14, v 15, v 4] : List Expr).map (slEv t2.ρ)).map
      (fun z : ℕ => (z : ℤ))) t2.μ r2 (cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)))
      (fun _ μ' r' => SameOutside mem μ' ws (k.o.F*((k.o.G.fam σ.τ).L+1)) ∧ r2 ⊆ r' ∧
        H2Q3SIn r' 0 (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.o.F*((k.o.G.fam σ.τ).L+1)) ∧
        ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
          μ' (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
            ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ)) := by rw [hvals, hμ2]; exact hcd
  refine ((h2q3nkr_call_zero hB A.cdig [v 1, v 14, v 15, v 4] 23 t2 r2 (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega) (by omega) hcd').mono
    (by simp [Expr.cost]; omega) ?_)
  rintro σ' r' ⟨ret, μ', ⟨hso, hrr, hin, hdg⟩, rfl⟩
  have hu : ∀ i, i ≠ 23 → (Function.update t2.ρ 23 0) i = t2.ρ i := fun i hi =>
    Function.update_of_ne hi _ _
  have hμ' : ∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → μ' y = mem y := fun y hy => by
    have := hso y (by simp only [Outside]; omega)
    exact this
  refine ⟨⟨Function.update t2.ρ 23 0, μ', r'⟩, rfl, le_rfl, ?_, hr2l.trans hrr, hμ', ?_⟩
  · refine h2q3nkr_mkstat H σ t hgd ⟨Function.update t2.ρ 23 0, μ', r'⟩ hμ' (hr2l.trans hrr) hdg hin
  · refine ⟨(hu 1 (by omega)).trans e1, (hu 2 (by omega)).trans e2, (hu 3 (by omega)).trans e3,
      (hu 4 (by omega)).trans e4, (hu 5 (by omega)).trans e5, (hu 8 (by omega)).trans e8,
      (hu 13 (by omega)).trans e13, (hu 14 (by omega)).trans e14, (hu 15 (by omega)).trans e15,
      (hu 18 (by omega)).trans e18, (hu 20 (by omega)).trans e20, (hu 21 (by omega)).trans e21,
      (hu 22 (by omega)).trans e22⟩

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the descriptor copy stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_cp (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) (t : SlSt)
    (r0 : Set ℤ) (hr0 : t.r ⊆ r0) (kp a F τ code : ℕ) (h5 : t.ρ 5 = kp) (h8 : t.ρ 8 = F)
    (h13 : t.ρ 13 = a) (h14 : t.ρ 14 = τ) (h15 : t.ρ 15 = code) (hsep : a+3+(F+F) ≤ kp)
    (hsp : kp+2+(F+F) ≤ lim.space) (hlive : ∀ i < F+F, ((a+3+i : ℕ) : ℤ) ∈ t.r)
    (hnn : ∀ i < F+F, 0 ≤ t.μ (a+3+i)) (hFB : F+F ≤ B) :
    IEnds lim P d (smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) t.σ r0
      (100+((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5))
      fun σ' r' => ∃ t3 : SlSt, σ' = t3.σ ∧ t3.r ⊆ r' ∧ t.r ⊆ t3.r ∧
        t3.ρ 29 = kp+(2+(F+F)) ∧ (∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → t3.ρ i = t.ρ i) ∧
        t3.μ kp = τ ∧ t3.μ (kp+1) = code ∧ (∀ i < F+F, t3.μ (kp+2+i) = t.μ (a+3+i)) ∧
        (∀ y, (y < kp ∨ kp+2+(F+F) ≤ y) → t3.μ y = t.μ y) ∧
        (∀ i < F+F+2, ((kp+i : ℕ) : ℤ) ∈ t3.r) := by
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrPC t := by
    simp only [h2q3nkrPC, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h5, h8, h14, h15,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega
  have hrun : smRun h2q3nkuE0 h2q3nkrPC t =
      ⟨Function.update t.ρ 29 (kp+(2+(F+F))),
        Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ),
        insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)⟩ := by
    simp only [smRun, h2q3nkrPC, Sm.step_st_nku, Sm.step_set', slEv, h5, h8, h14, h15]
  refine IEnds.mono (T := 100+((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) ?_ le_rfl
    (fun _ _ h => h)
  refine (h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPC t r0 hr0 hok).mono
    (by simp [smCost, h2q3nkrPC, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_)
  rintro σ1 r1 ⟨rfl, hr1⟩
  rw [hrun] at hr1 ⊢
  set s1 : SlSt := ⟨Function.update t.ρ 29 (kp+(2+(F+F))),
    Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ),
    insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)⟩ with hs1
  have hcl := h2q3nkr_copy_loop (lim := lim) (P := P) (d := d) (B := B) hB hBsp s1 r1 hr1 kp a F
    (by simp [hs1, Function.update_apply, h5]) (by simp [hs1, Function.update_apply, h8])
    (by simp [hs1, Function.update_apply, h13]) hsep hsp
    (fun i hi => by
      show ((a+3+i : ℕ) : ℤ) ∈ insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hlive i hi)))
    (fun i hi => by
      show 0 ≤ Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ) (a+3+i)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hnn i hi)
    hB5 hFB
  refine hcl.mono le_rfl ?_
  rintro σ' r' ⟨t3, rfl, hr3, hsub, hμ, hlv, hρ⟩
  refine ⟨t3, rfl, hr3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  · rw [hρ 29 (by omega) (by omega)]; simp [hs1]
  · intro i h27 h28 h29
    rw [hρ i h27 h28]; simp [hs1, Function.update_apply, h29]
  · rw [hμ]; simp [KRcm, hs1, Function.update_apply]
  · rw [hμ]; simp [KRcm, hs1, Function.update_apply]
  · intro i hi
    rw [hμ]
    simp only [KRcm, hs1]
    rw [if_pos ⟨by omega, by omega⟩, show kp+2+i-(kp+2) = i by omega]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro y hy
    rw [hμ]
    simp only [KRcm, hs1]
    rw [if_neg (by omega)]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi
    by_cases h : i < 2
    · interval_cases i
      · exact hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) |> fun h => by simpa using h
      · exact hsub (Set.mem_insert _ _) |> fun h => by simpa using h
    · have := hlv (i-2) (by omega)
      rwa [show kp+2+(i-2) = kp+i by omega] at this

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the product of the option lists is the key list
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

theorem h2q3nkr_pm_nodup (σ : KRSem k) (items : Fin k.o.F → List (List ℤ))
    (hP : ∀ f, KRProps σ f (items f)) : (h2Q3NProd [] (List.ofFn items)).Nodup := by
  refine h2q3nkr_prod_nodup _ (fun l hl => ?_) (fun l hl it hit => ?_)
  · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact (hP f).1
  · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact (hP f).2.1 it hit

theorem h2q3nkr_pm_mem (σ : KRSem k) (items : Fin k.o.F → List (List ℤ))
    (hP : ∀ f, KRProps σ f (items f)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam σ.τ).U f)),
        (∀ f κ, kk f = some κ →
          (k.o.act σ.τ σ.c f).KeyFits ((k.o.G.fam σ.τ).clsρ σ.c f) (σ.p f) (σ.ω f) κ) ∧
        kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f) := by
  rw [h2q3nkr_prod_mem_fin]
  constructor
  · rintro ⟨kws, hk, rfl⟩
    have h : ∀ f, ∃ ko : Option (UnitAct.RawKey ((k.o.G.fam σ.τ).U f)),
        (∀ κ, ko = some κ → (σ.A f).KeyFits (σ.ρ f) (σ.p f) (σ.ω f) κ) ∧
        kws f = h2Q3NKeyW _ ko := fun f => ((hP f).2.2.2 (kws f)).1 (hk f)
    choose kk hkk hkw using h
    refine ⟨kk, fun f κ h => hkk f κ h, ?_⟩
    rw [show kws = fun f => h2Q3NKeyW _ (kk f) from funext hkw]
  · rintro ⟨kk, hkk, rfl⟩
    exact ⟨fun f => h2Q3NKeyW _ (kk f), fun f => ((hP f).2.2.2 _).2 ⟨kk f, hkk f, rfl⟩, rfl⟩

theorem h2q3nkr_pm_len (s : Fin k.ng) (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (items : Fin k.o.F → List (List ℤ)) (hP : ∀ f, KRProps σ f (items f)) :
    (h2Q3NProd [] (List.ofFn items)).length = h2Q3NKCnt k.o (k.gd s) := by
  rw [hgd]
  exact h2q3nkr_kcnt_eq k.o σ.τ σ.c σ.hv σ.p σ.ω t _ (h2q3nkr_pm_nodup σ items hP)
    (h2q3nkr_pm_mem σ items hP)

theorem h2q3nkr_pm_prod (items : Fin k.o.F → List (List ℤ)) :
    (∏ f, (items f).length) = (h2Q3NProd [] (List.ofFn items)).length := by
  rw [h2q3nkr_prod_length, List.map_ofFn]
  rw [List.prod_ofFn]; rfl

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the `prod` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_span_of {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i hi0 hi
  lift i to ℕ using hi0
  have := h i (by exact_mod_cast hi)
  simpa using this

/-- The call of `prod` with the empty header. -/
theorem h2q3nkr_prod_call (hB : (B : ℤ) ≤ lim.word) {cp : ℕ} {A : H2Q3NKAddr}
    (Hp : H2Q3NProdL cp A.prod P) (hS : Std lim) (hd : d+3 ≤ lim.depth) (t3 : SlSt) (r0 : Set ℤ)
    (hr0 : t3.r ⊆ r0) (F tab out : ℕ) (h8 : t3.ρ 8 = F) (h21 : t3.ρ 21 = tab)
    (h29 : t3.ρ 29 = out) (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    (hw : ∀ f, ∀ it ∈ items f, it.length = 2)
    (hit : ∀ f : Fin F, KRItem t3.μ r0 tab f.val (ptr f) (items f) ∧ ptr f+(items f).length*2 ≤ out)
    (htab : tab+2*F ≤ out) (hsp : out+(∏ f, (items f).length)*(0+F*2) ≤ lim.space)
    (hword : (((∏ f, (items f).length)*(0+F*2+1)+F : ℕ) : ℤ) ≤ lim.word) (hF : F ≤ B) (hout : out ≤ B) (hB5 : 5 ≤ B) :
    IEnds lim P d (.call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30) t3.σ r0
      (cp*((∏ f, (items f).length)*(0+F*2+1)+F+1)+14)
      fun σ' r' => ∃ t4 : SlSt, σ' = t4.σ ∧ t4.r ⊆ r' ∧ r0 ⊆ t4.r ∧
        t4.ρ 30 = ∏ f, (items f).length ∧ (∀ i, i ≠ 30 → t4.ρ i = t3.ρ i) ∧
        SameOutside t3.μ t4.μ out ((∏ f, (items f).length)*(0+F*2)) ∧
        oracleLightDenseSpan t4.r out ((∏ f, (items f).length)*(0+F*2)) ∧
        Seg t4.μ out (h2Q3NProd [] (List.ofFn items)).flatten := by
  have hvals : (([v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] : List Expr).map (slEv t3.ρ)).map
      (fun z : ℕ => (z : ℤ)) = [(F : ℤ), (tab : ℤ), (out : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ),
        (out : ℤ)] := by
    simp [slEv, h8, h21, h29]
  have hspan : oracleLightDenseSpan r0 tab (2*F) := by
    refine h2q3nkr_span_of fun i hi => ?_
    have hi' : i < 2*F := hi
    have hf : i/2 < F := by omega
    have := (hit ⟨i/2, hf⟩).1
    obtain ⟨-, -, -, m1, m2⟩ := this
    rcases Nat.even_or_odd' i with ⟨m, hm | hm⟩
    · have : m = i/2 := by omega
      subst this
      rw [show tab+i = tab+2*(i/2) by omega]; exact m1
    · have : m = i/2 := by omega
      subst this
      rw [show tab+i = tab+2*(i/2)+1 by omega]; exact m2
  have hp := Hp lim (d+1) F tab out 0 2 out [] items ptr t3.μ r0 hS (by omega) rfl hw
    (fun f => ⟨(hit f).1.1, (hit f).1.2.1, (hit f).1.2.2.1, (hit f).2⟩)
    hspan htab (by intro i hi; simp at hi) (fun i h0 hi => by simp at hi; omega) le_rfl hsp hword
  have hcall := h2q3nkr_call_nat hB A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30 t3 r0
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, h8, h21, h29] <;> omega)
    (d := d) (by omega) (T' := cp*((∏ f, (items f).length)*(0+F*2+1)+F+1))
    (R := fun ret μ' r' => ret = (((∏ f, (items f).length : ℕ)) : ℤ) ∧
      SameOutside t3.μ μ' out ((∏ f, (items f).length)*(0+F*2)) ∧ r0 ⊆ r' ∧
      oracleLightDenseSpan r' out ((∏ f, (items f).length)*(0+F*2)) ∧
      Seg μ' out (h2Q3NProd [] (List.ofFn items)).flatten)
    (by rw [hvals]; exact hp) (by rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine (hcall.mono (by simp [Expr.cost]; omega) ?_)
  rintro σ' r' ⟨ret, μ', ⟨rfl, hso, hrr, hdn, hseg⟩, rfl⟩
  refine ⟨⟨Function.update t3.ρ 30 (∏ f, (items f).length), μ', r'⟩, rfl, le_rfl, hrr, ?_, ?_, hso, hdn, hseg⟩
  · simp [Int.toNat_natCast]
  · intro i hi; simp [Function.update_apply, hi]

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the record stores and the return register
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPF : List Sm :=
  [.ld 31 (v 13 +' Light.k 2), .set 32 (v 2 +' (Light.k 5 *' v 3)), .st (v 32) (v 31),
    .st (v 32 +' Light.k 1) (v 18), .st (v 32 +' Light.k 2) (v 30), .st (v 32 +' Light.k 3) (v 5),
    .st (v 32 +' Light.k 4) (v 29), .set 0 (v 29 +' (v 30 *' (v 8 +' v 8)))]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_tail (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) (t4 : SlSt)
    (r0 : Set ℤ) (hr0 : t4.r ⊆ r0) (grp sn kp a F ent out rows tag : ℕ) (h2 : t4.ρ 2 = grp)
    (h3 : t4.ρ 3 = sn) (h5 : t4.ρ 5 = kp) (h8 : t4.ρ 8 = F) (h13 : t4.ρ 13 = a)
    (h18 : t4.ρ 18 = ent) (h29 : t4.ρ 29 = out) (h30 : t4.ρ 30 = rows)
    (htag : t4.μ (a+2) = (tag : ℤ)) (hlv : ((a+2 : ℕ) : ℤ) ∈ t4.r) (ha : a+2 < lim.space)
    (hrec : grp+5*sn+5 ≤ lim.space) (hret : out+rows*(F+F) ≤ lim.space) (hFF : F+F ≤ lim.space) :
    IEnds lim P d (smStmt h2q3nkrPF) t4.σ r0 200 fun σ' r' =>
      ∃ t5 : SlSt, σ' = t5.σ ∧ t5.r ⊆ r' ∧ t4.r ⊆ t5.r ∧ t5.ρ 0 = out+rows*(F+F) ∧
        Seg t5.μ (grp+5*sn) [(tag : ℤ), (ent : ℤ), (rows : ℤ), (kp : ℤ), (out : ℤ)] ∧
        (∀ y, (y < grp+5*sn ∨ grp+5*sn+5 ≤ y) → t5.μ y = t4.μ y) ∧
        (∀ i < 5, ((grp+5*sn+i : ℕ) : ℤ) ∈ t5.r) := by
  have hrd : t4.μ (a+2) = (tag : ℤ) := htag
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrPF t4 := by
    simp only [h2q3nkrPF, smOk, Sm.ok, Sm.step_ld', Sm.step_set', Sm.step_st_nku, slRok, slEv, h2, h3,
      h5, h8, h13, h18, h29, h30, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true,
      add_zero, hrd, Int.toNat_natCast]
    and_intros <;> first | trivial | omega | exact hlv | (rw [hrd]; exact Int.natCast_nonneg _)
  have hrun : smRun h2q3nkuE0 h2q3nkrPF t4 =
      ⟨Function.update (Function.update (Function.update t4.ρ 31 tag) 32 (grp+5*sn)) 0
          (out+rows*(F+F)),
        Function.update (Function.update (Function.update (Function.update (Function.update t4.μ
          (grp+5*sn) (tag : ℤ)) (grp+5*sn+1) (ent : ℤ)) (grp+5*sn+2) (rows : ℤ)) (grp+5*sn+3) (kp : ℤ))
          (grp+5*sn+4) (out : ℤ),
        insert ((grp+5*sn+4 : ℕ) : ℤ) (insert ((grp+5*sn+3 : ℕ) : ℤ) (insert ((grp+5*sn+2 : ℕ) : ℤ)
          (insert ((grp+5*sn+1 : ℕ) : ℤ) (insert ((grp+5*sn : ℕ) : ℤ) t4.r))))⟩ := by
    simp only [smRun, h2q3nkrPF, Sm.step_ld', Sm.step_set', Sm.step_st_nku, slEv, h2, h3, h5, h8, h13,
      h18, h29, h30, Function.update_apply, Nat.reduceEqDiff, reduceIte, hrd, Int.toNat_natCast]
  refine (smIEnds h2q3nkuE0 hB h2q3nkrPF t4 r0 hr0 hok).mono
    (by simp [smCost, h2q3nkrPF, Sm.cost, Expr.cost]) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  rw [hrun] at hr' ⊢
  refine ⟨_, rfl, hr', ?_, by simp, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
  · intro i hi
    have hi' : i < 5 := by simpa using hi
    interval_cases i <;> simp [Function.update_apply]
  · intro y hy
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro i hi
    simp only [Set.mem_insert_iff]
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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the front, the head and the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state after the unit loop, as the rest of `krec` needs it. -/
structure KRAfter {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} (σ : KRSem k) (mem : ℕ → ℤ) (live : Set ℤ)
    (grp ws wsEnd a tab out0 kp ent : ℕ) (s : ℕ) (ls : ℕ → List (List ℤ)) (tL : SlSt) : Prop where
  r2 : tL.ρ 2 = grp
  r3 : tL.ρ 3 = s
  r5 : tL.ρ 5 = kp
  r8 : tL.ρ 8 = k.o.F
  r13 : tL.ρ 13 = a
  r14 : tL.ρ 14 = σ.τ.val
  r15 : tL.ρ 15 = σ.code
  r18 : tL.ρ 18 = ent
  r21 : tL.ρ 21 = tab
  r22 : tL.ρ 22 = out0+2*∑ f ∈ Finset.range k.o.F, (ls f).length
  mem : ∀ y, (y < ws ∨ wsEnd ≤ y) → tL.μ y = mem y
  live : live ⊆ tL.r
  items : ∀ f : Fin k.o.F, KRProps σ f (ls f.val) ∧
    KRItem tL.μ tL.r tab f.val (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (ls f.val)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_front (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cd c7a c1 : ℕ}
    {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P) (Hs : H2Q3SClassSpec C c7a A.toS P)
    (Hk : H2Q3NKunitSpec c1 A P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+5 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d ((smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0)))) ;;
        Stmt.for 24 (v 8) (h2q3nkrBody A))
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      (220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5))
      fun σ' r' => ∃ (tL : SlSt) (ls : ℕ → List (List ℤ)), σ' = tL.σ ∧ tL.r ⊆ r' ∧
        KRAfter σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) kp
          (k.o.entC σ.τ σ.c) s.val ls tL := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  refine h2q3nku_seq (h2q3nkr_head hB hBsp hB5 Hc H (by omega) σ t hgd) ?_
  rintro σ1 r1 ⟨t0, rfl, hr1, hst, hlv0, hμ0, e1, e2, e3, e4, e5, e8, e13, e14, e15, e18, e20, e21, e22⟩
  refine (h2q3nkr_loop hB hBsp Hs Hk σ t0 g _ ws _ _ _ _ _ hst hd e1 e4 e8 e13 e14 e15 e20 e21 e22
    r1 hr1).mono le_rfl ?_
  rintro σ' r' ⟨tL, ⟨ls, hI, hkeep⟩, rfl, hr'⟩
  refine ⟨tL, ls, rfl, hr', ?_⟩
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  have hu : ws ≤ ws+k.o.F*((k.o.G.fam σ.τ).L+1) := by omega
  refine ⟨?_, ?_, ?_, i8, i13, i14, i15, ?_, i21, i22, ?_, hlv0.trans hr0, fun f => hitems f f.isLt⟩
  · rw [hkeep 2 (by omega) (by omega) (by omega) (by omega) (by omega), e2]
  · rw [hkeep 3 (by omega) (by omega) (by omega) (by omega) (by omega), e3]
  · rw [hkeep 5 (by omega) (by omega) (by omega) (by omega) (by omega), e5]
  · rw [hkeep 18 (by omega) (by omega) (by omega) (by omega) (by omega), e18]
  · intro y hy
    have hKW : ws+h2Q3NKWs k.o ≥ ws+k.o.F*((k.o.G.fam σ.τ).L+1) := by
      rw [(hL σ.τ)]; unfold h2Q3NKWs; omega
    rw [hμ y (by omega), hμ0 y (by omega)]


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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the copy and the product, after the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state after the product. -/
structure KRAfter2 {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} (σ : KRSem k) (mem : ℕ → ℤ) (live : Set ℤ)
    (grp ws wsEnd a kp ent : ℕ) (s : ℕ) (kcnt : ℕ) (kl : List (List ℤ)) (t4 : SlSt) : Prop where
  r2 : t4.ρ 2 = grp
  r3 : t4.ρ 3 = s
  r5 : t4.ρ 5 = kp
  r8 : t4.ρ 8 = k.o.F
  r13 : t4.ρ 13 = a
  r18 : t4.ρ 18 = ent
  r29 : t4.ρ 29 = kp+(2+(k.o.F+k.o.F))
  r30 : t4.ρ 30 = kcnt
  mm : ∀ y, (y < ws ∨ (wsEnd ≤ y ∧ (y < kp ∨ kp+(2+(k.o.F+k.o.F))+kcnt*(k.o.F+k.o.F) ≤ y))) →
    t4.μ y = mem y
  live : live ⊆ t4.r
  t0 : t4.μ kp = σ.τ.val
  t1 : t4.μ (kp+1) = σ.code
  hd : ∀ i < k.o.F+k.o.F, t4.μ (kp+2+i) = mem (a+3+i)
  hc : ∀ i < k.o.F+k.o.F+2, ((kp+i : ℕ) : ℤ) ∈ t4.r
  dn : oracleLightDenseSpan t4.r (kp+(2+(k.o.F+k.o.F))) (kcnt*(0+k.o.F*2))
  sg : Seg t4.μ (kp+(2+(k.o.F+k.o.F))) kl.flatten

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_cap (σ : KRSem k) (hnS : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp)
    (hL : (k.o.G.fam σ.τ).L = k.o.L) :
    ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)+KRSumB σ k.o.F ≤
      ws+h2Q3NKWs k.o := by
  have hsumB := h2q3nkr_sumB_le σ hnS
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  rw [hL, hKW]
  unfold h2Q3SCtxW
  have e1 : k.o.F*(2*(1+2^(h2QSites x hp))) = k.o.F*(2*2^(h2QSites x hp))+2*k.o.F := by ring
  have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
  have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
  omega

theorem h2q3nkr_back1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cp : ℕ}
    {A : H2Q3NKAddr} (Hp : H2Q3NProdL cp A.prod P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+3 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (tL : SlSt) (ls : ℕ → List (List ℤ))
    (hA : KRAfter σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) kp
      (k.o.entC σ.τ σ.c) s.val ls tL)
    (r0 : Set ℤ) (hr0 : tL.r ⊆ r0) :
    IEnds lim P d ((smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) ;;
      .call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30) tL.σ r0
      ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14))
      fun σ' r' => ∃ t4 : SlSt, σ' = t4.σ ∧ t4.r ⊆ r' ∧
        KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
          (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s))
          (h2Q3NProd [] (List.ofFn fun f : Fin k.o.F => ls f.val)) t4 := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  set items : Fin k.o.F → List (List ℤ) := fun f => ls f.val with hitems
  have hP : ∀ f, KRProps σ f (items f) := fun f => (hA.items f).1
  have hlen := h2q3nkr_pm_len s σ t hgd items hP
  have hprod : (∏ f, (items f).length) = h2Q3NKCnt k.o (k.gd s) := (h2q3nkr_pm_prod items).trans hlen
  have hcap := h2q3nkr_cap (ws := ws) σ (hnS σ.τ) (hL σ.τ)
  have hsumle := h2q3nkr_sum_le σ ls k.o.F (fun f hf => (hA.items ⟨f, hf⟩).1.2.2.1) le_rfl
  have hsumB := hsumle.trans (le_refl _)
  have hws := H.ws_kp
  have hsp := H.sp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hKn := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))
  have hspace := H.std.space_le
  have hsep : k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ kp := by omega
  have hcp := h2q3nkr_cp (lim := lim) (P := P) (d := d) (B := B) hB hBsp hB5 tL r0 hr0 kp
    (k.gdT+s.val*(k.o.F+k.o.F+3)) k.o.F σ.τ.val σ.code hA.r5 hA.r8 hA.r13 hA.r14 hA.r15 hsep
    (by omega) (fun i hi => hA.live (hdc5 i hi).1)
    (fun i hi => by rw [hA.mem _ (Or.inl (by omega))]; exact (hdc5 i hi).2) (by omega)
  refine h2q3nku_seq hcp ?_
  rintro σ3 r3 ⟨t3, rfl, hr3, hsub3, h29, hρ3, hμkp, hμkp1, hμcopy, hμout, hcells⟩
  set a := k.gdT+s.val*(k.o.F+k.o.F+3) with ha
  set tab := ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) with htab
  set out0 := tab+(k.o.F+k.o.F) with hout0
  set kc := h2Q3NKCnt k.o (k.gd s) with hkc
  have hrsub : tL.r ⊆ r3 := fun z hz => hr3 (hsub3 hz)
  have hρ3' : ∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → t3.ρ i = tL.ρ i := hρ3
  have hptr : ∀ f : Fin k.o.F, out0+2*∑ f' ∈ Finset.range f.val, (ls f').length +
      (ls f.val).length*2 ≤ out0 + KRSumB σ k.o.F := by
    intro f
    have h1 : ∑ f'' ∈ Finset.range (f.val+1), (ls f'').length ≤
        ∑ f'' ∈ Finset.range k.o.F, (ls f'').length :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by have := f.isLt; omega))
    rw [Finset.sum_range_succ] at h1
    omega
  have hhit : ∀ f : Fin k.o.F, KRItem t3.μ r3 tab f.val
      (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (items f) ∧
      out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (items f).length*2 ≤ kp+(2+(k.o.F+k.o.F)) := by
    intro f
    have hf := hptr f
    have hf2 : out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (items f).length*2 ≤
        out0 + KRSumB σ k.o.F := hf
    have hlt : out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (ls f.val).length*2 ≤ kp := by
      omega
    refine ⟨h2q3nkr_item_pres (hA.items f).2 (hP f).2.1 hrsub ?_ ?_ ?_, by omega⟩
    · rw [hμout _ (Or.inl (by omega))]
    · rw [hμout _ (Or.inl (by omega))]
    · intro z h1 h2; rw [hμout z (Or.inl (by omega))]
  have hspc : kp+(2+(k.o.F+k.o.F))+(∏ f, (items f).length)*(0+k.o.F*2) ≤ lim.space := by
    rw [hprod]
    have e : kc*(0+k.o.F*2) = kc*(2*k.o.F) := by ring
    omega
  have hwd : (((∏ f, (items f).length)*(0+k.o.F*2+1)+k.o.F : ℕ) : ℤ) ≤ lim.word := by
    rw [hprod]
    have := h2q3nkr_prodw kc k.o.F (h2QSites x hp) (hK s) hFS
    have e : kc*(0+k.o.F*2+1) = kc*(2*k.o.F+1) := by ring
    exact le_trans (by exact_mod_cast (by omega : kc*(0+k.o.F*2+1)+k.o.F ≤ 2^(14*h2QSites x hp+10)))
      H.words'
  have hcall := h2q3nkr_prod_call (lim := lim) (P := P) (d := d) (B := B) hB Hp H.std hd t3 r3 hr3
    k.o.F tab (kp+(2+(k.o.F+k.o.F))) (by rw [hρ3' 8 (by omega) (by omega) (by omega)]; exact hA.r8)
    (by rw [hρ3' 21 (by omega) (by omega) (by omega)]; exact hA.r21) h29 items
    (fun f => out0+2*∑ f' ∈ Finset.range f.val, (ls f').length)
    (fun f it hit => (hP f).2.1 it hit) (fun f => hhit f) (by omega) hspc hwd (by omega) (by omega) hB5
  rw [hprod] at hcall
  refine hcall.mono le_rfl ?_
  rintro σ' r' ⟨t4, rfl, hr4, hsub4, h30, hρ4, hso, hdn, hseg⟩
  have hout : ∀ y, (y < kp+(2+(k.o.F+k.o.F)) ∨ kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) ≤ y) →
      t4.μ y = t3.μ y := by
    intro y hy
    have e : kc*(0+k.o.F*2) = kc*(k.o.F+k.o.F) := by ring
    refine hso y ?_
    simp only [Outside]
    omega
  refine ⟨t4, rfl, hr4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hρ4 2 (by omega)).trans ((hρ3' 2 (by omega) (by omega) (by omega)).trans hA.r2)
  · exact (hρ4 3 (by omega)).trans ((hρ3' 3 (by omega) (by omega) (by omega)).trans hA.r3)
  · exact (hρ4 5 (by omega)).trans ((hρ3' 5 (by omega) (by omega) (by omega)).trans hA.r5)
  · exact (hρ4 8 (by omega)).trans ((hρ3' 8 (by omega) (by omega) (by omega)).trans hA.r8)
  · exact (hρ4 13 (by omega)).trans ((hρ3' 13 (by omega) (by omega) (by omega)).trans hA.r13)
  · exact (hρ4 18 (by omega)).trans ((hρ3' 18 (by omega) (by omega) (by omega)).trans hA.r18)
  · exact (hρ4 29 (by omega)).trans h29
  · exact h30
  · intro y hy
    have e : kc*(0+k.o.F*2) = kc*(k.o.F+k.o.F) := by ring
    rcases hy with hy | ⟨hy1, hy2 | hy2⟩
    · rw [hout y (Or.inl (by omega)), hμout y (Or.inl (by omega)), hA.mem y (Or.inl hy)]
    · rw [hout y (Or.inl (by omega)), hμout y (Or.inl hy2), hA.mem y (Or.inr hy1)]
    · rw [hout y (Or.inr hy2), hμout y (Or.inr (by omega)), hA.mem y (Or.inr (by omega))]
  · exact hA.live.trans (fun z hz => hsub4 (hr3 (hsub3 hz)))
  · rw [hout kp (Or.inl (by omega)), hμkp]
  · rw [hout (kp+1) (Or.inl (by omega)), hμkp1]
  · intro i hi
    rw [hout (kp+2+i) (Or.inl (by omega)), hμcopy i hi, hA.mem _ (Or.inl (by omega))]
  · intro i hi
    exact hsub4 (hr3 (hcells i hi))
  · exact hdn
  · exact hseg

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the record stores and the postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

/-- The postcondition of `H2Q3NKrecSpec`. -/
def KRPost (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (grp ws kp : ℕ) (s : Fin k.ng) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop :=
  fun ret μ' r' => ret = ((kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) : ℕ) : ℤ) ∧
    SameOn (fun y => (y < grp+5*s.val ∨ grp+5*s.val+5 ≤ y) ∧ (y < ws ∨ ws+h2Q3NKWs k.o ≤ y) ∧
      (y < kp ∨ kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
    oracleLightDenseSpan r' kp ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) ∧
    ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
      (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
      h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
      Seg μ' (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
        ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
      Seg μ' kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ' (kp+(2+2*k.o.F)) kl.flatten ∧
      kl.length = h2Q3NKCnt k.o (k.gd s) ∧
      ∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
        (∀ f κ, kk f = some κ →
          (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
        kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)

theorem h2q3nkr_back2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (items : Fin k.o.F → List (List ℤ)) (hP : ∀ f, KRProps σ f (items f))
    (t4 : SlSt) (r0 : Set ℤ) (hr0 : t4.r ⊆ r0)
    (hA : KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
      (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s)) (h2Q3NProd [] (List.ofFn items)) t4) :
    IEnds lim P d (smStmt h2q3nkrPF) t4.σ r0 200
      fun σ' r' => KRPost C k mem live grp ws kp s (σ'.loc 0) σ'.mem r' := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  set kc := h2Q3NKCnt k.o (k.gd s) with hkc
  have hlen := h2q3nkr_pm_len s σ t hgd items hP
  have hws := H.ws_kp
  have hsp : kp+(2+2*k.o.F)+kc*(2*k.o.F) ≤ lim.space := H.sp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hKn := Nat.zero_le (kc*(2*k.o.F))
  have hspace := H.std.space_le
  have hs5 : 5*s.val+5 ≤ 5*k.ng := by have := s.isLt; omega
  have e2 : kc*(k.o.F+k.o.F) = kc*(2*k.o.F) := by ring
  have htag : t4.μ (k.gdT+s.val*(k.o.F+k.o.F+3)+2) = (t : ℤ) := by
    rw [hA.mm (k.gdT+s.val*(k.o.F+k.o.F+3)+2) (Or.inl (by omega)), hdc2]
  have hlv : ((k.gdT+s.val*(k.o.F+k.o.F+3)+2 : ℕ) : ℤ) ∈ t4.r := hA.live hdc3
  have hret : kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) ≤ lim.space := by rw [e2]; omega
  have hrec : grp+5*s.val+5 ≤ lim.space := by omega
  have hA2 : k.gdT+s.val*(k.o.F+k.o.F+3)+2 < lim.space := by omega
  have hFF : k.o.F+k.o.F ≤ lim.space := by omega
  refine (h2q3nkr_tail hB hBsp hB5 t4 r0 hr0 grp s.val kp (k.gdT+s.val*(k.o.F+k.o.F+3)) k.o.F
    (k.o.entC σ.τ σ.c) (kp+(2+(k.o.F+k.o.F))) kc t hA.r2 hA.r3 hA.r5 hA.r8 hA.r13 hA.r18 hA.r29
    hA.r30 htag hlv hA2 hrec hret hFF).mono le_rfl ?_
  rintro σ' r' ⟨t5, rfl, hr5, hsub5, hret, hseg, hμ5, hcells⟩
  have e1 : (kp+(2+2*k.o.F) : ℕ) = kp+(2+(k.o.F+k.o.F)) := by omega
  have e3 : kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) = kp+(2+2*k.o.F)+kc*(2*k.o.F) := by omega
  have hrec5 : ∀ y, kp ≤ y → t5.μ y = t4.μ y := fun y hy => hμ5 y (Or.inr (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((t5.ρ 0 : ℕ) : ℤ) = _
    rw [hret, e3]
  · rintro y ⟨h1, h2, h3⟩
    show t5.μ y = mem y
    rw [hμ5 y h1, hA.mm y ?_]
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, by rcases h3 with h3 | h3; exact Or.inl h3; exact Or.inr (by have h3' : kp+(2+2*k.o.F)+kc*(2*k.o.F) ≤ y := h3; omega)⟩
  · exact fun z hz => hr5 (hsub5 (hA.live hz))
  · refine h2q3nkr_span_of fun i hi => ?_
    refine hr5 (hsub5 ?_)
    by_cases hi2 : i < k.o.F+k.o.F+2
    · exact hA.hc i hi2
    · have hi' : i < (2+2*k.o.F)+kc*(2*k.o.F) := hi
      have e : ((kc:ℤ)*(0+(k.o.F:ℤ)*2)) = ((kc*(2*k.o.F) : ℕ) : ℤ) := by push_cast; ring
      have hdn : oracleLightDenseSpan t4.r (kp+(2+(k.o.F+k.o.F)) : ℕ) (kc*(2*k.o.F) : ℕ) := by
        have := hA.dn
        rw [e] at this
        simpa using this
      have := h2q3nkr_live hdn (i := i-(2+(k.o.F+k.o.F))) (by omega)
      rwa [show kp+(2+(k.o.F+k.o.F))+(i-(2+(k.o.F+k.o.F))) = kp+i by omega] at this
  · refine ⟨t, σ.τ, σ.c, σ.p, σ.ω, h2Q3NProd [] (List.ofFn items), ⟨σ.hv, hgd⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, hlen]; exact hseg
    · have hE : (k.gd s).eraseIdx 2 = [(σ.τ.val : ℤ), σ.code] ++
          (List.finRange k.o.F).flatMap (fun f => [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)]) := by
        rw [hgd]; simp [h2Q3NDescW, List.eraseIdx]
      rw [hE]
      have hfl := hdc6
      have hflen : ((List.finRange k.o.F).flatMap (fun f =>
          [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)])).length = k.o.F+k.o.F := by
        simp [List.length_flatMap]; ring
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil, hflen] at hi
      show t5.μ (kp+i) = _
      rw [hrec5 (kp+i) (by omega)]
      by_cases h0 : i = 0
      · subst h0; simpa [hrec5 kp le_rfl] using hA.t0
      by_cases h1 : i = 1
      · subst h1; simpa using hA.t1
      have hlt : i-2 < k.o.F+k.o.F := by omega
      have h3 := hA.hd (i-2) hlt
      rw [show kp+i = kp+2+(i-2) by omega, h3]
      have h4 := hfl (i-2) (by omega)
      rw [List.getElem_append_right (by simp; omega)]
      simpa using h4
    · exact h2q3nkr_pm_nodup σ items hP
    · rw [e1]
      refine hA.sg.congr fun i hi => ?_
      exact hrec5 _ (by omega)
    · exact hlen
    · exact h2q3nkr_pm_mem σ items hP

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the body and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The body of `krec`. -/
def h2q3nkrBodyAll (A : H2Q3NKAddr) : Stmt :=
  (((smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0)))) ;;
        Stmt.for 24 (v 8) (h2q3nkrBody A)) ;;
    ((smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) ;;
      .call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30)) ;; smStmt h2q3nkrPF

def h2q3nkrLib (A : H2Q3NKAddr) : Program := [h2q3nkrBodyAll A]

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_run (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    {cd c7a c1 cp : ℕ} {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P)
    (Hs : H2Q3SClassSpec C c7a A.toS P) (Hk : H2Q3NKunitSpec c1 A P)
    (Hp : H2Q3NProdL cp A.prod P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+5 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d (h2q3nkrBodyAll A)
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      ((220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)) +
       ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14)) + 200)
      fun σ' r' => KRPost C k mem live grp ws kp s (σ'.loc 0) σ'.mem r' := by
  have hfront := h2q3nkr_front hB hBsp hB5 Hc Hs Hk H hd σ t hgd
  have hmid := h2q3nku_seq (Q := fun σ' r' => ∃ (ls : ℕ → List (List ℤ)) (t4 : SlSt), σ' = t4.σ ∧
      t4.r ⊆ r' ∧ KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
        (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s))
        (h2Q3NProd [] (List.ofFn fun f : Fin k.o.F => ls f.val)) t4 ∧
        ∀ f : Fin k.o.F, KRProps σ f (ls f.val)) hfront (fun σ1 r1 hq => by
    obtain ⟨tL, ls, rfl, hr1, hA⟩ := hq
    exact (h2q3nkr_back1 hB hBsp hB5 Hp H (by omega) σ t hgd tL ls hA r1 hr1).mono le_rfl
      (fun σ' r' h => by
        obtain ⟨t4, h1, h2, h3⟩ := h
        exact ⟨ls, t4, h1, h2, h3, fun f => (hA.items f).1⟩))
  refine h2q3nku_seq hmid (fun σ2 r2 hq => ?_)
  obtain ⟨ls, t4, rfl, hr4, hA2, hP⟩ := hq
  exact h2q3nkr_back2 hB hBsp hB5 H σ t hgd _ hP t4 r2 hr4 hA2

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- The unit scans sum to at most the unit width. -/
theorem h2q3nkr_unitsum (σ : KRSem k) (hLo : (k.o.G.fam σ.τ).L = k.o.L) :
    ∑ j ∈ Finset.range k.o.F, (if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0) ≤ h2Q3NKUnitW k.o := by
  have hL : ∀ f : Fin k.o.F, (σ.U f).L = k.o.L := fun f => by
    rw [show (σ.U f).L = (k.o.G.fam σ.τ).L from (k.o.G.fam σ.τ).hL f, hLo]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0)]
  unfold h2Q3NKUnitW
  refine le_trans ?_ (Finset.le_sup (f := fun τ : Fin k.o.T => ∑ f,
    (2^((k.o.G.fam τ).U f).n+1)*(((k.o.G.fam τ).U f).n+1)*(k.o.L+2)) (Finset.mem_univ σ.τ))
  refine Finset.sum_le_sum fun f _ => ?_
  have := hL f
  simp [f.2, this]

theorem h2q3nkr_sumcost (σ : KRSem k) (c7a c1 cv S : ℕ) (hLo : (k.o.G.fam σ.τ).L = k.o.L)
    (hnS : ∀ f, (σ.U f).n ≤ S) :
    ∑ j ∈ Finset.range k.o.F, (cv+KRcost σ c7a c1 j+7) ≤
      k.o.F*(cv+127) + c7a*(k.o.F*((k.o.F+1)*(k.o.L+2)+(S+k.o.L+2)^3)) +
        c1*h2Q3NKUnitW k.o := by
  have hL : ∀ f : Fin k.o.F, (σ.U f).L = k.o.L := fun f => by
    rw [show (σ.U f).L = (k.o.G.fam σ.τ).L from (k.o.G.fam σ.τ).hL f, hLo]
  set g : ℕ → ℕ := fun j => if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0 with hg
  have hterm : ∀ j ∈ Finset.range k.o.F, cv+KRcost σ c7a c1 j+7 ≤
      (cv+127) + c7a*((k.o.F+1)*(k.o.L+2)+(S+k.o.L+2)^3) + c1*g j := by
    intro j hj
    have hj' : j < k.o.F := Finset.mem_range.1 hj
    have h1 := hL ⟨j, hj'⟩
    have h2 := hnS ⟨j, hj'⟩
    have h3 : (σ.U ⟨j, hj'⟩).n+k.o.L+2 ≤ S+k.o.L+2 := by omega
    simp only [KRcost, dif_pos hj', hg]
    rw [hLo, h1]
    have := Nat.pow_le_pow_left h3 3
    have := Nat.mul_le_mul_left c7a this
    nlinarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum]
  have h5 := h2q3nkr_unitsum σ hLo
  have h6 := Nat.mul_le_mul_left c1 h5
  have e : ∑ j ∈ Finset.range k.o.F, g j = ∑ j ∈ Finset.range k.o.F, (if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0) := rfl
  rw [e]
  nlinarith

theorem h2q3nkr_arith (F L nm S K cd c7a c1 cp U cv cv2 SUM : ℕ) (hcv : cv ≤ 10) (hcv2 : cv2 ≤ 10)
    (hsum : SUM ≤ F*(cv+127)+c7a*(F*((F+1)*(L+2)+(S+L+2)^3))+c1*U) (hFS : F ≤ S) :
    220 + cd*((F*(L+1)+1)*(nm+2)) + (SUM+cv+5) +
      ((100+((F+F)*(cv2+20+7)+cv2+5)) + (cp*(K*(0+F*2+1)+F+1)+14)) + 200 ≤
    1000*(cd+c7a+c1+cp+1)*((F+1)*((F+1)*(L+2)*(nm+2)+(S+L+2)^3)+U+(K+1)*(2*F+1)*(S+1)*(L+2)) := by
  set R1 := (F+1)*((F+1)*(L+2)*(nm+2)+(S+L+2)^3) with hR1
  set Y := (K+1)*(2*F+1)*(S+1)*(L+2) with hY
  have hS3 : 8 ≤ (S+L+2)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (S+L+2)^3 := Nat.pow_le_pow_left (by omega) 3
  have hR1b : F+1 ≤ R1 := by
    calc F+1 = (F+1)*1 := (mul_one _).symm
      _ ≤ R1 := Nat.mul_le_mul_left _ (by omega)
  have hR1a : (F*(L+1)+1)*(nm+2) ≤ R1 := by
    have h1 : (F*(L+1)+1)*(nm+2) ≤ (F+1)*(L+2)*(nm+2) := by
      apply Nat.mul_le_mul_right; nlinarith
    have h2 : (F+1)*(L+2)*(nm+2) ≤ (F+1)*((F+1)*(L+2)*(nm+2)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (F+1)*((F+1)*(L+2)*(nm+2)) ≤ R1 := by
      rw [hR1]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have hR1c : F*((F+1)*(L+2)+(S+L+2)^3) ≤ R1 := by
    have h1 : (F+1)*(L+2) ≤ (F+1)*(L+2)*(nm+2) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (F+1)*(L+2)+(S+L+2)^3 ≤ (F+1)*(L+2)*(nm+2)+(S+L+2)^3 := by omega
    calc F*((F+1)*(L+2)+(S+L+2)^3) ≤ (F+1)*((F+1)*(L+2)+(S+L+2)^3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (F+1)*((F+1)*((L+2)*(nm+2))+(S+L+2)^3) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = R1 := by rw [hR1]; ring_nf
  have hYb : K*(0+F*2+1)+F+1 ≤ Y := by
    rw [hY]
    have : 2 ≤ (S+1)*(L+2) := by nlinarith
    nlinarith
  have hRpos : 1 ≤ R1 := by omega
  have hYpos : 1 ≤ Y := by
    rw [hY]; apply Nat.one_le_iff_ne_zero.2; positivity
  clear_value R1 Y
  have e1 := Nat.mul_le_mul_left cd hR1a
  have e2 := Nat.mul_le_mul_left c7a hR1c
  have e3 := Nat.mul_le_mul_left cp hYb
  have e4 : F*(cv+127) ≤ 137*R1 := by
    have := Nat.mul_le_mul_left F (show cv+127 ≤ 137 by omega)
    have : F*137 ≤ 137*R1 := by omega
    omega
  have e5 : (F+F)*(cv2+20+7) ≤ 74*R1 := by
    have := Nat.mul_le_mul_left (F+F) (show cv2+20+7 ≤ 37 by omega)
    have : (F+F)*37 ≤ 74*R1 := by omega
    omega
  have hA : 220 + cd*((F*(L+1)+1)*(nm+2)) + (SUM+cv+5) +
      ((100+((F+F)*(cv2+20+7)+cv2+5)) + (cp*(K*(0+F*2+1)+F+1)+14)) + 200 ≤
      cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 + cp*Y + 600 + 30 := by
    linarith
  have hB : cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 + cp*Y + 600 + 30 ≤
      1000*(cd+c7a+c1+cp+1)*(R1+U+Y) := by
    have hc1 : (cd+c7a+841)*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 :=
      Nat.mul_le_mul_right _ (by omega)
    have hc2 : c1*U ≤ (1000*(cd+c7a+c1+cp+1))*U := Nat.mul_le_mul_right _ (by omega)
    have hc3 : cp*Y ≤ (1000*(cd+c7a+c1+cp+1))*Y := Nat.mul_le_mul_right _ (by omega)
    have hc4 : 630 ≤ 630*R1 := by omega
    have hc5 : 630*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 := Nat.mul_le_mul_right _ (by omega)
    have hc6 : (cd+c7a+211)*R1 + 630*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have e : 1000*(cd+c7a+c1+cp+1)*(R1+U+Y) =
        (1000*(cd+c7a+c1+cp+1))*R1 + (1000*(cd+c7a+c1+cp+1))*U +
        (1000*(cd+c7a+c1+cp+1))*Y := by ring
    rw [e]
    have e2 : cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 = (cd+c7a+211)*R1 + c1*U := by ring
    omega
  exact hA.trans hB

theorem h2q3nkr_total {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (σ : KRSem k) (cd c7a c1 cp : ℕ) :
    ((220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)) +
       ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14)) + 200) ≤
    1000*(cd+c7a+c1+cp+1)*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*
      (h2QSites x hp+1)*(k.o.L+2)) := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o hR.1
  have hLo := hL σ.τ
  have hnm := (hLn σ.τ).2
  have hsc := h2q3nkr_sumcost σ c7a c1 (v 8).cost (h2QSites x hp) hLo (fun f => hnS σ.τ f)
  have hcv : (v 8).cost ≤ 10 := by simp [Expr.cost]
  have hcv2 : (v 8 +' v 8).cost ≤ 10 := by simp [Expr.cost]
  rw [hLo, hnm]
  unfold h2Q3NKRecW
  exact h2q3nkr_arith _ _ _ _ _ cd c7a c1 cp _ _ _ _ hcv hcv2 hsc hFS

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the part
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nkr_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cp c1 : ℕ) (A : H2Q3NKAddr) (P : Program) (base : ℕ)
    (h : A.krec = base) (hI : Installed P base (h2q3nkrLib A))
    (Hs : H2Q3SClassSpec C c7a A.toS P) (Hc : H2Q3NCdigL C cd A.cdig P)
    (Hp : H2Q3NProdL cp A.prod P) (Hk : H2Q3NKunitSpec c1 A P) :
    H2Q3NKrecSpec C Q Nb M ε ps (1000*(cd+c7a+c1+cp+1)) A P := by
  intro lim d x _ hp k mem live g grp ws kp s henv hglob hfr hgg hgw hwk hgrp hsp hstd hd hw2 hw4
  have hp0 : P[A.krec]? = some (h2q3nkrBodyAll A) := by
    have := hI 0 (by simp [h2q3nkrLib]); simpa [h2q3nkrLib, h] using this
  let H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s :=
    ⟨henv, hglob, hfr, hgg, hgw, hwk, hgrp, hsp, hstd, hw2, hw4⟩
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨σ, t, hgd⟩ := h2q3nkr_sem k hR s
  have h100 : 100 ≤ lim.word := hstd.const_le
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hBsp : lim.space ≤ lim.word.toNat := by have := hstd.space_le; omega
  have hB5 : 5 ≤ lim.word.toNat := by omega
  refine IMeets.mono (IMeets.of_body hp0 (h2q3nkr_run hB hBsp hB5 Hc Hs Hk Hp H
    (by omega) σ t hgd)) (h2q3nkr_total H σ cd c7a c1 cp) fun _ _ _ h => h

theorem h2q3nkey_k2_krec_done : stub_pi% @h2q3nkey_k2_krec.stmt :=
  fun C Q Nb M ε ps c7a cd cp c1 => ⟨1000*(cd+c7a+c1+cp+1), ⟨⟨h2q3nkrLib, 1, fun _ => rfl,
    fun _ => 0, fun A P base h hI hN =>
      h2q3nkr_spec C Q Nb M ε ps c7a cd cp c1 A P base (by simpa using h 0) hI hN.1 hN.2.1 hN.2.2.1
        hN.2.2.2⟩⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the procedure, the record data and its frames
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers: `3 r₀`, `4 ng`, `5 gdT`, `6 rOff`, `7 rd`, `8 dsc`, `9 sites`, `15 = 2^j`. -/
def h2q3nkdPA : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 1 +' k 2), .ld 5 (v 1 +' k 3), .ld 6 (v 1 +' k 4),
   .ld 7 (v 3 +' k 1), .ld 8 (v 7 +' k 2), .ld 9 (v 8), .set 15 (k 1)]

def h2q3nkdPow : List Sm := [.set 15 (v 15 +' v 15)]

/-- `11 T`, `12 F`, `13 L`, `14 T·F`, `17 grp`, `25 5ng`, `18 ws`, `19..23` the workspace width,
`24 kp`. -/
def h2q3nkdPB : List Sm :=
  [.ld 11 (v 2), .ld 12 (v 2 +' k 1), .ld 13 (v 2 +' k 2), .set 14 (v 11 *' v 12),
   .set 17 ((v 2 +' v 14) +' k 10), .set 25 (v 4 *' k 5), .set 18 (v 17 +' v 25),
   .set 19 (v 12 *' (v 13 +' k 1)), .set 20 (v 19 +' ((k 3 *' (v 13 +' k 1)) +' k 11)),
   .set 21 (v 20 +' ((v 9 +' v 13) +' k 8)),
   .set 22 (v 21 +' (v 12 *' ((k 2 *' v 15) +' k 4))), .set 23 (v 22 +' k 16),
   .set 24 (v 18 +' v 23)]

/-- The stage record. -/
def h2q3nkdPZ : List Sm :=
  [.st (v 24) (v 24 +' k 6), .st (v 24 +' k 1) (v 3), .st (v 24 +' k 2) (v 4),
   .st (v 24 +' k 3) (v 5), .st (v 24 +' k 4) (v 6), .st (v 24 +' k 5) (v 17), .set 0 (v 24)]

/-- The round of the record loop. -/
def h2q3nkdRound (A : H2Q3NKAddr) : Stmt :=
  .call A.krec [v 1, v 2, v 17, v 26, v 18, v 24] 24

/-- The procedure `driver`. -/
def h2q3nkdBody (A : H2Q3NKAddr) : Stmt :=
  (smStmt h2q3nkdPA ;; (Stmt.for 16 (v 9) (smStmt h2q3nkdPow) ;; smStmt [])) ;;
    (((.call A.oglob [v 3, v 2] 10 ;; .set 10 (k 0)) ;; smStmt h2q3nkdPB) ;;
      (.call (A.driver+1) [v 17, v 25, k 0] 27 ;;
        (Stmt.for 26 (v 4) (h2q3nkdRound A) ;; smStmt h2q3nkdPZ)))

def h2q3nkdLib (A : H2Q3NKAddr) : Program := [h2q3nkdBody A, h2q3m3Init]

/-! ## The record data -/

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The cells of the record `s`: descriptor copy and key list. -/
def h2q3nkdSz (s : Fin k.ng) : ℕ := (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)

def h2q3nkdSzN (i : ℕ) : ℕ := if h : i < k.ng then h2q3nkdSz k ⟨i, h⟩ else 0

/-- Start of the cells of record `j`. -/
def h2q3nkdKp (kp0 j : ℕ) : ℕ := kp0+∑ i ∈ Finset.range j, h2q3nkdSzN k i

theorem h2q3nkdKp_succ (kp0 j : ℕ) (h : j < k.ng) :
    h2q3nkdKp k kp0 (j+1) = h2q3nkdKp k kp0 j+h2q3nkdSz k ⟨j, h⟩ := by
  simp [h2q3nkdKp, Finset.sum_range_succ, h2q3nkdSzN, h]
  omega

theorem h2q3nkdKp_mono (kp0 : ℕ) {i j : ℕ} (h : i ≤ j) : h2q3nkdKp k kp0 i ≤ h2q3nkdKp k kp0 j := by
  unfold h2q3nkdKp
  have := Finset.sum_le_sum_of_subset (f := h2q3nkdSzN k) (Finset.range_mono h)
  omega

theorem h2q3nkdKp_ng (kp0 : ℕ) :
    h2q3nkdKp k kp0 k.ng = kp0+∑ s : Fin k.ng, h2q3nkdSz k s := by
  unfold h2q3nkdKp
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (h2q3nkdSzN k) k.ng]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [h2q3nkdSzN, s.isLt]

theorem h2q3nkdKp_le (kp0 : ℕ) (s : Fin k.ng) :
    h2q3nkdKp k kp0 s.val+h2q3nkdSz k s ≤ kp0+∑ s : Fin k.ng, h2q3nkdSz k s := by
  rw [← h2q3nkdKp_ng, ← h2q3nkdKp_succ k kp0 s.val s.isLt]
  exact h2q3nkdKp_mono k kp0 s.isLt

/-- What `krec` leaves for the record `s` at `kp`. -/
def KDRec (μ : ℕ → ℤ) (r : Set ℤ) (grp kp : ℕ) (s : Fin k.ng) : Prop :=
  ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
    (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
    h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
    Seg μ (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
      ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
    Seg μ kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ (kp+(2+2*k.o.F)) kl.flatten ∧
    kl.length = h2Q3NKCnt k.o (k.gd s) ∧ (∀ kw ∈ kl, kw.length = 2*k.o.F) ∧
    (∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
      (∀ f κ, kk f = some κ →
        (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
      kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) ∧
    oracleLightDenseSpan r kp (h2q3nkdSz k s)

theorem h2q3nkd_keyw_len (τ : Fin k.o.T)
    (kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f))) :
    ((List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)).length = 2*k.o.F :=
  nsr_keyflat_len _ fun f => nsr_keyW_len _ _

theorem h2q3nkd_flat_len (kl : List (List ℤ)) (w : ℕ) (h : ∀ kw ∈ kl, kw.length = w) :
    kl.flatten.length = kl.length*w := by
  induction kl with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [ih (fun kw hk => h kw (by simp [hk])), h a (by simp)]
    ring

theorem KDRec.frame {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {grp kp : ℕ} {s : Fin k.ng}
    (h : KDRec k μ r grp kp s) (hgl : (k.gd s).length = 3+2*k.o.F) (hr : r ⊆ r')
    (hμ : ∀ y, (grp+5*s.val ≤ y ∧ y < grp+5*s.val+5) ∨ (kp ≤ y ∧ y < kp+h2q3nkdSz k s) →
      μ' y = μ y) : KDRec k μ' r' grp kp s := by
  obtain ⟨t, τ, cc, p, ω, kl, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨t, τ, cc, p, ω, kl, hd, h1.congr fun i hi => hμ _ (Or.inl (by simp at hi; omega)),
    h2.congr fun i hi => hμ _ (Or.inr ?_), h3, h4.congr fun i hi => hμ _ (Or.inr ?_), h5, h6, h7,
    fun i h0 hi => hr (h8 i h0 hi)⟩
  · rw [List.length_eraseIdx_of_lt (by omega), hgl] at hi
    unfold h2q3nkdSz; omega
  · have hl : kl.flatten.length = kl.length*(2*k.o.F) := h2q3nkd_flat_len kl _ h6
    rw [hl, h5] at hi
    unfold h2q3nkdSz; omega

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): frames of the group record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkd_sin_mono {live live' : Set ℤ} {lo hi hi' a l : ℕ} (h : H2Q3SIn live lo hi a l)
    (hl : live ⊆ live') (hh : hi ≤ hi') : H2Q3SIn live' lo hi' a l :=
  ⟨h.1, by have := h.2.1; omega, h2q3_dense_mono hl h.2.2⟩

/-- A sub-span of a dense span. -/
theorem h2q3nkd_dense_sub {r : Set ℤ} {a l a' l' : ℕ} (h : oracleLightDenseSpan r a l)
    (h1 : a ≤ a') (h2 : a'+l' ≤ a+l) : oracleLightDenseSpan r a' l' := by
  intro i hi0 hi
  have := h ((a'-a : ℕ) + i) (by positivity) (by push_cast; omega)
  convert this using 1
  push_cast [Nat.cast_sub h1]; ring

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}

/-- The group record persists below `fr₃`. -/
theorem h2q3nkd_grec_frame {k : H2Q3NGObj C x hp}
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hSame : ∀ z < k.fr₃, mem' z = mem z) (hLive : live ⊆ live') :
    k.Rec Q Nb M ε ps lim hn source plan b hb mem' live' := by
  obtain ⟨hRo, hr0, hSeg, hDense, hr3, hSIn, hgdS, hgdL, hgdO, hrIn, hrz, hsur, hsum⟩ := h
  have hrt : k.r₃+5 ≤ k.fr₃ := hr3
  have hRo' := h2q3ngk_rec_frame k.o hRo (fun z hz => hSame z (by omega)) hLive
  refine ⟨hRo', hr0, hSeg.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive hDense, hr3, h2q3nkd_sin_mono hSIn hLive le_rfl, fun s => ?_, hgdL,
    hgdO, h2q3nkd_sin_mono hrIn hLive le_rfl, fun z => ?_, hsur, hsum⟩
  · refine (hgdS s).congr fun i hi => hSame _ ?_
    have h1 := hSIn.2.1
    have h2 : (s.val+1)*(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := Nat.mul_le_mul_right _ s.isLt
    have h3 := hgdL s
    nlinarith
  · obtain ⟨z1, z2, z3, z4, z5⟩ := hrz z
    have hz := hrIn.2.1
    have hz3 := z3.2.1
    refine ⟨z1.congr fun i hi => hSame _ ?_, z2.congr fun i hi => hSame _ ?_,
      h2q3nkd_sin_mono z3 hLive le_rfl, z4, z5⟩
    · simp at hi
      have : z.val < h2QReqs x hp := z.isLt
      nlinarith
    · simp at hi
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
# H2 / Q3, owners library leaf `oglob` (h2q3nlk_)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
theorem h2q3nlk_oglob_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (pr : ℕ) (P : Program)
    (hP : P[pr]? = some h2q3m1Body) : H2Q3NOglobL C Q Nb M ε ps 1000 pr P := by
  intro lim d x _ hp o mem live g hEnv hS hd hfr hg
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRec
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  obtain ⟨hr11, hr0⟩ : o.r₀+7 ≤ o.fr₀ ∧ o.fr₀ ≤ g := ⟨hr0fr, hfr⟩
  have hSp : ∀ i, i < 7 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3m1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3m1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3m1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3m1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3m1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3m1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3m1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3m1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3m1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3m1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3m1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3m1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3m1_run (addr := pr) (d := d) hP hS D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3nlkOglobLeaf (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : H2Q3NLeaf (H2Q3NOglobL C Q Nb M ε ps 1000) where
  lib := [h2q3m1Body]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3m1Body := by simpa using hI 0 (by simp)
    exact h2q3nlk_oglob_spec C Q Nb M ε ps (base+0) P hP

/-- (leaf, S) -/
theorem h2q3nlib_oglob_done : stub_pi% @h2q3nlib_oglob.stmt :=
  fun C Q Nb M ε ps => ⟨1000, ⟨h2q3nlkOglobLeaf C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the reads of the prelude
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The chain `r₀ → rd → dsc → sites`. -/
theorem h2q3nkd_ofacts (o : H2Q3NObj C x hp)
    (hR : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ dsc : ℕ, mem (o.r₀+1) = (o.rd : ℤ) ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      mem (o.rd+2) = (dsc : ℤ) ∧ ((o.rd+2 : ℕ) : ℤ) ∈ live ∧
      mem dsc = (h2QSites x hp : ℤ) ∧ (dsc : ℤ) ∈ live ∧
      o.r₀+7 ≤ o.fr₀ ∧ o.rd+4 ≤ o.r₀ ∧ dsc+9 ≤ o.fr₀ := by
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, -⟩ := hR
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have m1 : mem (o.r₀+1) = o.rd := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
  have d2 : mem (o.rd+2) = dsc := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
  have s0 : mem dsc = h2QSites x hp := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
  refine ⟨dsc, m1, sl _ 7 hDense0 1 (by norm_num), d2, sl _ 4 hDenseR 2 (by norm_num), s0,
    by simpa using sl _ 9 hDDense 0 (by norm_num), by omega, by omega, by omega⟩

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first block (`PA`) and the doubling loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkd_pa_ok (s : SlSt) (r3 g r0 ng gdT rOff rd dsc sites : ℕ)
    (h1 : s.ρ 1 = r3) (h2 : s.ρ 2 = g)
    (m1 : KRLd s.μ s.r lim.space (r3+1) r0) (m2 : KRLd s.μ s.r lim.space (r3+2) ng)
    (m3 : KRLd s.μ s.r lim.space (r3+3) gdT) (m4 : KRLd s.μ s.r lim.space (r3+4) rOff)
    (m5 : KRLd s.μ s.r lim.space (r0+1) rd) (m6 : KRLd s.μ s.r lim.space (rd+2) dsc)
    (m7 : KRLd s.μ s.r lim.space dsc sites) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPA s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  obtain ⟨a4, l4, p4⟩ := m4
  obtain ⟨a5, l5, p5⟩ := m5
  obtain ⟨a6, l6, p6⟩ := m6
  obtain ⟨a7, l7, p7⟩ := m7
  simp only [h2q3nkdPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h1, h2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3, a4, a5,
    a6, a7, Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkd_pa_run (s : SlSt) (r3 g r0 ng gdT rOff rd dsc sites : ℕ)
    (h1 : s.ρ 1 = r3) (h2 : s.ρ 2 = g)
    (a1 : s.μ (r3+1) = r0) (a2 : s.μ (r3+2) = ng) (a3 : s.μ (r3+3) = gdT)
    (a4 : s.μ (r3+4) = rOff) (a5 : s.μ (r0+1) = rd) (a6 : s.μ (rd+2) = dsc)
    (a7 : s.μ dsc = sites) :
    let t := smRun h2q3nkuE0 h2q3nkdPA s
    t.ρ 3 = r0 ∧ t.ρ 4 = ng ∧ t.ρ 5 = gdT ∧ t.ρ 6 = rOff ∧ t.ρ 7 = rd ∧ t.ρ 8 = dsc ∧
      t.ρ 9 = sites ∧ t.ρ 15 = 1 ∧
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 15 → t.ρ x = s.ρ x) ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkdPA, smRun, Sm.step_ld', Sm.step_set', slEv, h1, h2, a1, a2, a3, a4, a5, a6,
    a7, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h3 h4 h5 h6 h7 h8 h9 h15
  simp [h3, h4, h5, h6, h7, h8, h9, h15]

/-- The doubling loop. -/
theorem h2q3nkd_pow_iter (s : SlSt) (sites : ℕ) :
    ∀ j, (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ 15 = (s.ρ 15)*2^j ∧
      (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ 16 = j ∧
      (∀ x, x ≠ 15 → x ≠ 16 → (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ x = s.ρ x) ∧
      (smIter h2q3nkuE0 h2q3nkdPow 16 s j).μ = s.μ ∧ (smIter h2q3nkuE0 h2q3nkdPow 16 s j).r = s.r
  | 0 => by
    simp [smIter, Function.update_apply]
    intro x h15 h16; simp [h15, h16]
  | j+1 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := h2q3nkd_pow_iter s sites j
    simp only [smIter]
    generalize smIter h2q3nkuE0 h2q3nkdPow 16 s j = t at *
    simp only [smRun, h2q3nkdPow, Sm.step_set', slEv, Function.update_apply]
    refine ⟨by simp [i1]; ring, by simp, fun x h15 h16 => ?_, i4, i5⟩
    simp [h15, h16, i3 x h15 h16]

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first segment `PA ; for pow`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_s1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (b r3 g r0 ng gdT rOff rd dsc sites : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (hpow : 2^sites ≤ B)
    (m1 : KRLd mem live lim.space (r3+1) r0) (m2 : KRLd mem live lim.space (r3+2) ng)
    (m3 : KRLd mem live lim.space (r3+3) gdT) (m4 : KRLd mem live lim.space (r3+4) rOff)
    (m5 : KRLd mem live lim.space (r0+1) rd) (m6 : KRLd mem live lim.space (rd+2) dsc)
    (m7 : KRLd mem live lim.space dsc sites) :
    IEnds lim P d (smStmt h2q3nkdPA ;; (Stmt.for 16 (v 9) (smStmt h2q3nkdPow) ;; smStmt []))
      (m3init [b, r3, g] mem live).σ live (100+30*sites)
      fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ t.μ = mem ∧ t.r = live ∧ t.ρ 0 = b ∧
        t.ρ 1 = r3 ∧ t.ρ 2 = g ∧ t.ρ 3 = r0 ∧ t.ρ 4 = ng ∧ t.ρ 5 = gdT ∧ t.ρ 6 = rOff ∧
        t.ρ 9 = sites ∧ t.ρ 15 = 2^sites ∧ t.ρ 16 = sites := by
  have hsw : (sites : ℤ) ≤ lim.word := by
    have h1 := Nat.lt_two_pow_self (n := sites)
    exact le_trans (by exact_mod_cast (show sites ≤ B by omega)) hB
  set s0 := m3init [b, r3, g] mem live with hs0
  have hs0ρ : ∀ x, s0.ρ x = [b, r3, g].getD x 0 := fun x => rfl
  have hpa := h2q3nkd_pa_ok (lim := lim) (P := P) (d := d) (B := B) s0 r3 g r0 ng gdT rOff rd dsc
    sites (hs0ρ 1) (hs0ρ 2) m1 m2 m3 m4 m5 m6 m7 hBsp hB5
  have hpr := h2q3nkd_pa_run s0 r3 g r0 ng gdT rOff rd dsc sites (hs0ρ 1) (hs0ρ 2) m1.1 m2.1 m3.1
    m4.1 m5.1 m6.1 m7.1
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q15, qo, qm, qr⟩ := hpr
  have hit := h2q3nkd_pow_iter (smRun h2q3nkuE0 h2q3nkdPA s0) sites
  have hbody : ∀ a ∈ h2q3nkdPow, a.dest ≠ some 16 := by simp [h2q3nkdPow, Sm.dest]
  have hq : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 15 →
      (smRun h2q3nkuE0 h2q3nkdPA s0).ρ x = [b, r3, g].getD x 0 := fun x a3 a4 a5 a6 a7 a8 a9 a15 => by
    rw [qo x a3 a4 a5 a6 a7 a8 a9 a15]; rfl
  refine (smProc3_iends h2q3nkuE0 hB h2q3nkdPA [] h2q3nkdPow 16 (v 9) sites s0 live le_rfl hpa hbody
    ?_ ?_ ?_ hsw).mono ?_ ?_
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    simp [slRok, slEv, i3 9 (by omega) (by omega), q9]
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    have hj2 : 2^j ≤ 2^sites := Nat.pow_le_pow_right (by omega) hj.le
    have hj3 : 2^(j+1) ≤ 2^sites := Nat.pow_le_pow_right (by omega) hj
    generalize smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) j = u at i1 ⊢
    simp only [smOk, h2q3nkdPow, Sm.ok, slRok, slEv, i1, q15, and_true, one_mul]
    refine ⟨trivial, trivial, ?_⟩
    rw [← two_mul, ← pow_succ']; omega
  · trivial
  · simp [smCost, Sm.cost, h2q3nkdPA, h2q3nkdPow, Expr.cost, Finset.sum_const]
    omega
  · intro σ' r' ⟨h1, h2⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit sites
    refine ⟨_, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) sites).μ = mem
      rw [i4, qm]; rfl
    · show (smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) sites).r = live
      rw [i5, qr]; rfl
    · exact (i3 0 (by omega) (by omega)).trans (hq 0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 1 (by omega) (by omega)).trans (hq 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 2 (by omega) (by omega)).trans (hq 2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 3 (by omega) (by omega)).trans q3
    · exact (i3 4 (by omega) (by omega)).trans q4
    · exact (i3 5 (by omega) (by omega)).trans q5
    · exact (i3 6 (by omega) (by omega)).trans q6
    · exact (i3 9 (by omega) (by omega)).trans q9
    · exact i1.trans (by rw [q15, one_mul])
    · exact i2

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the layout block `PB`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The width of the workspace, as computed by the program. -/
theorem h2q3nkd_pb_ok (s : SlSt) (g T F L sites ng P2 : ℕ)
    (h2 : s.ρ 2 = g) (h4 : s.ρ 4 = ng) (h9 : s.ρ 9 = sites) (h15 : s.ρ 15 = P2)
    (m1 : KRLd s.μ s.r lim.space g T) (m2 : KRLd s.μ s.r lim.space (g+1) F)
    (m3 : KRLd s.μ s.r lim.space (g+2) L) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hP : 2*P2+4 ≤ B)
    (hend : g+T*F+10+ng*5+F*(L+1)+(3*(L+1)+11)+(sites+L+8)+F*(2*P2+4)+16 ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPB s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  have hTF : T*F ≤ B := by omega
  have hF1 : F*(L+1) ≤ B := by omega
  have hF2 : F*(2*P2+4) ≤ B := by omega
  have hn5 : ng*5 ≤ B := by omega
  simp only [h2q3nkdPB, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h2, h4, h9, h15,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkd_pb_run (s : SlSt) (g T F L sites ng P2 : ℕ)
    (h2 : s.ρ 2 = g) (h4 : s.ρ 4 = ng) (h9 : s.ρ 9 = sites) (h15 : s.ρ 15 = P2)
    (a1 : s.μ g = T) (a2 : s.μ (g+1) = F) (a3 : s.μ (g+2) = L) :
    let t := smRun h2q3nkuE0 h2q3nkdPB s
    t.ρ 11 = T ∧ t.ρ 12 = F ∧ t.ρ 13 = L ∧ t.ρ 14 = T*F ∧ t.ρ 17 = g+T*F+10 ∧
      t.ρ 25 = ng*5 ∧ t.ρ 18 = g+T*F+10+ng*5 ∧
      t.ρ 24 = g+T*F+10+ng*5+(F*(L+1)+(3*(L+1)+11)+(sites+L+8)+F*(2*P2+4)+16) ∧
      (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 →
        x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 25 → t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkdPB, smRun, Sm.step_ld', Sm.step_set', slEv, h2, h4, h9, h15, a1, a2, a3,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h11 h12 h13 h14 h17 h18 h19 h20 h21 h22 h23 h24 h25
  simp [h11, h12, h13, h14, h17, h18, h19, h20, h21, h22, h23, h24, h25]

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop invariant and its hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NKDriverSpec` (with `T > 0` discharged). -/
structure KDEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  hrec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live
  std : Std lim
  dep : d+8 ≤ lim.depth
  sp : k.fr₃+h2Q3NKeyCells k ≤ lim.space
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

def h2q3nkdGrp : ℕ := k.fr₃+(10+k.o.T*k.o.F)
def h2q3nkdWs : ℕ := h2q3nkdGrp k+5*k.ng
def h2q3nkdKp0 : ℕ := h2q3nkdWs k+h2Q3NKWs k.o

/-- The state before the table of records is cleared. -/
structure KDPre (t0 : SlSt) (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  r1 : t0.ρ 1 = k.r₃
  r2 : t0.ρ 2 = k.fr₃
  r3 : t0.ρ 3 = k.o.r₀
  r4 : t0.ρ 4 = k.ng
  r5 : t0.ρ 5 = k.gdT
  r6 : t0.ρ 6 = k.rOff
  r17 : t0.ρ 17 = h2q3nkdGrp k
  r18 : t0.ρ 18 = h2q3nkdWs k
  r24 : t0.ρ 24 = h2q3nkdKp0 k
  r25 : t0.ρ 25 = k.ng*5
  below : ∀ z < k.fr₃, t0.μ z = mem z
  sub : live ⊆ t0.r
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t0.μ t0.r k.fr₃ (k.fr₃+(10+k.o.T*k.o.F))

/-- The state entering the record loop. -/
structure KDSt (t0 : SlSt) (mem : ℕ → ℤ) (live : Set ℤ) : Prop extends KDPre k t0 mem live where
  grpIn : oracleLightDenseSpan t0.r (h2q3nkdGrp k) (5*k.ng)

/-- The invariant of the record loop after `j` records. -/
def KDInv (t0 : SlSt) (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 1 = k.r₃ ∧ t.ρ 2 = k.fr₃ ∧ t.ρ 3 = k.o.r₀ ∧ t.ρ 4 = k.ng ∧ t.ρ 5 = k.gdT ∧
  t.ρ 6 = k.rOff ∧ t.ρ 17 = h2q3nkdGrp k ∧ t.ρ 18 = h2q3nkdWs k ∧
  t.ρ 24 = h2q3nkdKp k (h2q3nkdKp0 k) j ∧ t.ρ 26 = j ∧
  (∀ y < h2q3nkdGrp k, t.μ y = t0.μ y) ∧ t0.r ⊆ t.r ∧
  ∀ s : Fin k.ng, s.val < j → KDRec k t.μ t.r (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s

/-- The clock of the round of record `j`. -/
def h2q3nkdRB (c2 j : ℕ) : ℕ :=
  if h : j < k.ng then
    c2*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd ⟨j, h⟩)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))+10
  else 0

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): one round of the record loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3nkd_gdlen {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    (k.gd s).length = 3+2*k.o.F := h.2.2.2.2.2.2.2.1 s

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_round (hB : (B : ℤ) ≤ lim.word) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (j : ℕ) (hj : j < k.ng) (t : SlSt)
    (hI : KDInv k t0 j t) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (h2q3nkdRound A) t.σ r1 (h2q3nkdRB k c2 j)
      fun σ' r' => ∃ t' : SlSt,
        KDInv k t0 (j+1) { t' with ρ := Function.update t'.ρ 26 (j+1) } ∧ t'.ρ 26 = j ∧
        σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i17, i18, i24, i26, hlow, hsub, hrecs⟩ := hI
  set s : Fin k.ng := ⟨j, hj⟩ with hs
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  have hKle : h2q3nkdKp k (h2q3nkdKp0 k) j+h2q3nkdSz k s ≤
      h2q3nkdKp0 k+∑ s : Fin k.ng, h2q3nkdSz k s := h2q3nkdKp_le k (h2q3nkdKp0 k) s
  have hKge : h2q3nkdKp0 k ≤ h2q3nkdKp k (h2q3nkdKp0 k) j := by unfold h2q3nkdKp; omega
  have hsz : h2q3nkdSz k s = (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) := rfl
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hSame : ∀ z < k.fr₃, t.μ z = mem z := fun z hz => by
    rw [hlow z (by omega), hS.below z hz]
  have hlive : live ⊆ r1 := hS.sub.trans (hsub.trans hr1)
  have henv : H2Q3NGEnv C Q Nb M ε ps lim k t.μ r1 :=
    ⟨hn, source, plan, b, hb, h2q3nkd_grec_frame E.hrec hSame hlive⟩
  have hglob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t.μ r1 k.fr₃ (k.fr₃+(10+k.o.T*k.o.F)) :=
    h2q3s7c_globAt_frame C hS.glob (fun z hz => hlow z (by omega)) (hsub.trans hr1) le_rfl
  have hgrp : oracleLightDenseSpan r1 (h2q3nkdGrp k) (5*k.ng) :=
    h2q3_dense_mono (hsub.trans hr1) hS.grpIn
  have hsp : h2q3nkdKp k (h2q3nkdKp0 k) j+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤
      lim.space := by
    have : ∑ s : Fin k.ng, h2q3nkdSz k s = ∑ s : Fin k.ng, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) := rfl
    omega
  have hk := Hk lim (d+1) k t.μ r1 k.fr₃ (h2q3nkdGrp k) (h2q3nkdWs k)
    (h2q3nkdKp k (h2q3nkdKp0 k) j) s henv hglob le_rfl (by omega) (by omega) (by omega) hgrp hsp
    E.std (by have := E.dep; omega) E.w2 E.w4
  have hv : (([v 1, v 2, v 17, v 26, v 18, v 24].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.r₃ : ℤ),(k.fr₃ : ℤ),(h2q3nkdGrp k : ℤ),(s.val : ℤ),(h2q3nkdWs k : ℤ),
        (h2q3nkdKp k (h2q3nkdKp0 k) j : ℤ)] := by
    simp [slEv, i1, i2, i17, i26, i18, i24, hs]
  have hcall := h2q3nkr_call_nat (d := d) hB A.krec [v 1, v 2, v 17, v 26, v 18, v 24] 24 t r1
    (by simp [slRok]) (by have := E.dep; omega) (T' := c2*(h2Q3NKRecW k.o+
      (h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))) (R := _)
    (by rw [hv]; exact hk) (by
      rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine hcall.mono ?_ ?_
  · simp only [h2q3nkdRB, hj, dite_true, ← hs]
    simp [Expr.cost]
    omega
  · rintro σ' r' ⟨ret, μ', ⟨hret, hsame, hsub', hdense, tt, τ, cc, p, ω, kl, hdesc, hseg1, hseg2, hnd,
      hseg3, hlen, hiff⟩, rfl⟩
    have hr' : ret.toNat = h2q3nkdKp k (h2q3nkdKp0 k) (j+1) := by
      rw [hret, Int.toNat_natCast, h2q3nkdKp_succ k _ j hj, hsz]
      omega
    have hgl := h2q3nkd_gdlen E.hrec
    have hKrec : KDRec k μ' r' (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) j) s := by
      refine ⟨tt, τ, cc, p, ω, kl, hdesc, hseg1, hseg2, hnd, hseg3, hlen, fun kw hkw => ?_, hiff, ?_⟩
      · obtain ⟨kk, -, rfl⟩ := (hiff kw).1 hkw
        exact h2q3nkd_keyw_len k τ kk
      · convert hdense using 2
        rw [hsz]; push_cast; ring
    refine ⟨⟨Function.update t.ρ 24 ret.toNat, μ', r'⟩, ?_, by simp [Function.update_apply, i26], rfl, Set.Subset.refl _⟩
    refine ⟨by simp [Function.update_apply, i1], by simp [Function.update_apply, i2],
      by simp [Function.update_apply, i3], by simp [Function.update_apply, i4],
      by simp [Function.update_apply, i5], by simp [Function.update_apply, i6],
      by simp [Function.update_apply, i17], by simp [Function.update_apply, i18],
      by simp [Function.update_apply, hr'], by simp [Function.update_apply], fun y hy => ?_,
      hsub.trans (hr1.trans hsub'), fun s' hs' => ?_⟩
    · show μ' y = t0.μ y
      rw [hsame y ⟨by omega, by omega, by omega⟩, hlow y hy]
    · by_cases hsj : s'.val = j
      · have : s' = s := Fin.ext hsj
        subst this
        rw [hsj]
        exact hKrec
      · have hlt : s'.val < j := by omega
        refine (hrecs s' hlt).frame k (hgl s') (hr1.trans hsub') fun y hy => ?_
        have hsv : s.val = j := rfl
        have hK1 : h2q3nkdKp k (h2q3nkdKp0 k) (s'.val+1) =
            h2q3nkdKp k (h2q3nkdKp0 k) s'.val+h2q3nkdSz k s' :=
          h2q3nkdKp_succ k (h2q3nkdKp0 k) s'.val s'.isLt
        have hK2 := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show s'.val+1 ≤ j by omega)
        have hK3 := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show 0 ≤ s'.val from Nat.zero_le _)
        have hK4 : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
        have hs'1 : s'.val < k.ng := s'.isLt
        show μ' y = t.μ y
        refine hsame y ⟨?_, ?_, ?_⟩ <;> rcases hy with hy | hy <;> omega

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop over the records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3nkd_loop (hB : (B : ℤ) ≤ lim.word) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (hng : (k.ng : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 26 (v 4) (h2q3nkdRound A)) t0.σ r0
      ((∑ j ∈ Finset.range k.ng, ((v 4).cost+h2q3nkdRB k c2 j+7))+(v 4).cost+5)
      fun σ' r' => ∃ t : SlSt, KDInv k t0 k.ng t ∧ σ' = t.σ ∧ t.r ⊆ r' := by
  refine h2q3nkr_for hB 26 (v 4) k.ng (h2q3nkdRound A) t0 r0 hr0 (KDInv k t0)
    (fun j t' => KDInv k t0 (j+1) { t' with ρ := Function.update t'.ρ 26 (j+1) })
    (h2q3nkdRB k c2) ?_ ?_ ?_ ?_ ?_ hng
  · have hK0 : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
    refine ⟨by simpa using hS.r1, by simpa using hS.r2, by simpa using hS.r3, by simpa using hS.r4,
      by simpa using hS.r5, by simpa using hS.r6, by simpa using hS.r17, by simpa using hS.r18,
      by simpa [hK0] using hS.r24, by simp, fun y _ => rfl, Set.Subset.refl _, fun s hs => ?_⟩
    omega
  · rintro j t ⟨-, -, -, -, -, -, -, -, -, h26, -⟩; exact h26
  · rintro j hj t hI r1 hr1
    exact h2q3nkd_round hB Hk E t0 hS j hj t hI r1 hr1
  · rintro j t h _; exact h
  · rintro j hj t ⟨-, -, -, h4, -⟩
    refine ⟨by simp [slRok], by simp [slEv, h4]⟩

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first segment, from the hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkd_pow_le (s : ℕ) : 2*2^s+4 ≤ 2^(14*s+10) := by
  have h1 : 1 ≤ 2^s := Nat.one_le_two_pow
  have h2 : 2^(s+3) ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2^(s+3) = 8*2^s := by rw [pow_add]; ring
  omega

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The word and space bounds in terms of `B = lim.word.toNat`. -/
theorem h2q3nkd_words (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word ∧ lim.space ≤ lim.word.toNat ∧ 5 ≤ lim.word.toNat ∧
      2^(14*h2QSites x hp+10) ≤ lim.word.toNat := by
  have h100 : 100 ≤ lim.word := E.std.const_le
  have h1 := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤
      h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L := Nat.le_mul_of_pos_left _ h2
  have h4 := E.w2
  have h5 := E.std.space_le
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The reads of the first block. -/
theorem h2q3nkd_reads (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    ∃ dsc : ℕ, KRLd mem live lim.space (k.r₃+1) k.o.r₀ ∧ KRLd mem live lim.space (k.r₃+2) k.ng ∧
      KRLd mem live lim.space (k.r₃+3) k.gdT ∧ KRLd mem live lim.space (k.r₃+4) k.rOff ∧
      KRLd mem live lim.space (k.o.r₀+1) k.o.rd ∧ KRLd mem live lim.space (k.o.rd+2) dsc ∧
      KRLd mem live lim.space dsc (h2QSites x hp) := by
  have hR := E.hrec
  obtain ⟨hRo, hr0, hSeg, hDense, hr3, -⟩ := hR
  obtain ⟨dsc, f1, l1, f2, l2, f3, l3, b1, b2, b3⟩ := h2q3nkd_ofacts k.o hRo
  have hsp := E.sp
  have sl : ∀ i < 5, ((k.r₃+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hDense i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨dsc, ⟨by simpa using h2q3m1_seg_get hSeg 1 (by simp), sl 1 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 2 (by simp), sl 2 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 3 (by simp), sl 3 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 4 (by simp), sl 4 (by norm_num), by omega⟩,
    ⟨f1, l1, by omega⟩, ⟨f2, l2, by omega⟩, ⟨f3, l3, by omega⟩⟩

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the globals call and the layout block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The cost of the `oglob` call. -/
def h2q3nkdOgW (k : H2Q3NGObj C x hp) : ℕ :=
  k.o.T*(h2QSites x hp+k.o.F+1)+1

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_sa (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hPw : 2^(14*h2QSites x hp+10) ≤ B) {cg : ℕ} {A : H2Q3NKAddr}
    (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (r' : Set ℤ) (hr : t.r ⊆ r') (tμ : t.μ = mem) (tr : t.r = live)
    (i1 : t.ρ 1 = k.r₃) (i2 : t.ρ 2 = k.fr₃) (i3 : t.ρ 3 = k.o.r₀) (i4 : t.ρ 4 = k.ng)
    (i5 : t.ρ 5 = k.gdT) (i6 : t.ρ 6 = k.rOff) (i9 : t.ρ 9 = h2QSites x hp)
    (i15 : t.ρ 15 = 2^(h2QSites x hp)) {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t3 : SlSt) (r3 : Set ℤ), KDPre k t3 mem live → t3.r ⊆ r3 →
      IEnds lim P d REST t3.σ r3 T5 Qf) :
    IEnds lim P d (((.call A.oglob [v 3, v 2] 10 ;; .set 10 (Light.k 0)) ;; smStmt h2q3nkdPB) ;; REST)
      t.σ r' (cg*h2q3nkdOgW k+208+T5) Qf := by
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  obtain ⟨hn0, hFS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k E.hrec
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o E.hrec.1
  have hRo := E.hrec.1
  have hfrk : k.o.fr₀ ≤ k.fr₃ := by
    obtain ⟨-, h2, -, -, h5, -⟩ := E.hrec; omega
  have hEnv : H2Q3NEnv C Q Nb M ε ps lim k.o mem r' :=
    ⟨hn, source, plan, b, hb, h2q3ngk_rec_frame k.o hRo (fun _ _ => rfl) (tr ▸ hr)⟩
  have hv : (([v 3, v 2].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.o.r₀ : ℤ),(k.fr₃ : ℤ)] := by simp [slEv, i3, i2]
  have hog := Hog lim (d+1) k.o mem r' k.fr₃ hEnv E.std (by have := E.dep; omega) hfrk (by omega)
  have hcall := h2q3nkr_call_zero (d := d) hB A.oglob [v 3, v 2] 10 t r' (by simp [slRok])
    (by have := E.dep; omega) (T' := cg*h2q3nkdOgW k) (R := _) (by rw [hv, tμ]; exact hog)
  refine h2q3nku_seq (T1 := (cg*h2q3nkdOgW k+8)+200) (T2 := T5)
    (Q1 := fun σ' r3 => ∃ t3 : SlSt, KDPre k t3 mem live ∧ σ' = t3.σ ∧ t3.r ⊆ r3) ?_
    (fun σ' r3 ⟨t3, h, hσ, hr3⟩ => hσ ▸ hrest t3 r3 h hr3)
  refine h2q3nku_seq (T1 := cg*h2q3nkdOgW k+8) (T2 := 200) (hcall.mono (by simp [Expr.cost]; omega)
    (fun _ _ h => h)) ?_
  rintro σ' r2 ⟨ret, μ', ⟨hso, hsub, hglob⟩, rfl⟩
  set t2 : SlSt := ⟨Function.update t.ρ 10 0, μ', r2⟩ with ht2
  have hg := hglob
  obtain ⟨L', nmax', unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, -⟩ := hg
  have hLL : L' = k.o.L := ((hfam ⟨0, hT0⟩).1).symm.trans (hL ⟨0, hT0⟩)
  have sl : ∀ i < 10, ((k.fr₃+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    have := hgIn.2.2 i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have e1 : t2.ρ 2 = k.fr₃ := by simp [ht2, Function.update_apply, i2]
  have e4 : t2.ρ 4 = k.ng := by simp [ht2, Function.update_apply, i4]
  have e9 : t2.ρ 9 = h2QSites x hp := by simp [ht2, Function.update_apply, i9]
  have e15 : t2.ρ 15 = 2^(h2QSites x hp) := by simp [ht2, Function.update_apply, i15]
  have a1 : μ' k.fr₃ = k.o.T := by simpa using h2q3m1_seg_get hSeg 0 (by simp)
  have a2 : μ' (k.fr₃+1) = k.o.F := by simpa using h2q3m1_seg_get hSeg 1 (by simp)
  have a3 : μ' (k.fr₃+2) = k.o.L := by rw [← hLL]; simpa using h2q3m1_seg_get hSeg 2 (by simp)
  have hWs : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+(3*(k.o.L+1)+11)+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := by
    unfold h2Q3NKWs h2Q3SCtxW; omega
  have hend : k.fr₃+k.o.T*k.o.F+10+k.ng*5+k.o.F*(k.o.L+1)+(3*(k.o.L+1)+11)+
      (h2QSites x hp+k.o.L+8)+k.o.F*(2*2^(h2QSites x hp)+4)+16 ≤ B := by omega
  have hok := h2q3nkd_pb_ok (lim := lim) (P := P) (d := d) (B := B) t2 k.fr₃ k.o.T k.o.F k.o.L
    (h2QSites x hp) k.ng (2^(h2QSites x hp)) e1 e4 e9 e15 ⟨a1, sl 0 (by norm_num), by omega⟩
    ⟨a2, sl 1 (by norm_num), by omega⟩ ⟨a3, sl 2 (by norm_num), by omega⟩ hBsp hB5
    ((h2q3nkd_pow_le _).trans hPw) hend
  obtain ⟨q11, q12, q13, q14, q17, q25, q18, q24, qo, qm, qr⟩ := h2q3nkd_pb_run t2 k.fr₃ k.o.T
    k.o.F k.o.L (h2QSites x hp) k.ng (2^(h2QSites x hp)) e1 e4 e9 e15 a1 a2 a3
  refine (smIEnds h2q3nkuE0 hB h2q3nkdPB t2 r2 le_rfl hok).mono ?_ ?_
  · simp [smCost, Sm.cost, h2q3nkdPB, Expr.cost]
  · rintro σ3 r3 ⟨rfl, hr3⟩
    have hq : ∀ y, (y < 11 ∨ y = 15 ∨ y = 16 ∨ 26 ≤ y) →
        (smRun h2q3nkuE0 h2q3nkdPB t2).ρ y = t2.ρ y := fun y hy =>
      qo y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hΩ : ∀ y, t2.ρ y = if y = 10 then 0 else t.ρ y := fun y => by
      simp [ht2, Function.update_apply]
    refine ⟨_, ⟨(hq 1 (by omega)).trans (by simp [hΩ, i1]), (hq 2 (by omega)).trans e1,
      (hq 3 (by omega)).trans (by simp [hΩ, i3]), (hq 4 (by omega)).trans e4,
      (hq 5 (by omega)).trans (by simp [hΩ, i5]), (hq 6 (by omega)).trans (by simp [hΩ, i6]),
      by rw [q17]; unfold h2q3nkdGrp; omega, by rw [q18]; unfold h2q3nkdWs h2q3nkdGrp; omega,
      by rw [q24]; unfold h2q3nkdKp0 h2q3nkdWs h2q3nkdGrp; omega, q25, fun z hz => ?_, ?_, ?_⟩,
      rfl, hr3⟩
    · rw [qm]
      exact hso z (Or.inl hz)
    · rw [qr]
      exact (tr ▸ hr).trans hsub
    · rw [qm, qr]
      exact hglob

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): clearing the table of records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_sb (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NKAddr}
    (hinit : P[A.driver+1]? = some h2q3m3Init)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t3 : SlSt) (r3 : Set ℤ) (hP : KDPre k t3 mem live) (hr : t3.r ⊆ r3)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t4 : SlSt) (r4 : Set ℤ), KDSt k t4 mem live → t4.r ⊆ r4 →
      IEnds lim P d REST t4.σ r4 T5 Qf) :
    IEnds lim P d (.call (A.driver+1) [v 17, v 25, Light.k 0] 27 ;; REST) t3.σ r3
      (13*(k.ng*5)+16+T5) Qf := by
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hv : (([v 17, v 25, Light.k 0].map (slEv t3.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(h2q3nkdGrp k : ℤ),((k.ng*5 : ℕ) : ℤ),((0 : ℕ) : ℤ)] := by
    simp [slEv, hP.r17, hP.r25]
  have hini := h2q3m3Init_imeets (d := d+1) h2q3nkuE0 hB hinit (h2q3nkdGrp k) (k.ng*5) 0 t3.μ r3
    (by omega) hBsp (by omega) (by
      have h1 := E.std.space_le
      exact le_trans (by exact_mod_cast (show k.ng*5 ≤ B by omega)) hB)
  have hcall := h2q3nkr_call_nat (d := d) hB (A.driver+1) [v 17, v 25, Light.k 0] 27 t3 r3
    (by simp [slRok]) (by have := E.dep; omega) (T' := 13*(k.ng*5)+6) (R := _)
    (by rw [hv]; exact hini) (by rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine h2q3nku_seq (T1 := 13*(k.ng*5)+16) (T2 := T5) (hcall.mono (by simp [Expr.cost]; omega) fun _ _ h => h) ?_
  rintro σ' r4 ⟨ret, μ', ⟨hret, hμ, hrr, hcells⟩, rfl⟩
  have hρ : ∀ y, y ≠ 27 → (⟨Function.update t3.ρ 27 ret.toNat, μ', r4⟩ : SlSt).ρ y = t3.ρ y :=
    fun y hy => by simp [Function.update_apply, hy]
  refine hrest _ r4 ⟨⟨by rw [hρ 1 (by omega)]; exact hP.r1, by rw [hρ 2 (by omega)]; exact hP.r2,
    by rw [hρ 3 (by omega)]; exact hP.r3, by rw [hρ 4 (by omega)]; exact hP.r4,
    by rw [hρ 5 (by omega)]; exact hP.r5, by rw [hρ 6 (by omega)]; exact hP.r6,
    by rw [hρ 17 (by omega)]; exact hP.r17, by rw [hρ 18 (by omega)]; exact hP.r18,
    by rw [hρ 24 (by omega)]; exact hP.r24, by rw [hρ 25 (by omega)]; exact hP.r25,
    fun z hz => ?_, hP.sub.trans (hr.trans hrr),
    h2q3s7c_globAt_frame C hP.glob (fun z hz => ?_) (hr.trans hrr) le_rfl⟩, ?_⟩ (Set.Subset.refl _)
  · show μ' z = mem z
    rw [hμ]
    simp only [m3initMem]
    rw [if_neg (by omega)]
    exact hP.below z hz
  · show μ' z = t3.μ z
    rw [hμ]
    simp only [m3initMem]
    rw [if_neg (by omega)]
  · intro i hi0 hi
    exact hcells (by simp only [m3cells, Set.mem_setOf_eq]; push_cast at hi ⊢; constructor <;> omega)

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the stage record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkd_pz_ok (s : SlSt) (kpe r0 ng gdT rOff grp : ℕ)
    (h24 : s.ρ 24 = kpe) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h17 : s.ρ 17 = grp) (hsp : kpe+6 ≤ lim.space) (hB : lim.space ≤ B)
    (hB5 : 6 ≤ B) (hv : max (max (max r0 ng) (max gdT rOff)) grp ≤ lim.space) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPZ s := by
  simp only [h2q3nkdPZ, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h24, h3, h4, h5,
    h6, h17, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  and_intros <;> first | trivial | omega

theorem h2q3nkd_pz_run (s : SlSt) (kpe r0 ng gdT rOff grp : ℕ)
    (h24 : s.ρ 24 = kpe) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h17 : s.ρ 17 = grp) :
    let t := smRun h2q3nkuE0 h2q3nkdPZ s
    t.ρ 0 = kpe ∧ (∀ y, (y < kpe ∨ kpe+6 ≤ y) → t.μ y = s.μ y) ∧ t.μ kpe = ((kpe+6 : ℕ) : ℤ) ∧
      t.μ (kpe+1) = r0 ∧ t.μ (kpe+2) = ng ∧ t.μ (kpe+3) = gdT ∧ t.μ (kpe+4) = rOff ∧
      t.μ (kpe+5) = grp ∧ (∀ i < 6, ((kpe+i : ℕ) : ℤ) ∈ t.r) ∧ s.r ⊆ t.r := by
  simp only [h2q3nkdPZ, smRun, Sm.step_st_nku, Sm.step_set', slEv, h24, h3, h4, h5, h6, h17,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  refine ⟨by simp, fun y hy => ?_, by simp, by simp, by simp, by simp, by simp, by simp,
    fun i hi => ?_, fun z hz => by simp [hz]⟩
  · split_ifs <;> first | omega | rfl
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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop, the record and the stage predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The result of the driver. -/
def KDPost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ'.loc 0 = rc ∧ k.fr₃ ≤ rc ∧ rc+6 ≤ k.fr₃+h2Q3NKeyCells k ∧
    σ'.mem rc = ((rc+6 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r' ∧ (∀ z < k.fr₃, σ'.mem z = mem z) ∧
    H2Q3NKeys C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+6)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The records of the final state give `H2Q3NRecAt`. -/
theorem h2q3nkd_recat (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {μ : ℕ → ℤ} {r : Set ℤ} {kpe : ℕ}
    (hkpe : kpe = h2q3nkdKp k (h2q3nkdKp0 k) k.ng)
    (hgrp : oracleLightDenseSpan r (h2q3nkdGrp k) (5*k.ng))
    (hrecs : ∀ s : Fin k.ng, KDRec k μ r (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s) :
    H2Q3NRecAt k.o k.gd μ r (h2q3nkdGrp k) kpe := by
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hKmono := h2q3nkdKp_mono k (h2q3nkdKp0 k) (Nat.zero_le k.ng)
  have hKz : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
  refine ⟨⟨Nat.zero_le _, by omega, hgrp⟩, fun s => ?_⟩
  obtain ⟨tt, τ, cc, p, ω, kl, hdesc, h1, h2, hnd, h3, hlen, hl2, hiff, hdense⟩ := hrecs s
  have hKle : h2q3nkdKp k (h2q3nkdKp0 k) s.val+h2q3nkdSz k s ≤ kpe := by
    rw [hkpe, h2q3nkdKp_ng]
    exact h2q3nkdKp_le k (h2q3nkdKp0 k) s
  have hsz : h2q3nkdSz k s = (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) := rfl
  refine ⟨tt, τ, cc, p, ω, kl.length, h2q3nkdKp k (h2q3nkdKp0 k) s.val,
    h2q3nkdKp k (h2q3nkdKp0 k) s.val+(2+2*k.o.F), kl, hdesc, h1, h2,
    ⟨Nat.zero_le _, by omega, h2q3nkd_dense_sub hdense le_rfl (by omega)⟩, rfl, hnd, h3,
    ⟨Nat.zero_le _, by rw [hlen]; omega, h2q3nkd_dense_sub hdense (by omega) (by rw [hlen]; omega)⟩,
    hiff⟩

set_option maxHeartbeats 8000000 in
theorem h2q3nkd_sc (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (hng : (k.ng : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 26 (v 4) (h2q3nkdRound A) ;; smStmt h2q3nkdPZ) t0.σ r0
      (((∑ j ∈ Finset.range k.ng, ((v 4).cost+h2q3nkdRB k c2 j+7))+(v 4).cost+5)+200)
      (KDPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine h2q3nku_seq (T2 := 200) (h2q3nkd_loop hB Hk E t0 hS hng r0 hr0) ?_
  rintro σ1 r1 ⟨t, hI, rfl, hr1⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i17, i18, i24, i26, hlow, hsub, hrecs⟩ := hI
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum⟩ := E.hrec
  have hr7 : k.o.r₀+7 ≤ k.o.fr₀ := hRo.2.2.1
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hKng := h2q3nkdKp_ng k (h2q3nkdKp0 k)
  have hKmono := h2q3nkdKp_mono k (h2q3nkdKp0 k) (Nat.zero_le k.ng)
  have hKz : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
  have hSS : ∑ s : Fin k.ng, h2q3nkdSz k s =
      ∑ s : Fin k.ng, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) := rfl
  have hsg := hSInG.2.1
  have hsr := hSInR.2.1
  have hkp6 : h2q3nkdKp k (h2q3nkdKp0 k) k.ng+6 ≤ lim.space := by omega
  have hv : max (max (max k.o.r₀ k.ng) (max k.gdT k.rOff)) (h2q3nkdGrp k) ≤ lim.space := by
    have e1 : k.o.r₀ ≤ lim.space := by omega
    have e2 : k.ng ≤ lim.space := by omega
    have e3 : k.gdT ≤ lim.space := by omega
    have e4 : k.rOff ≤ lim.space := by omega
    have e5 : h2q3nkdGrp k ≤ lim.space := by omega
    exact max_le (max_le (max_le e1 e2) (max_le e3 e4)) e5
  have hok := h2q3nkd_pz_ok (P := P) (d := d) t (h2q3nkdKp k (h2q3nkdKp0 k) k.ng) k.o.r₀ k.ng k.gdT k.rOff
    (h2q3nkdGrp k) i24 i3 i4 i5 i6 i17 hkp6 hBsp (by omega) hv
  obtain ⟨z0, zμ, z1, z2, z3, z4, z5, z6, zcells, zsub⟩ := h2q3nkd_pz_run t
    (h2q3nkdKp k (h2q3nkdKp0 k) k.ng) k.o.r₀ k.ng k.gdT k.rOff (h2q3nkdGrp k) i24 i3 i4 i5 i6 i17
  refine (smIEnds h2q3nkuE0 hB h2q3nkdPZ t r1 hr1 hok).mono ?_ ?_
  · simp [smCost, Sm.cost, h2q3nkdPZ, Expr.cost]
  rintro σ' r' ⟨rfl, hr'⟩
  set tf := smRun h2q3nkuE0 h2q3nkdPZ t with htf
  set kpe := h2q3nkdKp k (h2q3nkdKp0 k) k.ng with hkpe
  have hSame : ∀ z < k.fr₃, tf.μ z = mem z := fun z hz => by
    rw [zμ z (Or.inl (by omega)), hlow z (by omega), hS.below z hz]
  have hlive : live ⊆ r' := hS.sub.trans (hsub.trans (zsub.trans hr'))
  have hR' := h2q3nkd_grec_frame E.hrec hSame hlive
  have hrecs' : ∀ s : Fin k.ng, KDRec k tf.μ r' (h2q3nkdGrp k)
      (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s := fun s => by
    refine (hrecs s s.isLt).frame k (hgdL s) (zsub.trans hr') fun y hy => ?_
    have hKl := h2q3nkdKp_le k (h2q3nkdKp0 k) s
    have hs1 : s.val < k.ng := s.isLt
    have hKs := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show 0 ≤ s.val from Nat.zero_le _)
    apply zμ y
    rcases hy with hy | hy <;> [left; left] <;> omega
  have hgrp' : oracleLightDenseSpan r' (h2q3nkdGrp k) (5*k.ng) :=
    h2q3_dense_mono (hsub.trans (zsub.trans hr')) hS.grpIn
  have hrec := h2q3nkd_recat E (μ := tf.μ) (r := r') rfl hgrp' hrecs'
  obtain ⟨hRo', hfr0', hSeg3', hD3', hr35', hSInG', hgdS', hgdL', hgdO', hSInR', hrz', hsur',
    hsum'⟩ := hR'
  have hr3k : k.r₃ ≤ kpe := by omega
  refine ⟨kpe, by simp [SlSt.σ, z0], by omega, by unfold h2Q3NKeyCells; omega, z1, hr' (zcells 0 (by norm_num)), hSame,
    k.o, k.ng, k.gdT, k.rOff, h2q3nkdGrp k, k.gd, k.rl, k.rPtr, hRo', by omega, ?_, ?_, le_refl _,
    h2q3nkd_sin_mono hSInG' le_rfl hr3k, hgdS', hgdL', hgdO',
    h2q3nkd_sin_mono hSInR' le_rfl hr3k, fun z => ?_, hsur', hsum', hrec⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [SlSt.σ, z1, z2, z3, z4, z5, z6]
  · intro i h0 hi
    lift i to ℕ using h0
    have := hr' (zcells i (by exact_mod_cast hi))
    simpa using this
  · obtain ⟨y1, y2, y3, y4, y5⟩ := hrz' z
    exact ⟨y1, y2, h2q3nkd_sin_mono y3 le_rfl hr3k, y4, y5⟩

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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the cost sum
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The per-record work of the keys stage. -/
def h2q3nkdWk (s : Fin k.ng) : ℕ :=
  h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)

theorem h2q3nkd_sumRB (c2 cv : ℕ) :
    ∑ j ∈ Finset.range k.ng, (cv+h2q3nkdRB k c2 j+7) =
      k.ng*(cv+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => cv+h2q3nkdRB k c2 j+7) k.ng]
  have : ∀ s : Fin k.ng, cv+h2q3nkdRB k c2 s.val+7 = (cv+17)+c2*h2q3nkdWk k s := fun s => by
    simp only [h2q3nkdRB, s.isLt, dite_true, h2q3nkdWk, Fin.eta]
    omega
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum]
  ring

theorem h2q3nkd_recw_pos {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : 1 ≤ h2Q3NKRecW o := by
  unfold h2Q3NKRecW
  have h1 : 1 ≤ (o.F+1) := by omega
  have h2 : 1 ≤ (h2QSites x hp+o.L+2)^3 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) :=
    Nat.mul_pos h1 (by omega)
  omega

theorem h2q3nkd_wk_pos (s : Fin k.ng) : 1 ≤ h2q3nkdWk k s := by
  unfold h2q3nkdWk
  have := h2q3nkd_recw_pos k.o
  omega

theorem h2q3nkd_arith (cg c2 sites ng O X cv : ℕ) (hO : 1 ≤ O) (hs : sites ≤ O) (hng : ng ≤ X)
    (hcv : cv ≤ 10) :
    100+30*sites+(cg*O+208+(13*(ng*5)+16+(((ng*(cv+17)+c2*X)+cv+5)+200))) ≤
      (cg+c2+600)*(X+O+1) := by
  have e1 : cg*O ≤ cg*(X+O+1) := Nat.mul_le_mul_left _ (by omega)
  have e2 : c2*X ≤ c2*(X+O+1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : 600*(X+O+1) = 600*X+600*O+600 := by ring
  have e4 : ng*(cv+17) ≤ ng*27 := Nat.mul_le_mul_left _ (by omega)
  have e5 : (cg+c2+600)*(X+O+1) = cg*(X+O+1)+c2*(X+O+1)+600*(X+O+1) := by ring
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
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the specification, the part and `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3nkd_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) (A : H2Q3NKAddr) (P : Program)
    (hP : P[A.driver]? = some (h2q3nkdBody A)) (hinit : P[A.driver+1]? = some h2q3m3Init)
    (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P) (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P) :
    H2Q3NKDriverSpec C Q Nb M ε ps (cg+c2+600) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom hw2 hw4
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live :=
    ⟨hRec, hS, hd, hroom, hw2 hT0, hw4⟩
  refine ⟨h2q3nkdBody A, hP, ?_⟩
  obtain ⟨hB, hBsp, hB5, hPw⟩ := h2q3nkd_words E
  obtain ⟨dsc, m1, m2, m3, m4, m5, m6, m7⟩ := h2q3nkd_reads E
  have hspc := hroom
  unfold h2Q3NKeyCells at hspc
  have hng : (k.ng : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show k.ng ≤ lim.word.toNat by omega)) hB
  have hpw : 2^(h2QSites x hp) ≤ lim.word.toNat :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hPw
  have h1 := h2q3nkd_s1 (lim := lim) (P := P) (d := d) hB hBsp hB5 b k.r₃ k.fr₃ k.o.r₀ k.ng k.gdT
    k.rOff k.o.rd dsc (h2QSites x hp) mem live hpw m1 m2 m3 m4 m5 m6 m7
  have hI : IEnds lim P d (h2q3nkdBody A) ⟨frame [(b : ℤ),(k.r₃ : ℤ),(k.fr₃ : ℤ)],mem⟩ live
      (100+30*h2QSites x hp+(cg*h2q3nkdOgW k+208+(13*(k.ng*5)+16+
        (((k.ng*(((v 4).cost)+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s)+(v 4).cost+5)+200))))
      (KDPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
    unfold h2q3nkdBody
    rw [m3init_σ] at h1
    refine h2q3nku_seq h1 ?_
    rintro σ' r' ⟨t, rfl, hr, tμ, tr, i0, i1, i2, i3, i4, i5, i6, i9, i15, i16⟩
    refine h2q3nkd_sa (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp hB5 hPw Hog E t
      r' hr tμ tr i1 i2 i3 i4 i5 i6 i9 i15
      (T5 := 13*(k.ng*5)+16+(((k.ng*(((v 4).cost)+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s)+
        (v 4).cost+5)+200)) ?_
    intro t3 r3 hP3 hr3
    refine h2q3nkd_sb (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp hinit E t3 r3
      hP3 hr3 ?_
    intro t4 r4 hS4 hr4
    have := h2q3nkd_sc (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp Hk E t4 hS4
      hng r4 hr4
    rw [h2q3nkd_sumRB] at this
    exact this
  obtain ⟨σ', c, r', hex, hc, hq⟩ := hI
  obtain ⟨rc, l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩ := hq
  refine ⟨σ', c, r', rc, ?_, hex, by simpa using l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩
  refine hc.trans ?_
  have hX : k.ng ≤ ∑ s : Fin k.ng, h2q3nkdWk k s := by
    calc k.ng = ∑ s : Fin k.ng, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => h2q3nkd_wk_pos k s
  have hKW : h2Q3NKeyWork k = ∑ s : Fin k.ng, h2q3nkdWk k s + h2q3nkdOgW k := rfl
  have hO : h2QSites x hp ≤ h2q3nkdOgW k := by
    unfold h2q3nkdOgW
    have : 1*(h2QSites x hp) ≤ k.o.T*(h2QSites x hp+k.o.F+1) :=
      Nat.mul_le_mul hT0 (by omega)
    omega
  have := h2q3nkd_arith cg c2 (h2QSites x hp) k.ng (h2q3nkdOgW k) (∑ s : Fin k.ng, h2q3nkdWk k s)
    ((v 4).cost) (by unfold h2q3nkdOgW; omega) hO hX (by simp [Expr.cost])
  rw [hKW]
  exact this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the part and `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def h2q3nkdPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) : H2Q3NKPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (H2Q3NKDriverSpec C Q Nb M ε ps (cg+c2+600)) where
  lib A := h2q3nkdLib A
  len := 2
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3nkdBody A) := by
      rw [hA]; simpa [h2q3nkdLib] using hinst 0 (by simp [h2q3nkdLib])
    have hi : P[A.driver+1]? = some h2q3m3Init := by
      rw [hA]; simpa [h2q3nkdLib] using hinst 1 (by simp [h2q3nkdLib])
    exact h2q3nkd_spec C Q Nb M ε ps cg c2 A P hP hi hneed.1 hneed.2

/-- (K3, M) -/
theorem h2q3nkey_k3_driver_done : stub_pi% @h2q3nkey_k3_driver.stmt :=
  fun C Q Nb M ε ps cg c2 => ⟨cg+c2+600, ⟨h2q3nkdPart C Q Nb M ε ps cg c2⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S1 `sglob`: marg's M1 behind a one-load prelude (`r₀ := M[r₁+1]`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

def h2q3ns1Body : Stmt := .set 0 (M (v 0 +' k 1)) ;; h2q3m1Body

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns1_run {addr r1 r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab
    anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[addr]? = some h2q3ns1Body) (hS : Std lim)
    (hm : μ (r1+1) = r0) (hl : ((r1+1 : ℕ) : ℤ) ∈ r) (hsp1 : r1+1 < lim.space)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, μ (partTab+τ*sites+i) = (f : ℤ))
    (hsites : sites+1 ≤ lim.space) :
    IMeets lim P addr d [(r1 : ℤ),(g : ℤ)] μ r (1010*(T*(F+sites+1)+1))
      (fun _ μ' r' => (∀ z, (z < g ∨ g+(10+T*F) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        Seg μ' g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),((g+10 : ℕ) : ℤ),
          (cat : ℤ),(polTab : ℤ),(anchor : ℤ)] ∧ oracleLightDenseSpan r' g 10 ∧
        ∀ τ < T, ∀ f < F, μ' (g+10+τ*F+f) = (h2q3m1Cnt_ μ partTab sites τ sites f : ℤ) ∧
          ((g+10+τ*F+f : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsp := D.sp
  refine IMeets.of_body hP ?_
  unfold h2q3ns1Body
  refine h2q3m1_ld (a := r1) hS (by simp [frame]) hsp1 hm hl (by omega) ?_
  have e : ({ (⟨frame [(r1 : ℤ),(g : ℤ)], μ⟩ : State) with
      loc := Function.update (frame [(r1 : ℤ),(g : ℤ)]) 0 (r0 : ℤ) } : State) =
      ⟨frame [(r0 : ℤ),(g : ℤ)], μ⟩ := by
    show State.mk _ μ = State.mk _ μ
    congr 1
    funext i
    rcases i with _ | _ | i <;> simp [frame, Function.update_apply]
  simp only [e]
  unfold h2q3m1Body
  refine IEnds.thenI 100 (h2q3m1_load hS D (Q := fun σ' r' => r' = r ∧ σ'.mem = μ ∧
      σ'.loc 0 = r0 ∧ σ'.loc 1 = g ∧ σ'.loc 7 = F ∧ σ'.loc 8 = T ∧ σ'.loc 9 = partTab ∧
      σ'.loc 30 = sites ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = NC ∧
      σ'.loc 13 = unitTab ∧ σ'.loc 14 = ((g+10 : ℕ) : ℤ) ∧ σ'.loc 15 = cat ∧ σ'.loc 16 = polTab ∧
      σ'.loc 17 = anchor)
    fun σ' m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
      ⟨rfl, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩) (by omega) ?_
  rintro σ1 r1' ⟨rfl, m1, a0, a1, a7, a8, a9, a30, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine IEnds.thenI 61 (h2q3s7c_stores hS 1 [8,7,10,11,12,13,14,15,16,17] 0 σ1 r1' g a1
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hrow' : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g+10 ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r2 ∧ ∃ f < F, σ2.mem (partTab+τ*sites+i) = (f : ℤ) := by
    intro τ hτ i hi
    obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow τ hτ i hi
    exact ⟨by omega, hr2 h2, f0, hf0, by rw [ho2 _ (Or.inl h1), m1]; exact h3⟩
  have key := h2q3m1_tau (P := P) (d := d) (σ := σ2) (r := r2) (nTab := g+10) (F := F) (T := T)
    (partTab := partTab) (sites := sites) hS (by rw [hl2]; exact a7) (by rw [hl2]; exact a8)
    (by rw [hl2]; exact a9) (by rw [hl2]; simpa using a14) (by rw [hl2]; exact a30) hrow'
    (by omega) D.hT D.hF hsites
  refine key.mono (by omega) ?_
  rintro σ3 r3 ⟨-, hr3, hc3, ho3⟩
  have hnc : ∀ τ < T, ∀ f < F,
      h2q3m1Cnt_ σ2.mem partTab sites τ sites f = h2q3m1Cnt_ μ partTab sites τ sites f := by
    intro τ hτ f hf
    refine h2q3m1Cnt_congr _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, -⟩ := hrow τ hτ i hi
    rw [ho2 _ (Or.inl h1), m1]
  refine ⟨fun z hz => ?_, hr2.trans hr3, ?_, ?_, fun τ hτ f hf => ?_⟩
  · rw [ho3 z (by omega), ho2 z (by simp; omega), m1]
  · intro i hi
    have hi' : i < 10 := by simpa using hi
    have e := (hc2 i (by simpa using hi')).1
    rw [Nat.add_zero] at e
    rw [ho3 (g+i) (Or.inl (by omega)), e]
    interval_cases i <;> simp [a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hl2]
  · exact h2q3m6_span_of fun i hi => hr3 (by
      have := (hc2 i (by simpa using hi)).2
      rwa [Nat.add_zero] at this)
  · obtain ⟨c1, c2⟩ := hc3 τ hτ f hf
    exact ⟨by rw [c1, hnc τ hτ f hf], c2⟩

end


theorem h2q3ns1_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 1000000 in
theorem h2q3ns1_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.sglob]? = some h2q3ns1Body) : H2Q3NSglobSpec C Q Nb M ε ps 1010 A P := by
  intro lim d x _ hp k mem live g hEnv hS hd hfr hg
  obtain ⟨o, ng, gdT, rOff, grp, gd, rl, rPtr, r₁, fr₁⟩ := k
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := hRec
  dsimp only at hRo hr0r1 hSegK hDenseK hr1fr hfr hg ⊢
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  have hSp : ∀ i, i < 7 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have hm1 : mem (r₁+1) = (o.r₀ : ℤ) := by simpa using h2q3ns1_seg_get hSegK 1 (by simp)
  have hl1 : ((r₁+1 : ℕ) : ℤ) ∈ live := h2q3m6_span_mem hDenseK 1 (by norm_num)
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3ns1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3ns1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3ns1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3ns1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3ns1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3ns1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3ns1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3ns1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3ns1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3ns1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3ns1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3ns1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3ns1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3ns1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3ns1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3ns1_run (addr := A.sglob) (d := d) hP hS hm1 hl1 (by omega) D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3ns1Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3NSPart 1 (fun A _ => A.sglob) (fun _ _ => True) (H2Q3NSglobSpec C Q Nb M ε ps 1010) where
  lib _ := [h2q3ns1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.sglob = base := by simpa using hown 0
    have hP : P[A.sglob]? = some h2q3ns1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns1_spec C Q Nb M ε ps A P hP

/-- (S1, S) -/
theorem h2q3nsel_s1_sglob_done : stub_pi% @h2q3nsel_s1_sglob.stmt :=
  fun C Q Nb M ε ps => ⟨1010, ⟨h2q3ns1Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the counting leaves `cz`, `cnt`, `bad`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- Cells `[a, a+n)` hold non-negative, live words. -/
structure NskArr (μ : ℕ → ℤ) (r0 : Set ℤ) (a n : ℕ) : Prop where
  nonneg : ∀ i < n, 0 ≤ μ (a+i)
  live : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r0

/-- The `i`-th cell as a natural number. -/
def nskAt (μ : ℕ → ℤ) (a i : ℕ) : ℕ := (μ (a+i)).toNat

/-! ### `cz(x, n)`: the number of zero cells -/

def h2q3nskCzBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .set 15 (k 0), .cset (.eq (v 14) (k 0)) 15 (k 1), .set 13 (v 13 +' v 15)]
def h2q3nskCz : Stmt := nskCntProc 1 h2q3nskCzBody

def nskCzFlag (μ : ℕ → ℤ) (x i : ℕ) : ℕ := if nskAt μ x i = 0 then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskCz_run {x n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [x, n] μ r0 (nskCzFlag μ x) i s) :
    (smRun E h2q3nskCzBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskCzBody s).ρ 13 = s.ρ 13 + nskCzFlag μ x i ∧
      (∀ y < ([x, n] : List ℕ).length, (smRun E h2q3nskCzBody s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskCzBody s).μ = s.μ ∧ (smRun E h2q3nskCzBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have h0 : s.ρ 0 = x := h1 0 (by simp)
  have e0 : ∀ y, y < 2 → s.ρ y = [x, n].getD y 0 := fun y hy => h1 y (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · by_cases hz : (μ (x+i)).toNat = 0 <;>
      simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
        Function.update_apply, h0, h12, hm, nskCzFlag, nskAt, hz, h13]
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have e1 : y ≠ 13 := by omega
    have e2 : y ≠ 14 := by omega
    have e3 : y ≠ 15 := by omega
    simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e1, e2, e3]
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskCz_ok {x n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : NskArr μ r0 x n)
    (hsp : x+n ≤ lim.space) (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hs : NskCntInv [x, n] μ r0 (nskCzFlag μ x) i s) : smOk E lim P d B h2q3nskCzBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have h0 : s.ρ 0 = x := h1 0 (by simp)
  have hc := nskCnt_le (nskCzFlag μ x) (fun i => by unfold nskCzFlag; split_ifs <;> omega) i
  have lv := ha.live i hi
  have nn := ha.nonneg i hi
  simp only [h2q3nskCzBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, h0, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at lv
  and_intros <;> first | omega | exact lv | exact nn | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskCz_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nskCz) {x n : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : NskArr μ r0 x n) (hsp : x+n ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(x : ℤ),(n : ℤ)] μ r0 (60*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskCzFlag μ x) n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 1) (body := h2q3nskCzBody)
    (vals := [x, n]) (μ := μ) (r0 := r0) (ff := nskCzFlag μ x) (n := n) (cb := 46) hB hp
    (by simp) (by simp) (by simp) hnB hnw (by simp [h2q3nskCzBody, Sm.dest])
    (fun i s hs => nskCz_run E i s hs) (fun i hi s hs => nskCz_ok E ha hsp hsB hnB i hi s hs)
    (fun s => by simp [h2q3nskCzBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

/-! ### `cnt(sc, a1, a2, mode, d, n)`: sites of shell `d` with `a1 ≠ 0` (and `a2 = 0` if `mode ≠ 0`) -/

def h2q3nskCntBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .ld 15 (v 1 +' v 12), .ld 16 (v 2 +' v 12),
   .set 17 (k 0), .cset (.eq (v 14) (v 4)) 17 (k 1), .cset (.eq (v 15) (k 0)) 17 (k 0),
   .cset (.eq (v 3) (k 0)) 16 (k 0), .cset (.lt (k 0) (v 16)) 17 (k 0), .set 13 (v 13 +' v 17)]
def h2q3nskCnt : Stmt := nskCntProc 5 h2q3nskCntBody

def nskCntFlag (μ : ℕ → ℤ) (sc a1 a2 mode d i : ℕ) : ℕ :=
  if nskAt μ sc i = d ∧ nskAt μ a1 i ≠ 0 ∧ (mode ≠ 0 → nskAt μ a2 i = 0) then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskCnt_run (E : SmEnv) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [sc, a1, a2, mode, dd, n] μ r0 (nskCntFlag μ sc a1 a2 mode dd) i s) :
    (smRun E h2q3nskCntBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskCntBody s).ρ 13 = s.ρ 13 + nskCntFlag μ sc a1 a2 mode dd i ∧
      (∀ y < ([sc, a1, a2, mode, dd, n] : List ℕ).length, (smRun E h2q3nskCntBody s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskCntBody s).μ = s.μ ∧ (smRun E h2q3nskCntBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = dd := h1 4 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · simp only [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e0, e1, e2, e3, e4, h12, hm, nskCntFlag, nskAt, h13]
    simp
    split_ifs <;> simp_all <;> omega
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    have f4 : y ≠ 16 := by omega
    have f5 : y ≠ 17 := by omega
    simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, f1, f2, f3, f4, f5]
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskCnt_flag_le (μ : ℕ → ℤ) (sc a1 a2 mode dd i : ℕ) :
    nskCntFlag μ sc a1 a2 mode dd i ≤ 1 := by unfold nskCntFlag; split_ifs <;> omega

theorem nskCntLeaf_ok (E : SmEnv) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space) (hsp3 : a2+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hdd : dd ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hS : NskCntInv [sc, a1, a2, mode, dd, n] μ r0 (nskCntFlag μ sc a1 a2 mode dd) i s) :
    smOk E lim P d B h2q3nskCntBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = dd := h1 4 (by simp)
  have hc := nskCnt_le _ (nskCnt_flag_le μ sc a1 a2 mode dd) i
  have l1 := hs1.live i hi
  have l2 := hs2.live i hi
  have l3 := hs3.live i hi
  have n1 := hs1.nonneg i hi
  have n2 := hs2.nonneg i hi
  have n3 := hs3.nonneg i hi
  simp only [h2q3nskCntBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, e0, e1, e2, e3, e4, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at l1 l2 l3
  and_intros <;> first | omega | exact l1 | exact l2 | exact l3 | exact n1 | exact n2 | exact n3 | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskCntLeaf_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskCnt) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space) (hsp3 : a2+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hdd : dd ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(sc : ℤ),(a1 : ℤ),(a2 : ℤ),(mode : ℤ),(dd : ℤ),(n : ℤ)] μ r0 (80*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskCntFlag μ sc a1 a2 mode dd) n : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 5) (body := h2q3nskCntBody)
    (vals := [sc, a1, a2, mode, dd, n]) (μ := μ) (r0 := r0) (ff := nskCntFlag μ sc a1 a2 mode dd)
    (n := n) (cb := 66) hB hp (by simp) (by simp) (by simp) hnB hnw
    (by simp [h2q3nskCntBody, Sm.dest])
    (fun i s hs => nskCnt_run E i s hs)
    (fun i hi s hs => nskCntLeaf_ok E hs1 hs2 hs3 hsp1 hsp2 hsp3 hsB hnB hdd i hi s hs)
    (fun s => by simp [h2q3nskCntBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

/-! ### `bad(sc, x, y, j, n)`: the sites violating the key / owner compatibility -/

def h2q3nskBadBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .ld 15 (v 1 +' v 12), .ld 16 (v 2 +' v 12),
   .set 17 (k 0), .cset (.lt (v 14) (v 3)) 17 (k 1),
   .set 18 (k 0), .cset (.lt (k 0) (v 16)) 18 (v 17),
   .set 19 (k 0), .cset (.lt (v 16) (v 15)) 19 (k 1), .cset (.lt (v 15) (v 16)) 19 (k 1),
   .cset (.eq (v 15) (k 0)) 19 (k 0), .cset (.lt (k 0) (v 19)) 18 (k 1),
   .set 13 (v 13 +' v 18)]
def h2q3nskBad : Stmt := nskCntProc 4 h2q3nskBadBody

/-- Site violation: erased (shell `< j`) with `y ≠ 0`, or `x ≠ 0` with `y ≠ x`. -/
def nskBadP (j s x y : ℕ) : Prop := (s < j ∧ 0 < y) ∨ (0 < x ∧ y ≠ x)

instance (j s x y : ℕ) : Decidable (nskBadP j s x y) := by unfold nskBadP; infer_instance

def nskBadFlag (μ : ℕ → ℤ) (sc x y j i : ℕ) : ℕ :=
  if nskBadP j (nskAt μ sc i) (nskAt μ x i) (nskAt μ y i) then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskBad_run (E : SmEnv) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [sc, x, y, j, n] μ r0 (nskBadFlag μ sc x y j) i s) :
    (smRun E h2q3nskBadBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskBadBody s).ρ 13 = s.ρ 13 + nskBadFlag μ sc x y j i ∧
      (∀ z < ([sc, x, y, j, n] : List ℕ).length, (smRun E h2q3nskBadBody s).ρ z = s.ρ z) ∧
      (smRun E h2q3nskBadBody s).μ = s.μ ∧ (smRun E h2q3nskBadBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = x := h1 1 (by simp)
  have e2 : s.ρ 2 = y := h1 2 (by simp)
  have e3 : s.ρ 3 = j := h1 3 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · simp only [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e0, e1, e2, e3, h12, hm, nskBadFlag, nskAt, nskBadP, h13]
    simp
    split_ifs <;> simp_all <;> omega
  · intro z hz
    simp only [List.length_cons, List.length_nil] at hz
    have f1 : z ≠ 13 := by omega
    have f2 : z ≠ 14 := by omega
    have f3 : z ≠ 15 := by omega
    have f4 : z ≠ 16 := by omega
    have f5 : z ≠ 17 := by omega
    have f6 : z ≠ 18 := by omega
    have f7 : z ≠ 19 := by omega
    simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, f1, f2, f3, f4, f5, f6, f7]
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskBad_flag_le (μ : ℕ → ℤ) (sc x y j i : ℕ) : nskBadFlag μ sc x y j i ≤ 1 := by
  unfold nskBadFlag; split_ifs <;> omega

theorem nskBad_ok (E : SmEnv) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 x n) (hs3 : NskArr μ r0 y n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : x+n ≤ lim.space) (hsp3 : y+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hS : NskCntInv [sc, x, y, j, n] μ r0 (nskBadFlag μ sc x y j) i s) :
    smOk E lim P d B h2q3nskBadBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = x := h1 1 (by simp)
  have e2 : s.ρ 2 = y := h1 2 (by simp)
  have e3 : s.ρ 3 = j := h1 3 (by simp)
  have hc := nskCnt_le _ (nskBad_flag_le μ sc x y j) i
  have l1 := hs1.live i hi
  have l2 := hs2.live i hi
  have l3 := hs3.live i hi
  have n1 := hs1.nonneg i hi
  have n2 := hs2.nonneg i hi
  have n3 := hs3.nonneg i hi
  simp only [h2q3nskBadBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, e0, e1, e2, e3, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at l1 l2 l3
  and_intros <;> first | omega | exact l1 | exact l2 | exact l3 | exact n1 | exact n2 | exact n3 | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskBadLeaf_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskBad) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 x n) (hs3 : NskArr μ r0 y n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : x+n ≤ lim.space) (hsp3 : y+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(sc : ℤ),(x : ℤ),(y : ℤ),(j : ℤ),(n : ℤ)] μ r0 (100*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskBadFlag μ sc x y j) n : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 4) (body := h2q3nskBadBody)
    (vals := [sc, x, y, j, n]) (μ := μ) (r0 := r0) (ff := nskBadFlag μ sc x y j)
    (n := n) (cb := 86) hB hp (by simp) (by simp) (by simp) hnB hnw
    (by simp [h2q3nskBadBody, Sm.dest])
    (fun i s hs => nskBad_run E i s hs)
    (fun i hi s hs => nskBad_ok E hs1 hs2 hs3 hsp1 hsp2 hsp3 hsB hnB i hi s hs)
    (fun s => by simp [h2q3nskBadBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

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
# H2 / Q3, owners select S4 `utest`: the shell-count check `chk`

`chk(sc, a1, a2, mode, tgt, j, L1, n)` counts the shells `d < L1`, `d ≥ j`, whose site count
(`cnt`) differs from the target cell `mem[tgt+d]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskChkBody (pc : ℕ) : List Sm :=
  [.call pc [v 0, v 1, v 2, v 3, v 12, v 7] 14, .ld 15 (v 4 +' v 12),
   .set 16 (k 0), .cset (.lt (v 14) (v 15)) 16 (k 1), .cset (.lt (v 15) (v 14)) 16 (k 1),
   .cset (.lt (v 12) (v 5)) 16 (k 0), .set 13 (v 13 +' v 16)]
def h2q3nskChk (pc : ℕ) : Stmt := nskAccProc 6 (h2q3nskChkBody pc)

/-- The oracle of the `cnt` call (the clock is fixed by `n`). -/
def nskECnt (pc n : ℕ) : SmEnv where
  O := fun p args μ => if p = pc then
    nskCnt (nskCntFlag μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0)
      (args.getD 4 0)) (args.getD 5 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ _ => 80*n+30

/-- The shell count. -/
def nskShellCnt (μ : ℕ → ℤ) (sc a1 a2 mode n d : ℕ) : ℕ :=
  nskCnt (nskCntFlag μ sc a1 a2 mode d) n

def nskChkG (μ : ℕ → ℤ) (sc a1 a2 mode tgt j n : ℕ) (d acc : ℕ) : ℕ :=
  acc + (if j ≤ d ∧ nskShellCnt μ sc a1 a2 mode n d ≠ nskAt μ tgt d then 1 else 0)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskChk_run (pc : ℕ) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt) (hnn : 0 ≤ μ (tgt+i))
    (hs : NskAccInv [sc, a1, a2, mode, tgt, j, L1, n] μ r0 (nskChkG μ sc a1 a2 mode tgt j n) i s) :
    (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ 12 = s.ρ 12 ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ 13 =
        nskChkG μ sc a1 a2 mode tgt j n i (s.ρ 13) ∧
      (∀ y < ([sc, a1, a2, mode, tgt, j, L1, n] : List ℕ).length,
        (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ y = s.ρ y) ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).μ = s.μ ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = tgt := h1 4 (by simp)
  have e5 : s.ρ 5 = j := h1 5 (by simp)
  have e7 : s.ρ 7 = n := h1 7 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
      slEv, Function.update_apply]
  · simp only [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
      nskECnt, slEv, Cn.b, List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e7, h12, hm,
      nskChkG, nskShellCnt, nskAt, h13, List.getD_cons_zero, List.getD_cons_succ]
    simp
    by_cases hij : i < j
    · have : ¬ (j ≤ i) := by omega
      simp [hij, this]
    · have : j ≤ i := by omega
      simp only [hij, this, if_false, true_and]
      split_ifs <;> omega
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    have f4 : y ≠ 16 := by omega
    simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt,
      slEv, Cn.b, Function.update_apply, f1, f2, f3, f4]
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt]
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt]

theorem NskArr.mono {μ : ℕ → ℤ} {r0 r1 : Set ℤ} {a n : ℕ} (h : NskArr μ r0 a n) (hr : r0 ⊆ r1) :
    NskArr μ r1 a n := ⟨h.nonneg, fun i hi => hr (h.live i hi)⟩


theorem nskChk_acc_le (μ : ℕ → ℤ) (sc a1 a2 mode tgt j n : ℕ) :
    ∀ i, nskAcc (nskChkG μ sc a1 a2 mode tgt j n) i ≤ i
  | 0 => le_rfl
  | i+1 => by
      have := nskChk_acc_le μ sc a1 a2 mode tgt j n i
      simp only [nskAcc, nskChkG]; split_ifs <;> omega

theorem nskChk_ok (pc : ℕ) (hpc : P[pc]? = some h2q3nskCnt) (hB : (B : ℤ) ≤ lim.word)
    (hd : d < lim.depth) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (ht : NskArr μ r0 tgt L1) (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space)
    (hsp3 : a2+n ≤ lim.space) (hspt : tgt+L1 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hLB : L1+1 ≤ B) (i : ℕ) (hi : i < L1) (s : SlSt)
    (hS : NskAccInv [sc, a1, a2, mode, tgt, j, L1, n] μ r0 (nskChkG μ sc a1 a2 mode tgt j n) i s) :
    smOk (nskECnt pc n) lim P d B (h2q3nskChkBody pc) s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = tgt := h1 4 (by simp)
  have e5 : s.ρ 5 = j := h1 5 (by simp)
  have e7 : s.ρ 7 = n := h1 7 (by simp)
  have hc := nskChk_acc_le μ sc a1 a2 mode tgt j n i
  have lt := ht.live i hi
  have nt := ht.nonneg i hi
  have hw := hB
  simp only [h2q3nskChkBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
    nskECnt, slRok, slEv, Cn.ok, Cn.b, List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e7,
    h12, hm, hr, h13, and_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.getD_cons_zero, List.getD_cons_succ]
  norm_num
  refine ⟨⟨hd, fun r1 hr1 => ?_⟩, ⟨by omega, by omega, by exact_mod_cast lt, nt⟩, fun _ => by omega,
    fun _ => by omega, ?_⟩
  · exact (nskCntLeaf_imeets (d := d+1) (B := B) (nskECnt pc n) hB hpc (hs1.mono hr1) (hs2.mono hr1) (hs3.mono hr1)
      hsp1 hsp2 hsp3 hsB hnB (by omega) (by omega)).mono le_rfl (fun _ _ _ h => ⟨h.1, h.2.1, hr1.trans h.2.2⟩)
  · split_ifs <;> omega

theorem nskChk_imeets (pc : ℕ) {p : ℕ} (hpc : P[pc]? = some h2q3nskCnt)
    (hp : P[p]? = some (h2q3nskChk pc)) (hB : (B : ℤ) ≤ lim.word)
    (hd : d < lim.depth) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (ht : NskArr μ r0 tgt L1) (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space)
    (hsp3 : a2+n ≤ lim.space) (hspt : tgt+L1 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hLB : L1+1 ≤ B) :
    IMeets lim P p d [(sc : ℤ),(a1 : ℤ),(a2 : ℤ),(mode : ℤ),(tgt : ℤ),(j : ℤ),(L1 : ℤ),(n : ℤ)] μ r0
      ((80*n+104)*L1+30)
      fun ret μ' r' => ret = ((nskAcc (nskChkG μ sc a1 a2 mode tgt j n) L1 : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskAcc_imeets (d := d) (B := B) (E := nskECnt pc n) (p := p) (nreg := 6)
    (body := h2q3nskChkBody pc) (vals := [sc, a1, a2, mode, tgt, j, L1, n]) (μ := μ) (r0 := r0)
    (g := nskChkG μ sc a1 a2 mode tgt j n) (n := L1) (cb := 80*n+90) hB hp (by simp) (by simp)
    (by simp) hLB (by omega) (by simp [h2q3nskChkBody, Sm.dest])
    (fun i hi s hs => nskChk_run pc i s (ht.nonneg i hi) hs)
    (fun i hi s hs => nskChk_ok pc hpc hB hd hs1 hs2 hs3 ht hsp1 hsp2 hsp3 hspt hsB hnB hLB i hi s hs)
    (fun s => by simp [h2q3nskChkBody, smCost, Sm.cost, Expr.cost, Cn.cost, nskECnt]; omega)
  exact this.mono (le_of_eq (by ring)) (fun _ _ _ h => h)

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
# H2 / Q3, owners select S4 `utest`: the Horner leaf `k2(u, j, n)`

`Σ_{d < j} ρ_d (n+1)^d` for the profile cells `mem[u+11+d]` (top-down Horner).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskK2Body : List Sm :=
  [.set 14 ((v 1 -' v 12) -' k 1), .ld 15 ((v 0 +' k 11) +' v 14),
   .set 13 ((v 13 *' (v 2 +' k 1)) +' v 15)]
def h2q3nskK2 : Stmt := nskAccProc 1 h2q3nskK2Body

/-- The `d`-th profile cell of the context at `u`. -/
def nskRho (μ : ℕ → ℤ) (u d : ℕ) : ℕ := (μ (u+11+d)).toNat

def nskK2G (μ : ℕ → ℤ) (u j n : ℕ) (t acc : ℕ) : ℕ := acc*(n+1)+nskRho μ u (j-t-1)

/-- The Horner value. -/
def nskK2Val (μ : ℕ → ℤ) (u j n : ℕ) : ℕ := nskAcc (nskK2G μ u j n) j

theorem nskK2_digits (μ : ℕ → ℤ) (u j n : ℕ) : ∀ t ≤ j,
    nskAcc (nskK2G μ u j n) t =
      Nat.ofDigits (n+1) ((List.range t).map fun e => nskRho μ u (j-t+e)) := by
  intro t
  induction t with
  | zero => intro _; simp [nskAcc]
  | succ t ih =>
    intro ht
    rw [nskAcc, ih (by omega), List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.ofDigits_cons]
    simp only [nskK2G, Function.comp]
    have h1 : j-(t+1)+0 = j-t-1 := by omega
    have h2 : ∀ e, j-(t+1)+(e+1) = j-t+e := by intro e; omega
    have h3 : List.map ((fun e => nskRho μ u (j-(t+1)+e)) ∘ Nat.succ) (List.range t) =
        List.map (fun e => nskRho μ u (j-t+e)) (List.range t) :=
      List.map_congr_left (fun e _ => by simp only [Function.comp, Nat.succ_eq_add_one, h2])
    rw [h3, h1]
    ring

theorem nskK2_val (μ : ℕ → ℤ) (u j n : ℕ) :
    nskK2Val μ u j n = Nat.ofDigits (n+1) ((List.range j).map fun e => nskRho μ u e) := by
  unfold nskK2Val
  rw [nskK2_digits μ u j n j le_rfl]
  simp

theorem nskK2_lt (μ : ℕ → ℤ) (u j n : ℕ) (hρ : ∀ d < j, nskRho μ u d ≤ n) :
    ∀ t ≤ j, nskAcc (nskK2G μ u j n) t < (n+1)^t := by
  intro t
  induction t with
  | zero => intro _; simp [nskAcc]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := hρ (j-t-1) (by omega)
    simp only [nskAcc, nskK2G, pow_succ]
    nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskK2_run (E : SmEnv) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskAccInv [u, j, n] μ r0 (nskK2G μ u j n) i s) :
    (smRun E h2q3nskK2Body s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskK2Body s).ρ 13 = nskK2G μ u j n i (s.ρ 13) ∧
      (∀ y < ([u, j, n] : List ℕ).length, (smRun E h2q3nskK2Body s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskK2Body s).μ = s.μ ∧ (smRun E h2q3nskK2Body s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = u := h1 0 (by simp)
  have e1 : s.ρ 1 = j := h1 1 (by simp)
  have e2 : s.ρ 2 = n := h1 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv, Function.update_apply]
  · simp only [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv,
      Function.update_apply, e0, e1, e2, h12, hm, nskK2G, nskRho]
    simp
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv,
      Function.update_apply, f1, f2, f3]
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld']
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld']

structure NskK2Ctx (μ : ℕ → ℤ) (r0 : Set ℤ) (u j n : ℕ) : Prop where
  nonneg : ∀ d < j, 0 ≤ μ (u+11+d)
  live : ∀ d < j, ((u+11+d : ℕ) : ℤ) ∈ r0
  le : ∀ d < j, nskRho μ u d ≤ n

theorem nskK2_ok (E : SmEnv) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskK2Ctx μ r0 u j n)
    (hsp : u+11+j ≤ lim.space) (hsB : lim.space ≤ B) (hpw : (n+1)^j ≤ B) (hnB : n+1 ≤ B)
    (i : ℕ) (hi : i < j) (s : SlSt) (hs : NskAccInv [u, j, n] μ r0 (nskK2G μ u j n) i s) :
    smOk E lim P d B h2q3nskK2Body s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = u := h1 0 (by simp)
  have e1 : s.ρ 1 = j := h1 1 (by simp)
  have e2 : s.ρ 2 = n := h1 2 (by simp)
  have hlt := nskK2_lt μ u j n hc.le i hi.le
  have hlt1 := nskK2_lt μ u j n hc.le (i+1) hi
  have hrho := hc.le (j-i-1) (by omega)
  have lv := hc.live (j-i-1) (by omega)
  have nn := hc.nonneg (j-i-1) (by omega)
  have hpe : (n+1)^(i+1) ≤ (n+1)^j := Nat.pow_le_pow_right (by omega) hi
  simp only [nskAcc] at hlt1
  simp only [h2q3nskK2Body, smOk, Sm.ok, Sm.step_set', Sm.step_ld', slRok, slEv,
    Function.update_apply, e0, e1, e2, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at lv
  have e3 : u+11+(j-i-1) < lim.space := by omega
  simp only [nskK2G, nskRho] at hlt1 hrho
  and_intros <;> first | omega | exact lv | exact nn

theorem nskK2_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskK2) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskK2Ctx μ r0 u j n)
    (hsp : u+11+j ≤ lim.space) (hsB : lim.space ≤ B) (hpw : (n+1)^j ≤ B) (hnB : n+1 ≤ B)
    (hjB : j+1 ≤ B) (hjw : (j : ℤ) ≤ lim.word) :
    IMeets lim P p d [(u : ℤ),(j : ℤ),(n : ℤ)] μ r0 (80*j+30)
      fun ret μ' r' => ret = ((nskK2Val μ u j n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have := nskAcc_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 1) (body := h2q3nskK2Body)
    (vals := [u, j, n]) (μ := μ) (r0 := r0) (g := nskK2G μ u j n) (n := j) (cb := 40) hB hp
    (by simp) (by simp) (by simp) hjB hjw (by simp [h2q3nskK2Body, Sm.dest])
    (fun i _ s hs => nskK2_run E i s hs)
    (fun i hi s hs => nskK2_ok E hc hsp hsB hpw hnB i hi s hs)
    (fun s => by simp [h2q3nskK2Body, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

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
# H2 / Q3, owners select S4 `utest`: the clamped load `ldc` and the clamped copy `cp`

`ldc(a, big)` returns `mem[a]` if it is non-negative and `big` otherwise (the shell cells of the
unit query data may hold any integer for a site in no shell). `cp(src, dst, n, big)` copies `n`
cells through it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskLdc : Stmt :=
  .set 2 (M (v 0)) ;; .ite (v 2 <' k 0) (.set 0 (v 1)) (.set 0 (v 2))

/-- The clamped value. -/
def nskClamp (z : ℤ) (big : ℕ) : ℕ := if z < 0 then big else z.toNat

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem nskLdc_imeets {p : ℕ} (hp : P[p]? = some h2q3nskLdc) (hS : Std lim) {a big : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : a < lim.space) (hl : (a : ℤ) ∈ r0) (hbig : (big : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(big : ℤ)] μ r0 20
      fun ret μ' r' => ret = ((nskClamp (μ a) big : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold h2q3nskLdc
  have hv0 : IPR lim (⟨frame [(a : ℤ),(big : ℤ)], μ⟩ : State) r0 (v 0) (a : ℤ) :=
    IPR.var (by simp [frame])
  have hld : IPR lim (⟨frame [(a : ℤ),(big : ℤ)], μ⟩ : State) r0 (M (v 0)) (μ a) :=
    IPR.load hv0 ha rfl hl
  refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s2 sl sm => ?_
  have hm : σ2.mem = μ := sm
  have hc0 : (0 : ℤ) ≤ lim.word := by omega
  have hcond : ICR lim σ2 r0 (v 2 <' k 0) (μ a < 0) :=
    ICR.lt (IPR.var s2) (by simpa using IPR.const (lim := lim) (σ := σ2) (r := r0) (n := 0) hc0)
  refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · refine IEnds.setL (IPR.var (by rw [sl 1 (by omega)])) (by simp [Expr.cost])
      fun σ3 s3 sl3 sm3 => ?_
    refine ⟨?_, sm3.trans hm, Set.Subset.rfl⟩
    rw [s3]; simp [nskClamp, ht]
  · refine IEnds.setL (IPR.var s2) (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨?_, sm3.trans hm, Set.Subset.rfl⟩
    rw [s3]; simp only [nskClamp, if_neg ht]; omega

end

/-! ## The clamped copy -/

def h2q3nskCpBody (pl : ℕ) : List Sm :=
  [.call pl [v 0 +' v 4, v 3] 5, .st (v 1 +' v 4) (v 5)]
def h2q3nskCp (pl : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 4 (v 2) (smStmt (h2q3nskCpBody pl)) ;; smStmt [])

def nskECp (pl : ℕ) : SmEnv where
  O := fun p args μ => if p = pl then nskClamp (μ (args.getD 0 0)) (args.getD 1 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ _ => 20

def nskCpMem (μ : ℕ → ℤ) (src dst big j : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+j then ((nskClamp (μ (src+(z-dst))) big : ℕ) : ℤ) else μ z

structure NskCpCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (src dst n : ℕ) : Prop where
  live : ∀ i < n, ((src+i : ℕ) : ℤ) ∈ r0
  disj : src+n ≤ dst ∨ dst+n ≤ src

def NskCpInv (src dst n big : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = src ∧ s.ρ 1 = dst ∧ s.ρ 2 = n ∧ s.ρ 3 = big ∧ s.ρ 4 = j ∧
    s.μ = nskCpMem μ src dst big j ∧ r0 ⊆ s.r ∧ m3cells dst j ⊆ s.r

section

variable {lim : Limits} {P : Program} {d B : ℕ} (pl : ℕ)

theorem nskCp_step {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskCpCtx μ r0 src dst n) (j : ℕ) (hj : j < n) (s : SlSt)
    (hs : NskCpInv src dst n big μ r0 j s) :
    NskCpInv src dst n big μ r0 (j+1)
      { smRun (nskECp pl) (h2q3nskCpBody pl) s with
        ρ := Function.update (smRun (nskECp pl) (h2q3nskCpBody pl) s).ρ 4 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, hm, hr, hcl⟩ := hs
  have hmj : s.μ (src+j) = μ (src+j) := by
    rw [hm]; simp only [nskCpMem]; rw [if_neg (by have := hc.disj; omega)]
  simp only [h2q3nskCpBody, smRun, Sm.step_call', Sm.step_st', nskECp, slEv, List.map,
    Function.update_apply, h0, h1, h2, h3, h4, hmj, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, Nat.reduceEqDiff, reduceIte, show (5:ℕ) ≠ 4 by omega, show (5:ℕ) ≠ 0 by omega,
    show (5:ℕ) ≠ 1 by omega, show (5:ℕ) ≠ 2 by omega, show (5:ℕ) ≠ 3 by omega,
    show (4:ℕ) ≠ 0 by omega, show (4:ℕ) ≠ 1 by omega, show (4:ℕ) ≠ 2 by omega,
    show (4:ℕ) ≠ 3 by omega, show (4:ℕ) ≠ 5 by omega, if_true, if_false]
  refine ⟨by simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
    by simp [Function.update_apply, h2], by simp [Function.update_apply, h3], by simp, ?_,
    hr.trans (Set.subset_insert _ _), ?_⟩
  · rw [hm]
    funext z
    simp only [nskCpMem, Function.update_apply]
    by_cases hz : z = dst+j
    · subst hz
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
      simp
    · rw [if_neg hz]
      by_cases hz2 : dst ≤ z ∧ z < dst+j
      · rw [if_pos hz2, if_pos ⟨hz2.1, by omega⟩]
      · rw [if_neg hz2, if_neg (by omega)]
  · intro z hz
    simp only [m3cells, Set.mem_setOf_eq] at hz
    by_cases hz2 : z = ((dst+j : ℕ) : ℤ)
    · rw [hz2]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (hcl ?_)
      simp only [m3cells, Set.mem_setOf_eq]; push_cast at hz hz2 ⊢
      omega

theorem nskCp_pre {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} :
    NskCpInv src dst n big μ r0 0
      (Function.update (smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0)).ρ 4 0 |> fun ρ =>
        { smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0) with ρ := ρ }) := by
  simp only [smRun, m3init, NskCpInv]
  refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
    by simp [Function.update_apply], by simp [Function.update_apply], by simp, ?_,
    Set.Subset.rfl, ?_⟩
  · funext z; simp [nskCpMem]
  · intro z hz; simp [m3cells] at hz; omega

theorem nskCp_iter {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskCpCtx μ r0 src dst n) :
    ∀ j ≤ n, NskCpInv src dst n big μ r0 j
      (smIter (nskECp pl) (h2q3nskCpBody pl) 4 (smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact nskCp_pre pl
  | succ j ih =>
    intro hj
    exact nskCp_step pl hc j (by omega) _ (ih (by omega))

theorem nskCp_bodyok (hpl : P[pl]? = some h2q3nskLdc) (hS : Std lim) {src dst n big : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskCpCtx μ r0 src dst n) (hd : d < lim.depth) (j : ℕ) (hj : j < n)
    (s : SlSt) (hs : NskCpInv src dst n big μ r0 j s) (hsp1 : src+n ≤ lim.space)
    (hsp2 : dst+n ≤ lim.space) (hsB : lim.space ≤ B) (hbig : big ≤ B) (hB : (B : ℤ) ≤ lim.word) :
    smOk (nskECp pl) lim P d B (h2q3nskCpBody pl) s := by
  obtain ⟨h0, h1, h2, h3, h4, hm, hr, hcl⟩ := hs
  have hmj : s.μ (src+j) = μ (src+j) := by
    rw [hm]; simp only [nskCpMem]; rw [if_neg (by have := hc.disj; omega)]
  simp only [h2q3nskCpBody, smOk, Sm.ok, Sm.step_call', nskECp, slRok, slEv, List.map,
    Function.update_apply, h0, h1, h2, h3, h4, hmj, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨⟨⟨trivial, trivial, by omega⟩, hd, Set.Subset.rfl, fun r1 hr1 => ?_⟩,
    ⟨trivial, trivial, by omega⟩, trivial, by omega⟩
  have hl : (((src+j : ℕ)) : ℤ) ∈ r1 := hr1 (hr (hc.live j hj))
  refine (nskLdc_imeets (d := d+1) hpl hS (a := src+j) (big := big) (μ := s.μ) (r0 := r1)
    (by omega) hl (by omega)).mono le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨?_, h2, hr1.trans h3⟩
  rw [h1, hmj]

theorem nskCp_cost (s0 : SlSt) (n : ℕ) :
    m3cost (nskECp pl) [] (h2q3nskCpBody pl) [] 4 (v 2) n s0 ≤ 70*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3nskCpBody, nskECp, Finset.sum_const]
  omega

theorem nskCp_imeets {p : ℕ} (hp : P[p]? = some (h2q3nskCp pl)) (hpl : P[pl]? = some h2q3nskLdc)
    (hS : Std lim) {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskCpCtx μ r0 src dst n)
    (hd : d < lim.depth) (hsp1 : src+n ≤ lim.space) (hsp2 : dst+n ≤ lim.space)
    (hbig : (big : ℤ) ≤ lim.word) :
    IMeets lim P p d [(src : ℤ),(dst : ℤ),(n : ℤ),(big : ℤ)] μ r0 (70*n+10)
      fun ret μ' r' => ret = (src : ℤ) ∧ μ' = nskCpMem μ src dst big n ∧ r0 ⊆ r' ∧
        m3cells dst n ⊆ r' := by
  have hit := nskCp_iter pl (big := big) hc
  have hw := hS.const_le
  have hsw := hS.space_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have hbB : big ≤ lim.word.toNat := by omega
  have hnB : (n : ℤ) ≤ lim.word := by omega
  refine (m3proc3_imeets (d := d) (B := lim.word.toNat) (nskECp pl) hBw [] [] (h2q3nskCpBody pl) 4
    (v 2) n [src, dst, n, big] μ r0 hp ?_ ?_ ?_ ?_ ?_ hnB).mono (nskCp_cost pl _ n) ?_
  · trivial
  · simp [h2q3nskCpBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, -⟩ := hit j hj
    simp [slRok, slEv, h2]
  · intro j hj
    exact nskCp_bodyok pl hpl hS hc hd j hj _ (hit j hj.le) hsp1 hsp2 hsB hbB hBw
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4', hm, hr, hcl⟩ := hit n le_rfl
    simp only [m3fin, smRun] at h1 h2 h3
    have hm' : (smIter (nskECp pl) (h2q3nskCpBody pl) 4 (m3init [src, dst, n, big] μ r0) n).μ =
        nskCpMem μ src dst big n := hm
    rw [hm'] at h2
    refine ⟨by rw [h1]; exact_mod_cast h0, h2, hr.trans h3, hcl.trans h3⟩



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
# H2 / Q3, owners select S4 `utest`: the digit decoder `dec`

`dec(code, n, out, 0, ptab)`: `mem[out+i] := (code / 5^i) % 5` for `i < n`, from the power table
`mem[ptab+j] = 5^j`. Marg's segment A (the greedy digit) followed by a store.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskDecPre : List Sm := [.set 6 (v 0)]
def h2q3nskDecBody : List Sm :=
  h2q3m3DecSegA ++ [.st ((v 2 +' v 1) -' (v 5 +' k 1)) (v 10), .set 6 (v 6 -' (v 10 *' v 9))]
def h2q3nskDecPost : List Sm := [.set 0 (v 6)]
def h2q3nskDec : Stmt :=
  smStmt h2q3nskDecPre ;; (Stmt.for 5 (v 1) (smStmt h2q3nskDecBody) ;; smStmt h2q3nskDecPost)

theorem h2q3nsk_dig_eq (r pw : ℕ) (hpw : 0 < pw) (hr : r < 5*pw) : h2q3m3dig r pw = r/pw := by
  have h1 := Nat.div_add_mod r pw
  have h2 : r/pw < 5 := Nat.div_lt_of_lt_mul (by omega)
  have h3 := Nat.mod_lt r hpw
  generalize r % pw = m at h1 h3
  generalize r/pw = c at h1 h2 ⊢
  unfold h2q3m3dig
  interval_cases c <;> split_ifs <;> omega

/-- The memory after `t` steps. -/
def nskDecMem (μ : ℕ → ℤ) (code out n t : ℕ) : ℕ → ℤ := fun z =>
  if out+n-t ≤ z ∧ z < out+n then (((code/5^(z-out))%5 : ℕ) : ℤ) else μ z

structure NskDecCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (code n out ptab : ℕ) : Prop where
  code_lt : code < 5^n
  pow_ : ∀ j < n, μ (ptab+j) = ((5^j : ℕ) : ℤ)
  live_pow : ∀ j < n, ((ptab+j : ℕ) : ℤ) ∈ r0
  disj : ptab+n ≤ out ∨ out+n ≤ ptab

def NskDecInv (code n out ptab : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = code ∧ s.ρ 1 = n ∧ s.ρ 2 = out ∧ s.ρ 4 = ptab ∧ s.ρ 5 = t ∧ s.ρ 6 = code % 5^(n-t) ∧
    s.μ = nskDecMem μ code out n t ∧ r0 ⊆ s.r ∧ m3cells (out+n-t) t ⊆ s.r

section

variable (E : SmEnv)

theorem nskDec_pre {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} :
    let s1 := smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)
    s1.ρ 0 = code ∧ s1.ρ 1 = n ∧ s1.ρ 2 = out ∧ s1.ρ 4 = ptab ∧ s1.ρ 5 = 0 ∧ s1.ρ 6 = code ∧
      s1.μ = μ ∧ s1.r = r0 := by
  intro s1
  simp [s1, smRun, h2q3nskDecPre, Sm.step_set', m3init, slEv, Function.update_apply]

theorem nskDec_mem_pow {μ : ℕ → ℤ} {r0 : Set ℤ} {code n out ptab : ℕ}
    (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) :
    nskDecMem μ code out n t (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ) := by
  have := hc.pow_ (n-1-t) (by omega)
  rw [show ptab+n-(t+1) = ptab+(n-1-t) by omega]
  simp only [nskDecMem]
  rw [if_neg (by have := hc.disj; omega)]
  exact this

theorem nskDec_step {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) (s : SlSt)
    (hs : NskDecInv code n out ptab μ r0 t s) :
    NskDecInv code n out ptab μ r0 (t+1)
      { smRun E h2q3nskDecBody s with
        ρ := Function.update (smRun E h2q3nskDecBody s).ρ 5 (t+1) } := by
  obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hs
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, nskDec_mem_pow hc t ht]; exact Int.toNat_natCast _
  have hk : 5^(n-t) = 5*5^(n-1-t) := by
    rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
  have hp0 : 0 < 5^(n-1-t) := by positivity
  have hrl : code % 5^(n-t) < 5*5^(n-1-t) := by
    rw [← hk]; exact Nat.mod_lt _ (by positivity)
  have hdig : h2q3m3dig (code % 5^(n-t)) (5^(n-1-t)) = (code/5^(n-1-t)) % 5 := by
    rw [h2q3nsk_dig_eq _ _ hp0 hrl, hk, Nat.mod_mul_left_div_self]
  have hrest : code % 5^(n-t) - h2q3m3dig (code % 5^(n-t)) (5^(n-1-t)) * 5^(n-1-t) =
      code % 5^(n-(t+1)) := by
    rw [h2q3nsk_dig_eq _ _ hp0 hrl]
    have : n-(t+1) = n-1-t := by omega
    rw [this, hk]
    have e1 := Nat.div_add_mod (code % (5*5^(n-1-t))) (5^(n-1-t))
    have e2 : code % (5*5^(n-1-t)) % 5^(n-1-t) = code % 5^(n-1-t) := Nat.mod_mul_left_mod _ _ _
    rw [mul_comm (code % (5*5^(n-1-t)) / 5^(n-1-t))]
    omega
  simp only [h2q3nskDecBody, smRun_append]
  rw [m3dec_segA E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht, hpw]
  rw [hdig] at hrest ⊢
  simp only [smRun, Sm.step_st', Sm.step_set', slEv, Function.update_apply, h1, h2, h5, h6,
    Nat.reduceEqDiff, reduceIte, show (9:ℕ) ≠ 6 by omega, show (10:ℕ) ≠ 6 by omega,
    show (9:ℕ) ≠ 10 by omega, show (10:ℕ) ≠ 9 by omega, if_false, if_true,
    show (5:ℕ) ≠ 9 by omega, show (5:ℕ) ≠ 10 by omega, show (2:ℕ) ≠ 9 by omega,
    show (1:ℕ) ≠ 9 by omega, show (2:ℕ) ≠ 10 by omega, show (1:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 6 by omega]
  have hnt : out+n-t-1 = out+n-(t+1) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0, Function.update_apply]
  · simp [h1, Function.update_apply]
  · simp [h2, Function.update_apply]
  · simp [h4, Function.update_apply]
  · simp [Function.update_apply]
  · simp only [Function.update_apply]
    simp
    rw [← hrest]
  · rw [hm]
    funext z
    simp only [nskDecMem, Function.update_apply]
    by_cases hz : z = out+n-(t+1)
    · subst hz
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
      congr 2
      rw [show out+n-(t+1)-out = n-1-t by omega]
    · rw [if_neg hz]
      by_cases hz2 : out+n-t ≤ z ∧ z < out+n
      · rw [if_pos hz2, if_pos ⟨by omega, hz2.2⟩]
      · rw [if_neg hz2, if_neg (by omega)]
  · exact hr.trans (by intro z hz; simp only [Set.mem_insert_iff]; right; exact hz)
  · intro z hz
    simp only [m3cells, Set.mem_setOf_eq] at hz
    by_cases hz2 : z = ((out+n-(t+1) : ℕ) : ℤ)
    · rw [hz2]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (hcl ?_)
      simp only [m3cells, Set.mem_setOf_eq]; push_cast at hz hz2 ⊢
      omega

theorem nskDec_iter {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskDecCtx μ r0 code n out ptab) :
    ∀ t ≤ n, NskDecInv code n out ptab μ r0 t
      (smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) t) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨p0, p1, p2, p4, p5, p6, pm, pr⟩ := nskDec_pre E (code := code) (n := n) (out := out)
      (ptab := ptab) (μ := μ) (r0 := r0)
    simp only [smIter, NskDecInv]
    generalize smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0) = s1 at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, p0]
    · simp [Function.update_apply, p1]
    · simp [Function.update_apply, p2]
    · simp [Function.update_apply, p4]
    · simp
    · simp [Function.update_apply, p6, Nat.mod_eq_of_lt hc.code_lt]
    · rw [pm]; funext z; simp [nskDecMem]
    · exact pr ▸ Set.Subset.rfl
    · intro z hz; simp [m3cells] at hz; omega
  | succ t ih =>
    intro ht
    exact nskDec_step E hc t (by omega) _ (ih (by omega))

theorem nskDec_bodyok {lim : Limits} {P : Program} {d B : ℕ} {code n out ptab : ℕ} {μ : ℕ → ℤ}
    {r0 : Set ℤ} (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) (s : SlSt)
    (hs : NskDecInv code n out ptab μ r0 t s) (hsp1 : ptab+n ≤ lim.space)
    (hsp2 : out+n ≤ lim.space) (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) :
    smOk E lim P d B h2q3nskDecBody s := by
  obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hs
  have hn5 : 5^(n-t) ≤ 5^n := Nat.pow_le_pow_right (by omega) (by omega)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have hk : 5^(n-t) = 5*5^(n-1-t) := by
    rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, nskDec_mem_pow hc t ht]; exact Int.toNat_natCast _
  have hmemA : s.μ (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ) := by
    rw [hm, nskDec_mem_pow hc t ht]
  have hliveA : ((ptab+n-(t+1) : ℕ) : ℤ) ∈ s.r := by
    apply hr; rw [show ptab+n-(t+1) = ptab+(n-1-t) by omega]; exact hc.live_pow _ (by omega)
  have hrl : code % 5^(n-t) < 5^(n-t) := Nat.mod_lt _ (by positivity)
  have okA := m3dec_okA (P := P) (d := d) E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht hrl hmemA
    hliveA hsp1 hsB hw
  rw [h2q3nskDecBody, smOk_append]
  refine ⟨okA, ?_⟩
  rw [m3dec_segA E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht, hpw]
  have hle := h2q3m3dig_le (code % 5^(n-t)) (5^(n-1-t))
  have hmul := h2q3m3dig_mul (code % 5^(n-t)) (5^(n-1-t))
  have hp0 : 0 < 5^(n-1-t) := by positivity
  have hrB : code % 5^(n-t) < B := by omega
  simp only [smOk, Sm.ok, Sm.step_st', Sm.step_set', slRok, slEv, Function.update_apply, h1, h2, h5, h6,
    show (9:ℕ) ≠ 6 by omega, show (10:ℕ) ≠ 6 by omega, show (9:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 9 by omega, show (5:ℕ) ≠ 10 by omega, show (2:ℕ) ≠ 9 by omega,
    show (1:ℕ) ≠ 9 by omega, show (2:ℕ) ≠ 10 by omega, show (1:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 6 by omega, Nat.reduceEqDiff, reduceIte, ite_true, ite_false, and_true]
  and_intros <;> first | omega | trivial

theorem nskDec_post (s : SlSt) :
    (smRun E h2q3nskDecPost s).ρ 0 = s.ρ 6 ∧ (smRun E h2q3nskDecPost s).μ = s.μ ∧
      (smRun E h2q3nskDecPost s).r = s.r := by
  simp [smRun, h2q3nskDecPost, Sm.step_set', slEv, Function.update_apply]

theorem nskDec_cost (s0 : SlSt) (n : ℕ) :
    m3cost E h2q3nskDecPre h2q3nskDecBody h2q3nskDecPost 5 (v 1) n s0 ≤ 150*n+60 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3nskDecPre, h2q3nskDecBody, h2q3nskDecPost,
    h2q3m3DecSegA, Finset.sum_const]
  omega

theorem nskDec_imeets {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) {p : ℕ}
    (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nskDec)
    {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskDecCtx μ r0 code n out ptab)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : out+n ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(code : ℤ),(n : ℤ),(out : ℤ),0,(ptab : ℤ)] μ r0 (150*n+60)
      fun ret μ' r' => ret = 0 ∧ μ' = nskDecMem μ code out n n ∧ r0 ⊆ r' ∧ m3cells out n ⊆ r' := by
  have hit := nskDec_iter E hc
  obtain ⟨p0, p1, p2, p4, p5, p6, pm, pr⟩ := nskDec_pre E (code := code) (n := n) (out := out)
    (ptab := ptab) (μ := μ) (r0 := r0)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have h5n : 1 ≤ 5^n := Nat.one_le_pow _ _ (by omega)
  refine (m3proc3_imeets (d := d) E hB h2q3nskDecPre h2q3nskDecPost h2q3nskDecBody 5 (v 1) n
    [code, n, out, 0, ptab] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (nskDec_cost E _ n) ?_
  · simp only [smOk, h2q3nskDecPre, Sm.ok, Sm.step_set', slRok, slEv, m3init, and_true]
  · simp [h2q3nskDecBody, h2q3m3DecSegA, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp [slRok, slEv, h1]
  · intro j hj
    exact nskDec_bodyok E hc j hj _ (hit j hj.le) hsp1 hsp2 hsB hw
  · obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hit n le_rfl
    generalize smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) n = s at *
    simp only [smOk, h2q3nskDecPost, Sm.ok, Sm.step_set', slRok, slEv, h6, and_true]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h4', h5', h6', hm, hr, hcl⟩ := hit n le_rfl
    obtain ⟨q1, q2, q3⟩ := nskDec_post E (smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) n)
    simp only [m3fin] at h1 h2 h3
    rw [q1, h6'] at h1
    rw [q2, hm] at h2
    rw [q3] at h3
    refine ⟨?_, h2, hr.trans h3, ?_⟩
    · rw [h1, Nat.sub_self]; simp
    · intro z hz
      apply h3; apply hcl
      simp only [m3cells, Set.mem_setOf_eq] at hz ⊢
      rw [show out+n-n = out by omega]; exact hz

theorem nskDecMem_out (μ : ℕ → ℤ) (code out n z : ℕ) (hz : z < out ∨ out+n ≤ z) :
    nskDecMem μ code out n n z = μ z := by
  simp only [nskDecMem]; rw [if_neg (by omega)]

theorem nskDecMem_in (μ : ℕ → ℤ) (code out n i : ℕ) (hi : i < n) :
    nskDecMem μ code out n n (out+i) = (((code/5^i)%5 : ℕ) : ℤ) := by
  simp only [nskDecMem]; rw [if_pos ⟨by omega, by omega⟩]; simp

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
# H2 / Q3, owners select S4 `utest`: the main body and its call environment

Library (offsets from the entry `b`): `0` main, `1` pow, `2` ldc, `3` cp, `4` dec, `5` cnt,
`6` chk, `7` bad, `8` cz, `9` k2.

Registers of main: `0 u, 1 qa, 2 sl, 3 len, 4 ω, 5 kp, 6 ws`; `7 n, 8 h, 9 L+1, 10 j`;
`11 ptab, 12 sc, 13 kl, 14 od`; `15 kcode, 16 k2code`; checks `17 bad, 18 cz, 19 k2, 20 chk`;
`21` result; sample loop `22 t, 23 code, 24 bad, 25 chk, 26 el, 27 act, 28 eq, 29 found, 30 hit`;
`31` scratch for call results.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainPre (b : ℕ) : List Sm :=
  [.ld 7 (v 0), .ld 8 (v 0 +' k 1), .ld 9 (v 0 +' k 2), .set 9 (v 9 +' k 1), .ld 10 (v 0 +' k 3),
   .set 11 (v 6), .set 12 ((v 6 +' v 7) +' k 1), .set 13 ((v 12 +' v 7) +' k 1),
   .set 14 ((v 13 +' v 7) +' k 1),
   .call (b+1) [v 11, v 7] 31, .call (b+3) [v 1 +' v 7, v 12, v 7, v 9] 31,
   .ld 15 (v 5), .ld 16 (v 5 +' k 1),
   .call (b+4) [v 15, v 7, v 13, k 0, v 11] 31,
   .call (b+7) [v 12, v 1, v 13, v 10, v 7] 17, .call (b+8) [v 1, v 7] 18,
   .call (b+9) [v 0, v 10, v 7] 19,
   .call (b+6) [v 12, v 13, v 13, k 0, v 0 +' k 11, v 10, v 9, v 7] 20,
   .set 29 (k 0), .set 30 (k 0)]

def h2q3nskMainBody (b : ℕ) : List Sm :=
  [.ld 23 (v 2 +' v 22), .call (b+4) [v 23, v 7, v 14, k 0, v 11] 31,
   .call (b+7) [v 12, v 13, v 14, v 10, v 7] 24,
   .call (b+6) [v 12, v 14, v 13, k 1, (v 0 +' k 11) +' v 9, v 10, v 9, v 7] 25,
   .set 26 (k 0), .cset (.eq (v 24) (k 0)) 26 (k 1), .cset (.lt (k 0) (v 25)) 26 (k 0),
   .set 27 (v 26), .cset (.lt (k 0) (v 29)) 27 (k 0), .set 29 (v 29 +' v 27),
   .set 28 (k 0), .cset (.eq (v 23) (v 4)) 28 (k 1), .set 30 (v 30 +' (v 27 *' v 28))]

def h2q3nskMainPost : List Sm :=
  [.set 21 (k 1), .cset (.lt (k 0) (v 17)) 21 (k 0), .cset (.lt (v 18) (v 8)) 21 (k 0),
   .cset (.lt (v 8) (v 18)) 21 (k 0), .cset (.lt (v 19) (v 16)) 21 (k 0),
   .cset (.lt (v 16) (v 19)) 21 (k 0), .cset (.lt (k 0) (v 20)) 21 (k 0),
   .cset (.lt (v 30) (k 1)) 21 (k 0), .cset (.lt (k 1) (v 30)) 21 (k 0), .set 0 (v 21)]

def h2q3nskMain (b : ℕ) : Stmt :=
  smStmt (h2q3nskMainPre b) ;; (Stmt.for 22 (v 3) (smStmt (h2q3nskMainBody b)) ;;
    smStmt h2q3nskMainPost)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the call environment of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def nskEMain (b : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = b+1 then args.getD 0 0
    else if p = b+3 then args.getD 0 0
    else if p = b+4 then 0
    else if p = b+7 then nskCnt (nskBadFlag μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
      (args.getD 3 0)) (args.getD 4 0)
    else if p = b+8 then nskCnt (nskCzFlag μ (args.getD 0 0)) (args.getD 1 0)
    else if p = b+9 then nskK2Val μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
    else if p = b+6 then nskAcc (nskChkG μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
      (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 7 0)) (args.getD 6 0)
    else 0
  Mf := fun p args μ =>
    if p = b+1 then m3powMem μ (args.getD 0 0) (args.getD 1 0)
    else if p = b+3 then nskCpMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 3 0) (args.getD 2 0)
    else if p = b+4 then nskDecMem μ (args.getD 0 0) (args.getD 2 0) (args.getD 1 0) (args.getD 1 0)
    else μ
  Rf := fun p args r =>
    if p = b+1 then r ∪ m3cells (args.getD 0 0) (args.getD 1 0 + 1)
    else if p = b+3 then r ∪ m3cells (args.getD 1 0) (args.getD 2 0)
    else if p = b+4 then r ∪ m3cells (args.getD 2 0) (args.getD 1 0)
    else r
  Tc := fun p args =>
    if p = b+1 then 22*(args.getD 1 0)+9
    else if p = b+3 then 70*(args.getD 2 0)+10
    else if p = b+4 then 150*(args.getD 1 0)+60
    else if p = b+7 then 100*(args.getD 4 0)+30
    else if p = b+8 then 60*(args.getD 1 0)+30
    else if p = b+9 then 80*(args.getD 1 0)+30
    else if p = b+6 then (80*(args.getD 7 0)+104)*(args.getD 6 0)+30
    else 0

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the pure values computed by `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The natural parameters of `main`: arguments and context words. -/
structure NskP where
  u : ℕ
  qa : ℕ
  sl : ℕ
  len : ℕ
  ωc : ℕ
  kp : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L1 : ℕ
  j : ℕ

namespace NskP

variable (a : NskP)

def sc : ℕ := a.ws+a.n+1
def kl : ℕ := a.ws+a.n+1+a.n+1
def od : ℕ := a.ws+a.n+1+a.n+1+a.n+1

theorem sc_eq : a.sc = a.ws+a.n+1 := rfl
theorem kl_eq : a.kl = a.ws+2*a.n+2 := by simp only [kl]; omega
theorem od_eq : a.od = a.ws+3*a.n+3 := by simp only [od]; omega

/-- The memory after the table and the copy. -/
def mem2 (μ : ℕ → ℤ) : ℕ → ℤ := nskCpMem (m3powMem μ a.ws a.n) (a.qa+a.n) a.sc a.L1 a.n

/-- The memory after the three writes of the preamble. -/
def mem3 (μ : ℕ → ℤ) : ℕ → ℤ := nskDecMem (a.mem2 μ) (μ a.kp).toNat a.kl a.n a.n

def cz (μ : ℕ → ℤ) : ℕ := nskCnt (nskCzFlag (a.mem3 μ) a.qa) a.n
def bad1 (μ : ℕ → ℤ) : ℕ := nskCnt (nskBadFlag (a.mem3 μ) a.sc a.qa a.kl a.j) a.n
def k2v (μ : ℕ → ℤ) : ℕ := nskK2Val (a.mem3 μ) a.u a.j a.n
def chk1 (μ : ℕ → ℤ) : ℕ := nskAcc (nskChkG (a.mem3 μ) a.sc a.kl a.kl 0 (a.u+11) a.j a.n) a.L1

/-- Eligibility of the sample word with code `c` (after decoding it into `od`). -/
def el (μ : ℕ → ℤ) (c : ℕ) : Prop :=
  nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) c a.od a.n a.n) a.sc a.kl a.od a.j) a.n = 0 ∧
  nskAcc (nskChkG (nskDecMem (a.mem3 μ) c a.od a.n a.n) a.sc a.od a.kl 1 (a.u+11+a.L1) a.j a.n)
    a.L1 = 0

open Classical in
/-- The loop state `(found, hit)` after `t` samples. -/
def loop (μ : ℕ → ℤ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t+1 =>
    let c := (a.mem3 μ (a.sl+t)).toNat
    let act := if a.el μ c ∧ (loop μ t).1 = 0 then 1 else 0
    ((loop μ t).1+act, (loop μ t).2+act*(if c = a.ωc then 1 else 0))

open Classical in
def res (μ : ℕ → ℤ) : ℕ :=
  if a.bad1 μ = 0 ∧ a.cz μ = a.h ∧ a.k2v μ = (a.mem3 μ (a.kp+1)).toNat ∧ a.chk1 μ = 0 ∧
    (a.loop μ a.len).2 = 1 then 1 else 0

end NskP

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the machine hypotheses and the memory after the preamble
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The machine-level hypotheses of `main`. -/
structure NskMC (lim : Limits) (B : ℕ) (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  hS : Std lim
  hB : (B : ℤ) ≤ lim.word
  hsB : lim.space ≤ B
  hw5 : 5^(a.n+1) ≤ B
  hk2 : (a.n+1)^a.j ≤ B
  hLB : a.L1+1 ≤ B
  c_n : μ a.u = (a.n : ℤ)
  c_h : μ (a.u+1) = (a.h : ℤ)
  c_L : μ (a.u+2) + 1 = (a.L1 : ℤ)
  c_Lnn : 0 ≤ μ (a.u+2)
  c_j : μ (a.u+3) = (a.j : ℤ)
  c_live : ∀ i < 4, ((a.u+i : ℕ) : ℤ) ∈ r0
  rho : NskArr μ r0 (a.u+11) a.L1
  wA : NskArr μ r0 (a.u+11+a.L1) a.L1
  rho_le : ∀ d < a.j, nskRho μ a.u d ≤ a.n
  q : NskArr μ r0 a.qa a.n
  shl : ∀ i < a.n, ((a.qa+a.n+i : ℕ) : ℤ) ∈ r0
  smp : NskArr μ r0 a.sl a.len
  smp_lt : ∀ t < a.len, (μ (a.sl+t)).toNat < 5^a.n
  kpa : NskArr μ r0 a.kp 2
  kc_lt : (μ a.kp).toNat < 5^a.n
  jL : a.j < a.L1
  d1 : a.u+11+2*a.L1 ≤ a.ws
  d2 : a.qa+2*a.n ≤ a.ws
  d3 : a.sl+a.len ≤ a.ws
  d4 : a.kp+2 ≤ a.ws
  sp : a.ws+4*a.n+3 ≤ lim.space
  nB : a.n+1 ≤ B

namespace NskP

variable (a : NskP) (μ : ℕ → ℤ)

theorem mem3_dec (z : ℕ) (h : a.kl ≤ z ∧ z < a.kl+a.n) :
    a.mem3 μ z = ((((μ a.kp).toNat / 5^(z-a.kl)) % 5 : ℕ) : ℤ) := by
  have h1 : a.kl+a.n-a.n ≤ z ∧ z < a.kl+a.n := ⟨by omega, h.2⟩
  simp only [mem3, nskDecMem, if_pos h1]

theorem mem3_ndec (z : ℕ) (h : ¬ (a.kl ≤ z ∧ z < a.kl+a.n)) :
    a.mem3 μ z = a.mem2 μ z := by
  have h1 : ¬ (a.kl+a.n-a.n ≤ z ∧ z < a.kl+a.n) := by omega
  simp only [mem3, nskDecMem, if_neg h1]

theorem mem3_lo (z : ℕ) (hz : z < a.ws) : a.mem3 μ z = μ z := by
  have h1 : ¬ (a.kl ≤ z ∧ z < a.kl+a.n) := by simp only [kl]; omega
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc]; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ z h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem3_pow (i : ℕ) (hi : i ≤ a.n) : a.mem3 μ (a.ws+i) = ((5^i : ℕ) : ℤ) := by
  have h1 : ¬ (a.kl ≤ a.ws+i ∧ a.ws+i < a.kl+a.n) := by simp only [kl]; omega
  have h2 : ¬ (a.sc ≤ a.ws+i ∧ a.ws+i < a.sc+a.n) := by simp only [sc]; omega
  have h3 : (a.ws ≤ a.ws+i ∧ a.ws+i ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ _ h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_pos h3, Nat.add_sub_cancel_left]

theorem mem3_sc (i : ℕ) (hi : i < a.n) (hq : a.qa+a.n+i < a.ws) :
    a.mem3 μ (a.sc+i) = ((nskClamp (μ (a.qa+a.n+i)) a.L1 : ℕ) : ℤ) := by
  have h1 : ¬ (a.kl ≤ a.sc+i ∧ a.sc+i < a.kl+a.n) := by simp only [kl, sc]; omega
  have h2 : (a.sc ≤ a.sc+i ∧ a.sc+i < a.sc+a.n) := by omega
  have h3 : ¬ (a.ws ≤ a.qa+a.n+i ∧ a.qa+a.n+i ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ _ h1]
  simp only [mem2, nskCpMem, m3powMem, if_pos h2, Nat.add_sub_cancel_left, if_neg h3]

theorem mem3_kl (i : ℕ) (hi : i < a.n) :
    a.mem3 μ (a.kl+i) = ((((μ a.kp).toNat / 5^i) % 5 : ℕ) : ℤ) := by
  rw [mem3_dec a μ _ ⟨by omega, by omega⟩]; simp

theorem mem3_hi (z : ℕ) (hz : a.od ≤ z) : a.mem3 μ z = μ z := by
  have h1 : ¬ (a.kl ≤ z ∧ z < a.kl+a.n) := by simp only [kl, od] at *; omega
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc, od] at *; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by simp only [od] at *; omega
  rw [mem3_ndec a μ z h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem3_ext (z : ℕ) (hz : a.od ≤ z ∨ z < a.ws) : a.mem3 μ z = μ z := by
  rcases hz with h | h
  · exact a.mem3_hi μ z h
  · exact a.mem3_lo μ z h

theorem mem2_lo (z : ℕ) (hz : z < a.ws) : a.mem2 μ z = μ z := by
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc]; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by omega
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem2_pow (i : ℕ) (hi : i ≤ a.n) : a.mem2 μ (a.ws+i) = ((5^i : ℕ) : ℤ) := by
  have h2 : ¬ (a.sc ≤ a.ws+i ∧ a.ws+i < a.sc+a.n) := by simp only [sc]; omega
  have h3 : (a.ws ≤ a.ws+i ∧ a.ws+i ≤ a.ws+a.n) := by omega
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_pos h3, Nat.add_sub_cancel_left]

end NskP

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, register setup and the first calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The registers `0..14` of `main` after the setup. -/
def NskR1 (a : NskP) (s : SlSt) : Prop :=
  s.ρ 0 = a.u ∧ s.ρ 1 = a.qa ∧ s.ρ 2 = a.sl ∧ s.ρ 3 = a.len ∧ s.ρ 4 = a.ωc ∧ s.ρ 5 = a.kp ∧
  s.ρ 6 = a.ws ∧ s.ρ 7 = a.n ∧ s.ρ 8 = a.h ∧ s.ρ 9 = a.L1 ∧ s.ρ 10 = a.j ∧ s.ρ 11 = a.ws ∧
  s.ρ 12 = a.sc ∧ s.ρ 13 = a.kl ∧ s.ρ 14 = a.od

/-- The setup block. -/
def h2q3nskMainSetup : List Sm :=
  [.ld 7 (v 0), .ld 8 (v 0 +' k 1), .ld 9 (v 0 +' k 2), .set 9 (v 9 +' k 1), .ld 10 (v 0 +' k 3),
   .set 11 (v 6), .set 12 ((v 6 +' v 7) +' k 1), .set 13 ((v 12 +' v 7) +' k 1),
   .set 14 ((v 13 +' v 7) +' k 1)]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskSetup (hc : NskMC lim B a μ r0) :
    smOk E lim P d B h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0) ∧
    NskR1 a (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)) ∧
    (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)).μ = μ ∧
    (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)).r = r0 := by
  have hw := hc.hS.const_le
  have hsw := hc.hS.space_le
  have l0 := hc.c_live 0 (by omega)
  have l1 := hc.c_live 1 (by omega)
  have l2 := hc.c_live 2 (by omega)
  have l3 := hc.c_live 3 (by omega)
  have cn := hc.c_n
  have ch := hc.c_h
  have cL := hc.c_L
  have cj := hc.c_j
  have n2 := hc.c_Lnn
  have sp := hc.sp
  have d1 := hc.d1
  have hsB := hc.hsB
  simp only [add_zero] at l0 cn
  simp only [h2q3nskMainSetup, smOk, Sm.ok, Sm.step_set', Sm.step_ld', smRun, slRok, slEv, m3init,
    Function.update_apply, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, NskR1,
    Nat.reduceEqDiff, reduceIte, and_true]
  have tL : (μ (a.u+2)).toNat + 1 = a.L1 := by omega
  have tn : (μ a.u).toNat = a.n := by rw [cn]; simp
  have th : (μ (a.u+1)).toNat = a.h := by rw [ch]; simp
  have tj : (μ (a.u+3)).toNat = a.j := by rw [cj]; simp
  simp only [tn, th, tj, tL, NskP.sc, NskP.kl, NskP.od]
  and_intros <;> first | trivial | omega | (rw [cn]; omega) | (rw [ch]; omega) | (rw [cj]; omega) | assumption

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
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the table, copy and decode calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskb1 (b : ℕ) : (b+1 = b) = False := by simp
theorem nskb2 (b : ℕ) : (b+2 = b) = False := by simp
theorem nskb3 (b : ℕ) : (b+3 = b) = False := by simp
theorem nskb4 (b : ℕ) : (b+4 = b) = False := by simp
theorem nskb5 (b : ℕ) : (b+5 = b) = False := by simp
theorem nskb6 (b : ℕ) : (b+6 = b) = False := by simp
theorem nskb7 (b : ℕ) : (b+7 = b) = False := by simp
theorem nskb8 (b : ℕ) : (b+8 = b) = False := by simp
theorem nskb9 (b : ℕ) : (b+9 = b) = False := by simp

theorem nskc1 (b : ℕ) : (b = b+1) = False := by simp
theorem nskc2 (b : ℕ) : (b = b+2) = False := by simp
theorem nskc3 (b : ℕ) : (b = b+3) = False := by simp

structure NskLib (P : Program) (b : ℕ) : Prop where
  pow : P[b+1]? = some h2q3m3Pow
  ldc : P[b+2]? = some h2q3nskLdc
  cp : P[b+3]? = some (h2q3nskCp (b+2))
  dec : P[b+4]? = some h2q3nskDec
  cnt : P[b+5]? = some h2q3nskCnt
  chk : P[b+6]? = some (h2q3nskChk (b+5))
  bad : P[b+7]? = some h2q3nskBad
  cz : P[b+8]? = some h2q3nskCz
  k2 : P[b+9]? = some h2q3nskK2

/-- The first two calls. -/
def h2q3nskMainCallA (b : ℕ) : List Sm :=
  [.call (b+1) [v 11, v 7] 31, .call (b+3) [v 1 +' v 7, v 12, v 7, v 9] 31]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallA (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallA b) s ∧
    NskR1 a (smRun (nskEMain b) (h2q3nskMainCallA b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallA b) s).μ =
      nskCpMem (m3powMem μ a.ws a.n) (a.qa+a.n) a.sc a.L1 a.n ∧
    (smRun (nskEMain b) (h2q3nskMainCallA b) s).r = (r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n := by
  have sp := hc.sp
  have d2 := hc.d2
  have hsc := a.sc_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hkl := a.kl_eq
  have hod := a.od_eq
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p5' := hc.hw5
  have pn : 5^a.n ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pnn : a.n+1 ≤ 5^(a.n+1) := Nat.lt_pow_self (by norm_num) |>.le
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallA, smOk, Sm.ok, smRun, Sm.step_call', nskEMain, slRok, slEv, List.map,
    Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1]
  refine ⟨⟨trivial, by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩, ⟨trivial, trivial, by omega⟩,
    by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩
  · refine (h2q3m3Pow_imeets (nskEMain b) (B := B) hc.hB hl.pow a.ws a.n μ r1 (by omega)
      (by omega) hsB (by omega) (by omega)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩
  · have hcc : NskCpCtx (m3powMem μ a.ws a.n) r1 (a.qa+a.n) a.sc a.n :=
      ⟨fun i hi => hr1 (Set.subset_union_left (hc.shl i hi)), Or.inl (by simp only [NskP.sc]; omega)⟩
    refine (nskCp_imeets (b+2) hl.cp hl.ldc hS hcc (by omega) (by omega) (by omega)
      (by omega)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩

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
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the key loads and the key decode
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainCallC (b : ℕ) : List Sm :=
  [.ld 15 (v 5), .ld 16 (v 5 +' k 1), .call (b+4) [v 15, v 7, v 13, k 0, v 11] 31]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallC (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (hm : s.μ = a.mem2 μ) (hr : s.r = (r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallC b) s ∧
    NskR1 a (smRun (nskEMain b) (h2q3nskMainCallC b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).ρ 15 = (μ a.kp).toNat ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).ρ 16 = (μ (a.kp+1)).toNat ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).r =
      ((r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) ∪ m3cells a.kl a.n := by
  have sp := hc.sp
  have d4 := hc.d4
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have p5' := hc.hw5
  have pnn : a.n+1 ≤ 5^(a.n+1) := Nat.lt_pow_self (by norm_num) |>.le
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  have m1 : s.μ a.kp = μ a.kp := by rw [hm]; exact a.mem2_lo μ _ (by omega)
  have m2 : s.μ (a.kp+1) = μ (a.kp+1) := by rw [hm]; exact a.mem2_lo μ _ (by omega)
  have k0 := hc.kpa.nonneg 0 (by omega)
  have k1 := hc.kpa.nonneg 1 (by omega)
  have l0 := hc.kpa.live 0 (by omega)
  have l1 := hc.kpa.live 1 (by omega)
  simp only [add_zero] at k0 l0
  have m2' : a.mem2 μ (a.kp+1) = μ (a.kp+1) := a.mem2_lo μ _ (by omega)
  simp only [h2q3nskMainCallC, smOk, Sm.ok, smRun, Sm.step_ld', Sm.step_call', nskEMain, slRok, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1, m1, m2']
  have cw : ∀ i < a.n+1, ((a.ws+i : ℕ) : ℤ) ∈ m3cells a.ws (a.n+1) := by
    intro i hi; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega
  refine ⟨⟨⟨trivial, by omega, Set.mem_union_left _ (Set.mem_union_left _ l0), k0⟩,
    ⟨⟨trivial, by omega, by omega⟩, by omega, Set.mem_union_left _ (Set.mem_union_left _ l1), k1⟩,
    ⟨trivial, trivial, trivial, by omega⟩, by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩, trivial,
    trivial, trivial, rfl⟩
  have hcc : NskDecCtx (a.mem2 μ) r1 (μ a.kp).toNat a.n a.kl a.ws :=
    ⟨hc.kc_lt, fun j hj => a.mem2_pow μ j hj.le,
      fun j hj => hr1 (Set.mem_union_left _ (Set.mem_union_right _ (cw j (by omega)))),
      Or.inl (by omega)⟩
  refine (nskDec_imeets (nskEMain b) hc.hB hl.dec hcc (by omega) (by omega) hsB p5' (by omega)).mono
    le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩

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
# H2 / Q3, owners select S4 `utest`: the arrays of the memory after the preamble
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

namespace NskP

variable {lim : Limits} {B : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The live set after the preamble. -/
def r3 (r0 : Set ℤ) : Set ℤ := ((r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) ∪ m3cells a.kl a.n

theorem mem_cells {x l i : ℕ} (hi : i < l) : ((x+i : ℕ) : ℤ) ∈ m3cells x l := by
  simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega

theorem arr_q (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.qa a.n where
  nonneg := fun i hi => by
    have := hc.d2
    rw [a.mem3_lo μ _ (by omega)]; exact hc.q.nonneg i hi
  live := fun i hi => hr (by
    have := hc.q.live i hi
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ this)))

theorem arr_sc (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.sc a.n where
  nonneg := fun i hi => by
    have := hc.d2
    rw [a.mem3_sc μ i hi (by omega)]; positivity
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_right _ (NskP.mem_cells hi)))

theorem arr_kl (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.kl a.n where
  nonneg := fun i hi => by
    rw [a.mem3_kl μ i hi]; positivity
  live := fun i hi => hr (Set.mem_union_right _ (NskP.mem_cells hi))

theorem arr_rho (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r (a.u+11) a.L1 where
  nonneg := fun i hi => by
    have := hc.d1
    rw [a.mem3_lo μ _ (by omega)]; exact hc.rho.nonneg i hi
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (hc.rho.live i hi))))

theorem arr_w (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r (a.u+11+a.L1) a.L1 where
  nonneg := fun i hi => by
    have := hc.d1
    rw [a.mem3_lo μ _ (by omega)]; exact hc.wA.nonneg i hi
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (hc.wA.live i hi))))

theorem k2ctx (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskK2Ctx (a.mem3 μ) r a.u a.j a.n where
  nonneg := fun d hd => by
    have := hc.d1; have := hc.jL
    rw [a.mem3_lo μ _ (by omega)]; exact hc.rho.nonneg d (by omega)
  live := fun d hd => by
    have := hc.jL
    exact hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (hc.rho.live d (by omega)))))
  le := fun d hd => by
    have := hc.d1; have := hc.jL
    have h := hc.rho_le d hd
    simp only [nskRho] at h ⊢
    rw [a.mem3_lo μ _ (by omega)]; exact h

end NskP

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the four checks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainCallD (b : ℕ) : List Sm :=
  [.call (b+7) [v 12, v 1, v 13, v 10, v 7] 17, .call (b+8) [v 1, v 7] 18,
   .call (b+9) [v 0, v 10, v 7] 19,
   .call (b+6) [v 12, v 13, v 13, k 0, v 0 +' k 11, v 10, v 9, v 7] 20,
   .set 29 (k 0), .set 30 (k 0)]

/-- The registers after the preamble. -/
def NskR3 (a : NskP) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  NskR1 a s ∧ s.ρ 15 = (μ a.kp).toNat ∧ s.ρ 16 = (μ (a.kp+1)).toNat ∧ s.ρ 17 = a.bad1 μ ∧
  s.ρ 18 = a.cz μ ∧ s.ρ 19 = a.k2v μ ∧ s.ρ 20 = a.chk1 μ ∧ s.ρ 29 = 0 ∧ s.ρ 30 = 0

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallD (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (h15 : s.ρ 15 = (μ a.kp).toNat) (h16 : s.ρ 16 = (μ (a.kp+1)).toNat)
    (hm : s.μ = a.mem3 μ) (hr : s.r = a.r3 r0) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallD b) s ∧
    NskR3 a μ (smRun (nskEMain b) (h2q3nskMainCallD b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallD b) s).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainCallD b) s).r = a.r3 r0 := by
  have sp := hc.sp
  have d1 := hc.d1
  have d2 := hc.d2
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hjL := hc.jL
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  have hpk : (1 : ℕ) ≤ a.L1 := by omega
  simp only [h2q3nskMainCallD, smOk, Sm.ok, smRun, Sm.step_set', Sm.step_call', nskEMain, slRok, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1, NskR3]
  have hnw : (a.n : ℤ) ≤ lim.word := by omega
  have hjw : (a.j : ℤ) ≤ lim.word := by omega
  refine ⟨⟨⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩, ⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩,
    ⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩,
    ⟨⟨trivial, trivial, trivial, by omega, trivial, by omega, by omega⟩, by omega, subset_rfl,
      fun r1 hr1 => ?_⟩, by omega, by omega⟩, trivial, h15, h16, rfl, rfl, rfl, rfl⟩
  · refine (nskBadLeaf_imeets (nskEMain b) hc.hB hl.bad (a.arr_sc hc hr1) (a.arr_q hc hr1)
      (a.arr_kl hc hr1) (by rw [hsc]; omega) (by omega) (by omega) hsB hnB hnw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskCz_imeets (nskEMain b) hc.hB hl.cz (a.arr_q hc hr1) (by omega) hsB hnB hnw).mono
      (by omega) ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskK2_imeets (nskEMain b) hc.hB hl.k2 (a.k2ctx hc hr1) (by omega) hsB hc.hk2 hnB
      (by omega) hjw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskChk_imeets (b+5) hl.cnt hl.chk hc.hB (by omega) (a.arr_sc hc hr1) (a.arr_kl hc hr1)
      (a.arr_kl hc hr1) (a.arr_rho hc hr1) (by omega) (by omega) (by omega) (by omega) hsB hnB
      hLB).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩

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
# H2 / Q3, owners select S4 `utest`: the whole preamble of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskPre_eq (b : ℕ) : h2q3nskMainPre b = h2q3nskMainSetup ++ (h2q3nskMainCallA b ++
    (h2q3nskMainCallC b ++ h2q3nskMainCallD b)) := rfl

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The state at the entry of `main`. -/
def nskS0 (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0

theorem nskPre (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) :
    smOk (nskEMain b) lim P d B (h2q3nskMainPre b) (nskS0 a μ r0) ∧
    NskR3 a μ (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) ∧
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)).r = a.r3 r0 := by
  obtain ⟨o1, r1, m1, q1⟩ := nskSetup (P := P) (d := d) (nskEMain b) a hc
  obtain ⟨o2, r2, m2, q2⟩ := nskCallA a hl hc hd _ r1 m1 q1
  obtain ⟨o3, r3, p15, p16, m3, q3⟩ := nskCallC a hl hc hd _ r2 (by rw [m2]; rfl) q2
  obtain ⟨o4, r4, m4, q4⟩ := nskCallD a hl hc hd _ r3 p15 p16 m3 (by rw [q3]; rfl)
  rw [nskPre_eq, smOk_append, smOk_append, smOk_append, smRun_append, smRun_append, smRun_append]
  exact ⟨⟨o1, o2, o3, o4⟩, r4, m4, q4⟩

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
# H2 / Q3, owners select S4 `utest`: one iteration of the sample loop of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The loop invariant at the start of iteration `t`. -/
def NskLI (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (s : SlSt) : Prop :=
  NskR1 a s ∧ s.ρ 15 = (μ a.kp).toNat ∧ s.ρ 16 = (μ (a.kp+1)).toNat ∧ s.ρ 17 = a.bad1 μ ∧
  s.ρ 18 = a.cz μ ∧ s.ρ 19 = a.k2v μ ∧ s.ρ 20 = a.chk1 μ ∧ s.ρ 22 = t ∧
  s.ρ 29 = (a.loop μ t).1 ∧ s.ρ 30 = (a.loop μ t).2 ∧
  (∀ z, (z < a.od ∨ a.od+a.n ≤ z) → s.μ z = a.mem3 μ z) ∧ a.r3 r0 ⊆ s.r ∧
  (0 < t → m3cells a.od a.n ⊆ s.r)

theorem NskArr.congr {f g : ℕ → ℤ} {r : Set ℤ} {x n : ℕ} (h : NskArr g r x n)
    (hfg : ∀ i < n, f (x+i) = g (x+i)) : NskArr f r x n where
  nonneg := fun i hi => by rw [hfg i hi]; exact h.nonneg i hi
  live := h.live

theorem NskArr.dec {μ' : ℕ → ℤ} {r : Set ℤ} {x k c out n : ℕ} (h : NskArr μ' r x k) (hx : x+k ≤ out) :
    NskArr (nskDecMem μ' c out n n) r x k :=
  h.congr fun i hi => nskDecMem_out _ _ _ _ _ (Or.inl (by omega))

theorem NskP.loop_le (a : NskP) (μ : ℕ → ℤ) : ∀ t, (a.loop μ t).2 ≤ (a.loop μ t).1 ∧ (a.loop μ t).1 ≤ 1
  | 0 => by simp [NskP.loop]
  | t+1 => by
    have := NskP.loop_le a μ t
    simp only [NskP.loop]
    split_ifs <;> simp_all <;> omega

theorem nskDec_congr (f g : ℕ → ℤ) (c out n : ℕ) (h : ∀ z, (z < out ∨ out+n ≤ z) → f z = g z) :
    nskDecMem f c out n n = nskDecMem g c out n n := by
  funext z
  simp only [nskDecMem]
  split_ifs with h1
  · rfl
  · exact h z (by omega)

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

set_option maxHeartbeats 1600000 in
theorem nskBody_ok (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (t : ℕ)
    (ht : t < a.len) (s : SlSt) (hs : NskLI a μ r0 t s) :
    smOk (nskEMain b) lim P d B (h2q3nskMainBody b) s := by
  have sp := hc.sp
  have d1 := hc.d1
  have d2 := hc.d2
  have d3 := hc.d3
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hjL := hc.jL
  have p5' := hc.hw5
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have mt : s.μ (a.sl+t) = μ (a.sl+t) := by rw [hm _ (Or.inl (by omega)), a.mem3_lo μ _ (by omega)]
  have hdm : nskDecMem s.μ (μ (a.sl+t)).toNat a.od a.n a.n =
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n := nskDec_congr _ _ _ _ _ hm
  have nn := hc.smp.nonneg t ht
  have lv := hc.smp.live t ht
  simp only [h2q3nskMainBody, smOk, Sm.ok, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, slRok, slEv, Cn.ok, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mt, hdm]
  have hlp := a.loop_le μ t
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnn' : ∀ i < a.n, 0 ≤ nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n (a.od+i) := by
    intro i hi; rw [nskDecMem_in _ _ _ _ _ hi]; positivity
  have outM : ∀ z, z < a.od →
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n z = a.mem3 μ z :=
    fun z hz => nskDecMem_out _ _ _ _ _ (Or.inl hz)
  have hcl : ∀ r1 : Set ℤ, s.r ∪ m3cells a.od a.n ⊆ r1 → m3cells a.od a.n ⊆ r1 :=
    fun r1 h => (Set.subset_union_right).trans h
  have r3s : ∀ r1 : Set ℤ, s.r ⊆ r1 → a.r3 r0 ⊆ r1 := fun r1 h => hr.trans h
  have lvl : ((a.sl+t : ℕ) : ℤ) ∈ s.r :=
    hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ lv)))
  simp only [decide_eq_true_eq] at *
  and_intros
  all_goals first
    | trivial
    | omega
    | exact lvl
    | exact nn
    | (split_ifs <;> omega)
    | skip
  · exact Set.subset_union_left
  · intro r1 hr1
    have cw : ∀ i < a.n+1, ((a.ws+i : ℕ) : ℤ) ∈ r1 := fun i hi => hr1 (hr
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (NskP.mem_cells hi)))))
    have hcc : NskDecCtx s.μ r1 (μ (a.sl+t)).toNat a.n a.od a.ws :=
      ⟨hc.smp_lt t ht, fun j hj => by rw [hm _ (Or.inl (by omega)), a.mem3_pow μ j hj.le],
        fun j hj => cw j (by omega), Or.inl (by omega)⟩
    refine (nskDec_imeets (nskEMain b) hc.hB hl.dec hcc (by omega) (by omega) hsB p5' (by omega)).mono
      le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2.trans hdm, Set.union_subset (hr1.trans h3) h4⟩
  · intro r1 hr1
    have h31 : a.r3 r0 ⊆ r1 := hr.trans (Set.subset_union_left.trans hr1)
    have hy : NskArr (nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n) r1 a.od a.n :=
      ⟨hnn', fun i hi => hcl r1 hr1 (NskP.mem_cells hi)⟩
    have s1 : a.sc+a.n ≤ lim.space := by omega
    have s2 : a.kl+a.n ≤ lim.space := by omega
    have s3 : a.od+a.n ≤ lim.space := by omega
    have hnw : (a.n : ℤ) ≤ lim.word := by omega
    refine (nskBadLeaf_imeets (nskEMain b) hc.hB hl.bad
      ((a.arr_sc hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      ((a.arr_kl hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      hy
      s1 s2 s3 hsB hnB hnw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · intro r1 hr1
    have h31 : a.r3 r0 ⊆ r1 := hr.trans (Set.subset_union_left.trans hr1)
    have hy : NskArr (nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n) r1 a.od a.n :=
      ⟨hnn', fun i hi => hcl r1 hr1 (NskP.mem_cells hi)⟩
    refine (nskChk_imeets (b+5) hl.cnt hl.chk hc.hB (by omega)
      ((a.arr_sc hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      hy
      ((a.arr_kl hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      ((a.arr_w hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      (by omega) (by omega) (by omega) (by omega) hsB hnB hLB).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩

theorem nskBody_run (hc : NskMC lim B a μ r0) (t : ℕ) (ht : t < a.len) (s : SlSt)
    (hs : NskLI a μ r0 t s) :
    NskLI a μ r0 (t+1) { smRun (nskEMain b) (h2q3nskMainBody b) s with
      ρ := Function.update (smRun (nskEMain b) (h2q3nskMainBody b) s).ρ 22 (t+1) } := by
  have d1 := hc.d1
  have d3 := hc.d3
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have mt : s.μ (a.sl+t) = μ (a.sl+t) := by rw [hm _ (Or.inl (by omega)), a.mem3_lo μ _ (by omega)]
  have mt' : a.mem3 μ (a.sl+t) = μ (a.sl+t) := a.mem3_lo μ _ (by omega)
  have hdm : nskDecMem s.μ (μ (a.sl+t)).toNat a.od a.n a.n =
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n := nskDec_congr _ _ _ _ _ hm
  simp only [h2q3nskMainBody, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, slEv, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    mt, hdm, NskLI, NskR1, NskP.loop, mt', NskP.el]
  refine ⟨by and_intros <;> trivial, e15, e16, e17, e18, e19, e20, trivial, ?_, ?_, fun z hz => nskDecMem_out _ _ _ _ _ hz,
    hr.trans Set.subset_union_left, fun _ => Set.subset_union_right⟩
  · generalize nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.kl
      a.od a.j) a.n = x
    generalize nskAcc (nskChkG (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.od a.kl 1
      (a.u + 11 + a.L1) a.j a.n) a.L1 = y
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : (a.loop μ t).1 = 0 <;>
      simp [h1, h2, h3] <;> omega
  · generalize nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.kl
      a.od a.j) a.n = x
    generalize nskAcc (nskChkG (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.od a.kl 1
      (a.u + 11 + a.L1) a.j a.n) a.L1 = y
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : (a.loop μ t).1 = 0 <;>
      simp [h1, h2, h3]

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
# H2 / Q3, owners select S4 `utest`: the clock of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskCost_append (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smCost, smRun, nskCost_append E l l2, add_assoc]

section

variable {b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCost_setup (E : SmEnv) (s : SlSt) : smCost E h2q3nskMainSetup s ≤ 100 := by
  simp [h2q3nskMainSetup, smCost, Sm.cost, Expr.cost]

theorem nskCost_A (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallA b) s ≤ 92*a.n+40 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallA, smCost, Sm.cost, Sm.step_call', nskEMain, Expr.cost, slEv, List.map,
    Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_C (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallC b) s ≤ 150*a.n+80 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallC, smCost, Sm.cost, Sm.step_ld', Sm.step_call', nskEMain, Expr.cost, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_D (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallD b) s ≤ 240*a.n+80*a.j+(80*a.n+104)*a.L1+240 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallD, smCost, Sm.cost, Sm.step_set', Sm.step_call', nskEMain, Expr.cost, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_body (s : SlSt) (hs : NskLI a μ r0 t s) :
    smCost (nskEMain b) (h2q3nskMainBody b) s ≤ 250*a.n+(80*a.n+104)*a.L1+250 := by
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  simp only [h2q3nskMainBody, smCost, Sm.cost, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, Expr.cost, Cn.cost, slEv, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_post (E : SmEnv) (s : SlSt) : smCost E h2q3nskMainPost s ≤ 60 := by
  simp [h2q3nskMainPost, smCost, Sm.cost, Expr.cost, Cn.cost]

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
# H2 / Q3, owners select S4 `utest`: the `IMeets` of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskLI_init (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    NskLI a μ r0 0 (smIter (nskEMain b) (h2q3nskMainBody b) 22
      (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) 0) := by
  obtain ⟨-, ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, h15, h16, h17, h18, h19,
    h20, h29, h30⟩, hm, hr⟩ := nskPre a hl hc hd
  simp only [smIter, NskLI, NskR1, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, e13, e14, h15, h16, h17, h18, h19, h20, h29, h30, hm, hr, Nat.reduceEqDiff, reduceIte,
    if_false]
  refine ⟨by and_intros <;> trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl,
    fun z hz => trivial, subset_rfl, fun h => absurd h (by omega)⟩

theorem nskLI_iter (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    ∀ j ≤ a.len, NskLI a μ r0 j (smIter (nskEMain b) (h2q3nskMainBody b) 22
      (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact nskLI_init a hc hl hd
  | succ j ih =>
    intro hj
    exact nskBody_run a hc j (by omega) _ (ih (by omega))

theorem nskPost (hc : NskMC lim B a μ r0) (s : SlSt) (hs : NskLI a μ r0 a.len s) :
    smOk (nskEMain b) lim P d B h2q3nskMainPost s ∧
    (smRun (nskEMain b) h2q3nskMainPost s).ρ 0 = a.res μ ∧
    (smRun (nskEMain b) h2q3nskMainPost s).μ = s.μ ∧ (smRun (nskEMain b) h2q3nskMainPost s).r = s.r := by
  have hw5 := hc.hw5
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have m1 : a.mem3 μ (a.kp+1) = μ (a.kp+1) := a.mem3_lo μ _ (by have := hc.d4; omega)
  simp only [h2q3nskMainPost, smOk, Sm.ok, smRun, Sm.step_set', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b,
    Function.update_apply, e8, e15, e16, e17, e18, e19, e20, e29, e30, Nat.reduceEqDiff, reduceIte,
    NskP.res, m1]
  refine ⟨by and_intros <;> first | trivial | omega | (intro h; omega), ?_, trivial, trivial⟩
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem nskMain_cost (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    m3cost (nskEMain b) (h2q3nskMainPre b) (h2q3nskMainBody b) h2q3nskMainPost 22 (v 3) a.len
      (nskS0 a μ r0) ≤ 700*((a.len+1)*((a.n+1)*(a.L1+1))) := by
  obtain ⟨-, ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, -⟩, -, -⟩ :=
    nskPre a hl hc hd
  have hit := nskLI_iter a hc hl hd
  have hjL := hc.jL
  have hpre : smCost (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0) ≤
      482*a.n+80*a.j+(80*a.n+104)*a.L1+460 := by
    obtain ⟨o1, r1, m1, q1⟩ := nskSetup (P := P) (d := d) (B := B) (nskEMain b) a hc
    obtain ⟨o2, r2, m2, q2⟩ := nskCallA a hl hc hd _ r1 m1 q1
    obtain ⟨o3, r3, p15, p16, m3, q3⟩ := nskCallC a hl hc hd _ r2 (by rw [m2]; rfl) q2
    rw [nskPre_eq, nskCost_append, nskCost_append, nskCost_append]
    have c1 := nskCost_setup (nskEMain b) (nskS0 a μ r0)
    have c2 := nskCost_A (b := b) a _ r1
    have c3 := nskCost_C (b := b) a _ r2
    have c4 := nskCost_D (b := b) a _ r3
    unfold nskS0 at *
    omega
  have hbody : ∀ j ∈ Finset.range a.len, (Expr.cost (v 3) + smCost (nskEMain b) (h2q3nskMainBody b)
      (smIter (nskEMain b) (h2q3nskMainBody b) 22 (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) j)
      + 7) ≤ 250*a.n+(80*a.n+104)*a.L1+260 := by
    intro j hj
    have := nskCost_body (b := b) a _ (hit j (by simp at hj; omega))
    simp [Expr.cost] at *
    omega
  have hsum := Finset.sum_le_card_nsmul _ _ _ hbody
  simp only [Finset.card_range, smul_eq_mul] at hsum
  have hpost := nskCost_post (nskEMain b) (smIter (nskEMain b) (h2q3nskMainBody b) 22
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) a.len)
  unfold m3cost
  simp only [Expr.cost] at *
  have k1 : (80*a.n+104)*a.L1 ≤ 104*((a.n+1)*(a.L1+1)) := by nlinarith
  have k2 : a.len*((80*a.n+104)*a.L1) ≤ a.len*(104*((a.n+1)*(a.L1+1))) := Nat.mul_le_mul_left _ k1
  have k3 : 250*a.n+260 ≤ 260*((a.n+1)*(a.L1+1)) := by nlinarith
  have k4 : a.len*(250*a.n+260) ≤ a.len*(260*((a.n+1)*(a.L1+1))) := Nat.mul_le_mul_left _ k3
  have k5 : 482*a.n+80*a.j+460 ≤ 600*((a.n+1)*(a.L1+1)) := by nlinarith
  nlinarith

theorem nskMain_imeets (hl : NskLib P b) (hP : P[b]? = some (h2q3nskMain b)) (hc : NskMC lim B a μ r0)
    (hd : d+1 < lim.depth) :
    IMeets lim P b d [(a.u : ℤ),(a.qa : ℤ),(a.sl : ℤ),(a.len : ℤ),(a.ωc : ℤ),(a.kp : ℤ),(a.ws : ℤ)] μ r0
      (700*((a.len+1)*((a.n+1)*(a.L1+1))))
      fun ret μ' r' => ret = ((a.res μ : ℕ) : ℤ) ∧ (∀ z, (z < a.ws ∨ a.ws+4*a.n+4 ≤ z) → μ' z = μ z) ∧
        r0 ⊆ r' := by
  have hit := nskLI_iter a hc hl hd
  have hsB := hc.hsB
  have hd3 := hc.d3
  have sp := hc.sp
  have hB5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw5 := hc.hw5
  have hsw := hc.hS.space_le
  have hBw := hc.hB
  obtain ⟨hpre, -⟩ := nskPre a hl hc hd
  refine (m3proc3_imeets (d := d) (nskEMain b) hc.hB (h2q3nskMainPre b) h2q3nskMainPost
    (h2q3nskMainBody b) 22 (v 3) a.len [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0 hP hpre ?_ ?_ ?_
    ?_ (by omega)).mono (nskMain_cost a hc hl hd) ?_
  · simp [h2q3nskMainBody, Sm.dest]
  · intro j hj
    obtain ⟨⟨e0, e1, e2, e3, -⟩, -⟩ := hit j hj
    exact ⟨trivial, by simp only [slEv]; exact e3⟩
  · intro j hj
    exact nskBody_ok a hl hc hd j hj _ (hit j hj.le)
  · exact (nskPost a hc _ (hit a.len le_rfl)).1
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, p1, p2, p3⟩ := nskPost (P := P) (d := d) (b := b) a hc _ (hit a.len le_rfl)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hm, hr, -⟩ := hit a.len le_rfl
    unfold m3fin at h1 h2 h3
    have hh : m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0 = nskS0 a μ r0 := rfl
    rw [hh] at h1 h2 h3
    refine ⟨?_, fun z hz => ?_, ?_⟩
    · rw [h1, p1]
    · rw [h2, p2, hm z (by have := a.od_eq; omega), a.mem3_ext μ z (by have := a.od_eq; omega)]
    · have h0 : r0 ⊆ a.r3 r0 := fun z hz =>
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hz))
      exact h0.trans (hr.trans (p3 ▸ h3))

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
# H2 / Q3, owners select S4 `utest`: counting lemmas for the glue
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section


theorem nskCnt_eq_sum (f : ℕ → ℕ) (n : ℕ) : nskCnt f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nskCnt, Finset.sum_range_succ, ih]

open Classical in
theorem nskCnt_eq_card {n : ℕ} (P : Fin n → Prop) (f : ℕ → ℕ)
    (hf : ∀ i : Fin n, f i.val = if P i then 1 else 0) :
    nskCnt f n = (Finset.univ.filter P).card := by
  rw [nskCnt_eq_sum, Finset.sum_range]
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => hf i

open Classical in
theorem nskCnt_eq_zero {n : ℕ} (P : Fin n → Prop) (f : ℕ → ℕ)
    (hf : ∀ i : Fin n, f i.val = if P i then 1 else 0) :
    nskCnt f n = 0 ↔ ∀ i, ¬ P i := by
  classical
  rw [nskCnt_eq_card P f hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem nskAcc_eq_sum (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ d acc, g d acc = acc + f d) (n : ℕ) :
    nskAcc g n = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nskAcc, hg, ih, Finset.sum_range_succ]

theorem nskAcc_eq_zero (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ d acc, g d acc = acc + f d) (n : ℕ) :
    nskAcc g n = 0 ↔ ∀ d < n, f d = 0 := by
  rw [nskAcc_eq_sum f g hg, Finset.sum_eq_zero_iff]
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
# H2 / Q3, owners select S4 `utest`: the erased mask is the union of the shells below `j`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nsk_level_shell {U : UnitSpec} {q : Word U.n} {fp : Hist U.n} (hfp : U.fullPath q = some fp)
    (i : Fin U.n) : ∀ t, t ≤ U.L → i ∈ histLevel U.L fp t →
      ∃ d : Fin (U.L+1), d.val < t ∧ i ∈ U.shell q d := by
  intro t
  induction t with
  | zero =>
    intro _ hi
    obtain ⟨hmem, -⟩ := U.fullPath_spec hfp
    have h0 : histLevel U.L fp 0 = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [U.histLevel_card' U.L le_rfl fp hmem 0 (Nat.zero_le _), U.hzero]
    rw [h0] at hi; simp at hi
  | succ t ih =>
    intro ht hi
    by_cases hit : i ∈ histLevel U.L fp t
    · obtain ⟨d, hd, hid⟩ := ih (by omega) hit
      exact ⟨d, by omega, hid⟩
    · refine ⟨⟨t, by omega⟩, by simp, ?_⟩
      rw [U.shell_eq hfp, if_pos (by simp; omega)]
      exact Finset.mem_sdiff.mpr ⟨hi, hit⟩

theorem nsk_erased_iff {U : UnitSpec} (A : UnitAct U) {q : Word U.n} {p : A.Pre}
    (hp : A.prefixIdx q = some p) (i : Fin U.n) :
    i ∈ A.erased p ↔ ∃ d : Fin (U.L+1), d.val < A.j ∧ i ∈ U.shell q d := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  rw [A.erased_eq hp hfp]
  constructor
  · intro hi
    exact nsk_level_shell hfp i A.j A.hj hi
  · rintro ⟨d, hd, hid⟩
    exact U.shell_sub_level hfp d hd A.hj hid

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the environment, written blocks, and the append loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The fixed data of one `sets` call. -/
structure H2q4SP where
  U : UnitSpec
  Ac : UnitAct U
  ρ : Fin (U.L+1) → ℕ
  μ0 : ℕ → ℤ
  u : ℕ
  top : ℕ
  wi : ℕ
  s : ℕ
  p : Ac.Pre

/-- Static facts. -/
structure H2q4SFix (E : H2q4SP) (lim : Limits) (d : ℕ) : Prop where
  ulim : H2Q3SUnitLim E.U lim d 3
  bnd : H2Q3SBnd E.U E.Ac E.ρ
  top : E.top ≤ E.wi
  wi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s
  sp : E.s + h2Q3SWsCells E.U.n ≤ lim.space

/-- The invariant environment: the registers `0..6`, the context, the word table, and the memory
outside the workspace. -/
structure H2q4SEnv (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop where
  l0 : σ.loc 0 = E.u
  l1 : σ.loc 1 = E.wi
  l2 : σ.loc 2 = E.p.val
  l3 : σ.loc 3 = E.s
  l4 : σ.loc 4 = E.U.n
  l5 : σ.loc 5 = E.U.L + 3
  l6 : σ.loc 6 = ((5^E.U.n : ℕ) : ℤ)
  ctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top
  wit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi
  out : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z

theorem H2q4SEnv.step {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} (h : H2q4SEnv E σ r) (htop : E.top ≤ E.s)
    (hwi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s) (hl : ∀ y < 7, σ'.loc y = σ.loc y)
    (hm : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ'.mem z = σ.mem z) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' where
  l0 := by rw [hl 0 (by omega)]; exact h.l0
  l1 := by rw [hl 1 (by omega)]; exact h.l1
  l2 := by rw [hl 2 (by omega)]; exact h.l2
  l3 := by rw [hl 3 (by omega)]; exact h.l3
  l4 := by rw [hl 4 (by omega)]; exact h.l4
  l5 := by rw [hl 5 (by omega)]; exact h.l5
  l6 := by rw [hl 6 (by omega)]; exact h.l6
  ctx := h2q3s4_ctx_trans h.ctx (fun z hz => hm z (Or.inl (by omega))) hr
  wit := h2q3s4_wi_trans h.wit (fun z hz => hm z (Or.inl (by omega))) hr
  out := fun z hz => by rw [hm z hz]; exact h.out z hz

theorem H2q4SFix.htop {E : H2q4SP} {lim : Limits} {d : ℕ} (h : H2q4SFix E lim d) :
    E.top ≤ E.s := le_trans h.top (by have := h.wi; omega)

theorem H2q4SEnv.upd {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {lim : Limits} {d : ℕ}
    (h : H2q4SEnv E σ r) (hF : H2q4SFix E lim d) (y : ℕ) (v : ℤ) (hy : 7 ≤ y)
    (hl : σ'.loc = Function.update σ.loc y v) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' :=
  h.step hF.htop hF.wi (fun z hz => by rw [hl]; simp [Function.update_of_ne (show z ≠ y by omega)])
    (fun z _ => by rw [hm]) hr

/-- The block `l` was written at address `a` (and nothing else). -/
def h2q4Wrote (σ σ' : State) (r r' : Set ℤ) (a : ℕ) (l : List ℤ) : Prop :=
  Seg σ'.mem a l ∧ (∀ z, (z < a ∨ a + l.length ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
  oracleLightDenseSpan r' a l.length

theorem h2q4Wrote.refl (σ : State) (r : Set ℤ) (a : ℕ) : h2q4Wrote σ σ r r a [] :=
  ⟨fun i hi => by simp at hi, fun _ _ => rfl, subset_rfl, fun i h1 h2 => by simp at h2; omega⟩

theorem h2q4Wrote.snoc {σ σ' σ'' : State} {r r' r'' : Set ℤ} {a : ℕ} {l : List ℤ} {x : ℤ}
    (h1 : h2q4Wrote σ σ' r r' a l) (h2 : h2q4Wrote σ' σ'' r' r'' (a+l.length) [x]) :
    h2q4Wrote σ σ'' r r'' a (l ++ [x]) := by
  obtain ⟨s1, f1, r1, p1⟩ := h1
  obtain ⟨s2, f2, r2, p2⟩ := h2
  refine ⟨fun i hi => ?_, fun z hz => ?_, r1.trans r2, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < l.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact (f2 (a+i) (Or.inl (by omega)))
    · have : i = l.length := by simp at hi; omega
      subst this
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self]
      simpa using s2 0 (by simp)
  · simp at hz
    rw [f2 z (by simp; omega), f1 z (by omega)]
  · simp at hi1
    by_cases hl : i < l.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have : i = l.length := by omega
      subst this
      simpa using p2 0 le_rfl (by simp)

theorem h2q4Wrote.append {σ σ' σ'' : State} {r r' r'' : Set ℤ} {a : ℕ} {l m : List ℤ}
    (h1 : h2q4Wrote σ σ' r r' a l) (h2 : h2q4Wrote σ' σ'' r' r'' (a+l.length) m) :
    h2q4Wrote σ σ'' r r'' a (l ++ m) := by
  obtain ⟨s1, f1, r1, p1⟩ := h1
  obtain ⟨s2, f2, r2, p2⟩ := h2
  refine ⟨fun i hi => ?_, fun z hz => ?_, r1.trans r2, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < l.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact (f2 (a+i) (Or.inl (by omega)))
    · rw [List.getElem_append_right (by omega)]
      have := s2 (i - l.length) (by simp at hi; omega)
      have e : a + l.length + (i - l.length) = a + i := by omega
      rw [e] at this
      exact this
  · simp at hz
    rw [f2 z (by omega), f1 z (by omega)]
  · simp at hi1
    by_cases hl : i < l.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have := p2 (i - l.length) (by omega) (by omega)
      have e : ((a + l.length : ℕ) : ℤ) + (i - l.length) = a + i := by push_cast; ring
      rw [e] at this
      exact this

theorem h2q4Wrote.congr {σ σ' σ1 σ2 : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Wrote σ σ' r r' a F) (h1 : σ1.mem = σ.mem) (h2 : σ2.mem = σ'.mem) :
    h2q4Wrote σ1 σ2 r r' a F :=
  ⟨by simpa [h2] using h.1, fun z hz => by rw [h2, h.2.1 z hz, h1], h.2.2⟩

/-- A single stored word. -/
theorem h2q4Wrote.single {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {x : ℤ}
    (hm : σ'.mem = Function.update σ.mem a x) (hr : r' = insert (a : ℤ) r) :
    h2q4Wrote σ σ' r r' a [x] := by
  subst hr
  refine ⟨fun i hi => ?_, fun z hz => ?_, fun z hz => Set.mem_insert_of_mem _ hz, fun i h1 h2 => ?_⟩
  · simp at hi; subst hi; simp [hm]
  · simp at hz
    rw [hm, Function.update_of_ne (by omega)]
  · simp at h2
    have : i = 0 := by omega
    subst this; simp

/-- The mid-loop state of a block-appending loop: everything written so far is in `F`. -/
def h2q4Filled (σ : State) (r : Set ℤ) (a : ℕ) (F : List ℤ) : Prop :=
  Seg σ.mem a F ∧ oracleLightDenseSpan r a F.length

theorem h2q4Filled.step {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F l : List ℤ} (h : h2q4Filled σ r a F)
    (hw : h2q4Wrote σ σ' r r' (a+F.length) l) : h2q4Filled σ' r' a (F ++ l) := by
  obtain ⟨s1, p1⟩ := h
  obtain ⟨s2, f2, r2, p2⟩ := hw
  refine ⟨fun i hi => ?_, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < F.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact f2 (a+i) (Or.inl (by omega))
    · rw [List.getElem_append_right (by omega)]
      have := s2 (i - F.length) (by simp at hi; omega)
      have e : a + F.length + (i - F.length) = a + i := by omega
      rw [e] at this
      exact this
  · simp at hi1
    by_cases hl : i < F.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have := p2 (i - F.length) (by omega) (by omega)
      have e : ((a + F.length : ℕ) : ℤ) + (i - F.length) = a + i := by push_cast; ring
      rw [e] at this
      exact this

theorem h2q4Filled.nil (σ : State) (r : Set ℤ) (a : ℕ) : h2q4Filled σ r a [] :=
  ⟨fun i hi => by simp at hi, fun i h1 h2 => by simp at h2; omega⟩

theorem h2q4Wrote.filled {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Wrote σ σ' r r' a F) : h2q4Filled σ' r' a F := ⟨h.1, h.2.2.2⟩

theorem h2q4Wrote.mono_r {σ σ' : State} {r r2 r' : Set ℤ} {a : ℕ} {l : List ℤ}
    (h : h2q4Wrote σ σ' r2 r' a l) (hr : r ⊆ r2) : h2q4Wrote σ σ' r r' a l :=
  ⟨h.1, h.2.1, hr.trans h.2.2.1, h.2.2.2⟩

theorem h2q4Wrote.of_mem {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {l : List ℤ}
    (h : h2q4Wrote σ σ' r r' a l) {σ0 : State} (hm : σ0.mem = σ.mem) :
    h2q4Wrote σ0 σ' r r' a l :=
  ⟨h.1, fun z hz => by rw [h.2.1 z hz, hm], h.2.2⟩

theorem h2q4Filled.frame {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Filled σ r a F) (hm : ∀ z, a ≤ z → z < a + F.length → σ'.mem z = σ.mem z)
    (hr : r ⊆ r') : h2q4Filled σ' r' a F :=
  ⟨fun i hi => by rw [hm (a+i) (by omega) (by omega)]; exact h.1 i hi,
    fun i h1 h2 => hr (h.2 i h1 h2)⟩

/-- The regions already built. -/
def h2q4RegsOK (σ : State) (r : Set ℤ) (regs : List (ℕ × List ℤ)) : Prop :=
  ∀ x ∈ regs, h2q4Filled σ r x.1 x.2




/-- Stores with an arbitrary state. -/
theorem IEnds.storeThenP4 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a e : Expr} {s : Stmt} {Q : State → Set ℤ → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hA : lim.Addr (a.val σ)) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = ⟨σ.loc,
      Function.update σ.mem (a.val σ).toNat (e.val σ)⟩ ∧ r' = insert (a.val σ) r) ha he hA hra hre
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the block-appending loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- Everything appended by the first `j` rounds. -/
def h2q4AppF (f : ℕ → List ℤ) (j : ℕ) : List ℤ := (List.range j).flatMap f

theorem h2q4AppF_zero (f : ℕ → List ℤ) : h2q4AppF f 0 = [] := by simp [h2q4AppF]

theorem h2q4AppF_succ (f : ℕ → List ℤ) (j : ℕ) : h2q4AppF f (j+1) = h2q4AppF f j ++ f j := by
  simp [h2q4AppF, List.range_succ]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4AppF_len_le (f : ℕ → List ℤ) {j K : ℕ} (h : j ≤ K) :
    (h2q4AppF f j).length ≤ (h2q4AppF f K).length := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih => rw [h2q4AppF_succ]; simp; omega

theorem h2q4AppendLoop {σ : State} {r : Set ℤ} {E : H2q4SP} {i hr ar : ℕ} {body : Stmt} (hS : H2q4SEnv E σ r)
    (K : ℕ) (f : ℕ → List ℤ) (a B : ℕ) (hB : a + (h2q4AppF f K).length ≤ B) (Pre : ℕ → State → Set ℤ → Prop) (Tb : ℕ)
    (hK : (K : ℤ) ≤ lim.word) (hi7 : 7 ≤ i) (hir : hr ≠ i) (hia : ar ≠ i)
    (htop : E.top ≤ E.s) (hwi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s)
    (hPi : ∀ j σ r v, Pre j σ r → Pre j ⟨Function.update σ.loc i v, σ.mem⟩ r)
    (hP0 : Pre 0 σ r) (hhr : σ.loc hr = K) (har : σ.loc ar = a)
    (hbody : ∀ j σ r, j < K → H2q4SEnv E σ r → Pre j σ r → σ.loc i = j → σ.loc hr = K →
      σ.loc ar = ((a + (h2q4AppF f j).length : ℕ) : ℤ) →
      a + (h2q4AppF f j).length + (f j).length ≤ B →
      IEnds lim P d body σ r Tb fun σ' r' => σ'.loc i = j ∧ H2q4SEnv E σ' r' ∧ Pre (j+1) σ' r' ∧
        σ'.loc hr = K ∧ σ'.loc ar = ((a + (h2q4AppF f j).length + (f j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (a + (h2q4AppF f j).length) (f j)) :
    IEnds lim P d (Stmt.for i (v hr) body) σ r (K*(Tb+8)+6) fun σ' r' =>
      H2q4SEnv E σ' r' ∧ Pre K σ' r' ∧ σ'.loc hr = K ∧
      σ'.loc ar = ((a + (h2q4AppF f K).length : ℕ) : ℤ) ∧ h2q4Wrote σ σ' r r' a (h2q4AppF f K) := by
  have hSi : ∀ σ' r' v, H2q4SEnv E σ' r' → H2q4SEnv E ⟨Function.update σ'.loc i v, σ'.mem⟩ r' := by
    intro σ' r' v h
    refine h.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
    simp [Function.update_of_ne (show y ≠ i by omega)]
  have hTT : K*((v hr).cost+Tb+7)+(v hr).cost+5 ≤ K*(Tb+8)+6 := by
    have : (v hr).cost = 1 := rfl
    rw [this]; nlinarith
  refine IEnds.for (i := i) (hi := v hr) (body := body)
    (fun j σ' r' => H2q4SEnv E σ' r' ∧ Pre j σ' r' ∧ σ'.loc hr = K ∧
      σ'.loc ar = ((a + (h2q4AppF f j).length : ℕ) : ℤ) ∧ h2q4Wrote σ σ' r r' a (h2q4AppF f j)) K Tb
    ⟨hSi σ r 0 hS, hPi 0 σ r 0 hP0, by simp [Function.update_of_ne hir, hhr],
      by simp [Function.update_of_ne hia, har, h2q4AppF_zero],
      by rw [h2q4AppF_zero]; exact h2q4Wrote.congr (σ2 := ⟨Function.update σ.loc i 0, σ.mem⟩) (h2q4Wrote.refl σ r a) rfl rfl⟩
    ?_ ?_ ?_ hK hTT
  · rintro j σ' r' hj hc ⟨h1, h2, h3, h4, h5⟩
    refine (hbody j σ' r' hj h1 h2 hc h3 h4 (by have := h2q4AppF_len_le f (show j+1 ≤ K from hj); rw [h2q4AppF_succ] at this; simp at this; omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1, c2, c3, c4, c5, c6⟩
    refine ⟨c1, hSi _ _ _ c2, hPi _ _ _ _ c3, by simp [Function.update_of_ne hir, c4],
      by simp [Function.update_of_ne hia, c5, h2q4AppF_succ]; ring, ?_⟩
    rw [h2q4AppF_succ]
    exact h5.append c6
  · rintro σ' r' hc ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro j σ' r' hj hc ⟨h1, h2, h3, h4, h5⟩
    refine ⟨trivial, by simpa [Expr.val] using h3, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end
