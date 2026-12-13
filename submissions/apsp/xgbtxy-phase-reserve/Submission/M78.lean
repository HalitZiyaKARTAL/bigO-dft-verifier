import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Log
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M63
import Submission.M64
import Submission.M67
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M74
import Submission.M75
import Submission.M77
import Submission.M8
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the prelude, the round loop and the record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Body

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setG {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setE he hT (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

theorem IEnds.storeG {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      IEnds lim P d s σ' (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT
    (h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy]))

theorem IEnds.callG {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hargs : List.Forall₂ (ESR lim σ r) args vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q := by
  have ha := ESR.args hargs
  exact IEnds.callThen hp ha.1 ha.2.1 ha.2.2 hd hT (fun ret μ' r' hR =>
    h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- The prelude time. -/
def l2wbkPreTime (c : L2wbkCfg) (K : ℕ) : ℕ := 12*c.M+10*K+14*c.b+18*c.T+400

set_option maxHeartbeats 16000000 in
theorem l2wbkPre_iends {base : ℕ} {σ : State} {r : Set ℤ} (c : L2wbkCfg) {s p K : ℕ}
    (hb1 : P[base+1]? = some pcClog4Body) (hb2 : P[base+2]? = some pcCeilBody)
    (hd : d < lim.depth) (ok : c.Ok lim) (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (l3 : ((c.r+3 : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (lpt : ((c.r+5 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+6 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hk : c.k = K-c.M) (hb : c.b = Nat.clog 2 (2*c.n))
    (hW : ∀ z, z ≤ 2^20*(c.n+1)^2 → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbkPre base) σ r (l2wbkPreTime c K) (fun σ' r' =>
      c.Regs σ' ∧ (∀ i < c.T, σ'.mem (c.fr+i) = ((2^i : ℕ) : ℤ)) ∧
      OracleWalshInitializedRange r' c.fr c.T ∧ (∀ z, z < c.fr → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hn1 := ok.n1
  have hbig := ok.big
  have hA : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hfrs : c.fr+c.T ≤ lim.space := by omega
  have hMn : c.M ≤ 2*c.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hM4
  have hMK : c.M ≤ K := by
    rcases Nat.eq_zero_or_pos c.M with h0|h0
    · omega
    · have := (hK (c.M-1)).mpr (by omega); omega
  have hbn : c.b ≤ 2*c.n := by
    rw [hb]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hb1' := ok.b1
  have hnn : c.n ≤ c.n*c.n := Nat.le_mul_of_pos_right _ (by omega)
  have hP : 2^20*(c.n+1)^2 = 2^20*(c.n*c.n)+2^21*c.n+2^20 := by ring
  have hW' : ∀ z, z ≤ 2^20*(c.n*c.n)+2^21*c.n+2^20 → (z : ℤ) ≤ lim.word := fun z hz =>
    hW z (by rw [hP]; exact hz)
  have hWn : ∀ z, z ≤ 2^20*(c.n*c.n) → (z : ℤ) ≤ lim.word := fun z hz => hW' z (by omega)
  have h16 : 16*c.b < c.T := by omega
  unfold l2wbkPre l2wbkPreTime
  -- lay
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var h1) (ESR.const (hW' 3 (by omega))) (hA _ (by omega)))
    (by omega) m3 l3) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 a1 o1 n1 => ?_
  -- stop
  refine IEnds.setG (ESR.load (w := ((c.stop : ℕ) : ℤ)) (ESR.addN (ESR.var a1)
    (ESR.const (hW' 10 (by omega))) (hA _ (by omega))) (by omega) (by rw [n1]; exact m10) l10) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ2 a2 o2 n2 => ?_
  -- n
  refine IEnds.setG (ESR.load (w := ((c.n : ℕ) : ℤ)) (ESR.var a2) (by omega) (by rw [n2,n1]; exact m0) l0)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 a3 o3 n3 => ?_
  -- N
  have e4 : ESR lim σ3 r (v 5 *' v 5) ((c.N : ℕ) : ℤ) :=
    ESR.mulN (ESR.var a3) (ESR.var a3) (hWn _ (by omega))
  refine IEnds.setG e4 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 a4 o4 n4 => ?_
  -- pt
  have b4_1 : σ4.loc 1 = c.r := by rw [o4 1 (by omega),o3 1 (by omega),o2 1 (by omega),o1 1 (by omega)]; exact h1
  refine IEnds.setG (ESR.load (w := ((c.pt : ℕ) : ℤ)) (ESR.addN (ESR.var b4_1)
    (ESR.const (hW' 5 (by omega))) (hA _ (by omega))) (by omega) (by rw [n4,n3,n2,n1]; exact mpt) lpt) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 a5 o5 n5 => ?_
  -- M
  have b5_4 : σ5.loc 4 = c.stop := by rw [o5 4 (by omega),o4 4 (by omega),o3 4 (by omega)]; exact a2
  have hσ5m : σ5.mem = σ.mem := by rw [n5,n4,n3,n2,n1]
  have hs5 : ESR lim σ5 r (M (v 4 +' k 5)) (s : ℤ) :=
    ESR.load (ESR.addN (ESR.var b5_4) (ESR.const (hW' 5 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ5m]; exact m5) l5
  have hp5 : ESR lim σ5 r (M (v 4 +' k 6)) (p : ℤ) :=
    ESR.load (ESR.addN (ESR.var b5_4) (ESR.const (hW' 6 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ5m]; exact m6) l6
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ5.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb1 (hW' _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG (x := 8) hclog (.cons hs5 (.cons hp5 .nil)) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μ' r6 ⟨e1,e2,e3⟩ σ6 a6 o6 n6 => ?_
  rw [e1] at a6
  -- K
  refine IEnds.callG (x := 9) (l2wbk_ceil_imeets (M := c.M) (T := K) (B := 10107*c.M+1000*K+20000)
    hb2 (hW' _ (by omega)) hK (by omega) (by omega) (by omega)) (.cons (ESR.var a6) .nil) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,← hM]; omega)
    fun ret' μ'' r7 ⟨f1,f2,f3⟩ σ7 a7 o7 n7 => ?_
  rw [f1] at a7
  -- k
  have b7_8 : σ7.loc 8 = c.M := by rw [o7 8 (by omega)]; exact a6
  have e8 : ESR lim σ7 r7 (v 9 -' v 8) ((c.k : ℕ) : ℤ) := by
    rw [hk]; exact ESR.subN (ESR.var a7) (ESR.var b7_8) hMK (hW' _ (by omega))
  refine IEnds.setG e8 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ8 a8 o8 n8 => ?_
  -- S
  have e9 : ESR lim σ8 r7 (k 4 +' k 4 *' v 9) ((c.S : ℕ) : ℤ) :=
    ESR.addN (ESR.const (hW' 4 (by omega))) (ESR.mulN (ESR.const (hW' 4 (by omega))) (ESR.var a8)
      (hW' _ (by omega))) (hW' _ (by omega))
  refine IEnds.setG e9 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ9 a9 o9 n9 => ?_
  refine IEnds.setG (ESR.const (hW' 1 (by omega)) : ESR lim σ9 r7 (k 1) ((1 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 a10 o10 n10 => ?_
  refine IEnds.setG (ESR.const (hW' 0 (by omega)) : ESR lim σ10 r7 (k 0) ((0 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 a11 o11 n11 => ?_
  -- b
  have b11_5 : σ11.loc 5 = c.n := by
    rw [o11 5 (by omega),o10 5 (by omega),o9 5 (by omega),o8 5 (by omega),o7 5 (by omega),
      o6 5 (by omega),o5 5 (by omega),o4 5 (by omega)]; exact a3
  have b11_11 : σ11.loc 11 = 1 := by rw [o11 11 (by omega)]; simpa using a10
  have b11_12 : σ11.loc 12 = 0 := by simpa using a11
  refine IEnds.seq (Nat.clog 2 (2*c.n)*14+6) (l2wbk_double_iends hn1 b11_5 b11_11 b11_12
    (hW' _ (by omega))) ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hb]; omega)
  rintro σ12 r12 ⟨a12a,a12,o12,n12,hr12⟩
  rw [hr12]
  rw [← hb] at a12
  -- T
  have e13 : ESR lim σ12 r7 (k 80 *' v 12) ((c.T : ℕ) : ℤ) :=
    ESR.mulN (ESR.const (hW' 80 (by omega))) (ESR.var a12) (hW' _ (by omega))
  refine IEnds.setG e13 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 a13 o13 n13 => ?_
  -- bt
  have b13_2 : σ13.loc 2 = c.fr := by
    rw [o13 2 (by omega),o12 2 (by omega) (by omega),o11 2 (by omega),o10 2 (by omega),
      o9 2 (by omega),o8 2 (by omega),o7 2 (by omega),o6 2 (by omega),o5 2 (by omega),
      o4 2 (by omega),o3 2 (by omega),o2 2 (by omega),o1 2 (by omega)]; exact h2
  refine IEnds.setG (ESR.addN (ESR.var b13_2) (ESR.var a13) (hA _ (by omega)) :
    ESR lim σ13 r7 (v 2 +' v 13) ((c.bt : ℕ) : ℤ)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ14 a14 o14 n14 => ?_
  -- dig
  have b14_9 : σ14.loc 9 = c.k := by
    rw [o14 9 (by omega),o13 9 (by omega),o12 9 (by omega) (by omega),o11 9 (by omega),
      o10 9 (by omega),o9 9 (by omega)]; exact a8
  refine IEnds.setG (ESR.addN (ESR.var a14) (ESR.mulN (ESR.const (hW' 12 (by omega))) (ESR.var b14_9)
    (hA _ (by omega))) (hA _ (by omega)) : ESR lim σ14 r7 (v 26 +' k 12 *' v 9) ((c.dig : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  -- P0
  have b15_6 : σ15.loc 6 = c.N := by
    rw [o15 6 (by omega),o14 6 (by omega),o13 6 (by omega),o12 6 (by omega) (by omega),
      o11 6 (by omega),o10 6 (by omega),o9 6 (by omega),o8 6 (by omega),o7 6 (by omega),
      o6 6 (by omega),o5 6 (by omega)]; exact a4
  have b15_13 : σ15.loc 13 = c.T := by rw [o15 13 (by omega),o14 13 (by omega)]; exact a13
  refine IEnds.setG (ESR.addN (ESR.var a15) (ESR.mulN (ESR.var b15_6) (ESR.var b15_13)
    (hA _ (by omega))) (hA _ (by omega)) : ESR lim σ15 r7 (v 27 +' v 6 *' v 13) ((c.P0 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ16 a16 o16 n16 => ?_
  -- Z
  have b16_6 : σ16.loc 6 = c.N := by rw [o16 6 (by omega)]; exact b15_6
  refine IEnds.setG (ESR.addN (ESR.mulN (ESR.const (hW' 3 (by omega))) (ESR.var b16_6)
    (hWn _ (by omega))) (ESR.const (hW' 4 (by omega))) (hWn _ (by omega)) :
    ESR lim σ16 r7 (k 3 *' v 6 +' k 4) ((c.Z : ℕ) : ℤ)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ17 a17 o17 n17 => ?_
  refine IEnds.setG (ESR.const (hW' 1 (by omega)) : ESR lim σ17 r7 (k 1) ((1 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ18 a18 o18 n18 => ?_
  -- powers
  have b18_2 : σ18.loc 2 = c.fr := by
    rw [o18 2 (by omega),o17 2 (by omega),o16 2 (by omega),o15 2 (by omega),o14 2 (by omega)]
    exact b13_2
  have b18_13 : σ18.loc 13 = c.T := by
    rw [o18 13 (by omega),o17 13 (by omega),o16 13 (by omega)]; exact b15_13
  refine IEnds.seq (c.T*18+6) (l2wbk_powers_iends b18_2 b18_13 (by simpa using a18) ok.pow hfrs hsw)
    ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ19 r19 ⟨o19,p19,m19,l19,s19⟩
  -- R
  have b19_2 : σ19.loc 2 = c.fr := by rw [o19 2 (by omega) (by omega)]; exact b18_2
  have b19_12 : σ19.loc 12 = c.b := by
    rw [o19 12 (by omega) (by omega),o18 12 (by omega),o17 12 (by omega),o16 12 (by omega),
      o15 12 (by omega),o14 12 (by omega),o13 12 (by omega)]; exact a12
  have eR : ESR lim σ19 r19 (M (v 2 +' k 16 *' v 12)) ((c.R : ℕ) : ℤ) := by
    refine ESR.load (ESR.addN (ESR.var b19_2) (ESR.mulN (ESR.const (hW' 16 (by omega)))
      (ESR.var b19_12) (hA _ (by omega))) (hA _ (by omega))) (by omega) (p19 _ h16) ?_
    have := l19 ((16*c.b : ℕ) : ℤ) (by positivity) (by exact_mod_cast h16)
    push_cast at this ⊢; exact this
  refine IEnds.set eR.1 eR.2.2 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rw [eR.2.1]
  have hmemT : ∀ z, z < c.fr → σ19.mem z = σ.mem z := by
    intro z hz
    rw [m19 z (Or.inl hz),n18,n17,n16,n15,n14,n13,n12,n11,n10,n9,n8,n7,f2,n6,e2,hσ5m]
  refine ⟨?_,fun i hi => p19 i hi,l19,hmemT,e3.trans (f3.trans s19)⟩
  -- the registers
  have L : ∀ y, y ≠ 16 → y ≠ 14 → y ≠ 15 →
      ({ σ19 with loc := Function.update σ19.loc 16 ((c.R : ℕ) : ℤ) } : State).loc y = σ18.loc y :=
    fun y h1 h2 h3 => by
      show Function.update σ19.loc 16 _ y = _
      rw [Function.update_of_ne h1]; exact o19 y h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [L 1 (by omega) (by omega) (by omega),o18 1 (by omega),o17 1 (by omega),o16 1 (by omega),
      o15 1 (by omega),o14 1 (by omega),o13 1 (by omega),o12 1 (by omega) (by omega),
      o11 1 (by omega),o10 1 (by omega),o9 1 (by omega),o8 1 (by omega),o7 1 (by omega),
      o6 1 (by omega),o5 1 (by omega)]; exact b4_1
  · rw [L 2 (by omega) (by omega) (by omega)]; exact b18_2
  · rw [L 3 (by omega) (by omega) (by omega),o18 3 (by omega),o17 3 (by omega),o16 3 (by omega),
      o15 3 (by omega),o14 3 (by omega),o13 3 (by omega),o12 3 (by omega) (by omega),
      o11 3 (by omega),o10 3 (by omega),o9 3 (by omega),o8 3 (by omega),o7 3 (by omega),
      o6 3 (by omega),o5 3 (by omega),o4 3 (by omega),o3 3 (by omega),o2 3 (by omega)]; exact a1
  · rw [L 4 (by omega) (by omega) (by omega),o18 4 (by omega),o17 4 (by omega),o16 4 (by omega),
      o15 4 (by omega),o14 4 (by omega),o13 4 (by omega),o12 4 (by omega) (by omega),
      o11 4 (by omega),o10 4 (by omega),o9 4 (by omega),o8 4 (by omega),o7 4 (by omega),
      o6 4 (by omega)]; exact b5_4
  · rw [L 5 (by omega) (by omega) (by omega),o18 5 (by omega),o17 5 (by omega),o16 5 (by omega),
      o15 5 (by omega),o14 5 (by omega),o13 5 (by omega),o12 5 (by omega) (by omega)]; exact b11_5
  · rw [L 6 (by omega) (by omega) (by omega),o18 6 (by omega),o17 6 (by omega)]; exact b16_6
  · rw [L 7 (by omega) (by omega) (by omega),o18 7 (by omega),o17 7 (by omega),o16 7 (by omega),
      o15 7 (by omega),o14 7 (by omega),o13 7 (by omega),o12 7 (by omega) (by omega),
      o11 7 (by omega),o10 7 (by omega),o9 7 (by omega),o8 7 (by omega),o7 7 (by omega),
      o6 7 (by omega)]; exact a5
  · rw [L 8 (by omega) (by omega) (by omega),o18 8 (by omega),o17 8 (by omega),o16 8 (by omega),
      o15 8 (by omega),o14 8 (by omega),o13 8 (by omega),o12 8 (by omega) (by omega),
      o11 8 (by omega),o10 8 (by omega),o9 8 (by omega),o8 8 (by omega)]; exact b7_8
  · rw [L 9 (by omega) (by omega) (by omega),o18 9 (by omega),o17 9 (by omega),o16 9 (by omega),
      o15 9 (by omega)]; exact b14_9
  · rw [L 10 (by omega) (by omega) (by omega),o18 10 (by omega),o17 10 (by omega),o16 10 (by omega),
      o15 10 (by omega),o14 10 (by omega),o13 10 (by omega),o12 10 (by omega) (by omega),
      o11 10 (by omega),o10 10 (by omega)]; exact a9
  · rw [L 12 (by omega) (by omega) (by omega),o18 12 (by omega),o17 12 (by omega),o16 12 (by omega),
      o15 12 (by omega),o14 12 (by omega),o13 12 (by omega)]; exact a12
  · rw [L 13 (by omega) (by omega) (by omega),o18 13 (by omega),o17 13 (by omega),
      o16 13 (by omega)]; exact b15_13
  · simp
  · rw [L 21 (by omega) (by omega) (by omega),o18 21 (by omega),o17 21 (by omega)]; exact a16
  · rw [L 22 (by omega) (by omega) (by omega),o18 22 (by omega)]; exact a17
  · rw [L 26 (by omega) (by omega) (by omega),o18 26 (by omega),o17 26 (by omega),o16 26 (by omega),
      o15 26 (by omega)]; exact a14
  · rw [L 27 (by omega) (by omega) (by omega),o18 27 (by omega),o17 27 (by omega),
      o16 27 (by omega)]; exact a15

/-- The record: `[top+8, srt, xi, lay, B, pt, ct, bt]` at `top`. -/
def l2wbkRec (c : L2wbkCfg) (μ0 : ℕ → ℤ) : List ℤ :=
  [((c.top+8 : ℕ) : ℤ),μ0 (c.r+1),μ0 (c.r+2),(c.lay : ℤ),μ0 (c.r+4),(c.pt : ℤ),μ0 (c.r+6),
    (c.bt : ℤ)]

set_option maxHeartbeats 16000000 in
theorem l2wbkPost_iends {σ : State} {r : Set ℤ} (c : L2wbkCfg) (μ0 : ℕ → ℤ) (ok : c.Ok lim)
    (hR : c.Regs σ) (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (lr : ∀ i < 7, ((c.r+i : ℕ) : ℤ) ∈ r)
    (hrf : c.r+7 ≤ c.fr) :
    IEnds lim P d l2wbkPost σ r 200 (fun σ' r' =>
      σ'.loc 0 = c.top ∧ (∀ z < c.top, σ'.mem z = σ.mem z) ∧ Seg σ'.mem c.top (l2wbkRec c μ0) ∧
      (∀ i < 8, ((c.top+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g12,g13,g16,g21,g22,g26,g27⟩ := hR
  have hbig := ok.big
  have hA : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hfrT : c.fr ≤ c.top := by omega
  have hk4 : 4*c.k ≤ c.top := by
    have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
    omega
  unfold l2wbkPost
  have eTop : ESR lim σ r (v 21 +' k 4 *' v 9 *' v 22) ((c.top : ℕ) : ℤ) :=
    ESR.addN (ESR.var g21) (ESR.mulN (ESR.mulN (ESR.const (hA 4 (by omega))) (ESR.var g9)
      (hA _ (by omega))) (ESR.var g22) (hA _ (by omega))) (hA _ (by omega))
  refine IEnds.setG eTop (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σa aa oa na => ?_
  have hadr : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 28 = c.top → ∀ i ≤ 8,
      ESR lim σ' r' (v 28 +' k i) ((c.top+i : ℕ) : ℤ) := fun σ' r' h i hi =>
    ESR.addN (ESR.var h) (ESR.const (hA i (by omega))) (hA _ (by omega))
  have hld : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = c.r → (∀ z < c.fr, σ'.mem z = μ0 z) →
      r ⊆ r' → ∀ i < 7, ESR lim σ' r' (M (v 1 +' k i)) (μ0 (c.r+i)) := fun σ' r' h1 hm hr i hi =>
    ESR.load (ESR.addN (ESR.var h1) (ESR.const (hA i (by omega))) (hA _ (by omega))) (by omega)
      (hm _ (by omega)) (hr (lr i hi))
  have la1 : σa.loc 1 = c.r := by rw [oa 1 (by omega)]; exact g1
  have la3 : σa.loc 3 = c.lay := by rw [oa 3 (by omega)]; exact g3
  have la7 : σa.loc 7 = c.pt := by rw [oa 7 (by omega)]; exact g7
  have la26 : σa.loc 26 = c.bt := by rw [oa 26 (by omega)]; exact g26
  have hma : ∀ z < c.fr, σa.mem z = μ0 z := fun z hz => by rw [na]; exact hmem z hz
  -- the stores
  have hT0 : ESR lim σa r (v 28 +' k 8) ((c.top+8 : ℕ) : ℤ) := hadr σa r aa 8 le_rfl
  refine IEnds.storeG (ESR.var aa) hT0 (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ0 q0 w0 e0 => ?_
  have hR1 : r ⊆ insert ((c.top : ℕ) : ℤ) r := Set.subset_insert _ _
  refine IEnds.storeG (hadr σ0 _ (by rw [q0]; exact aa) 1 (by omega))
    (hld σ0 _ (by rw [q0]; exact la1) (fun z hz => by rw [e0 z (by omega)]; exact hma z hz) hR1 1
      (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 q1 w1 e1 => ?_
  refine IEnds.storeG (hadr σ1 _ (by rw [q1,q0]; exact aa) 2 (by omega))
    (hld σ1 _ (by rw [q1,q0]; exact la1)
      (fun z hz => by rw [e1 z (by omega),e0 z (by omega)]; exact hma z hz)
      (hR1.trans (Set.subset_insert _ _)) 2 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ2 q2 w2 e2 => ?_
  refine IEnds.storeG (hadr σ2 _ (by rw [q2,q1,q0]; exact aa) 3 (by omega))
    (ESR.var (z := ((c.lay : ℕ) : ℤ)) (by rw [q2,q1,q0]; exact la3)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ3 q3 w3 e3 => ?_
  refine IEnds.storeG (hadr σ3 _ (by rw [q3,q2,q1,q0]; exact aa) 4 (by omega))
    (hld σ3 _ (by rw [q3,q2,q1,q0]; exact la1)
      (fun z hz => by rw [e3 z (by omega),e2 z (by omega),e1 z (by omega),e0 z (by omega)]
                      exact hma z hz)
      (hR1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
        (Set.subset_insert _ _)))) 4 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 q4 w4 e4 => ?_
  refine IEnds.storeG (hadr σ4 _ (by rw [q4,q3,q2,q1,q0]; exact aa) 5 (by omega))
    (ESR.var (z := ((c.pt : ℕ) : ℤ)) (by rw [q4,q3,q2,q1,q0]; exact la7)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 q5 w5 e5 => ?_
  refine IEnds.storeG (hadr σ5 _ (by rw [q5,q4,q3,q2,q1,q0]; exact aa) 6 (by omega))
    (hld σ5 _ (by rw [q5,q4,q3,q2,q1,q0]; exact la1)
      (fun z hz => by
        rw [e5 z (by omega),e4 z (by omega),e3 z (by omega),e2 z (by omega),e1 z (by omega),
          e0 z (by omega)]
        exact hma z hz)
      (hR1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
        ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
          (Set.subset_insert _ _)))))) 6 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 q6 w6 e6 => ?_
  refine IEnds.storeG (hadr σ6 _ (by rw [q6,q5,q4,q3,q2,q1,q0]; exact aa) 7 (by omega))
    (ESR.var (z := ((c.bt : ℕ) : ℤ)) (by rw [q6,q5,q4,q3,q2,q1,q0]; exact la26)) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 q7 w7 e7 => ?_
  have l28 : σ7.loc 28 = c.top := by rw [q7,q6,q5,q4,q3,q2,q1,q0]; exact aa
  refine IEnds.set (ESR.var (r := insert ((c.top+7 : ℕ) : ℤ) (insert ((c.top+6 : ℕ) : ℤ)
    (insert ((c.top+5 : ℕ) : ℤ) (insert ((c.top+4 : ℕ) : ℤ) (insert ((c.top+3 : ℕ) : ℤ)
    (insert ((c.top+2 : ℕ) : ℤ) (insert ((c.top+1 : ℕ) : ℤ) (insert ((c.top : ℕ) : ℤ) r))))))))
    (lim := lim) l28).1 trivial (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hE : ∀ z, (z < c.top ∨ c.top+8 ≤ z) → σ7.mem z = σa.mem z := fun z hz => by
    rw [e7 z (by omega),e6 z (by omega),e5 z (by omega),e4 z (by omega),e3 z (by omega),
      e2 z (by omega),e1 z (by omega),e0 z (by omega)]
  refine ⟨by simp [Expr.val,l28],fun z hz => by rw [hE z (Or.inl hz),na],fun i hi => ?_,
    fun i hi => ?_,?_⟩
  · simp only [l2wbkRec,List.length_cons,List.length_nil] at hi
    change σ7.mem _ = _
    interval_cases i
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega),
        e2 _ (by omega),e1 _ (by omega)]; simpa [l2wbkRec] using w0
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega),
        e2 _ (by omega)]; simpa [l2wbkRec] using w1
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega)]
      simpa [l2wbkRec] using w2
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega)]
      simpa [l2wbkRec] using w3
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega)]; simpa [l2wbkRec] using w4
    · rw [e7 _ (by omega),e6 _ (by omega)]; simpa [l2wbkRec] using w5
    · rw [e7 _ (by omega)]; simpa [l2wbkRec] using w6
    · simpa [l2wbkRec] using w7
  · interval_cases i <;> simp
  · intro z hz
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; right; right; right; exact hz

/-- The time of the body. -/
def l2wbkTime (c : L2wbkCfg) (K : ℕ) : ℕ :=
  l2wbkPreTime c K+(4*c.k*(l2wbkRoundTime c+10)+8)+200

set_option maxHeartbeats 16000000 in
theorem l2wbkBody_iends {base : ℕ} {σ : State} {r : Set ℤ} (c : L2wbkCfg) {s p K : ℕ}
    (hlib : Installed P base (l2wbkLib base))
    (hd : d+1 < lim.depth) (ok : c.Ok lim) (tab : c.TabOk σ.mem r)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (lr : ∀ i < 7, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r)
    (l0 : (c.stop : ℤ) ∈ r) (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+7 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hk : c.k = K-c.M) (hb : c.b = Nat.clog 2 (2*c.n))
    (hW : ∀ z, z ≤ 2^20*(c.n+1)^2 → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbkBody base) σ r (l2wbkTime c K) (fun σ' r' =>
      σ'.loc 0 = c.top ∧ (∀ z < c.fr, σ'.mem z = σ.mem z) ∧ Seg σ'.mem c.top (l2wbkRec c σ.mem) ∧
      (∀ i < 8, ((c.top+i : ℕ) : ℤ) ∈ r') ∧ (∀ τ < 4*c.k, L2wbkHdrOk c σ.mem τ σ'.mem r') ∧
      r ⊆ r') := by
  obtain ⟨-,hb1,hb2,hb3,hb4,hb5,hb6⟩ := l2wbkLib_get hlib
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; exact Nat.mul_pos this this
  unfold l2wbkBody l2wbkTime
  refine IEnds.seq _ (l2wbkPre_iends c hb1 hb2 (by omega) ok h1 h2 m3 m10 m0 m5 m6 mpt
    (lr 3 (by omega)) l10 l0 l5 l6 (lr 5 (by omega)) (by omega) hlay hstop hM hM4 hK hKle hk hb hW)
    ?_ (by omega)
  rintro σP rP ⟨hR,hpow,hpowL,hmemP,hrP⟩
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 17 = ((4*c.k : ℕ) : ℤ) ∧
    L2wbkTauInv c σ.mem r σP (4*c.k) σ' r') (4*c.k*(l2wbkRoundTime c+10)+8) ?_ ?_ (by omega)
  · refine IEnds.forVar (L2wbkTauInv c σ.mem r σP) (4*c.k) (fun _ => l2wbkRoundTime c) ?_ ?_
      (fun σ' r' h hI => ⟨h,hI⟩) ?_ (c.word_le ok (by
        have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
        omega)) ?_
    · refine ⟨hR.update (by decide) _,fun y hy => Function.update_of_ne (by omega) _ _,hpow,hpowL,
        fun z hz => hmemP z hz,hrP,fun τ' h => absurd h (Nat.not_lt_zero _)⟩
    · intro j σ' r' hj h17 hI
      exact l2wbkRound_iends ok tab hj hb3 hb4 hb5 hb6 hd h17 hI
    · rintro j σ' r' hj h17 ⟨hR',-⟩
      have := ESR.mulN (r := r') (ESR.const (c.word_le ok (by omega)) : ESR lim σ' r' (k 4) ((4 : ℕ) : ℤ))
        (ESR.var hR'.2.2.2.2.2.2.2.2.1) (c.word_le ok (by
          have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
          omega))
      exact ⟨this.1,this.2.1,this.2.2⟩
    · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
      have : 4*c.k*(1+1+1+l2wbkRoundTime c+7) = 4*c.k*(l2wbkRoundTime c+10) := by ring
      omega
  rintro σL rL ⟨-,hRL,-,-,-,hmemL,hliveL,hhdr⟩
  refine (l2wbkPost_iends (d := d) c σ.mem ok hRL hmemL (fun i hi => hliveL (lr i hi)) hrf).mono
    (by omega) ?_
  rintro σF rF ⟨f0,f1,f2,f3,f4⟩
  refine ⟨f0,fun z hz => by rw [f1 z (by omega)]; exact hmemL z hz,f2,f3,fun τ hτ => ?_,
    hliveL.trans f4⟩
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hτZ
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  exact (hhdr τ hτ).transport hN1 (fun i hi => f1 _ (by omega)) (fun z h1 h2 => f1 z (by omega)) f4

end Body

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the glue `frontierL2WBV_roots_of`

The driver `l2wbrDriver` reads `s, p` from the pass context. It computes `M = clog₄(s·p)` and
`k = ⌈10.107·M⌉-M`, copies the raw table into stage `0` at `e+1`, then runs the `M` Yates stages.
Stage `t` sits at `cur t` with `cur (t+1) = cur t+size t+1`. The free cell before the last stage
becomes the header `rb`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Resources -/

/-- The word: the stage values `8^M·(p+1)²·16^{M+k}` and the `clog`/`ceil` constants. -/
def l2wbrWord (pars : List ℕ) : ℕ :=
  8^(l2wbrMid pars)*((parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars))+4^(l2wbrMid pars)+
    10107*l2wbrMid pars+1000*(l2wbrMid pars+l2wbrOut pars)+21000

/-- The scratch: stage `0` and the later stages (at most half of it), with one free cell each. -/
def l2wbrScratch (pars : List ℕ) : ℕ :=
  2*(12^(l2wbrMid pars+l2wbrOut pars)*(2*l2wbrMid pars+1))+l2wbrMid pars+4

theorem l2wbr_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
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
      have := ih i
      nlinarith

theorem l2wbr_clog_le (m : ℕ) : 4^(Nat.clog 4 m) ≤ 4*m+1 := by
  rcases Nat.lt_or_ge 1 m with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have e : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel hc]
    rw [e]
    have := Nat.mul_le_mul_left 4 h1.le
    omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wbrOut_le (pars : List ℕ) : l2wbrOut pars ≤ 10*l2wbrMid pars := by
  obtain ⟨-,h2,-⟩ := pcCeil_facts (l2wbrMid pars) _ rfl
  unfold l2wbrOut; omega

theorem l2wbr_A_le (pars : List ℕ) : 4^(l2wbrMid pars) ≤ 5*(pars.map (·+1)).prod^2 := by
  have h := l2wbr_clog_le (parS pars*parP pars)
  have hs := l2wbr_get_le pars 2
  have hp := l2wbr_get_le pars 3
  change parS pars+1 ≤ _ at hs
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrMid
  generalize (pars.map (·+1)).prod = Q at hs hp hQ
  generalize 4^(Nat.clog 4 (parS pars*parP pars)) = A at h
  have : parS pars*parP pars ≤ Q*Q := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem l2wbr_pow_bounds (M k : ℕ) (hk : k ≤ 10*M) :
    8^M ≤ (4^M)^2 ∧ 16^(M+k) ≤ (4^M)^22 ∧ 12^(M+k) ≤ (4^M)^22 ∧ M ≤ 4^M := by
  have e2 : (4^M)^2 = 16^M := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have e22 : (4^M)^22 = 16^(11*M) := by
    rw [← pow_mul,show (16 : ℕ) = 4^2 by norm_num,← pow_mul]; ring_nf
  have h16 : 16^(M+k) ≤ (4^M)^22 := by
    rw [e22]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_,h16,le_trans (Nat.pow_le_pow_left (by norm_num) _) h16,
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le⟩
  rw [e2]; exact Nat.pow_le_pow_left (by norm_num) _

theorem l2wbrWord_poly : ∃ s k : ℕ, ∀ pars, l2wbrWord pars ≤ polyBound s k pars := by
  refine ⟨57,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨h8,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hp := l2wbr_get_le pars 3
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h8 h16 hM ⊢
  have e1 : 8^(l2wbrMid pars)*((parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars)) ≤
      A^2*(Q^2*A^22) := Nat.mul_le_mul h8 (Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) h16)
  have e2 : A^2*(Q^2*A^22) ≤ 5^24*Q^50 := by
    calc A^2*(Q^2*A^22) = A^24*Q^2 := by ring
      _ ≤ (5*Q^2)^24*Q^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 24)
      _ = 5^24*Q^50 := by ring
  have e5 : Q^2 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^24 = 59604644775390625 := by norm_num
  have n2 : (2 : ℕ)^57 = 144115188075855872 := by norm_num
  rw [n1] at e2
  rw [n2]
  omega

theorem l2wbrScratch_poly : ∃ s k : ℕ, ∀ pars, l2wbrScratch pars ≤ polyBound s k pars := by
  refine ⟨60,46,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,-,h12,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hA1 : 1 ≤ 4^(l2wbrMid pars) := Nat.one_le_pow _ _ (by norm_num)
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrScratch polyBound
  generalize (pars.map (·+1)).prod = Q at hA hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h12 hM hA1 ⊢
  have e1 : 12^(l2wbrMid pars+l2wbrOut pars)*(2*l2wbrMid pars+1) ≤ A^22*(3*A) :=
    Nat.mul_le_mul h12 (by omega)
  have e2 : A^22*(3*A) ≤ 3*5^23*Q^46 := by
    calc A^22*(3*A) = 3*A^23 := by ring
      _ ≤ 3*(5*Q^2)^23 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 23)
      _ = 3*5^23*Q^46 := by ring
  have e5 : Q^2 ≤ Q^46 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^46 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^23 = 11920928955078125 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  omega

/-! ## Power loops -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `for i < hi : a := a·c` from `a = 1`, on an arbitrary state. -/
theorem l2wbr_pow_iends {σ : State} {r : Set ℤ} {i a c t : ℕ} {hi : Expr} (hia : i ≠ a)
    (hc : 1 ≤ c) (ha : σ.loc a = 1)
    (hhi : ∀ σ' : State, σ'.mem = σ.mem → (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) →
      hi.Safe lim σ' ∧ hi.val σ' = t ∧ OracleNativeExpressionReads σ' r hi)
    (hw : ((c^t : ℕ) : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (.set a (v a *' k c))) σ r (t*(hi.cost+11)+hi.cost+5) fun σ' r' =>
      σ'.loc a = ((c^t : ℕ) : ℤ) ∧ σ'.loc i = t ∧ (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have hpow : ∀ u ≤ t, ((c^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hc hu) hw
  refine IEnds.for (fun u σ' r' => σ'.loc a = ((c^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 4
    ⟨by dsimp only; rw [Function.update_of_ne hia.symm,ha]; simp,fun y h1 h2 => by simp [h2],rfl,rfl⟩ ?_ ?_ ?_ htw
    (le_of_eq (by ring))
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
      ⟨?_,?_,?_,?_,rfl⟩
    · have := hpow 1 (by omega); simpa using this
    · simp only [Expr.val,Op.eval,a7]
      rw [abs_of_nonneg (by positivity)]
      have := hpow (u+1) hu
      push_cast at this ⊢; rw [pow_succ] at this; exact this
    · simp [Function.update_apply,hia,hloc]
    · dsimp only; rw [Function.update_of_ne hia.symm]; simp [Expr.val,Op.eval,a7,pow_succ]
    · intro y h1 h2
      simp [Function.update_apply,h1,h2,aloc y h1 h2]
    · simp [amem]
  · rintro σ' r' hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨a7,hloc,aloc,amem,rfl⟩
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    exact hhi σ' amem aloc

theorem ESR.l2wbrTo {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

/-- `x := e` as the last statement, on an arbitrary state. -/
theorem IEnds.l2wbrSetJ {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

end Rules

/-! ## The stage layout -/

/-- Where stage `t` starts: one free cell before each stage. -/
def l2wbrCur (e K M D : ℕ) : ℕ → ℕ
  | 0 => e+1
  | t+1 => l2wbrCur e K M D t+l2wbrSize K M D t+1

theorem l2wbrCur_eq (e K M D t : ℕ) :
    l2wbrCur e K M D t = e+1+(∑ s ∈ Finset.range t, l2wbrSize K M D s)+t := by
  induction t with
  | zero => simp [l2wbrCur]
  | succ t ih => simp only [l2wbrCur,ih,Finset.sum_range_succ]; omega

theorem l2wbrCur_top (e K M D t : ℕ) (ht : t ≤ M) :
    l2wbrCur e K M D t+l2wbrSize K M D t ≤
      e+1+l2wbrSize K M D 0+(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+t := by
  rw [l2wbrCur_eq]
  have h1 : (∑ s ∈ Finset.range t, l2wbrSize K M D s)+l2wbrSize K M D t =
      (∑ s ∈ Finset.range t, l2wbrSize K M D (s+1))+l2wbrSize K M D 0 := by
    rw [← Finset.sum_range_succ,Finset.sum_range_succ']
  have h2 : (∑ s ∈ Finset.range t, l2wbrSize K M D (s+1)) ≤
      ∑ s ∈ Finset.range M, l2wbrSize K M D (s+1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  omega

theorem l2wbrCur_bot (e K M D t : ℕ) :
    e+1+l2wbrSize K M D 0 ≤ l2wbrCur e K M D t+l2wbrSize K M D t := by
  rcases t with _|t
  · simp [l2wbrCur]
  · rw [l2wbrCur_eq]
    have : l2wbrSize K M D 0 ≤ ∑ s ∈ Finset.range (t+1), l2wbrSize K M D s :=
      Finset.single_le_sum (f := fun s => l2wbrSize K M D s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega

theorem l2wbr_size_split (K M D t : ℕ) (ht : t < M) :
    12*(K*12^(M-t-1))*4^t*D = l2wbrSize K M D t ∧
      K*12^(M-t-1)*4^(t+1)*D = l2wbrSize K M D (t+1) ∧
      K*12^(M-t)*2^t*2^t*D = l2wbrSize K M D t := by
  have e1 : 12^(M-t) = 12*12^(M-t-1) := by rw [← pow_succ']; congr 1; omega
  have e2 : M-(t+1) = M-t-1 := by omega
  have e3 : (4 : ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
  unfold l2wbrSize
  refine ⟨by rw [e1]; ring,by rw [e2],by rw [e3]; ring⟩

theorem l2wbr_sum_lin (n a c : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.range n, (a+c*(f t+1)) = n*(a+c)+c*∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring

/-! ## The stage loop -/

/-- The time of round `t` (`sz` is the size of stage `t+1`). -/
def l2wbrRoundT (Cs M sz : ℕ) : ℕ := 20*M+200+Cs*(sz+1)

/-- The time of the stage loop. -/
def l2wbrLoopT (Cs K M D : ℕ) : ℕ :=
  M*(20*M+210+Cs)+Cs*(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+10

/-- The invariant of the stage loop after `t` rounds. -/
def L2WBRLoopInv (σ0 : State) (r0 : Set ℤ) (right : Bool) (rawN : ℕ → ℤ) (e K M D t : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ y < 13, σ.loc y = σ0.loc y) ∧ σ.loc 14 = ((l2wbrCur e K M D t : ℕ) : ℤ) ∧
    σ.loc 15 = ((K*12^(M-t) : ℕ) : ℤ) ∧ σ.loc 16 = ((2^t : ℕ) : ℤ) ∧ r0 ⊆ r ∧
    (∀ z, (z < e+1 ∨ l2wbrCur e K M D t+l2wbrSize K M D t ≤ z) → σ.mem z = σ0.mem z) ∧
    (∀ j < l2wbrSize K M D t, σ.mem (l2wbrCur e K M D t+j) = l2wbrV right rawN D t j) ∧
    oracleLightDenseSpan r ((l2wbrCur e K M D t : ℕ) : ℤ) (l2wbrSize K M D t)

section Loop

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 32000000 in
theorem l2wbr_loop_iends (Cs : L2WBRStage) {pS : ℕ} (hIS : Installed P pS (Cs.lib pS))
    {σ : State} {r : Set ℤ} (right : Bool) (rawN : ℕ → ℤ) (e K M D : ℕ)
    (hd : d+1+Cs.depth ≤ lim.depth) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hsp : e+1+l2wbrSize K M D 0+(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+M+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h64 : 64 ≤ lim.word)
    (hV : ∀ t < M, ∀ i < l2wbrSize K M D t, 8*|l2wbrV right rawN D t i| ≤ lim.word)
    (l5 : σ.loc 5 = M) (l7 : σ.loc 7 = D) (l8 : σ.loc 8 = K) (l11 : σ.loc 11 = if right then 1 else 0)
    (l14 : σ.loc 14 = ((e+1 : ℕ) : ℤ)) (l15 : σ.loc 15 = ((K*12^M : ℕ) : ℤ)) (l16 : σ.loc 16 = 1)
    (m0 : ∀ j < l2wbrSize K M D 0, σ.mem (e+1+j) = l2wbrV right rawN D 0 j)
    (s0 : oracleLightDenseSpan r ((e+1 : ℕ) : ℤ) (l2wbrSize K M D 0)) :
    IEnds lim P d (Stmt.for 17 (v 5)
      (.set 18 (k 1) ;; Stmt.for 19 (v 5 -' v 17 -' k 1) (.set 18 (v 18 *' k 12)) ;;
       .set 18 (v 8 *' v 18) ;;
       .set 20 (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1) ;;
       .call (pS+Cs.entry) [v 14, v 20, v 18, v 16, v 7, v 11] 13 ;;
       .set 14 (v 20) ;; .set 15 (v 18) ;; .set 16 (v 16 +' v 16))) σ r (l2wbrLoopT Cs.C K M D)
      (L2WBRLoopInv σ r right rawN e K M D M) := by
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hTop : ∀ t ≤ M, l2wbrCur e K M D t+l2wbrSize K M D t+1 ≤ lim.space := fun t ht => by
    have := l2wbrCur_top e K M D t ht; omega
  refine IEnds.forVar (L2WBRLoopInv σ r right rawN e K M D) M
    (fun t => l2wbrRoundT Cs.C M (l2wbrSize K M D (t+1))) ?_ ?_ (fun σ' r' _ h => h) ?_
    (hW _ (by omega)) ?_
  · -- start
    refine ⟨fun y hy => by simp [Function.update_apply,show y ≠ 17 by omega],?_,?_,?_,le_rfl,
      fun z _ => rfl,?_,?_⟩
    · simp [Function.update_apply,l14,l2wbrCur]
    · simp [Function.update_apply,l15]
    · simp [Function.update_apply,l16]
    · intro j hj; simpa [l2wbrCur] using m0 j hj
    · simpa [l2wbrCur] using s0
  · -- a round
    rintro t τ r' ht h17 ⟨i1,i14,i15,i16,ir,ifr,idat,ispan⟩
    have t5 : τ.loc 5 = ((M : ℕ) : ℤ) := (i1 5 (by omega)).trans l5
    have t7 : τ.loc 7 = ((D : ℕ) : ℤ) := (i1 7 (by omega)).trans l7
    have t8 : τ.loc 8 = ((K : ℕ) : ℤ) := (i1 8 (by omega)).trans l8
    have t11 : τ.loc 11 = if right then 1 else 0 := (i1 11 (by omega)).trans l11
    obtain ⟨z1,z2,z3⟩ := l2wbr_size_split K M D t ht
    have hT1 := hTop t ht.le
    have hT2 := hTop (t+1) ht
    have hcur1 : l2wbrCur e K M D (t+1) = l2wbrCur e K M D t+l2wbrSize K M D t+1 := rfl
    have hcur0 : e+1 ≤ l2wbrCur e K M D t := by rw [l2wbrCur_eq]; omega
    have hpos4 : 1 ≤ 4^(t+1) := Nat.one_le_pow _ _ (by norm_num)
    have hpos2 : 1 ≤ 2^t := Nat.one_le_pow _ _ (by norm_num)
    have hH' : K*12^(M-t-1) ≤ l2wbrSize K M D (t+1) := by
      rw [← z2]
      calc K*12^(M-t-1) ≤ K*12^(M-t-1)*4^(t+1) := Nat.le_mul_of_pos_right _ hpos4
        _ ≤ K*12^(M-t-1)*4^(t+1)*D := Nat.le_mul_of_pos_right _ hD
    have h12 : 12^(M-t-1) ≤ K*12^(M-t-1) := Nat.le_mul_of_pos_left _ hK
    have hP1 : K*12^(M-t)*2^t ≤ K*12^(M-t)*2^t*2^t := Nat.le_mul_of_pos_right _ hpos2
    have hP2 : K*12^(M-t)*2^t*2^t ≤ l2wbrSize K M D t := by
      rw [← z3]; exact Nat.le_mul_of_pos_right _ hD
    have hP0 : K*12^(M-t) ≤ K*12^(M-t)*2^t := Nat.le_mul_of_pos_right _ hpos2
    have hDs : D ≤ l2wbrSize K M D t := by
      rw [← z3]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
        (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num)))
    have hts : 2^t ≤ l2wbrSize K M D t := by
      rw [← z3]
      calc 2^t ≤ K*12^(M-t)*2^t := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))
        _ ≤ _ := hP1.trans (Nat.le_mul_of_pos_right _ hD)
    have hts1 : 2^t+2^t ≤ l2wbrSize K M D (t+1) := by
      rw [← z2]
      calc 2^t+2^t = 2^(t+1) := by rw [pow_succ]; ring
        _ ≤ 4^(t+1) := Nat.pow_le_pow_left (by norm_num) _
        _ ≤ K*12^(M-t-1)*4^(t+1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))
        _ ≤ _ := Nat.le_mul_of_pos_right _ hD
    unfold l2wbrRoundT
    -- `18 := 1`
    refine IEnds.setG (x := 18) (ESR.const (n := 1) (hW 1 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
      fun τ1 a1 o1 n1 => ?_
    -- `18 := 12^(M-t-1)`
    have hpw := l2wbr_pow_iends (lim := lim) (P := P) (d := d) (σ := τ1) (r := r') (i := 19) (a := 18)
      (c := 12) (t := M-t-1) (hi := v 5 -' v 17 -' k 1) (by norm_num) (by norm_num)
      (by rw [a1]; simp) (fun τ' hm ho => by
        have e5 : τ'.loc 5 = ((M : ℕ) : ℤ) := (ho 5 (by omega) (by omega)).trans ((o1 5 (by omega)).trans t5)
        have e17 : τ'.loc 17 = ((t : ℕ) : ℤ) :=
          (ho 17 (by omega) (by omega)).trans ((o1 17 (by omega)).trans h17)
        have := ESR.subN (ESR.subN (ESR.var (lim := lim) (r := r') e5) (ESR.var e17) ht.le
          (hW M (by omega))) (ESR.const (n := 1) (hW 1 (by omega))) (by omega) (hW _ (by omega))
        exact ⟨this.1,this.2.1,this.2.2⟩)
      (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.seq _ hpw ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    rintro τ2 r2 ⟨b18,b19,bo,bm,hr2⟩
    subst r2
    -- `18 := K·12^(M-t-1)`
    have e8 : τ2.loc 8 = ((K : ℕ) : ℤ) := (bo 8 (by omega) (by omega)).trans ((o1 8 (by omega)).trans t8)
    refine IEnds.setG (x := 18) (ESR.mulN (ESR.var e8) (ESR.var b18) (hW _ (by omega)))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ3 a3 o3 n3 => ?_
    -- `20 := cur+size+1`
    have e14 : τ3.loc 14 = ((l2wbrCur e K M D t : ℕ) : ℤ) :=
      (o3 14 (by omega)).trans ((bo 14 (by omega) (by omega)).trans ((o1 14 (by omega)).trans i14))
    have e15 : τ3.loc 15 = ((K*12^(M-t) : ℕ) : ℤ) :=
      (o3 15 (by omega)).trans ((bo 15 (by omega) (by omega)).trans ((o1 15 (by omega)).trans i15))
    have e16 : τ3.loc 16 = ((2^t : ℕ) : ℤ) :=
      (o3 16 (by omega)).trans ((bo 16 (by omega) (by omega)).trans ((o1 16 (by omega)).trans i16))
    have e7 : τ3.loc 7 = ((D : ℕ) : ℤ) :=
      (o3 7 (by omega)).trans ((bo 7 (by omega) (by omega)).trans ((o1 7 (by omega)).trans t7))
    have hnext0 : ESR lim τ3 r' (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1)
        ((l2wbrCur e K M D t+K*12^(M-t)*2^t*2^t*D+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var e14) (ESR.mulN (ESR.mulN (ESR.mulN (ESR.var e15) (ESR.var e16)
        (hW _ (by omega))) (ESR.var e16) (hW _ (by omega))) (ESR.var e7) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (n := 1) (hW 1 (by omega))) (hW _ (by omega))
    have hnext : ESR lim τ3 r' (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1)
        ((l2wbrCur e K M D (t+1) : ℕ) : ℤ) := hnext0.l2wbrTo (by rw [z3,hcur1])
    refine IEnds.setG (x := 20) hnext (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ4 a4 o4 n4 => ?_
    -- the stage
    have hm4 : τ4.mem = τ.mem := by rw [n4,n3,bm,n1]
    have hst := Cs.spec pS P hIS lim (d+1) τ4.mem r' right t (K*12^(M-t-1)) D
      (l2wbrCur e K M D t) (l2wbrCur e K M D (t+1)) (l2wbrV right rawN D t)
      (fun j hj => by rw [z1] at hj; rw [hm4]; exact idat j hj)
      (by
        have : (12 : ℤ)*((K*12^(M-t-1) : ℕ) : ℤ)*4^t*((D : ℕ) : ℤ) = ((l2wbrSize K M D t : ℕ) : ℤ) := by
          rw [← z1]; push_cast; ring
        rw [this]; exact ispan)
      (fun j hj => by rw [z1] at hj; exact hV t ht j hj)
      (by rw [z1,hcur1]; omega) (by rw [z2]; omega) hD (by omega) hsw h64
    rw [z2] at hst
    refine IEnds.callG (x := 13) hst
      (.cons (ESR.var ((o4 14 (by omega)).trans e14)) (.cons (ESR.var a4)
        (.cons (ESR.var ((o4 18 (by omega)).trans a3)) (.cons (ESR.var ((o4 16 (by omega)).trans e16))
        (.cons (ESR.var ((o4 7 (by omega)).trans e7)) (.cons (ESR.var ((o4 11 (by omega)).trans
          ((o3 11 (by omega)).trans ((bo 11 (by omega) (by omega)).trans ((o1 11 (by omega)).trans t11)))))
        .nil))))))
      (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μ' r'' ⟨hL,hF,hS,hDat⟩ τ5 a5 o5 n5 => ?_
    -- `14 := next ; 15 := H' ; 16 := 2P`
    refine IEnds.setG (x := 14) (ESR.var ((o5 20 (by omega)).trans a4))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ6 a6 o6 n6 => ?_
    refine IEnds.setG (x := 15) (ESR.var ((o6 18 (by omega)).trans ((o5 18 (by omega)).trans
      ((o4 18 (by omega)).trans a3)))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ7 a7 o7 n7 => ?_
    have f16 : τ7.loc 16 = ((2^t : ℕ) : ℤ) :=
      (o7 16 (by omega)).trans ((o6 16 (by omega)).trans ((o5 16 (by omega)).trans ((o4 16 (by omega)).trans e16)))
    refine IEnds.l2wbrSetJ (x := 16) (ESR.addN (ESR.var f16) (ESR.var f16) (hW _ (by omega)))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ8 a8 o8 n8 => ?_
    have hloc8 : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 18 → y ≠ 19 → y ≠ 20 →
        τ8.loc y = τ.loc y := fun y y13 y14 y15 y16 y18 y19 y20 => by
      rw [o8 y y16,o7 y y15,o6 y y14,o5 y y13,o4 y y20,o3 y y18,bo y y18 y19,o1 y y18]
    have hmem8 : τ8.mem = μ' := by rw [n8,n7,n6,n5]
    refine ⟨by rw [hloc8 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17,
      fun y hy => ?_,?_,?_,?_,ir.trans hL,fun z hz => ?_,fun j hj => ?_,?_⟩
    · simp only [Function.update_apply,show y ≠ 17 by omega,ite_false]
      rw [hloc8 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact i1 y hy
    · simp only [Function.update_apply,show (14 : ℕ) ≠ 17 by omega,ite_false]
      rw [o8 14 (by omega),o7 14 (by omega),a6]
    · simp only [Function.update_apply,show (15 : ℕ) ≠ 17 by omega,ite_false]
      rw [o8 15 (by omega),a7,show M-(t+1) = M-t-1 by omega]
    · simp only [Function.update_apply,show (16 : ℕ) ≠ 17 by omega,ite_false]
      rw [a8,pow_succ]; push_cast; ring
    · show τ8.mem z = σ.mem z
      rw [hmem8]
      rcases hz with hz|hz
      · rw [hF z (Or.inl (by omega)),hm4]; exact ifr z (Or.inl hz)
      · rw [hF z (Or.inr (by omega)),hm4]; exact ifr z (Or.inr (by omega))
    · show τ8.mem _ = _
      rw [hmem8]; exact hDat j hj
    · have : ((K*12^(M-t-1) : ℕ) : ℤ)*4^(t+1)*((D : ℕ) : ℤ) = ((l2wbrSize K M D (t+1) : ℕ) : ℤ) := by
        rw [← z2]; push_cast; ring
      rw [← this]; exact hS
  · -- the bound
    rintro t τ r' ht h17 ⟨i1,-⟩
    have := ESR.var (lim := lim) (r := r') ((i1 5 (by omega)).trans l5)
    exact ⟨this.1,this.2.1,this.2.2⟩
  · -- the time
    have e1 : ∑ t ∈ Finset.range M, ((v 5).cost+l2wbrRoundT Cs.C M (l2wbrSize K M D (t+1))+7) =
        ∑ t ∈ Finset.range M, ((208+20*M)+Cs.C*(l2wbrSize K M D (t+1)+1)) :=
      Finset.sum_congr rfl fun t _ => by simp only [Expr.cost,l2wbrRoundT]; ring
    rw [e1,l2wbr_sum_lin]
    simp only [Expr.cost,l2wbrLoopT]
    have : M*(208+20*M+Cs.C) ≤ M*(20*M+210+Cs.C) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- `11 := (w = 1)`. -/
theorem l2wbr_side_iends {σ : State} {r : Set ℤ} {w : ℤ} (hw2 : σ.loc 2 = w) (h1 : (1 : ℤ) ≤ lim.word) :
    IEnds lim P d (.ite (v 2 =' k 1) (.set 11 (k 1)) (.set 11 (k 0))) σ r 6
      (fun σ' r' => σ'.loc 11 = (if decide (w = 1) = true then 1 else 0) ∧
        (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have e1 : ESR lim σ r (k 1) ((1 : ℕ) : ℤ) := ESR.const (by simpa using h1)
  have e0 : ESR lim σ r (k 0) ((0 : ℕ) : ℤ) := ESR.const (by simp; omega)
  have ew : ESR lim σ r (v 2) w := ESR.var hw2
  refine IEnds.ite ⟨ew.1,e1.1⟩ ⟨ew.2.2,e1.2.2⟩ (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
  · have hw : w = 1 := by
      have : Cond.Holds σ (v 2 =' k 1) ↔ w = 1 := by
        simp only [Cond.Holds,ew.2.1,e1.2.1]; simp
      exact this.mp h
    refine IEnds.set e1.1 e1.2.2 (by simp [Cond.cost,Expr.cost]) ⟨by simp [Expr.val,hw],
      fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
  · have hw : w ≠ 1 := by
      have : Cond.Holds σ (v 2 =' k 1) ↔ w = 1 := by
        simp only [Cond.Holds,ew.2.1,e1.2.1]; simp
      exact fun h' => h (this.mpr h')
    refine IEnds.set e0.1 e0.2.2 (by simp [Cond.cost,Expr.cost]) ⟨by simp [Expr.val,hw],
      fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩

end Loop

/-! ## Index bounds -/

theorem l2wbr_digits_lt (k : ℕ) (f : Fin k → ℕ) (hf : ∀ j, f j < 12) :
    ∑ j : Fin k, f j*12^j.val < 12^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun j => f j.castSucc) (fun j => hf _)
    simp only [Fin.val_castSucc,Fin.val_last] at this ⊢
    have h := Nat.mul_le_mul_right (12^k) (show f (Fin.last k) ≤ 11 by have := hf (Fin.last k); omega)
    rw [pow_succ]
    omega

theorem l2wbr_outerIdx_lt {k : ℕ} (o : LowRunOuterLetters k) : l2wbvOuterIdx o < 12^k := by
  unfold l2wbvOuterIdx
  refine l2wbr_digits_lt k (fun j => 3*(o (.inl j)).val+(o (.inr j)).val) fun j => ?_
  have h1 : (o (.inl j)).val < 4 := (o (.inl j)).isLt
  have h2 : (o (.inr j)).val < 3 := (o (.inr j)).isLt
  omega

theorem l2wbr_geom (n : ℕ) : (∑ j ∈ Finset.range n, 2^j)+1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem l2wbr_chMask_lt {M : ℕ} (ch : Finset (LowRunSite M)) : l2wbvChMask ch < 4^M := by
  unfold l2wbvChMask
  have h1 : ∑ i ∈ ch, 2^l2wbvSiteBit i ≤ ∑ i : LowRunSite M, 2^l2wbvSiteBit i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ i : LowRunSite M, 2^l2wbvSiteBit i =
      (∑ j ∈ Finset.range M, 2^j)+2^M*∑ j ∈ Finset.range M, 2^j := by
    rw [Fintype.sum_sum_type]
    simp only [l2wbvSiteBit,Sum.elim_inl,Sum.elim_inr,pow_add,Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j),Fin.sum_univ_eq_sum_range (fun j => 2^M*2^j)]
  have h3 := l2wbr_geom M
  have h4 : (4 : ℕ)^M = 2^M*2^M := by rw [← mul_pow]; norm_num
  rw [h4]
  generalize ∑ j ∈ Finset.range M, 2^j = S at h2 h3
  rw [← h3] at h4 ⊢
  nlinarith

/-! ## The glue -/

/-- The roots library: driver, `clog₄`, `ceil`, copy, stage. -/
def l2wbrLib (Cc : L2WBRCopy) (Cs : L2WBRStage) (base : ℕ) : Program :=
  [l2wbrDriver (base+1) (base+2) (base+3+Cc.entry) (base+3+(Cc.lib (base+3)).length+Cs.entry),
    pcClog4Body,pcCeilBody] ++ Cc.lib (base+3) ++ Cs.lib (base+3+(Cc.lib (base+3)).length)

theorem l2wbrLib_installed (Cc : L2WBRCopy) (Cs : L2WBRStage) {P : Program} {base : ℕ}
    (h : Installed P base (l2wbrLib Cc Cs base)) :
    P[base+0]? = some (l2wbrDriver (base+1) (base+2) (base+3+Cc.entry)
      (base+3+(Cc.lib (base+3)).length+Cs.entry)) ∧
    P[base+1]? = some pcClog4Body ∧ P[base+2]? = some pcCeilBody ∧
    Installed P (base+3) (Cc.lib (base+3)) ∧
    Installed P (base+3+(Cc.lib (base+3)).length) (Cs.lib (base+3+(Cc.lib (base+3)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbrLib])]; simp [l2wbrLib],
    by rw [h 1 (by simp [l2wbrLib])]; simp [l2wbrLib],
    by rw [h 2 (by simp [l2wbrLib])]; simp [l2wbrLib],?_,?_⟩
  · intro i hi
    have := h (3+i) (by simp [l2wbrLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbrLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 3+i-(0+1+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (3+(Cc.lib (base+3)).length+i) (by simp [l2wbrLib] at hi ⊢; omega)
    rw [show base+(3+(Cc.lib (base+3)).length+i) = base+3+(Cc.lib (base+3)).length+i by omega] at this
    rw [this,l2wbrLib,List.getElem?_append_right (by simp; omega)]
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
# L2 writer, raw bands: the band source (part Src), word and scratch
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The scratch: three header words, the table, and the leaf's slack. -/
def l2wbvSrcScratch (pars : List ℕ) : ℕ :=
  3+16^(l2wbrMid pars+l2wbrOut pars)+6*parP pars+16

/-- The word: `n²p²·16^{M+k}` and the constants. -/
def l2wbvSrcWord (pars : List ℕ) : ℕ :=
  2*(parN pars+1)^2*(parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars)+21000+
    11107*(l2wbrMid pars+l2wbrOut pars)

theorem l2wbvSrcWord_poly : ∃ s k : ℕ, ∀ pars, l2wbvSrcWord pars ≤ polyBound s k pars := by
  refine ⟨60,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hn := l2wbr_get_le pars 0
  have hp := l2wbr_get_le pars 3
  change parN pars+1 ≤ _ at hn
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) hn
  unfold l2wbvSrcWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hn hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h16 hM ⊢
  have hL : l2wbrMid pars+l2wbrOut pars ≤ 11*A := by omega
  have e1 : 2*(parN pars+1)^2*(parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars) ≤ 2*Q^2*Q^2*A^22 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2))
      (Nat.pow_le_pow_left hp 2)) h16
  have e2 : 2*Q^2*Q^2*A^22 ≤ 2*5^22*Q^48 := by
    calc 2*Q^2*Q^2*A^22 = 2*Q^4*A^22 := by ring
      _ ≤ 2*Q^4*(5*Q^2)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 22)
      _ = 2*5^22*Q^48 := by ring
  have e3 : 11107*(l2wbrMid pars+l2wbrOut pars) ≤ 610885*Q^2 := by omega
  have e5 : Q^2 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e7 : Q^48 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^22 = 2384185791015625 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  nlinarith

theorem l2wbvSrcScratch_poly : ∃ s k : ℕ, ∀ pars, l2wbvSrcScratch pars ≤ polyBound s k pars := by
  refine ⟨60,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hp := l2wbr_get_le pars 3
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbvSrcScratch polyBound
  generalize (pars.map (·+1)).prod = Q at hA hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h16 hM ⊢
  have e2 : A^22 ≤ 5^22*Q^44 := by
    calc A^22 ≤ (5*Q^2)^22 := Nat.pow_le_pow_left hA 22
      _ = 5^22*Q^44 := by ring
  have e5 : Q ≤ Q^50 := by simpa using Nat.pow_le_pow_right hQ (by norm_num : 1 ≤ 50)
  have e7 : Q^44 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^22 = 2384185791015625 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  nlinarith

theorem src_word_le (n p F : ℕ) (hF : 1 ≤ F) :
    n ≤ 2*(n+1)^2*(p+1)^2*F ∧ p ≤ 2*(n+1)^2*(p+1)^2*F ∧ n*n ≤ 2*(n+1)^2*(p+1)^2*F ∧
    F ≤ 2*(n+1)^2*(p+1)^2*F ∧ n*F ≤ 2*(n+1)^2*(p+1)^2*F ∧
    (n+1)*(F+1) ≤ 2*(n+1)^2*(p+1)^2*F ∧ 4*p+1 ≤ 2*(n+1)^2*(p+1)^2*F := by
  have hN : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ (p+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hNP : 1 ≤ (n+1)^2*(p+1)^2 := Nat.mul_pos hN hP
  have e : 2*(n+1)^2*(p+1)^2*F = 2*((n+1)^2*(p+1)^2)*F := by ring
  rw [e]
  have hNPF : (n+1)^2*(p+1)^2 ≤ (n+1)^2*(p+1)^2*F := Nat.le_mul_of_pos_right _ hF
  have h1 : (n+1)^2 ≤ (n+1)^2*(p+1)^2 := Nat.le_mul_of_pos_right _ hP
  have h2 : (p+1)^2 ≤ (n+1)^2*(p+1)^2 := Nat.le_mul_of_pos_left _ hN
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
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
# L2 writer, vec, sort: the code and its loops

`l2vsBody pR` from `[r, lay, d₁, e]` (registers: `4 sh, 5 m, 6 dk, 7 kt, 8 ord, 9 cnt, 10 nb,
11 max, 12/13 loop counters, 14/15 bases, 16 mt, 17 sb, 18 ns, 19 temp, 20 flag`):

* `sh = M(M(lay+1)+4)` (header word `T` of B1), `m = M(d₁+1)`, `dk = M(d₁+2)`;
* layout `so = e | kt = e+4 (8m) | ord = kt+8m (2m) | cnt = ord+2m (nb+1) | mt = cnt+nb+1 (nb) |
  sb = mt+nb (m+1)`, `f = sb+m+1`;
* the digits of every key into `kt` (raw words `0 … 5, 10, 11`) and their maximum (`l2vsKey`);
  `nb = max+1`; the table `mt[t] = t % sh` (`l2vsTabStep`); digit 7 `:= mt[digit 7]` (`l2vsFix`);
* the word radix sort of the keys (8 passes, `l2bkRadixBody`) into `ord`;
* the breaks of the sorted digit vectors into `sb` (`l2vsScan`), and the record `[f, ns, ord, sb]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Code -/

/-- `L19 := src; mem[dst] := L19; L11 := max L11 L19`. -/
def l2vsPut (src dst : Expr) : Stmt :=
  .set 19 src ;; .store dst (v 19) ;; .ite (v 11 <' v 19) (.set 11 (v 19)) .skip

/-- The digits of key `v 13`: raw words `0 … 5`, then `10, 11`. -/
def l2vsKey : Stmt :=
  .set 14 (v 6 +' k 15 *' v 13) ;;
  .set 15 (v 7 +' k 8 *' v 13) ;;
  Stmt.for 12 (k 6) (l2vsPut (M (v 14 +' v 12)) (v 15 +' v 12)) ;;
  Stmt.for 12 (k 2) (l2vsPut (M (v 14 +' k 10 +' v 12)) (v 15 +' k 6 +' v 12))

/-- Table entry `v 12`: `mt[t] := cur; cur := (cur+1) mod sh`. -/
def l2vsTabStep : Stmt :=
  .store (v 16 +' v 12) (v 18) ;; .set 18 (v 18 +' k 1) ;; .ite (v 18 =' v 4) (.set 18 (k 0)) .skip

/-- Digit 7 of key `v 13`: `kt[8i+7] := mt[kt[8i+7]]`. -/
def l2vsFix : Stmt :=
  .set 15 (v 7 +' k 8 *' v 13) ;; .store (v 15 +' k 7) (M (v 16 +' M (v 15 +' k 7)))

/-- Compare digit `v 12` of the records at `v 14` and `v 15`. -/
def l2vsCmp : Stmt := .ite (M (v 14 +' v 12) =' M (v 15 +' v 12)) .skip (.set 20 (k 1))

/-- Scan step `v 13`: a break at `j+1` if the digits of `π(j+1)` and `π j` differ. -/
def l2vsScanStep : Stmt :=
  .set 14 (v 7 +' k 8 *' M (v 8 +' v 13 +' k 1)) ;;
  .set 15 (v 7 +' k 8 *' M (v 8 +' v 13)) ;;
  .set 20 (k 0) ;;
  Stmt.for 12 (k 8) l2vsCmp ;;
  .ite (v 20 =' k 0) .skip (.store (v 17 +' v 18) (v 13 +' k 1) ;; .set 18 (v 18 +' k 1))

/-- The break scan: the bucket starts at `sb`, their number in `v 18`, then `m`. -/
def l2vsScan : Stmt :=
  .ite (v 5 =' k 0) (.store (v 17) (k 0) ;; .set 18 (k 0))
    (.store (v 17) (k 0) ;; .set 18 (k 1) ;; Stmt.for 13 (v 5 -' k 1) l2vsScanStep ;;
      .store (v 17 +' v 18) (v 5))

/-- The prelude: `sh, m, dk`, the layout and `max := 0`. -/
def l2vsPre : Stmt :=
  .set 4 (M (M (v 1 +' k 1) +' k 4)) ;;
  .set 5 (M (v 2 +' k 1)) ;;
  .set 6 (M (v 2 +' k 2)) ;;
  .set 7 (v 3 +' k 4) ;;
  .set 8 (v 7 +' k 8 *' v 5) ;;
  .set 9 (v 8 +' k 2 *' v 5) ;;
  .set 11 (k 0)

/-- The middle: `nb`, `mt`, `sb`, `cur := 0`. -/
def l2vsMid : Stmt :=
  .set 10 (v 11 +' k 1) ;;
  .set 16 (v 9 +' v 10 +' k 1) ;;
  .set 17 (v 16 +' v 10) ;;
  .set 18 (k 0)

/-- The record `[f, ns, ord, sb]` at `e`. -/
def l2vsRec : Stmt :=
  .store (v 3) (v 17 +' v 5 +' k 1) ;;
  .store (v 3 +' k 1) (v 18) ;;
  .store (v 3 +' k 2) (v 8) ;;
  .store (v 3 +' k 3) (v 17) ;;
  .set 0 (v 3)

def l2vsBody (pR : ℕ) : Stmt :=
  l2vsPre ;;
  Stmt.for 13 (v 5) l2vsKey ;;
  l2vsMid ;;
  Stmt.for 12 (v 10) l2vsTabStep ;;
  Stmt.for 13 (v 5) l2vsFix ;;
  .call pR [v 5, v 7, k 8, v 9, v 10, v 8] 21 ;;
  l2vsScan ;;
  l2vsRec

def l2vsLib (base : ℕ) : Program :=
  [l2vsBody (base+1),l2bkRadixBody 8 (base+2) (base+3),countSortBody,copyBody]

theorem l2vsLib_get {P : Program} {base : ℕ} (h : Installed P base (l2vsLib base)) :
    P[base]? = some (l2vsBody (base+1)) ∧ P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)) ∧
      P[base+2]? = some countSortBody ∧ P[base+3]? = some copyBody := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [l2vsLib] using h 0 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 1 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 2 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 3 (by simp [l2vsLib])

/-! ## Rules -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.l2vsIteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za < zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem IEnds.l2vsIteEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za = zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za = zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a =' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za = zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za = zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

/-- A last `x := e`. -/
theorem IEnds.l2vsSetL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop} {z : ℤ}
    (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- A last `mem[a] := e`. -/
theorem IEnds.l2vsStoreL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- Sequencing with a named middle predicate. -/
theorem IEnds.l2vsSeq {σ : State} {r : Set ℤ} {T T₁ : ℕ} {s₁ s₂ : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q)
    (hT : T₁ ≤ T) : IEnds lim P d (s₁ ;; s₂) σ r T Q :=
  IEnds.seq T₁ h₁ h₂ hT

end Rules

/-! ## The put loops -/

section Put

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2vsPut_iends {σ : State} {r : Set ℤ} {src dst : Expr} {w : ℤ} {b : ℕ}
    (hs : ESR lim σ r src w)
    (hd : ∀ σ' : State, (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → ESR lim σ' r dst b)
    (hb : b < lim.space) :
    IEnds lim P d (l2vsPut src dst) σ r (src.cost+dst.cost+9) fun σ' r' =>
      σ'.mem = Function.update σ.mem b w ∧ r' = insert (b : ℤ) r ∧ σ'.loc 11 = max (σ.loc 11) w ∧
        ∀ y, y ≠ 11 → y ≠ 19 → σ'.loc y = σ.loc y := by
  unfold l2vsPut
  refine IEnds.setG hs (by omega) fun σ1 h19 hl1 hm1 => ?_
  have hd1 := hd σ1 hl1 hm1
  refine IEnds.storeG hd1 (ESR.var h19) hb (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
  have h11 : σ2.loc 11 = σ.loc 11 := by rw [hl2]; exact hl1 11 (by omega)
  have h19' : σ2.loc 19 = w := by rw [hl2]; exact h19
  have hmem : σ2.mem = Function.update σ.mem b w := by
    funext y; by_cases hy : y = b
    · subst hy; simp [hm2]
    · simp [Function.update_apply,hy,ho2 y hy,hm1]
  refine IEnds.l2vsIteLt (ESR.var h11) (ESR.var h19') (fun hlt => ?_) (fun hlt => ?_)
    (by simp only [Expr.cost]; omega)
  · refine IEnds.l2vsSetL (ESR.var h19') (by simp only [Expr.cost]; omega) fun σ3 h3 hl3 hm3 => ?_
    refine ⟨hm3.trans hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h3,max_eq_right hlt.le]
    · rw [hl3 y hy1,hl2]; exact hl1 y hy2
  · refine IEnds.skip ⟨hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h11,max_eq_left (not_lt.mp hlt)]
    · rw [hl2]; exact hl1 y hy2

/-- The put loop `for 12 < n: put src dst`, writing `w t` to `b0+t`. -/
theorem l2vsPuts_iends {σ : State} {r : Set ℤ} {n b0 A : ℕ} {src dst : Expr} (w : ℕ → ℤ)
    (hn : (n : ℤ) ≤ lim.word) (hb : b0+n ≤ lim.space) (hA : A ≤ b0)
    (hs : ∀ (t : ℕ) (σ' : State) (r' : Set ℤ), t < n → σ'.loc 12 = t →
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) → (∀ z < A, σ'.mem z = σ.mem z) →
      r ⊆ r' → ESR lim σ' r' src (w t) ∧ ESR lim σ' r' dst ((b0+t : ℕ) : ℤ))
    (hsc : src.cost ≤ 8) (hdc : dst.cost ≤ 8) :
    IEnds lim P d (Stmt.for 12 (k n) (l2vsPut src dst)) σ r (33*n+6) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t < n, σ'.mem (b0+t) = w t) ∧ (∀ z, (z < b0 ∨ b0+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t < n, ((b0+t : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t < n, w t ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t < n, w t ≤ K) → σ'.loc 11 ≤ K) := by
  refine IEnds.for (fun t σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t' < t, σ'.mem (b0+t') = w t') ∧ (∀ z, (z < b0 ∨ b0+t ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t' < t, ((b0+t' : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t' < t, w t' ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t' < t, w t' ≤ K) → σ'.loc 11 ≤ K))
    n (src.cost+dst.cost+9) ?_ ?_ ?_ ?_ hn ?_
  · refine ⟨fun y h1 h2 h3 => by simp [Function.update_apply,h2],fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega),by simp [Function.update_apply],
      fun t ht => absurd ht (by omega),fun K hK _ => by simpa [Function.update_apply] using hK⟩
  · rintro t σ1 r1 ht h12 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have hmA : ∀ z < A, σ1.mem z = σ.mem z := fun z hz => i3 z (Or.inl (by omega))
    obtain ⟨hS,-⟩ := hs t σ1 r1 ht h12 i1 hmA i4
    refine (l2vsPut_iends (b := b0+t) hS (fun σ' hl hm => (hs t σ' r1 ht (by rw [hl 12 (by omega)]; exact h12)
      (fun y a1 a2 a3 => by rw [hl y a3]; exact i1 y a1 a2 a3) (fun z hz => by rw [hm]; exact hmA z hz) i4).2)
      (by omega)).mono le_rfl ?_
    rintro σ2 r2 ⟨m2,rfl,l11,lo⟩
    have h12' : σ2.loc 12 = t := by rw [lo 12 (by omega) (by omega)]; exact h12
    refine ⟨h12',fun y a1 a2 a3 => ?_,fun t' ht' => ?_,fun z hz => ?_,?_,fun t' ht' => ?_,?_,fun t' ht' => ?_,
      fun K hK hw => ?_⟩
    · simp only [Function.update_apply,if_neg a2]; rw [lo y a1 a3]; exact i1 y a1 a2 a3
    · simp only; rw [m2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · rw [Function.update_of_ne (by omega)]; exact i2 t' h
      · simp
    · simp only; rw [m2,Function.update_of_ne (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact Set.mem_insert_of_mem _ (i5 t' h)
      · exact Set.mem_insert _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact i6.trans (le_max_left _ _)
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact (i7 t' h).trans (le_max_left _ _)
      · exact le_max_right _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact max_le (i8 K hK fun t' h => hw t' (by omega)) (hw t (by omega))
  · rintro σ' r' - ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    exact ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
  · intro t σ' r' _ _ _
    exact ⟨hn,rfl,trivial⟩
  · simp only [Expr.cost]; nlinarith

end Put

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the code

The gate tables of a cell. Per good block `Q` (mask `m`, bits `qb`), the table `G` of the regional
translation test over the `2^M` addresses is built by enumerating the subsets `y ⊆ Q` of the `W`
sites (`gtab`), then every gate is `G[h] = 1 ∧ ∀ t < ti, G[h ⊕ S_ti ⊕ S_t] = 0` (`gate`).

Library (relative to `base`): `0 top, 1 outer, 2 gtab, 3 gate, 4 img, 5 ok, 6 sub, 7 xor3,
8 bits, 9 pw, 10 div`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `[dst, n]`: `mem[dst+i] := 2^i` for `i ≤ n`. -/
def l2gPwBody : Stmt :=
  .store (v 0) (k 1) ;;
  Stmt.for 2 (v 1) (.store (v 0 +' v 2 +' k 1) (M (v 0 +' v 2) +' M (v 0 +' v 2)))

/-- `[v, pw, dst, n]`: `mem[dst+i] := bit i of v` for `i < n` (`v < 2^n`). -/
def l2gBitsBody : Stmt :=
  Stmt.for 4 (v 3) (
    .set 5 (v 3 -' v 4 -' k 1) ;;
    .set 6 (M (v 1 +' v 5)) ;;
    .ite (v 0 <' v 6) (.store (v 2 +' v 5) (k 0))
      (.store (v 2 +' v 5) (k 1) ;; .set 0 (v 0 -' v 6)))

/-- `[pw, a, b, c, n] ↦ Σ_{i<n} (a_i ⊕ b_i ⊕ c_i) 2^i`. -/
def l2gXorBody : Stmt :=
  .set 6 (k 0) ;;
  Stmt.for 5 (v 4) (
    .set 7 (M (v 1 +' v 5) +' M (v 2 +' v 5) +' M (v 3 +' v 5)) ;;
    .ite (v 7 <' k 2) .skip (.set 7 (v 7 -' k 2)) ;;
    .set 6 (v 6 +' v 7 *' M (v 0 +' v 5))) ;;
  .set 0 (v 6)

/-- `[pw, yb, g1, M, W] ↦ Σ_{i<M} (⊕_q yb_q Γ_{iq}) 2^i`. -/
def l2gImgBody : Stmt :=
  .set 7 (k 0) ;;
  Stmt.for 5 (v 3) (
    .set 8 (k 0) ;;
    Stmt.for 6 (v 4) (
      .set 9 (M (v 1 +' v 6) *' M (v 2 +' v 5 *' v 4 +' v 6)) ;;
      .set 8 (v 8 +' v 9 -' k 2 *' v 8 *' v 9)) ;;
    .set 7 (v 7 +' v 8 *' M (v 0 +' v 5))) ;;
  .set 0 (v 7)

/-- `[yb, rb, rc, W, cp] ↦ [∀ r < rc, Σ_q yb_q rb_{rW+q} ≤ mem[cp+3r]]`. -/
def l2gOkBody : Stmt :=
  .set 8 (k 1) ;;
  Stmt.for 5 (v 2) (
    .set 7 (k 0) ;;
    Stmt.for 6 (v 3) (.set 7 (v 7 +' M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6))) ;;
    .ite (M (v 4 +' k 3 *' v 5) <' v 7) (.set 8 (k 0)) .skip) ;;
  .set 0 (v 8)

/-- `[yb, qb, W] ↦ [∀ q < W, yb_q ≤ qb_q]`. -/
def l2gSubBody : Stmt :=
  .set 3 (k 1) ;;
  Stmt.for 4 (v 2) (.ite (M (v 1 +' v 4) <' M (v 0 +' v 4)) (.set 3 (k 0)) .skip) ;;
  .set 0 (v 3)

/-- `[pw, qb, yb, g1, rb, rc, cp, G, M, W]`: zero `G` and set `G[img y] := 1` for good `y ⊆ Q`. -/
def l2gTabBody (pBits pSub pOk pImg : ℕ) : Stmt :=
  Stmt.for 10 (M (v 0 +' v 8)) (.store (v 7 +' v 10) (k 0)) ;;
  Stmt.for 10 (M (v 0 +' v 9)) (
    .call pBits [v 10, v 0, v 2, v 9] 11 ;;
    .call pSub [v 2, v 1, v 9] 11 ;;
    .ite (v 11 =' k 1) (
      .call pOk [v 2, v 4, v 5, v 9, v 6] 11 ;;
      .ite (v 11 =' k 1)
        (.call pImg [v 0, v 2, v 3, v 8, v 9] 12 ;; .store (v 7 +' v 12) (k 1)) .skip)
      .skip)

/-- `[pw, G, sp, ti, outp, hb, sib, stb, M]`: `mem[outp+h] := G[h] ∧ ∀ t<ti, ¬G[h⊕S_ti⊕S_t]`. -/
def l2gGateBody (pBits pXor : ℕ) : Stmt :=
  .call pBits [M (v 2 +' v 3), v 0, v 6, v 8] 13 ;;
  Stmt.for 9 (M (v 0 +' v 8)) (
    .call pBits [v 9, v 0, v 5, v 8] 13 ;;
    .set 11 (M (v 1 +' v 9)) ;;
    Stmt.for 10 (v 3) (
      .call pBits [M (v 2 +' v 10), v 0, v 7, v 8] 13 ;;
      .call pXor [v 0, v 5, v 6, v 7, v 8] 12 ;;
      .ite (M (v 1 +' v 12) =' k 1) (.set 11 (k 0)) .skip) ;;
    .store (v 4 +' v 9) (v 11))

/-- `[pw, sc, B, qb, yb, g1, rb, rc, cp, G, M, W, sp, ti, outp, hb, sib, stb]`. -/
def l2gOuterBody (pBits pTab pGate : ℕ) : Stmt :=
  Stmt.for 18 (v 2) (
    .call pBits [M (v 1 +' v 18), v 0, v 3, v 11] 19 ;;
    .call pTab [v 0, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 19 ;;
    .call pGate [v 0, v 9, v 12, v 13, v 14 +' v 18 *' M (v 0 +' v 10), v 15, v 16, v 17, v 10] 19)

/-- `[lay, g1, sc, B, w, i, j, g] ↦ gt`. -/
def l2gTopBody (pOuter pBits pPw pDiv : ℕ) : Stmt :=
  .set 8 (M (v 0 +' k 10)) ;;
  .set 9 (M (v 8 +' k 12)) ;;
  .set 10 (M (v 0 +' k 1)) ;;
  .set 11 (M (v 10 +' k 3)) ;;
  .call pDiv [v 11, k 2] 11 ;;
  .call pDiv [k 10107 *' v 11 +' k 999, k 1000] 12 ;;
  .set 13 (M (v 9 +' k 4)) ;;
  .set 14 (M (v 9 +' k 5)) ;;
  .ite (v 4 =' k 1)
    (.set 15 (M (v 9 +' k 3)) ;; .set 16 (v 6) ;; .set 17 (v 14 +' k 2))
    (.set 15 (M (v 9 +' k 2)) ;; .set 16 (v 5) ;; .set 17 (v 14 +' k 1)) ;;
  .set 18 (v 7) ;;
  .call pPw [v 18, v 12] 29 ;;
  .set 19 (v 18 +' v 12 +' k 1) ;;
  .set 20 (v 19 +' v 12) ;;
  .set 21 (v 20 +' v 12) ;;
  .set 22 (v 21 +' v 11) ;;
  .set 23 (v 22 +' v 11) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 13 *' v 12) ;;
  .set 26 (v 25 +' M (v 18 +' v 11)) ;;
  .set 27 (v 26 +' k 1) ;;
  Stmt.for 28 (v 13) (.call pBits [M (v 14 +' k 3 *' v 28), v 18, v 24 +' v 28 *' v 12, v 12] 29) ;;
  .call pOuter [v 18, v 2, v 3, v 19, v 20, v 1, v 24, v 13, v 17, v 25, v 11, v 12, v 15, v 16, v 27,
    v 21, v 22, v 23] 29 ;;
  .set 29 (v 27 +' v 3 *' M (v 18 +' v 11)) ;;
  .store (v 26) (v 29) ;;
  .set 0 (v 26)

/-- The library at `base`. -/
def l2gLib (base : ℕ) : Program :=
  [l2gTopBody (base+1) (base+8) (base+9) (base+10),
   l2gOuterBody (base+8) (base+2) (base+3),
   l2gTabBody (base+8) (base+6) (base+5) (base+4),
   l2gGateBody (base+8) (base+7),
   l2gImgBody, l2gOkBody, l2gSubBody, l2gXorBody, l2gBitsBody, l2gPwBody, l2wbvDivBody]

theorem l2gLib_get {P : Program} {base : ℕ} (h : Installed P base (l2gLib base)) :
    P[base]? = some (l2gTopBody (base+1) (base+8) (base+9) (base+10)) ∧
    P[base+1]? = some (l2gOuterBody (base+8) (base+2) (base+3)) ∧
    P[base+2]? = some (l2gTabBody (base+8) (base+6) (base+5) (base+4)) ∧
    P[base+3]? = some (l2gGateBody (base+8) (base+7)) ∧
    P[base+4]? = some l2gImgBody ∧ P[base+5]? = some l2gOkBody ∧ P[base+6]? = some l2gSubBody ∧
    P[base+7]? = some l2gXorBody ∧ P[base+8]? = some l2gBitsBody ∧ P[base+9]? = some l2gPwBody ∧
    P[base+10]? = some l2wbvDivBody := by
  have c (i : ℕ) (hi : i < 11) : P[base+i]? = (l2gLib base)[i]? := h i (by simpa [l2gLib] using hi)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [l2gLib] using c 0 (by omega)
  all_goals first
    | simpa [l2gLib] using c 1 (by omega) | simpa [l2gLib] using c 2 (by omega)
    | simpa [l2gLib] using c 3 (by omega) | simpa [l2gLib] using c 4 (by omega)
    | simpa [l2gLib] using c 5 (by omega) | simpa [l2gLib] using c 6 (by omega)
    | simpa [l2gLib] using c 7 (by omega) | simpa [l2gLib] using c 8 (by omega)
    | simpa [l2gLib] using c 9 (by omega) | simpa [l2gLib] using c 10 (by omega)


/-! ## Memory predicates -/

/-- `mem[p+t] = f t` and live, for `t < n`. -/
def GRd (μ : ℕ → ℤ) (r : Set ℤ) (p n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ t < n, μ (p+t) = f t ∧ ((p+t : ℕ) : ℤ) ∈ r

/-- The words `p … p+n-1` were written with `f`, everything else is kept. -/
def GWr (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (p n : ℕ) (f : ℕ → ℤ) : Prop :=
  (∀ t < n, μ' (p+t) = f t) ∧ (∀ z, (z < p ∨ p+n ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
    ∀ t < n, ((p+t : ℕ) : ℤ) ∈ r'

theorem GWr.rd {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n : ℕ} {f : ℕ → ℤ} (h : GWr μ μ' r r' p n f) :
    GRd μ' r' p n f := fun t ht => ⟨h.1 t ht,h.2.2.2 t ht⟩

/-- Reading an array that is disjoint from a write. -/
theorem GRd.of_wr {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n q m : ℕ} {f g : ℕ → ℤ}
    (h : GRd μ r q m g) (hw : GWr μ μ' r r' p n f) (hd : q+m ≤ p ∨ p+n ≤ q) : GRd μ' r' q m g :=
  fun t ht => ⟨by rw [hw.2.1 _ (by omega)]; exact (h t ht).1,hw.2.2.1 (h t ht).2⟩

theorem GRd.mono {μ : ℕ → ℤ} {r r' : Set ℤ} {p n m : ℕ} {f : ℕ → ℤ} (h : GRd μ r p n f)
    (hr : r ⊆ r') (hm : m ≤ n) : GRd μ r' p m f := fun t ht => ⟨(h t (by omega)).1,hr (h t (by omega)).2⟩


/-- Extending a written range downward by one word. -/
theorem GWr.cons {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f f' : ℕ → ℤ} {b : ℤ}
    (h : GWr μ μ2 r r2 (p+1) m f) (hb : μ3 p = b) (ho : ∀ z, z ≠ p → μ3 z = μ2 z)
    (hf0 : f' 0 = b) (hfs : ∀ t < m, f' (t+1) = f t) :
    GWr μ μ3 r (insert (p : ℤ) r2) p (m+1) f' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · rcases t with _ | t
    · simpa [hf0] using hb
    · rw [hfs t (by omega),ho _ (by omega),show p+(t+1) = p+1+t by omega]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · rcases t with _ | t
    · simp
    · exact Set.mem_insert_of_mem _ (by simpa [show p+(t+1) = p+1+t by omega] using h4 t (by omega))

/-- One step of the bit extraction by comparison. -/
theorem l2g_bit_step (v ii : ℕ) :
    (v % 2^(ii+1) < 2^ii ↔ v / 2^ii % 2 = 0) ∧ (v / 2^ii % 2 = 0 → v % 2^(ii+1) = v % 2^ii) ∧
    (v / 2^ii % 2 = 1 → v % 2^(ii+1) - 2^ii = v % 2^ii) := by
  have h := Nat.mod_pow_succ (x := v) (b := 2) (k := ii)
  have h1 : v / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : v % 2^ii < 2^ii := Nat.mod_lt _ (by positivity)
  have hw : 0 < 2^ii := by positivity
  generalize v / 2^ii % 2 = b at *
  generalize v % 2^ii = c at *
  generalize v % 2^(ii+1) = u at *
  generalize 2^ii = w at *
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> simp at h <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the bits of a number `[nv, pw, dst, n] ↦ (bit_i nv)_{i<n}`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The bit `i` of `nv`. -/
def l2gBit (nv i : ℕ) : ℕ := nv / 2^i % 2

theorem l2gBits_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gBitsBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst n : ℕ} (hv : nv < 2^n)
    (hpw : GRd μ r pw n (fun t => ((2^t : ℕ) : ℤ))) (hpws : pw+n ≤ lim.space)
    (hdst : dst+n ≤ lim.space) (hdis : dst+n ≤ pw ∨ pw+n ≤ dst)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(nv : ℤ),(pw : ℤ),(dst : ℤ),(n : ℤ)] μ r (32*n+6)
      fun _ μ' r' => GWr μ μ' r r' dst n (fun t => ((l2gBit nv t : ℕ) : ℤ)) := by
  refine IMeets.of_body hP ?_
  unfold l2gBitsBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^n → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hnn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  set σ0 : State := ⟨frame [(nv : ℤ),(pw : ℤ),(dst : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = nv := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = pw := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = dst := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = n := by simp [hσ0,frame]
  refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = ((nv % 2^(n-j) : ℕ) : ℤ) ∧ σ'.loc 1 = pw ∧
      σ'.loc 2 = dst ∧ σ'.loc 3 = n ∧
      GWr μ σ'.mem r r' (dst+(n-j)) j (fun t => ((l2gBit nv (n-j+t) : ℕ) : ℤ))) n (fun _ => 24)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_,by simpa using f1,by simpa using f2,by simpa using f3,fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
    simp [f0, Nat.mod_eq_of_lt hv]
  · rintro j σ2 r2 hj h4 ⟨i0,i1,i2,i3,hgw⟩
    obtain ⟨ii,hii⟩ : ∃ ii, ii = n-j-1 := ⟨_,rfl⟩
    have hnj : n-j = ii+1 := by omega
    rw [hnj] at i0 hgw
    have hpw2 : GRd σ2.mem r2 pw n (fun t => ((2^t : ℕ) : ℤ)) :=
      GRd.of_wr hpw (show GWr μ σ2.mem r r2 (dst+(ii+1)) j _ from hgw) (by omega)
    have hp6 := hpw2 ii (by omega)
    obtain ⟨b1,b2,b3⟩ := l2g_bit_step nv ii
    have hmod : nv % 2^(ii+1) < 2^(ii+1) := Nat.mod_lt _ (by positivity)
    have hp2 : 2^(ii+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine IEnds.setG (x := 5) (z := ((ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ3 h5 hl3 hm3 => ?_
    · rw [hii]
      exact ESR.subN (ESR.subN (ESR.var i3) (ESR.var h4) (by omega) (hW _ (by omega)))
        (ESR.const (n := 1) (by have := hWn 1 Nat.one_le_two_pow; exact this)) (by omega) (hWn _ (by omega))
    have j0 : σ3.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = pw := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = dst := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = n := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = j := by rw [hl3 4 (by omega)]; exact h4
    have hm3' : σ3.mem = σ2.mem := hm3
    refine IEnds.setG (x := 6) (z := ((2^ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ4 h6 hl4 hm4 => ?_
    · exact ESR.load (ESR.addN (ESR.var j1) (ESR.var h5) (hW _ (by omega))) (by omega)
        (by rw [hm3']; exact hp6.1) hp6.2
    have k0 : σ4.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hl4 0 (by omega)]; exact j0
    have k1 : σ4.loc 1 = pw := by rw [hl4 1 (by omega)]; exact j1
    have k2 : σ4.loc 2 = dst := by rw [hl4 2 (by omega)]; exact j2
    have k3 : σ4.loc 3 = n := by rw [hl4 3 (by omega)]; exact j3
    have k4 : σ4.loc 4 = j := by rw [hl4 4 (by omega)]; exact j4
    have k5 : σ4.loc 5 = ii := by rw [hl4 5 (by omega)]; exact h5
    have hm4' : σ4.mem = σ2.mem := hm4.trans hm3'
    have hgw' : GWr μ σ4.mem r r2 (dst+ii+1) j (fun t => ((l2gBit nv (ii+1+t) : ℕ) : ℤ)) := by
      rw [hm4', show dst+ii+1 = dst+(ii+1) by omega]; exact hgw
    have hnj1 : n-(j+1) = ii := by omega
    have key : ∀ (σf : State) (rf : Set ℤ) (bv : ℕ), σf.loc 4 = j → σf.loc 0 = ((nv % 2^ii : ℕ) : ℤ) →
        σf.loc 1 = pw → σf.loc 2 = dst → σf.loc 3 = n → l2gBit nv ii = bv →
        σf.mem (dst+ii) = bv → (∀ z, z ≠ dst+ii → σf.mem z = σ4.mem z) →
        rf = insert ((dst+ii : ℕ) : ℤ) r2 →
        σf.loc 4 = j ∧ (Function.update σf.loc 4 ((j : ℤ)+1) 0 = ((nv % 2^(n-(j+1)) : ℕ) : ℤ) ∧
          Function.update σf.loc 4 ((j : ℤ)+1) 1 = pw ∧ Function.update σf.loc 4 ((j : ℤ)+1) 2 = dst ∧
          Function.update σf.loc 4 ((j : ℤ)+1) 3 = n ∧
          GWr μ σf.mem r rf (dst+(n-(j+1))) (j+1) (fun t => ((l2gBit nv (n-(j+1)+t) : ℕ) : ℤ))) := by
      intro σf rf bv q4 q0 q1 q2 q3 hb hm ho hr
      subst hr
      rw [hnj1]
      refine ⟨q4,?_,?_,?_,?_,?_⟩
      · simpa [Function.update_apply] using q0
      · simpa [Function.update_apply] using q1
      · simpa [Function.update_apply] using q2
      · simpa [Function.update_apply] using q3
      · refine GWr.cons (b := (bv : ℤ)) hgw' hm ho ?_ ?_
        · simp [← hb]
        · intro t ht; simp only [show ii+(t+1) = ii+1+t by omega]
    refine IEnds.l2vsIteLt (ESR.var k0) (ESR.var (by rw [h6]) : ESR lim σ4 r2 (v 6) ((2^ii : ℕ) : ℤ))
      (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
    · have hlt' : nv % 2^(ii+1) < 2^ii := by exact_mod_cast hlt
      have hb0 : l2gBit nv ii = 0 := b1.mp hlt'
      refine IEnds.l2vsStoreL (b := dst+ii) (ESR.addN (ESR.var k2) (ESR.var k5) (hW _ (by omega)))
        (ESR.const (n := 0) (by omega)) (by omega) (by simp only [Expr.cost]; omega) ?_
      intro σf hlf hmf hof
      refine key σf _ 0 (by rw [hlf]; exact k4) (by rw [hlf, k0, b2 hb0]) (by rw [hlf]; exact k1) (by rw [hlf]; exact k2)
        (by rw [hlf]; exact k3) hb0 (by simpa using hmf) hof rfl
    · have hlt' : ¬ nv % 2^(ii+1) < 2^ii := by exact_mod_cast hlt
      have hb1 : l2gBit nv ii = 1 := by
        have := (not_congr b1).mp hlt'
        have h2 : nv / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
        unfold l2gBit; omega
      refine IEnds.storeG (b := dst+ii) (ESR.addN (ESR.var k2) (ESR.var k5) (hW _ (by omega)))
        (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (by omega) (by simp only [Expr.cost]; omega) fun σf hlf hmf hof => ?_
      have f4 : σf.loc 4 = j := by rw [hlf]; exact k4
      have f0 : σf.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hlf]; exact k0
      have f6 : σf.loc 6 = ((2^ii : ℕ) : ℤ) := by rw [hlf]; exact h6
      refine IEnds.l2vsSetL (x := 0) (e := v 0 -' v 6) (z := ((nv % 2^ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) ?_
      · have := ESR.subN (lim := lim) (σ := σf) (r := insert ((dst+ii : ℕ) : ℤ) r2) (a := v 0) (b := v 6)
          (ESR.var f0) (ESR.var f6) (by omega) (hWn _ (by omega))
        have e : nv % 2^(ii+1) - 2^ii = nv % 2^ii := b3 hb1
        rw [e] at this; exact this
      · intro σg hg0 hlg hmg
        refine key σg _ 1 (by rw [hlg 4 (by omega)]; exact f4) hg0 (by rw [hlg 1 (by omega), hlf]; exact k1)
          (by rw [hlg 2 (by omega), hlf]; exact k2) (by rw [hlg 3 (by omega), hlf]; exact k3) hb1
          (by rw [hmg]; simpa using hmf) (fun z hz => by rw [hmg, hof z hz]) rfl
  · rintro σ' r' hl ⟨i0,i1,i2,i3,hgw⟩
    simpa using hgw
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,hgw⟩
    exact ⟨trivial,by simpa using i3,trivial⟩
  · exact hWn _ hnn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the regional cap test `[yb, rb, rc, W, cp] ↦ [∀ r < rc, Σ_q yb_q rb_{rW+q} ≤ cap_r]`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The count of region `r` over the first `j` sites. -/
def l2gDot (fy rbf : ℕ → ℕ) (W r j : ℕ) : ℕ := ∑ q ∈ Finset.range j, fy q * rbf (r*W+q)

theorem l2gDot_le {fy rbf : ℕ → ℕ} (hy : ∀ q, fy q ≤ 1) (hr : ∀ i, rbf i ≤ 1) (W r j : ℕ) :
    l2gDot fy rbf W r j ≤ j := by
  induction j with
  | zero => simp [l2gDot]
  | succ j ih =>
    have : l2gDot fy rbf W r (j+1) = l2gDot fy rbf W r j + fy j * rbf (r*W+j) := by
      simp [l2gDot, Finset.sum_range_succ]
    rw [this]
    have := hy j; have := hr (r*W+j)
    have : fy j * rbf (r*W+j) ≤ 1 := by nlinarith
    omega

set_option maxHeartbeats 8000000 in
theorem l2gOk_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gOkBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {yb rb rc W cp : ℕ} {fy rbf fcap : ℕ → ℕ}
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)))
    (hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r)
    (hy1 : ∀ q, fy q ≤ 1) (hr1 : ∀ i, rbf i ≤ 1)
    (hys : yb+W ≤ lim.space) (hrbs : rb+rc*W ≤ lim.space) (hcps : cp+3*rc ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(yb : ℤ),(rb : ℤ),(rc : ℤ),(W : ℤ),(cp : ℤ)] μ r (rc*(24*W+27)+10)
      fun ret μ' r' => ret = (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gOkBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ m : ℕ, m ≤ 3 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h3
  set σ0 : State := ⟨frame [(yb : ℤ),(rb : ℤ),(rc : ℤ),(W : ℤ),(cp : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = yb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = rb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = rc := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = cp := by simp [hσ0,frame]
  refine IEnds.setG (x := 8) (z := 1) (ESR.const (n := 1) (hk 1 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h8 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = yb := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = rb := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = rc := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = W := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = cp := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  clear hl1 hm1 f0 f1 f2 f3 f4
  refine IEnds.l2vsSeq (T₁ := rc*(24*W+27)+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧
      σ'.loc 8 = (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧
      σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
      rc (fun _ => 24*W+19) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,?_,hm1',rfl⟩
    simp [h8]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    subst hr
    have hjrc : j < rc := hj
    have hWs : W ≤ lim.space ∨ W = 0 := by
      rcases Nat.eq_zero_or_pos W with h | h
      · exact Or.inr h
      · left; nlinarith
    have hcj := hcap j hjrc
    refine IEnds.setG (x := 7) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h7 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = yb := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = rb := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = rc := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = cp := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j8 : σ3.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) := by
      rw [hl3 8 (by omega)]; exact i8
    have jm : σ3.mem = μ := hm3.trans im
    clear hl3 hm3 i0 i1 i2 i3 i4 i8 im h5
    refine IEnds.l2vsSeq (T₁ := 24*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
        σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧ σ'.loc 5 = j ∧
        σ'.loc 7 = ((l2gDot fy rbf W j W : ℕ) : ℤ) ∧
        σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r2)
      (IEnds.forVar (I := fun q σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
        σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧ σ'.loc 5 = j ∧
        σ'.loc 7 = ((l2gDot fy rbf W j q : ℕ) : ℤ) ∧
        σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r2)
        W (fun _ => 16) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simpa using j0,by simpa using j1,by simpa using j2,by simpa using j3,by simpa using j4,
        by simpa using j5,?_,by simpa using j8,jm,rfl⟩
      simp [l2gDot,h7]
    · rintro q σ5 r5 hq h6 ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      subst hr
      have hqW : q < W := hq
      have hjW : j*W+W ≤ rc*W := by nlinarith
      have hy' := hy q hqW
      have hr' := hrb (j*W+q) (by omega)
      have hdl := l2gDot_le hy1 hr1 W j q
      have hprod : fy q * rbf (j*W+q) ≤ 1 := by nlinarith [hy1 q, hr1 (j*W+q)]
      have lA : ESR lim σ5 r5 (M (v 0 +' v 6)) ((fy q : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var i0) (ESR.var h6) (hW _ (by omega))) (by omega) (by rw [im]; exact hy'.1) hy'.2
      have addr : ESR lim σ5 r5 (v 1 +' v 5 *' v 3 +' v 6) ((rb+j*W+q : ℕ) : ℤ) :=
        ESR.addN (ESR.addN (ESR.var i1) (ESR.mulN (ESR.var i5) (ESR.var i3) (hW _ (by omega))) (hW _ (by omega)))
          (ESR.var h6) (hW _ (by omega))
      have lR : ESR lim σ5 r5 (M (v 1 +' v 5 *' v 3 +' v 6)) ((rbf (j*W+q) : ℕ) : ℤ) :=
        ESR.load addr (by omega) (by rw [im, Nat.add_assoc]; exact hr'.1) (by rw [Nat.add_assoc]; exact hr'.2)
      have hP : ESR lim σ5 r5 (M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6)) ((fy q * rbf (j*W+q) : ℕ) : ℤ) :=
        ESR.mulN lA lR (le_trans (by exact_mod_cast hprod) (hk 1 (by omega)))
      have hsum : l2gDot fy rbf W j (q+1) = l2gDot fy rbf W j q + fy q * rbf (j*W+q) := by
        simp [l2gDot, Finset.sum_range_succ]
      refine IEnds.l2vsSetL (x := 7) (e := v 7 +' M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6))
        (z := ((l2gDot fy rbf W j (q+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ6 h7' hl6 hm6 => ?_
      · rw [hsum]
        exact ESR.addN (ESR.var i7) hP (hW _ (by omega))
      · refine ⟨by rw [hl6 6 (by omega)]; exact h6,?_,?_,?_,?_,?_,?_,?_,?_,hm6.trans im,rfl⟩
        · simp [Function.update_apply, hl6 0 (by omega), i0]
        · simp [Function.update_apply, hl6 1 (by omega), i1]
        · simp [Function.update_apply, hl6 2 (by omega), i2]
        · simp [Function.update_apply, hl6 3 (by omega), i3]
        · simp [Function.update_apply, hl6 4 (by omega), i4]
        · simp [Function.update_apply, hl6 5 (by omega), i5]
        · simp [Function.update_apply, h7']
        · simp [Function.update_apply, hl6 8 (by omega), i8]
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
    · rintro q σ' r' hq hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨trivial,by simpa using i3,trivial⟩
    · rcases hWs with h | h
      · exact hW W h
      · subst h; simpa using hk 0 (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · rintro σ4 r4 ⟨k0,k1,k2,k3,k4,k5,k7,k8,km,hr⟩
      subst hr
      have hsplit : (∀ i < j+1, l2gDot fy rbf W i W ≤ fcap i) ↔
          ((∀ i < j, l2gDot fy rbf W i W ≤ fcap i) ∧ l2gDot fy rbf W j W ≤ fcap j) := by
        constructor
        · intro h; exact ⟨fun t ht => h t (by omega),h j (by omega)⟩
        · rintro ⟨h,h'⟩ t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | rfl
          · exact h t h1
          · exact h'
      have lC : ESR lim σ4 r4 (M (v 4 +' k 3 *' v 5)) ((fcap j : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var k4) (ESR.mulN (ESR.const (n := 3) (hk 3 le_rfl)) (ESR.var k5) (hW _ (by omega)))
          (hW _ (by omega))) (by omega) (by rw [km]; exact hcj.1) hcj.2
      refine IEnds.l2vsIteLt lC (ESR.var k7) (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
      · have hlt' : fcap j < l2gDot fy rbf W j W := by exact_mod_cast hlt
        refine IEnds.l2vsSetL (x := 8) (e := k 0) (z := 0) (ESR.const (n := 0) (hk 0 (by omega)))
          (by simp only [Expr.cost]; omega) fun σ7 h8' hl7 hm7 => ?_
        refine ⟨by rw [hl7 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm7.trans km,rfl⟩
        · simp [Function.update_apply, hl7 0 (by omega), k0]
        · simp [Function.update_apply, hl7 1 (by omega), k1]
        · simp [Function.update_apply, hl7 2 (by omega), k2]
        · simp [Function.update_apply, hl7 3 (by omega), k3]
        · simp [Function.update_apply, hl7 4 (by omega), k4]
        · have : ¬ ∀ i < j+1, l2gDot fy rbf W i W ≤ fcap i := fun h => by have := h j (by omega); omega
          simp only [Function.update_apply, show ¬ (8 : ℕ) = 5 by omega, ite_false, h8', this]
      · have hlt' : ¬ fcap j < l2gDot fy rbf W j W := by exact_mod_cast hlt
        refine IEnds.skip ⟨k5,?_,?_,?_,?_,?_,?_,km,rfl⟩
        · simpa [Function.update_apply] using k0
        · simpa [Function.update_apply] using k1
        · simpa [Function.update_apply] using k2
        · simpa [Function.update_apply] using k3
        · simpa [Function.update_apply] using k4
        · simp only [Function.update_apply, show ¬ (8 : ℕ) = 5 by omega, ite_false, k8, hsplit]
          have : l2gDot fy rbf W j W ≤ fcap j := by omega
          simp [this]
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    exact ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    exact ⟨trivial,by simpa using i2,trivial⟩
  · exact hW rc (by nlinarith [Nat.zero_le W, Nat.zero_le rc, show W ≥ 0 from Nat.zero_le W]) |> fun h => h
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 8) (z := (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0))
      (ESR.var i8) (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the image `[pw, yb, g1, M, W] ↦ Σ_{i<M} (Σ_q yb_q Γ_{iq} mod 2) 2^i`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The partial image over the first `j` rows. -/
def l2gImgSum (fy fg : ℕ → ℕ) (W j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (l2gDot fy fg W i W % 2) * 2^i

theorem l2gImgSum_lt (fy fg : ℕ → ℕ) (W j : ℕ) : l2gImgSum fy fg W j < 2^j := by
  induction j with
  | zero => simp [l2gImgSum]
  | succ j ih =>
    have : l2gImgSum fy fg W (j+1) = l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j := by
      simp [l2gImgSum, Finset.sum_range_succ]
    rw [this, pow_succ]
    have : l2gDot fy fg W j W % 2 ≤ 1 := by omega
    nlinarith

theorem l2gImgSum_le {fy fg : ℕ → ℕ} {W j M : ℕ} (hj : j+1 ≤ M) :
    l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j ≤ 2^M ∧ (l2gDot fy fg W j W % 2) * 2^j ≤ 2^M := by
  have h1 := l2gImgSum_lt fy fg W j
  have h2 : 2^(j+1) ≤ 2^M := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_succ] at h2
  have h3 : l2gDot fy fg W j W % 2 ≤ 1 := by omega
  have h4 : (l2gDot fy fg W j W % 2) * 2^j ≤ 2^j := by nlinarith [Nat.zero_le (2^j)]
  constructor <;> omega

theorem l2g_tog (D g : ℕ) (hg : g ≤ 1) :
    D % 2 + g - 2*(D%2)*g = (D+g) % 2 ∧ 2*(D%2)*g ≤ D%2+g := by
  have h : D % 2 = 0 ∨ D % 2 = 1 := by omega
  interval_cases g <;> rcases h with h | h <;> omega

set_option maxHeartbeats 8000000 in
theorem l2gImg_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gImgBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {pw yb g1 mM W : ℕ} {fy fg : ℕ → ℕ}
    (hpw : GRd μ r pw mM (fun t => ((2^t : ℕ) : ℤ)))
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)))
    (hy1 : ∀ q, fy q ≤ 1) (hg1 : ∀ i, fg i ≤ 1)
    (hpws : pw+mM ≤ lim.space) (hys : yb+W ≤ lim.space) (hgs : g1+mM*W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^mM : ℕ) : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(yb : ℤ),(g1 : ℤ),(mM : ℤ),(W : ℤ)] μ r (mM*(32*W+25)+10)
      fun ret μ' r' => ret = ((l2gImgSum fy fg W mM : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gImgBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^mM → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hMM : mM ≤ 2^mM := (Nat.lt_two_pow_self).le
  have hk : ∀ m : ℕ, m ≤ 2 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h2
  set σ0 : State := ⟨frame [(pw : ℤ),(yb : ℤ),(g1 : ℤ),(mM : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = yb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = g1 := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = mM := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = W := by simp [hσ0,frame]
  refine IEnds.setG (x := 7) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h7 hl1 hm1 => ?_
  have g0' : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1' : σ1.loc 1 = yb := by rw [hl1 1 (by omega)]; exact f1
  have g2' : σ1.loc 2 = g1 := by rw [hl1 2 (by omega)]; exact f2
  have g3' : σ1.loc 3 = mM := by rw [hl1 3 (by omega)]; exact f3
  have g4' : σ1.loc 4 = W := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  clear hl1 hm1 f0 f1 f2 f3 f4
  refine IEnds.l2vsSeq (T₁ := mM*(32*W+25)+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
      σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 7 = ((l2gImgSum fy fg W mM : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
      σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
      mM (fun _ => 32*W+17) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0',by simpa using g1',by simpa using g2',by simpa using g3',by simpa using g4',?_,hm1',rfl⟩
    simp [h7, l2gImgSum]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    subst hr
    have hjM : j < mM := hj
    have hjW : j*W+W ≤ mM*W := by nlinarith
    refine IEnds.setG (x := 8) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h8 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = yb := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = g1 := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = mM := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = W := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j7 : σ3.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) := by rw [hl3 7 (by omega)]; exact i7
    have jm : σ3.mem = μ := hm3.trans im
    clear hl3 hm3 i0 i1 i2 i3 i4 i7 im h5
    refine IEnds.l2vsSeq (T₁ := 32*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
        σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 5 = j ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧
        σ'.loc 8 = ((l2gDot fy fg W j W % 2 : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r2)
      (IEnds.forVar (I := fun q σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
        σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 5 = j ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧
        σ'.loc 8 = ((l2gDot fy fg W j q % 2 : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r2)
        W (fun _ => 24) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simpa using j0,by simpa using j1,by simpa using j2,by simpa using j3,by simpa using j4,
        by simpa using j5,by simpa using j7,?_,jm,rfl⟩
      simp [l2gDot,h8]
    · rintro q σ5 r5 hq h6 ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      subst hr
      have hqW : q < W := hq
      have hy' := hy q hqW
      have hr' := hg (j*W+q) (by omega)
      have hdl := l2gDot_le hy1 hg1 W j q
      have hprod : fy q * fg (j*W+q) ≤ 1 := by nlinarith [hy1 q, hg1 (j*W+q)]
      have lA : ESR lim σ5 r5 (M (v 1 +' v 6)) ((fy q : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var i1) (ESR.var h6) (hW _ (by omega))) (by omega) (by rw [im]; exact hy'.1) hy'.2
      have addr : ESR lim σ5 r5 (v 2 +' v 5 *' v 4 +' v 6) ((g1+j*W+q : ℕ) : ℤ) :=
        ESR.addN (ESR.addN (ESR.var i2) (ESR.mulN (ESR.var i5) (ESR.var i4) (hW _ (by omega))) (hW _ (by omega)))
          (ESR.var h6) (hW _ (by omega))
      have lR : ESR lim σ5 r5 (M (v 2 +' v 5 *' v 4 +' v 6)) ((fg (j*W+q) : ℕ) : ℤ) :=
        ESR.load addr (by omega) (by rw [im, Nat.add_assoc]; exact hr'.1) (by rw [Nat.add_assoc]; exact hr'.2)
      have hP : ESR lim σ5 r5 (M (v 1 +' v 6) *' M (v 2 +' v 5 *' v 4 +' v 6)) ((fy q * fg (j*W+q) : ℕ) : ℤ) :=
        ESR.mulN lA lR (le_trans (by exact_mod_cast hprod) (hk 1 (by omega)))
      have hsum : l2gDot fy fg W j (q+1) = l2gDot fy fg W j q + fy q * fg (j*W+q) := by
        simp [l2gDot, Finset.sum_range_succ]
      obtain ⟨tg1,tg2⟩ := l2g_tog (l2gDot fy fg W j q) (fy q * fg (j*W+q)) hprod
      refine IEnds.setG (x := 9) (z := ((fy q * fg (j*W+q) : ℕ) : ℤ)) hP (by simp only [Expr.cost]; omega)
        fun σ6 h9 hl6 hm6 => ?_
      have k8 : σ6.loc 8 = ((l2gDot fy fg W j q % 2 : ℕ) : ℤ) := by rw [hl6 8 (by omega)]; exact i8
      have hsub : ESR lim σ6 r5 (v 8 +' v 9 -' k 2 *' v 8 *' v 9)
          ((l2gDot fy fg W j q % 2 + fy q * fg (j*W+q) - 2*(l2gDot fy fg W j q % 2)*(fy q * fg (j*W+q)) : ℕ) : ℤ) :=
        ESR.subN (ESR.addN (ESR.var k8) (ESR.var h9) (hk 2 (by omega) |> fun _ => hW _ (by omega)))
          (ESR.mulN (ESR.mulN (ESR.const (n := 2) (hk 2 le_rfl)) (ESR.var k8) (hW _ (by omega))) (ESR.var h9)
            (hW _ (by omega))) tg2 (hW _ (by omega))
      refine IEnds.l2vsSetL (x := 8) (e := v 8 +' v 9 -' k 2 *' v 8 *' v 9)
        (z := ((l2gDot fy fg W j (q+1) % 2 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ7 h8' hl7 hm7 => ?_
      · rw [hsum, ← tg1] at *; exact hsub
      · refine ⟨by rw [hl7 6 (by omega), hl6 6 (by omega)]; exact h6,?_,?_,?_,?_,?_,?_,?_,?_,(hm7.trans hm6).trans im,rfl⟩
        · simp [Function.update_apply, hl7 0 (by omega), hl6 0 (by omega), i0]
        · simp [Function.update_apply, hl7 1 (by omega), hl6 1 (by omega), i1]
        · simp [Function.update_apply, hl7 2 (by omega), hl6 2 (by omega), i2]
        · simp [Function.update_apply, hl7 3 (by omega), hl6 3 (by omega), i3]
        · simp [Function.update_apply, hl7 4 (by omega), hl6 4 (by omega), i4]
        · simp [Function.update_apply, hl7 5 (by omega), hl6 5 (by omega), i5]
        · simp [Function.update_apply, hl7 7 (by omega), hl6 7 (by omega), i7]
        · simp [Function.update_apply, h8']
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
    · rintro q σ' r' hq hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨trivial,by simpa using i4,trivial⟩
    · have : W ≤ lim.space := by omega
      exact hW W this
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · rintro σ4 r4 ⟨k0,k1,k2,k3,k4,k5,k7,k8,km,hr⟩
      subst hr
      obtain ⟨le1,le2⟩ := l2gImgSum_le (fy := fy) (fg := fg) (W := W) (j := j) (M := mM) hjM
      have hp := hpw j hjM
      have hmul : ESR lim σ4 r4 (v 8 *' M (v 0 +' v 5)) (((l2gDot fy fg W j W % 2) * 2^j : ℕ) : ℤ) :=
        ESR.mulN (ESR.var k8) (ESR.load (ESR.addN (ESR.var k0) (ESR.var k5) (hW _ (by omega))) (by omega)
          (by rw [km]; exact hp.1) hp.2) (hWn _ le2)
      refine IEnds.l2vsSetL (x := 7) (e := v 7 +' v 8 *' M (v 0 +' v 5))
        (z := ((l2gImgSum fy fg W (j+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ5 h7' hl5 hm5 => ?_
      · have := ESR.addN (ESR.var k7) hmul (hWn _ le1)
        have hs : l2gImgSum fy fg W (j+1) = l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j := by
          simp [l2gImgSum, Finset.sum_range_succ]
        rw [hs]; exact this
      · refine ⟨by rw [hl5 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm5.trans km,rfl⟩
        · simp [Function.update_apply, hl5 0 (by omega), k0]
        · simp [Function.update_apply, hl5 1 (by omega), k1]
        · simp [Function.update_apply, hl5 2 (by omega), k2]
        · simp [Function.update_apply, hl5 3 (by omega), k3]
        · simp [Function.update_apply, hl5 4 (by omega), k4]
        · simp [Function.update_apply, h7']
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    exact ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    exact ⟨trivial,by simpa using i3,trivial⟩
  · exact hWn _ hMM
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 7) (z := ((l2gImgSum fy fg W mM : ℕ) : ℤ))
      (ESR.var i7) (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the subset test `[yb, qb, W] ↦ [∀ q < W, yb_q ≤ qb_q]`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gSub_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gSubBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {yb qb W : ℕ} {fy fq : ℕ → ℕ}
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hq : GRd μ r qb W (fun t => ((fq t : ℕ) : ℤ)))
    (hys : yb+W ≤ lim.space) (hqs : qb+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(yb : ℤ),(qb : ℤ),(W : ℤ)] μ r (20*W+10)
      fun ret μ' r' => ret = (if ∀ t < W, fy t ≤ fq t then 1 else 0) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gSubBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : (W : ℤ) ≤ lim.word := hW W (by omega)
  have hk : ∀ m : ℕ, m ≤ 2 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h2
  set σ0 : State := ⟨frame [(yb : ℤ),(qb : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = yb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = qb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = W := by simp [hσ0,frame]
  refine IEnds.setG (x := 3) (z := 1) (ESR.const (n := 1) (hk 1 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h3 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = yb := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = qb := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = W := by rw [hl1 2 (by omega)]; exact f2
  have hm1' : σ1.mem = μ := hm1
  refine IEnds.l2vsSeq (T₁ := 20*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = W ∧
      σ'.loc 3 = (if ∀ t < W, fy t ≤ fq t then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = W ∧
      σ'.loc 3 = (if ∀ t < j, fy t ≤ fq t then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
      W (fun _ => 12) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,?_,hm1',rfl⟩
    simp [h3]
  · rintro j σ2 r2 hj h4 ⟨i0,i1,i2,i3,im,hr⟩
    subst hr
    have a1 := hy j hj
    have a2 := hq j hj
    have lY : ESR lim σ2 r2 (M (v 0 +' v 4)) ((fy j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i0) (ESR.var h4) (hW _ (by omega))) (by omega) (by rw [im]; exact a1.1) a1.2
    have lQ : ESR lim σ2 r2 (M (v 1 +' v 4)) ((fq j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i1) (ESR.var h4) (hW _ (by omega))) (by omega) (by rw [im]; exact a2.1) a2.2
    have hsplit : (∀ t < j+1, fy t ≤ fq t) ↔ ((∀ t < j, fy t ≤ fq t) ∧ fy j ≤ fq j) := by
      constructor
      · intro h; exact ⟨fun t ht => h t (by omega),h j (by omega)⟩
      · rintro ⟨h,h'⟩ t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | rfl
        · exact h t h1
        · exact h'
    refine IEnds.l2vsIteLt lQ lY (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
    · have hlt' : fq j < fy j := by exact_mod_cast hlt
      refine IEnds.l2vsSetL (x := 3) (e := k 0) (z := 0) (ESR.const (n := 0) (hk 0 (by omega)))
        (by simp only [Expr.cost]; omega) fun σ3 h3' hl3 hm3 => ?_
      refine ⟨by rw [hl3 4 (by omega)]; exact h4,?_,?_,?_,?_,hm3.trans im,rfl⟩
      · simp [Function.update_apply, hl3 0 (by omega), i0]
      · simp [Function.update_apply, hl3 1 (by omega), i1]
      · simp [Function.update_apply, hl3 2 (by omega), i2]
      · have : ¬ ∀ t < j+1, fy t ≤ fq t := fun h => by have := h j (by omega); omega
        simp only [Function.update_apply, show ¬ (3 : ℕ) = 4 by omega, ite_false, h3', this]
    · have hlt' : ¬ fq j < fy j := by exact_mod_cast hlt
      refine IEnds.skip ⟨h4,?_,?_,?_,?_,im,rfl⟩
      · simpa [Function.update_apply] using i0
      · simpa [Function.update_apply] using i1
      · simpa [Function.update_apply] using i2
      · simp only [Function.update_apply]
        simp only [show ¬ (3 : ℕ) = 4 by omega, ite_false, i3, hsplit]
        have : fy j ≤ fq j := by omega
        simp [this]
  · rintro σ' r' hl ⟨i0,i1,i2,i3,im,hr⟩
    exact ⟨i0,i1,i2,i3,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,im,hr⟩
    exact ⟨trivial,by simpa using i2,trivial⟩
  · exact hWn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ' r' ⟨i0,i1,i2,i3,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 3) (z := (if ∀ t < W, fy t ≤ fq t then 1 else 0)) (ESR.var i3)
      (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the xor of three bit arrays `[pw, a, b, c, n] ↦ x ^^^ y ^^^ z`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gBit_lt (w i : ℕ) : l2gBit w i < 2 := Nat.mod_lt _ (by norm_num)

theorem l2gBit_xor (a b i : ℕ) : l2gBit (a ^^^ b) i = (l2gBit a i + l2gBit b i) % 2 := by
  have h := Nat.testBit_xor a b i
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  have ha := l2gBit_lt a i
  have hb := l2gBit_lt b i
  have hc := l2gBit_lt (a ^^^ b) i
  unfold l2gBit at *
  generalize a / 2^i % 2 = x at *
  generalize b / 2^i % 2 = y at *
  generalize (a ^^^ b) / 2^i % 2 = z at *
  have hx : x = 0 ∨ x = 1 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at h ⊢

theorem l2g_sum_bits (n w : ℕ) : ∑ i ∈ Finset.range n, l2gBit w i * 2^i = w % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    unfold l2gBit
    rw [Nat.mul_comm]

theorem l2g_xor3_sum {n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n) :
    ∑ i ∈ Finset.range n, ((l2gBit x i + l2gBit y i + l2gBit z i) % 2) * 2^i = x ^^^ y ^^^ z := by
  have h := l2g_sum_bits n (x ^^^ y ^^^ z)
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy) hz)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [l2gBit_xor, l2gBit_xor]
  have := l2gBit_lt x i; have := l2gBit_lt y i
  congr 1; omega

/-- The partial sums of the xor. -/
def l2gXorSum (x y z j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, ((l2gBit x i + l2gBit y i + l2gBit z i) % 2) * 2^i

theorem l2gXorSum_lt (x y z j : ℕ) : l2gXorSum x y z j < 2^j := by
  induction j with
  | zero => simp [l2gXorSum]
  | succ j ih =>
    have : l2gXorSum x y z (j+1) = l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j := by
      simp [l2gXorSum, Finset.sum_range_succ]
    rw [this, pow_succ]
    have : (l2gBit x j + l2gBit y j + l2gBit z j) % 2 ≤ 1 := by omega
    nlinarith

theorem l2gXorSum_le {x y z j n : ℕ} (hj : j+1 ≤ n) :
    l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^n ∧
    ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^n := by
  have h1 := l2gXorSum_lt x y z j
  have h2 : 2^(j+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_succ] at h2
  have h3 : (l2gBit x j + l2gBit y j + l2gBit z j) % 2 ≤ 1 := by omega
  have h4 : ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^j := by nlinarith [Nat.zero_le (2^j)]
  constructor <;> omega

theorem l2gXor_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gXorBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {pw a b c n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n)
    (hpw : GRd μ r pw n (fun t => ((2^t : ℕ) : ℤ)))
    (ha : GRd μ r a n (fun t => ((l2gBit x t : ℕ) : ℤ))) (hb : GRd μ r b n (fun t => ((l2gBit y t : ℕ) : ℤ)))
    (hc : GRd μ r c n (fun t => ((l2gBit z t : ℕ) : ℤ)))
    (hpws : pw+n ≤ lim.space) (has : a+n ≤ lim.space) (hbs : b+n ≤ lim.space) (hcs : c+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^n : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)] μ r (42*n+12)
      fun ret μ' r' => ret = ((x ^^^ y ^^^ z : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gXorBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^n → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hnn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hk : ∀ m : ℕ, m ≤ 4 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h4
  set σ0 : State := ⟨frame [(pw : ℤ),(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = a := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = b := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = c := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = n := by simp [hσ0,frame]
  refine IEnds.setG (x := 6) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h6 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = a := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = b := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = c := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = n := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  refine IEnds.l2vsSeq (T₁ := 42*n+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = a ∧ σ'.loc 2 = b ∧
      σ'.loc 3 = c ∧ σ'.loc 4 = n ∧ σ'.loc 6 = ((l2gXorSum x y z n : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = a ∧ σ'.loc 2 = b ∧
      σ'.loc 3 = c ∧ σ'.loc 4 = n ∧ σ'.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
      n (fun _ => 34) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,?_,hm1',rfl⟩
    simp [l2gXorSum,h6]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    have hjn : j < n := hj
    have hp2 : 2^j ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hjn.le
    have hSl := l2gXorSum_lt x y z j
    have hSs : l2gXorSum x y z (j+1) = l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j := by
      simp [l2gXorSum, Finset.sum_range_succ]
    have hp2' : 2^(j+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hjn
    rw [pow_succ] at hp2'
    have r1 := hpw j hjn; have r2' := ha j hjn; have r3 := hb j hjn; have r4 := hc j hjn
    have bx := l2gBit_lt x j; have by' := l2gBit_lt y j; have bz := l2gBit_lt z j
    have lA : ESR lim σ2 r2 (M (v 1 +' v 5)) ((l2gBit x j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i1) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r2'.1) r2'.2
    have lB : ESR lim σ2 r2 (M (v 2 +' v 5)) ((l2gBit y j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i2) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r3.1) r3.2
    have lC : ESR lim σ2 r2 (M (v 3 +' v 5)) ((l2gBit z j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i3) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r4.1) r4.2
    refine IEnds.setG (x := 7) (z := ((l2gBit x j + l2gBit y j + l2gBit z j : ℕ) : ℤ))
      (ESR.addN (ESR.addN lA lB (hk _ (by omega))) lC (hk _ (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h7 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = a := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = b := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = c := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = n := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j6 : σ3.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) := by rw [hl3 6 (by omega)]; exact i6
    have jm : σ3.mem = μ := hm3.trans im
    refine IEnds.l2vsSeq (T₁ := 8) (Q₁ := fun σ' r' => σ'.loc 7 = (((l2gBit x j + l2gBit y j + l2gBit z j) % 2 : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → σ'.loc y = σ3.loc y) ∧ σ'.mem = σ3.mem ∧ r' = r2)
      (IEnds.l2vsIteLt (ESR.var h7) (ESR.const (n := 2) (hk 2 (by omega))) (fun hlt => ?_) (fun hlt => ?_)
        (by simp only [Expr.cost]; omega)) ?_ (by simp only [Expr.cost]; omega)
    · have hlt' : l2gBit x j + l2gBit y j + l2gBit z j < 2 := by exact_mod_cast hlt
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h7]; congr 1; omega
    · have hlt' : ¬ l2gBit x j + l2gBit y j + l2gBit z j < 2 := by exact_mod_cast hlt
      refine IEnds.l2vsSetL (x := 7) (e := v 7 -' k 2)
        (z := (((l2gBit x j + l2gBit y j + l2gBit z j) % 2 : ℕ) : ℤ))
        (by
          have := ESR.subN (lim := lim) (σ := σ3) (r := r2) (a := v 7) (b := k 2) (ESR.var h7)
            (ESR.const (n := 2) (hk 2 (by omega))) (by omega) (hk _ (by omega))
          convert this using 2; omega)
        (by simp only [Expr.cost]; omega) fun σ' h7' hl' hm' => ⟨h7',hl',hm',rfl⟩
    · rintro σ4 r4' ⟨k7,kl,kmem,hr⟩
      subst r4'
      have k5 : σ4.loc 5 = j := by rw [kl 5 (by omega)]; exact j5
      have k6 : σ4.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) := by rw [kl 6 (by omega)]; exact j6
      have k0 : σ4.loc 0 = pw := by rw [kl 0 (by omega)]; exact j0
      have k1 : σ4.loc 1 = a := by rw [kl 1 (by omega)]; exact j1
      have k2 : σ4.loc 2 = b := by rw [kl 2 (by omega)]; exact j2
      have k3 : σ4.loc 3 = c := by rw [kl 3 (by omega)]; exact j3
      have k4 : σ4.loc 4 = n := by rw [kl 4 (by omega)]; exact j4
      have km : σ4.mem = μ := kmem.trans jm
      clear j0 j1 j2 j3 j4 j5 j6 kl hl3 hm3 kmem i0 i1 i2 i3 i4 i6 h5 h7
      obtain ⟨le1,le2⟩ := l2gXorSum_le (x := x) (y := y) (z := z) (j := j) (n := n) hjn
      have hmul : ESR lim σ4 r2 (v 7 *' M (v 0 +' v 5)) ((((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j : ℕ) : ℤ) :=
        ESR.mulN (ESR.var k7) (ESR.load (ESR.addN (ESR.var k0) (ESR.var k5) (hW _ (by omega))) (by omega)
          (by rw [km]; exact r1.1) r1.2) (hWn _ le2)
      refine IEnds.l2vsSetL (x := 6) (e := v 6 +' v 7 *' M (v 0 +' v 5))
        (z := ((l2gXorSum x y z (j+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ5 h6' hl5 hm5 => ?_
      · have := ESR.addN (ESR.var k6) hmul (hWn _ le1)
        rw [hSs]; exact this
      · refine ⟨by rw [hl5 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm5.trans km,rfl⟩
        · simp [Function.update_apply, hl5 0 (by omega), k0]
        · simp [Function.update_apply, hl5 1 (by omega), k1]
        · simp [Function.update_apply, hl5 2 (by omega), k2]
        · simp [Function.update_apply, hl5 3 (by omega), k3]
        · simp [Function.update_apply, hl5 4 (by omega), k4]
        · simp [Function.update_apply, h6']
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    exact ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    exact ⟨trivial,by simpa using i4,trivial⟩
  · exact hWn _ hnn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 6) (z := ((l2gXorSum x y z n : ℕ) : ℤ)) (ESR.var i6)
      (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    refine ⟨?_,hmf.trans im,rfl⟩
    rw [hf]
    have := l2g_xor3_sum hx hy hz
    simp only [l2gXorSum, this]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the table of a block `gtab`

`[pw, qb, yb, g1, rb, rc, cp, G, M, W]`: zero `G[0 … 2^M)` and set `G[img y] := 1` for every
`y < 2^W` with `y ⊆ Q` (`qb`) whose regional counts meet the caps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def L2GDj (a la b lb : ℕ) : Prop := a+la ≤ b ∨ b+lb ≤ a

/-- A subset `y ⊆ Q` of the block whose regional counts meet the caps. -/
def l2gGood (fq rbf fcap : ℕ → ℕ) (W rc y : ℕ) : Prop :=
  (∀ t < W, l2gBit y t ≤ fq t) ∧ ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i

open Classical in
/-- The table after the first `y` subsets. -/
def l2gTabUpTo (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) : ℕ :=
  if ∃ y' < y, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a then 1 else 0

open Classical in
theorem l2gTabUpTo_succ (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) :
    l2gTabUpTo fq fg rbf fcap W rc mM (y+1) a =
      if l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a then 1
      else l2gTabUpTo fq fg rbf fcap W rc mM y a := by
  unfold l2gTabUpTo
  by_cases h : l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a
  · rw [if_pos h, if_pos ⟨y,by omega,h⟩]
  · rw [if_neg h]
    have : (∃ y' < y+1, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a) ↔
        ∃ y' < y, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a := by
      constructor
      · rintro ⟨y',hy',hg⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy' with h1 | rfl
        · exact ⟨y',h1,hg⟩
        · exact absurd hg h
      · rintro ⟨y',hy',hg⟩; exact ⟨y',by omega,hg⟩
    simp only [this]

/-- The inputs of `gtab`. -/
structure L2GTabIn (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) (pw qb yb g1 rb rc cp G mM W : ℕ)
    (fq fg rbf fcap : ℕ → ℕ) : Prop where
  hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ))
  hqb : GRd μ r qb W (fun t => ((fq t : ℕ) : ℤ))
  hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ))
  hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ))
  hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r
  hq1 : ∀ q, fq q ≤ 1
  hg1 : ∀ i, fg i ≤ 1
  hr1 : ∀ i, rbf i ≤ 1
  hMW : mM ≤ W
  sY : yb+W ≤ lim.space
  sG : G+2^mM ≤ lim.space
  sPw : pw+(W+1) ≤ lim.space
  sQ : qb+W ≤ lim.space
  sG1 : g1+mM*W ≤ lim.space
  sRb : rb+rc*W ≤ lim.space
  sCp : cp+3*rc ≤ lim.space
  dYPw : L2GDj yb W pw (W+1)
  dYQ : L2GDj yb W qb W
  dYG1 : L2GDj yb W g1 (mM*W)
  dYRb : L2GDj yb W rb (rc*W)
  dYCp : L2GDj yb W cp (3*rc)
  dYG : L2GDj yb W G (2^mM)
  dGPw : L2GDj G (2^mM) pw (W+1)
  dGQ : L2GDj G (2^mM) qb W
  dGG1 : L2GDj G (2^mM) g1 (mM*W)
  dGRb : L2GDj G (2^mM) rb (rc*W)
  dGCp : L2GDj G (2^mM) cp (3*rc)

/-- The time of `gtab`. -/
def l2gTabTime (mM W rc : ℕ) : ℕ :=
  16*2^mM + 2^W*(52*W+74+rc*(24*W+27)+mM*(32*W+25)+11) + 30

/-- The result of `gtab`: the table is written, the scratch band `yb` is spoiled. -/
def L2GTabOut (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (yb G W mM : ℕ) (T : ℕ → ℕ) : Prop :=
  (∀ a < 2^mM, μ' (G+a) = ((T a : ℕ) : ℤ) ∧ ((G+a : ℕ) : ℤ) ∈ r') ∧
  (∀ z, (z < G ∨ G+2^mM ≤ z) → (z < yb ∨ yb+W ≤ z) → μ' z = μ z) ∧ r ⊆ r'

theorem L2GTabOut.rd {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {yb G W mM X lx : ℕ} {T : ℕ → ℕ} {f : ℕ → ℤ}
    (h : L2GTabOut μ μ' r r' yb G W mM T) (hX : GRd μ r X lx f) (dG : L2GDj G (2^mM) X lx)
    (dY : L2GDj yb W X lx) : GRd μ' r' X lx f := fun t ht =>
  ⟨by rw [h.2.1 _ (by unfold L2GDj at dG; omega) (by unfold L2GDj at dY; omega)]; exact (hX t ht).1,
    h.2.2 (hX t ht).2⟩

theorem L2GTabOut.yb {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ} {yb G W mM : ℕ} {T : ℕ → ℕ} {f : ℕ → ℤ}
    (h : L2GTabOut μ μ1 r r1 yb G W mM T) (hw : GWr μ1 μ2 r1 r2 yb W f) (dYG : L2GDj yb W G (2^mM)) :
    L2GTabOut μ μ2 r r2 yb G W mM T := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun a ha => ⟨?_,hw.2.2.1 (h1 a ha).2⟩,fun z hz1 hz2 => ?_,h3.trans hw.2.2.1⟩
  · rw [hw.2.1 _ (by unfold L2GDj at dYG; omega)]; exact (h1 a ha).1
  · rw [hw.2.1 z (by omega)]; exact h2 z hz1 hz2

theorem L2GTabOut.put {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ} {yb G W mM a0 : ℕ} {T : ℕ → ℕ}
    (h : L2GTabOut μ μ1 r r1 yb G W mM T) (ha : a0 < 2^mM) (hm : μ2 (G+a0) = 1)
    (ho : ∀ z, z ≠ G+a0 → μ2 z = μ1 z) (hr : r2 = insert ((G+a0 : ℕ) : ℤ) r1) :
    L2GTabOut μ μ2 r r2 yb G W mM (fun a => if a = a0 then 1 else T a) := by
  obtain ⟨h1,h2,h3⟩ := h
  subst hr
  refine ⟨fun a ha' => ?_,fun z hz1 hz2 => ?_,h3.trans (Set.subset_insert _ _)⟩
  · by_cases haa : a = a0
    · subst haa; simp [hm]
    · rw [ho _ (by omega)]
      exact ⟨by simpa [haa] using (h1 a ha').1,Set.mem_insert_of_mem _ (h1 a ha').2⟩
  · rw [ho z (by omega)]; exact h2 z hz1 hz2

theorem GWr.snoc {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f : ℕ → ℤ}
    (h : GWr μ μ2 r r2 p m f) (hb : μ3 (p+m) = f m) (ho : ∀ z, z ≠ p+m → μ3 z = μ2 z) :
    GWr μ μ3 r (insert ((p+m : ℕ) : ℤ) r2) p (m+1) f := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = m
    · subst htm; exact hb
    · rw [ho _ (by omega)]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · by_cases htm : t = m
    · subst htm; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h4 t (by omega))

theorem l2gTab_imeets {lim : Limits} {P : Program} {d p pB pS pO pI : ℕ}
    (hP : P[p]? = some (l2gTabBody pB pS pO pI)) (hB : P[pB]? = some l2gBitsBody)
    (hS : P[pS]? = some l2gSubBody) (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ} {pw qb yb g1 rb rc cp G mM W : ℕ}
    {fq fg rbf fcap : ℕ → ℕ} (hin : L2GTabIn μ r lim pw qb yb g1 rb rc cp G mM W fq fg rbf fcap)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ)]
      μ r (l2gTabTime mM W rc)
      fun _ μ' r' => L2GTabOut μ μ' r r' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (2^W)) := by
  refine IMeets.of_body hP ?_
  unfold l2gTabBody
  obtain ⟨hpw,hqb,hg,hrb,hcap,hq1,hg1,hr1,hMW,sY,sG,sPw,sQ,sG1,sRb,sCp,dYPw,dYQ,dYG1,dYRb,dYCp,dYG,dGPw,dGQ,dGG1,dGRb,dGCp⟩ := hin
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hW2 : ∀ z : ℕ, z ≤ 2^W → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hMW2 : 2^mM ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have hk : ∀ m : ℕ, m ≤ 4 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h4
  set σ0 : State := ⟨frame [(pw : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = qb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = yb := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = g1 := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = rb := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = rc := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = cp := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = G := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = mM := by simp [hσ0,frame]
  have f9 : σ0.loc 9 = W := by simp [hσ0,frame]
  refine IEnds.l2vsSeq (T₁ := 16*2^mM+9) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ GWr μ σ'.mem r r' G (2^mM) (fun _ => 0))
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ GWr μ σ'.mem r r' G j (fun _ => 0))
      (2^mM) (fun _ => 5) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by unfold l2gTabTime; omega)
  · refine ⟨by simpa using f0,by simpa using f1,by simpa using f2,by simpa using f3,by simpa using f4,
      by simpa using f5,by simpa using f6,by simpa using f7,by simpa using f8,by simpa using f9,
      fun t ht => absurd ht (by omega),fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
  · rintro j σ2 r2 hj h10 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hjG : j < 2^mM := hj
    refine IEnds.l2vsStoreL (b := G+j) (ESR.addN (ESR.var i7) (ESR.var h10) (hW _ (by omega)))
      (ESR.const (n := 0) (hk 0 (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
    intro σ3 hl3 hm3 ho3
    refine ⟨by rw [hl3]; exact h10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Function.update_apply, hl3, i0]
    · simpa [Function.update_apply, hl3, i1]
    · simpa [Function.update_apply, hl3, i2]
    · simpa [Function.update_apply, hl3, i3]
    · simpa [Function.update_apply, hl3, i4]
    · simpa [Function.update_apply, hl3, i5]
    · simpa [Function.update_apply, hl3, i6]
    · simpa [Function.update_apply, hl3, i7]
    · simpa [Function.update_apply, hl3, i8]
    · simpa [Function.update_apply, hl3, i9]
    · exact GWr.snoc hgw (by simpa using hm3) (fun z hz => ho3 z hz)
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    exact ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hp := hpw (mM) (by omega)
    have hp2 : GRd σ'.mem r' pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      GRd.of_wr hpw hgw (by unfold L2GDj at dGPw; omega)
    exact ESR.load (ESR.addN (ESR.var i0) (ESR.var i8) (hW _ (by omega))) (by omega)
      ((hp2 mM (by omega)).1) ((hp2 mM (by omega)).2)
  · exact hW2 _ hMW2
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ1 r1 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hout0 : L2GTabOut μ σ1.mem r r1 yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM 0) := by
      refine ⟨fun a ha => ⟨?_,hgw.2.2.2 a ha⟩,fun z hz1 hz2 => hgw.2.1 z (by omega),hgw.2.2.1⟩
      rw [hgw.1 a ha]; simp [l2gTabUpTo]
    clear hgw
    refine IEnds.forVar (I := fun y σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ L2GTabOut μ σ'.mem r r' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y))
      (2^W) (fun _ => 52*W+74+rc*(24*W+27)+mM*(32*W+25)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨by simpa using i0,by simpa using i1,by simpa using i2,by simpa using i3,by simpa using i4,
        by simpa using i5,by simpa using i6,by simpa using i7,by simpa using i8,by simpa using i9,hout0⟩
    · rintro y σ2 r2 hy h10 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      have hyW : y < 2^W := hy
      have rPw := hout.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      have rQ := hout.rd hqb (by unfold L2GDj at dGQ ⊢; omega) (by unfold L2GDj at dYQ ⊢; omega)
      have rG1 := hout.rd hg (by unfold L2GDj at dGG1 ⊢; omega) (by unfold L2GDj at dYG1 ⊢; omega)
      have rRb := hout.rd hrb (by unfold L2GDj at dGRb ⊢; omega) (by unfold L2GDj at dYRb ⊢; omega)
      have rCp : ∀ i < rc, σ2.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r2 := fun i hi =>
        ⟨by rw [hout.2.1 _ (by unfold L2GDj at dGCp; omega) (by unfold L2GDj at dYCp; omega)]; exact (hcap i hi).1,
          hout.2.2 (hcap i hi).2⟩
      refine IEnds.callG (x := 11) (T' := 32*W+6)
        (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' yb W (fun t => ((l2gBit y t : ℕ) : ℤ)))
        (l2gBits_imeets hB hyW (rPw.mono subset_rfl (by omega)) (by omega) sY (by unfold L2GDj at dYPw; omega) hsw
          (hW2 _ le_rfl))
        (.cons (ESR.var h10) (.cons (ESR.var i0) (.cons (ESR.var i2) (.cons (ESR.var i9) .nil)))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro ret μ1 r1 hR σ3 h11 hl3 hm3
      have hout1 : L2GTabOut μ σ3.mem r r1 yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y) := by
        rw [hm3]; exact hout.yb hR (by unfold L2GDj at dYG ⊢; omega)
      have hyrd : GRd σ3.mem r1 yb W (fun t => ((l2gBit y t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
      have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
      have k1 : σ3.loc 1 = qb := by rw [hl3 1 (by omega)]; exact i1
      have k2 : σ3.loc 2 = yb := by rw [hl3 2 (by omega)]; exact i2
      have k3 : σ3.loc 3 = g1 := by rw [hl3 3 (by omega)]; exact i3
      have k4 : σ3.loc 4 = rb := by rw [hl3 4 (by omega)]; exact i4
      have k5 : σ3.loc 5 = rc := by rw [hl3 5 (by omega)]; exact i5
      have k6 : σ3.loc 6 = cp := by rw [hl3 6 (by omega)]; exact i6
      have k7 : σ3.loc 7 = G := by rw [hl3 7 (by omega)]; exact i7
      have k8 : σ3.loc 8 = mM := by rw [hl3 8 (by omega)]; exact i8
      have k9 : σ3.loc 9 = W := by rw [hl3 9 (by omega)]; exact i9
      have k10 : σ3.loc 10 = y := by rw [hl3 10 (by omega)]; exact h10
      clear hl3 hm3 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 h10 hR hout rPw rQ rG1 rRb rCp
      have qQ := hout1.rd hqb (by unfold L2GDj at dGQ ⊢; omega) (by unfold L2GDj at dYQ ⊢; omega)
      have qG1 := hout1.rd hg (by unfold L2GDj at dGG1 ⊢; omega) (by unfold L2GDj at dYG1 ⊢; omega)
      have qRb := hout1.rd hrb (by unfold L2GDj at dGRb ⊢; omega) (by unfold L2GDj at dYRb ⊢; omega)
      have qPw := hout1.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      have qCp : ∀ i < rc, σ3.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r1 := fun i hi =>
        ⟨by rw [hout1.2.1 _ (by unfold L2GDj at dGCp; omega) (by unfold L2GDj at dYCp; omega)]; exact (hcap i hi).1,
          hout1.2.2 (hcap i hi).2⟩
      refine IEnds.callG (x := 11) (T' := 20*W+10)
        (R := fun ret μ' r' => ret = (if ∀ t < W, l2gBit y t ≤ fq t then 1 else 0) ∧ μ' = σ3.mem ∧ r' = r1)
        (l2gSub_imeets hS hyrd qQ sY sQ hsw (hk 2 (by omega)))
        (.cons (ESR.var k2) (.cons (ESR.var k1) (.cons (ESR.var k9) .nil))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro ret2 μ2 r2' ⟨hret2,hμ2,hr2'⟩ σ4 h11' hl4 hm4
      subst hr2'
      have hm4' : σ4.mem = σ3.mem := hm4.trans hμ2
      have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
      have m1 : σ4.loc 1 = qb := by rw [hl4 1 (by omega)]; exact k1
      have m2 : σ4.loc 2 = yb := by rw [hl4 2 (by omega)]; exact k2
      have m3 : σ4.loc 3 = g1 := by rw [hl4 3 (by omega)]; exact k3
      have m4 : σ4.loc 4 = rb := by rw [hl4 4 (by omega)]; exact k4
      have m5 : σ4.loc 5 = rc := by rw [hl4 5 (by omega)]; exact k5
      have m6 : σ4.loc 6 = cp := by rw [hl4 6 (by omega)]; exact k6
      have m7 : σ4.loc 7 = G := by rw [hl4 7 (by omega)]; exact k7
      have m8 : σ4.loc 8 = mM := by rw [hl4 8 (by omega)]; exact k8
      have m9 : σ4.loc 9 = W := by rw [hl4 9 (by omega)]; exact k9
      have m10 : σ4.loc 10 = y := by rw [hl4 10 (by omega)]; exact k10
      clear hl4 hm4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hμ2
      have fin : ∀ (σf : State) (rf : Set ℤ), σf.loc 0 = pw → σf.loc 1 = qb → σf.loc 2 = yb → σf.loc 3 = g1 →
          σf.loc 4 = rb → σf.loc 5 = rc → σf.loc 6 = cp → σf.loc 7 = G → σf.loc 8 = mM → σf.loc 9 = W →
          σf.loc 10 = y →
          L2GTabOut μ σf.mem r rf yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (y+1)) →
          σf.loc 10 = y ∧ (Function.update σf.loc 10 ((y : ℤ)+1) 0 = pw ∧ Function.update σf.loc 10 ((y : ℤ)+1) 1 = qb ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 2 = yb ∧ Function.update σf.loc 10 ((y : ℤ)+1) 3 = g1 ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 4 = rb ∧ Function.update σf.loc 10 ((y : ℤ)+1) 5 = rc ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 6 = cp ∧ Function.update σf.loc 10 ((y : ℤ)+1) 7 = G ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 8 = mM ∧ Function.update σf.loc 10 ((y : ℤ)+1) 9 = W ∧
            L2GTabOut μ σf.mem r rf yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (y+1))) := by
        intro σf rf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ho
        refine ⟨a10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ho⟩ <;> simpa [Function.update_apply]
      refine IEnds.l2vsIteEq (ESR.var h11') (ESR.const (n := 1) (hk 1 (by omega))) (fun heq => ?_) (fun hne => ?_)
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      · have hsubset : ∀ t < W, l2gBit y t ≤ fq t := by
          by_contra hc
          rw [hret2, if_neg hc] at heq
          simp at heq
        have hy1' : ∀ q, l2gBit y q ≤ 1 := fun q => by have := l2gBit_lt y q; omega
        refine IEnds.callG (x := 11) (T' := rc*(24*W+27)+10)
          (R := fun ret μ' r' => ret = (if ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i then 1 else 0) ∧
            μ' = σ3.mem ∧ r' = r2')
          (by rw [hm4']; exact l2gOk_imeets hO hyrd qRb qCp hy1' hr1 sY sRb sCp hsw (hk 3 (by omega)))
          (.cons (ESR.var m2) (.cons (ESR.var m4) (.cons (ESR.var m5) (.cons (ESR.var m9)
            (.cons (ESR.var m6) .nil))))) hd
          (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
        intro ret3 μ3 r3 ⟨hret3,hμ3,hr3⟩ σ5 h11'' hl5 hm5
        obtain rfl := hr3.symm
        have hm5' : σ5.mem = σ3.mem := hm5.trans hμ3
        have n0 : σ5.loc 0 = pw := by rw [hl5 0 (by omega)]; exact m0
        have n1 : σ5.loc 1 = qb := by rw [hl5 1 (by omega)]; exact m1
        have n2 : σ5.loc 2 = yb := by rw [hl5 2 (by omega)]; exact m2
        have n3 : σ5.loc 3 = g1 := by rw [hl5 3 (by omega)]; exact m3
        have n4 : σ5.loc 4 = rb := by rw [hl5 4 (by omega)]; exact m4
        have n5 : σ5.loc 5 = rc := by rw [hl5 5 (by omega)]; exact m5
        have n6 : σ5.loc 6 = cp := by rw [hl5 6 (by omega)]; exact m6
        have n7 : σ5.loc 7 = G := by rw [hl5 7 (by omega)]; exact m7
        have n8 : σ5.loc 8 = mM := by rw [hl5 8 (by omega)]; exact m8
        have n9 : σ5.loc 9 = W := by rw [hl5 9 (by omega)]; exact m9
        have n10 : σ5.loc 10 = y := by rw [hl5 10 (by omega)]; exact m10
        clear hl5 hm5 hμ3 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
        refine IEnds.l2vsIteEq (ESR.var h11'') (ESR.const (n := 1) (hk 1 (by omega))) (fun heq3 => ?_)
          (fun hne3 => ?_) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
        · have hcaps : ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i := by
            by_contra hc
            rw [hret3, if_neg hc] at heq3
            simp at heq3
          have hgood : l2gGood fq rbf fcap W rc y := ⟨hsubset,hcaps⟩
          have hMW' : mM ≤ W+1 := by omega
          refine IEnds.callG (x := 12) (T' := mM*(32*W+25)+10)
            (R := fun ret μ' r' => ret = ((l2gImgSum (l2gBit y) fg W mM : ℕ) : ℤ) ∧ μ' = σ3.mem ∧ r' = r2')
            (by rw [hm5']; exact l2gImg_imeets hI (qPw.mono subset_rfl (by omega)) hyrd qG1 hy1' hg1 (by omega) sY sG1 hsw (hW2 _ hMW2) (hk 2 (by omega)))
            (.cons (ESR.var n0) (.cons (ESR.var n2) (.cons (ESR.var n3) (.cons (ESR.var n8)
              (.cons (ESR.var n9) .nil))))) hd
            (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
          intro ret4 μ4 r4 ⟨hret4,hμ4,hr4⟩ σ6 h12 hl6 hm6
          obtain rfl := hr4.symm
          have hm6' : σ6.mem = σ3.mem := hm6.trans hμ4
          have hlt : l2gImgSum (l2gBit y) fg W mM < 2^mM := l2gImgSum_lt _ _ _ _
          have o7 : σ6.loc 7 = G := by rw [hl6 7 (by omega)]; exact n7
          refine IEnds.l2vsStoreL (b := G+l2gImgSum (l2gBit y) fg W mM) (e := k 1) (z := ((1 : ℕ) : ℤ))
            (a := v 7 +' v 12)
            (by rw [hret4] at h12; exact ESR.addN (ESR.var o7) (ESR.var h12) (hW _ (by omega)))
            (ESR.const (n := 1) (hk 1 (by omega))) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
          intro σ7 hl7 hm7 ho7
          have hsame : (fun a => if a = l2gImgSum (l2gBit y) fg W mM then 1 else l2gTabUpTo fq fg rbf fcap W rc mM y a) =
              l2gTabUpTo fq fg rbf fcap W rc mM (y+1) := by
            funext a
            rw [l2gTabUpTo_succ]
            by_cases haa : a = l2gImgSum (l2gBit y) fg W mM
            · simp [haa, hgood]
            · have : ¬ (l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a) := fun h => haa h.2.symm
              rw [if_neg haa, if_neg this]
          have hbase : L2GTabOut μ σ6.mem r r2' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y) := by
            rw [hm6']; exact hout1
          have hput := L2GTabOut.put (a0 := l2gImgSum (l2gBit y) fg W mM) hbase hlt (by simpa using hm7) ho7 rfl
          rw [hsame] at hput
          exact fin σ7 _ (by rw [hl7, hl6 0 (by omega)]; exact n0) (by rw [hl7, hl6 1 (by omega)]; exact n1)
            (by rw [hl7, hl6 2 (by omega)]; exact n2) (by rw [hl7, hl6 3 (by omega)]; exact n3)
            (by rw [hl7, hl6 4 (by omega)]; exact n4) (by rw [hl7, hl6 5 (by omega)]; exact n5)
            (by rw [hl7, hl6 6 (by omega)]; exact n6) (by rw [hl7, hl6 7 (by omega)]; exact n7)
            (by rw [hl7, hl6 8 (by omega)]; exact n8) (by rw [hl7, hl6 9 (by omega)]; exact n9)
            (by rw [hl7, hl6 10 (by omega)]; exact n10) hput
        · have hng : ¬ l2gGood fq rbf fcap W rc y := by
            intro hg'
            apply hne3
            rw [hret3, if_pos hg'.2]; rfl
          have hsame : l2gTabUpTo fq fg rbf fcap W rc mM (y+1) = l2gTabUpTo fq fg rbf fcap W rc mM y := by
            funext a; rw [l2gTabUpTo_succ, if_neg (fun h => hng h.1)]
          refine IEnds.skip ?_
          exact fin σ5 r2' n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 (by rw [hsame, hm5']; exact hout1)
      · have hng : ¬ l2gGood fq rbf fcap W rc y := by
          intro hg'
          apply hne
          rw [hret2, if_pos hg'.1]; rfl
        have hsame : l2gTabUpTo fq fg rbf fcap W rc mM (y+1) = l2gTabUpTo fq fg rbf fcap W rc mM y := by
          funext a; rw [l2gTabUpTo_succ, if_neg (fun h => hng h.1)]
        refine IEnds.skip ?_
        exact fin σ4 r2' m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 (by rw [hsame, hm4']; exact hout1)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      exact hout
    · rintro y σ' r' hy hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      have hp2 := hout.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      exact ESR.load (ESR.addN (ESR.var i0) (ESR.var i9) (hW _ (by omega))) (by omega)
        ((hp2 W (by omega)).1) ((hp2 W (by omega)).2)
    · exact hW2 _ le_rfl
    · unfold l2gTabTime
      simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize 52*W+74+rc*(24*W+27)+mM*(32*W+25) = X
      have e : 1+1+1+1+X+7 = X+11 := by omega
      rw [e]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the gate scan `gate`

`[pw, G, sp, ti, outp, hb, sib, stb, M]`: for every `h < 2^M`,
`mem[outp+h] := [G[h] = 1 ∧ ∀ t < ti, G[h ^^^ S_ti ^^^ S_t] = 0]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Classical in
/-- The gate of the address `h`. -/
def l2gGateVal (T S : ℕ → ℕ) (ti h : ℕ) : ℕ :=
  if T h = 1 ∧ ∀ t < ti, T (h ^^^ S ti ^^^ S t) = 0 then 1 else 0

/-- The frame of the scan after `k` outputs: everything but the output prefix and the three scratch
bands is kept. -/
def L2GGFr (μ mem : ℕ → ℤ) (outp k hb sib stb m : ℕ) : Prop :=
  ∀ z, (z < outp ∨ outp+k ≤ z) → (z < hb ∨ hb+m ≤ z) → (z < sib ∨ sib+m ≤ z) →
    (z < stb ∨ stb+m ≤ z) → mem z = μ z

/-- The time of `gate`. -/
def l2gGateTime (m ti : ℕ) : ℕ := 32*m+30+2^m*(32*m+39+ti*(74*m+59))

/-- The inputs of `gate`. -/
structure L2GGateIn (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) (pw G sp ti outp hb sib stb m : ℕ)
    (T S : ℕ → ℕ) : Prop where
  hpw : GRd μ r pw (m+1) (fun t => ((2^t : ℕ) : ℤ))
  hT : GRd μ r G (2^m) (fun a => ((T a : ℕ) : ℤ))
  hS : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ))
  hT1 : ∀ a, T a ≤ 1
  hSlt : ∀ t, S t < 2^m
  sPw : pw+(m+1) ≤ lim.space
  sG : G+2^m ≤ lim.space
  sSp : sp+(ti+1) ≤ lim.space
  sOut : outp+2^m ≤ lim.space
  sHb : hb+m ≤ lim.space
  sSib : sib+m ≤ lim.space
  sStb : stb+m ≤ lim.space
  dOPw : L2GDj outp (2^m) pw (m+1)
  dOG : L2GDj outp (2^m) G (2^m)
  dOSp : L2GDj outp (2^m) sp (ti+1)
  dHPw : L2GDj hb m pw (m+1)
  dHG : L2GDj hb m G (2^m)
  dHSp : L2GDj hb m sp (ti+1)
  dSPw : L2GDj sib m pw (m+1)
  dSG : L2GDj sib m G (2^m)
  dSSp : L2GDj sib m sp (ti+1)
  dTPw : L2GDj stb m pw (m+1)
  dTG : L2GDj stb m G (2^m)
  dTSp : L2GDj stb m sp (ti+1)
  dOH : L2GDj outp (2^m) hb m
  dOS : L2GDj outp (2^m) sib m
  dOT : L2GDj outp (2^m) stb m
  dHS : L2GDj hb m sib m
  dHT : L2GDj hb m stb m
  dST : L2GDj sib m stb m

theorem L2GGFr.rd {μ mem : ℕ → ℤ} {outp k hb sib stb m X lx : ℕ} {r r' : Set ℤ} {f : ℕ → ℤ}
    (h : L2GGFr μ mem outp k hb sib stb m) (hk : k ≤ 2^m) (hX : GRd μ r X lx f) (hr : r ⊆ r')
    (d1 : L2GDj outp (2^m) X lx) (d2 : L2GDj hb m X lx) (d3 : L2GDj sib m X lx) (d4 : L2GDj stb m X lx) :
    GRd mem r' X lx f := fun t ht =>
  ⟨by rw [h _ (by unfold L2GDj at d1; omega) (by unfold L2GDj at d2; omega) (by unfold L2GDj at d3; omega)
        (by unfold L2GDj at d4; omega)]; exact (hX t ht).1,hr (hX t ht).2⟩



theorem GRd.frm {μ mem : ℕ → ℤ} {r r' : Set ℤ} {X lx : ℕ} {f : ℕ → ℤ} (h : GRd μ r X lx f)
    (hm : ∀ t < lx, mem (X+t) = μ (X+t)) (hr : r ⊆ r') : GRd mem r' X lx f :=
  fun t ht => ⟨by rw [hm t ht]; exact (h t ht).1,hr (h t ht).2⟩

/-- The registers of the gate scan. -/
def L2GGLoc (σ : State) (pw G sp ti outp hb sib stb m h : ℕ) : Prop :=
  σ.loc 0 = pw ∧ σ.loc 1 = G ∧ σ.loc 2 = sp ∧ σ.loc 3 = ti ∧ σ.loc 4 = outp ∧ σ.loc 5 = hb ∧
    σ.loc 6 = sib ∧ σ.loc 7 = stb ∧ σ.loc 8 = m ∧ σ.loc 9 = h

/-- The inner scan loop of `gate`. -/
def l2gGateInner (pB pX : ℕ) : Stmt :=
  Stmt.for 10 (v 3) (
      .call pB [M (v 2 +' v 10), v 0, v 7, v 8] 13 ;;
      .call pX [v 0, v 5, v 6, v 7, v 8] 12 ;;
      .ite (M (v 1 +' v 12) =' k 1) (.set 11 (k 0)) .skip)

open Classical in
/-- The accumulator after `t` shifts. -/
def l2gAcc (T S : ℕ → ℕ) (ti h t : ℕ) : ℕ :=
  if T h = 1 ∧ ∀ t' < t, T (h ^^^ S ti ^^^ S t') = 0 then 1 else 0

theorem l2gAcc_zero {T S : ℕ → ℕ} {ti h : ℕ} (hT : T h ≤ 1) : l2gAcc T S ti h 0 = T h := by
  unfold l2gAcc
  by_cases hc : T h = 1
  · rw [if_pos ⟨hc,fun t' ht' => absurd ht' (by omega)⟩,hc]
  · rw [if_neg (fun h' => hc h'.1)]; omega

theorem l2gAcc_succ_zero {T S : ℕ → ℕ} {ti h t : ℕ} (hx : T (h ^^^ S ti ^^^ S t) = 0) :
    l2gAcc T S ti h (t+1) = l2gAcc T S ti h t := by
  unfold l2gAcc
  by_cases hc : T h = 1 ∧ ∀ t' < t, T (h ^^^ S ti ^^^ S t') = 0
  · rw [if_pos hc,if_pos ⟨hc.1,fun t' ht' => by
      by_cases e : t' = t
      · subst e; exact hx
      · exact hc.2 t' (by omega)⟩]
  · rw [if_neg hc,if_neg (fun h' => hc ⟨h'.1,fun t' ht' => h'.2 t' (by omega)⟩)]

theorem l2gAcc_succ_one {T S : ℕ → ℕ} {ti h t : ℕ} (hx : T (h ^^^ S ti ^^^ S t) = 1) :
    l2gAcc T S ti h (t+1) = 0 := by
  unfold l2gAcc
  rw [if_neg (fun h' => by have := h'.2 t (by omega); omega)]

set_option maxHeartbeats 8000000 in
theorem l2gGateInner_ends {lim : Limits} {P : Program} {d pB pX : ℕ} (hB : P[pB]? = some l2gBitsBody)
    (hX : P[pX]? = some l2gXorBody) (hd : d < lim.depth) {σ : State} {r : Set ℤ}
    {pw G sp ti outp hb sib stb m h : ℕ} {T S : ℕ → ℕ}
    (hl : L2GGLoc σ pw G sp ti outp hb sib stb m h) (h11 : σ.loc 11 = ((l2gAcc T S ti h 0 : ℕ) : ℤ))
    (hpw : GRd σ.mem r pw (m+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hT : GRd σ.mem r G (2^m) (fun a => ((T a : ℕ) : ℤ)))
    (hS : GRd σ.mem r sp (ti+1) (fun t => ((S t : ℕ) : ℤ)))
    (hHb : GRd σ.mem r hb m (fun t => ((l2gBit h t : ℕ) : ℤ)))
    (hSib : GRd σ.mem r sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)))
    (hh : h < 2^m) (hT1 : ∀ a, T a ≤ 1) (hSlt : ∀ t, S t < 2^m)
    (sPw : pw+(m+1) ≤ lim.space) (sG : G+2^m ≤ lim.space) (sSp : sp+(ti+1) ≤ lim.space)
    (sHb : hb+m ≤ lim.space) (sSib : sib+m ≤ lim.space) (sStb : stb+m ≤ lim.space)
    (dTPw : L2GDj stb m pw (m+1)) (dTG : L2GDj stb m G (2^m)) (dTSp : L2GDj stb m sp (ti+1))
    (dHT : L2GDj hb m stb m) (dST : L2GDj sib m stb m)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^m : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IEnds lim P d (l2gGateInner pB pX) σ r (ti*(74*m+59)+6) fun σ' r' =>
      L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧ σ'.loc 11 = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  unfold l2gGateInner
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hm2 : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have e1 : pw+m ≤ stb ∨ stb+m ≤ pw := by unfold L2GDj at dTPw; omega
  have e2 : hb+m ≤ stb ∨ stb+m ≤ hb := dHT
  have e3 : sib+m ≤ stb ∨ stb+m ≤ sib := dST
  have vfin : ∀ (σ' : State) (r' : Set ℤ) (t : ℕ), L2GGLoc σ' pw G sp ti outp hb sib stb m h → σ'.loc 10 = t →
      σ'.loc 11 = ((l2gAcc T S ti h (t+1) : ℕ) : ℤ) → (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) →
      r ⊆ r' →
      σ'.loc 10 = t ∧ (L2GGLoc { σ' with loc := Function.update σ'.loc 10 ((t : ℤ)+1) } pw G sp ti outp hb sib stb m h ∧
        { σ' with loc := Function.update σ'.loc 10 ((t : ℤ)+1) }.loc 11 = ((l2gAcc T S ti h (t+1) : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
    intro σ' r' t ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ a10 a11 hf hr
    refine ⟨a10,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,hf,hr⟩ <;> simpa [Function.update_apply]
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := hl
  refine IEnds.forVar (I := fun t σ' r' => L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧
    σ'.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) ∧ (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r')
    ti (fun _ => 74*m+51) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,fun z _ => rfl,subset_rfl⟩
    · simpa using c0
    · simpa using c1
    · simpa using c2
    · simpa using c3
    · simpa using c4
    · simpa using c5
    · simpa using c6
    · simpa using c7
    · simpa using c8
    · simpa using c9
    · simpa using h11
  · rintro t σ2 r2 ht h10 ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,a11,hf,hr⟩
    have htt : t < ti := ht
    have rd : ∀ {X lx : ℕ} {f : ℕ → ℤ}, GRd σ.mem r X lx f → (X+lx ≤ stb ∨ stb+m ≤ X) →
        GRd σ2.mem r2 X lx f := fun hX hdd =>
      GRd.frm hX (fun t' ht' => by rw [hf _ (by omega)]) hr
    have rPw := rd hpw (by unfold L2GDj at dTPw; omega)
    have rG := rd hT (by unfold L2GDj at dTG; omega)
    have rSp := rd hS (by unfold L2GDj at dTSp; omega)
    have rHb := rd hHb e2
    have rSib := rd hSib e3
    have hSt := rSp t (by omega)
    refine IEnds.callG (x := 13) (T' := 32*m+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' stb m (fun t' => ((l2gBit (S t) t' : ℕ) : ℤ)))
      (l2gBits_imeets hB (hSlt t) (rPw.mono subset_rfl (by omega)) (by omega) sStb e1.symm hsw hw)
      (.cons (ESR.load (ESR.addN (ESR.var a2) (ESR.var h10) (hW _ (by omega))) (by omega) hSt.1 hSt.2)
        (.cons (ESR.var a0) (.cons (ESR.var a7) (.cons (ESR.var a8) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ3 r3 hR σ3 h13 hl3 hm3
    have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact a0
    have k1 : σ3.loc 1 = G := by rw [hl3 1 (by omega)]; exact a1
    have k2 : σ3.loc 2 = sp := by rw [hl3 2 (by omega)]; exact a2
    have k3 : σ3.loc 3 = ti := by rw [hl3 3 (by omega)]; exact a3
    have k4 : σ3.loc 4 = outp := by rw [hl3 4 (by omega)]; exact a4
    have k5 : σ3.loc 5 = hb := by rw [hl3 5 (by omega)]; exact a5
    have k6 : σ3.loc 6 = sib := by rw [hl3 6 (by omega)]; exact a6
    have k7 : σ3.loc 7 = stb := by rw [hl3 7 (by omega)]; exact a7
    have k8 : σ3.loc 8 = m := by rw [hl3 8 (by omega)]; exact a8
    have k9 : σ3.loc 9 = h := by rw [hl3 9 (by omega)]; exact a9
    have k10 : σ3.loc 10 = t := by rw [hl3 10 (by omega)]; exact h10
    have k11 : σ3.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) := by rw [hl3 11 (by omega)]; exact a11
    have q0 := GRd.of_wr rPw hR (by unfold L2GDj at dTPw; omega)
    have q5 := GRd.of_wr rHb hR (by unfold L2GDj at dHT; omega)
    have q6 := GRd.of_wr rSib hR (by unfold L2GDj at dST; omega)
    have q1 := GRd.of_wr rG hR (by unfold L2GDj at dTG; omega)
    have q7 := hR.rd
    rw [← hm3] at q0 q5 q6 q1 q7
    have hf3 : ∀ z, (z < stb ∨ stb+m ≤ z) → σ3.mem z = σ.mem z := fun z hz => by
      rw [hm3, hR.2.1 z (by omega)]; exact hf z hz
    have hr3 : r ⊆ r3 := hr.trans hR.2.2.1
    clear hl3 hm3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 h10 hf hr rPw rG rSp rHb rSib hSt hR h13
    have hx1 : h ^^^ S ti < 2^m := Nat.xor_lt_two_pow hh (hSlt ti)
    refine IEnds.callG (x := 12) (T' := 42*m+12)
      (R := fun ret μ' r' => ret = ((h ^^^ S ti ^^^ S t : ℕ) : ℤ) ∧ μ' = σ3.mem ∧ r' = r3)
      (l2gXor_imeets hX hh (hSlt ti) (hSlt t) (q0.mono subset_rfl (by omega)) q5 q6 q7 (by omega) (by omega)
        (by omega) (by omega) hsw hw h4)
      (.cons (ESR.var k0) (.cons (ESR.var k5) (.cons (ESR.var k6) (.cons (ESR.var k7)
        (.cons (ESR.var k8) .nil))))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret2 μ4 r4 ⟨hret,hμ4,hr4⟩ σ4 h12 hl4 hm4
    obtain rfl := hr4.symm
    have hm4' : σ4.mem = σ3.mem := hm4.trans hμ4
    have m1 : σ4.loc 1 = G := by rw [hl4 1 (by omega)]; exact k1
    have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
    have m2 : σ4.loc 2 = sp := by rw [hl4 2 (by omega)]; exact k2
    have m3 : σ4.loc 3 = ti := by rw [hl4 3 (by omega)]; exact k3
    have m4 : σ4.loc 4 = outp := by rw [hl4 4 (by omega)]; exact k4
    have m5 : σ4.loc 5 = hb := by rw [hl4 5 (by omega)]; exact k5
    have m6 : σ4.loc 6 = sib := by rw [hl4 6 (by omega)]; exact k6
    have m7 : σ4.loc 7 = stb := by rw [hl4 7 (by omega)]; exact k7
    have m8 : σ4.loc 8 = m := by rw [hl4 8 (by omega)]; exact k8
    have m9 : σ4.loc 9 = h := by rw [hl4 9 (by omega)]; exact k9
    have m10 : σ4.loc 10 = t := by rw [hl4 10 (by omega)]; exact k10
    have m11 : σ4.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) := by rw [hl4 11 (by omega)]; exact k11
    have hx2 : h ^^^ S ti ^^^ S t < 2^m := Nat.xor_lt_two_pow hx1 (hSlt t)
    have hGx := q1 (h ^^^ S ti ^^^ S t) hx2
    rw [← hm4'] at hGx
    have hf4 : ∀ z, (z < stb ∨ stb+m ≤ z) → σ4.mem z = σ.mem z := fun z hz => by rw [hm4']; exact hf3 z hz
    clear hl4 hm4 hμ4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 q0 q5 q6 q1 q7 hf3
    have hacc : ∀ t', T t' = 1 ∨ T t' = 0 := fun t' => by have := hT1 t'; omega
    refine IEnds.l2vsIteEq (ESR.load (ESR.addN (ESR.var m1) (ESR.var (show σ4.loc 12 = ((h ^^^ S ti ^^^ S t : ℕ) : ℤ) by rw [h12, hret]))
      (hW _ (by omega))) (by omega) hGx.1 hGx.2) (ESR.const (n := 1) (hk 1 (by omega)))
      (fun heq => ?_) (fun hne => ?_) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    · have hx1' : T (h ^^^ S ti ^^^ S t) = 1 := by
        have h0 : ((T (h ^^^ S ti ^^^ S t) : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := heq
        exact_mod_cast h0
      refine IEnds.l2vsSetL (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro σ5 h11n hl5 hm5
      exact vfin σ5 r3 t ⟨by rw [hl5 0 (by omega)]; exact m0,by rw [hl5 1 (by omega)]; exact m1,
        by rw [hl5 2 (by omega)]; exact m2,by rw [hl5 3 (by omega)]; exact m3,
        by rw [hl5 4 (by omega)]; exact m4,by rw [hl5 5 (by omega)]; exact m5,
        by rw [hl5 6 (by omega)]; exact m6,by rw [hl5 7 (by omega)]; exact m7,
        by rw [hl5 8 (by omega)]; exact m8,by rw [hl5 9 (by omega)]; exact m9⟩
        (by rw [hl5 10 (by omega)]; exact m10) (by rw [h11n, l2gAcc_succ_one hx1']; rfl)
        (fun z hz => by rw [hm5]; exact hf4 z hz) hr3
    · have hx0 : T (h ^^^ S ti ^^^ S t) = 0 := by
        have := hT1 (h ^^^ S ti ^^^ S t); have : T (h ^^^ S ti ^^^ S t) ≠ 1 := fun h' => hne (by show ((T (h ^^^ S ti ^^^ S t) : ℕ) : ℤ) = ((1 : ℕ) : ℤ); rw [h'])
        omega
      refine IEnds.skip (vfin σ4 r3 t ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ m10
        (by rw [m11, l2gAcc_succ_zero hx0]) hf4 hr3)
  · rintro σ' r' hl ⟨hlc,h11',hf',hr'⟩
    exact ⟨hlc,h11',hf',hr'⟩
  · rintro t σ' r' ht hl ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,_⟩
    exact ESR.var a3
  · have : ti ≤ lim.space := by omega
    exact hW _ this
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)

theorem l2gGate_imeets {lim : Limits} {P : Program} {d p pB pX : ℕ}
    (hP : P[p]? = some (l2gGateBody pB pX)) (hB : P[pB]? = some l2gBitsBody)
    (hX : P[pX]? = some l2gXorBody) (hd : d < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ}
    {pw G sp ti outp hb sib stb m : ℕ} {T S : ℕ → ℕ}
    (hin : L2GGateIn μ r lim pw G sp ti outp hb sib stb m T S)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^m : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(G : ℤ),(sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ),(m : ℤ)]
      μ r (l2gGateTime m ti)
      fun _ μ' r' => (∀ h < 2^m, μ' (outp+h) = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧ ((outp+h : ℕ) : ℤ) ∈ r') ∧
        L2GGFr μ μ' outp (2^m) hb sib stb m ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gGateBody
  obtain ⟨hpw,hT,hS,hT1,hSlt,sPw,sG,sSp,sOut,sHb,sSib,sStb,dOPw,dOG,dOSp,dHPw,dHG,dHSp,dSPw,dSG,dSSp,dTPw,dTG,dTSp,
    dOH,dOS,dOT,dHS,dHT,dST⟩ := hin
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hW2 : ∀ z : ℕ, z ≤ 2^m → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hm2 : m ≤ 2^m := (Nat.lt_two_pow_self).le
  set σ0 : State := ⟨frame [(pw : ℤ),(G : ℤ),(sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ),(m : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = G := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = sp := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = ti := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = outp := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = hb := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = sib := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = stb := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = m := by simp [hσ0,frame]
  have hSti := hS ti (by omega)
  refine IEnds.callG (x := 13) (T' := 32*m+6)
    (R := fun _ μ' r' => GWr μ μ' r r' sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)))
    (l2gBits_imeets hB (hSlt ti) (hpw.mono subset_rfl (by omega)) (by omega) sSib
      (by unfold L2GDj at dSPw; omega) hsw hw)
    (.cons (ESR.load (ESR.addN (ESR.var f2) (ESR.var f3) (hW _ (by omega))) (by omega) hSti.1 hSti.2)
      (.cons (ESR.var f0) (.cons (ESR.var f6) (.cons (ESR.var f8) .nil)))) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2gGateTime]; omega) ?_
  intro ret μ1 r1 hR σ1 h13 hl1 hm1
  have g0 : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = G := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = sp := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = ti := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = outp := by rw [hl1 4 (by omega)]; exact f4
  have g5 : σ1.loc 5 = hb := by rw [hl1 5 (by omega)]; exact f5
  have g6 : σ1.loc 6 = sib := by rw [hl1 6 (by omega)]; exact f6
  have g7 : σ1.loc 7 = stb := by rw [hl1 7 (by omega)]; exact f7
  have g8 : σ1.loc 8 = m := by rw [hl1 8 (by omega)]; exact f8
  have hrd1 : GRd σ1.mem r1 sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) := by rw [hm1]; exact hR.rd
  have hfr1 : L2GGFr μ σ1.mem outp 0 hb sib stb m := fun z h1 h2 h3 h4 => by
    rw [hm1, hR.2.1 z (by omega)]
  have hr1 : r ⊆ r1 := hR.2.2.1
  clear hl1 hm1 hR f0 f1 f2 f3 f4 f5 f6 f7 f8 h13
  have hm0 : ∀ z, (z < outp ∨ outp+0 ≤ z) → z < hb ∨ hb+m ≤ z → z < sib ∨ sib+m ≤ z → z < stb ∨ stb+m ≤ z →
    σ1.mem z = μ z := hfr1
  refine IEnds.forVar (I := fun h σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = G ∧ σ'.loc 2 = sp ∧ σ'.loc 3 = ti ∧
      σ'.loc 4 = outp ∧ σ'.loc 5 = hb ∧ σ'.loc 6 = sib ∧ σ'.loc 7 = stb ∧ σ'.loc 8 = m ∧
      L2GGFr μ σ'.mem outp h hb sib stb m ∧ r ⊆ r' ∧
      GRd σ'.mem r' sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) ∧
      ∀ h' < h, σ'.mem (outp+h') = ((l2gGateVal T S ti h' : ℕ) : ℤ) ∧ ((outp+h' : ℕ) : ℤ) ∈ r')
    (2^m) (fun _ => 32*m+28+ti*(74*m+59)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,
      by simpa using g5,by simpa using g6,by simpa using g7,by simpa using g8,hfr1,hr1,hrd1,
      fun h' hh' => absurd hh' (by omega)⟩
  · rintro h σ2 r2 hh a9 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    have hh' : h < 2^m := hh
    have rPw := L2GGFr.rd hfr hh'.le hpw hr dOPw dHPw dSPw dTPw
    have rG := L2GGFr.rd hfr hh'.le hT hr dOG dHG dSG dTG
    have rSp := L2GGFr.rd hfr hh'.le hS hr dOSp dHSp dSSp dTSp
    refine IEnds.callG (x := 13) (T' := 32*m+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' hb m (fun t => ((l2gBit h t : ℕ) : ℤ)))
      (l2gBits_imeets hB hh' (rPw.mono subset_rfl (by omega)) (by omega) sHb
        (by unfold L2GDj at dHPw; omega) hsw hw)
      (.cons (ESR.var a9) (.cons (ESR.var a0) (.cons (ESR.var a5) (.cons (ESR.var a8) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ1 r1 hR σ3 h13 hl3 hm3
    have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact a0
    have k1 : σ3.loc 1 = G := by rw [hl3 1 (by omega)]; exact a1
    have k2 : σ3.loc 2 = sp := by rw [hl3 2 (by omega)]; exact a2
    have k3 : σ3.loc 3 = ti := by rw [hl3 3 (by omega)]; exact a3
    have k4 : σ3.loc 4 = outp := by rw [hl3 4 (by omega)]; exact a4
    have k5 : σ3.loc 5 = hb := by rw [hl3 5 (by omega)]; exact a5
    have k6 : σ3.loc 6 = sib := by rw [hl3 6 (by omega)]; exact a6
    have k7 : σ3.loc 7 = stb := by rw [hl3 7 (by omega)]; exact a7
    have k8 : σ3.loc 8 = m := by rw [hl3 8 (by omega)]; exact a8
    have k9 : σ3.loc 9 = h := by rw [hl3 9 (by omega)]; exact a9
    have qPw : GRd σ3.mem r1 pw (m+1) (fun t => ((2^t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rPw hR (by unfold L2GDj at dHPw; omega)
    have qG : GRd σ3.mem r1 G (2^m) (fun a => ((T a : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rG hR (by unfold L2GDj at dHG; omega)
    have qSp : GRd σ3.mem r1 sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rSp hR (by unfold L2GDj at dHSp; omega)
    have qSib : GRd σ3.mem r1 sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr hsb hR (by unfold L2GDj at dHS; omega)
    have qHb : GRd σ3.mem r1 hb m (fun t => ((l2gBit h t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
    have hr21 : r2 ⊆ r1 := hR.2.2.1
    have hmu : ∀ z, (z < hb ∨ hb+m ≤ z) → σ3.mem z = σ2.mem z := fun z hz => by
      rw [hm3]; exact hR.2.1 z (by omega)
    clear hl3 hm3 h13 hR a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rPw rG rSp
    have hTh := qG h hh'
    refine IEnds.setG (x := 11) (z := ((T h : ℕ) : ℤ))
      (ESR.load (ESR.addN (ESR.var k1) (ESR.var k9) (hW _ (by omega))) (by omega) hTh.1 hTh.2)
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro σ4 h11 hl4 hm4
    have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
    have m1 : σ4.loc 1 = G := by rw [hl4 1 (by omega)]; exact k1
    have m2 : σ4.loc 2 = sp := by rw [hl4 2 (by omega)]; exact k2
    have m3 : σ4.loc 3 = ti := by rw [hl4 3 (by omega)]; exact k3
    have m4 : σ4.loc 4 = outp := by rw [hl4 4 (by omega)]; exact k4
    have m5 : σ4.loc 5 = hb := by rw [hl4 5 (by omega)]; exact k5
    have m6 : σ4.loc 6 = sib := by rw [hl4 6 (by omega)]; exact k6
    have m7 : σ4.loc 7 = stb := by rw [hl4 7 (by omega)]; exact k7
    have m8 : σ4.loc 8 = m := by rw [hl4 8 (by omega)]; exact k8
    have m9 : σ4.loc 9 = h := by rw [hl4 9 (by omega)]; exact k9
    have hmem4 : σ4.mem = σ3.mem := hm4
    clear hl4 hm4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    refine IEnds.l2vsSeq (T₁ := ti*(74*m+59)+6)
      (Q₁ := fun σ' r' => L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧
        σ'.loc 11 = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ4.mem z) ∧ r1 ⊆ r')
      (l2gGateInner_ends hB hX hd ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ (by rw [h11, l2gAcc_zero (hT1 h)])
        (by rw [hmem4]; exact qPw) (by rw [hmem4]; exact qG) (by rw [hmem4]; exact qSp)
        (by rw [hmem4]; exact qHb) (by rw [hmem4]; exact qSib) hh' hT1 hSlt (by omega) (by omega) (by omega)
        sHb sSib sStb dTPw dTG dTSp dHT dST hsw hw h4) ?_
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    rintro σ5 r5 ⟨⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9⟩,n11,hf5,hr15⟩
    refine IEnds.l2vsStoreL (b := outp+h) (ESR.addN (ESR.var n4) (ESR.var n9) (hW _ (by omega)))
      (ESR.var n11) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro σ6 hl6 hm6 ho6
    have hmem : ∀ z, z ≠ outp+h → (z < hb ∨ hb+m ≤ z) → (z < stb ∨ stb+m ≤ z) → σ6.mem z = σ2.mem z :=
      fun z hz1 hz2 hz3 => by
        rw [ho6 z hz1, hf5 z hz3, hmem4, hmu z hz2]
    have hr2' : r2 ⊆ insert ((outp+h : ℕ) : ℤ) r5 := fun x hx => Or.inr (hr15 (hr21 hx))
    refine ⟨by rw [hl6]; exact n9,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Function.update_apply, hl6, n0]
    · simpa [Function.update_apply, hl6, n1]
    · simpa [Function.update_apply, hl6, n2]
    · simpa [Function.update_apply, hl6, n3]
    · simpa [Function.update_apply, hl6, n4]
    · simpa [Function.update_apply, hl6, n5]
    · simpa [Function.update_apply, hl6, n6]
    · simpa [Function.update_apply, hl6, n7]
    · simpa [Function.update_apply, hl6, n8]
    · intro z h1 h2 h3 h4
      show σ6.mem z = μ z
      rw [hmem z (by omega) h2 h4]; exact hfr z (by omega) h2 h3 h4
    · exact hr.trans (hr21.trans (hr15.trans (Set.subset_insert _ _)))
    · intro t ht
      refine ⟨?_,hr2' (hsb t ht).2⟩
      show σ6.mem (sib+t) = _
      rw [hmem _ (by unfold L2GDj at dOS; omega) (by unfold L2GDj at dHS; omega)
        (by unfold L2GDj at dST; omega)]
      exact (hsb t ht).1
    · intro h'' hh''
      by_cases he : h'' = h
      · subst he
        refine ⟨by simpa using hm6,Set.mem_insert _ _⟩
      · have hlt : h'' < h := by omega
        refine ⟨?_,hr2' (hout h'' hlt).2⟩
        show σ6.mem (outp+h'') = _
        rw [hmem _ (by omega) (by unfold L2GDj at dOH; omega) (by unfold L2GDj at dOT; omega)]
        exact (hout h'' hlt).1
  · rintro σ' r' hl ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    exact ⟨hout,hfr,hr⟩
  · rintro j σ' r' hj hl ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    have rPw := L2GGFr.rd hfr hj hpw hr dOPw dHPw dSPw dTPw
    exact ESR.load (ESR.addN (ESR.var a0) (ESR.var a8) (hW _ (by omega))) (by omega)
      (rPw m (by omega)).1 (rPw m (by omega)).2
  · exact hw
  · unfold l2gGateTime
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,Finset.sum_const,
      Finset.card_range,smul_eq_mul]
    rw [show 1+1+1+1+(32*m+28+ti*(74*m+59))+7 = 32*m+39+ti*(74*m+59) by omega]
    generalize 2^m * (32*m+39+ti*(74*m+59)) = Y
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
# L2 writer, raw gates: the outer loop `outer`

For every block `ρ < B` of the sorted catalog: bits of its mask, the table `gtab`, the scan `gate`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A final call. -/
theorem IEnds.l2gCallL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p x : ℕ}
    {args : List Expr} {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    {Q : State → Set ℤ → Prop} (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hargs : List.Forall₂ (ESR lim σ r) args vals) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  have ha := ESR.args hargs
  IEnds.call hp ha.1 ha.2.1 ha.2.2 hd hT h

/-- `b` equals `a` off the set `S`. -/
def L2GPres (a b : ℕ → ℤ) (S : ℕ → Prop) : Prop := ∀ z, ¬ S z → b z = a z

theorem L2GPres.refl (a : ℕ → ℤ) (S : ℕ → Prop) : L2GPres a a S := fun _ _ => rfl

theorem L2GPres.trans {a b c : ℕ → ℤ} {S1 S2 S : ℕ → Prop} (h1 : L2GPres a b S1) (h2 : L2GPres b c S2)
    (hS : ∀ z, S1 z ∨ S2 z → S z) : L2GPres a c S := fun z hz =>
  (h2 z (fun h => hz (hS z (Or.inr h)))).trans (h1 z (fun h => hz (hS z (Or.inl h))))

theorem L2GPres.mono {a b : ℕ → ℤ} {S S' : ℕ → Prop} (h : L2GPres a b S) (hS : ∀ z, S z → S' z) :
    L2GPres a b S' := fun z hz => h z (fun h' => hz (hS z h'))

theorem L2GPres.rd {a b : ℕ → ℤ} {S : ℕ → Prop} {r r' : Set ℤ} {X lx : ℕ} {f : ℕ → ℤ}
    (h : L2GPres a b S) (hX : GRd a r X lx f) (hS : ∀ t < lx, ¬ S (X+t)) (hr : r ⊆ r') :
    GRd b r' X lx f := fun t ht => ⟨by rw [h _ (hS t ht)]; exact (hX t ht).1,hr (hX t ht).2⟩

theorem L2GPres.of_wr {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n : ℕ} {f : ℕ → ℤ} (h : GWr μ μ' r r' p n f) :
    L2GPres μ μ' (fun z => p ≤ z ∧ z < p+n) := fun z hz => h.2.1 z (by omega)

theorem l2gTabUpTo_le (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) :
    l2gTabUpTo fq fg rbf fcap W rc mM y a ≤ 1 := by
  unfold l2gTabUpTo; split_ifs <;> omega

/-- Everything the outer loop touches after `k` outputs. -/
def L2GTch (qb yb G hb sib stb outp W mM k : ℕ) (z : ℕ) : Prop :=
  (qb ≤ z ∧ z < qb+W) ∨ (yb ≤ z ∧ z < yb+W) ∨ (G ≤ z ∧ z < G+2^mM) ∨ (hb ≤ z ∧ z < hb+mM) ∨
  (sib ≤ z ∧ z < sib+mM) ∨ (stb ≤ z ∧ z < stb+mM) ∨ (outp ≤ z ∧ z < outp+k)

/-- The locals of the outer loop. -/
def l2gOVals (pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb : ℕ) : List ℤ :=
  [(pw : ℤ),(sc : ℤ),(B : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ),
    (sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ)]

/-- The time of `outer`. -/
def l2gOuterTime (mM W rc ti B : ℕ) : ℕ :=
  B*(l2gTabTime mM W rc + l2gGateTime mM ti + 32*W + 68) + 6


set_option maxHeartbeats 16000000 in
theorem l2gOuter_imeets {lim : Limits} {P : Program} {d p pB pT pG pS pO pI pX : ℕ}
    (hP : P[p]? = some (l2gOuterBody pB pT pG)) (hB : P[pB]? = some l2gBitsBody)
    (hT : P[pT]? = some (l2gTabBody pB pS pO pI)) (hS : P[pS]? = some l2gSubBody)
    (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hG : P[pG]? = some (l2gGateBody pB pX)) (hX : P[pX]? = some l2gXorBody)
    (hd : d+1 < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ}
    {pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb : ℕ} {fsc fg rbf fcap S : ℕ → ℕ}
    (hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hsc : GRd μ r sc B (fun t => ((fsc t : ℕ) : ℤ))) (hsc2 : ∀ t, fsc t < 2^W)
    (hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)))
    (hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)))
    (hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r)
    (hsp : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ)))
    (hg1 : ∀ i, fg i ≤ 1) (hr1 : ∀ i, rbf i ≤ 1) (hMW : mM ≤ W) (hSlt : ∀ t, S t < 2^mM)
    (l1 : sc+B ≤ pw) (l2 : g1+mM*W ≤ pw) (l3 : cp+3*rc ≤ pw) (l4 : sp+(ti+1) ≤ pw)
    (c1 : pw+(W+1) ≤ qb) (c2 : qb+W ≤ yb) (c3 : yb+W ≤ hb) (c4 : hb+mM ≤ sib) (c5 : sib+mM ≤ stb)
    (c6 : stb+mM ≤ rb) (c7 : rb+rc*W ≤ G) (c8 : G+2^mM ≤ outp) (c9 : outp+B*2^mM ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb) μ r
      (l2gOuterTime mM W rc ti B)
      fun _ μ' r' => (∀ ρ < B, ∀ h < 2^mM,
          μ' (outp+ρ*2^mM+h) = ((l2gGateVal (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
            ((outp+ρ*2^mM+h : ℕ) : ℤ) ∈ r') ∧
        L2GPres μ μ' (L2GTch qb yb G hb sib stb outp W mM (B*2^mM)) ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gOuterBody
  have hd0 : d < lim.depth := by omega
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hMW2 : 2^mM ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have hw2 : ((2^mM : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hMW2) hw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hlt : W < 2^W := Nat.lt_two_pow_self
  have hlt2 : mM < 2^mM := Nat.lt_two_pow_self
  have hB1 : B ≤ B*2^mM := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine IEnds.forVar (I := fun ρ σ' r' => (∀ i, i < 18 → σ'.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W
        sp ti outp hb sib stb).getD i 0) ∧
      L2GPres μ σ'.mem (L2GTch qb yb G hb sib stb outp W mM (ρ*2^mM)) ∧ r ⊆ r' ∧
      ∀ ρ' < ρ, ∀ h < 2^mM,
        σ'.mem (outp+ρ'*2^mM+h) = ((l2gGateVal (l2gTabUpTo (l2gBit (fsc ρ')) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
          ((outp+ρ'*2^mM+h : ℕ) : ℤ) ∈ r')
    B (fun _ => l2gTabTime mM W rc + l2gGateTime mM ti + 32*W+60) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun i hi => ?_,?_,subset_rfl,fun ρ' hρ' => absurd hρ' (by omega)⟩
    · have hne : i ≠ 18 := by omega
      simp only [Function.update_apply, hne, if_false]
      rfl
    · exact L2GPres.refl _ _
  · rintro ρ σ2 r2 hρ h18 ⟨hv,pres,hr,hout⟩
    have hρB : ρ < B := hρ
    have hρ1 : ρ*2^mM + 2^mM ≤ B*2^mM := by
      have := Nat.mul_le_mul_right (2^mM) (show ρ+1 ≤ B by omega)
      rw [Nat.add_mul] at this; simpa using this
    have hv1 : σ2.loc 1 = sc := by simpa [l2gOVals] using hv 1 (by norm_num)
    have hv0 : σ2.loc 0 = pw := by simpa [l2gOVals] using hv 0 (by norm_num)
    have hv3 : σ2.loc 3 = qb := by simpa [l2gOVals] using hv 3 (by norm_num)
    have hv11 : σ2.loc 11 = W := by simpa [l2gOVals] using hv 11 (by norm_num)
    have rdb : ∀ {X lx : ℕ} {f : ℕ → ℤ}, GRd μ r X lx f → (∀ t < lx, ¬ L2GTch qb yb G hb sib stb outp W mM (ρ*2^mM) (X+t)) →
        GRd σ2.mem r2 X lx f := fun hX hS => pres.rd hX hS hr
    have rPw : GRd σ2.mem r2 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := rdb hpw (fun t ht => by unfold L2GTch; omega)
    have rSc : GRd σ2.mem r2 sc B (fun t => ((fsc t : ℕ) : ℤ)) := rdb hsc (fun t ht => by unfold L2GTch; omega)
    have rG1 : GRd σ2.mem r2 g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)) := rdb hg (fun t ht => by unfold L2GTch; omega)
    have rRb : GRd σ2.mem r2 rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)) := rdb hrb (fun t ht => by unfold L2GTch; omega)
    have rSp : GRd σ2.mem r2 sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) := rdb hsp (fun t ht => by unfold L2GTch; omega)
    have rCp : ∀ i < rc, σ2.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r2 := fun i hi =>
      ⟨by rw [pres _ (by unfold L2GTch; omega)]; exact (hcap i hi).1,hr (hcap i hi).2⟩
    have hsc_ρ := rSc ρ hρB
    refine IEnds.callG (x := 19) (T' := 32*W+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' qb W (fun t => ((l2gBit (fsc ρ) t : ℕ) : ℤ)))
      (l2gBits_imeets hB (hsc2 ρ) (rPw.mono subset_rfl (by omega)) (by omega) (by omega) (by omega) hsw hw)
      (.cons (ESR.load (ESR.addN (ESR.var hv1) (ESR.var h18) (hW _ (by omega))) (by omega) hsc_ρ.1 hsc_ρ.2)
        (.cons (ESR.var hv0) (.cons (ESR.var hv3) (.cons (ESR.var hv11) .nil)))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ1 r1 hR σ3 h19 hl3 hm3
    have hv3' : ∀ i, i < 18 → σ3.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 :=
      fun i hi => by rw [hl3 i (by omega)]; exact hv i hi
    have hrr1 : r2 ⊆ r1 := hR.2.2.1
    have h18' : σ3.loc 18 = ρ := by rw [hl3 18 (by omega)]; exact h18
    have pS1 : L2GPres σ2.mem σ3.mem (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) := by
      rw [hm3]; exact (L2GPres.of_wr hR).mono (fun z hz => by unfold L2GTch; omega)
    have rQ : GRd σ3.mem r1 qb W (fun t => ((l2gBit (fsc ρ) t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
    have sS := fun {X lx : ℕ} {f : ℕ → ℤ} (hX : GRd σ2.mem r2 X lx f) (hS : ∀ t < lx, ¬ L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM) (X+t)) (hr' : r2 ⊆ r1) => pS1.rd hX hS hr'
    have q0 : GRd σ3.mem r1 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := pS1.rd rPw (fun t ht => by unfold L2GTch; omega) hrr1
    have q1 : GRd σ3.mem r1 g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)) := pS1.rd rG1 (fun t ht => by unfold L2GTch; omega) hrr1
    have q2 : GRd σ3.mem r1 rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)) := pS1.rd rRb (fun t ht => by unfold L2GTch; omega) hrr1
    have q3 : ∀ i < rc, σ3.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r1 := fun i hi =>
      ⟨by rw [pS1 _ (by unfold L2GTch; omega)]; exact (rCp i hi).1,hrr1 (rCp i hi).2⟩
    have hvv : ∀ i, i < 18 → ∀ x : ℤ, (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 = x → σ3.loc i = x :=
      fun i hi x hx => by rw [hv3' i hi, hx]
    have v0 : σ3.loc 0 = pw := hvv 0 (by norm_num) _ (by simp [l2gOVals])
    have v3 : σ3.loc 3 = qb := hvv 3 (by norm_num) _ (by simp [l2gOVals])
    have v4 : σ3.loc 4 = yb := hvv 4 (by norm_num) _ (by simp [l2gOVals])
    have v5 : σ3.loc 5 = g1 := hvv 5 (by norm_num) _ (by simp [l2gOVals])
    have v6 : σ3.loc 6 = rb := hvv 6 (by norm_num) _ (by simp [l2gOVals])
    have v7 : σ3.loc 7 = rc := hvv 7 (by norm_num) _ (by simp [l2gOVals])
    have v8 : σ3.loc 8 = cp := hvv 8 (by norm_num) _ (by simp [l2gOVals])
    have v9 : σ3.loc 9 = G := hvv 9 (by norm_num) _ (by simp [l2gOVals])
    have v10 : σ3.loc 10 = mM := hvv 10 (by norm_num) _ (by simp [l2gOVals])
    have v11 : σ3.loc 11 = W := hvv 11 (by norm_num) _ (by simp [l2gOVals])
    have hTabIn : L2GTabIn σ3.mem r1 lim pw qb yb g1 rb rc cp G mM W (l2gBit (fsc ρ)) fg rbf fcap :=
      ⟨q0,rQ,q1,q2,q3,fun q => by have := l2gBit_lt (fsc ρ) q; omega,hg1,hr1,hMW,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega⟩
    refine IEnds.callG (x := 19) (T' := l2gTabTime mM W rc)
      (R := fun _ μ' r' => L2GTabOut σ3.mem μ' r1 r' yb G W mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)))
      (l2gTab_imeets hT hB hS hO hI hd hTabIn hsw hw h4)
      (.cons (ESR.var v0) (.cons (ESR.var v3) (.cons (ESR.var v4) (.cons (ESR.var v5) (.cons (ESR.var v6)
        (.cons (ESR.var v7) (.cons (ESR.var v8) (.cons (ESR.var v9) (.cons (ESR.var v10)
          (.cons (ESR.var v11) .nil)))))))))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret2 μ2 r2' hTab σ4 h19' hl4 hm4
    have hTab' : L2GTabOut σ3.mem σ4.mem r1 r2' yb G W mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) := by rw [hm4]; exact hTab
    have hrr2 : r1 ⊆ r2' := hTab'.2.2
    have pS2 : L2GPres σ2.mem σ4.mem (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) :=
      pS1.trans (S2 := fun z => (G ≤ z ∧ z < G+2^mM) ∨ (yb ≤ z ∧ z < yb+W))
        (fun z (hz : ¬ ((G ≤ z ∧ z < G+2^mM) ∨ (yb ≤ z ∧ z < yb+W))) => hTab'.2.1 z (by omega) (by omega))
        (fun z hz => by simp only [L2GTch] at hz ⊢; omega)
    have hv4 : ∀ i, i < 18 → σ4.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 :=
      fun i hi => by rw [hl4 i (by omega)]; exact hv3' i hi
    have hvv4 : ∀ i, i < 18 → ∀ x : ℤ, (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 = x →
        σ4.loc i = x := fun i hi x hx => by rw [hv4 i hi, hx]
    have w0 : σ4.loc 0 = pw := hvv4 0 (by norm_num) _ (by simp [l2gOVals])
    have w9 : σ4.loc 9 = G := hvv4 9 (by norm_num) _ (by simp [l2gOVals])
    have w10 : σ4.loc 10 = mM := hvv4 10 (by norm_num) _ (by simp [l2gOVals])
    have w12 : σ4.loc 12 = sp := hvv4 12 (by norm_num) _ (by simp [l2gOVals])
    have w13 : σ4.loc 13 = ti := hvv4 13 (by norm_num) _ (by simp [l2gOVals])
    have w14 : σ4.loc 14 = outp := hvv4 14 (by norm_num) _ (by simp [l2gOVals])
    have w15 : σ4.loc 15 = hb := hvv4 15 (by norm_num) _ (by simp [l2gOVals])
    have w16 : σ4.loc 16 = sib := hvv4 16 (by norm_num) _ (by simp [l2gOVals])
    have w17 : σ4.loc 17 = stb := hvv4 17 (by norm_num) _ (by simp [l2gOVals])
    have w18 : σ4.loc 18 = ρ := by rw [hl4 18 (by omega)]; exact h18'
    have hrr12 : r2 ⊆ r2' := hrr1.trans hrr2
    have r4Pw : GRd σ4.mem r2' pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      pS2.rd rPw (fun t ht => by unfold L2GTch; omega) hrr12
    have r4Sp : GRd σ4.mem r2' sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) :=
      pS2.rd rSp (fun t ht => by unfold L2GTch; omega) hrr12
    have pwM := r4Pw mM (by omega)
    have hGin : L2GGateIn σ4.mem r2' lim pw G sp ti (outp+ρ*2^mM) hb sib stb mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S :=
      ⟨r4Pw.mono subset_rfl (by omega),fun a ha => hTab'.1 a ha,r4Sp,l2gTabUpTo_le _ _ _ _ _ _ _ _,hSlt,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega⟩
    refine IEnds.l2gCallL (x := 19) (T' := l2gGateTime mM ti)
      (R := fun _ μ' r' => (∀ h < 2^mM, μ' (outp+ρ*2^mM+h) = ((l2gGateVal
          (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
            ((outp+ρ*2^mM+h : ℕ) : ℤ) ∈ r') ∧
        L2GGFr σ4.mem μ' (outp+ρ*2^mM) (2^mM) hb sib stb mM ∧ r2' ⊆ r')
      (l2gGate_imeets hG hB hX (by omega) hGin hsw hw2 h4)
      (.cons (ESR.var w0) (.cons (ESR.var w9) (.cons (ESR.var w12) (.cons (ESR.var w13)
        (.cons (ESR.addN (ESR.var w14) (ESR.mulN (ESR.var w18)
          (ESR.load (ESR.addN (ESR.var w0) (ESR.var w10) (hW _ (by omega))) (by omega) pwM.1 pwM.2)
          (hW _ (by omega))) (hW _ (by omega)))
        (.cons (ESR.var w15) (.cons (ESR.var w16) (.cons (ESR.var w17) (.cons (ESR.var w10) .nil))))))))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    rintro ret3 μ3 r3 ⟨hgt,hfr,hrr3⟩
    have pS3 : L2GPres σ2.mem μ3 (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) :=
      pS2.trans (S2 := L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM))
        (fun z hz => hfr z (by unfold L2GTch at hz; omega) (by unfold L2GTch at hz; omega)
          (by unfold L2GTch at hz; omega) (by unfold L2GTch at hz; omega)) (fun z hz => hz.elim id id)
    have hrr3' : r2 ⊆ r3 := hrr12.trans hrr3
    have e1 : (ρ+1)*2^mM = ρ*2^mM+2^mM := by ring
    refine ⟨by simp [Function.update_apply, w18],?_,?_,?_,?_⟩
    · intro i hi
      show Function.update (Function.update σ4.loc 19 ret3) 18 ((ρ:ℤ)+1) i = _
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hv4 i hi
    · show L2GPres μ μ3 _
      refine pres.trans pS3 (fun z hz => ?_)
      rw [e1]; unfold L2GTch at hz ⊢; omega
    · exact hr.trans hrr3'
    · intro ρ' hρ' h hh
      by_cases he : ρ' = ρ
      · subst he
        exact hgt h hh
      · have hlt : ρ' < ρ := by omega
        have hρ2 : ρ'*2^mM + 2^mM ≤ ρ*2^mM := by
          have := Nat.mul_le_mul_right (2^mM) (show ρ'+1 ≤ ρ by omega)
          rw [Nat.add_mul] at this; simpa using this
        refine ⟨?_,hrr3' (hout ρ' hlt h hh).2⟩
        show μ3 _ = _
        rw [pS3 _ (by unfold L2GTch; omega)]
        exact (hout ρ' hlt h hh).1
  · rintro σ' r' hl ⟨hv,pres,hr,hout⟩
    exact ⟨hout,pres,hr⟩
  · rintro j σ' r' hj hl ⟨hv,pres,hr,hout⟩
    have hv2 : σ'.loc 2 = B := by simpa [l2gOVals] using hv 2 (by norm_num)
    exact ESR.var hv2
  · have : B ≤ lim.space := by omega
    exact hW _ this
  · unfold l2gOuterTime
    simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the power table `[dst, n] ↦ (2^i)_{i ≤ n}`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gPw_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gPwBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {dst n : ℕ} (hsp : dst+n+1 ≤ lim.space)
    (hw : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ),(n : ℤ)] μ r (23*n+9)
      fun _ μ' r' => GWr μ μ' r r' dst (n+1) (fun t => ((2^t : ℕ) : ℤ)) := by
  refine IMeets.of_body hP ?_
  unfold l2gPwBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^(n+1) → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hpos : ∀ t ≤ n, 2^t ≤ 2^(n+1) := fun t ht => Nat.pow_le_pow_right (by norm_num) (by omega)
  set σ0 : State := ⟨frame [(dst : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = dst := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = n := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = 0 := by simp [hσ0,frame]
  refine IEnds.storeG (b := dst) (ESR.var f0) (ESR.const (n := 1) (hWn 1 (Nat.one_le_two_pow)))
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
  have g0 : σ1.loc 0 = dst := by rw [hl1]; exact f0
  have g1 : σ1.loc 1 = n := by rw [hl1]; exact f1
  have g2 : σ1.loc 2 = 0 := by rw [hl1]; exact f2
  refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = dst ∧ σ'.loc 1 = n ∧
      GWr μ σ'.mem r r' dst (j+1) (fun t => ((2^t : ℕ) : ℤ))) n (fun _ => 15) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simpa using g0,by simpa using g1,fun t ht => ?_,fun z hz => ?_,?_,fun t ht => ?_⟩
    · have : t = 0 := by omega
      subst this; simpa using hm1
    · rw [ho1 z (by omega)]
    · exact Set.subset_insert _ _
    · have : t = 0 := by omega
      subst this; simp
  · rintro j σ2 r2 hj h2 ⟨i0,i1,i2,i3,i4,i5⟩
    have hrd : GRd σ2.mem r2 dst (j+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      GWr.rd (show GWr μ σ2.mem r r2 dst (j+1) _ from ⟨i2,i3,i4,i5⟩)
    have hj0 := hrd j (by omega)
    have hjj : ((dst+j : ℕ) : ℤ) ∈ r2 := hj0.2
    have a1 : ESR lim σ2 r2 (v 0 +' v 2 +' k 1) ((dst+j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var i0) (ESR.var h2) (hW _ (by omega))) (ESR.const (n := 1) (by omega)) (hW _ (by omega))
    have ld : ESR lim σ2 r2 (M (v 0 +' v 2)) ((2^j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i0) (ESR.var h2) (hW _ (by omega))) (by omega) (by rw [hj0.1]) hjj
    have e1 : ESR lim σ2 r2 (M (v 0 +' v 2) +' M (v 0 +' v 2)) ((2^j+2^j : ℕ) : ℤ) :=
      ESR.addN ld ld (hWn _ (by have := hpos (j+1) (by omega); rw [pow_succ] at this; omega))
    refine IEnds.l2vsStoreL (b := dst+j+1) a1 e1 (by omega) (by simp only [Expr.cost]; omega) ?_
    intro σ3 hl3 hm3 ho3
    have hp2 : 2^j+2^j = 2^(j+1) := by rw [pow_succ]; ring
    refine ⟨by rw [hl3]; exact h2,by rw [hl3]; exact i0,by rw [hl3]; exact i1,?_,?_,?_,?_⟩
    · intro t ht
      by_cases htj : t < j+1
      · rw [ho3 _ (by omega)]; exact (hrd t htj).1
      · have : t = j+1 := by omega
        subst this; show σ3.mem (dst+j+1) = _; rw [hm3, hp2]
    · intro z hz
      rw [ho3 z (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · intro t ht
      by_cases htj : t < j+1
      · exact Set.mem_insert_of_mem _ (i5 t htj)
      · have : t = j+1 := by omega
        subst this; exact Set.mem_insert _ _
  · rintro σ' r' hl ⟨i0,i1,i2⟩
    exact i2
  · rintro j σ' r' hj hl ⟨i0,i1,i2⟩
    exact ⟨trivial,by simpa using i1,trivial⟩
  · exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))) hw
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the top procedure `top`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem ESR.l2gTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem l2gState_eq {σ σ' : State} {x : ℕ} {z : ℤ} {m : ℕ → ℤ} (h1 : σ'.loc x = z)
    (h2 : ∀ y, y ≠ x → σ'.loc y = σ.loc y) (h3 : σ'.mem = m) :
    σ' = ⟨Function.update σ.loc x z, m⟩ := by
  cases σ'
  simp only at h1 h2 h3
  subst h3
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy; simpa using h1
  · rw [Function.update_of_ne hy]; exact h2 y hy

/-- `x := e` followed by the rest, with the explicit new state. -/
theorem IEnds.l2gSetS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {s : Stmt} {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setG he hT fun σ' h1 h2 h3 => by rw [l2gState_eq h1 h2 h3]; exact h

/-- A call followed by the rest, with the explicit new state. -/
theorem IEnds.l2gCallS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p x : ℕ}
    {args : List Expr} {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hargs : List.Forall₂ (ESR lim σ r) args vals) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.callG hp hargs hd hT fun ret μ' r' hR σ' h1 h2 h3 => by
    rw [l2gState_eq h1 h2 h3]; exact h ret μ' r' hR

/-- A last `x := e`, with the explicit new state. -/
theorem IEnds.l2gSetL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : Q ⟨Function.update σ.loc x z, σ.mem⟩ r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.l2vsSetL he hT fun σ' h1 h2 h3 => by rw [l2gState_eq h1 h2 h3]; exact h

/-- The side selection of `top`. -/
theorem IEnds.l2gTopSel {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} {w : ℤ} {i j fb rp lp rpp sp ti co : ℕ}
    (h4 : σ.loc 4 = w) (h5 : σ.loc 5 = i) (h6 : σ.loc 6 = j) (h9 : σ.loc 9 = fb) (h14 : σ.loc 14 = rp)
    (hlp : σ.mem (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : σ.mem (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ sp = rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = lp ∧ ti = i ∧ co = 1))
    (hsp : fb+3 < lim.space) (hwd : rp+2 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word)
    (hT : 60 ≤ T)
    (h : IEnds lim P d s ⟨Function.update (Function.update (Function.update σ.loc 15 sp) 16 ti) 17
      ((rp+co : ℕ) : ℤ),σ.mem⟩ r (T-60) Q) :
    IEnds lim P d (.ite (v 4 =' k 1)
      (.set 15 (M (v 9 +' k 3)) ;; .set 16 (v 6) ;; .set 17 (v 14 +' k 2))
      (.set 15 (M (v 9 +' k 2)) ;; .set 16 (v 5) ;; .set 17 (v 14 +' k 1)) ;; s) σ r T Q := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  refine IEnds.l2vsSeq (T₁ := 60) (Q₁ := fun σ' r' => σ' = ⟨Function.update (Function.update
    (Function.update σ.loc 15 sp) 16 ti) 17 ((rp+co : ℕ) : ℤ),σ.mem⟩ ∧ r' = r) ?_ ?_ hT
  · refine IEnds.l2vsIteEq (ESR.var h4) (ESR.const (n := 1) (hk 1 (by omega))) (fun heq => ?_) (fun hne => ?_)
      (by simp only [Expr.cost]; omega)
    · have heq' : w = 1 := by simpa using heq
      rcases hsel with ⟨_,hs1,hs2,hs3⟩ | ⟨hne,_⟩
      · subst hs1 hs2 hs3
        refine IEnds.l2gSetS (z := (sp : ℤ))
          (ESR.load (ESR.addN (ESR.var h9) (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega)))
            (by omega) hrpp.1 hrpp.2) (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetS (z := (ti : ℤ)) (ESR.var (by simpa [Function.update_apply] using h6))
          (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetL (z := ((rp+2 : ℕ) : ℤ))
          (ESR.addN (ESR.var (by simpa [Function.update_apply] using h14)) (ESR.const (n := 2) (hk 2 (by omega)))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
        exact ⟨rfl,rfl⟩
      · exact absurd heq' hne
    · have hne' : w ≠ 1 := by
        intro h1; apply hne; rw [h1]; rfl
      rcases hsel with ⟨h1,_⟩ | ⟨_,hs1,hs2,hs3⟩
      · exact absurd h1 hne'
      · subst hs1 hs2 hs3
        refine IEnds.l2gSetS (z := (sp : ℤ))
          (ESR.load (ESR.addN (ESR.var h9) (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega)))
            (by omega) hlp.1 hlp.2) (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetS (z := (ti : ℤ)) (ESR.var (by simpa [Function.update_apply] using h5))
          (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetL (z := ((rp+1 : ℕ) : ℤ))
          (ESR.addN (ESR.var (by simpa [Function.update_apply] using h14)) (ESR.const (n := 1) (hk 1 (by omega)))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
        exact ⟨rfl,rfl⟩
  · rintro σ' r' ⟨rfl,rfl⟩
    exact h

theorem GWr.ext' {a b c : ℕ → ℤ} {r1 r2 r3 : Set ℤ} {p n m : ℕ} {F : ℕ → ℤ}
    (h1 : GWr a b r1 r2 p n F) (h2 : GWr b c r2 r3 (p+n) m (fun t => F (n+t))) :
    GWr a c r1 r3 p (n+m) F := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : t < n
    · rw [h2.2.1 _ (Or.inl (by omega))]; exact h1.1 t h
    · have := h2.1 (t-n) (by omega)
      simpa [show n+(t-n) = t by omega, show p+n+(t-n) = p+t by omega] using this
  · intro z hz; rw [h2.2.1 _ (by omega)]; exact h1.2.1 _ (by omega)
  · exact h1.2.2.1.trans h2.2.2.1
  · intro t ht
    by_cases h : t < n
    · exact h2.2.2.1 (h1.2.2.2 t h)
    · have := h2.2.2.2 (t-n) (by omega)
      simpa [show p+n+(t-n) = p+t by omega] using this

theorem GWr.congr {a b : ℕ → ℤ} {r1 r2 : Set ℤ} {p n : ℕ} {F F' : ℕ → ℤ}
    (h : GWr a b r1 r2 p n F) (hF : ∀ t < n, F t = F' t) : GWr a b r1 r2 p n F' :=
  ⟨fun t ht => (h.1 t ht).trans (hF t ht),h.2.1,h.2.2.1,h.2.2.2⟩

set_option maxHeartbeats 8000000 in
theorem l2gTopLoop {lim : Limits} {P : Program} {d pB T : ℕ} (hB : P[pB]? = some l2gBitsBody)
    (hd : d < lim.depth) {σ : State} {r : Set ℤ} {rc W g rb rp : ℕ} {mask : ℕ → ℕ}
    (s12 : σ.loc 12 = W) (s13 : σ.loc 13 = rc) (s14 : σ.loc 14 = rp) (s18 : σ.loc 18 = g)
    (s24 : σ.loc 24 = rb)
    (hmask : ∀ q < rc, σ.mem (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W) (hrcw : (rc : ℤ) ≤ lim.word)
    (hpw : GRd σ.mem r g W (fun t => ((2^t : ℕ) : ℤ)))
    (l1 : rp+3*rc ≤ rb) (l2 : g+W ≤ rb) (l3 : rb+rc*W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h3 : (3:ℤ) ≤ lim.word)
    (hT : rc*(32*W+29)+6 ≤ T) :
    IEnds lim P d (Stmt.for 28 (v 13)
        (Stmt.call pB [Light.M (v 14 +' (k 3 *' v 28)), v 18, v 24 +' v 28 *' v 12, v 12] 29))
      σ r T (fun σ' r' => (∀ x, x ≠ 28 → x ≠ 29 → σ'.loc x = σ.loc x) ∧
        GWr σ.mem σ'.mem r r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ))) := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  refine IEnds.forVar (I := fun j σ' r' => (∀ x, x ≠ 28 → x ≠ 29 → σ'.loc x = σ.loc x) ∧
    GWr σ.mem σ'.mem r r' rb (j*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ))) rc (fun _ => 32*W+21)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 _ => by simp [Function.update_apply, h1],fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
  · rintro j σ2 r2 hj h4 ⟨i1,i2⟩
    have hjW : j*W+W ≤ rc*W := by
      have := Nat.mul_le_mul_right W (show j+1 ≤ rc by omega)
      rw [Nat.add_mul] at this; omega
    have e12 : σ2.loc 12 = W := by rw [i1 12 (by omega) (by omega)]; exact s12
    have e14 : σ2.loc 14 = rp := by rw [i1 14 (by omega) (by omega)]; exact s14
    have e18 : σ2.loc 18 = g := by rw [i1 18 (by omega) (by omega)]; exact s18
    have e24 : σ2.loc 24 = rb := by rw [i1 24 (by omega) (by omega)]; exact s24
    have hm := hmask j hj
    have hm2 : σ2.mem (rp+3*j) = ((mask j : ℕ) : ℤ) := by
      rw [i2.2.1 _ (Or.inl (by omega))]; exact hm.1
    have hpw2 : GRd σ2.mem r2 g W (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw i2 (Or.inl (by omega))
    have h3' : ((3 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h3
    have hA : ESR lim σ2 r2 (Light.M (v 14 +' (k 3 *' v 28))) ((mask j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (za := rp) (zb := 3*j) (ESR.var e14)
        (ESR.mulN (za := 3) (zb := j) (ESR.const h3') (ESR.var h4) (hW _ (by omega))) (hW _ (by omega)))
        (by omega) hm2 (i2.2.2.1 hm.2)
    have hB2 : ESR lim σ2 r2 (v 24 +' v 28 *' v 12) ((rb+j*W : ℕ) : ℤ) :=
      ESR.addN (za := rb) (zb := j*W) (ESR.var e24) (ESR.mulN (za := j) (zb := W) (ESR.var h4) (ESR.var e12)
        (hW _ (by omega))) (hW _ (by omega))
    refine IEnds.l2gCallL (x := 29) (vals := [((mask j : ℕ) : ℤ),(g : ℤ),((rb+j*W : ℕ) : ℤ),(W : ℤ)])
      (T' := 32*W+6) (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' (rb+j*W) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
      (l2gBits_imeets hB (hmask2 j) hpw2 (by omega) (by omega) (Or.inr (by omega)) hsw hw)
      (.cons hA (.cons (ESR.var e18) (.cons hB2 (.cons (ESR.var e12) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ' r' hR
    refine ⟨by simp [h4],fun x hx1 hx2 => by simp [Function.update_apply, hx1, hx2, i1 x hx1 hx2],?_⟩
    have hR' : GWr σ2.mem μ' r2 r' (rb+j*W) W (fun t => ((fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) (j*W+t))) :=
      hR.congr (fun t ht => by
        have hW0 : 0 < W := by omega
        have h1 : (j*W+t)/W = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt ht]; simp
        have h2 : (j*W+t)%W = t := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
        simp only [h1,h2])
    rw [show (j+1)*W = j*W+W by ring]
    exact GWr.ext' i2 hR'
  · intro σ2 r2 h4 ⟨i1,i2⟩
    exact ⟨i1,by simpa using i2⟩
  · intro j σ2 r2 hj h4 ⟨i1,i2⟩
    exact ESR.var (lim := lim) (r := r2) (by rw [i1 13 (by omega) (by omega)]; exact s13)
  · exact hrcw
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have e : rc*((v 13).cost + (32*W+21) + 7) = rc*(32*W+29) := by simp only [Expr.cost]; congr 1; omega
    rw [e]; simp only [Expr.cost]; omega

/-- The position of the gate table word. -/
def l2gGt (g M W rc : ℕ) : ℕ := g+(W+1)+W+W+M+M+M+rc*W+2^M

/-- The time of `top`. -/
def l2gTopTime (M W rc ti B : ℕ) : ℕ :=
  600 + 14*M + 14*W + 23*W + rc*(32*W+60) + l2gOuterTime M W rc ti B

macro "l2gtm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2gTopTime,l2wbvDivTime]; omega))

set_option hygiene false in
macro "l2greg " n:num : tactic => `(tactic| first
  | (rw [hl2 $n (by omega) (by omega)]; simp [hσ0,frame])
  | simp [hσ0,frame])

set_option hygiene false in
macro "l2greg2 " n:num : tactic => `(tactic| first
  | (simp only [Function.update_apply]; rw [if_neg (by omega)]; rw [hl2 $n (by omega) (by omega)]; simp [hσ0,frame])
  | (simp only [Function.update_apply]; rw [if_neg (by omega)]; simp [hσ0,frame]))

set_option maxHeartbeats 16000000 in
theorem l2gTop_imeets {lim : Limits} {P : Program} {d p pOut pB pT pS pO pI pG pX pPw pDiv : ℕ}
    (hP : P[p]? = some (l2gTopBody pOut pB pPw pDiv)) (hOut : P[pOut]? = some (l2gOuterBody pB pT pG))
    (hB : P[pB]? = some l2gBitsBody) (hT : P[pT]? = some (l2gTabBody pB pS pO pI))
    (hS : P[pS]? = some l2gSubBody) (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hG : P[pG]? = some (l2gGateBody pB pX)) (hX : P[pX]? = some l2gXorBody)
    (hPw : P[pPw]? = some l2gPwBody) (hDiv : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ} {lay g1 sc B g : ℕ} {w : ℤ} {i j : ℕ}
    {M W rc stop fb hdr rp lp rpp sp ti co : ℕ} {mask capL capR fcap : ℕ → ℕ}
    {SL SR S fsc fg : ℕ → ℕ}
    (hstop : μ (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ r)
    (hfb : μ (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ r)
    (hhdr : μ (lay+1) = hdr ∧ ((lay+1 : ℕ) : ℤ) ∈ r)
    (hsites : μ (hdr+3) = ((2*M : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ r)
    (hrc : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (hrp : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hlp : μ (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : μ (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W)
    (hcap : ∀ q < rc, μ (rp+3*q+co) = ((fcap q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ sp = rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = lp ∧ ti = i ∧ co = 1))
    (hSp : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ))) (hSlt : ∀ t, S t < 2^M)
    (hsc : GRd μ r sc B (fun t => ((fsc t : ℕ) : ℤ))) (hsc2 : ∀ t, fsc t < 2^W)
    (hg : GRd μ r g1 (M*W) (fun t => ((fg t : ℕ) : ℤ))) (hg1 : ∀ t, fg t ≤ 1)
    (hrcw : (rc : ℤ) ≤ lim.word) (hMW : M ≤ W) (hWdef : W = (10107*M+999)/1000)
    (l1 : lay+11 ≤ g) (l2 : sc+B ≤ g) (l3 : g1+M*W ≤ g) (l4 : rp+3*rc+2 ≤ g) (l5 : sp+(ti+1) ≤ g)
    (l6 : stop+13 ≤ g) (l7 : hdr+4 ≤ g) (l8 : fb+6 ≤ g) (l9 : rp+3 ≤ g)
    (hspace : l2gGt g M W rc+1+B*2^M ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hw2 : ((10107*M+20000 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(lay : ℤ),(g1 : ℤ),(sc : ℤ),(B : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)] μ r
      (l2gTopTime M W rc ti B)
      fun ret μ' r' => ret = ((l2gGt g M W rc : ℕ) : ℤ) ∧
        (∀ ρ < B, ∀ h < 2^M, μ' (l2gGt g M W rc+1+ρ*2^M+h) = ((l2gGateVal
          (l2gTabUpTo (l2gBit (fsc ρ)) fg (fun t => l2gBit (mask (t/W)) (t%W)) fcap W rc M (2^W)) S ti h : ℕ) : ℤ) ∧
          ((l2gGt g M W rc+1+ρ*2^M+h : ℕ) : ℤ) ∈ r') ∧
        μ' (l2gGt g M W rc) = ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ) ∧ ((l2gGt g M W rc : ℕ) : ℤ) ∈ r' ∧
        (∀ z, (z < g ∨ l2gGt g M W rc+1+B*2^M ≤ z) → μ' z = μ z) ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gTopBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 20000 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast (by omega : n ≤ 10107*M+20000)) hw2
  have hd0 : d < lim.depth := by omega
  have h2M : 0 < 2^M := Nat.two_pow_pos _
  have h2W : 0 < 2^W := Nat.two_pow_pos _
  have h3 : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  have hk' : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => hk n (by omega)
  have hW' : ∀ z : ℕ, z ≤ 10107*M+20000 → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw2
  have hsp' : g+(W+1)+W+W+M+M+M+rc*W+2^M+1+B*2^M ≤ lim.space := by unfold l2gGt at hspace; exact hspace
  have hgs : g ≤ lim.space := by
    have t1 : g + (W + 1) + W + W + M + M + M ≤ lim.space := by
      have := Nat.le_add_right (g + (W + 1) + W + W + M + M + M) (rc * W + 2 ^ M + 1 + B * 2 ^ M)
      omega
    omega
  set σ0 : State := ⟨frame [(lay : ℤ),(g1 : ℤ),(sc : ℤ),(B : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)],μ⟩ with hσ0
  refine IEnds.l2gSetS (z := (stop : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 10) (hk 10 (by omega))) (hW _ (by omega)))
      (show lay+10 < lim.space by omega) hstop.1 hstop.2) (by l2gtm) ?_
  have lv : ∀ (σ : State) (x : ℕ) (a : ℤ), σ.loc x = a → σ.loc x = a := fun _ _ _ h => h
  refine IEnds.l2gSetS (z := (fb : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 12) (hk 12 (by omega)))
      (hW _ (by omega))) (show stop+12 < lim.space by omega) hfb.1 hfb.2)
    (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (hdr : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega)))
      (hW _ (by omega))) (show lay+1 < lim.space by omega) hhdr.1 hhdr.2)
    (by l2gtm) ?_
  refine IEnds.l2gSetS (z := ((2*M : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 3) (hk 3 (by omega)))
      (hW _ (by omega))) (show hdr+3 < lim.space by omega) hsites.1 hsites.2)
    (by l2gtm) ?_
  refine IEnds.l2gCallS (x := 11) (T' := l2wbvDivTime (2*M/2)) (vals := [((2*M : ℕ) : ℤ),((2 : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = ((2*M/2 : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2wbv_div_imeets hDiv (by omega)
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.const (n := 2) (hk 2 (by omega))) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 ⟨hret,hm1,hr1⟩
  subst μ1
  subst r1
  have hret' : ret = (M : ℤ) := by rw [hret]; congr 1; omega
  subst hret'
  refine IEnds.l2gCallS (x := 12) (T' := l2wbvDivTime ((10107*M+999)/1000))
    (vals := [((10107*M+999 : ℕ) : ℤ),((1000 : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = (((10107*M+999)/1000 : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2wbv_div_imeets hDiv (by omega)
  case hargs =>
    exact .cons (ESR.addN (ESR.mulN (zb := M) (ESR.const (n := 10107) (hk 10107 (by omega)))
        (ESR.var (by simp [hσ0,frame])) (hW' _ (by omega))) (ESR.const (n := 999) (hk 999 (by omega)))
        (hW' _ (by omega)))
      (.cons (ESR.const (n := 1000) (hk 1000 (by omega))) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 ⟨hret,hm1,hr1⟩
  subst μ1
  subst r1
  have hret' : ret = (W : ℤ) := by rw [hret, hWdef]
  subst hret'
  refine IEnds.l2gSetS (z := (rc : ℤ)) ?he13 (by l2gtm) ?_
  case he13 =>
    exact ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 4) (hk 4 (by omega)))
      (hW _ (by omega))) (show fb+4 < lim.space by omega) hrc.1 hrc.2
  refine IEnds.l2gSetS (z := (rp : ℤ)) ?he14 (by l2gtm) ?_
  case he14 =>
    exact ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 5) (hk 5 (by omega)))
      (hW _ (by omega))) (show fb+5 < lim.space by omega) hrp.1 hrp.2
  refine IEnds.l2gTopSel (w := w) (i := i) (j := j) (fb := fb) (rp := rp) (lp := lp) (rpp := rpp) (sp := sp)
    (ti := ti) (co := co) ?h4 ?h5 ?h6 ?h9 ?h14 ⟨hlp.1,hlp.2⟩ ⟨hrpp.1,hrpp.2⟩ hsel (by omega) (by omega) hsw hk' ?hT ?cont
  case h4 => simp [hσ0,frame]
  case h5 => simp [hσ0,frame]
  case h6 => simp [hσ0,frame]
  case h9 => simp [hσ0,frame]
  case h14 => simp [hσ0,frame]
  case hT => l2gtm
  case cont =>
  have hgw : g ≤ lim.space := hgs
  refine IEnds.l2gSetS (z := (g : ℤ)) (ESR.var (by simp [hσ0,frame])) (by l2gtm) ?_
  refine IEnds.l2gCallS (x := 29) (T' := 23*W+9) (vals := [(g : ℤ),(W : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r r' g (W+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hPw (by omega) hw hsw
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.var (by simp [hσ0,frame])) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 hR
  obtain ⟨qb,hqb⟩ : ∃ qb, qb = g+W+1 := ⟨_,rfl⟩
  obtain ⟨yb,hyb⟩ : ∃ yb, yb = qb+W := ⟨_,rfl⟩
  obtain ⟨hb,hhb⟩ : ∃ hb, hb = yb+W := ⟨_,rfl⟩
  obtain ⟨sib,hsib⟩ : ∃ sib, sib = hb+M := ⟨_,rfl⟩
  obtain ⟨stb,hstb⟩ : ∃ stb, stb = sib+M := ⟨_,rfl⟩
  obtain ⟨rb,hrb⟩ : ∃ rb, rb = stb+M := ⟨_,rfl⟩
  obtain ⟨G,hGe⟩ : ∃ G, G = rb+rc*W := ⟨_,rfl⟩
  have hpwM := hR.1 M (by omega)
  have hpwM' := hR.2.2.2 M (by omega)
  refine IEnds.l2gSetS (z := (qb : ℤ)) (ESR.l2gTo (ESR.addN (za := g+W) (zb := 1) (ESR.addN (za := g) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (by rw [hqb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (yb : ℤ)) (ESR.l2gTo (ESR.addN (za := qb) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hyb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (hb : ℤ)) (ESR.l2gTo (ESR.addN (za := yb) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hhb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (sib : ℤ)) (ESR.l2gTo (ESR.addN (za := hb) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hsib])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (stb : ℤ)) (ESR.l2gTo (ESR.addN (za := sib) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hstb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (rb : ℤ)) (ESR.l2gTo (ESR.addN (za := stb) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hrb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (G : ℤ)) (ESR.l2gTo (ESR.addN (za := rb) (zb := rc*W) (ESR.var (by simp [hσ0,frame]))
    (ESR.mulN (za := rc) (zb := W) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (hW _ (by omega))) (by rw [hGe])) (by l2gtm) ?_
  have hGt : G + 2^M = l2gGt g M W rc := by unfold l2gGt; omega
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc : ℕ) : ℤ)) (ESR.l2gTo (ESR.addN (za := G) (zb := 2^M) (ESR.var (by simp [hσ0,frame]))
    (ESR.load (ESR.addN (za := g) (zb := M) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
      (show g+M < lim.space by omega) hpwM (by simpa using hpwM')) (hW _ (by omega))) (by rw [hGt])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc + 1 : ℕ) : ℤ)) (ESR.l2gTo (ESR.addN (za := l2gGt g M W rc) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) rfl) (by l2gtm) ?_
  have hco : co ≤ 2 := by rcases hsel with ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;> omega
  have hloopT : rc*(32*W+29) ≤ rc*(32*W+60) := Nat.mul_le_mul_left _ (by omega)
  have hrc1 : ∀ z, z < g → μ1 z = μ z := fun z hz => hR.2.1 z (Or.inl hz)
  refine IEnds.l2vsSeq (T₁ := rc*(32*W+29)+6)
    (l2gTopLoop (pB := pB) (g := g) (rb := rb) (rp := rp) (mask := mask) (W := W) (rc := rc) hB hd0
      ?s12 ?s13 ?s14 ?s18 ?s24 ?hm hmask2 hrcw ?hpw ?l1 ?l2 ?l3 hsw ?hw h3 le_rfl) ?_ (by l2gtm)
  case s12 => simp [hσ0,frame]
  case s13 => simp [hσ0,frame]
  case s14 => simp [hσ0,frame]
  case s18 => simp [hσ0,frame]
  case s24 => simp [hσ0,frame]
  case hm =>
    intro q hq
    exact ⟨by simp only []; rw [hrc1 _ (by omega)]; exact (hmask q hq).1,hR.2.2.1 (hmask q hq).2⟩
  case hpw => exact (hR.rd).mono subset_rfl (by omega)
  case l1 => omega
  case l2 => omega
  case l3 => omega
  case hw => exact le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W)) hw
  rintro σ' r' ⟨hl2,hgw2⟩
  replace hgw2 : GWr μ1 σ'.mem r1 r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) := hgw2
  have hfr : ∀ z, z < g → σ'.mem z = μ z := fun z hz => by
    rw [hgw2.2.1 z (Or.inl (by omega)), hrc1 z hz]
  have hsub : r ⊆ r' := hR.2.2.1.trans hgw2.2.2.1
  have hmv : ∀ (q m : ℕ) (f : ℕ → ℤ), GRd μ r q m f → q+m ≤ g → GRd σ'.mem r' q m f :=
    fun q m f h hq t ht => ⟨by rw [hfr _ (by omega)]; exact (h t ht).1, hsub (h t ht).2⟩
  have hpwL : GRd σ'.mem r' g (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
    GRd.of_wr (hR.rd) hgw2 (Or.inl (by omega))
  have hrbL : GRd σ'.mem r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) := hgw2.rd
  have hcapL : ∀ i < rc, σ'.mem (rp+co+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((rp+co+3*i : ℕ) : ℤ) ∈ r' := by
    intro i hi
    have := hcap i hi
    rw [show rp+co+3*i = rp+3*i+co by omega, hfr _ (by omega)]
    exact ⟨this.1, hsub this.2⟩
  have hr1 : ∀ i, (fun t => l2gBit (mask (t/W)) (t%W)) i ≤ 1 := fun i => by
    have := Nat.mod_lt (mask (i/W)/2^(i%W)) (show 0 < 2 by norm_num)
    simp only [l2gBit]; omega
  refine IEnds.l2gCallS (x := 29) (vals := l2gOVals g sc B qb yb g1 rb rc (rp+co) G M W sp ti
      (l2gGt g M W rc+1) hb sib stb) (T' := l2gOuterTime M W rc ti B)
    (l2gOuter_imeets (pB := pB) (pT := pT) (pG := pG) (pS := pS) (pO := pO) (pI := pI) (pX := pX)
      (qb := qb) (yb := yb) (hb := hb) (sib := sib) (stb := stb) (G := G) (rb := rb) (rc := rc) (cp := rp+co)
      (outp := l2gGt g M W rc+1) (mM := M) (W := W) (sp := sp) (ti := ti) (sc := sc) (B := B) (g1 := g1)
      (fsc := fsc) (fg := fg) (rbf := fun t => l2gBit (mask (t/W)) (t%W)) (fcap := fcap) (S := S)
      hOut hB hT hS hO hI hG hX (by omega) hpwL (hmv _ _ _ hsc (by omega)) hsc2 (hmv _ _ _ hg (by omega))
      hrbL hcapL (hmv _ _ _ hSp (by omega)) hg1 hr1 hMW hSlt (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hsw (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W)) hw) h4)
    ?hargs hd0 ?hT ?cont
  case hargs =>
    refine .cons (ESR.var (by l2greg 18)) (.cons (ESR.var (by l2greg 2)) (.cons (ESR.var (by l2greg 3))
      (.cons (ESR.var (by l2greg 19)) (.cons (ESR.var (by l2greg 20)) (.cons (ESR.var (by l2greg 1))
      (.cons (ESR.var (by l2greg 24)) (.cons (ESR.var (by l2greg 13)) (.cons (ESR.var (by l2greg 17))
      (.cons (ESR.var (by l2greg 25)) (.cons (ESR.var (by l2greg 11)) (.cons (ESR.var (by l2greg 12))
      (.cons (ESR.var (by l2greg 15)) (.cons (ESR.var (by l2greg 16)) (.cons (ESR.var (by l2greg 27))
      (.cons (ESR.var (by l2greg 21)) (.cons (ESR.var (by l2greg 22)) (.cons (ESR.var (by l2greg 23)) .nil)))))))))))))))))
  case hT => l2gtm
  case cont =>
  rintro ret μ3 r3 ⟨hout,hpres,hsub3⟩
  have hgtd : l2gGt g M W rc = G + 2^M := hGt.symm
  have hM3 : μ3 (g+M) = ((2^M : ℕ) : ℤ) ∧ ((g+M : ℕ) : ℤ) ∈ r3 := by
    have h1 := hpwL M (by omega)
    refine ⟨?_,hsub3 h1.2⟩
    rw [hpres (g+M) (by simp only [L2GTch]; omega)]; exact h1.1
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ)) (ESR.addN (za := l2gGt g M W rc+1) (zb := B*2^M)
    (ESR.var (by l2greg2 27)) (ESR.mulN (za := B) (zb := 2^M) (ESR.var (by l2greg2 3))
      (ESR.load (ESR.addN (za := g) (zb := M) (ESR.var (by l2greg2 18)) (ESR.var (by l2greg2 11)) (hW _ (by omega)))
        (show g+M < lim.space by omega) hM3.1 hM3.2) (hW _ (by omega))) (hW _ (by omega))) (by l2gtm) ?_
  refine IEnds.l2vsSeq (T₁ := 3) (Q₁ := fun σ'' r'' => σ''.loc 26 = ((l2gGt g M W rc : ℕ) : ℤ) ∧
      σ''.mem (l2gGt g M W rc) = ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ) ∧
      (∀ y, y ≠ l2gGt g M W rc → σ''.mem y = μ3 y) ∧ r'' = insert ((l2gGt g M W rc : ℕ) : ℤ) r3)
    (IEnds.l2vsStoreL (b := l2gGt g M W rc) (z := ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ))
      (ESR.var (by l2greg2 26)) (ESR.var (by simp)) (by omega) (by simp only [Expr.cost]; omega) ?_) ?_ (by l2gtm)
  · intro σ'' hl hm hy
    refine ⟨?_,hm,hy,rfl⟩
    rw [hl]; l2greg2 26
  · rintro σ'' r'' ⟨h26,hm,hy,rfl⟩
    refine IEnds.l2gSetL (z := ((l2gGt g M W rc : ℕ) : ℤ)) (ESR.var h26) (by l2gtm) ?_
    have hnt : ∀ z, (z < g ∨ l2gGt g M W rc+1+B*2^M ≤ z) → ¬ L2GTch qb yb G hb sib stb (l2gGt g M W rc+1) W M (B*2^M) z := by
      intro z hz; simp only [L2GTch]; omega
    refine ⟨by simp,fun ρ hρ h hh => ?_,by simpa using hm,by simp,fun z hz => ?_,?_⟩
    · have hne : l2gGt g M W rc+1+ρ*2^M+h ≠ l2gGt g M W rc := by omega
      obtain ⟨o1,o2⟩ := hout ρ hρ h hh
      exact ⟨by simp only []; rw [hy _ hne]; exact o1,Set.mem_insert_of_mem _ o2⟩
    · have hne : z ≠ l2gGt g M W rc := by omega
      simp only []
      rw [hy z hne, hpres z (hnt z hz), hgw2.2.1 z (by omega), hR.2.1 z (by omega)]
    · exact fun x hx => Set.mem_insert_of_mem _ (hsub3 (hsub hx))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the layout facts read by `top`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The cells of the plan that `top` reads. -/
structure L2GLay (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay : ℕ) where
  stop : ℕ
  fb : ℕ
  hdr : ℕ
  lp : ℕ
  rpp : ℕ
  rc : ℕ
  rp : ℕ
  hstop : mem (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ live
  hfb : mem (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ live
  hhdr : mem (lay+1) = hdr ∧ ((lay+1 : ℕ) : ℤ) ∈ live
  hsites : mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ live
  hrc : mem (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ live
  hrp : mem (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ live
  hlp : mem (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ live
  hrpp : mem (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ live
  hreg : plan.regions = Finset.range rc
  hrcC : rc ≤ ps.pairC
  hmask : ∀ q < rc, mem (rp+3*q) = ((siteMask (plan.sites q) : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ live
  hcL : ∀ q < rc, mem (rp+3*q+1) = ((plan.capL q : ℕ) : ℤ) ∧ ((rp+3*q+1 : ℕ) : ℤ) ∈ live
  hcR : ∀ q < rc, mem (rp+3*q+2) = ((plan.capR q : ℕ) : ℤ) ∧ ((rp+3*q+2 : ℕ) : ℤ) ∈ live
  hSL : ∀ t < plan.shiftsL.length, mem (lp+t) = ((shiftRank (mid x hp) (plan.shiftsL.getD t 0) : ℕ) : ℤ) ∧
    ((lp+t : ℕ) : ℤ) ∈ live
  hSR : ∀ t < plan.shiftsR.length, mem (rpp+t) = ((shiftRank (mid x hp) (plan.shiftsR.getD t 0) : ℕ) : ℤ) ∧
    ((rpp+t : ℕ) : ℤ) ∈ live
  b1 : stop+14 ≤ lay
  b2 : hdr+7 ≤ lay+1
  b3 : fb+6 ≤ stop
  b4 : lp+plan.shiftsL.length ≤ stop
  b5 : rpp+plan.shiftsR.length ≤ stop
  b6 : rp+3*rc ≤ stop

theorem l2gLay_of_laid {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    (h : L2LaidAt ps lim x hp source plan gh mem live gh.lay) :
    Nonempty (L2GLay ps lim x hp plan mem live gh.lay) := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hRag,hZero,hL⟩ := h
  obtain ⟨hIF,⟨lp,rpp,rc,rp,hSeg,hL1,hR1,hreg,hRegs,p1,p2,p3,p4,hSpan⟩,hGood,hfbstop⟩ := hIn
  have hlay : ∀ i < 11, ((gh.lay+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hLayL i (by positivity) (by exact_mod_cast hi); simpa using this
  have hctx : mem (gh.stop+12) = (freeBase x hp gh.fr₀ : ℤ) := by
    have := hCtx 12 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    rw [this]; simp [passContext,slabArgVals,foldedScratchOracleTask]
  have hctxL : ((gh.stop+12 : ℕ) : ℤ) ∈ live := by
    have := hCtxL 12 (by norm_num) (by norm_num); simpa using this
  have hspan : ∀ i, i < gh.stop - freeBase x hp gh.fr₀ → ((freeBase x hp gh.fr₀ + i : ℕ) : ℤ) ∈ live := by
    intro i hi
    have := hSpan i (by positivity) (by exact_mod_cast (by simpa using hi : i < ((gh.stop - freeBase x hp gh.fr₀ : ℕ) : ℤ).toNat))
    simpa using this
  have hb3 : freeBase x hp gh.fr₀ + 6 ≤ gh.stop := by omega
  have hlv : ∀ i, freeBase x hp gh.fr₀ + i < gh.stop → ((freeBase x hp gh.fr₀ + i : ℕ) : ℤ) ∈ live :=
    fun i hi => hspan i (by omega)
  dsimp only [L2BLayout] at hL
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := hL
  have hsit : mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) := by
    have := a6 3 (by simp [oracleLightLowWorkspaceHeader])
    rw [this]; simp [oracleLightLowWorkspaceHeader, LowRunSite]; omega
  have hsitL : ((hdr+3 : ℕ) : ℤ) ∈ live := by
    have := a7 3 (by norm_num) (by norm_num); simpa using this
  have sg : ∀ i, (hi : i < 6) → mem (freeBase x hp gh.fr₀ + i) = (([plan.shiftsL.length,plan.shiftsR.length,lp,rpp,rc,rp] : List ℕ).getD i 0 : ℕ) := by
    intro i hi
    have := hSeg i (by simpa using hi)
    rw [this]; interval_cases i <;> simp
  have hlz : ∀ z, freeBase x hp gh.fr₀ ≤ z → z < gh.stop → ((z : ℕ) : ℤ) ∈ live := fun z h1 h2 => by
    have := hlv (z - freeBase x hp gh.fr₀) (by omega)
    rwa [show freeBase x hp gh.fr₀ + (z - freeBase x hp gh.fr₀) = z by omega] at this
  refine ⟨⟨gh.stop,freeBase x hp gh.fr₀,hdr,lp,rpp,rc,rp,⟨h10,?_⟩,⟨hctx,hctxL⟩,⟨h1,?_⟩,⟨hsit,hsitL⟩,
    ⟨by simpa using sg 4 (by norm_num),hlv 4 (by omega)⟩,⟨by simpa using sg 5 (by norm_num),hlv 5 (by omega)⟩,
    ⟨by simpa using sg 2 (by norm_num),hlv 2 (by omega)⟩,⟨by simpa using sg 3 (by norm_num),hlv 3 (by omega)⟩,
    hreg,?_,?_,?_,?_,?_,?_,hStopLay,a11,hb3,by omega,by omega,by omega⟩⟩
  · simpa using hlay 10 (by norm_num)
  · simpa using hlay 1 (by norm_num)
  · simpa [hreg] using hGood.2.2.2.2.2.1
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 0 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 1 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 2 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro t ht
    have := hL1 ⟨t,ht⟩
    exact ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this,hlz _ (by omega) (by omega)⟩
  · intro t ht
    have := hR1 ⟨t,ht⟩
    exact ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this,hlz _ (by omega) (by omega)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the number-level bit calculus
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open scoped Matrix BigOperators

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gBit_eq_testBit (n i : ℕ) : l2gBit n i = if n.testBit i then 1 else 0 := by
  have h : n.testBit i = decide (n / 2^i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  unfold l2gBit
  have hl := Nat.mod_lt (n / 2^i) (show 0 < 2 by norm_num)
  by_cases hb : n / 2^i % 2 = 1
  · rw [h]; simp [hb]
  · rw [h]; simp [hb]; omega

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem dec_add (a b : ZMod 2) : decide (a+b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  revert a b; decide

theorem testBit_shiftRank {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (shiftRank n v).testBit j.val = decide (v j = 1) := by
  have h := walshWordIndex_testBit (n := n) (fun j => walshBitEquiv.symm (v j)) j
  unfold shiftRank
  rw [h]
  rfl

theorem l2gBit_shiftRank {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    l2gBit (shiftRank n v) j.val = (v j).val := by
  rw [l2gBit_eq_testBit, testBit_shiftRank]
  rcases zmod2_cases (v j) with hv | hv <;> (simp [hv]; try rfl)

theorem shiftRank_lt {n : ℕ} (v : Fin n → ZMod 2) : shiftRank n v < 2^n :=
  (walshWordIndex n _).isLt

theorem shiftRank_inj {n : ℕ} {u v : Fin n → ZMod 2} (h : shiftRank n u = shiftRank n v) : u = v := by
  funext j
  have h1 := l2gBit_shiftRank u j
  have h2 := l2gBit_shiftRank v j
  rw [h] at h1
  exact ZMod.val_injective 2 (h1.symm.trans h2)

theorem shiftRank_add {n : ℕ} (u v : Fin n → ZMod 2) :
    shiftRank n (u+v) = shiftRank n u ^^^ shiftRank n v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < n
  · have e1 := testBit_shiftRank (u+v) ⟨i,hi⟩
    have e2 := testBit_shiftRank u ⟨i,hi⟩
    have e3 := testBit_shiftRank v ⟨i,hi⟩
    simp only [Pi.add_apply] at e1
    rw [e1,e2,e3]
    exact dec_add _ _
  · have h1 : shiftRank n (u+v) < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : shiftRank n u < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : shiftRank n v < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]
    rfl

theorem l2g_digit_sum_lt (f : ℕ → ℕ) (hf : ∀ i, f i < 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * 2^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_right (2^n) (show f n ≤ 1 by have := hf n; omega)
    omega

theorem l2g_digits (f : ℕ → ℕ) (hf : ∀ i, f i < 2) (n j : ℕ) (hj : j < n) :
    l2gBit (∑ i ∈ Finset.range n, f i * 2^i) j = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hS := l2g_digit_sum_lt f hf n
    set S := ∑ i ∈ Finset.range n, f i * 2^i with hSdef
    by_cases hjn : j = n
    · subst hjn
      unfold l2gBit
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hS, zero_add]
      exact Nat.mod_eq_of_lt (hf _)
    · have hj' : j < n := by omega
      rw [← ih hj']
      unfold l2gBit
      obtain ⟨t,ht⟩ : ∃ t, n = j+t+1 := ⟨n-j-1,by omega⟩
      have e : f n * 2^n = (f n * 2^(t+1)) * 2^j := by
        rw [ht]; ring
      rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hc : (f n * 2^(t+1)) % 2 = 0 := by
        rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
      omega

theorem l2g_eq_of_bits {a b n : ℕ} (ha : a < 2^n) (hb : b < 2^n) (h : ∀ i < n, l2gBit a i = l2gBit b i) :
    a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← l2g_sum_bits, ← l2g_sum_bits]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem l2gDot_mod {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (fg : ℕ → ℕ)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val) (y : ℕ)
    (yv : Fin (M+k) → ZMod 2) (hy : ∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) (i : Fin M) :
    l2gDot (l2gBit y) fg (M+k) i.val (M+k) % 2 = ((Γ *ᵥ yv) i).val := by
  have e1 : (Γ *ᵥ yv) i = ((∑ q : Fin (M+k), l2gBit y q.val * (Γ i q).val : ℕ) : ZMod 2) := by
    simp only [Matrix.mulVec, dotProduct, hy]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ZMod.natCast_zmod_val, mul_comm]
  rw [e1, ZMod.val_natCast]
  congr 1
  unfold l2gDot
  rw [← Fin.sum_univ_eq_sum_range (fun q => l2gBit y q * fg (i.val*(M+k)+q)) (M+k)]
  exact Finset.sum_congr rfl fun q _ => by rw [hfg i q]

theorem l2gImgSum_eq {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (fg : ℕ → ℕ)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val) (y : ℕ)
    (yv : Fin (M+k) → ZMod 2) (hy : ∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) :
    l2gImgSum (l2gBit y) fg (M+k) M = shiftRank M (Γ *ᵥ yv) := by
  have hlt : ∀ i, (l2gDot (l2gBit y) fg (M+k) i (M+k) % 2) < 2 := fun i => Nat.mod_lt _ (by norm_num)
  unfold l2gImgSum
  refine l2g_eq_of_bits (l2g_digit_sum_lt _ hlt M) (shiftRank_lt _) fun j hj => ?_
  rw [l2g_digits _ hlt M j hj]
  have := l2gBit_shiftRank (Γ *ᵥ yv) ⟨j,hj⟩
  rw [this]
  exact l2gDot_mod Γ fg hfg y yv hy ⟨j,hj⟩

theorem siteMask_eq_wi {N : ℕ} (s : Finset (Fin N)) :
    siteMask s = (walshWordIndex N (fun i => decide (i ∈ s))).val := by
  unfold siteMask walshWordIndex
  simp only [Equiv.trans_apply, finFunctionFinEquiv_apply]
  have : ∀ i : Fin N, (((Equiv.refl (Fin N)).arrowCongr finTwoEquiv.symm (fun i => decide (i ∈ s)) i : Fin 2) : ℕ) *
      2^i.val = if i ∈ s then 2^i.val else 0 := by
    intro i; by_cases h : i ∈ s <;> simp [h, Equiv.arrowCongr, finTwoEquiv]
  rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_filter]
  congr 1; ext; simp

theorem l2gBit_siteMask {N : ℕ} (s : Finset (Fin N)) (q : Fin N) :
    l2gBit (siteMask s) q.val = if q ∈ s then 1 else 0 := by
  rw [siteMask_eq_wi, l2gBit_eq_testBit, walshWordIndex_testBit]
  by_cases h : q ∈ s <;> simp [h]

theorem l2gBit_goodMask {M k : ℕ} (Q : WalshBandBlock M k) (q : Fin (M+k)) :
    l2gBit (selectorPhysicalGoodMask Q) q.val = if q ∈ Q.val then 1 else 0 := by
  have : selectorPhysicalGoodMask Q = siteMask Q.val := by
    rw [siteMask_eq_wi]; rfl
  rw [this, l2gBit_siteMask]

theorem l2gDot_card {W : ℕ} (fy rbf : ℕ → ℕ) (s : Finset (Fin W)) (r : ℕ)
    (hr : ∀ q : Fin W, rbf (r*W+q.val) = if q ∈ s then 1 else 0) (hfy : ∀ q, fy q ≤ 1) :
    l2gDot fy rbf W r W = (s.filter (fun i : Fin W => fy i.val ≠ 0)).card := by
  unfold l2gDot
  rw [← Fin.sum_univ_eq_sum_range (fun q => fy q * rbf (r*W+q)) W, Finset.card_filter]
  have h1 : ∀ i : Fin W, fy i.val * rbf (r*W+i.val) = if i ∈ s then (if fy i.val ≠ 0 then 1 else 0) else 0 := by
    intro i
    rw [hr i]
    have := hfy i.val
    by_cases hi : i ∈ s <;> by_cases hf : fy i.val = 0 <;> simp [hi, hf] <;> omega
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_mem]
  simp

/-- The vector of an address of the retained coordinates. -/
def l2gVec {M k : ℕ} (Q : WalshBandBlock M k) (x : Fin M → ZMod 2) : Fin (M+k) → ZMod 2 :=
  Sum.elim x (0 : Fin k → ZMod 2) ∘ (binaryLocatorIndex M k Q).symm

theorem l2gVec_supp {M k : ℕ} (Q : WalshBandBlock M k) (x : Fin M → ZMod 2) (i : Fin (M+k))
    (h : l2gVec Q x i ≠ 0) : i ∈ Q.val := by
  unfold l2gVec at h
  simp only [Function.comp_apply] at h
  rcases hc : (binaryLocatorIndex M k Q).symm i with j | j
  · have : i = binaryLocatorIndex M k Q (.inl j) := by rw [← hc]; simp
    rw [this]; exact binaryLocatorIndex_left M k Q j
  · rw [hc] at h; simp at h

theorem l2gTab_iff {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (rc : ℕ) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (fq fg rbf fcap : ℕ → ℕ)
    (hfq : ∀ q : Fin (M+k), fq q.val = if q ∈ Q.val then 1 else 0)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val)
    (hrbf : ∀ r < rc, ∀ q : Fin (M+k), rbf (r*(M+k)+q.val) = if q ∈ sites r then 1 else 0)
    (hcap : ∀ r < rc, fcap r = cap r) (addr shift : Fin M → ZMod 2) :
    l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k)) (shiftRank M (addr+shift)) =
      if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true then 1 else 0 := by
  classical
  set e := binaryLocatorIndex M k Q with he
  have hcount : ∀ (x : Fin M → ZMod 2) (y : ℕ) (yv : Fin (M+k) → ZMod 2),
      (∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) → ∀ r < rc,
      l2gDot (l2gBit y) rbf (M+k) r (M+k) = ((sites r).filter (fun i => yv i ≠ 0)).card := by
    intro x y yv hy r hr
    rw [l2gDot_card (l2gBit y) rbf (sites r) r (hrbf r hr) (fun q => by have := l2gBit_lt y q; omega)]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    rw [hy i]
    have := l2gBit_lt y i.val
    generalize l2gBit y i.val = b at this ⊢
    interval_cases b <;> decide
  have key : (∃ y < 2^(M+k), l2gGood fq rbf fcap (M+k) rc y ∧
      l2gImgSum (l2gBit y) fg (M+k) M = shiftRank M (addr+shift)) ↔
      walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true := by
    constructor
    · rintro ⟨y,hy,⟨hsub,hcaps⟩,himg⟩
      set yv : Fin (M+k) → ZMod 2 := fun q => (l2gBit y q.val : ZMod 2) with hyvdef
      have himg' : Γ *ᵥ yv = addr+shift :=
        shiftRank_inj (by rw [← l2gImgSum_eq Γ fg hfg y yv (fun _ => rfl)]; exact himg)
      set x : Fin M → ZMod 2 := fun j => yv (e (.inl j)) with hx
      have hvec : yv = l2gVec Q x := by
        funext i
        unfold l2gVec
        simp only [Function.comp_apply]
        rcases hc : e.symm i with j | j
        · have : i = e (.inl j) := by rw [← hc]; simp
          simp only [Sum.elim_inl, hx]
          rw [this]
        · have hnot : i ∉ Q.val := by
            have : i = e (.inr j) := by rw [← hc]; simp
            rw [this, he]; exact binaryLocatorIndex_right M k Q j
          have h0 := hsub i.val i.2
          rw [hfq i, if_neg hnot] at h0
          have : l2gBit y i.val = 0 := by omega
          simp only [Sum.elim_inr, Pi.zero_apply, hyvdef, this]
          simp
      have hdec : decodeBinaryAddress e Γ 0 (addr+shift) = some x := by
        rw [← himg', hvec]; exact decodeBinaryAddress_correct e Γ hgood 0 x
      unfold walshRegionalTranslationGood
      simp only [← he]
      rw [hdec]
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
      intro r hr
      have hr' : r < rc := Finset.mem_range.mp hr
      have := hcaps r hr'
      rw [hcount x y yv (fun _ => rfl) r hr',hcap r hr'] at this
      rw [hvec] at this
      exact this
    · intro hacc
      obtain ⟨x0,hx0⟩ := (goodRestriction_address_bijective e Γ hgood 0).2 (addr+shift)
      have hdec : decodeBinaryAddress e Γ 0 (addr+shift) = some x0 := by
        rw [← hx0]; exact decodeBinaryAddress_correct e Γ hgood 0 x0
      unfold walshRegionalTranslationGood at hacc
      simp only [← he] at hacc
      rw [hdec] at hacc
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hacc
      set v := l2gVec Q x0 with hv
      refine ⟨shiftRank (M+k) v,shiftRank_lt _,⟨?_,?_⟩,?_⟩
      · intro t ht
        have hb := l2gBit_shiftRank v ⟨t,ht⟩
        simp only at hb
        rw [hb, hfq ⟨t,ht⟩]
        by_cases hq : (⟨t,ht⟩ : Fin (M+k)) ∈ Q.val
        · rw [if_pos hq]
          have := (v ⟨t,ht⟩).val_lt
          omega
        · rw [if_neg hq]
          have : v ⟨t,ht⟩ = 0 := by
            by_contra hne; exact hq (l2gVec_supp Q x0 _ hne)
          rw [this]; simp
      · intro r hr
        have hyv : ∀ q : Fin (M+k), v q = (l2gBit (shiftRank (M+k) v) q.val : ZMod 2) := fun q => by
          rw [l2gBit_shiftRank, ZMod.natCast_zmod_val]
        rw [hcount x0 _ v hyv r hr, hcap r hr]
        exact hacc r (Finset.mem_range.mpr hr)
      · have hyv : ∀ q : Fin (M+k), v q = (l2gBit (shiftRank (M+k) v) q.val : ZMod 2) := fun q => by
          rw [l2gBit_shiftRank, ZMod.natCast_zmod_val]
        rw [l2gImgSum_eq Γ fg hfg _ v hyv]
        congr 1
  unfold l2gTabUpTo
  by_cases hacc : walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true
  · rw [if_pos hacc, if_pos (key.mpr hacc)]
  · rw [if_neg hacc, if_neg (fun h => hacc (key.mp h))]

theorem l2gGate_eq {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (rc : ℕ) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (fq fg rbf fcap : ℕ → ℕ)
    (hfq : ∀ q : Fin (M+k), fq q.val = if q ∈ Q.val then 1 else 0)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val)
    (hrbf : ∀ r < rc, ∀ q : Fin (M+k), rbf (r*(M+k)+q.val) = if q ∈ sites r then 1 else 0)
    (hcap : ∀ r < rc, fcap r = cap r) (shifts : List (Fin M → ZMod 2)) (ti : ℕ)
    (hti : ti < shifts.length) (h : Fin M → Bool) :
    l2gGateVal (l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k))) (fun t => shiftRank M (shifts.getD t 0)) ti
        (walshWordIndex M h).val =
      if decide (routeTranslation shifts (fun q shift => walshRegionalTranslationGood Γ Q (Finset.range rc)
        sites cap (walshVectorEquiv M q) shift) ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti) = true
      then 1 else 0 := by
  classical
  set T := l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k)) with hT
  set s : ℕ → Fin M → ZMod 2 := fun t => shifts.getD t 0 with hs
  set q := (walshMiddleShift (s ti)).symm h with hq
  have hvq : walshVectorEquiv M q + s ti = walshVectorEquiv M h := by
    rw [walshMiddleShift_address, hq, Equiv.apply_symm_apply]
  have hWI : (walshWordIndex M h).val = shiftRank M (walshVectorEquiv M h) := by
    unfold shiftRank
    congr 3
    funext j
    simp [walshVectorEquiv]
  have hTv : ∀ t, T (shiftRank M (walshVectorEquiv M q + s t)) =
      if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap (walshVectorEquiv M q) (s t) = true
      then 1 else 0 := fun t => l2gTab_iff Γ Q hgood rc sites cap fq fg rbf fcap hfq hfg hrbf hcap _ _
  have hTle : ∀ a, T a ≤ 1 := fun a => l2gTabUpTo_le _ _ _ _ _ _ _ _ a
  have hxor : ∀ t, shiftRank M (walshVectorEquiv M q + s t) =
      (walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t) := by
    intro t
    rw [shiftRank_add, hWI, ← hvq, shiftRank_add, Nat.xor_assoc (shiftRank M (walshVectorEquiv M q)),
      Nat.xor_self, Nat.xor_zero]
  have hget : ∀ j (hj : j < shifts.length), shifts[j] = s j := fun j hj => by
    simp [hs, hj]
  have hiff : ((T (walshWordIndex M h).val = 1 ∧ ∀ t < ti,
      T ((walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t)) = 0)) ↔
      routeTranslation shifts (fun q shift => walshRegionalTranslationGood Γ Q (Finset.range rc)
        sites cap (walshVectorEquiv M q) shift) q = some ti := by
    unfold routeTranslation
    rw [List.findIdx?_eq_some_iff_getElem]
    have hti' : T (walshWordIndex M h).val = if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap
        (walshVectorEquiv M q) (s ti) = true then 1 else 0 := by
      rw [← hTv ti, hvq, hWI]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨hti,?_,fun j hj hacc => ?_⟩
      · rw [hget ti hti]
        by_contra hn
        rw [if_neg hn] at hti'
        omega
      · rw [hget j (by omega)] at hacc
        have := hTv j
        rw [hxor j, if_pos hacc] at this
        have := h2 j hj
        omega
    · rintro ⟨_,h1,h2⟩
      rw [hget ti hti] at h1
      refine ⟨by rw [hti',if_pos h1],fun t ht => ?_⟩
      have hn := h2 t ht
      rw [hget t (by omega)] at hn
      have := hTv t
      rw [hxor t, if_neg hn] at this
      exact this
  unfold l2gGateVal
  by_cases hc : T (walshWordIndex M h).val = 1 ∧ ∀ t < ti,
      T ((walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t)) = 0
  · rw [if_pos hc, if_pos (decide_eq_true_eq.mpr (hiff.mp hc))]
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr (decide_eq_true_eq.mp h')))]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: arithmetic facts of the parameters
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_ceil (m : ℕ) : ⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ = (10107*m+999)/1000 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have h1 : 1000*((10107*m+999)/1000) + 999 ≥ 10107*m+999 - 0 := by omega
    have h2 : 10107*m ≤ 1000*((10107*m+999)/1000) := by omega
    have : ((10107*m : ℕ) : ℝ) ≤ ((1000*((10107*m+999)/1000) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  · have h := Nat.le_ceil ((10107/1000 : ℝ)*((m : ℕ) : ℝ))
    have h' : (10107*m : ℝ) ≤ 1000*(⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ : ℝ) := by linarith
    have h'' : 10107*m ≤ 1000*⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ := by exact_mod_cast h'
    omega

theorem l2g_pcW_eq (x : OracleInst) (hp : 0 < x.p) :
    mid x hp+outer x hp = (10107*mid x hp+999)/1000 := by
  have h := l2g_ceil (mid x hp)
  have hle : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have h1 := Nat.le_ceil ((10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
    have h2 : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((mid x hp : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h2.trans h1
  have : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp := rfl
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
# L2 writer, raw gates: the clock of `top`
-/

namespace APSPResearch
namespace Frontier

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_sq (W : ℕ) : (W+1)*(W+1) ≤ 4*3^W := by
  induction W with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · norm_num
    · rw [pow_succ]; nlinarith

theorem l2g_tab_le (M W rc c0 : ℕ) (hM : M ≤ W) (hrc : rc ≤ c0) (hm : 2^M ≤ 2^W) :
    l2gTabTime M W rc ≤ 300*(1+c0)*(2^W*((W+1)*(W+1))) := by
  unfold l2gTabTime
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  generalize 2^M = m at hm ⊢
  generalize 2^W = a at hm ha ⊢
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP]
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hq : W*(32*W+25) ≤ 57*P := by rw [hP]; nlinarith
  have hrcq : rc*(24*W+27) ≤ c0*(51*P) := Nat.mul_le_mul hrc (by omega)
  have hMq : M*(32*W+25) ≤ 57*P := (Nat.mul_le_mul_right _ hM).trans hq
  have hin : 52*W+74+rc*(24*W+27)+M*(32*W+25)+11 ≤ (52+85+57)*P + c0*(51*P) := by omega
  have h4 : a*(52*W+74+rc*(24*W+27)+M*(32*W+25)+11) ≤ a*((52+85+57)*P + c0*(51*P)) := Nat.mul_le_mul_left _ hin
  have e : a*((52+85+57)*P + c0*(51*P)) = 194*(a*P) + 51*c0*(a*P) := by ring
  have h1 : m*16 ≤ 16*(a*P) := by nlinarith
  have h5 : 30 ≤ 30*(a*P) := by nlinarith
  nlinarith

theorem l2g_gate_le (M W ti : ℕ) (hM : M ≤ W) (hti : ti ≤ 2^M) (h2 : 2^M*2^M ≤ 2^W) :
    l2gGateTime M ti ≤ 300*(2^W*((W+1)*(W+1))) := by
  unfold l2gGateTime
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  have hmm : 2^M*ti ≤ 2^W := (Nat.mul_le_mul_left _ hti).trans h2
  generalize 2^M = m at hti h2 hmm ⊢
  generalize 2^W = a at h2 hmm ha ⊢
  have hm : m ≤ a := by
    rcases Nat.eq_zero_or_pos m with rfl|h
    · omega
    · nlinarith
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP]
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have e1 : m*(32*M+39+ti*(74*M+59)) = m*(32*M+39) + (m*ti)*(74*M+59) := by ring
  rw [e1]
  have h3 : m*(32*M+39) ≤ a*(71*P) := Nat.mul_le_mul hm (by omega)
  have h4 : (m*ti)*(74*M+59) ≤ a*(133*P) := Nat.mul_le_mul hmm (by omega)
  have h7 : 62*P ≤ 62*(a*P) := by nlinarith
  have e2 : a*(71*P) = 71*(a*P) := by ring
  have e3 : a*(133*P) = 133*(a*P) := by ring
  omega

theorem l2g_clock (M W rc ti B c0 : ℕ) (hM2 : 2*M ≤ W) (hrc : rc ≤ c0) (hti : ti ≤ 2^M) (hB : B ≤ 2^W) :
    l2gTopTime M W rc ti B ≤ 6000*(1+c0)*(12^W*(2*W+1)) := by
  have hMW : M ≤ W := by omega
  have h2 : 2^M*2^M ≤ 2^W := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : 2^M ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have ht := l2g_tab_le M W rc c0 hMW hrc hm
  have hg := l2g_gate_le M W ti hMW hti h2
  have h12 : 12^W = 2^W*2^W*3^W := by
    rw [show (12:ℕ) = 4*3 by norm_num, mul_pow, show (4:ℕ) = 2*2 by norm_num, mul_pow]
  have hsq := l2g_sq W
  unfold l2gTopTime l2gOuterTime
  rw [h12]
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  generalize 2^W = a at *
  generalize 3^W = t3 at *
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP] at ht hg hsq
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have haP : P ≤ a*P := by nlinarith
  have hin : l2gTabTime M W rc + l2gGateTime M ti + 32*W+68 ≤ 700*(1+c0)*(a*P) := by nlinarith
  have hB2 : B*(l2gTabTime M W rc + l2gGateTime M ti + 32*W+68) ≤ a*(700*(1+c0)*(a*P)) :=
    Nat.mul_le_mul hB hin
  have hrcq : rc*(32*W+60) ≤ c0*(92*P) := Nat.mul_le_mul hrc (by omega)
  have haa : 1 ≤ a*a := by nlinarith
  have hrest : 600+14*M+14*W+23*W+rc*(32*W+60)+6 ≤ 700*(1+c0)*(a*a*P) := by nlinarith
  have hfin : a*(700*(1+c0)*(a*P)) = 700*(1+c0)*(a*a*P) := by ring
  have hPt : a*a*P ≤ 4*(a*a*t3) := by nlinarith
  have hw : 1 ≤ 2*W+1 := by omega
  have h12le : a*a*t3 ≤ a*a*t3*(2*W+1) := Nat.le_mul_of_pos_right _ (by omega)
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
# H2 / Q3, bank fill F5 `driver`: the layout of the stage

All addresses of the driver are functions of six numbers (`K5Lay`); the space facts
(`K5Lay.top_le`) follow from `fr₀ + h2Q3KFillCells ≤ space` (`cells`).
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The six numbers of the layout. -/
structure K5Lay where
  fr0 : ℕ
  tags : ℕ
  cols : ℕ
  count : ℕ
  S : ℕ
  mid : ℕ

namespace K5Lay

variable (L : K5Lay)

def H : ℕ := 2*L.mid
/-- `cols·count` (zero when there are no tags: the word need not fit then). -/
def cc : ℕ := if L.tags = 0 then 0 else L.cols*L.count
def V : ℕ := L.tags*L.cc
def bank : ℕ := L.fr0+6
def rr : ℕ := L.bank+L.V
def zc : ℕ := L.rr+3
def values : ℕ := L.zc+1
def lk : ℕ := L.values+L.count
def L5 : ℕ := 5*L.count*L.S
def wb : ℕ := L.lk+L.L5
def HH : ℕ := (L.H+1)^2
def scratch : ℕ := L.wb+L.HH
def clob : ℕ := 10*L.H+4
def dst : ℕ := L.scratch+L.clob
def AR : ℕ := L.count*(L.S+1)
def cw : ℕ := L.dst+L.AR
def src : ℕ := L.dst+L.count*L.S
def colws : ℕ := 64*(L.count+1)*(L.S+8)^2+4096*(L.S+8)^2
def cells : ℕ := L.V+4*L.colws+(2*L.mid+1)^2+20*L.mid+64
def top : ℕ := L.cw+3*L.colws+2*L.count
def bits : ℕ := 10*L.H+3

theorem bank_eq : L.bank = L.fr0+6 := rfl
theorem rr_eq : L.rr = L.bank+L.V := rfl
theorem zc_eq : L.zc = L.rr+3 := rfl
theorem values_eq : L.values = L.zc+1 := rfl
theorem lk_eq : L.lk = L.values+L.count := rfl
theorem L5_eq : L.L5 = 5*L.count*L.S := rfl
theorem wb_eq : L.wb = L.lk+L.L5 := rfl
theorem HH_eq : L.HH = (L.H+1)^2 := rfl
theorem scratch_eq : L.scratch = L.wb+L.HH := rfl
theorem clob_eq : L.clob = 10*L.H+4 := rfl
theorem dst_eq : L.dst = L.scratch+L.clob := rfl
theorem AR_eq : L.AR = L.count*(L.S+1) := rfl
theorem cw_eq : L.cw = L.dst+L.AR := rfl
theorem src_eq : L.src = L.dst+L.count*L.S := rfl
theorem H_eq : L.H = 2*L.mid := rfl
theorem bits_eq : L.bits = 10*L.H+3 := rfl
theorem top_eq : L.top = L.cw+3*L.colws+2*L.count := rfl

theorem V_eq : L.V = L.tags*(L.cols*L.count) := by
  unfold V cc
  by_cases h : L.tags = 0 <;> simp [h]

theorem top_le : L.top ≤ L.fr0+L.cells := by
  have h1 : L.count*L.S ≤ (L.count+1)*(L.S+8)^2 := by
    have : L.S ≤ (L.S+8)^2 := by nlinarith
    calc L.count*L.S ≤ (L.count+1)*L.S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (L.count+1)*(L.S+8)^2 := Nat.mul_le_mul_left _ this
  have h2 : L.count ≤ (L.count+1)*(L.S+8)^2 := by
    have : 1 ≤ (L.S+8)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h5 : L.L5 = 5*(L.count*L.S) := by unfold L5; ring
  have hc : L.colws = 64*((L.count+1)*(L.S+8)^2)+4096*(L.S+8)^2 := by unfold colws; ring
  unfold top cw dst scratch wb lk values zc rr bank AR cells clob HH H
  have : (L.count*(L.S+1)) = L.count*L.S+L.count := by ring
  have e2 : 10*(2*L.mid)+4 = 20*L.mid+4 := by ring
  simp only [h5, hc, this, e2] at *
  nlinarith

/-- Every number of the layout except `cc` fits below `top`. -/
theorem le_top : L.H ≤ L.top ∧ L.V ≤ L.top ∧ L.bank ≤ L.top ∧ L.rr ≤ L.top ∧ L.zc ≤ L.top ∧
    L.values ≤ L.top ∧ L.lk ≤ L.top ∧ L.count*L.S ≤ L.top ∧ L.L5 ≤ L.top ∧ L.wb ≤ L.top ∧
    L.HH ≤ L.top ∧ L.scratch ≤ L.top ∧ L.clob ≤ L.top ∧ L.dst ≤ L.top ∧ L.AR ≤ L.top ∧
    L.cw ≤ L.top ∧ L.src ≤ L.top ∧ L.bits ≤ L.top ∧ L.cc ≤ L.V+L.cols*L.count ∧ L.count ≤ L.top ∧
    L.S ≤ L.top ∧ L.mid ≤ L.top ∧ L.S+1 ≤ L.top ∧ L.H+1 ≤ L.top ∧ L.H*10 ≤ L.top := by
  have h1 : L.count*L.S ≤ L.L5 := by unfold L5; nlinarith [Nat.zero_le (L.count*L.S)]
  have h2 : L.count*(L.S+1) = L.count*L.S+L.count := by ring
  have h3 : L.S ≤ (L.S+8)^2 := by nlinarith
  have h4 : L.S ≤ L.colws := by
    unfold colws
    have : (L.S+8)^2 ≤ 4096*(L.S+8)^2 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have h6 : L.count*L.S ≤ L.count*(L.S+1) := Nat.mul_le_mul_left _ (by omega)
  have h7 : L.S+1 ≤ L.colws := by
    unfold colws
    have : L.S+1 ≤ (L.S+8)^2 := by nlinarith
    have : (L.S+8)^2 ≤ 4096*(L.S+8)^2 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have h8 : 2*L.mid+1 ≤ (2*L.mid+1)^2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (unfold cc; split_ifs <;> omega) | (simp only [top, cw, dst, scratch, wb, lk, values, zc, rr, bank, AR, clob, HH, H, bits, src, L5] at *; omega)

theorem colws_pos : 4160 ≤ L.colws := by
  unfold colws
  have : 1 ≤ (L.S+8)^2 := Nat.one_le_pow _ _ (by omega)
  have h64 : 8^2 ≤ (L.S+8)^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

end K5Lay

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill: `h2Q3K_obsZeta`
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3km_obsZeta {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (hC : H2Q3DColOK D hn source plan b hb)
    (z z' : Fin (h2QReqs x hp)) (hr : D.request z = D.request z') (hj : D.job z = D.job z') :
    h2Q3KZeta D hn source plan b hb z = h2Q3KZeta D hn source plan b hb z' := by
  letI := D.fin
  letI := D.ord
  have hobs := hC z z' hr hj
  have hseed : h2Q3KSeed D hn source plan b hb z = h2Q3KSeed D hn source plan b hb z' := by
    have e : ∀ y : Fin (h2QReqs x hp), h2Q3KSeed D hn source plan b hb y =
        alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*mid x hp)) (2*outer x hp) D.anchor
          (selectorLowFullFoldCutoff (mid x hp)) (h2Q3DObs hn source plan b hb D.position y) :=
      fun y => rfl
    rw [e z, e z', hobs]
  funext j
  unfold h2Q3KZeta
  rw [hseed]


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: write windows and straight-line rules

`WrR outB F o len μ μ' r r'`: from `μ` to `μ'` the window `[outB+o, outB+o+len)` was filled with
`F (o+q)` at `outB+o+q`, nothing else changed, and the live set grew by the window.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

def WrR (outB : ℕ) (F : ℕ → ℤ) (o len : ℕ) (μ μ' : ℕ → ℤ) (r r' : Set ℤ) : Prop :=
  (∀ z, (z < outB+o ∨ outB+o+len ≤ z) → μ' z = μ z) ∧
  (∀ q < len, μ' (outB+o+q) = F (o+q)) ∧ r ⊆ r' ∧ ∀ q < len, ((outB+o+q : ℕ) : ℤ) ∈ r'

theorem WrR.zero {outB : ℕ} {F : ℕ → ℤ} {o : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} :
    WrR outB F o 0 μ μ r r :=
  ⟨fun _ _ => rfl, fun q hq => absurd hq (by omega), le_rfl, fun q hq => absurd hq (by omega)⟩

theorem WrR.trans {outB : ℕ} {F : ℕ → ℤ} {o l1 l2 : ℕ} {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ}
    (h1 : WrR outB F o l1 μ μ1 r r1) (h2 : WrR outB F (o+l1) l2 μ1 μ2 r1 r2) :
    WrR outB F o (l1+l2) μ μ2 r r2 := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  refine ⟨fun z hz => ?_, fun q hq => ?_, a3.trans b3, fun q hq => ?_⟩
  · rw [b1 z (by omega), a1 z (by omega)]
  · by_cases hq1 : q < l1
    · rw [b1 _ (by omega)]; exact a2 q hq1
    · have := b2 (q-l1) (by omega)
      rw [show outB+o+q = outB+(o+l1)+(q-l1) by omega, this]
      congr 1; omega
  · by_cases hq1 : q < l1
    · exact b3 (a4 q hq1)
    · have := b4 (q-l1) (by omega)
      rw [show outB+o+q = outB+(o+l1)+(q-l1) by omega]; exact this

theorem WrR.snoc {outB : ℕ} {F : ℕ → ℤ} {o len : ℕ} {μ μ1 : ℕ → ℤ} {r r1 : Set ℤ} {v : ℤ}
    (h : WrR outB F o len μ μ1 r r1) (hv : v = F (o+len)) :
    WrR outB F o (len+1) μ (Function.update μ1 (outB+o+len) v) r
      (insert (((outB+o+len : ℕ)) : ℤ) r1) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨fun z hz => ?_, fun q hq => ?_, a3.trans (Set.subset_insert _ _), fun q hq => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact a1 z (by omega)
  · by_cases hq1 : q < len
    · rw [Function.update_of_ne (by omega)]; exact a2 q hq1
    · obtain rfl : q = len := by omega
      rw [Function.update_self, hv]
  · by_cases hq1 : q < len
    · exact Set.mem_insert_of_mem _ (a4 q hq1)
    · obtain rfl : q = len := by omega
      exact Set.mem_insert _ _

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setAtThen' {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he hre le_rfl ⟨by rw [hev], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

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

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- Exact clock of the verified ragged restore and shared-table low
readout. The endpoint count includes the signed-run coordinate. -/
def oracleLightRaggedToLowReadoutTime (sites translations width endpoints : ℕ) : ℕ :=
  let copies := selectorLowChannelCardPrefix sites translations width
  selectorLowRaggedRestoreZeroTime (endpoints*copies) width+
    selectorLowChannelCardinalityTime sites translations width+
    selectorLowResidualWeightsTime sites width+
    (endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90)+31+22


theorem oracleLightLowChannelCardPrefix_eq (M translations width : ℕ) :
    selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) translations width =
      (lowRunChannels M width).card*translations := by
  rw [lowRunChannels_card,selectorLowChannelCardPrefix]
  simp [LowRunSite,Fintype.card_sum,two_mul]

/-- The binary physical bands fit all three native low accumulator
guards at the canonical workspace word bound. -/
theorem oracleLightPhysicalLowReadout_word_le
    {n M k left right : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hMiddle : 3*M ≤ Nat.log 2 n+1) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    let width := selectorLowFullFoldCutoff M
    let copies := selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (left*right) width
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    let W := (2 : ℤ)^Fintype.card (LowRunSite M)
    B ≤ (2*n : ℤ)^132 ∧ W ≤ (2*n : ℤ)^132 ∧
      (width : ℤ)*B^2 ≤ (2*n : ℤ)^132 ∧
      (width : ℤ)^2*W*B^2 ≤ (2*n : ℤ)^132 ∧
      (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ (2*n : ℤ)^132 := by
  intro width copies B W
  let L := Nat.log 2 n+1
  have hSites : Fintype.card (LowRunSite M) = 2*M := by simp [LowRunSite, two_mul]
  have hChannels : (lowRunChannels M width).card ≤ 2^(2*M) := by
    unfold lowRunChannels
    simpa only [Finset.card_powerset, Finset.card_univ, hSites] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (LowRunSite M)).powerset)
        (fun s => s.card < width))
  have hCopies : copies ≤ 2^(4*L) := calc
    _ = (lowRunChannels M width).card*(left*right) :=
      oracleLightLowChannelCardPrefix_eq M (left*right) width
    _ ≤ 2^(2*M)*(2^M*2^M) := Nat.mul_le_mul hChannels (Nat.mul_le_mul hLeft hRight)
    _ = 2^(4*M) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [L] at *; omega)
  have hWidth : width ≤ 2^(4*L) :=
    (selectorLowFullFoldCutoff_legal hM).2.2.1.trans
      ((show 2*M ≤ 4*L by dsimp [L] at *; omega).trans Nat.lt_two_pow_self.le)
  have hBase : (2 : ℤ)^L ≤ 2*n := by
    exact_mod_cast (show 2^L ≤ 2*n from by
      unfold L
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have hPower : (2 : ℤ)^(21*(4*L)) ≤ (2*n : ℤ)^132 := by
    rw [show 21*(4*L) = L*84 by omega,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hBase _).trans
      (pow_le_pow_right₀ (by omega) (by decide : 84 ≤ 132))
  obtain ⟨hB,hW,hDot,hCopy,hBatch⟩ := selectorLowRegionalBatchWord_le
    (M := M) (k := k) (inputBound := 1) hDim (Nat.one_le_pow _ _ (by decide)) hCopies hWidth
  simp only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] at hB hDot hCopy hBatch
  change (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) ≤ _ at hB
  simpa only [W,hSites,B] using
    And.intro (hB.trans hPower) (And.intro (hW.trans hPower)
      (And.intro (hDot.trans hPower) (And.intro (hCopy.trans hPower) (hBatch.trans hPower))))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L3: word-size side conditions of the low readout

Corrected statement: `frontier_lowReadoutWords_fixed`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The numerator bound of `physicalFullFoldRunFactors_spec`, which needs neither `Pre` nor
translation coverage. -/
theorem physicalFullFoldRunFactors_low_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (cutoff : ℕ)
    (phaseMasks sourceGates : Bool) :
    |lowRunNumerator (layout.physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates)
      cutoff| ≤ (2 : ℤ)^(14*(layout.middleBits+k)) := by
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  exact (layout.physicalRegionalRunNumerator_abs_le source good order (l/width) (r/width)
      (deterministicBinaryLocatorMatrices M k Finset.univ).1 (deterministicBinaryLocatorMatrices M k Finset.univ).2 QL.1.val QR.1.val
      QL.2.1 QR.2.1 QL.2.2 QR.2.2 plan.shiftsL plan.shiftsR plan.regions plan.sites
      plan.capL plan.capR i j run cutoff phaseMasks sourceGates).1

theorem lowEndpoint_cell_abs_le
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (sg : Bool)
    (e : Fin (slabWidth x hp)) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (cutoff : ℕ) :
    |lowRunNumerator (oracleLightPhysicalLowEndpointFactors x hp hn source plan sg e i j) cutoff| ≤
      (2 : ℤ)^(14*(mid x hp+outer x hp)) := by
  have h := physicalFullFoldRunFactors_low_abs_le
    (oracleUnitPackedLayout x ((finProdFinEquiv (m := x.len) (n := 2*(mid x hp+outer x hp)+1)).symm e).1.val hp)
    source hn plan i j
    ((((finProdFinEquiv (m := x.len) (n := 2*(mid x hp+outer x hp)+1)).symm e).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))
    cutoff true sg
  exact h

theorem lowEndpoint_value_abs_le
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hsn : x.s ≤ x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (sg : Bool) (cutoff : ℕ)
    (hMiddle : 3*mid x hp ≤ Nat.log 2 x.n+1)
    (hL : plan.shiftsL.length ≤ 2^mid x hp) (hR : plan.shiftsR.length ≤ 2^mid x hp)
    (e : Fin (slabWidth x hp)) :
    |∑ i : Fin plan.shiftsL.length, ∑ j : Fin plan.shiftsR.length,
      lowRunNumerator (oracleLightPhysicalLowEndpointFactors x hp hn source plan sg e i j) cutoff| ≤
      (2*x.n : ℤ)^132 := by
  have hSum := selectorTranslatedRun_collapse_axes_abs_le
    (fun i j => lowRunNumerator (oracleLightPhysicalLowEndpointFactors x hp hn source plan sg e i j) cutoff)
    (fun i j => lowEndpoint_cell_abs_le x hp hn source plan sg e i j cutoff)
  have hRuns : plan.shiftsL.length*plan.shiftsR.length ≤ 2^(16*(Nat.log 2 x.n+1)) := by
    calc _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul hL hR
      _ = 2^(mid x hp+mid x hp) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hG := (oracleLightPhysicalRunSlab_witness_word (index := 0) hp hn hsn hMiddle hRuns).1
  have hScale : (1 : ℤ) ≤ Nat.lcmUpto (2*mid x hp) := by exact_mod_cast Nat.lcmUpto_pos _
  have hNonneg : (0 : ℤ) ≤ ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ)*
      (2:ℤ)^(14*(mid x hp+outer x hp)) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  refine hSum.trans ?_
  refine le_trans ?_ ((le_mul_of_one_le_left hNonneg hScale).trans (by rw [← mul_assoc]; exact hG))
  push_cast
  exact le_of_eq rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem frontier_lowReadoutWords_fixed (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (hs : 0 < x.s)
    (source : ℕ → ℤ) (plan : Plan x hp) (lim : Limits)
    (hGuard : ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hsn : x.s ≤ x.n) (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hL : plan.shiftsL.length ≤ 2^mid x hp) (hR : plan.shiftsR.length ≤ 2^mid x hp) :
    let M := mid x hp
    let k := outer x hp
    let endpoints := slabWidth x hp
    let shiftsL := plan.shiftsL.length
    let shiftsR := plan.shiftsR.length
    let fs := oracleLightPhysicalLowEndpointFactors x hp hn source plan true
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let chunk := copies*(2*width)
    let B : ℤ := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    let W := (2 : ℤ)^sites
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (fs e i j) width
    0 < M ∧ (100 : ℤ) ≤ lim.word ∧ B ≤ lim.word ∧ ((2^sites : ℕ) : ℤ) ≤ lim.word ∧
      (translations : ℤ) ≤ lim.word ∧ (chunk : ℤ) ≤ lim.word ∧ 2*(width : ℤ) ≤ lim.word ∧
      (∀ e : Fin endpoints, |value e| ≤ lim.word) ∧
      (width : ℤ)*B^2 ≤ lim.word ∧ (width : ℤ)^2*W*B^2 ≤ lim.word ∧
      (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word := by
  intro M k endpoints shiftsL shiftsR fs sites width translations copies chunk B W value
  have hM : 0 < M := by
    change 0 < Nat.clog 4 (x.s*x.p)
    exact Nat.clog_pos (by decide) (by nlinarith [hGuard.1.2])
  have hMiddle : 3*M ≤ Nat.log 2 x.n+1 := oracleLightPhysicalTrialFits_middle le_rfl hGuard.2
  set L := Nat.log 2 x.n+1 with hLdef
  have hMR : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
  have hDim : M+k ≤ 4*L := by
    change M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M) ≤ 4*L
    omega
  obtain ⟨hB,hW,hDot,hCopy,hBatch⟩ := oracleLightPhysicalLowReadout_word_le (k := k) hn hM
    hMiddle hDim hL hR
  have hSites' : Fintype.card (LowRunSite M) = 2*M := by simp [LowRunSite,two_mul]
  have hSites : sites = 2*M := hSites'
  have hBase : 2*x.n ≥ 2 := by omega
  have h100 : (100 : ℤ) ≤ (2*x.n : ℤ)^132 := by
    have : (2 : ℤ) ≤ 2*x.n := by exact_mod_cast hBase
    calc (100 : ℤ) ≤ 2^132 := by norm_num
      _ ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) this _
  have hWord' : ∀ z : ℤ, z ≤ (2*x.n : ℤ)^132 → z ≤ lim.word := fun z h => h.trans hWord
  -- copies and width bounds
  have hWidthLe : width ≤ 2*M := (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hWidthPos : 0 < width := (selectorLowFullFoldCutoff_legal hM).1
  have hPow : (2 : ℤ)^L ≤ 2*x.n := by
    exact_mod_cast (show 2^L ≤ 2*x.n from by
      rw [hLdef, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have hBig : ∀ m : ℕ, m ≤ 132*L → (2 : ℤ)^m ≤ (2*x.n : ℤ)^132 := by
    intro m hm
    calc (2 : ℤ)^m ≤ 2^(L*132) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2:ℤ)^L)^132 := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hPow _
  have hCopiesLe : copies ≤ 2^(4*L) := by
    have hChannels : (lowRunChannels M width).card ≤ 2^(2*M) := by
      unfold lowRunChannels
      simpa only [Finset.card_powerset, Finset.card_univ, hSites'] using
        (Finset.card_filter_le (s := (Finset.univ : Finset (LowRunSite M)).powerset)
          (fun s => s.card < width))
    calc copies = (lowRunChannels M width).card*(shiftsL*shiftsR) :=
          oracleLightLowChannelCardPrefix_eq M (shiftsL*shiftsR) width
      _ ≤ 2^(2*M)*(2^M*2^M) := Nat.mul_le_mul hChannels (Nat.mul_le_mul hL hR)
      _ = 2^(4*M) := by rw [← pow_add,← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hTransLe : translations ≤ 2^(2*M) := by
    calc translations ≤ 2^M*2^M := Nat.mul_le_mul hL hR
      _ = 2^(2*M) := by rw [← pow_add]; congr 1; omega
  refine ⟨hM, hWord' _ h100, hWord' _ hB, ?_, ?_, ?_, ?_, ?_, hWord' _ hDot, hWord' _ hCopy,
    hWord' _ hBatch⟩
  · apply hWord'
    have : (2:ℤ)^sites ≤ (2*x.n : ℤ)^132 := hSites ▸ hBig _ (by omega)
    exact_mod_cast this
  · apply hWord'
    have : ((2^(2*M) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by
      push_cast; exact hBig _ (by omega)
    exact (Int.ofNat_le.mpr hTransLe).trans this
  · apply hWord'
    have h1 : chunk ≤ 2^(4*L)*(2*2^(4*L)) := by
      calc chunk = copies*(2*width) := rfl
        _ ≤ 2^(4*L)*(2*2^(4*L)) := Nat.mul_le_mul hCopiesLe (Nat.mul_le_mul_left _
            (hWidthLe.trans ((show 2*M ≤ 4*L by omega).trans Nat.lt_two_pow_self.le)))
    have h2 : 2^(4*L)*(2*2^(4*L)) = 2^(8*L+1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have : ((2^(8*L+1) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by
      push_cast; exact hBig _ (by omega)
    exact (Int.ofNat_le.mpr (h1.trans h2.le)).trans this
  · apply hWord'
    have h1 : 2*width ≤ 2^(4*L) :=
      (show 2*width ≤ 4*L by omega).trans Nat.lt_two_pow_self.le
    have h4 : ((2^(4*L) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by
      push_cast; exact hBig _ (by omega)
    have := (Int.ofNat_le.mpr h1).trans h4
    push_cast at this
    exact this
  · intro e
    exact hWord' _ ((lowEndpoint_value_abs_le x hp hn hsn source plan true width hMiddle hL hR e))

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2: raw run of the tile dispatcher with its initialization trace

* `selectorTileScheduledDispatch_fromCells` (turned into an exact `Steps` run ending at pc 1083),
* the static facts that every literal operand of `h2Raw` lies in `[0,128)` (inside
  `h2Footprint`) and that `h2Raw` contains no verdict instruction,
  This is the only dynamic read obligation: all other reads of
  `h2Raw` are literal cells.

`h2Footprint` is unchanged.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-! ## Load coverage -/

/-- Every `load` executed during the next `n` steps reads a cell of the current covered set.
The covered set grows by each written cell, as in `OracleWordInitializationTrace`. -/
def OracleWordLoadsCovered {w : ℕ} (raw : List EndStatement.Instr) :
    ℕ → Cfg w → Set ℤ → Prop
  | 0, _, _ => True
  | n+1, c, r =>
      (∀ i j, raw.getD c.pc .reject = .load i j → (c.mem j).toInt ∈ r) ∧
      ∀ next, step raw c = .inl next →
        OracleWordLoadsCovered raw n next (oracleWordInitializedAfter c.mem r (raw.getD c.pc .reject))

/-- A fixed set containing every load pointer of the run covers the loads. -/
theorem OracleWordLoadsCovered.of_fixed {w : ℕ} {raw : List EndStatement.Instr} {S : Set ℤ}
    (n : ℕ) (c : Cfg w) (r : Set ℤ) (hS : S ⊆ r)
    (h : ∀ k (d : Cfg w), k < n → Steps raw k c d →
      ∀ i j, raw.getD d.pc .reject = .load i j → (d.mem j).toInt ∈ S) :
    OracleWordLoadsCovered raw n c r := by
  induction n generalizing c r with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i j hij => hS (h 0 c (Nat.succ_pos _) rfl i j hij),fun next hNext => ?_⟩
    refine ih next _ ?_ ?_
    · refine hS.trans ?_
      cases raw.getD c.pc .reject <;> simp [oracleWordInitializedAfter,Set.subset_insert]
    · intro k d hk hSteps i j hij
      exact h (k+1) d (by omega) ⟨next,hNext,hSteps⟩ i j hij

private theorem initializedAfter_mono {w : ℕ} (m : ℤ → BitVec w) {r r' : Set ℤ} (h : r ⊆ r')
    (ins : EndStatement.Instr) :
    oracleWordInitializedAfter m r ins ⊆ oracleWordInitializedAfter m r' ins := by
  cases ins <;> simp only [oracleWordInitializedAfter] <;>
    first | exact Set.insert_subset_insert h | exact h

private theorem subset_initializedAfter {w : ℕ} (m : ℤ → BitVec w) (r : Set ℤ)
    (ins : EndStatement.Instr) : r ⊆ oracleWordInitializedAfter m r ins := by
  cases ins <;> simp [oracleWordInitializedAfter,Set.subset_insert]

/-- Literal operands in the initial set plus covered loads give an initialization trace from
any larger set; its final set contains the start set. -/
theorem OracleWordInitializationTrace.of_loads {w : ℕ} {raw : List EndStatement.Instr}
    {L : Set ℤ} (hLit : ∀ ins ∈ raw, ∀ a ∈ oracleWordLiteralAddresses ins, a ∈ L)
    (n : ℕ) (c : Cfg w) (r r' : Set ℤ) (hL : L ⊆ r') (hr : r ⊆ r')
    (hLoads : OracleWordLoadsCovered raw n c r) :
    ∃ final, OracleWordInitializationTrace raw n c r' final ∧ r' ⊆ final := by
  induction n generalizing c r r' with
  | zero => exact ⟨r',rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨hLoad,hNext⟩ := hLoads
    have hRead : OracleWordReadsInitialized c.mem r' (raw.getD c.pc .reject) := by
      by_cases hPC : c.pc < raw.length
      · have hMem : raw.getD c.pc .reject ∈ raw := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
          exact List.getElem_mem _
        have hl := hLit _ hMem
        cases he : raw.getD c.pc .reject with
        | load i j =>
          rw [he] at hl
          exact ⟨hL (hl j (by simp [oracleWordLiteralAddresses])),hr (hLoad i j he)⟩
        | add i j k | mul i j k =>
          rw [he] at hl
          exact ⟨hL (hl j (by simp [oracleWordLiteralAddresses])),
            hL (hl k (by simp [oracleWordLiteralAddresses]))⟩
        | sub i j k =>
          rw [he] at hl
          exact Or.inr ⟨hL (hl j (by simp [oracleWordLiteralAddresses])),
            hL (hl k (by simp [oracleWordLiteralAddresses]))⟩
        | store i j =>
          rw [he] at hl
          exact ⟨hL (hl i (by simp [oracleWordLiteralAddresses])),
            hL (hl j (by simp [oracleWordLiteralAddresses]))⟩
        | bltz i l =>
          rw [he] at hl
          exact hL (hl i (by simp [oracleWordLiteralAddresses]))
        | one i | accept | reject => trivial
      · have hNone := List.getElem?_eq_none (l := raw) (i := c.pc) (by omega)
        rw [List.getD_eq_getElem?_getD,hNone,Option.getD_none]
        trivial
    cases hs : step raw c with
    | inr v =>
      refine ⟨r',⟨hRead,fun next hn => ?_⟩,le_rfl⟩
      rw [hs] at hn
      cases hn
    | inl next =>
      obtain ⟨final,hTrace,hSub⟩ := ih next _ _ (hL.trans (subset_initializedAfter _ _ _))
        (initializedAfter_mono c.mem hr _) (hNext next hs)
      refine ⟨final,⟨hRead,fun next' hn => ?_⟩,(subset_initializedAfter _ _ _).trans hSub⟩
      rw [hs] at hn
      obtain rfl := Sum.inl.inj hn
      exact hTrace

/-! ## Fixed-set load footprints, compositionally -/

/-- Every `load` executed in the first `n` steps from `c` reads a cell of `S`. -/
def OracleWordLoadsIn {w : ℕ} (raw : List EndStatement.Instr) (S : Set ℤ) (n : ℕ) (c : Cfg w) :
    Prop :=
  ∀ k (d : Cfg w), k < n → Steps raw k c d →
    ∀ i j, raw.getD d.pc .reject = .load i j → (d.mem j).toInt ∈ S

theorem steps_deterministic {w : ℕ} {raw : List EndStatement.Instr} {n k : ℕ} {c mid d : Cfg w}
    (h₁ : Steps raw n c mid) (h₂ : Steps raw (n+k) c d) : Steps raw k mid d := by
  induction n generalizing c with
  | zero => obtain rfl := h₁; simpa using h₂
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h₁
    rw [Nat.add_right_comm] at h₂
    obtain ⟨c₂,hs',hr'⟩ := h₂
    obtain rfl : c₂ = c₁ := Sum.inl.inj (hs'.symm.trans hs)
    exact ih hr hr'

theorem OracleWordLoadsIn.mono {w : ℕ} {raw : List EndStatement.Instr} {S S' : Set ℤ}
    {n : ℕ} {c : Cfg w} (h : OracleWordLoadsIn raw S n c) (hS : S ⊆ S') :
    OracleWordLoadsIn raw S' n c :=
  fun k d hk hd i j hij => hS (h k d hk hd i j hij)

theorem OracleWordLoadsIn.trans {w : ℕ} {raw : List EndStatement.Instr} {S : Set ℤ}
    {n n' : ℕ} {c mid : Cfg w} (h₁ : OracleWordLoadsIn raw S n c) (hSteps : Steps raw n c mid)
    (h₂ : OracleWordLoadsIn raw S n' mid) : OracleWordLoadsIn raw S (n+n') c := by
  intro k d hk hd i j hij
  by_cases hkn : k < n
  · exact h₁ k d hkn hd i j hij
  · obtain ⟨k',rfl⟩ : ∃ k', k = n+k' := ⟨k-n,by omega⟩
    exact h₂ k' d (by omega) (steps_deterministic hSteps hd) i j hij

theorem OracleWordLoadsIn.covered {w : ℕ} {raw : List EndStatement.Instr} {S : Set ℤ}
    {n : ℕ} {c : Cfg w} (h : OracleWordLoadsIn raw S n c) (r : Set ℤ) (hS : S ⊆ r) :
    OracleWordLoadsCovered raw n c r :=
  OracleWordLoadsCovered.of_fixed n c r hS h

/-! ## From the fuelled `exec` equation to an exact `Steps` run -/

/-- A run that gives its verdict exactly at step `N+1`. -/
theorem steps_of_exec_exact {w : ℕ} {P : List EndStatement.Instr} (N : ℕ) (c : Cfg w)
    {v : Bool} {m' : ℤ → BitVec w}
    (h : EndStatement.exec P (N+1) c.pc c.mem = some (v,m'))
    (h0 : EndStatement.exec P N c.pc c.mem = none) :
    ∃ c', Steps P N c c' ∧ step P c' = .inr v ∧ c'.mem = m' := by
  induction N generalizing c with
  | zero =>
    cases hs : step P c with
    | inr v' =>
      rw [exec_succ_of_verdict hs] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨c,rfl,hs,rfl⟩
    | inl c₁ =>
      rw [exec_succ_of_step hs,exec_zero] at h
      cases h
  | succ N ih =>
    cases hs : step P c with
    | inr v' =>
      rw [exec_succ_of_verdict hs] at h0
      cases h0
    | inl c₁ =>
      rw [exec_succ_of_step hs] at h h0
      obtain ⟨c',hSteps,hv,hm⟩ := ih c₁ h h0
      exact ⟨c',⟨c₁,hs,hSteps⟩,hv,hm⟩

/-- Jumps bounded by the code length keep every reached pc at most the length. -/
theorem steps_pc_le {w : ℕ} {P : List EndStatement.Instr}
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ P → target ≤ P.length)
    {n : ℕ} {c c' : Cfg w} (hc : c.pc ≤ P.length) (h : Steps P n c c') : c'.pc ≤ P.length := by
  induction n generalizing c with
  | zero => obtain rfl := h; exact hc
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    refine ih ?_ hr
    by_cases hPC : c.pc < P.length
    · have hMem : P.getD c.pc .reject ∈ P := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
        exact List.getElem_mem _
      unfold step at hs
      cases he : P.getD c.pc .reject with
      | bltz i l =>
        rw [he] at hs hMem
        obtain rfl := Sum.inl.inj hs
        dsimp only
        split
        · exact hJump i l hMem
        · omega
      | accept | reject => rw [he] at hs; cases hs
      | one | add | sub | mul | load | store =>
        rw [he] at hs
        obtain rfl := Sum.inl.inj hs
        dsimp only
        omega
    · have hNone := List.getElem?_eq_none (l := P) (i := c.pc) (by omega)
      unfold step at hs
      rw [List.getD_eq_getElem?_getD,hNone,Option.getD_none] at hs
      cases hs

/-! ## Code extension and exact segment runs -/

theorem step_append {w : ℕ} {P A : List EndStatement.Instr} {c c₁ : Cfg w}
    (h : step P c = .inl c₁) : step (P ++ A) c = .inl c₁ := by
  have hPC : c.pc < P.length := by
    by_contra! hn
    have hNone := List.getElem?_eq_none (l := P) (i := c.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hNone] at h
  have hGet : (P ++ A).getD c.pc .reject = P.getD c.pc .reject := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hPC]
  unfold step at h ⊢
  rw [hGet]
  exact h

/-- A run of a program is a run of every extension of it. -/
theorem steps_append {w : ℕ} {P : List EndStatement.Instr} (A : List EndStatement.Instr)
    {n : ℕ} {c c' : Cfg w} (h : Steps P n c c') : Steps (P ++ A) n c c' := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    exact ⟨c₁,step_append hs,ih hr⟩

theorem steps_split {w : ℕ} {P : List EndStatement.Instr} {n k : ℕ} {c c' : Cfg w}
    (h : Steps P (n+k) c c') : ∃ d, Steps P n c d ∧ Steps P k d c' := by
  induction n generalizing c with
  | zero => exact ⟨c,rfl,by simpa using h⟩
  | succ n ih =>
    rw [Nat.add_right_comm] at h
    obtain ⟨c₁,hs,hr⟩ := h
    obtain ⟨d,hd,hk⟩ := ih hr
    exact ⟨d,⟨c₁,hs,hd⟩,hk⟩

theorem steps_unique {w : ℕ} {P : List EndStatement.Instr} {n : ℕ} {c d d' : Cfg w}
    (h : Steps P n c d) (h' : Steps P n c d') : d = d' := by
  have := steps_deterministic (k := 0) h (by simpa using h')
  exact this

/-- Load coverage of a run transfers to every extension of the program. -/
theorem OracleWordLoadsIn.append {w : ℕ} {P : List EndStatement.Instr} (A : List EndStatement.Instr)
    {S : Set ℤ} {n : ℕ} {c c' : Cfg w} (hSteps : Steps P n c c') (h : OracleWordLoadsIn P S n c) :
    OracleWordLoadsIn (P ++ A) S n c := by
  intro k d hk hd i j hij
  obtain ⟨d',hd',hRest⟩ := steps_split (k := n-k) (show Steps P (k+(n-k)) c c' by
    rw [show k+(n-k) = n by omega]; exact hSteps)
  obtain rfl : d' = d := steps_unique (steps_append A hd') hd
  obtain ⟨d₁,hs,-⟩ : ∃ d₁, step P d' = .inl d₁ ∧ Steps P (n-k-1) d₁ c' := by
    rw [show n-k = (n-k-1)+1 by omega] at hRest
    exact hRest
  have hPC : d'.pc < P.length := by
    by_contra! hn
    have hNone := List.getElem?_eq_none (l := P) (i := d'.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hNone] at hs
  have hGet : (P ++ A).getD d'.pc .reject = P.getD d'.pc .reject := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hPC]
  exact h k d' hk hd' i j (hGet ▸ hij)


private theorem exec_end_reject {w : ℕ} (P : List EndStatement.Instr) (m : ℤ → BitVec w) :
    EndStatement.exec P 1 P.length m = some (false,m) := by
  simp [EndStatement.exec,List.getD_eq_getElem?_getD]

private theorem exec_end_accept {w : ℕ} (P : List EndStatement.Instr) (m : ℤ → BitVec w) :
    EndStatement.exec (P ++ [.accept]) 1 P.length m = some (true,m) := by
  simp [EndStatement.exec,List.getD_eq_getElem?_getD]

/-- **Bridge.** A segment lemma in the usual continuation form (for every `after` and `t`)
gives an exact run of the segment, ending at its end with the lemma's memory. Use it with
`steps_append` to place the run inside a larger program. -/
theorem steps_of_segment {w : ℕ} {before seg : List EndStatement.Instr} {F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop}
    (h : ∀ (after : List EndStatement.Instr) (t : ℕ), ∃ next,
      EndStatement.exec (before ++ seg ++ after) (t+F) before.length m =
        EndStatement.exec (before ++ seg ++ after) t (before.length+seg.length) next ∧ Q next) :
    ∃ next, Steps (before ++ seg) F ⟨before.length,m⟩ ⟨before.length+seg.length,next⟩ ∧ Q next := by
  set P := before ++ seg with hP
  have hLen : P.length = before.length+seg.length := by simp [hP]
  obtain ⟨next,h1,hQ⟩ := h [] 1
  obtain ⟨next0,h0,-⟩ := h [] 0
  obtain ⟨next',h2,-⟩ := h [.accept] 1
  simp only [List.append_nil] at h1 h0
  rw [← hLen,exec_end_reject] at h1
  rw [← hLen] at h0
  rw [← hLen,exec_end_accept] at h2
  have h0' : EndStatement.exec P F (⟨before.length,m⟩ : Cfg w).pc (⟨before.length,m⟩ : Cfg w).mem =
      none := by
    show EndStatement.exec P F before.length m = none
    rw [show F = 0+F by omega,h0]
    rfl
  have h1' : EndStatement.exec P (F+1) (⟨before.length,m⟩ : Cfg w).pc
      (⟨before.length,m⟩ : Cfg w).mem = some (false,next) := by
    show EndStatement.exec P (F+1) before.length m = _
    rw [show F+1 = 1+F by omega,h1]
  obtain ⟨c',hSteps,hv,hm⟩ := steps_of_exec_exact F _ h1' h0'
  have hSteps' := steps_append [.accept] hSteps
  have hReject : P.getD c'.pc .reject = .reject := by
    unfold step at hv
    cases he : P.getD c'.pc .reject <;> rw [he] at hv <;> cases hv
  have hpc : c'.pc = P.length := by
    by_contra hne
    have hGet : (P ++ [EndStatement.Instr.accept]).getD c'.pc .reject = .reject := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt] using hReject
      · have hNone : (P ++ [EndStatement.Instr.accept])[c'.pc]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [List.getD_eq_getElem?_getD,hNone]
    have hv' : step (P ++ [.accept]) c' = .inr false := step_reject hGet
    have hx := exec_of_steps hSteps' hv'
    rw [show (⟨before.length,m⟩ : Cfg w).pc = before.length from rfl,
      show (⟨before.length,m⟩ : Cfg w).mem = m from rfl,show F+1 = 1+F by omega,h2] at hx
    cases hx
  obtain ⟨pc,mem⟩ := c'
  simp only at hm hpc
  subst hm hpc
  exact ⟨mem,hLen ▸ hSteps,hQ⟩

/-! ## Static facts about `h2Raw` -/

theorem h2Raw_literals :
    ∀ ins ∈ h2Raw, ∀ a ∈ oracleWordLiteralAddresses ins, 0 ≤ a ∧ a < 128 := by
  have hCheck : (h2Raw.all fun ins => (oracleWordLiteralAddresses ins).all fun a =>
      decide (0 ≤ a ∧ a < 128)) = true := by decide +kernel
  intro ins hi a ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hCheck ins hi) a ha)

private def isVerdict : EndStatement.Instr → Bool
  | .accept | .reject => true
  | _ => false

theorem h2Raw_noVerdict : ∀ ins ∈ h2Raw, isVerdict ins = false := by
  have hCheck : (h2Raw.all fun ins => !isVerdict ins) = true := by decide +kernel
  intro ins hi
  simpa using List.all_eq_true.mp hCheck ins hi

private theorem h2Raw_verdict_pc {w : ℕ} {c : Cfg w} {v : Bool} (h : step h2Raw c = .inr v) :
    h2Raw.length ≤ c.pc := by
  by_contra! hPC
  have hMem : h2Raw.getD c.pc .reject ∈ h2Raw := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
    exact List.getElem_mem _
  have hv := h2Raw_noVerdict _ hMem
  unfold step at h
  cases he : h2Raw.getD c.pc .reject <;> rw [he] at h hv <;> cases h <;> cases hv

/-! ## The run -/

/-- The run of `h2Raw` as an exact `Steps` run, with the tracked accumulation. -/
theorem h2Raw_run {w : ℕ} (hw : 0 < w)
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total : ℕ) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked) (m : ℤ → BitVec w)
    (hb : m h2BaseCell = BitVec.ofInt w base) (hc : m h2CountCell = BitVec.ofInt w total)
    (hPrep : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ))) :
    ∃ last : ℤ → BitVec w,
      Steps h2Raw (7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
        ⟨0,m⟩ ⟨h2Raw.length,last⟩ ∧
      ∀ z ∈ tracked, last z = m z+BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z) := by
  set N := 7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) with hN
  have hBase : h2BaseCell < 77 ∨ 80 < h2BaseCell := Or.inr (by simp [h2BaseCell])
  have hCount : h2CountCell < 77 ∨ 80 < h2CountCell := Or.inr (by simp [h2CountCell])
  obtain ⟨next,hRun,-,hTracked,-⟩ := selectorTileScheduledDispatch_fromCells jobs base total 1 tracked
    layout [] [] m h2BaseCell h2CountCell hw hBase hCount hb hc hPrep
  obtain ⟨next0,hRun0,-⟩ := selectorTileScheduledDispatch_fromCells jobs base total 0 tracked
    layout [] [] m h2BaseCell h2CountCell hw hBase hCount hb hc hPrep
  simp only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add] at hRun hRun0
  change EndStatement.exec h2Raw (1+7+_) 0 m = EndStatement.exec h2Raw 1 1083 next at hRun
  change EndStatement.exec h2Raw (7+_) 0 m = EndStatement.exec h2Raw 0 1083 next0 at hRun0
  have hEnd : EndStatement.exec h2Raw 1 1083 next = some (false,next) := by
    have hNone : h2Raw[1083]? = none := List.getElem?_eq_none (by simp [h2Raw_length])
    simp [EndStatement.exec,List.getD_eq_getElem?_getD,hNone]
  have hExec : EndStatement.exec h2Raw (N+1) (⟨0,m⟩ : Cfg w).pc (⟨0,m⟩ : Cfg w).mem =
      some (false,next) := by
    have hEq : N+1 = 1+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) := by omega
    show EndStatement.exec h2Raw (N+1) 0 m = _
    rw [hEq]
    exact hRun.trans hEnd
  have hExec0 : EndStatement.exec h2Raw N (⟨0,m⟩ : Cfg w).pc (⟨0,m⟩ : Cfg w).mem = none := by
    show EndStatement.exec h2Raw (7+_) 0 m = none
    rw [hRun0]
    rfl
  obtain ⟨c',hSteps,hv,hm⟩ := steps_of_exec_exact N ⟨0,m⟩ hExec hExec0
  have hLe := steps_pc_le frontierH2_C2_jumps (by simp) hSteps
  have hGe := h2Raw_verdict_pc hv
  obtain ⟨pc,mem⟩ := c'
  simp only at hm hLe hGe
  subst hm
  exact ⟨mem,hSteps.cast_pos (le_antisymm hLe hGe),hTracked⟩

set_option linter.unusedVariables false in
/-- (C2L) Every `load` executed by the run of `h2Raw` reads a cell of `h2Footprint` or a cell
written earlier in the run. This is the whole dynamic read obligation of C2: all other raw
operands are literal cells in `[0,128)` (`h2Raw_literals`). `OracleWordLoadsCovered.of_fixed`
reduces it to a fixed set. -/
def frontierH2_C2L_loads.stmt {w : ℕ} (hw : 0 < w)
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total : ℕ) (tracked : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked) (m last : ℤ → BitVec w)
    (hb : m h2BaseCell = BitVec.ofInt w base) (hc : m h2CountCell = BitVec.ofInt w total)
    (hPrep : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hSteps : Steps h2Raw
      (7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
      ⟨0,m⟩ ⟨h2Raw.length,last⟩) (_ :
    OracleWordLoadsCovered h2Raw
      (7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
      ⟨0,m⟩ (h2Footprint jobs total base tracked)) :
    Prop := True

/-! ## C2 -/

theorem frontierH2_C2_of_loads (hC2L : stub_pi% @frontierH2_C2L_loads.stmt) :
    stub_pi% @frontierH2_C2_dispatchTrace.stmt := by
  intro w hw jobs base total tracked init layout m hb hc hPrep hInit
  obtain ⟨last,hSteps,hTracked⟩ := h2Raw_run hw jobs base total tracked layout m hb hc hPrep
  have hLoads := hC2L hw jobs base total tracked layout m last hb hc hPrep hSteps
  have hCtl : {z : ℤ | 0 ≤ z ∧ z < 128} ⊆ h2Footprint jobs total base tracked :=
    fun z hz => Or.inl (Or.inl (Or.inl hz))
  obtain ⟨final,hTrace,hSub⟩ := OracleWordInitializationTrace.of_loads
    (L := {z : ℤ | 0 ≤ z ∧ z < 128}) h2Raw_literals _ _ _ init
    (hCtl.trans hInit) hInit hLoads
  exact ⟨_,last,final,le_rfl,hSteps,hTrace,hSub,hTracked⟩


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2L sub-skeleton: load footprint of the tile dispatcher `h2Raw`

All other raw reads are literal cells in `[0,128)`.

The obligation is split along the existing raw proofs. Each **coverage statement** `H2C2L*`
below copies the hypotheses of one existing continuation lemma. It concludes `OracleWordLoadsIn`
for that lemma's code segment, fuel and a stated read region, for every `before`/`after`:

| statement          | segment (lemma it mirrors)                                                   |
|--------------------|------------------------------------------------------------------------------|
| `H2C2LRelay`       | `selectorTileDispatchRelay` (`selectorTileDispatchRelay_continue`)           |
| `H2C2LGather`      | `selectorTilePrepareAndGather` (`selectorTilePrepareAndGather_continue`)     |
| `H2C2LEval`        | `selectorTransformEvaluator` (`selectorTransformEvaluator_footprint_frame`)  |
| `H2C2LTransform`   | `selectorTransformFromDescriptor` (`SelectorTilePhase.run`)                  |
| `H2C2LPointwise`   | `selectorPointwiseFromDescriptor` (`selectorPointwiseFromDescriptor_continue`)|
| `H2C2LCore`        | `selectorRectangularTileCore` (`selectorRectangularTileCore_continue`)       |
| `H2C2LBatchRead`   | `selectorTileBatchRead` (`SelectorTileBatch.continue`)                       |
| `H2C2LScatter`     | `selectorMailboxScatter` (`selectorMailboxScatter_continue`)                 |
| `H2C2LKernel`      | `selectorTileRuntimeBatchScatter` (`SelectorTileScheduledJob.runRelayed`)    |
| `H2C2LDispatch`    | all of `h2Raw` (`selectorTileScheduledDispatch_fromCells`)                   |

* leaves: `frontierH2_C2L_relay`, `_gather`, `_eval`, `_pointwise`, `_batchRead`, `_scatter`;
* glue: `frontierH2_C2L_transform` (Eval → Transform), `_core` (Transform, Pointwise → Core),
  `_kernel` (Relay, Gather, Core, BatchRead, Scatter → Kernel), `_dispatch` (Kernel → Dispatch).

`frontierH2_C2L_loads_done` and `frontierH2_C2_dispatchTrace_final` are proved from these.

`steps_append` moves it into a larger program.
`OracleWordLoadsIn.trans/.mono/.append/.of_append` compose coverage. Glue proofs replay the
existing composition proofs on exact runs, using these.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-! ## Regions -/

/-- Control cells. Every literal operand of `h2Raw` lies here. -/
def h2Low : Set ℤ := {z | 0 ≤ z ∧ z < 128}

/-- Cells a transform evaluator may read: inputs, coefficients, work area, depth tables,
stack and record stream, zero and temporary cells. -/
def h2EvalRegion {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (fp : SelectorTransformFootprint c) :
    Set ℤ :=
  Set.Ico (fp.inputLo : ℤ) fp.inputHi ∪
  {z | ∃ (i : Fin a) (j : Fin b), z = c.coefficient+i.val*b+j.val} ∪
  Set.Ico (fp.workLo : ℤ) fp.workHi ∪
  Set.Ico c.power (c.offset+c.depth) ∪
  Set.Ico c.stack (c.records+6*(1+2*(b : ℤ))*(SelectorBuildTask.visitFuel a b c.depth)) ∪
  {c.zero,c.temp}

/-- A transform phase: its 14-word descriptor and its evaluator region. -/
def h2PhaseRegion {w a b : ℕ} {c : SelectorGeneratorConfig w a b} (p : SelectorTilePhase c) : Set ℤ :=
  Set.Ico (p.descriptor : ℤ) (p.descriptor+14) ∪ h2EvalRegion c p.footprint

/-- The pointwise pass: descriptor and its three arrays. -/
def h2PointwiseRegion (desc l r out : ℤ) (n : ℕ) : Set ℤ :=
  Set.Ico desc (desc+6) ∪ Set.Ico l (l+n) ∪ Set.Ico r (r+n) ∪ Set.Ico out (out+n)

/-- The batch reader: state block, request/result arrays, sources, division table. -/
def h2BatchRegion {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d) : Set ℤ :=
  Set.Ico b.state (b.state+12) ∪ Set.Ico b.requests (b.requests+b.count) ∪
  Set.Ico b.results (b.results+b.count) ∪ {z | ∃ j < b.count, z = b.source j} ∪
  Set.Ico d.table (d.table+d.bits)

/-- The mailbox scatter: descriptor, ids, values and targets. -/
def h2ScatterRegion (desc ids values base : ℤ) (count : ℕ) (request : ℕ → ℤ) : Set ℤ :=
  Set.Ico desc (desc+6) ∪ Set.Ico ids (ids+count) ∪ Set.Ico values (values+count) ∪
  {z | ∃ j < count, z = base+request j}

/-- One job's part of `h2Footprint` (the same clause), plus the control cells. -/
def h2JobRegion {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℤ) : Set ℤ :=
  h2Low ∪ {z | J.ReadCell row z ∨
    ((J.p.start : ℤ) ≤ z ∧ z ≤ J.p.endAddress) ∨
    (J.b.state ≤ z ∧ z < J.b.results+J.b.count) ∨
    (J.d.table ≤ z ∧ z < J.d.table+J.d.bits) ∨
    (∃ i < J.b.count, z = J.b.source i ∨ z = J.scatter.base+J.request i)}

/-! ## Coverage statements -/

/-- Leaf: the metadata relay (26 straight-line instructions). -/
def H2C2LRelay : Prop :=
  ∀ {w : ℕ} (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (p : ℤ),
    0 < w → 55 ≤ p → p+36 < (2 : ℤ)^(w-1) → m 20 = BitVec.ofInt w p →
    OracleWordLoadsIn (before ++ selectorTileDispatchRelay ++ after) (h2Low ∪ Set.Icc p (p+36)) 26
      ⟨before.length,m⟩

/-- Leaf: batch setup and the gather loop. -/
def H2C2LGather : Prop :=
  ∀ {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ), b.state = 65 →
    SelectorTileBatchMailbox b ids offsets tile m →
    20 ≤ ids → ids+b.count < (2 : ℤ)^(w-1) →
    (ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids) →
    (∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j)) →
    (∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j)) →
    (∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j)) →
    (∀ j < b.count, ids+j < 65 ∨ (77 : ℤ) ≤ ids+j) →
    (∀ j < b.count, offsets+request j < 65 ∨ (77 : ℤ) ≤ offsets+request j) →
    (∀ j < b.count, b.source j = tile+offset j) →
    OracleWordLoadsIn (before ++ selectorTilePrepareAndGather before.length ++ after)
      (h2Low ∪ {z | ∃ j < b.count, z = ids+j ∨ z = offsets+request j}) ((10*b.count+2)+20)
      ⟨before.length,m⟩

/-- Leaf: the transform evaluator (depth-table init, generator, evaluator; 265 instructions).
Its owner may split it further along `selectorTransformInit`/`selectorPreparedEvaluator`. -/
def H2C2LEval : Prop :=
  ∀ {w a b : ℕ} (c : SelectorGeneratorConfig w a b), SelectorDepthTableLayout c →
    ∀ (fp : SelectorTransformFootprint c) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride : ℕ) (input : ℕ → ℤ),
    SelectorInitArguments c m base inputBase inputStride →
    c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1) →
    (46 ≤ c.zero ∧ c.zero < c.power) →
    (fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi) →
    (fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi) →
    (∀ i, fp.readable i → m i = BitVec.ofInt w (input i)) →
    (∀ i : Fin a, ∀ j : Fin b, m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) →
    OracleWordLoadsIn (before ++ selectorTransformEvaluator before.length ++ after)
      (h2Low ∪ h2EvalRegion c fp) (selectorTransformFuel c weight base inputBase inputStride)
      ⟨before.length,m⟩

/-- Glue level: one transform phase (descriptor loader + evaluator). -/
def H2C2LTransform : Prop :=
  ∀ {w a b : ℕ} {c : SelectorGeneratorConfig w a b} (p : SelectorTilePhase c)
    (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w), p.StaticReady weight m → p.InputReady input m →
    OracleWordLoadsIn (before ++ selectorTransformFromDescriptor before.length p.pointer ++ after)
      (h2Low ∪ h2PhaseRegion p) (p.fuel weight) ⟨before.length,m⟩

/-- Leaf: the pointwise product pass (18 instructions, one loop). -/
def H2C2LPointwise : Prop :=
  ∀ {w : ℕ} (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (descriptor l r out : ℤ) (n : ℕ), 0 < w → 8 ≤ descriptor →
    m descriptor = BitVec.ofInt w l → m (descriptor+1) = BitVec.ofInt w r →
    m (descriptor+2) = BitVec.ofInt w out → m (descriptor+3) = BitVec.ofInt w (-(n : ℤ)) →
    m (descriptor+4) = 1 → (m (descriptor+5)).toInt < 0 →
    8 ≤ l → 8 ≤ r → 8 ≤ out →
    l+n < (2 : ℤ)^(w-1) → r+n < (2 : ℤ)^(w-1) → out+n < (2 : ℤ)^(w-1) →
    (l+n ≤ out ∨ out+n ≤ l) → (r+n ≤ out ∨ out+n ≤ r) →
    OracleWordLoadsIn (before ++ selectorPointwiseFromDescriptor before.length descriptor ++ after)
      (h2Low ∪ h2PointwiseRegion descriptor l r out n) (10*n+9) ⟨before.length,m⟩

/-- Glue level: the rectangular tile core (three transforms around the pointwise pass). The
hypotheses are those of `selectorRectangularTileCore_continue`. -/
def H2C2LCore : Prop :=
  ∀ {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR inputO : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (prodDesc : ℤ) (leftOut rightOut prodOut prodLen : ℕ),
    pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m →
    pL.InputReady inputL m →
    (∀ mL, (∀ x, pL.Protected x → mL x = m x) →
      pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) mL ∧ pR.InputReady inputR mL) →
    (∀ mL mR,
      pL.OutputReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) inputL mL →
      (∀ x, pL.Protected x → mL x = m x) →
      pR.OutputReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) inputR mR →
      (∀ x, pR.Protected x → mR x = mL x) →
      SelectorTileProductReady mR prodDesc leftOut rightOut prodOut prodLen ∧
      (∀ i < prodLen, mR ((leftOut : ℤ)+i)*mR ((rightOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) ∧
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR) →
    (∀ mR mP,
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR →
      (∀ i : ℕ, i < prodLen → mP ((prodOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) →
      (∀ x : ℤ, 8 ≤ x → (x < prodOut ∨ (prodOut : ℤ)+prodLen ≤ x) → mP x = mR x) →
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mP ∧ pO.InputReady inputO mP) →
    OracleWordLoadsIn
      (before ++ selectorRectangularTileCore before.length ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩ ++ after)
      (h2Low ∪ h2PhaseRegion pL ∪ h2PhaseRegion pR ∪ h2PhaseRegion pO ∪
        h2PointwiseRegion prodDesc leftOut rightOut prodOut prodLen)
      (pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) +
        pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) + (10*prodLen+9) +
        pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t))
      ⟨before.length,m⟩

/-- Leaf: the selected-output batch reader (52 instructions, one loop, division table). -/
def H2C2LBatchRead : Prop :=
  ∀ {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w), b.Ready m 0 →
    OracleWordLoadsIn (before ++ selectorTileBatchRead before.length b.state ++ after)
      (h2Low ∪ h2BatchRegion b) ((16*d.bits+31)*b.count+2) ⟨before.length,m⟩

/-- Leaf: the mailbox scatter (33 instructions, one loop). -/
def H2C2LScatter : Prop :=
  ∀ {w : ℕ} (before after : List EndStatement.Instr) (count : ℕ) (m : ℤ → BitVec w)
    (desc ids values base : ℤ) (request value : ℕ → ℤ),
    0 < w → (count : ℤ) ≤ 2^(w-1) → 46 ≤ ids → 46 ≤ values →
    ids+count < 2^(w-1) → values+count < 2^(w-1) →
    (∀ j < count, m (ids+j) = BitVec.ofInt w (request j)) →
    (∀ j < count, m (values+j) = BitVec.ofInt w (value j)) →
    (∀ j < count, 46 ≤ base+request j ∧ base+request j < 2^(w-1)) →
    (∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j)) →
    46 ≤ desc → desc+6 < (2 : ℤ)^(w-1) → (64 : ℤ) < 2^(w-1) →
    m 64 = BitVec.ofInt w (desc+6) →
    m desc = BitVec.ofInt w ids → m (desc+1) = BitVec.ofInt w values →
    m (desc+2) = BitVec.ofInt w base → m (desc+3) = BitVec.ofInt w (-(count : ℤ)) →
    m (desc+4) = BitVec.ofInt w (-1) → m (desc+5) = BitVec.ofInt w 1 →
    OracleWordLoadsIn (before ++ selectorMailboxScatter before.length ++ after)
      (h2Low ∪ h2ScatterRegion desc ids values base count request) (11*count+23) ⟨before.length,m⟩

/-- Glue level: one scheduled job after its row relay (hypotheses of `runRelayed`). -/
def H2C2LKernel : Prop :=
  ∀ {w : ℕ} (J : SelectorTileScheduledJob w) (before after : List EndStatement.Instr)
    (m ready : ℤ → BitVec w) (row : ℤ), J.Prepared m row → SelectorTileBatchRowReady m ready row →
    OracleWordLoadsIn (before ++ selectorTileRuntimeBatchScatter before.length ++ after)
      (h2JobRegion J row) J.fuel ⟨before.length,ready⟩

/-- Top level: the whole run of `h2Raw` (hypotheses of C2/C2L). -/
def H2C2LDispatch : Prop :=
  ∀ {w : ℕ}, 0 < w → ∀ (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total : ℕ)
    (tracked : Set ℤ), SelectorTileScheduledLayout jobs base total tracked →
    ∀ (m : ℤ → BitVec w), m h2BaseCell = BitVec.ofInt w base → m h2CountCell = BitVec.ofInt w total →
    (∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ))) →
    OracleWordLoadsIn h2Raw (h2Footprint jobs total base tracked)
      (7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel))
      ⟨0,m⟩

/-! ## Phase theorems -/

set_option linter.unusedVariables false in
/-- (C2L-relay, leaf, S) -/
def frontierH2_C2L_relay.stmt (_ : H2C2LRelay) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-gather, leaf, M) -/
def frontierH2_C2L_gather.stmt (_ : H2C2LGather) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-eval, leaf, XL) -/
def frontierH2_C2L_eval.stmt (_ : H2C2LEval) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-pointwise, leaf, S/M) -/
def frontierH2_C2L_pointwise.stmt (_ : H2C2LPointwise) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-batchRead, leaf, M) -/
def frontierH2_C2L_batchRead.stmt (_ : H2C2LBatchRead) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-scatter, leaf, M) -/
def frontierH2_C2L_scatter.stmt (_ : H2C2LScatter) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-transform, glue, M) Replays `SelectorTilePhase.run`: the 31-instruction descriptor
loader (loads from the descriptor) followed by the evaluator. -/
def frontierH2_C2L_transform.stmt (hE : H2C2LEval) (_ : H2C2LTransform) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C2L-core, glue, M) Replays `selectorRectangularTileCore_continue`. -/
def frontierH2_C2L_core.stmt (hT : H2C2LTransform) (hP : H2C2LPointwise) (_ : H2C2LCore) :
    Prop := True



/-! ## Assembly -/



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

set_option maxHeartbeats 1000000 in
theorem h2Width_main : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    h2WidthMax pars ≤ C*(h2Env pars+1) := by
  refine ⟨10^17,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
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
  set φ := h2Phase pars with hφdef
  let ε : ℝ := 1/10^14
  let A : ℝ := 2/ε+1
  have hA : 0 ≤ A := by positivity
  let ℓ := Nat.log 2 n
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- natural bound on the width factor
  have hc : ⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊ ≤ 11*h2Mid pars := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ h2Mid pars := by positivity
    linarith
  have hruns : 2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1 ≤
      25*(ℓ+1) := by omega
  have hW : h2WidthMax pars ≤ ((n+s-1)/s*(n*n))*(25*(ℓ+1)) :=
    Nat.mul_le_mul_left _ hruns
  have hQ : (((n+s-1)/s*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : ((ℓ : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 (by norm_num [ε])
  have hrows := savedHighSparseRowsExponent_le_read φ hφ
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hExp : (n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε ≤
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hnR
    simp only [ε,h2EnvSlack]; norm_num; linarith
  have hQ0 : (0 : ℝ) ≤ (((n+s-1)/s*(n*n) : ℕ) : ℝ) := by positivity
  have hR : (h2WidthMax pars : ℝ) ≤ 50*A*(h2Env pars : ℝ) := by
    have h1 : (h2WidthMax pars : ℝ) ≤ (((n+s-1)/s*(n*n) : ℕ) : ℝ)*(25*(((ℓ : ℕ) : ℝ)+1)) := by
      have := (Nat.cast_le (α := ℝ)).mpr hW
      push_cast at this ⊢; linarith
    have h2 : (((n+s-1)/s*(n*n) : ℕ) : ℝ)*(25*(((ℓ : ℕ) : ℝ)+1)) ≤
        (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(25*(A*(n : ℝ)^ε)) := by
      apply mul_le_mul hQ (by linarith) (by positivity) (by positivity)
    have h3 : (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(25*(A*(n : ℝ)^ε)) =
        50*A*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε) := by ring
    have h4 : 50*A*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*(n : ℝ)^ε) ≤
        50*A*(h2Env pars : ℝ) := mul_le_mul_of_nonneg_left (hExp.trans hEnv) (by positivity)
    exact h1.trans (h2.trans (h3.le.trans h4))
  have hA' : 50*A ≤ (10^17 : ℝ) := by norm_num [A,ε]
  have : (h2WidthMax pars : ℝ) ≤ (10^17 : ℕ)*((h2Env pars : ℝ)+1) := by
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    push_cast
    nlinarith
  exact_mod_cast this

theorem frontierH2C5B_widthEnv_done : stub_pi% @APSPResearch.Frontier.frontierH2C5B_widthEnv.stmt :=
  h2Width_main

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

set_option maxHeartbeats 1000000 in
theorem h2Q3CR_sortEnv : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    h2WidthMax pars*(Nat.log 2 (parN pars)+1)^2 ≤ C*(h2Env pars+1) := by
  refine ⟨10^45,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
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
  set φ := h2Phase pars with hφdef
  let ε : ℝ := 1/10^14
  let A : ℝ := 2/ε+1
  have hA : 0 ≤ A := by positivity
  let ℓ := Nat.log 2 n
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- natural bound on the width factor
  have hc : ⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊ ≤ 11*h2Mid pars := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ h2Mid pars := by positivity
    linarith
  have hruns : 2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1 ≤
      25*(ℓ+1) := by omega
  have hW : h2WidthMax pars ≤ ((n+s-1)/s*(n*n))*(25*(ℓ+1)) :=
    Nat.mul_le_mul_left _ hruns
  have hQ : (((n+s-1)/s*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : ((ℓ : ℕ) : ℝ)+1 ≤ A*(n : ℝ)^ε := c6_natLog_succ_le_rpow hn1 (by norm_num [ε])
  have hrows := savedHighSparseRowsExponent_le_read φ hφ
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hExp : (n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε)^3 ≤
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hnR
    simp only [ε,h2EnvSlack]; norm_num; linarith
  have hQ0 : (0 : ℝ) ≤ (((n+s-1)/s*(n*n) : ℕ) : ℝ) := by positivity
  have hℓ0 : (0 : ℝ) ≤ ((ℓ : ℕ) : ℝ)+1 := by positivity
  have hR : ((h2WidthMax pars*(ℓ+1)^2 : ℕ) : ℝ) ≤ 50*A^3*(h2Env pars : ℝ) := by
    have h1 : ((h2WidthMax pars*(ℓ+1)^2 : ℕ) : ℝ) ≤
        (((n+s-1)/s*(n*n) : ℕ) : ℝ)*(25*(((ℓ : ℕ) : ℝ)+1))*(((ℓ : ℕ) : ℝ)+1)^2 := by
      have := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_right ((ℓ+1)^2) hW)
      push_cast at this ⊢; linarith
    have h2 : (((n+s-1)/s*(n*n) : ℕ) : ℝ)*(25*(((ℓ : ℕ) : ℝ)+1))*(((ℓ : ℕ) : ℝ)+1)^2 ≤
        (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(25*(A*(n : ℝ)^ε))*(A*(n : ℝ)^ε)^2 := by
      have hn' : (0 : ℝ) ≤ A*(n : ℝ)^ε := by positivity
      apply mul_le_mul (mul_le_mul hQ (by linarith) (by positivity) (by positivity))
        (pow_le_pow_left₀ hℓ0 hL 2) (by positivity) (by positivity)
    have h3 : (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(25*(A*(n : ℝ)^ε))*(A*(n : ℝ)^ε)^2 =
        50*A^3*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε)^3) := by ring
    have h4 : 50*A^3*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε)^3) ≤
        50*A^3*(h2Env pars : ℝ) :=
      mul_le_mul_of_nonneg_left (hExp.trans hEnv) (by positivity)
    exact h1.trans (h2.trans (h3.le.trans h4))
  have hA' : 50*A^3 ≤ (10^45 : ℝ) := by norm_num [A,ε]
  have : ((h2WidthMax pars*(ℓ+1)^2 : ℕ) : ℝ) ≤ (10^45 : ℕ)*((h2Env pars : ℝ)+1) := by
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    push_cast at hR ⊢
    nlinarith [hR, hA', h0]
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- Width times sites is within the envelope (the order stage's clock). -/
theorem h2q3CR_orderEnv : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    (h2WidthMax pars+1)*(h2SitesMax pars+1) ≤ C*(h2Env pars+1) := by
  obtain ⟨C0,N0,h0⟩ := h2Q3CR_sortEnv
  refine ⟨26*C0+26,max N0 2,fun pars hReg => ?_⟩
  have hR0 : h2Regular N0 pars := ⟨le_trans (le_max_left _ _) hReg.1,hReg.2.1,hReg.2.2.1,hReg.2.2.2⟩
  have hW := h0 pars hR0
  have hReg' : h2Regular 2 pars := ⟨le_trans (le_max_right _ _) hReg.1,hReg.2.1,hReg.2.2.1,hReg.2.2.2⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg'
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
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
  set φ := h2Phase pars with hφdef
  let ε : ℝ := 1/10^14
  let A : ℝ := 2/ε+1
  have hA : 0 ≤ A := by positivity
  let ℓ := Nat.log 2 n
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- natural bound on the width factor
  have hc : ⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊ ≤ 11*h2Mid pars := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ h2Mid pars := by positivity
    linarith
  have hruns : 2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1 ≤
      25*(ℓ+1) := by omega
  have hSites : h2SitesMax pars ≤ 25*(ℓ+1) := by unfold h2SitesMax; omega
  have hℓn : ℓ+1 ≤ n := by
    have := Nat.lt_pow_self (by norm_num : 1 < 2) (n := ℓ)
    have h2 : ℓ < n := by
      have := Nat.log_lt_self 2 (show n ≠ 0 by omega)
      exact this
    omega
  have hEnv : n ≤ h2Env pars := by
    have h1 : n ≤ parN pars^2*(Nat.log 2 (parU pars+1)+1) := by
      have : n ≤ n^2 := by nlinarith
      exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact h1.trans (h2EnvU_le pars)
  have hWl : h2WidthMax pars ≤ h2WidthMax pars*(ℓ+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  calc (h2WidthMax pars+1)*(h2SitesMax pars+1) ≤ (h2WidthMax pars+1)*(25*(ℓ+1)+1) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 25*(h2WidthMax pars*(ℓ+1))+h2WidthMax pars+25*(ℓ+1)+1 := by ring
    _ ≤ 25*(h2WidthMax pars*(ℓ+1)^2)+h2WidthMax pars*(ℓ+1)^2+25*n+1 := by
        have : h2WidthMax pars*(ℓ+1) ≤ h2WidthMax pars*(ℓ+1)^2 :=
          Nat.mul_le_mul_left _ (by nlinarith)
        omega
    _ ≤ (26*C0+26)*(h2Env pars+1) := by nlinarith

set_option maxHeartbeats 1000000 in
/-- The incidence count of a regular instance is within the envelope. -/
theorem h2Q3CR_incEnv (M : H2MMenu) : ∃ C : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      (∑ z, (O.route z).card) ≤ C*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  refine ⟨⌈M.rowC⌉₊,fun x _ hp D O hReg hInv => ?_⟩
  have hI := (hInv hReg).2.2
  set pars := foldedScratchOracleTask.pars x with hpars
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  have hnx : parN pars = x.n := rfl
  set n := parN pars with hn
  set p := parP pars with hpdef
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have : (p : ℝ) ≤ 0 := by
      have := hpb
      rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hrate : M.rate ≤ savedHighSparseReadBudget+1/10^10 := M.hRate
  have hE1 : savedHighSparseIncidenceExponent φ M.rate ≤
      savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) := by
    unfold savedHighSparseIncidenceExponent
    nlinarith [mul_le_mul_of_nonneg_left hrate (add_nonneg hb hφ)]
  have hE2 : savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) ≤
      savedHighSparsePerTrialReadExponent φ := by
    have h1 := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
      savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at *
    nlinarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have h0 : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    have h2 : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ) ≤
        (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by unfold h2EnvSlack; norm_num)
    linarith
  have hP : (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate) ≤ (h2Env pars : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hnR (hE1.trans hE2)).trans hEnv
  have hC : M.rowC ≤ (⌈M.rowC⌉₊ : ℝ) := Nat.le_ceil _
  have hRC := M.hRowC
  have hX : ((∑ z, (O.route z).card : ℕ) : ℝ) ≤ (⌈M.rowC⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    refine hI.trans ?_
    have hpos : (0 : ℝ) ≤ (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate) := by positivity
    calc M.rowC*(n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate)
        ≤ (⌈M.rowC⌉₊ : ℝ)*(h2Env pars : ℝ) :=
          mul_le_mul hC hP hpos (by positivity)
      _ ≤ _ := by
          have : (0 : ℝ) ≤ (⌈M.rowC⌉₊ : ℝ) := by positivity
          nlinarith
  exact_mod_cast hX

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' cost: the regular-set envelope of the grouped dense work

The cost of the csr jobs is priced once per menu entry, as in
`selectorHighProductHostCoreFuel_le_slack`, but at the exact phase `φ = log_n p` (so `p = n^φ`
and the prime-pool loss `A = 1`):

* `h2q3cc_engine`: per entry, `cost ≤ C·(Us·Dm^(start+δ)+Ur·Dm^(read+δ))` with the inventories
  `Us = (Cs+1)·reqs·p·Dm^(σ-G)`, `Ur = reqs·Dm^σ` gives `cost ≤ C·(2(Cs+1)+128)·base`, where
  `base = n^(e_s(φ))+n^(e_r(φ))` (`h2q3ccBase`, `mixSlack_groupedCost_le`).
* `h2q3c_denseBase` / `h2q3c_denseEnv`: on the regular set,
  `Σ_g tiles_g·fuel_g ≤ K·base ≤ K·(env+1)` whenever every group of entry `π` has at most
  `⌈rows/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` tiles and `fuel_g ≤ F_π·Dm^δ·keys^W`
  (`selectorGroupedTileWork_le_of_cap`, then the engine).
* `h2q3cc_keysBase`: `Σ_g keys_g ≤ K·base`.
* `h2q3cc_incBase`: `Σ_z |route z| ≤ ⌈rowC⌉·base` (the incidence exponent at `rate ≤ reads+1e-10`
  is at most the read exponent).
* `h2q3cc_logEnv`: `(log₂ n+2)·base ≤ K·env`: the envelope's slack `n^(1/(4·10^12))` pays the
  logarithmic factors (word sizes, division-table bits).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The slack-free envelope `n^(e_s(φ))+n^(e_r(φ))`, `φ = log_n p`. -/
def h2q3ccBase (pars : List ℕ) : ℝ :=
  (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars))+
    (parN pars : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars))

theorem h2q3cc_base_nonneg (pars : List ℕ) : 0 ≤ h2q3ccBase pars := by
  unfold h2q3ccBase; positivity

/-- The facts of a regular instance: `2 ≤ n`, `2 ≤ p`, the block, `0 ≤ φ` and `p = n^φ`. -/
theorem h2q3cc_reg {N : ℕ} {x : OracleInst} [NeZero x.p]
    (hR : h2Regular N (foldedScratchOracleTask.pars x)) :
    2 ≤ x.n ∧ 2 ≤ x.p ∧ x.s = fullFoldWitnessBlock x.n ∧
      0 ≤ h2Phase (foldedScratchOracleTask.pars x) ∧
      (x.p : ℝ) = (x.n : ℝ)^(h2Phase (foldedScratchOracleTask.pars x)) := by
  obtain ⟨-,hs,hp2,hpb⟩ := hR
  have hnx : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hpx : parP (foldedScratchOracleTask.pars x) = x.p := rfl
  have hsx : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  rw [hnx] at hs hpb
  rw [hpx] at hp2 hpb
  rw [hsx] at hs
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ x.n := by
    by_contra h
    have h0 : x.n = 0 := by omega
    rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at hpb
    have : (2 : ℝ) ≤ x.p := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hpn : x.p ≤ x.n := by
    have h1 : (x.p : ℝ) ≤ x.n := hpb.trans (by
      calc (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (x.n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = x.n := Real.rpow_one _)
    exact_mod_cast h1
  have hn2 : 2 ≤ x.n := by omega
  have hn1R : (1 : ℝ) < x.n := by exact_mod_cast (show 1 < x.n by omega)
  refine ⟨hn2,hp2,hs,?_,?_⟩
  · unfold h2Phase
    rw [hnx,hpx]
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ x.p by omega))
  · unfold h2Phase
    rw [hnx,hpx,Real.rpow_logb (by linarith) hn1R.ne' (by exact_mod_cast (show 0 < x.p by omega))]

/-- `base ≤ env` on the regular set. -/
theorem h2q3cc_base_le_env {N : ℕ} {pars : List ℕ} (hR : h2Regular N pars) :
    h2q3ccBase pars ≤ (h2Env pars : ℝ) := by
  obtain ⟨-,-,hp2,hpb⟩ := hR
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ parN pars := by
    by_contra h
    have h0 : parN pars = 0 := by omega
    rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at hpb
    have : (2 : ℝ) ≤ parP pars := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ parN pars := by exact_mod_cast hn1
  refine le_trans ?_ ((Nat.le_ceil _).trans (h2Env_ceil_le pars))
  have hS : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
  unfold h2q3ccBase
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))

/-- `(log₂ n+2)·base ≤ K·env` on the regular set. -/
theorem h2q3cc_logEnv : ∃ K : ℕ, ∀ (N : ℕ) (pars : List ℕ), h2Regular N pars →
    ((Nat.log 2 (parN pars)+2 : ℕ) : ℝ)*h2q3ccBase pars ≤ K*(h2Env pars : ℝ) := by
  refine ⟨8*10^12+2,fun N pars hR => ?_⟩
  obtain ⟨-,-,hp2,hpb⟩ := hR
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ parN pars := by
    by_contra h
    have h0 : parN pars = 0 := by omega
    rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at hpb
    have : (2 : ℝ) ≤ parP pars := by exact_mod_cast hp2
    linarith
  set n := parN pars
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set δ := h2EnvSlack with hδ
  have hδpos : 0 < δ := by rw [hδ]; unfold h2EnvSlack; positivity
  -- `log₂ n ≤ ln n/ln 2 ≤ n^δ/(δ·ln 2) ≤ 2n^δ/δ`
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : ((Nat.log 2 n : ℕ) : ℝ)*Real.log 2 ≤ Real.log n := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have h' : ((2 : ℝ))^(Nat.log 2 n) ≤ n := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hLn : Real.log n ≤ (n : ℝ)^δ/δ := Real.log_le_rpow_div hn0.le hδpos
  have hnd : (1 : ℝ) ≤ (n : ℝ)^δ := Real.one_le_rpow hnR hδpos.le
  have hlog : ((Nat.log 2 n+2 : ℕ) : ℝ) ≤ (8*10^12+2 : ℝ)*(n : ℝ)^δ := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2*((n : ℝ)^δ/δ) := by
      have h0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : 2*((n : ℝ)^δ/δ) = 8*10^12*(n : ℝ)^δ := by
      rw [hδ]; unfold h2EnvSlack; field_simp; ring
    push_cast
    linarith
  have hB := h2q3cc_base_nonneg pars
  calc ((Nat.log 2 n+2 : ℕ) : ℝ)*h2q3ccBase pars
      ≤ ((8*10^12+2 : ℝ)*(n : ℝ)^δ)*h2q3ccBase pars := mul_le_mul_of_nonneg_right hlog hB
    _ = (8*10^12+2 : ℝ)*((n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+δ)+
          (n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+δ)) := by
        unfold h2q3ccBase
        rw [Real.rpow_add hn0,Real.rpow_add hn0]; ring
    _ ≤ (8*10^12+2 : ℝ)*(h2Env pars : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (Nat.le_ceil _).trans (h2Env_ceil_le pars)
    _ = _ := by push_cast; ring

/-- The incidence count is at most `⌈rowC⌉·n^(e_r(φ))`. -/
theorem h2q3cc_incBase (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) (hReg : h2Regular M.N (foldedScratchOracleTask.pars x))
    (hInv : H2MInventory M O) :
    ((∑ z, (O.route z).card : ℕ) : ℝ) ≤ (⌈M.rowC⌉₊ : ℝ)*h2q3ccBase (foldedScratchOracleTask.pars x) := by
  have hI := (hInv hReg).2.2
  obtain ⟨hn2,-,-,hφ,-⟩ := h2q3cc_reg hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  set φ := h2Phase pars with hφdef
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hrate : M.rate ≤ savedHighSparseReadBudget+1/10^10 := M.hRate
  have hE1 : savedHighSparseIncidenceExponent φ M.rate ≤
      savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) := by
    unfold savedHighSparseIncidenceExponent
    nlinarith [mul_le_mul_of_nonneg_left hrate (add_nonneg hb hφ)]
  have hE2 : savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) ≤
      savedHighSparsePerTrialReadExponent φ := by
    have h1 := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
      savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at *
    nlinarith
  have hP : (x.n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate) ≤ h2q3ccBase pars := by
    unfold h2q3ccBase
    rw [hnx]
    have := Real.rpow_le_rpow_of_exponent_le hnR (hE1.trans hE2)
    have h0 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent φ) := by positivity
    linarith
  have hC : M.rowC ≤ (⌈M.rowC⌉₊ : ℝ) := Nat.le_ceil _
  have hRC := M.hRowC
  refine hI.trans ?_
  exact mul_le_mul hC hP (by positivity) (by positivity)

/-- `reqs > 0` on the regular set. -/
theorem h2q3cc_reqs_pos {N : ℕ} {x : OracleInst} [NeZero x.p]
    (hR : h2Regular N (foldedScratchOracleTask.pars x)) :
    0 < walshNativeBlockCount x.n x.s*x.n*x.n := by
  obtain ⟨hn2,-,hs,-,-⟩ := h2q3cc_reg hR
  obtain ⟨-,-,hs1,hsn⟩ := fullFoldWitnessBlock_bounds (show 1 ≤ x.n by omega)
  rw [← hs] at hs1 hsn
  have hb : 1 ≤ walshNativeBlockCount x.n x.s := by
    unfold walshNativeBlockCount
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have : 0 < walshNativeBlockCount x.n x.s*x.n := Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_pos this (by omega)

/-- **The engine.** One menu entry's grouped cost, in the form of the grouped bound, fits
`C·(2(Cs+1)+128)·base` (`mixSlack_groupedCost_le` at `φ = log_n p`, `A = 1`). -/
theorem h2q3cc_engine (M : H2MMenu) (π : Fin M.entries.length) {x : OracleInst} [NeZero x.p]
    (hp : 0 < x.p) (hReg : h2Regular M.N (foldedScratchOracleTask.pars x)) (C cost : ℝ)
    (hC : 0 ≤ C) :
    let e := M.entries.get π
    let Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ)
    let reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
    cost ≤ C*(((e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain))*
        Dm^(M.U+e.base.B+e.base.Z*(e.base.W-e.base.b-1)+e.base.δ)+
      (reqs*Dm^e.σ)*Dm^(M.U+e.base.R+e.base.Z*(e.base.W-e.base.b-e.base.a)+e.base.δ)) →
    cost ≤ C*(2*(e.base.Cs+1)+128)*h2q3ccBase (foldedScratchOracleTask.pars x) := by
  intro e Dm reqs hcost
  have he : e ∈ M.entries := List.get_mem _ _
  have hU : e.base.U = M.U := M.hU e he
  obtain ⟨hn2,hp2,hs,hφ,hpφ⟩ := h2q3cc_reg hReg
  have hreqs : 0 < reqs := by
    have := h2q3cc_reqs_pos hReg
    show (0 : ℝ) < ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
    exact_mod_cast this
  have hDm : 0 < Dm := by positivity
  have hCs := e.base.hCs
  have hUs : 0 < (e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by
    have : (0 : ℝ) < x.p := by exact_mod_cast hp
    positivity
  have hσ := e.hσ
  have hcap := e.hcap
  have h := mixSlack_groupedCost_le (cost := cost) hp 0 (h2Phase (foldedScratchOracleTask.pars x)) 1
    (M.U+e.base.B+e.base.Z*(e.base.W-e.base.b-1))
    (M.U+e.base.R+e.base.Z*(e.base.W-e.base.b-e.base.a)) e.base.δ e.σ e.σ (e.base.Cs+1)
    ((e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)) (reqs*Dm^e.σ) C
    (by omega) hs hφ le_rfl (by rw [one_mul]; exact hpφ.le) (by linarith) hC e.hσ.le e.hσ.le
    (by linarith) hUs (by rw [← hU]; exact e.base.hStartPos) (by rw [← hU]; exact e.base.hReadPos)
    (by rw [← hU]; exact e.base.hStart) (by rw [← hU]; exact e.base.hRead) le_rfl le_rfl hcost
  have hnx : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  refine h.trans ?_
  unfold h2q3ccBase
  rw [hnx]
  have h1 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent
    (h2Phase (foldedScratchOracleTask.pars x))) := by positivity
  have h2 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighSparsePerTrialReadExponent
    (h2Phase (foldedScratchOracleTask.pars x))) := by positivity
  have h3 : 0 ≤ C*(e.base.Cs+1) := by positivity
  nlinarith

theorem h2q3cc_rpow_comb {D : ℝ} (hD : 0 < D) (δ U B Z w : ℝ) :
    D^δ*D^U*(D^B*(D^Z)^w) = D^(U+B+Z*w+δ) := by
  rw [← Real.rpow_mul hD.le, Real.rpow_add hD, Real.rpow_add hD, Real.rpow_add hD]; ring

/-- Per entry: the grouped work of the groups of entry `π`. -/
theorem h2q3cc_entryWork (M : H2MMenu) (π : Fin M.entries.length) (Fπ : ℝ) (hF : 0 ≤ Fπ)
    {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) {D : H2ADict x hp} (O : H2MOwner D)
    (tiles fuel : Fin O.groups → ℕ)
    (hReg : h2Regular M.N (foldedScratchOracleTask.pars x)) (hInv : H2MInventory M O)
    (hT : ∀ g, O.entry g = π.val →
      tiles g ≤ (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.a⌋₊)*
        (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.b⌋₊) ∧
      (fuel g : ℝ) ≤ Fπ*((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get π).base.δ*
        (O.keys g : ℝ)^(M.entries.get π).base.W) :
    (∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), ((tiles g*fuel g : ℕ) : ℝ)) ≤
      8*Fπ*(2*((M.entries.get π).base.Cs+1)+128)*h2q3ccBase (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hEnt,-⟩ := hInv hReg
  obtain ⟨hk,hsk,hsr,hZb,hcU⟩ := hEnt π
  set e := M.entries.get π with he
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  set S := Finset.univ.filter (fun g => O.entry g = π.val) with hS
  have hDm0 : 0 < Dm := by positivity
  have hC : 0 ≤ Fπ*Dm^e.base.δ := by positivity
  have hW := selectorGroupedTileWork_le_of_cap S O.rows O.keys fuel D.cols e.base.a e.base.b e.base.W
    (Fπ*Dm^e.base.δ) (Dm^e.base.Z)
    (e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B)
    (reqs*Dm^e.σ*Dm^e.base.R) e.base.ha e.base.hb hC (by positivity) e.base.hs e.base.hr
    (fun g hg => (hk g (Finset.mem_filter.1 hg).2).1)
    (fun g hg => (hk g (Finset.mem_filter.1 hg).2).2)
    (by rw [← Real.rpow_mul hDm0.le]; exact hZb)
    (fun g hg => (hT g (Finset.mem_filter.1 hg).2).2) hsk hsr
  have hL : (∑ g ∈ S, ((tiles g*fuel g : ℕ) : ℝ)) ≤
      ∑ g ∈ S, (((O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^e.base.a⌋₊)*
        (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^e.base.b⌋₊)*fuel g : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun g hg => ?_
    exact_mod_cast Nat.mul_le_mul_right _ (hT g (Finset.mem_filter.1 hg).2).1
  refine (hL.trans hW).trans ?_
  have hEng := h2q3cc_engine M π hp hReg (8*Fπ)
    (8*(Fπ*Dm^e.base.δ)*(D.cols : ℝ)*
      ((e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B)*
        (Dm^e.base.Z)^(e.base.W-e.base.b-1)+
      (reqs*Dm^e.σ*Dm^e.base.R)*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a))) (by positivity)
  refine (hEng ?_).trans (le_of_eq (by ring))
  have hCs := e.base.hCs
  have hX : e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) ≤
      (e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by
    have : 0 ≤ reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by positivity
    nlinarith
  have e1 := h2q3cc_rpow_comb hDm0 e.base.δ M.U e.base.B e.base.Z (e.base.W-e.base.b-1)
  have e2 := h2q3cc_rpow_comb hDm0 e.base.δ M.U e.base.R e.base.Z (e.base.W-e.base.b-e.base.a)
  have hY1 : 0 ≤ Dm^e.base.B*(Dm^e.base.Z)^(e.base.W-e.base.b-1) := by positivity
  have hY2 : 0 ≤ Dm^e.base.R*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a) := by positivity
  have hX2 : 0 ≤ reqs*Dm^e.σ := by positivity
  have hX1 : 0 ≤ e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by positivity
  calc 8*(Fπ*Dm^e.base.δ)*(D.cols : ℝ)*
        ((e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B)*
          (Dm^e.base.Z)^(e.base.W-e.base.b-1)+
        (reqs*Dm^e.σ*Dm^e.base.R)*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a))
      = 8*(Fπ*Dm^e.base.δ)*(D.cols : ℝ)*
        ((e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain))*
          (Dm^e.base.B*(Dm^e.base.Z)^(e.base.W-e.base.b-1))+
        (reqs*Dm^e.σ)*(Dm^e.base.R*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a))) := by ring
    _ ≤ 8*(Fπ*Dm^e.base.δ)*Dm^M.U*
        (((e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain))*
          (Dm^e.base.B*(Dm^e.base.Z)^(e.base.W-e.base.b-1))+
        (reqs*Dm^e.σ)*(Dm^e.base.R*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcU (by positivity)) _ (by positivity)
          (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right hX hY1) le_rfl
    _ = 8*Fπ*(((e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain))*
          (Dm^e.base.δ*Dm^M.U*(Dm^e.base.B*(Dm^e.base.Z)^(e.base.W-e.base.b-1)))+
        (reqs*Dm^e.σ)*(Dm^e.base.δ*Dm^M.U*(Dm^e.base.R*(Dm^e.base.Z)^(e.base.W-e.base.b-e.base.a)))) := by
        ring
    _ = _ := by rw [e1,e2]

/-- **The dense envelope (base form).** On the regular set, if every group of entry `π` has at
most `⌈rows/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` tiles and fuel at most `F π·Dm^δ·keys^W`, then
`Σ_g tiles·fuel ≤ K·base`. -/
theorem h2q3c_denseBase (M : H2MMenu) (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (tiles fuel : Fin O.groups → ℕ),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      (∀ g (π : Fin M.entries.length), O.entry g = π.val →
        tiles g ≤ (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.a⌋₊)*
          (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.b⌋₊) ∧
        (fuel g : ℝ) ≤ F π.val*((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get π).base.δ*
          (O.keys g : ℝ)^(M.entries.get π).base.W) →
      ((∑ g, tiles g*fuel g : ℕ) : ℝ) ≤ K*h2q3ccBase (foldedScratchOracleTask.pars x) := by
  refine ⟨∑ π : Fin M.entries.length, 8*F π.val*(2*((M.entries.get π).base.Cs+1)+128),
    Finset.sum_nonneg fun π _ => by have := (M.entries.get π).base.hCs; have := hF π.val; positivity,
    fun x _ hp D O tiles fuel hReg hInv hT => ?_⟩
  obtain ⟨hvalid,-,-⟩ := hInv hReg
  let f : Fin O.groups → Fin M.entries.length := fun g => ⟨O.entry g,hvalid g⟩
  rw [Nat.cast_sum, ← Finset.sum_fiberwise Finset.univ f, Finset.sum_mul]
  refine Finset.sum_le_sum fun π _ => ?_
  have hS : Finset.univ.filter (fun g => f g = π) = Finset.univ.filter (fun g => O.entry g = π.val) :=
    Finset.filter_congr fun g _ => Fin.ext_iff
  rw [hS]
  exact h2q3cc_entryWork M π (F π.val) (hF _) hp O tiles fuel hReg hInv (fun g hg => hT g π hg)

/-- **The dense envelope.** `h2q3c_denseBase` in the clock form `K·(env+1)`. -/
theorem h2q3c_denseEnv (M : H2MMenu) (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (tiles fuel : Fin O.groups → ℕ),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      (∀ g (π : Fin M.entries.length), O.entry g = π.val →
        tiles g ≤ (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.a⌋₊)*
          (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.b⌋₊) ∧
        (fuel g : ℝ) ≤ F π.val*((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get π).base.δ*
          (O.keys g : ℝ)^(M.entries.get π).base.W) →
      ∑ g, tiles g*fuel g ≤ K*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  obtain ⟨K,hK,h⟩ := h2q3c_denseBase M F hF
  refine ⟨⌈K⌉₊,fun x _ hp D O tiles fuel hReg hInv hT => ?_⟩
  have h1 := h x hp D O tiles fuel hReg hInv hT
  have h2 := h2q3cc_base_le_env hReg
  have h3 := h2q3cc_base_nonneg (foldedScratchOracleTask.pars x)
  have hc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil _
  have : ((∑ g, tiles g*fuel g : ℕ) : ℝ) ≤
      (⌈K⌉₊ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
    calc _ ≤ K*h2q3ccBase (foldedScratchOracleTask.pars x) := h1
      _ ≤ (⌈K⌉₊ : ℝ)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := mul_le_mul hc h2 h3 (by positivity)
      _ ≤ _ := by nlinarith [(by positivity : (0 : ℝ) ≤ (⌈K⌉₊ : ℝ))]
  exact_mod_cast this

/-- The key inventory: `Σ_g keys_g ≤ K·base` (each entry's `Σ keys ≤ Us·Dm^B` and
`B ≤ U+B+Z(W-b-1)+δ`). -/
theorem h2q3cc_keysBase (M : H2MMenu) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      ((∑ g, O.keys g : ℕ) : ℝ) ≤ K*h2q3ccBase (foldedScratchOracleTask.pars x) := by
  refine ⟨∑ π : Fin M.entries.length, (2*((M.entries.get π).base.Cs+1)+128),
    Finset.sum_nonneg fun π _ => by have := (M.entries.get π).base.hCs; positivity,
    fun x _ hp D O hReg hInv => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  let f : Fin O.groups → Fin M.entries.length := fun g => ⟨O.entry g,hvalid g⟩
  rw [Nat.cast_sum, ← Finset.sum_fiberwise Finset.univ f, Finset.sum_mul]
  refine Finset.sum_le_sum fun π _ => ?_
  have hS : Finset.univ.filter (fun g => f g = π) = Finset.univ.filter (fun g => O.entry g = π.val) :=
    Finset.filter_congr fun g _ => Fin.ext_iff
  rw [hS]
  obtain ⟨-,hsk,-,hZb,-⟩ := hEnt π
  set e := M.entries.get π with he
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  have hD1 : (1 : ℝ) ≤ Dm := one_le_pow₀ (by norm_num)
  have hDm0 : 0 < Dm := by positivity
  have hEng := h2q3cc_engine M π hp hReg 1
    (∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.keys g : ℝ)) zero_le_one
  refine (hEng ?_).trans (le_of_eq (by ring))
  have hCs := e.base.hCs
  have hZ := e.base.hZ
  have hb := e.base.hb
  have hZb' : 0 ≤ e.base.Z*e.base.b := mul_nonneg hZ hb
  have hU : 0 ≤ M.U := by
    have := M.hZb e (List.get_mem _ _); linarith
  have hexp : e.base.B ≤ M.U+e.base.B+e.base.Z*(e.base.W-e.base.b-1)+e.base.δ := by
    have := mul_nonneg hZ e.base.hs
    have := e.base.hδ
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hD1 hexp
  have hX : e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) ≤
      (e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by
    have : 0 ≤ reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain) := by positivity
    nlinarith
  have h2 : 0 ≤ (reqs*Dm^e.σ)*Dm^(M.U+e.base.R+e.base.Z*(e.base.W-e.base.b-e.base.a)+e.base.δ) := by
    positivity
  refine hsk.trans ?_
  calc e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B
      ≤ ((e.base.Cs+1)*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain))*
          Dm^(M.U+e.base.B+e.base.Z*(e.base.W-e.base.b-1)+e.base.δ) :=
        mul_le_mul hX hpow (by positivity) (by positivity)
    _ ≤ _ := by linarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: the row–key area

`h2Q3_rowKeyArea`: on the regular set of a menu, the row–key area `Σ_g rows g·keys g`, times
the sample-list factor and a power of `sites+1`, fits `K·(h2Env+1)`.

It pays the b2 selection stage (`frontierH2Q3N_select`). That stage tests every key slot of every
route record once per row, a distinct `(query, tag)`. It replaces the per-anchor enumeration:
`Σ_z |anchors z| = reqs·Dm^{0.5636}` does not fit the envelope. The same area bounds c1's `A`
panels.

**Proof route (no new exponent inequality).** Apply `h2q3c_denseBase` per group `g` of entry
`π`, with:
* `tiles g := (rows g ⌈/⌉ ⌊keys g^a⌋)·(cols ⌈/⌉ ⌊keys g^b⌋)`. This is at least
  `rows g / keys g^a` because `0 < cols`.
* `fuel g := ⌊F·Dm^δ·keys g^W⌋`.

Then `tiles·fuel ≥ rows·keys^{W−a}·F·Dm^δ/2 ≥ rows·keys·F·Dm^δ/2`.
* `W−a ≥ 1` since `W = matrixCurve a 1 b+ε` and `a+1 ≤ matrixCurve a 1 b` (`pair_le_matrixCurve`
  when `0 < a, b`; check the edge `a = 0` or `b = 0` separately).
* `δ = 1/10^11` is the menu's own per-entry fuel margin, so `h2EnvSlack` is not touched.

**How the `Dm^δ` margin is split.** `δ = 10^{-11}` divides as:
* the sample-list factor `Λ+1 ≤ Dm^{ε/8} ≤ Dm^{1.25·10^{-12}}` (with `ε ≤ 10^{-11}`), stated here
  with room to spare as `Dm^{2·10^{-12}}`;
* `(sites+1)^c ≤ C_c·Dm^{8·10^{-12}}`, since `sites = O(mid)` and `Dm = 4^mid`. This needs only a
  constant `C_c`, which goes into `F`.

The dense bound `h2q3c_denseBase` is slack-free (`h2q3ccBase`). Its `K·base ≤ K·h2Env` step
(`h2q3cc_base_le_env`) is the only use of the envelope slack. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (rowKeyArea, math M) The row–key area with the list factor and a `sites` power fits the
envelope on the regular set. -/
def h2Q3_rowKeyArea.stmt (M : H2MMenu) (c : ℕ) (_ : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O → 0 < D.cols →
      (∑ g, (O.rows g : ℝ)*O.keys g)*((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11))*
          ((h2QSites x hp : ℝ)+1)^c ≤
        K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1)) :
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
# `h2q3nsel_cost`: abstract arithmetic of the non-record terms and of the record sum
-/

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The sort, `T`-term and constant of `h2Q3NSelWork` (abstract). -/
theorem h2q3nsc_other (R S F T nmax m : ℕ) (hR : 1 ≤ R) (hFS : F ≤ S) (hmS : m ≤ S)
    (hnmax : nmax+2 ≤ 11*(S+1)) (hT : (T : ℝ) ≤ (24*((m : ℝ)+1))^F) :
    (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2)+T*(S+F+1)+1 : ℕ) : ℝ) ≤
      (23+2*24^F)*((R : ℝ)*(((S : ℝ)+1)^(F+3)*((Nat.log 2 R : ℝ)+1))) := by
  have hY1 : (1 : ℝ) ≤ (S : ℝ)+1 := by
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    linarith
  set Y : ℝ := (S : ℝ)+1 with hY
  set Lg : ℝ := (Nat.log 2 R : ℝ)+1 with hLg
  have hLg1 : 1 ≤ Lg := by
    have : (0 : ℝ) ≤ Nat.log 2 R := Nat.cast_nonneg _
    linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRL : 1 ≤ (R : ℝ)*Lg := by nlinarith
  have hY0 : 0 ≤ Y := by linarith
  have hFY : (F : ℝ)+1 ≤ Y := by
    rw [hY]; have : (F : ℝ) ≤ S := by exact_mod_cast hFS
    linarith
  have hmY : (m : ℝ)+1 ≤ Y := by
    rw [hY]; have : (m : ℝ) ≤ S := by exact_mod_cast hmS
    linarith
  have hnY : (nmax : ℝ)+2 ≤ 11*Y := by
    rw [hY]; have : (nmax : ℝ)+2 ≤ 11*((S : ℝ)+1) := by exact_mod_cast hnmax
    linarith
  -- the sort term
  have hsort : (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2) : ℕ) : ℝ) ≤ 22*((R : ℝ)*(Y^3*Lg)) := by
    push_cast
    have e1 : ((R : ℝ)+1) ≤ 2*R := by linarith
    have e2 : (S : ℝ)+1 = Y := hY.symm
    rw [e2]
    have e3 : ((nmax : ℝ)+2) ≤ 11*Y := hnY
    have h1 : ((R : ℝ)+1)*Lg ≤ (2*R)*Lg := mul_le_mul_of_nonneg_right e1 (by linarith)
    have h2 : ((R : ℝ)+1)*Lg*((F : ℝ)+1) ≤ (2*R)*Lg*Y :=
      mul_le_mul h1 hFY (by linarith) (by positivity)
    have h3 : ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y ≤ (2*R)*Lg*Y*Y :=
      mul_le_mul_of_nonneg_right h2 hY0
    have h4 : ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y*((nmax : ℝ)+2) ≤ (2*R)*Lg*Y*Y*(11*Y) :=
      mul_le_mul h3 e3 (by linarith) (by positivity)
    calc _ = ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y*((nmax : ℝ)+2) := rfl
      _ ≤ (2*R)*Lg*Y*Y*(11*Y) := h4
      _ = 22*((R : ℝ)*(Y^3*Lg)) := by ring
  -- the T term
  have hTt : (((T*(S+F+1)+1 : ℕ)) : ℝ) ≤ (2*24^F+1)*((R : ℝ)*(Y^(F+3)*Lg)) := by
    push_cast
    have hSF : (S : ℝ)+F+1 ≤ 2*Y := by
      rw [hY]; have : (F : ℝ) ≤ S := by exact_mod_cast hFS
      linarith
    have hT' : (T : ℝ) ≤ 24^F*Y^F := by
      have : 24*((m : ℝ)+1) ≤ 24*Y := by linarith
      calc (T : ℝ) ≤ (24*((m : ℝ)+1))^F := hT
        _ ≤ (24*Y)^F := pow_le_pow_left₀ (by positivity) this _
        _ = 24^F*Y^F := mul_pow _ _ _
    have h1 : (T : ℝ)*((S : ℝ)+F+1) ≤ (24^F*Y^F)*(2*Y) :=
      mul_le_mul hT' hSF (by positivity) (by positivity)
    have hYF : Y^(F+1) ≤ Y^(F+3) := pow_le_pow_right₀ hY1 (by omega)
    have h2 : (1 : ℝ) ≤ Y^(F+1) := one_le_pow₀ hY1
    have e : (24^F*Y^F)*(2*Y) = 2*24^F*Y^(F+1) := by ring
    have h5 : (2*24^F+1)*Y^(F+1) ≤ (2*24^F+1)*(Y^(F+3)*(R*Lg)) := by
      have : Y^(F+1) ≤ Y^(F+3)*(R*Lg) := by
        calc Y^(F+1) ≤ Y^(F+3) := hYF
          _ = Y^(F+3)*1 := (mul_one _).symm
          _ ≤ Y^(F+3)*(R*Lg) := mul_le_mul_of_nonneg_left hRL (by positivity)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc (T : ℝ)*((S : ℝ)+F+1)+1 ≤ 2*24^F*Y^(F+1)+Y^(F+1) := by linarith
      _ = (2*24^F+1)*Y^(F+1) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have hsum : (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2)+T*(S+F+1)+1 : ℕ) : ℝ) =
      (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2) : ℕ) : ℝ)+(((T*(S+F+1)+1 : ℕ)) : ℝ) := by
    push_cast; ring
  rw [hsum]
  have hYY : Y^3 ≤ Y^(F+3) := pow_le_pow_right₀ hY1 (by omega)
  have h22 : 22*((R : ℝ)*(Y^3*Lg)) ≤ 22*((R : ℝ)*(Y^(F+3)*Lg)) := by
    have : (R : ℝ)*(Y^3*Lg) ≤ (R : ℝ)*(Y^(F+3)*Lg) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYY (by linarith)) (by linarith)
    linarith
  have : (23+2*24^F : ℝ)*((R : ℝ)*(Y^(F+3)*Lg)) =
      22*((R : ℝ)*(Y^(F+3)*Lg))+(2*24^F+1)*((R : ℝ)*(Y^(F+3)*Lg)) := by ring
  rw [this]
  linarith

/-- The record sum, abstract. -/
theorem h2q3nsc_body {ng G : ℕ} (rows keys : Fin ng → ℕ) (Rg Kg : Fin G → ℕ) (gs : Fin ng → Fin G)
    (hinj : Function.Injective gs) (hk : ∀ s, keys s = Kg (gs s)) (hr : ∀ s, rows s ≤ Rg (gs s))
    (hpos : ∀ s, 1 ≤ keys s) (Ctx Scan : ℕ) :
    ∑ s, rows s*(Ctx+keys s*Scan+1) ≤ (Ctx+Scan+1)*∑ g, Rg g*Kg g := by
  have h1 : ∀ s, rows s*(Ctx+keys s*Scan+1) ≤ (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) := by
    intro s
    have hk1 := hpos s
    have h2 : Ctx+keys s*Scan+1 ≤ keys s*(Ctx+Scan+1) := by
      have a1 : Ctx ≤ keys s*Ctx := Nat.le_mul_of_pos_left _ hk1
      have a2 : 1 ≤ keys s*1 := by omega
      nlinarith
    calc rows s*(Ctx+keys s*Scan+1) ≤ Rg (gs s)*(keys s*(Ctx+Scan+1)) :=
          Nat.mul_le_mul (hr s) h2
      _ = (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) := by rw [hk s]; ring
  calc ∑ s, rows s*(Ctx+keys s*Scan+1) ≤ ∑ s, (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) :=
        Finset.sum_le_sum fun s _ => h1 s
    _ = (Ctx+Scan+1)*∑ s, Rg (gs s)*Kg (gs s) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ (Ctx+Scan+1)*∑ g, Rg g*Kg g := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun g => Rg g*Kg g) (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem h2q3nsc_zA (Z A B1 Y Dm R : ℝ) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A) (hZ : Z ≤ B1*Y^6*Dm)
    (hR : A*Dm*Y^6 ≤ R) : Z*A ≤ B1*R := by
  refine le_trans (mul_le_mul_of_nonneg_right hZ hA0) ?_
  have : B1*Y^6*Dm*A = B1*(A*Dm*Y^6) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hR hB1

theorem h2q3nsc_fin (O ZA B1 B2 Kr Ka E K : ℝ) (hE : 0 ≤ E) (hO : O ≤ B2*(Ka*(E+1)))
    (hZA : ZA ≤ B1*(Kr*(E+1))) (hK : B1*Kr+B2*Ka ≤ K) : O+ZA ≤ K*(E+1) := by
  have h5 : (B1*Kr+B2*Ka)*(E+1) ≤ K*(E+1) := mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith [hO, hZA, h5]


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, part c1': sub-skeleton of `frontierH2Q3_csr`

The glue `h2Q3C_densed` is also proved here.

c1 no longer visits anchors, ranks bases or computes marginals: b2 tabulates all of that
(`H2MTabsAt'`). c1 reads only the owner tables, the descriptor (`job`, word ids) and the menu
tiles (`M.tiles`).

## Native stages

| part | stage | size |
|---|---|---|
| `frontierH2Q3C_rows` | `H2MOwned' → H2Q3CRows`. Invert the route lists into per-group incidence lists `(request, row)`. Rows are the distinct word ids (`widTab`) per group. | M |
| `frontierH2Q3C_jobs` | `H2Q3CRows → H2Q3CJobsP`. Job decision per group from its entry's tile `M.tiles[entry]`: depth `(log_inner keys).succ`, row blocks of `rows^d` and column blocks of `cols^d` (columns of the tag). Raw layout of `T` (base, lo = 128, hi, stage, w = `h2WMax`-bounded), the `SelectorTileScheduledJob` records and the job table `[group, rowBlock, colBlock]`. Proves `H2QTilePure`, `H2Q3CLay` and `H2Q3CJobs`, the space bound `R` and the off-regular clock `gC` (both from the stage's polynomial `need`). | L |
| `frontierH2Q3C_emit` | `H2Q3CJobsP → H2Q3CEmitted`. Dense `A` panels: a selector bit for `(row, key slot)` iff the row's representative request has an anchor with `(group, slot)`. `B` panels: copied from `valPtr`. Request and offset lists (scatter to staging cell `z`), the spec words (`h2QSpecWords`), and the E2 header with `T.org := fr+9+20·total−lo` (raw words are origin-relative, pitfall 2). Proves `H2AnchorCert`: `copied`, `key`, `select` and `route` are the owner's, and `scheduled` is the incidence order of the request lists. | L |

## Math parts

* `h2Q3C_cost` (L): on the regular set, the dispatch charge, the tile time and the dense time are
  at most `KB·(h2Env+1)`. It applies `selectorHighProductHostCoreFuel_le_slack` once per menu
  entry, on the groups of that entry, using `H2MInventory` (keys `≤ D^Z`, key and row inventories
  with `D^σ`, columns `[D^{Zb}, D^U]`) and the tile counts of `H2Q3CJobs`. The incidence count
  bounds `Σ b.count` (dispatch, `frontierH2C5B_prodClock_done`). The dense time is
  `Σ (rows·inner)^d+(inner·cols)^d`, the same sums.
* Inside `emit`, the certificate from the tables (M): `selectorHighScheduledRow_ownerValue`
  hypotheses from `H2MOwnerFacts`, the anchor lists and the compressed operands.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Formats -/

/-- Rows of the routed groups at `rowT` (`[wPtr, #rows, iPtr, #incidences]` per group record). For
group record `s`, `rw s` lists one representative request per distinct query word, and `il s`
lists every routed request with its row; every representative is some request's row. -/
def H2Q3CRowsAt' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng : ℕ}
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (rw : Fin ng → List (Fin (h2QReqs x hp)))
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (rowT fr : ℕ) : Prop :=
  rowT+4*ng ≤ fr ∧ oracleLightDenseSpan live rowT (4*ng) ∧
  ∀ s, Seg mem (rowT+4*s.val) [(wPtr s : ℤ),((rw s).length : ℤ),(iPtr s : ℤ),((il s).length : ℤ)] ∧
    Seg mem (wPtr s) ((rw s).map fun z => (z.val : ℤ)) ∧
    wPtr s+(rw s).length ≤ fr ∧ oracleLightDenseSpan live (wPtr s) (rw s).length ∧
    Seg mem (iPtr s) ((il s).flatMap fun p => [(p.1.val : ℤ),(p.2 : ℤ)]) ∧
    iPtr s+2*(il s).length ≤ fr ∧ oracleLightDenseSpan live (iPtr s) (2*(il s).length) ∧
    ((rw s).map D.query).Nodup ∧ (il s).Nodup ∧
    (∀ z, s ∈ rl z ↔ ∃ i, (z, i) ∈ il s) ∧
    (∀ i < (rw s).length, ∃ p ∈ il s, p.2 = i) ∧
    ∀ p ∈ il s, ∃ h : p.2 < (rw s).length,
      D.query ((rw s).get ⟨p.2, h⟩) = D.query p.1 ∧ s ∈ rl ((rw s).get ⟨p.2, h⟩)

/-- After `rows`: record `[fr,ro,rowT]` with b2's output at `ro`. -/
def H2Q3CRows (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff rowT : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F Tp : ℕ)
    (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (rw : Fin ng → List (Fin (h2QReqs x hp)))
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ),
    Seg mem r [(fr : ℤ),(ro : ℤ),(rowT : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ fro ≤ r ∧ r+3 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    H2Q3CRowsAt' D rl rw il wPtr iPtr mem live rowT r

/-- Cells of one job in the emitted region (arena span, divisor table, the batch arrays, ids and
offsets, constant overhead), as `l2wJobCells`. -/
def h2Q3CJobCells {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  (J.p.endAddress+1-J.p.start)+J.d.bits+8*J.b.count+64

/-- The region bound of the emitted tiles: the tracked staging window (twice, for slack) and the
job cells. -/
def h2Q3CRegion (T : H2QTiles) : ℕ :=
  2*T.width+∑ j ∈ Finset.range T.total, h2Q3CJobCells (T.jobs j)

/-- The code-level facts of `H2QFacts2` (all but the certificate and the clocks), with width
constant `W`, and the region bound (as `L2WLay`). -/
def H2Q3CLay (W : ℕ) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) ∧
  T.width = ∑ j ∈ Finset.range T.total, (T.jobs j).b.count ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (2*(2*x.n : ℤ)^132 < (2 : ℤ)^(T.w-1) ∧ 2*T.hi+slabWidth x hp ≤ 2^(T.w-1)) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  T.hi-T.lo ≤ h2Q3CRegion T

/-- The menu entry a group's jobs run: its entry, or entry `0` when the entry is out of range
(possible off the regular set, where `H2MInventory` says nothing). -/
def h2Q3CEntry (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) (g : Fin O.groups) : ℕ :=
  if O.entry g < M.tiles.length then O.entry g else 0

/-- The job decision facts the cost needs. Each job runs its group's entry tile (`h2Q3CEntry`) at
depth `(log_inner keys).succ`. A group has at most `⌈rows/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` jobs, and the job
requests are the route incidences. -/
def H2Q3CJobs (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups) : Prop :=
  (∀ j : Fin T.total, ∃ a, M.tiles[h2Q3CEntry M O (grpOf j)]? = some a ∧
    T.action j = h2Q3CEntry M O (grpOf j) ∧
    (T.jobs j).p.rows = a.rows ∧ (T.jobs j).p.inner = a.inner ∧ (T.jobs j).p.cols = a.cols ∧
    (T.jobs j).p.rank = a.rank ∧ (T.jobs j).p.depth = (Nat.log a.inner (O.keys (grpOf j))).succ) ∧
  (∀ g, ∀ e ∈ M.entries[O.entry g]?,
    (Finset.univ.filter (fun j : Fin T.total => grpOf j = g)).card ≤
      (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^e.base.a⌋₊)*(D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^e.base.b⌋₊)) ∧
  ∑ j ∈ Finset.range T.total, (T.jobs j).b.count = ∑ z, (O.route z).card

/-- The job table at `jp` (`[group record, rowBlock, colBlock]` per job). Every incidence of a
group lies in exactly one job of that group, by its row block and its column block, and a job's
request count is its number of incidences. -/
def H2Q3CPlanAt (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) {ng : ℕ} (gs : Fin ng → Fin O.groups)
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (T : H2QTiles)
    (sOf : Fin T.total → Fin ng) (rb cb : ℕ → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (jp fr : ℕ) : Prop :=
  jp+3*T.total ≤ fr ∧ oracleLightDenseSpan live jp (3*T.total) ∧
  (∀ j : Fin T.total, Seg mem (jp+3*j.val) [((sOf j).val : ℤ),(rb j : ℤ),(cb j : ℤ)]) ∧
  H2Q3CJobs M O T (fun j => gs (sOf j)) ∧
  (∀ j : Fin T.total, (T.jobs j).b.count = ((il (sOf j)).filter fun p =>
    p.2/(T.jobs j).p.rows^(T.jobs j).p.depth = rb j ∧
      D.job p.1/(T.jobs j).p.cols^(T.jobs j).p.depth = cb j).length) ∧
  ∀ s, ∀ p ∈ il s, ∃! j : Fin T.total, sOf j = s ∧
    p.2/(T.jobs j).p.rows^(T.jobs j).p.depth = rb j ∧
    D.job p.1/(T.jobs j).p.cols^(T.jobs j).p.depth = cb j

/-- The incidences of job `j`: those of its group record `sOf j`, in the order of `il`, in its row
block `rb j` and column block `cb j`. Row `i` of the job is the `i`-th of them. -/
def h2Q3CJobList {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng : ℕ}
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (T : H2QTiles)
    (sOf : Fin T.total → Fin ng) (rb cb : ℕ → ℕ) (j : Fin T.total) : List (Fin (h2QReqs x hp) × ℕ) :=
  (il (sOf j)).filter fun p => p.2/(T.jobs j).p.rows^(T.jobs j).p.depth = rb j ∧
    D.job p.1/(T.jobs j).p.cols^(T.jobs j).p.depth = cb j

open Classical in
/-- The compact scatter of the jobs (memory-free but for the `B` operands). Job `j`, record
`s = sOf j`, `R = rows^d`, `C = cols^d`:
* row `i` is the `i`-th incidence `(z,row)` of `h2Q3CJobList`: its tile row word is the base-`rows`
  digits of `row mod R`, its tile column word those of `D.job z mod C`;
* `A u c` is `1` iff the representative `(rw s)[rb j·R+u]` has an anchor owned by `gs s` with key
  slot `c`, and `0` off the `|rw s| × keys` block;
* `B c v` is the compressed operand at `valPtr s` (slot `c`, column `cb j·C+v`), `0` off the
  `keys × cols` block;
* every job scatters at `stage` and reads its offsets from the common bank (cell `bank+request`);
  row `i` requests the compact cell `cell j i < width`, the cells are distinct, and the fold table
  sends it to the row's request: `zl (cell j i) = z`. The table is nondecreasing (cells are
  numbered request-major) and below the slab;
* the raw region starts at `lo = 128` (so `emit` pads its free pointer by at most `119`). -/
def H2Q3CCompact {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) (O : H2MOwner D) {ng : ℕ} (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rw : Fin ng → List (Fin (h2QReqs x hp))) (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ))
    (T : H2QTiles) (sOf : Fin T.total → Fin ng) (rb cb : ℕ → ℕ) (cell : ℕ → ℕ → ℕ) (zl : ℕ → ℕ)
    (bank : ℕ) (mem : ℕ → ℤ) : Prop :=
  (∀ j : Fin T.total,
    (T.jobs j).scatter.base = (T.stage : ℤ) ∧ (T.jobs j).offsets = (bank : ℤ) ∧
    (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51 ∧
    (∀ i (hi : i < (h2Q3CJobList D il T sOf rb cb j).length),
      let p := (h2Q3CJobList D il T sOf rb cb j).get ⟨i,hi⟩
      (finFunctionFinEquiv ((T.jobs j).rows i)).val = p.2%(T.jobs j).p.rows^(T.jobs j).p.depth ∧
      (finFunctionFinEquiv ((T.jobs j).cols i)).val = D.job p.1%(T.jobs j).p.cols^(T.jobs j).p.depth ∧
      (T.jobs j).request i = (cell j i : ℤ) ∧ cell j i < T.width ∧ zl (cell j i) = p.1.val) ∧
    (∀ u c, (T.jobs j).A u c =
      if h : rb j*(T.jobs j).p.rows^(T.jobs j).p.depth+(finFunctionFinEquiv u).val < (rw (sOf j)).length then
        if (finFunctionFinEquiv c).val < O.keys (gs (sOf j)) ∧
          ∃ β ∈ D.anchors hc ((rw (sOf j)).get ⟨_,h⟩),
            O.owner ((rw (sOf j)).get ⟨_,h⟩) β = gs (sOf j) ∧
            ((slot (gs (sOf j))) (O.key (gs (sOf j)) β)).val = (finFunctionFinEquiv c).val
        then 1 else 0
      else 0) ∧
    (∀ c v, (T.jobs j).B c v =
      if (finFunctionFinEquiv c).val < O.keys (gs (sOf j)) ∧
        cb j*(T.jobs j).p.cols^(T.jobs j).p.depth+(finFunctionFinEquiv v).val < D.cols then
        mem (valPtr (sOf j)+(finFunctionFinEquiv c).val*D.cols+
          (cb j*(T.jobs j).p.cols^(T.jobs j).p.depth+(finFunctionFinEquiv v).val))
      else 0)) ∧
  (∀ j < T.total, ∀ j' < T.total, ∀ i < (T.jobs j).b.count, ∀ i' < (T.jobs j').b.count,
    cell j i = cell j' i' → j = j' ∧ i = i') ∧ T.lo = 128 ∧
  (∀ c < T.width, zl c < slabWidth x hp) ∧ (∀ c c', c ≤ c' → c' < T.width → zl c ≤ zl c')

/-- The compact tables of `jobs`, below `fr`: per job `[qPtr j, oPtr j]` at `lt+2j` with the
request list (compact cells) and the offset list, the fold table `zl` at `zt`, and the 20 spec words
per job at `spc`. -/
def H2Q3CListsAt (T : H2QTiles) (zl : ℕ → ℕ) (qPtr oPtr : ℕ → ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (lt zt spc fr : ℕ) : Prop :=
  lt+2*T.total ≤ fr ∧ oracleLightDenseSpan live lt (2*T.total) ∧
  (∀ j < T.total, Seg mem (lt+2*j) [(qPtr j : ℤ),(oPtr j : ℤ)] ∧
    (∀ i < (T.jobs j).b.count, mem (qPtr j+i) = (T.jobs j).request i ∧
      mem (oPtr j+i) = (T.jobs j).offset i) ∧
    qPtr j+(T.jobs j).b.count ≤ fr ∧ oracleLightDenseSpan live (qPtr j) (T.jobs j).b.count ∧
    oPtr j+(T.jobs j).b.count ≤ fr ∧ oracleLightDenseSpan live (oPtr j) (T.jobs j).b.count) ∧
  zt+T.width ≤ fr ∧ H2QFoldAt mem live zt T.width zl ∧
  spc+20*T.total ≤ fr ∧ oracleLightDenseSpan live spc (20*T.total) ∧
  (∀ j < T.total, Seg mem (spc+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)))

/-- After `jobs`: record `[fr,rr,jp,lt,zt,spc]` with the rows at `rr`, the tiles `T` (raw layout;
`org` and `spec` are set by `emit`), the job table, the compact scatter and its tables, the
code-level facts, the space bound `R` and the off-regular clock `gC`. -/
def H2Q3CJobsP (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rr frr ro fro rd frd ng grp rOff aOff rowT jp : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped)
    (F Tp : ℕ) (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (rw : Fin ng → List (Fin (h2QReqs x hp)))
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ) (T : H2QTiles)
    (sOf : Fin T.total → Fin ng) (rb cb : ℕ → ℕ) (lt zt spc bank : ℕ) (cell : ℕ → ℕ → ℕ) (zl : ℕ → ℕ)
    (qPtr oPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(rr : ℤ),(jp : ℤ),(lt : ℤ),(zt : ℤ),(spc : ℤ),(T.w : ℤ),(T.total : ℤ),
      (T.base : ℤ),(T.hi : ℤ),(T.stage : ℤ),(T.width : ℤ)] ∧
    oracleLightDenseSpan live r 12 ∧ frr ≤ r ∧ r+12 ≤ fr ∧
    Seg mem rr [(frr : ℤ),(ro : ℤ),(rowT : ℤ)] ∧ oracleLightDenseSpan live rr 3 ∧ fro ≤ rr ∧
    rr+3 ≤ frr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    H2Q3CRowsAt' D rl rw il wPtr iPtr mem live rowT rr ∧
    H2Q3CPlanAt M O gs il T sOf rb cb mem live jp r ∧
    H2Q3CCompact D hc O gs slot valPtr rw il T sOf rb cb cell zl bank mem ∧
    H2Q3CListsAt T zl qPtr oPtr mem live lt zt spc r ∧
    H2QTilePure M.tiles T lim ∧ H2Q3CLay W T x hp ∧
    h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
    9+20*T.total+(T.hi-T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
    (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel)+
        h2QTileTime T+h2QDenseTime T+T.width ≤ gC (foldedScratchOracleTask.pars x))

/-- After `emit`: format E2 for tiles `T` with the code-level facts, the anchor certificate, the
job decision facts and the inventory (cost inputs), the space bound and the off-regular clock.
The jobs scatter into `T.width` compact staging cells; the fold table `zl` (at `r+10`) and the
virtual classic jobs `vjobs` (with the anchor certificate) give the slab targets. -/
def H2Q3CEmitted (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (T : H2QTiles) (D : H2ADict x hp) (O : H2MOwner D)
    (grpOf : Fin T.total → Fin O.groups) (zl : ℕ → ℕ) (vjobs : ℕ → SelectorTileScheduledJob T.w),
    H2QDenseIn2 M.tiles T lim mem live r fr ∧ H2Q3CLay W T x hp ∧
    H2AnchorCert x hp hn source plan b hb vjobs T.total T.stage ∧
    H2FoldLink T.jobs vjobs T.total T.stage T.width (slabWidth x hp) zl ∧
    (∀ c < T.width, -(2 : ℤ)^(T.w-1) ≤ h2CTarget T.jobs T.total T.stage c ∧
      h2CTarget T.jobs T.total T.stage c < (2 : ℤ)^(T.w-1)) ∧
    r+10+T.width ≤ fr ∧ H2QFoldAt mem live (r+10) T.width zl ∧
    H2Q3CJobs M O T grpOf ∧ H2MInventory M O ∧
    h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
    9+20*T.total+(T.hi-T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
    (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel)+
        h2QTileTime T+h2QDenseTime T+T.width ≤ gC (foldedScratchOracleTask.pars x))

/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- (rows, native M) Per-group incidence lists and rows (distinct word ids). -/
def frontierH2Q3C_rows.stmt (M : H2MMenu) (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2MOwned' M ps) (H2Q3CRows M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (jobs, native L) The job decision and the raw layout of the tiles. The width constant `W`,
the space bound `R` and the off-regular clock `gC` are chosen here. -/
def frontierH2Q3C_jobs.stmt (M : H2MMenu) (ps : PlanStage) (_ :
    ∃ (W s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars) (gC : List ℕ → ℕ),
      Nonempty (H2QStage (H2Q3CRows M ps) (H2Q3CJobsP W R gC M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (emit, native L) Dense operands, request and offset lists, spec words and the E2 header.
Proves the anchor certificate. -/
def frontierH2Q3C_emit.stmt (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) (_ :
    Nonempty (H2QStage (H2Q3CJobsP W R gC M ps) (H2Q3CEmitted W R gC M))) :
    Prop := True

/-! ## Math part -/

set_option linter.unusedVariables false in
/-- (cost, L) On the regular set of the menu, the dispatch charge, the tile time and the dense
time fit `KB·(h2Env+1)`. It applies `selectorHighProductHostCoreFuel_le_slack` once per menu
entry (see the header). -/
def h2Q3C_cost.stmt (M : H2MMenu) (W : ℕ) (_ : ∃ KB : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

/-! ## Glue and composition -/

/-- The budget of c1'. -/
def h2Q3CBudget (M : H2MMenu) (KB W s k : ℕ) (R gC : List ℕ → ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) : H2QBudget :=
  ⟨M.tiles,KB,M.N,gC,W,R,s,k,hR⟩

/-- (glue, proved) The emitted format and the cost give the dense postcondition. -/
theorem h2Q3C_densed {M : H2MMenu} {W KB s k : ℕ} {R gC : List ℕ → ℕ}
    {hR : ∀ pars, R pars ≤ polyBound s k pars}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CEmitted W R gC M lim x hp hn source plan b hb mem live r fr) :
    H2QDensed2 (h2Q3CBudget M KB W s k R gC hR) lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨T,D,O,grpOf,zl,vjobs,hIn,hLay,hCert,hLink,hCT,hFr,hTab,hJobs,hInv,hCells,hRegion,hOff⟩ := h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hLay
  have hLay' : H2Q3CLay W T x hp := ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  obtain ⟨src,spc,aPtr,bPtr,reqPtr,offPtr,-,-,-,hSpec,hLo,hPure,-⟩ := id hIn
  have hLoHi : T.lo ≤ T.hi := hPure.2.1
  set pars := foldedScratchOracleTask.pars x with hpars
  have hBound : ∀ X : ℕ, (h2Regular M.N pars → X ≤ KB*(h2Env pars+1)) →
      (¬ h2Regular M.N pars → X ≤ gC pars) → X ≤ h2Clock KB M.N gC pars := by
    intro X hR hN
    unfold h2Clock
    by_cases hr : h2Regular M.N pars
    · simp only [hr, ↓reduceIte]
      have := hR hr
      omega
    · simp only [hr, ↓reduceIte]
      have := hN hr
      omega
  have hC1 := hBound (7+(∑ j ∈ Finset.range T.total,
      selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel))
    (fun hr => (hCost x hp D O T grpOf hr hInv hJobs hLay').1) (fun hr => by have := hOff hr; omega)
  have hC2 := hBound (h2QTileTime T)
    (fun hr => (hCost x hp D O T grpOf hr hInv hJobs hLay').2.1) (fun hr => by have := hOff hr; omega)
  have hC3 := hBound (h2QDenseTime T)
    (fun hr => (hCost x hp D O T grpOf hr hInv hJobs hLay').2.2.1) (fun hr => by have := hOff hr; omega)
  have hC4 := hBound T.width
    (fun hr => (hCost x hp D O T grpOf hr hInv hJobs hLay').2.2.2) (fun hr => by have := hOff hr; omega)
  refine ⟨T,zl,hIn,⟨h1,h2,hC4,h4,h5,h6.1,h7,h8,h9,h10,⟨vjobs,hCert,hLink,hCT⟩,hC1,hC2,hCells⟩,hC3,?_,
    hFr,hTab⟩
  show T.org+T.hi ≤ fr+R pars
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
# H2 / Q3, c1' `jobs`: formats of the sub-skeleton of `frontierH2Q3C_jobs`

Everything the `jobs` stages compute is an explicit, choice-free function of the rows' output
(`H2Q3CIn`), the menu `M` and the word size `w` (pitfall: no choice-based layouts).

* **Plan** (`h2q3cjJobs`): per group record `s` (entry `e = h2Q3CEntry M O (gs s)`, `O.entry` clamped to the menu, `keys = O.keys (gs s)`)
  the depth `d = log_inner keys + 1`, the blocks `R = rows^d`, `C = cols^d`, and the dense grid of
  `⌈|rw s|/R⌉ × ⌈cols/C⌉` jobs `(s, rb, cb)`, records in order, then `rb`, then `cb`.
* **Compact scatter**: the incidence stream `h2q3cjF` (records in order, each `il s` in order); the
  stream position `k` gets the compact cell `h2q3cjCell k` (stable counting sort by request), the
  fold table is the sorted stream (`h2q3cjZl`), so it is nondecreasing. Row `i` of job `j` is the
  `i`-th incidence of its record in its block (`h2q3cjIdx`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The rows' output, bundled -/

/-- The objects of `H2Q3CRows` (the owner tables and the rows). -/
structure H2Q3CIn (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  ro : ℕ
  fro : ℕ
  rd : ℕ
  frd : ℕ
  ng : ℕ
  grp : ℕ
  rOff : ℕ
  aOff : ℕ
  rowT : ℕ
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  Tp : ℕ
  G : H2MGeom D hc F Tp
  O : H2MOwner D
  gs : Fin ng → Fin O.groups
  slot : ∀ g, O.K g ≃ Fin (O.keys g)
  valPtr : Fin ng → ℕ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  sk : Fin (h2QReqs x hp) → Fin ng → List ℕ
  rPtr : Fin (h2QReqs x hp) → ℕ
  aPtr : Fin (h2QReqs x hp) → ℕ
  rw : Fin ng → List (Fin (h2QReqs x hp))
  il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)
  wPtr : Fin ng → ℕ
  iPtr : Fin ng → ℕ

/-- The rows' record `[frr, ro, rowT]` at `rr` and its tables (the body of `H2Q3CRows`). -/
def H2Q3CIn.At {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (rr frr : ℕ) : Prop :=
  Seg mem rr [(frr : ℤ),(I.ro : ℤ),(I.rowT : ℤ)] ∧ oracleLightDenseSpan live rr 3 ∧ I.fro ≤ rr ∧
    rr+3 ≤ frr ∧
    H2MOwnedAt' M ps I.D I.hc I.G I.O I.gs I.slot I.valPtr I.rl I.sk I.rPtr I.aPtr lim hn source
      plan b hb mem live I.rd I.frd I.grp I.rOff I.aOff I.ro I.fro ∧
    H2Q3CRowsAt' I.D I.rl I.rw I.il I.wPtr I.iPtr mem live I.rowT rr

/-! ## The plan -/

/-- Shape numbers of menu entry `e` (`1` if there is none). -/
def h2q3cjRows (M : H2MMenu) (e : ℕ) : ℕ := (M.tiles[e]?.map (·.rows)).getD 1
def h2q3cjInner (M : H2MMenu) (e : ℕ) : ℕ := (M.tiles[e]?.map (·.inner)).getD 1
def h2q3cjCols (M : H2MMenu) (e : ℕ) : ℕ := (M.tiles[e]?.map (·.cols)).getD 1
def h2q3cjRank (M : H2MMenu) (e : ℕ) : ℕ := (M.tiles[e]?.map (·.rank)).getD 1
def h2q3cjScale (M : H2MMenu) (e : ℕ) : ℕ := (M.tiles[e]?.map (·.formula.scale.toNat)).getD 1

section Plan

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The menu entry (`h2Q3CEntry`, clamped to the menu) and key count of record `s`. -/
def h2q3cjEntry (s : Fin I.ng) : ℕ := h2Q3CEntry M I.O (I.gs s)
def h2q3cjKeys (s : Fin I.ng) : ℕ := I.O.keys (I.gs s)

/-- The depth `log_inner keys + 1` of record `s`. -/
def h2q3cjDepth (s : Fin I.ng) : ℕ :=
  Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (h2q3cjKeys I s)+1

/-- The row block `rows^d` and the column block `cols^d` of record `s`. -/
def h2q3cjR (s : Fin I.ng) : ℕ := h2q3cjRows M (h2q3cjEntry I M s)^h2q3cjDepth I M s
def h2q3cjC (s : Fin I.ng) : ℕ := h2q3cjCols M (h2q3cjEntry I M s)^h2q3cjDepth I M s

/-- The grid of record `s`: `⌈|rw s|/R⌉` row blocks, `⌈cols/C⌉` column blocks. -/
def h2q3cjNR (s : Fin I.ng) : ℕ := ((I.rw s).length+h2q3cjR I M s-1)/h2q3cjR I M s
def h2q3cjNC (s : Fin I.ng) : ℕ := (I.D.cols+h2q3cjC I M s-1)/h2q3cjC I M s

/-- The jobs `(s, rb, cb)`: records in order, then row blocks, then column blocks. -/
def h2q3cjJobs : List (Fin I.ng × ℕ × ℕ) :=
  (List.finRange I.ng).flatMap fun s =>
    (List.range (h2q3cjNR I M s)).flatMap fun rb => (List.range (h2q3cjNC I M s)).map fun cb => (s,rb,cb)

/-- The incidences of job `q = (s, rb, cb)`, as positions in `il s`. -/
def h2q3cjIdx (q : Fin I.ng × ℕ × ℕ) : List ℕ :=
  (List.range (I.il q.1).length).filter fun t =>
    ((I.il q.1)[t]?.map fun p => decide (p.2/h2q3cjR I M q.1 = q.2.1 ∧
      I.D.job p.1/h2q3cjC I M q.1 = q.2.2)).getD false

/-- The incidence stream: the requests of `il s`, records in order. -/
def h2q3cjF : List ℕ := (List.finRange I.ng).flatMap fun s => (I.il s).map fun p => p.1.val

/-- Stream position of entry `t` of `il s`. -/
def h2q3cjPos (s : Fin I.ng) (t : ℕ) : ℕ :=
  (((List.finRange I.ng).filter fun s' => s' < s).map fun s' => (I.il s').length).sum+t

/-- Compact cell of stream position `k`: the stable counting-sort rank by request. -/
def h2q3cjCell (k : ℕ) : ℕ :=
  let F := h2q3cjF I
  let z := F.getD k 0
  (F.filter fun z' => z' < z).length+((F.take k).filter fun z' => z' = z).length

/-- The fold table: the sorted stream. -/
def h2q3cjZl (c : ℕ) : ℕ := ((h2q3cjF I).mergeSort fun a b => decide (a ≤ b)).getD c 0

/-- Count of job `q`. -/
def h2q3cjCnt (q : Fin I.ng × ℕ × ℕ) : ℕ := (h2q3cjIdx I M q).length

/-- Row `i` of job `q` (`(z, row)`) and its compact cell. -/
def h2q3cjInc (q : Fin I.ng × ℕ × ℕ) (i : ℕ) : Option (Fin (h2QReqs x hp) × ℕ) :=
  (h2q3cjIdx I M q)[i]? >>= fun t => (I.il q.1)[t]?
def h2q3cjCellOf (q : Fin I.ng × ℕ × ℕ) (i : ℕ) : ℕ :=
  h2q3cjCell I (h2q3cjPos I q.1 ((h2q3cjIdx I M q).getD i 0))

end Plan

/-! ## The raw layout (functions of `w` and the job shapes) -/

/-- A job shape: menu entry, depth, count. -/
structure H2Q3CJShape where
  e : ℕ
  d : ℕ
  c : ℕ

/-- The arena of entry `e` at depth `d`, placed at `st`. -/
def h2q3cjArena (M : H2MMenu) (st e d : ℕ) : SelectorTileArena :=
  ⟨st,h2q3cjRows M e,h2q3cjInner M e,h2q3cjCols M e,h2q3cjRank M e,d⟩

def h2q3cjSpan (M : H2MMenu) (e d : ℕ) : ℕ := (h2q3cjArena M 0 e d).endAddress+1
def h2q3cjDiv (M : H2MMenu) (e d : ℕ) : ℕ := h2q3cjScale M e^d
def h2q3cjBits (M : H2MMenu) (w e d : ℕ) : ℕ := w-2-Nat.log 2 (h2q3cjDiv M e d)

/-- The raw block of a job (ids, scatter words, division table, arena). -/
def h2q3cjBlk (M : H2MMenu) (w : ℕ) (J : H2Q3CJShape) : ℕ :=
  J.c+6+h2q3cjBits M w J.e J.d+h2q3cjSpan M J.e J.d

section Layout

variable (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape)

def h2q3cjWidth : ℕ := (S.map (·.c)).sum
def h2q3cjReq (j : ℕ) : ℕ := 128+2*((S.take j).map (·.c)).sum
def h2q3cjStage : ℕ := 128+2*h2q3cjWidth S
def h2q3cjBase : ℕ := h2q3cjStage S+h2q3cjWidth S
def h2q3cjBank : ℕ := h2q3cjBase S+11*S.length
def h2q3cjP (j : ℕ) : ℕ := h2q3cjBank S+h2q3cjWidth S+((S.drop (j+1)).map (h2q3cjBlk M w)).sum
def h2q3cjSt (j : ℕ) (J : H2Q3CJShape) : ℕ := h2q3cjP M w S j+J.c+6+h2q3cjBits M w J.e J.d
def h2q3cjHi : ℕ := h2q3cjBank S+h2q3cjWidth S+(S.map (h2q3cjBlk M w)).sum

/-- The 20 spec words of job `j` (`h2QSpecWords` of the placed job). -/
def h2q3cjSpecWords (j : ℕ) (J : H2Q3CJShape) : List ℤ :=
  let P := h2q3cjP M w S j
  let st := h2q3cjSt M w S j J
  [((h2q3cjBase S+11*j : ℕ) : ℤ),((h2q3cjArena M st J.e J.d).metadata.start : ℤ),(P : ℤ),
    (h2q3cjBank S : ℤ),0,(h2q3cjReq S j : ℤ),((h2q3cjReq S j+J.c : ℕ) : ℤ),(J.c : ℤ),
    (h2q3cjDiv M J.e J.d : ℤ),(h2q3cjBits M w J.e J.d : ℤ),((P+J.c+6 : ℕ) : ℤ),((P+J.c : ℕ) : ℤ)] ++
  [(st : ℤ),(J.d : ℤ),(h2q3cjRows M J.e : ℤ),(h2q3cjInner M J.e : ℤ),(h2q3cjCols M J.e : ℤ),
    (h2q3cjRank M J.e : ℤ),(J.e : ℤ),(h2q3cjStage S : ℤ)]

/-- The output index of the entry `(a, b)`: base-`R·C` digits `a_s·C+b_s`. -/
def h2q3cjOIdx (R C d a b : ℕ) : ℕ :=
  ∑ s ∈ Finset.range d, ((a/R^s%R)*C+b/C^s%C)*(R*C)^s

/-- The offset word of the entry with row `a` and column `b` of job `j` (`tile = 0`). -/
def h2q3cjOffW (j : ℕ) (J : H2Q3CJShape) (a b : ℕ) : ℕ :=
  (h2q3cjArena M (h2q3cjSt M w S j J) J.e J.d).outputWork+
    selectorTraceOffset (h2q3cjRows M J.e*h2q3cjCols M J.e) (h2q3cjRank M J.e) J.d+
    h2q3cjOIdx (h2q3cjRows M J.e) (h2q3cjCols M J.e) J.d a b

end Layout

/-- The job shapes of the plan. -/
def h2q3cjShapes {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu) :
    List H2Q3CJShape :=
  (h2q3cjJobs I M).map fun q => ⟨h2q3cjEntry I M q.1,h2q3cjDepth I M q.1,h2q3cjCnt I M q⟩

/-! ## Intermediate formats -/

/-- After JA (the plan): record `[fr, rr, total, jp, gt]`. The job table at `jp` holds
`[s, rb, cb]` per job, the shape table at `gt` holds `[e, d, R, C]` per job. -/
def H2Q3CJA (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (I : H2Q3CIn x hp) (rr frr jp gt : ℕ),
    let L := h2q3cjJobs I M
    Seg mem r [(fr : ℤ),(rr : ℤ),(L.length : ℤ),(jp : ℤ),(gt : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ frr ≤ r ∧ r+5 ≤ fr ∧
    I.At M ps lim hn source plan b hb mem live rr frr ∧
    jp+3*L.length ≤ r ∧ oracleLightDenseSpan live jp (3*L.length) ∧
    gt+4*L.length ≤ r ∧ oracleLightDenseSpan live gt (4*L.length) ∧
    ∀ j (hj : j < L.length), let q := L[j]
      Seg mem (jp+3*j) [(q.1.val : ℤ),(q.2.1 : ℤ),(q.2.2 : ℤ)] ∧
      Seg mem (gt+4*j) [(h2q3cjEntry I M q.1 : ℤ),(h2q3cjDepth I M q.1 : ℤ),(h2q3cjR I M q.1 : ℤ),
        (h2q3cjC I M q.1 : ℤ)]

/-- The tables of JB below `top`: per job `[cnt, qPtr, rPtr]` at `ct+3j` with the compact cells
(`qPtr`) and the `[row mod R, job mod C]` pairs (`rPtr`) of its rows, and the fold table at `zt`. -/
def H2Q3CJBAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (mem : ℕ → ℤ) (live : Set ℤ) (ct zt top : ℕ) : Prop :=
  let L := h2q3cjJobs I M
  ct+3*L.length ≤ top ∧ oracleLightDenseSpan live ct (3*L.length) ∧
  zt+(h2q3cjF I).length ≤ top ∧ H2QFoldAt mem live zt (h2q3cjF I).length (h2q3cjZl I) ∧
  ∀ j (hj : j < L.length), let q := L[j]
    ∃ qp rp : ℕ, Seg mem (ct+3*j) [(h2q3cjCnt I M q : ℤ),(qp : ℤ),(rp : ℤ)] ∧
      qp+h2q3cjCnt I M q ≤ top ∧ oracleLightDenseSpan live qp (h2q3cjCnt I M q) ∧
      rp+2*h2q3cjCnt I M q ≤ top ∧ oracleLightDenseSpan live rp (2*h2q3cjCnt I M q) ∧
      ∀ i < h2q3cjCnt I M q, mem (qp+i) = (h2q3cjCellOf I M q i : ℤ) ∧
        ∃ p, h2q3cjInc I M q i = some p ∧
          mem (rp+2*i) = ((p.2%h2q3cjR I M q.1 : ℕ) : ℤ) ∧
          mem (rp+2*i+1) = ((I.D.job p.1%h2q3cjC I M q.1 : ℕ) : ℤ)

/-- After JB (the compact scatter): record `[fr, ra, ct, zt]` with JA's record at `ra`. -/
def H2Q3CJB (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (I : H2Q3CIn x hp) (ra fra rr frr jp gt ct zt : ℕ),
    let L := h2q3cjJobs I M
    Seg mem r [(fr : ℤ),(ra : ℤ),(ct : ℤ),(zt : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fra ≤ r ∧ r+4 ≤ fr ∧
    Seg mem ra [(fra : ℤ),(rr : ℤ),(L.length : ℤ),(jp : ℤ),(gt : ℤ)] ∧
    oracleLightDenseSpan live ra 5 ∧ frr ≤ ra ∧ ra+5 ≤ fra ∧
    I.At M ps lim hn source plan b hb mem live rr frr ∧
    jp+3*L.length ≤ ra ∧ oracleLightDenseSpan live jp (3*L.length) ∧
    (∀ j (hj : j < L.length), Seg mem (jp+3*j) [(L[j].1.val : ℤ),(L[j].2.1 : ℤ),(L[j].2.2 : ℤ)]) ∧
    gt+4*L.length ≤ ra ∧ oracleLightDenseSpan live gt (4*L.length) ∧
    (∀ j (hj : j < L.length), Seg mem (gt+4*j) [(h2q3cjEntry I M L[j].1 : ℤ),
      (h2q3cjDepth I M L[j].1 : ℤ),(h2q3cjR I M L[j].1 : ℤ),(h2q3cjC I M L[j].1 : ℤ)]) ∧
    H2Q3CJBAt I M mem live ct zt r

/-- The width `w = h2WMax W pars` of the jobs' tiles. -/
def h2q3cjW (W : ℕ) (x : OracleInst) [NeZero x.p] : ℕ := h2WMax W (foldedScratchOracleTask.pars x)

/-- After JC (the raw layout), for width constant `W`: record `[fr, rr, jp, lt, zt, spc, w, total, base, hi, stage, width]` (the
record of `H2Q3CJobsP`). Per job: `[qPtr, oPtr]` at `lt+2j` with the compact cells and the
offset words `h2q3cjOffW`, and the spec words `h2q3cjSpecWords` at `spc+20j`. -/
def H2Q3CJCAt (W : ℕ) (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
    (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ) : Prop :=
    let L := h2q3cjJobs I M
    let S := h2q3cjShapes I M
    let w := h2q3cjW W x
    Seg mem r [(fr : ℤ),(rr : ℤ),(jp : ℤ),(lt : ℤ),(zt : ℤ),(spc : ℤ),(w : ℤ),(L.length : ℤ),
      (h2q3cjBase S : ℤ),(h2q3cjHi M w S : ℤ),(h2q3cjStage S : ℤ),(h2q3cjWidth S : ℤ)] ∧
    oracleLightDenseSpan live r 12 ∧ frr ≤ r ∧ r+12 ≤ fr ∧
    I.At M ps lim hn source plan b hb mem live rr frr ∧
    jp+3*L.length ≤ r ∧ oracleLightDenseSpan live jp (3*L.length) ∧
    (∀ j (hj : j < L.length), Seg mem (jp+3*j) [(L[j].1.val : ℤ),(L[j].2.1 : ℤ),(L[j].2.2 : ℤ)]) ∧
    zt+(h2q3cjF I).length ≤ r ∧ H2QFoldAt mem live zt (h2q3cjF I).length (h2q3cjZl I) ∧
    lt+2*L.length ≤ r ∧ oracleLightDenseSpan live lt (2*L.length) ∧
    spc+20*L.length ≤ r ∧ oracleLightDenseSpan live spc (20*L.length) ∧
    ∀ j (hj : j < L.length), let q := L[j]; let J := S[j]'(by simpa [S,h2q3cjShapes] using hj)
      Seg mem (spc+20*j) (h2q3cjSpecWords M w S j J) ∧
      ∃ qp op : ℕ, Seg mem (lt+2*j) [(qp : ℤ),(op : ℤ)] ∧
        qp+J.c ≤ r ∧ oracleLightDenseSpan live qp J.c ∧
        op+J.c ≤ r ∧ oracleLightDenseSpan live op J.c ∧
        ∀ i < J.c, mem (qp+i) = (h2q3cjCellOf I M q i : ℤ) ∧
          ∃ p, h2q3cjInc I M q i = some p ∧
            mem (op+i) = (h2q3cjOffW M w S j J (p.2%h2q3cjR I M q.1) (I.D.job p.1%h2q3cjC I M q.1) : ℤ)

/-- JC: `H2Q3CJCAt` for some rows objects and pointers. -/
def H2Q3CJC (W : ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ),
    H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: the parts of `frontierH2Q3C_jobs`

| part | stage | content | size |
|---|---|---|---|
| `frontierH2Q3CJ_divmod` | procedure `[a, b] ↦ a/b` (`b ≥ 1`) | binary long division (double `b` while `≤ a`, then subtract down); `O(log a)` steps, no memory | S |
| `frontierH2Q3CJ_plan_of` | `H2Q3CRows → H2Q3CJA` | the menu shapes as literals; per record `s` the depth (multiply `inner` until `> keys`, `O(d)`), `R`, `C` (`d` multiplications each), the grid `⌈|rw s|/R⌉ × ⌈cols/C⌉` (divmod); the job table `[s, rb, cb]` and the shape table `[e, d, R, C]` | M |
| `frontierH2Q3CJ_scatter_of` | `H2Q3CJA → H2Q3CJB` | pass 1 over the stream: per incidence its job `jb s+(row/R)·nC+job/C` (divmod), counts; prefix sums; the request prefix `pre z` from the route lengths (`rOff`); pass 2: cursors `cur z` (compact cell `cur z++`) and per-job fill (`[row mod R, job mod C]`); the fold table (`|rl z|` copies of `z`) | M |
| `frontierH2Q3CJ_layout` | `H2Q3CJB → H2Q3CJC W` | `w = W·(log₂ n+2)` (`O(log n)`); per job the block (`bits = w-2-log₂ scale^d`, arena span), the layout prefix sums, the offset words `h2q3cjOffW` (`O(d)` digits per row), the request lists (pointers into JB's), the spec words `h2q3cjSpecWords`; suggested split: layout table (M) + lists and spec words (M) | L |

| math part | content | size |
|---|---|---|
| `h2q3cj_jobCount` | on the regular set the plan's jobs and depths are `≤ K·(h2Env+1)` (used by the clocks of JA–JC) | M |

Satisfiability notes: the off-regular clock `gC` of `H2Q3CJobsP` must bound the jobs' dense time
`Σ (rows·inner)^d+(inner·cols)^d` and the grid `Σ ⌈|rw s|/R⌉·⌈cols/C⌉` on **every** input, so the
input format must cap `D.cols` and the keys polynomially (proposed: `Σ_s keys·cols ≤ polyBound 64 32`
in `H2MTabsAt'`, which b2's own operand writes pay for). Resolved: `sOf`/`grpOf` are indexed by `Fin T.total` (no
group is needed when there are no jobs); groups with an out-of-range entry run `h2Q3CEntry` (entry
`0`), which needs a nonempty menu; the count bound uses `inner ≥ 2`, which is `H2QRates.hk` through
`H2MMenu.hTiles` for every valid entry.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (divmod) The division procedure `[a, b] ↦ a/b`, `b ≥ 1`, in `C·(log₂(a+1)+1)` steps; it
neither reads nor writes memory. -/
structure H2Q3CJDivmod where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (a b : ℕ),
    1 ≤ b → d+depth ≤ lim.depth → (100:ℤ) ≤ lim.word → ((4*a+4*b : ℕ) : ℤ) ≤ lim.word →
    H2QS.IMeets lim P (base+entry) d [(a : ℤ),(b : ℤ)] mem live (C*(Nat.log 2 (a+1)+1))
      fun ret μ' live' => ret = ((a/b : ℕ) : ℤ) ∧ μ' = mem ∧ live' = live


set_option linter.unusedVariables false in
/-- (JA, native M) The plan. Reads `H2Q3CRows` at `r` (record `[fr, ro, rowT]`, rows tables
`H2Q3CRowsAt'`: per record `s` the representatives `rw s` at `wPtr s` and the incidences `il s`
at `iPtr s`; the owner tables of `H2MOwnedAt'`: `[tag, entry, keys, valPtr]` per record at `grp`).
Writes at `fr`: the job table `jp` (`[s, rb, cb]` per job, in the order of `h2q3cjJobs`: records,
row blocks, column blocks) and the shape table `gt` (`[e, d, R, C]`: `e = h2Q3CEntry` (entry clamped
to the menu, the menu shapes as program literals), `d = log_inner keys+1` by repeated
multiplication, `R = rows^d`, `C = cols^d`), then the record `[fr, rr, total, jp, gt]`. Two passes
over the records (count, then fill); `⌈|rw s|/R⌉`, `⌈cols/C⌉` by `Dv`. Clock: `O(ng+Σ d+jobs)`,
`≤ K·(h2Env+1)` on the regular set by `h2q3cj_jobCount`; off it, `g` from the caps of `H2MTabsAt'`.
-/
def frontierH2Q3CJ_plan_of.stmt (M : H2MMenu) (ps : PlanStage) (Dv : H2Q3CJDivmod) (_ :
    Nonempty (H2QStage (H2Q3CRows M ps) (H2Q3CJA M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (JB, native M) The compact scatter (a stable counting sort of the incidence stream by
request). Pass 1 over the stream `h2q3cjF` (records in order, `il s` in order): the job of each
incidence is `jb s+(row/R)·nC+D.job z/C` (`Dv`), count per job and per request. Prefix sums give
the request-major cursors (`cur z = Σ_{z'<z} cnt z'`). Pass 2: each incidence gets compact cell
`cur z++` (`= h2q3cjCell` of its stream position) and is appended to its job's lists: cell list
(`qp`), pair list `[row mod R, D.job z mod C]` (`rp`). The fold table at `zt` is the sorted stream
(`cnt z` copies of `z`, `= h2q3cjZl`). Writes `H2Q3CJBAt` tables and the record `[fr, ra, ct, zt]`
(JA's record kept at `ra`). Clock `O(stream+jobs+h2QReqs)`.
-/
def frontierH2Q3CJ_scatter_of.stmt (M : H2MMenu) (ps : PlanStage) (Dv : H2Q3CJDivmod) (_ :
    Nonempty (H2QStage (H2Q3CJA M ps) (H2Q3CJB M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (JC, native L) The raw layout. Computes `w = W·(log₂ n+2)` (`O(log n)`), per job the block
sizes (`bits = w−2−log₂ scale^d`, arena span `h2q3cjSpan`, both `O(d)` from the shape table) and the
suffix sums for `h2q3cjP` (blocks in reverse order), `h2q3cjStage`, `h2q3cjBase`, `h2q3cjBank`.
Writes per job: the 20 spec words `h2q3cjSpecWords` at `spc+20j`; `[qp, op]` at `lt+2j` where
`qp` is JB's cell list (reused) and `op` a new list of offset words `h2q3cjOffW` (row digits by
`O(d)` divmods of `row mod R` and `job mod C`); the record `[fr, rr, jp, lt, zt, spc]`.
Suggested split: layout table (M) + spec words and offset lists (M).
-/
def frontierH2Q3CJ_layout.stmt (W : ℕ) (M : H2MMenu) (ps : PlanStage) (_ :
    Nonempty (H2QStage (H2Q3CJB M ps) (H2Q3CJC W M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (jobCount, math M) On the regular set the plan has at most `K·(h2Env+1)` jobs and depths. -/
def h2q3cj_jobCount.stmt (M : H2MMenu) (_ : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (I : H2Q3CIn x hp),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M I.O →
      Function.Injective I.gs → (∀ s, (I.rw s).length ≤ I.O.rows (I.gs s)) →
      (h2q3cjJobs I M).length+∑ s, h2q3cjDepth I M s ≤
        K*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (blkEnv, math M) The scatter's block tables fit the regular clock: each job pays its dense
time `(rows·inner·cols)^d ≥ R+C`, so `Σ_s NR·R+NC·C ≤ Σ_s jobs_s·(R_s+C_s)` is at most the dense
time that `h2Q3C_cost` bounds by `K·(env+1)`. -/
def h2q3cj_blkEnv.stmt (M : H2MMenu) (_ : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (I : H2Q3CIn x hp),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M I.O →
      Function.Injective I.gs → (∀ s, (I.rw s).length ≤ I.O.rows (I.gs s)) →
      ∑ s ∈ Finset.univ.filter (fun s => 0 < h2q3cjNR I M s * h2q3cjNC I M s),
        (h2q3cjNR I M s * h2q3cjR I M s + h2q3cjNC I M s * h2q3cjC I M s) ≤
        K*(h2Env (foldedScratchOracleTask.pars x)+1)) :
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
# H2 / Q3, c1' `jobs`: the ghost tiles of JC (objects of the `h2q3cj_tiles` split)

From JC (`H2Q3CJCAt`, the raw layout of `jobs`) the math part `h2q3cj_tiles` builds the ghost tiles
`T` of `H2Q3CJobsP`. Everything but the jobs themselves is an explicit function of the rows
objects `I`, the menu `M` and the width `w = h2q3cjW W x`:

* `h2q3ctTiles I M w jobs`: total = the plan's job count, `base`, `stage`, `width`, `hi` from the
  raw layout of `H2Q3CJobsFormat`, `lo = 128`, the action of job `j` its entry (`spec`, `org` are set
  by `emit`, here `0`);
* `H2Q3CTJobAt`: every data field of the placed job `j` (arena, divisor, batch addresses, ids,
  offsets bank, tile `0`, scatter words, requests = compact cells, offsets = `h2q3cjOffW`, row and
  column words, the operands `h2q3ctA`, `h2q3ctB`) as the raw layout writes it, as `l2etJob`;
* `H2Q3CTCtx`: the arithmetic facts the job constructor and the format facts need (width, word
  size, the top of the region, divisor bits, value bits, signed operands);
* `H2Q3CTHyp`: JC with `Ctx` and placed jobs, the hypothesis of the format parts.

The word size `4·(2^w)²+4·2^w+16 ≤ lim.word` is not implied by JC; it comes from the stage's
`need` word field: `h2q3ctWordNeed W pars = 24·(4(n+1))^(2W)` (polynomial) dominates it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The word size the tiles need: `≥ 4·4^w+4·2^w+16` for `w = h2WMax W pars`. -/
def h2q3ctWordNeed (W : ℕ) (pars : List ℕ) : ℕ := 24*(4*(parN pars+1))^(2*W)

theorem h2q3ct_parN_le (pars : List ℕ) : parN pars+1 ≤ (pars.map (· + 1)).prod := by
  unfold parN
  cases pars with
  | nil => simp
  | cons a t =>
    simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      exact List.one_le_prod_of_one_le (by simp)
    nlinarith

theorem h2q3ctWordNeed_poly (W : ℕ) : ∀ pars, h2q3ctWordNeed W pars ≤ polyBound (5+4*W) (2*W) pars := by
  intro pars
  unfold h2q3ctWordNeed polyBound
  have h1 := h2q3ct_parN_le pars
  have h2 : (parN pars+1)^(2*W) ≤ ((pars.map (· + 1)).prod)^(2*W) := Nat.pow_le_pow_left h1 _
  have h3 : (4*(parN pars+1))^(2*W) = 2^(4*W)*(parN pars+1)^(2*W) := by
    rw [Nat.mul_pow, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  rw [h3, pow_add]
  calc 24*(2^(4*W)*(parN pars+1)^(2*W)) ≤ 32*(2^(4*W)*((pars.map (· + 1)).prod)^(2*W)) := by
        have := Nat.mul_le_mul_left (2^(4*W)) h2
        omega
    _ = 2^5*2^(4*W)*((pars.map (· + 1)).prod)^(2*W) := by ring

theorem h2q3ctWordNeed_ge (W : ℕ) (pars : List ℕ) :
    4*(((2^(h2WMax W pars) : ℕ)) : ℤ)^2+4*((2^(h2WMax W pars) : ℕ) : ℤ)+16 ≤
      (h2q3ctWordNeed W pars : ℤ) := by
  set N := parN pars
  have hl : 2^(Nat.log 2 N) ≤ N+1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact le_trans (Nat.pow_log_le_self 2 h.ne') (by omega)
  have ht : 2^(h2WMax W pars) ≤ (4*(N+1))^W := by
    unfold h2WMax
    rw [mul_comm W, pow_mul]
    have : 2^(Nat.log 2 (parN pars)+2) ≤ 4*(N+1) := by
      rw [pow_add]; have := hl; simp only [N] at this; omega
    exact Nat.pow_le_pow_left this _
  have hpos : 1 ≤ 2^(h2WMax W pars) := Nat.one_le_two_pow
  unfold h2q3ctWordNeed
  have hsq : (4*(N+1))^(2*W) = ((4*(N+1))^W)^2 := by rw [← pow_mul, mul_comm 2 W]
  rw [hsq]
  set t := (4*(N+1))^W
  set s := 2^(h2WMax W pars)
  have : (s:ℤ) ≤ t := by exact_mod_cast ht
  have h1 : (1:ℤ) ≤ s := by exact_mod_cast hpos
  push_cast
  nlinarith

section Ghost

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

open Classical in
/-- The `A` operand of job `q = (s, rb, cb)` at panel row `u`, key slot `c`: `1` iff the
representative `(rw s)[rb·R+u]` has an anchor owned by `gs s` with key slot `c` (as
`H2Q3CCompact`). -/
def h2q3ctA (q : Fin I.ng × ℕ × ℕ) (u c : ℕ) : ℤ :=
  if h : q.2.1*h2q3cjR I M q.1+u < (I.rw q.1).length then
    if c < I.O.keys (I.gs q.1) ∧ ∃ β ∈ I.D.anchors I.hc ((I.rw q.1).get ⟨_,h⟩),
        I.O.owner ((I.rw q.1).get ⟨_,h⟩) β = I.gs q.1 ∧
        ((I.slot (I.gs q.1)) (I.O.key (I.gs q.1) β)).val = c
    then 1 else 0
  else 0

/-- The `B` operand of job `q` at key slot `c`, panel column `v`: the compressed operand at
`valPtr s` (as `H2Q3CCompact`). -/
def h2q3ctB (mem : ℕ → ℤ) (q : Fin I.ng × ℕ × ℕ) (c v : ℕ) : ℤ :=
  if c < I.O.keys (I.gs q.1) ∧ q.2.2*h2q3cjC I M q.1+v < I.D.cols then
    mem (I.valPtr q.1+c*I.D.cols+(q.2.2*h2q3cjC I M q.1+v))
  else 0

/-- The shape of job `q`. -/
def h2q3ctSh (q : Fin I.ng × ℕ × ℕ) : H2Q3CJShape :=
  ⟨h2q3cjEntry I M q.1,h2q3cjDepth I M q.1,h2q3cjCnt I M q⟩

/-- The placed job `j` (`q` its plan entry): every data field as the raw layout of JC writes it.
The arena of entry `e` at depth `d` at `st = P+c+6+bits`; the division table at `P+c+6`; the batch
requests at `h2q3cjReq j`, results after them; ids at `P`, scatter words at `P+c`; offsets in
the common bank; tile `0`; scatter base `stage`. -/
def H2Q3CTJobAt (w : ℕ) (mem : ℕ → ℤ) (j : ℕ) (q : Fin I.ng × ℕ × ℕ)
    (J : SelectorTileScheduledJob w) : Prop :=
  let S := h2q3cjShapes I M
  let Sh := h2q3ctSh I M q
  let P := h2q3cjP M w S j
  J.p = h2q3cjArena M (h2q3cjSt M w S j Sh) Sh.e Sh.d ∧
  (∃ a, M.tiles[Sh.e]? = some a ∧ J.p.coefficientWords J.F = a.words ∧
    J.F.scale = a.formula.scale) ∧
  J.d.table = ((P+Sh.c+6 : ℕ) : ℤ) ∧ J.d.divisor = h2q3cjDiv M Sh.e Sh.d ∧
  J.d.bits = h2q3cjBits M w Sh.e Sh.d ∧
  J.b.requests = (h2q3cjReq S j : ℤ) ∧ J.b.results = ((h2q3cjReq S j+Sh.c : ℕ) : ℤ) ∧
  J.b.count = Sh.c ∧
  J.ids = (P : ℤ) ∧ J.offsets = (h2q3cjBank S : ℤ) ∧ J.tile = 0 ∧
  J.scatter.desc = ((P+Sh.c : ℕ) : ℤ) ∧ J.scatter.base = (h2q3cjStage S : ℤ) ∧
  (∀ i < Sh.c, J.request i = (h2q3cjCellOf I M q i : ℤ) ∧ ∃ p, h2q3cjInc I M q i = some p ∧
    J.offset i = (h2q3cjOffW M w S j Sh (p.2%h2q3cjR I M q.1) (I.D.job p.1%h2q3cjC I M q.1) : ℤ) ∧
    (finFunctionFinEquiv (J.rows i)).val = p.2%h2q3cjR I M q.1 ∧
    (finFunctionFinEquiv (J.cols i)).val = I.D.job p.1%h2q3cjC I M q.1) ∧
  (∀ u c, J.A u c = h2q3ctA I M q (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val) ∧
  (∀ c v, J.B c v = h2q3ctB I M mem q (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val)

/-- The ghost tiles of JC for the jobs `jobs` (only `j < total` matter). -/
def h2q3ctTiles (w : ℕ) (jobs : ℕ → SelectorTileScheduledJob w) : H2QTiles where
  w := w
  jobs := jobs
  total := (h2q3cjJobs I M).length
  base := h2q3cjBase (h2q3cjShapes I M)
  spec := 0
  lo := 128
  hi := h2q3cjHi M w (h2q3cjShapes I M)
  stage := h2q3cjStage (h2q3cjShapes I M)
  width := h2q3cjWidth (h2q3cjShapes I M)
  action := fun j => (((h2q3cjShapes I M)[j]?).map (·.e)).getD 0
  org := 0

/-- The group record of job `j`. -/
def h2q3ctSOf (w : ℕ) (jobs : ℕ → SelectorTileScheduledJob w) :
    Fin (h2q3ctTiles I M w jobs).total → Fin I.ng :=
  fun j => ((h2q3cjJobs I M)[j.val]'j.isLt).1

/-- Row block, column block and compact cells of job `j` (`0` past the plan). -/
def h2q3ctRb (j : ℕ) : ℕ := (((h2q3cjJobs I M)[j]?).map (·.2.1)).getD 0
def h2q3ctCb (j : ℕ) : ℕ := (((h2q3cjJobs I M)[j]?).map (·.2.2)).getD 0
def h2q3ctCell (j i : ℕ) : ℕ := (((h2q3cjJobs I M)[j]?).map fun q => h2q3cjCellOf I M q i).getD 0

/-- The arithmetic facts of the ghost tiles for width `w`:
* `12 ≤ w`, `2·(2n)^132 < 2^(w-1)` (`H2Q3CLay`) and the word size `4·(2^w)²+4·2^w+16 ≤ word`
  (`H2QTilePure`);
* the region top `hi+200 ≤ 2^(w-1)`;
* every menu index is below `2^(w-1)` and the menu's coefficient words are signed (the spec and
  descriptor words of `H2QTilePure`);
* per job (`q`, entry `e`, depth `d`): the entry is in the menu, `log₂ div+2 ≤ w`, and the values
  `(A·B)(u,v)` (`u < R`, `v < C`, inner index `< inner^d`) are below `2^bits`; the operands are
  signed words. -/
def H2Q3CTCtx (w : ℕ) (lim : Limits) (mem : ℕ → ℤ) : Prop :=
  12 ≤ w ∧ 2*(2*x.n : ℤ)^132 < (2 : ℤ)^(w-1) ∧
  4*((2^w : ℕ) : ℤ)^2+4*(2^w : ℕ)+16 ≤ lim.word ∧
  2*h2q3cjHi M w (h2q3cjShapes I M)+slabWidth x hp+200 ≤ 2^(w-1) ∧
  (∀ e a, M.tiles[e]? = some a → e < 2^(w-1) ∧ ∀ z ∈ a.words, h2QSigned w z) ∧
  ∀ j (hj : j < (h2q3cjJobs I M).length), let q := (h2q3cjJobs I M)[j]; let Sh := h2q3ctSh I M q
    (∃ a, M.tiles[Sh.e]? = some a) ∧ Nat.log 2 (h2q3cjDiv M Sh.e Sh.d)+2 ≤ w ∧
    (∀ u < h2q3cjR I M q.1, ∀ v < h2q3cjC I M q.1,
      (∑ c ∈ Finset.range (h2q3cjInner M Sh.e^Sh.d),
        h2q3ctA I M q u c*h2q3ctB I M mem q c v).natAbs < 2^h2q3cjBits M w Sh.e Sh.d) ∧
    (∀ u c, h2QSigned w (h2q3ctA I M q u c)) ∧ (∀ c v, h2QSigned w (h2q3ctB I M mem q c v))

end Ghost

/-- The hypothesis of the format parts: JC, the arithmetic facts and the placed jobs. -/
def H2Q3CTHyp (W : ℕ) (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
    (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ)
    (jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)) : Prop :=
  H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc ∧
  H2Q3CTCtx I M (h2q3cjW W x) lim mem ∧
  ∀ j (hj : j < (h2q3cjJobs I M).length),
    H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp Polynomial

/-- Raw outer coordinates in exactly the decoder order used by the
shared contiguous channel-root bank. -/
def selectorLowCyclicRootOuter {M k : ℕ} (word : AlignedRawHalf M k) : LowRunOuterLetters k :=
  fun i => match i with | .inl j => word.1 (.inr j) | .inr j => word.2 (.inr j)

theorem selectorLowCyclicRootOuter_join {M k : ℕ}
    (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) (outer : LowRunOuterLetters k) :
    selectorLowCyclicRootOuter (lowRunJoinOuter inner outer) = outer := by
  funext i
  cases i <;> rfl

/-- One component's raw mask depends only on the outer word, so it
commutes with the private channel contraction. -/
def selectorLowCyclicMaskedRaw {M k : ℕ} (keep : LowRunOuterLetters k → Prop) [DecidablePred keep]
    (raw : AlignedRawHalf M k → ℤ) : AlignedRawHalf M k → ℤ :=
  fun word => if keep (selectorLowCyclicRootOuter word) then raw word else 0




end APSPResearch

end
