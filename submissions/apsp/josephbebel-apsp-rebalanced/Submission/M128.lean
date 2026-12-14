import Submission.M32
import Submission.M4
import Submission.M6
import Submission.M62
import Submission.M66
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M77
import Submission.M78
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: forward rules with register equations

`IPR lim σ r e z`: `e` is safe in `σ`, has value `z` and reads only live cells; `ICR` the same for
tests. The statement rules hand the next state over as register and memory equations, so no
nested `Function.update` term builds up.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

set_option linter.unusedSectionVars false

/-- Safe, with value `z`, reading live cells. -/
def IPR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

/-- A test that is safe, holds iff `t`, and reads only live cells. -/
def ICR (lim : Limits) (σ : State) (r : Set ℤ) (c : Cond) (t : Prop) : Prop :=
  c.Safe lim σ ∧ (c.Holds σ ↔ t) ∧ OracleNativeConditionReads σ r c

section Rules

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem IPR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : IPR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem IPR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : IPR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem IPR.add {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : IPR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.sub {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : IPR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.mul {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : IPR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : IPR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : IPR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl

theorem IPR.mono {e : Expr} {z : ℤ} {r' : Set ℤ} (h : IPR lim σ r e z) (hr : r ⊆ r') :
    IPR lim σ r' e z :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

theorem IPR.eq {e : Expr} {z z' : ℤ} (h : IPR lim σ r e z) (he : z = z') : IPR lim σ r e z' :=
  he ▸ h

/-- Natural-number forms. -/
theorem IPR.addN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := IPR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.mulN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := IPR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.subN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : IPR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := IPR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ICR.lt {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a <' b) (za < zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem ICR.eq {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a =' b) (za = zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem IPR.args {es : List Expr} {zs : List ℤ} (h : List.Forall₂ (IPR lim σ r) es zs) :
    (∀ e ∈ es, e.Safe lim σ) ∧ es.map (·.val σ) = zs ∧
      ∀ e ∈ es, OracleNativeExpressionReads σ r e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1,a2,a3⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.1; exact a1 e he
    · simp only [List.map_cons,h.2.1,a2]
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.2.2; exact a3 e he

end Rules

section Stmts

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`. -/
theorem IEnds.setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT
    (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `x := e` (last statement). -/
theorem IEnds.setLP {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q := by
  refine IEnds.set he.1 he.2.2 hT ?_
  rw [he.2.1]
  exact h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl

/-- `mem[a] := e ; s`. -/
theorem IEnds.storeI {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      IEnds lim P d s σ' (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT
    (h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy]))

/-- `mem[a] := e` (last statement). -/
theorem IEnds.storeLP {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- `x := p(args) ; s`. -/
theorem IEnds.callI {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hargs : List.Forall₂ (IPR lim σ r) args vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q := by
  have ha := IPR.args hargs
  exact IEnds.callThen hp ha.1 ha.2.1 ha.2.2 hd hT (fun ret μ' r' hR =>
    h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `if c then s₁ else s₂ ; s`, both branches with the same postcondition. -/
theorem IEnds.iteI {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {t : Prop}
    {Q Q₁ : State → Set ℤ → Prop} (T₁ : ℕ) (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ¬ t → IEnds lim P d s₂ σ r T₁ Q₁)
    (hT : c.cost+1+T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-(c.cost+1+T₁)) Q) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+T₁) (IEnds.ite hc.1 hc.2.2 (fun h' => ?_) (fun h' => ?_) (by omega)) h hT
  · exact (h₁ (hc.2.1.mp h')).mono (by omega) (fun _ _ h => h)
  · exact (h₂ (fun ht => h' (hc.2.1.mpr ht))).mono (by omega) (fun _ _ h => h)

/-- `if c then s₁ else s₂` (last statement). -/
theorem IEnds.iteL {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {t : Prop}
    {Q : State → Set ℤ → Prop} (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q) (h₂ : ¬ t → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q)
    (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q :=
  IEnds.ite hc.1 hc.2.2 (fun h' => h₁ (hc.2.1.mp h')) (fun h' => h₂ (fun ht => h' (hc.2.1.mpr ht))) hT

/-- A statement followed by more. -/
theorem IEnds.thenI {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (hT : T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) :
    IEnds lim P d (s₁ ;; s) σ r T Q :=
  IEnds.seq T₁ h₁ h hT

end Stmts

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the leaf procedures

`emod` (bridge), division, bit decoding, complement columns, signs and one key code.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- One binary digit: `v mod 2^(b+1) = v mod 2^b + 2^b·bit_b(v)`. -/
theorem l2wp_bitStep (v b : ℕ) : v%2^(b+1) = v%2^b+2^b*l2wpBit v b := by
  rw [Nat.mod_pow_succ]
  unfold l2wpBit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v/2^b) with h|h <;> simp [h]

/-- Time side conditions. -/
macro "l2t" : tactic => `(tactic| first
  | omega
  | (simp only [Expr.cost,Cond.cost,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
      l2wpKeyTime] at *; done)
  | (simp only [Expr.cost,Cond.cost,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
      l2wpKeyTime] at *; omega))

/-- The descending prefix filter of the complement columns, one column further. -/
theorem l2wp_colsStep (m W j : ℕ) (hj : j < W) :
    ((List.range W).reverse.take (j+1)).filter (fun c => !m.testBit c) =
      ((List.range W).reverse.take j).filter (fun c => !m.testBit c) ++
        (if m.testBit (W-1-j) then [] else [W-1-j]) := by
  rw [List.take_succ,List.filter_append]
  congr 1
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [List.getElem_reverse,List.getElem_range,List.length_range,Option.toList_some]
  rw [show W-1-j = W-1-j from rfl]
  by_cases h : m.testBit (W-1-j) <;> simp [h,List.filter_cons]

theorem l2wp_colsLen (m W j : ℕ) :
    (((List.range W).reverse.take j).filter (fun c => !m.testBit c)).length ≤ min j W := by
  refine (List.length_filter_le _ _).trans ?_
  simp

/-- The layout equations of a configuration. -/
theorem L2wpCfg.lay (c : L2wpCfg) : c.A1 = c.pw+c.LP ∧ c.A2 = c.A1+3*c.G.k ∧
    c.B2 = c.A2+3*c.G.k ∧ c.MB = c.B2+2*c.G.k ∧ c.CB = c.MB+2*c.G.W ∧ c.pt = c.CB+c.G.k+c.G.W ∧
    c.S = 4+4*c.G.k ∧ c.rc = c.pt+c.G.n*c.G.n*c.S ∧ c.E = c.rc+6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem L2wpCfg.sk_le (c : L2wpCfg) (sd : Bool) : c.sk sd ≤ c.G.k := by
  cases sd <;> simp [L2wpCfg.sk]

theorem L2wpCfg.sW_le (c : L2wpCfg) (sd : Bool) : c.sW sd ≤ c.G.W := by
  cases sd <;> simp [L2wpCfg.sW]

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) `emod` as an initialized run. -/
theorem l2wp_emod_imeets {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ Kept μ μ' fr ∧ r ⊆ r') := by
  exact emod_imeets hP F hx

/-- (part) Division over the powers table. -/
theorem l2wp_div_imeets {p : ℕ} (hP : P[p]? = some l2wpDivBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {a m pw L : ℕ} (hm : 1 ≤ m) (ha : a < m*2^L)
    (hpw : ∀ b < L, μ (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r)
    (hroom : pw+L ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hw : ((m*2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(m : ℤ),(pw : ℤ),(L : ℤ)] μ r (l2wpDivTime L)
      (fun ret μ' r' => ret = ((a/m : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hP ?_
  have h2L : 2^L ≤ m*2^L := Nat.le_mul_of_pos_left _ hm
  have h1L : 1 ≤ 2^L := Nat.one_le_two_pow
  have hwL : ∀ z : ℕ, z ≤ m*2^L → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hLs : (L : ℤ) ≤ lim.word := by
    have : ((L : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show L ≤ lim.space by omega)
    omega
  have hpws : ∀ z : ℕ, z ≤ pw+L → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show z ≤ lim.space by omega)
    omega
  set σ0 : State := ⟨frame [(a : ℤ),(m : ℤ),(pw : ℤ),(L : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = a := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = m := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = L := by simp [hσ0,frame]
  unfold l2wpDivBody
  refine IEnds.setI (IPR.const (n := 0) (hwL 0 (by omega))) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.setI (IPR.var (r := r) (lim := lim) (z := (a : ℤ)) (by rw [o1 0 (by omega)]; exact f0))
    (by l2t) fun σ2 a2 o2 n2 => ?_
  have g : ∀ y < 4, σ2.loc y = σ0.loc y := fun y hy => by
    rw [o2 y (by omega),o1 y (by omega)]
  refine IEnds.thenI (L*(1+30+7)+1+5) (IEnds.for (i := 6) (hi := v 3) (b := 30) (n := L)
    (Q := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 4 = ((a/m : ℕ) : ℤ))
    (fun j σ' r' => σ'.mem = μ ∧ r' = r ∧ (∀ y < 4, σ'.loc y = σ0.loc y) ∧ ∃ q : ℕ,
      σ'.loc 4 = q ∧ m*q ≤ a ∧ σ'.loc 5 = ((a-m*q : ℕ) : ℤ) ∧ a < m*q+m*2^(L-j)) ?_ ?_ ?_ ?_
    hLs (by l2t)) (by l2t) ?_
  · refine ⟨by simp [n2,n1,hσ0],rfl,fun y hy => by simp [Function.update_apply,
      show y ≠ 6 by omega,g y hy],0,?_,by simp,?_,by simpa using ha⟩
    · simp [Function.update_apply,o2 4 (by omega),a1]
    · simp [Function.update_apply,a2]
  · rintro j σ' r' hj hc ⟨hm',rfl,hy,q,h4,hq,h5,hlt⟩
    have l1 : σ'.loc 1 = m := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = pw := by rw [hy 2 (by omega),f2]
    have l3 : σ'.loc 3 = L := by rw [hy 3 (by omega),f3]
    set bb := L-1-j with hbb
    have hb : bb < L := by omega
    have hpow : 2^(L-j) = 2*2^bb := by
      rw [show L-j = bb+1 by omega,pow_succ]; ring
    have hmb : m*2^bb ≤ m*2^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have mkL : ∀ σx : State, σx.loc 2 = pw → σx.loc 3 = L → σx.loc 6 = j → σx.mem = μ →
        IPR lim σx r' (M (v 2 +' (v 3 -' k 1 -' v 6))) ((2^bb : ℕ) : ℤ) := by
      intro σx x2 x3 x6 xm
      have e1 := IPR.subN (r := r') (IPR.var (lim := lim) (σ := σx) x3)
        (IPR.const (n := 1) (hwL 1 (by omega))) (by omega) hLs
      have e2 := IPR.subN e1 (IPR.var (lim := lim) (σ := σx) (r := r') x6) (by omega)
        (le_trans (by exact_mod_cast Nat.sub_le L 1) hLs)
      have eA := IPR.addN (IPR.var x2) e2 (hpws _ (by omega))
      exact IPR.load eA (by omega) (by rw [xm]; exact (hpw bb hb).1) (hpw bb hb).2
    have e7 : IPR lim σ' r' (v 1 *' M (v 2 +' (v 3 -' k 1 -' v 6))) ((m*2^bb : ℕ) : ℤ) :=
      IPR.mulN (IPR.var l1) (mkL σ' l2 l3 hc hm') (hwL _ hmb)
    refine IEnds.setI e7 (by l2t) fun σa b7 ob nb => ?_
    have b5 : σa.loc 5 = ((a-m*q : ℕ) : ℤ) := by rw [ob 5 (by omega),h5]
    have b4 : σa.loc 4 = q := by rw [ob 4 (by omega),h4]
    have hc' : σa.loc 6 = j := by rw [ob 6 (by omega),hc]
    refine IEnds.iteL (ICR.lt (IPR.var (r := r') (lim := lim) b5) (IPR.var b7)) ?_ ?_
      (by l2t)
    · intro hlt'
      have hlt'' : a-m*q < m*2^bb := by exact_mod_cast hlt'
      refine IEnds.skip ⟨hc',by simp [nb,hm'],rfl,fun y hy4 => ?_,q,?_,hq,?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]
        rw [ob y (by omega),hy y hy4]
      · simp [Function.update_apply,b4]
      · simp [Function.update_apply,b5]
      · rw [show L-(j+1) = bb by omega]; omega
    · intro hge
      have hge' : m*2^bb ≤ a-m*q := by
        have : ¬ ((a-m*q : ℕ) : ℤ) < ((m*2^bb : ℕ) : ℤ) := hge
        exact_mod_cast not_lt.mp this
      have hq' : m*(q+2^bb) ≤ a := by rw [Nat.mul_add]; omega
      refine IEnds.setI (IPR.subN (IPR.var (r := r') (lim := lim) b5) (IPR.var b7) hge'
        (hwL _ (by omega))) (by l2t) fun σb c5 oc nc => ?_
      have c4 : σb.loc 4 = q := by rw [oc 4 (by omega),b4]
      have eq4 : IPR lim σb r' (v 4 +' M (v 2 +' (v 3 -' k 1 -' v 6))) (((q+2^bb : ℕ)) : ℤ) :=
        IPR.addN (IPR.var c4) (mkL σb (by rw [oc 2 (by omega),ob 2 (by omega),l2])
          (by rw [oc 3 (by omega),ob 3 (by omega),l3]) (by rw [oc 6 (by omega),hc'])
          (by rw [nc,nb,hm'])) (hwL _ (by
            have : 2^bb*1 ≤ 2^bb*m := Nat.mul_le_mul_left _ hm
            nlinarith))
      refine IEnds.setLP eq4 (by l2t) fun σc d4 od nd => ?_
      refine ⟨by rw [od 6 (by omega),oc 6 (by omega),hc'],by simp [nd,nc,nb,hm'],rfl,
        fun y hy4 => ?_,q+2^bb,?_,hq',?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]
        rw [od y (by omega),oc y (by omega),ob y (by omega),hy y hy4]
      · simp [Function.update_apply,d4]
      · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]
        rw [od 5 (by omega),c5]
        congr 1
        rw [Nat.mul_add]; omega
      · have : m*2^(L-j) = m*2^bb+m*2^bb := by rw [hpow]; ring
        rw [show L-(j+1) = bb by omega,Nat.mul_add]; omega
  · rintro σ' r' hc ⟨hm',rfl,hy,q,h4,hq,h5,hlt⟩
    refine ⟨hm',rfl,?_⟩
    rw [h4]
    have hlt' : a < m*q+m := by simpa using hlt
    have hd : a/m = q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hd]
  · rintro j σ' r' - - ⟨-,-,hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 3 (by omega),f3],trivial⟩
  · rintro σ' r' ⟨hm',rfl,h4⟩
    exact IEnds.setLP (IPR.var h4) (by l2t)
      fun σx x0 ox nx => ⟨x0,by rw [nx,hm'],rfl⟩

/-- (part) The bits of `val < 2^L`. -/
theorem l2wp_bits_imeets {p : ℕ} (hP : P[p]? = some l2wpBitsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {val L pw dst : ℕ} (hv : val < 2^L)
    (hpw : ∀ b < L, μ (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r)
    (hroom : pw+L ≤ lim.space) (hdst : dst+L ≤ lim.space) (hsep : pw+L ≤ dst ∨ dst+L ≤ pw)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hw : ((2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(val : ℤ),(L : ℤ),(pw : ℤ),(dst : ℤ)] μ r (l2wpBitsTime L)
      (fun _ μ' r' => (∀ b < L, μ' (dst+b) = (l2wpBit val b : ℤ)) ∧
        (∀ z, Outside dst L z → μ' z = μ z) ∧ r ⊆ r' ∧ ∀ b < L, ((dst+b : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  have hwL : ∀ z : ℕ, z ≤ 2^L → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hLs : (L : ℤ) ≤ lim.word := hsps L (by omega)
  have h1L : 1 ≤ 2^L := Nat.one_le_two_pow
  set σ0 : State := ⟨frame [(val : ℤ),(L : ℤ),(pw : ℤ),(dst : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = val := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = L := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = dst := by simp [hσ0,frame]
  unfold l2wpBitsBody
  refine IEnds.setI (IPR.var (r := r) (lim := lim) (z := (val : ℤ)) f0) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.thenI (L*(1+25+7)+1+5) (IEnds.for (i := 5) (hi := v 1) (b := 25) (n := L)
    (Q := fun σ' r' => (∀ b < L, σ'.mem (dst+b) = (l2wpBit val b : ℤ) ∧ ((dst+b : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside dst L z → σ'.mem z = μ z) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 4, σ'.loc y = σ0.loc y) ∧ σ'.loc 4 = ((val%2^(L-j) : ℕ) : ℤ) ∧
      (∀ b < L, L-j ≤ b → σ'.mem (dst+b) = (l2wpBit val b : ℤ) ∧ ((dst+b : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside dst L z → σ'.mem z = μ z) ∧ r ⊆ r') ?_ ?_ ?_ ?_ hLs (by l2t))
    (by l2t) ?_
  · refine ⟨fun y hy4 => ?_,?_,fun b hb hb' => by omega,fun z _ => by simp [n1,hσ0],subset_rfl⟩
    · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,ite_false,a1,Nat.sub_zero]
      rw [Nat.mod_eq_of_lt hv]
  · rintro j σ' r' hj hc ⟨hy,h4,hmem,hout,hsub⟩
    have l1 : σ'.loc 1 = L := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = pw := by rw [hy 2 (by omega),f2]
    have l3 : σ'.loc 3 = dst := by rw [hy 3 (by omega),f3]
    set bb := L-1-j with hbb
    have hb : bb < L := by omega
    have hLj : L-j = bb+1 := by omega
    have hLj' : L-(j+1) = bb := by omega
    have e6 := IPR.subN (IPR.subN (r := r') (IPR.var (lim := lim) (σ := σ') l1)
      (IPR.const (n := 1) (hwL 1 h1L)) (by omega) hLs) (IPR.var (lim := lim) (σ := σ') (r := r') hc)
      (by omega) (hsps _ (by omega))
    rw [← hbb] at e6
    refine IEnds.setI e6 (by l2t) fun σa b6 ob nb => ?_
    have a2 : σa.loc 2 = pw := by rw [ob 2 (by omega),l2]
    have a3 : σa.loc 3 = dst := by rw [ob 3 (by omega),l3]
    have hpwv : σa.mem (pw+bb) = ((2^bb : ℕ) : ℤ) := by
      rw [nb,hout _ (by unfold Outside; omega)]; exact (hpw bb hb).1
    have mkP : ∀ σx : State, σx.loc 2 = pw → σx.loc 6 = bb → σx.mem (pw+bb) = ((2^bb : ℕ) : ℤ) →
        IPR lim σx r' (M (v 2 +' v 6)) ((2^bb : ℕ) : ℤ) := fun σx x2 x6 xm =>
      IPR.load (IPR.addN (IPR.var x2) (IPR.var x6) (hsps _ (by omega))) (by omega) xm
        (hsub (hpw bb hb).2)
    have rest : σa.loc 4 = ((val%2^(bb+1) : ℕ) : ℤ) := by rw [ob 4 (by omega),h4,hLj]
    have hstep := l2wp_bitStep val bb
    have hmb : val%2^bb < 2^bb := Nat.mod_lt _ (by positivity)
    have hbit1 : l2wpBit val bb ≤ 1 := by unfold l2wpBit; split <;> omega
    have eA : IPR lim σa r' (v 3 +' v 6) ((dst+bb : ℕ) : ℤ) :=
      IPR.addN (IPR.var a3) (IPR.var b6) (hsps _ (by omega))
    refine IEnds.iteL (ICR.lt (IPR.var (r := r') (lim := lim) rest) (mkP σa a2 b6 hpwv)) ?_ ?_
      (by l2t)
    · intro hlt
      have hlt' : val%2^(bb+1) < 2^bb := by exact_mod_cast hlt
      have hbit : l2wpBit val bb = 0 := by
        rcases Nat.eq_zero_or_pos (l2wpBit val bb) with h|h
        · exact h
        · exfalso; rw [hstep] at hlt'
          have := Nat.mul_le_mul_left (2^bb) (show 1 ≤ l2wpBit val bb from h)
          rw [Nat.mul_one] at this; omega
      refine IEnds.storeLP eA (IPR.const (n := 0) (hwL 0 (by omega))) (by omega)
        (by l2t) fun σb ol hb1 hb2 => ?_
      refine ⟨by rw [ol,ob 5 (by omega),hc],fun y hy4 => ?_,?_,fun b' hb' hb'' => ?_,
        fun z hz => ?_,hsub.trans ((Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,if_false,ol]
        rw [ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,if_false,ol,rest,hLj']
        rw [hstep,hbit]; simp
      · by_cases he : b' = bb
        · subst he; rw [hb1,hbit]; exact ⟨rfl,Set.mem_insert _ _⟩
        · rw [hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem b' hb' (by omega)
          exact ⟨m1,Set.mem_insert_of_mem _ m2⟩
      · rw [hb2 _ (by unfold Outside at hz; omega),nb]; exact hout z hz
    · intro hge
      have hge' : 2^bb ≤ val%2^(bb+1) := by exact_mod_cast not_lt.mp hge
      have hbit : l2wpBit val bb = 1 := by
        rcases Nat.eq_zero_or_pos (l2wpBit val bb) with h|h
        · exfalso; rw [hstep,h] at hge'; omega
        · omega
      refine IEnds.storeI eA (IPR.const (n := 1) (hwL 1 h1L)) (by omega)
        (by l2t) fun σb ol hb1 hb2 => ?_
      have rest' : σb.loc 4 = ((val%2^(bb+1) : ℕ) : ℤ) := by rw [ol,rest]
      have hpwv' : σb.mem (pw+bb) = ((2^bb : ℕ) : ℤ) := by rw [hb2 _ (by omega),hpwv]
      refine IEnds.setLP (IPR.subN (IPR.var (r := insert ((dst+bb : ℕ) : ℤ) r') (lim := lim) rest')
        ((mkP σb (by rw [ol,a2]) (by rw [ol,b6]) hpwv').mono (Set.subset_insert _ _)) hge'
        (hwL _ (by have := Nat.mod_lt val (show 0 < 2^(bb+1) by positivity)
                   have : 2^(bb+1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
                   omega)))
        (by l2t) fun σc d4 od nd => ?_
      refine ⟨by rw [od 5 (by omega),ol,ob 5 (by omega),hc],fun y hy4 => ?_,?_,
        fun b' hb' hb'' => ?_,fun z hz => ?_,hsub.trans ((Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]
        rw [od y (by omega),ol,ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,if_false,d4,hLj']
        rw [hstep,hbit]; congr 1; omega
      · by_cases he : b' = bb
        · subst he; rw [nd,hb1,hbit]; exact ⟨rfl,Set.mem_insert _ _⟩
        · rw [nd,hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem b' hb' (by omega)
          exact ⟨m1,Set.mem_insert_of_mem _ m2⟩
      · rw [nd,hb2 _ (by unfold Outside at hz; omega),nb]; exact hout z hz
  · rintro σ' r' hc ⟨hy,h4,hmem,hout,hsub⟩
    exact ⟨fun b hb => hmem b hb (by omega),hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 1 (by omega),f1],trivial⟩
  · rintro σ' r' ⟨hmem,hout,hsub⟩
    exact IEnds.setLP (IPR.const (n := 0) (hwL 0 (by omega))) (by l2t)
      fun σx x0 ox nx => ⟨fun b hb => by rw [nx]; exact (hmem b hb).1,fun z hz => by rw [nx]; exact hout z hz,
        hsub,fun b hb => (hmem b hb).2⟩

/-- (part) The complement columns of a bit array, descending. -/
theorem l2wp_cols_imeets {p : ℕ} (hP : P[p]? = some l2wpColsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {mb W cb : ℕ} (m : ℕ)
    (hmb : ∀ c < W, μ (mb+c) = (l2wpBit m c : ℤ) ∧ ((mb+c : ℕ) : ℤ) ∈ r)
    (hroom : mb+W ≤ lim.space) (hcb : cb+W ≤ lim.space) (hsep : mb+W ≤ cb ∨ cb+W ≤ mb)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hc : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mb : ℤ),(W : ℤ),(cb : ℤ)] μ r (l2wpColsTime W)
      (fun ret μ' r' =>
        ret = (((List.range W).reverse.filter fun c => !m.testBit c).length : ℤ) ∧
        (∀ t (ht : t < ((List.range W).reverse.filter fun c => !m.testBit c).length),
          μ' (cb+t) = (((List.range W).reverse.filter fun c => !m.testBit c)[t] : ℤ)) ∧
        (∀ z, Outside cb ((List.range W).reverse.filter fun c => !m.testBit c).length z →
          μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ t < ((List.range W).reverse.filter fun c => !m.testBit c).length,
          ((cb+t : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  set CP : ℕ → List ℕ := fun j => ((List.range W).reverse.take j).filter (fun c => !m.testBit c)
    with hCP
  have hLW : ((List.range W).reverse.filter fun c => !m.testBit c) = CP W := by
    simp only [hCP,List.take_of_length_le (show (List.range W).reverse.length ≤ W by simp)]
  rw [hLW]
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hWs : W ≤ lim.space := by omega
  have hlen : ∀ j, (CP j).length ≤ min j W := fun j => l2wp_colsLen m W j
  set σ0 : State := ⟨frame [(mb : ℤ),(W : ℤ),(cb : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = mb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = W := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = cb := by simp [hσ0,frame]
  unfold l2wpColsBody
  refine IEnds.setI (IPR.const (r := r) (σ := σ0) (n := 0) (hsps 0 (by omega))) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.thenI (W*(1+25+7)+1+5) (IEnds.for (i := 4) (hi := v 1) (b := 25) (n := W)
    (Q := fun σ' r' => σ'.loc 3 = (CP W).length ∧
      (∀ t < (CP W).length, σ'.mem (cb+t) = ((CP W).getD t 0 : ℤ) ∧ ((cb+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside cb (CP W).length z → σ'.mem z = μ z) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 3, σ'.loc y = σ0.loc y) ∧ σ'.loc 3 = (CP j).length ∧
      (∀ t < (CP j).length, σ'.mem (cb+t) = ((CP j).getD t 0 : ℤ) ∧ ((cb+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside cb (CP j).length z → σ'.mem z = μ z) ∧ r ⊆ r') ?_ ?_ ?_ ?_
    (hsps W hWs) (by l2t)) (by l2t) ?_
  · refine ⟨fun y hy4 => ?_,?_,fun t ht => by simp [hCP] at ht,fun z _ => by simp [n1,hσ0],
      subset_rfl⟩
    · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,a1]
      simp [hCP]
  · rintro j σ' r' hj hc ⟨hy,h3,hmem,hout,hsub⟩
    have l0 : σ'.loc 0 = mb := by rw [hy 0 (by omega),f0]
    have l1 : σ'.loc 1 = W := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = cb := by rw [hy 2 (by omega),f2]
    have hlj := hlen j
    have e5 := IPR.subN (IPR.subN (r := r') (IPR.var (lim := lim) (σ := σ') l1)
      (IPR.const (n := 1) (hsps 1 (by omega))) (by omega) (hsps W hWs))
      (IPR.var (lim := lim) (σ := σ') (r := r') hc) (by omega) (hsps _ (by omega))
    rw [show W-1-j = W-1-j from rfl] at e5
    refine IEnds.setI e5 (by l2t) fun σa b5 ob nb => ?_
    have hc' : σa.loc 4 = j := by rw [ob 4 (by omega),hc]
    have hcell : σa.mem (mb+(W-1-j)) = (l2wpBit m (W-1-j) : ℤ) := by
      rw [nb,hout _ (by unfold Outside; omega)]; exact (hmb _ (by omega)).1
    have eM : IPR lim σa r' (M (v 0 +' v 5)) (l2wpBit m (W-1-j) : ℤ) :=
      IPR.load (IPR.addN (IPR.var (by rw [ob 0 (by omega),l0])) (IPR.var b5) (hsps _ (by omega)))
        (by omega) hcell (hsub (hmb _ (by omega)).2)
    have hstep := l2wp_colsStep m W j hj
    refine IEnds.iteL (ICR.eq eM (IPR.const (n := 0) (hsps 0 (by omega)))) ?_ ?_ (by l2t)
    · intro h0
      have hb : m.testBit (W-1-j) = false := by
        unfold l2wpBit at h0; split at h0 <;> simp_all
      have hCPs : CP (j+1) = CP j ++ [W-1-j] := by simp only [hCP] at hstep ⊢; rw [hstep,hb]; rfl
      have b3 : σa.loc 3 = (CP j).length := by rw [ob 3 (by omega),h3]
      refine IEnds.storeI (b := cb+(CP j).length)
        (IPR.addN (IPR.var (by rw [ob 2 (by omega),l2])) (IPR.var b3) (hsps _ (by omega)))
        (IPR.var b5) (by omega) (by l2t) fun σb ol hb1 hb2 => ?_
      have c3 : σb.loc 3 = (CP j).length := by rw [ol,b3]
      refine IEnds.setLP (IPR.addN (IPR.var c3) (IPR.const (n := 1) (hsps 1 (by omega)))
        (hsps _ (by omega))) (by l2t) fun σc d3 od nd => ?_
      refine ⟨by rw [od 4 (by omega),ol,hc'],fun y hy4 => ?_,?_,fun t ht => ?_,fun z hz => ?_,
        hsub.trans (Set.subset_insert _ _)⟩
      · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]
        rw [od y (by omega),ol,ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,d3,hCPs,
          List.length_append,List.length_singleton]
      · rw [hCPs,List.length_append,List.length_singleton] at ht
        rw [nd,hCPs]
        by_cases he : t = (CP j).length
        · subst he
          rw [hb1]
          refine ⟨?_,Set.mem_insert _ _⟩
          simp
        · rw [hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem t (by omega)
          refine ⟨?_,Set.mem_insert_of_mem _ m2⟩
          rw [m1,List.getD_append _ _ _ _ (by omega)]
      · rw [hCPs,List.length_append,List.length_singleton] at hz
        rw [nd,hb2 _ (by unfold Outside at hz; omega),nb]
        exact hout z (by unfold Outside at hz ⊢; omega)
    · intro h0
      have hb : m.testBit (W-1-j) = true := by
        unfold l2wpBit at h0; split at h0 <;> simp_all
      have hCPs : CP (j+1) = CP j := by simp only [hCP] at hstep ⊢; rw [hstep,hb]; simp
      refine IEnds.skip ⟨by rw [hc'],fun y hy4 => ?_,?_,fun t ht => ?_,fun z hz => ?_,hsub⟩
      · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]
        rw [ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,hCPs]
        rw [ob 3 (by omega),h3]
      · rw [hCPs] at ht ⊢; simp only; rw [nb]; exact hmem t ht
      · rw [hCPs] at hz; simp only; rw [nb]; exact hout z hz
  · rintro σ' r' hc ⟨-,h3,hmem,hout,hsub⟩
    exact ⟨h3,hmem,hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 1 (by omega),f1],trivial⟩
  · rintro σ' r' ⟨h3,hmem,hout,hsub⟩
    exact IEnds.setLP (IPR.var h3) (by l2t) fun σx x0 ox nx => ⟨x0,
      fun t ht => by rw [nx,(hmem t ht).1,List.getD_eq_getElem],
      fun z hz => by rw [nx]; exact hout z hz,hsub,fun t ht => (hmem t ht).2⟩

/-- The sign procedure on explicit addresses. -/
theorem l2wp_signs_gen {p : ℕ} (hP : P[p]? = some l2wpSignsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xi W kk cbA bbA d1 d2 : ℕ} (gg : ℕ → ℕ → ℕ) (cl bb : ℕ → ℕ)
    (hG : ∀ i < kk, ∀ c < W, μ (xi+i*W+c) = (gg i c : ℤ) ∧ gg i c ≤ 1 ∧
      ((xi+i*W+c : ℕ) : ℤ) ∈ r)
    (hcl : ∀ j < kk, μ (cbA+j) = (cl j : ℤ) ∧ cl j < W ∧ ((cbA+j : ℕ) : ℤ) ∈ r)
    (hbb : ∀ i < kk, μ (bbA+i) = (bb i : ℤ) ∧ bb i ≤ 1 ∧ ((bbA+i : ℕ) : ℤ) ∈ r)
    (hD : ∀ y, (d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk) →
      (y < xi ∨ xi+kk*W ≤ y) ∧ (y < cbA ∨ cbA+kk ≤ y) ∧ (y < bbA ∨ bbA+kk ≤ y))
    (hdd : d1 = d2 ∨ d1+kk ≤ d2 ∨ d2+kk ≤ d1)
    (hxs : xi+kk*W ≤ lim.space) (hd1 : d1+kk ≤ lim.space) (hd2 : d2+kk ≤ lim.space)
    (hcs : cbA+kk ≤ lim.space) (hbs : bbA+kk ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(xi : ℤ),(W : ℤ),(kk : ℤ),(cbA : ℤ),(bbA : ℤ),(d1 : ℤ),(d2 : ℤ)] μ r
      (l2wpSignsTime kk) (fun _ μ' r' =>
        (∀ j < kk, μ' (d1+j) = (((∑ i ∈ Finset.range kk, gg i (cl j)*bb i)%2 : ℕ) : ℤ) ∧
          μ' (d2+j) = (((∑ i ∈ Finset.range kk, gg i (cl j)*bb i)%2 : ℕ) : ℤ)) ∧
        (∀ y, ¬ ((d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk)) → μ' y = μ y) ∧ r ⊆ r' ∧
        ∀ j < kk, ((d1+j : ℕ) : ℤ) ∈ r' ∧ ((d2+j : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwk : ∀ z : ℕ, z ≤ 2 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 2 := by exact_mod_cast hz
    omega
  set s : ℕ → ℕ → ℕ := fun j i => (∑ t ∈ Finset.range i, gg t (cl j)*bb t)%2 with hs
  have hs1 : ∀ j i, s j i ≤ 1 := fun j i => by simp only [hs]; omega
  have hsucc : ∀ j i, s j (i+1) = (s j i+gg i (cl j)*bb i)%2 := fun j i => by
    simp only [hs,Finset.sum_range_succ]; omega
  have hxiW : ∀ i < kk, ∀ c < W, xi+i*W+c < xi+kk*W := fun i hi c hc => by
    have : (i+1)*W ≤ kk*W := Nat.mul_le_mul_right _ hi
    nlinarith
  set Dst : ℕ → Prop := fun y => (d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk) with hDst
  set σ0 : State := ⟨frame [(xi : ℤ),(W : ℤ),(kk : ℤ),(cbA : ℤ),(bbA : ℤ),(d1 : ℤ),(d2 : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = xi := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = W := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = cbA := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = bbA := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = d1 := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = d2 := by simp [hσ0,frame]
  unfold l2wpSignsBody
  have htime : 30*kk*kk+33*kk+6+2 ≤ l2wpSignsTime kk := by unfold l2wpSignsTime; nlinarith
  refine IEnds.thenI (30*kk*kk+33*kk+6) (IEnds.for (i := 7) (hi := v 2) (b := 30*kk+25)
    (n := kk)
    (Q := fun σ' r' => (∀ j < kk, σ'.mem (d1+j) = (s j kk : ℤ) ∧ σ'.mem (d2+j) = (s j kk : ℤ) ∧
        ((d1+j : ℕ) : ℤ) ∈ r' ∧ ((d2+j : ℕ) : ℤ) ∈ r') ∧
      (∀ y, ¬ Dst y → σ'.mem y = μ y) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 7, σ'.loc y = σ0.loc y) ∧
      (∀ j' < j, σ'.mem (d1+j') = (s j' kk : ℤ) ∧ σ'.mem (d2+j') = (s j' kk : ℤ) ∧
        ((d1+j' : ℕ) : ℤ) ∈ r' ∧ ((d2+j' : ℕ) : ℤ) ∈ r') ∧
      (∀ y, ¬ Dst y → σ'.mem y = μ y) ∧ r ⊆ r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
    (by simp only [Expr.cost]; nlinarith)) (by omega) ?_
  · refine ⟨fun y hy => ?_,fun j' hj' => by omega,fun y _ => rfl,subset_rfl⟩
    simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]
  · rintro j σ' r' hj hc ⟨hy,hdone,hout,hsub⟩
    have l : ∀ y < 7, σ'.loc y = σ0.loc y := hy
    have hcj := hcl j hj
    have hcm : σ'.mem (cbA+j) = (cl j : ℤ) := by
      rw [hout _ (fun h => by have := (hD _ h).2.1; omega)]; exact hcj.1
    have e10 : IPR lim σ' r' (M (v 3 +' v 7)) (cl j : ℤ) :=
      IPR.load (IPR.addN (IPR.var (by rw [l 3 (by omega),f3])) (IPR.var hc) (hsps _ (by omega)))
        (by omega) hcm (hsub hcj.2.2)
    refine IEnds.setI e10 (by simp only [Expr.cost,Cond.cost]; omega) fun σa a10 oa na => ?_
    refine IEnds.setI (IPR.const (r := r') (σ := σa) (n := 0) (hwk 0 (by omega)))
      (by simp only [Expr.cost,Cond.cost]; omega) fun σb b8 ob nb => ?_
    have lb : ∀ y < 7, σb.loc y = σ0.loc y := fun y hy' => by
      rw [ob y (by omega),oa y (by omega),l y hy']
    have lb7 : σb.loc 7 = j := by rw [ob 7 (by omega),oa 7 (by omega),hc]
    have lb10 : σb.loc 10 = cl j := by rw [ob 10 (by omega),a10]
    have mb : σb.mem = σ'.mem := by rw [nb,na]
    refine IEnds.thenI (30*kk+6) (IEnds.for (i := 9) (hi := v 2) (b := 22) (n := kk)
      (Q := fun σ'' r'' => (∀ y < 7, σ''.loc y = σ0.loc y) ∧ σ''.loc 7 = j ∧
        σ''.loc 8 = (s j kk : ℤ) ∧ σ''.mem = σ'.mem ∧ r'' = r')
      (fun i σ'' r'' => (∀ y < 7, σ''.loc y = σ0.loc y) ∧ σ''.loc 7 = j ∧ σ''.loc 10 = cl j ∧
        σ''.loc 8 = (s j i : ℤ) ∧ σ''.mem = σ'.mem ∧ r'' = r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
      (by simp only [Expr.cost,Cond.cost]; omega)) (by simp only [Expr.cost,Cond.cost]; omega) ?_
    · refine ⟨fun y hy' => ?_,?_,?_,?_,mb,rfl⟩
      · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]; exact lb y hy'
      · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]; exact lb7
      · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]; exact lb10
      · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,b8]
        simp [hs]
    · rintro i σ'' r'' hi hci ⟨ly,l7,l10,l8,lm,hr⟩
      subst r''
      obtain ⟨g1,g2,g3⟩ := hG i hi (cl j) hcj.2.1
      obtain ⟨c1,c2,c3⟩ := hbb i hi
      have hgm : σ''.mem (xi+i*W+cl j) = (gg i (cl j) : ℤ) := by
        rw [lm,hout _ (fun h => by have := (hD _ h).1; have := hxiW i hi _ hcj.2.1; omega)]
        exact g1
      have hbm : σ''.mem (bbA+i) = (bb i : ℤ) := by
        rw [lm,hout _ (fun h => by have := (hD _ h).2.2; omega)]; exact c1
      have hgb : gg i (cl j)*bb i ≤ 1 := by nlinarith
      have hiW : i*W ≤ kk*W := Nat.mul_le_mul_right _ hi.le
      have eA : IPR lim σ'' r' (v 0 +' v 9 *' v 1 +' v 10) ((xi+i*W+cl j : ℕ) : ℤ) :=
        IPR.addN (IPR.addN (IPR.var (by rw [ly 0 (by omega),f0]))
          (IPR.mulN (IPR.var hci) (IPR.var (by rw [ly 1 (by omega),f1])) (hsps _ (by omega)))
          (hsps _ (by omega))) (IPR.var l10) (hsps _ (by have := hxiW i hi _ hcj.2.1; omega))
      have eP : IPR lim σ'' r' (M (v 0 +' v 9 *' v 1 +' v 10) *' M (v 4 +' v 9))
          ((gg i (cl j)*bb i : ℕ) : ℤ) :=
        IPR.mulN (IPR.load eA (by have := hxiW i hi _ hcj.2.1; omega) hgm (hsub g3))
          (IPR.load (IPR.addN (IPR.var (by rw [ly 4 (by omega),f4])) (IPR.var hci)
            (hsps _ (by omega))) (by omega) hbm (hsub c3)) (hwk _ (by omega))
      refine IEnds.iteL (ICR.lt (IPR.const (n := 0) (hwk 0 (by omega))) eP) ?_ ?_
        (by simp only [Cond.cost,Expr.cost]; omega)
      · intro hpos
        have hpos' : gg i (cl j)*bb i = 1 := by
          have : 0 < gg i (cl j)*bb i := by exact_mod_cast hpos
          omega
        have hsj := hs1 j i
        refine IEnds.setLP (IPR.subN (IPR.const (n := 1) (hwk 1 (by omega))) (IPR.var l8)
          hsj (hwk 1 (by omega))) (by simp only [Expr.cost,Cond.cost]; omega) fun σc c8 oc nc => ?_
        refine ⟨by rw [oc 9 (by omega),hci],fun y hy' => ?_,?_,?_,?_,by rw [nc,lm],rfl⟩
        · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]
          rw [oc y (by omega),ly y hy']
        · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]
          rw [oc 7 (by omega),l7]
        · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]
          rw [oc 10 (by omega),l10]
        · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,c8]
          rw [hsucc,hpos']; congr 1; omega
      · intro hz
        have hz' : gg i (cl j)*bb i = 0 := by
          have : ¬ (0 : ℤ) < ((gg i (cl j)*bb i : ℕ) : ℤ) := hz
          omega
        refine IEnds.skip ⟨hci,fun y hy' => ?_,?_,?_,?_,lm,rfl⟩
        · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]; exact ly y hy'
        · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]; exact l7
        · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]; exact l10
        · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,l8]
          rw [hsucc,hz']; congr 1; have := hs1 j i; omega
    · rintro σ'' r'' - ⟨ly,l7,-,l8,lm,rfl⟩
      exact ⟨ly,l7,l8,lm,rfl⟩
    · rintro i σ'' r'' - - ⟨ly,-⟩
      exact ⟨trivial,by simp [Expr.val,ly 2 (by omega),f2],trivial⟩
    · rintro σc rc ⟨ly,l7,l8,lm,hr⟩
      subst rc
      have l5 : σc.loc 5 = ((d1 : ℕ) : ℤ) := by rw [ly 5 (by omega),f5]
      have l6 : σc.loc 6 = ((d2 : ℕ) : ℤ) := by rw [ly 6 (by omega),f6]
      have hDj1 : Dst (d1+j) := Or.inl ⟨by omega,by omega⟩
      have hDj2 : Dst (d2+j) := Or.inr ⟨by omega,by omega⟩
      refine IEnds.storeI (b := d1+j) (IPR.addN (IPR.var l5)
        (IPR.var l7) (hsps _ (by omega))) (IPR.var l8) (by omega)
        (by simp only [Expr.cost,Cond.cost]; omega) fun σd od d1m d1o => ?_
      have l6' : σd.loc 6 = ((d2 : ℕ) : ℤ) := by rw [od,l6]
      have l7' : σd.loc 7 = ((j : ℕ) : ℤ) := by rw [od,l7]
      have l8' : σd.loc 8 = ((s j kk : ℕ) : ℤ) := by rw [od,l8]
      refine IEnds.storeLP (b := d2+j) (IPR.addN (IPR.var l6')
        (IPR.var l7') (hsps _ (by omega))) (IPR.var l8') (by omega)
        (by simp only [Expr.cost,Cond.cost]; omega) fun σe oe d2m d2o => ?_
      have hne : ∀ j' < j, d1+j ≠ d1+j' ∧ d1+j ≠ d2+j' ∧ d2+j ≠ d1+j' ∧ d2+j ≠ d2+j' :=
        fun j' hj' => by rcases hdd with h|h|h <;> refine ⟨?_,?_,?_,?_⟩ <;> omega
      refine ⟨by rw [oe,od,l7],fun y hy' => ?_,fun j' hj' => ?_,fun y hy' => ?_,
        hsub.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]
        rw [oe,od,ly y hy']
      · by_cases he : j' = j
        · subst he
          have hv2 : σe.mem (d2+j') = (s j' kk : ℤ) := d2m
          have hv1 : σe.mem (d1+j') = (s j' kk : ℤ) := by
            by_cases h12 : d1 = d2
            · rw [h12]; exact hv2
            · rw [d2o _ (by omega),d1m]
          exact ⟨hv1,hv2,Set.mem_insert_of_mem _ (Set.mem_insert _ _),Set.mem_insert _ _⟩
        · have hj'' : j' < j := by omega
          obtain ⟨n1,n2,n3,n4⟩ := hne j' hj''
          obtain ⟨m1,m2,m3,m4⟩ := hdone j' hj''
          refine ⟨?_,?_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ m3),
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ m4)⟩
          · rw [d2o _ (Ne.symm n3),d1o _ (Ne.symm n1),lm]; exact m1
          · rw [d2o _ (Ne.symm n4),d1o _ (Ne.symm n2),lm]; exact m2
      · have a1 : y ≠ d1+j := fun h => hy' (h ▸ hDj1)
        have a2 : y ≠ d2+j := fun h => hy' (h ▸ hDj2)
        rw [d2o _ a2,d1o _ a1,lm]; exact hout y hy'
  · rintro σ' r' - ⟨-,hdone,hout,hsub⟩
    exact ⟨hdone,hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 2 (by omega),f2],trivial⟩
  · rintro σ' r' ⟨hdone,hout,hsub⟩
    refine IEnds.setLP (IPR.const (n := 0) (hwk 0 (by omega))) (by simp only [Expr.cost,Cond.cost]; omega)
      fun σx _ _ nx => ⟨fun j hj => ?_,fun y hy => by rw [nx]; exact hout y hy,
      hsub,fun j hj => ⟨(hdone j hj).2.2.1,(hdone j hj).2.2.2⟩⟩
    rw [nx]; exact ⟨(hdone j hj).1,(hdone j hj).2.1⟩

/-- (part) The signs of side `sd`: columns of `sd`, second labels of `!sd`. -/
theorem l2wp_signs_imeets {p : ℕ} (hP : P[p]? = some l2wpSignsBody) (c : L2wpCfg) (ok : c.Ok lim)
    {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) (sd : Bool) (cl bb : ℕ → ℕ)
    (hcl : ∀ j < c.G.k, μ (c.CB+c.sk sd+j) = (cl j : ℤ) ∧ cl j < c.G.W ∧
      ((c.CB+c.sk sd+j : ℕ) : ℤ) ∈ r)
    (hbb : ∀ i < c.G.k, μ (c.B2+c.sk (!sd)+i) = (bb i : ℤ) ∧ bb i ≤ 1 ∧
      ((c.B2+c.sk (!sd)+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d (c.sgnVals sd) μ r (l2wpSignsTime c.G.k) (fun _ μ' r' =>
      (∀ j < c.G.k,
        μ' (c.A2+c.sk sd+j) = (((∑ i ∈ Finset.range c.G.k, c.G.g i (cl j)*bb i)%2 : ℕ) : ℤ) ∧
        (sd = false →
          μ' (c.A2+2*c.G.k+j) = (((∑ i ∈ Finset.range c.G.k, c.G.g i (cl j)*bb i)%2 : ℕ) : ℤ))) ∧
      (∀ y, ¬ c.SgnW sd y → μ' y = μ y) ∧ r ⊆ r' ∧ ∀ y, c.SgnW sd y → (y : ℤ) ∈ r') := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hsk := c.sk_le sd
  have hsk' := c.sk_le (!sd)
  have hroom := ok.room
  have hxi := ok.xi
  have hkW := ok.kW
  have hd2 : c.A2+c.G.k ≤ c.A2+(if sd then c.G.k else 2*c.G.k) ∧
      c.A2+(if sd then c.G.k else 2*c.G.k) ≤ c.A2+2*c.G.k := by split <;> omega
  have hrc : c.pt ≤ c.rc := by omega
  have hmain := l2wp_signs_gen (p := p) (d := d) hP (μ := μ) (r := r) (xi := c.xi) (W := c.G.W)
    (kk := c.G.k) (cbA := c.CB+c.sk sd) (bbA := c.B2+c.sk (!sd)) (d1 := c.A2+c.sk sd)
    (d2 := c.A2+(if sd then c.G.k else 2*c.G.k)) c.G.g cl bb
    (fun i hi j hj => ⟨(hM.2.1 i hi j hj).1,ok.g i j,(hM.2.1 i hi j hj).2⟩) hcl hbb
    (fun y hy => by omega) (by cases sd <;> simp [L2wpCfg.sk] <;> omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ok.sp (by have := ok.big; omega)
  refine hmain.mono le_rfl fun _ μ' r' ⟨h1,h2,h3,h4⟩ => ⟨fun j hj => ⟨(h1 j hj).1,fun hs => ?_⟩,
    fun y hy => h2 y ?_,h3,fun y hy => ?_⟩
  · subst hs; simpa using (h1 j hj).2
  · intro hy'; apply hy
    cases sd <;> simp only [L2wpCfg.SgnW,L2wpCfg.sk,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,true_and,false_and,or_false] at hy' ⊢ <;> omega
  · cases sd
    · simp only [L2wpCfg.SgnW,L2wpCfg.sk,Bool.false_eq_true,if_false,true_and] at hy
      rcases hy with hy|hy
      · have := (h4 (y-c.A2) (by omega)).1
        simp only [L2wpCfg.sk,Bool.false_eq_true,if_false] at this
        rwa [show c.A2+0+(y-c.A2) = y by omega] at this
      · have := (h4 (y-(c.A2+2*c.G.k)) (by omega)).2
        simp only [Bool.false_eq_true,if_false] at this
        rwa [show c.A2+2*c.G.k+(y-(c.A2+2*c.G.k)) = y by omega] at this
    · simp only [L2wpCfg.SgnW,L2wpCfg.sk,if_true,Bool.true_eq_false,false_and,or_false] at hy
      have := (h4 (y-(c.A2+c.G.k)) (by omega)).1
      simp only [L2wpCfg.sk,if_true] at this
      rwa [show c.A2+c.G.k+(y-(c.A2+c.G.k)) = y by omega] at this

/-- The window test. -/
theorem l2wp_inside_iends {σ : State} {r : Set ℤ} {T : ℕ} {te : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {u st kk Win : ℕ} (hte : IPR lim σ r te (u : ℤ))
    (h6 : σ.loc 6 = st) (h2 : σ.loc 2 = kk) (h3 : σ.loc 3 = Win) (hu : u < kk) (hst : st < kk)
    (hw : ((2*kk : ℕ) : ℤ) ≤ lim.word) (hT : 2*te.cost+12 ≤ T)
    (hin : (u+kk-st)%kk < Win → IEnds lim P d s σ r (T-(2*te.cost+12)) Q)
    (hout : ¬ (u+kk-st)%kk < Win → Q σ r) :
    IEnds lim P d (l2wpInside te s) σ r T Q := by
  unfold l2wpInside
  have hwk : ∀ z : ℕ, z ≤ 2*kk → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  refine IEnds.iteL (ICR.lt hte (IPR.var h6)) (fun hlt => ?_) (fun hge => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hlt' : u < st := by exact_mod_cast hlt
    have hm : (u+kk-st)%kk = u+kk-st := Nat.mod_eq_of_lt (by omega)
    refine IEnds.iteL (ICR.lt (IPR.subN (IPR.addN hte (IPR.var h2) (hwk _ (by omega)))
      (IPR.var h6) (by omega) (hwk _ (by omega))) (IPR.var h3)) (fun hin' => ?_)
      (fun hout' => IEnds.skip (hout ?_)) (by simp only [Cond.cost,Expr.cost]; omega)
    · have : u+kk-st < Win := by exact_mod_cast hin'
      exact (hin (by rw [hm]; exact this)).mono (by simp only [Cond.cost,Expr.cost]; omega)
        (fun _ _ h => h)
    · rw [hm]; intro h; exact hout' (by exact_mod_cast h)
  · have hge' : st ≤ u := by have := not_lt.mp hge; exact_mod_cast this
    have hm : (u+kk-st)%kk = u-st := by
      rw [show u+kk-st = (u-st)+kk by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    refine IEnds.iteL (ICR.lt (IPR.subN hte (IPR.var h6) hge' (hwk _ (by omega))) (IPR.var h3))
      (fun hin' => ?_) (fun hout' => IEnds.skip (hout ?_))
      (by simp only [Cond.cost,Expr.cost]; omega)
    · have : u-st < Win := by exact_mod_cast hin'
      exact (hin (by rw [hm]; exact this)).mono (by simp only [Cond.cost,Expr.cost]; omega)
        (fun _ _ h => h)
    · rw [hm]; intro h; exact hout' (by exact_mod_cast h)

/-- One digit of a key code. -/
theorem l2wp_dig_iends {σ : State} {r : Set ℤ} {T : ℕ} {F S : ℕ → ℕ} {kk Win st t : ℕ}
    (opp : Bool) (h2 : σ.loc 2 = kk) (h3 : σ.loc 3 = Win)
    (h5 : σ.loc 5 = ((if opp then 1 else 0 : ℕ) : ℤ)) (h6 : σ.loc 6 = st)
    (h9 : σ.loc 9 = t) (h10 : σ.loc 10 = F t) (h11 : σ.loc 11 = S t)
    (h12 : σ.loc 12 = ((F t+2*S t : ℕ) : ℤ)) (ht : t < 2*kk) (hst : st < kk)
    (hw : ((2*kk : ℕ) : ℤ) ≤ lim.word) (hS : S t ≤ 1) (h4 : (4 : ℤ) ≤ lim.word) (hT : 40 ≤ T) :
    IEnds lim P d (.ite (v 9 <' v 2)
      (.ite (v 5 =' k 0) (l2wpInside (v 9) (.set 12 (v 10))) .skip)
      (.ite (v 5 =' k 1) (l2wpInside (v 9 -' v 2) (.set 12 (k 2 *' v 11))) .skip)) σ r T
      (fun σ' r' => σ'.loc 12 = (l2wpDig F S kk Win opp st t : ℤ) ∧
        (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hstm : st%kk = st := Nat.mod_eq_of_lt hst
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  have hwk2 : ∀ z : ℕ, z ≤ 2*kk → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  refine IEnds.iteL (ICR.lt (IPR.var h9) (IPR.var h2)) (fun hlt => ?_) (fun hge => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hlt' : t < kk := by exact_mod_cast hlt
    refine IEnds.iteL (ICR.eq (IPR.var h5) (IPR.const (n := 0) (hwk 0 (by omega))))
      (fun he => ?_) (fun hne => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hopp : opp = false := by cases opp <;> simp_all
      subst hopp
      refine l2wp_inside_iends (IPR.var h9) h6 h2 h3 hlt' hst hw
        (by simp only [Cond.cost,Expr.cost]; omega) (fun hin => ?_)
        (fun hout => ⟨?_,fun y _ => rfl,rfl,rfl⟩)
      · refine IEnds.setLP (IPR.var h10) (by simp only [Cond.cost,Expr.cost]; omega)
          fun σ' a o n => ⟨?_,o,n,rfl⟩
        rw [a]; simp [l2wpDig,hlt',hstm,hin]
      · rw [h12]; simp [l2wpDig,hlt',hstm,hout]
    · have hopp : opp = true := by cases opp <;> simp_all
      subst hopp
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h12]; simp [l2wpDig,hlt']
  · have hge' : kk ≤ t := by have := not_lt.mp hge; exact_mod_cast this
    refine IEnds.iteL (ICR.eq (IPR.var h5) (IPR.const (n := 1) (hwk 1 (by omega))))
      (fun he => ?_) (fun hne => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hopp : opp = true := by cases opp <;> simp_all
      subst hopp
      refine l2wp_inside_iends (u := t-kk) (IPR.subN (IPR.var h9) (IPR.var h2) hge'
        (hwk2 _ (by omega))) h6 h2 h3 (by omega) hst hw
        (by simp only [Cond.cost,Expr.cost]; omega) (fun hin => ?_)
        (fun hout => ⟨?_,fun y _ => rfl,rfl,rfl⟩)
      · refine IEnds.setLP (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega))) (IPR.var h11)
          (hwk _ (by omega))) (by simp only [Cond.cost,Expr.cost]; omega)
          fun σ' a o n => ⟨?_,o,n,rfl⟩
        rw [a]; simp [l2wpDig,show ¬ t < kk by omega,hstm,hin]
      · rw [h12]; simp [l2wpDig,show ¬ t < kk by omega,hstm,hout]
    · have hopp : opp = false := by cases opp <;> simp_all
      subst hopp
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h12]; simp [l2wpDig,show ¬ t < kk by omega]

set_option maxHeartbeats 1000000 in
/-- (part) One key code by Horner's rule. -/
theorem l2wp_key_imeets {p : ℕ} (hP : P[p]? = some l2wpKeyBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {A1 A2 kk Win st : ℕ} (sd opp : Bool) (F S : ℕ → ℕ)
    (hF : ∀ t < 2*kk, μ (A1+(if sd then kk else 0)+t) = (F t : ℤ) ∧ F t ≤ 1 ∧
      ((A1+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r)
    (hS : ∀ t < 2*kk, μ (A2+(if sd then kk else 0)+t) = (S t : ℤ) ∧ S t ≤ 1 ∧
      ((A2+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r)
    (hst : st < kk) (hroom : A1+3*kk ≤ lim.space ∧ A2+3*kk ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hw : ((4^(2*kk) : ℕ) : ℤ) ≤ lim.word)
    (hc : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(A1 : ℤ),(A2 : ℤ),(kk : ℤ),(Win : ℤ),(if sd then 1 else 0),
        (if opp then 1 else 0),(st : ℤ)] μ r (l2wpKeyTime kk)
      (fun ret μ' r' => ret = (l2wpKeyOf F S kk Win opp st : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hP ?_
  have h4w : (4 : ℤ) ≤ lim.word := hc
  set sdn : ℕ := if sd then 1 else 0 with hsdn
  set opn : ℕ := if opp then 1 else 0 with hopn
  have hsk : (if sd then kk else 0) = sdn*kk := by cases sd <;> simp [hsdn]
  have hsdn1 : sdn ≤ 1 := by cases sd <;> simp [hsdn]
  have hsdk : sdn*kk ≤ kk := by cases sd <;> simp [hsdn]
  set dig : ℕ → ℕ := fun t => l2wpDig F S kk Win opp st t with hdig
  set acc : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, dig (2*kk-j+i)*4^i with hacc
  have hdig3 : ∀ t < 2*kk, dig t ≤ 3 := fun t ht => by
    have := (hF t ht).2.1; have := (hS t ht).2.1
    simp only [hdig,l2wpDig]; split_ifs <;> omega
  have hacc_succ : ∀ j < 2*kk, acc (j+1) = 4*acc j+dig (2*kk-1-j) := by
    intro j hj
    simp only [hacc]
    rw [Finset.sum_range_succ',Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 2*kk-(j+1)+(i+1) = 2*kk-j+i by omega,pow_succ]; ring
    · simp [show 2*kk-(j+1) = 2*kk-1-j by omega]
  have hacc_lt : ∀ j ≤ 2*kk, acc j < 4^j := by
    intro j
    induction j with
    | zero => intro _; simp [hacc]
    | succ j ih =>
      intro hj
      rw [hacc_succ j (by omega),pow_succ]
      have := ih (by omega); have := hdig3 (2*kk-1-j) (by omega)
      omega
  have hacc_fin : acc (2*kk) = l2wpKeyOf F S kk Win opp st := by
    simp [hacc,hdig,l2wpKeyOf]
  have h4m : ∀ j ≤ 2*kk, 4^j ≤ 4^(2*kk) := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  have hkw : ∀ z : ℕ, z ≤ 4^(2*kk) → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have h2k : ((2*kk : ℕ) : ℤ) ≤ lim.word := hsps _ (by omega)
  set σ0 : State := ⟨frame [(A1 : ℤ),(A2 : ℤ),(kk : ℤ),(Win : ℤ),(if sd then 1 else 0),
    (if opp then 1 else 0),(st : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = A1 := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = A2 := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = Win := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = ((sdn : ℕ) : ℤ) := by cases sd <;> simp [hσ0,frame,hsdn]
  have f5 : σ0.loc 5 = ((opn : ℕ) : ℤ) := by cases opp <;> simp [hσ0,frame,hopn]
  have f6 : σ0.loc 6 = st := by simp [hσ0,frame]
  unfold l2wpKeyBody
  refine IEnds.setI (IPR.const (r := r) (σ := σ0) (n := 0) (hwk 0 (by omega)))
    (by simp only [Expr.cost,l2wpKeyTime]; omega) fun σ1 a1 o1 n1 => ?_
  have htime : 2*kk*(3+80+7)+3+5+4 ≤ l2wpKeyTime kk := by unfold l2wpKeyTime; omega
  refine IEnds.thenI (2*kk*(3+80+7)+3+5) (IEnds.for (i := 8) (hi := k 2 *' v 2) (b := 80)
    (n := 2*kk)
    (Q := fun σ' r' => σ'.loc 7 = (acc (2*kk) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j σ' r' => (∀ y < 7, σ'.loc y = σ0.loc y) ∧ σ'.loc 7 = (acc j : ℤ) ∧ σ'.mem = μ ∧
      r' = r) ?_ ?_ ?_ ?_ h2k (by simp only [Expr.cost]; omega))
    (by simp only [Expr.cost]; omega) ?_
  · refine ⟨fun y hy => ?_,?_,by simp [n1,hσ0],rfl⟩
    · simp only [Function.update_apply,show y ≠ 8 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (7 : ℕ) ≠ 8 by omega,ite_false,a1]; simp [hacc]
  · rintro j σ' r' hj hcj ⟨hy,h7,hm,hr⟩
    subst r'
    have l : ∀ y < 7, σ'.loc y = σ0.loc y := hy
    have l2 : σ'.loc 2 = kk := by rw [l 2 (by omega),f2]
    set t := 2*kk-1-j with ht
    have htk : t < 2*kk := by omega
    have e9 := IPR.subN (IPR.subN (r := r) (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega)))
      (IPR.var (lim := lim) (σ := σ') l2) h2k) (IPR.const (n := 1) (hwk 1 (by omega)))
      (by omega) h2k) (IPR.var (lim := lim) (σ := σ') (r := r) hcj) (by omega)
      (hsps _ (by omega))
    rw [← ht] at e9
    refine IEnds.setI e9 (by simp only [Expr.cost]; omega) fun σa a9 oa na => ?_
    have la : ∀ y < 7, σa.loc y = σ0.loc y := fun y hy' => by rw [oa y (by omega),l y hy']
    obtain ⟨F1,F2,F3⟩ := hF t htk
    obtain ⟨S1,S2,S3⟩ := hS t htk
    have eF : IPR lim σa r (M (v 0 +' v 4 *' v 2 +' v 9)) (F t : ℤ) := by
      refine IPR.load (z := A1+sdn*kk+t) (IPR.addN (IPR.addN (IPR.var (by rw [la 0 (by omega),f0]))
        (IPR.mulN (IPR.var (by rw [la 4 (by omega),f4])) (IPR.var (by rw [la 2 (by omega),f2]))
        (hsps _ (by omega))) (hsps _ (by omega))) (IPR.var a9) (hsps _ (by omega)))
        (by omega) (by rw [na,hm,← hsk]; exact F1) (by rw [← hsk]; exact F3)
    refine IEnds.setI eF (by simp only [Expr.cost]; omega) fun σb b10 ob nb => ?_
    have lb : ∀ y < 7, σb.loc y = σ0.loc y := fun y hy' => by rw [ob y (by omega),la y hy']
    have eS : IPR lim σb r (M (v 1 +' v 4 *' v 2 +' v 9)) (S t : ℤ) := by
      refine IPR.load (z := A2+sdn*kk+t) (IPR.addN (IPR.addN (IPR.var (by rw [lb 1 (by omega),f1]))
        (IPR.mulN (IPR.var (by rw [lb 4 (by omega),f4])) (IPR.var (by rw [lb 2 (by omega),f2]))
        (hsps _ (by omega))) (hsps _ (by omega))) (IPR.var (by rw [ob 9 (by omega),a9]))
        (hsps _ (by omega))) (by omega) (by rw [nb,na,hm,← hsk]; exact S1)
        (by rw [← hsk]; exact S3)
    refine IEnds.setI eS (by simp only [Expr.cost]; omega) fun σc c11 oc nc => ?_
    have lc : ∀ y < 7, σc.loc y = σ0.loc y := fun y hy' => by rw [oc y (by omega),lb y hy']
    have c10 : σc.loc 10 = F t := by rw [oc 10 (by omega),b10]
    refine IEnds.setI (IPR.addN (IPR.var c10) (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega)))
      (IPR.var c11) (hwk _ (by omega))) (hwk _ (by omega))) (by simp only [Expr.cost]; omega)
      fun σd d12 od nd => ?_
    have ld : ∀ y < 7, σd.loc y = σ0.loc y := fun y hy' => by rw [od y (by omega),lc y hy']
    refine IEnds.thenI 40 (l2wp_dig_iends (F := F) (S := S) (Win := Win) opp
      (by rw [ld 2 (by omega),f2]) (by rw [ld 3 (by omega),f3]) (by rw [ld 5 (by omega),f5])
      (by rw [ld 6 (by omega),f6]) (by rw [od 9 (by omega),oc 9 (by omega),ob 9 (by omega),a9])
      (by rw [od 10 (by omega),c10]) (by rw [od 11 (by omega),c11]) d12 htk hst h2k S2
      h4w le_rfl) (by simp only [Expr.cost]; omega) fun σe re ⟨e12,oe,ne,hre⟩ => ?_
    subst re
    have le7 : σe.loc 7 = (acc j : ℤ) := by
      rw [oe 7 (by omega),od 7 (by omega),oc 7 (by omega),ob 7 (by omega),oa 7 (by omega),h7]
    have hnext := hacc_succ j hj
    have hlt := hacc_lt (j+1) (by omega)
    have hval : 4*acc j+l2wpDig F S kk Win opp st t < 4^(2*kk) := by
      have := h4m (j+1) (by omega)
      have e : acc (j+1) = 4*acc j+l2wpDig F S kk Win opp st t := hnext
      omega
    refine IEnds.setLP (IPR.addN (IPR.mulN (IPR.const (n := 4) (hwk 4 le_rfl)) (IPR.var le7)
      (hkw _ (by omega))) (IPR.var e12) (hkw _ (by omega)))
      (by simp only [Expr.cost]; omega) fun σf f7 of nf => ?_
    refine ⟨by rw [of 8 (by omega),oe 8 (by omega),od 8 (by omega),oc 8 (by omega),
      ob 8 (by omega),oa 8 (by omega),hcj],fun y hy' => ?_,?_,by rw [nf,ne,nd,nc,nb,na,hm],rfl⟩
    · simp only [Function.update_apply,show y ≠ 8 by omega,ite_false]
      rw [of y (by omega),oe y (by omega),ld y hy']
    · simp only [Function.update_apply,show (7 : ℕ) ≠ 8 by omega,ite_false,f7]
      rw [hnext]
  · rintro σ' r' - ⟨-,h7,hm,hr⟩
    exact ⟨h7,hm,hr⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    have h := IPR.mulN (r := r') (IPR.const (σ := σ') (n := 2) (hwk 2 (by omega)))
      (IPR.var (lim := lim) (by rw [hy 2 (by omega),f2])) h2k
    exact ⟨h.1,h.2.1,h.2.2⟩
  · rintro σ' r' ⟨h7,hm,hr⟩
    exact IEnds.setLP (IPR.var h7) (by simp only [Expr.cost]; omega)
      fun σx x0 _ nx => ⟨by rw [x0,hacc_fin],by rw [nx,hm],hr⟩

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
# L2 writer, index stage, pairs: the entry prelude

The entry reads the setup record and the pass context and computes the layout registers
`3 … 33` (`l2wpRegs`). The register file is carried as one `L2wpRegsAt` statement (a `∀`), so
`omega` never sees the register equations.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The entry registers `0 … 33`. -/
def l2wpRegs (c : L2wpCfg) (rr lay stop s Mm a L : ℕ) : List ℕ :=
  [0,rr,c.pw,lay,stop,c.srt,c.xi,c.Bc,c.G.n,c.ab,s,c.p,Mm,c.G.W,c.G.k,a,c.G.side,c.G.K2,
    c.G.K4,c.G.width,c.G.Win,L,c.LP,c.pw,c.A1,c.A2,c.B2,c.MB,c.CB,c.pt,c.S,c.G.n*c.G.n,c.rc,c.E]

/-- Registers `1 … m-1` hold `vals`. -/
def L2wpRegsAt (vals : List ℕ) (m : ℕ) (loc : ℕ → ℤ) : Prop :=
  ∀ y, 1 ≤ y → y < m → loc y = ((vals.getD y 0 : ℕ) : ℤ)

theorem L2wpRegsAt.step {vals : List ℕ} {m : ℕ} {loc loc' : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (hx : loc' m = ((vals.getD m 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ m → loc' y = loc y) :
    L2wpRegsAt vals (m+1) loc' := by
  intro y h1 h2
  by_cases hy : y = m
  · subst hy; exact hx
  · rw [ho y hy]; exact h y h1 (by omega)

theorem L2wpRegsAt.mono {vals : List ℕ} {m m' : ℕ} {loc : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (hm : m' ≤ m) : L2wpRegsAt vals m' loc := fun y h1 h2 => h y h1 (by omega)

theorem L2wpRegsAt.frame {vals : List ℕ} {m : ℕ} {loc loc' : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (ho : ∀ y, y < m → loc' y = loc y) : L2wpRegsAt vals m loc' := fun y h1 h2 => by
  rw [ho y h2]; exact h y h1 h2

theorem L2wpRegsAt.reg {vals : List ℕ} {m : ℕ} {loc : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (y : ℕ) (h1 : 1 ≤ y) (h2 : y < m) {w : ℕ} (hw : vals.getD y 0 = w) : loc y = (w : ℤ) := by
  rw [h y h1 h2, hw]

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem L2wpRegsAt.ipr {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ}
    (h : L2wpRegsAt vals m σ.loc) (y : ℕ) (h1 : 1 ≤ y) (h2 : y < m) {w : ℕ}
    (hw : vals.getD y 0 = w) : IPR lim σ r (v y) (w : ℤ) :=
  IPR.var (h.reg y h1 h2 hw)

/-- `m := e ; rest` extends the register file. -/
theorem l2wp_setR {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} {e : Expr} {w : ℕ} (hR : L2wpRegsAt vals m σ.loc)
    (he : IPR lim σ r e (w : ℤ)) (hv : vals.getD m 0 = w) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt vals (m+1) σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set m e ;; rest) σ r T Q :=
  IEnds.setI he hT fun σ' a o n => h σ' (hR.step (by rw [a,hv]) o) n

/-- `m := call p args ; rest` extends the register file. -/
theorem l2wp_callR {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T p T' : ℕ} {args : List Expr} {vs : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {w : ℕ} (hR : L2wpRegsAt vals m σ.loc)
    (hp : IMeets lim P p (d+1) vs σ.mem r T' R)
    (hRet : ∀ ret μ' r', R ret μ' r' → ret = (w : ℤ) ∧ μ' = σ.mem ∧ r ⊆ r')
    (hargs : List.Forall₂ (IPR lim σ r) args vs) (hd : d < lim.depth) (hv : vals.getD m 0 = w)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals (m+1) σ'.loc → σ'.mem = σ.mem → r ⊆ r' →
      IEnds lim P d rest σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args m ;; rest) σ r T Q :=
  IEnds.callI hp hargs hd hT fun ret μ' r' hR' σ' a o n => by
    obtain ⟨h1,h2,h3⟩ := hRet _ _ _ hR'
    exact h σ' r' (hR.step (by rw [a,h1,hv]) o) (by rw [n,h2]) h3

/-! ## Bridges for the layout primitives -/

theorem l2wp_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p d [(s : ℤ),q] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(s : ℤ),q] μ (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcClog4_ends hB hB4 hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_ceil_imeets {p M T B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcCeilBody)
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hBT : 1000*T+1000 ≤ B) (hBN : 10107*M ≤ B) (hB1 : 10107 ≤ B) :
    IMeets lim P p d [(M : ℤ)] μ r (10*T+20)
      (fun ret μ' r' => ret = (T : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(M : ℤ)] μ (10*T+20) (fun ret μ' => ret = (T : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcCeil_ends hB hT hBT hBN hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_pow2_imeets {p e B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcPow2Body)
    (hB : (B : ℤ) ≤ lim.word) (hBe : 2^e ≤ B) (hB2 : 2 ≤ B) :
    IMeets lim P p d [(e : ℤ)] μ r (12*e+20)
      (fun ret μ' r' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(e : ℤ)] μ (12*e+20)
      (fun ret μ' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcPow2_ends hB hBe hB2⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_log_imeets {p n B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcLogBody)
    (hn : 0 < n) (hB : (B : ℤ) ≤ lim.word) (hBn : 2*n+2 ≤ B) :
    IMeets lim P p d [(n : ℤ)] μ r (14*(Nat.log 2 n+1)+20)
      (fun ret μ' r' => ret = ((Nat.log 2 n+1 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(n : ℤ)] μ (14*(Nat.log 2 n+1)+20)
      (fun ret μ' => ret = ((Nat.log 2 n+1 : ℕ) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcLog_ends hn hB hBn⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.2.2.1 r
  exact ⟨r',h,h.keeps⟩

/-! ## The loads -/

set_option maxHeartbeats 1000000 in
/-- Registers `3 … 11`: the record and the pass context. -/
theorem l2wp_pre_loads {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 3 σ.loc)
    (m1 : σ.mem (rr+1) = c.srt) (m2 : σ.mem (rr+2) = c.xi) (m3 : σ.mem (rr+3) = lay)
    (m4 : σ.mem (rr+4) = c.Bc) (m10 : σ.mem (lay+10) = stop) (c0 : σ.mem stop = c.G.n)
    (c2 : σ.mem (stop+2) = c.ab) (c5 : σ.mem (stop+5) = s) (c6 : σ.mem (stop+6) = c.p)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ r0) (l2 : ((rr+2 : ℕ) : ℤ) ∈ r0) (l3 : ((rr+3 : ℕ) : ℤ) ∈ r0)
    (l4 : ((rr+4 : ℕ) : ℤ) ∈ r0) (l10 : ((lay+10 : ℕ) : ℤ) ∈ r0) (k0 : ((stop : ℕ) : ℤ) ∈ r0)
    (k2 : ((stop+2 : ℕ) : ℤ) ∈ r0) (k5 : ((stop+5 : ℕ) : ℤ) ∈ r0) (k6 : ((stop+6 : ℕ) : ℤ) ∈ r0)
    (hs1 : rr+4 < lim.space) (hs2 : lay+10 < lim.space) (hs3 : stop+6 < lim.space)
    (hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word) (hT : 45 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 12 σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r0 (T-45) Q) :
    IEnds lim P d (.set 3 (M (v 1 +' k 3)) ;; .set 4 (M (v 3 +' k 10)) ;; .set 5 (M (v 1 +' k 1)) ;;
      .set 6 (M (v 1 +' k 2)) ;; .set 7 (M (v 1 +' k 4)) ;; .set 8 (M (v 4)) ;;
      .set 9 (M (v 4 +' k 2)) ;; .set 10 (M (v 4 +' k 5)) ;; .set 11 (M (v 4 +' k 6)) ;; rest)
      σ r0 T Q := by
  have hc (n : ℕ) (hn : n ≤ 10) : (n : ℤ) ≤ lim.word := hw n (by omega)
  refine l2wp_setR hR (IPR.load (IPR.addN (hR.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) m3 l3) rfl
    (by simp only [Expr.cost]; omega) fun σ1 R1 n1 => ?_
  refine l2wp_setR (w := stop) R1 (IPR.load (IPR.addN (R1.ipr 3 (by decide) (by decide) (w := lay) rfl)
    (IPR.const (hc 10 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n1,m10]) l10) rfl
    (by simp only [Expr.cost]; omega) fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := c.srt) R2 (IPR.load (IPR.addN (R2.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n2,n1,m1]) l1) rfl
    (by simp only [Expr.cost]; omega) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := c.xi) R3 (IPR.load (IPR.addN (R3.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n3,n2,n1,m2]) l2) rfl
    (by simp only [Expr.cost]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := c.Bc) R4 (IPR.load (IPR.addN (R4.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 4 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n4,n3,n2,n1,m4]) l4)
    rfl (by simp only [Expr.cost]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := c.G.n) R5 (IPR.load (R5.ipr 4 (by decide) (by decide) (w := stop) rfl) (by omega)
    (by rw [n5,n4,n3,n2,n1,c0]) k0) rfl (by simp only [Expr.cost]; omega) fun σ6 R6 n6 => ?_
  refine l2wp_setR (w := c.ab) R6 (IPR.load (IPR.addN (R6.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n6,n5,n4,n3,n2,n1,c2]) k2) rfl (by simp only [Expr.cost]; omega) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := s) R7 (IPR.load (IPR.addN (R7.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 5 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n7,n6,n5,n4,n3,n2,n1,c5]) k5) rfl (by simp only [Expr.cost]; omega) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := c.p) R8 (IPR.load (IPR.addN (R8.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n8,n7,n6,n5,n4,n3,n2,n1,c6]) k6) rfl (by simp only [Expr.cost]; omega)
    fun σ9 R9 n9 => ?_
  refine (h σ9 R9 (by rw [n9,n8,n7,n6,n5,n4,n3,n2,n1])).mono (by simp only [Expr.cost]; omega)
    (fun _ _ h => h)

/-- Cost arithmetic of straight-line code. -/
macro "pcost" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul]; omega))

set_option maxHeartbeats 4000000 in
/-- Registers `12 … 21`: `M`, `W`, `k`, `a`, `side`, `2^k`, `4^k`, `width`, `l2Win`, `log₂ n+1`. -/
theorem l2wp_pre_calls {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d < lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) {fr srt xi rr lay stop : ℕ}
    (ok : (l2wpCfgOf x hp fr srt xi).Ok lim) (hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word)
    {σ : State} {r0 : Set ℤ} {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp) (l2wpA x)
      (Nat.log 2 x.n+1)) 12 σ.loc)
    (hT : 400*(pcW x hp+l2wpLP x hp+10) ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop
      x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 22 σ'.loc → σ'.mem = σ.mem → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-400*(pcW x hp+l2wpLP x hp+10)) Q) :
    IEnds lim P d (.call (b+1) [v 10,v 11] 12 ;; .call (b+2) [v 12] 13 ;; .set 14 (v 13 -' v 12) ;;
      .call (b+1) [k 1,v 11] 15 ;; .call (b+3) [v 15] 16 ;; .call (b+3) [v 14] 17 ;;
      .set 18 (v 17 *' v 17) ;; .set 19 (v 7 *' v 18) ;; .set 20 (k 0) ;;
      .while (k 25 *' v 20 +' k 25 <' k 36 *' v 12 +' k 25) (.set 20 (v 20 +' k 1)) ;;
      .call (b+4) [v 8] 21 ;; rest) σ r0 T Q := by
  obtain ⟨-,hClog,hCeil,hPow,hLog,-⟩ := l2wipLib_get hInst
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := (l2wpCfgOf x hp fr srt xi).lay
  have hroom := ok.room
  have hsp := ok.sp
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  obtain ⟨hMid,hWM,hMW,h4M,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  obtain ⟨hside0,hsidep,hpside,hside4⟩ := oracleUnitSide_bounds hp
  have hNB1 : 2^20*(2*x.n) ≤ (2*x.n)^132 := by
    calc 2^20*(2*x.n) ≤ (2*x.n)^20*(2*x.n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 20)
      _ = (2*x.n)^21 := by ring
      _ ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hNB4 : (2*x.n)^4 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hwN' : ∀ y : ℕ, y ≤ (2*x.n)^132 → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwN
  have hgW : (l2wpCfgOf x hp fr srt xi).G.W = pcW x hp := rfl
  have hgk : (l2wpCfgOf x hp fr srt xi).G.k = outer x hp := rfl
  have hgn : (l2wpCfgOf x hp fr srt xi).G.n = x.n := rfl
  have hgL : (l2wpCfgOf x hp fr srt xi).LP = l2wpLP x hp := rfl
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hA4 : 4^l2wpA x = oracleUnitSide x.p*oracleUnitSide x.p := by
    show 4^l2wpA x = 2^l2wpA x*2^l2wpA x
    rw [← mul_pow]; norm_num
  have hpsp : x.p ≤ x.s*x.p := Nat.le_mul_of_pos_left _ (by omega)
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  have hAM : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 hpsp
  have hmidE : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have hclog1 : Nat.clog 4 (1*x.p) = l2wpA x := by rw [Nat.one_mul]; rfl
  have hmid4 : mid x hp < 4^mid x hp := Nat.lt_pow_self (by norm_num)
  have hWin : l2Win x hp = (36*mid x hp+24)/25 := rfl
  have hWink : l2Win x hp ≤ outer x hp := by omega
  have hlogn : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have h2k : 2^outer x hp ≤ 2^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK2 := ok.K2
  have hK4 := ok.K4
  have hwd := ok.width
  have hBc1 := ok.Bc1
  have hwide : ∀ y : ℕ, y ≤ (l2wpCfgOf x hp fr srt xi).G.width → (y : ℤ) ≤ lim.word := by
    intro y hy
    have h1 : 1 ≤ 2^(l2wpCfgOf x hp fr srt xi).LP := Nat.one_le_two_pow
    have h2 : (l2wpCfgOf x hp fr srt xi).G.width ≤
        ((l2wpCfgOf x hp fr srt xi).G.width+(l2wpCfgOf x hp fr srt xi).G.side)*
          2^(l2wpCfgOf x hp fr srt xi).LP :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ h1)
    exact le_trans (by exact_mod_cast hy.trans h2) ok.wDiv
  have hK4w : (l2wpCfgOf x hp fr srt xi).G.K4 ≤ (l2wpCfgOf x hp fr srt xi).G.width := by
    rw [hwd]; exact Nat.le_mul_of_pos_left _ hBc1
  -- `M`
  refine l2wp_callR (w := mid x hp) hR (l2wp_clog_imeets (d := d+1) hClog hwN
    (by rw [hmidE]; omega) (by omega)) (fun _ _ _ h => h)
    (.cons (hR.ipr 10 (by decide) (by decide) (w := x.s) rfl)
      (.cons (hR.ipr 11 (by decide) (by decide) (w := x.p) rfl) .nil)) hd rfl (by pcost)
    fun σ1 r1 R1 n1 s1 => ?_
  -- `W`
  refine l2wp_callR (w := pcW x hp) R1 (l2wp_ceil_imeets (d := d+1) hCeil hwN hTiff
    (by omega) (by omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R1.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) .nil) hd rfl (by pcost)
    fun σ2 r2 R2 n2 s2 => ?_
  -- `k`
  refine l2wp_setR (w := outer x hp) R2 (IPR.eq (IPR.subN (R2.ipr 13 (by decide) (by decide)
    (w := pcW x hp) rfl) (R2.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) hMW
    (hw _ (by omega))) (by rw [hWk,Nat.add_sub_cancel_left])) rfl (by pcost) fun σ3 R3 n3 => ?_
  -- `a`
  refine l2wp_callR (w := l2wpA x) R3 (l2wp_clog_imeets (d := d+1) (s := 1) (q := x.p) hClog hwN
    (by rw [hclog1,hA4]; omega) (by omega)) (fun _ _ _ h => ⟨by rw [h.1,hclog1],h.2⟩)
    (.cons (IPR.const (n := 1) (hw 1 (by omega)))
      (.cons (R3.ipr 11 (by decide) (by decide) (w := x.p) rfl) .nil)) hd rfl (by pcost)
    fun σ4 r4 R4 n4 s4 => ?_
  -- `side`
  refine l2wp_callR (w := oracleUnitSide x.p) R4 (l2wp_pow2_imeets (d := d+1) (e := l2wpA x) hPow
    hwN (by show oracleUnitSide x.p ≤ _; omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R4.ipr 15 (by decide) (by decide) (w := l2wpA x) rfl) .nil) hd rfl (by pcost)
    fun σ5 r5 R5 n5 s5 => ?_
  -- `2^k`
  refine l2wp_callR (w := 2^outer x hp) R5 (l2wp_pow2_imeets (d := d+1) (e := outer x hp) hPow
    hwN (by omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R5.ipr 14 (by decide) (by decide) (w := outer x hp) rfl) .nil) hd rfl (by pcost)
    fun σ6 r6 R6 n6 s6 => ?_
  -- `4^k`, `width`
  refine l2wp_setR (w := (l2wpCfgOf x hp fr srt xi).G.K4) R6 (IPR.eq (IPR.mulN
    (R6.ipr 17 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K2) rfl)
    (R6.ipr 17 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K2) rfl)
    (hwide _ (by rw [← hK4]; exact hK4w))) (by rw [hK4])) rfl (by pcost) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := (l2wpCfgOf x hp fr srt xi).G.width) R7 (IPR.eq (IPR.mulN
    (R7.ipr 7 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).Bc) rfl)
    (R7.ipr 18 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K4) rfl)
    (hwide _ (by rw [hwd]))) (by rw [hwd])) rfl (by pcost) fun σ8 R8 n8 => ?_
  -- `l2Win`
  refine IEnds.setI (IPR.const (n := 0) (hw 0 (by omega))) (by pcost) fun σ9 a9 o9 n9 => ?_
  have R9 : L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp) (l2wpA x)
      (Nat.log 2 x.n+1)) 20 σ9.loc := R8.frame fun y hy => o9 y (by omega)
  have h25 : ((25 : ℕ) : ℤ) ≤ lim.word := hwN' 25 (by omega)
  have h36 : ((36 : ℕ) : ℤ) ≤ lim.word := hwN' 36 (by omega)
  refine IEnds.thenI (16*l2Win x hp+12) ((IEnds.while (lim := lim) (P := P) (d := d)
    (Q := fun σ' r' => L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp)
      (l2wpA x) (Nat.log 2 x.n+1)) 21 σ'.loc ∧ σ'.mem = σ.mem ∧ r' = r6)
    (fun j σ' r' => L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp)
      (l2wpA x) (Nat.log 2 x.n+1)) 20 σ'.loc ∧ σ'.loc 20 = ((j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r6)
    (l2Win x hp) 4 ⟨R9,by rw [a9],by rw [n9,n8,n7,n6,n5,n4,n3,n2,n1],rfl⟩ ?_ ?_).mono
    (by pcost) (fun _ _ h => h)) (by pcost) ?_
  · rintro j σw rw' hj ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,hc.2.1.mpr (by push_cast; omega),hc.2.2,?_⟩
    refine IEnds.setLP (IPR.addN (IPR.var lw) (IPR.const (n := 1) (hw 1 (by omega)))
      (hwN' _ (by omega))) (by pcost) fun σb ab ob nb => ?_
    exact ⟨Rw.frame fun y hy => ob y (by omega),by rw [ab],by rw [nb,mw],hr6⟩
  · rintro σw rw' ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,fun hh => ?_,hc.2.2,Rw.step (by rw [lw]; rfl) (fun _ _ => rfl),mw,hr6⟩
    have := hc.2.1.mp hh
    push_cast at this
    omega
  rintro σw rw' ⟨Rw,mw,rfl⟩
  -- `log₂ n+1`
  refine l2wp_callR (w := Nat.log 2 x.n+1) Rw (l2wp_log_imeets (d := d+1) hLog hn hwN (by omega))
    (fun _ _ _ h => h) (.cons (Rw.ipr 8 (by decide) (by decide) (w := x.n) rfl) .nil) hd rfl
    (by pcost) fun σ10 r10 R10 n10 s10 => ?_
  refine (h σ10 r10 R10 (by rw [n10,mw])
    ((((s1.trans s2).trans s4).trans s5).trans (s6.trans s10))).mono (by pcost) (fun _ _ h => h)

set_option maxHeartbeats 2000000 in
/-- Registers `22 … 33`: `LP`, `pw` and the scratch layout. -/
theorem l2wp_pre_arith {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 22 σ.loc)
    (hLP : c.LP = c.G.W+a+L) (hE : c.E ≤ lim.space)
    (hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word) (hT : 100 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r0 (T-100) Q) :
    IEnds lim P d (.set 22 (v 13 +' v 15 +' v 21) ;; .set 23 (v 2) ;; .set 24 (v 23 +' v 22) ;;
      .set 25 (v 24 +' k 3 *' v 14) ;; .set 26 (v 25 +' k 3 *' v 14) ;;
      .set 27 (v 26 +' k 2 *' v 14) ;; .set 28 (v 27 +' k 2 *' v 13) ;;
      .set 29 (v 28 +' v 14 +' v 13) ;; .set 30 (k 4 +' k 4 *' v 14) ;; .set 31 (v 8 *' v 8) ;;
      .set 32 (v 29 +' v 31 *' v 30) ;; .set 33 (v 32 +' k 6) ;; rest) σ r0 T Q := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hnS : c.G.n*c.G.n ≤ c.G.n*c.G.n*c.S := Nat.le_mul_of_pos_right _ (by omega)
  have hc (n : ℕ) (hn : n ≤ 6) : (n : ℤ) ≤ lim.word := by
    have := hw 0 (by omega); have : (0 : ℤ) ≤ lim.word := by exact_mod_cast this
    have h6 : ((6 : ℕ) : ℤ) ≤ lim.word := hw 6 (by omega)
    have : (n : ℤ) ≤ 6 := by exact_mod_cast hn
    push_cast at h6; omega
  refine l2wp_setR (w := c.LP) hR (IPR.eq (IPR.addN (IPR.addN
    (hR.ipr 13 (by decide) (by decide) (w := c.G.W) rfl)
    (hR.ipr 15 (by decide) (by decide) (w := a) rfl) (hw _ (by omega)))
    (hR.ipr 21 (by decide) (by decide) (w := L) rfl) (hw _ (by omega))) (by rw [hLP])) rfl
    (by pcost) fun σ1 R1 n1 => ?_
  refine l2wp_setR (w := c.pw) R1 (R1.ipr 2 (by decide) (by decide) (w := c.pw) rfl) rfl
    (by pcost) fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := c.A1) R2 (IPR.addN (R2.ipr 23 (by decide) (by decide) (w := c.pw) rfl)
    (R2.ipr 22 (by decide) (by decide) (w := c.LP) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := c.A2) R3 (IPR.addN (R3.ipr 24 (by decide) (by decide) (w := c.A1) rfl)
    (IPR.mulN (IPR.const (hc 3 (by norm_num))) (R3.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := c.B2) R4 (IPR.addN (R4.ipr 25 (by decide) (by decide) (w := c.A2) rfl)
    (IPR.mulN (IPR.const (hc 3 (by norm_num))) (R4.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := c.MB) R5 (IPR.addN (R5.ipr 26 (by decide) (by decide) (w := c.B2) rfl)
    (IPR.mulN (IPR.const (hc 2 (by norm_num))) (R5.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ6 R6 n6 => ?_
  refine l2wp_setR (w := c.CB) R6 (IPR.addN (R6.ipr 27 (by decide) (by decide) (w := c.MB) rfl)
    (IPR.mulN (IPR.const (hc 2 (by norm_num))) (R6.ipr 13 (by decide) (by decide) (w := c.G.W) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := c.pt) R7 (IPR.addN (IPR.addN
    (R7.ipr 28 (by decide) (by decide) (w := c.CB) rfl)
    (R7.ipr 14 (by decide) (by decide) (w := c.G.k) rfl) (hw _ (by omega)))
    (R7.ipr 13 (by decide) (by decide) (w := c.G.W) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := c.S) R8 (IPR.addN (IPR.const (hc 4 (by norm_num)))
    (IPR.mulN (IPR.const (hc 4 (by norm_num))) (R8.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ9 R9 n9 => ?_
  refine l2wp_setR (w := c.G.n*c.G.n) R9 (IPR.mulN
    (R9.ipr 8 (by decide) (by decide) (w := c.G.n) rfl)
    (R9.ipr 8 (by decide) (by decide) (w := c.G.n) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ10 R10 n10 => ?_
  refine l2wp_setR (w := c.rc) R10 (IPR.addN (R10.ipr 29 (by decide) (by decide) (w := c.pt) rfl)
    (IPR.mulN (R10.ipr 31 (by decide) (by decide) (w := c.G.n*c.G.n) rfl)
      (R10.ipr 30 (by decide) (by decide) (w := c.S) rfl) (hw _ (by omega))) (hw _ (by omega)))
    rfl (by pcost) fun σ11 R11 n11 => ?_
  refine l2wp_setR (w := c.E) R11 (IPR.addN (R11.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) rfl (by pcost) fun σ12 R12 n12 => ?_
  exact (h σ12 R12 (by rw [n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1])).mono (by pcost)
    (fun _ _ h => h)

end Rules

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the channel root coefficients are bounded

`ev_root_abs_le`: a coefficient of the channel root at one outer word is the coefficient of the
channel polynomial of the operand masked to that outer word, so
`selectorLowRunChannelCoeff_abs_le` bounds it.
-/

namespace APSPResearch
open Polynomial

noncomputable section

/-- Outer word and inner word, joined. -/
def evOuterEquiv (M k : ℕ) :
    LowRunOuterLetters k × ((Fin M → Fin 4) × (Fin M → Fin 3)) ≃ AlignedRawHalf M k where
  toFun p := lowRunJoinOuter p.2 p.1
  invFun w := (selectorLowCyclicRootOuter w, (fun i => w.1 (.inl i), fun i => w.2 (.inl i)))
  left_inv p := Prod.ext (selectorLowCyclicRootOuter_join _ _) (Prod.ext rfl rfl)
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> funext i <;> rcases i with i | j <;> rfl

open Classical in
theorem ev_root_eq {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (channel : Finset (LowRunSite M)) (o : LowRunOuterLetters k) :
    lowRunChannelRoot right raw channel o =
      lowRunChannelPolynomial right (selectorLowCyclicMaskedRaw (fun o' => o' = o) raw) channel := by
  unfold lowRunChannelPolynomial
  rw [← Equiv.sum_comp (evOuterEquiv M k), Fintype.sum_prod_type]
  unfold lowRunChannelRoot
  rw [Finset.sum_eq_single o]
  · apply Finset.sum_congr rfl
    intro inner _
    simp [selectorLowCyclicMaskedRaw, evOuterEquiv, selectorLowCyclicRootOuter_join]
  · intro o' _ ho'
    apply Finset.sum_eq_zero
    intro inner _
    simp [selectorLowCyclicMaskedRaw, evOuterEquiv, selectorLowCyclicRootOuter_join, ho']
  · simp

theorem ev_root_abs_le {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (channel : Finset (LowRunSite M)) (o : LowRunOuterLetters k) (degree : ℕ) (B : ℤ)
    (hB : ∀ a, |raw a| ≤ B) :
    |(lowRunChannelRoot right raw channel o).coeff degree| ≤ (12 : ℤ)^(M+k)*B*2^(2*M) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => 0, fun _ => 0))
  rw [ev_root_eq]
  have h := selectorLowRunChannelCoeff_abs_le right
    (selectorLowCyclicMaskedRaw (fun o' => o' = o) raw) channel degree B (fun a => by
      unfold selectorLowCyclicMaskedRaw
      split_ifs
      · exact hB a
      · simpa using hB0)
  have hCard : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hCard] at h
  exact h

end

end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the raw operands, the components and the stored panel are bounded

`ev_raw_abs_le`: the raw half of a request is at most `2^(M+k)·2^k` (the source-gated regional
operands of the physical bands). `ev_comp_abs_le`: every coefficient of a cyclic component is at
most the root bound. `ev_bentry_abs_le`: every entry of `l2wBEntry` is at most `16^k` times it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

theorem ev_gated_abs_le {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (hL : ∀ Q n f h, |left Q n f h| ≤ 1) (hR : ∀ Q n f h, |right Q n f h| ≤ 1)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (w : WalshOperandWords (M+k)) :
    |(walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR
      i j run).1 w| ≤ (2 : ℤ)^(M+k)*2^k ∧
    |(walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR
      i j run).2 w| ≤ (2 : ℤ)^(M+k)*2^k := by
  have hShiftBound (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (Q : WalshBandBlock M k) n f h :
      |walshTransformBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j)) Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshTransformBand
    simpa only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] using
      walshCoefficient_abs_le (fun a => walshTranslatedBand band (shiftsL.get i) (shiftsR.get j) Q n a h)
        f (B := 1) (fun a => hBand _ _ _ _)
  have hGateBound (side : Bool) (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (cap : Region → ℕ)
      (Q : WalshBandBlock M k) n f h :
      |walshRegionalSourceGatedBand side band Γ shiftsL shiftsR i j regions sites cap Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshRegionalSourceGatedBand walshMaskBandByBlock
    split_ifs <;> first
      | exact hShiftBound band hBand Q n f h
      | simpa only [abs_zero] using (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
  have hPos : 0 ≤ (2 : ℤ)^k := by positivity
  constructor
  · exact selectorWalshRegionalOperand_abs_le false good Γ Ξ _ run regions sites capL capR
      _ hPos (hGateBound false left hL capL) w
  · exact selectorWalshRegionalOperand_abs_le true good Γ Ξ _ run regions sites capR capL
      _ hPos (hGateBound true right hR capR) w

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem ev_band_le {x : OracleInst} [NeZero x.p] {index k : ℕ} (layout : OraclePackedLayout x index)
    (right : Bool) (μ : ℕ → ℤ) (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    ∀ Q n f h, |layout.physicalWalshBand right μ good e band Q n f h| ≤ 1 := by
  intro Q n f h
  rcases layout.physicalWalshBand_zero_or_one right μ good e band Q n f h with h0 | h1
  · simp [h0]
  · simp [h1]

theorem ev_gated_layout {x : OracleInst} [NeZero x.p] {index k : ℕ} {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (bandL bandR : ℕ)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (layout.middleBits+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (layout.middleBits+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (w : WalshOperandWords (layout.middleBits+k)) :
    |(walshRegionalSourceGatedOperands good Γ Ξ (layout.physicalWalshBand false source good order bandL)
      (layout.physicalWalshBand true source good order bandR) shiftsL shiftsR regions sites capL capR
      i j run).1 w| ≤ (2 : ℤ)^(layout.middleBits+k)*2^k ∧
    |(walshRegionalSourceGatedOperands good Γ Ξ (layout.physicalWalshBand false source good order bandL)
      (layout.physicalWalshBand true source good order bandR) shiftsL shiftsR regions sites capL capR
      i j run).2 w| ≤ (2 : ℤ)^(layout.middleBits+k)*2^k :=
  ev_gated_abs_le good Γ Ξ _ _ (ev_band_le layout false source good order bandL)
    (ev_band_le layout true source good order bandR) shiftsL shiftsR regions sites capL capR i j run w

/-- The raw operand bound `2^(M+k)·2^k`. -/
def evRawB (x : OracleInst) (hp : 0 < x.p) : ℤ := (2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp)

/-- The component bound. -/
def evCompB (x : OracleInst) (hp : 0 < x.p) : ℤ :=
  (12 : ℤ)^(mid x hp+outer x hp)*evRawB x hp*2^(2*mid x hp)

theorem ev_raw_abs_le (ρ : L2Req x hp plan) (a : AlignedRawHalf (mid x hp) (outer x hp)) :
    |l2Raw x hp hn source plan ρ a| ≤ evRawB x hp := by
  have key : ∀ w, |(l2Ops x hp hn source plan ρ).1.1 w| ≤ evRawB x hp ∧
      |(l2Ops x hp hn source plan ρ).1.2 w| ≤ evRawB x hp := by
    intro w
    unfold l2Ops
    simp only []
    exact ev_gated_layout (oracleUnitPackedLayout x
      ((finProdFinEquiv (m := x.len) (n := 2*(mid x hp+outer x hp)+1)).symm ρ.endpoint).1.val hp)
      source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w
  by_cases hs : ρ.1.2.1 = true
  · simp only [l2Raw, hs, ite_true]
    exact (key _).2
  · simp only [l2Raw, hs]
    exact (key _).1

theorem ev_comp_abs_le [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp} (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (word : LowRunOuterLetters (outer x hp)) (n : ℕ) :
    |(l2Comp x hp hn source plan hW ρ s word).coeff n| ≤ evCompB x hp := by
  have hB0 : 0 ≤ evCompB x hp := by unfold evCompB evRawB; positivity
  unfold l2Comp selectorLowCyclicComponent
  dsimp only
  split_ifs
  · exact ev_root_abs_le _ _ _ _ _ _ (fun a => ev_raw_abs_le ρ a)
  · simpa using hB0
  · simpa using hB0

theorem ev_compOf_abs_le [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ)
    (word : LowRunOuterLetters (outer x hp)) (n : ℕ) :
    |(l2wCompOf x hp hn source plan hW g row col word).coeff n| ≤ evCompB x hp := by
  have hB0 : 0 ≤ evCompB x hp := by unfold evCompB evRawB; positivity
  unfold l2wCompOf
  rcases l2wDec x hp plan g row col with _ | ρ
  · simpa using hB0
  · exact ev_comp_abs_le ρ _ word n

theorem ev_bentry_abs_le [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    (J : L2WJob (mid x hp) (outer x hp)) (c v : ℕ) :
    |l2wBEntry x hp hn source plan hW J c v| ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
  have hB0 : 0 ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
    unfold evCompB evRawB; positivity
  unfold l2wBEntry
  split_ifs with h
  · have h2 := ev_stored_abs_le (N := Fin (outer x hp)) (O := Fin (outer x hp))
      (l2wInside x hp hW J.grp) (l2wCapOf x hp J.grp.rem) (l2wCoord x hp hW J.grp)
      (lowWindowMixedGroupKey (l2wInside x hp hW J.grp) J.grp.key)
      (fun b : Fin J.cols.length => l2wCompOf x hp hn source plan hW J.grp (J.rows.headD 0) J.cols[b])
      (fun b : Fin J.cols.length => J.cols[b].2.2) (evCompB x hp)
      (fun b w n => ev_compOf_abs_le _ _ _ w n) ⟨c,h.1⟩ ⟨v,h.2⟩
    rw [Fintype.card_fin] at h2
    exact h2
  · simpa using hB0

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 vector: the residue procedure `L2WBVRes`

Here the run is
instantiated from `L2LaidAt`. The pass context at `stop = mem (lay+10)` gives `n, U, bc, ac, p`.
The input matrices lie below `fr₀ ≤ stop < e` and agree with `source` (`InputFacts.kept`).

* clock `300·(h2EnvU+1)`: `n²` rounds of two `emod`s (`≤ 43·(log₂(U+1)+1)+34` each) and one
  `log2`;
* scratch `2n²+log₂(U+1)+3`: the table `[e, e+1+2n²)`, then the `emod` scratch;
* word `4U+4p+16` (`Emod.Pre`).
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Resource functions -/

def l2wbvResScratch (pars : List ℕ) : ℕ := 2*(parN pars*parN pars)+Nat.log 2 (parU pars+1)+3

def l2wbvResWord (pars : List ℕ) : ℕ := 4*parU pars+4*(pars[3]?.getD 0)+16

theorem l2wbvr_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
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

theorem l2wbvResScratch_poly : ∃ s k : ℕ, ∀ pars, l2wbvResScratch pars ≤ polyBound s k pars := by
  refine ⟨3, 2, fun pars => ?_⟩
  have hN := l2wbvr_get_le pars 0
  have hU := l2wbvr_get_le pars 1
  have hl := Nat.log_le_self 2 (parU pars+1)
  change parN pars+1 ≤ _ at hN
  change parU pars+1 ≤ _ at hU
  unfold l2wbvResScratch polyBound
  generalize (pars.map (·+1)).prod = Q at hN hU
  generalize parN pars = N at hN
  generalize Nat.log 2 (parU pars+1) = L at hl
  generalize parU pars = U at hU hl
  norm_num
  nlinarith

theorem l2wbvResWord_poly : ∃ s k : ℕ, ∀ pars, l2wbvResWord pars ≤ polyBound s k pars := by
  refine ⟨5, 1, fun pars => ?_⟩
  have hU := l2wbvr_get_le pars 1
  have hP := l2wbvr_get_le pars 3
  change parU pars+1 ≤ _ at hU
  unfold l2wbvResWord polyBound
  norm_num
  omega

/-! ## The procedure -/

set_option maxHeartbeats 8000000 in
/-- (res, native) The residue table. -/
theorem frontierL2WBV_res_of (ps : PlanStage) : Nonempty (L2WBVRes ps) := by
  refine ⟨{
    lib := l2wbvResLib
    entry := 0
    C := 300
    depth := 1
    scratch := l2wbvResScratch
    scratch_poly := l2wbvResScratch_poly
    word := l2wbvResWord
    word_poly := l2wbvResWord_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live e hLaid hle hdep hsp hsw hw
  have hb0 : P[base+0]? = some (l2wbvResBody (base+1) (base+2)) := by
    rw [hInst 0 (by simp [l2wbvResLib])]; simp [l2wbvResLib]
  have hb1 : P[base+1]? = some log2Body := by
    rw [hInst 1 (by simp [l2wbvResLib])]; simp [l2wbvResLib]
  have hb2 : P[base+2]? = some emodBody := by
    rw [hInst 2 (by simp [l2wbvResLib])]; simp [l2wbvResLib]
  obtain ⟨hIn, hCtx, hCtxL, hStopLay, hLayL, hdr, ragged, lengths, h1, h2, h9, h10, -⟩ := hLaid
  obtain ⟨hF, -, -, hFS⟩ := hIn
  have hTri := hF.pre.1
  have hp1 : 1 ≤ x.p := hF.pre.2.2.2
  have hfr : gh.fr₀ ≤ freeBase x hp gh.fr₀ := by
    simp only [freeBase, descBase, powersBase, loBase]; omega
  have hloB : gh.fr₀ ≤ loBase x gh.fr₀ := by simp only [loBase]; omega
  -- the pass context
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c0 : mem gh.stop = (x.n : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 0 (by norm_num)
  have c1 : mem (gh.stop+1) = (x.U : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 1 (by norm_num)
  have c3 : mem (gh.stop+3) = (x.bc : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 3 (by norm_num)
  have c4 : mem (gh.stop+4) = (x.ac : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 4 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- the input matrices
  have hIL : ∀ z < gh.fr₀, ((z : ℕ) : ℤ) ∈ live := fun z hz =>
    hF.input_live ⟨by positivity, by exact_mod_cast hz⟩
  have hBC : ∀ i < x.n*x.n, mem (x.bc+i) = source (x.bc+i) ∧ ((x.bc+i : ℕ) : ℤ) ∈ live ∧
      x.bc+i < e ∧ |source (x.bc+i)| ≤ (x.U : ℤ) := by
    intro i hi
    have hb := hTri.belowBC
    refine ⟨hF.kept _ (by omega), hIL _ (by omega), by omega, ?_⟩
    have hl : i < x.BC.length := by rw [hTri.lenBC]; exact hi
    rw [hTri.segBC i hl]
    exact hTri.leBC _ (List.getElem_mem hl)
  have hAC : ∀ i < x.n*x.n, mem (x.ac+i) = source (x.ac+i) ∧ ((x.ac+i : ℕ) : ℤ) ∈ live ∧
      x.ac+i < e ∧ |source (x.ac+i)| ≤ (x.U : ℤ) := by
    intro i hi
    have hb := hTri.belowAC
    refine ⟨hF.kept _ (by omega), hIL _ (by omega), by omega, ?_⟩
    have hl : i < x.AC.length := by rw [hTri.lenAC]; exact hi
    rw [hTri.segAC i hl]
    exact hTri.leAC _ (List.getElem_mem hl)
  -- resources
  have hW : (4*x.U+4*x.p+16 : ℤ) ≤ lim.word := by
    have : ((l2wbvResWord (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hw
    simp [l2wbvResWord, foldedScratchOracleTask, oracleTask, parU] at this
    exact_mod_cast this
  have hSc : l2wbvResScratch (foldedScratchOracleTask.pars x) =
      2*(x.n*x.n)+Nat.log 2 (x.U+1)+3 := rfl
  have hf : e+1+2*(x.n*x.n)+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by
    have := hsp; rw [hSc] at this; omega
  have key := l2wbvResBody_iends (P := P) (d := d) (lay := gh.lay) (stop := gh.stop)
    (B := fun i => source (x.bc+i)) (A := fun i => source (x.ac+i)) hb1 hb2 (by omega) hsw hW
    hp1 h10 l10 (by omega) c0 c1 c3 c4 c6 (lc 0 (by norm_num)) (lc 1 (by norm_num))
    (lc 3 (by norm_num)) (lc 4 (by norm_num)) (lc 6 (by norm_num)) (by omega) hBC hAC hf
  -- the clock
  have hn1 : 1 ≤ x.n := hTri.n_pos
  have hEnv : h2EnvU (foldedScratchOracleTask.pars x) =
      x.n*x.n*Nat.log 2 (x.U+1)+x.n*x.n := by
    simp only [h2EnvU, parN, parU, foldedScratchOracleTask, oracleTask, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ring
  have hT : l2wbvResTime (x.n*x.n) (Nat.log 2 (x.U+1)) ≤
      300*(h2EnvU (foldedScratchOracleTask.pars x)+1) := by
    rw [hEnv]
    unfold l2wbvResTime
    have hN : 1 ≤ x.n*x.n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    generalize x.n*x.n = N at hN ⊢
    generalize Nat.log 2 (x.U+1) = L
    have : L ≤ N*L := Nat.le_mul_of_pos_left L hN
    nlinarith
  refine IMeets.of_body hb0 (key.mono hT ?_)
  rintro σ' live' ⟨r0, rL, rM, rE, rEl, rD⟩
  refine ⟨e, e+1+2*(x.n*x.n)+(Nat.log 2 (x.U+1)+2), r0, by omega, by rw [hSc]; omega, rL, rM,
    le_rfl, by omega, rE, ?_, fun a ha b hb => ?_⟩
  · intro i h0 hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = (t : ℤ) := ⟨i.toNat, by omega⟩
    have hi' : t < 1+2*(x.n*x.n) := by exact_mod_cast hi
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · simpa using rEl
    · by_cases htn : t ≤ x.n*x.n
      · have := (rD (t-1) (by omega)).2.2.1
        rw [show ((e : ℕ) : ℤ)+(t : ℤ) = ((e+1+(t-1) : ℕ) : ℤ) by push_cast; omega]; exact this
      · have := (rD (t-1-x.n*x.n) (by omega)).2.2.2
        rw [show ((e : ℕ) : ℤ)+(t : ℤ) = ((e+1+x.n*x.n+(t-1-x.n*x.n) : ℕ) : ℤ) by push_cast; omega]
        exact this
  · have hab : a*x.n+b < x.n*x.n := by nlinarith
    obtain ⟨d1, d2, -, -⟩ := rD (a*x.n+b) hab
    refine ⟨?_, ?_⟩
    · rw [d1, Nat.add_assoc]
    · rw [d2, Nat.add_assoc]

/-- `frontierL2WBV_res`, proved. -/
theorem frontierL2WBV_res_done : stub_pi% @frontierL2WBV_res.stmt := frontierL2WBV_res_of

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

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

theorem l2wbr_prog_eq_pf (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) :
    (∑ d : Fin 12, (l2wbrC0 right α β d*x d.val+
      if 1 ≤ g then l2wbrC1 right α β d*x' d.val else 0)) =
    l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0) := by
  by_cases hg : 1 ≤ g <;>
  cases right <;> cases α <;> cases β <;>
  simp [hg, Fin.sum_univ_succ, l2wbrC0, l2wbrC1, l2wbrF, l2wbrN, l2wbrO, alignedChannelNormal, alignedChannelOpposite,
    alignedChannelForms, alignedNormalForm, alignedOppositeForm, l2wbrProg, finProdFinEquiv, Fin.divNat, Fin.modNat, Polynomial.coeff_one] <;> ring

theorem l2wbrF_eq (right α β : Bool) (d : Fin 12) :
    l2wbrF right α β d = C (l2wbrC0 right α β d) + X * C (l2wbrC1 right α β d) := by
  cases right <;> cases α <;> cases β <;> fin_cases d <;>
  (ext n; rcases n with _ | _ | n <;>
  simp [l2wbrC0, l2wbrC1, l2wbrF, l2wbrN, l2wbrO, alignedChannelNormal, alignedChannelOpposite,
    alignedChannelForms, alignedNormalForm, alignedOppositeForm, finProdFinEquiv, Fin.divNat, Fin.modNat, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul])

theorem l2wbrF_coeff (right α β : Bool) (d : Fin 12) (T : ℤ[X]) (g : ℕ) :
    (l2wbrF right α β d * T).coeff g =
      l2wbrC0 right α β d * T.coeff g + if 1 ≤ g then l2wbrC1 right α β d * T.coeff (g-1) else 0 := by
  rw [l2wbrF_eq]
  rcases g with _ | g
  · simp [add_mul, coeff_C_mul]
  · simp [add_mul, coeff_C_mul, mul_assoc, coeff_X_mul]

theorem l2wbrT_congr (right : Bool) (rawN : ℕ → ℤ) (A B A' B' : ℕ → Bool) (t : ℕ)
    (hA : ∀ s < t, A s = A' s) (hB : ∀ s < t, B s = B' s) (h : ℕ) :
    l2wbrT right rawN A B t h = l2wbrT right rawN A' B' t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [l2wbrT]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hA t (by omega), hB t (by omega), ih (fun s hs => hA s (by omega)) (fun s hs => hB s (by omega))]

theorem testBit_lt_two_pow_succ (a t : ℕ) (ha : a < 2^(t+1)) : Nat.testBit a t = decide (2^t ≤ a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_succ] at ha
  have hp : 0 < 2^t := by positivity
  generalize 2^t = p at *
  have h1 : a / p < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
  have h2 := (by omega : ∀ q : ℕ, q < 2 → q = 1 ∨ q = 0) _ h1
  rcases h2 with h | h
  · have : p ≤ a := by have := Nat.div_pos_iff.1 (by omega : 0 < a / p); exact this.2
    simp [h, this]
  · have : ¬ p ≤ a := fun hh => by have := Nat.div_pos hh hp; omega
    simp [h, this]


theorem l2wbrV_T_pf (right : Bool) (rawN : ℕ → ℤ) (D t h b a g : ℕ) (hb : b < 2^t) (ha : a < 2^t)
    (hg : g < D) :
    l2wbrV right rawN D t (l2wbrEnc (2^t) D h b a g) =
      (l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) t h).coeff g := by
  induction t generalizing h b a g with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    have ha0 : a = 0 := by simpa using ha
    subst hb0 ha0
    have h1 : (h*D+g) % D = g := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have h2 : (h*D+g) / D = h := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg]; simp
    simp only [l2wbrV, l2wbrEnc, l2wbrT, coeff_C, pow_zero, mul_one, add_zero, h1, h2]
  | succ t ih =>
    have hP : 0 < 2^t := by positivity
    rw [pow_succ'] at hb ha ⊢
    generalize hPdef : 2^t = P at *
    have hD : 0 < D := by omega
    have e1 : l2wbrEnc (2*P) D h b a g % D = g := by
      unfold l2wbrEnc; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have e2 : l2wbrEnc (2*P) D h b a g / D = (h*(2*P)+b)*(2*P)+a := by
      unfold l2wbrEnc; rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt hg]; simp
    have e3 : ((h*(2*P)+b)*(2*P)+a) % (2*P) = a := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have e4 : ((h*(2*P)+b)*(2*P)+a) / (2*P) = h*(2*P)+b := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha]; simp
    have e5 : (h*(2*P)+b) % (2*P) = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have e6 : (h*(2*P)+b) / (2*P) = h := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
    have hbp : b % P < P := Nat.mod_lt _ hP
    have hap : a % P < P := Nat.mod_lt _ hP
    have tA : decide (P ≤ a) = Nat.testBit a t := by rw [← hPdef, testBit_lt_two_pow_succ a t (by rw [pow_succ', hPdef]; exact ha)]
    have tB : decide (P ≤ b) = Nat.testBit b t := by rw [← hPdef, testBit_lt_two_pow_succ b t (by rw [pow_succ', hPdef]; exact hb)]
    simp only [l2wbrV, l2wbrStep, hPdef, e1, e2, e3, e4, e5, e6, tA, tB]
    simp only [l2wbrT]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [l2wbrF_coeff, ih _ _ _ _ hbp hap hg]
    have hg' : 1 ≤ g → g - 1 < D := fun _ => by omega
    have hcA : ∀ s < t, Nat.testBit (a % P) s = Nat.testBit a s := fun s hs => by
      rw [← hPdef, Nat.testBit_mod_two_pow]; simp [hs]
    have hcB : ∀ s < t, Nat.testBit (b % P) s = Nat.testBit b s := fun s hs => by
      rw [← hPdef, Nat.testBit_mod_two_pow]; simp [hs]
    rw [l2wbrT_congr right rawN _ _ _ _ t hcA hcB]
    by_cases h1 : 1 ≤ g
    · rw [if_pos h1, if_pos h1, ih _ _ _ _ hbp hap (hg' h1), l2wbrT_congr right rawN _ _ _ _ t hcA hcB]
    · rw [if_neg h1, if_neg h1]

theorem l2wbr_sizes_pf (K M D : ℕ) :
    2*∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) ≤ l2wbrSize K M D 0 := by
  have key : ∀ M : ℕ, 2*(∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1)) + 4^M = 12^M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have : ∑ t ∈ Finset.range M, 12^(M+1-(t+1))*4^(t+1) =
          12*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have := Finset.mem_range.1 ht
        have e : M+1-(t+1) = (M-(t+1))+1 := by omega
        rw [e, pow_succ]; ring
      rw [this]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_succ] at ih ⊢
      omega
  have e : ∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) =
      K*D*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold l2wbrSize; ring
  rw [e]
  have := key M
  unfold l2wbrSize
  simp only [Nat.sub_zero, pow_zero, mul_one]
  calc 2*(K*D*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1))
      = K*D*(2*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1)) := by ring
    _ ≤ K*D*12^M := Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (key M).le)
    _ = K*12^M*D := by ring

theorem abs_prog_le (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hx : ∀ j < 12, |x j| ≤ B) (hx' : ∀ j < 12, |x' j| ≤ B) :
    |l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0)| ≤ 8*B := by
  have hy : |(if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0)| ≤ B := by
    by_cases hg1 : 1 ≤ g
    · rw [if_pos hg1]
      refine hx' _ ?_
      have : (if (if right then α else β) then 2 else 0) ≤ 2 := by split_ifs <;> norm_num
      omega
    · rw [if_neg hg1]; simpa using hB
  generalize (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0) = y at hy
  have h0 := abs_le.1 (hx 0 (by norm_num))
  have h2 := abs_le.1 (hx 2 (by norm_num))
  have h3 := abs_le.1 (hx 3 (by norm_num))
  have h5 := abs_le.1 (hx 5 (by norm_num))
  have h6 := abs_le.1 (hx 6 (by norm_num))
  have h8 := abs_le.1 (hx 8 (by norm_num))
  have h9 := abs_le.1 (hx 9 (by norm_num))
  have h11 := abs_le.1 (hx 11 (by norm_num))
  have hy' := abs_le.1 hy
  unfold l2wbrProg
  simp only []
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)

theorem enc_lt (P D H h b a g : ℕ) (hh : h < H) (hb : b < P) (ha : a < P) (hg : g < D) :
    l2wbrEnc P D h b a g < H*P*P*D := by
  have s : ∀ x Y c : ℕ, x < Y → c < P → x*P+c < Y*P := fun x Y c hx hc => by
    calc x*P+c < x*P+P := by omega
      _ = (x+1)*P := by ring
      _ ≤ Y*P := Nat.mul_le_mul_right _ hx
  have h1 := s h H b hh hb
  have h2 := s _ _ a h1 ha
  unfold l2wbrEnc
  have h3 : ((h*P+b)*P+a)*D+g < (H*P*P)*D := by
    calc ((h*P+b)*P+a)*D+g < ((h*P+b)*P+a)*D+D := by omega
      _ = (((h*P+b)*P+a)+1)*D := by ring
      _ ≤ (H*P*P)*D := Nat.mul_le_mul_right _ h2
  exact h3

theorem l2wbrV_bound_pf (right : Bool) (rawN : ℕ → ℤ) (K M D B : ℕ)
    (hB : ∀ c < K*12^M, |rawN c| ≤ (B : ℤ)) (t : ℕ) (ht : t ≤ M) (i : ℕ) (hi : i < l2wbrSize K M D t) :
    |l2wbrV right rawN D t i| ≤ ((8^t*B : ℕ) : ℤ) := by
  induction t generalizing i with
  | zero =>
    have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · subst h; simp [l2wbrSize] at hi
      · exact h
    simp only [l2wbrV]
    split_ifs
    · have : i / D < K*12^M := by
        rw [Nat.div_lt_iff_lt_mul hD]; unfold l2wbrSize at hi; simpa [mul_comm, mul_assoc, mul_left_comm] using hi
      simpa using hB _ this
    · simp
  | succ t ih =>
    have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · subst h; simp [l2wbrSize] at hi
      · exact h
    have hP : 0 < 2^t := by positivity
    have iht := ih (by omega)
    have hlt : t < M := by omega
    have h4 : (4:ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
    simp only [l2wbrV, l2wbrStep]
    generalize hPdef : 2^t = P at *
    have hq : i / D < K*12^(M-(t+1))*(2*P)*(2*P) := by
      rw [Nat.div_lt_iff_lt_mul hD]
      have : l2wbrSize K M D (t+1) = K*12^(M-(t+1))*(2*P)*(2*P)*D := by
        unfold l2wbrSize
        rw [pow_succ, h4]
        ring
      rw [← this]; exact hi
    have hh : i / D / (2*P) / (2*P) < K*12^(M-(t+1)) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul (by omega)]
      exact hq
    have hg : i % D < D := Nat.mod_lt _ hD
    have hbp : i / D / (2*P) % (2*P) % P < P := Nat.mod_lt _ hP
    have hap : i / D % (2*P) % P < P := Nat.mod_lt _ hP
    have valid : ∀ j g', j < 12 → g' < D →
        l2wbrEnc P D (12*(i / D / (2*P) / (2*P))+j) (i / D / (2*P) % (2*P) % P) (i / D % (2*P) % P) g'
          < l2wbrSize K M D t := by
      intro j g' hj hg'
      have e12 : 12*(i / D / (2*P) / (2*P))+j < K*12^(M-t) := by
        have : 12^(M-t) = 12*12^(M-(t+1)) := by
          rw [show M-t = (M-(t+1))+1 by omega, pow_succ]; ring
        rw [this]; nlinarith
      have := enc_lt P D _ _ _ _ _ e12 hbp hap hg'
      have e : l2wbrSize K M D t = K*12^(M-t)*P*P*D := by
        unfold l2wbrSize
        rw [h4]; ring
      rw [e]; exact this
    have hB' : (0:ℤ) ≤ ((8^t*B : ℕ) : ℤ) := by positivity
    let Xf : ℕ → ℕ → ℤ := fun g' j => l2wbrV right rawN D t (l2wbrEnc P D (12*(i / D / (2*P) / (2*P))+j) (i / D / (2*P) % (2*P) % P) (i / D % (2*P) % P) g')
    have hx : ∀ j < 12, |Xf (i % D) j| ≤ ((8^t*B : ℕ) : ℤ) := fun j hj => iht _ (valid j _ hj hg)
    have hx' : ∀ j < 12, |Xf (i % D - 1) j| ≤ ((8^t*B : ℕ) : ℤ) := fun j hj => iht _ (valid j _ hj (by omega))
    rw [l2wbr_prog_eq_pf right _ _ (Xf (i % D)) (Xf (i % D - 1)) (i % D)]
    have := abs_prog_le right (decide (P ≤ i / D % (2*P))) (decide (P ≤ i / D / (2*P) % (2*P))) (Xf (i % D)) (Xf (i % D - 1)) (i % D) _ hB' hx hx'
    refine this.trans ?_
    push_cast
    rw [pow_succ]; push_cast; linarith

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

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

theorem l2wbrT_expand (right : Bool) (rawN : ℕ → ℤ) (A B : ℕ → Bool) (t h : ℕ) :
    l2wbrT right rawN A B t h =
      ∑ dd : Fin t → Fin 12, (∏ s : Fin t, l2wbrF right (A s) (B s) (dd s)) *
        C (rawN (h*12^t + ∑ s : Fin t, (dd s).val*12^s.val)) := by
  induction t generalizing h with
  | zero => simp [l2wbrT]
  | succ t ih =>
    simp only [l2wbrT, ih]
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.snocEquiv fun _ => Fin 12) _)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dd _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
    have : h*12^(t+1) + (∑ s : Fin t, (dd s).val*12^s.val + d.val*12^t) = (12*h+d.val)*12^t + ∑ s : Fin t, (dd s).val*12^s.val := by ring
    simp only [Fin.val_last]
    rw [this]; ring

theorem bits_exists (M : ℕ) (f : Fin M → Bool) :
    (∑ j : Fin M, if f j then 2^j.val else 0) < 2^M ∧
      ∀ j : Fin M, Nat.testBit (∑ j : Fin M, if f j then 2^j.val else 0) j.val = f j := by
  induction M with
  | zero => simp
  | succ M ih =>
    obtain ⟨h1, h2⟩ := ih (fun j => f j.succ)
    set a' := ∑ j : Fin M, if f j.succ then 2^j.val else 0 with ha'
    have hs : (∑ j : Fin (M+1), if f j then 2^j.val else 0) = (if f 0 then 1 else 0) + 2*a' := by
      rw [Fin.sum_univ_succ, ha', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]
      split_ifs <;> ring
    rw [hs]
    have hc : (if f 0 then 1 else 0) < 2 := by split_ifs <;> norm_num
    refine ⟨by rw [pow_succ]; omega, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have : ((if f 0 then 1 else 0) + 2*a') / 2 = a' := by split_ifs <;> omega
      rw [this]; exact h2 j

theorem l2wbvChMask_split {M : ℕ} (ch : Finset (LowRunSite M)) :
    l2wbvChMask ch = (∑ j : Fin M, if decide (Sum.inl j ∈ ch) then 2^j.val else 0) +
      2^M*(∑ j : Fin M, if decide (Sum.inr j ∈ ch) then 2^j.val else 0) := by
  unfold l2wbvChMask
  have : ∑ i ∈ ch, 2^l2wbvSiteBit i = ∑ i : LowRunSite M, if i ∈ ch then 2^l2wbvSiteBit i else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [this, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Sum.inl j ∈ ch <;> simp [l2wbvSiteBit, hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Sum.inr j ∈ ch <;> simp [l2wbvSiteBit, hj, pow_add]

theorem l2wbvRawIdx_split {M k : ℕ} (w : AlignedRawHalf M k) :
    l2wbvRawIdx w = (∑ j : Fin M, (3*(w.1 (.inl j)).val+(w.2 (.inl j)).val)*12^j.val) +
      12^M*∑ j : Fin k, (3*(w.1 (.inr j)).val+(w.2 (.inr j)).val)*12^j.val := by
  unfold l2wbvRawIdx
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [finSumFinEquiv_symm_apply_castAdd]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [finSumFinEquiv_symm_apply_natAdd, pow_add]; ring

theorem l2wbr_root_pf {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k) :
    ∃ a b : ℕ, a < 2^M ∧ b < 2^M ∧ l2wbvChMask ch = a+2^M*b ∧
      l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) M (l2wbvOuterIdx o) =
        lowRunChannelRoot right raw ch o := by
  obtain ⟨ha, hta⟩ := bits_exists M (fun j => decide (Sum.inl j ∈ ch))
  obtain ⟨hb, htb⟩ := bits_exists M (fun j => decide (Sum.inr j ∈ ch))
  refine ⟨_, _, ha, hb, l2wbvChMask_split ch, ?_⟩
  rw [l2wbrT_expand]
  unfold lowRunChannelRoot
  let e : (Fin M → Fin 4) × (Fin M → Fin 3) ≃ (Fin M → Fin 12) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  symm
  refine Fintype.sum_equiv e _ _ fun inner => ?_
  have hidx : l2wbvOuterIdx o*12^M + ∑ s : Fin M, (e inner s).val*12^s.val =
      l2wbvRawIdx (lowRunJoinOuter inner o) := by
    rw [l2wbvRawIdx_split]
    unfold l2wbvOuterIdx
    have : ∀ s : Fin M, (e inner s).val = (3*(inner.1 s).val+(inner.2 s).val) := by
      intro s
      simp [e, finProdFinEquiv]; ring
    simp only [this]
    dsimp only [lowRunJoinOuter, Sum.elim]
    ring
  rw [hidx, hraw]
  rw [mul_comm]
  congr 1
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hta j, htb j]
  show _ = l2wbrF right _ _ (finProdFinEquiv (inner.1 j, inner.2 j))
  simp only [l2wbrF, Equiv.symm_apply_apply]
  cases right <;> rfl

theorem l2wbr_prog_eq_done : stub_pi% @l2wbr_prog_eq.stmt := @l2wbr_prog_eq_pf
theorem l2wbrV_T_done : stub_pi% @l2wbrV_T.stmt := @l2wbrV_T_pf
theorem l2wbr_root_done : stub_pi% @l2wbr_root.stmt := @l2wbr_root_pf
theorem l2wbrV_bound_done : stub_pi% @l2wbrV_bound.stmt := @l2wbrV_bound_pf
theorem l2wbr_sizes_done : stub_pi% @l2wbr_sizes.stmt := @l2wbr_sizes_pf

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the key, table, fix and compare loops
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2vs_natw (hsw : (lim.space : ℤ) ≤ lim.word) {z : ℕ} (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

theorem l2vs_off_lt {t : ℕ} (ht : t < 8) : l2vsOff t < 12 := by unfold l2vsOff; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- The key loop: the raw digits of every key into `kt`, and their maximum in `v 11`. -/
theorem l2vsKeys_iends {σ : State} {r : Set ℤ} {m dk kt : ℕ} (raw : ℕ → ℕ → ℤ)
    (h5 : σ.loc 5 = m) (h6 : σ.loc 6 = dk) (h7 : σ.loc 7 = kt)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hsp : kt+8*m ≤ lim.space) (hdk : dk+15*m ≤ kt)
    (hraw : ∀ i < m, ∀ t < 8, σ.mem (dk+15*i+l2vsOff t) = raw i t ∧
      ((dk+15*i+l2vsOff t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 13 (v 5) l2vsKey) σ r (300*m+6) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ i < m, ∀ t < 8, σ'.mem (kt+8*i+t) = raw i t ∧ ((kt+8*i+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < kt ∨ kt+8*m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      (∀ i < m, ∀ t < 8, raw i t ≤ σ'.loc 11) ∧
      (∀ K : ℤ, σ.loc 11 ≤ K → (∀ i < m, ∀ t < 8, raw i t ≤ K) → σ'.loc 11 ≤ K) ∧
      σ.loc 11 ≤ σ'.loc 11 := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, ∀ t < 8, σ'.mem (kt+8*i+t) = raw i t ∧ ((kt+8*i+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < kt ∨ kt+8*j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      (∀ i < j, ∀ t < 8, raw i t ≤ σ'.loc 11) ∧
      (∀ K : ℤ, σ.loc 11 ≤ K → (∀ i < j, ∀ t < 8, raw i t ≤ K) → σ'.loc 11 ≤ K) ∧
      σ.loc 11 ≤ σ'.loc 11)
    m 290 ?_ ?_ ?_ ?_ (hW m (by omega)) ?_
  · refine ⟨fun y _ _ h3 _ _ _ => Function.update_of_ne h3 _ _,fun i hi => absurd hi (by omega),
      fun z _ => rfl,subset_rfl,fun i hi => absurd hi (by omega),fun K hK _ => ?_,?_⟩
    · simpa [Function.update_apply] using hK
    · simp [Function.update_apply]
  · rintro j σ1 r1 hj h13 ⟨i1,i2,i3,i4,i5,i6,i7⟩
    have l6 : σ1.loc 6 = dk := by rw [i1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6
    have l7 : σ1.loc 7 = kt := by rw [i1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
    unfold l2vsKey
    have hE14 : ESR lim σ1 r1 (v 6 +' k 15 *' v 13) ((dk+15*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var l6) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (hW _ (by omega)))
        (hW _ (by omega))
    refine IEnds.setG hE14 (by simp only [Expr.cost]; omega) fun σ2 h14 hl2 hm2 => ?_
    have hE15 : ESR lim σ2 r1 (v 7 +' k 8 *' v 13) ((kt+8*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [hl2 7 (by omega)]; exact l7))
        (ESR.mulN (ESR.const (by omega)) (ESR.var (by rw [hl2 13 (by omega)]; exact h13)) (hW _ (by omega)))
        (hW _ (by omega))
    refine IEnds.setG hE15 (by simp only [Expr.cost]; omega) fun σ3 h15 hl3 hm3 => ?_
    have h14' : σ3.loc 14 = ((dk+15*j : ℕ) : ℤ) := by rw [hl3 14 (by omega)]; exact h14
    have hm31 : σ3.mem = σ1.mem := hm3.trans hm2
    have hl31 : ∀ y, y ≠ 14 → y ≠ 15 → σ3.loc y = σ1.loc y := fun y a b => by rw [hl3 y b,hl2 y a]
    -- the first six digits
    refine IEnds.l2vsSeq (T₁ := 33*6+6) (l2vsPuts_iends (σ := σ3) (r := r1) (n := 6) (b0 := kt+8*j) (A := kt)
      (fun t => raw j t) (by omega) (by omega) (by omega) ?_ (by simp [Expr.cost]) (by simp [Expr.cost]))
      (fun σ4 r4 h4 => ?_) (by simp only [Expr.cost]; omega)
    · intro t σ' r' ht h12 hl hm hr
      have hl14 : σ'.loc 14 = ((dk+15*j : ℕ) : ℤ) := by rw [hl 14 (by omega) (by omega) (by omega)]; exact h14'
      have hl15 : σ'.loc 15 = ((kt+8*j : ℕ) : ℤ) := by rw [hl 15 (by omega) (by omega) (by omega)]; exact h15
      obtain ⟨hv,hlv⟩ := hraw j hj t (by omega)
      have ho : l2vsOff t = t := if_pos ht
      rw [ho] at hv hlv
      refine ⟨ESR.load (ESR.addN (ESR.var hl14) (ESR.var h12) (hW _ (by omega))) (by omega) ?_ ?_,
        ESR.addN (ESR.var hl15) (ESR.var h12) (hW _ (by omega))⟩
      · rw [hm _ (by omega),hm31,i3 _ (Or.inl (by omega))]; exact hv
      · exact hr (i4 hlv)
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := h4
    -- the last two digits
    refine IEnds.mono (l2vsPuts_iends (σ := σ4) (r := r4) (n := 2) (b0 := kt+8*j+6) (A := kt)
      (fun t => raw j (6+t)) (by omega) (by omega) (by omega) ?_ (by simp [Expr.cost]) (by simp [Expr.cost]))
      (by simp only [Expr.cost]; omega) ?_
    · intro t σ' r' ht h12 hl hm hr
      have hl14 : σ'.loc 14 = ((dk+15*j : ℕ) : ℤ) := by
        rw [hl 14 (by omega) (by omega) (by omega),p1 14 (by omega) (by omega) (by omega)]; exact h14'
      have hl15 : σ'.loc 15 = ((kt+8*j : ℕ) : ℤ) := by
        rw [hl 15 (by omega) (by omega) (by omega),p1 15 (by omega) (by omega) (by omega)]; exact h15
      obtain ⟨hv,hlv⟩ := hraw j hj (6+t) (by omega)
      have ho : l2vsOff (6+t) = 10+t := by unfold l2vsOff; rw [if_neg (by omega)]; omega
      rw [ho,← Nat.add_assoc] at hv hlv
      refine ⟨ESR.load (ESR.addN (ESR.addN (ESR.var hl14) (ESR.const (by omega)) (hW _ (by omega)))
        (ESR.var h12) (hW _ (by omega))) (by omega) ?_ ?_,
        ESR.addN (ESR.addN (ESR.var hl15) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var h12)
          (hW _ (by omega))⟩
      · rw [hm _ (by omega),p3 _ (Or.inl (by omega)),hm31,i3 _ (Or.inl (by omega))]; exact hv
      · exact hr (p4 (i4 hlv))
    rintro σ5 r5 ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩
    have hloc : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ5.loc y = σ1.loc y := fun y a b c e f => by
      rw [q1 y a b f,p1 y a b f,hl31 y c e]
    refine ⟨by rw [hloc 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13,
      fun y a b c e f g => ?_,fun i hi t ht => ?_,fun z hz => ?_,i4.trans (p4.trans q4),
      fun i hi t ht => ?_,fun K hK hR => ?_,?_⟩
    · simp only [Function.update_apply,if_neg c]
      rw [hloc y a b e f g,i1 y a b c e f g]
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [q3 _ (Or.inl (by omega)),p3 _ (Or.inl (by omega)),hm31]
        exact ⟨(i2 i hi t ht).1,q4 (p4 (i2 i hi t ht).2)⟩
      · by_cases h6 : t < 6
        · rw [q3 _ (Or.inl (by omega))]
          exact ⟨p2 t h6,q4 (p5 t h6)⟩
        · obtain ⟨u,rfl⟩ : ∃ u, t = 6+u := ⟨t-6,by omega⟩
          have e : kt+8*i+(6+u) = kt+8*i+6+u := by omega
          rw [e]
          exact ⟨q2 u (by omega),q5 u (by omega)⟩
    · simp only
      rw [q3 _ (by omega),p3 _ (by omega),hm31,i3 _ (by omega)]
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · have : σ3.loc 11 = σ1.loc 11 := hl31 11 (by omega) (by omega)
        have := i5 i hi t ht
        have := p6; have := q6
        omega
      · by_cases h6 : t < 6
        · have := p7 t h6; have := q6; omega
        · obtain ⟨u,rfl⟩ : ∃ u, t = 6+u := ⟨t-6,by omega⟩
          exact q7 u (by omega)
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      refine q8 K (p8 K ?_ fun t ht => hR j (by omega) t (by omega)) fun t ht => hR j (by omega) (6+t) (by omega)
      rw [hl31 11 (by omega) (by omega)]
      exact i6 K hK fun i hi t ht => hR i (by omega) t ht
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      have : σ3.loc 11 = σ1.loc 11 := hl31 11 (by omega) (by omega)
      have := p6; have := q6
      omega
  · rintro σ' r' - ⟨i1,i2,i3,i4,i5,i6,i7⟩
    exact ⟨i1,i2,i3,i4,i5,i6,i7⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- The table `mt[t] = t % sh` for `t < nb`. -/
theorem l2vsTab_iends {σ : State} {r : Set ℤ} {nb mt sh : ℕ}
    (h4 : σ.loc 4 = sh) (h10 : σ.loc 10 = nb) (h16 : σ.loc 16 = mt) (h18 : σ.loc 18 = 0)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) (hsp : mt+nb+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 10) l2vsTabStep) σ r (30*nb+6) fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 18 → σ'.loc y = σ.loc y) ∧
      (∀ t < nb, σ'.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < mt ∨ mt+nb ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 18 → σ'.loc y = σ.loc y) ∧ σ'.loc 18 = ((j % sh : ℕ) : ℤ) ∧
      (∀ t < j, σ'.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < mt ∨ mt+j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') nb 16 ?_ ?_ ?_ ?_ (hW nb (by omega)) ?_
  · refine ⟨fun y h1 _ => Function.update_of_ne h1 _ _,?_,fun t ht => absurd ht (by omega),fun z _ => rfl,
      subset_rfl⟩
    simp [Function.update_apply,h18]
  · rintro j σ1 r1 hj h12 ⟨i1,i18,i2,i3,i4⟩
    have l16 : σ1.loc 16 = mt := by rw [i1 16 (by omega) (by omega)]; exact h16
    have l4 : σ1.loc 4 = sh := by rw [i1 4 (by omega) (by omega)]; exact h4
    have hjm : j % sh ≤ j := Nat.mod_le _ _
    unfold l2vsTabStep
    refine IEnds.storeG (b := mt+j) (ESR.addN (ESR.var l16) (ESR.var h12) (hW _ (by omega))) (ESR.var i18)
      (by omega) (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
    refine IEnds.setG (ESR.addN (ESR.var (by rw [hl2]; exact i18)) (ESR.const (by omega)) (hW (j % sh+1) (by omega)))
      (by simp only [Expr.cost]; omega) fun σ3 h18' hl3 hm3 => ?_
    have l4' : σ3.loc 4 = sh := by rw [hl3 4 (by omega),hl2]; exact l4
    have hpost : ∀ σ4 : State, σ4.loc 18 = (((j+1) % sh : ℕ) : ℤ) → (∀ y, y ≠ 18 → σ4.loc y = σ3.loc y) →
        σ4.mem = σ3.mem → σ4.loc 12 = j ∧
          (∀ y, y ≠ 12 → y ≠ 18 → Function.update σ4.loc 12 ((j : ℤ)+1) y = σ.loc y) ∧
          Function.update σ4.loc 12 ((j : ℤ)+1) 18 = (((j+1) % sh : ℕ) : ℤ) ∧
          (∀ t < j+1, σ4.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ insert ((mt+j : ℕ) : ℤ) r1) ∧
          (∀ z, (z < mt ∨ mt+(j+1) ≤ z) → σ4.mem z = σ.mem z) ∧ r ⊆ insert ((mt+j : ℕ) : ℤ) r1 := by
      intro σ4 a1 a2 a3
      refine ⟨by rw [a2 12 (by omega),hl3 12 (by omega),hl2]; exact h12,fun y b1 b2 => ?_,?_,fun t ht => ?_,
        fun z hz => ?_,i4.trans (Set.subset_insert _ _)⟩
      · rw [Function.update_of_ne b1,a2 y b2,hl3 y b2,hl2]; exact i1 y b1 b2
      · rw [Function.update_of_ne (by omega)]; exact a1
      · rw [a3,hm3]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht|rfl
        · rw [ho2 _ (by omega)]; exact ⟨(i2 t ht).1,Set.mem_insert_of_mem _ (i2 t ht).2⟩
        · exact ⟨hm2,Set.mem_insert _ _⟩
      · rw [a3,hm3,ho2 _ (by omega)]; exact i3 z (by omega)
    have hms := l2vs_mod_succ j sh
    refine IEnds.l2vsIteEq (ESR.var h18') (ESR.var l4') (fun he => ?_) (fun he => ?_)
      (by simp only [Expr.cost]; omega)
    · have he' : j % sh+1 = sh := by exact_mod_cast he
      refine IEnds.l2vsSetL (ESR.const (by omega)) (by simp only [Expr.cost]; omega) fun σ4 a1 a2 a3 => ?_
      obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hpost σ4 (by rw [a1,hms,if_pos he']) a2 a3
      exact ⟨b1,b2,b3,b4,b5,b6⟩
    · have he' : ¬ j % sh+1 = sh := fun h => he (by exact_mod_cast h)
      obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hpost σ3 (by rw [h18',hms,if_neg he']) (fun _ _ => rfl) rfl
      exact IEnds.skip ⟨b1,b2,b3,b4,b5,b6⟩
  · rintro σ' r' - ⟨i1,-,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 10 (by omega) (by omega)]; exact h10,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- Digit 7 of every key through the table: `c7 i ↦ c7 i % sh`. -/
theorem l2vsFix_iends {σ : State} {r : Set ℤ} {m kt mt sh nb : ℕ} (c7 : ℕ → ℕ)
    (h5 : σ.loc 5 = m) (h7 : σ.loc 7 = kt) (h16 : σ.loc 16 = mt)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlay : kt+8*m ≤ mt) (hsp : mt+nb ≤ lim.space)
    (hc : ∀ i < m, σ.mem (kt+8*i+7) = (c7 i : ℤ) ∧ ((kt+8*i+7 : ℕ) : ℤ) ∈ r ∧ c7 i < nb)
    (htab : ∀ t < nb, σ.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 13 (v 5) l2vsFix) σ r (30*m+6) fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < m, σ'.mem (kt+8*i+7) = ((c7 i % sh : ℕ) : ℤ)) ∧
      (∀ z, (∀ i < m, z ≠ kt+8*i+7) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, σ'.mem (kt+8*i+7) = ((c7 i % sh : ℕ) : ℤ)) ∧
      (∀ z, (∀ i < j, z ≠ kt+8*i+7) → σ'.mem z = σ.mem z) ∧ r ⊆ r') m 20 ?_ ?_ ?_ ?_ (hW m (by omega)) ?_
  · exact ⟨fun y h1 _ => Function.update_of_ne h1 _ _,fun i hi => absurd hi (by omega),fun z _ => rfl,subset_rfl⟩
  · rintro j σ1 r1 hj h13 ⟨i1,i2,i3,i4⟩
    have l7 : σ1.loc 7 = kt := by rw [i1 7 (by omega) (by omega)]; exact h7
    have l16 : σ1.loc 16 = mt := by rw [i1 16 (by omega) (by omega)]; exact h16
    obtain ⟨c1,c2,c3⟩ := hc j hj
    obtain ⟨t1,t2⟩ := htab (c7 j) c3
    unfold l2vsFix
    refine IEnds.setG (ESR.addN (ESR.var l7) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (hW _ (by omega)))
      (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ2 h15 hl2 hm2 => ?_
    have hA : ESR lim σ2 r1 (v 15 +' k 7) ((kt+8*j+7 : ℕ) : ℤ) :=
      ESR.addN (ESR.var h15) (ESR.const (by omega)) (hW _ (by omega))
    have hin : ESR lim σ2 r1 (M (v 15 +' k 7)) ((c7 j : ℕ) : ℤ) := by
      refine ESR.load hA (by omega) ?_ (i4 c2)
      rw [hm2,i3 _ (fun i hi => by omega)]; exact c1
    have hout : ESR lim σ2 r1 (M (v 16 +' M (v 15 +' k 7))) ((c7 j % sh : ℕ) : ℤ) := by
      refine ESR.load (ESR.addN (ESR.var (by rw [hl2 16 (by omega)]; exact l16)) hin (hW _ (by omega)))
        (by omega) ?_ (i4 t2)
      rw [hm2,i3 _ (fun i hi => by omega)]; exact t1
    refine IEnds.l2vsStoreL hA hout (by omega) (by simp only [Expr.cost]; omega) fun σ3 hl3 hm3 ho3 => ?_
    refine ⟨by rw [hl3,hl2 13 (by omega)]; exact h13,fun y a b => ?_,fun i hi => ?_,fun z hz => ?_,
      i4.trans (Set.subset_insert _ _)⟩
    · show Function.update σ3.loc 13 ((j : ℤ)+1) y = σ.loc y
      rw [Function.update_of_ne a,hl3,hl2 y b]; exact i1 y a b
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [ho3 _ (by omega),hm2]; exact i2 i hi
      · exact hm3
    · simp only
      rw [ho3 _ (hz j (by omega)),hm2]; exact i3 z fun i hi => hz i (by omega)
  · rintro σ' r' - ⟨i1,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 5 (by omega) (by omega)]; exact h5,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- Compare the 8 digits of the records at `a` and `b`: flag `v 20` stays `0` iff they agree. -/
theorem l2vsCmps_iends {σ : State} {r : Set ℤ} {a b : ℕ}
    (h14 : σ.loc 14 = a) (h15 : σ.loc 15 = b) (h20 : σ.loc 20 = 0)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hrd : ∀ t < 8, ((a+t : ℕ) : ℤ) ∈ r ∧ ((b+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space ∧ b+t < lim.space) :
    IEnds lim P d (Stmt.for 12 (k 8) l2vsCmp) σ r 200 fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      (σ'.loc 20 = 0 ↔ ∀ t < 8, σ.mem (a+t) = σ.mem (b+t)) := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      (σ'.loc 20 = 0 ↔ ∀ t < j, σ.mem (a+t) = σ.mem (b+t))) 8 13 ?_ ?_ ?_ ?_ (by omega) ?_
  · refine ⟨fun y h1 _ => Function.update_of_ne h1 _ _,rfl,rfl,?_⟩
    simp [Function.update_apply,h20]
  · rintro j σ1 r1 hj h12 ⟨i1,i2,rfl,i3⟩
    obtain ⟨a1,a2,a3,a4⟩ := hrd j hj
    have l14 : σ1.loc 14 = a := by rw [i1 14 (by omega) (by omega)]; exact h14
    have l15 : σ1.loc 15 = b := by rw [i1 15 (by omega) (by omega)]; exact h15
    have hA := ESR.load (r := r1) (w := σ.mem (a+j)) (ESR.addN (ESR.var l14) (ESR.var h12) (hW _ (by omega)))
      (by omega) (by rw [i2]) a1
    have hB := ESR.load (r := r1) (w := σ.mem (b+j)) (ESR.addN (ESR.var l15) (ESR.var h12) (hW _ (by omega)))
      (by omega) (by rw [i2]) a2
    unfold l2vsCmp
    refine IEnds.l2vsIteEq hA hB (fun he => ?_) (fun he => ?_) (by simp only [Expr.cost]; omega)
    · refine IEnds.skip ⟨h12,fun y y1 y2 => ?_,i2,rfl,?_⟩
      · dsimp only; rw [Function.update_of_ne y1]; exact i1 y y1 y2
      · dsimp only; rw [Function.update_of_ne (by omega),i3]
        constructor
        · intro h t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht|rfl
          · exact h t ht
          · exact he
        · intro h t ht; exact h t (by omega)
    · refine IEnds.l2vsSetL (ESR.const (by omega)) (by simp only [Expr.cost]; omega) fun σ2 a5 a6 a7 => ?_
      refine ⟨by rw [a6 12 (by omega)]; exact h12,fun y y1 y2 => ?_,a7.trans i2,rfl,?_⟩
      · dsimp only; rw [Function.update_of_ne y1,a6 y y2]; exact i1 y y1 y2
      · dsimp only; rw [Function.update_of_ne (by omega),a5]
        constructor
        · intro h; norm_num at h
        · intro h; exact absurd (h j (by omega)) he
  · rintro σ' r' - ⟨i1,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · intro j σ' r' _ _ _
    exact ⟨by simp [Expr.Safe]; omega,rfl,trivial⟩
  · simp only [Expr.cost]; omega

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
# L2 writer, vec, sort: the break scan

`l2vsScan` writes the bucket starts of the sorted keys at `sb`: the break list
`l2vsBrk f m` of the sorted codes `f`, then `m` (`l2vsScan_iends`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Scan

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the scan loop. -/
def L2vsScanInv (f : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (m sb : ℕ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 20 → σ.loc y = σ0.loc y) ∧
  σ.loc 18 = ((l2wBrk f j).length : ℤ) ∧
  (∀ z, (z < sb ∨ sb+m+1 ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ b (h : b < (l2wBrk f j).length), σ.mem (sb+b) = ((l2wBrk f j)[b] : ℤ) ∧ ((sb+b : ℕ) : ℤ) ∈ r) ∧
  r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2vsScan_iends {σ : State} {r : Set ℤ} {m kt ord sb : ℕ} (π : List ℕ) (f : ℕ → ℕ)
    (h5 : σ.loc 5 = m) (h7 : σ.loc 7 = kt) (h8 : σ.loc 8 = ord) (h17 : σ.loc 17 = sb)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlen : π.length = m) (hlt : ∀ i ∈ π, i < m) (hseg : SegN σ.mem ord π)
    (hpl : OracleWalshInitializedRange r ord m)
    (hrec : ∀ i < m, ∀ t < 8, ((kt+8*i+t : ℕ) : ℤ) ∈ r)
    (hlay : kt+8*m ≤ ord) (hlay2 : ord+m ≤ sb) (hsp : sb+m+1 ≤ lim.space)
    (hf : ∀ j, j+1 < m → (f (j+1) = f j ↔
      ∀ t < 8, σ.mem (kt+8*π.getD (j+1) 0+t) = σ.mem (kt+8*π.getD j 0+t))) :
    IEnds lim P d l2vsScan σ r (250*m+50) fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 20 → σ'.loc y = σ.loc y) ∧
      σ'.loc 18 = ((l2vsBrk f m).length : ℤ) ∧
      (∀ z, (z < sb ∨ sb+m+1 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ b ≤ (l2vsBrk f m).length, σ'.mem (sb+b) = (l2wOff (l2vsBrk f m) m b : ℤ) ∧
        ((sb+b : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  have hgl : ∀ i < m, π.getD i 0 < m := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem _)
  unfold l2vsScan
  refine IEnds.l2vsIteEq (ESR.var h5) (ESR.const (n := 0) (by omega)) (fun hm0 => ?_) (fun hm0 => ?_)
    (by simp only [Expr.cost]; omega)
  · -- no keys
    have hm : m = 0 := by exact_mod_cast hm0
    subst hm
    refine IEnds.storeG (b := sb) (ESR.var h17) (ESR.const (n := 0) (by omega)) (by omega)
      (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
    refine IEnds.l2vsSetL (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ2 a1 a2 a3 => ?_
    have hB : l2vsBrk f 0 = [] := by simp [l2vsBrk]
    rw [hB]
    refine ⟨fun y _ _ _ _ y5 _ => by rw [a2 y y5,hl1],by rw [a1]; simp,
      fun z hz => by rw [a3,ho1 z (by omega)],fun b hb => ?_,Set.subset_insert _ _⟩
    simp only [List.length_nil,Nat.le_zero] at hb
    subst hb
    refine ⟨by rw [a3]; simpa [l2wOff] using hm1,Set.mem_insert _ _⟩
  · have hm : 0 < m := by
      have : (m : ℤ) ≠ ((0 : ℕ) : ℤ) := hm0
      have : m ≠ 0 := by exact_mod_cast this
      omega
    have hB : l2vsBrk f m = l2wBrk f (m-1) := if_neg (by omega)
    rw [hB]
    refine IEnds.storeG (b := sb) (ESR.var h17) (ESR.const (n := 0) (by omega)) (by omega)
      (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
    refine IEnds.setG (x := 18) (ESR.const (n := 1) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ2 h18 hl2 hm2 => ?_
    have hBrkLen : ∀ j, (l2wBrk f j).length ≤ j+1 := l2wBrk_length_le
    refine IEnds.l2vsSeq (T₁ := (m-1)*250+8) (Q₁ := L2vsScanInv f σ (insert ((sb : ℕ) : ℤ) r) m sb (m-1))
      ?_ ?_ (by simp only [Expr.cost]; omega)
    · refine IEnds.forVar (L2vsScanInv f σ (insert ((sb : ℕ) : ℤ) r) m sb) (m-1) (fun _ => 240) ?_ ?_
        (fun σ' r' _ h => h) ?_ (hW _ (by omega)) ?_
      · refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,subset_rfl⟩
        · show Function.update σ2.loc 13 0 y = σ.loc y
          rw [Function.update_of_ne y2,hl2 y y5,hl1]
        · show Function.update σ2.loc 13 0 18 = _
          rw [Function.update_of_ne (by omega),h18]; simp [l2wBrk]
        · show σ2.mem z = σ.mem z
          rw [hm2,ho1 z (by omega)]
        · simp only [l2wBrk,List.length_singleton] at hb
          obtain rfl : b = 0 := by omega
          show σ2.mem (sb+0) = _ ∧ _
          rw [hm2]
          simp only [Nat.add_zero]
          exact ⟨by rw [hm1]; simp [l2wBrk],Set.mem_insert _ _⟩
      · intro j σ1' r1 hj h13 hI
        obtain ⟨i1,i18,i2,i3,i4⟩ := hI
        have l7 : σ1'.loc 7 = kt := by rw [i1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
        have l8 : σ1'.loc 8 = ord := by rw [i1 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h8
        have l17 : σ1'.loc 17 = sb := by rw [i1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17
        have hmem : ∀ z < sb, σ1'.mem z = σ.mem z := fun z hz => i2 z (Or.inl hz)
        have hr' : r ⊆ r1 := (Set.subset_insert _ _).trans i4
        have hseg' : SegN σ1'.mem ord π := fun i hi => by
          have : i < m := by simpa [hlen] using hi
          rw [hmem _ (by omega)]; exact hseg i hi
        have hpl' : OracleWalshInitializedRange r1 ord π.length := by rw [hlen]; exact hpl.mono hr'
        have hj1 : j+1 < π.length := by omega
        have hA1 : ESR lim σ1' r1 (v 8 +' v 13 +' k 1) ((ord+(j+1) : ℕ) : ℤ) :=
          ESR.addN (za := ord+j) (zb := 1) (ESR.addN (ESR.var l8) (ESR.var h13) (hW _ (by omega)))
            (ESR.const (by omega)) (hW _ (by omega))
        have hq1 := l2wbk_permload_esr hA1 hj1 hseg' hpl' (by omega)
        have hg1 := hgl (j+1) (by omega)
        have hg0 := hgl j (by omega)
        refine IEnds.setG (ESR.addN (ESR.var l7) (ESR.mulN (ESR.const (by omega)) hq1 (hW _ (by omega)))
          (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ2' h14 hl2' hm2' => ?_
        have hseg2 : SegN σ2'.mem ord π := by rw [hm2']; exact hseg'
        have hA0 : ESR lim σ2' r1 (v 8 +' v 13) ((ord+j : ℕ) : ℤ) :=
          ESR.addN (ESR.var (by rw [hl2' 8 (by omega)]; exact l8)) (ESR.var (by rw [hl2' 13 (by omega)]; exact h13))
            (hW _ (by omega))
        have hq0 := l2wbk_permload_esr hA0 (by omega) hseg2 hpl' (by omega)
        refine IEnds.setG (ESR.addN (ESR.var (by rw [hl2' 7 (by omega)]; exact l7))
          (ESR.mulN (ESR.const (by omega)) hq0 (hW _ (by omega))) (hW _ (by omega)))
          (by simp only [Expr.cost]; omega) fun σ3 h15 hl3 hm3 => ?_
        refine IEnds.setG (x := 20) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
          fun σ4 h20 hl4 hm4 => ?_
        have h14' : σ4.loc 14 = ((kt+8*π.getD (j+1) 0 : ℕ) : ℤ) := by
          rw [hl4 14 (by omega),hl3 14 (by omega)]; exact h14
        have h15' : σ4.loc 15 = ((kt+8*π.getD j 0 : ℕ) : ℤ) := by rw [hl4 15 (by omega)]; exact h15
        have hm41 : σ4.mem = σ1'.mem := by rw [hm4,hm3,hm2']
        refine IEnds.l2vsSeq (T₁ := 200) (l2vsCmps_iends (σ := σ4) (r := r1) h14' h15' (by rw [h20]; rfl) hsw h100
          (fun t ht => ⟨hr' (hrec _ hg1 t ht),hr' (hrec _ hg0 t ht),by omega,by omega⟩))
          (fun σ5 r5 h5' => ?_) (by simp only [Expr.cost]; omega)
        obtain ⟨c1,c2,rfl,c3⟩ := h5'
        have hloc5 : ∀ y, y ≠ 12 → y ≠ 14 → y ≠ 15 → y ≠ 20 → σ5.loc y = σ1'.loc y := fun y a b c e => by
          rw [c1 y a e,hl4 y e,hl3 y c,hl2' y b]
        have hiff : σ5.loc 20 = 0 ↔ f (j+1) = f j := by
          rw [c3,hf j (by omega),hm41]
          constructor
          · intro h t ht
            rw [← hmem _ (by omega),← hmem _ (by omega)]; exact h t ht
          · intro h t ht
            rw [hmem _ (by omega),hmem _ (by omega)]; exact h t ht
        have l18 : σ5.loc 18 = ((l2wBrk f j).length : ℤ) := by
          rw [hloc5 18 (by omega) (by omega) (by omega) (by omega)]; exact i18
        have l13 : σ5.loc 13 = j := by rw [hloc5 13 (by omega) (by omega) (by omega) (by omega)]; exact h13
        refine IEnds.l2vsIteEq (ESR.var rfl) (ESR.const (n := 0) (by omega)) (fun he => ?_) (fun he => ?_)
          (by simp only [Expr.cost]; omega)
        · have hfe : f (j+1) = f j := hiff.1 (by exact_mod_cast he)
          have hB' : l2wBrk f (j+1) = l2wBrk f j := by rw [l2wBrk_succ,if_pos hfe,List.append_nil]
          refine IEnds.skip ⟨l13,?_⟩
          simp only [L2vsScanInv]
          rw [hB']
          refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,i4⟩
          · rw [Function.update_of_ne y2,hloc5 y y1 y3 y4 y6]; exact i1 y y1 y2 y3 y4 y5 y6
          · rw [Function.update_of_ne (by omega)]; exact l18
          · rw [c2,hm41]; exact i2 z hz
          · rw [c2,hm41]; exact i3 b hb
        · have hfe : ¬ f (j+1) = f j := fun h => he (by rw [hiff.2 h]; rfl)
          have hB' : l2wBrk f (j+1) = l2wBrk f j ++ [j+1] := by rw [l2wBrk_succ,if_neg hfe]
          have hLj := hBrkLen j
          generalize hL : l2wBrk f j = L at i18 i3 hB' hLj l18
          have hS1 : ESR lim σ5 r5 (v 17 +' v 18) ((sb+L.length : ℕ) : ℤ) :=
            ESR.addN (ESR.var (by rw [hloc5 17 (by omega) (by omega) (by omega) (by omega)]; exact l17))
              (ESR.var l18) (hW _ (by omega))
          have hS2 : ESR lim σ5 r5 (v 13 +' k 1) ((j+1 : ℕ) : ℤ) :=
            ESR.addN (ESR.var l13) (ESR.const (by omega)) (hW _ (by omega))
          refine IEnds.storeG hS1 hS2 (by omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
          refine IEnds.l2vsSetL (ESR.addN (ESR.var (by rw [hl6]; exact l18)) (ESR.const (n := 1) (by omega))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ7 a1 a2 a3 => ?_
          refine ⟨by rw [a2 13 (by omega),hl6]; exact l13,?_⟩
          simp only [L2vsScanInv]
          rw [hB']
          refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,
            i4.trans (Set.subset_insert _ _)⟩
          · rw [Function.update_of_ne y2,a2 y y5,hl6,hloc5 y y1 y3 y4 y6]; exact i1 y y1 y2 y3 y4 y5 y6
          · rw [Function.update_of_ne (by omega),a1]; simp
          · rw [a3,ho6 _ (by omega),c2,hm41]; exact i2 z hz
          · simp only [List.length_append,List.length_singleton] at hb
            rw [a3]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb|rfl
            · rw [ho6 _ (by omega),c2,hm41,List.getElem_append_left hb]
              exact ⟨(i3 b hb).1,Set.mem_insert_of_mem _ (i3 b hb).2⟩
            · rw [hm6]; simp
      · rintro j σ' r' hj - ⟨i1,-⟩
        have l5 : σ'.loc 5 = ((m : ℕ) : ℤ) := by
          rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
        have := ESR.subN (r := r') (ESR.var l5) (ESR.const (n := 1) (by omega)) hm (hW _ (by omega))
        exact ⟨this.1,this.2.1,this.2.2⟩
      · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
        have : (m-1)*(1+1+1+240+7) = (m-1)*250 := by ring
        omega
    · rintro σ' r' ⟨i1,i18,i2,i3,i4⟩
      have l17 : σ'.loc 17 = sb := by rw [i1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17
      have l5 : σ'.loc 5 = m := by rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
      have hLl := hBrkLen (m-1)
      generalize hL : l2wBrk f (m-1) = L at i18 i3 hLl ⊢
      have hS1 : ESR lim σ' r' (v 17 +' v 18) ((sb+L.length : ℕ) : ℤ) :=
        ESR.addN (ESR.var l17) (ESR.var i18) (hW _ (by omega))
      refine IEnds.l2vsStoreL hS1 (ESR.var l5) (by omega) (by simp only [Expr.cost]; omega) fun σ'' a1 a2 a3 => ?_
      refine ⟨fun y y1 y2 y3 y4 y5 y6 => by rw [a1]; exact i1 y y1 y2 y3 y4 y5 y6,by rw [a1]; exact i18,
        fun z hz => by rw [a3 _ (by omega)]; exact i2 z hz,fun b hb => ?_,
        (Set.subset_insert _ _).trans (i4.trans (Set.subset_insert _ _))⟩
      rcases Nat.lt_or_ge b L.length with hb'|hb'
      · rw [a3 _ (by omega),l2wOff_lt_of hb']
        exact ⟨(i3 b hb').1,Set.mem_insert_of_mem _ (i3 b hb').2⟩
      · obtain rfl : b = L.length := by omega
        rw [a2,l2wOff_len]
        exact ⟨rfl,Set.mem_insert _ _⟩

end Scan

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the tail of the body

`l2vsTail_iends`: after the keys, the table and digit 7 are in place, the radix sort, the bucket
scan and the record finish the body.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem ESR.l2vsTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

/-- The cells of key `i` only read the words `< 12` of its record. -/
theorem l2vs_cell_congr {sh : ℕ} {μ μ' : ℕ → ℤ} {dk i : ℕ}
    (h : ∀ t < 12, μ' (dk+15*i+t) = μ (dk+15*i+t)) : l2wbvCellAt sh μ' dk i = l2wbvCellAt sh μ dk i := by
  have h0 := h 0 (by norm_num)
  simp only [Nat.add_zero] at h0
  simp only [l2wbvCellAt,h0,h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 10 (by norm_num),
    h 4 (by norm_num),h 11 (by norm_num),h 5 (by norm_num)]

def l2vsTime (m K : ℕ) : ℕ := 1300*m+500*K+2000

set_option maxHeartbeats 32000000 in
theorem l2vsTail_iends {lim : Limits} {P : Program} {d base : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    {e sh m dk K kt ord cnt nb mt sb T : ℕ} {σ4 : State} {r4 : Set ℤ}
    (hR : P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)))
    (hC : P[base+2]? = some countSortBody) (hCp : P[base+3]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hdk : dk+15*m ≤ e)
    (hraw : ∀ i < m, ∀ t < 12, 0 ≤ μ (dk+15*i+t) ∧ μ (dk+15*i+t) < K ∧ ((dk+15*i+t : ℕ) : ℤ) ∈ live)
    (hK : 1 ≤ K) (hroom : e+11*m+2*K+6 ≤ lim.space)
    (hkt : kt = e+4) (hord : ord = kt+8*m) (hcnt : cnt = ord+2*m) (hmt : mt = cnt+nb+1) (hsb : sb = mt+nb)
    (hnb1 : 1 ≤ nb) (hnbK : nb ≤ K)
    (hT : l2vsTime m K ≤ T+40+(300*m+6)+16+(30*nb+6)+(30*m+6))
    (u3 : σ4.loc 3 = e) (u5 : σ4.loc 5 = m) (u7 : σ4.loc 7 = kt) (u8 : σ4.loc 8 = ord)
    (u9 : σ4.loc 9 = cnt) (u10 : σ4.loc 10 = nb) (u17 : σ4.loc 17 = sb)
    (hdig : ∀ i < m, ∀ t < 8, σ4.mem (kt+8*i+t) = (l2vsDig sh μ dk i t : ℤ) ∧
      ((kt+8*i+t : ℕ) : ℤ) ∈ r4 ∧ l2vsDig sh μ dk i t < nb)
    (hmem4 : ∀ z < kt, σ4.mem z = μ z) (hhi : ∀ z, sb+m+1 ≤ z → σ4.mem z = μ z)
    (hlive0 : live ⊆ r4) :
    IEnds lim P d (.call (base+1) [v 5, v 7, k 8, v 9, v 10, v 8] 21 ;; l2vsScan ;; l2vsRec) σ4 r4 T
      fun σ' r' => ∃ f : ℕ, σ'.loc 0 = (e : ℤ) ∧ e ≤ f ∧ f ≤ e+11*m+2*K+6 ∧ live ⊆ r' ∧
        (∀ z, (z < e ∨ f ≤ z) → σ'.mem z = μ z) ∧ L2WBVSortAt sh σ'.mem r' dk m e e f := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  unfold l2vsTime at hT
  -- the radix sort
  have hRad := l2bkRadix_imeets (lim := lim) (P := P) (d := d+1) (p := base+1) (pCount := base+2)
    (pCopy := base+3) (np := 8) (n := m) (key := kt) (stride := 8) (cnt := cnt) (nb := nb) (perm := ord)
    (μ := σ4.mem) (r := r4) (l2vsDig sh μ dk) hR hC hCp (by omega) hsw (by omega) le_rfl (by omega)
    (by rw [hord]; omega) (by omega) (by omega)
    (fun i hi t ht => by rw [show kt+i*8+t = kt+8*i+t by ring]; exact (hdig i hi t ht).1)
    (fun i hi t ht => (hdig i hi t ht).2.2)
    (fun i hi t ht => by rw [show kt+i*8+t = kt+8*i+t by ring]; exact (hdig i hi t ht).2.1)
  refine IEnds.callG hRad (.cons (ESR.var u5) (.cons (ESR.var u7) (.cons (ESR.const (by omega))
    (.cons (ESR.var u9) (.cons (ESR.var u10) (.cons (ESR.var u8) .nil)))))) (by omega)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; unfold l2bkRadixTime; linarith)
    fun ret μ5 r5 hRet σ5 h21 hl5 hm5 => ?_
  obtain ⟨-,⟨π,hπ,hseg,hsort⟩,y1,y2,y3,y4⟩ := hRet
  have hlen : π.length = m := by rw [hπ.length_eq,List.length_range]
  have hπlt : ∀ i ∈ π, i < m := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  have v5 : σ5.loc 5 = m := by rw [hl5 5 (by omega)]; exact u5
  have v7 : σ5.loc 7 = kt := by rw [hl5 7 (by omega)]; exact u7
  have v8 : σ5.loc 8 = ord := by rw [hl5 8 (by omega)]; exact u8
  have v17 : σ5.loc 17 = sb := by rw [hl5 17 (by omega)]; exact u17
  have v3 : σ5.loc 3 = e := by rw [hl5 3 (by omega)]; exact u3
  have hmem5 : ∀ z < ord, σ5.mem z = σ4.mem z := fun z hz => by rw [hm5]; exact y1 z hz
  -- the sorted codes
  set dg : ℕ → ℕ → ℕ := fun i t => if t < 8 then l2vsDig sh μ dk i t else 0 with hdg
  set f : ℕ → ℕ := fun j => l2bkCode dg nb 8 (π.getD j 0) with hf
  have hgl : ∀ j < m, π.getD j 0 < m := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hπlt _ (List.getElem_mem _)
  have hfiff : ∀ j < m, ∀ j' < m, f j = f j' ↔
      ∀ t < 8, l2vsDig sh μ dk (π.getD j 0) t = l2vsDig sh μ dk (π.getD j' 0) t := fun j hj j' hj' =>
    l2vs_code_iff (fun t ht => (hdig _ (hgl j hj) t ht).2.2) (fun t ht => (hdig _ (hgl j' hj') t ht).2.2)
  have hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j := fun i j hij hj =>
    l2bk_pairwise_mono hsort hij (by omega)
  -- the scan
  refine IEnds.l2vsSeq (T₁ := 250*m+50) (l2vsScan_iends (σ := σ5) (r := r5) π f v5 v7 v8 v17 hsw h100 hlen hπlt
    (by rw [hm5]; exact hseg) (by simpa using y4) (fun i hi t ht => y3 (hdig i hi t ht).2.1) (by omega) (by omega)
    (by omega) ?_) (fun σ6 r6 hsc => ?_)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; unfold l2bkRadixTime; omega)
  · intro j hj
    rw [hfiff (j+1) hj j (by omega)]
    have hg1 := hgl (j+1) hj
    have hg0 := hgl j (by omega)
    constructor
    · intro h t ht
      rw [hmem5 _ (by omega),hmem5 _ (by omega),(hdig _ hg1 t ht).1,(hdig _ hg0 t ht).1,h t ht]
    · intro h t ht
      have := h t ht
      rw [hmem5 _ (by omega),hmem5 _ (by omega),(hdig _ hg1 t ht).1,(hdig _ hg0 t ht).1] at this
      exact_mod_cast this
  obtain ⟨w1,w18,w2,w3,w4⟩ := hsc
  obtain ⟨b0,bLen,bLe,bInc,bIn,bDist⟩ := l2vs_brk hmono
  have hoffle := l2vs_off_le hmono
  generalize hLdef : l2vsBrk f m = L at w18 w3 b0 bLen bLe bInc bIn bDist hoffle
  have z3 : σ6.loc 3 = e := by rw [w1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v3
  have z5 : σ6.loc 5 = m := by rw [w1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v5
  have z8 : σ6.loc 8 = ord := by rw [w1 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v8
  have z17 : σ6.loc 17 = sb := by rw [w1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v17
  have hzz : True → σ6.loc 3 = e ∧ σ6.loc 5 = m ∧ σ6.loc 8 = ord ∧ σ6.loc 17 = sb ∧ σ6.loc 18 = L.length :=
    fun _ => ⟨z3,z5,z8,z17,w18⟩
  clear z3 z5 z8 z17 w18 u3 u5 u7 u8 u9 u10 u17 v3 v5 v7 v8 v17 h21
  -- the record
  unfold l2vsRec
  refine IEnds.storeG (b := e) (ESR.var (hzz trivial).1) ((ESR.addN (ESR.addN (ESR.var (hzz trivial).2.2.2.1) (ESR.var (hzz trivial).2.1) (hW _ (by omega)))
    (ESR.const (n := 1) (by omega)) (hW _ (by omega)))) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ7 a7 b7 c7 => ?_
  refine IEnds.storeG (b := e+1) (ESR.addN (ESR.var (show σ7.loc 3 = ((e : ℕ) : ℤ) by rw [a7]; exact (hzz trivial).1)) (ESR.const (n := 1) (by omega))
    (hW _ (by omega))) (ESR.var (show σ7.loc 18 = ((L.length : ℕ) : ℤ) by rw [a7]; exact (hzz trivial).2.2.2.2)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ8 a8 b8 c8 => ?_
  refine IEnds.storeG (b := e+2) (ESR.addN (ESR.var (show σ8.loc 3 = ((e : ℕ) : ℤ) by rw [a8,a7]; exact (hzz trivial).1)) (ESR.const (n := 2) (by omega))
    (hW _ (by omega))) (ESR.var (show σ8.loc 8 = ((ord : ℕ) : ℤ) by rw [a8,a7]; exact (hzz trivial).2.2.1)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ9 a9 b9 c9 => ?_
  refine IEnds.storeG (b := e+3) (ESR.addN (ESR.var (show σ9.loc 3 = ((e : ℕ) : ℤ) by rw [a9,a8,a7]; exact (hzz trivial).1)) (ESR.const (n := 3) (by omega))
    (hW _ (by omega))) (ESR.var (show σ9.loc 17 = ((sb : ℕ) : ℤ) by rw [a9,a8,a7]; exact (hzz trivial).2.2.2.1)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ10 a10 b10 c10 => ?_
  refine IEnds.l2vsSetL (x := 0) (ESR.var (show σ10.loc 3 = ((e : ℕ) : ℤ) by rw [a10,a9,a8,a7]; exact (hzz trivial).1)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ11 a11 b11 c11 => ?_
  -- the final memory
  have hfin : ∀ z, z ≠ e → z ≠ e+1 → z ≠ e+2 → z ≠ e+3 → σ11.mem z = σ6.mem z := fun z h1 h2 h3 h4 => by
    rw [c11,c10 z h4,c9 z h3,c8 z h2,c7 z h1]
  have hfin6 : ∀ z, kt ≤ z → σ11.mem z = σ6.mem z := fun z hz => hfin z (by omega) (by omega) (by omega) (by omega)
  have hlow : ∀ z < kt, e+3 < z ∨ z < e → σ11.mem z = μ z := fun z hz hz' => by
    rw [hfin z (by omega) (by omega) (by omega) (by omega),w2 z (Or.inl (by omega)),hmem5 z (by omega),
      hmem4 z hz]
  have hdkμ : ∀ z < e, σ11.mem z = μ z := fun z hz => hlow z (by omega) (Or.inr hz)
  have hlive : live ⊆ r6 := hlive0.trans (y3.trans w4)
  have hins : r6 ⊆ insert ((e+3 : ℕ) : ℤ) (insert ((e+2 : ℕ) : ℤ) (insert ((e+1 : ℕ) : ℤ) (insert ((e : ℕ) : ℤ) r6))) :=
    fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))
  have hcellμ : ∀ i < m, l2wbvCellAt sh σ11.mem dk i = l2wbvCellAt sh μ dk i := fun i hi =>
    l2vs_cell_congr fun t ht => hdkμ _ (by omega)
  have hcell : ∀ i < m, ∀ i' < m, l2wbvCellAt sh σ11.mem dk i = l2wbvCellAt sh σ11.mem dk i' ↔
      ∀ t < 8, l2vsDig sh μ dk i t = l2vsDig sh μ dk i' t := fun i hi i' hi' => by
    rw [hcellμ i hi,hcellμ i' hi']
    exact l2vs_cell_iff (fun t ht => (hraw i hi t ht).1) (fun t ht => (hraw i' hi' t ht).1)
  have hnodup : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  refine ⟨sb+m+1,a11,by omega,by omega,hlive.trans hins,fun z hz => ?_,L.length,ord,sb,fun t => π.getD t 0,
    l2wOff L m,?_⟩
  · rcases hz with hz|hz
    · exact hdkμ z hz
    · rw [hfin6 z (by omega),w2 z (Or.inr hz),hm5,y2 z (by omega),hhi z (by omega)]
  refine ⟨fun i hi => ?_,fun i h0 h4 => ?_,le_rfl,by omega,by omega,by omega,fun i h0 h4 => ?_,by omega,by omega,
    fun i h0 h4 => ?_,fun t ht => ?_,fun t ht t' ht' h => ?_,fun s hs => ?_,b0,bLen,bInc,
    fun s hs t h1 h2 => ?_,fun s hs s' hs' h => ?_⟩
  · simp only [List.length_cons,List.length_nil] at hi
    have e0 : σ11.mem e = ((sb+m+1 : ℕ) : ℤ) := by rw [c11,c10 e (by omega),c9 e (by omega),c8 e (by omega),b7]
    have e1 : σ11.mem (e+1) = (L.length : ℤ) := by rw [c11,c10 _ (by omega),c9 _ (by omega),b8]
    have e2 : σ11.mem (e+2) = (ord : ℤ) := by rw [c11,c10 _ (by omega),b9]
    have e3 : σ11.mem (e+3) = (sb : ℤ) := by rw [c11,b10]
    interval_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp
  · have := y4 i h0 h4
    exact hins (w4 this)
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n ≤ L.length := by omega
    exact hins (by simpa using (w3 n hn).2)
  · refine ⟨?_,hgl t ht⟩
    rw [hfin6 _ (by omega),w2 _ (Or.inl (by omega)),hm5]
    exact hseg.read (by omega)
  · simp only at h
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at h
    exact (hnodup.getElem_inj_iff).mp h
  · rw [hfin6 _ (by omega)]; exact (w3 s hs).1
  · have hsl := hoffle (s+1) (by omega)
    have hs0 := hoffle s (by omega)
    have hbs := bInc s hs
    have hft := bIn s hs t h1 h2
    simp only
    rw [hcell _ (hgl t (by omega)) _ (hgl _ (by omega))]
    exact (hfiff t (by omega) _ (by omega)).mp hft
  · simp only at h
    have hsl := bInc s hs
    have hsl' := bInc s' hs'
    have h1 := hoffle (s+1) (by omega)
    have h2 := hoffle (s'+1) (by omega)
    rw [hcell _ (hgl _ (by omega)) _ (hgl _ (by omega))] at h
    exact bDist s hs s' hs' ((hfiff _ (by omega) _ (by omega)).mpr h)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the body

`l2vsBody_imeets`: from `[r, lay, d₁, e]`, with the header word `sh` at `M(lay+1)+4`, `m` and `dk`
at `d₁+1, d₁+2`, and every raw cell word in `[0, K)`, the body writes the buckets
`L2WBVSortAt sh` at `so = e` inside `[e, e+11m+2K+6)` in `1300m+500K+2000` steps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


set_option maxHeartbeats 64000000 in
theorem l2vsBody_imeets {lim : Limits} {P : Program} {d base : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    {r lay d₁ e hdr sh m dk K : ℕ}
    (hb0 : P[base]? = some (l2vsBody (base+1)))
    (hR : P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)))
    (hC : P[base+2]? = some countSortBody) (hCp : P[base+3]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (mh : μ (lay+1) = hdr) (msh : μ (hdr+4) = sh) (mm : μ (d₁+1) = m) (mdk : μ (d₁+2) = dk)
    (lh : ((lay+1 : ℕ) : ℤ) ∈ live) (lsh : ((hdr+4 : ℕ) : ℤ) ∈ live)
    (lm : ((d₁+1 : ℕ) : ℤ) ∈ live) (ldk : ((d₁+2 : ℕ) : ℤ) ∈ live)
    (hlo1 : lay+1 < e) (hlo2 : hdr+4 < e) (hlo3 : d₁+2 < e) (hdk : dk+15*m ≤ e)
    (hraw : ∀ i < m, ∀ t < 12, 0 ≤ μ (dk+15*i+t) ∧ μ (dk+15*i+t) < K ∧ ((dk+15*i+t : ℕ) : ℤ) ∈ live)
    (hK : 1 ≤ K) (hroom : e+11*m+2*K+6 ≤ lim.space) :
    IMeets lim P base d [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)] μ live (l2vsTime m K)
      fun ret μ' live' => ∃ f : ℕ, ret = (e : ℤ) ∧ e ≤ f ∧ f ≤ e+11*m+2*K+6 ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = μ z) ∧ L2WBVSortAt sh μ' live' dk m e e f := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  obtain ⟨kt,hkt⟩ : ∃ kt, kt = e+4 := ⟨_,rfl⟩
  obtain ⟨ord,hord⟩ : ∃ o, o = kt+8*m := ⟨_,rfl⟩
  obtain ⟨cnt,hcnt⟩ : ∃ c, c = ord+2*m := ⟨_,rfl⟩
  refine IMeets.of_body hb0 ?_
  unfold l2vsBody
  -- the prelude
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ r' => σ.mem = μ ∧ r' = live ∧ σ.loc 3 = e ∧
      σ.loc 4 = sh ∧ σ.loc 5 = m ∧ σ.loc 6 = dk ∧ σ.loc 7 = kt ∧ σ.loc 8 = ord ∧ σ.loc 9 = cnt ∧
      σ.loc 11 = 0) ?_ ?_ (by unfold l2vsTime; omega)
  · unfold l2vsPre
    have f1 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 1 = ((lay : ℕ) : ℤ) := rfl
    have f2 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 2 = ((d₁ : ℕ) : ℤ) := rfl
    have f3 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 3 = ((e : ℕ) : ℤ) := rfl
    refine IEnds.setG (x := 4) (ESR.load (ESR.addN (ESR.load (ESR.addN (ESR.var f1) (ESR.const (n := 1) (by omega))
      (hW _ (by omega))) (by omega) mh lh) (ESR.const (n := 4) (by omega)) (hW _ (by omega))) (by omega) msh lsh)
      (by simp only [Expr.cost]; omega) fun σ1 a1 b1 c1 => ?_
    refine IEnds.setG (x := 5) (ESR.load (ESR.addN (ESR.var (by rw [b1 2 (by omega)]; exact f2))
      (ESR.const (n := 1) (by omega)) (hW _ (by omega))) (w := ((m : ℕ) : ℤ)) (by omega) (by rw [c1]; exact mm) lm)
      (by simp only [Expr.cost]; omega) fun σ2 a2 b2 c2 => ?_
    refine IEnds.setG (x := 6) (ESR.load (ESR.addN (ESR.var (by rw [b2 2 (by omega),b1 2 (by omega)]; exact f2))
      (ESR.const (n := 2) (by omega)) (hW _ (by omega))) (w := ((dk : ℕ) : ℤ)) (by omega) (by rw [c2,c1]; exact mdk) ldk)
      (by simp only [Expr.cost]; omega) fun σ3 a3 b3 c3 => ?_
    have l3 : σ3.loc 3 = e := by rw [b3 3 (by omega),b2 3 (by omega),b1 3 (by omega)]; exact f3
    refine IEnds.setG (x := 7) ((ESR.addN (ESR.var l3) (ESR.const (n := 4) (by omega)) (hW _ (by omega))).l2vsTo
      (z' := (kt : ℤ)) (by rw [hkt])) (by simp only [Expr.cost]; omega) fun σ4 a4 b4 c4 => ?_
    have l5 : σ4.loc 5 = m := by rw [b4 5 (by omega),b3 5 (by omega)]; exact a2
    refine IEnds.setG (x := 8) ((ESR.addN (ESR.var a4) (ESR.mulN (ESR.const (n := 8) (by omega)) (ESR.var l5)
      (hW _ (by omega))) (hW _ (by omega))).l2vsTo (z' := (ord : ℤ)) (by rw [hord])) (by simp only [Expr.cost]; omega)
      fun σ5 a5 b5 c5 => ?_
    refine IEnds.setG (x := 9) ((ESR.addN (ESR.var a5) (ESR.mulN (ESR.const (n := 2) (by omega))
      (ESR.var (by rw [b5 5 (by omega)]; exact l5)) (hW _ (by omega))) (hW _ (by omega))).l2vsTo (z' := (cnt : ℤ)) (by rw [hcnt]))
      (by simp only [Expr.cost]; omega) fun σ6 a6 b6 c6 => ?_
    refine IEnds.l2vsSetL (x := 11) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ7 a7 b7 c7 => ?_
    refine ⟨by rw [c7,c6,c5,c4,c3,c2,c1],rfl,?_,?_,?_,?_,?_,?_,?_,by rw [a7]; rfl⟩
    · rw [b7 3 (by omega),b6 3 (by omega),b5 3 (by omega),b4 3 (by omega)]; exact l3
    · rw [b7 4 (by omega),b6 4 (by omega),b5 4 (by omega),b4 4 (by omega),b3 4 (by omega),b2 4 (by omega)]
      exact a1
    · rw [b7 5 (by omega),b6 5 (by omega),b5 5 (by omega)]; exact l5
    · rw [b7 6 (by omega),b6 6 (by omega),b5 6 (by omega),b4 6 (by omega)]; exact a3
    · rw [b7 7 (by omega),b6 7 (by omega),b5 7 (by omega)]; exact a4
    · rw [b7 8 (by omega),b6 8 (by omega)]; exact a5
    · rw [b7 9 (by omega)]; exact a6
  rintro σ0 r0 ⟨q0,hr0,q3,q4,q5,q6,q7,q8,q9,q11⟩
  subst r0
  -- the keys
  refine IEnds.l2vsSeq (T₁ := 300*m+6) (l2vsKeys_iends (σ := σ0) (r := live) (m := m) (dk := dk) (kt := kt)
    (fun i t => μ (dk+15*i+l2vsOff t)) q5 q6 q7 hsw h100 (by omega) (by omega) ?_) (fun σ1 r1 hk => ?_)
    (by unfold l2vsTime; omega)
  · intro i hi t ht
    rw [q0]; exact ⟨rfl,(hraw i hi (l2vsOff t) (l2vs_off_lt ht)).2.2⟩
  obtain ⟨k1,k2,k3,k4,k5,k6,k7⟩ := hk
  have hraw' : ∀ i < m, ∀ t < 8, 0 ≤ μ (dk+15*i+l2vsOff t) ∧ μ (dk+15*i+l2vsOff t) < K := fun i hi t ht =>
    ⟨(hraw i hi _ (l2vs_off_lt ht)).1,(hraw i hi _ (l2vs_off_lt ht)).2.1⟩
  have hmx0 : 0 ≤ σ1.loc 11 := by rw [← q11]; exact k7
  have hmxK : σ1.loc 11 ≤ (K : ℤ)-1 := k6 _ (by rw [q11]; omega) fun i hi t ht => by
    have := (hraw' i hi t ht).2; omega
  obtain ⟨mx,hmx⟩ : ∃ mx : ℕ, σ1.loc 11 = mx := ⟨(σ1.loc 11).toNat,(Int.toNat_of_nonneg hmx0).symm⟩
  have hmxK' : mx+1 ≤ K := by omega
  have hrawmx : ∀ i < m, ∀ t < 8, (μ (dk+15*i+l2vsOff t)).toNat ≤ mx := fun i hi t ht => by
    have := k5 i hi t ht; have := (hraw' i hi t ht).1; omega
  obtain ⟨nb,hnb⟩ : ∃ nb, nb = mx+1 := ⟨_,rfl⟩
  obtain ⟨mt,hmt⟩ : ∃ mt, mt = cnt+nb+1 := ⟨_,rfl⟩
  obtain ⟨sb,hsb⟩ : ∃ sb, sb = mt+nb := ⟨_,rfl⟩
  have hloc1 : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ1.loc y = σ0.loc y := k1
  have r3 : σ1.loc 3 = e := by rw [hloc1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q3
  have r4 : σ1.loc 4 = sh := by rw [hloc1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q4
  have r5 : σ1.loc 5 = m := by rw [hloc1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q5
  have r7 : σ1.loc 7 = kt := by rw [hloc1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q7
  have r8 : σ1.loc 8 = ord := by rw [hloc1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q8
  have r9 : σ1.loc 9 = cnt := by rw [hloc1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q9
  clear q3 q4 q5 q6 q7 q8 q9 q11 hmx0 hmxK k7
  -- the middle
  refine IEnds.l2vsSeq (T₁ := 16) (Q₁ := fun σ r' => σ.mem = σ1.mem ∧ r' = r1 ∧ σ.loc 3 = e ∧ σ.loc 4 = sh ∧
      σ.loc 5 = m ∧ σ.loc 7 = kt ∧ σ.loc 8 = ord ∧ σ.loc 9 = cnt ∧ σ.loc 10 = nb ∧ σ.loc 16 = mt ∧
      σ.loc 17 = sb ∧ σ.loc 18 = 0) ?_ ?_ (by unfold l2vsTime; omega)
  · unfold l2vsMid
    refine IEnds.setG (x := 10) ((ESR.addN (ESR.var hmx) (ESR.const (n := 1) (by omega)) (hW _ (by omega))).l2vsTo
      (z' := (nb : ℤ)) (by rw [hnb])) (by simp only [Expr.cost]; omega) fun σ2 a1 b1 c1 => ?_
    refine IEnds.setG (x := 16) ((ESR.addN (ESR.addN (ESR.var (by rw [b1 9 (by omega)]; exact r9)) (ESR.var a1)
      (hW _ (by omega))) (ESR.const (n := 1) (by omega)) (hW _ (by omega))).l2vsTo (z' := (mt : ℤ)) (by rw [hmt]))
      (by simp only [Expr.cost]; omega) fun σ3 a2 b2 c2 => ?_
    refine IEnds.setG (x := 17) ((ESR.addN (ESR.var a2) (ESR.var (by rw [b2 10 (by omega)]; exact a1))
      (hW _ (by omega))).l2vsTo (z' := (sb : ℤ)) (by rw [hsb])) (by simp only [Expr.cost]; omega) fun σ4 a3 b3 c3 => ?_
    refine IEnds.l2vsSetL (x := 18) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ5 a4 b4 c4 => ?_
    have hb : ∀ y, y ≠ 10 → y ≠ 16 → y ≠ 17 → y ≠ 18 → σ5.loc y = σ1.loc y := fun y y1 y2 y3 y4 => by
      rw [b4 y y4,b3 y y3,b2 y y2,b1 y y1]
    refine ⟨by rw [c4,c3,c2,c1],rfl,by rw [hb 3 (by omega) (by omega) (by omega) (by omega)]; exact r3,
      by rw [hb 4 (by omega) (by omega) (by omega) (by omega)]; exact r4,
      by rw [hb 5 (by omega) (by omega) (by omega) (by omega)]; exact r5,
      by rw [hb 7 (by omega) (by omega) (by omega) (by omega)]; exact r7,
      by rw [hb 8 (by omega) (by omega) (by omega) (by omega)]; exact r8,
      by rw [hb 9 (by omega) (by omega) (by omega) (by omega)]; exact r9,
      by rw [b4 10 (by omega),b3 10 (by omega),b2 10 (by omega)]; exact a1,
      by rw [b4 16 (by omega),b3 16 (by omega)]; exact a2,by rw [b4 17 (by omega)]; exact a3,
      by rw [a4]; rfl⟩
  rintro σ2 r2 ⟨m0,hr2,s3,s4,s5,s7,s8,s9,s10,s16,s17,s18⟩
  subst r2
  have hS : True → σ2.loc 3 = e ∧ σ2.loc 4 = sh ∧ σ2.loc 5 = m ∧ σ2.loc 7 = kt ∧ σ2.loc 8 = ord ∧
      σ2.loc 9 = cnt ∧ σ2.loc 10 = nb ∧ σ2.loc 16 = mt ∧ σ2.loc 17 = sb ∧ σ2.loc 18 = 0 :=
    fun _ => ⟨s3,s4,s5,s7,s8,s9,s10,s16,s17,s18⟩
  clear s3 s4 s5 s7 s8 s9 s10 s16 s17 s18 r3 r4 r5 r7 r8 r9 hmx
  -- the table
  refine IEnds.l2vsSeq (T₁ := 30*nb+6) (l2vsTab_iends (σ := σ2) (r := r1) (hS trivial).2.1 (hS trivial).2.2.2.2.2.2.1 (hS trivial).2.2.2.2.2.2.2.1 (hS trivial).2.2.2.2.2.2.2.2.2 hsw h100 (by omega))
    (fun σ3 r3' ht => ?_) (by unfold l2vsTime; omega)
  obtain ⟨t1,t2,t3,t4⟩ := ht
  -- digit 7
  refine IEnds.l2vsSeq (T₁ := 30*m+6) (l2vsFix_iends (σ := σ3) (r := r3') (m := m) (kt := kt) (mt := mt)
    (sh := sh) (nb := nb) (fun i => (μ (dk+15*i+11)).toNat)
    (by rw [t1 5 (by decide) (by decide)]; exact (hS trivial).2.2.1) (by rw [t1 7 (by decide) (by decide)]; exact (hS trivial).2.2.2.1)
    (by rw [t1 16 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.2.1) hsw h100 (by omega) (by omega) ?_ t2)
    (fun σ4 r4 hfx => ?_) (by unfold l2vsTime; omega)
  · intro i hi
    have e7 := (k2 i hi 7 (by norm_num))
    have h7 : l2vsOff 7 = 11 := rfl
    rw [h7] at e7
    refine ⟨?_,t4 e7.2,?_⟩
    · rw [t3 _ (Or.inl (by omega)),m0,e7.1,Int.toNat_of_nonneg (hraw i hi 11 (by norm_num)).1]
    · have := hrawmx i hi 7 (by norm_num); rw [h7] at this; omega
  obtain ⟨x1,x2,x3,x4⟩ := hfx
  -- the digits in memory
  have hdig : ∀ i < m, ∀ t < 8, σ4.mem (kt+8*i+t) = (l2vsDig sh μ dk i t : ℤ) ∧
      ((kt+8*i+t : ℕ) : ℤ) ∈ r4 ∧ l2vsDig sh μ dk i t < nb := by
    intro i hi t ht
    refine ⟨?_,x4 (t4 (k2 i hi t ht).2),?_⟩
    · by_cases h7 : t < 7
      · rw [x3 _ (fun i' hi' => by omega),t3 _ (Or.inl (by omega)),m0,(k2 i hi t ht).1]
        simp only [l2vsDig,if_pos h7]
        exact (Int.toNat_of_nonneg (hraw' i hi t ht).1).symm
      · obtain rfl : t = 7 := by omega
        rw [x2 i hi]; simp [l2vsDig]
    · unfold l2vsDig
      split_ifs with h7
      · have := hrawmx i hi t ht; omega
      · have := hrawmx i hi 7 (by norm_num)
        have h711 : l2vsOff 7 = 11 := rfl
        rw [h711] at this
        have := Nat.mod_le (μ (dk+15*i+11)).toNat sh
        omega
  have u5 : σ4.loc 5 = m := by rw [x1 5 (by decide) (by decide),t1 5 (by decide) (by decide)]; exact (hS trivial).2.2.1
  have u7 : σ4.loc 7 = kt := by rw [x1 7 (by decide) (by decide),t1 7 (by decide) (by decide)]; exact (hS trivial).2.2.2.1
  have u8 : σ4.loc 8 = ord := by rw [x1 8 (by decide) (by decide),t1 8 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.1
  have u9 : σ4.loc 9 = cnt := by rw [x1 9 (by decide) (by decide),t1 9 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.1
  have u10 : σ4.loc 10 = nb := by rw [x1 10 (by decide) (by decide),t1 10 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.1
  have u3 : σ4.loc 3 = e := by rw [x1 3 (by decide) (by decide),t1 3 (by decide) (by decide)]; exact (hS trivial).1
  have u17 : σ4.loc 17 = sb := by rw [x1 17 (by decide) (by decide),t1 17 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.2.2.1
  have hmem4 : ∀ z < kt, σ4.mem z = μ z := fun z hz => by
    rw [x3 _ (fun i' hi' => by omega),t3 _ (Or.inl (by omega)),m0,k3 _ (Or.inl hz),q0]
  have hhi : ∀ z, sb+m+1 ≤ z → σ4.mem z = μ z := fun z hz => by
    rw [x3 z (fun i hi => by omega),t3 z (Or.inr (by omega)),m0,k3 z (Or.inr (by omega)),q0]
  exact l2vsTail_iends hR hC hCp hd hsw h100 hdk hraw hK hroom hkt hord hcnt hmt hsb (by omega) (by omega)
    (by omega) u3 u5 u7 u8 u9 u10 u17 hdig hmem4 hhi (k4.trans (t4.trans x4))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec: the sort part `frontierL2WBV_sort`

`frontierL2WBV_sort_done : type_of% @frontierL2WBV_sort`.

The library `l2vsLib` (`l2vsBody`, an 8-pass word radix sort `l2bkRadixBody 8`, `countSortBody`,
`copyBody`) buckets the `m` distinct keys of the directory by their cell (`l2vsBody_imeets`):
it writes the 8 digits of every key (raw cell words, and `copy rank % sh` through a table of
`t % sh`), sorts them, and scans the sorted digit vectors for the bucket starts.

Bounds: every raw word is `< Kmax` (`l2vs_dir_bounds`), so `nb ≤ Kmax ≤ 40·bankWork` when `m > 0`,
and `m ≤ Σ #cols ≤ 2·Σ panelWork`. The scratch is `11m+2nb+6 ≤ 11·Kmax^13+2·Kmax+6`, polynomial
by `l2bk_kmax_poly`. Clock `1300m+500nb+2000 ≤ 20000·(bankWork+Σ panelWork+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2vs_scratch_poly (s0 k0 : ℕ) : ∃ s k : ℕ, ∀ pars : List ℕ,
    11*(polyBound s0 k0 pars)^13+2*polyBound s0 k0 pars+8 ≤ polyBound s k pars := by
  refine ⟨13*s0+5,13*k0,fun pars => ?_⟩
  have hQ : 0 < (pars.map (· + 1)).prod := List.prod_pos fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨b,-,rfl⟩ := ha
    omega
  have hB1 : 1 ≤ polyBound s0 k0 pars := by
    unfold polyBound
    exact Nat.mul_pos (by positivity) (Nat.pow_pos hQ)
  have he : polyBound (13*s0+5) (13*k0) pars = 32*(polyBound s0 k0 pars)^13 := by
    unfold polyBound
    rw [mul_pow,← pow_mul,← pow_mul,pow_add]
    ring
  rw [he]
  have h1 : polyBound s0 k0 pars ≤ (polyBound s0 k0 pars)^13 := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ (polyBound s0 k0 pars)^13 := Nat.one_le_pow _ _ hB1
  omega

set_option maxHeartbeats 16000000 in
theorem frontierL2WBV_sort_done : stub_pi% @frontierL2WBV_sort.stmt := by
  intro ps
  obtain ⟨s0,k0,hKp⟩ := l2bk_kmax_poly ps.pairC
  obtain ⟨s1,k1,hpoly⟩ := l2vs_scratch_poly s0 k0
  refine ⟨{
    lib := l2vsLib
    entry := 0
    C := 20000
    depth := 2
    scratch := fun pars => 11*(polyBound s0 k0 pars)^13+2*polyBound s0 k0 pars+8
    scratch_poly := ⟨s1,k1,hpoly⟩
    word := fun _ => 0
    word_poly := ⟨0,0,fun _ => Nat.zero_le _⟩
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ e D hLaid hlr hOut hPlan hfe
    hDir hf₁ hdep hsp hsw hw
  obtain ⟨hb0,hR,hC,hCp⟩ := l2vsLib_get hInst
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ := hLaid
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-,-,-⟩ := hL
  obtain ⟨m,dk,rk,hSeg,hSp,hd1,hd2,hd3,hd4,hSpk,-,-,-,hWit,hUniq,-⟩ := hDir
  obtain ⟨tab,-,-,hrt,htf,-⟩ := hPlan
  set Kmax := l2bkKmax x hp plan with hKmax
  set B := polyBound s0 k0 (foldedScratchOracleTask.pars x) with hB
  have hKB : Kmax ≤ B := hKp x hp plan hGood
  obtain ⟨hb1,hb2,hb3,hb4⟩ := l2vs_dir_bounds hOut hWit hUniq
  have hK2 : 2 ≤ Kmax := l2bk_two_le_kmax
  -- the word size
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) 132
    have h2' : (100 : ℤ) ≤ (2 : ℤ)^132 := by norm_num
    exact h2'.trans (h1'.trans hIn.word)
  -- the header word `sh`
  have hh4 : mem (hdr+4) = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) := by
    have := a6 4 (by simp [oracleLightLowWorkspaceHeader])
    simpa [oracleLightLowWorkspaceHeader] using this
  have lsh : ((hdr+4 : ℕ) : ℤ) ∈ live := by
    have := a7 4 (by omega) (by norm_num); push_cast; exact this
  have lh : ((gh.lay+1 : ℕ) : ℤ) ∈ live := by
    have := hLayL 1 (by omega) (by norm_num); push_cast; exact this
  have mm : mem (d₁+1) = m := by simpa using hSeg 1 (by simp)
  have mdk : mem (d₁+2) = dk := by simpa using hSeg 2 (by simp)
  have lm : ((d₁+1 : ℕ) : ℤ) ∈ live := by have := hSp 1 (by omega) (by norm_num); push_cast; exact this
  have ldk : ((d₁+2 : ℕ) : ℤ) ∈ live := by have := hSp 2 (by omega) (by norm_num); push_cast; exact this
  -- the word bound `K`
  obtain ⟨K,hKdef⟩ : ∃ K, K = if 0 < m then Kmax else 1 := ⟨_,rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; split_ifs <;> omega
  have hKle : K ≤ Kmax := by rw [hKdef]; split_ifs <;> omega
  have hraw : ∀ i < m, ∀ t < 12, 0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < K ∧
      ((dk+15*i+t : ℕ) : ℤ) ∈ live := by
    intro i hi t ht
    have hK' : K = Kmax := by rw [hKdef,if_pos (by omega)]
    obtain ⟨c1,c2⟩ := hb1 i hi t (by omega)
    refine ⟨c1,by rw [hK']; exact c2,?_⟩
    have := hSpk (15*i+t) (by omega) (by push_cast; omega)
    push_cast; rw [← add_assoc] at this; exact this
  have hm13 : m ≤ B^13 := hb3.trans (Nat.pow_le_pow_left hKB 13)
  have hroom : e+11*m+2*K+6 ≤ lim.space := by
    have : e+(11*B^13+2*B+8) ≤ lim.space := hsp
    omega
  have hbody := l2vsBody_imeets (r := r) (lay := gh.lay) (d₁ := d₁) (e := e) (hdr := hdr)
    (sh := plan.shiftsL.length*plan.shiftsR.length) (m := m) (dk := dk) (K := K) (live := live)
    hb0 hR hC hCp (by omega) hsw h100 h1 hh4 mm mdk lh lsh lm ldk (by omega) (by omega) (by omega)
    (by omega) hraw hK1 hroom
  have hsum := l2bk_sum_le D
  refine (hbody.mono ?_ ?_)
  · unfold l2vsTime
    by_cases hm0 : 0 < m
    · have hK' : K = Kmax := by rw [hKdef,if_pos hm0]
      have := hb4 hm0
      rw [hK']
      nlinarith
    · have hK' : K = 1 := by rw [hKdef,if_neg hm0]
      rw [hK']
      nlinarith
  · rintro ret μ' live' ⟨f,hret,hef,hfle,hlv,hfr,hsort⟩
    refine ⟨e,f,hret,hef,?_,hlv,hfr,fun m' dk' rk' hSeg' => ?_⟩
    · show f ≤ e+(11*B^13+2*B+8)
      omega
    · have e1 : (m' : ℤ) = m := by
        have := hSeg' 1 (by simp); simp at this; rw [← this,mm]
      have e2 : (dk' : ℤ) = dk := by
        have := hSeg' 2 (by simp); simp at this; rw [← this,mdk]
      have e1' : m' = m := by exact_mod_cast e1
      have e2' : dk' = dk := by exact_mod_cast e2
      rw [e1',e2']
      exact hsort

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the scatter part `L2WBScatter`

Body (frame `[r, bt, st]`):
```
v3 := M(r+2) ; v4 := M(r+1)                        -- len, tab
for v5 < v3:
  v6 := M(v4+8·v5+4) ; v7 := 1 ; for v8 < v6: v7 := v7·a      -- K = a^depth
  v9 := M(v1+v5) ; v10 := M(v2+1+2·v5) ; v11 := M(v2+2+2·v5) ; v12 := M(v4+8·v5+3)
  for v13 < v12: v14 := M(v10+v13) ; for v15 < v11: M(v9+v15·v7+v13) := M(v14+v15)
v0 := 0
```
The generic run (`l2wsBody_iends`) is stated over abstract geometry `L2WSGeo`; the instantiation
`frontierL2WBF_scatter_done` takes `a = l2wAction.cols`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def l2wsCol : Stmt := Stmt.for 15 (v 11) (.store (v 9 +' v 15 *' v 7 +' v 13) (M (v 14 +' v 15)))

def l2wsCols : Stmt := Stmt.for 13 (v 12) (.set 14 (M (v 10 +' v 13)) ;; l2wsCol)

def l2wsRoundBody (a : ℕ) : Stmt :=
  .set 6 (M (v 4 +' k 8 *' v 5 +' k 4)) ;;
  .set 7 (k 1) ;;
  Stmt.for 8 (v 6) (.set 7 (v 7 *' k a)) ;;
  .set 9 (M (v 1 +' v 5)) ;;
  .set 10 (M (v 2 +' k 1 +' k 2 *' v 5)) ;;
  .set 11 (M (v 2 +' k 2 +' k 2 *' v 5)) ;;
  .set 12 (M (v 4 +' k 8 *' v 5 +' k 3)) ;;
  l2wsCols

def l2wsBody (a : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 1)) ;;
  Stmt.for 5 (v 3) (l2wsRoundBody a) ;;
  .set 0 (k 0)

/-! ## Panel invariant -/

/-- Panel `[p, p+S)` with column stride `K`: cells `(C, V)` done so far hold `mem (q V + C)`, the
rest hold `μ0`; outside the panel nothing changed. Done: `V < u`, or `V = u ∧ C < w`. -/
def L2WSPanelInv (mem μ0 : ℕ → ℤ) (p S K inn nc : ℕ) (q : ℕ → ℕ) (u w : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ z, (z < p ∨ p+S ≤ z) → μ z = μ0 z) ∧
  ∀ C V, V < K → C*K+V < S → μ (p+(C*K+V)) =
    if C < inn ∧ V < nc ∧ (V < u ∨ (V = u ∧ C < w)) then mem (q V+C) else μ0 (p+(C*K+V))

theorem l2ws_divmod {K C V C' V' : ℕ} (hV : V < K) (hV' : V' < K) (h : C*K+V = C'*K+V') :
    C = C' ∧ V = V' := by
  have hK : 0 < K := by omega
  have h1 : ∀ C V, V < K → (C*K+V)/K = C := fun C V hV => by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hK,Nat.div_eq_of_lt hV,Nat.zero_add]
  have h2 : ∀ C V, V < K → (C*K+V)%K = V := fun C V hV => by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hV]
  exact ⟨by rw [← h1 C V hV,h,h1 C' V' hV'],by rw [← h2 C V hV,h,h2 C' V' hV']⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2ws_natw {z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hz : z ≤ lim.space) :
    (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

set_option maxHeartbeats 8000000 in
/-- One column: `for v15 < inn: M(p+v15·K+u) := M(q u+v15)`. -/
theorem l2wsCol_iends {σ : State} {r0 : Set ℤ} {mem μ0 : ℕ → ℤ} {p S K inn nc u : ℕ}
    {q : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h7 : σ.loc 7 = K) (h9 : σ.loc 9 = p) (h11 : σ.loc 11 = inn) (h13 : σ.loc 13 = u)
    (h14 : σ.loc 14 = q u) (hu : u < nc) (hnc : nc ≤ K) (hS : inn*K ≤ S)
    (hpS : p+S ≤ lim.space)
    (hsrc : ∀ c < inn, p+S ≤ q u+c ∧ q u+c < lim.space ∧ ((q u+c : ℕ) : ℤ) ∈ r0 ∧
      μ0 (q u+c) = mem (q u+c))
    (hI : L2WSPanelInv mem μ0 p S K inn nc q u 0 σ.mem) :
    IEnds lim P d l2wsCol σ r0 (20*inn+6) fun σ' r' => (∀ y, y ≠ 15 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ L2WSPanelInv mem μ0 p S K inn nc q (u+1) 0 σ'.mem := by
  have hK : 1 ≤ K := by omega
  have hinnS : inn ≤ S := le_trans (Nat.le_mul_of_pos_right inn hK) hS
  refine IEnds.for (fun w σ' r' => (∀ y, y ≠ 15 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      L2WSPanelInv mem μ0 p S K inn nc q u w σ'.mem) inn 12
    ⟨fun y hy => by simp [Function.update_apply,hy],le_rfl,hI⟩ ?_ ?_ ?_
    (l2ws_natw hsw (by omega)) (by simp only [Expr.cost]; omega)
  · rintro w σ' r' hw h15 ⟨aloc,aL,aM1,aM2⟩
    have l7 : σ'.loc 7 = K := by rw [aloc 7 (by omega),h7]
    have l9 : σ'.loc 9 = p := by rw [aloc 9 (by omega),h9]
    have l13 : σ'.loc 13 = u := by rw [aloc 13 (by omega),h13]
    have l14 : σ'.loc 14 = q u := by rw [aloc 14 (by omega),h14]
    have hwK : w*K+u < S := by
      have : (w+1)*K ≤ inn*K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨s1,s2,s3,s4⟩ := hsrc w hw
    have hval : σ'.mem (q u+w) = mem (q u+w) := by rw [aM1 _ (Or.inr s1)]; exact s4
    have hav : (v 9 +' v 15 *' v 7 +' v 13).val σ' = ((p+(w*K+u) : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,l7,l9,l13,h15]; push_cast; ring
    have hev : (M (v 14 +' v 15)).val σ' = mem (q u+w) := by
      simp only [Expr.val,Op.eval,l14,h15]
      rw [show ((q u : ℤ)+(w : ℤ)).toNat = q u+w by omega]; exact hval
    refine IEnds.store ⟨⟨trivial,⟨trivial,trivial,?_⟩,?_⟩,trivial,?_⟩ ⟨⟨trivial,trivial,?_⟩,?_⟩ ?_
      ⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩ ⟨⟨trivial,trivial⟩,?_⟩ (by simp only [Expr.cost]; omega) ?_
    · simp only [Expr.val,Op.eval,l7,h15]
      have := l2ws_natw (z := w*K) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Expr.val,Op.eval,l7,l9,h15]
      have := l2ws_natw (z := p+w*K) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · change |(v 9 +' v 15 *' v 7 +' v 13).val σ'| ≤ lim.word
      rw [hav,abs_of_nonneg (by positivity)]; exact l2ws_natw hsw (by omega)
    · simp only [Expr.val,Op.eval,l14,h15]
      have := l2ws_natw (z := q u+w) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Limits.Addr,Expr.val,Op.eval,l14,h15]
      constructor
      · positivity
      · exact_mod_cast s2
    · rw [hav]; constructor
      · positivity
      · exact_mod_cast (show p+(w*K+u) < lim.space by omega)
    · simp only [Expr.val,Op.eval,l14,h15]; exact aL (by exact_mod_cast s3)
    rw [hav,hev,Int.toNat_natCast]
    refine ⟨h15,fun y hy => ?_,aL.trans (Set.subset_insert _ _),fun z hz => ?_,fun C V hV hCS => ?_⟩
    · simp only [Function.update_apply,if_neg hy]; exact aloc y hy
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact aM1 z hz
    · dsimp only
      by_cases hCV : C = w ∧ V = u
      · obtain ⟨rfl,rfl⟩ := hCV
        rw [Function.update_self,if_pos ⟨hw,hu,Or.inr ⟨rfl,by omega⟩⟩]
      · have hne : p+(C*K+V) ≠ p+(w*K+u) := by
          intro h
          exact hCV (l2ws_divmod hV (by omega) (by omega))
        rw [Function.update_of_ne hne,aM2 C V hV hCS]
        split_ifs <;> first | rfl | omega
  · rintro σ' r' h15 ⟨aloc,aL,aM1,aM2⟩
    refine ⟨aloc,aL,aM1,fun C V hV hCS => ?_⟩
    rw [aM2 C V hV hCS]
    split_ifs <;> first | rfl | omega
  · rintro w σ' r' hw h15 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 11 (by omega),h11],trivial⟩

set_option maxHeartbeats 8000000 in
/-- All columns of one panel. -/
theorem l2wsCols_iends {σ : State} {r0 : Set ℤ} {mem μ0 : ℕ → ℤ} {p S K inn nc sp : ℕ}
    {q : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h7 : σ.loc 7 = K) (h9 : σ.loc 9 = p) (h10 : σ.loc 10 = sp) (h11 : σ.loc 11 = inn)
    (h12 : σ.loc 12 = nc) (hnc : nc ≤ K) (hK : 1 ≤ K) (hS : inn*K ≤ S) (hKS : K ≤ S)
    (hpS : p+S ≤ lim.space)
    (hsp : ∀ u < nc, sp+u < lim.space ∧ ((sp+u : ℕ) : ℤ) ∈ r0 ∧ μ0 (sp+u) = q u ∧ p+S ≤ sp+u)
    (hsrc : ∀ u < nc, ∀ c < inn, p+S ≤ q u+c ∧ q u+c < lim.space ∧ ((q u+c : ℕ) : ℤ) ∈ r0 ∧
      μ0 (q u+c) = mem (q u+c))
    (hI : L2WSPanelInv mem μ0 p S K inn nc q 0 0 σ.mem) :
    IEnds lim P d l2wsCols σ r0 (nc*(20*inn+19)+6) fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      L2WSPanelInv mem μ0 p S K inn nc q nc 0 σ'.mem := by
  refine IEnds.for (fun u σ' r' => (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ L2WSPanelInv mem μ0 p S K inn nc q u 0 σ'.mem) nc (20*inn+11)
    ⟨fun y h1 _ _ => by simp [Function.update_apply,h1],le_rfl,hI⟩ ?_ ?_ ?_
    (l2ws_natw hsw (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro u σ' r' hu h13 ⟨aloc,aL,aM⟩
    obtain ⟨s1,s2,s3,s4⟩ := hsp u hu
    have l10 : σ'.loc 10 = sp := by rw [aloc 10 (by omega) (by omega) (by omega),h10]
    have hm : σ'.mem (sp+u) = q u := by rw [aM.1 _ (Or.inr s4)]; exact s3
    refine IEnds.setThen (q u : ℤ) ⟨⟨trivial,trivial,?_⟩,?_⟩ ?_ ⟨⟨trivial,trivial⟩,?_⟩
      (by simp only [Expr.cost]; omega) ?_
    · simp only [Expr.val,Op.eval,l10,h13]
      have := l2ws_natw (z := sp+u) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Limits.Addr,Expr.val,Op.eval,l10,h13]
      constructor
      · positivity
      · exact_mod_cast s1
    · simp only [Expr.val,Op.eval,l10,h13]
      rw [show ((sp : ℤ)+(u : ℤ)).toNat = sp+u by omega]; exact hm
    · simp only [Expr.val,Op.eval,l10,h13]; exact aL (by exact_mod_cast s2)
    refine (l2wsCol_iends (σ := { σ' with loc := Function.update σ'.loc 14 (q u : ℤ) }) (u := u)
      (nc := nc) (mem := mem) (μ0 := μ0) hsw ?_ ?_ ?_ ?_ ?_ hu hnc hS
      hpS (fun c hc => ?_) aM).mono (by simp only [Expr.cost]; omega) ?_
    · simp [Function.update_apply,aloc 7 (by omega) (by omega) (by omega),h7]
    · simp [Function.update_apply,aloc 9 (by omega) (by omega) (by omega),h9]
    · simp [Function.update_apply,aloc 11 (by omega) (by omega) (by omega),h11]
    · simp [Function.update_apply,h13]
    · simp [Function.update_apply]
    · obtain ⟨t1,t2,t3,t4⟩ := hsrc u hu c hc
      exact ⟨t1,t2,aL t3,t4⟩
    rintro σ'' r'' ⟨bloc,bL,bM⟩
    refine ⟨?_,fun y h1 h2 h3 => ?_,aL.trans bL,?_⟩
    · rw [bloc 13 (by omega)]; simp [Function.update_apply,h13]
    · simp only [Function.update_apply,if_neg h1]
      rw [bloc y h3]; simp [Function.update_apply,h2,aloc y h1 h2 h3]
    · exact bM
  · rintro σ' r' h13 ⟨aloc,aL,aM⟩
    exact ⟨aloc,aL,aM⟩
  · rintro u σ' r' hu h13 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 12 (by omega) (by omega) (by omega),h12],trivial⟩

end

/-! ## Abstract geometry and the outer loop -/

/-- The data the scatter reads, as functions of the job index. -/
structure L2WSGeo where
  len : ℕ
  tab : ℕ
  E : ℕ
  f : ℕ
  ptr : ℕ → ℕ
  S : ℕ → ℕ
  sp : ℕ → ℕ
  inn : ℕ → ℕ
  nc : ℕ → ℕ
  dep : ℕ → ℕ
  q : ℕ → ℕ → ℕ

/-- What job `j` provides in memory. -/
def L2WSGeo.JobOk (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bt st j : ℕ) : Prop :=
  mem (g.tab+8*j+3) = g.nc j ∧ mem (g.tab+8*j+4) = g.dep j ∧
  ((g.tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ ((g.tab+8*j+4 : ℕ) : ℤ) ∈ live ∧
  mem (bt+j) = g.ptr j ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧
  bt+g.len ≤ g.ptr j ∧ g.ptr j+g.S j ≤ g.E ∧
  g.inn j*a^g.dep j ≤ g.S j ∧ a^g.dep j ≤ g.S j ∧ g.nc j ≤ a^g.dep j ∧
  mem (st+1+2*j) = g.sp j ∧ mem (st+2+2*j) = g.inn j ∧
  ((st+1+2*j : ℕ) : ℤ) ∈ live ∧ ((st+2+2*j : ℕ) : ℤ) ∈ live ∧ st+2+2*j < g.f ∧
  g.E ≤ g.sp j ∧ g.sp j+g.nc j ≤ g.f ∧
  ∀ u < g.nc j, mem (g.sp j+u) = g.q j u ∧ ((g.sp j+u : ℕ) : ℤ) ∈ live ∧ g.E ≤ g.q j u ∧
    g.q j u+g.inn j ≤ g.f ∧ ∀ c < g.inn j, ((g.q j u+c : ℕ) : ℤ) ∈ live

def L2WSGeo.Ok (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt st : ℕ) : Prop :=
  mem (r+1) = g.tab ∧ mem (r+2) = g.len ∧ ((r+1 : ℕ) : ℤ) ∈ live ∧ ((r+2 : ℕ) : ℤ) ∈ live ∧
  r+3 ≤ bt ∧ g.tab+8*g.len ≤ bt ∧ bt+g.len ≤ g.E ∧ g.E ≤ st ∧ st < g.f ∧
  (∀ j < g.len, g.JobOk a mem live bt st j) ∧
  (∀ i j, i < j → j < g.len → g.ptr i+g.S i ≤ g.ptr j)

/-- The invariant of the outer loop before round `j`. -/
def L2WSInv (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt st j : ℕ) (σ : State)
    (live' : Set ℤ) : Prop :=
  σ.loc 0 = r ∧ σ.loc 1 = bt ∧ σ.loc 2 = st ∧ σ.loc 3 = g.len ∧ σ.loc 4 = g.tab ∧ live ⊆ live' ∧
  (∀ z, (∀ i < j, z < g.ptr i ∨ g.ptr i+g.S i ≤ z) → σ.mem z = mem z) ∧
  ∀ i < j, ∀ C V, V < a^g.dep i → C*a^g.dep i+V < g.S i →
    σ.mem (g.ptr i+(C*a^g.dep i+V)) =
      if C < g.inn i ∧ V < g.nc i then mem (g.q i V+C) else mem (g.ptr i+(C*a^g.dep i+V))

def l2wsR (g : L2WSGeo) (j : ℕ) : ℕ := 60+12*g.dep j+g.nc j*(20*g.inn j+19)

def l2wsTime (g : L2WSGeo) : ℕ := (∑ j ∈ Finset.range g.len, (l2wsR g j+8))+20

theorem l2ws_load {σ : State} {e : Expr} {z : ℕ} {w : ℤ} (he : e.val σ = (z : ℤ))
    (hm : σ.mem z = w) : (M e).val σ = w := by
  simp only [Expr.val,he,Int.toNat_natCast]; exact hm

theorem l2ws_loadReads {σ : State} {r : Set ℤ} {e : Expr} {z : ℕ}
    (hr : OracleNativeExpressionReads σ r e) (he : e.val σ = (z : ℤ)) (hz : ((z : ℕ) : ℤ) ∈ r) :
    OracleNativeExpressionReads σ r (M e) := ⟨hr,by rw [he]; exact hz⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2ws_loadSafe {σ : State} {e : Expr} {z : ℕ} (hs : e.Safe lim σ) (he : e.val σ = (z : ℤ))
    (hz : z < lim.space) : (M e).Safe lim σ :=
  ⟨hs,by rw [he]; exact ⟨by positivity,by exact_mod_cast hz⟩⟩

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wsRound {a : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt st : ℕ} (g : L2WSGeo)
    (hOk : g.Ok a mem live r bt st) (ha : 2 ≤ a) (hsw : (lim.space : ℤ) ≤ lim.word)
    (haw : (a : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word) (hf : g.f ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < g.len) (h5 : σ.loc 5 = j)
    (hI : L2WSInv g a mem live r bt st j σ live') :
    IEnds lim P d (l2wsRoundBody a) σ live' (l2wsR g j) fun σ' r' =>
      σ'.loc 5 = j ∧ L2WSInv g a mem live r bt st (j+1)
        { σ' with loc := Function.update σ'.loc 5 ((j : ℤ)+1) } r' := by
  obtain ⟨i0,i1,i2,i3,i4,iL,iM,iP⟩ := hI
  obtain ⟨-,-,-,-,hrb,htb,hbE,hEs,hsf,hJob,hDis⟩ := hOk
  obtain ⟨n3,n4,l3,l4,mb,lb,pb,pe,hiS,haS,hnc,ms1,ms2,ls1,ls2,hs2f,hspE,hspf,hsrc⟩ := hJob j hj
  have hkeep : ∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ.mem z = mem z := fun z hz => iM z fun i hi => by
    obtain ⟨-,-,-,-,-,-,pb',pe',-⟩ := hJob i (by omega)
    omega
  have hdK : g.dep j < a^g.dep j := Nat.lt_pow_self (by omega)
  unfold l2wsRoundBody l2wsR
  -- v6 := depth
  have e6 : (v 4 +' k 8 *' v 5 +' k 4).val σ = ((g.tab+8*j+4 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,i4,h5]
  refine IEnds.setThen (g.dep j : ℤ) (l2ws_loadSafe (by lp_side [i4,h5]) e6 (by omega))
    (l2ws_load e6 (by rw [hkeep _ (Or.inl (by omega))]; exact n4))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e6 (iL l4))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (12*g.dep j+6) (l2wbPow_iends (c := a) (t := g.dep j) (by omega) (by simp)
    (by simp) (l2ws_natw hsw (by omega)) (l2ws_natw hsw (by omega))) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ₂ r₂ ⟨a7,aloc,amem,rfl⟩
  simp only [Function.update_apply] at aloc
  have l0 : σ₂.loc 0 = r := by rw [aloc 0 (by omega) (by omega)]; simpa using i0
  have l1 : σ₂.loc 1 = bt := by rw [aloc 1 (by omega) (by omega)]; simpa using i1
  have l2 : σ₂.loc 2 = st := by rw [aloc 2 (by omega) (by omega)]; simpa using i2
  have l3' : σ₂.loc 3 = g.len := by rw [aloc 3 (by omega) (by omega)]; simpa using i3
  have l4' : σ₂.loc 4 = g.tab := by rw [aloc 4 (by omega) (by omega)]; simpa using i4
  have l5 : σ₂.loc 5 = j := by rw [aloc 5 (by omega) (by omega)]; simpa using h5
  have hm2 : ∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ₂.mem z = mem z := fun z hz => by
    rw [amem]; exact hkeep z hz
  -- v9 := ptr
  have e9 : (v 1 +' v 5).val σ₂ = ((bt+j : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l1,l5]
  refine IEnds.setThen (g.ptr j : ℤ) (l2ws_loadSafe (by lp_side [l1,l5]) e9 (by omega))
    (l2ws_load e9 (by rw [hm2 _ (Or.inl (by omega))]; exact mb))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e9 (iL lb))
    (by simp only [Expr.cost]; omega) ?_
  -- v10 := sp
  have e10 : (v 2 +' k 1 +' k 2 *' v 5).val { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) } =
      ((st+1+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l2,l5]
  refine IEnds.setThen (g.sp j : ℤ)
    (l2ws_loadSafe (by lp_side [l2,l5]) e10 (by omega))
    (l2ws_load e10 (by rw [hm2 _ (Or.inr (by omega))]; exact ms1))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e10 (iL ls1))
    (by simp only [Expr.cost]; omega) ?_
  -- v11 := inner
  have e11 : (v 2 +' k 2 +' k 2 *' v 5).val { { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) }
      with loc := Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ) } =
      ((st+2+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l2,l5]
  refine IEnds.setThen (g.inn j : ℤ)
    (l2ws_loadSafe (by lp_side [l2,l5]) e11 (by omega))
    (l2ws_load e11 (by rw [hm2 _ (Or.inr (by omega))]; exact ms2))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e11 (iL ls2))
    (by simp only [Expr.cost]; omega) ?_
  -- v12 := #cols
  have e12 : (v 4 +' k 8 *' v 5 +' k 3).val { { { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) }
      with loc := Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ) } with
      loc := Function.update (Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ))
        11 (g.inn j : ℤ) } = ((g.tab+8*j+3 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l4',l5]
  refine IEnds.setThen (g.nc j : ℤ)
    (l2ws_loadSafe (by lp_side [l4',l5]) e12 (by omega))
    (l2ws_load e12 (by rw [hm2 _ (Or.inl (by omega))]; exact n3))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e12 (iL l3))
    (by simp only [Expr.cost]; omega) ?_
  -- the panel
  refine (l2wsCols_iends (mem := mem) (μ0 := σ.mem) (p := g.ptr j) (S := g.S j) (K := a^g.dep j)
    (inn := g.inn j) (nc := g.nc j) (sp := g.sp j) (q := g.q j) hsw ?_ ?_ ?_ ?_ ?_ hnc (by omega)
    hiS haS (by omega) (fun u hu => ?_) (fun u hu c hc => ?_) ?_).mono
    (by simp only [Expr.cost]; omega) ?_
  · simp [Function.update_apply,a7]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · obtain ⟨t1,t2,t3,t4,-⟩ := hsrc u hu
    refine ⟨by omega,iL t2,?_,by omega⟩
    rw [hkeep _ (Or.inr (by omega))]; exact t1
  · obtain ⟨t1,t2,t3,t4,t5⟩ := hsrc u hu
    exact ⟨by omega,by omega,iL (t5 c hc),hkeep _ (Or.inr (by omega))⟩
  · refine ⟨fun z _ => by simp [amem],fun C V _ _ => ?_⟩
    rw [if_neg (by omega)]; simp [amem]
  rintro σ₃ r₃ ⟨bloc,bL,bM⟩
  refine ⟨?_,?_,?_,?_,?_,?_,iL.trans bL,fun z hz => ?_,fun i hi C V hV hCS => ?_⟩
  · rw [bloc 5 (by omega) (by omega) (by omega)]; simp [Function.update_apply,l5]
  · simp [Function.update_apply,bloc 0 (by omega) (by omega) (by omega),l0]
  · simp [Function.update_apply,bloc 1 (by omega) (by omega) (by omega),l1]
  · simp [Function.update_apply,bloc 2 (by omega) (by omega) (by omega),l2]
  · simp [Function.update_apply,bloc 3 (by omega) (by omega) (by omega),l3']
  · simp [Function.update_apply,bloc 4 (by omega) (by omega) (by omega),l4']
  · show σ₃.mem z = mem z
    rw [bM.1 z (hz j (by omega))]
    exact iM z fun i hi => hz i (by omega)
  · show σ₃.mem _ = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · have hd := hDis i j hlt hj
      rw [bM.1 _ (Or.inl (by omega))]
      exact iP i hlt C V hV hCS
    · rw [bM.2 C V hV hCS,iM _ fun i' hi' => Or.inr (by have := hDis i' i hi' hj; omega)]
      split_ifs <;> first | rfl | omega

set_option maxHeartbeats 16000000 in
/-- The run of the scatter body from `[r, bt, st]`. -/
theorem l2wsBody_iends {a : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt st : ℕ} (g : L2WSGeo)
    (hOk : g.Ok a mem live r bt st) (ha : 2 ≤ a) (hsw : (lim.space : ℤ) ≤ lim.word)
    (haw : (a : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word) (hf : g.f ≤ lim.space) :
    IEnds lim P d (l2wsBody a) ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ live (l2wsTime g)
      fun σ' live' => live ⊆ live' ∧ (∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ'.mem z = mem z) ∧
        ∀ i < g.len, ∀ C V, V < a^g.dep i → C*a^g.dep i+V < g.S i →
          σ'.mem (g.ptr i+(C*a^g.dep i+V)) =
            if C < g.inn i ∧ V < g.nc i then mem (g.q i V+C) else mem (g.ptr i+(C*a^g.dep i+V)) := by
  obtain ⟨hm1,hm2,hl1,hl2,hrb,htb,hbE,hEs,hsf,hJob,hDis⟩ := id hOk
  have e1 : (v 0 +' k 1).val ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ = ((r+1 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame]
  have e2 : (v 0 +' k 2).val ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ = ((r+2 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame]
  unfold l2wsBody l2wsTime
  refine IEnds.setThen (g.len : ℤ) (l2ws_loadSafe (by lp_side []) e2 (by omega)) (l2ws_load e2 hm2)
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e2 hl2) (by simp only [Expr.cost]; omega) ?_
  have e1' : (v 0 +' k 1).val { (⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ : State) with
      loc := Function.update (frame [(r : ℤ),(bt : ℤ),(st : ℤ)]) 3 (g.len : ℤ) } = ((r+1 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame,Function.update_apply]
  refine IEnds.setThen (g.tab : ℤ) (l2ws_loadSafe (by lp_side []) e1' (by omega)) (l2ws_load e1' hm1)
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e1' hl1) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WSInv g a mem live r bt st g.len)
    ((∑ j ∈ Finset.range g.len, (l2wsR g j+8))+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WSInv g a mem live r bt st) g.len (fun j => l2wsR g j) ?_
      (fun j σ r' hj h5 hI => l2wsRound g hOk ha hsw haw h8 hf j σ r' hj h5 hI)
      (fun σ r h h' => h') ?_ (l2ws_natw hsw (by omega)) ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],le_rfl,
        fun z _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,-⟩
      exact ⟨trivial,i3,trivial⟩
    · have e : ∑ j ∈ Finset.range g.len, ((v 3).cost+l2wsR g j+7) =
          ∑ j ∈ Finset.range g.len, (l2wsR g j+8) :=
        Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; ring
      rw [e]; simp only [Expr.cost]; omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iL,iM,iP⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp only [Expr.cost]; omega)
      ⟨iL,fun z hz => iM z fun i hi => ?_,fun i hi => iP i hi⟩
    obtain ⟨-,-,-,-,-,-,pb,pe,-⟩ := hJob i hi
    omega

end

end

noncomputable section

/-! ## Instantiation -/

/-- The geometry read from the plan at `tab`, the panels at `bt` and the sources at `st`. -/
def l2wsGeoOf {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (tab bt st f : ℕ) : L2WSGeo where
  len := D.length
  tab := tab
  E := l2wbEnd D bt
  f := f
  ptr := fun j => l2wbPtr D bt j
  S := fun j => (l2wAction.inner*l2wAction.cols)^(mem (tab+8*j+4)).toNat
  sp := fun j => (mem (st+1+2*j)).toNat
  inn := fun j => (mem (st+2+2*j)).toNat
  nc := fun j => (mem (tab+8*j+3)).toNat
  dep := fun j => (mem (tab+8*j+4)).toNat
  q := fun j u => (mem ((mem (st+1+2*j)).toNat+u)).toNat

theorem l2ws_ptr_le {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) {i j : ℕ} (hij : i < j)
    (hj : j < D.length) : l2wbPtr D bt i+l2wbSize (D[i]'(by omega)) ≤ l2wbPtr D bt j := by
  unfold l2wbPtr
  have h : ((D.take (i+1)).map l2wbSize).sum ≤ ((D.take j).map l2wbSize).sum := by
    have e := List.take_append_drop (i+1) (D.take j)
    rw [List.take_take,min_eq_left (by omega)] at e
    conv_rhs => rw [← e]
    rw [List.map_append,List.sum_append]
    omega
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem (by omega)] at h
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  omega

theorem l2ws_sum_le {M k : ℕ} (D : List (L2WJob M k)) (F : ℕ → ℕ) (c : ℕ)
    (h : ∀ j (hj : j < D.length), F j ≤ c*l2wPanelWork D[j]) :
    ∑ j ∈ Finset.range D.length, F j ≤ c*(D.map l2wPanelWork).sum := by
  induction D generalizing F with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    have h1 := ih (fun j => F (j+1)) fun j hj => by
      have := h (j+1) (by simp; omega); simpa using this
    have h0 := h 0 (by simp)
    simp only [List.map_cons,List.sum_cons,List.getElem_cons_zero] at h0 ⊢
    rw [Nat.mul_add]; omega

theorem l2ws_round_le {A a dep nc inn : ℕ} (hA : 2 ≤ A) (ha : 2 ≤ a) (hnc : nc ≤ a^dep)
    (hinn : inn ≤ A^dep) : 60+12*dep+nc*(20*inn+19)+8 ≤ 119*(A*a)^dep := by
  have h1 : dep < a^dep := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ A^dep := Nat.one_le_pow _ _ (by omega)
  have h3 : nc*inn ≤ a^dep*A^dep := Nat.mul_le_mul hnc hinn
  have h4 : a^dep ≤ a^dep*A^dep := Nat.le_mul_of_pos_right _ h2
  rw [mul_pow]
  have e : nc*(20*inn+19) = 20*(nc*inn)+19*nc := by ring
  have e2 : A^dep*a^dep = a^dep*A^dep := by ring
  rw [e,e2]; omega

theorem l2ws_A_ge : 2 ≤ l2wAction.inner ∧ 2 ≤ l2wAction.cols := by
  obtain ⟨t,ht,-,hi,hc,-⟩ := l2wAction_spec
  rw [hi,hc]
  exact ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2^10) ht),
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2^110) ht)⟩

/-- The library. -/
def l2wbsLib (_base : ℕ) : Program := [l2wsBody l2wAction.cols]

set_option maxHeartbeats 16000000 in
theorem frontierL2WBF_scatter_done : Nonempty L2WBScatter := by
  refine ⟨⟨l2wbsLib,0,120,0,l2wAction.cols+8,?_⟩⟩
  intro base P hInst lim d x _ hp hn source plan mem live lay B r fr bt st f D hOut hPlan hfb hTab
    hZero hSrc hEs hsf hdep hfsp hsw hw
  have hb0 : P[base+0]? = some (l2wsBody l2wAction.cols) := by
    rw [hInst 0 (by simp [l2wbsLib])]; simp [l2wbsLib]
  obtain ⟨hA2,ha2⟩ := l2ws_A_ge
  have hw' : ((l2wAction.cols+8 : ℕ) : ℤ) ≤ lim.word := hw
  push_cast at hw'
  have haw : (l2wAction.cols : ℤ) ≤ lim.word := by omega
  have h8 : (8 : ℤ) ≤ lim.word := by omega
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  have hrow : ∀ j (hj : j < D.length), mem (tab+8*j+3) = (D[j].cols.length : ℤ) ∧
      mem (tab+8*j+4) = (D[j].depth : ℤ) ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧
      ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j hj
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    refine ⟨?_,?_,?_,?_⟩
    · have := hS 3 (by simp); simpa [Nat.add_assoc] using this
    · have := hS 4 (by simp); simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hdj : ∀ j (hj : j < D.length), (mem (tab+8*j+4)).toNat = D[j].depth := fun j hj => by
    rw [(hrow j hj).2.1]; simp
  have hcj : ∀ j (hj : j < D.length), (mem (tab+8*j+3)).toNat = D[j].cols.length := fun j hj => by
    rw [(hrow j hj).1]; simp
  -- facts of a good plan
  have hGood : ∀ (inst : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D → ∀ j (hj : j < D.length),
      (l2wsGeoOf D mem tab bt st f).JobOk l2wAction.cols mem live bt st j ∧
      (mem (st+2+2*j)).toNat = l2wInner x hp hW D[j].grp ∧
      l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth ∧
      D[j].cols.length ≤ l2wAction.cols^D[j].depth ∧
      ∀ u < D[j].cols.length, ∀ c < l2wInner x hp hW D[j].grp,
        mem ((l2wsGeoOf D mem tab bt st f).q j u+c) = l2wBEntry x hp hn source plan hW D[j] c u := by
    intro inst hW G j hj
    obtain ⟨hspan,-,hstf,hJs⟩ := hSrc inst hW G
    obtain ⟨sp,hsp1,hinn,hesp,hspf,hspl,hv⟩ := hJs ⟨j,hj⟩
    have hsp1' : mem (st+1+2*j) = (sp : ℤ) := hsp1
    have hinn' : mem (st+2+2*j) = (l2wInner x hp hW D[j].grp : ℤ) := hinn
    have hesp' : l2wbEnd D bt ≤ sp := hesp
    have hspf' : sp+D[j].cols.length ≤ f := hspf
    have hspl' : oracleLightDenseSpan live sp D[j].cols.length := hspl
    have hv' : ∀ u (hu : u < D[j].cols.length), ∃ q : ℕ, mem (sp+u) = q ∧ l2wbEnd D bt ≤ q ∧
        q+l2wInner x hp hW D[j].grp ≤ f ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[j].grp) ∧
        ∀ c < l2wInner x hp hW D[j].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[j] c u :=
      fun u hu => hv ⟨u,hu⟩
    obtain ⟨hd,-,-,-,hcl⟩ := G.2.2.1 ⟨j,hj⟩
    have hd' : D[j].depth = l2wDepth x hp hW D[j].grp := hd
    have hcl' : D[j].cols.length ≤ l2wAction.cols^D[j].depth := hcl
    have hspj : (mem (st+1+2*j)).toNat = sp := by rw [hsp1']; simp
    have hinnj : (mem (st+2+2*j)).toNat = l2wInner x hp hW D[j].grp := by rw [hinn']; simp
    have hinnA : l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth := by
      rw [hd']; unfold l2wDepth
      exact (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hq : ∀ u (hu : u < D[j].cols.length), (l2wsGeoOf D mem tab bt st f).q j u =
        (mem (sp+u)).toNat := fun u hu => by
      show (mem ((mem (st+1+2*j)).toNat+u)).toNat = _; rw [hspj]
    refine ⟨?_,hinnj,hinnA,hcl',fun u hu c hc => ?_⟩
    · have hpa := l2wbPtr_add_le D bt ⟨j,hj⟩
      have hpg := l2wbPtr_ge D bt j
      have hsz : l2wbSize D[j] = (l2wAction.inner*l2wAction.cols)^D[j].depth := rfl
      have hpa' : l2wbPtr D bt j+l2wbSize D[j] ≤ l2wbEnd D bt := hpa
      simp only [L2WSGeo.JobOk,l2wsGeoOf]
      rw [hdj j hj,hcj j hj,hspj,hinnj]
      have hApos : 1 ≤ l2wAction.inner^D[j].depth := Nat.one_le_pow _ _ (by omega)
      have hmulp : (l2wAction.inner*l2wAction.cols)^D[j].depth =
          l2wAction.inner^D[j].depth*l2wAction.cols^D[j].depth := mul_pow _ _ _
      refine ⟨(hrow j hj).1,(hrow j hj).2.1,(hrow j hj).2.2.1,(hrow j hj).2.2.2,
        (hTab.2 ⟨j,hj⟩).1,?_,hpg,by omega,?_,?_,hcl',hsp1',hinn',?_,?_,by omega,hesp',hspf',
        fun u hu => ?_⟩
      · have := hTab.1 j (by omega) (by exact_mod_cast hj); push_cast; exact this
      · rw [hmulp]; exact Nat.mul_le_mul_right _ hinnA
      · rw [hmulp]; exact Nat.le_mul_of_pos_left _ hApos
      · have := hspan (2*j) (by omega) (by push_cast; omega)
        push_cast; rw [show (st : ℤ)+1+2*(j : ℤ) = (st : ℤ)+1+2*(j : ℤ) from rfl]
        simpa [add_assoc] using this
      · have := hspan (2*j+1) (by omega) (by push_cast; omega)
        convert this using 1; push_cast; ring
      · obtain ⟨q,hq1,hq2,hq3,hq4,-⟩ := hv' u hu
        have hqn : (mem (sp+u)).toNat = q := by rw [hq1]; simp
        rw [hqn]
        refine ⟨hq1,?_,hq2,hq3,fun c hc => ?_⟩
        · have := hspl' u (by omega) (by exact_mod_cast hu); push_cast; exact this
        · have := hq4 c (by omega) (by exact_mod_cast hc); push_cast; exact this
    · obtain ⟨q,hq1,-,-,-,hq5⟩ := hv' u hu
      rw [hq u hu,hq1]; simp only [Int.toNat_natCast]
      exact hq5 c hc
  have hOk : (l2wsGeoOf D mem tab bt st f).Ok l2wAction.cols mem live r bt st := by
    have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
    have hm2 : mem (r+2) = (D.length : ℤ) := by simpa using hSeg 2 (by simp)
    have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
      have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
    have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
      have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
    refine ⟨hm1,hm2,hl1,hl2,by omega,by show tab+8*D.length ≤ bt; omega,
      by show bt+D.length ≤ l2wbEnd D bt; unfold l2wbEnd; omega,hEs,hsf,fun j hj => ?_,
      fun i j hij hj => ?_⟩
    · rcases hOut with ⟨-,rfl⟩|⟨inst,hW,G⟩
      · exact absurd hj (by simp [l2wsGeoOf])
      · exact (hGood inst hW G j hj).1
    · have hj' : j < D.length := hj
      show l2wbPtr D bt i+(l2wAction.inner*l2wAction.cols)^(mem (tab+8*i+4)).toNat ≤ l2wbPtr D bt j
      rw [hdj i (by omega)]
      exact l2ws_ptr_le D bt hij hj'
  have hT : l2wsTime (l2wsGeoOf D mem tab bt st f) ≤ 120*((D.map l2wPanelWork).sum+1) := by
    unfold l2wsTime
    rcases hOut with ⟨-,rfl⟩|⟨inst,hW,G⟩
    · simp [l2wsGeoOf]
    · have hS := l2ws_sum_le D (fun j => l2wsR (l2wsGeoOf D mem tab bt st f) j+8) 119 fun j hj => by
        obtain ⟨-,hinnj,hinnA,hcl,-⟩ := hGood inst hW G j hj
        show 60+12*(mem (tab+8*j+4)).toNat+(mem (tab+8*j+3)).toNat*(20*(mem (st+2+2*j)).toNat+19)+8
          ≤ _
        rw [hdj j hj,hcj j hj,hinnj]
        have := l2ws_round_le hA2 ha2 hcl hinnA
        have hP : (l2wAction.inner*l2wAction.cols)^D[j].depth ≤ l2wPanelWork D[j] := by
          unfold l2wPanelWork; omega
        have : 119*(l2wAction.inner*l2wAction.cols)^D[j].depth ≤ 119*l2wPanelWork D[j] :=
          Nat.mul_le_mul_left _ hP
        omega
      have hlen : (l2wsGeoOf D mem tab bt st f).len = D.length := rfl
      rw [hlen]
      omega
  have key := l2wsBody_iends (P := P) (d := d) (l2wsGeoOf D mem tab bt st f) hOk ha2 hsw haw h8 hfsp
  refine IMeets.of_body hb0 (key.mono hT ?_)
  rintro σ' live' ⟨hL,hK,hF⟩
  refine ⟨hL,fun z hz => hK z hz,?_⟩
  intro inst' hW' G' j c v
  have hj := j.isLt
  obtain ⟨-,hinnj,-,-,hval⟩ := hGood inst' hW' G' j.val hj
  have hF' := hF j.val hj
  simp only [l2wsGeoOf] at hF'
  rw [hdj j.val hj] at hF'
  have hV : (finFunctionFinEquiv v).val < l2wAction.cols^D[j.val].depth := (finFunctionFinEquiv v).isLt
  have hidx : h2QDenseIndex c v =
      (finFunctionFinEquiv c).val*l2wAction.cols^D[j.val].depth+(finFunctionFinEquiv v).val := rfl
  have hlt : h2QDenseIndex c v < (l2wAction.inner*l2wAction.cols)^D[j.val].depth :=
    h2QDenseIndex_lt' c v
  have h1 := hF' _ _ hV (by rw [← hidx]; exact hlt)
  simp only [hcj j.val hj,hinnj] at h1
  show σ'.mem (l2wbPtr D bt j.val+h2QDenseIndex c v) = _
  rw [hidx,h1]
  by_cases hc : (finFunctionFinEquiv c).val < l2wInner x hp hW' D[j.val].grp ∧
      (finFunctionFinEquiv v).val < D[j.val].cols.length
  · rw [if_pos hc]
    exact hval _ hc.2 _ hc.1
  · rw [if_neg hc]
    have hz := hZero j (h2QDenseIndex c v) hlt
    rw [← hidx]
    refine hz.trans ?_
    unfold l2wBEntry
    split_ifs with h
    · exact absurd h hc
    · rfl

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the source part `L2WBSrc`

Body (frame `[r, d₁, d₂]`):
```
v3 := M(r+2) ; v4 := M(r+1) ; v5 := M(d₁+3) ; v6 := M(d₂+1) ; v7 := M(d₂)   -- len, tab, rk, vt, st
v8 := v7+1+2·v3                                                            -- cur
for v9 < v3:
  v10 := M(v5+v9) ; v11 := M(v4+8·v9+3) ; M(v7+1+2·v9) := v8                -- rp, #cols
  if 0 < v11 then M(v7+2+2·v9) := M(v6+2·M(v10)+1) else M(v7+2+2·v9) := 0
  for v12 < v11: M(v8+v12) := M(v6+2·M(v10+v12))
  v8 := v8+v11
M(v7) := v8 ; v0 := v7
```
All reads are below `st = f₂`, all writes in `[f₂, f)` with `f = f₂+1+2·len+Σ #cols`.
The generic run (`l2wsrcBody_iends`) is stated over abstract data (`L2WSrcOk`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def l2wsrcA : Stmt :=
  .set 10 (M (v 5 +' v 9)) ;; .set 11 (M (v 4 +' k 8 *' v 9 +' k 3)) ;;
  .store (v 7 +' k 1 +' k 2 *' v 9) (v 8)

def l2wsrcB : Stmt :=
  .ite (k 0 <' v 11) (.store (v 7 +' k 2 +' k 2 *' v 9) (M (v 6 +' k 2 *' M (v 10) +' k 1)))
    (.store (v 7 +' k 2 +' k 2 *' v 9) (k 0))

def l2wsrcCol : Stmt :=
  Stmt.for 12 (v 11) (.store (v 8 +' v 12) (M (v 6 +' k 2 *' M (v 10 +' v 12))))

def l2wsrcRound : Stmt := l2wsrcA ;; l2wsrcB ;; l2wsrcCol ;; .set 8 (v 8 +' v 11)

def l2wsrcBody : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 2 +' k 1)) ;; .set 7 (M (v 2)) ;; .set 8 (v 7 +' k 1 +' k 2 *' v 3) ;;
  Stmt.for 9 (v 3) l2wsrcRound ;; .store (v 7) (v 8) ;; .set 0 (v 7)

/-- The column pointers: `st+1+2·len+Σ_{i<j} nc i`. -/
def l2wsrcPtr (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) : ℕ := st+1+2*len+∑ i ∈ Finset.range j, nc i

theorem l2wsrcPtr_succ (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) :
    l2wsrcPtr st len nc (j+1) = l2wsrcPtr st len nc j+nc j := by
  unfold l2wsrcPtr; rw [Finset.sum_range_succ]; omega

theorem l2wsrcPtr_mono (st len : ℕ) (nc : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    l2wsrcPtr st len nc i ≤ l2wsrcPtr st len nc j := by
  unfold l2wsrcPtr
  have := Finset.sum_le_sum_of_subset (f := nc) (Finset.range_mono h)
  omega

theorem l2wsrcPtr_ge (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) : st+1+2*len ≤ l2wsrcPtr st len nc j := by
  unfold l2wsrcPtr; omega

/-! ## Helpers -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wsrc_natw {z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hz : z ≤ lim.space) :
    (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

/-- `x := M(a) ; s`. -/
theorem IEnds.l2wsrcLoadThen {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℕ) (w : ℤ) (hav : a.val σ = (z : ℤ)) (has : a.Safe lim σ)
    (hz : z < lim.space) (hm : σ.mem z = w) (hra : OracleNativeExpressionReads σ r a)
    (hl : ((z : ℕ) : ℤ) ∈ r) (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r T Q :=
  IEnds.setThen w ⟨has,by rw [hav]; exact ⟨by positivity,by exact_mod_cast hz⟩⟩
    (by simp only [Expr.val,hav,Int.toNat_natCast]; exact hm) ⟨hra,by rw [hav]; exact hl⟩ hT h

set_option maxHeartbeats 8000000 in
theorem l2wsrcA_iends {σ : State} {r0 : Set ℤ} {rk tab st j p R N : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h4 : σ.loc 4 = tab) (h5 : σ.loc 5 = rk) (h7 : σ.loc 7 = st) (h8 : σ.loc 8 = p)
    (h9 : σ.loc 9 = j)
    (hR : σ.mem (rk+j) = R) (hRl : ((rk+j : ℕ) : ℤ) ∈ r0) (hRs : rk+j < lim.space)
    (hN : σ.mem (tab+8*j+3) = N) (hNl : ((tab+8*j+3 : ℕ) : ℤ) ∈ r0) (hNs : tab+8*j+3 < lim.space)
    (hS : st+1+2*j < lim.space) :
    IEnds lim P d l2wsrcA σ r0 23 fun σ' r' => (∀ y, y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.loc 10 = R ∧ σ'.loc 11 = N ∧ (∀ z, z ≠ st+1+2*j → σ'.mem z = σ.mem z) ∧
      σ'.mem (st+1+2*j) = p ∧ r' = insert ((st+1+2*j : ℕ) : ℤ) r0 := by
  unfold l2wsrcA
  refine IEnds.l2wsrcLoadThen (rk+j) R (by simp [Expr.val,Op.eval,h5,h9]) (by lp_side [h5,h9]) hRs hR
    (by simp [OracleNativeExpressionReads]) hRl (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (tab+8*j+3) N (by simp [Expr.val,Op.eval,h4,h9])
    (by lp_side [h4,h9]) hNs hN (by simp [OracleNativeExpressionReads]) hNl
    (by simp only [Expr.cost]; omega) ?_
  have hav : (v 7 +' k 1 +' k 2 *' v 9).val { { σ with loc := Function.update σ.loc 10 (R : ℤ) } with
      loc := Function.update (Function.update σ.loc 10 (R : ℤ)) 11 (N : ℤ) } =
      ((st+1+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,h7,h9]
  refine IEnds.store (by lp_side [h7,h9]) trivial (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
    (by simp [OracleNativeExpressionReads]) trivial (by simp only [Expr.cost]; omega) ?_
  rw [hav,Int.toNat_natCast]
  refine ⟨fun y h1 h2 => by simp [h1,h2],by simp,by simp,
    fun z hz => by simp [hz],by simp [h8],rfl⟩

set_option maxHeartbeats 8000000 in
theorem l2wsrcB_iends {σ : State} {r0 : Set ℤ} {vt st j R N I0 : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h6 : σ.loc 6 = vt) (h7 : σ.loc 7 = st) (h9 : σ.loc 9 = j) (h10 : σ.loc 10 = R)
    (h11 : σ.loc 11 = N) (hS : st+2+2*j < lim.space)
    (hI : 0 < N → σ.mem R = I0 ∧ ((R : ℕ) : ℤ) ∈ r0 ∧ R < lim.space ∧
      ((vt+2*I0+1 : ℕ) : ℤ) ∈ r0 ∧ vt+2*I0+1 < lim.space) :
    IEnds lim P d l2wsrcB σ r0 21 fun σ' r' => σ'.loc = σ.loc ∧
      (∀ z, z ≠ st+2+2*j → σ'.mem z = σ.mem z) ∧
      (0 < N → σ'.mem (st+2+2*j) = σ.mem (vt+2*I0+1)) ∧ r' = insert ((st+2+2*j : ℕ) : ℤ) r0 := by
  have hav : (v 7 +' k 2 +' k 2 *' v 9).val σ = ((st+2+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,h7,h9]
  unfold l2wsrcB
  refine IEnds.ite (by lp_side [h11]) ⟨trivial,trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hN : 0 < N := by simpa [Cond.Holds,Expr.val,h11] using hc
    obtain ⟨m1,m2,m3,m4,m5⟩ := hI hN
    have hev : (v 6 +' k 2 *' M (v 10) +' k 1).val σ = ((vt+2*I0+1 : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,h6,h10,m1]
    refine IEnds.store (by lp_side [h7,h9])
      ⟨by lp_side [h6,h10,m1],by rw [hev]; exact ⟨by positivity,by exact_mod_cast m5⟩⟩
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
      (by simp [OracleNativeExpressionReads])
      ⟨⟨⟨trivial,⟨trivial,⟨trivial,by simp only [Expr.val,h10]; exact m2⟩⟩⟩,trivial⟩,by rw [hev]; exact m4⟩
      (by simp only [Cond.cost,Expr.cost]; omega) ?_
    rw [hav,Int.toNat_natCast]
    refine ⟨rfl,fun z hz => by simp [hz],fun _ => ?_,rfl⟩
    simp only [Function.update_self]
    show σ.mem ((v 6 +' k 2 *' M (v 10) +' k 1).val σ).toNat = _
    rw [hev,Int.toNat_natCast]
  · have hN : ¬ 0 < N := by simpa [Cond.Holds,Expr.val,h11] using hc
    refine IEnds.store (by lp_side [h7,h9]) (by simp [Expr.Safe]; omega)
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
      (by simp [OracleNativeExpressionReads]) trivial
      (by simp only [Cond.cost,Expr.cost]; omega) ?_
    rw [hav,Int.toNat_natCast]
    exact ⟨rfl,fun z hz => by simp [hz],fun h => absurd h hN,rfl⟩

set_option maxHeartbeats 8000000 in
/-- The column loop: `for v12 < n: M(p+v12) := M(vt+2·M(q+v12))`. -/
theorem l2wsrcCol_iends {σ : State} {r0 : Set ℤ} {vt p q n : ℕ} {I : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h6 : σ.loc 6 = vt) (h8 : σ.loc 8 = p) (h10 : σ.loc 10 = q) (h11 : σ.loc 11 = n)
    (hpn : p+n ≤ lim.space)
    (hsrc : ∀ u < n, σ.mem (q+u) = (I u : ℤ) ∧ ((q+u : ℕ) : ℤ) ∈ r0 ∧ q+u < p ∧
      ((vt+2*I u : ℕ) : ℤ) ∈ r0 ∧ vt+2*I u < p) :
    IEnds lim P d l2wsrcCol σ r0 (21*n+6) fun σ' r' => (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ (∀ z, (z < p ∨ p+n ≤ z) → σ'.mem z = σ.mem z) ∧
      ∀ u < n, σ'.mem (p+u) = σ.mem (vt+2*I u) ∧ ((p+u : ℕ) : ℤ) ∈ r' := by
  unfold l2wsrcCol
  refine IEnds.for (fun w σ' r' => (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      (∀ z, (z < p ∨ p+w ≤ z) → σ'.mem z = σ.mem z) ∧
      ∀ u < w, σ'.mem (p+u) = σ.mem (vt+2*I u) ∧ ((p+u : ℕ) : ℤ) ∈ r') n 13
    ⟨fun y hy => by simp [hy],le_rfl,fun z _ => rfl,
      fun u hu => absurd hu (Nat.not_lt_zero _)⟩ ?_ ?_ ?_
    (l2wsrc_natw hsw (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro w σ' r' hw h12 ⟨aloc,aL,aM,aP⟩
    have l6 : σ'.loc 6 = vt := by rw [aloc 6 (by omega),h6]
    have l8 : σ'.loc 8 = p := by rw [aloc 8 (by omega),h8]
    have l10 : σ'.loc 10 = q := by rw [aloc 10 (by omega),h10]
    obtain ⟨s1,s2,s3,s4,s5⟩ := hsrc w hw
    have m1 : σ'.mem (q+w) = (I w : ℤ) := by rw [aM _ (Or.inl s3)]; exact s1
    have m2 : σ'.mem (vt+2*I w) = σ.mem (vt+2*I w) := aM _ (Or.inl s5)
    have hqa : (v 10 +' v 12).val σ' = ((q+w : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l10,h12]
    have hea : (v 6 +' k 2 *' M (v 10 +' v 12)).val σ' = ((vt+2*I w : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,l6]
      rw [show (v 10 +' v 12).val σ' = ((q+w : ℕ) : ℤ) from hqa] at *
      simp only [Expr.val,Op.eval,l10,h12] at *
      rw [show ((q : ℤ)+(w : ℤ)).toNat = q+w by omega,m1]; push_cast; ring
    have hav : (v 8 +' v 12).val σ' = ((p+w : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l8,h12]
    refine IEnds.store (by lp_side [l8,h12])
      ⟨⟨trivial,⟨by simp only [Expr.Safe]; omega,⟨⟨trivial,trivial,by
        show |(v 10 +' v 12).val σ'| ≤ lim.word
        rw [hqa]; exact abs_le.mpr ⟨by omega,l2wsrc_natw hsw (by omega)⟩⟩,
        by rw [hqa]; exact ⟨by positivity,by exact_mod_cast (show q+w < lim.space by omega)⟩⟩,?_⟩,?_⟩,
        by rw [hea]; exact ⟨by positivity,by exact_mod_cast (show vt+2*I w < lim.space by omega)⟩⟩
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast (show p+w < lim.space by omega)⟩)
      (by simp [OracleNativeExpressionReads])
      ⟨⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,by rw [hqa]; exact aL s2⟩⟩⟩,by rw [hea]; exact aL s4⟩
      (by simp only [Expr.cost]; omega) ?_
    · show |(2 : ℤ)*σ'.mem ((v 10 +' v 12).val σ').toNat| ≤ lim.word
      rw [hqa,Int.toNat_natCast,m1,abs_le]
      exact ⟨by omega,by have := l2wsrc_natw (z := 2*I w) hsw (by omega); push_cast at this; exact this⟩
    · show |(v 6 +' k 2 *' M (v 10 +' v 12)).val σ'| ≤ lim.word
      rw [hea,abs_le]
      exact ⟨by omega,l2wsrc_natw hsw (by omega)⟩
    · rw [hav,Int.toNat_natCast]
      have hev : (M (v 6 +' k 2 *' M (v 10 +' v 12))).val σ' = σ.mem (vt+2*I w) := by
        simp only [Expr.val] at hea ⊢
        rw [hea,Int.toNat_natCast,m2]
      refine ⟨h12,fun y hy => ?_,aL.trans (Set.subset_insert _ _),fun z hz => ?_,fun u hu => ?_⟩
      · simp only [Function.update_apply,if_neg hy]; exact aloc y hy
      · dsimp only
        rw [Function.update_of_ne (by omega)]; exact aM z (by omega)
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt|rfl
        · rw [Function.update_of_ne (by omega)]
          exact ⟨(aP u hlt).1,Set.mem_insert_of_mem _ (aP u hlt).2⟩
        · rw [Function.update_self,hev]
          exact ⟨rfl,Set.mem_insert _ _⟩
  · rintro σ' r' h12 ⟨aloc,aL,aM,aP⟩
    exact ⟨aloc,aL,aM,aP⟩
  · rintro w σ' r' hw h12 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 11 (by omega),h11],trivial⟩

end

/-! ## The outer loop -/

/-- The data the source procedure reads. -/
def L2WSrcOk (mem : ℕ → ℤ) (live : Set ℤ) (r d₁ d₂ len tab rk vt st : ℕ) (nc rp : ℕ → ℕ)
    (idx : ℕ → ℕ → ℕ) : Prop :=
  mem (r+1) = tab ∧ mem (r+2) = len ∧ ((r+1 : ℕ) : ℤ) ∈ live ∧ ((r+2 : ℕ) : ℤ) ∈ live ∧ r+2 < st ∧
  mem (d₁+3) = rk ∧ ((d₁+3 : ℕ) : ℤ) ∈ live ∧ d₁+3 < st ∧
  mem d₂ = st ∧ mem (d₂+1) = vt ∧ ((d₂ : ℕ) : ℤ) ∈ live ∧ ((d₂+1 : ℕ) : ℤ) ∈ live ∧ d₂+1 < st ∧
  ∀ j < len, mem (tab+8*j+3) = nc j ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ tab+8*j+3 < st ∧
    mem (rk+j) = rp j ∧ ((rk+j : ℕ) : ℤ) ∈ live ∧ rk+j < st ∧
    ∀ u < nc j, mem (rp j+u) = idx j u ∧ ((rp j+u : ℕ) : ℤ) ∈ live ∧ rp j+u < st ∧
      ((vt+2*idx j u : ℕ) : ℤ) ∈ live ∧ ((vt+2*idx j u+1 : ℕ) : ℤ) ∈ live ∧ vt+2*idx j u+1 < st

/-- What round `i` has written. -/
def L2WSrcDone (mem : ℕ → ℤ) (vt st len : ℕ) (nc : ℕ → ℕ) (idx : ℕ → ℕ → ℕ) (μ : ℕ → ℤ)
    (L : Set ℤ) (i : ℕ) : Prop :=
  μ (st+1+2*i) = (l2wsrcPtr st len nc i : ℤ) ∧ ((st+1+2*i : ℕ) : ℤ) ∈ L ∧
    ((st+2+2*i : ℕ) : ℤ) ∈ L ∧ (0 < nc i → μ (st+2+2*i) = mem (vt+2*idx i 0+1)) ∧
    ∀ u < nc i, μ (l2wsrcPtr st len nc i+u) = mem (vt+2*idx i u) ∧
      ((l2wsrcPtr st len nc i+u : ℕ) : ℤ) ∈ L

theorem l2wsrcDone_mono {mem : ℕ → ℤ} {vt st len : ℕ} {nc : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    {μ μ' : ℕ → ℤ} {L L' : Set ℤ} {i : ℕ}
    (h : L2WSrcDone mem vt st len nc idx μ L i) (hL : L ⊆ L')
    (hμ : ∀ z, (z = st+1+2*i ∨ z = st+2+2*i ∨
      (l2wsrcPtr st len nc i ≤ z ∧ z < l2wsrcPtr st len nc i+nc i)) → μ' z = μ z) :
    L2WSrcDone mem vt st len nc idx μ' L' i := by
  obtain ⟨d1,d2,d3,d4,d5⟩ := h
  refine ⟨by rw [hμ _ (Or.inl rfl)]; exact d1,hL d2,hL d3,
    fun h => by rw [hμ _ (Or.inr (Or.inl rfl))]; exact d4 h,fun u hu => ⟨?_,hL (d5 u hu).2⟩⟩
  rw [hμ _ (Or.inr (Or.inr ⟨by omega,by omega⟩))]; exact (d5 u hu).1

/-- The invariant of the outer loop before round `j`. -/
def L2WSrcInv (mem : ℕ → ℤ) (live : Set ℤ) (len tab rk vt st : ℕ) (nc : ℕ → ℕ)
    (idx : ℕ → ℕ → ℕ) (j : ℕ) (σ : State) (live' : Set ℤ) : Prop :=
  σ.loc 3 = len ∧ σ.loc 4 = tab ∧ σ.loc 5 = rk ∧ σ.loc 6 = vt ∧ σ.loc 7 = st ∧
  σ.loc 8 = (l2wsrcPtr st len nc j : ℤ) ∧ live ⊆ live' ∧
  (∀ z, (z < st ∨ l2wsrcPtr st len nc j ≤ z) → σ.mem z = mem z) ∧
  ∀ i < j, L2WSrcDone mem vt st len nc idx σ.mem live' i

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wsrcRound_iends {mem : ℕ → ℤ} {live : Set ℤ} {r d₁ d₂ len tab rk vt st : ℕ}
    {nc rp : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    (hOk : L2WSrcOk mem live r d₁ d₂ len tab rk vt st nc rp idx)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (hf : l2wsrcPtr st len nc len ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < len) (h9 : σ.loc 9 = j)
    (hI : L2WSrcInv mem live len tab rk vt st nc idx j σ live') :
    IEnds lim P d l2wsrcRound σ live' (54+21*nc j) fun σ' r' =>
      σ'.loc 9 = j ∧ L2WSrcInv mem live len tab rk vt st nc idx (j+1)
        { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  obtain ⟨i3,i4,i5,i6,i7,i8,iL,iM,iD⟩ := hI
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,hJ⟩ := hOk
  obtain ⟨n1,n2,n3,k1,k2,k3,hU⟩ := hJ j hj
  have hP0 := l2wsrcPtr_ge st len nc j
  have hPs := l2wsrcPtr_succ st len nc j
  have hPl := l2wsrcPtr_mono st len nc (show j+1 ≤ len by omega)
  unfold l2wsrcRound
  refine IEnds.seq 23 (l2wsrcA_iends (R := rp j) (N := nc j) hsw h8w i4 i5 i7 i8 h9
    (by rw [iM _ (Or.inl k3)]; exact k1) (iL k2) (by omega)
    (by rw [iM _ (Or.inl n3)]; exact n1) (iL n2) (by omega) (by omega)) ?_ (by omega)
  rintro σA rA ⟨aloc,a10,a11,aM,a1,rfl⟩
  refine IEnds.seq 21 (l2wsrcB_iends (I0 := idx j 0) hsw h8w
    (by rw [aloc 6 (by omega) (by omega)]; exact i6) (by rw [aloc 7 (by omega) (by omega)]; exact i7)
    (by rw [aloc 9 (by omega) (by omega)]; exact h9) a10 a11 (by omega) (fun hN => ?_)) ?_ (by omega)
  · obtain ⟨u1,u2,u3,u4,u5,u6⟩ := hU 0 hN
    simp only [Nat.add_zero] at u1 u2 u3
    exact ⟨by rw [aM _ (by omega),iM _ (Or.inl u3)]; exact u1,Set.mem_insert_of_mem _ (iL u2),
      by omega,Set.mem_insert_of_mem _ (iL u5),by omega⟩
  rintro σB rB ⟨bloc,bM,b1,rfl⟩
  have hBlow : ∀ z < st, σB.mem z = mem z := fun z hz => by
    rw [bM z (by omega),aM z (by omega),iM z (Or.inl hz)]
  refine IEnds.seq (21*nc j+6) (l2wsrcCol_iends (vt := vt) (p := l2wsrcPtr st len nc j) (q := rp j)
    (n := nc j) (I := idx j) hsw h8w ?_ ?_ ?_ ?_ (by omega) (fun u hu => ?_)) ?_ (by omega)
  · rw [bloc,aloc 6 (by omega) (by omega)]; exact i6
  · rw [bloc,aloc 8 (by omega) (by omega)]; exact i8
  · rw [bloc]; exact a10
  · rw [bloc]; exact a11
  · obtain ⟨u1,u2,u3,u4,u5,u6⟩ := hU u hu
    exact ⟨by rw [hBlow _ u3]; exact u1,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iL u2)),
      by omega,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iL u4)),by omega⟩
  rintro σC rC ⟨cloc,cL,cM,cP⟩
  have cy : ∀ y, y ≠ 10 → y ≠ 11 → y ≠ 12 → σC.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [cloc y h3,bloc,aloc y h1 h2]
  have c8 : σC.loc 8 = (l2wsrcPtr st len nc j : ℤ) := by
    rw [cy 8 (by omega) (by omega) (by omega)]; exact i8
  have c9 : σC.loc 9 = j := by rw [cy 9 (by omega) (by omega) (by omega)]; exact h9
  have c11 : σC.loc 11 = nc j := by rw [cloc 11 (by omega),bloc]; exact a11
  have hCB : ∀ z, (z < l2wsrcPtr st len nc j ∨ l2wsrcPtr st len nc j+nc j ≤ z) →
      z ≠ st+1+2*j → z ≠ st+2+2*j → σC.mem z = σ.mem z := fun z h1 h2 h3 => by
    rw [cM z h1,bM z h3,aM z h2]
  refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_,?_⟩
  · simp only [Expr.val,Op.eval,c8,c11]
    have := l2wsrc_natw (z := l2wsrcPtr st len nc j+nc j) hsw (by omega)
    push_cast at this
    rw [abs_le]; constructor <;> omega
  · simp [c9]
  refine ⟨?_,?_,?_,?_,?_,?_,iL.trans ((Set.subset_insert _ _).trans
    ((Set.subset_insert _ _).trans cL)),fun z hz => ?_,fun i hi => ?_⟩
  · simp [cy 3 (by omega) (by omega) (by omega),i3]
  · simp [cy 4 (by omega) (by omega) (by omega),i4]
  · simp [cy 5 (by omega) (by omega) (by omega),i5]
  · simp [cy 6 (by omega) (by omega) (by omega),i6]
  · simp [cy 7 (by omega) (by omega) (by omega),i7]
  · simp [Expr.val,Op.eval,c8,c11,hPs]
  · show σC.mem z = mem z
    rw [hCB z (by omega) (by omega) (by omega)]
    exact iM z (by omega)
  · show L2WSrcDone mem vt st len nc idx σC.mem rC i
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · have hgi := l2wsrcPtr_ge st len nc i
      have hsi := l2wsrcPtr_succ st len nc i
      have hmi := l2wsrcPtr_mono st len nc (show i+1 ≤ j by omega)
      refine l2wsrcDone_mono (iD i hlt) ((Set.subset_insert _ _).trans
        ((Set.subset_insert _ _).trans cL)) fun z hz => ?_
      exact hCB z (by omega) (by omega) (by omega)
    · refine ⟨?_,cL (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),cL (Set.mem_insert _ _),
        fun hN => ?_,fun u hu => ?_⟩
      · rw [cM _ (Or.inl (by omega)),bM _ (by omega)]; exact a1
      · obtain ⟨-,-,-,-,-,u6⟩ := hU 0 hN
        rw [cM _ (Or.inl (by omega)),b1 hN,aM _ (by omega),iM _ (Or.inl (by omega))]
      · obtain ⟨-,-,-,-,-,u6⟩ := hU u hu
        obtain ⟨p1,p2⟩ := cP u hu
        exact ⟨by rw [p1,hBlow _ (by omega)],p2⟩

set_option maxHeartbeats 16000000 in
/-- The run of the source body from `[r, d₁, d₂]`. -/
theorem l2wsrcBody_iends {mem : ℕ → ℤ} {live : Set ℤ} {r d₁ d₂ len tab rk vt st : ℕ}
    {nc rp : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    (hOk : L2WSrcOk mem live r d₁ d₂ len tab rk vt st nc rp idx)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (hf : l2wsrcPtr st len nc len ≤ lim.space) :
    IEnds lim P d l2wsrcBody ⟨frame [(r : ℤ),(d₁ : ℤ),(d₂ : ℤ)], mem⟩ live
      (62*len+21*(∑ j ∈ Finset.range len, nc j)+50) fun σ' live' =>
      σ'.loc 0 = st ∧ σ'.mem st = (l2wsrcPtr st len nc len : ℤ) ∧ ((st : ℕ) : ℤ) ∈ live' ∧
      live ⊆ live' ∧ (∀ z, (z < st ∨ l2wsrcPtr st len nc len ≤ z) → σ'.mem z = mem z) ∧
      ∀ i < len, L2WSrcDone mem vt st len nc idx σ'.mem live' i := by
  obtain ⟨m1,m2,l1,l2,hr,m3,l3,hd1,m4,m5,l4,l5,hd2,hJ⟩ := id hOk
  have hP0 := l2wsrcPtr_ge st len nc len
  unfold l2wsrcBody
  refine IEnds.l2wsrcLoadThen (r+2) len (by simp [Expr.val,Op.eval,frame]) (by lp_side []) (by omega)
    m2 (by simp [OracleNativeExpressionReads]) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (r+1) tab (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m1 (by simp [OracleNativeExpressionReads]) l1
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (d₁+3) rk (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m3 (by simp [OracleNativeExpressionReads]) l3
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (d₂+1) vt (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m5 (by simp [OracleNativeExpressionReads]) l5
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen d₂ st (by simp [Expr.val,frame,Function.update_apply])
    trivial (by omega) m4 trivial l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen ((l2wsrcPtr st len nc 0 : ℕ) : ℤ) (by lp_side [])
    (by simp [Expr.val,Op.eval,l2wsrcPtr])
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WSrcInv mem live len tab rk vt st nc idx len)
    (62*len+21*(∑ j ∈ Finset.range len, nc j)+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WSrcInv mem live len tab rk vt st nc idx) len (fun j => 54+21*nc j)
      ?_ ?_ (fun σ r h h' => h') ?_ (l2wsrc_natw hsw (by omega)) ?_
    · refine ⟨by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],le_rfl,
        fun z _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro j σ r' hj h9 hI
      exact l2wsrcRound_iends hOk hsw h8w hf j σ r' hj h9 hI
    · rintro j σ r' hj h9 ⟨i3,-⟩
      exact ⟨trivial,by simp [Expr.val,i3],trivial⟩
    · have e : ∀ j, (v 3).cost+(54+21*nc j)+7 = 62+21*nc j := fun j => by simp only [Expr.cost]; omega
      simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
        ← Finset.mul_sum,Expr.cost]
      omega
  · rintro σ r' ⟨i3,i4,i5,i6,i7,i8,iL,iM,iD⟩
    refine IEnds.storeThen st (l2wsrcPtr st len nc len : ℤ) trivial (by simp [Expr.val,i7]) trivial
      (by simp [Expr.val,i8]) (by omega) trivial trivial (by simp only [Expr.cost]; omega) ?_
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_,?_,Set.mem_insert _ _,
      iL.trans (Set.subset_insert _ _),fun z hz => ?_,fun i hi => ?_⟩
    · simp [Expr.val,i7]
    · simp
    · show Function.update σ.mem st _ z = mem z
      rw [Function.update_of_ne (by omega)]; exact iM z hz
    · have hgi := l2wsrcPtr_ge st len nc i
      refine l2wsrcDone_mono (iD i hi) (Set.subset_insert _ _) fun z hz => ?_
      show Function.update σ.mem st _ z = σ.mem z
      rw [Function.update_of_ne (by omega)]

end

/-! ## Instantiation -/

theorem l2wsrc_panel_ge {M' k' : ℕ} (D : List (L2WJob M' k')) :
    D.length+(D.map fun J => J.cols.length).sum ≤ (D.map l2wPanelWork).sum := by
  have hA : 0 < l2wAction.inner*l2wAction.cols := by
    obtain ⟨t,-,-,hi,hc,-⟩ := l2wAction_spec
    rw [hi,hc]; positivity
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have h1 : 1 ≤ (l2wAction.inner*l2wAction.cols)^J.depth := Nat.one_le_pow _ _ hA
    have h2 : J.cols.length+1 ≤ l2wPanelWork J := by unfold l2wPanelWork; omega
    omega

/-- The library. -/
def l2wsrcLib (_base : ℕ) : Program := [l2wsrcBody]

set_option maxHeartbeats 16000000 in
theorem frontierL2WBK_src_done : Nonempty L2WBSrc := by
  refine ⟨⟨l2wsrcLib,0,70,0,8,?_⟩⟩
  intro base P hInst lim d M' k' D mem live lay B r fr e d₁ f₁ d₂ f₂ m dk rk vt hPlan hfe hSeg1 hSeg2
    hSp1 hSp2 hed1 hd1f1 hf1d2 hd2f2 hrkf hvtf hSprk hSpvt hRank hdep hsp hsw hw
  have hb0 : P[base+0]? = some l2wsrcBody := by
    rw [hInst 0 (by simp [l2wsrcLib])]; simp [l2wsrcLib]
  have h8w : (8 : ℤ) ≤ lim.word := by exact_mod_cast hw
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  obtain ⟨nc,hnc⟩ : ∃ nc : ℕ → ℕ, nc = fun j => (D.map fun J => J.cols.length).getD j 0 := ⟨_,rfl⟩
  obtain ⟨rp,hrp⟩ : ∃ rp : ℕ → ℕ, rp = fun j => (mem (rk+j)).toNat := ⟨_,rfl⟩
  obtain ⟨idx,hidx⟩ : ∃ idx : ℕ → ℕ → ℕ, idx = fun j u => (mem (rp j+u)).toNat := ⟨_,rfl⟩
  have hncj : ∀ j (hj : j < D.length), nc j = D[j].cols.length := fun j hj => by
    rw [hnc]; dsimp only; rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  have hsum : ∑ j ∈ Finset.range D.length, nc j = (D.map fun J => J.cols.length).sum := by
    have := l2wb_sum_range_getD (fun t => t) (D.map fun J => J.cols.length)
    rw [hnc]; simpa [Function.comp_def] using this
  have hchain : r+5 ≤ f₂ := by omega
  have hjob : ∀ j (hj : j < D.length), mem (tab+8*j+3) = nc j ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧
      tab+8*j+3 < f₂ ∧ mem (rk+j) = rp j ∧ ((rk+j : ℕ) : ℤ) ∈ live ∧ rk+j < f₂ ∧
      ∀ u < nc j, mem (rp j+u) = idx j u ∧ ((rp j+u : ℕ) : ℤ) ∈ live ∧ rp j+u < f₂ ∧
        ((vt+2*idx j u : ℕ) : ℤ) ∈ live ∧ ((vt+2*idx j u+1 : ℕ) : ℤ) ∈ live ∧
        vt+2*idx j u+1 < f₂ := by
    intro j hj
    obtain ⟨rp',e1,e2,e3,e4⟩ := hRank ⟨j,hj⟩
    obtain ⟨rpp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    simp only [Fin.getElem_fin] at e2 e3 e4 hS
    have hrpj : rp j = rp' := by rw [hrp]; dsimp only; rw [e1]; simp
    rw [hrpj]
    refine ⟨?_,?_,by omega,by rw [e1],?_,by omega,fun u hu => ?_⟩
    · have := hS 3 (by simp); rw [hncj j hj]; simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
    · have := hSprk j (by omega) (by exact_mod_cast hj)
      push_cast; exact this
    · rw [hncj j hj] at hu
      obtain ⟨i,hi,f1⟩ := e4 u hu
      have hij : idx j u = i := by rw [hidx]; dsimp only; rw [hrpj,f1]; simp
      rw [hij]
      refine ⟨f1,?_,by omega,?_,?_,by omega⟩
      · have := e3 u (by omega) (by exact_mod_cast hu); push_cast; exact this
      · have := hSpvt (2*i) (by omega) (by push_cast; omega); push_cast; exact this
      · have := hSpvt (2*i+1) (by omega) (by push_cast; omega)
        push_cast; rw [show (vt : ℤ)+2*(i : ℤ)+1 = (vt : ℤ)+(2*(i : ℤ)+1) by ring]; exact this
  have hOk : L2WSrcOk mem live r d₁ d₂ D.length tab rk vt f₂ nc rp idx := by
    refine ⟨by simpa using hSeg 1 (by simp),by simpa using hSeg 2 (by simp),?_,?_,by omega,
      by simpa using hSeg1 3 (by simp),?_,by omega,by simpa using hSeg2 0 (by simp),
      by simpa using hSeg2 1 (by simp),?_,?_,by omega,hjob⟩
    · have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSp1 3 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSp2 0 (by norm_num) (by norm_num); simpa using this
    · have := hSp2 1 (by norm_num) (by norm_num); push_cast; exact this
  have hptr : l2wsrcPtr f₂ D.length nc D.length =
      f₂+1+2*D.length+(D.map fun J => J.cols.length).sum := by
    unfold l2wsrcPtr; rw [hsum]
  have key := l2wsrcBody_iends (P := P) (d := d) hOk hsw h8w (by omega)
  have hpw := l2wsrc_panel_ge D
  refine IMeets.of_body hb0 (key.mono (by rw [hsum]; omega) ?_)
  rintro σ' live' ⟨h0,hst,hlst,hL,hF,hDn⟩
  refine ⟨f₂,l2wsrcPtr f₂ D.length nc D.length,h0,le_rfl,by omega,by omega,hst,hlst,hL,
    fun z hz => hF z (by omega),?_,by omega,fun j => ?_⟩
  · intro i h1 h2
    obtain ⟨q,hq|hq⟩ : ∃ q : ℕ, i = 2*q ∨ i = 2*q+1 := ⟨i.toNat/2,by omega⟩
    · have := (hDn q (by omega)).2.1
      rw [show (f₂ : ℤ)+1+i = ((f₂+1+2*q : ℕ) : ℤ) by push_cast; omega]; exact this
    · have := (hDn q (by omega)).2.2.1
      rw [show (f₂ : ℤ)+1+i = ((f₂+2+2*q : ℕ) : ℤ) by push_cast; omega]; exact this
  · have hj := j.isLt
    simp only [Fin.getElem_fin]
    obtain ⟨d1,d2,d3,d4,d5⟩ := hDn j.val hj
    obtain ⟨-,-,-,g1,-,-,gU⟩ := hjob j.val hj
    have hcj := hncj j.val hj
    have hgj := l2wsrcPtr_ge f₂ D.length nc j.val
    have hsj := l2wsrcPtr_succ f₂ D.length nc j.val
    have hmj := l2wsrcPtr_mono f₂ D.length nc (show j.val+1 ≤ D.length by omega)
    refine ⟨l2wsrcPtr f₂ D.length nc j.val,rp j.val,d1,g1,by omega,by omega,?_,fun hN => ?_,
      fun u hu => ?_⟩
    · intro i h1 h2
      have := (d5 i.toNat (by omega)).2
      rw [show ((l2wsrcPtr f₂ D.length nc j.val : ℕ) : ℤ)+i =
        ((l2wsrcPtr f₂ D.length nc j.val+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this
    · obtain ⟨u1,-⟩ := gU 0 (by omega)
      exact ⟨idx j.val 0,by simpa using u1,d4 (by omega)⟩
    · obtain ⟨u1,-⟩ := gU u (by omega)
      exact ⟨idx j.val u,u1,(d5 u (by omega)).1⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 builder, part `dense`: the cover identity `frontierL2D_cover` -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

theorem frontierL2D_cover_done : stub_pi% @APSPResearch.Frontier.frontierL2D_cover.stmt := by
  intro x _ hp hn source plan w jobs total stage h c
  classical
  obtain ⟨req,hT,hS⟩ := h
  let F : L2Entry jobs total → ℤ := fun e =>
    if selectorLowRaggedTarget (l2Active x hp plan) (req e).1.1 (req e).1.2.1 (req e).1.2.2 = c then
      l2EntryValue e else 0
  have h1 : ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) = ∑ e, F e := by
    rw [Finset.sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold SelectorTileScheduledJob.contribution
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hT ⟨t,a⟩
    simp only at this
    simp only [F,this,l2EntryValue]
    congr 1
    apply propext
    constructor
    · intro hh; exact_mod_cast (add_left_cancel hh).symm
    · intro hh; rw [hh]
  -- every request is exactly one triple
  have key : ∀ (ρ : L2Req x hp plan) (v : ℤ), (∑ j ∈ Finset.range (l2Jobs x hp plan),
      ∑ side : Bool, ∑ i ∈ Finset.range (l2Active x hp plan j), if ρ.1 = (j,side,i) then v else 0) = v := by
    rintro ⟨⟨j0,s0,i0⟩,hj0,hi0⟩ v
    rw [Finset.sum_eq_single j0, Fintype.sum_eq_single s0, Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hi0) hb
    · intro b hb; rw [Finset.sum_eq_zero]; intro i _; simp [Ne.symm hb]
    · intro b _ hb; rw [Finset.sum_eq_zero]; intro s _; rw [Finset.sum_eq_zero]; intro i _
      simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hj0) hb
  rw [h1]
  calc ∑ e, F e = ∑ e, ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool,
        ∑ i ∈ Finset.range (l2Active x hp plan j), (if (req e).1 = (j,side,i) then F e else 0) :=
        Finset.sum_congr rfl fun e _ => (key (req e) (F e)).symm
    _ = ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool,
        ∑ i ∈ Finset.range (l2Active x hp plan j), ∑ e, (if (req e).1 = (j,side,i) then F e else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun side _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        unfold l2RaggedValue
        refine Finset.sum_congr rfl fun j hj => ?_
        refine Finset.sum_congr rfl fun side _ => ?_
        refine Finset.sum_congr rfl fun i hi => ?_
        let ρ : L2Req x hp plan := ⟨(j,side,i),Finset.mem_range.1 hj,Finset.mem_range.1 hi⟩
        have hρ := hS ρ
        rw [← hρ, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun e => (req e).1 = (j,side,i)) =
            Finset.univ.filter (fun e => req e = ρ) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
        rw [hf]
        split_ifs with hc
        · refine Finset.sum_congr rfl fun e he => ?_
          have : req e = ρ := (Finset.mem_filter.1 he).2
          simp only [F,this,ρ,hc,↓reduceIte]
        · refine Finset.sum_eq_zero fun e he => ?_
          have : req e = ρ := (Finset.mem_filter.1 he).2
          simp only [F,this,ρ,hc,↓reduceIte]

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the arithmetic of the request and offset words

* `l2Active` has period `copies`, so the ragged prefix of `Q·copies+c` (`c < copies`) is
  `2·(Q·S+pre c)` with `S = Σ_{i<copies} active i` and `pre c = Σ_{i<c} active i`
  (`l2we_target_eq`): the lists stage keeps one table of `copies+1` prefix words.
* `l2weIdx R C d a b = F a+G b` for `a < R^d`, `b < C^d`, where `F` and `G` are the radix spreads
  `F a = (a%R)·C+RC·F(a/R)`, `G b = b%C+RC·G(b/C)` (`l2we_idx_eq`); the stage fills the tables
  `F[qR+r] = r·C+RC·F[q]` without a division.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The periodic ragged target -/

section Target

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

/-- `S`: the active lengths of one period. -/
def l2weS1 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  ∑ i ∈ Finset.range (l2Copies x hp plan), l2Active x hp plan i

/-- The prefix table of one period. -/
def l2wePre (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.range c, l2Active x hp plan i

theorem l2we_active_mod (j : ℕ) :
    l2Active x hp plan j = l2Active x hp plan (j%l2Copies x hp plan) := by
  unfold l2Active
  simp only [Nat.mod_mod]

theorem l2we_sum_period (Q r : ℕ) (hr : r ≤ l2Copies x hp plan) :
    ∑ i ∈ Finset.range (Q*l2Copies x hp plan+r), l2Active x hp plan i =
      Q*l2weS1 x hp plan+l2wePre x hp plan r := by
  set c := l2Copies x hp plan
  have hper (q i : ℕ) (hi : i < c) : l2Active x hp plan (q*c+i) = l2Active x hp plan i := by
    rw [l2we_active_mod (q*c+i),l2we_active_mod i]
    congr 1
    rw [Nat.mul_comm,Nat.mul_add_mod]
  induction Q with
  | zero => simp [l2wePre]
  | succ Q ih =>
    have e : (Q+1)*c+r = (Q*c+r)+c := by ring
    rw [e,Finset.sum_range_add,ih]
    have : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+r+i) =
        ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) := by
      apply Finset.sum_congr rfl; intro i _; rw [Nat.add_assoc]
    rw [this]
    -- the window `[Q*c+r, Q*c+r+c)` is one period, rotated by `r`
    have hrot : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) = l2weS1 x hp plan := by
      have hsplit : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) =
          ∑ i ∈ Finset.range (c-r), l2Active x hp plan (Q*c+(r+i))+
            ∑ i ∈ Finset.range r, l2Active x hp plan (Q*c+(r+(c-r+i))) := by
        rw [← Finset.sum_range_add, Nat.sub_add_cancel hr]
      have h1 : ∑ i ∈ Finset.range (c-r), l2Active x hp plan (Q*c+(r+i)) =
          ∑ i ∈ Finset.range (c-r), l2Active x hp plan (r+i) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        exact hper Q (r+i) (by omega)
      have h2 : ∑ i ∈ Finset.range r, l2Active x hp plan (Q*c+(r+(c-r+i))) =
          ∑ i ∈ Finset.range r, l2Active x hp plan i := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        rw [show Q*c+(r+(c-r+i)) = (Q+1)*c+i by
          have : r+(c-r+i) = c+i := by omega
          rw [this]; ring]
        exact hper (Q+1) i (by omega)
      have hs := Finset.sum_range_add (fun i => l2Active x hp plan i) r (c-r)
      rw [Nat.add_sub_cancel' hr] at hs
      rw [hsplit,h1,h2,l2weS1,hs]
      ring
    rw [hrot,l2wePre]
    ring

/-- The ragged target of `Q·copies+c` (`c < copies`). -/
theorem l2we_target_eq (Q c : ℕ) (hc : c < l2Copies x hp plan) (side : Bool) (deg : ℕ) :
    selectorLowRaggedTarget (l2Active x hp plan) (Q*l2Copies x hp plan+c) side deg =
      2*(Q*l2weS1 x hp plan+l2wePre x hp plan c)+(if side then l2Active x hp plan c else 0)+deg := by
  unfold selectorLowRaggedTarget selectorLowRaggedPrefix
  rw [l2we_sum_period Q c hc.le]
  have : l2Active x hp plan (Q*l2Copies x hp plan+c) = l2Active x hp plan c := by
    rw [l2we_active_mod (Q*l2Copies x hp plan+c),l2we_active_mod c,Nat.mul_comm,Nat.mul_add_mod]
  rw [this]

/-- The ragged size: `width = 2·slabWidth·S`. -/
theorem l2we_packed_eq : l2Packed x hp plan = 2*(slabWidth x hp*l2weS1 x hp plan) := by
  unfold l2Packed selectorLowRaggedPrefix l2Jobs
  have h := l2we_sum_period (x := x) (hp := hp) (plan := plan) (slabWidth x hp) 0 (Nat.zero_le _)
  rw [add_zero] at h
  rw [h]
  simp [l2wePre]

end Target

/-! ## The radix spreads -/

/-- `F a = Σ_s (a/R^s%R)·C·(RC)^s`, recursively. -/
def l2weSpreadA (R C : ℕ) : ℕ → ℕ
  | a => if h : 0 < a ∧ 1 < R then (a%R)*C+R*C*l2weSpreadA R C (a/R) else if 1 < R then 0 else a*C
termination_by a => a
decreasing_by exact Nat.div_lt_self h.1 h.2

/-- `G b = Σ_s (b/C^s%C)·(RC)^s`, recursively. -/
def l2weSpreadB (R C : ℕ) : ℕ → ℕ
  | b => if h : 0 < b ∧ 1 < C then b%C+R*C*l2weSpreadB R C (b/C) else if 1 < C then 0 else b
termination_by b => b
decreasing_by exact Nat.div_lt_self h.1 h.2

theorem l2we_spreadA_eq (R C : ℕ) (hR : 1 < R) (d a : ℕ) (ha : a < R^d) :
    l2weSpreadA R C a = ∑ s ∈ Finset.range d, (a/R^s%R)*C*(R*C)^s := by
  induction d generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst this
    rw [l2weSpreadA]; simp [hR]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one,mul_one]
    have hq : a/R < R^d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at ha; exact ha
    have hs : ∑ s ∈ Finset.range d, a/R^(s+1)%R*C*(R*C)^(s+1) =
        R*C*∑ s ∈ Finset.range d, (a/R)/R^s%R*C*(R*C)^s := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [pow_succ',Nat.div_div_eq_div_mul]; ring
    rw [hs,← ih (a/R) hq]
    rcases Nat.eq_zero_or_pos a with h0|h0
    · subst h0; rw [l2weSpreadA]; simp [hR]
      rw [l2weSpreadA]; simp
    · rw [l2weSpreadA]; simp [h0,hR]; ring

theorem l2we_spreadB_eq (R C : ℕ) (hC : 1 < C) (d b : ℕ) (hb : b < C^d) :
    l2weSpreadB R C b = ∑ s ∈ Finset.range d, (b/C^s%C)*(R*C)^s := by
  induction d generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst this
    rw [l2weSpreadB]; simp [hC]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one,mul_one]
    have hq : b/C < C^d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hb; exact hb
    have hs : ∑ s ∈ Finset.range d, b/C^(s+1)%C*(R*C)^(s+1) =
        R*C*∑ s ∈ Finset.range d, (b/C)/C^s%C*(R*C)^s := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [pow_succ',Nat.div_div_eq_div_mul]; ring
    rw [hs,← ih (b/C) hq]
    rcases Nat.eq_zero_or_pos b with h0|h0
    · subst h0; rw [l2weSpreadB]; simp [hC]
      rw [l2weSpreadB]; simp
    · rw [l2weSpreadB]; simp [h0,hC]; ring

theorem l2we_idx_eq (R C d a b : ℕ) (hR : 1 < R) (hC : 1 < C) (ha : a < R^d) (hb : b < C^d) :
    l2weIdx R C d a b = l2weSpreadA R C a+l2weSpreadB R C b := by
  rw [l2we_spreadA_eq R C hR d a ha,l2we_spreadB_eq R C hC d b hb,l2weIdx,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; ring

/-- The table recursion used by the stage, for `r < R`. -/
theorem l2we_spreadA_step (R C q r : ℕ) (hR : 1 < R) (hr : r < R) :
    l2weSpreadA R C (q*R+r) = r*C+R*C*l2weSpreadA R C q := by
  have hq : (q*R+r)/R = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr]; simp
  have hm : (q*R+r)%R = r := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  rcases Nat.eq_zero_or_pos (q*R+r) with h0|h0
  · have hq0 : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h|h
      · exact h
      · have : 0 < q*R := Nat.mul_pos h (by omega)
        omega
    have hr0 : r = 0 := by omega
    subst hq0 hr0
    have h0 : l2weSpreadA R C 0 = 0 := by rw [l2weSpreadA]; simp [hR]
    simp [h0]
  · rw [l2weSpreadA]; simp [h0,hR,hq,hm]

theorem l2we_spreadB_step (R C q r : ℕ) (hC : 1 < C) (hr : r < C) :
    l2weSpreadB R C (q*C+r) = r+R*C*l2weSpreadB R C q := by
  have hq : (q*C+r)/C = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr]; simp
  have hm : (q*C+r)%C = r := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  rcases Nat.eq_zero_or_pos (q*C+r) with h0|h0
  · have hq0 : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h|h
      · exact h
      · have : 0 < q*C := Nat.mul_pos h (by omega)
        omega
    have hr0 : r = 0 := by omega
    subst hq0 hr0
    have h0 : l2weSpreadB R C 0 = 0 := by rw [l2weSpreadB]; simp [hC]
    simp [h0]
  · rw [l2weSpreadB]; simp [h0,hC,hq,hm]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit: the depth geometry procedure

`l2weGeoBody` (frame `[w, d, out]`, library `[geo, log2]`) writes at `out` the four words
`[l2weSpan d, w-2-log₂(scale^d), l2weRel d, scale^d]` of a job of depth `d` (`l2weRel d` is the
offset of the output trace from the arena start). One loop over the depth keeps the powers
`K^j, L^j, Rt^j, O^j, S^j`, the three trace spaces, the three visit fuels and the output trace
offset (`K = rank`, `L = rows·inner`, `Rt = inner·cols`, `O = rows·cols`, `S = scale`); the tail
adds up the arena fields.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp

noncomputable section

/-! ## The constants of the action -/

private theorem l2we_c_aux (L V K3 w : ℤ) (hL : 1 ≤ L) (hV : 0 ≤ V) (hK : 0 ≤ K3)
    (h : L*(V+1)+K3+3 ≤ w) : V+1 ≤ w := by
  have : V+1 ≤ L*(V+1) := le_mul_of_one_le_left (by linarith) hL
  linarith

def l2weK : ℕ := l2wAction.rank
def l2weL : ℕ := l2wAction.rows*l2wAction.inner
def l2weRt : ℕ := l2wAction.inner*l2wAction.cols
def l2weO : ℕ := l2wAction.rows*l2wAction.cols
def l2weS : ℕ := l2wAction.formula.scale.toNat

/-- The output trace offset from the arena start. -/
def l2weRel (d : ℕ) : ℕ :=
  (l2weArena 0 d).outputWork+selectorTraceOffset (l2wAction.rows*l2wAction.cols) l2wAction.rank d

/-- The loop values after `j` rounds (registers `3 … 14`). -/
def l2weGV (j : ℕ) : List ℤ :=
  [((l2weK^j : ℕ) : ℤ),((l2weL^j : ℕ) : ℤ),((l2weRt^j : ℕ) : ℤ),((l2weO^j : ℕ) : ℤ),
    (selectorTraceSpace l2weK l2weL j : ℤ),(selectorTraceSpace l2weK l2weRt j : ℤ),
    (selectorTraceSpace l2weO l2weK j : ℤ),(SelectorBuildTask.visitFuel l2weK l2weL j : ℤ),
    (SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ),(SelectorBuildTask.visitFuel l2weO l2weK j : ℤ),
    ((l2weS^j : ℕ) : ℤ),(selectorTraceOffset l2weO l2weK j : ℤ)]

/-! ## The program -/

def l2weGeoRound : Stmt :=
  .set 14 (k l2weK *' v 9) ;;
  .set 3 (v 3 *' k l2weK) ;;
  .set 4 (v 4 *' k l2weL) ;;
  .set 5 (v 5 *' k l2weRt) ;;
  .set 6 (v 6 *' k l2weO) ;;
  .set 7 (k l2weL *' v 7 +' v 3) ;;
  .set 8 (k l2weRt *' v 8 +' v 3) ;;
  .set 9 (k l2weK *' v 9 +' v 6) ;;
  .set 10 (k l2weL *' (v 10 +' k 1) +' v 3 +' k 3) ;;
  .set 11 (k l2weRt *' (v 11 +' k 1) +' v 3 +' k 3) ;;
  .set 12 (k l2weK *' (v 12 +' k 1) +' v 6 +' k 3) ;;
  .set 13 (v 13 *' k l2weS)

/-- The reserve factors `6·(1+2b)`. -/
def l2weG1 : ℕ := 6*(1+2*l2weL)
def l2weG2 : ℕ := 6*(1+2*l2weRt)
def l2weG3 : ℕ := 6*(1+2*l2weK)

/-- The constant part of `outputWork` (arena at `0`): coefficients and metadata. -/
def l2weC0 : ℕ := 2+l2weK*l2weL+l2weK*l2weRt+l2weO*l2weK+51

/-- The constant part of the end: `6` records, the widths, and `1` for the span. -/
def l2weC1 : ℕ := 6+(l2weL+l2weRt+l2weO+l2weK)+1

def l2weGeoBody (pLog : ℕ) : Stmt :=
  .set 3 (k 1) ;; .set 4 (k 1) ;; .set 5 (k 1) ;; .set 6 (k 1) ;;
  .set 7 (k 1) ;; .set 8 (k 1) ;; .set 9 (k 1) ;;
  .set 10 (k 1) ;; .set 11 (k 1) ;; .set 12 (k 1) ;;
  .set 13 (k 1) ;; .set 14 (k 0) ;;
  Stmt.for 15 (v 1) l2weGeoRound ;;
  .set 16 (k l2weC0 +' v 4 +' v 5 +' v 7 +' v 8 +' v 3) ;;
  .set 17 (v 16 +' v 9 +' k 15 *' v 1 +' k l2weC1 +' k l2weG1 *' v 10 +'
    k l2weG2 *' v 11 +' k l2weG3 *' v 12) ;;
  .call pLog [v 13] 18 ;;
  .store (v 2) (v 17) ;;
  .store (v 2 +' k 1) (v 0 -' k 2 -' v 18) ;;
  .store (v 2 +' k 2) (v 16 +' v 14) ;;
  .store (v 2 +' k 3) (v 13) ;;
  .set 0 (k 0)

def l2weGeoTime (d : ℕ) : ℕ := 120*d+log2Time (l2weDiv d)+200

/-! ## The arithmetic -/

theorem l2we_K_pos : 1 ≤ l2weK := by
  obtain ⟨t,-,h1,h2,-,-,h5,-,-⟩ := l2wAction_spec
  have : 1 ≤ l2wAction.rows*l2wAction.inner := by
    rw [h1,h2]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact this.trans h5

theorem l2we_pos : 1 ≤ l2weL ∧ 1 ≤ l2weRt ∧ 1 ≤ l2weO ∧ 1 ≤ l2weS := by
  obtain ⟨t,-,h1,h2,h3,-⟩ := l2wAction_spec
  have hs := l2wAction.formula.scale_pos
  refine ⟨?_,?_,?_,?_⟩
  · unfold l2weL; rw [h1,h2]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weRt; rw [h2,h3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weO; rw [h1,h3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weS; omega

theorem l2we_ts_mono (a b : ℕ) (hb : 1 ≤ b) : Monotone (selectorTraceSpace a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [selectorTraceSpace]
  exact (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _)

theorem l2we_vf_mono (a b : ℕ) (hb : 1 ≤ b) : Monotone (SelectorBuildTask.visitFuel a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [SelectorBuildTask.visitFuel]
  have := Nat.le_mul_of_pos_left (SelectorBuildTask.visitFuel a b n+1) hb
  omega

theorem l2we_pow_le_ts (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceSpace]
  | succ n => rw [selectorTraceSpace]; omega

/-- The end of the arena at `0`, written out. -/
theorem l2we_span_eq (d : ℕ) :
    l2weSpan d = l2weC0+l2weL^d+l2weRt^d+selectorTraceSpace l2weK l2weL d+
      selectorTraceSpace l2weK l2weRt d+l2weK^d+selectorTraceSpace l2weO l2weK d+15*d+l2weC1+
      6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL d+
      6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt d+
      6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK d := by
  simp only [l2weSpan,l2weArena,SelectorTileArena.endAddress,SelectorTileArena.records,
    SelectorTileArena.stack,SelectorTileArena.offset,SelectorTileArena.space,
    SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
    SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
    SelectorTileArena.leftInput,SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,
    SelectorTileArena.reserve,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth,l2weC0,l2weC1,l2weK,l2weL,l2weRt,l2weO]
  ring

theorem l2we_rel_eq (d : ℕ) :
    l2weRel d = l2weC0+l2weL^d+l2weRt^d+selectorTraceSpace l2weK l2weL d+
      selectorTraceSpace l2weK l2weRt d+l2weK^d+selectorTraceOffset l2weO l2weK d := by
  simp only [l2weRel,l2weArena,SelectorTileArena.outputWork,SelectorTileArena.products,
    SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
    SelectorTileArena.leftInput,SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth,l2weC0,l2weK,l2weL,l2weRt,l2weO]
  try ring

/-- Every loop value after `j ≤ d` rounds, and every intermediate of a round, is at most the
span. -/
theorem l2we_vals_le {j d : ℕ} (hj : j ≤ d) :
    l2weK^j ≤ l2weSpan d ∧ l2weL^j ≤ l2weSpan d ∧ l2weRt^j ≤ l2weSpan d ∧ l2weO^j ≤ l2weSpan d ∧
    selectorTraceSpace l2weK l2weL j ≤ l2weSpan d ∧
    selectorTraceSpace l2weK l2weRt j ≤ l2weSpan d ∧
    selectorTraceSpace l2weO l2weK j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weK l2weL j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weK l2weRt j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weO l2weK j ≤ l2weSpan d := by
  obtain ⟨hL,hR,hO,-⟩ := l2we_pos
  have hK := l2we_K_pos
  have e := l2we_span_eq d
  have p1 : l2weK^j ≤ l2weK^d := Nat.pow_le_pow_right hK hj
  have p2 : l2weL^j ≤ l2weL^d := Nat.pow_le_pow_right hL hj
  have p3 : l2weRt^j ≤ l2weRt^d := Nat.pow_le_pow_right hR hj
  have p4 : l2weO^j ≤ l2weO^d := Nat.pow_le_pow_right hO hj
  have t1 := l2we_ts_mono l2weK l2weL hL hj
  have t2 := l2we_ts_mono l2weK l2weRt hR hj
  have t3 := l2we_ts_mono l2weO l2weK hK hj
  have f1 := l2we_vf_mono l2weK l2weL hL hj
  have f2 := l2we_vf_mono l2weK l2weRt hR hj
  have f3 := l2we_vf_mono l2weO l2weK hK hj
  have o3 := l2we_pow_le_ts l2weO l2weK d
  have g1 : SelectorBuildTask.visitFuel l2weK l2weL d ≤
      6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL d := Nat.le_mul_of_pos_left _ (by omega)
  have g2 : SelectorBuildTask.visitFuel l2weK l2weRt d ≤
      6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt d := Nat.le_mul_of_pos_left _ (by omega)
  have g3 : SelectorBuildTask.visitFuel l2weO l2weK d ≤
      6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK d := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


/-! ## One round -/

set_option maxHeartbeats 4000000 in
theorem l2weGeoRound_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a0 a1 a2 j x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℤ)
    (K L R O S : ℤ) (hK : K = l2weK) (hL : L = l2weL) (hR : R = l2weRt) (hO : O = l2weO)
    (hS : S = l2weS)
    (cK : K ≤ lim.word) (cL : L ≤ lim.word) (cR : R ≤ lim.word) (cO : O ≤ lim.word)
    (cS : S ≤ lim.word) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6)
    (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) (h10 : 0 ≤ x10) (h11 : 0 ≤ x11) (h12 : 0 ≤ x12)
    (h13 : 0 ≤ x13) (nK : 0 ≤ K) (nL : 0 ≤ L) (nR : 0 ≤ R) (nO : 0 ≤ O) (nS : 0 ≤ S)
    (b14 : K*x9 ≤ lim.word) (b3 : x3*K ≤ lim.word) (b4 : x4*L ≤ lim.word) (b5 : x5*R ≤ lim.word)
    (b6 : x6*O ≤ lim.word) (b7 : L*x7+x3*K ≤ lim.word) (b8 : R*x8+x3*K ≤ lim.word)
    (b9 : K*x9+x6*O ≤ lim.word) (b10 : L*(x10+1)+x3*K+3 ≤ lim.word)
    (b11 : R*(x11+1)+x3*K+3 ≤ lim.word) (b12 : K*(x12+1)+x6*O+3 ≤ lim.word)
    (c10 : x10+1 ≤ lim.word) (c11 : x11+1 ≤ lim.word) (c12 : x12+1 ≤ lim.word)
    (b13 : x13*S ≤ lim.word) (n3 : 0 ≤ x3*K) (n6 : 0 ≤ x6*O) (n7 : 0 ≤ L*x7) (n8 : 0 ≤ R*x8)
    (n9 : 0 ≤ K*x9) (n10 : 0 ≤ L*(x10+1)) (n11 : 0 ≤ R*(x11+1)) (n12 : 0 ≤ K*(x12+1))
    (n4 : 0 ≤ x4*L) (n5 : 0 ≤ x5*R) (n13 : 0 ≤ x13*S) (hw3 : 3 ≤ lim.word) :
    Ends lim P d l2weGeoRound ⟨frame [a0,a1,a2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,j],μ⟩ 72
      fun σ' => σ' = ⟨frame [a0,a1,a2,x3*K,x4*L,x5*R,x6*O,L*x7+x3*K,R*x8+x3*K,K*x9+x6*O,
        L*(x10+1)+x3*K+3,R*(x11+1)+x3*K+3,K*(x12+1)+x6*O+3,x13*S,K*x9,j],μ⟩ := by
  subst hK hL hR hO hS
  unfold l2weGeoRound
  light_set ((l2weK : ℤ)*x9)
  light_set (x3*(l2weK : ℤ))
  light_set (x4*(l2weL : ℤ))
  light_set (x5*(l2weRt : ℤ))
  light_set (x6*(l2weO : ℤ))
  light_set ((l2weL : ℤ)*x7+x3*l2weK)
  light_set ((l2weRt : ℤ)*x8+x3*l2weK)
  light_set ((l2weK : ℤ)*x9+x6*l2weO)
  light_set ((l2weL : ℤ)*(x10+1)+x3*l2weK+3)
  light_set ((l2weRt : ℤ)*(x11+1)+x3*l2weK+3)
  light_set ((l2weK : ℤ)*(x12+1)+x6*l2weO+3)
  light_set (x13*(l2weS : ℤ))
  simp [setLocal]


/-! ## The procedure -/

/-- The state before round `j`. -/
def l2weGeoState (w n out : ℕ) (μ : ℕ → ℤ) (j : ℕ) : State :=
  ⟨frame [(w : ℤ),(n : ℤ),(out : ℤ),((l2weK^j : ℕ) : ℤ),((l2weL^j : ℕ) : ℤ),((l2weRt^j : ℕ) : ℤ),
    ((l2weO^j : ℕ) : ℤ),(selectorTraceSpace l2weK l2weL j : ℤ),
    (selectorTraceSpace l2weK l2weRt j : ℤ),(selectorTraceSpace l2weO l2weK j : ℤ),
    (SelectorBuildTask.visitFuel l2weK l2weL j : ℤ),(SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ),
    (SelectorBuildTask.visitFuel l2weO l2weK j : ℤ),((l2weS^j : ℕ) : ℤ),
    (selectorTraceOffset l2weO l2weK j : ℤ),(j : ℤ)],μ⟩

set_option maxHeartbeats 8000000 in
theorem l2weGeo_meets {lim : Limits} {P : Program} {d entry pLog w n out : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (l2weGeoBody pLog)) (hLog : P[pLog]? = some log2Body)
    (hW : ((w+2*l2weDiv n+2*l2weSpan n+4 : ℕ) : ℤ) ≤ lim.word)
    (hDst : out+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P entry d [(w : ℤ),(n : ℤ),(out : ℤ)] μ (l2weGeoTime n) fun _ μ' =>
      μ' out = (l2weSpan n : ℤ) ∧ μ' (out+1) = (w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ) ∧
      μ' (out+2) = (l2weRel n : ℤ) ∧ μ' (out+3) = (l2weDiv n : ℤ) ∧ SameOutside μ μ' out 4 := by
  apply Meets.of_body hentry
  obtain ⟨pL,pR,pO,pS⟩ := l2we_pos
  have pK := l2we_K_pos
  have eSp := l2we_span_eq n
  have hspan : (l2weSpan n : ℤ) ≤ lim.word := by push_cast at hW; omega
  have hdiv : (l2weDiv n : ℤ) ≤ lim.word := by push_cast at hW; omega
  have hw' : (w : ℤ) ≤ lim.word := by push_cast at hW; omega
  have nS : n ≤ l2weSpan n := by omega
  have cK : l2weK ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cL : l2weL ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cR : l2weRt ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cO : l2weO ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have toZ {a : ℕ} (h : a ≤ l2weSpan n) : (a : ℤ) ≤ lim.word :=
    (by exact_mod_cast h : (a : ℤ) ≤ l2weSpan n).trans hspan
  unfold l2weGeoBody l2weGeoTime
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 0
  refine Ends.pieceThen (T₁ := n*(1+72+7)+1+5)
    (Ends.for (Q := fun σ => σ = l2weGeoState w n out μ n) (fun j σ => σ = l2weGeoState w n out μ j)
      n 72 ?_ ?_ ?_ ?_ (toZ nS) le_rfl) ?_ (by light_time)
  · simp [l2weGeoState,update_frame_setLocal,setLocal,selectorTraceSpace,
      SelectorBuildTask.visitFuel,selectorTraceOffset]
  · intro j σ hj _ h
    subst h
    have hj1 : j+1 ≤ n := hj
    obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := l2we_vals_le hj1
    have cS : l2weS ≤ l2weDiv n := by
      unfold l2weDiv
      calc l2weS = l2weS^1 := (pow_one _).symm
        _ ≤ l2weS^n := Nat.pow_le_pow_right pS (by omega)
    have dS : l2weS^(j+1) ≤ l2weDiv n := Nat.pow_le_pow_right pS hj1
    have hcS : (l2weS : ℤ) ≤ lim.word := (by exact_mod_cast cS : (l2weS : ℤ) ≤ l2weDiv n).trans hdiv
    have hdS : ((l2weS^j : ℕ) : ℤ)*l2weS ≤ lim.word :=
      (by rw [← Nat.cast_mul,← pow_succ]; exact_mod_cast dS : ((l2weS^j : ℕ) : ℤ)*l2weS ≤ l2weDiv n).trans hdiv
    have z1 {a b : ℕ} (h : a*b ≤ l2weSpan n) : ((a : ℤ)*(b : ℤ)) ≤ lim.word := by
      rw [← Nat.cast_mul]; exact toZ h
    have tsS (a b m : ℕ) : selectorTraceSpace a b (m+1) = b*selectorTraceSpace a b m+a^(m+1) := rfl
    have vfS (a b m : ℕ) : SelectorBuildTask.visitFuel a b (m+1) =
        b*(SelectorBuildTask.visitFuel a b m+1)+a^(m+1)+3 := rfl
    have b14 : (l2weK : ℤ)*(selectorTraceSpace l2weO l2weK j : ℤ) ≤ lim.word :=
      z1 (by have := tsS l2weO l2weK j; omega)
    have b3 : ((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := z1 (by rw [← pow_succ]; exact v1)
    have b4 : ((l2weL^j : ℕ) : ℤ)*l2weL ≤ lim.word := z1 (by rw [← pow_succ]; exact v2)
    have b5 : ((l2weRt^j : ℕ) : ℤ)*l2weRt ≤ lim.word := z1 (by rw [← pow_succ]; exact v3)
    have b6 : ((l2weO^j : ℕ) : ℤ)*l2weO ≤ lim.word := z1 (by rw [← pow_succ]; exact v4)
    have e3 : ((l2weK^j : ℕ) : ℤ)*l2weK = ((l2weK^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have e6 : ((l2weO^j : ℕ) : ℤ)*l2weO = ((l2weO^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have b7 : (l2weL : ℤ)*(selectorTraceSpace l2weK l2weL j : ℤ)+((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := by
      rw [e3]; have := toZ v5; rw [tsS] at this; push_cast at this ⊢; exact this
    have b8 : (l2weRt : ℤ)*(selectorTraceSpace l2weK l2weRt j : ℤ)+((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := by
      rw [e3]; have := toZ v6; rw [tsS] at this; push_cast at this ⊢; exact this
    have b9 : (l2weK : ℤ)*(selectorTraceSpace l2weO l2weK j : ℤ)+((l2weO^j : ℕ) : ℤ)*l2weO ≤ lim.word := by
      rw [e6]; have := toZ v7; rw [tsS] at this; push_cast at this ⊢; exact this
    have b10 : (l2weL : ℤ)*((SelectorBuildTask.visitFuel l2weK l2weL j : ℤ)+1)+((l2weK^j : ℕ) : ℤ)*l2weK+3 ≤
        lim.word := by
      rw [e3]; have := toZ v8; rw [vfS] at this; push_cast at this ⊢; exact this
    have b11 : (l2weRt : ℤ)*((SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ)+1)+((l2weK^j : ℕ) : ℤ)*l2weK+3 ≤
        lim.word := by
      rw [e3]; have := toZ v9; rw [vfS] at this; push_cast at this ⊢; exact this
    have b12 : (l2weK : ℤ)*((SelectorBuildTask.visitFuel l2weO l2weK j : ℤ)+1)+((l2weO^j : ℕ) : ℤ)*l2weO+3 ≤
        lim.word := by
      rw [e6]; have := toZ v10; rw [vfS] at this; push_cast at this ⊢; exact this
    have m10 := l2we_vf_mono l2weK l2weL pL (Nat.le_succ j)
    have m11 := l2we_vf_mono l2weK l2weRt pR (Nat.le_succ j)
    have m12 := l2we_vf_mono l2weO l2weK pK (Nat.le_succ j)
    have c10 : (SelectorBuildTask.visitFuel l2weK l2weL j : ℤ)+1 ≤ lim.word := by
      have := toZ v8; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pL) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    have c11 : (SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ)+1 ≤ lim.word := by
      have := toZ v9; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pR) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    have c12 : (SelectorBuildTask.visitFuel l2weO l2weK j : ℤ)+1 ≤ lim.word := by
      have := toZ v10; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pK) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    refine (l2weGeoRound_ends (lim := lim) (P := P) (d := d) (μ := μ) (w : ℤ) (n : ℤ) (out : ℤ) (j : ℤ)
      _ _ _ _ _ _ _ _ _ _ _ _ (l2weK : ℤ) (l2weL : ℤ) (l2weRt : ℤ) (l2weO : ℤ) (l2weS : ℤ) rfl rfl rfl
      rfl rfl (toZ cK) (toZ cL) (toZ cR) (toZ cO) hcS (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) b14 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
      c10 c11 c12 hdS (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by omega)).mono le_rfl ?_
    intro σ' h
    subst h
    refine ⟨by simp,?_⟩
    simp only [l2weGeoState,update_frame_setLocal,setLocal]
    congr 1
  · intro σ _ h; exact h
  · intro j σ _ _ h; subst h; light_side [l2weGeoState]
  intro σ h
  subst h
  have eRel := l2we_rel_eq n
  have hRel : l2weRel n ≤ l2weSpan n := by
    have := l2we_pow_le_ts l2weO l2weK n
    have : selectorTraceOffset l2weO l2weK n ≤ selectorTraceSpace l2weO l2weK n := by
      cases n with
      | zero => simp [selectorTraceOffset]
      | succ m => simp only [selectorTraceOffset,selectorTraceSpace]; omega
    omega
  have hRZ := toZ hRel
  have hDiv : l2weS^n = l2weDiv n := rfl
  have hlog : Nat.log 2 (l2weDiv n) ≤ l2weDiv n := (Nat.log_lt_self 2 (by unfold l2weDiv; positivity)).le
  unfold l2weGeoState
  have hC0 : (l2weC0 : ℤ) ≤ lim.word := toZ (by omega)
  have hC1 : (l2weC1 : ℤ) ≤ lim.word := toZ (by omega)
  have f1 : 1 ≤ SelectorBuildTask.visitFuel l2weK l2weL n := by
    have := l2we_vf_mono l2weK l2weL pL (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have f2 : 1 ≤ SelectorBuildTask.visitFuel l2weK l2weRt n := by
    have := l2we_vf_mono l2weK l2weRt pR (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have f3 : 1 ≤ SelectorBuildTask.visitFuel l2weO l2weK n := by
    have := l2we_vf_mono l2weO l2weK pK (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have g1 : 6*(1+2*l2weL) ≤ 6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL n :=
    Nat.le_mul_of_pos_right _ f1
  have g2 : 6*(1+2*l2weRt) ≤ 6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt n :=
    Nat.le_mul_of_pos_right _ f2
  have g3 : 6*(1+2*l2weK) ≤ 6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK n :=
    Nat.le_mul_of_pos_right _ f3
  have hg1 : (l2weG1 : ℤ) ≤ lim.word := toZ (by unfold l2weG1; omega)
  have hg2 : (l2weG2 : ℤ) ≤ lim.word := toZ (by unfold l2weG2; omega)
  have hg3 : (l2weG3 : ℤ) ≤ lim.word := toZ (by unfold l2weG3; omega)
  have eSpZ : (l2weSpan n : ℤ) = (l2weC0 : ℤ)+((l2weL^n : ℕ) : ℤ)+((l2weRt^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weK l2weL n : ℤ)+(selectorTraceSpace l2weK l2weRt n : ℤ)+((l2weK^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weO l2weK n : ℤ)+15*(n : ℤ)+(l2weC1 : ℤ)+
      (l2weG1 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weL n : ℤ)+
      (l2weG2 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weRt n : ℤ)+
      (l2weG3 : ℤ)*(SelectorBuildTask.visitFuel l2weO l2weK n : ℤ) := by
    rw [eSp]; unfold l2weG1 l2weG2 l2weG3; push_cast; ring
  have eRelZ : (l2weRel n : ℤ) = (l2weC0 : ℤ)+((l2weL^n : ℕ) : ℤ)+((l2weRt^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weK l2weL n : ℤ)+(selectorTraceSpace l2weK l2weRt n : ℤ)+((l2weK^n : ℕ) : ℤ)+
      (selectorTraceOffset l2weO l2weK n : ℤ) := by
    rw [eRel]; push_cast; ring
  have q1 : 0 ≤ (l2weG1 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weL n : ℤ) := by positivity
  have q2 : 0 ≤ (l2weG2 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weRt n : ℤ) := by positivity
  have q3 : 0 ≤ (l2weG3 : ℤ)*(SelectorBuildTask.visitFuel l2weO l2weK n : ℤ) := by positivity
  push_cast at eSpZ eRelZ
  have z1 : (0 : ℤ) ≤ (l2weL : ℤ)^n := by positivity
  have z2 : (0 : ℤ) ≤ (l2weRt : ℤ)^n := by positivity
  have z3 : (0 : ℤ) ≤ (l2weK : ℤ)^n := by positivity
  have z4 : (0 : ℤ) ≤ (l2weS : ℤ)^n := by positivity
  have z5 : (0 : ℤ) ≤ (l2weO : ℤ)^n := by positivity
  have hDivZ : ((l2weDiv n : ℕ) : ℤ) = (l2weS : ℤ)^n := by rw [← hDiv]; push_cast; rfl
  light_set ((l2weRel n : ℤ)-(selectorTraceOffset l2weO l2weK n : ℤ)) using eRelZ
  light_set (l2weSpan n : ℤ) using eSpZ,eRelZ
  light_call (log2_meets (d := d+1) (x := l2weS^n) hLog μ (by rw [hDiv]; push_cast at hW ⊢; omega))
    using hDiv with r μ' ⟨rfl,rfl⟩
  light_store out (l2weSpan n : ℤ) using hDiv
  light_store (out+1) ((w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ)) using hDiv
  light_store (out+2) (l2weRel n : ℤ) using hDiv
  light_store (out+3) (l2weDiv n : ℤ) using hDiv
  light_set 0 using hDiv
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Function.update_of_ne (show out ≠ out+1 by omega),Function.update_of_ne (show out ≠ out+2 by omega),
      Function.update_of_ne (show out ≠ out+3 by omega)]
  · simp [Function.update_of_ne (show out+1 ≠ out+2 by omega),Function.update_of_ne (show out+1 ≠ out+3 by omega)]
  · simp [Function.update_of_ne (show out+2 ≠ out+3 by omega)]
  · simp
  · intro z hz
    unfold Outside at hz
    simp [show z ≠ out by omega,show z ≠ out+1 by omega,show z ≠ out+2 by omega,show z ≠ out+3 by omega]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the per-job list writer

`l2wejBody` (frame `[req, off, ob, rp, nr, cp, nc, run, side, nn, runs, S, lengths, pre]`) writes
the request and offset lists of one job (`R = rows`, `C = cols`, `RC = R·C`):

```
off[0] := ob ; (q, r) := (0, 1)
for g < nc-1: off[g+1] := ob+r+RC·(off[q]-ob) ; odometer_C(q, r)            -- row 0: ob+G b
(q, r) := (0, 1)
for f < nr-1: fa := r·C+RC·(off[q·nc]-ob) ; an := (f+1)·nc                  -- fa = F (f+1)
  for b < nc: off[an+b] := fa+off[b] ; odometer_R(q, r)
for a < nr: row := M(rp+a) ; an := a·nc
  for b < nc: t := cp+3b ; c1 := M(t+1)
    req[an+b] := 2·((((M t)·nn+row)·runs+run)·S+pre[c1])+side·lengths[c1]+M(t+2)
```
No division: `F (qR+r) = r·C+RC·F q` and `G (qC+r) = r+RC·G q` (`l2we_spreadA_step`), and
`F q = off[q·nc]-ob`, `G q = off[q]-ob` were written before (`q < g+1`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2weRw : ℕ := l2wAction.rows
def l2weCl : ℕ := l2wAction.cols

theorem l2we_RC : 2 ≤ l2weRw ∧ 2 ≤ l2weCl ∧ l2weO = l2weRw*l2weCl := by
  obtain ⟨t,ht,h1,-,h3,-⟩ := l2wAction_spec
  refine ⟨?_,?_,rfl⟩
  · show 2 ≤ l2wAction.rows
    rw [h1]
    calc 2 ≤ 2^11 := by norm_num
      _ ≤ (2^11)^t := Nat.le_self_pow (by omega) _
  · show 2 ≤ l2wAction.cols
    rw [h3]
    calc 2 ≤ 2^110 := by norm_num
      _ ≤ (2^110)^t := Nat.le_self_pow (by omega) _

theorem l2we_spreadA_zero (R C : ℕ) (hR : 1 < R) : l2weSpreadA R C 0 = 0 := by
  rw [l2weSpreadA]; simp [hR]

theorem l2we_spreadB_zero (R C : ℕ) (hC : 1 < C) : l2weSpreadB R C 0 = 0 := by
  rw [l2weSpreadB]; simp [hC]

theorem l2we_odo (C n : ℕ) (hC : 0 < C) :
    (n%C+1 = C → (n+1)%C = 0 ∧ (n+1)/C = n/C+1) ∧
    (n%C+1 ≠ C → (n+1)%C = n%C+1 ∧ (n+1)/C = n/C) := by
  have h1 := Nat.div_add_mod n C
  have h2 := Nat.mod_lt n hC
  constructor
  · intro h
    have := (Nat.div_mod_unique hC (a := n+1) (d := n/C+1) (c := 0)).mpr
      ⟨by rw [Nat.mul_add,Nat.mul_one]; omega,hC⟩
    exact ⟨this.2,this.1⟩
  · intro h
    have := (Nat.div_mod_unique hC (a := n+1) (d := n/C) (c := n%C+1)).mpr ⟨by omega,by omega⟩
    exact ⟨this.2,this.1⟩

theorem l2we_dm (a b n : ℕ) (hb : b < n) : (a*n+b)/n = a ∧ (a*n+b)%n = b := by
  have hn : 0 < n := by omega
  have := (Nat.div_mod_unique hn (a := a*n+b) (d := a) (c := b)).mpr ⟨by ring,hb⟩
  exact this

/-! ## Code -/

/-- The odometer of radix `Rad` on `(q, r) = (v 14, v 15)`. -/
def l2wejOdo (Rad : ℕ) : Stmt :=
  .set 15 (v 15 +' k 1) ;; .ite (v 15 =' k Rad) (.set 15 (k 0) ;; .set 14 (v 14 +' k 1)) .skip

def l2wejG : Stmt :=
  .store (v 1 +' v 16 +' k 1) (v 2 +' v 15 +' k l2weO *' (M (v 1 +' v 14) -' v 2)) ;; l2wejOdo l2weCl

def l2wejFIn : Stmt := .store (v 1 +' v 19 +' v 20) (v 18 +' M (v 1 +' v 20))

def l2wejF : Stmt :=
  .set 18 (v 15 *' k l2weCl +' k l2weO *' (M (v 1 +' v 14 *' v 6) -' v 2)) ;;
  .set 19 ((v 17 +' k 1) *' v 6) ;;
  Stmt.for 20 (v 6) l2wejFIn ;;
  l2wejOdo l2weRw

def l2wejREntry : Stmt :=
  .set 23 (v 5 +' k 3 *' v 20) ;;
  .set 24 (M (v 23 +' k 1)) ;;
  .store (v 0 +' v 19 +' v 20)
    (k 2 *' ((((M (v 23) *' v 9 +' v 22) *' v 10 +' v 7) *' v 11) +' M (v 13 +' v 24)) +'
      v 8 *' M (v 12 +' v 24) +' M (v 23 +' k 2))

def l2wejRRow : Stmt :=
  .set 22 (M (v 3 +' v 21)) ;; .set 19 (v 21 *' v 6) ;; Stmt.for 20 (v 6) l2wejREntry

def l2wejBody : Stmt :=
  .store (v 1) (v 2) ;; .set 14 (k 0) ;; .set 15 (k 1) ;; Stmt.for 16 (v 6 -' k 1) l2wejG ;;
  .set 14 (k 0) ;; .set 15 (k 1) ;; Stmt.for 17 (v 4 -' k 1) l2wejF ;;
  Stmt.for 21 (v 4) l2wejRRow ;; .set 0 (k 0)

def l2wejTime (nr nc : ℕ) : ℕ := 100*(nr*nc)+120*nr+60*nc+100

/-! ## The configuration -/

structure L2wejCfg where
  req : ℕ
  off : ℕ
  ob : ℕ
  rp : ℕ
  nr : ℕ
  cp : ℕ
  nc : ℕ
  run : ℕ
  side : ℕ
  nn : ℕ
  runs : ℕ
  S : ℕ
  lengths : ℕ
  pre : ℕ
  rowv : ℕ → ℕ
  c0 : ℕ → ℕ
  c1 : ℕ → ℕ
  c2 : ℕ → ℕ
  preV : ℕ → ℕ
  act : ℕ → ℕ

namespace L2wejCfg

variable (c : L2wejCfg)

def vals : List ℤ :=
  [(c.req : ℤ),(c.off : ℤ),(c.ob : ℤ),(c.rp : ℤ),(c.nr : ℤ),(c.cp : ℤ),(c.nc : ℤ),(c.run : ℤ),
    (c.side : ℤ),(c.nn : ℤ),(c.runs : ℤ),(c.S : ℤ),(c.lengths : ℤ),(c.pre : ℤ)]

def Regs (σ : State) : Prop :=
  σ.loc 0 = c.req ∧ σ.loc 1 = c.off ∧ σ.loc 2 = c.ob ∧ σ.loc 3 = c.rp ∧ σ.loc 4 = c.nr ∧
  σ.loc 5 = c.cp ∧ σ.loc 6 = c.nc ∧ σ.loc 7 = c.run ∧ σ.loc 8 = c.side ∧ σ.loc 9 = c.nn ∧
  σ.loc 10 = c.runs ∧ σ.loc 11 = c.S ∧ σ.loc 12 = c.lengths ∧ σ.loc 13 = c.pre

theorem Regs.of {c : L2wejCfg} {σ σ' : State} (h : c.Regs σ) (hl : ∀ y < 14, σ'.loc y = σ.loc y) :
    c.Regs σ' := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  exact ⟨by rw [hl 0 (by omega)]; exact h0,by rw [hl 1 (by omega)]; exact h1,
    by rw [hl 2 (by omega)]; exact h2,by rw [hl 3 (by omega)]; exact h3,
    by rw [hl 4 (by omega)]; exact h4,by rw [hl 5 (by omega)]; exact h5,
    by rw [hl 6 (by omega)]; exact h6,by rw [hl 7 (by omega)]; exact h7,
    by rw [hl 8 (by omega)]; exact h8,by rw [hl 9 (by omega)]; exact h9,
    by rw [hl 10 (by omega)]; exact h10,by rw [hl 11 (by omega)]; exact h11,
    by rw [hl 12 (by omega)]; exact h12,by rw [hl 13 (by omega)]; exact h13⟩

theorem Regs.upd {c : L2wejCfg} {σ : State} (h : c.Regs σ) {y : ℕ} (hy : 14 ≤ y) (z : ℤ) :
    c.Regs { σ with loc := Function.update σ.loc y z } :=
  h.of fun i hi => by simp only [Function.update_apply]; rw [if_neg (show ¬ i = y by omega)]

theorem regs_frame : c.Regs ⟨frame c.vals,μ⟩ := by
  simp [Regs,vals,frame]

def offV (a b : ℕ) : ℕ := c.ob+l2weSpreadA l2weRw l2weCl a+l2weSpreadB l2weRw l2weCl b

def Q (a b : ℕ) : ℕ := (c.c0 b*c.nn+c.rowv a)*c.runs+c.run

def reqV (a b : ℕ) : ℕ := 2*(c.Q a b*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b

def memO (μ : ℕ → ℤ) (n z : ℕ) : ℤ :=
  if c.off ≤ z ∧ z < c.off+n then (c.offV ((z-c.off)/c.nc) ((z-c.off)%c.nc) : ℤ) else μ z

def memR (μ : ℕ → ℤ) (n z : ℕ) : ℤ :=
  if c.req ≤ z ∧ z < c.req+n then (c.reqV ((z-c.req)/c.nc) ((z-c.req)%c.nc) : ℤ)
  else c.memO μ (c.nr*c.nc) z

theorem memO_at (μ : ℕ → ℤ) {n t : ℕ} (ht : t < n) :
    c.memO μ n (c.off+t) = (c.offV (t/c.nc) (t%c.nc) : ℤ) := by
  simp [memO,ht]

theorem memO_succ (μ : ℕ → ℤ) (n : ℕ) :
    Function.update (c.memO μ n) (c.off+n) (c.offV (n/c.nc) (n%c.nc) : ℤ) = c.memO μ (n+1) := by
  funext z
  by_cases h : z = c.off+n
  · subst h; simp [memO]
  · rw [Function.update_of_ne h]
    unfold memO
    split_ifs <;> first | rfl | omega

theorem memR_at (μ : ℕ → ℤ) {n t : ℕ} (ht : t < n) :
    c.memR μ n (c.req+t) = (c.reqV (t/c.nc) (t%c.nc) : ℤ) := by
  simp [memR,ht]

theorem memR_succ (μ : ℕ → ℤ) (n : ℕ) :
    Function.update (c.memR μ n) (c.req+n) (c.reqV (n/c.nc) (n%c.nc) : ℤ) = c.memR μ (n+1) := by
  funext z
  by_cases h : z = c.req+n
  · subst h; simp [memR]
  · rw [Function.update_of_ne h]
    unfold memR
    split_ifs <;> first | rfl | omega

theorem memR_zero (μ : ℕ → ℤ) : c.memR μ 0 = c.memO μ (c.nr*c.nc) := by
  funext z; simp [memR]

theorem memO_zero (μ : ℕ → ℤ) : c.memO μ 0 = μ := by
  funext z; simp [memO]

structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  nr0 : 0 < c.nr
  nc0 : 0 < c.nc
  runs1 : 1 ≤ c.runs
  sw : (lim.space : ℤ) ≤ lim.word
  wO : (l2weO : ℤ) ≤ lim.word
  wOff : ∀ a < c.nr, ∀ b < c.nc, (c.offV a b : ℤ) ≤ lim.word
  wQ : ∀ a < c.nr, ∀ b < c.nc, (c.Q a b : ℤ) ≤ lim.word
  wReq : ∀ a < c.nr, ∀ b < c.nc, (c.reqV a b : ℤ) ≤ lim.word
  spReq : c.req+c.nr*c.nc ≤ lim.space
  spOff : c.off+c.nr*c.nc ≤ lim.space
  rows : ∀ a < c.nr, μ (c.rp+a) = c.rowv a ∧ ((c.rp+a : ℕ) : ℤ) ∈ live ∧ c.rp+a < c.req ∧
    c.rp+a < c.off
  cols : ∀ b < c.nc, μ (c.cp+3*b) = c.c0 b ∧ μ (c.cp+3*b+1) = c.c1 b ∧ μ (c.cp+3*b+2) = c.c2 b ∧
    ((c.cp+3*b : ℕ) : ℤ) ∈ live ∧ ((c.cp+3*b+1 : ℕ) : ℤ) ∈ live ∧ ((c.cp+3*b+2 : ℕ) : ℤ) ∈ live ∧
    c.cp+3*b+2 < c.req ∧ c.cp+3*b+2 < c.off
  pres : ∀ b < c.nc, μ (c.pre+c.c1 b) = c.preV (c.c1 b) ∧ μ (c.lengths+c.c1 b) = c.act (c.c1 b) ∧
    ((c.pre+c.c1 b : ℕ) : ℤ) ∈ live ∧ ((c.lengths+c.c1 b : ℕ) : ℤ) ∈ live ∧
    c.pre+c.c1 b < c.req ∧ c.pre+c.c1 b < c.off ∧ c.lengths+c.c1 b < c.req ∧
    c.lengths+c.c1 b < c.off

variable {c}

theorem memR_below (μ : ℕ → ℤ) {n z : ℕ} (h1 : z < c.req) (h2 : z < c.off) :
    c.memR μ n z = μ z := by
  unfold memR memO
  split_ifs <;> first | omega | rfl

end L2wejCfg

/-! ## Rounds -/

section Rounds

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2we_wle {x y : ℕ} (h : x ≤ y) (hy : (y : ℤ) ≤ lim.word) : (x : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast h) hy

theorem l2wejOdo_iends {σ : State} {r : Set ℤ} {Rad m : ℕ} (hRad : 0 < Rad)
    (hw : ((m+1 : ℕ) : ℤ) ≤ lim.word) (hRw : (Rad : ℤ) ≤ lim.word)
    (h14 : σ.loc 14 = ((m/Rad : ℕ) : ℤ)) (h15 : σ.loc 15 = ((m%Rad : ℕ) : ℤ)) :
    IEnds lim P d (l2wejOdo Rad) σ r 16 fun σ' r' =>
      σ'.loc 14 = (((m+1)/Rad : ℕ) : ℤ) ∧ σ'.loc 15 = (((m+1)%Rad : ℕ) : ℤ) ∧
      (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  unfold l2wejOdo
  obtain ⟨o1,o2⟩ := l2we_odo Rad m hRad
  have hq : m/Rad ≤ m := Nat.div_le_self _ _
  have hmod := Nat.mod_lt m hRad
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) hw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) hw
  refine IEnds.setG (ESR.addN (ESR.var h15) (ESR.const h1w) (l2we_wle (by omega) hRw))
    (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  refine IEnds.l2vsIteEq (ESR.var a1) (ESR.const hRw) (fun he => ?_) (fun he => ?_)
    (by simp [Expr.cost])
  · have he' : m%Rad+1 = Rad := by exact_mod_cast he
    obtain ⟨e1,e2⟩ := o1 he'
    refine IEnds.setG (ESR.const h0w) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
    have g14 : σ2.loc 14 = ((m/Rad : ℕ) : ℤ) := by rw [b2 14 (by omega),a2 14 (by omega)]; exact h14
    refine IEnds.l2vsSetL (ESR.addN (ESR.var g14) (ESR.const h1w) (l2we_wle (by omega) hw))
      (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
    refine ⟨by rw [c1,e2],by rw [c2 15 (by omega),b1,e1],fun y hy1 hy2 => ?_,by rw [c3,b3,a3],rfl⟩
    rw [c2 y hy1,b2 y hy2,a2 y hy2]
  · have he' : m%Rad+1 ≠ Rad := by intro h; apply he; exact_mod_cast h
    obtain ⟨e1,e2⟩ := o2 he'
    refine IEnds.skip ⟨by rw [a2 14 (by omega),h14,e2],by rw [a1,e1],fun y hy1 hy2 => a2 y hy2,a3,rfl⟩

theorem l2we_memUpd {m m' : ℕ → ℤ} {b : ℕ} {z : ℤ} (h1 : m' b = z) (h2 : ∀ y, y ≠ b → m' y = m y) :
    m' = Function.update m b z := by
  funext y
  by_cases hy : y = b
  · subst hy; simp [h1]
  · rw [Function.update_of_ne hy,h2 y hy]

/-! ### Row 0 -/

def L2wejCfg.IG (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = (((j+1)/l2weCl : ℕ) : ℤ) ∧ σ.loc 15 = (((j+1)%l2weCl : ℕ) : ℤ) ∧
  σ.mem = c.memO μ (j+1) ∧ live ⊆ r ∧ ∀ t < j+1, ((c.off+t : ℕ) : ℤ) ∈ r

theorem l2wejG_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.nc-1) (h16 : σ.loc 16 = (j : ℤ))
    (hI : c.IG μ live j σ r) :
    IEnds lim P d l2wejG σ r 40 fun σ' r' =>
      σ'.loc 16 = j ∧ c.IG μ live (j+1) { σ' with loc := Function.update σ'.loc 16 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,hm,hl,hw⟩ := hI
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nr0 := ok.nr0
  have hjn : j+1 < c.nc := by omega
  have hNC : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ nr0
  have hsp := ok.spOff
  have hsw := ok.sw
  set q := (j+1)/l2weCl with hq
  set rr := (j+1)%l2weCl with hrr
  have hqlt : q < j+1 := Nat.div_lt_self (by omega) (by omega)
  have hdm : q*l2weCl+rr = j+1 := by rw [hq,hrr]; exact Nat.div_add_mod' (j+1) l2weCl
  have hrrC : rr < l2weCl := Nat.mod_lt _ (by omega)
  have hqdm := l2we_dm 0 q c.nc (by omega)
  simp only [Nat.zero_mul,Nat.zero_add] at hqdm
  have hjdm := l2we_dm 0 (j+1) c.nc hjn
  simp only [Nat.zero_mul,Nat.zero_add] at hjdm
  have vq : c.offV 0 q = c.ob+l2weSpreadB l2weRw l2weCl q := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2]
  have vj : c.offV 0 (j+1) = c.ob+(rr+l2weO*l2weSpreadB l2weRw l2weCl q) := by
    rw [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2,← hdm,l2we_spreadB_step _ _ _ _ hC2 hrrC,hO]; ring
  have hW : (c.offV 0 (j+1) : ℤ) ≤ lim.word := ok.wOff 0 nr0 (j+1) hjn
  have hOq : l2weO*l2weSpreadB l2weRw l2weCl q ≤ c.offV 0 (j+1) := by rw [vj]; omega
  have hsq : l2weSpreadB l2weRw l2weCl q ≤ l2weO*l2weSpreadB l2weRw l2weCl q :=
    Nat.le_mul_of_pos_left _ (by rw [hO]; positivity)
  have wsp : ((c.off+j+1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ r (v 1 +' v 16 +' k 1) ((c.off+j+1 : ℕ) : ℤ) :=
    ESR.addN (ESR.addN (ESR.var g1) (ESR.var h16) (l2we_wle (by omega) wsp)) (ESR.const (l2we_wle (by omega) wsp)) wsp
  have eL : ESR lim σ r (M (v 1 +' v 14)) ((c.offV 0 q : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var g1) (ESR.var h14) (l2we_wle (by omega) wsp)) (by omega)
      (by rw [hm,c.memO_at μ hqlt,hqdm.1,hqdm.2]) (hw q hqlt)
  have hsub : c.offV 0 q-c.ob = l2weSpreadB l2weRw l2weCl q := by rw [vq]; omega
  have eS := ESR.subN eL (ESR.var g2) (by rw [vq]; omega) (l2we_wle (by rw [vq,vj]; omega) hW)
  rw [hsub] at eS
  have eM := ESR.mulN (ESR.const ok.wO) eS (l2we_wle hOq hW)
  have eV := ESR.addN (ESR.addN (ESR.var g2) (ESR.var h15) (l2we_wle (by rw [vj]; omega) hW)) eM
    (l2we_wle (by rw [vj]; omega) hW)
  have hval : c.ob+rr+l2weO*l2weSpreadB l2weRw l2weCl q = c.offV ((j+1)/c.nc) ((j+1)%c.nc) := by
    rw [hjdm.1,hjdm.2,vj]; ring
  rw [hval] at eV
  refine IEnds.storeG (b := c.off+(j+1)) (by rw [← Nat.add_assoc]; exact eA) eV (by omega)
    (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ (j+1+1) := by
    rw [← c.memO_succ,l2we_memUpd a2 a3,hm]
  have g14 : σ1.loc 14 = (((j+1)/l2weCl : ℕ) : ℤ) := by rw [a1]; exact h14
  have g15 : σ1.loc 15 = (((j+1)%l2weCl : ℕ) : ℤ) := by rw [a1]; exact h15
  refine (l2wejOdo_iends (m := j+1) (by omega) (l2we_wle (y := lim.space) (by omega) hsw)
    (l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_left _ (by omega)) ok.wO) g14 g15).mono
    (by simp [Expr.cost]) ?_
  rintro σ2 r2 ⟨b14,b15,bl,bm,rfl⟩
  have hR1 : c.Regs σ2 := (show c.Regs σ from ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩).of
    fun y hy => by rw [bl y (by omega) (by omega),a1]
  refine ⟨by rw [bl 16 (by omega) (by omega),a1]; exact h16,hR1.upd (by omega) _,?_,?_,?_,?_,?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact b14
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact b15
  · show σ2.mem = _; rw [bm,hm1]
  · exact hl.trans (Set.subset_insert _ _)
  · intro t ht
    by_cases h : t = j+1
    · subst h; rw [← Nat.add_assoc]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

/-! ### Rows `1 … nr-1` -/

def L2wejCfg.IFi (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (x14 x15 : ℤ) (b : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = x14 ∧ σ.loc 15 = x15 ∧ σ.loc 17 = j ∧
  σ.loc 18 = (l2weSpreadA l2weRw l2weCl (j+1) : ℤ) ∧ σ.loc 19 = (((j+1)*c.nc : ℕ) : ℤ) ∧
  σ.mem = c.memO μ ((j+1)*c.nc+b) ∧ live ⊆ r ∧ ∀ t < (j+1)*c.nc+b, ((c.off+t : ℕ) : ℤ) ∈ r

theorem l2wejFIn_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j b : ℕ} {x14 x15 : ℤ} {σ : State} {r : Set ℤ} (hj : j < c.nr-1) (hb : b < c.nc)
    (h20 : σ.loc 20 = (b : ℤ)) (hI : c.IFi μ live j x14 x15 b σ r) :
    IEnds lim P d l2wejFIn σ r 12 fun σ' r' =>
      σ'.loc 20 = b ∧ c.IFi μ live j x14 x15 (b+1)
        { σ' with loc := Function.update σ'.loc 20 ((b : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,h17,h18,h19,hm,hl,hw⟩ := hI
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have hsp := ok.spOff
  have hsw := ok.sw
  have e2 : (j+2)*c.nc = (j+1)*c.nc+c.nc := by ring
  have e3 : (j+2)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e1 : c.nc ≤ (j+1)*c.nc := Nat.le_mul_of_pos_left _ (by omega)
  have hbdm := l2we_dm 0 b c.nc hb
  simp only [Nat.zero_mul,Nat.zero_add] at hbdm
  have hndm := l2we_dm (j+1) b c.nc hb
  have vb : c.offV 0 b = c.ob+l2weSpreadB l2weRw l2weCl b := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2]
  have hW : (c.offV (j+1) b : ℤ) ≤ lim.word := ok.wOff (j+1) (by omega) b hb
  have wsp : ((c.off+(j+1)*c.nc+b : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ r (v 1 +' v 19 +' v 20) ((c.off+(j+1)*c.nc+b : ℕ) : ℤ) :=
    ESR.addN (ESR.addN (ESR.var g1) (ESR.var h19) (l2we_wle (by omega) wsp)) (ESR.var h20) wsp
  have eL : ESR lim σ r (M (v 1 +' v 20)) ((c.offV 0 b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var g1) (ESR.var h20) (l2we_wle (by omega) wsp)) (by omega)
      (by rw [hm,c.memO_at μ (show b < (j+1)*c.nc+b by omega),hbdm.1,hbdm.2]) (hw b (by omega))
  have eV := ESR.addN (ESR.var h18) eL (l2we_wle (by simp only [L2wejCfg.offV] at vb ⊢; omega) hW)
  have hval : l2weSpreadA l2weRw l2weCl (j+1)+c.offV 0 b =
      c.offV (((j+1)*c.nc+b)/c.nc) (((j+1)*c.nc+b)%c.nc) := by
    rw [hndm.1,hndm.2,vb,L2wejCfg.offV]; ring
  rw [hval] at eV
  refine IEnds.l2vsStoreL (b := c.off+((j+1)*c.nc+b)) (by rw [← Nat.add_assoc]; exact eA) eV
    (by omega) (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ ((j+1)*c.nc+b+1) := by
    rw [← c.memO_succ,l2we_memUpd a2 a3,hm]
  refine ⟨by rw [a1]; exact h20,?_⟩
  have hR1 : c.Regs σ1 := (show c.Regs σ from ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩).of
    fun y hy => by rw [a1]
  refine ⟨hR1.upd (by omega) _,?_,?_,?_,?_,?_,?_,hl.trans (Set.subset_insert _ _),?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h14
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h15
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h17
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h18
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h19
  · show σ1.mem = _; rw [hm1]; rfl
  · intro t ht
    by_cases h : t = (j+1)*c.nc+b
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

def L2wejCfg.IF (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = (((j+1)/l2weRw : ℕ) : ℤ) ∧ σ.loc 15 = (((j+1)%l2weRw : ℕ) : ℤ) ∧
  σ.mem = c.memO μ ((j+1)*c.nc) ∧ live ⊆ r ∧ ∀ t < (j+1)*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejF_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.nr-1) (h17 : σ.loc 17 = (j : ℤ))
    (hI : c.IF μ live j σ r) :
    IEnds lim P d l2wejF σ r (20*c.nc+50) fun σ' r' =>
      σ'.loc 17 = j ∧ c.IF μ live (j+1) { σ' with loc := Function.update σ'.loc 17 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,hm,hl,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nc0 := ok.nc0
  have hsp := ok.spOff
  have hsw := ok.sw
  set q := (j+1)/l2weRw with hq
  set rr := (j+1)%l2weRw with hrr
  have hqlt : q < j+1 := Nat.div_lt_self (by omega) (by omega)
  have hdm : q*l2weRw+rr = j+1 := by rw [hq,hrr]; exact Nat.div_add_mod' (j+1) l2weRw
  have hrrR : rr < l2weRw := Nat.mod_lt _ (by omega)
  have hqn : q*c.nc < (j+1)*c.nc := Nat.mul_lt_mul_of_pos_right hqlt nc0
  have e3 : (j+2)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (j+2)*c.nc = (j+1)*c.nc+c.nc := by ring
  have hqdm := l2we_dm q 0 c.nc nc0
  simp only [Nat.add_zero] at hqdm
  have vq : c.offV q 0 = c.ob+l2weSpreadA l2weRw l2weCl q := by
    simp [L2wejCfg.offV,l2we_spreadB_zero _ _ hC2]
  have vj : c.offV (j+1) 0 = c.ob+(rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q) := by
    rw [L2wejCfg.offV,l2we_spreadB_zero _ _ hC2,← hdm,l2we_spreadA_step _ _ _ _ hR2 hrrR,hO]; ring
  have hFj : l2weSpreadA l2weRw l2weCl (j+1) = rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q := by
    rw [← hdm,l2we_spreadA_step _ _ _ _ hR2 hrrR,hO]
  have hW : (c.offV (j+1) 0 : ℤ) ≤ lim.word := ok.wOff (j+1) (by omega) 0 nc0
  have hsq : l2weSpreadA l2weRw l2weCl q ≤ l2weO*l2weSpreadA l2weRw l2weCl q :=
    Nat.le_mul_of_pos_left _ (by rw [hO]; positivity)
  have wsp : ((c.off+c.nr*c.nc : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have hNN : c.nr ≤ c.nr*c.nc := Nat.le_mul_of_pos_right _ nc0
  have hj2 : j+2 ≤ (j+2)*c.nc := Nat.le_mul_of_pos_right _ nc0
  have wC : (l2weCl : ℤ) ≤ lim.word := l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_left _ (by omega)) ok.wO
  have hsub : c.offV q 0-c.ob = l2weSpreadA l2weRw l2weCl q := by rw [vq]; omega
  have hqw : q*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have eS := ESR.subN (ESR.load (σ := σ) (r := r) (ESR.addN (ESR.var g1) (ESR.mulN (ESR.var h14) (ESR.var g6)
          (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp)) (by omega)
          (by rw [hm,c.memO_at μ hqn,hqdm.1,hqdm.2]) (hw _ hqn))
        (ESR.var g2) (by rw [vq]; omega) (l2we_wle (by rw [vq,vj]; omega) hW)
  rw [hsub] at eS
  have hrC : rr*l2weCl ≤ c.offV (j+1) 0 := by rw [vj]; omega
  have hOq : l2weO*l2weSpreadA l2weRw l2weCl q ≤ c.offV (j+1) 0 := by rw [vj]; omega
  have eF := ESR.addN (ESR.mulN (ESR.var h15) (ESR.const wC) (l2we_wle hrC hW))
    (ESR.mulN (ESR.const ok.wO) eS (l2we_wle hOq hW)) (l2we_wle (by rw [vj]; omega) hW)
  have hval : rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q = l2weSpreadA l2weRw l2weCl (j+1) := by
    rw [hFj]
  rw [hval] at eF
  refine IEnds.setG eF (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  have hR1c := hR1
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13⟩ := hR1
  have f17 : σ1.loc 17 = (j : ℤ) := by rw [a2 17 (by omega)]; exact h17
  have eN := ESR.mulN (ESR.addN (σ := σ1) (r := r) (ESR.var f17) (ESR.const (n := 1) (l2we_wle (by omega) wsp))
    (l2we_wle (by omega) wsp)) (ESR.var f6) (l2we_wle (y := c.off+c.nr*c.nc) (by
      have : (j+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
      omega) wsp)
  refine IEnds.setG eN (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have hR2' : c.Regs σ2 := hR1c.of fun y hy => b2 y (by omega)
  have fg6 : σ2.loc 6 = (c.nc : ℤ) := hR2'.2.2.2.2.2.2.1
  refine IEnds.seq (20*c.nc+6) (Q₁ := fun σ r => c.IFi μ live j (((j+1)/l2weRw : ℕ) : ℤ)
      (((j+1)%l2weRw : ℕ) : ℤ) c.nc σ r)
    (IEnds.for (c.IFi μ live j (((j+1)/l2weRw : ℕ) : ℤ) (((j+1)%l2weRw : ℕ) : ℤ)) c.nc 12 ?_
      (fun b σ r hb h20 hI => l2wejFIn_iends ok hj hb h20 hI) (fun σ r _ h => h)
      (fun b σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.2.2.1,trivial⟩)
      (l2we_wle (y := c.off+c.nr*c.nc) (by
        have : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ ok.nr0
        omega) wsp) (by simp [Expr.cost]; ring_nf; omega)) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR2'.upd (by omega) _,?_,?_,?_,?_,?_,?_,hl,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 14 (by omega),a2 14 (by omega)]; exact h14
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 15 (by omega),a2 15 (by omega)]; exact h15
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 17 (by omega)]; exact f17
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 18 (by omega),a1]
    · simp only [Function.update_apply]; rw [if_neg (by omega),b1]
    · show σ2.mem = _; rw [b3,a3,hm]; rfl
    · intro t ht; exact hw t (by omega)
  · rintro σ3 r3 ⟨i0,i14,i15,i17,-,-,im,il,iw⟩
    refine (l2wejOdo_iends (m := j+1) (by omega) (l2we_wle (y := lim.space) (by
        omega) hsw)
      (l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_right _ (by omega)) ok.wO) i14 i15).mono
      (by simp only [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨k14,k15,kl,km,rfl⟩
    have hR4 : c.Regs σ4 := i0.of fun y hy => kl y (by omega) (by omega)
    refine ⟨by rw [kl 17 (by omega) (by omega)]; exact i17,hR4.upd (by omega) _,?_,?_,?_,il,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact k14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact k15
    · show σ4.mem = _; rw [km,im,← e2]
    · intro t ht; exact iw t (by rw [← e2]; exact ht)

/-! ### Requests -/

def L2wejCfg.IRe (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (a b : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 21 = a ∧ σ.loc 22 = (c.rowv a : ℤ) ∧ σ.loc 19 = ((a*c.nc : ℕ) : ℤ) ∧
  σ.mem = c.memR μ (a*c.nc+b) ∧ live ⊆ r ∧ (∀ t < c.nr*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r) ∧
  ∀ t < a*c.nc+b, ((c.req+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejREntry_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {a b : ℕ} {σ : State} {r : Set ℤ} (ha : a < c.nr) (hb : b < c.nc)
    (h20 : σ.loc 20 = (b : ℤ)) (hI : c.IRe μ live a b σ r) :
    IEnds lim P d l2wejREntry σ r 50 fun σ' r' =>
      σ'.loc 20 = b ∧ c.IRe μ live a (b+1) { σ' with loc := Function.update σ'.loc 20 ((b : ℤ)+1) } r' := by
  obtain ⟨hR,h21,h22,h19,hm,hl,ho,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have hsw := ok.sw
  have hsp := ok.spReq
  have hO4 : 4 ≤ l2weO := by rw [hO]; exact le_trans (by norm_num) (Nat.mul_le_mul hR2 hC2)
  have e3 : (a+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (a+1)*c.nc = a*c.nc+c.nc := by ring
  obtain ⟨m0,m1,m2,l0,l1,l2,sp,sp'⟩ := ok.cols b hb
  obtain ⟨p0,p1,pl0,pl1,pq0,po0,pq1,po1⟩ := ok.pres b hb
  have hNN1 : 1 ≤ c.nr*c.nc := Nat.mul_pos ok.nr0 ok.nc0
  have ps0 : c.pre+c.c1 b < lim.space := by omega
  have ps1 : c.lengths+c.c1 b < lim.space := by omega
  have wsp : ((c.cp+3*b+2 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have hmR (z : ℕ) (h1 : z < c.req) (h2 : z < c.off) : σ.mem z = μ z := by
    rw [hm]; exact c.memR_below μ h1 h2
  have eT : ESR lim σ r (v 5 +' k 3 *' v 20) ((c.cp+3*b : ℕ) : ℤ) :=
    ESR.addN (ESR.var g5) (ESR.mulN (ESR.const (l2we_wle (y := l2weO) (by omega) ok.wO))
      (ESR.var h20) (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp)
  refine IEnds.setG eT (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13⟩ := hR1
  have e1 : ESR lim σ1 r (M (v 23 +' k 1)) (c.c1 b : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp))
      (by omega) (by rw [a3,hmR _ (by omega) (by omega),m1]) (hl l1)
  refine IEnds.setG e1 (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have k23 : σ2.loc 23 = ((c.cp+3*b : ℕ) : ℤ) := by rw [b2 23 (by omega)]; exact a1
  have k22 : σ2.loc 22 = (c.rowv a : ℤ) := by rw [b2 22 (by omega),a2 22 (by omega)]; exact h22
  have k19 : σ2.loc 19 = ((a*c.nc : ℕ) : ℤ) := by rw [b2 19 (by omega),a2 19 (by omega)]; exact h19
  have k20 : σ2.loc 20 = (b : ℤ) := by rw [b2 20 (by omega),a2 20 (by omega)]; exact h20
  have k21 : σ2.loc 21 = (a : ℤ) := by rw [b2 21 (by omega),a2 21 (by omega)]; exact h21
  have hR2' : c.Regs σ2 := hR0.of fun y hy => by rw [b2 y (by omega),a2 y (by omega)]
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩ := hR2'
  have hmem2 : σ2.mem = σ.mem := by rw [b3,a3]
  have hm2 (z : ℕ) (h1 : z < c.req) (h2 : z < c.off) : σ2.mem z = μ z := by rw [hmem2]; exact hmR z h1 h2
  -- the value
  have wR : (c.reqV a b : ℤ) ≤ lim.word := ok.wReq a ha b hb
  have wQ : (c.Q a b : ℤ) ≤ lim.word := ok.wQ a ha b hb
  have runs1 := ok.runs1
  have q1 : c.c0 b*c.nn+c.rowv a ≤ (c.c0 b*c.nn+c.rowv a)*c.runs := Nat.le_mul_of_pos_right _ runs1
  have hQ : c.Q a b = (c.c0 b*c.nn+c.rowv a)*c.runs+c.run := rfl
  have hRv : c.reqV a b = 2*(c.Q a b*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b := rfl
  have x1 : ESR lim σ2 r (M (v 23)) (c.c0 b : ℤ) :=
    ESR.load (ESR.var k23) (by omega) (by rw [hm2 _ (by omega) (by omega),m0]) (hl l0)
  have x5 := ESR.addN (ESR.mulN (ESR.addN (ESR.mulN x1 (ESR.var n9) (l2we_wle (by omega) wQ))
    (ESR.var k22) (l2we_wle (by omega) wQ)) (ESR.var n10) (l2we_wle (by omega) wQ)) (ESR.var n7)
    (l2we_wle (by omega) wQ)
  have x7 : ESR lim σ2 r (M (v 13 +' v 24)) (c.preV (c.c1 b) : ℤ) :=
    ESR.load (ESR.addN (ESR.var n13) (ESR.var b1) (l2we_wle (y := lim.space) (by omega) hsw))
      ps0 (by rw [hm2 _ (by omega) (by omega),p0]) (hl pl0)
  have x10 : ESR lim σ2 r (M (v 12 +' v 24)) (c.act (c.c1 b) : ℤ) :=
    ESR.load (ESR.addN (ESR.var n12) (ESR.var b1) (l2we_wle (y := lim.space) (by omega) hsw))
      ps1 (by rw [hm2 _ (by omega) (by omega),p1]) (hl pl1)
  have x13 : ESR lim σ2 r (M (v 23 +' k 2)) (c.c2 b : ℤ) :=
    ESR.load (ESR.addN (ESR.var k23) (ESR.const (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp))
      (by omega) (by rw [hm2 _ (by omega) (by omega),m2]) (hl l2)
  have x6 := ESR.mulN x5 (ESR.var n11) (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x8 := ESR.addN x6 x7 (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x9 := ESR.mulN (ESR.const (n := 2) (l2we_wle (y := l2weO) (by omega) ok.wO)) x8
    (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x11 := ESR.mulN (ESR.var n8) x10 (l2we_wle (by rw [hRv]; omega) wR)
  have x14 := ESR.addN (ESR.addN x9 x11 (l2we_wle (by rw [hRv,← hQ]; omega) wR)) x13
    (l2we_wle (by rw [hRv,← hQ]) wR)
  have hab := l2we_dm a b c.nc hb
  have hval : 2*(((c.c0 b*c.nn+c.rowv a)*c.runs+c.run)*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b =
      c.reqV ((a*c.nc+b)/c.nc) ((a*c.nc+b)%c.nc) := by rw [hab.1,hab.2]; rfl
  rw [hval] at x14
  have wsq : ((c.req+(a*c.nc+b) : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ2 r (v 0 +' v 19 +' v 20) ((c.req+(a*c.nc+b) : ℕ) : ℤ) := by
    rw [← Nat.add_assoc]
    exact ESR.addN (ESR.addN (ESR.var n0) (ESR.var k19) (l2we_wle (by omega) wsq)) (ESR.var k20)
      (l2we_wle (by omega) wsq)
  refine IEnds.l2vsStoreL eA x14 (by omega) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  have hm3 : σ3.mem = c.memR μ (a*c.nc+b+1) := by
    rw [← c.memR_succ,l2we_memUpd c2 c3,hmem2,hm]
  refine ⟨by rw [c1]; exact k20,?_⟩
  have hR3 : c.Regs σ3 := (show c.Regs σ2 from ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩).of
    fun y hy => by rw [c1]
  refine ⟨hR3.upd (by omega) _,?_,?_,?_,?_,hl.trans (Set.subset_insert _ _),
    fun t ht => Set.mem_insert_of_mem _ (ho t ht),?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k21
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k22
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k19
  · show σ3.mem = _; rw [hm3]; rfl
  · intro t ht
    by_cases h : t = a*c.nc+b
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

def L2wejCfg.IR (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (a : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.mem = c.memR μ (a*c.nc) ∧ live ⊆ r ∧ (∀ t < c.nr*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r) ∧
  ∀ t < a*c.nc, ((c.req+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejRRow_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {a : ℕ} {σ : State} {r : Set ℤ} (ha : a < c.nr) (h21 : σ.loc 21 = (a : ℤ))
    (hI : c.IR μ live a σ r) :
    IEnds lim P d l2wejRRow σ r (58*c.nc+20) fun σ' r' =>
      σ'.loc 21 = a ∧ c.IR μ live (a+1) { σ' with loc := Function.update σ'.loc 21 ((a : ℤ)+1) } r' := by
  obtain ⟨hR,hm,hl,ho,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  have hsw := ok.sw
  have nc0 := ok.nc0
  have e3 : (a+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (a+1)*c.nc = a*c.nc+c.nc := by ring
  have hNN : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ ok.nr0
  obtain ⟨m0,l0,s0,s0'⟩ := ok.rows a ha
  have hNN1 : 1 ≤ c.nr*c.nc := Nat.mul_pos ok.nr0 ok.nc0
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have eRow : ESR lim σ r (M (v 3 +' v 21)) (c.rowv a : ℤ) :=
    ESR.load (ESR.addN (ESR.var g3) (ESR.var h21) (l2we_wle (y := lim.space) (by have := ok.spReq; omega) wsp)) (by have := ok.spReq; omega)
      (by rw [hm,c.memR_below μ s0 s0',m0]) (hl l0)
  refine IEnds.setG eRow (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  have f21 : σ1.loc 21 = (a : ℤ) := by rw [a2 21 (by omega)]; exact h21
  have f6 : σ1.loc 6 = (c.nc : ℤ) := hR1.2.2.2.2.2.2.1
  have eN := ESR.mulN (σ := σ1) (r := r) (ESR.var f21) (ESR.var f6)
    (l2we_wle (y := lim.space) (show a*c.nc ≤ lim.space by
      have := ok.spReq; have : a*c.nc ≤ (a+1)*c.nc := Nat.mul_le_mul_right _ (by omega); omega) hsw)
  refine IEnds.setG eN (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have hR2 : c.Regs σ2 := hR1.of fun y hy => b2 y (by omega)
  refine IEnds.for (c.IRe μ live a) c.nc 50 ?_
    (fun b σ r hb h20 hI => l2wejREntry_iends ok ha hb h20 hI) ?_
    (fun b σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.2.2.1,trivial⟩)
    (l2we_wle (y := lim.space) (by have := ok.spReq; omega) hsw)
    (by simp only [Expr.cost]; omega)
  · refine ⟨hR2.upd (by omega) _,?_,?_,?_,?_,hl,ho,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 21 (by omega)]; exact f21
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 22 (by omega),a1]
    · simp only [Function.update_apply]; rw [if_neg (by omega),b1]
    · show σ2.mem = _; rw [b3,a3,hm]; rfl
    · intro t ht; exact hw t (by omega)
  · rintro σ3 r3 - ⟨i0,i21,-,-,im,il,io,iw⟩
    refine ⟨i21,i0.upd (by omega) _,?_,il,io,?_⟩
    · show σ3.mem = _; rw [im,e2]
    · intro t ht; exact iw t (by omega)

set_option maxHeartbeats 2000000 in
theorem l2wej_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live) :
    IEnds lim P d l2wejBody ⟨frame c.vals,μ⟩ live (l2wejTime c.nr c.nc) fun σ' r' =>
      σ'.mem = c.memR μ (c.nr*c.nc) ∧ live ⊆ r' ∧
      ∀ t < c.nr*c.nc, ((c.req+t : ℕ) : ℤ) ∈ r' ∧ ((c.off+t : ℕ) : ℤ) ∈ r' := by
  have hR0 : c.Regs ⟨frame c.vals,μ⟩ := c.regs_frame
  have hR := hR0
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nr0 := ok.nr0
  have nc0 := ok.nc0
  have hsw := ok.sw
  have hNN : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ nr0
  have hNR : c.nr ≤ c.nr*c.nc := Nat.le_mul_of_pos_right _ nc0
  have hsp := ok.spOff
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have E1 : (c.nr-1)*(20*c.nc+60)+20*c.nc+60 = 20*(c.nr*c.nc)+60*c.nr := by
    have h : c.nr = (c.nr-1)+1 := by omega
    conv_rhs => rw [h]
    ring
  have E2 : c.nr*(58*c.nc+28) = 58*(c.nr*c.nc)+28*c.nr := by ring
  have E3 : (c.nc-1)*50+50 = 50*c.nc := by
    have h : c.nc = (c.nc-1)+1 := by omega
    conv_rhs => rw [h]
    ring
  have hb0 : (c.offV 0 0 : ℤ) = c.ob := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2,l2we_spreadB_zero _ _ hC2]
  unfold l2wejBody l2wejTime
  have w0 : ((0 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) wsp
  have w1 : ((1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.storeG (b := c.off) (ESR.var g1) (ESR.var g2) (by omega) (by simp [Expr.cost])
    fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ 1 := by
    rw [← Nat.zero_add 1,← c.memO_succ,c.memO_zero,Nat.add_zero,Nat.zero_div,Nat.zero_mod,hb0]
    exact l2we_memUpd a2 a3
  refine IEnds.setG (ESR.const w0) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const w1) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  have hR3 : c.Regs σ3 := hR0.of fun y hy => by rw [c2 y (by omega),b2 y (by omega),a1]
  have e14 : σ3.loc 14 = (((0+1)/l2weCl : ℕ) : ℤ) := by
    rw [c2 14 (by omega),b1,Nat.div_eq_of_lt (by omega)]
  have e15 : σ3.loc 15 = (((0+1)%l2weCl : ℕ) : ℤ) := by
    rw [c1,Nat.mod_eq_of_lt (by omega)]
  have hn1 : ((c.nc-1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.seq ((c.nc-1)*50+8) (Q₁ := fun σ r => c.IG μ live (c.nc-1) σ r)
    (IEnds.for (c.IG μ live) (c.nc-1) 40 ?_ (fun j σ r hj h16 hI => l2wejG_iends ok hj h16 hI)
      (fun σ r _ h => h)
      (fun j σ r _ _ hI => ESR.subN (ESR.var hI.1.2.2.2.2.2.2.1) (ESR.const w1) (by omega) (l2we_wle (y := lim.space) (by omega) wsp))
      hn1 (le_of_eq (by simp only [Expr.cost]))) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR3.upd (by omega) _,?_,?_,?_,Set.subset_insert _ _,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact e14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact e15
    · show σ3.mem = _; rw [c3,b3,hm1]
    · intro t ht; rw [show t = 0 by omega,Nat.add_zero]; exact Set.mem_insert _ _
  rintro σ4 r4 ⟨i0,-,-,im,il,iw⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c.nc)] at im iw
  refine IEnds.setG (ESR.const w0) (by simp only [Expr.cost]; omega) fun σ5 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const w1) (by simp only [Expr.cost]; omega) fun σ6 c1 c2 c3 => ?_
  have hR6 : c.Regs σ6 := i0.of fun y hy => by rw [c2 y (by omega),b2 y (by omega)]
  have f14 : σ6.loc 14 = (((0+1)/l2weRw : ℕ) : ℤ) := by
    rw [c2 14 (by omega),b1,Nat.div_eq_of_lt (by omega)]
  have f15 : σ6.loc 15 = (((0+1)%l2weRw : ℕ) : ℤ) := by
    rw [c1,Nat.mod_eq_of_lt (by omega)]
  have hr1 : ((c.nr-1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.seq ((c.nr-1)*(20*c.nc+60)+8) (Q₁ := fun σ r => c.IF μ live (c.nr-1) σ r)
    (IEnds.for (c.IF μ live) (c.nr-1) (20*c.nc+50) ?_ (fun j σ r hj h17 hI => l2wejF_iends ok hj h17 hI)
      (fun σ r _ h => h)
      (fun j σ r _ _ hI => ESR.subN (ESR.var hI.1.2.2.2.2.1) (ESR.const w1) (by omega) (l2we_wle (y := lim.space) (by omega) wsp))
      hr1 (le_of_eq (by simp only [Expr.cost]; ring))) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR6.upd (by omega) _,?_,?_,?_,il,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact f14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact f15
    · show σ6.mem = _; rw [c3,b3,im,Nat.zero_add,Nat.one_mul]
    · intro t ht; exact iw t (by omega)
  rintro σ7 r7 ⟨j0,-,-,jm,jl,jw⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c.nr)] at jm jw
  refine IEnds.seq (c.nr*(58*c.nc+28)+6) (Q₁ := fun σ r => c.IR μ live c.nr σ r)
    (IEnds.for (c.IR μ live) c.nr (58*c.nc+20) ?_ (fun a σ r ha h21 hI => l2wejRRow_iends ok ha h21 hI)
      (fun σ r _ h => h)
      (fun a σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.1,trivial⟩)
      (l2we_wle (y := lim.space) (by omega) wsp) (le_of_eq (by simp only [Expr.cost]; ring))) ?_
    (by simp only [Expr.cost]; omega)
  · refine ⟨j0.upd (by omega) _,?_,jl,jw,fun t ht => by simp at ht⟩
    show σ7.mem = _; rw [jm,Nat.zero_mul,c.memR_zero]
  rintro σ8 r8 ⟨k0,km,kl,ko,kw⟩
  refine IEnds.l2vsSetL (ESR.const w0) (by simp only [Expr.cost]; omega) fun σ9 d1 d2 d3 => ?_
  exact ⟨by rw [d3,km],kl,fun t ht => ⟨kw t ht,ko t ht⟩⟩

/-- The per-job writer as a procedure. -/
theorem l2wej_imeets {lim : Limits} {P : Program} {d entry : ℕ} (hentry : P[entry]? = some l2wejBody)
    {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live) :
    IMeets lim P entry d c.vals μ live (l2wejTime c.nr c.nc) fun _ μ' live' =>
      μ' = c.memR μ (c.nr*c.nc) ∧ live ⊆ live' ∧
      ∀ t < c.nr*c.nc, ((c.req+t : ℕ) : ℤ) ∈ live' ∧ ((c.off+t : ℕ) : ℤ) ∈ live' :=
  IMeets.of_body hentry (l2wej_iends ok)

end Rounds

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the stage `L2WEPanels → L2WELists` (skeleton)

## Library (installed at `b`)

`[l2welBody b, l2weGeoBody (b+3), l2wejBody, log2Body, pcClog4Body, pcCeilBody]`

## Code (frame `[0, r, fr]`)

The record at `r` is `[fr₀, pr, bt, lay, B, lt, src, w]`, the plan record at `pr` is
`[_, tab, t, lay, B]`, and the plan rows at `tab+8j` are `[rp, nr, cp, nc, depth, gp, 0, 0]`.

* **Prelude** (`l2welPre`). It sets these registers:
  * `3 pr`, `4 lay`, `5 src`, `6 w`, `7 tab`, `8 t`, `9 stop`, `10 hdr`, `11 lengths`, `12 copies`;
  * `13 n`, `14 nn = n·n`;
  * `15 M = clog₄(s·p)` and `16 W = pcW` (via the library), `17 k = W-M`, `18 runs = 2W+1`;
  * `19 slab = hi-lo` (pass context words 10 and 9).

  It writes the period prefix table `pre[0 … copies]` at `fr` (`pre[c+1] = pre[c]+lengths[c]`),
  then sets `21 S = pre[copies]` and `22 width = 2·slab·S`.
* **Count pass**: `23 Σ = Σ_j nr_j·nc_j`.
* **Layout**:
  * `26 G = fr+copies+1` (4 geo words), `27 src'' = G+4`, `28 cur = src''+4t`;
  * `29 base = 128+2Σ+width`, `30 P0 = base+11t+k·width`, `31 acc = 0`.
* **Walk** (`l2welRound`, `i < t`, `j = t-1-i`). For each job:
  1. Load the plan row, then `cnt = nr·nc`.
  2. Call `geo [w, depth, G]`.
  3. Compute `st = P0+acc+cnt+6+bits` and `ob = st+rel`.
  4. Call `job [cur, cur+cnt, ob, rp, nr, cp, nc, run, side, nn, runs, S, lengths, fr]`.
  5. Write `src''[j] = [src[j].0, src[j].1, cur, cur+cnt]`.
  6. Update `acc += cnt+6+bits+span` and `cur += 2cnt`.
* **Record** at `r' = cur`: `[r'+8, pr, bt, lay, B, lt, src'', w]`, then return `r'`.

## Parts

* `l2welPre_iends`: the prelude, count pass and layout (registers and the prefix table).
* `L2welInv` / `l2welRound_iends`: the walk invariant and one round (**walk**).
* `l2welRec_iends`: the record.
* `frontierL2WE_lists_done`: the stage glue — time, cells, words, the `l2weReq`/`l2weOff`
  identities (`l2we_target_eq`, `l2we_idx_eq`, `c₁ < copies`), and the allocation facts
  (**glue**).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Code -/

def l2welPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 6)) ;;
  .set 6 (M (v 1 +' k 7)) ;; .set 7 (M (v 3 +' k 1)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 4 +' k 10)) ;; .set 10 (M (v 4 +' k 1)) ;; .set 11 (M (v 4 +' k 9)) ;;
  .set 12 (M (v 10 +' k 1)) ;; .set 13 (M (v 9)) ;; .set 14 (v 13 *' v 13) ;;
  .call (b+4) [M (v 9 +' k 5),M (v 9 +' k 6)] 15 ;;
  .call (b+5) [v 15] 16 ;;
  .set 17 (v 16 -' v 15) ;;
  .set 18 (k 2 *' v 16 +' k 1) ;;
  .set 19 (M (v 9 +' k 10) -' M (v 9 +' k 9)) ;;
  .store (v 2) (k 0) ;;
  Stmt.for 20 (v 12) (.store (v 2 +' v 20 +' k 1) (M (v 2 +' v 20) +' M (v 11 +' v 20))) ;;
  .set 21 (M (v 2 +' v 12)) ;;
  .set 22 (k 2 *' v 19 *' v 21) ;;
  .set 23 (k 0) ;;
  Stmt.for 24 (v 8) (.set 25 (v 7 +' k 8 *' v 24) ;;
    .set 23 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3))) ;;
  .set 26 (v 2 +' v 12 +' k 1) ;;
  .set 27 (v 26 +' k 4) ;;
  .set 28 (v 27 +' k 4 *' v 8) ;;
  .set 29 (k 128 +' k 2 *' v 23 +' v 22) ;;
  .set 30 (v 29 +' k 11 *' v 8 +' v 17 *' v 22) ;;
  .set 31 (k 0)

def l2welRound (b : ℕ) : Stmt :=
  .set 33 (v 8 -' k 1 -' v 32) ;;
  .set 25 (v 7 +' k 8 *' v 33) ;;
  .set 34 (M (v 25)) ;; .set 35 (M (v 25 +' k 1)) ;; .set 36 (M (v 25 +' k 2)) ;;
  .set 37 (M (v 25 +' k 3)) ;; .set 38 (M (v 25 +' k 4)) ;; .set 39 (M (v 25 +' k 5)) ;;
  .set 40 (v 35 *' v 37) ;;
  .call (b+1) [v 6,v 38,v 26] 41 ;;
  .set 42 (v 30 +' v 31 +' v 40 +' k 6 +' M (v 26 +' k 1)) ;;
  .set 43 (v 42 +' M (v 26 +' k 2)) ;;
  .call (b+2) [v 28,v 28 +' v 40,v 43,v 34,v 35,v 36,v 37,M (v 39 +' k 4),M (v 39 +' k 5),
    v 14,v 18,v 21,v 11,v 2] 41 ;;
  .set 44 (v 27 +' k 4 *' v 33) ;;
  .set 45 (v 5 +' k 4 *' v 33) ;;
  .store (v 44) (M (v 45)) ;;
  .store (v 44 +' k 1) (M (v 45 +' k 1)) ;;
  .store (v 44 +' k 2) (v 28) ;;
  .store (v 44 +' k 3) (v 28 +' v 40) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26)) ;;
  .set 28 (v 28 +' k 2 *' v 40)

def l2welRec : Stmt :=
  .store (v 28) (v 28 +' k 8) ;; .store (v 28 +' k 1) (v 3) ;; .store (v 28 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 28 +' k 3) (v 4) ;; .store (v 28 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 28 +' k 5) (M (v 1 +' k 5)) ;; .store (v 28 +' k 6) (v 27) ;; .store (v 28 +' k 7) (v 6) ;;
  .set 0 (v 28)

def l2welBody (b : ℕ) : Stmt :=
  l2welPre b ;; Stmt.for 32 (v 8) (l2welRound b) ;; l2welRec

def l2welLib (b : ℕ) : Program :=
  [l2welBody b,l2weGeoBody (b+3),l2wejBody,log2Body,pcClog4Body,pcCeilBody]

/-! ## The configuration of a run -/

/-- The scalars of a run (`D` the plan, `w` the word width). -/
structure L2welCfg (M k : ℕ) where
  r : ℕ
  fr : ℕ
  pr : ℕ
  lay : ℕ
  src : ℕ
  w : ℕ
  tab : ℕ
  stop : ℕ
  hdr : ℕ
  lengths : ℕ
  copies : ℕ
  n : ℕ
  runs : ℕ
  slab : ℕ
  S : ℕ
  D : List (L2WJob M k)

namespace L2welCfg

variable {M k : ℕ} (c : L2welCfg M k)

def t : ℕ := c.D.length
def width : ℕ := 2*c.slab*c.S
def sigma : ℕ := (c.D.map l2weCnt).sum
def G : ℕ := c.fr+c.copies+1
def src2 : ℕ := c.G+4
def L : ℕ := c.src2+4*c.t
def base : ℕ := 128+2*c.sigma+c.width
def P0 : ℕ := c.base+11*c.t+k*c.width

/-- The fresh lists of job `j` (jobs are walked from the last one). -/
def reqPtr (j : ℕ) : ℕ := c.L+2*((c.D.drop (j+1)).map l2weCnt).sum
def offPtr (j : ℕ) : ℕ := c.reqPtr j+((c.D.map l2weCnt).getD j 0)

/-- The registers `3 … 31` after the prelude (`acc = 0`, `cur = L`). -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.pr ∧ σ.loc 4 = c.lay ∧ σ.loc 5 = c.src ∧
  σ.loc 6 = c.w ∧ σ.loc 7 = c.tab ∧ σ.loc 8 = c.t ∧ σ.loc 11 = c.lengths ∧
  σ.loc 14 = (c.n*c.n : ℕ) ∧ σ.loc 17 = k ∧ σ.loc 18 = c.runs ∧ σ.loc 21 = c.S ∧
  σ.loc 22 = c.width ∧ σ.loc 26 = c.G ∧ σ.loc 27 = c.src2 ∧ σ.loc 29 = c.base ∧ σ.loc 30 = c.P0

end L2welCfg

/-! ## The walk -/

/-- (walk) The invariant before round `i`: jobs `t-i … t-1` are done. `μ0, live0` are the
memory and live set after the prelude (prefix table written). -/
def L2welInv {M k : ℕ} (c : L2welCfg M k) (w : ℕ) (μ0 : ℕ → ℤ) (live0 : Set ℤ)
    (off : ℕ → ℕ → ℤ) (req : ℕ → ℕ → ℤ) (i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧
  σ.loc 28 = (c.L+2*((c.D.drop (c.t-i)).map l2weCnt).sum : ℕ) ∧
  σ.loc 31 = (((c.D.drop (c.t-i)).map (l2weBlk w)).sum : ℕ) ∧
  live0 ⊆ r ∧
  (∀ z, z < c.G ∨ c.L+2*((c.D.drop (c.t-i)).map l2weCnt).sum ≤ z →
    (z < c.src2 ∨ c.L ≤ z) → σ.mem z = μ0 z) ∧
  ∀ j, c.t-i ≤ j → ∀ hj : j < c.t,
    Seg σ.mem (c.src2+4*j) [μ0 (c.src+4*j),μ0 (c.src+4*j+1),(c.reqPtr j : ℤ),(c.offPtr j : ℤ)] ∧
    oracleLightDenseSpan r (c.src2+4*j) 4 ∧
    oracleLightDenseSpan r (c.reqPtr j) (l2weCnt c.D[j]) ∧
    oracleLightDenseSpan r (c.offPtr j) (l2weCnt c.D[j]) ∧
    ∀ e < l2weCnt c.D[j], σ.mem (c.reqPtr j+e) = req j e ∧ σ.mem (c.offPtr j+e) = off j e

/- (walk, to state and prove)
The values are `req j e = l2wej`'s request of entry `e` of job `j` and `off j e =
ob_j+spreadA (e/nc)+spreadB (e%nc)` with `ob_j = l2weSt w width D j D[j]+l2weRel depth`. -/

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the geometry procedure as an initialized call

`l2weGeo_imeets`: `l2weGeo_meets` with the live set: the four output cells `out … out+3` are live
afterwards. The run is split into the prefix (through the `log₂` call, which reads no heap and does not
write register 2) and the four stores.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Right-nested sequences of a list of statements. -/
def l2wsq : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: t :: l => s ;; l2wsq (t :: l)

theorem l2wsq_split {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (l1 l2 : List Stmt) {σ σ' : State} {t : ℕ}, l1 ≠ [] → l2 ≠ [] →
      Exec lim P d (l2wsq (l1 ++ l2)) σ σ' t →
      ∃ σm t1 t2, t = t1+t2 ∧ Exec lim P d (l2wsq l1) σ σm t1 ∧ Exec lim P d (l2wsq l2) σm σ' t2 := by
  intro l1
  induction l1 with
  | nil => intro l2 σ σ' t h; exact absurd rfl h
  | cons s l1 ih =>
    intro l2 σ σ' t _ hl2 he
    cases l1 with
    | nil =>
      obtain ⟨u, l2', rfl⟩ := List.exists_cons_of_ne_nil hl2
      have he' : Exec lim P d (s ;; l2wsq (u :: l2')) σ σ' t := he
      cases he' with
      | seq h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
    | cons u l1' =>
      have he' : Exec lim P d (s ;; l2wsq (u :: (l1' ++ l2))) σ σ' t := by
        simpa [l2wsq] using he
      cases he' with
      | seq h1 h2 =>
        obtain ⟨σm, t1, t2, g0, g1, g2⟩ := ih l2 (σ := _) (σ' := σ') (t := _) (List.cons_ne_nil u l1') hl2
          (by simpa using h2)
        subst g0
        exact ⟨σm, _, t2, by ring, Exec.seq h1 g1, g2⟩



theorem l2wsq_join {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (l1 l2 : List Stmt) {σ σm σ' : State} {t1 t2 : ℕ} {r r1 r2 : Set ℤ}, l1 ≠ [] → l2 ≠ [] →
      OracleNativeInitializedExec lim P d (l2wsq l1) σ σm t1 r r1 →
      OracleNativeInitializedExec lim P d (l2wsq l2) σm σ' t2 r1 r2 →
      OracleNativeInitializedExec lim P d (l2wsq (l1 ++ l2)) σ σ' (t1+t2) r r2 := by
  intro l1
  induction l1 with
  | nil => intro l2 σ σm σ' t1 t2 r r1 r2 h; exact absurd rfl h
  | cons s l1 ih =>
    intro l2 σ σm σ' t1 t2 r r1 r2 _ hl2 i1 i2
    cases l1 with
    | nil =>
      obtain ⟨u, l2', rfl⟩ := List.exists_cons_of_ne_nil hl2
      exact OracleNativeInitializedExec.seq (s₂ := l2wsq (u :: l2')) i1 i2
    | cons u l1' =>
      have i1' : OracleNativeInitializedExec lim P d (s ;; l2wsq (u :: l1')) σ σm t1 r r1 := i1
      cases i1' with
      | seq g1 g2 =>
        have := ih l2 (List.cons_ne_nil u l1') hl2 g2 i2
        have e : l2wsq ((s :: u :: l1') ++ l2) = (s ;; l2wsq (u :: (l1' ++ l2))) := by
          simp [l2wsq]
        rw [e]
        have := OracleNativeInitializedExec.seq g1 (by simpa using this)
        simpa [Nat.add_assoc] using this

/-- Registers that a statement never assigns. -/
def l2wNoSet (x : ℕ) : Stmt → Bool
  | .skip => true
  | .set y _ => y != x
  | .store _ _ => true
  | .seq a b => l2wNoSet x a && l2wNoSet x b
  | .ite _ a b => l2wNoSet x a && l2wNoSet x b
  | .while _ a => l2wNoSet x a
  | .call _ _ y => y != x

theorem l2w_exec_noSet {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {x : ℕ}
    (he : Exec lim P d s σ σ' t) (h : l2wNoSet x s = true) : σ'.loc x = σ.loc x := by
  induction he with
  | skip => rfl
  | set hs =>
    simp only [l2wNoSet, bne_iff_ne, ne_eq] at h
    simp [Function.update_apply, Ne.symm h]
  | store => rfl
  | seq _ _ ih1 ih2 =>
    simp only [l2wNoSet, Bool.and_eq_true] at h
    rw [ih2 h.2, ih1 h.1]
  | iteTrue _ _ _ ih => simp only [l2wNoSet, Bool.and_eq_true] at h; exact ih h.1
  | iteFalse _ _ _ ih => simp only [l2wNoSet, Bool.and_eq_true] at h; exact ih h.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih1 ih2 =>
    simp only [l2wNoSet] at h
    rw [ih2 h, ih1 h]
  | call _ _ _ _ _ =>
    simp only [l2wNoSet, bne_iff_ne, ne_eq] at h
    simp [Function.update_apply, Ne.symm h]

def l2weGeoL1 (pLog : ℕ) : List Stmt :=
  [.set 3 (k 1), .set 4 (k 1), .set 5 (k 1), .set 6 (k 1), .set 7 (k 1), .set 8 (k 1), .set 9 (k 1),
   .set 10 (k 1), .set 11 (k 1), .set 12 (k 1), .set 13 (k 1), .set 14 (k 0),
   Stmt.for 15 (v 1) l2weGeoRound,
   .set 16 (k l2weC0 +' v 4 +' v 5 +' v 7 +' v 8 +' v 3),
   .set 17 (v 16 +' v 9 +' k 15 *' v 1 +' k l2weC1 +' k l2weG1 *' v 10 +'
    k l2weG2 *' v 11 +' k l2weG3 *' v 12),
   .call pLog [v 13] 18]

def l2weGeoL2 : List Stmt :=
  [.store (v 2) (v 17), .store (v 2 +' k 1) (v 0 -' k 2 -' v 18),
   .store (v 2 +' k 2) (v 16 +' v 14), .store (v 2 +' k 3) (v 13), .set 0 (k 0)]

theorem l2weGeoBody_eq (pLog : ℕ) : l2weGeoBody pLog = l2wsq (l2weGeoL1 pLog ++ l2weGeoL2) := rfl


theorem l2weGeoL1_noHeap (pLog : ℕ) :
    oracleNativeNoHeapReads (fun q => q == pLog) (l2wsq (l2weGeoL1 pLog)) = true := by
  simp [l2weGeoL1, l2wsq, oracleNativeNoHeapReads, oracleNativeRegisterExpr, l2weGeoRound,
    oracleNativeRegisterCond, Stmt.for]

theorem l2weGeoL1_noSet (pLog : ℕ) : l2wNoSet 2 (l2wsq (l2weGeoL1 pLog)) = true := by
  simp [l2weGeoL1, l2wsq, l2wNoSet, l2weGeoRound, Stmt.for]

theorem l2weGeo_live {lim : Limits} {P : Program} {d pLog t : ℕ} {σ0 out : State} {r : Set ℤ}
    (hLog : P[pLog]? = some log2Body)
    (he : Exec lim P d (l2weGeoBody pLog) σ0 out t) :
    ∃ r', OracleNativeInitializedExec lim P d (l2weGeoBody pLog) σ0 out t r r' ∧ r ⊆ r' ∧
      ∀ i : ℕ, i < 4 → σ0.loc 2+(i:ℤ) ∈ r' := by
  rw [l2weGeoBody_eq] at he ⊢
  obtain ⟨σm, t1, t2, rfl, e1, e2⟩ := l2wsq_split (l2weGeoL1 pLog) l2weGeoL2 (by simp [l2weGeoL1])
    (by simp [l2weGeoL2]) he
  have h2m : σm.loc 2 = σ0.loc 2 := l2w_exec_noSet e1 (l2weGeoL1_noSet pLog)
  obtain ⟨r1, I1⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun q => q == pLog) e1
    (by
      intro p body hp hb
      have : p = pLog := by simpa using hp
      subst this
      rw [hLog, Option.some.injEq] at hb
      subst hb
      rfl) (l2weGeoL1_noHeap pLog) r
  have e2' : Exec lim P d (.store (v 2) (v 17) ;; .store (v 2 +' k 1) (v 0 -' k 2 -' v 18) ;;
      .store (v 2 +' k 2) (v 16 +' v 14) ;; .store (v 2 +' k 3) (v 13) ;; .set 0 (k 0)) σm out t2 := e2
  cases e2' with
  | seq a1 b1 =>
  cases a1 with
  | store ha1 he1 hA1 =>
  cases b1 with
  | seq a2 b2 =>
  cases a2 with
  | store ha2 he2 hA2 =>
  cases b2 with
  | seq a3 b3 =>
  cases a3 with
  | store ha3 he3 hA3 =>
  cases b3 with
  | seq a4 b4 =>
  cases a4 with
  | store ha4 he4 hA4 =>
  cases b4 with
  | set hs0 =>
  have rg : ∀ e : Expr, oracleNativeRegisterExpr e = true → ∀ (σ : State) (r : Set ℤ),
      OracleNativeExpressionReads σ r e := fun e h σ r => oracleNativeRegisterExpr_reads h σ r
  have tailI : OracleNativeInitializedExec lim P d (l2wsq l2weGeoL2) σm _ _ r1 _ :=
    OracleNativeInitializedExec.seq (.store ha1 he1 hA1 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha2 he2 hA2 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha3 he3 hA3 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha4 he4 hA4 (rg _ rfl _ _) (rg _ rfl _ _)) (.set hs0 (rg _ rfl _ _)))))
  refine ⟨_, l2wsq_join (l2weGeoL1 pLog) l2weGeoL2 (by simp [l2weGeoL1]) (by simp [l2weGeoL2]) I1
    tailI, ?_, ?_⟩
  · refine I1.keeps.trans ?_
    intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
  · intro i hi
    have hv : ∀ j : ℕ, (v 2 +' k j).val σm = σ0.loc 2 + j := by
      intro j; simp [Expr.val, Op.eval, h2m]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [Expr.val, Op.eval, h2m]


theorem l2weGeo_imeets {lim : Limits} {P : Program} {d entry pLog w n out : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hentry : P[entry]? = some (l2weGeoBody pLog)) (hLog : P[pLog]? = some log2Body)
    (hW : ((w+2*l2weDiv n+2*l2weSpan n+4 : ℕ) : ℤ) ≤ lim.word)
    (hDst : out+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    IMeets lim P entry d [(w : ℤ),(n : ℤ),(out : ℤ)] μ r (l2weGeoTime n) fun _ μ' r' =>
      (μ' out = (l2weSpan n : ℤ) ∧ μ' (out+1) = (w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ) ∧
      μ' (out+2) = (l2weRel n : ℤ) ∧ μ' (out+3) = (l2weDiv n : ℤ) ∧ SameOutside μ μ' out 4) ∧
      (r ⊆ r' ∧ ∀ i : ℕ, i < 4 → ((out+i : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ ∀ i : ℕ, i < 4 → ((out+i : ℕ) : ℤ) ∈ r')
    (l2weGeo_meets hentry hLog hW hDst hsw hd) ?_
  intro body o t hb he
  rw [hentry, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hr, hl⟩ := l2weGeo_live hLog he
  refine ⟨r', hI, hr, fun i hi => ?_⟩
  have := hl i hi
  simpa [frame] using this

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the two loops of the prelude

* `l2welPfx_iends`: the prefix table `pre[c+1] = pre[c]+lengths[c]` at `fr`;
* `l2welCnt_iends`: the count pass `Σ_j nr_j·nc_j`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2welPfx_iends {σ : State} {r : Set ℤ} {act : ℕ → ℕ} {fr lengths copies : ℕ}
    (h2 : σ.loc 2 = fr) (h11 : σ.loc 11 = lengths) (h12 : σ.loc 12 = copies)
    (m0 : σ.mem fr = 0) (l0 : (fr : ℤ) ∈ r)
    (hlen : ∀ i < copies, σ.mem (lengths+i) = act i)
    (llen : ∀ i < copies, ((lengths+i : ℕ) : ℤ) ∈ r) (hlt : lengths+copies ≤ fr)
    (hsp : fr+copies+1 ≤ lim.space) (hS : ∑ i ∈ Finset.range copies, act i ≤ lim.space) (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 20 (v 12)
        (.store (v 2 +' v 20 +' k 1) (M (v 2 +' v 20) +' M (v 11 +' v 20)))) σ r (50*copies+20)
      fun σ' r' => (∀ y, y ≠ 20 → σ'.loc y = σ.loc y) ∧
        (∀ i ≤ copies, σ'.mem (fr+i) = ((∑ j ∈ Finset.range i, act j : ℕ) : ℤ)) ∧
        (∀ z, (z < fr ∨ fr+copies+1 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
        ∀ i ≤ copies, ((fr+i : ℕ) : ℤ) ∈ r' := by
  have hcw : (copies : ℤ) ≤ lim.word := hA _ (by omega)
  refine IEnds.for (fun j σ' r' => (∀ y, y ≠ 20 → σ'.loc y = σ.loc y) ∧
      (∀ i ≤ j, σ'.mem (fr+i) = ((∑ t ∈ Finset.range i, act t : ℕ) : ℤ)) ∧
      (∀ z, (z < fr ∨ fr+j+1 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i ≤ j, ((fr+i : ℕ) : ℤ) ∈ r') copies 40 ?_ ?_ ?_ ?_ hcw (by simp only [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun i hi => ?_, fun z hz => ?_, le_rfl, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using m0
    · rfl
    · obtain rfl : i = 0 := by omega
      simpa using l0
  · rintro j σ1 r1 hj h20 ⟨i1, i2, i3, i4, i5⟩
    have g2 : σ1.loc 2 = fr := by rw [i1 2 (by omega)]; exact h2
    have g11 : σ1.loc 11 = lengths := by rw [i1 11 (by omega)]; exact h11
    have e0 : σ1.mem (fr+j) = ((∑ t ∈ Finset.range j, act t : ℕ) : ℤ) := i2 j le_rfl
    have e1 : σ1.mem (lengths+j) = act j := by
      rw [i3 _ (Or.inl (by omega))]; exact hlen j hj
    have hfa : ESR lim σ1 r1 (v 2 +' v 20 +' k 1) ((fr+j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var g2) (ESR.var h20) (hA _ (by omega))) (ESR.const (hA _ (by omega)))
        (hA _ (by omega))
    have hfj : ESR lim σ1 r1 (v 2 +' v 20) ((fr+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g2) (ESR.var h20) (hA _ (by omega))
    have hlj : ESR lim σ1 r1 (v 11 +' v 20) ((lengths+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g11) (ESR.var h20) (hA _ (by omega))
    have hsj : ∑ t ∈ Finset.range j, act t + act j ≤ lim.space := by
      rw [← Finset.sum_range_succ]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))) hS
    have hv : ESR lim σ1 r1 (M (v 2 +' v 20) +' M (v 11 +' v 20))
        ((∑ t ∈ Finset.range j, act t + act j : ℕ) : ℤ) :=
      ESR.addN (ESR.load hfj (by omega) e0 (i5 j le_rfl))
        (ESR.load hlj (by omega) e1 (i4 (llen j hj))) (hA _ (by omega))
    refine IEnds.l2vsStoreL (b := fr+j+1) hfa hv (by omega) (by simp only [Expr.cost]; omega)
      fun σ2 s1 s2 s3 => ?_
    refine ⟨by rw [s1]; exact h20, fun y hy => by simp [Function.update_apply, hy, s1, i1 y], ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = j+1
      · subst hij; show σ2.mem (fr+j+1) = _; rw [s2, Finset.sum_range_succ]
      · show σ2.mem (fr+i) = _; rw [s3 _ (by omega)]; exact i2 i (by omega)
    · intro z hz
      show σ2.mem z = _; rw [s3 z (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hij : i = j+1
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (i5 i (by omega))
  · rintro σ1 r1 - hI
    exact hI
  · rintro j σ1 r1 hj - ⟨i1, -⟩
    have : σ1.loc 12 = copies := by rw [i1 12 (by omega)]; exact h12
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

set_option maxHeartbeats 4000000 in
theorem l2welCnt_iends {σ : State} {r : Set ℤ} {nr nc : ℕ → ℕ} {tab t : ℕ}
    (h7 : σ.loc 7 = tab) (h8 : σ.loc 8 = t) (h23 : σ.loc 23 = 0)
    (hrow : ∀ j < t, σ.mem (tab+8*j+1) = nr j ∧ σ.mem (tab+8*j+3) = nc j)
    (lrow : ∀ j < t, ((tab+8*j+1 : ℕ) : ℤ) ∈ r ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ r)
    (hsp : tab+8*t+4 ≤ lim.space) (hS : ∑ j ∈ Finset.range t, nr j*nc j ≤ lim.space)
    (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 24 (v 8) (.set 25 (v 7 +' k 8 *' v 24) ;;
        .set 23 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3)))) σ r (50*t+20)
      fun σ' r' => σ'.loc 23 = ((∑ j ∈ Finset.range t, nr j*nc j : ℕ) : ℤ) ∧
        (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have htw : (t : ℤ) ≤ lim.word := hA _ (by omega)
  refine IEnds.for (fun j σ' r' => σ'.loc 23 = ((∑ q ∈ Finset.range j, nr q*nc q : ℕ) : ℤ) ∧
      (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 40
    ?_ ?_ ?_ ?_ htw (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using h23, fun y h1 h2 h3 => by simp [Function.update_apply, h2], rfl, rfl⟩
  · rintro j σ1 r1 hj h24 ⟨i1, i2, i3, i4⟩
    subst i4
    have g7 : σ1.loc 7 = tab := by rw [i2 7 (by omega) (by omega) (by omega)]; exact h7
    have hsj : ∑ q ∈ Finset.range j, nr q*nc q + nr j*nc j ≤ lim.space := by
      rw [← Finset.sum_range_succ]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))) hS
    have hnn : j*8 ≤ 8*t := by omega
    have e25 : ESR lim σ1 r1 (v 7 +' k 8 *' v 24) ((tab+8*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g7) (ESR.mulN (ESR.const (hA _ (by omega))) (ESR.var h24) (hA _ (by omega)))
        (hA _ (by omega))
    refine IEnds.setG e25 (by simp only [Expr.cost]; omega) fun σ2 a2 o2 n2 => ?_
    have g25 : σ2.loc 25 = ((tab+8*j : ℕ) : ℤ) := a2
    have g23 : σ2.loc 23 = ((∑ q ∈ Finset.range j, nr q*nc q : ℕ) : ℤ) := by
      rw [o2 23 (by omega)]; exact i1
    obtain ⟨m1, m3⟩ := hrow j hj
    obtain ⟨l1, l3⟩ := lrow j hj
    have e1 : ESR lim σ2 r1 (v 25 +' k 1) ((tab+8*j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var g25) (ESR.const (hA _ (by omega))) (hA _ (by omega))
    have e3 : ESR lim σ2 r1 (v 25 +' k 3) ((tab+8*j+3 : ℕ) : ℤ) :=
      ESR.addN (ESR.var g25) (ESR.const (hA _ (by omega))) (hA _ (by omega))
    have ev : ESR lim σ2 r1 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3))
        ((∑ q ∈ Finset.range j, nr q*nc q + nr j*nc j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g23) (ESR.mulN (ESR.load e1 (by omega) (by rw [n2, i3]; exact m1) l1)
        (ESR.load e3 (by omega) (by rw [n2, i3]; exact m3) l3) (hA _ (by omega))) (hA _ (by omega))
    refine IEnds.l2vsSetL ev (by simp only [Expr.cost]; omega) fun σ3 a3 o3 n3 => ?_
    have k24 : σ3.loc 24 = j := by rw [o3 24 (by omega), o2 24 (by omega)]; exact h24
    refine ⟨k24, ?_, fun y h1 h2 h3 => ?_, ?_, rfl⟩
    · simp only [Function.update_apply, if_neg (show (23 : ℕ) ≠ 24 by omega)]
      rw [a3, Finset.sum_range_succ]
    · simp only [Function.update_apply, if_neg h2]
      rw [o3 y h1, o2 y h3]; exact i2 y h1 h2 h3
    · show σ3.mem = σ.mem
      rw [n3, n2, i3]
  · rintro σ1 r1 - ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj - ⟨i1, i2, i3, i4⟩
    have : σ1.loc 8 = t := by rw [i2 8 (by omega) (by omega) (by omega)]; exact h8
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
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
# L2 writer, emit lists: the prelude

`l2welPre_iends`: from the frame `[0, r, fr]`, the prelude sets the registers `3 … 31`
(`L2welCfg.Regs`, `cur = L`, `acc = 0`) and writes the prefix table `pre[0 … copies]` at `fr`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Rows and columns of the plan rows, as functions of the job index. -/
def l2welNr {Mm k : ℕ} (D : List (L2WJob Mm k)) (j : ℕ) : ℕ := (D.map fun J => J.rows.length).getD j 0
def l2welNc {Mm k : ℕ} (D : List (L2WJob Mm k)) (j : ℕ) : ℕ := (D.map fun J => J.cols.length).getD j 0

theorem l2wel_sum_cnt {Mm k : ℕ} (D : List (L2WJob Mm k)) :
    ∑ j ∈ Finset.range D.length, l2welNr D j*l2welNc D j = (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp only [l2welNr, l2welNc, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, l2weCnt]
    ring

/-- The facts the prelude reads. -/
structure L2welIn (lim : Limits) {Mm k : ℕ} (c : L2welCfg Mm k) (σ : State) (r : Set ℤ) (act : ℕ → ℕ)
    (s p lo K : ℕ) : Prop where
  h1 : σ.loc 1 = c.r
  h2 : σ.loc 2 = c.fr
  m1 : σ.mem (c.r+1) = c.pr
  m3 : σ.mem (c.r+3) = c.lay
  m6 : σ.mem (c.r+6) = c.src
  m7 : σ.mem (c.r+7) = c.w
  mt1 : σ.mem (c.pr+1) = c.tab
  mt2 : σ.mem (c.pr+2) = c.t
  ml1 : σ.mem (c.lay+1) = c.hdr
  ml9 : σ.mem (c.lay+9) = c.lengths
  ml10 : σ.mem (c.lay+10) = c.stop
  mh1 : σ.mem (c.hdr+1) = c.copies
  ms0 : σ.mem c.stop = c.n
  ms5 : σ.mem (c.stop+5) = s
  ms6 : σ.mem (c.stop+6) = p
  ms9 : σ.mem (c.stop+9) = lo
  ms10 : σ.mem (c.stop+10) = ((lo+c.slab : ℕ) : ℤ)
  hlen : ∀ i < c.copies, σ.mem (c.lengths+i) = act i
  hrow : ∀ j < c.t, σ.mem (c.tab+8*j+1) = l2welNr c.D j ∧ σ.mem (c.tab+8*j+3) = l2welNc c.D j
  lr1 : ((c.r+1 : ℕ) : ℤ) ∈ r
  lr3 : ((c.r+3 : ℕ) : ℤ) ∈ r
  lr6 : ((c.r+6 : ℕ) : ℤ) ∈ r
  lr7 : ((c.r+7 : ℕ) : ℤ) ∈ r
  lpr1 : ((c.pr+1 : ℕ) : ℤ) ∈ r
  lpr2 : ((c.pr+2 : ℕ) : ℤ) ∈ r
  ll1 : ((c.lay+1 : ℕ) : ℤ) ∈ r
  ll9 : ((c.lay+9 : ℕ) : ℤ) ∈ r
  ll10 : ((c.lay+10 : ℕ) : ℤ) ∈ r
  lh1 : ((c.hdr+1 : ℕ) : ℤ) ∈ r
  ls0 : (c.stop : ℤ) ∈ r
  ls5 : ((c.stop+5 : ℕ) : ℤ) ∈ r
  ls6 : ((c.stop+6 : ℕ) : ℤ) ∈ r
  ls9 : ((c.stop+9 : ℕ) : ℤ) ∈ r
  ls10 : ((c.stop+10 : ℕ) : ℤ) ∈ r
  llen : ∀ i < c.copies, ((c.lengths+i : ℕ) : ℤ) ∈ r
  lrow : ∀ j < c.t, ((c.tab+8*j+1 : ℕ) : ℤ) ∈ r ∧ ((c.tab+8*j+3 : ℕ) : ℤ) ∈ r
  hr8 : c.r+8 ≤ c.fr
  hpr : c.pr+3 ≤ c.fr
  hlay : c.lay+11 ≤ c.fr
  hhdr : c.hdr+2 ≤ c.fr
  hstop : c.stop+11 ≤ c.fr
  hlt : c.lengths+c.copies ≤ c.fr
  htab : c.tab+8*c.t ≤ c.fr
  hS : c.S = ∑ i ∈ Finset.range c.copies, act i
  hM : Mm = Nat.clog 4 (s*p)
  hM4 : 4^Mm ≤ 2*c.n
  hK : ∀ j, j < K ↔ 1000*j < 10107*Mm
  hMK : Mm ≤ K
  hk : k = K-Mm
  hruns : c.runs = 2*K+1
  hsp : c.P0+c.L+c.n*c.n+2*c.n+c.runs+10107*Mm+1000*K+20000+(∑ i ∈ Finset.range c.copies, act i) ≤
    lim.space
  hlo : lo+c.slab ≤ lim.space
  hslab2 : 2*c.slab ≤ lim.space
  hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word

/-- The prelude time. -/
def l2welPreTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  12*Mm+10*K+60*c.copies+60*c.t+1000

/-- The output of the prelude. -/
def L2welPreOut {Mm k : ℕ} (c : L2welCfg Mm k) (act : ℕ → ℕ) (σ0 σ' : State) (r r' : Set ℤ) : Prop :=
  c.Regs σ' ∧ σ'.loc 28 = (c.L : ℤ) ∧ σ'.loc 31 = 0 ∧
  (∀ i ≤ c.copies, σ'.mem (c.fr+i) = ((∑ j ∈ Finset.range i, act j : ℕ) : ℤ)) ∧
  (∀ z, (z < c.fr ∨ c.fr+c.copies+1 ≤ z) → σ'.mem z = σ0.mem z) ∧ r ⊆ r' ∧
  ∀ i ≤ c.copies, ((c.fr+i : ℕ) : ℤ) ∈ r'

set_option maxHeartbeats 32000000 in
theorem l2welPre_iends {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) {act : ℕ → ℕ} {s p lo K : ℕ}
    (hb4 : P[b+4]? = some pcClog4Body) (hb5 : P[b+5]? = some pcCeilBody) (hd : d < lim.depth)
    (I : L2welIn lim c σ r act s p lo K) :
    IEnds lim P d (l2welPre b) σ r (l2welPreTime c K) (fun σ' r' => L2welPreOut c act σ σ' r r') := by
  obtain ⟨h1,h2,m1,m3,m6,m7,mt1,mt2,ml1,ml9,ml10,mh1,ms0,ms5,ms6,ms9,ms10,hlen,hrow,lr1,lr3,lr6,lr7,
    lpr1,lpr2,ll1,ll9,ll10,lh1,ls0,ls5,ls6,ls9,ls10,llen,lrow,hr8,hpr,hlay,hhdr,hstop,hlt,htab,hS,
    hM,hM4,hK,hMK,hk,hruns,hsp,hlo',hslab2,hA⟩ := I
  have hL : c.L = c.fr+c.copies+1+4+4*c.t := rfl
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hw : c.width = 2*c.slab*c.S := rfl
  have hP0 : c.P0 = c.base+11*c.t+k*c.width := rfl
  have hbase : c.base = 128+2*c.sigma+c.width := rfl
  have hW : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := hA
  have hLs : c.L ≤ lim.space := by omega
  have hfrL : c.fr ≤ c.L := by omega
  unfold l2welPre l2welPreTime
  -- the registers 3 … 14
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [h1]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) m1 lr1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 3 (by omega))) (hW _ (by omega))) (by omega) m3 lr3)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 6 (by omega))) (hW _ (by omega))) (by omega) m6 lr6)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 7 (by omega))) (hW _ (by omega))) (by omega) m7 lr7)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.pr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) mt1 lpr1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.pr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 2 (by omega))) (hW _ (by omega))) (by omega) mt2 lpr2)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 10 (by omega))) (hW _ (by omega))) (by omega) ml10 ll10)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) ml1 ll1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 9 (by omega))) (hW _ (by omega))) (by omega) ml9 ll9)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.hdr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) mh1 lh1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply]))
    (by omega) ms0 ls0) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.mulN (ESR.var (z := (c.n : ℤ)) (by simp [Function.update_apply]))
    (ESR.var (z := (c.n : ℤ)) (by simp [Function.update_apply])) (hW _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  -- M = clog₄ (s p)
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb4 (hW _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG hclog (.cons (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ))
      (by simp [Function.update_apply])) (ESR.const (hW 5 (by omega))) (hW _ (by omega)))
      (by omega) ms5 ls5)
    (.cons (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply]))
      (ESR.const (hW 6 (by omega))) (hW _ (by omega))) (by omega) ms6 ls6) .nil)) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun ret μ1 r1 ⟨e1, e2, e3⟩ σ1 a1 o1 n1 => ?_
  subst e2
  have g1 : σ1.loc 15 = Mm := by rw [a1, e1]
  have hm1 : σ1.mem = σ.mem := n1
  have hceil := l2wbk_ceil_imeets (P := P) (d := d+1) (p := b+5) (M := Mm) (T := K)
    (B := 10107*Mm+1000*K+20000) (μ := σ1.mem) (r := r1) hb5 (hW _ (by omega)) hK (by omega)
    (by omega) (by omega)
  refine IEnds.callG hceil (.cons (ESR.var g1) .nil) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun ret' μ2 r2 ⟨f1, f2, f3⟩ σ2 b1 o2 n2 => ?_
  subst f2
  have g16 : σ2.loc 16 = K := by rw [b1, f1]
  have hm2 : σ2.mem = σ.mem := by rw [n2, hm1]
  have rr : r ⊆ r2 := e3.trans f3
  have gl : ∀ y, y ≠ 15 → y ≠ 16 → σ2.loc y = σ.loc y ∨ y ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ) :=
    fun y h15 h16 => by
      by_cases hy : y ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ)
      · exact Or.inr hy
      · left; rw [o2 y h16, o1 y h15]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        simp [Function.update_apply, hy]
  have fr1 : σ2.loc 1 = c.r := by
    rw [o2 1 (by omega), o1 1 (by omega)]; simp [Function.update_apply, h1]
  have fr2 : σ2.loc 2 = c.fr := by
    rw [o2 2 (by omega), o1 2 (by omega)]; simp [Function.update_apply, h2]
  have fr3 : σ2.loc 3 = c.pr := by
    rw [o2 3 (by omega), o1 3 (by omega)]; simp [Function.update_apply]
  have fr4 : σ2.loc 4 = c.lay := by
    rw [o2 4 (by omega), o1 4 (by omega)]; simp [Function.update_apply]
  have fr5 : σ2.loc 5 = c.src := by
    rw [o2 5 (by omega), o1 5 (by omega)]; simp [Function.update_apply]
  have fr6 : σ2.loc 6 = c.w := by
    rw [o2 6 (by omega), o1 6 (by omega)]; simp [Function.update_apply]
  have fr7 : σ2.loc 7 = c.tab := by
    rw [o2 7 (by omega), o1 7 (by omega)]; simp [Function.update_apply]
  have fr8 : σ2.loc 8 = c.t := by
    rw [o2 8 (by omega), o1 8 (by omega)]; simp [Function.update_apply]
  have fr9 : σ2.loc 9 = c.stop := by
    rw [o2 9 (by omega), o1 9 (by omega)]; simp [Function.update_apply]
  have fr10 : σ2.loc 10 = c.hdr := by
    rw [o2 10 (by omega), o1 10 (by omega)]; simp [Function.update_apply]
  have fr11 : σ2.loc 11 = c.lengths := by
    rw [o2 11 (by omega), o1 11 (by omega)]; simp [Function.update_apply]
  have fr12 : σ2.loc 12 = c.copies := by
    rw [o2 12 (by omega), o1 12 (by omega)]; simp [Function.update_apply]
  have fr13 : σ2.loc 13 = c.n := by
    rw [o2 13 (by omega), o1 13 (by omega)]; simp [Function.update_apply]
  have fr14 : σ2.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by
    rw [o2 14 (by omega), o1 14 (by omega)]; simp [Function.update_apply]
  have fr15 : σ2.loc 15 = Mm := by rw [o2 15 (by omega)]; exact g1
  have hsm : σ2.mem = σ.mem := hm2
  clear gl
  have fr16 : σ2.loc 16 = K := g16
  -- 17 k, 18 runs, 19 slab
  refine IEnds.setE (r := r2) (z := ((k : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · rw [hk]
    exact ESR.subN (ESR.var (z := (K : ℤ)) (by simp [fr16])) (ESR.var (z := (Mm : ℤ)) (by simp [fr15]))
      hMK (hW _ (by omega))
  refine IEnds.setE (r := r2) (z := ((c.runs : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · rw [hruns]
    exact ESR.addN (ESR.mulN (ESR.const (hW 2 (by omega)))
      (ESR.var (z := (K : ℤ)) (by simp [Function.update_apply, fr16])) (hW _ (by omega)))
      (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  have hlo : lo ≤ lo+c.slab := Nat.le_add_right _ _

  refine IEnds.setE (r := r2) (z := ((c.slab : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · have e := Nat.add_sub_cancel_left (n := lo) (m := c.slab)
    rw [← e]
    exact ESR.subN
      (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply, fr9]))
        (ESR.const (hW 10 (by omega))) (hW _ (by omega))) (by omega) (by show σ2.mem _ = _; rw [hsm]; exact ms10)
        (rr ls10))
      (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply, fr9]))
        (ESR.const (hW 9 (by omega))) (hW _ (by omega))) (by omega) (by show σ2.mem _ = _; rw [hsm]; exact ms9)
        (rr ls9)) hlo (hW _ (by omega))
  -- pre[0] := 0
  refine IEnds.storeG (b := c.fr) (z := ((0 : ℕ) : ℤ)) (ESR.var (z := (c.fr : ℤ))
      (by simp [Function.update_apply, fr2])) (ESR.const (hW 0 (by omega))) (by omega)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ3 a3 m3' o3' => ?_
  have s2 : σ3.loc 2 = c.fr := by rw [a3]; simp [Function.update_apply, fr2]
  have s11 : σ3.loc 11 = c.lengths := by rw [a3]; simp [Function.update_apply, fr11]
  have s12 : σ3.loc 12 = c.copies := by rw [a3]; simp [Function.update_apply, fr12]
  have hmem3 : ∀ z, z ≠ c.fr → σ3.mem z = σ.mem z := fun z hz => by
    rw [o3' z hz]; exact congrFun hsm z
  have hS' : ∑ i ∈ Finset.range c.copies, act i ≤ lim.space := by omega
  refine IEnds.seq (50*c.copies+20) (l2welPfx_iends (act := act) (fr := c.fr) (lengths := c.lengths)
    (copies := c.copies) s2 s11 s12 (by rw [m3']; rfl) (Set.mem_insert _ _)
    (fun i hi => by rw [hmem3 _ (by omega)]; exact hlen i hi)
    (fun i hi => Set.mem_insert_of_mem _ (rr (llen i hi))) hlt (by omega) hS' hA) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro σ4 r4 ⟨q1, q2, q3, q4, q5⟩
  have rr4 : r ⊆ r4 := rr.trans ((Set.subset_insert _ _).trans q4)
  have hmem4' : ∀ z, (z < c.fr ∨ c.fr+c.copies+1 ≤ z) → σ4.mem z = σ.mem z := fun z hz => by
    rw [q3 z hz, hmem3 z (by omega)]
  have hmem4 : ∀ z, z < c.fr → σ4.mem z = σ.mem z := fun z hz => hmem4' z (Or.inl hz)
  have g1 : σ4.loc 1 = c.r := by rw [q1 1 (by omega), a3]; simp [Function.update_apply, fr1]
  have g2 : σ4.loc 2 = c.fr := by rw [q1 2 (by omega), a3]; simp [Function.update_apply, fr2]
  have g3 : σ4.loc 3 = c.pr := by rw [q1 3 (by omega), a3]; simp [Function.update_apply, fr3]
  have g4 : σ4.loc 4 = c.lay := by rw [q1 4 (by omega), a3]; simp [Function.update_apply, fr4]
  have g5 : σ4.loc 5 = c.src := by rw [q1 5 (by omega), a3]; simp [Function.update_apply, fr5]
  have g6 : σ4.loc 6 = c.w := by rw [q1 6 (by omega), a3]; simp [Function.update_apply, fr6]
  have g7 : σ4.loc 7 = c.tab := by rw [q1 7 (by omega), a3]; simp [Function.update_apply, fr7]
  have g8 : σ4.loc 8 = c.t := by rw [q1 8 (by omega), a3]; simp [Function.update_apply, fr8]
  have g11 : σ4.loc 11 = c.lengths := by rw [q1 11 (by omega), a3]; simp [Function.update_apply, fr11]
  have g12 : σ4.loc 12 = c.copies := by rw [q1 12 (by omega), a3]; simp [Function.update_apply, fr12]
  have g14 : σ4.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by
    rw [q1 14 (by omega), a3]; simp [Function.update_apply, fr14]
  have g17 : σ4.loc 17 = k := by rw [q1 17 (by omega), a3]; simp [Function.update_apply]
  have g18 : σ4.loc 18 = c.runs := by rw [q1 18 (by omega), a3]; simp [Function.update_apply]
  have g19 : σ4.loc 19 = c.slab := by rw [q1 19 (by omega), a3]; simp [Function.update_apply]
  clear q1 a3 o3' m3' hmem3 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 fr13 fr14 fr15 fr16
    s2 s11 s12 o2 o1 n1 n2 hm1 hm2 hsm
  have hSS : ((∑ j ∈ Finset.range c.copies, act j : ℕ) : ℤ) = ((c.S : ℕ) : ℤ) := by rw [hS]
  -- 21 S, 22 width, 23 σ := 0
  refine IEnds.setE (r := r4) (z := ((c.S : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.load (ESR.addN (ESR.var (z := (c.fr : ℤ)) g2) (ESR.var (z := (c.copies : ℤ)) g12)
      (hW _ (by omega))) (by omega) (by rw [← hSS]; exact q2 _ le_rfl) (q5 _ le_rfl)
  refine IEnds.setE (r := r4) (z := ((c.width : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.mulN (ESR.mulN (ESR.const (hW 2 (by omega)))
      (ESR.var (z := (c.slab : ℤ)) (by simp [Function.update_apply, g19])) (hW _ (by omega)))
      (ESR.var (z := (c.S : ℤ)) (by simp [Function.update_apply])) (hW _ (by omega))
  refine IEnds.setE (r := r4) (z := ((0 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.const (hW 0 (by omega))
  have hsum : ∑ j ∈ Finset.range c.t, l2welNr c.D j * l2welNc c.D j = c.sigma := l2wel_sum_cnt c.D
  have hsig : c.sigma ≤ lim.space := by omega
  refine IEnds.seq (50*c.t+20) (l2welCnt_iends (nr := l2welNr c.D) (nc := l2welNc c.D) (tab := c.tab)
    (t := c.t) (by simp [Function.update_apply, g7]) (by simp [Function.update_apply, g8])
    (by simp [Function.update_apply]) (fun j hj => ?_) (fun j hj => ?_) (by omega)
    (by rw [hsum]; exact hsig) hA) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · obtain ⟨a, b⟩ := hrow j hj
    exact ⟨by show σ4.mem _ = _; rw [hmem4 _ (by omega)]; exact a,
      by show σ4.mem _ = _; rw [hmem4 _ (by omega)]; exact b⟩
  · exact ⟨rr4 (lrow j hj).1, rr4 (lrow j hj).2⟩
  rintro σ5 r5 ⟨cn1, cn2, cn3, cn4⟩
  subst cn4
  rw [hsum] at cn1
  have f1 : σ5.loc 1 = c.r := by rw [cn2 1 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g1]
  have f2 : σ5.loc 2 = c.fr := by rw [cn2 2 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g2]
  have f3 : σ5.loc 3 = c.pr := by rw [cn2 3 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g3]
  have f4 : σ5.loc 4 = c.lay := by rw [cn2 4 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g4]
  have f5 : σ5.loc 5 = c.src := by rw [cn2 5 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g5]
  have f6 : σ5.loc 6 = c.w := by rw [cn2 6 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g6]
  have f7 : σ5.loc 7 = c.tab := by rw [cn2 7 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g7]
  have f8 : σ5.loc 8 = c.t := by rw [cn2 8 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g8]
  have f11 : σ5.loc 11 = c.lengths := by rw [cn2 11 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g11]
  have f12 : σ5.loc 12 = c.copies := by rw [cn2 12 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g12]
  have f14 : σ5.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by rw [cn2 14 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g14]
  have f17 : σ5.loc 17 = k := by rw [cn2 17 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g17]
  have f18 : σ5.loc 18 = c.runs := by rw [cn2 18 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g18]
  have f21 : σ5.loc 21 = c.S := by rw [cn2 21 (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  have f22 : σ5.loc 22 = c.width := by rw [cn2 22 (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  have f23 : σ5.loc 23 = c.sigma := cn1
  have hm5 : σ5.mem = σ4.mem := cn3
  -- 26 … 31
  refine IEnds.setE (r := r5) (z := ((c.G : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.var (z := (c.fr : ℤ)) f2) (ESR.var (z := (c.copies : ℤ)) f12)
      (hW _ (by omega))) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.src2 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.var (z := (c.G : ℤ)) (by simp [Function.update_apply]))
      (ESR.const (hW 4 (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.L : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.var (z := (c.src2 : ℤ)) (by simp [Function.update_apply]))
      (ESR.mulN (ESR.const (hW 4 (by omega))) (ESR.var (z := (c.t : ℤ)) (by simp [Function.update_apply, f8]))
        (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.base : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.const (hW 128 (by omega)))
      (ESR.mulN (ESR.const (hW 2 (by omega))) (ESR.var (z := (c.sigma : ℤ)) (by simp [Function.update_apply, f23]))
        (hW _ (by omega))) (hW _ (by omega)))
      (ESR.var (z := (c.width : ℤ)) (by simp [Function.update_apply, f22])) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.P0 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.var (z := (c.base : ℤ)) (by simp [Function.update_apply]))
      (ESR.mulN (ESR.const (hW 11 (by omega))) (ESR.var (z := (c.t : ℤ)) (by simp [Function.update_apply, f8]))
        (hW _ (by omega))) (hW _ (by omega)))
      (ESR.mulN (ESR.var (z := (k : ℤ)) (by simp [Function.update_apply, f17]))
        (ESR.var (z := (c.width : ℤ)) (by simp [Function.update_apply, f22])) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.l2vsSetL (ESR.const (n := 0) (hW 0 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ' a o n => ?_
  have hmf : σ'.mem = σ4.mem := by
    have : σ'.mem = σ5.mem := n
    rw [this, hm5]
  refine ⟨⟨(by rw [o 1 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 2 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 3 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 4 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 5 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 6 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 7 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 8 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 11 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 14 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]),
    (by rw [o 17 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 18 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 21 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 22 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 26 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 27 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 29 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 30 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22])⟩,
    (by rw [o 28 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), by rw [a]; rfl, fun i hi => by rw [hmf]; exact q2 i hi, fun z hz => by rw [hmf]; exact hmem4' z hz,
    rr4.trans (le_refl _), fun i hi => q5 i hi⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the walk (sub-skeleton)

The walk `for 32 < t: l2welRound b` visits job `j = t-1-i` in round `i`. Its inputs are the
per-job data `L2welData` (row/column/group pointers and the words they point at) and the walk facts
`L2welWF` (all at addresses `< fr`, so the prelude keeps them). For job `j`:

* `cnt = nrF j·ncF j`, `cur = reqPtr j = L+2·Σ_{i>j} cnt_i`, `acc = accF w j = Σ_{i>j} blk_i`;
* the arena start `stF w j = P0+acc+cnt+6+bits` and `obF w j = stF w j+l2weRel depth`;
* the per-job writer is called on `jcfg w E j` (`L2wejCfg`), so the lists are
  `reqF w E j e = reqV (e/nc) (e%nc)` and `offF w E j e = offV (e/nc) (e%nc)`.

## Parts

* `l2welRound_iends` (native, L): one round, `L2welInv i → L2welInv (i+1)`.
* `l2welWalk_iends` (native, M): the loop (`IEnds.forVar`, `j = t-1-i`).
* `l2welRec_iends` (native, S): the record at `cur = L+2σ`.
* `l2welBody_iends` (native, M): prelude ⋙ walk ⋙ record, from the three above and
  `l2welPre_iends`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The per-job data that the walk reads (functions of the job index `j`; `pre`, `act` of the copy
index). `side` is `0/1`. -/
structure L2welData where
  rp : ℕ → ℕ
  cp : ℕ → ℕ
  gp : ℕ → ℕ
  rowv : ℕ → ℕ → ℕ
  c0 : ℕ → ℕ → ℕ
  c1 : ℕ → ℕ → ℕ
  c2 : ℕ → ℕ → ℕ
  run : ℕ → ℕ
  side : ℕ → ℕ
  pre : ℕ → ℕ
  act : ℕ → ℕ

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

def nrF (j : ℕ) : ℕ := l2welNr c.D j
def ncF (j : ℕ) : ℕ := l2welNc c.D j
def depF (j : ℕ) : ℕ := (c.D.map (·.depth)).getD j 0

/-- The blocks of the jobs after `j` (allocated before it). -/
def accF (w j : ℕ) : ℕ := ((c.D.drop (j+1)).map (l2weBlk w)).sum

/-- The arena start of job `j` and the output trace base `ob`. -/
def stF (w j : ℕ) : ℕ := c.P0+c.accF w j+c.nrF j*c.ncF j+6+l2weBits w (c.depF j)
def obF (w j : ℕ) : ℕ := c.stF w j+l2weRel (c.depF j)

/-- The configuration of the per-job writer for job `j`. -/
def jcfg (w : ℕ) (E : L2welData) (j : ℕ) : L2wejCfg where
  req := c.reqPtr j
  off := c.offPtr j
  ob := c.obF w j
  rp := E.rp j
  nr := c.nrF j
  cp := E.cp j
  nc := c.ncF j
  run := E.run j
  side := E.side j
  nn := c.n*c.n
  runs := c.runs
  S := c.S
  lengths := c.lengths
  pre := c.fr
  rowv := E.rowv j
  c0 := E.c0 j
  c1 := E.c1 j
  c2 := E.c2 j
  preV := E.pre
  act := E.act

/-- The request and offset words of entry `e` of job `j`. -/
def reqF (w : ℕ) (E : L2welData) (j e : ℕ) : ℤ := ((c.jcfg w E j).reqV (e/c.ncF j) (e%c.ncF j) : ℤ)
def offF (w : ℕ) (E : L2welData) (j e : ℕ) : ℤ := ((c.jcfg w E j).offV (e/c.ncF j) (e%c.ncF j) : ℤ)

end L2welCfg

/-- (walk) The facts the walk reads, at memory `μ` and live set `live`: everything lies below `fr`
(so the prelude, which writes `[fr, fr+copies]`, keeps it). -/
structure L2welWF (lim : Limits) {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (μ : ℕ → ℤ)
    (live : Set ℤ) : Prop where
  row : ∀ j < c.t, μ (c.tab+8*j) = E.rp j ∧ μ (c.tab+8*j+1) = c.nrF j ∧ μ (c.tab+8*j+2) = E.cp j ∧
    μ (c.tab+8*j+3) = c.ncF j ∧ μ (c.tab+8*j+4) = c.depF j ∧ μ (c.tab+8*j+5) = E.gp j
  rowL : ∀ j < c.t, ∀ q < 6, ((c.tab+8*j+q : ℕ) : ℤ) ∈ live
  htab : c.tab+8*c.t ≤ c.fr
  grp : ∀ j < c.t, μ (E.gp j+4) = E.run j ∧ μ (E.gp j+5) = E.side j ∧
    ((E.gp j+4 : ℕ) : ℤ) ∈ live ∧ ((E.gp j+5 : ℕ) : ℤ) ∈ live ∧ E.gp j+6 ≤ c.fr
  srcL : ∀ j < c.t, ((c.src+4*j : ℕ) : ℤ) ∈ live ∧ ((c.src+4*j+1 : ℕ) : ℤ) ∈ live
  hsrc : c.src+4*c.t ≤ c.fr
  rows : ∀ j < c.t, ∀ a < c.nrF j, μ (E.rp j+a) = E.rowv j a ∧ ((E.rp j+a : ℕ) : ℤ) ∈ live ∧
    E.rp j+a < c.fr
  cols : ∀ j < c.t, ∀ b < c.ncF j, μ (E.cp j+3*b) = E.c0 j b ∧ μ (E.cp j+3*b+1) = E.c1 j b ∧
    μ (E.cp j+3*b+2) = E.c2 j b ∧ ((E.cp j+3*b : ℕ) : ℤ) ∈ live ∧ ((E.cp j+3*b+1 : ℕ) : ℤ) ∈ live ∧
    ((E.cp j+3*b+2 : ℕ) : ℤ) ∈ live ∧ E.cp j+3*b+2 < c.fr
  c1lt : ∀ j < c.t, ∀ b < c.ncF j, E.c1 j b < c.copies
  lens : ∀ q < c.copies, μ (c.lengths+q) = E.act q ∧ ((c.lengths+q : ℕ) : ℤ) ∈ live
  hlen : c.lengths+c.copies ≤ c.fr
  pos : ∀ j < c.t, 0 < c.nrF j ∧ 0 < c.ncF j
  runs1 : 1 ≤ c.runs
  sw : (lim.space : ℤ) ≤ lim.word
  wO : (l2weO : ℤ) ≤ lim.word
  bits : ∀ j < c.t, Nat.log 2 (l2weDiv (c.depF j))+2 ≤ c.w
  wGeo : ∀ j < c.t, ((c.w+2*l2weDiv (c.depF j)+2*l2weSpan (c.depF j)+4 : ℕ) : ℤ) ≤ lim.word
  wTop : ((c.P0+(c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) ≤ lim.word
  wOff : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).offV a b : ℤ) ≤ lim.word
  wQ : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).Q a b : ℤ) ≤ lim.word
  wReq : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).reqV a b : ℤ) ≤ lim.word
  hsp : c.L+2*c.sigma+8 ≤ lim.space

/-! ## Times -/

/-- The steps of round `j` (job `j`). -/
def l2welRoundTime {Mm k : ℕ} (c : L2welCfg Mm k) (j : ℕ) : ℕ :=
  l2weGeoTime (c.depF j)+l2wejTime (c.nrF j) (c.ncF j)+400

/-- The steps of the walk. -/
def l2welWalkTime {Mm k : ℕ} (c : L2welCfg Mm k) : ℕ :=
  ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8)+6

/-- The steps of the body. -/
def l2welBodyTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  l2welPreTime c K+l2welWalkTime c+100

/-- The walk time as a sum over the jobs. -/
def l2welDTime {Mm k : ℕ} (D : List (L2WJob Mm k)) : ℕ :=
  (D.map fun J => l2weGeoTime J.depth+l2wejTime J.rows.length J.cols.length+408).sum

/-! ## The output of the body -/

/-- After the body (from `σ0`, live set `r0`): the record at `L+2σ`, the memory below `fr` kept,
the fresh `src` rows and the lists. -/
def L2welBodyOut {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (σ0 : State) (r0 : Set ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 0 = ((c.L+2*c.sigma : ℕ) : ℤ) ∧
  Seg σ'.mem (c.L+2*c.sigma) [((c.L+2*c.sigma+8 : ℕ) : ℤ),(c.pr : ℤ),σ0.mem (c.r+2),(c.lay : ℤ),
    σ0.mem (c.r+4),σ0.mem (c.r+5),(c.src2 : ℤ),(c.w : ℤ)] ∧
  oracleLightDenseSpan r' (c.L+2*c.sigma) 8 ∧
  (∀ z < c.fr, σ'.mem z = σ0.mem z) ∧ r0 ⊆ r' ∧
  ∀ j < c.t,
    Seg σ'.mem (c.src2+4*j) [σ0.mem (c.src+4*j),σ0.mem (c.src+4*j+1),(c.reqPtr j : ℤ),(c.offPtr j : ℤ)] ∧
    oracleLightDenseSpan r' (c.src2+4*j) 4 ∧
    oracleLightDenseSpan r' (c.reqPtr j) (c.nrF j*c.ncF j) ∧
    oracleLightDenseSpan r' (c.offPtr j) (c.nrF j*c.ncF j) ∧
    ∀ e < c.nrF j*c.ncF j, σ'.mem (c.reqPtr j+e) = c.reqF c.w E j e ∧
      σ'.mem (c.offPtr j+e) = c.offF c.w E j e

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (round, native L) One round of the walk: job `j = t-1-i`. -/
def l2welRound_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {i : ℕ} (hi : i < c.t) {σ : State} {r : Set ℤ} (h32 : σ.loc 32 = i)
    (hI : L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) i σ r) (_ :
    IEnds lim P d (l2welRound b) σ r (l2welRoundTime c (c.t-1-i)) fun σ' r' =>
      σ'.loc 32 = i ∧ L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) (i+1) σ' r') :
    Prop := True

set_option linter.unusedVariables false in
/-- (walk, native M) The loop, from `L2welInv 0` to `L2welInv t`. -/
def l2welWalk_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {σ : State} {r : Set ℤ} (hI : L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) 0 σ r) (_ :
    IEnds lim P d (Stmt.for 32 (v 8) (l2welRound b)) σ r (l2welWalkTime c) fun σ' r' =>
      L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) c.t σ' r') :
    Prop := True


set_option linter.unusedVariables false in
/-- (body, native M) The prelude, the walk and the record. -/
def l2welBody_iends.stmt {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) {s p lo K : ℕ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hb4 : P[b+4]? = some pcClog4Body)
    (hb5 : P[b+5]? = some pcCeilBody) (hd : d+1 < lim.depth)
    (I : L2welIn lim c σ r E.act s p lo K) (F : L2welWF lim c E σ.mem r)
    (hpre : ∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i)
    (l2 : ((c.r+2 : ℕ) : ℤ) ∈ r) (l4 : ((c.r+4 : ℕ) : ℤ) ∈ r) (l5 : ((c.r+5 : ℕ) : ℤ) ∈ r) (_ :
    IEnds lim P d (l2welBody b) σ r (l2welBodyTime c K) (L2welBodyOut c E σ r)) :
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
# L2 writer, emit lists: the stage glue (sub-skeleton)

## Need

`w = l2weWid pars`; word `4·(2^w)²+4·2^w+16` (as `frontierL2WE_tiles`), cells `64·2^w` (every
allocated or addressed quantity, `P0 ≤ hi < 2^(w-1)` by `l2et_hi_done`, is below `2^w`), depth `3`
(body → geo → log₂).

## Parts

* `l2wel_decode` (glue, L): from the unpacked `L2WEPanels` and the need, the configuration `c`, the
  data `E`, `L2welIn` (prelude facts, with `K = pcW`), `L2welWF` (walk facts: plan rows, groups,
  lengths, word bounds via `l2et_hi_done`, bits `log₂(scale^d)+2 ≤ w`, `c₁ < copies` from
  `L2WPlanGood` clause 2), and the identities `reqF = l2weReq` (`l2we_target_eq`,
  `l2we_packed_eq`) and `offF = l2weOff` (`l2we_idx_eq`, `l2we_rel_eq`).
* `l2wel_post` (glue, M): the body output gives `L2WELists` (kept data transported, the fresh `src''`
  with `L2WEAlloc`/`L2WEApart`).
* `l2wel_clockFits` (math, M): the body time fits `h2Clock` (`Σ cnt ≤ outer·l2Packed`
  (`l2w_entries_le`, `l2w_entriesFits_done`), geo time and overhead per job via `hPanel`,
  `copies ≤ …`).
* `l2welNeed_poly` (math, S): `PolyNeedN l2welNeed`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The need of the lists stage. -/
def l2welNeed (pars : List ℕ) : Need :=
  ⟨4*(2^l2weWid pars)^2+4*2^l2weWid pars+16,64*2^l2weWid pars,3⟩

/-- `L2WEPanels` with its witnesses named. -/
def L2welPanelsAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp)))
    (aPtr bPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ),(src : ℤ),
      (l2weWid (foldedScratchOracleTask.pars x) : ℤ)] ∧
  oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ r₀ ≤ r ∧
  L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀ ∧
  L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr ∧ L2WEBPtr D mem bt bPtr ∧
  L2WEApart D src aPtr reqPtr offPtr ∧ L2WEAAt x hp hn source plan D mem aPtr

/-- The identities of the lists. -/
def L2welIds (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (D : List (L2WJob (mid x hp) (outer x hp))) :
    Prop :=
  ∀ j (hj : j < D.length), ∀ e < l2weCnt D[j],
    c.reqF c.w E j e = l2weReq x hp plan D[j] e ∧
    c.offF c.w E j e = l2weOff x hp (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j D[j] e

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (decode, glue L) The configuration, the data, the prelude and walk facts, and the identities. -/
def l2wel_decode.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ d : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hOk : (l2welNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) (_ :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      (∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i) ∧
      ((r+2 : ℕ) : ℤ) ∈ live ∧ ((r+4 : ℕ) : ℤ) ∈ live ∧ ((r+5 : ℕ) : ℤ) ∈ live ∧
      c.L+2*c.sigma+8 ≤ fr+(l2welNeed (foldedScratchOracleTask.pars x)).cells ∧
      L2welIds x hp plan c E D) :
    Prop := True

set_option linter.unusedVariables false in
/-- (post, glue M) The output of the body gives `L2WELists`. -/
def l2wel_post.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (hr : c.r = r) (hfr : c.fr = fr)
    (hpr : c.pr = pr) (hlay : c.lay = gh.lay) (hsrc : c.src = src) (hD : c.D = D)
    (hw : c.w = l2weWid (foldedScratchOracleTask.pars x)) (hid : L2welIds x hp plan c E D)
    {σ' : State} {live' : Set ℤ}
    (hOut : L2welBodyOut c E ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live σ' live') (_ :
    L2WELists ps lim x hp hn source plan gh σ'.mem live' (c.L+2*c.sigma) (c.L+2*c.sigma+8)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (clock, math M) The body time fits the H2 clock. -/
def l2wel_clockFits.stmt (pairC : ℕ) (hPanel : L2WPanelFits pairC) (_ : ∃ (Kc Nc : ℕ) (g : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
      (D : List (L2WJob (mid x hp) (outer x hp))), PlanGood x hp plan pairC →
      L2WPlanOut x hp hn source plan D →
      12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
        h2Clock Kc Nc g (foldedScratchOracleTask.pars x)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (need, math S) -/
def l2welNeed_poly.stmt (_ : PolyNeedN l2welNeed) :
    Prop := True

/-! ## Composition -/

theorem l2welBodyTime_le {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) :
    l2welBodyTime c K ≤ 12*Mm+10*K+60*c.copies+60*c.t+1200+l2welDTime c.D := by
  have h : ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8) = l2welDTime c.D := by
    unfold l2welDTime l2welRoundTime L2welCfg.t L2welCfg.depF L2welCfg.nrF L2welCfg.ncF l2welNr l2welNc
    generalize c.D = D
    induction D with
    | nil => simp
    | cons J D ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [List.map_cons,List.getD_cons_succ,List.getD_cons_zero,List.sum_cons]
      rw [← ih]
      ring
  unfold l2welBodyTime l2welWalkTime l2welPreTime
  omega

theorem l2welPanels_unpack {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WEPanels ps lim x hp hn source plan gh mem live r fr) :
    ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
      L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
        offPtr := by
  obtain ⟨h1,h2,pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h3⟩ := h
  exact ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h1,h2,h3⟩

theorem l2welLib_get {P : Program} {base : ℕ} (h : Installed P base (l2welLib base)) :
    P[base+0]? = some (l2welBody base) ∧ P[base+1]? = some (l2weGeoBody (base+3)) ∧
    P[base+2]? = some l2wejBody ∧ P[base+3]? = some log2Body ∧ P[base+4]? = some pcClog4Body ∧
    P[base+5]? = some pcCeilBody :=
  ⟨h 0 (by simp [l2welLib]),h 1 (by simp [l2welLib]),h 2 (by simp [l2welLib]),
    h 3 (by simp [l2welLib]),h 4 (by simp [l2welLib]),h 5 (by simp [l2welLib])⟩

set_option maxHeartbeats 4000000 in
/-- (composition) `frontierL2WE_lists` from the parts. -/
theorem frontierL2WE_lists_of (hBody : stub_pi% @l2welBody_iends.stmt)
    (hDec : stub_pi% @l2wel_decode.stmt) (hPost : stub_pi% @l2wel_post.stmt)
    (hClk : stub_pi% @l2wel_clockFits.stmt) (hNeed : stub_pi% @l2welNeed_poly.stmt) :
    stub_pi% @frontierL2WE_lists.stmt := by
  intro ps hPanel
  obtain ⟨Kc,Nc,g,hC⟩ := hClk ps.pairC hPanel
  refine ⟨{
    lib := l2welLib
    entry := 0
    K := Kc
    N := Nc
    g := g
    need := l2welNeed
    need_poly := hNeed
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2welLib_get hInst
  obtain ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,hP⟩ := l2welPanels_unpack hPre
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,hK,I,F,hpre,l2,l4,l5,hcells,hid⟩ :=
    hDec hP hOk
  have hd : d+1 < lim.depth := by have := hOk.depth; simp only [l2welNeed] at this; omega
  have hR := hBody (P := P) (d := d) (b := base) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live)
    c E hb1 hb2 hb3 hb4 hb5 hd I F hpre (by rw [cr]; exact l2) (by rw [cr]; exact l4)
    (by rw [cr]; exact l5)
  obtain ⟨σ',t,live',hExec,ht,hOut⟩ := hR
  have hPG : PlanGood x hp plan ps.pairC := hP.1.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan D := by
    obtain ⟨-,-,-,-,-,-,⟨-,-,-,hPan,-⟩,-⟩ := hP
    rcases hPan with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hTime := hC x hp hn source plan D hPG hPO
  have hBT := l2welBodyTime_le c K
  have ht' : c.t = D.length := by rw [L2welCfg.t,cD]
  have hDT : l2welDTime c.D = l2welDTime D := by rw [cD]
  rw [ccop,ht',hDT] at hBT
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  have hLfr : c.fr ≤ c.L := by unfold L2welCfg.L L2welCfg.src2 L2welCfg.G; omega
  refine ⟨_,by simpa using hb0,σ',t,live',c.L+2*c.sigma,c.L+2*c.sigma+8,?_,hExec,o0,by omega,
    by omega,by omega,?_,?_,?_,?_⟩
  · have : t ≤ 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D := by
      omega
    exact this.trans hTime
  · simpa using oseg 0 (by simp)
  · have := ospan 0 (le_refl _) (by norm_num); simpa using this
  · intro z hz; rw [olow z (by omega)]
  · exact hPost hP c E cr cfr cpr clay csrc cD cw hid ⟨o0,oseg,ospan,olow,olive,ojobs⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: list and register facts of the walk
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Lists -/

theorem l2wel_getD_map {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    (D.map f).getD j 0 = f D[j] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem l2wel_drop_sum {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    ((D.drop j).map f).sum = f D[j]+((D.drop (j+1)).map f).sum := by
  rw [List.drop_eq_getElem_cons hj,List.map_cons,List.sum_cons]

theorem l2wel_drop_le {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.drop j).map f).sum ≤ (D.map f).sum := by
  exact ((List.drop_sublist j D).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem l2wel_drop_mono {α : Type*} (D : List α) (f : α → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((D.drop j).map f).sum ≤ ((D.drop i).map f).sum := by
  obtain ⟨e,rfl⟩ : ∃ e, j = i+e := ⟨j-i,by omega⟩
  rw [← List.drop_drop]
  exact l2wel_drop_le _ f e

theorem l2wel_len_le {M k : ℕ} (D : List (L2WJob M k)) (h : ∀ J ∈ D, 1 ≤ l2weCnt J) :
    D.length ≤ (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    omega

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

theorem cnt_eq (j : ℕ) (hj : j < c.t) : l2weCnt c.D[j] = c.nrF j*c.ncF j := by
  unfold nrF ncF l2welNr l2welNc
  rw [l2wel_getD_map _ _ _ hj,l2wel_getD_map _ _ _ hj]
  rfl

theorem cntD_eq (j : ℕ) (hj : j < c.t) : (c.D.map l2weCnt).getD j 0 = c.nrF j*c.ncF j := by
  rw [l2wel_getD_map _ _ _ hj]; exact c.cnt_eq j hj

theorem dep_eq (j : ℕ) (hj : j < c.t) : c.D[j].depth = c.depF j := by
  unfold depF; rw [l2wel_getD_map _ _ _ hj]

theorem blk_eq (w j : ℕ) (hj : j < c.t) :
    l2weBlk w c.D[j] = c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j) := by
  unfold l2weBlk; rw [c.cnt_eq j hj,c.dep_eq j hj]

theorem offPtr_eq (j : ℕ) (hj : j < c.t) : c.offPtr j = c.reqPtr j+c.nrF j*c.ncF j := by
  unfold offPtr; rw [c.cntD_eq j hj]

theorem cnt_drop (j : ℕ) (hj : j < c.t) :
    ((c.D.drop j).map l2weCnt).sum = c.nrF j*c.ncF j+((c.D.drop (j+1)).map l2weCnt).sum := by
  rw [l2wel_drop_sum _ _ _ hj,c.cnt_eq j hj]

theorem blk_drop (w j : ℕ) (hj : j < c.t) :
    ((c.D.drop j).map (l2weBlk w)).sum =
      c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j)+c.accF w j := by
  rw [l2wel_drop_sum _ _ _ hj,c.blk_eq w j hj]; rfl

/-- The fresh lists of job `j` end where those of job `j-1` start. -/
theorem reqPtr_end (j : ℕ) (hj : j < c.t) :
    c.reqPtr j+2*(c.nrF j*c.ncF j) = c.L+2*((c.D.drop j).map l2weCnt).sum := by
  unfold reqPtr; rw [c.cnt_drop j hj]; ring

theorem reqPtr_le (j : ℕ) (hj : j < c.t) : c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ c.L+2*c.sigma := by
  rw [c.reqPtr_end j hj]
  have := l2wel_drop_le c.D l2weCnt j
  unfold sigma; omega

theorem reqPtr_ge (j : ℕ) : c.L ≤ c.reqPtr j := by unfold reqPtr; omega

theorem reqPtr_lt {i j : ℕ} (hij : i < j) (hj : j < c.t) :
    c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ c.reqPtr i := by
  rw [c.reqPtr_end j hj]
  unfold reqPtr
  have := l2wel_drop_mono c.D l2weCnt (show i+1 ≤ j by omega)
  omega

theorem acc_le (w j : ℕ) (hj : j < c.t) :
    c.accF w j+(c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j)) ≤ (c.D.map (l2weBlk w)).sum := by
  have h1 := c.blk_drop w j hj
  have h2 := l2wel_drop_le c.D (l2weBlk w) j
  omega

theorem cnt_le_sigma (j : ℕ) (hj : j < c.t) : c.nrF j*c.ncF j ≤ c.sigma := by
  have h1 := c.cnt_drop j hj
  have h2 := l2wel_drop_le c.D l2weCnt j
  unfold sigma; omega

theorem t_le_sigma (h : ∀ j < c.t, 0 < c.nrF j ∧ 0 < c.ncF j) : c.t ≤ c.sigma := by
  unfold sigma t
  have : ∀ J ∈ c.D, 1 ≤ l2weCnt J := by
    intro J hJ
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hJ
    rw [c.cnt_eq j hj]
    obtain ⟨a,b⟩ := h j hj
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  clear h
  exact l2wel_len_le c.D this

theorem L_eq : c.L = c.fr+c.copies+5+4*c.t := by unfold L src2 G; omega

end L2welCfg

/-! ## Registers -/

/-- The registers of the walk: `Regs`, `cur` and `acc`. -/
def L2welRg {Mm k : ℕ} (c : L2welCfg Mm k) (cur acc : ℕ) (σ : State) : Prop :=
  c.Regs σ ∧ σ.loc 28 = (cur : ℤ) ∧ σ.loc 31 = (acc : ℤ)

theorem L2welCfg.Regs.of {Mm k : ℕ} {c : L2welCfg Mm k} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y < 31 → y ≠ 9 → y ≠ 10 → y ≠ 12 → y ≠ 13 → y ≠ 15 → y ≠ 16 → y ≠ 19 → y ≠ 20 →
      y ≠ 23 → y ≠ 24 → y ≠ 25 → y ≠ 28 → σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h11,h14,h17,h18,h21,h22,h26,h27,h29,h30⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hl 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
  · rw [hl 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
  · rw [hl 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
  · rw [hl 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
  · rw [hl 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5
  · rw [hl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6
  · rw [hl 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
  · rw [hl 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
  · rw [hl 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h11
  · rw [hl 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  · rw [hl 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17
  · rw [hl 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h18
  · rw [hl 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21
  · rw [hl 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22
  · rw [hl 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h26
  · rw [hl 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27
  · rw [hl 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h29
  · rw [hl 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30

/-- Setting a register `x ≥ 32` or `x = 25` keeps `Regs`, `cur` and `acc`. -/
theorem L2welRg.upd {Mm k : ℕ} {c : L2welCfg Mm k} {cur acc : ℕ} {σ σ' : State} {x : ℕ}
    (h : L2welRg c cur acc σ) (hx : x = 25 ∨ 32 ≤ x) (hl : ∀ y, y ≠ x → σ'.loc y = σ.loc y) :
    L2welRg c cur acc σ' := by
  obtain ⟨hR,h28,h31⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ h25 _ => hl y (by omega),?_,?_⟩
  · rw [hl 28 (by omega)]; exact h28
  · rw [hl 31 (by omega)]; exact h31


/-- `L2welInv` ignores register `32`. -/
theorem L2welInv.upd32 {Mm k : ℕ} {c : L2welCfg Mm k} {w : ℕ} {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    {off req : ℕ → ℕ → ℤ} {i : ℕ} {σ : State} {r : Set ℤ} (z : ℤ)
    (h : L2welInv c w μ0 live0 off req i σ r) :
    L2welInv c w μ0 live0 off req i { σ with loc := Function.update σ.loc 32 z } r := by
  obtain ⟨hR,h28,h31,rest⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Function.update_apply,show y ≠ 32 by omega],
    by simp [Function.update_apply,h28],by simp [Function.update_apply,h31],rest⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: generic arena words

The 51 packed metadata words of any fitting arena lie in `[-end, end]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_chain (p : SelectorTileArena) :
    p.start ≤ p.leftCoef ∧ p.leftCoef ≤ p.rightCoef ∧ p.rightCoef ≤ p.outCoef ∧
    p.outCoef ≤ p.metadata.start ∧ p.metadata.start ≤ p.leftInput ∧
    p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧ p.leftWork ≤ p.rightWork ∧
    p.rightWork ≤ p.products ∧ p.products ≤ p.outputWork ∧ p.outputWork ≤ p.power ∧
    p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack ∧ p.stack ≤ p.records ∧
    p.records ≤ p.endAddress := by
  simp only [SelectorTileArena.leftCoef,SelectorTileArena.rightCoef,SelectorTileArena.outCoef,
    SelectorTileArena.metadata,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit,
    SelectorTileArena.rightInput,SelectorTileArena.leftWork,SelectorTileArena.rightWork,
    SelectorTileArena.products,SelectorTileArena.outputWork,SelectorTileArena.power,
    SelectorTileArena.space,SelectorTileArena.offset,SelectorTileArena.stack,
    SelectorTileArena.records,SelectorTileArena.endAddress]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem l2et_traceOffset_le (a b n : ℕ) : selectorTraceOffset a b n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceOffset]
  | succ n => simp only [selectorTraceOffset,selectorTraceSpace]; omega


set_option maxHeartbeats 2000000 in
/-- Every packed metadata word lies in `[-end, end]`. -/
theorem l2et_meta_bound {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    ∀ z ∈ p.packedMetadata h, -(p.endAddress : ℤ) ≤ z ∧ z ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  have eL : (p.leftPhase h).outputStart ≤ p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth ≤
      p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
    have := l2et_traceOffset_le p.rank p.leftWidth p.depth; omega
  have eR : (p.rightPhase h).outputStart ≤ p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth ≤
      p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
    have := l2et_traceOffset_le p.rank p.rightWidth p.depth; omega
  have hPow : p.products+p.rank^p.depth = p.outputWork := rfl
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have hRec : p.stack+6 ≤ p.records := by unfold SelectorTileArena.records; omega
  have hZ : p.zero = p.start := rfl
  have hT : p.temp = p.start+1 := rfl
  have hLC : p.leftCoef = p.start+2 := rfl
  have hMS : p.leftInput = p.metadata.start+51 := rfl
  have cL : (p.leftConfig h).temp = (p.temp : ℤ) ∧ (p.leftConfig h).depth = p.depth ∧
      (p.leftConfig h).stack = (p.stack : ℤ) ∧ (p.leftConfig h).space = (p.space : ℤ) ∧
      (p.leftConfig h).offset = (p.offset : ℤ) ∧ (p.leftConfig h).coefficient = (p.leftCoef : ℤ) ∧
      (p.leftConfig h).zero = (p.zero : ℤ) ∧ (p.leftConfig h).power = (p.power : ℤ) ∧
      (p.leftConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cR : (p.rightConfig h).temp = (p.temp : ℤ) ∧ (p.rightConfig h).depth = p.depth ∧
      (p.rightConfig h).stack = (p.stack : ℤ) ∧ (p.rightConfig h).space = (p.space : ℤ) ∧
      (p.rightConfig h).offset = (p.offset : ℤ) ∧ (p.rightConfig h).coefficient = (p.rightCoef : ℤ) ∧
      (p.rightConfig h).zero = (p.zero : ℤ) ∧ (p.rightConfig h).power = (p.power : ℤ) ∧
      (p.rightConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cO : (p.outputConfig h).temp = (p.temp : ℤ) ∧ (p.outputConfig h).depth = p.depth ∧
      (p.outputConfig h).stack = (p.stack : ℤ) ∧ (p.outputConfig h).space = (p.space : ℤ) ∧
      (p.outputConfig h).offset = (p.offset : ℤ) ∧ (p.outputConfig h).coefficient = (p.outCoef : ℤ) ∧
      (p.outputConfig h).zero = (p.zero : ℤ) ∧ (p.outputConfig h).power = (p.power : ℤ) ∧
      (p.outputConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hJ : (p.rank : ℤ)^p.depth ≤ p.endAddress := by exact_mod_cast (show p.rank^p.depth ≤ p.endAddress by omega)
  have hJ0 : (0 : ℤ) ≤ (p.rank : ℤ)^p.depth := by positivity
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9⟩ := cL
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := cR
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := cO
  simp only [SelectorTileArena.packedMetadata,SelectorTileArena.leftHeader,SelectorTileArena.rightHeader,
    SelectorTileArena.productsHeader,SelectorTileArena.outputHeader,
    SelectorGeneratorConfig.descriptorWithPointer,SelectorGeneratorConfig.descriptor,
    selectorProductDescriptorWords,List.forall_mem_append,List.forall_mem_cons,
    l1,l2,l3,l4,l5,l6,l7,l8,l9,r1,r2,r3,r4,r5,r6,r7,r8,r9,o1,o2,o3,o4,o5,o6,o7,o8,o9,
    SelectorTileMetadataLayout.leftPointer,SelectorTileMetadataLayout.rightPointer,
    SelectorTileMetadataLayout.outputPointer,and_true]
  repeat' apply And.intro
  all_goals (try rw [o1]); all_goals (try rw [o2]); all_goals (try rw [o3]); all_goals (try rw [o4])
  all_goals (try rw [o5]); all_goals (try rw [o6]); all_goals (try rw [o7]); all_goals (try rw [o8])
  all_goals (try rw [o9]); all_goals (try rw [r6]); all_goals (try rw [l6])
  all_goals (try intro x hx; simp at hx)
  all_goals push_cast
  all_goals omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_ok`

The arithmetic of the explicit placement: the prefix sums `l2weR` and `l2weP` (reverse order)
place job `j`'s request/result arrays below the stage and its block `[P j, P j+blk j)` below `hi`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_take_add {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    ((D.take j).map f).sum+f D[j] = ((D.take (j+1)).map f).sum := by
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem hj]
  simp

theorem l2et_take_drop {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.take j).map f).sum+((D.drop j).map f).sum = (D.map f).sum := by
  rw [← List.sum_append,← List.map_append,List.take_append_drop]

theorem l2et_take_le {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.take j).map f).sum ≤ (D.map f).sum := by
  have := l2et_take_drop D f j; omega

/-- The block of job `j` ends below `hi`. -/
theorem l2et_block_le {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : Fin D.length) :
    l2weP w width D j+l2weBlk w D[j] ≤ l2weHi w width D := by
  unfold l2weP l2weHi
  have h1 : ((D.take j).map (l2weBlk w)).sum+l2weBlk w D[j] = ((D.take (j+1)).map (l2weBlk w)).sum :=
    l2et_take_add D (l2weBlk w) j j.2
  have h2 := l2et_take_drop D (l2weBlk w) (j+1)
  omega

/-- The request/result arrays of job `j` end below the stage. -/
theorem l2et_req_le {M k : ℕ} (D : List (L2WJob M k)) (j : Fin D.length) :
    l2weR D j+2*l2weCnt D[j] ≤ l2weStage D := by
  unfold l2weR l2weStage
  have h1 : ((D.take j).map l2weCnt).sum+l2weCnt D[j] = ((D.take (j+1)).map l2weCnt).sum :=
    l2et_take_add D l2weCnt j j.2
  have h2 := l2et_take_le D l2weCnt (j+1)
  omega

/-- The read bits fit the word. -/
theorem l2et_div (w d : ℕ) :
    l2weBits w d = 0 ∨ l2weDiv d*2^(l2weBits w d) < 2^(w-1) := by
  unfold l2weBits
  by_cases h : Nat.log 2 (l2weDiv d) < w-2
  · right
    have hd : l2weDiv d < 2^(Nat.log 2 (l2weDiv d)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hp : 0 < 2^(w-2-Nat.log 2 (l2weDiv d)) := by positivity
    have he : 2^(Nat.log 2 (l2weDiv d)+1)*2^(w-2-Nat.log 2 (l2weDiv d)) = 2^(w-1) := by
      rw [← pow_add]; congr 1; omega
    rw [← he]; exact Nat.mul_lt_mul_of_pos_right hd hp
  · left; omega

theorem l2et_ok_done : stub_pi% @l2et_ok.stmt := by
  intro x _ hp plan D Aof Bof hStart hTgt hVal hHi j
  set w := l2weWid (foldedScratchOracleTask.pars x)
  set W := l2Packed x hp plan
  have hw := l2weWid_ge (foldedScratchOracleTask.pars x)
  have hs := hStart j
  have hmod : D[j].grp.start%outer x hp = D[j].grp.start := Nat.mod_eq_of_lt hs
  have hsW : D[j].grp.start*W+W ≤ outer x hp*W := by
    have := Nat.mul_le_mul_right W (show D[j].grp.start+1 ≤ outer x hp by omega)
    rw [Nat.add_mul,Nat.one_mul] at this; exact this
  have hReq := l2et_req_le D j
  have hBlk := l2et_block_le w W D j
  have hPk : l2weBank W D+outer x hp*W ≤ l2weP w W D j := by unfold l2weP; omega
  have hBank : l2weStage D+W ≤ l2weBank W D := by unfold l2weBank l2weBase; omega
  have hR : 128 ≤ l2weR D j := by unfold l2weR; omega
  have hE := l2we_arena_end (l2weP w W D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth
  have hB : l2weBlk w D[j] = l2weCnt D[j]+6+l2weBits w D[j].depth+((l2weArena 0 D[j].depth).endAddress+1) :=
    rfl
  have hS : 0 ≤ l2weSpan 0 := Nat.zero_le _
  unfold l2etOk
  rw [hmod]
  refine ⟨by omega,rfl,hR,hReq,by omega,by omega,?_,?_,l2et_div w D[j].depth,hVal j⟩
  · intro i hi
    have := hTgt j i hi
    omega
  · have hlt : (l2weArena (l2weP w W D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth).endAddress <
        2^(w-1) := by omega
    exact_mod_cast hlt

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `signed`

`frontierL2W_signed` as first stated had no hypothesis tying `mid = clog₄(s·p)` to `n`: the word width
`l2wWLow` only depends on `n`, while the ragged values are only bounded by
`12^{M+k}·2^{M+k}·2^k·2^{2M}`. The docstring's proof uses `(s·p)^4 ≤ n`, the guard
`oracleLightPhysicalTrialFits 4 n s p` of `InputFacts` (available in `l2wEmitted_densed` as
`hLaid.1.1.guard.2`). -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

/-- The bound of `physicalFullFoldRunFactors_channel_abs_le` at the L2 geometry. -/
theorem l2wm_read_abs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (j : ℕ) (side : Bool) (i : ℕ) :
    |l2Read x hp hn source plan j side i| ≤
      (12 : ℤ)^(mid x hp+outer x hp)*((2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp))*
        2^(2*mid x hp) := by
  unfold l2Read
  by_cases hj : j%l2Copies x hp plan < l2Copies x hp plan
  · by_cases he : j/l2Copies x hp plan < slabWidth x hp
    · rw [dif_pos hj, dif_pos he]
      exact oracleLightPhysicalLowEndpointFactors_coeff_abs_le x hp hn source plan true
        ⟨j/l2Copies x hp plan,he⟩ ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2 side
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).1.val i
    · rw [dif_pos hj, dif_neg he, abs_zero]; positivity
  · rw [dif_neg hj, abs_zero]; positivity

/-- `M ≤ log₂ n/8+1` from `(s·p)^4 ≤ n`. -/
theorem l2wm_mid_le {x : OracleInst} (hp : 0 < x.p) (hFit : (x.s*x.p)^4 ≤ x.n) :
    mid x hp ≤ Nat.log 2 x.n/8+1 := by
  set L := Nat.log 2 x.n
  have hsp : x.s*x.p ≤ 4^(L/8+1) := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (calc
    _ ≤ x.n := hFit
    _ ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide) x.n).le
    _ ≤ 2^(2*(L/8+1)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4^(L/8+1))^4 := by simp only [pow_mul]; rfl)
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr hsp

theorem l2wm_mid_outer_le (x : OracleInst) (hp : 0 < x.p) :
    mid x hp+outer x hp ≤ 11*mid x hp := by
  have h : ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ ≤ 11*mid x hp := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ (mid x hp : ℝ) := Nat.cast_nonneg _
    nlinarith
  show mid x hp+(⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp) ≤ 11*mid x hp
  omega

/-- (corrected `signed`) With the guard `(s·p)^4 ≤ n`, every ragged value fits `l2wWLow`. -/
theorem frontierL2W_signed_fit {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (_hGood : PlanGood x hp plan pairC)
    (hFit : (x.s*x.p)^4 ≤ x.n) {w : ℕ}
    (hw : l2wWLow (foldedScratchOracleTask.pars x) ≤ w) :
    ∀ c < l2Packed x hp plan, h2QSigned w (l2RaggedValue x hp hn source plan c) := by
  intro c _
  classical
  set M := mid x hp
  set k := outer x hp
  set L := Nat.log 2 x.n
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hw' : 9*(L+2)+64 ≤ w := by
    have := hw; unfold l2wWLow at this; rw [hpn] at this; exact this
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  -- the exponent
  have hE : 6*(M+k)+2*M < w-1 := by
    have : 8*(L/8) ≤ L := Nat.mul_div_le L 8
    omega
  -- the bound
  have hB : (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) < (2 : ℤ)^(w-1) := by
    have h12 : (12 : ℤ)^(M+k) ≤ 2^(4*(M+k)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hk : (2 : ℤ)^k ≤ 2^(M+k) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
        ≤ 2^(4*(M+k))*(2^(M+k)*2^(M+k))*2^(2*M) := by gcongr
      _ = 2^(6*(M+k)+2*M) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ < 2^(w-1) := pow_lt_pow_right₀ (by norm_num) hE
  -- the value is a single read or zero
  have hval : |l2RaggedValue x hp hn source plan c| ≤
      (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) := by
    by_cases hex : ∃ j side i, j < l2Jobs x hp plan ∧ i < l2Active x hp plan j ∧
        selectorLowRaggedTarget (l2Active x hp plan) j side i = c
    · obtain ⟨j,side,i,hj,hi,rfl⟩ := hex
      rw [l2RaggedValue_target x hp hn source plan hj side hi]
      exact l2wm_read_abs_le x hp hn source plan j side i
    · have h0 : l2RaggedValue x hp hn source plan c = 0 := by
        unfold l2RaggedValue
        refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun side _ =>
          Finset.sum_eq_zero fun i hi => ?_
        rw [ite_eq_right_iff.2]
        intro h
        exact (hex ⟨j,side,i,Finset.mem_range.1 hj,Finset.mem_range.1 hi,h⟩).elim
      rw [h0,abs_zero]; positivity
  have := abs_le.1 (hval.trans hB.le)
  exact ⟨this.1,lt_of_le_of_lt (le_abs_self _) (hval.trans_lt hB)⟩

theorem frontierL2W_signed_done : stub_pi% @APSPResearch.Frontier.frontierL2W_signed.stmt :=
  fun hGood hFit _ hw => frontierL2W_signed_fit hGood hFit hw

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the product bound and the arithmetic of the value part

`ev_val_bound`: a product of a panel `A` with entries of absolute value at most `1`, vanishing
from column `m` on, and a panel `B` with entries at most `Bb`, is at most `m·Bb`.
`ev_arith`: the exponent budget `11(M+k)+2+d·act < w`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem ev_val_bound (d nc : ℕ) (A B : ℕ → ℕ → ℤ) (m : ℕ) (Bb : ℤ)
    (hA : ∀ r c, |A r c| ≤ 1) (hA0 : ∀ r c, m ≤ c → A r c = 0) (hB : ∀ c v, |B c v| ≤ Bb) (t : ℕ) :
    |l2etVal d nc A B t| ≤ m*Bb := by
  have hB0 : 0 ≤ Bb := (abs_nonneg _).trans (hB 0 0)
  unfold l2etVal
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ c : Fin d → Fin l2wAction.inner,
        (if (finFunctionFinEquiv c).val < m then Bb else 0) := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs with h
        · rw [abs_mul]
          calc _ ≤ 1 * Bb := mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) zero_le_one
            _ = Bb := one_mul _
        · have : A (finFunctionFinEquiv (l2etRow d nc t)).val (finFunctionFinEquiv c).val = 0 :=
            hA0 _ _ (not_lt.mp h)
          have e : l2etMA d A (l2etRow d nc t) c = 0 := this
          change |l2etMA d A (l2etRow d nc t) c * _| ≤ 0
          rw [e]; simp
    _ = ∑ i : Fin (l2wAction.inner^d), (if i.val < m then Bb else 0) :=
        Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)
    _ = ∑ i ∈ Finset.range (l2wAction.inner^d), (if i < m then Bb else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < m then Bb else 0) _
    _ ≤ m*Bb := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hB0
        have : (Finset.range (l2wAction.inner^d)).filter (fun i => i < m) ⊆ Finset.range m := by
          intro i hi
          simpa using (Finset.mem_filter.mp hi).2
        exact_mod_cast (Finset.card_le_card this).trans (by simp)

theorem ev_arith (M k L d act w : ℕ) (hM : M ≤ L/8+1) (hMk : M+k ≤ 11*M) (hd : d ≤ k+1)
    (hw : w = (200+64*act)*(L+2)) : 11*(M+k)+2+d*act < w := by
  have h1 : (k+1)*act ≤ 64*((L+2)*act) := by
    have : k+1 ≤ 64*(L+2) := by omega
    calc (k+1)*act ≤ (64*(L+2))*act := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h2 : d*act ≤ (k+1)*act := Nat.mul_le_mul_right _ hd
  have h3 : w = 200*(L+2)+64*((L+2)*act) := by rw [hw]; ring
  omega

end

end Frontier
end APSPResearch


end
