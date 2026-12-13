import Mathlib.Analysis.Complex.ExponentialBounds
import Submission.M37
import Submission.M4
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M62
import Submission.M65
import Submission.M66
import Submission.M67
import Submission.M69

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Add two binary-limb scores in place and return the outgoing carry.
ABI [accumulator, addend, limb count]. -/
def selectorLocatorScoreAddBody : Stmt :=
  .for 4 (v 2)
    (.set 5 (M (v 0 +' v 4) +' M (v 1 +' v 4) +' v 3) ;;
      .ite (v 5 <' k 2)
        (.store (v 0 +' v 4) (v 5) ;; .set 3 (k 0))
        (.store (v 0 +' v 4) (v 5 -' k 2) ;; .set 3 (k 1))) ;;
  .set 0 (v 3)

def selectorLocatorScoreAddTime (len : ℕ) : ℕ := 62*len+20

def selectorLocatorCarry (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (a j+b j+selectorLocatorCarry a b j)/2

def selectorLocatorAddDigit (a b : ℕ → ℕ) (j : ℕ) :=
  (a j+b j+selectorLocatorCarry a b j)%2

theorem selectorLocatorCarry_le (a b : ℕ → ℕ) (len : ℕ)
    (ha : ∀ j < len, a j < 2) (hb : ∀ j < len, b j < 2) :
    selectorLocatorCarry a b len ≤ 1 := by
  induction len with
  | zero => simp [selectorLocatorCarry]
  | succ j ih =>
    have h := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hA := ha j (by omega)
    have hB := hb j (by omega)
    simp only [selectorLocatorCarry]
    omega

theorem selectorLocatorAdd_value (a b : ℕ → ℕ) (len : ℕ) :
    selectorLocatorScorePrefix 2 (selectorLocatorAddDigit a b) len +
      2^len * selectorLocatorCarry a b len =
      selectorLocatorScorePrefix 2 a len + selectorLocatorScorePrefix 2 b len := by
  induction len with
  | zero => simp [selectorLocatorCarry,selectorLocatorScorePrefix]
  | succ j ih =>
    have hSplit := Nat.mod_add_div (a j+b j+selectorLocatorCarry a b j) 2
    simp only [selectorLocatorScorePrefix,Finset.sum_range_succ,selectorLocatorAddDigit,
      selectorLocatorCarry,pow_succ] at ⊢
    simp only [selectorLocatorScorePrefix] at ih
    calc
      _ = (∑ q ∈ Finset.range j, selectorLocatorAddDigit a b q * 2^q) +
          ((a j+b j+selectorLocatorCarry a b j)%2+2*((a j+b j+selectorLocatorCarry a b j)/2))*2^j := by unfold selectorLocatorAddDigit; ring
      _ = _ := by
        rw [hSplit]
        have hI := ih
        change (∑ q ∈ Finset.range j, selectorLocatorAddDigit a b q * 2^q) +
          2^j*selectorLocatorCarry a b j = _ at hI
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (selectorLocatorCarry a b j)]
        omega

set_option maxHeartbeats 1700000 in
theorem selectorLocatorScoreAdd_meets
    {lim : Limits} {P : Program} {d entry dst src len : ℕ} {μ : ℕ → ℤ}
    (a b : ℕ → ℕ)
    (he : P[entry]? = some selectorLocatorScoreAddBody)
    (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space) (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hA : ∀ j < len, a j < 2 ∧ μ (dst+j) = (a j : ℤ))
    (hB : ∀ j < len, b j < 2 ∧ μ (src+j) = (b j : ℤ)) :
    Meets lim P entry d [dst,src,len] μ (selectorLocatorScoreAddTime len) (fun ret out =>
      ret = (selectorLocatorCarry a b len : ℤ) ∧
      (∀ j < len, out (dst+j) = (selectorLocatorAddDigit a b j : ℤ)) ∧ SameOutside μ out dst len) := by
  let carry := selectorLocatorCarry a b
  let f (j : ℕ) : ℤ := selectorLocatorAddDigit a b j
  let state (j : ℕ) (tmp : ℤ) := State.mk (frame [dst,src,len,carry j,j,tmp]) (wrote μ dst f j)
  let inv (j : ℕ) (σ : State) := ∃ tmp, σ = state j tmp
  have hLen : (len : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hSrcW : (src : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLocatorScoreAddBody selectorLocatorScoreAddTime
  refine Ends.next (62*len+10) (Ends.for inv len 52 ?_ ?_ ?_ ?_ hLen ?_) ?_
  · refine ⟨0,?_⟩
    have hh := frame_append_zeros [↑dst,↑src,↑len] 3
    simp only [state,wrote_zero]
    congr 1
    funext i
    rw [Function.update_apply]
    by_cases hi : i = 4
    · subst i
      rfl
    · simpa [hi,carry,selectorLocatorCarry] using congrFun hh.symm i
  · rintro j _ hj _ ⟨tmp,rfl⟩
    let s := a j+b j+carry j
    have hCarr : carry j ≤ 1 := selectorLocatorCarry_le _ _ _ (fun i hi => (hA i (hi.trans hj)).1)
      (fun i hi => (hB i (hi.trans hj)).1)
    obtain ⟨ha,hReadA⟩ := hA j hj
    obtain ⟨hb,hReadB⟩ := hB j hj
    have hs : s < 4 := by dsimp [s]; omega
    have hA' : wrote μ dst f j (dst+j) = (a j : ℤ) :=
      (wrote_rest (by unfold Outside; omega)).trans hReadA
    have hB' : wrote μ dst f j (src+j) = (b j : ℤ) :=
      (wrote_rest (by unfold Apart Outside at *; omega)).trans hReadB
    have hAddr (base : ℕ) : ((base : ℤ)+j).toNat = base+j := by omega
    have haW : (a j : ℤ) ≤ lim.word := by omega
    have hbW : (b j : ℤ) ≤ lim.word := by omega
    have hcW : (carry j : ℤ) ≤ lim.word := by omega
    have hsW : (s : ℤ) ≤ lim.word := by omega
    have hSum : (a j : ℤ)+b j+carry j = (s : ℤ) := by rfl
    light_set (s : ℤ) using state,hAddr,hA',hB',hSum
    refine Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)
    · intro h
      have hLt : s < 2 := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,state] using h
      have hf : f j = s := by change ((s%2 : ℕ) : ℤ) = s; rw [Nat.mod_eq_of_lt hLt]
      have hC : carry (j+1) = 0 := by change s/2 = 0; omega
      light_store (dst+j) (s : ℤ) using state
      refine Ends.setTo 0 ⟨by rfl,(s : ℤ),?_⟩ (by light_side [state]) (by light_time)
      rw [← hf,wrote_succ]
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hC]
    · intro h
      have hLe : 2 ≤ s := by
        have hNot : ¬ s < 2 := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal,state] using h
        omega
      have hf : f j = (s : ℤ)-2 := by change ((s%2 : ℕ) : ℤ) = _; omega
      have hC : carry (j+1) = 1 := by change s/2 = 1; omega
      light_store (dst+j) ((s : ℤ)-2) using state
      refine Ends.setTo 1 ⟨by rfl,(s : ℤ),?_⟩ (by light_side [state]) (by light_time)
      rw [← hf,wrote_succ]
      simp [state,setLocal,update_frame_setLocal,Nat.cast_succ,hC]
  · rintro _ _ ⟨tmp,rfl⟩
    have hCarry := selectorLocatorCarry_le a b len (fun i hi => (hA i hi).1) (fun i hi => (hB i hi).1)
    have hCarryW : (carry len : ℤ) ≤ lim.word := by change carry len ≤ 1 at hCarry; omega
    exact Ends.setTo (carry len : ℤ)
      ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨tmp,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- Add a binary addend directly into the dyadic shift of the score
buffer. ABI [accumulator, addend, total limbs, binary exponent]. -/
def selectorLocatorShiftedScoreAddBody (pAdd : ℕ) : Stmt :=
  .call pAdd [v 0 +' v 3,v 1,v 2 -' v 3] 0

def selectorLocatorShiftedScoreAddTime (len shift : ℕ) :=
  selectorLocatorScoreAddTime (len-shift)+25

def selectorLocatorShiftedAddedDigit (a b : ℕ → ℕ) (shift i : ℕ) : ℕ :=
  if i < shift then a i else selectorLocatorAddDigit (fun j => a (shift+j)) b (i-shift)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized forward rules (`IEnds`, `IMeets`)

`Ends` (resp. `Meets`) asserts the existence of a run. `IEnds` asserts the existence of an
*initialized* run (`OracleNativeInitializedExec`) that starts from the live set `r` and ends in a
live set `r'`. Its rules mirror those of `Ends`, so the functional behaviour, the time and the
initialized reads of a new procedure are proved in one forward pass.

A procedure that already has a `Meets` proof and an initialized lemma on arbitrary runs is
bridged by `IMeets.of_meets`.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- An initialized run of `s` from `σ` and live set `r`, within `T` steps, ending in a state and
live set that satisfy `Q`. -/
def IEnds (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (r : Set ℤ) (T : ℕ)
    (Q : State → Set ℤ → Prop) : Prop :=
  ∃ σ' c r', OracleNativeInitializedExec lim P d s σ σ' c r r' ∧ c ≤ T ∧ Q σ' r'

/-- Procedure `p`, called on `vals` in memory `μ` with live set `r`, has an initialized run within
`T` steps whose result, memory and live set satisfy `R`. -/
def IMeets (lim : Limits) (P : Program) (p d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (T : ℕ) (R : ℤ → (ℕ → ℤ) → Set ℤ → Prop) : Prop :=
  ∃ body, P[p]? = some body ∧
    IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r'

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.mono {s : Stmt} {σ : State} {r : Set ℤ} {T T' : ℕ} {Q Q' : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) (hT : T ≤ T') (hQ : ∀ σ' r', Q σ' r' → Q' σ' r') :
    IEnds lim P d s σ r T' Q' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc.trans hT, hQ _ _ hq⟩


theorem IEnds.skip {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop} (h : Q σ r) :
    IEnds lim P d .skip σ r T Q :=
  ⟨σ, 0, r, .skip, Nat.zero_le _, h⟩

theorem IEnds.set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  ⟨_, _, r, .set hs hr, hT, h⟩

theorem IEnds.store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  ⟨_, _, _, .store ha he hA hra hre, hT, h⟩

/-- Sequencing: the rest gets the steps that are left. -/
theorem IEnds.seq {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (s₁ ;; s₂) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h₁
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := h₂ σ₁ r₁ hq₁
  exact ⟨σ₂, c₁+c₂, r₂, .seq e₁ e₂, by omega, hq₂⟩

theorem IEnds.ite {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q) (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₁ hc
    exact ⟨σ', _, r', .iteTrue hs hc hr he, by omega, hq⟩
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₂ hc
    exact ⟨σ', _, r', .iteFalse hs hc hr he, by omega, hq⟩

/-- Loops with a counted invariant. -/
theorem IEnds.while {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r b (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (n*(c.cost+1+b)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (j*(c.cost+1+b)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- **Counting loops**, as `Ends.for`. -/
theorem IEnds.for {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r b fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.while (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (b+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : n*(1+hi.cost+1+1+(b+4))+(1+hi.cost+1+1) = n*(hi.cost+b+7)+hi.cost+3 := by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq b ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- Calls, from an `IMeets` of the callee. -/
theorem IEnds.call {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := hp
  subst hv
  exact ⟨_, _, r', .call ha hra hb hd he, by omega, h _ _ _ hq⟩

theorem IMeets.of_body {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {body : Stmt} (hp : P[p]? = some body)
    (h : IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r') :
    IMeets lim P p d vals μ r T R :=
  ⟨body, hp, h⟩

theorem IMeets.mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ ret μ' r', R ret μ' r' → R' ret μ' r') : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, he⟩ := h
  exact ⟨body, hb, he.mono hT fun _ _ h => hR _ _ _ h⟩

/-- A procedure with a `Meets` proof and an initialized lemma for every run. -/
theorem IMeets.of_meets {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} {Rl : (ℕ → ℤ) → Set ℤ → Prop}
    (hM : Meets lim P p d vals μ T R)
    (hI : ∀ body out t, P[p]? = some body → Exec lim P d body ⟨frame vals, μ⟩ out t →
      ∃ r', OracleNativeInitializedExec lim P d body ⟨frame vals, μ⟩ out t r r' ∧ Rl out.mem r') :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' ∧ Rl μ' r') := by
  obtain ⟨body, hb, σ', c, he, hc, hq⟩ := hM
  obtain ⟨r', hI', hl⟩ := hI body σ' c hb he
  exact ⟨body, hb, σ', c, r', hI', hc, hq, hl⟩

/-! ### Frame forms -/

theorem reads_reg {σ : State} {r : Set ℤ} {e : Expr} (h : oracleNativeRegisterExpr e = true) :
    OracleNativeExpressionReads σ r e :=
  oracleNativeRegisterExpr_reads h σ r

theorem condReads_reg {σ : State} {r : Set ℤ} {a b : Expr}
    (ha : oracleNativeRegisterExpr a = true) (hb : oracleNativeRegisterExpr b = true) :
    OracleNativeConditionReads σ r (.lt a b) ∧ OracleNativeConditionReads σ r (.eq a b) :=
  ⟨⟨reads_reg ha, reads_reg hb⟩, ⟨reads_reg ha, reads_reg hb⟩⟩

/-- `x := e` with the locals as a list. -/
theorem IEnds.setTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨frame (setLocal l x z), μ⟩ r) :
    IEnds lim P d (.set x e) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.set he.1 hr hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s` with the locals as a list. -/
theorem IEnds.setToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l x z), μ⟩ ∧ r' = r) z he hr
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e` with the locals as a list. -/
theorem IEnds.storeTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) ⟨frame l, μ⟩ r T Q := by
  obtain ⟨⟨ha, hav⟩, ⟨he', hev⟩, hb⟩ := he
  refine IEnds.store ha he' ?_ hra hre hT ?_
  · rw [hav]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]
    exact h

theorem IEnds.storeToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.storeTo (Q := fun σ' r' => σ' = ⟨frame l, Function.update μ b z⟩ ∧
    r' = insert (b : ℤ) r) b z he hra hre le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `x := p(args)` with the locals as a list. -/
theorem IEnds.callTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨frame (setLocal l x ret), μ'⟩ r') :
    IEnds lim P d (.call p args x) ⟨frame l, μ⟩ r T Q :=
  IEnds.call hp ha.1 ha.2 hra hd hT fun ret μ' r' hR => by
    rw [update_frame_setLocal]
    exact h ret μ' r' hR

theorem IEnds.callToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨frame (setLocal l x ret), μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.callTo (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨frame (setLocal l x ret), μ'⟩) hp ha hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Rules

/-- Side conditions over register equations (and frames). -/
macro "lp_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame, $ts,*] <;> omega))

/-! ## Bridges for existing procedures -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem fill_imeets {p dst n : ℕ} {x : ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some fillBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst+n ≤ lim.space) :
    IMeets lim P p d [(dst : ℤ), n, x] μ r (fillTime n) fun _ μ' r' =>
      (∀ i < n, μ' (dst+i) = x) ∧ SameOutside μ μ' dst n ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' dst n := by
  have h := IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' dst n)
    (fill_meets (d := d) (μ := μ) (x := x) hp hw hdst) (by
      intro body out t hb he
      rw [hp, Option.some.injEq] at hb
      subst hb
      obtain ⟨r', hI, hw'⟩ := oracleLightFill_initialized (r := r) he
      exact ⟨r', hI, hI.keeps, fun i hi hl => by simpa [frame] using hw' i hi (by simpa [frame] using hl)⟩)
  refine h.mono le_rfl ?_
  rintro _ μ' r' ⟨⟨hSeg, hSame⟩, hk, hl⟩
  refine ⟨fun i hi => ?_, hSame, hk, hl⟩
  have := hSeg i (by simpa using hi)
  simpa using this

theorem copy_imeets {p src dst n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some copyBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : Apart src n dst n) (hlive : oracleLightDenseSpan r src n) :
    IMeets lim P p d [(src : ℤ), dst, n] μ r (copyTime n) fun _ μ' r' =>
      (∀ i < n, μ' (dst+i) = μ (src+i)) ∧ SameOutside μ μ' dst n ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' dst n := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' dst n)
    (copy_meets (d := d) (μ := μ) hp hw hsrc hdst hsep) ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hw'⟩ := oracleLightCopy_initialized (r := r) he
    (fun i hi hl => by simpa [frame] using hlive i hi (by simpa [frame] using hl))
  exact ⟨r', hI, hI.keeps, fun i hi hl => by simpa [frame] using hw' i hi (by simpa [frame] using hl)⟩

end Bridges

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Zero the score and accumulate the loaded two-word records
[addend pointer, dyadic exponent] in order. -/
def selectorLocatorScoreAccumulateBody (pFill pShift : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 6 ;;
  .for 4 (v 3)
    (.set 5 (v 2 +' k 2 *' v 4) ;;
      .call pShift [v 0,M (v 5),v 1,M (v 5 +' k 1)] 6) ;;
  .set 0 (k 0)

def selectorLocatorScoreAccumulateTime (len count : ℕ) :=
  fillTime len+count*(selectorLocatorShiftedScoreAddTime len 0+65)+65

/-- A binary-limb score with an exact represented value. -/
def SelectorLocatorLoadedScore (μ : ℕ → ℤ) (dst len value : ℕ) : Prop :=
  ∃ digits : ℕ → ℕ, (∀ i < len, digits i < 2 ∧ μ (dst+i) = (digits i : ℤ)) ∧
    selectorLocatorScorePrefix 2 digits len = value





/-- Write repeated-source descriptors for shifts 0 through count-1,
then accumulate them. This multiplies by the all-ones binary factor. -/
def selectorLocatorMersenneMultiplyBody (pAcc : ℕ) : Stmt :=
  .for 5 (v 4)
    (.store (v 3 +' k 2 *' v 5) (v 2) ;;
     .store (v 3 +' k 2 *' v 5 +' k 1) (v 5)) ;;
  .call pAcc [v 0,v 1,v 3,v 4] 0





/-- Product of the first n all-ones binary factors. -/
def selectorLocatorOddFactorPrefix (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (2^(i+1)-1)





/-- Extend a preloaded score by the successive all-ones factors. -/
def selectorLocatorOddFactorRowBody (pMultiply : ℕ) : Stmt :=
  .for 5 (v 3) (
    .call pMultiply [v 0 +' v 1 *' (v 5 +' k 1),v 1,
      v 0 +' v 1 *' v 5,v 2,v 5 +' k 1] 6) ;;
  .set 0 (k 0)


/-- Initialize a table of fixed-length scores, starting from the empty
product and multiplying the previous row by the next all-ones factor. -/
def selectorLocatorOddFactorTableBody (pFill pRow : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 4 ;;
  .store (v 0) (k 1) ;;
  .call pRow [v 0,v 1,v 2,v 3] 0


/-- Copy a left prefix product into a cache row and extend it across right counts. -/
def selectorLocatorOddFactorCopyRowBody (pCopy pRow : ℕ) : Stmt :=
  .call pCopy [v 4,v 0,v 1] 5 ;;
  .call pRow [v 0,v 1,v 2,v 3] 0


/-- Write all live factor-cache rows from the initialized left prefix table.
ABI: cache, limb width, descriptor scratch, largest right count, number of left
rows, row stride, prefix table. -/
def selectorLocatorOddFactorGridBody (pCopyRow : ℕ) : Stmt :=
  .for 7 (v 4) (
    .call pCopyRow [v 0 +' v 7 *' v 5,v 1,v 2,v 3,v 6 +' v 7 *' v 1] 8) ;;
  .set 0 (k 0)


/-- Each pair has an inactive pointer to the shared zero and an active pointer
to its row-major factor product. ABI: directory, grid, zero, width, pairs. -/
def selectorLocatorFactorDirectoryBody : Stmt :=
  .for 5 (v 4) (
    .store (v 0 +' k 2 *' v 5) (v 2) ;;
    .store (v 0 +' k 2 *' v 5 +' k 1) (v 1 +' v 3 *' v 5)) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLocatorTriangle (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i+1)


/-- Build one score descriptor from remaining counts and the joint independence bit.
The cache has two pointer slots per count pair, with the dependent slot pointing at zero.
ABI [destination, pointer directory, triangle table, right radix, left, right, live, round budget]. -/
def selectorLocatorScoreDescriptorBody : Stmt :=
  .set 8 (v 4 *' v 3 +' v 5) ;;
  .set 8 (v 1 +' k 2 *' v 8 +' v 6) ;;
  .set 9 (M (v 2 +' v 4) +' M (v 2 +' v 5)) ;;
  .store (v 0) (M (v 8)) ;;
  .store (v 0 +' k 1) (v 7 -' v 9) ;;
  .set 0 (k 0)


/-- Fill the table at indices 0 through count with prefix sums of 1,2,… . -/
def selectorLocatorTriangleTableBody : Stmt :=
  .store (v 0) (k 0) ;;
  .for 2 (v 1)
    (.store (v 0 +' v 2 +' k 1) (M (v 0 +' v 2) +' v 2 +' k 1)) ;;
  .set 0 (k 0)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Run the two prefix rank tests, compute the remaining counts, and emit
the contribution descriptor. Both matrices are destructive workspaces.
ABI [left matrix, left width, left count, right matrix, right width, right count,
scratch, descriptor, factor directory, triangle table, right radix, round budget]. -/
def selectorLocatorScoreContributionBody (pRank pDescriptor : ℕ) : Stmt :=
  .call pRank [v 0,v 1,v 6,v 2] 12 ;;
  .call pRank [v 3,v 4,v 6,v 5] 13 ;;
  .call pDescriptor [v 7,v 8,v 9,v 10,v 1 -' v 2,v 4 -' v 5,v 12 *' v 13,v 11] 0

def selectorLocatorScoreContributionTime (m a k b : ℕ) :=
  selectorLocatorPrefixRankTime m a + selectorLocatorPrefixRankTime k b + 180


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Materialize just the assigned prefix of every row, preserving its
square-strided suffix for the rank-test arena.
ABI [source, source columns, dimension, assigned sites, destination, assigned count]. -/
def selectorLocatorGatherPrefixBody (pRow : ℕ) : Stmt :=
  .for 6 (v 2)
    (.call pRow [v 0 +' v 6 *' v 1,v 4 +' v 6 *' v 2,v 5,v 3] 7) ;;
  .set 0 (k 0)

def selectorLocatorGatherPrefixTime (size count : ℕ) :=
  size*(selectorGoodRestrictionRowTime count+45)+25



/-- Clear the square arena then gather the assigned columns. The suffix
is initialized to zero for destructive row operations. -/
def selectorLocatorLoadPrefixBody (pFill pGather : ℕ) : Stmt :=
  .call pFill [v 4,v 2 *' v 2,k 0] 6 ;;
  .call pGather [v 0,v 1,v 2,v 3,v 4,v 5] 0

def selectorLocatorLoadPrefixTime (size count : ℕ) :=
  fillTime (size*size)+selectorLocatorGatherPrefixTime size count+60

def selectorLocatorLoadedPrefixMatrix {size columns count : ℕ}
    (A : Matrix (Fin size) (Fin columns) (ZMod 2))
    (select : Fin count → Fin columns) : Matrix (Fin size) (Fin size) (ZMod 2) :=
  Matrix.of fun i j => if hj : j.val < count then A i (select ⟨j.val,hj⟩) else 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load both assigned prefixes from their source matrices, then emit
one exact score descriptor. Uses contribution ABI plus
[source left, source right, assigned sites left, assigned sites right, source columns]. -/
def selectorLocatorGatherContributionBody (pLoad pContribution : ℕ) : Stmt :=
  .call pLoad [v 12,v 16,v 1,v 14,v 0,v 2] 17 ;;
  .call pLoad [v 13,v 16,v 4,v 15,v 3,v 5] 17 ;;
  .call pContribution [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0

def selectorLocatorGatherContributionTime (m a k b : ℕ) :=
  selectorLocatorLoadPrefixTime m a + selectorLocatorLoadPrefixTime k b +
  selectorLocatorScoreContributionTime m a k b + 120


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Site indices in the rounds already assigned, in the newest-first order of the conditional-expectation replay. -/
def selectorLocatorAssignedSites (selected : ℕ → Bool) (want : Bool) (rounds : ℕ) :=
  ((List.range rounds).filter (fun i => selected i == want)).reverse


theorem selectorLocatorAssignedSites_lt (selected : ℕ → Bool) (want : Bool)
    (rounds i : ℕ) (hi : i < (selectorLocatorAssignedSites selected want rounds).length) :
    (selectorLocatorAssignedSites selected want rounds)[i] < rounds := by
  exact List.mem_range.mp (List.mem_of_mem_filter (List.mem_reverse.mp (List.getElem_mem hi)))

/-- Scan the actual assigned round prefix of the restriction flags.
ABI [flags, rounds assigned, destination, desired bit]. Returns list length. -/
def selectorLocatorAssignedSitesBody : Stmt :=
  .for 4 (v 1)
    (.ite (M (v 0 +' (v 1 -' k 1 -' v 4)) =' v 3)
      (.store (v 2 +' v 5) (v 1 -' k 1 -' v 4) ;; .set 5 (v 5 +' k 1))
      .skip) ;;
  .set 0 (v 5)

def selectorLocatorAssignedSitesTime (rounds : ℕ) := 75*rounds+30



/-- The emitted index can be used immediately as a column selector for
the full source matrix. -/
def selectorLocatorAssignedSelect (selected : ℕ → Bool) (want : Bool) {rounds columns : ℕ}
    (hRounds : rounds ≤ columns)
    (j : Fin (selectorLocatorAssignedSites selected want rounds).length) : Fin columns :=
  ⟨(selectorLocatorAssignedSites selected want rounds)[j.val],
    (selectorLocatorAssignedSites_lt selected want rounds j.val j.isLt).trans_le hRounds⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Derive both site lists and their lengths from the loaded restriction
flags, then run the gathered score contribution. -/
def selectorLocatorAssignedContributionBody (pSites pContribution : ℕ) : Stmt :=
  .call pSites [v 15,v 16,v 12,k 1] 17 ;;
  .call pSites [v 15,v 16,v 13,k 0] 18 ;;
  .call pContribution [v 0,v 1,v 17,v 2,v 3,v 18,v 4,v 5,v 6,v 7,v 8,v 9,
    v 10,v 11,v 12,v 13,v 14] 0

def selectorLocatorAssignedContributionTime (m a k b rounds : ℕ) :=
  2*selectorLocatorAssignedSitesTime rounds+selectorLocatorGatherContributionTime m a k b+125


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Expand the current sparse restriction into dense binary flags.
ABI [selected sites, selected count, flags, ambient width]. -/
def selectorLocatorRestrictionFlagsBody (pFill pScatter : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 4 ;;
  .call pScatter [v 0,v 1,v 2] 0

def selectorLocatorRestrictionFlagsTime (count width : ℕ) :=
  fillTime width+walshSupportScatterTime count+45


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Build restriction flags from the current sparse subset and emit its
conditional-expectation score descriptor. The final ABI word is the sparse
subset pointer. -/
def selectorLocatorSparseContributionBody (pFlags pAssigned : ℕ) : Stmt :=
  .call pFlags [v 17,v 1,v 15,v 1 +' v 3] 18 ;;
  .call pAssigned [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16] 0

def selectorLocatorSparseContributionTime (m a k b rounds : ℕ) :=
  selectorLocatorRestrictionFlagsTime m (m+k)+selectorLocatorAssignedContributionTime m a k b rounds+95


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light



/-- The actual assigned-column list of a matrix for a subset visitor row. -/
noncomputable def selectorLocatorCatalogColumns {m k rounds columns dim : ℕ}
    (A : Matrix (Fin dim) (Fin columns) (ZMod 2)) (restriction : WalshBandBlock m k)
    (want : Bool) (hRounds : rounds ≤ columns) : List (Fin dim → ZMod 2) :=
  List.ofFn fun j => A.col (selectorLocatorAssignedSelect (selectorGoodSelected restriction) want hRounds j)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Copy the visitor's current subset to the next compact row.
ABI [width, current subset, cursor cell]. -/
def selectorLocatorCatalogAppendBody (pCopy : ℕ) : Stmt :=
  .set 3 (M (v 2)) ;;
  .call pCopy [v 1,v 3,v 0] 4 ;;
  .store (v 2) (v 3 +' v 0) ;;
  .set 0 (k 0)

def selectorLocatorCatalogAppendTime (width : ℕ) := copyTime width+50



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLocatorCandidateBit (rank row : ℕ) := rank / 2^row % 2

/-- Write the candidate rank's bits into one strided binary matrix column.
ABI [first target cell, row stride, rows, powers of two, candidate rank]. -/
def selectorLocatorCandidateColumnBody : Stmt :=
  .for 5 (v 2)
    (.ite (v 4 <' M (v 3 +' (v 2 -' k 1 -' v 5)))
      (.store (v 0 +' (v 2 -' k 1 -' v 5) *' v 1) (k 0))
      (.store (v 0 +' (v 2 -' k 1 -' v 5) *' v 1) (k 1) ;;
        .set 4 (v 4 -' M (v 3 +' (v 2 -' k 1 -' v 5))))) ;;
  .set 0 (k 0)

def selectorLocatorCandidateColumnTime (rows : ℕ) := 105*rows+30



/-- The binary rank enumerates all column vectors, once each. -/
def selectorLocatorCandidateVector {rows : ℕ} (rank : Fin (2^rows)) (row : Fin rows) : ZMod 2 :=
  selectorLocatorCandidateBit rank.val row.val

@[simp] theorem selectorLocatorCandidateVector_val {rows : ℕ}
    (rank : Fin (2^rows)) (i : Fin rows) :
    (selectorLocatorCandidateVector rank i).val = selectorLocatorCandidateBit rank.val i.val := by
  rw [selectorLocatorCandidateVector,ZMod.val_natCast,selectorLocatorCandidateBit,Nat.mod_mod]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Write both candidate columns for the same ambient round.
ABI [left matrix, right matrix, ambient width, left rows, right rows,
round, power table, left candidate rank, right candidate rank]. -/
def selectorLocatorCandidatePairBody (pColumn : ℕ) : Stmt :=
  .call pColumn [v 0 +' v 5,v 2,v 3,v 6,v 7] 9 ;;
  .call pColumn [v 1 +' v 5,v 2,v 4,v 6,v 8] 0

def selectorLocatorCandidatePairTime (m k : ℕ) :=
  selectorLocatorCandidateColumnTime m+selectorLocatorCandidateColumnTime k+70

def SelectorLocatorMatrixWords {rows columns : ℕ} (μ : ℕ → ℤ) (base : ℕ)
    (A : Matrix (Fin rows) (Fin columns) (ZMod 2)) : Prop :=
  ∀ i j, μ (base+i.val*columns+j.val) = ((A i j).val : ℤ)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install the candidate pair at the trial site and score one sparse
restriction against the resulting matrices. The final four words are
[site, powers, left rank, right rank]. -/
def selectorLocatorCandidateScoreTermBody (pPair pScore : ℕ) : Stmt :=
  .call pPair [v 10,v 11,v 14,v 1,v 3,v 18,v 19,v 20,v 21] 22 ;;
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 16,v 17] 0

def selectorLocatorCandidateScoreTermTime (m a k b rounds : ℕ) :=
  selectorLocatorCandidatePairTime m k+selectorLocatorSparseContributionTime m a k b rounds+110


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Traverse a compact family of fixed-width sparse restriction rows and
write one two-word score descriptor per row.
ABI [restriction rows, row width, count, descriptors, context]. -/
def selectorLocatorFamilyTermsBody (pTerm : ℕ) : Stmt :=
  .for 5 (v 2)
    (.call pTerm [v 0 +' v 1 *' v 5,v 3 +' k 2 *' v 5,v 4] 6) ;;
  .set 0 (k 0)

def selectorLocatorFamilyTermsTime (count stepFuel : ℕ) :=
  count*(stepFuel+65)+25


/-- Produce every descriptor once, then invoke the existing exact
multiword accumulator over the resulting record table.
ABI [restriction rows, row width, count, descriptors, context, score, score limbs]. -/
def selectorLocatorFamilyScoreBody (pTerms pAccumulate : ℕ) : Stmt :=
  .call pTerms [v 0,v 1,v 2,v 3,v 4] 7 ;;
  .call pAccumulate [v 5,v 6,v 3,v 2] 0

def selectorLocatorFamilyScoreTime (count stepFuel len : ℕ) :=
  selectorLocatorFamilyTermsTime count stepFuel+selectorLocatorScoreAccumulateTime len count+70



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Install the candidate once and score every restriction against the
same two matrices. The rest of the ABI matches the family scorer.
ABI [matrix A, matrix B, ambient width, left dimension, right dimension,
site, powers, left rank, right rank, family, row width, family size,
descriptors, context, score, score length]. -/
def selectorLocatorCandidateFamilyBody (pPair pFamily : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 16 ;;
  .call pFamily [v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Initialize the catalog cursor, materialize every restriction, and
install and score the current candidate. Candidate-family ABI plus
[subset workspace, cursor cell]. -/
def selectorLocatorBuiltCandidateScoreBody (pCatalog pCandidate : ℕ) : Stmt :=
  .store (v 17) (v 9) ;;
  .call pCatalog [v 3,v 3 +' v 4,v 16,v 17] 18 ;;
  .call pCandidate [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

def selectorLocatorCatalogRowsTime (n width : ℕ) :=
  16*width+n.choose width*(selectorLocatorCatalogAppendTime width+60*width+135)+65

def selectorLocatorBuiltCandidateScoreTime (m k stepFuel len : ℕ) :=
  selectorLocatorCatalogRowsTime (m+k) m+selectorLocatorCandidatePairTime m k+
    selectorLocatorFamilyScoreTime ((m+k).choose m) stepFuel len+230

def SelectorLocatorRowsLoaded (mem : ℕ → ℤ) (rows m k : ℕ) : Prop :=
  ∀ j < (m+k).choose m, ∀ i < m,
    mem (rows+m*j+i) = ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Keep the first maximizing candidate. A strictly better trial replaces
both the incumbent score and its two ranks.
ABI [trial score, incumbent score, limbs, incumbent ranks, trial left, trial right]. -/
def selectorLocatorChooseStepBody (pCompare pCopy : ℕ) : Stmt :=
  .call pCompare [v 0,v 1,v 2] 6 ;;
  .ite (v 6 =' k 1)
    (.call pCopy [v 0,v 1,v 2] 7 ;;
      .store (v 3) (v 4) ;;
      .store (v 3 +' k 1) (v 5) ;;
      .set 0 (k 1))
    (.set 0 (k 0))

def selectorLocatorChooseStepTime (len : ℕ) :=
  selectorLocatorScoreCompareTime len+copyTime len+100


/-- Score one candidate using the built-catalog scorer ABI and immediately
update the incumbent. The last two arguments are its score and rank-record
addresses. -/
def selectorLocatorScoreAndChooseBody (pScore pChoose : ℕ) : Stmt :=
  .call pScore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] 20 ;;
  .call pChoose [v 14,v 18,v 15,v 19,v 7,v 8] 0



/-- The scan begins with candidate zero as incumbent and updates only on
a strict improvement. -/
def selectorLocatorScanWinner (score : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let best := selectorLocatorScanWinner score t
    if score best < score t then t else best

theorem selectorLocatorScanWinner_spec (score : ℕ → ℕ) (count : ℕ) (hCount : 0 < count) :
    let best := selectorLocatorScanWinner score count
    best < count ∧ ∀ i < count, score i ≤ score best ∧
      (score i = score best → best ≤ i) := by
  induction count with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp only [selectorLocatorScanWinner,lt_self_iff_false,ite_false]
      refine ⟨by omega,?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      simp [hi0]
    | succ t =>
      obtain ⟨hBest,hAll⟩ := ih (by omega)
      rw [selectorLocatorScanWinner]
      split
      · rename_i hWin
        refine ⟨by omega,?_⟩
        intro i hi
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
        · have hlt := (hAll i hi').1.trans_lt hWin
          exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩
        · exact ⟨le_rfl,fun _ => le_rfl⟩
      · rename_i hStay
        refine ⟨by omega,?_⟩
        intro i hi
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
        · exact hAll i hi'
        · exact ⟨Nat.le_of_not_gt hStay,fun _ => by omega⟩

/-- Run the score-and-update adapter once per candidate in its native order.
The adapter takes the shared addresses in ctx and the current candidate ordinal. -/
def selectorLocatorCandidateScanBody (pStep : ℕ) : Stmt :=
  .for 2 (v 0) (.call pStep [v 1,v 2] 3) ;;
  .set 0 (k 0)


open APSP.PriceCertificate in
theorem selectorLocatorScanWinner_eq_bestColumn (score : ℕ → ℕ)
    (count : ℕ) (hCount : 0 < count) :
    selectorLocatorScanWinner score count = bestColumn (List.range count) 0 score := by
  let best := selectorLocatorScanWinner score count
  let entries := (List.range count).map (fun i => (i,score i))
  obtain ⟨hb,hSpec⟩ := selectorLocatorScanWinner_spec score count hCount
  letI : BEq (ℕ × ℕ) := instBEqOfDecidableEq
  have hIdx (i : ℕ) (hi : i < count) : entries.idxOf (i,score i) = i := by
    have hNoDup : entries.Nodup :=
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    have hi' : i < entries.length := by simpa [entries] using hi
    have hGet : entries[i] = (i,score i) := by simp [entries]
    rw [← hGet]
    exact hNoDup.idxOf_getElem i hi'
  have hArg : entries.argmax Prod.snd = some (best,score best) := by
    apply List.argmax_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨best,List.mem_range.mpr hb,rfl⟩,?_,?_⟩
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact (hSpec i (List.mem_range.mp hi)).1
    · intro v hv hScore
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      have hi' := List.mem_range.mp hi
      rw [hIdx best hb,hIdx i hi']
      exact (hSpec i hi').2 (Nat.le_antisymm (hSpec i hi').1 hScore)
  unfold bestColumn
  change best = ((entries.argmax Prod.snd).map Prod.fst).getD 0
  rw [hArg]
  rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Visit each right rank for one left rank. ABI [left rank, right count, context]. -/
def selectorLocatorRightSweepBody (pVisit : ℕ) : Stmt :=
  .for 3 (v 1) (.call pVisit [v 0,v 3,v 2] 4) ;;
  .set 0 (k 0)

def selectorLocatorRightSweepTime (rightCount stepFuel : ℕ) :=
  rightCount*(stepFuel+45)+25


/-- Visit all rank pairs in ascending lexicographic order.
ABI [left count, right count, context]. -/
def selectorLocatorRankSweepBody (pRight : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRight [v 3,v 1,v 2] 4) ;;
  .set 0 (k 0)

def selectorLocatorRankSweepTime (leftCount rightCount stepFuel : ℕ) :=
  leftCount*(selectorLocatorRightSweepTime rightCount stepFuel+45)+25


/-- Is a rank pair strictly before the sweep cursor? -/
def SelectorLocatorSeenRank (i j a b : ℕ) : Prop := a < i ∨ (a = i ∧ b < j)

/-- Maximum score so far, with ranks bounded by the domain. The proof
tracks the first occurrence among equal maxima. -/
def SelectorLocatorIncumbent (score : ℕ → ℕ → ℕ) (leftCount rightCount i j a b : ℕ) : Prop :=
  a < leftCount ∧ b < rightCount ∧
  (a = 0 ∧ b = 0 ∨ SelectorLocatorSeenRank i j a b) ∧
  ∀ l < leftCount, ∀ r < rightCount, SelectorLocatorSeenRank i j l r →
    score l r ≤ score a b ∧ (score l r = score a b → ¬ SelectorLocatorSeenRank a b l r)




/-- The loaded incumbent circuit invariant at one cursor. -/
def SelectorLocatorRankSweepState (score : ℕ → ℕ → ℕ)
    (inv : (ℕ → ℤ) → Prop) (L R record best len i j : ℕ) (mem : ℕ → ℤ) : Prop :=
  inv mem ∧ ∃ a b, SelectorLocatorIncumbent score L R i j a b ∧
    mem record = (a : ℤ) ∧ mem (record+1) = (b : ℤ) ∧
    SelectorLocatorLoadedScore mem best len (score a b)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load only the shared configuration fields. The family loop supplies
the current restriction and exact two-word destination directly. -/
def selectorLocatorFamilyTermBody (pScore : ℕ) : Stmt :=
  let field (i : ℕ) := M (v 2 +' Light.k i)
  .call pScore [field 0,field 1,field 2,field 3,field 4,v 1,field 5,field 6,field 7,field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15,v 0] 0

def selectorLocatorFamilyTermTime (scoreFuel : ℕ) := scoreFuel+115



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Reinstall the winning pair using the existing candidate matrix writer.
Candidate-pair ABI with a single rank-record pointer replacing the two ranks. -/
def selectorLocatorWinnerCommitBody (pPair : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 7),M (v 7 +' k 1)] 0


/-- Scan every candidate rank pair, then install the winning columns.
ABI [matrix A, matrix B, ambient width, left dimension, right dimension, site,
powers, winner record, left rank count, right rank count, scoring context]. -/
def selectorLocatorSweepCommitBody (pSweep pCommit : ℕ) : Stmt :=
  .call pSweep [v 8,v 9,v 10] 11 ;;
  .call pCommit [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

/-- The scoring sweep can alter its trial column. The commit needs only
that every other column still agrees with the matrix before the round. -/
def SelectorLocatorRoundMatrixState {rows columns : ℕ}
    (mem : ℕ → ℤ) (base : ℕ) (site : Fin columns)
    (original : Matrix (Fin rows) (Fin columns) (ZMod 2)) : Prop :=
  ∃ current, SelectorLocatorMatrixWords mem base current ∧
    ∀ i j, j ≠ site → current i j = original i j



/-- Use the same little-endian vector ranks as the native writer. The
right column varies fastest, as in the nested native sweep. -/
def selectorLocatorNativeCandidates (m k : ℕ) : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)) :=
  List.ofFn fun rank : Fin (2^m*2^k) =>
    let ij : Fin (2^m) × Fin (2^k) := finProdFinEquiv.symm rank
    (selectorLocatorCandidateVector ij.1,selectorLocatorCandidateVector ij.2)





open APSP.PriceCertificate in
/-- Reconstruct the scorer's assigned lists from the committed prefix. -/
def selectorLocatorAssignedPrefix {I U V : Type*} :
    List (I → Bool × Bool) → List (U × V) → (I → List U × List V) →
      ℕ → (I → List U × List V)
  | selected :: mask, column :: columns, assigned, t+1 =>
    selectorLocatorAssignedPrefix mask columns (extendLocatorFamily selected column assigned) t
  | _, _, assigned, _ => assigned

open APSP.PriceCertificate in
theorem selectorLocatorGreedyColumn_eq_bestColumn
    {I U V S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V)
    (j : Fin mask.length) :
    let columns := (chooseLocatorColumns candidates fallback score mask assigned).1
    let prefixState := selectorLocatorAssignedPrefix mask columns assigned j.val
    columns[j.val]'(by rw [chooseLocatorColumns_length]; exact j.isLt) =
      bestColumn candidates fallback (fun v =>
        score (mask.drop (j.val+1)) (extendLocatorFamily mask[j.val] v prefixState)) := by
  induction mask generalizing assigned with
  | nil => exact j.elim0
  | cons selected mask ih =>
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => rfl
    | succ t =>
      let v := bestColumn candidates fallback (fun v =>
        score mask (extendLocatorFamily selected v assigned))
      let next := extendLocatorFamily selected v assigned
      have ht : t < mask.length := by simpa using hj
      exact ih next ⟨t,ht⟩


open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_eq_replay {I U V : Type*}
    (masks : List (I → Bool × Bool)) (columns : List (U × V))
    (assigned : I → List U × List V) (rounds : ℕ) :
    selectorLocatorAssignedPrefix masks columns assigned rounds =
      replayLocatorColumns (masks.take rounds) (columns.take rounds) assigned := by
  induction rounds generalizing masks columns assigned with
  | zero => cases masks <;> cases columns <;> rfl
  | succ t ih =>
    cases masks with
    | nil => rfl
    | cons selected masks =>
      cases columns with
      | nil => rfl
      | cons v columns =>
        exact ih masks columns (extendLocatorFamily selected v assigned)







/-- Numerator stored at a factor-cache pointer for two remaining counts
and the joint independence bit. -/
def selectorLocatorFactorCacheValue (r s : ℕ) (live : Bool) : ℕ :=
  if live then (∏ q ∈ Finset.range r, (2^(r-q)-1)) * ∏ q ∈ Finset.range s, (2^(s-q)-1)
  else 0










/-- Initialize the tables shared by all conditional-expectation queries.
ABI: prefixes, grid, directory, zero, triangles, scratch, limb width,
largest left count, largest right count, largest triangle index. -/
def selectorLocatorFactorCacheInitBody
    (pPrefixes pGrid pDirectory pFill pTriangles : ℕ) : Stmt :=
  .call pPrefixes [v 0,v 6,v 5,v 7] 10 ;;
  .call pGrid [v 1,v 6,v 5,v 8,v 7 +' k 1,v 6 *' (v 8 +' k 1),v 0] 10 ;;
  .call pDirectory [v 2,v 1,v 3,v 6,(v 7 +' k 1) *' (v 8 +' k 1)] 10 ;;
  .call pFill [v 3,v 6,k 0] 10 ;;
  .call pTriangles [v 4,v 9] 0


/-- The postcondition needed by the scorer after cache initialization. -/
def SelectorLocatorFactorCacheLoaded (mem : ℕ → ℤ)
    (grid directory zeroBase triangles len left right triangleCount : ℕ) : Prop :=
  (∀ r ≤ left, ∀ s ≤ right, ∀ live : Bool,
    let selected := if live then grid+len*(r*(right+1)+s) else zeroBase
    mem (directory+2*(r*(right+1)+s)+live.toNat) = (selected : ℤ) ∧
      SelectorLocatorLoadedScore mem selected len (selectorLocatorFactorCacheValue r s live)) ∧
  (∀ i ≤ triangleCount, mem (triangles+i) = (selectorLocatorTriangle i : ℤ))






def selectorLocatorFactorCacheInitTime (len left right top : ℕ) : ℕ :=
  let prefixFuel := fillTime len+left*(left*75+selectorLocatorScoreAccumulateTime len left+150)+80
  let rowFuel := copyTime len+right*(right*75+selectorLocatorScoreAccumulateTime len right+150)+70
  let pairs := (left+1)*(right+1)
  prefixFuel+((left+1)*(rowFuel+90)+25)+(pairs*100+25)+fillTime len+(65*top+40)+240




/-- Space for a contiguous seed table, live grid, pointer directory, shared
zero, triangle table, and descriptor scratch. -/
def selectorLocatorFactorCacheWords (len left right : ℕ) : ℕ :=
  len*(left+1)+len*((left+1)*(right+1))+2*((left+1)*(right+1))+len+
    (max left right+1)+2*max left right




/-- Scoring iterations retain the catalog, installed trial matrices, and
the caller's fixed cells. Descriptor cells are handled by the loop itself. -/
def SelectorLocatorCandidateStable {m k columns : ℕ}
    (initial mem : ℕ → ℤ) (keep : ℕ → Prop) (rows sourceA sourceB : ℕ)
    (A : Matrix (Fin m) (Fin columns) (ZMod 2))
    (B : Matrix (Fin k) (Fin columns) (ZMod 2)) : Prop :=
  SelectorLocatorRowsLoaded mem rows m k ∧
  SelectorLocatorMatrixWords mem sourceA A ∧ SelectorLocatorMatrixWords mem sourceB B ∧
  ∀ z, keep z → mem z = initial z













end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The subset suffix initializes its whole coordinate interval. -/
theorem oracleLightGoodCatalogSubsetSuffix_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorSubsetSuffixBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorSubsetSuffixBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 1) (a.loc 0) := by
  unfold selectorSubsetSuffixBody pass at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hFor (ready := ready) (by
      intro current live hLoc _ _ _
      refine ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc 1 (by decide)]
      exact Set.mem_insert _ _)
  exact ⟨final,.seq hTrack (.set hDone trivial),
    fun i hi hj => hWrite i hi hj (Set.mem_singleton _)⟩

private def subsetPivotCond : Cond := M (v 2 +' v 4) <' (v 1 -' v 0 +' v 4)
private def subsetPivotStep : Stmt := .ite subsetPivotCond (.set 3 (v 4 +' k 1)) .skip

private theorem subsetPivotLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b origin : State} {ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 0) (subsetPivotStep ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i, i ≠ 3 → i ≠ 4 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 4)
    (hSpan : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 0)) :
    OracleNativeInitializedExec lim P d s a b t ready ready := by
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact .whileFalse hs hf ⟨trivial,trivial⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using ht
    have hRead : OracleNativeConditionReads a ready subsetPivotCond := by
      change ((True ∧ True) ∧ _ ∈ ready) ∧ ((True ∧ True) ∧ True)
      simpa [Expr.val,Op.eval,hLoc] using
        (show ((True ∧ True) ∧ origin.loc 2+a.loc 4 ∈ ready) ∧
          ((True ∧ True) ∧ True) from ⟨⟨⟨trivial,trivial⟩,hSpan _ hStart hj⟩,⟨⟨trivial,trivial⟩,trivial⟩⟩)
    cases hStep with | seq hIf hInc =>
    unfold subsetPivotStep at hIf
    cases hIf with
    | iteTrue hSafe hOn hSet =>
      cases hSet with | set hWrite =>
      cases hInc with | set hInc =>
      exact .whileTrue hs ht ⟨trivial,trivial⟩
        (.seq (.iteTrue hSafe hOn hRead (.set hWrite ⟨trivial,trivial⟩)) (.set hInc ⟨trivial,trivial⟩))
        (ihTail rfl (by intro i h3 h4; simp [Function.update_of_ne,h3,h4,hLoc])
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega))
    | iteFalse hSafe hOff hSkip =>
      cases hSkip
      cases hInc with | set hInc =>
      exact .whileTrue hs ht ⟨trivial,trivial⟩
        (.seq (.iteFalse hSafe hOff hRead .skip) (.set hInc ⟨trivial,trivial⟩))
        (ihTail rfl (by intro i h3 h4; simp [Function.update_of_ne,h3,h4,hLoc])
          (by simp [Expr.val,Op.eval]; omega))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodCatalogSubsetPivot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorSubsetPivotBody a b t)
    (hSpan : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    OracleNativeInitializedExec lim P d selectorSubsetPivotBody a b t ready ready := by
  unfold selectorSubsetPivotBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSet =>
  cases hRet with | set hDone =>
  refine .seq (.seq (.set hSet trivial) (subsetPivotLoop_initialized hLoop rfl ?_ ?_ hSpan))
    (.set hDone trivial)
  · intro i _ hi
    simp [Function.update_of_ne,hi]
  · simp [Expr.val]


theorem oracleLightGoodCatalogSubsetStep_initialized
    {lim : Limits} {P : Program} {d t pPivot pSuffix k n ptr : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (a : ℕ → ℕ)
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word)
    (hSpan : oracleLightDenseSpan ready ptr k)
    (h : Exec lim P d (selectorSubsetStepBody pPivot pSuffix)
      ⟨frame [k,n,ptr],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorSubsetStepBody pPivot pSuffix)
      ⟨frame [k,n,ptr],μ⟩ out t ready final ∧ oracleLightDenseSpan final ptr k := by
  let p := selectorSubsetPivot a n k k
  have hpk : p ≤ k := (selectorSubsetPivot_spec a n k k).1
  unfold selectorSubsetStepBody at h ⊢
  cases h with | seq hCall hBranch =>
  have hSpec := selectorSubsetPivot_meets (d := d+1) a hPivot ha haFit hk hp hn hw hone
  have hPost := oracleLightNativeCall_post (by simpa [frame,Expr.val] using hSpec) hCall
  cases hCall with | call hSafe hBody hD hRun =>
  rw [hPivot,Option.some.injEq] at hBody
  cases hBody
  have hTracked := oracleLightGoodCatalogSubsetPivot_initialized hRun
    (by simpa [frame,Expr.val] using hSpan)
  have hOne := OracleNativeInitializedExec.call (x := 3) hSafe
    (by simp [OracleNativeExpressionReads]) hPivot hD hTracked
  have hRet := hPost.1
  simp only [Function.update_self] at hRet
  cases hBranch with
  | iteFalse hSafe' hCond hSet =>
    cases hSet with | set hSet =>
    exact ⟨ready,.seq hOne (.iteFalse hSafe' hCond ⟨trivial,trivial⟩ (.set hSet trivial)),hSpan⟩
  | iteTrue hSafe' hCond hCall =>
    have hpos : 0 < p := by
      simpa [Cond.Holds,Expr.val,frame,Function.update_self,hRet,p] using hCond
    cases hCall with | call hArgs hActual hDepth hRun' =>
    rw [hSuffix,Option.some.injEq] at hActual
    cases hActual
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := ready) hRun'
    have hPivotLive := hSpan ((p : ℤ)-1) (by omega) (by omega)
    refine ⟨final,.seq hOne (.iteTrue hSafe' hCond ⟨trivial,trivial⟩ (.call hArgs ?_
      hSuffix hDepth hTrack)),fun i hi hj => hTrack.keeps (hSpan i hi hj)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl)
    · exact ⟨⟨trivial,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨trivial,trivial⟩⟩
    · refine ⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,?_⟩,trivial⟩
      simpa [Expr.val,Op.eval,frame,Function.update_of_ne,hRet,p] using hPivotLive


private theorem subsetCall_keepsLocal
    {lim : Limits} {P : Program} {d t p slot : ℕ} {args : List Expr} {a b : State}
    (h : Exec lim P d (.call p args slot) a b t) (i : ℕ) (hi : i ≠ slot) :
    b.loc i = a.loc i := by
  cases h
  simp [Function.update_of_ne hi]

private theorem subsetVisitLoop_initialized
    {lim : Limits} {P : Program} {d t pVisit pStep : ℕ} {s : Stmt} {a b origin : State}
    {ready : Set ℤ} (Inv : Light.State → Set ℤ → Prop) (Seen : Light.State → Set ℤ → Prop)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (k 0 <' v 4)
      (.call pVisit [v 0,v 2,v 3] 5 ;; .call pStep [v 0,v 1,v 2] 4))
    (hLoc : ∀ i < 4, a.loc i = origin.loc i)
    (hInv : Inv a ready)
    (hVisit : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = origin.loc i) → 0 < start.loc 4 → Inv start live →
      Exec lim P d (.call pVisit [v 0,v 2,v 3] 5) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pVisit [v 0,v 2,v 3] 5)
        start stop work live next ∧ Seen stop next)
    (hStep : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = origin.loc i) → Seen start live →
      Exec lim P d (.call pStep [v 0,v 1,v 2] 4) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pStep [v 0,v 1,v 2] 4)
        start stop work live next ∧ Inv stop next) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧ Inv b final ∧
      b.loc 4 ≤ 0 := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,hInv,
      by simpa [Cond.Holds,Expr.val] using hf⟩
  | whileTrue hs ht hBody hTail _ ihTail =>
    cases hCode
    cases hBody with | seq hV hS =>
    obtain ⟨middle,hV',hSeen⟩ := hVisit hLoc (by simpa [Cond.Holds,Expr.val] using ht) hInv hV
    have hLoc' i (hi : i < 4) :=
      (subsetCall_keepsLocal hV i (by omega)).trans (hLoc i hi)
    obtain ⟨next,hS',hInv'⟩ := hStep hLoc' hSeen hS
    have hLoc'' i (hi : i < 4) :=
      (subsetCall_keepsLocal hS i (by omega)).trans (hLoc' i hi)
    obtain ⟨final,hTail',hEnd,hStop⟩ := ihTail rfl hLoc'' hInv' hVisit hStep
    exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq hV' hS') hTail',hEnd,hStop⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track every native subset visit and advance. Invariants may use the
heap and the initialization set at the transition boundaries. -/
theorem oracleLightGoodCatalogVisitSubsets_initialized
    {lim : Limits} {P : Program} {d t pVisit pStep : ℕ} {a b : State} {ready : Set ℤ}
    (Inv Seen : Light.State → Set ℤ → Prop)
    (h : Exec lim P d (selectorVisitSubsetsBody pVisit pStep) a b t)
    (hInit : Inv ⟨Function.update a.loc 4 1,a.mem⟩ ready)
    (hVisit : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = a.loc i) → 0 < start.loc 4 → Inv start live →
      Exec lim P d (.call pVisit [v 0,v 2,v 3] 5) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pVisit [v 0,v 2,v 3] 5)
        start stop work live next ∧ Seen stop next)
    (hStep : ∀ {work} {start stop : State} {live : Set ℤ},
      (∀ i < 4, start.loc i = a.loc i) → Seen start live →
      Exec lim P d (.call pStep [v 0,v 1,v 2] 4) start stop work →
      ∃ next, OracleNativeInitializedExec lim P d (.call pStep [v 0,v 1,v 2] 4)
        start stop work live next ∧ Inv stop next) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorVisitSubsetsBody pVisit pStep)
      a b t ready final ∧ ∃ before : State, before.mem = b.mem ∧ Inv before final ∧ before.loc 4 ≤ 0 := by
  unfold selectorVisitSubsetsBody at h ⊢
  cases h with | seq hInitRun hRest =>
  cases hInitRun with | set hInitSafe =>
  cases hRest with | @seq _ _ before _ _ _ _ _ hWhile hSet =>
  cases hSet with | set hDone =>
  obtain ⟨final,hTrack,hInv,hStop⟩ := subsetVisitLoop_initialized
    (origin := a) Inv Seen hWhile rfl
    (by intro i hi; simp [Function.update_of_ne (show i ≠ 4 by omega)]) hInit hVisit hStep
  refine ⟨final,.seq (.set hInitSafe trivial) (.seq hTrack (.set hDone trivial)),?_⟩
  exact ⟨before,rfl,hInv,hStop⟩



theorem oracleLightGoodCatalogBuild_initialized
    {lim : Limits} {P : Program} {d t pVisit pInit pLoop : ℕ}
    {a b : State} {ready : Set ℤ} (Q : (ℕ → ℤ) → Set ℤ → Prop)
    (hVisit : P[pVisit]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (h : Exec lim P d (selectorBuildGoodCatalogBody pVisit) a b t)
    (hScan : ∀ stop steps,
      Exec lim P (d+1) (selectorInitVisitSubsetsBody pInit pLoop)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],Function.update a.mem (a.loc 4).toNat 0⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorInitVisitSubsetsBody pInit pLoop)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],Function.update a.mem (a.loc 4).toNat 0⟩ stop steps
        (insert (a.loc 4) ready) final ∧ Q stop.mem final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorBuildGoodCatalogBody pVisit)
      a b t ready final ∧ Q b.mem final := by
  unfold selectorBuildGoodCatalogBody at h ⊢
  cases h with | seq hStore hRest =>
  cases hStore with | store hAddr hValue hFit =>
  cases hRest with | seq hCall hSet =>
  cases hCall with | call hArgs hCode hDepth hRun =>
  rw [hVisit,Option.some.injEq] at hCode
  cases hCode
  cases hSet with | set hRet =>
  obtain ⟨final,hTrack,hDone⟩ := hScan _ _ (by simpa [Expr.val] using hRun)
  refine ⟨final,.seq (.store hAddr hValue hFit trivial trivial) (.seq
    (.call hArgs (by simp [OracleNativeExpressionReads]) hVisit hDepth ?_)
    (.set hRet ?_)),hDone⟩
  · simpa [Expr.val] using hTrack
  · refine ⟨trivial,?_⟩
    simpa [Expr.val,Function.update_of_ne] using hTrack.keeps
      (Set.mem_insert (a.loc 4) ready)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def goodComplementCheck : Cond := M (v 0 +' v 4) =' k 1
private def goodComplementStep : Stmt :=
  .ite goodComplementCheck (.set 6 (v 6 +' M (v 3 +' v 4)))
    (.store (v 2 +' v 5) (v 4) ;; .set 5 (v 5 +' k 1))

private theorem goodComplementLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 1) (goodComplementStep ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i < 4, a.loc i = origin.loc i) (hStart : 0 ≤ a.loc 4)
    (hKeep : known ⊆ ready)
    (hFlags : oracleLightDenseSpan known (origin.loc 0) (origin.loc 1))
    (hPowers : oracleLightDenseSpan known (origin.loc 3) (origin.loc 1))
    (hDst : oracleLightDenseSpan ready (origin.loc 2) (a.loc 5)) (hPos : 0 ≤ a.loc 5) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 2) (b.loc 5) := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,hDst⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hLoc 1 (by decide)] using ht
    have hRead : OracleNativeConditionReads a ready goodComplementCheck := by
      change ((True ∧ True) ∧ _ ∈ ready) ∧ True
      refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
      simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hKeep (hFlags _ hStart hj)
    cases hStep with | seq hIf hInc =>
    unfold goodComplementStep at hIf
    cases hIf with
    | iteTrue hSafe hOn hSet =>
      cases hSet with | set hSet =>
      cases hInc with | set hInc =>
      obtain ⟨final,hRest,hSpan⟩ := ihTail rfl (by intro i hi; simp [Function.update_of_ne,
        show i ≠ 4 by omega,show i ≠ 6 by omega,hLoc i hi])
        (by simp [Expr.val,Op.eval]; omega) hKeep
        (by simpa [Function.update_of_ne]) (by simpa [Function.update_of_ne])
      refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq (.iteTrue hSafe hOn hRead
        (.set hSet ?_)) (.set hInc ⟨trivial,trivial⟩)) hRest,hSpan⟩
      refine ⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩
      simpa [Expr.val,Op.eval,hLoc 3 (by decide)] using hKeep (hPowers _ hStart hj)
    | iteFalse hSafe hOff hWrite =>
      cases hWrite with | seq hStore hNext =>
      cases hStore with | store hA hV hF =>
      cases hNext with | set hNext =>
      cases hInc with | set hInc =>
      let next := insert ((v 2 +' v 5).val a) ready
      have hSpan : oracleLightDenseSpan next (origin.loc 2) (a.loc 5+1) := by
        intro i hi hj
        by_cases he : i = a.loc 5
        · subst i
          simp [next,Expr.val,Op.eval,hLoc 2 (by decide)]
        · exact Set.mem_insert_of_mem _ (hDst i hi (by omega))
      obtain ⟨final,hRest,hDone⟩ := ihTail (ready := next) rfl
        (by intro i hi; simp [Function.update_of_ne,show i ≠ 4 by omega,show i ≠ 5 by omega,hLoc i hi])
        (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
        (hKeep.trans (Set.subset_insert _ _))
        (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hSpan)
        (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      exact ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩ (.seq (.iteFalse hSafe hOff hRead
        (.seq (.store hA hV hF ⟨trivial,trivial⟩ trivial) (.set hNext ⟨trivial,trivial⟩)))
        (.set hInc ⟨trivial,trivial⟩)) hRest,hDone⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The complement scan reads exactly the initialized flag and power
intervals. Its physical output prefix ends at the native omission counter. -/
theorem oracleLightGoodCatalogComplement_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodComplementBody a b t)
    (hCount : a.loc 5 = 0)
    (hFlags : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodComplementBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 2) (b.loc 5) := by
  unfold selectorGoodComplementBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := goodComplementLoop_initialized (origin := a)
    (known := ready) hLoop rfl
    (by intro i hi; simp [Function.update_of_ne,show i ≠ 4 by omega])
    (by simp [Expr.val]) Set.Subset.rfl hFlags hPowers
    (by intro i hi hj; simp [Function.update_of_ne,Expr.val,hCount] at hj; omega)
    (by simp [Function.update_of_ne,hCount])
  exact ⟨final,.seq (.seq (.set hSet trivial) hTrack) (.set hDone ⟨trivial,trivial⟩),
    by simpa [Function.update_of_ne] using hSpan⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def restrictionRowValue := M (v 0 +' M (v 3 +' v 4))
private def restrictionRowAddress := v 1 +' v 4

private theorem restrictionRowLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {columns : ℤ} {s : Stmt} {a b origin : State}
    {known ready : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 4 <' v 2)
      (.store restrictionRowAddress restrictionRowValue ;; .set 4 (v 4 +' k 1)))
    (hLoc : ∀ i, i ≠ 4 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 4) (hKeep : known ⊆ ready)
    (hSites : oracleLightDenseSpan known (origin.loc 3) (origin.loc 2))
    (hSource : oracleLightDenseSpan known (origin.loc 0) columns)
    (hSitesEnd : origin.loc 3+origin.loc 2 ≤ origin.loc 1)
    (hBase : 0 ≤ origin.loc 1) (hSitesBase : 0 ≤ origin.loc 3)
    (hFrame : ∀ z : ℕ, (z : ℤ) < origin.loc 1 → a.mem z = origin.mem z)
    (hItem : ∀ i : ℤ, 0 ≤ i → i < origin.loc 2 →
      0 ≤ origin.mem (origin.loc 3+i).toNat ∧ origin.mem (origin.loc 3+i).toNat < columns) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      (∀ i : ℤ, a.loc 4 ≤ i → i < origin.loc 2 → origin.loc 1+i ∈ final) ∧
      ∀ z : ℕ, (z : ℤ) < origin.loc 1 → b.mem z = origin.mem z := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 4 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide)] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,fun i hi hj => (hStop (hi.trans_lt hj)).elim,hFrame⟩
  | @whileTrue dep a mid _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 4 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide)] using ht
    cases hStep with | seq hStore hInc =>
    cases hStore with | store ha hv hf =>
    cases hInc with | set hi =>
    let dst := origin.loc 1+a.loc 4
    let next := insert (restrictionRowAddress.val a) ready
    have hDst : restrictionRowAddress.val a = dst := by
      simp [restrictionRowAddress,dst,Expr.val,Op.eval,hLoc]
    have hBelow : ((origin.loc 3+a.loc 4).toNat : ℤ) < origin.loc 1 := by omega
    have hVal := hFrame _ hBelow
    have hReads : OracleNativeExpressionReads a ready restrictionRowValue := by
      unfold restrictionRowValue
      change (True ∧ ((True ∧ True) ∧ _ ∈ ready)) ∧ _ ∈ ready
      refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc] using hKeep (hSites _ hStart hj)
      · have hIndex := hItem _ hStart hj
        simpa [Expr.val,Op.eval,hLoc,hVal] using
          hKeep (hSource _ hIndex.1 hIndex.2)
    have hTracked := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready) ha hv hf
      (by simp [restrictionRowAddress,OracleNativeExpressionReads]) hReads
    obtain ⟨final,hRest,hWritten,hFinalFrame⟩ := ihTail (ready := next) rfl
      (by intro i hn; simp [Function.update_of_ne,hn,hLoc])
      (by simp [Expr.val,Op.eval]; omega)
      (hKeep.trans (Set.subset_insert _ _)) (by
        intro z hz
        change Function.update a.mem (restrictionRowAddress.val a).toNat (restrictionRowValue.val a) z = _
        rw [hDst,Function.update_of_ne (by dsimp [dst]; omega)]
        exact hFrame z hz)
    refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq hTracked (.set hi ⟨trivial,trivial⟩)) hRest,?_,hFinalFrame⟩
    intro i hlo hhi
    by_cases he : i = a.loc 4
    · subst i
      change dst ∈ final
      rw [← hDst]
      exact hRest.keeps (Set.mem_insert _ _)
    · exact hWritten i (by simp [Expr.val,Op.eval]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightGoodRestrictionRow_initialized
    {lim : Limits} {P : Program} {d t src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorGoodRestrictionRowBody ⟨frame [src,dst,size,sites],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src columns) (hSites : oracleLightDenseSpan ready sites size)
    (hSitesEnd : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodRestrictionRowBody
      ⟨frame [src,dst,size,sites],μ⟩ out t ready final ∧ oracleLightDenseSpan final dst size ∧
      ∀ z < dst, out.mem z = μ z := by
  let origin : State := ⟨frame [src,dst,size,sites],μ⟩
  unfold selectorGoodRestrictionRowBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨final,hTrack,hWrote,hFrame⟩ := restrictionRowLoop_initialized
    (columns := columns) (origin := origin) (known := ready) (ready := ready) hLoop rfl
    (by intro i hi; simp [origin,Function.update_of_ne,hi]) (by simp [Expr.val])
    Set.Subset.rfl (by simpa [origin,frame] using hSites) (by simpa [origin,frame] using hSource)
    (by simp [origin,frame]; exact_mod_cast hSitesEnd) (by simp [origin,frame]) (by simp [origin,frame])
    (by intro z hz; rfl) (by
      intro i hi hj
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj' : j < size := by exact_mod_cast (show (j : ℤ) < size by simpa [origin,frame] using hj)
      change 0 ≤ μ ((sites : ℤ)+(j : ℤ)).toNat ∧ μ ((sites : ℤ)+(j : ℤ)).toNat < (columns : ℤ)
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hItem j hj')
  refine ⟨final,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),
    by simpa [origin,frame,Expr.val,oracleLightDenseSpan] using hWrote,?_⟩
  intro z hz
  exact hFrame z (by simpa [origin,frame] using (show (z : ℤ) < dst by exact_mod_cast hz))


private def restrictionArgs : List Expr := [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3]

private theorem restrictionRows_initialized
    {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {s : Stmt} {a b : State} {known ready : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.call pRow restrictionArgs 6 ;; .set 5 (v 5 +' k 1)))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = frame [src,columns,size,sites,dst] i)
    (hStart : 0 ≤ a.loc 5) (hKeep : known ⊆ ready)
    (hSource : oracleLightDenseSpan known src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan known sites size)
    (hSep : sites+size ≤ dst)
    (hFrame : ∀ z < dst, a.mem z = μ z)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      (∀ i : ℕ, a.loc 5 ≤ (i : ℤ) → i < size →
        oracleLightDenseSpan final (dst+i*size : ℕ) size) ∧
      ∀ z < dst, b.mem z = μ z := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 5 < (size : ℤ) := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide),frame] using hf
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,
      fun i hi hj => (hStop (hi.trans_lt (by exact_mod_cast hj))).elim,hFrame⟩
  | @whileTrue dep a _ _ _ _ _ _ hs ht hStep hTail _ ihTail =>
    cases hCode
    have hAt : a.loc 5 < (size : ℤ) := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide),frame] using ht
    obtain ⟨row,hRowIndex⟩ := Int.eq_ofNat_of_zero_le hStart
    have hr : row < size := by rw [hRowIndex] at hAt; exact_mod_cast hAt
    have hMul : row*columns+columns ≤ size*columns := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right columns hr
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hSafe hCode hDepth hRun =>
    rw [hRow,Option.some.injEq] at hCode
    cases hCode
    cases hInc with | set hInc =>
    obtain ⟨next,hTrack,hCurrent,hAfter⟩ := oracleLightGoodRestrictionRow_initialized
      (src := src+row*columns) (dst := dst+row*size) (size := size) (sites := sites) (columns := columns)
      (ready := ready)
      (by simpa [restrictionArgs,Expr.val,Op.eval,hLoc,hRowIndex,frame,Nat.cast_add,Nat.cast_mul] using hRun)
      (by
        intro i hi hj
        have hFirst : (row : ℤ)*columns+i < (size*columns : ℕ) := by
          exact (Int.add_lt_add_left hj _).trans_le (by exact_mod_cast hMul)
        simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using
          hKeep (hSource ((row : ℤ)*columns+i) (by positivity) hFirst))
      (fun i hi hj => hKeep (hSites i hi hj)) (by omega)
      (by intro i hi; rw [hFrame _ (by omega)]; exact hItem i hi)
    obtain ⟨final,hTail',hLater,hDone⟩ := ihTail (ready := next) rfl
      (by intro i h5 h6; simp [Function.update_of_ne,h5,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKeep.trans hTrack.keeps)
      (by intro z hz; exact (hAfter z (by omega)).trans (hFrame z hz))
    refine ⟨final,.whileTrue hs ht ⟨trivial,trivial⟩
      (.seq (.call hSafe (by simp [restrictionArgs,OracleNativeExpressionReads]) hRow hDepth ?_)
        (.set hInc ⟨trivial,trivial⟩)) hTail',?_,hDone⟩
    · simpa [restrictionArgs,Expr.val,Op.eval,hLoc,hRowIndex,frame,Nat.cast_add,Nat.cast_mul] using hTrack
    · intro i hi hj j hj₀ hjEnd
      by_cases he : i = row
      · subst i
        exact hTail'.keeps (hCurrent j hj₀ hjEnd)
      · exact hLater i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hj j hj₀ hjEnd
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every contiguous restriction row is initialized before elimination. -/
theorem oracleLightGoodRestriction_initialized
    {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (size*size : ℕ) ∧ ∀ z < dst, out.mem z = μ z := by
  unfold selectorGoodRestrictionBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSet =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hRows,hFrame⟩ :=
    restrictionRows_initialized hRow hLoop rfl (known := ready)
      (by intro i h5 h6; simp [Function.update_of_ne,h5]) (by simp [Expr.val])
      Set.Subset.rfl hSource hSites hSep (by intro z hz; rfl) hItem
  refine ⟨final,.seq (.seq (.set hSet trivial) hTrack) (.set hDone trivial),?_,hFrame⟩
  intro i hi hj
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hj' : j < size*size := by exact_mod_cast hj
  have hPos : 0 < size := by
    cases size with
    | zero => simp at hj'
    | succ _ => omega
  have hRowFit : j/size < size := (Nat.div_lt_iff_lt_mul hPos).mpr hj'
  have hColFit : j%size < size := Nat.mod_lt _ hPos
  have hColFitZ : ((j%size : ℕ) : ℤ) < size := by exact_mod_cast hColFit
  have hCell := hRows (j/size) (by exact Int.natCast_nonneg _) hRowFit (j%size : ℕ) (by positivity) hColFitZ
  have hDecode : dst+j/size*size+j%size = dst+j := by
    have he := Nat.div_add_mod j size
    rw [Nat.mul_comm] at he
    omega
  rw [← Nat.cast_add,← hDecode]
  simpa only [Nat.cast_add] using hCell


/-- The restriction-test wrapper invokes elimination on the matrix
initialized by its first call. -/
theorem oracleLightGoodRestrictionTest_initialized
    {lim : Limits} {P : Program} {d t pRestrict pRow pDet pStage src columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (h : Exec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns)
    (hRunDet : ∀ mem stop work (live : Set ℤ), ready ⊆ live →
      oracleLightDenseSpan live dst (size*size : ℕ) →
      (∀ z < dst, mem z = μ z) →
      Exec lim P (d+1) (selectorGoodBinaryDeterminantBody pStage)
        ⟨frame [dst,size,scratch],mem⟩ stop work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorGoodBinaryDeterminantBody pStage)
        ⟨frame [dst,size,scratch],mem⟩ stop work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t ready final := by
  unfold selectorGoodRestrictionTestBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hRestrict,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨mid,hTracked,hLive,hFrame⟩ := oracleLightGoodRestriction_initialized (ready := ready)
    hRow (by simpa [frame,Expr.val] using hRun) hSource hSites hSep hItem
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hDet,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hDetTrack⟩ := hRunDet _ _ _ mid hTracked.keeps hLive hFrame
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRun')
  refine ⟨final,.seq (.call (r' := mid) hArgs (by simp [OracleNativeExpressionReads]) hRestrict hDepth ?_)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hDet hDepth' ?_)⟩
  · simpa [frame,Expr.val] using hTracked
  · simpa [frame,Expr.val,Function.update_of_ne] using hDetTrack

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Track the actual two-call restriction tester from initialized source
and index tables through the complete native GF(2) determinant. -/
theorem oracleLightGoodRestrictionTestConcrete_initialized
    {lim : Limits} {P : Program}
    {d t pRestrict pRow pDet pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd
      src columns size sites dst scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (h : Exec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan ready src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan ready sites size)
    (hSep : sites+size ≤ dst)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [src,columns,size,sites,dst,scratch],μ⟩ out t ready final := by
  refine oracleLightGoodRestrictionTest_initialized hRestrict hRow hDet h hSource hSites hSep hItem ?_
  intro mem stop work live _ hLive _ hRun
  exact oracleLightGoodBinaryDeterminant_initialized hStage hFind hMaybeSwap hSwap hCopy hEliminate hAdd
    hRun (by simpa [frame,Nat.cast_mul] using hLive)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized execution of the concrete good-catalog scan

`selectorGoodCatalogConcrete_meets` gives the functional behaviour of the native scan. This
file tracks the initialized heap reads of the same scan. The heap facts needed are:
* the two loaded matrices, the powers table and the tester context are live;
* the whole region from the coordinate buffer to the end of the tester scratch is live.
  The catalog phase makes this region live with one `fill` before the scan.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- A verified procedure specification applies to any execution of its body. -/
theorem pcMeets_post {lim : Limits} {P : Program} {p d T t : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} {body : Stmt} {out : State}
    (hMeets : Meets lim P p d vals μ T Q) (hCode : P[p]? = some body)
    (h : Exec lim P d body ⟨frame vals,μ⟩ out t) : Q (out.loc 0) out.mem := by
  obtain ⟨b,hb,ref,tRef,hRef,_,hPost⟩ := hMeets
  rw [hCode,Option.some.injEq] at hb
  subst hb
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

theorem pcDenseSpan_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hr : r ⊆ r') : oracleLightDenseSpan r' base len :=
  fun i hi hl => hr (h i hi hl)

theorem pcDenseSpan_sub {r : Set ℤ} {base len base' len' : ℕ}
    (h : oracleLightDenseSpan r base len) (hb : base ≤ base') (hl : base'+len' ≤ base+len) :
    oracleLightDenseSpan r base' len' := by
  intro i hi hl'
  have := h (base'-base+i) (by omega) (by omega)
  convert this using 1
  omega

/-- Fill, scatter and complement read only initialized cells, given the sites and powers. -/
theorem pcPrepare_initialized
    {lim : Limits} {P : Program} {d t pFill pScatter pComplement : ℕ}
    {a b : State} {ready : Set ℤ}
    (hFill : P[pFill]? = some fillBody) (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hSites : oracleLightDenseSpan ready (a.loc 0) (a.loc 1))
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 3))
    (h : Exec lim P d (selectorGoodPrepareCandidateBody pFill pScatter pComplement) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorGoodPrepareCandidateBody pFill pScatter pComplement) a b t ready final := by
  unfold selectorGoodPrepareCandidateBody at h ⊢
  cases h with | seq hFirst hRest =>
  obtain ⟨r₁,hFillTrack,hFlags⟩ := oracleLightFillCall_initialized hFill hFirst
    (by simp [OracleNativeExpressionReads])
  cases hFirst with | call hSafe hCode hD hRun =>
  cases hRest with | seq hSecond hThird =>
  obtain ⟨r₂,hScatterTrack⟩ := oracleLightScatterCall_initialized hScatter hSecond
    (by simp [OracleNativeExpressionReads])
    (by
      intro i hi hj
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hSites i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  cases hSecond with | call hSafe' hCode' hD' hRun' =>
  cases hThird with | call hSafe'' hCode'' hD'' hRun'' =>
  rw [hComplement,Option.some.injEq] at hCode''
  cases hCode''
  obtain ⟨final,hComplementTrack,_⟩ := oracleLightGoodCatalogComplement_initialized
    (ready := r₂) hRun'' (by simp [frame,Expr.val,Function.update_of_ne])
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hFlags i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
    (by
      intro i hi hj
      apply hScatterTrack.keeps
      apply hFillTrack.keeps
      simpa [frame,Expr.val,Function.update_of_ne] using hPowers i hi
        (by simpa [frame,Expr.val,Function.update_of_ne] using hj))
  exact ⟨final,.seq hFillTrack (.seq hScatterTrack (.call hSafe''
    (by simp [OracleNativeExpressionReads]) hComplement hD'' hComplementTrack))⟩

set_option maxHeartbeats 2000000 in
/-- The concrete candidate tester reads only initialized cells when the matrices, the
selected sites, the powers and its whole scratch are live. -/
theorem pcCandidateTest_initialized
    {lim : Limits} {P : Program} {d t pPrepare pTest pFill pScatter pComplement pRestrict pRow
      pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd m k srcLeft srcRight sites powers fr
      omitted work scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (M : BinaryLocatorMatrixPair m k) (s : WalshBandBlock m k)
    (pick : Fin m ↪ Fin (m+k))
    (hSelected : ∀ j : Fin (m+k), j ∈ s.val ↔ ∃ i, pick i = j)
    (hPrepare : P[pPrepare]? = some (selectorGoodPrepareCandidateBody pFill pScatter pComplement))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hComplement : P[pComplement]? = some selectorGoodComplementBody)
    (hTest : P[pTest]? = some (selectorGoodRestrictionTestBody pRestrict pDet))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hLeft : srcLeft+m*(m+k) ≤ fr) (hRight : srcRight+k*(m+k) ≤ fr)
    (hSites : sites+m ≤ fr) (hPowers : powers+(m+k) ≤ fr)
    (hRoom : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space)
    (hOm : omitted = fr+(m+k)) (hWk : work = omitted+(m+k))
    (hSc : scratch = work+(m+k)*(m+k)+(m+k))
    (hA : ∀ i j, μ (srcLeft+i.val*(m+k)+j.val) = ((M.1 i j).val : ℤ))
    (_hB : ∀ i j, μ (srcRight+i.val*(m+k)+j.val) = ((M.2 i j).val : ℤ))
    (hPick : ∀ i : Fin m, μ (sites+i.val) = ((pick i).val : ℤ))
    (hPow : ∀ i < m+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hLeftLive : oracleLightDenseSpan ready srcLeft (m*(m+k) : ℕ))
    (hRightLive : oracleLightDenseSpan ready srcRight (k*(m+k) : ℕ))
    (hSitesLive : oracleLightDenseSpan ready sites m)
    (hPowLive : oracleLightDenseSpan ready powers (m+k : ℕ))
    (hScrLive : oracleLightDenseSpan ready fr (selectorGoodCandidateScratch (m+k) : ℕ))
    (h : Exec lim P d (selectorGoodCandidateTestBody pPrepare pTest)
      ⟨frame [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodCandidateTestBody pPrepare pTest)
      ⟨frame [srcLeft,srcRight,m,k,sites,fr,omitted,powers,work,scratch],μ⟩ out t ready final := by
  subst hOm hWk hSc
  let n := m+k
  have hScratchSpace : fr+n+n+n*n+n+n ≤ lim.space := by
    unfold selectorGoodCandidateScratch at hRoom; dsimp [n]; nlinarith
  have hM : m ≤ n := by dsimp [n]; omega
  have hK : k ≤ n := by dsimp [n]; omega
  have hM2 : m*m ≤ n*n := Nat.mul_le_mul hM hM
  have hK2 : k*k ≤ n*n := Nat.mul_le_mul hK hK
  have hN : (n : ℤ) ≤ lim.word := by
    have : n < 2^n := Nat.lt_two_pow_self
    have : ((n : ℕ) : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast this.le
    exact this.trans hWord
  have hScr (a len : ℕ) (ha : fr ≤ a) (hl : a+len ≤ fr+n+n+n*n+n+n) :
      oracleLightDenseSpan ready a len :=
    pcDenseSpan_sub hScrLive ha (by unfold selectorGoodCandidateScratch; dsimp [n] at hl ⊢; nlinarith)
  unfold selectorGoodCandidateTestBody at h ⊢
  cases h with | seq hPrep hRest =>
  cases hPrep with | @call _ _ prepared _ _ _ _ tP hSafe hCode hD hRun =>
  rw [hPrepare,Option.some.injEq] at hCode
  cases hCode
  have hRunP : Exec lim P (d+1) (selectorGoodPrepareCandidateBody pFill pScatter pComplement)
      ⟨frame [sites,m,fr,((m+k : ℕ) : ℤ),((fr+(m+k) : ℕ) : ℤ),powers],μ⟩ prepared tP := by
    simpa [frame,Expr.val,Op.eval] using hRun
  obtain ⟨r₁,hPrepTrack⟩ := pcPrepare_initialized (ready := ready) hFill hScatter hComplement
    (by simpa [frame] using hSitesLive) (by simpa [frame] using hPowLive) hRunP
  -- prepare semantics
  let rank (i : ℕ) := if hi : i < m then (pick ⟨i,hi⟩).val else 0
  have hRank (i : ℕ) (hi : i < m) : rank i < m+k ∧ μ (sites+i) = (rank i : ℤ) := by
    simp only [rank,dif_pos hi]
    exact ⟨(pick ⟨i,hi⟩).isLt,hPick ⟨i,hi⟩⟩
  have hMem (j : Fin (m+k)) : j ∈ s.val ↔ ∃ i < m, rank i = j.val := by
    rw [hSelected]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,by simp [rank,i.isLt]⟩
    · rintro ⟨i,hi,heq⟩
      exact ⟨⟨i,hi⟩,Fin.ext (by simpa [rank,hi] using heq)⟩
  have hPrepMeets := selectorGoodPrepareCandidate_meets (d := d+1) (dst := fr+(m+k)) (flags := fr)
    (μ := μ) s rank hPrepare hFill hScatter hComplement
    (by omega) hSpace hWord hOne (by omega) (by omega) (by omega) (by omega)
    (Or.inr hSites) (Or.inr hPowers) (Or.inl le_rfl) (Or.inl (by omega))
    hRank hMem hPow
  have hPrepPost := pcMeets_post hPrepMeets hPrepare hRunP
  obtain ⟨_,hOmitVals,hPrepFrame⟩ := hPrepPost
  have hOmitLen := selectorGoodOmittedPrefix_length s
  have hKeepP (z : ℕ) (hz : z < fr) : prepared.mem z = μ z :=
    hPrepFrame z ⟨Or.inl hz,Or.inl (by omega)⟩
  -- left restriction test
  cases hRest with | seq hLeftCall hBranch =>
  cases hLeftCall with | @call _ _ lefted _ _ _ _ tL hSafeL hCodeL hDL hRunL =>
  rw [hTest,Option.some.injEq] at hCodeL
  cases hCodeL
  have hRunL' : Exec lim P (d+1) (selectorGoodRestrictionTestBody pRestrict pDet)
      ⟨frame [srcLeft,((m+k : ℕ) : ℤ),m,sites,((fr+(m+k)+(m+k) : ℕ) : ℤ),
        ((fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k) : ℕ) : ℤ)],prepared.mem⟩ lefted tL := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRunL
  have hLeftIndex (i : Fin m) (j : Fin n) : srcLeft+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcLeft+m*n ≤ fr at hLeft
    omega
  have hRightIndex (i : Fin k) (j : Fin n) : srcRight+i.val*n+j.val < fr := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hj := j.isLt
    change srcRight+k*n ≤ fr at hRight
    omega
  have hLoadedL (i : Fin m) (j : Fin n) :
      prepared.mem (srcLeft+i.val*n+j.val) = ((M.1 i j).val : ℤ) :=
    (hKeepP _ (hLeftIndex i j)).trans (hA i j)
  have hReadL (i : Fin m) : prepared.mem (sites+i.val) = ((pick i).val : ℤ) :=
    (hKeepP _ (by have := i.isLt; omega)).trans (hPick i)
  obtain ⟨r₂,hLeftTrack⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r₁)
    hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRunL'
    (pcDenseSpan_mono (by simpa [Nat.mul_comm] using hLeftLive) hPrepTrack.keeps)
    (pcDenseSpan_mono hSitesLive hPrepTrack.keeps) (by omega)
    (by
      intro i hi
      have := hReadL ⟨i,hi⟩
      simp only at this
      rw [this]
      exact ⟨by positivity,by exact_mod_cast (pick ⟨i,hi⟩).isLt⟩)
  have hLeftMeets := selectorGoodRestrictionTest_meets (d := d+1) M.1 pick hTest hRestrict hRow hDet
    hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace hOne hN
    (hLeft.trans (by omega)) (dst := fr+(m+k)+(m+k)) (scratch := fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k))
    (by dsimp [n] at hScratchSpace; nlinarith) (hSites.trans (by omega))
    (by dsimp [n] at hScratchSpace; nlinarith)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by dsimp [n] at hM2; nlinarith))
    hLoadedL hReadL
  have hLeftPost := pcMeets_post hLeftMeets hTest hRunL'
  obtain ⟨_,hLeftFrame⟩ := hLeftPost
  have hCallP := OracleNativeInitializedExec.call (x := 10) hSafe (by simp [OracleNativeExpressionReads])
    hPrepare hD (by simpa [frame,Expr.val,Op.eval] using hPrepTrack)
  have hCallL := OracleNativeInitializedExec.call (x := 11) hSafeL (by simp [OracleNativeExpressionReads])
    hTest hDL (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hLeftTrack)
  cases hBranch with
  | iteFalse hc hh hElse =>
    cases hElse with | set hs =>
    exact ⟨r₂,.seq hCallP (.seq hCallL (.iteFalse hc hh ⟨trivial,trivial⟩ (.set hs trivial)))⟩
  | iteTrue hc hh hThen =>
    cases hThen with | seq hRightCall hLast =>
    cases hRightCall with | @call _ _ righted _ _ _ _ tR hSafeR hCodeR hDR hRunR =>
    rw [hTest,Option.some.injEq] at hCodeR
    cases hCodeR
    have hRunR' : Exec lim P (d+1) (selectorGoodRestrictionTestBody pRestrict pDet)
        ⟨frame [srcRight,((m+k : ℕ) : ℤ),k,((fr+(m+k) : ℕ) : ℤ),((fr+(m+k)+(m+k) : ℕ) : ℤ),
          ((fr+(m+k)+(m+k)+(m+k)*(m+k)+(m+k) : ℕ) : ℤ)],lefted.mem⟩ righted tR := by
      simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRunR
    obtain ⟨r₃,hRightTrack⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r₂)
      hRestrict hRow hDet hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRunR'
      (pcDenseSpan_mono (by simpa [Nat.mul_comm] using hRightLive)
        (hPrepTrack.keeps.trans hLeftTrack.keeps))
      (pcDenseSpan_mono (hScr _ _ (by omega) (by omega)) (hPrepTrack.keeps.trans hLeftTrack.keeps))
      (by omega)
      (by
        intro i hi
        have hl : i < (selectorGoodOmittedPrefix (selectorGoodSelected s) (m+k)).length := by
          rw [hOmitLen]; exact hi
        have hKeep : lefted.mem (fr+(m+k)+i) = prepared.mem (fr+(m+k)+i) :=
          hLeftFrame _ ⟨Or.inl (by omega),Or.inl (by omega)⟩
        rw [hKeep,hOmitVals i hl]
        have hmem := List.getElem_mem hl
        have hlt := List.mem_range.mp (List.mem_filter.mp hmem).1
        exact ⟨by positivity,by exact_mod_cast hlt⟩)
    have hCallR := OracleNativeInitializedExec.call (x := 11) hSafeR (by simp [OracleNativeExpressionReads])
      hTest hDR (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hRightTrack)
    refine ⟨r₃,?_⟩
    cases hLast with
    | iteTrue hc' hh' hs' =>
      cases hs' with | set hs =>
      exact .seq hCallP (.seq hCallL (.iteTrue hc hh ⟨trivial,trivial⟩
        (.seq hCallR (.iteTrue hc' hh' ⟨trivial,trivial⟩ (.set hs trivial)))))
    | iteFalse hc' hh' hs' =>
      cases hs' with | set hs =>
      exact .seq hCallP (.seq hCallL (.iteTrue hc hh ⟨trivial,trivial⟩
        (.seq hCallR (.iteFalse hc' hh' ⟨trivial,trivial⟩ (.set hs trivial)))))

/-- Variant of `oracleLightGoodCatalogInitVisitSubsets_initialized` whose loop premise sees
the memory produced by the actual suffix call. -/
theorem pcInitVisit_initialized
    {lim : Limits} {P : Program} {d t pInit pLoop pVisit pStep : ℕ}
    {a b : State} {ready : Set ℤ} (R : (ℕ → ℤ) → Prop)
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (h : Exec lim P d (selectorInitVisitSubsetsBody pInit pLoop) a b t)
    (hSuffix : ∀ mid steps, Exec lim P (d+1) selectorSubsetSuffixBody
      ⟨frame [a.loc 0,a.loc 2,0],a.mem⟩ mid steps → R mid.mem)
    (hRunLoop : ∀ mem (next : Set ℤ) (stop : State) steps, ready ⊆ next → R mem →
      Exec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3],mem⟩ stop steps next final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorInitVisitSubsetsBody pInit pLoop)
      a b t ready final := by
  unfold selectorInitVisitSubsetsBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafe hCode hDepth hRun =>
  rw [hInit,Option.some.injEq] at hCode
  cases hCode
  have hR := hSuffix _ _ (by simpa [Expr.val] using hRun)
  obtain ⟨mid,hTrack,_⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := ready) hRun
  cases hSecond with | call hSafe' hCode' hDepth' hExec =>
  rw [hLoop,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack'⟩ := hRunLoop _ mid _ _ hTrack.keeps hR
    (by simpa [Expr.val,Function.update_of_ne] using hExec)
  refine ⟨final,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hInit hDepth hTrack)
    (.call hSafe' (by simp [OracleNativeExpressionReads]) hLoop hDepth' ?_)⟩
  simpa [Expr.val,Function.update_of_ne] using hTrack'

/-- The visitor's current subset as an embedding (a copy of the private
`selectorGoodVisitorPick`). -/
noncomputable def pcVisitorPick (m k j : ℕ) : Fin m ↪ Fin (m+k) :=
  (SelectorSubset.embeddingEquiv (m+k) m (selectorSubsetSequence (Nat.le_add_right _ _) j)).toEmbedding

theorem pcVisitorPick_val {m k j : ℕ} (i : Fin m) :
    (pcVisitorPick m k j i).val =
      (selectorSubsetSequence (Nat.le_add_right m k) j).coords i.val := by
  rw [SelectorSubset.coords,dif_pos i.isLt]
  rfl

theorem pcVisitorPick_mem {m k j : ℕ} (hj : j < (m+k).choose m) (i : Fin (m+k)) :
    i ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔ ∃ r : Fin m, pcVisitorPick m k j r = i := by
  rw [selectorGoodLocatorRank_mem (Nat.le_add_right m k) hj]
  constructor
  · rintro ⟨r,hr,heq⟩
    exact ⟨⟨r,hr⟩,Fin.ext ((pcVisitorPick_val ⟨r,hr⟩).trans heq)⟩
  · rintro ⟨r,hr⟩
    exact ⟨r.val,r.isLt,(pcVisitorPick_val r).symm.trans (congrArg Fin.val hr)⟩

theorem pcCatalogPrefix_length_le (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length ≤ j := by
  rw [selectorGoodCatalogPrefix_length]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

/-! ## The scan environment -/

/-- Layout, values and live cells of one concrete catalog scan, with base memory `ν`. -/
structure PCScanEnv (lim : Limits) {m k : ℕ} (M : BinaryLocatorMatrixPair m k)
    (srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch : ℕ)
    (ν : ℕ → ℤ) (ready : Set ℤ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  small : 17 ≤ lim.word
  word : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word
  leftLe : srcLeft+m*(m+k) ≤ sites
  rightLe : srcRight+k*(m+k) ≤ sites
  powLe : powers+(m+k) ≤ sites
  ctxLe : ctx+18 ≤ sites
  hDst : dst = sites+m
  hCur : cursor = dst+(m+k).choose m
  hFr : fr = cursor+1
  hOm : omitted = fr+(m+k)
  hWk : work = omitted+(m+k)
  hSc : scratch = work+(m+k)*(m+k)+(m+k)
  room : fr+selectorGoodCandidateScratch (m+k) ≤ lim.space
  A : ∀ i q, ν (srcLeft+i.val*(m+k)+q.val) = ((M.1 i q).val : ℤ)
  B : ∀ i q, ν (srcRight+i.val*(m+k)+q.val) = ((M.2 i q).val : ℤ)
  pow : ∀ i < m+k, ν (powers+i) = ((2^i : ℕ) : ℤ)
  seg : Seg ν ctx [srcLeft,srcRight,k,fr,omitted,powers,work,scratch]
  curField : ν (ctx+16) = (cursor : ℤ)
  dstField : ν (ctx+17) = (dst : ℤ)
  leftLive : oracleLightDenseSpan ready srcLeft (m*(m+k) : ℕ)
  rightLive : oracleLightDenseSpan ready srcRight (k*(m+k) : ℕ)
  powLive : oracleLightDenseSpan ready powers (m+k : ℕ)
  ctxLive : oracleLightDenseSpan ready ctx 18
  regionLive : oracleLightDenseSpan ready sites
    (m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k) : ℕ)

/-- Cells outside the coordinates, the tester scratch, the cursor and the tag buffer keep
their base values. -/
def PCStable (ν mem : ℕ → ℤ) (m k sites dst cursor fr : ℕ) : Prop :=
  ∀ x, Outside sites m x → Outside fr (selectorGoodCandidateScratch (m+k)) x → x ≠ cursor →
    Outside dst ((m+k).choose m) x → mem x = ν x

set_option maxHeartbeats 4000000 in
/-- One emit step of the scan: initialized, and it appends the tag of the current subset. -/
theorem pcScanEmit_initialized
    {lim : Limits} {P : Program} {entry D j m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {ν mem : ℕ → ℤ} {ready live : Set ℤ} {start stop : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch ν ready)
    (hDepth : D+8 < lim.depth) (hj : j < (m+k).choose m)
    (hStream : SelectorTagStream cursor dst
      (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) j) mem)
    (hStable : PCStable ν mem m k sites dst cursor fr)
    (hCoords : ∀ i < m, mem (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hLive : ready ⊆ live)
    (h0 : start.loc 0 = m) (h2 : start.loc 2 = sites) (h3 : start.loc 3 = ctx)
    (hMem : start.mem = mem)
    (h : Exec lim P D (.call L.emit [v 0,v 2,v 3] 5) start stop t) :
    ∃ next, OracleNativeInitializedExec lim P D (.call L.emit [v 0,v 2,v 3] 5) start stop t
        live next ∧ ready ⊆ next ∧
      SelectorTagStream cursor dst
        (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) stop.mem ∧
      PCStable ν stop.mem m k sites dst cursor fr ∧
      (∀ i < m, stop.mem (sites+i) =
        ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ)) := by
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,hA,hB,hPow,
    hSeg,hCurField,hDstField,hLeftLive,hRightLive,hPowLive,hCtxLive,hRegionLive⟩ := E
  subst hDst hCur hFr hOm hWk hSc
  set n := m+k with hn
  set cap := n.choose m with hcap
  set span := selectorGoodCandidateScratch n with hspan
  set tag := selectorGoodLocatorTag M with htag
  have hSpanN' : span = n*n+4*n := rfl
  have hn2 : n ≤ n*n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left n h)
  have hReg (a len : ℕ) (ha : sites ≤ a) (hl : a+len ≤ sites+m+cap+1+span) :
      oracleLightDenseSpan live a len :=
    pcDenseSpan_mono (pcDenseSpan_sub hRegionLive ha (by dsimp [cap,span,n] at hl ⊢; omega)) hLive
  -- the memory facts used by the tester
  have hKeep (x : ℕ) (hx : x < sites) : mem x = ν x :=
    hStable x (Or.inl hx) (Or.inl (by omega)) (by omega) (Or.inl (by omega))
  have hSrcIndex (rows src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ sites) :
      src+i.val*n+q.val < sites := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hA' (i : Fin m) (q : Fin n) : mem (srcLeft+i.val*n+q.val) = ((M.1 i q).val : ℤ) :=
    (hKeep _ (hSrcIndex _ _ i q hLeft)).trans (hA i q)
  have hB' (i : Fin k) (q : Fin n) : mem (srcRight+i.val*n+q.val) = ((M.2 i q).val : ℤ) :=
    (hKeep _ (hSrcIndex _ _ i q hRight)).trans (hB i q)
  have hPow' (i : ℕ) (hi : i < n) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (by omega)).trans (hPow i hi)
  have hContext : Seg mem ctx [srcLeft,srcRight,k,sites+m+cap+1,sites+m+cap+1+n,powers,
      sites+m+cap+1+n+n,sites+m+cap+1+n+n+n*n+n] := by
    apply hSeg.congr
    intro i hi
    exact hKeep _ (by change i < 8 at hi; omega)
  have h16 : mem (ctx+16) = ((sites+m+cap : ℕ) : ℤ) := (hKeep _ (by omega)).trans hCurField
  have h17 : mem (ctx+17) = ((sites+m : ℕ) : ℤ) := (hKeep _ (by omega)).trans hDstField
  -- the visitor specification
  have hVisitor := selectorGoodCatalogVisitor_rank_meets (d := D+2) (μ := mem) M L.tester hj
    (by omega) hSpace (by omega) hWord (hLeft.trans (by omega)) (hRight.trans (by omega))
    (by omega) (hPowers.trans (by omega)) hRoom (by omega) hA' hB' hCoords hPow' hContext
  have hCap : 0 < tag j → (selectorGoodCatalogPrefix tag j).length < cap :=
    fun _ => (pcCatalogPrefix_length_le tag j).trans_lt hj
  have hTagW : |tag j| ≤ lim.word := by
    let s := selectorGoodLocatorRank m k ⟨j,hj⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^n :=
      (walshWordIndex n (fun i => decide (i ∈ s.val))).isLt
    have hTag := (Nat.cast_le.mpr hBound).trans hWord
    unfold tag selectorGoodLocatorTag
    rw [dif_pos hj]
    change |if binaryLocatorGood M s then (selectorPhysicalGoodMask s : ℤ)+1 else 0| ≤ lim.word
    cases hGood : binaryLocatorGood M s
    · simp
      omega
    · simp only [ite_true]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hTag
  have hEmitMeets := selectorEmitMaskTag_stream (lookupTime := selectorGoodCatalogVisitorTime m k)
    (d := D+1) (add := m) (innerPtr := sites) (capacity := cap) (cursor := sites+m+cap)
    (dst := sites+m) (scratch := sites+m+cap+1) (span := span)
    (selectorGoodCatalogPrefix tag j) (tag j) L.emitCode L.sinkCode
    (by omega) (by omega) (by omega) hCap (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by have := pcCatalogPrefix_length_le tag j; omega)) (Or.inl (by omega))
    h16 h17 hStream (by omega) (by omega) hSpace hSmall hTagW (by omega) hVisitor
  -- semantics of the actual call
  have hArgs : [v 0,v 2,v 3].map (·.val start) = [(m : ℤ),(sites : ℤ),(ctx : ℤ)] := by
    simp [Expr.val,h0,h2,h3]
  have hPost := oracleLightNativeCall_post (by rw [hArgs,hMem]; exact hEmitMeets) h
  obtain ⟨_,hStream',hFrame⟩ := hPost
  -- initialization
  cases h with | call hSafe hCode hD hRun =>
  rw [L.emitCode,Option.some.injEq] at hCode
  cases hCode
  rw [hArgs,hMem] at hRun
  obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogEmit_initialized (ready := live)
    (tag := tag j) (cursor := sites+m+cap) (dst := sites+m)
    (used := (selectorGoodCatalogPrefix tag j).length)
    L.tester.visitor L.sinkCode
    (by have := hCtxLive 16 (by omega) (by omega); exact hLive (by push_cast; exact this))
    (by have := hCtxLive 17 (by omega) (by omega); exact hLive (by push_cast; exact this))
    (by
      have := hReg (sites+m+cap) 1 (by omega) (by omega) 0 le_rfl (by omega)
      simpa using this)
    hRun (by
      intro mid steps hVis
      have hVisPost := pcMeets_post hVisitor L.tester.visitor hVis
      obtain ⟨hRet,hSame⟩ := hVisPost
      refine ⟨⟨hRet,?_,?_,?_⟩,?_⟩
      · rw [hSame _ (Or.inl (by omega)),h16]
      · rw [hSame _ (Or.inl (by omega)),h17]
      · rw [hSame _ (Or.inl (by omega)),hStream.1]
      · unfold selectorGoodCatalogVisitorBody at hVis
        exact oracleLightGoodCatalogVisitor_initialized L.tester.testerCode hContext
          (pcDenseSpan_mono hCtxLive hLive |> fun h => by
            intro i hi hl; exact h i hi (by omega)) hVis (by
            intro tstop tsteps hTest
            have hTest' : Exec lim P (D+3) (selectorGoodCandidateTestBody L.tester.prepare L.tester.test)
                ⟨frame [srcLeft,srcRight,m,k,sites,sites+m+cap+1,sites+m+cap+1+n,powers,
                  sites+m+cap+1+n+n,sites+m+cap+1+n+n+n*n+n],mem⟩ tstop tsteps := hTest
            exact pcCandidateTest_initialized M (selectorGoodLocatorRank m k ⟨j,hj⟩)
              (pcVisitorPick m k j) (pcVisitorPick_mem hj)
              L.tester.prepareCode L.tester.fillCode L.tester.scatterCode L.tester.complementCode
              L.tester.testCode L.tester.restrictCode L.tester.rowCode L.tester.determinantCode
              L.tester.stageCode L.tester.findCode L.tester.chooseSwapCode L.tester.swapCode
              L.tester.copyCode L.tester.eliminateCode L.tester.addRowCode (by omega) hSpace
              (by omega) hWord (hLeft.trans (by omega)) (hRight.trans (by omega)) (by omega)
              (hPowers.trans (by omega)) hRoom rfl rfl rfl hA' hB'
              (fun i => by rw [pcVisitorPick_val]; exact hCoords i.val i.isLt) hPow'
              (pcDenseSpan_mono hLeftLive hLive) (pcDenseSpan_mono hRightLive hLive)
              (hReg sites m le_rfl (by omega)) (pcDenseSpan_mono hPowLive hLive)
              (hReg (sites+m+cap+1) span (by omega) (by omega)) hTest'))
  refine ⟨next,?_,hLive.trans hTrack.keeps,?_,?_,?_⟩
  · refine .call hSafe (by simp [OracleNativeExpressionReads]) L.emitCode hD ?_
    rw [hArgs,hMem]
    exact hTrack
  · rwa [selectorGoodCatalogPrefix_succ]
  · intro x hp hScr hc hd
    refine (hFrame x hScr (fun _ => ⟨hc,?_⟩)).trans ?_
    · have := pcCatalogPrefix_length_le tag j
      change Outside (sites+m) cap x at hd
      unfold Outside at hd
      omega
    · exact hStable x hp hScr hc hd
  · intro i hi
    rw [hFrame _ (Or.inl (by omega)) (fun _ => ⟨by omega,by omega⟩)]
    exact hCoords i hi

set_option maxHeartbeats 2000000 in
/-- One subset step of the scan: initialized, and it advances the coordinates. -/
theorem pcScanStep_initialized
    {lim : Limits} {P : Program} {entry D j m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {ν : ℕ → ℤ} {ready live : Set ℤ} {start stop : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch ν ready)
    (hDepth : D+1 < lim.depth) (hj : j < (m+k).choose m)
    (hStream : SelectorTagStream cursor dst
      (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) start.mem)
    (hStable : PCStable ν start.mem m k sites dst cursor fr)
    (hCoords : ∀ i < m, start.mem (sites+i) =
      ((selectorSubsetSequence (Nat.le_add_right m k) j).coords i : ℤ))
    (hLive : ready ⊆ live)
    (h0 : start.loc 0 = m) (h1 : start.loc 1 = ((m+k : ℕ) : ℤ)) (h2 : start.loc 2 = sites)
    (h : Exec lim P D (.call L.step [v 0,v 1,v 2] 4) start stop t) :
    ∃ next, OracleNativeInitializedExec lim P D (.call L.step [v 0,v 1,v 2] 4) start stop t
        live next ∧ ready ⊆ next ∧
      (0 < stop.loc 4 → j+1 < (m+k).choose m) ∧
      SelectorTagStream cursor dst
        (selectorGoodCatalogPrefix (selectorGoodLocatorTag M) (j+1)) stop.mem ∧
      PCStable ν stop.mem m k sites dst cursor fr ∧
      (j+1 < (m+k).choose m → ∀ i < m, stop.mem (sites+i) =
        ((selectorSubsetSequence (Nat.le_add_right m k) (j+1)).coords i : ℤ)) := by
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,_,_,_,
    _,_,_,_,_,_,_,hRegionLive⟩ := E
  subst hDst hCur hFr hOm hWk hSc
  have hkn : m ≤ m+k := Nat.le_add_right m k
  let a := (selectorSubsetSequence hkn j).coords
  have haFit : ∀ i < m, a i < m+k := fun i hi => (selectorSubsetSequence hkn j).coords_valid.1 i hi
  have hN : ((m+k : ℕ) : ℤ) ≤ lim.word := by
    have : m+k < 2^(m+k) := Nat.lt_two_pow_self
    have : ((m+k : ℕ) : ℤ) ≤ ((2^(m+k) : ℕ) : ℤ) := by exact_mod_cast this.le
    exact this.trans hWord
  have hScrRoom : sites+m+(m+k).choose m+1 ≤ lim.space := by
    have := hRoom; omega
  have hMeets := selectorSubsetStep_meets (d := D+1) (k := m) (n := m+k) (ptr := sites) (μ := start.mem)
    a L.stepCode L.pivotCode L.suffixCode hCoords haFit hkn (by omega) hN hSpace (by omega) (by omega)
  have hArgs : [v 0,v 1,v 2].map (·.val start) = [(m : ℤ),((m+k : ℕ) : ℤ),(sites : ℤ)] := by
    simp [Expr.val,h0,h1,h2]
  have hPost := oracleLightNativeCall_post (by rw [hArgs]; exact hMeets) h
  cases h with | call hSafe hCode hD hRun =>
  rw [L.stepCode,Option.some.injEq] at hCode
  cases hCode
  rw [hArgs] at hRun
  obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := live) a
    L.pivotCode L.suffixCode hCoords haFit hkn (by omega) hN hSpace (by omega)
    (pcDenseSpan_mono (pcDenseSpan_sub hRegionLive le_rfl (by omega)) hLive) hRun
  refine ⟨next,.call hSafe (by simp [OracleNativeExpressionReads]) L.stepCode hD
    (by rw [hArgs]; exact hTrack),hLive.trans hTrack.keeps,?_⟩
  have hStop := selectorSubsetSequence_stop hkn hj
  simp only [Function.update_self] at hPost ⊢
  change (if selectorSubsetPivot a (m+k) m m = 0 then _ else _) at hPost
  by_cases hp : selectorSubsetPivot a (m+k) m m = 0
  · simp only [hp,↓reduceIte] at hPost
    obtain ⟨hRet,hSame⟩ := hPost
    refine ⟨fun hpos => by omega,?_,?_,?_⟩
    · rw [hSame]; exact hStream
    · rw [hSame]; exact hStable
    · intro hlt; exact absurd hlt (hStop.mp hp)
  · simp only [hp,↓reduceIte] at hPost
    obtain ⟨hRet,hNew,hSame⟩ := hPost
    have hNext : j+1 < (m+k).choose m := by
      by_contra hc; exact hp (hStop.mpr hc)
    have hLen := (pcCatalogPrefix_length_le (selectorGoodLocatorTag M) (j+1))
    refine ⟨fun _ => hNext,?_,?_,?_⟩
    · exact selectorTagStream_preserved hStream hSame (Or.inr (by omega)) (Or.inr (by omega))
    · intro x hx hs hc hd
      rw [hSame x hx]
      exact hStable x hx hs hc hd
    · intro _ i hi
      rw [hNew i hi,selectorSubsetSequence_step hkn hj hi]
      simp only [a,hp,false_or]

set_option maxHeartbeats 4000000 in
/-- The concrete good-catalog scan (`selectorGoodCatalogConcrete_meets`) reads only
initialized cells. -/
theorem pcCatalogScan_initialized
    {lim : Limits} {P : Program} {entry d m k srcLeft srcRight sites powers ctx dst cursor fr
      omitted work scratch t : ℕ}
    {M : BinaryLocatorMatrixPair m k} {μ : ℕ → ℤ} {ready : Set ℤ} {out : State}
    (L : SelectorGoodCatalogScanLinks P entry)
    (E : PCScanEnv lim M srcLeft srcRight sites powers ctx dst cursor fr omitted work scratch μ ready)
    (hDepth : d+10 < lim.depth)
    (h : Exec lim P d (selectorBuildGoodCatalogBody L.visit)
      ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx,cursor],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorBuildGoodCatalogBody L.visit)
      ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx,cursor],μ⟩ out t ready final := by
  have E' := E
  obtain ⟨hSpace,hSmall,hWord,hLeft,hRight,hPowers,hCtx,hDst,hCur,hFr,hOm,hWk,hSc,hRoom,_,_,_,
    _,_,_,_,_,_,_,hRegionLive⟩ := E'
  have hkn : m ≤ m+k := Nat.le_add_right m k
  let cap := (m+k).choose m
  let tag := selectorGoodLocatorTag M
  let seed := Function.update μ cursor 0
  have hCapPos : 0 < cap := Nat.choose_pos hkn
  have hCurLive : (cursor : ℤ) ∈ ready := by
    have := hRegionLive (cursor-sites) (by omega) (by omega)
    convert this using 1; omega
  -- the loop invariants
  let Inv : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j ≤ cap,
    (0 < st.loc 4 → j < cap) ∧
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag j) st.mem ∧
    PCStable μ st.mem m k sites dst cursor fr ∧
    (j < cap → ∀ i < m, st.mem (sites+i) = ((selectorSubsetSequence hkn j).coords i : ℤ))
  let Seen : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j < cap,
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag (j+1)) st.mem ∧
    PCStable μ st.mem m k sites dst cursor fr ∧
    (∀ i < m, st.mem (sites+i) = ((selectorSubsetSequence hkn j).coords i : ℤ))
  have hLoopRun : ∀ (mem : ℕ → ℤ) (next : Set ℤ) (stop : State) steps, ready ⊆ next →
      (∀ i < m, mem (sites+i) = (i : ℤ)) ∧ SameOutside seed mem sites m →
      Exec lim P (d+2) (selectorVisitSubsetsBody L.emit L.step)
        ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (selectorVisitSubsetsBody L.emit L.step)
        ⟨frame [m,((m+k : ℕ) : ℤ),sites,ctx],mem⟩ stop steps next final := by
    intro mem next stop steps hNext ⟨hFirst,hSame⟩ hRun
    have hl0 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 0 = m := rfl
    have hl1 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 1 = ((m+k : ℕ) : ℤ) := rfl
    have hl2 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 2 = sites := rfl
    have hl3 : frame [(m : ℤ),((m+k : ℕ) : ℤ),sites,ctx] 3 = ctx := rfl
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogVisitSubsets_initialized Inv Seen hRun
      (by
        refine ⟨hNext,0,Nat.zero_le _,fun _ => hCapPos,⟨?_,by simp [selectorGoodCatalogPrefix]⟩,?_,?_⟩
        · change mem cursor = _
          rw [hSame cursor (Or.inr (by omega))]
          simp [seed,selectorGoodCatalogPrefix]
        · intro x hx _ hc _
          change mem x = μ x
          rw [hSame x hx]
          exact Function.update_of_ne hc ..
        · intro _ i hi
          change mem (sites+i) = _
          rw [hFirst i hi,selectorSubsetSequence_first hkn i hi])
      (by
        intro work start stp live hLoc hPos hInv hCall
        obtain ⟨hReady,j,hjle,hjlt,hStream,hStable,hCoords⟩ := hInv
        have hj := hjlt hPos
        obtain ⟨nx,hT,hR,hS,hSt,hC⟩ := pcScanEmit_initialized (D := d+2) (j := j) L E (by omega) hj
          hStream hStable (hCoords hj) hReady
          ((hLoc 0 (by decide)).trans hl0) ((hLoc 2 (by decide)).trans hl2)
          ((hLoc 3 (by decide)).trans hl3) rfl hCall
        exact ⟨nx,hT,hR,j,hj,hS,hSt,hC⟩)
      (by
        intro work start stp live hLoc hSeen hCall
        obtain ⟨hReady,j,hj,hStream,hStable,hCoords⟩ := hSeen
        obtain ⟨nx,hT,hR,hFlag,hS,hSt,hC⟩ := pcScanStep_initialized (D := d+2) (j := j) L E
          (by omega) hj hStream hStable hCoords hReady
          ((hLoc 0 (by decide)).trans hl0) ((hLoc 1 (by decide)).trans hl1)
          ((hLoc 2 (by decide)).trans hl2) hCall
        exact ⟨nx,hT,hR,j+1,hj,hFlag,hS,hSt,hC⟩)
    exact ⟨final,hTrack⟩
  obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogBuild_initialized (Q := fun _ _ => True)
    L.visitCode h (by
      intro stop steps hRun
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast] at hRun ⊢
      obtain ⟨final,hT⟩ := pcInitVisit_initialized (ready := insert (cursor : ℤ) ready)
        (fun mem => (∀ i < m, mem (sites+i) = (i : ℤ)) ∧ SameOutside seed mem sites m)
        L.initCode L.loopCode hRun
        (by
          intro mid steps hSuf
          have hSufMeets := selectorSubsetSuffix_meets (d := d+2) (len := m) (ptr := sites) (first := 0)
            (μ := seed) L.initCode (by omega) (by
              have : m < 2^(m+k) := (Nat.lt_two_pow_self).trans_le' (by omega)
              have : ((m : ℕ) : ℤ) ≤ ((2^(m+k) : ℕ) : ℤ) := by exact_mod_cast this.le
              simpa using this.trans hWord) hSpace (by omega)
          have hPost := pcMeets_post hSufMeets L.initCode (by simpa [frame] using hSuf)
          exact ⟨fun i hi => by simpa using hPost.2.1 i hi,hPost.2.2⟩)
        (by
          intro mem next stop steps hNext hR hExec
          exact hLoopRun mem next stop steps ((Set.subset_insert _ _).trans hNext) hR
            (by simpa [frame] using hExec))
      exact ⟨final,by simpa [frame] using hT,trivial⟩)
  exact ⟨final,hTrack⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the allocation procedure (generic run)

`l2wbAllocBody pFill c` from the frame `[r, bt]`: read `len = M(r+2)`, `tab = M(r+1)`; for each
job `j < len` read the depth `M(tab+8j+4)`, compute `c^depth`, write the pointer
`M(bt+j) := ptr j` and zero the panel `[ptr j, ptr j+c^depth)` with `fill`. Returns `ptr len`.
Here `ptr j = bt+len+Σ_{i<j} c^{ds i}` (`l2wbAPtr`).

Also: the counting loop with a per-round budget (`IEnds.forVar`).
-/

namespace APSPResearch
namespace Frontier

open Light

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Loops with a per-round budget -/

theorem IEnds.whileVar {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1,h2,h3,h4⟩ := hn σ r hi
      exact ⟨σ,_,r,.whileFalse h1 h2 h3,by simp,h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1,h2,h3,σ',k₁,r',he₁,hk₁,hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'',k₂,r'',he₂,hk₂,hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'',_,r'',.whileTrue h1 h2 h3 he₁ he₂,?_,hq⟩
      rw [Finset.sum_range_succ']
      have e : ∑ q ∈ Finset.range j, (c.cost+1+b (i+1+q)) =
          ∑ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) :=
        Finset.sum_congr rfl fun q _ => by rw [show i+1+q = i+(q+1) by omega]
      rw [e] at hk₂
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.forVar {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.whileVar (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have e : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) =
        ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl fun j _ => by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- `x := e ; s` on an arbitrary state. -/
theorem IEnds.setThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧
    r' = r) hs hr le_rfl ⟨by rw [hv], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e ; s` on an arbitrary state. -/
theorem IEnds.storeThen {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ) (ha : a.Safe lim σ) (hav : a.val σ = b)
    (he : e.Safe lim σ) (hev : e.val σ = z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q := by
  refine IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = { σ with mem := Function.update σ.mem b z } ∧
    r' = insert (b : ℤ) r) ha he ?_ hra hre le_rfl ?_) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT
  · rw [hav]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]; exact ⟨rfl, rfl⟩

/-- `x := p(args) ; s` on an arbitrary state. -/
theorem IEnds.callThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end

/-! ## The procedure -/

/-- The panel pointers: `bt+len+Σ_{i<j} c^{ds i}`. -/
def l2wbAPtr (c : ℕ) (ds : List ℕ) (bt j : ℕ) : ℕ :=
  bt+ds.length+((ds.take j).map (c^·)).sum

theorem l2wbAPtr_succ (c : ℕ) (ds : List ℕ) (bt j : ℕ) (hj : j < ds.length) :
    l2wbAPtr c ds bt (j+1) = l2wbAPtr c ds bt j+c^ds[j] := by
  unfold l2wbAPtr
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem hj]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

theorem l2wbAPtr_mono (c : ℕ) (ds : List ℕ) (bt : ℕ) {i j : ℕ} (hij : i ≤ j) :
    l2wbAPtr c ds bt i ≤ l2wbAPtr c ds bt j := by
  unfold l2wbAPtr
  have : ((ds.take i).map (c^·)).sum ≤ ((ds.take j).map (c^·)).sum := by
    have h := List.take_append_drop i (ds.take j)
    rw [List.take_take,min_eq_left hij] at h
    conv_rhs => rw [← h]
    rw [List.map_append,List.sum_append]
    omega
  omega

theorem l2wbAPtr_le_end (c : ℕ) (ds : List ℕ) (bt j : ℕ) :
    l2wbAPtr c ds bt j ≤ bt+ds.length+(ds.map (c^·)).sum := by
  unfold l2wbAPtr
  have e : (ds.map (c^·)).sum = ((ds.take j).map (c^·)).sum+((ds.drop j).map (c^·)).sum := by
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

theorem l2wb_sum_range_getD (f : ℕ → ℕ) (ds : List ℕ) :
    ∑ j ∈ Finset.range ds.length, f (ds.getD j 0) = (ds.map f).sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,List.map_cons,List.sum_cons]
    rw [ih]; ring

/-- The allocation body (frame `[r, bt]`). -/
def l2wbAllocBody (pFill c : ℕ) : Stmt :=
  .set 2 (M (v 0 +' k 2)) ;;
  .set 3 (M (v 0 +' k 1)) ;;
  .set 4 (v 1 +' v 2) ;;
  Stmt.for 5 (v 2) (
    .set 6 (M (v 3 +' k 8 *' v 5 +' k 4)) ;;
    .set 7 (k 1) ;;
    Stmt.for 8 (v 6) (.set 7 (v 7 *' k c)) ;;
    .store (v 1 +' v 5) (v 4) ;;
    .call pFill [v 4, v 7, k 0] 9 ;;
    .set 4 (v 4 +' v 7)) ;;
  .set 0 (v 4)

/-- Time of the allocation body. -/
def l2wbAllocTime (c : ℕ) (ds : List ℕ) : ℕ := (ds.map fun t => 48+12*t+13*c^t).sum+30


section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the outer loop before round `j`. -/
def L2WBAllocInv (c : ℕ) (ds : List ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt tab : ℕ) (j : ℕ)
    (σ : State) (live' : Set ℤ) : Prop :=
  σ.loc 0 = r ∧ σ.loc 1 = bt ∧ σ.loc 2 = ds.length ∧ σ.loc 3 = tab ∧
  σ.loc 4 = (l2wbAPtr c ds bt j : ℤ) ∧ live ⊆ live' ∧
  (∀ z, (z < bt ∨ (bt+j ≤ z ∧ z < bt+ds.length) ∨ l2wbAPtr c ds bt j ≤ z) → σ.mem z = mem z) ∧
  (∀ i (h : i < ds.length), i < j → σ.mem (bt+i) = (l2wbAPtr c ds bt i : ℤ) ∧
    ((bt+i : ℕ) : ℤ) ∈ live' ∧ oracleLightDenseSpan live' (l2wbAPtr c ds bt i) (c^ds[i]) ∧
    ∀ q < c^ds[i], σ.mem (l2wbAPtr c ds bt i+q) = 0)

set_option maxHeartbeats 8000000 in
/-- The power loop: `v7 := v7·c`, `v6` times, from `v7 = 1`. -/
theorem l2wbPow_iends {σ : State} {r : Set ℤ} {c t : ℕ} (hc : 1 ≤ c)
    (h6 : σ.loc 6 = t) (h7 : σ.loc 7 = 1) (hw : ((c^t : ℕ) : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (v 6) (.set 7 (v 7 *' k c))) σ r (12*t+6) fun σ' r' =>
      σ'.loc 7 = ((c^t : ℕ) : ℤ) ∧ (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
        r' = r := by
  have hpow : ∀ u ≤ t, ((c^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hc hu) hw
  refine IEnds.for (fun u σ' r' => σ'.loc 7 = ((c^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 4
    ⟨by simp [h7],fun y h1 h2 => by simp [h2],rfl,rfl⟩ ?_ ?_ ?_ htw
    (by simp only [Expr.cost]; omega)
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_,?_,?_,?_,rfl⟩
    · have := hpow 1 (by omega); simpa using this
    · simp only [Expr.val,Op.eval,a7]
      rw [abs_of_nonneg (by positivity)]
      have := hpow (u+1) hu
      push_cast at this ⊢; rw [pow_succ] at this; exact this
    · simp [hloc]
    · simp [Expr.val,Op.eval,a7,pow_succ]
    · intro y h1 h2
      simp [h1,h2,aloc y h1 h2]
    · simp [amem]
  · rintro σ' r' hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨a7,aloc,amem,rfl⟩
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨trivial,by simp [Expr.val,aloc 6 (by omega) (by omega),h6],trivial⟩

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wbAllocRound {pFill c : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt tab : ℕ} (ds : List ℕ)
    (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : 2 ≤ c) (hcw : (c : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hds : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (htb : tab+8*ds.length ≤ bt)
    (hspace : bt+ds.length+(ds.map (c^·)).sum ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < ds.length) (h5 : σ.loc 5 = j)
    (hI : L2WBAllocInv c ds mem live r bt tab j σ live') :
    IEnds lim P d
      (.set 6 (M (v 3 +' k 8 *' v 5 +' k 4)) ;;
        .set 7 (k 1) ;;
        Stmt.for 8 (v 6) (.set 7 (v 7 *' k c)) ;;
        .store (v 1 +' v 5) (v 4) ;;
        .call pFill [v 4, v 7, k 0] 9 ;;
        .set 4 (v 4 +' v 7)) σ live' (40+12*ds.getD j 0+13*c^ds.getD j 0) fun σ' r' =>
      σ'.loc 5 = j ∧ L2WBAllocInv c ds mem live r bt tab (j+1)
        { σ' with loc := Function.update σ'.loc 5 ((j : ℤ)+1) } r' := by
  obtain ⟨i0,i1,i2,i3,i4,iL,iM,iT⟩ := hI
  rw [List.getD_eq_getElem _ _ hj]
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hEnd := l2wbAPtr_le_end c ds bt (j+1)
  have hSucc := l2wbAPtr_succ c ds bt j hj
  have hP0 : bt+ds.length ≤ l2wbAPtr c ds bt j := by unfold l2wbAPtr; omega
  have hdlt : ds[j] < c^ds[j] := Nat.lt_pow_self (by omega)
  have hrow : tab+8*j+4 < bt := by omega
  -- v6 := depth
  refine IEnds.setThen (ds[j] : ℤ) ?_ ?_ ?_ (by simp only [Expr.cost]; omega) ?_
  · lp_side [i3,h5]
  · simp only [Expr.val,Op.eval,i3,h5]
    rw [show ((tab : ℤ)+((8 : ℕ) : ℤ)*(j : ℤ)+((4 : ℕ) : ℤ)).toNat = tab+8*j+4 by push_cast; omega,
      iM _ (Or.inl hrow)]
    exact (hds j hj).1
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,i3,h5,true_and]
    have := iL (hds j hj).2
    push_cast at this ⊢; exact this
  -- v7 := 1
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  -- the power loop
  refine IEnds.seq (12*ds[j]+6) (l2wbPow_iends (by omega) (by simp) (by simp)
    (hspw _ (by omega)) (hspw _ (by omega))) ?_ (by simp only [Expr.cost]; omega)
  rintro σ₂ r₂ ⟨a7,aloc,amem,rfl⟩
  simp only [Function.update_apply] at aloc
  have l0 : σ₂.loc 0 = r := by rw [aloc 0 (by omega) (by omega)]; simpa using i0
  have l1 : σ₂.loc 1 = bt := by rw [aloc 1 (by omega) (by omega)]; simpa using i1
  have l4 : σ₂.loc 4 = (l2wbAPtr c ds bt j : ℤ) := by rw [aloc 4 (by omega) (by omega)]; simpa using i4
  have l5 : σ₂.loc 5 = j := by rw [aloc 5 (by omega) (by omega)]; simpa using h5
  have l2 : σ₂.loc 2 = ds.length := by rw [aloc 2 (by omega) (by omega)]; simpa using i2
  have l3 : σ₂.loc 3 = tab := by rw [aloc 3 (by omega) (by omega)]; simpa using i3
  -- the pointer
  refine IEnds.storeThen (bt+j) (l2wbAPtr c ds bt j : ℤ) ?_ ?_ trivial l4 (by omega) ?_ trivial
    (by simp only [Expr.cost]; omega) ?_
  · lp_side [l1,l5]
  · simp [Expr.val,Op.eval,l1,l5]
  · simp [OracleNativeExpressionReads]
  -- zero the panel
  refine IEnds.callThen (fill_imeets (d := d+1) (dst := l2wbAPtr c ds bt j) (n := c^ds[j]) (x := 0)
    hFill hsw (by omega)) ?_ ?_ ?_ hd (by simp only [Expr.cost,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val,l4,a7]
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret μ₃ r₃ ⟨hz,hso,hsub,hspan⟩
  -- the next pointer
  refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩
    (by simp only [Expr.cost,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ⟨?_,?_⟩
  · simp only [Expr.val,Op.eval,Function.update_apply]
    simp only [show (4 : ℕ) ≠ 9 by omega,show (7 : ℕ) ≠ 9 by omega,if_false,l4,a7]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hspw _ (by omega)
  · simp [Function.update_apply,l5]
  have hupd : ∀ z, z ≠ bt+j → (z < l2wbAPtr c ds bt j ∨ l2wbAPtr c ds bt j+c^ds[j] ≤ z) →
      μ₃ z = σ.mem z := by
    intro z h1 h2
    rw [hso z h2]; dsimp only; rw [Function.update_of_ne h1,amem]
  refine ⟨by simp [Function.update_apply,l0],by simp [Function.update_apply,l1],
    by simp [Function.update_apply,l2],by simp [Function.update_apply,l3],?_,
    iL.trans (Set.subset_insert _ _ |>.trans hsub),?_,?_⟩
  · simp only [Function.update_apply,Expr.val,Op.eval]
    simp [l4,a7,hSucc]
  · intro z hz
    change μ₃ z = mem z
    rw [hupd z (by omega) (by omega)]
    exact iM z (by omega)
  · intro i hi hij
    change μ₃ (bt+i) = _ ∧ _ ∧ _ ∧ ∀ q < c^ds[i], μ₃ (l2wbAPtr c ds bt i+q) = 0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt|rfl
    · obtain ⟨t1,t2,t3,t4⟩ := iT i hi hlt
      have hmono := l2wbAPtr_mono c ds bt (show i+1 ≤ j by omega)
      have hs := l2wbAPtr_succ c ds bt i hi
      have hPi : bt+ds.length ≤ l2wbAPtr c ds bt i := by unfold l2wbAPtr; omega
      refine ⟨by rw [hupd _ (by omega) (by omega)]; exact t1,hsub (Set.mem_insert_of_mem _ t2),
        fun q h1 h2 => hsub (Set.mem_insert_of_mem _ (t3 q h1 h2)),fun q hq => ?_⟩
      rw [hupd _ (by omega) (by omega)]; exact t4 q hq
    · refine ⟨?_,hsub (by simp),hspan,fun q hq => ?_⟩
      · rw [hso _ (by omega)]; dsimp only; rw [Function.update_self]
      · simpa using hz q hq


set_option maxHeartbeats 16000000 in
/-- The run of the allocation body from `[r, bt]`. -/
theorem l2wbAlloc_iends {pFill c : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt tab : ℕ} (ds : List ℕ)
    (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : 2 ≤ c) (hcw : (c : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hm1 : mem (r+1) = (tab : ℤ)) (hm2 : mem (r+2) = (ds.length : ℤ))
    (hl1 : ((r+1 : ℕ) : ℤ) ∈ live) (hl2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (hds : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (hrb : r+3 ≤ bt) (htb : tab+8*ds.length ≤ bt)
    (hspace : bt+ds.length+(ds.map (c^·)).sum ≤ lim.space) :
    IEnds lim P d (l2wbAllocBody pFill c) ⟨frame [(r : ℤ),(bt : ℤ)], mem⟩ live (l2wbAllocTime c ds)
      fun σ' live' => σ'.loc 0 = (l2wbAPtr c ds bt ds.length : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < bt ∨ l2wbAPtr c ds bt ds.length ≤ z) → σ'.mem z = mem z) ∧
        ∀ j (h : j < ds.length), σ'.mem (bt+j) = (l2wbAPtr c ds bt j : ℤ) ∧
          ((bt+j : ℕ) : ℤ) ∈ live' ∧
          oracleLightDenseSpan live' (l2wbAPtr c ds bt j) (c^ds[j]) ∧
          ∀ q < c^ds[j], σ'.mem (l2wbAPtr c ds bt j+q) = 0 := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hE := l2wbAPtr_le_end c ds bt ds.length
  have hl1' : (r : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hl2' : (r : ℤ)+2 ∈ live := by exact_mod_cast hl2
  have hm1' : mem ((r : ℤ)+1).toNat = (tab : ℤ) := by
    rw [show ((r : ℤ)+1).toNat = r+1 by omega]; exact hm1
  have hm2' : mem ((r : ℤ)+2).toNat = (ds.length : ℤ) := by
    rw [show ((r : ℤ)+2).toNat = r+2 by omega]; exact hm2
  have hP0 : l2wbAPtr c ds bt 0 = bt+ds.length := by simp [l2wbAPtr]
  have hsum := l2wb_sum_range_getD (fun t => 48+12*t+13*c^t) ds
  unfold l2wbAllocBody l2wbAllocTime
  refine IEnds.setThen (ds.length : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame,hm2',hm2])
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl2']) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen (tab : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame,hm1',hm1])
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl1']) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen ((bt+ds.length : ℕ) : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame])
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WBAllocInv c ds mem live r bt tab ds.length)
    ((ds.map fun t => 48+12*t+13*c^t).sum+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WBAllocInv c ds mem live r bt tab) ds.length
      (fun j => 40+12*ds.getD j 0+13*c^ds.getD j 0) ?_ ?_ (fun σ r h h' => h') ?_
      (hspw _ (by omega)) ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],?_,le_rfl,
        fun z _ => rfl,fun i _ h => absurd h (Nat.not_lt_zero _)⟩
      simp [frame,hP0]
    · intro j σ r' hj h5 hI
      exact l2wbAllocRound ds hFill hd hsw hc hcw h8 hds htb hspace j σ r' hj h5 hI
    · rintro j σ r' hj h5 ⟨i0,i1,i2,-⟩
      exact ⟨trivial,i2,trivial⟩
    · have e : ∑ j ∈ Finset.range ds.length, ((v 2).cost+(40+12*ds.getD j 0+13*c^ds.getD j 0)+7) =
          ∑ j ∈ Finset.range ds.length, (fun t => 48+12*t+13*c^t) (ds.getD j 0) :=
        Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; ring
      rw [e,hsum]; simp only [Expr.cost]; omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iL,iM,iT⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_,iL,fun z hz => ?_,
      fun j hj => ?_⟩
    · simp [Expr.val,i4]
    · exact iM z (by omega)
    · exact iT j hj hj

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The table volume of a local unit system (corrected statement)

`UnitAct.unitSys_volume_le` is false as stated: `unitSys_volume_le_false` refutes it
(the junk group's key is not absorbed when every copy count equals `Cmax`).
`UnitAct.unitSys_volume_le_fixed` proves the corrected bound: `+ 1` on the right, and the
hypothesis `wsum ≤ pout` replaced by `∀ d, ρ d ≤ shellSize d`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

/-- Words with exactly the private set `X`. -/
theorem fiber_card_le {n : ℕ} (X : Finset (Fin n)) :
    (Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ X).card ≤ 4^(n - X.card) := by
  let f : Word n → ({i // i ∉ X} → Bool × Bool) := fun γ i => (γ i.1).getD (false, false)
  have hinj : Set.InjOn f (Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ X) := by
    intro γ hγ γ' hγ' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hγ hγ'
    funext i
    by_cases hi : i ∈ X
    · rw [(hγ i).mpr hi, (hγ' i).mpr hi]
    · have h1 := congrFun he ⟨i, hi⟩
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((hγ i).mp h))
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((hγ' i).mp h))
      simp only [f, ha, ha', Option.getD_some] at h1
      rw [ha, ha', h1]
  calc _ ≤ (Finset.univ : Finset ({i // i ∉ X} → Bool × Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4^(n - X.card) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Words private on `E` with exactly `k` further private sites. -/
theorem outside_card_le {n : ℕ} (E : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun γ : Word n => (∀ i ∈ E, γ i = none) ∧
      (Finset.univ.filter fun i => i ∉ E ∧ γ i = none).card = k).card ≤
      (n - E.card).choose k * 4^(n - E.card - k) := by
  have hsub : (Finset.univ.filter fun γ : Word n => (∀ i ∈ E, γ i = none) ∧
      (Finset.univ.filter fun i => i ∉ E ∧ γ i = none).card = k) ⊆
      (Eᶜ.powersetCard k).biUnion fun T =>
        Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ E ∪ T := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨Finset.univ.filter fun i => i ∉ E ∧ γ i = none, ⟨?_, hγ.2⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr hi.1
    · intro i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases hi : i ∈ E
        · exact Or.inl hi
        · exact Or.inr ⟨hi, h⟩
      · rintro (h | h)
        · exact hγ.1 i h
        · exact h.2
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hT : ∀ T ∈ Eᶜ.powersetCard k, (Finset.univ.filter fun γ : Word n =>
      ∀ i, γ i = none ↔ i ∈ E ∪ T).card ≤ 4^(n - E.card - k) := by
    intro T hT
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hT
    refine (fiber_card_le _).trans_eq ?_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTs
      disjoint_compl_right), hTc, Nat.sub_add_eq]
  refine (Finset.sum_le_sum hT).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    smul_eq_mul]

/-- Telescoping the cumulative sizes. -/
theorem sum_range_steps (f : ℕ → ℕ) (hf : Monotone f) (j : ℕ) :
    ∀ m, ∑ d ∈ Finset.range m, (if j ≤ d then f (d+1) - f d else 0) = f m - f j := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := hf (Nat.zero_le j); omega
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hf (show m ≤ m+1 by omega)
    split_ifs with h
    · have := hf h; omega
    · have := hf (show m+1 ≤ j by omega); omega

namespace UnitSpec

variable (U : UnitSpec)

theorem sum_shellSize (j : ℕ) (hj : j ≤ U.L) :
    ∑ d : Fin (U.L+1), (if j ≤ d.val then U.shellSize d else 0) = U.h - U.sizes j := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (if j ≤ (Fin.last U.L).val then U.shellSize (Fin.last U.L) else 0) =
      U.h - U.sizes U.L := by
    simp [shellSize, hj]
  have hcast : ∑ d : Fin U.L, (if j ≤ (Fin.castSucc d).val then U.shellSize (Fin.castSucc d)
      else 0) = ∑ d ∈ Finset.range U.L, (if j ≤ d then U.sizes (d+1) - U.sizes d else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro d _
    simp [shellSize, d.isLt]
  rw [hlast, hcast, sum_range_steps _ U.hmono]
  have := U.hmono hj
  have := U.hsize
  omega

theorem shellSize_le (d : Fin (U.L+1)) : U.shellSize d ≤ U.n := by
  unfold shellSize
  have := U.hh
  have := U.hsize
  split_ifs with hd
  · have := U.hmono (show d.val+1 ≤ U.L by omega); omega
  · omega

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem erased_card (p : A.Pre) : (A.erased p).card = U.sizes A.j :=
  ((U.catalog_spec A.j ((U.hmono A.hj).trans U.hsize)).2 _ (List.get_mem _ _)).1

theorem keys_some (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (ω : A.Smp S p) :
    (A.unitSys ρ S).keys (some ⟨p, ω⟩ : A.Grp S) =
      Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} + 1 := by
  unfold MixSys.keys
  convert Fintype.card_option (α := {κ : RawKey U // A.KeyFits ρ p ω.1 κ})
  rfl

theorem keys_none (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (A.unitSys ρ S).keys (none : A.Grp S) = 1 := by
  unfold MixSys.keys
  convert Fintype.card_option (α := {κ : RawKey U // False})
  · rfl
  · simp

theorem wsum_eq : A.wsum = ∑ d : Fin (U.L+1), (if A.j ≤ d.val then A.w d else 0) := by
  unfold wsum
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with h
  · rfl
  · exact A.hw d (by omega)

/-- Every shaped sampled word has a fitting key. -/
theorem exists_keyFits (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) :
    ∃ κ, A.KeyFits ρ p ω κ := by
  obtain ⟨hE, hord⟩ := hshape p ω hω
  have hle : A.wsum ≤ (ordSet ω).card := by
    rw [hord, A.wsum_eq]
    refine le_add_left (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  refine ⟨(fun i => if i ∈ T then none else ω i,
    fun d => if d.val < A.j then ⟨ρ d, Nat.lt_succ_of_le ((hρ d).trans (U.shellSize_le d))⟩
      else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hE i hi
    simp [this]
  · intro i l hl
    dsimp only at hl
    split_ifs at hl
    exact hl
  · show _ = A.wsum
    rw [← hTc]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hi
      simp only [hi, ↓reduceIte] at h1
      exact h2 h1
    · intro hi
      have := hT hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [hi, this]
  · intro d hd
    simp [hd]
  · intro d hd
    simp [show ¬ d.val < A.j by omega]

/-- A fitting key of a shaped word has `pout` private sites outside the erased mask. -/
theorem keyFits_outside (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p)
    {κ : RawKey U} (h : A.KeyFits ρ p ω κ) :
    (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).card = A.pout ρ := by
  obtain ⟨hE, hord⟩ := hshape p ω hω
  obtain ⟨h1, h2, h3, -, -⟩ := h
  let E := A.erased p
  let Nκ := Finset.univ.filter fun i => κ.1 i = none
  let Nω := Finset.univ.filter fun i => ω i = none
  let T := Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none
  have hsplit : Nκ = Nω ∪ T := by
    ext i
    simp only [Nκ, Nω, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_cases hw : ω i = none
      · exact Or.inl hw
      · exact Or.inr ⟨hk, hw⟩
    · rintro (hw | ⟨hk, -⟩)
      · cases hk : κ.1 i with
        | none => rfl
        | some l => rw [h2 i l hk] at hw; exact absurd hw (by simp)
      · exact hk
  have hdisj : Disjoint Nω T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Nω, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hi'.2 hi
  have hNκ : Nκ.card = Nω.card + A.wsum := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    exact congrArg _ h3
  have hNω : Nω.card + (ordSet ω).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hEsub : E ⊆ Nκ := by
    intro i hi
    simp only [Nκ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h1 i hi).1
  have hset : (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none) = Nκ \ E := by
    ext i
    simp only [Nκ, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hordE : (ordSet ω).card ≤ U.n - U.sizes A.j := by
    have hsub : ordSet ω ⊆ Eᶜ := by
      intro i hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr fun he => hi (hE i he)
    have := Finset.card_le_card hsub
    rwa [Finset.card_compl, Fintype.card_fin, A.erased_card p] at this
  let R := ∑ d : Fin (U.L+1), (if A.j ≤ d.val then ρ d else 0)
  have hsumRW : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = R + A.wsum := by
    rw [A.wsum_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  have hpout : A.pout ρ + R = U.h - U.sizes A.j := by
    rw [← U.sum_shellSize A.j A.hj]
    unfold pout
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs
    · have := hρ d; omega
    · rfl
  rw [hset, Finset.card_sdiff_of_subset hEsub, hNκ, A.erased_card p]
  rw [hsumRW] at hord
  have := U.hh
  omega

/-- (corrected `unitSys_volume_le`) -/
theorem unitSys_volume_le_fixed (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (Cmax : ℕ) (hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cmax) :
    (∑ g : A.Grp S, (A.unitSys ρ S).keys g) ≤
      2 * (U.catalog A.j).length *
        (((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ)) * Cmax + 1 := by
  set out := ((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ) with hout
  have hKp : ∀ p : A.Pre, (Finset.univ.filter fun κ : RawKey U =>
      ∃ ω ∈ S p, A.KeyFits ρ p ω κ).card ≤ out := by
    intro p
    have hb := outside_card_le (A.erased p) (A.pout ρ)
    rw [A.erased_card p] at hb
    refine le_trans (Finset.card_le_card_of_injOn (fun κ : RawKey U => κ.1) ?_ ?_) hb
    · intro κ hκ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hκ
      obtain ⟨ω, hω, hf⟩ := hκ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun i hi => (hf.1 i hi).1, A.keyFits_outside ρ S hshape hρ p ω hω hf⟩
    · intro κ hκ κ' hκ' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hκ hκ'
      obtain ⟨ω, -, hf⟩ := hκ
      obtain ⟨ω', -, hf'⟩ := hκ'
      have e1 := congrArg Prod.snd (A.keyFits_eq hf)
      have e2 := congrArg Prod.snd (A.keyFits_eq hf')
      exact Prod.ext he (e1.trans e2.symm)
  have hcs : ∀ p : A.Pre, ∑ κ : RawKey U, A.copyCount ρ S p κ ≤ out * Cmax := by
    intro p
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun κ : RawKey U =>
      ∃ ω ∈ S p, A.KeyFits ρ p ω κ))]
    · refine (Finset.sum_le_card_nsmul _ _ Cmax fun κ _ => hcopy p κ).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hKp p)
    · intro κ _ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hκ
      unfold copyCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ω hω
      exact hκ ω (List.mem_toFinset.mp hω)
  have hF : ∀ p : A.Pre, ∑ ω : A.Smp S p, Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} =
      ∑ κ : RawKey U, A.copyCount ρ S p κ := by
    intro p
    unfold copyCount
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_coe_sort (S p).toFinset
      (fun ω => ∑ κ : RawKey U, if A.KeyFits ρ p ω κ then 1 else 0), Finset.sum_comm]
  have hone : ∀ (p : A.Pre) (ω : A.Smp S p),
      1 ≤ Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} := by
    intro p ω
    obtain ⟨κ, hκ⟩ := A.exists_keyFits ρ S hshape hρ p ω.1 (List.mem_toFinset.mp ω.2)
    exact Fintype.card_pos_iff.mpr ⟨⟨κ, hκ⟩⟩
  let kf : A.Grp S → ℕ := fun g => (A.unitSys ρ S).keys g
  show ∑ g, kf g ≤ _
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hnone : kf none = 1 := A.keys_none ρ S
  rw [hnone]
  calc 1 + ∑ p : A.Pre, ∑ ω : A.Smp S p, kf (some ⟨p, ω⟩)
      ≤ 1 + ∑ p : A.Pre, ∑ ω : A.Smp S p, 2 * Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} := by
        gcongr with p _ ω _
        show (A.unitSys ρ S).keys (some ⟨p, ω⟩ : A.Grp S) ≤ _
        rw [A.keys_some]
        have := hone p ω
        omega
    _ = 1 + ∑ p : A.Pre, 2 * ∑ κ : RawKey U, A.copyCount ρ S p κ := by
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.mul_sum, hF]
    _ ≤ 1 + ∑ _p : A.Pre, 2 * (out * Cmax) := by
        gcongr with p _
        exact hcs p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring


end UnitAct


/-! ## Counterexample to the stated `unitSys_volume_le`

One site, `h = 1`, no levels (`L = 0`), depth `j = 0`, `w = 0`, `ρ = 0`, and the sample of the
single prefix is the all-private word. Then `pout = 1`, the right side is
`2 · 1 · (C(1,1)·4^0) · 1 = 2`, while the groups are the junk group (1 key) and the sampled word
(the junk key plus its one fitting key), so the left side is `3`. -/

def cexU : UnitSpec where
  n := 1
  h := 1
  L := 0
  sizes _ := 0
  hzero := rfl
  hmono _ _ _ := le_rfl
  hsize := Nat.zero_le _
  hh := le_rfl

def cexA : UnitAct cexU where
  j := 0
  hj := le_rfl
  w _ := 0
  hw _ _ := rfl

def cexS : cexA.Sample := fun _ => [fun _ => none]


theorem UnitAct.unitSys_volume_le_done : stub_pi% @UnitAct.unitSys_volume_le.stmt :=
  @UnitAct.unitSys_volume_le_fixed

end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
* `mixOmega_eq_matrixCurve_done`: the certificate's `omega` is the sorted curve value
  (`matrixCurve_eq_sorted`).
* `matrixCurve_convexOn_done`: on `0 < a ≤ 1 ≤ k` the curve `Ω(a,1,k)` is a supremum of
  linear functions `k cos²A + cos²B + a cos²C` over admissible angle triples
  (`rectangular_angle_curve_bound`). The supremum is attained at every point of the domain
  (`shape_support`). In the middle branch the attaining angles are the half-angles of the
  triangle with sides `(a, ak, k)`, which is Wolstenholme's equality case.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate Real

noncomputable section

theorem mixOmega_eq_matrixCurve_done : stub_pi% @APSPResearch.Mix.mixOmega_eq_matrixCurve.stmt := by
  intro a k _ _
  rw [matrixCurve_eq_sorted]
  unfold mixOmega rectangularCurve
  push_cast
  rfl

/-- On the shape domain the curve is the middle-branch formula with `a` smallest. -/
theorem shapeCurve_eq (a k : ℝ) (h : (a,k) ∈ ShapeDom) :
    matrixCurve a 1 k = rectangularCurve k 1 a := by
  obtain ⟨_, ha1, hk⟩ := h
  unfold matrixCurve
  split_ifs with h₁ h₂
  · obtain rfl : a = 1 := le_antisymm ha1 h₁.1
    rfl
  · rfl
  · exact absurd (ha1.trans hk) h₂

/-- Every point of the shape domain has an admissible angle triple attaining the curve. -/
theorem shape_support (a k : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A ≤ π/2 ∧ B ≤ π/2 ∧ C ≤ π/2 ∧
      π/2 ≤ A+B+C ∧ k*cos A^2 + 1*cos B^2 + a*cos C^2 = rectangularCurve k 1 a := by
  have hk0 : 0 < k := by linarith
  rcases le_or_gt (a + a*k - k) 0 with hγ | hγ
  · refine ⟨0, 0, π/2, le_rfl, le_rfl, by positivity, by positivity, by positivity, le_rfl,
      by linarith, ?_⟩
    unfold rectangularCurve
    rw [max_eq_left (by linarith)]
    simp
  have hα : 0 < a*k + k - a := by nlinarith
  have hβ : 0 < a - a*k + k := by nlinarith
  have hs : 0 < a + a*k + k := by positivity
  set Sa := √a with hSa
  set Sk := √k with hSk
  set S := √(a + a*k + k) with hS
  set Sα := √(a*k + k - a) with hSα
  set Sβ := √(a - a*k + k) with hSβ
  set Sγ := √(a + a*k - k) with hSγ
  have hSa2 : Sa^2 = a := sq_sqrt ha.le
  have hSk2 : Sk^2 = k := sq_sqrt hk0.le
  have hS2 : S^2 = a + a*k + k := sq_sqrt hs.le
  have hSα2 : Sα^2 = a*k + k - a := sq_sqrt hα.le
  have hSβ2 : Sβ^2 = a - a*k + k := sq_sqrt hβ.le
  have hSγ2 : Sγ^2 = a + a*k - k := sq_sqrt hγ.le
  have hSa0 : 0 < Sa := sqrt_pos.2 ha
  have hSk0 : 0 < Sk := sqrt_pos.2 hk0
  have hS0 : 0 < S := sqrt_pos.2 hs
  have hSα0 : 0 < Sα := sqrt_pos.2 hα
  have hSβ0 : 0 < Sβ := sqrt_pos.2 hβ
  have hSγ0 : 0 < Sγ := sqrt_pos.2 hγ
  set cA := S*Sα/(2*k*Sa) with hcA
  set sA := Sβ*Sγ/(2*k*Sa) with hsA
  set cB := S*Sβ/(2*Sa*Sk) with hcB
  set sB := Sα*Sγ/(2*Sa*Sk) with hsB
  have hcA0 : 0 ≤ cA := by positivity
  have hsA0 : 0 ≤ sA := by positivity
  have hcB0 : 0 ≤ cB := by positivity
  have hsB0 : 0 ≤ sB := by positivity
  have hcA2 : cA^2 = (a + a*k + k)*(a*k + k - a)/(4*k^2*a) := by
    rw [show cA^2 = S^2*Sα^2/(4*k^2*Sa^2) by ring, hS2, hSα2, hSa2]
  have hsA2 : sA^2 = (a - a*k + k)*(a + a*k - k)/(4*k^2*a) := by
    rw [show sA^2 = Sβ^2*Sγ^2/(4*k^2*Sa^2) by ring, hSβ2, hSγ2, hSa2]
  have hcB2 : cB^2 = (a + a*k + k)*(a - a*k + k)/(4*a*k) := by
    rw [show cB^2 = S^2*Sβ^2/(4*Sa^2*Sk^2) by ring, hS2, hSβ2, hSa2, hSk2]
  have hsB2 : sB^2 = (a*k + k - a)*(a + a*k - k)/(4*a*k) := by
    rw [show sB^2 = Sα^2*Sγ^2/(4*Sa^2*Sk^2) by ring, hSα2, hSγ2, hSa2, hSk2]
  have hA1 : cA^2 + sA^2 = 1 := by
    rw [hcA2, hsA2]; field_simp; ring
  have hB1 : cB^2 + sB^2 = 1 := by
    rw [hcB2, hsB2]; field_simp; ring
  have hcA1 : cA ≤ 1 :=
    (pow_le_one_iff_of_nonneg hcA0 two_ne_zero).1 (by linarith [sq_nonneg sA])
  have hcB1 : cB ≤ 1 :=
    (pow_le_one_iff_of_nonneg hcB0 two_ne_zero).1 (by linarith [sq_nonneg sB])
  set A := arccos cA with hA
  set B := arccos cB with hB
  have hcosA : cos A = cA := cos_arccos (by linarith) hcA1
  have hcosB : cos B = cB := cos_arccos (by linarith) hcB1
  have hsinA : sin A = sA := by
    rw [hA, sin_arccos, ← hA1, add_sub_cancel_left, sqrt_sq hsA0]
  have hsinB : sin B = sB := by
    rw [hB, sin_arccos, ← hB1, add_sub_cancel_left, sqrt_sq hsB0]
  have hA0 : 0 ≤ A := arccos_nonneg _
  have hB0 : 0 ≤ B := arccos_nonneg _
  have hAπ : A ≤ π/2 := arccos_le_pi_div_two.2 hcA0
  have hBπ : B ≤ π/2 := arccos_le_pi_div_two.2 hcB0
  have hcosAB : 0 ≤ cos (A+B) := by
    rw [cos_add, hcosA, hcosB, hsinA, hsinB,
      show cA*cB - sA*sB = (S^2-Sγ^2)*Sα*Sβ/(4*k*Sa^2*Sk) by ring, hS2, hSγ2]
    have : 0 ≤ a + a*k + k - (a + a*k - k) := by linarith
    positivity
  have hAB : A+B ≤ π/2 := by
    by_contra h
    have := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith [pi_pos])
    linarith
  have hcosC : cos (π/2 - (A+B)) = S*Sγ/(2*a*Sk) := by
    rw [cos_pi_div_two_sub, sin_add, hcosA, hcosB, hsinA, hsinB]
    calc sA*cB + cA*sB = (Sβ^2 + Sα^2)*S*Sγ/(4*k*Sa^2*Sk) := by ring
      _ = (2*k)*S*Sγ/(4*k*a*Sk) := by rw [hSβ2, hSα2, hSa2]; ring_nf
      _ = S*Sγ/(2*a*Sk) := by field_simp; ring
  refine ⟨A, B, π/2 - (A+B), hA0, hB0, by linarith, hAπ, hBπ, by linarith, by linarith, ?_⟩
  rw [hcosA, hcosB, hcosC, hcA2, hcB2,
    show (S*Sγ/(2*a*Sk))^2 = S^2*Sγ^2/(4*a^2*Sk^2) by ring, hS2, hSγ2, hSk2]
  unfold rectangularCurve
  rw [max_eq_right (by linarith)]
  field_simp
  ring

theorem shapeDom_convex : Convex ℝ ShapeDom := by
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  simp only [ShapeDom, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hθ₁ with h | h
    · subst h; simp at hθ; subst hθ; simpa using hy0
    · nlinarith
  · nlinarith
  · nlinarith

theorem matrixCurve_convexOn_done : stub_pi% @APSPResearch.Mix.matrixCurve_convexOn.stmt := by
  refine ⟨shapeDom_convex, ?_⟩
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ
  have hm := shapeDom_convex hx hy hθ₁ hθ₂ hθ
  obtain ⟨A, B, C, hA0, hB0, hC0, hAπ, hBπ, hCπ, hsum, heq⟩ :=
    shape_support _ _ hm.1 hm.2.1 hm.2.2
  have bound (p : ℝ × ℝ) (hp : p ∈ ShapeDom) :
      p.2*cos A^2 + 1*cos B^2 + p.1*cos C^2 ≤ matrixCurve p.1 1 p.2 := by
    rw [shapeCurve_eq _ _ hp]
    exact rectangular_angle_curve_bound _ _ _ A B C (by linarith [hp.2.2]) one_pos hp.1
      hA0 hB0 hC0 hAπ hBπ hCπ hsum
  have hbx := mul_le_mul_of_nonneg_left (bound x hx) hθ₁
  have hby := mul_le_mul_of_nonneg_left (bound y hy) hθ₂
  have hcB : cos B^2 = θ₁*cos B^2 + θ₂*cos B^2 := by rw [← add_mul, hθ, one_mul]
  simp only [smul_eq_mul]
  rw [shapeCurve_eq (θ₁ • x + θ₂ • y).1 (θ₁ • x + θ₂ • y).2 hm, ← heq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith

theorem mixShape_curve_le_done : stub_pi% @APSPResearch.Mix.mixShape_curve_le.stmt := by
  intro ι s lam z a k W ξ hlam hz hzbar hdom hW
  set w : ι → ℝ := fun i => lam i * z i / mixZBar s lam z with hw
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi =>
    div_nonneg (mul_nonneg (hlam i hi) (hz i hi)) hzbar.le
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hzbar.ne'
  have havg (f : ι → ℝ) : mixAvg s lam z f = ∑ i ∈ s, w i * f i := by
    unfold mixAvg
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have hpt : (mixAvg s lam z a, mixAvg s lam z k) = ∑ i ∈ s, w i • (a i, k i) := by
    rw [havg, havg]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hmem : (mixAvg s lam z a, mixAvg s lam z k) ∈ ShapeDom :=
    hpt ▸ shapeDom_convex.sum_mem hw0 hw1 hdom
  refine ⟨hmem, ?_⟩
  have hJ := matrixCurve_convexOn_done.map_sum_le hw0 hw1 hdom
  rw [← hpt] at hJ
  simp only [smul_eq_mul] at hJ
  rw [havg W]
  calc _ ≤ ∑ i ∈ s, w i * matrixCurve (a i) 1 (k i) + ξ := by linarith
    _ = ∑ i ∈ s, w i * (matrixCurve (a i) 1 (k i) + ξ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i ∈ s, w i * W i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hW i hi) (hw0 i hi)


end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Base facts for the deterministic sampler of `unitSample_exists`

* `UnitAct.ShapedW`: the routed shape of one word. These are the sampler's candidates.
* `UnitSpec.histLevel_card'`, `UnitSpec.shell_card'`: catalog levels and query shells have
  their catalog sizes.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitSpec

variable (U : UnitSpec)

/-- Every level of a depth-`t` catalog history has its catalog size. -/
theorem histLevel_card' : ∀ t, t ≤ U.L → ∀ fp ∈ U.catalog t, ∀ r ≤ t,
    (histLevel t fp r).card = U.sizes r := by
  intro t
  induction t with
  | zero =>
    intro _ fp hfp r hr
    obtain rfl : r = 0 := by omega
    simp only [catalog, buildNestedMaskCatalog, List.mem_singleton] at hfp
    subst hfp
    simp [histLevel, U.hzero]
  | succ t ih =>
    intro ht fp hfp r hr
    have hsz : U.sizes (t+1) ≤ U.h := (U.hmono ht).trans U.hsize
    rcases Nat.eq_or_lt_of_le hr with rfl | hr'
    · rw [histLevel_top]
      exact ((U.catalog_spec (t+1) hsz).2 fp hfp).1
    have hfp' := hfp
    simp only [catalog, buildNestedMaskCatalog, List.mem_flatMap, List.mem_map] at hfp'
    obtain ⟨parent, hpar, child, -, rfl⟩ := hfp'
    have hlev : histLevel (t+1) (child, parent.1 :: parent.2) r = histLevel t parent r := by
      unfold histLevel
      rw [if_neg (by omega)]
      by_cases hrt : r = t
      · subst hrt; simp
      · rw [if_neg hrt]
        have : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
        rw [this]; simp
    rw [hlev]
    exact ih (by omega) parent hpar r (by omega)

/-- Shells of a query with `h` private sites and a history have the catalog sizes. -/
theorem shell_card' {q : Word U.n} {fp : Hist U.n} (hq : (privSet q).card = U.h)
    (hfp : U.fullPath q = some fp) (d : Fin (U.L+1)) :
    (U.shell q d).card = U.shellSize d := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  rw [U.shell_eq hfp]
  unfold shellSize
  split_ifs with hd
  · rw [Finset.card_sdiff_of_subset (U.histLevel_mono U.hsize hmem (Nat.le_succ _) hd),
      U.histLevel_card' U.L le_rfl fp hmem _ hd, U.histLevel_card' U.L le_rfl fp hmem _ (by omega)]
  · rw [histLevel_top, Finset.card_sdiff_of_subset hsub, hq,
      ← U.histLevel_top (t := U.L) fp, U.histLevel_card' U.L le_rfl fp hmem _ le_rfl]

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- The routed shape of one owner word of prefix `p` (the condition of `Shaped`). -/
def ShapedW (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧
    (ordSet ω).card = (U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) : Decidable (A.ShapedW ρ p ω) := by
  unfold ShapedW; infer_instance

instance (p : A.Pre) (q γ ω : Word U.n) : Decidable (A.Eligible p q γ ω) := by
  unfold Eligible; infer_instance

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) (κ : RawKey U) :
    Decidable (A.KeyFits ρ p ω κ) := by
  unfold KeyFits; infer_instance

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q ω : Word U.n) : Decidable (A.RouteOK ρ p q ω) := by
  unfold RouteOK MixDescends; infer_instance

end UnitAct

instance (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) : Decidable (U.Inc ρ q b) := by
  unfold UnitSpec.Inc MixDescends; infer_instance

end APSPResearch.Mix

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Eligible owners of one incidence

* `UnitAct.eligible_shaped`: an eligible owner word of an incidence has the routed shape.
* `UnitAct.eligCount_le_card`: an incidence has at least `eligCount` eligible owner words.
  The words are built from a `(w d)`-subset of the private sites of the key in every visible
  shell `d ≥ j`, with any letter on the chosen sites.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Distinct shells of a query with a history are disjoint. -/
private theorem sElig_shell_disj {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    {a b : Fin (U.L+1)} (hab : a ≠ b) : Disjoint (U.shell q a) (U.shell q b) := by
  have key : ∀ a b : Fin (U.L+1), a.val < b.val → Disjoint (U.shell q a) (U.shell q b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_left (U.shell_sub_level h a (t := a.val+1) (by omega)
      (by omega)) (U.shell_disj_level h b (t := a.val+1) (by omega)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · exact key _ _ hlt
  · exact (key _ _ hlt).symm

/-- Private and ordinary sites partition the unit. -/
private theorem sElig_priv_add_ord {n : ℕ} (w : Word n) :
    (privSet w).card + (ordSet w).card = n := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem eligible_shaped (ρ : Fin (U.L+1) → ℕ) {q b : Word U.n} {p : A.Pre}
    (hinc : U.Inc ρ q b) (hp : A.prefixIdx q = some p) {ω : Word U.n}
    (he : A.Eligible p q (A.rawKey p b).1 ω) : A.ShapedW ρ p ω := by
  obtain ⟨hq, -, hdesc, hprof⟩ := hinc
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  obtain ⟨hE, hγω, hw⟩ := he
  refine ⟨hE, ?_⟩
  have hEp := A.erased_sub_priv hp hfp
  have hqω : ∀ i l, q i = some l → ω i = some l := by
    intro i l hl
    have hiE : i ∉ A.erased p := fun hi => by
      have := hEp hi
      simp [privSet, hl] at this
    apply hγω
    rw [A.rawKey_fst]
    simp only [hiE, ↓reduceIte]
    exact hdesc i l hl
  have hsplit : (ordSet ω).card =
      (ordSet q).card + (Finset.univ.filter fun i => q i = none ∧ ω i ≠ none).card := by
    rw [ordSet, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => ω i ≠ none) (fun i => q i = none),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 2
    · apply Finset.filter_congr
      intro i _
      constructor
      · exact fun h => h.2
      · intro hqi
        refine ⟨?_, hqi⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hqi
        rw [hqω i l hl]; simp
    · apply Finset.filter_congr
      intro i _
      exact And.comm
  have hshell := U.card_eq_sum_shell hfp (fun i => q i = none ∧ ω i ≠ none) A.j A.hj
    (by
      intro i hi
      refine ⟨by simp [privSet, hi.1], ?_⟩
      rw [← A.erased_eq hp hfp]
      exact fun h => hi.2 (hE i h))
  have hsum : ∑ d : Fin (U.L+1), ((U.shell q d).filter fun i => q i = none ∧ ω i ≠ none).card =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with hd
    · have h1 : ((U.shell q d).filter fun i => q i = none ∧ ω i ≠ none) =
          (U.shell q d).filter fun i => ω i ≠ none := by
        apply Finset.filter_congr
        intro i hi
        have := U.shell_sub_priv hfp d hi
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      rw [h1]
      have h2 := resolved_split (U.shell q d) (A.rawKey p b).1 ω hγω
      rw [A.resolved_visible hp hfp d hd b, hw d hd] at h2
      have h3 : resolvedIn (U.shell q d) b = ρ d := congrFun hprof d
      rw [h3] at h2
      exact h2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hP
      have hsub := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj
      rw [← A.erased_eq hp hfp] at hsub
      exact hP.2 (hE i (hsub hi))
  have hq' := sElig_priv_add_ord q
  rw [hsplit, hshell, hsum]
  omega

theorem eligCount_le_card (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    {q b : Word U.n} {p : A.Pre} (hinc : U.Inc ρ q b) (hp : A.prefixIdx q = some p) :
    A.eligCount ρ ≤ (Finset.univ.filter fun ω => A.Eligible p q (A.rawKey p b).1 ω).card := by
  clear hρ
  obtain ⟨hq, -, -, hprof⟩ := hinc
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  set γ := (A.rawKey p b).1 with hγ
  let F : Fin (U.L+1) → Finset (Fin U.n) := fun d => (U.shell q d).filter fun i => γ i = none
  have hFcard : ∀ d : Fin (U.L+1), A.j ≤ d.val → (F d).card = U.shellSize d - ρ d := by
    intro d hd
    have h1 := Finset.card_filter_add_card_filter_not (s := U.shell q d) (fun i => γ i = none)
    have h2 : ((U.shell q d).filter fun i => ¬ γ i = none).card = ρ d := by
      rw [← congrFun hprof d]
      exact A.resolved_visible hp hfp d hd b
    rw [U.shell_card' hq hfp d] at h1
    simp only [F]
    omega
  let Ts : Finset (Fin (U.L+1) → Finset (Fin U.n)) :=
    Fintype.piFinset fun d => (F d).powersetCard (A.w d)
  let Uof : (Fin (U.L+1) → Finset (Fin U.n)) → Finset (Fin U.n) := fun T => Finset.univ.biUnion T
  let Wof : (Fin (U.L+1) → Finset (Fin U.n)) → Finset (Word U.n) := fun T =>
    Fintype.piFinset fun i => if i ∈ Uof T then Finset.univ.filter (fun l : Ltr => l ≠ none)
      else {γ i}
  have hTs : ∀ T ∈ Ts, ∀ d, T d ⊆ F d ∧ (T d).card = A.w d := by
    intro T hT d
    simp only [Ts, Fintype.mem_piFinset, Finset.mem_powersetCard] at hT
    exact hT d
  have hW : ∀ T ω, ω ∈ Wof T → ∀ i, (i ∈ Uof T → ω i ≠ none) ∧ (i ∉ Uof T → ω i = γ i) := by
    intro T ω hω i
    simp only [Wof, Fintype.mem_piFinset] at hω
    have := hω i
    constructor
    · intro hi
      simp only [hi, ↓reduceIte] at this
      simpa using this
    · intro hi
      simp only [hi, ↓reduceIte] at this
      simpa using this
  have hUγ : ∀ T ∈ Ts, ∀ i ∈ Uof T, γ i = none := by
    intro T hT i hi
    simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
    obtain ⟨d, hd⟩ := hi
    have := (hTs T hT d).1 hd
    simp only [F, Finset.mem_filter] at this
    exact this.2
  have hU : ∀ T ∈ Ts, ∀ ω ∈ Wof T, ∀ i, i ∈ Uof T ↔ (γ i = none ∧ ω i ≠ none) := by
    intro T hT ω hω i
    constructor
    · intro hi
      exact ⟨hUγ T hT i hi, (hW T ω hω i).1 hi⟩
    · rintro ⟨h1, h2⟩
      by_contra hi
      exact h2 ((hW T ω hω i).2 hi ▸ h1)
  have hTd : ∀ T ∈ Ts, ∀ d i, i ∈ U.shell q d → (i ∈ Uof T ↔ i ∈ T d) := by
    intro T hT d i hi
    simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d', hd'⟩
      by_cases hdd : d' = d
      · exact hdd ▸ hd'
      · have h1 := (hTs T hT d').1 hd'
        simp only [F, Finset.mem_filter] at h1
        exact absurd hi (Finset.disjoint_left.mp (sElig_shell_disj hfp hdd) h1.1)
    · exact fun h => ⟨d, h⟩
  -- every built word is eligible
  have hsub : Ts.biUnion Wof ⊆ Finset.univ.filter fun ω => A.Eligible p q γ ω := by
    intro ω hω
    simp only [Finset.mem_biUnion] at hω
    obtain ⟨T, hT, hωT⟩ := hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hnot : i ∉ Uof T := by
        intro hU'
        simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and] at hU'
        obtain ⟨d, hd⟩ := hU'
        have hdj : A.j ≤ d.val := by
          by_contra hlt
          have := (hTs T hT d).2
          rw [A.hw d (by omega), Finset.card_eq_zero] at this
          rw [this] at hd
          simp at hd
        have h1 := (hTs T hT d).1 hd
        simp only [F, Finset.mem_filter] at h1
        exact A.shell_disj_erased hp hfp d hdj i h1.1 hi
      rw [(hW T ω hωT i).2 hnot, hγ, A.rawKey_fst]
      simp only [hi, ↓reduceIte]
    · intro i l hl
      have hnot : i ∉ Uof T := fun h => by rw [hUγ T hT i h] at hl; simp at hl
      rw [(hW T ω hωT i).2 hnot, hl]
    · intro d hd
      rw [← (hTs T hT d).2]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, h⟩
        exact (hTd T hT d i hi).mp ((hU T hT ω hωT i).mpr h)
      · intro hi
        have h1 := (hTs T hT d).1 hi
        simp only [F, Finset.mem_filter] at h1
        exact ⟨h1.1, (hU T hT ω hωT i).mp ((hTd T hT d i h1.1).mpr hi)⟩
  -- the built words are counted exactly
  have hdisj : (Ts : Set (Fin (U.L+1) → Finset (Fin U.n))).PairwiseDisjoint Wof := by
    intro T1 hT1 T2 hT2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h1 h2
    apply hne
    funext d
    ext i
    by_cases hi : i ∈ U.shell q d
    · rw [← hTd T1 hT1 d i hi, ← hTd T2 hT2 d i hi, hU T1 hT1 ω h1, hU T2 hT2 ω h2]
    · have g : ∀ T ∈ Ts, i ∉ T d := fun T hT h => by
        have := (hTs T hT d).1 h
        simp only [F, Finset.mem_filter] at this
        exact hi this.1
      exact iff_of_false (g T1 hT1) (g T2 hT2)
  have hWcard : ∀ T ∈ Ts, (Wof T).card = 4 ^ A.wsum := by
    intro T hT
    have h4 : (Finset.univ.filter fun l : Ltr => l ≠ none).card = 4 := by decide
    have hUc : (Uof T).card = A.wsum := by
      simp only [Uof]
      rw [Finset.card_biUnion]
      · unfold wsum
        exact Finset.sum_congr rfl fun d _ => (hTs T hT d).2
      · intro d1 _ d2 _ hne
        exact Finset.disjoint_of_subset_left
          (fun i hi => (by simpa [F] using (hTs T hT d1).1 hi : i ∈ U.shell q d1 ∧ _).1)
          (Finset.disjoint_of_subset_right
            (fun i hi => (by simpa [F] using (hTs T hT d2).1 hi : i ∈ U.shell q d2 ∧ _).1)
            (sElig_shell_disj hfp hne))
    simp only [Wof, Fintype.card_piFinset]
    rw [← hUc]
    have : ∀ i, (if i ∈ Uof T then Finset.univ.filter (fun l : Ltr => l ≠ none)
        else {γ i}).card = if i ∈ Uof T then 4 else 1 := by
      intro i
      split_ifs
      · exact h4
      · rfl
    simp only [this, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hTscard : Ts.card = ∏ d : Fin (U.L+1),
      if A.j ≤ d.val then (U.shellSize d - ρ d).choose (A.w d) else 1 := by
    simp only [Ts, Fintype.card_piFinset, Finset.card_powersetCard]
    apply Finset.prod_congr rfl
    intro d _
    split_ifs with hd
    · rw [hFcard d hd]
    · rw [A.hw d (by omega), Nat.choose_zero_right]
  calc A.eligCount ρ = (Ts.biUnion Wof).card := by
        rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hWcard, Finset.sum_const,
          smul_eq_mul, hTscard]
        rfl
    _ ≤ _ := Finset.card_le_card hsub

end UnitAct

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Per-key and per-query caps on shaped owner words

* `UnitAct.keyFits_card_le`: at most `aboveCount ρ` shaped words lie above one key.
* `UnitAct.routeOK_card_le`: at most `compatCount ρ` shaped words are routed for one query of
  prefix `p`.

Both inject the words into a choice of resolved sites plus a letter on each of them
(`sCap_fiber`, `sCap_biUnion_le`).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- Words equal to `γ` outside `T` and resolved on `T`. -/
private theorem sCap_fiber {n : ℕ} (γ : Word n) (T : Finset (Fin n)) :
    (Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ T → ω i = γ i) ∧ ∀ i ∈ T, ω i ≠ none).card ≤ 4^T.card := by
  let f : Word n → (T → Bool × Bool) := fun ω i => (ω i.1).getD (false, false)
  have hinj : Set.InjOn f (Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ T → ω i = γ i) ∧ ∀ i ∈ T, ω i ≠ none) := by
    intro ω hω ω' hω' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω hω'
    funext i
    by_cases hi : i ∈ T
    · have h1 := congrFun he ⟨i, hi⟩
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hω.2 i hi)
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (hω'.2 i hi)
      simp only [f, ha, ha', Option.getD_some] at h1
      rw [ha, ha', h1]
    · rw [hω.1 i hi, hω'.1 i hi]
  calc _ ≤ (Finset.univ : Finset (T → Bool × Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4^T.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_coe]

/-- Words fixed by a choice `t ∈ 𝒯` of at most `K` resolved sites. -/
private theorem sCap_biUnion_le {n : ℕ} {ι : Type*} (X : Finset (Word n)) (γ : Word n)
    (𝒯 : Finset ι) (S : ι → Finset (Fin n)) (K : ℕ) (hK : ∀ t ∈ 𝒯, (S t).card ≤ K)
    (hX : ∀ ω ∈ X, ∃ t ∈ 𝒯, (∀ i, i ∉ S t → ω i = γ i) ∧ ∀ i ∈ S t, ω i ≠ none) :
    X.card ≤ 𝒯.card * 4^K := by
  have hsub : X ⊆ 𝒯.biUnion fun t => Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ S t → ω i = γ i) ∧ ∀ i ∈ S t, ω i ≠ none := by
    intro ω hω
    obtain ⟨t, ht, h⟩ := hX ω hω
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
  exact (sCap_fiber γ (S t)).trans (Nat.pow_le_pow_right (by norm_num) (hK t ht))

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- `keyFits_outside` for one shaped word, under the routed-capacity hypothesis. -/
private theorem sCap_keyFits_outside (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    (p : A.Pre) (ω : Word U.n) (hS : A.ShapedW ρ p ω)
    {κ : RawKey U} (h : A.KeyFits ρ p ω κ) :
    (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).card = A.pout ρ := by
  obtain ⟨hE, hord⟩ := hS
  obtain ⟨h1, h2, h3, -, -⟩ := h
  let E := A.erased p
  let Nκ := Finset.univ.filter fun i => κ.1 i = none
  let Nω := Finset.univ.filter fun i => ω i = none
  let T := Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none
  have hsplit : Nκ = Nω ∪ T := by
    ext i
    simp only [Nκ, Nω, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_cases hw : ω i = none
      · exact Or.inl hw
      · exact Or.inr ⟨hk, hw⟩
    · rintro (hw | ⟨hk, -⟩)
      · cases hk : κ.1 i with
        | none => rfl
        | some l => rw [h2 i l hk] at hw; exact absurd hw (by simp)
      · exact hk
  have hdisj : Disjoint Nω T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Nω, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hi'.2 hi
  have hNκ : Nκ.card = Nω.card + A.wsum := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    exact congrArg _ h3
  have hNω : Nω.card + (ordSet ω).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hEsub : E ⊆ Nκ := by
    intro i hi
    simp only [Nκ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h1 i hi).1
  have hset : (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none) = Nκ \ E := by
    ext i
    simp only [Nκ, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hordE : (ordSet ω).card ≤ U.n - U.sizes A.j := by
    have hsub : ordSet ω ⊆ Eᶜ := by
      intro i hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr fun he => hi (hE i he)
    have := Finset.card_le_card hsub
    rwa [Finset.card_compl, Fintype.card_fin, A.erased_card p] at this
  let R := ∑ d : Fin (U.L+1), (if A.j ≤ d.val then ρ d else 0)
  have hsumRW : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = R + A.wsum := by
    rw [A.wsum_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  have hpout : A.pout ρ + R = U.h - U.sizes A.j := by
    rw [← U.sum_shellSize A.j A.hj]
    unfold pout
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with hd
    · have := hρ d hd; omega
    · rfl
  rw [hset, Finset.card_sdiff_of_subset hEsub, hNκ, A.erased_card p]
  rw [hsumRW] at hord
  have := U.hh
  omega

theorem keyFits_card_le (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    (p : A.Pre) (κ : RawKey U) :
    (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.KeyFits ρ p ω κ).card ≤ A.aboveCount ρ := by
  rcases Finset.eq_empty_or_nonempty
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.KeyFits ρ p ω κ) with he | ⟨ω0, hω0⟩
  · rw [he]; exact Nat.zero_le _
  have hω0' := (Finset.mem_filter.mp hω0).2
  have hP := A.sCap_keyFits_outside ρ hρ p ω0 hω0'.1 hω0'.2
  refine (sCap_biUnion_le _ κ.1
    ((Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).powersetCard A.wsum) id
    A.wsum ?_ ?_).trans_eq ?_
  · intro t ht; exact (Finset.mem_powersetCard.mp ht).2.le
  · intro ω hω
    obtain ⟨-, hK⟩ := (Finset.mem_filter.mp hω).2
    refine ⟨Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none, ?_, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, hK.2.2.1⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨fun he => hi.2 (hK.1 i he).2, hi.1⟩
    · intro i hi
      simp only [id, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
      cases hk : κ.1 i with
      | none => rw [hi hk]
      | some l => exact hK.2.1 i l hk
    · intro i hi
      simp only [id, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2
  · rw [Finset.card_powersetCard, hP]; rfl

/-- A private site of `q` outside the erased mask lies in a visible shell. -/
private theorem sCap_mem_shell {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) {i : Fin U.n}
    (hqi : q i = none) (hiE : i ∉ A.erased p) :
    ∃ d : Fin (U.L+1), A.j ≤ d.val ∧ i ∈ U.shell q d := by
  have hc := U.card_eq_sum_shell hfp (fun x => x = i) A.j A.hj (by
    intro x hx; subst hx
    refine ⟨by simp [privSet, hqi], ?_⟩
    rw [← A.erased_eq hp hfp]; exact hiE)
  have h1 : (Finset.univ.filter fun x => x = i).card = 1 :=
    Finset.card_eq_one.mpr ⟨i, by ext; simp⟩
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hc, h1]; norm_num)
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hd
  obtain ⟨hxs, rfl⟩ := Finset.mem_filter.mp hx
  refine ⟨d, ?_, hxs⟩
  by_contra hlt
  have := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj hxs
  rw [← A.erased_eq hp hfp] at this
  exact hiE this

/-- A shaped routed word forces the query to have `h` private sites. -/
private theorem sCap_priv_card (ρ : Fin (U.L+1) → ℕ) {q ω : Word U.n} {p : A.Pre}
    {fp : Hist U.n} (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp)
    (hS : A.ShapedW ρ p ω) (hR : A.RouteOK ρ p q ω) : (privSet q).card = U.h := by
  obtain ⟨-, hord⟩ := hS
  obtain ⟨hE, hdesc, hres⟩ := hR
  have h1 : (ordSet ω).card =
      (ordSet q).card + (Finset.univ.filter fun i => ω i ≠ none ∧ q i = none).card := by
    rw [ordSet, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => ω i ≠ none) (fun i => q i ≠ none),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1; ext i; simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h
        rw [hdesc i l hl]; simp
    · congr 1; ext i; simp
  have h2 : (Finset.univ.filter fun i => ω i ≠ none ∧ q i = none).card =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    rw [U.card_eq_sum_shell hfp _ A.j A.hj ?_]
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [← hres d hd]; unfold resolvedIn; congr 1
        apply Finset.filter_congr
        intro i hi
        have := U.shell_sub_priv hfp d hi
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hc
        have hiE : i ∈ A.erased p := by
          rw [A.erased_eq hp hfp]; exact U.shell_sub_level hfp d (by omega) A.hj hi
        exact hc.1 (hE i hiE)
    · intro i hi
      refine ⟨by simp [privSet, hi.2], ?_⟩
      rw [← A.erased_eq hp hfp]
      exact fun hiE => hi.1 (hE i hiE)
  have h3 : (ordSet q).card + (privSet q).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => q i ≠ none)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have := U.hh
  omega

theorem routeOK_card_le (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    {p : A.Pre} {q : Word U.n} (hp : A.prefixIdx q = some p) :
    (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.RouteOK ρ p q ω).card ≤ A.compatCount ρ := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  rcases Finset.eq_empty_or_nonempty
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.RouteOK ρ p q ω) with he | ⟨ω0, hω0⟩
  · rw [he]; exact Nat.zero_le _
  have hq : (privSet q).card = U.h :=
    A.sCap_priv_card ρ hp hfp (Finset.mem_filter.mp hω0).2.1 (Finset.mem_filter.mp hω0).2.2
  let 𝒯 : Finset ((d : Fin (U.L+1)) → Finset (Fin U.n)) := Fintype.piFinset fun d =>
    if A.j ≤ d.val then (U.shell q d).powersetCard (ρ d + A.w d) else {∅}
  refine (sCap_biUnion_le _ q 𝒯 (fun t => Finset.univ.biUnion t)
    (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) ?_ ?_).trans_eq ?_
  · intro t ht
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
    have := Fintype.mem_piFinset.mp ht d
    split_ifs at this ⊢ with hd
    · exact (Finset.mem_powersetCard.mp this).2.le
    · rw [Finset.mem_singleton.mp this]; simp
  · intro ω hω
    obtain ⟨-, hE, hdesc, hres⟩ := (Finset.mem_filter.mp hω).2
    refine ⟨fun d => if A.j ≤ d.val then (U.shell q d).filter fun i => ω i ≠ none else ∅,
      ?_, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun d => ?_
      split_ifs with hd
      · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hres d hd⟩
      · exact Finset.mem_singleton_self _
    · intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hi
      cases hqi : q i with
      | some l => exact hdesc i l hqi
      | none =>
        by_cases hiE : i ∈ A.erased p
        · exact hE i hiE
        · obtain ⟨d, hd, hid⟩ := A.sCap_mem_shell hp hfp hqi hiE
          have := hi d
          simp only [hd, ite_true, Finset.mem_filter, not_and, not_not] at this
          exact this hid
    · intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
      obtain ⟨d, hd⟩ := hi
      split_ifs at hd
      · exact (Finset.mem_filter.mp hd).2
      · simp at hd
  · unfold compatCount
    congr 1
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun d _ => ?_
    split_ifs
    · rw [Finset.card_powersetCard, U.shell_card' hq hfp]
    · rfl

end UnitAct

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Greedy derandomization with a pessimistic estimator (generic)

Candidates `xs : List α` are decided one by one. A candidate is included iff that does not
raise the potential `phi`. The potential is the conditional expectation, under independent
inclusion with probability `π`, of
* one term per cover set `c`: the indicator that `c` stays uncovered, and
* one term per capped set `(a, t)`: `2^(X_a - t)`, where `X_a` counts included members of `a`.

`phi S (x :: rest) = (1-π)·phi S rest + π·phi (x :: S) rest`, so the greedy choice never
raises `phi`. If it starts below `1`, every cover set is hit and every cap holds
(`run_spec`). `complete` adds the first member of every cover set still missed. It is a
no-op when everything is already covered, and it makes the sample a cover for every input.

Everything here is computable: exact `ℚ` arithmetic, `List.countP`, `List.any`.
-/

namespace APSPResearch.Mix.Greedy

variable {α : Type*}

/-- The pessimistic estimator. `S`: included so far; `rest`: undecided. -/
def phi (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℚ :=
  (covers.map fun c => if S.any c then 0 else (1-π)^(rest.countP c)).sum +
  (caps.map fun a => 2^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2).sum

/-- The greedy pass. -/
def run (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    List α → List α → List α
  | S, [] => S
  | S, x :: rest =>
    if phi π covers caps (x :: S) rest ≤ phi π covers caps S rest then
      run π covers caps (x :: S) rest
    else run π covers caps S rest

/-- Cover completion: add the first candidate of every cover set that is still missed. -/
def complete (covers : List (α → Bool)) (xs S : List α) : List α :=
  covers.foldl (fun S c => if S.any c then S else
    match xs.find? c with
    | some x => x :: S
    | none => S) S







theorem complete_of_covered (covers : List (α → Bool)) (xs : List α) :
    ∀ S : List α, (∀ c ∈ covers, S.any c = true) → complete covers xs S = S := by
  unfold complete
  induction covers with
  | nil => intro S _; rfl
  | cons c cs ih =>
    intro S hS
    simp only [List.foldl_cons, hS c (List.mem_cons_self ..), ↓reduceIte]
    exact ih S fun c' hc' => hS c' (List.mem_cons_of_mem _ hc')


end APSPResearch.Mix.Greedy


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The deterministic sampler `UnitAct.smpOf`

Explicit and choice-free. Words are enumerated in base 5 (`allWords`, not `Finset.toList`).
For each prefix `p`:
* candidates: the shaped words of `p` (`cands`);
* cover sets: the eligible owners of every local incidence `(q, b)` of prefix `p`
  (`coverList`);
* caps: per key word `k`, the owners fitting `(k, canonKey)`, with threshold `tK`; per query
  `q` of prefix `p`, its routed owners, with threshold `tR` (`capList`);
* rate `π = 1/K`, `K = max 1 (elig / (4n+2))`.

The sample is greedy completion (`Greedy.complete`) of the greedy pessimistic-estimator pass
(`Greedy.run`).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- The five letters, in a fixed order. -/
def ltrs : List Ltr :=
  [none, some (false, false), some (false, true), some (true, false), some (true, true)]

theorem mem_ltrs (l : Ltr) : l ∈ ltrs := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]

theorem nodup_ltrs : ltrs.Nodup := by decide

/-- All words of length `n`, in base-5 order. -/
def allWords : (n : ℕ) → List (Word n)
  | 0 => [Fin.elim0]
  | n+1 => ltrs.flatMap fun l => (allWords n).map fun w => Fin.cons l w

theorem mem_allWords : ∀ {n : ℕ} (w : Word n), w ∈ allWords n
  | 0, w => by
    simp only [allWords, List.mem_singleton]
    funext i; exact i.elim0
  | n+1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨w 0, mem_ltrs _, Fin.tail w, mem_allWords _, Fin.cons_self_tail w⟩

theorem nodup_allWords : ∀ n : ℕ, (allWords n).Nodup
  | 0 => by simp [allWords]
  | n+1 => by
    simp only [allWords]
    rw [List.nodup_flatMap]
    refine ⟨fun l _ => (nodup_allWords n).map (fun a b h => Fin.cons_right_injective (α := fun _ => Ltr) l h), ?_⟩
    refine nodup_ltrs.pairwise_of_forall_ne fun l _ l' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w', -, hw'⟩ := List.mem_map.mp hx'
    have := congrFun hw' 0
    simp at this
    exact hne this.symm

theorem length_allWords : ∀ n : ℕ, (allWords n).length = 5 ^ n
  | 0 => rfl
  | n+1 => by
    simp only [allWords, List.length_flatMap, List.length_map, length_allWords n]
    simp [ltrs, pow_succ]; ring

/-- Counting along the enumeration is counting in the finite type. -/
theorem countP_allWords {n : ℕ} (P : Word n → Prop) [DecidablePred P] :
    (allWords n).countP (fun w => decide (P w)) = (Finset.univ.filter P).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_allWords n).filter _)]
  congr 1
  ext w
  simp [mem_allWords]

/-- Count of a finset-filter of a list, against `countP`. -/
theorem card_toFinset_filter_le {β : Type*} [DecidableEq β] (l : List β) (P : β → Prop)
    [DecidablePred P] : (l.toFinset.filter P).card ≤ l.countP (fun x => decide (P x)) := by
  rw [List.countP_eq_length_filter]
  calc (l.toFinset.filter P).card = (l.filter (fun x => decide (P x))).toFinset.card := by
        congr 1; ext x; simp
    _ ≤ _ := List.toFinset_card_le _

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Candidates of prefix `p`: the shaped words. -/
def cands (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List (Word U.n) :=
  (allWords U.n).filter fun ω => decide (A.ShapedW ρ p ω)

/-- Cover sets of prefix `p`: eligible owners of each incidence `(q, b)` of prefix `p`. -/
def coverList (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List (Word U.n → Bool) :=
  (allWords U.n).flatMap fun q => (allWords U.n).filterMap fun b =>
    if U.Inc ρ q b ∧ A.prefixIdx q = some p then
      some (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω))
    else none

/-- The erased counts of every key that fits a word. -/
def canonKey (ρ : Fin (U.L+1) → ℕ) : Fin (U.L+1) → Fin (U.n+1) :=
  fun d => if d.val < A.j then ⟨ρ d % (U.n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else 0

/-- Copy threshold: `⌊Λ (above + elig) / elig⌋ + 1`. -/
def tK (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  listFactor U * (A.aboveCount ρ + A.eligCount ρ) / A.eligCount ρ + 1

/-- Route threshold: `⌊Λ (compat + elig) / elig⌋ + 1`. -/
def tR (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  listFactor U * (A.compatCount ρ + A.eligCount ρ) / A.eligCount ρ + 1

/-- Capped sets of prefix `p`: copies of each key, routes of each query of prefix `p`. -/
def capList (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List ((Word U.n → Bool) × ℕ) :=
  (allWords U.n).map (fun k => (fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ)), A.tK ρ)) ++
  (allWords U.n).filterMap fun q =>
    if A.prefixIdx q = some p then some (fun ω => decide (A.RouteOK ρ p q ω), A.tR ρ) else none

/-- The rate denominator `K = max 1 (elig / (4n+2))`. -/
def rateK (ρ : Fin (U.L+1) → ℕ) : ℕ := max 1 (A.eligCount ρ / (4 * U.n + 2))

/-- The deterministic sample. -/
def smpOf (ρ : Fin (U.L+1) → ℕ) : A.Sample := fun p =>
  Greedy.complete (A.coverList ρ p) (A.cands ρ p)
    (Greedy.run (1 / (A.rateK ρ : ℚ)) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))

end UnitAct

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Numerical bounds for the start potential of the sampler

With `c = 4n+2` and `K = max 1 (e / c)`:
* `cover_bound`: `25^n (1 - 1/K)^e < 1/4` (at most `25^n` incidences, each with `≥ e` eligible
  candidates);
* `cap_bound`: `5^n (1 + 1/K)^X / 2^(⌊Λ (X+e)/e⌋ + 1) < 1/4` when `Λ ≥ 16n+8` (at most `5^n`
  capped sets, each with `≤ X` candidates);
* `listFactor_ge`: `Λ = (n+2)^(L+8) ≥ 16n+8`.

All three use crude estimates only: `2.7 < e < 2.72`, `1 + x ≤ exp x`.
-/

namespace APSPResearch.Mix.SampleBound

open Real

theorem exp_one_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem exp_one_lt : exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem exp_nat (k : ℕ) : exp (k : ℝ) = exp 1 ^ k := by
  rw [← Real.exp_nat_mul, mul_one]

theorem rateK_spec (n e : ℕ) (he : 1 ≤ e) :
    1 ≤ max 1 (e / (4*n+2)) ∧ e ≤ 2 * (4*n+2) * max 1 (e / (4*n+2)) := by
  refine ⟨le_max_left _ _, ?_⟩
  have h1 := Nat.lt_div_mul_add (a := e) (b := 4*n+2) (by omega)
  rcases Nat.eq_zero_or_pos (e / (4*n+2)) with h0 | hpos
  · have hm : max 1 (e / (4*n+2)) = 1 := by rw [h0]; rfl
    rw [h0] at h1; rw [hm]; omega
  · rw [max_eq_right hpos]; nlinarith

theorem cover_bound (n e : ℕ) (he : 1 ≤ e) :
    (25:ℝ)^n * (1 - 1/((max 1 (e / (4*n+2)) : ℕ) : ℝ))^e < 1/4 := by
  set K := max 1 (e / (4*n+2)) with hK
  rcases Nat.lt_or_ge (e / (4*n+2)) 2 with hsmall | hbig
  · have hK1 : K = 1 := by rw [hK]; omega
    rw [hK1]
    simp [zero_pow (by omega : e ≠ 0)]
  · have hKe : K = e / (4*n+2) := by rw [hK]; omega
    have hKe' : K * (4*n+2) ≤ e := by rw [hKe]; exact Nat.div_mul_le_self _ _
    have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hb0 : (0:ℝ) ≤ 1 - 1/K := by
      rw [sub_nonneg, div_le_one hKpos]; exact_mod_cast (show 1 ≤ K by omega)
    have hb1 : 1 - 1/(K:ℝ) ≤ 1 := by
      have : (0:ℝ) ≤ 1/K := by positivity
      linarith
    have hstep1 : (1 - 1/(K:ℝ))^e ≤ (1 - 1/(K:ℝ))^(K*(4*n+2)) :=
      pow_le_pow_of_le_one hb0 hb1 hKe'
    have hstep2 : (1 - 1/(K:ℝ))^(K*(4*n+2)) ≤ exp (-(4*n+2 : ℝ)) := by
      have hle : 1 - 1/(K:ℝ) ≤ exp (-(1/K)) := by
        have := Real.add_one_le_exp (-(1/(K:ℝ))); linarith
      calc (1 - 1/(K:ℝ))^(K*(4*n+2)) ≤ (exp (-(1/K)))^(K*(4*n+2)) :=
            pow_le_pow_left₀ hb0 hle _
        _ = exp (-(4*n+2 : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
    have h25 : (25:ℝ)^n ≤ exp (4*n) := by
      have h : (25:ℝ) ≤ exp 4 := by
        have := exp_nat 4
        push_cast at this
        rw [this]
        have := exp_one_gt
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) this.le 4]
      calc (25:ℝ)^n ≤ (exp 4)^n := pow_le_pow_left₀ (by norm_num) h _
        _ = exp (4*n) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : exp (-2 : ℝ) < 1/4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := exp_nat 2
      push_cast at this
      rw [this]
      have := exp_one_gt
      nlinarith
    calc (25:ℝ)^n * (1 - 1/(K:ℝ))^e ≤ exp (4*n) * exp (-(4*n+2 : ℝ)) :=
          mul_le_mul h25 (hstep1.trans hstep2) (pow_nonneg hb0 _) (Real.exp_pos _).le
      _ = exp (-2) := by rw [← Real.exp_add]; ring_nf
      _ < 1/4 := h2

theorem cap_bound (n e X Λ : ℕ) (he : 1 ≤ e) (hΛ : 16*n+8 ≤ Λ) :
    (5:ℝ)^n * (1 + 1/((max 1 (e / (4*n+2)) : ℕ) : ℝ))^X / 2^(Λ*(X+e)/e + 1) < 1/4 := by
  set K := max 1 (e / (4*n+2)) with hK
  obtain ⟨hK1, hKe⟩ := rateK_spec n e he
  rw [← hK] at hK1 hKe
  set t := Λ*(X+e)/e + 1 with ht
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hepos : (0:ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  -- (1 + 1/K)^X ≤ exp (X/K) ≤ exp (2(4n+2) X / e)
  have hA : (1 + 1/(K:ℝ))^X ≤ exp ((2*(4*n+2) : ℝ) * (X/e)) := by
    have h1 : 1 + 1/(K:ℝ) ≤ exp (1/K) := by
      have := Real.add_one_le_exp (1/(K:ℝ)); linarith
    have h2 : (1:ℝ)/K ≤ 2*(4*n+2)/e := by
      rw [div_le_div_iff₀ hKpos hepos]
      have : (e:ℝ) ≤ 2*(4*n+2)*K := by exact_mod_cast hKe
      linarith
    calc (1 + 1/(K:ℝ))^X ≤ (exp (1/K))^X := pow_le_pow_left₀ (by positivity) h1 _
      _ = exp (X * (1/K)) := by rw [← Real.exp_nat_mul]
      _ ≤ exp ((2*(4*n+2) : ℝ) * (X/e)) := by
        apply Real.exp_le_exp.mpr
        have hX : (0:ℝ) ≤ X := Nat.cast_nonneg _
        calc (X:ℝ) * (1/K) ≤ X * (2*(4*n+2)/e) := mul_le_mul_of_nonneg_left h2 hX
          _ = _ := by ring
  -- t ≥ Λ (X/e + 1)
  have hT : (Λ:ℝ) * (X/e + 1) ≤ t := by
    have h := Nat.lt_div_mul_add (a := Λ*(X+e)) (b := e) (by omega)
    have h' : ((Λ*(X+e) : ℕ) : ℝ) ≤ ((Λ*(X+e)/e : ℕ) : ℝ) * e + e := by
      exact_mod_cast h.le
    have : (Λ:ℝ) * (X/e + 1) = ((Λ*(X+e) : ℕ) : ℝ) / e := by
      push_cast; field_simp
    rw [this, div_le_iff₀ hepos, ht]
    push_cast at h' ⊢
    linarith
  -- 2^t ≥ exp (t/2)
  have hB : exp ((t:ℝ)/2) ≤ 2^t := by
    have h : exp (1/2 : ℝ) ≤ 2 := by
      have hsq : exp (1/2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [exp_one_lt, Real.exp_pos (1/2 : ℝ)]
    calc exp ((t:ℝ)/2) = (exp (1/2))^t := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 2^t := pow_le_pow_left₀ (Real.exp_pos _).le h _
  have h5 : (5:ℝ)^n ≤ exp (2*n) := by
    have h : (5:ℝ) ≤ exp 2 := by
      have := exp_nat 2
      push_cast at this
      rw [this]
      have := exp_one_gt
      nlinarith
    calc (5:ℝ)^n ≤ (exp 2)^n := pow_le_pow_left₀ (by norm_num) h _
      _ = exp (2*n) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : exp (-2 : ℝ) < 1/4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := exp_nat 2
    push_cast at this
    rw [this]
    have := exp_one_gt
    nlinarith
  have hx : (0:ℝ) ≤ X/e := by positivity
  have hΛr : (16*n+8 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hexp : 2*n + (2*(4*n+2) : ℝ) * (X/e) - t/2 ≤ -2 := by
    nlinarith
  have h2t : (0:ℝ) < 2^t := by positivity
  calc (5:ℝ)^n * (1 + 1/(K:ℝ))^X / 2^t ≤ exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) /
        exp ((t:ℝ)/2) := by
        rw [div_le_div_iff₀ h2t (Real.exp_pos _)]
        calc (5:ℝ)^n * (1 + 1/(K:ℝ))^X * exp ((t:ℝ)/2) ≤
            exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) * exp ((t:ℝ)/2) := by
              gcongr
          _ ≤ exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) * 2^t := by
              gcongr
    _ = exp (2*n + (2*(4*n+2) : ℝ) * (X/e) - t/2) := by
        rw [← Real.exp_add, ← Real.exp_sub]
    _ ≤ exp (-2) := Real.exp_le_exp.mpr hexp
    _ < 1/4 := h2

theorem listFactor_ge (n L : ℕ) : 16*n+8 ≤ (n+2)^(L+8) := by
  have h1 : (n+2)^3 ≤ (n+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (n+2)^3 = n^3+6*n^2+12*n+8 := by ring
  have h4 : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_self n
  have h2 : 16*n+8 ≤ (n+2)^3 := by rw [h3]; omega
  omega

end APSPResearch.Mix.SampleBound


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `unitSample_exists`: the deterministic sampler meets the spec

`UnitAct.smpOf_ok`: the explicit sampler `smpOf` covers, is
shaped, and meets both list bounds (the route bound only for queries of the prefix, as in the
corrected statement).
So the
greedy pass meets every cover and cap (`Greedy.run_spec`), and completion adds nothing.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitSpec

variable (U : UnitSpec)

/-- Truncations of catalog histories are catalog histories. -/
theorem trunc_mem : ∀ t, ∀ fp ∈ U.catalog t, ∀ j ≤ t, histTrunc t j fp ∈ U.catalog j := by
  intro t
  induction t with
  | zero =>
    intro fp hfp j hj
    obtain rfl : j = 0 := by omega
    have : histTrunc 0 0 fp = fp := by simp [histTrunc, histLevel]
    rw [this]; exact hfp
  | succ t ih =>
    intro fp hfp j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · have : histTrunc (t+1) (t+1) fp = fp := by simp [histTrunc, histLevel]
      rw [this]; exact hfp
    have hfp' := hfp
    simp only [catalog, buildNestedMaskCatalog, List.mem_flatMap, List.mem_map] at hfp'
    obtain ⟨parent, hpar, child, -, rfl⟩ := hfp'
    have htr : histTrunc (t+1) j (child, parent.1 :: parent.2) = histTrunc t j parent := by
      have e1 : t + 1 - j = (t - j) + 1 := by omega
      unfold histTrunc histLevel
      rw [if_neg (show j ≠ t+1 by omega), show t+1-1-j = t-j by omega, e1, List.drop_succ_cons]
      by_cases hjt : j = t
      · subst hjt; simp
      · rw [if_neg hjt, show t - j = (t-1-j)+1 by omega]; simp
    rw [htr]; exact ih parent hpar j (by omega)

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem prefixIdx_exists {q : Word U.n} {fp : Hist U.n} (hfp : U.fullPath q = some fp) :
    ∃ p, A.prefixIdx q = some p := by
  have hmem := U.trunc_mem U.L fp (U.fullPath_spec hfp).1 A.j A.hj
  unfold prefixIdx
  rw [hfp, Option.bind_some]
  cases h : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j fp) with
  | none => rw [List.finIdxOf?_eq_none_iff] at h; exact absurd hmem h
  | some p => exact ⟨p, rfl⟩

theorem eligCount_pos (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    1 ≤ A.eligCount ρ := by
  unfold eligCount
  apply Nat.mul_pos _ (by positivity)
  apply Finset.prod_pos
  intro d _
  split_ifs with hd
  · exact Nat.choose_pos (by have := hρ d hd; omega)
  · exact Nat.one_pos

theorem countP_cands (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (P : Word U.n → Prop)
    [DecidablePred P] :
    (A.cands ρ p).countP (fun ω => decide (P ω)) =
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ P ω).card := by
  unfold cands
  rw [List.countP_filter, ← countP_allWords]
  congr 1
  funext ω
  simp [and_comm]

theorem length_coverList_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.coverList ρ p).length ≤ 25 ^ U.n := by
  unfold coverList
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul ((allWords U.n).map fun q => ((allWords U.n).filterMap
      fun b => if U.Inc ρ q b ∧ A.prefixIdx q = some p then
        some (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) else none).length) (5^U.n) (by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact (List.length_filterMap_le _ _).trans (length_allWords _).le)
  simp only [List.length_map, length_allWords, smul_eq_mul] at this
  calc _ ≤ 5 ^ U.n * 5 ^ U.n := this
    _ = 25 ^ U.n := by rw [← mul_pow]; norm_num

theorem sum_map_le {β : Type*} (l : List β) (f : β → ℚ) (B : ℚ) (N : ℕ) (hB : 0 ≤ B)
    (hl : l.length ≤ N) (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ N * B := by
  have := List.sum_le_card_nsmul (l.map f) B (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx)
  rw [List.length_map, nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hB)

/-- The start potential is below `3/4`. -/
theorem phi0_lt (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) (p : A.Pre) :
    Greedy.phi (1 / (A.rateK ρ : ℚ)) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p) < 3/4 := by
  set K := A.rateK ρ with hKdef
  have hKdef' : K = max 1 (A.eligCount ρ / (4 * U.n + 2)) := rfl
  set π : ℚ := 1 / (K : ℚ) with hπ
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK1
  have hπ0 : 0 ≤ π := by positivity
  have hπ1 : π ≤ 1 := by rw [hπ, div_le_one (by linarith)]; exact hKq
  have he := A.eligCount_pos ρ hρ
  set e := A.eligCount ρ with hedef
  set Λ := listFactor U with hΛ
  have hΛ16 : 16 * U.n + 8 ≤ Λ := SampleBound.listFactor_ge U.n U.L
  -- cover part
  have hC : ((A.coverList ρ p).map fun c =>
      if ([] : List (Word U.n)).any c then (0:ℚ) else (1-π)^((A.cands ρ p).countP c)).sum ≤
      (25 ^ U.n : ℕ) * (1-π)^e := by
    apply sum_map_le _ _ _ _ (pow_nonneg (by linarith) _) (A.length_coverList_le ρ p)
    intro c hc
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    unfold coverList at hc
    obtain ⟨q, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hc
    split_ifs at hb with hib
    cases hb
    obtain ⟨hinc, hp⟩ := hib
    apply pow_le_pow_of_le_one (by linarith) (by linarith)
    rw [A.countP_cands ρ p (fun ω => A.Eligible p q (A.rawKey p b).1 ω)]
    refine (A.eligCount_le_card ρ hρ hinc hp).trans (le_of_eq ?_)
    congr 1
    apply Finset.filter_congr
    intro ω _
    exact ⟨fun h => ⟨A.eligible_shaped ρ hinc hp h, h⟩, fun h => h.2⟩
  -- key caps
  have hKc : (((allWords U.n).map (fun k => ((fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ))),
      A.tK ρ))).map fun a => (2:ℚ)^(([] : List (Word U.n)).countP a.1) *
        (1+π)^((A.cands ρ p).countP a.1) / 2^a.2).sum ≤
      (5 ^ U.n : ℕ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) := by
    apply sum_map_le _ _ _ _ (by positivity) (by simp [length_allWords])
    intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    simp only [List.countP_nil, pow_zero, one_mul]
    gcongr
    · linarith
    · rw [A.countP_cands ρ p (fun ω => A.KeyFits ρ p ω (k, A.canonKey ρ))]
      exact A.keyFits_card_le ρ hρ p _
  -- route caps
  have hRc : (((allWords U.n).filterMap fun q =>
      if A.prefixIdx q = some p then some ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ)
      else none).map fun a => (2:ℚ)^(([] : List (Word U.n)).countP a.1) *
        (1+π)^((A.cands ρ p).countP a.1) / 2^a.2).sum ≤
      (5 ^ U.n : ℕ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) := by
    apply sum_map_le _ _ _ _ (by positivity)
      ((List.length_filterMap_le _ _).trans (length_allWords _).le)
    intro a ha
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp ha
    split_ifs at hq with hp
    cases hq
    simp only [List.countP_nil, pow_zero, one_mul]
    gcongr
    · linarith
    · rw [A.countP_cands ρ p (fun ω => A.RouteOK ρ p q ω)]
      exact A.routeOK_card_le ρ hρ hp
  -- numeric bounds
  have nC : (((25 ^ U.n : ℕ) : ℚ) * (1-π)^e : ℚ) < 1/4 := by
    have h := SampleBound.cover_bound U.n e he
    rw [← hKdef'] at h
    have : ((((25 ^ U.n : ℕ) : ℚ) * (1-π)^e : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast; exact h
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  have nK : (((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) : ℚ) < 1/4 := by
    have h := SampleBound.cap_bound U.n e (A.aboveCount ρ) Λ he hΛ16
    rw [← hKdef'] at h
    have : ((((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast
      rw [← mul_div_assoc]
      unfold tK; rw [← hedef, ← hΛ, add_comm (A.aboveCount ρ) e]
      convert h using 4
      ring_nf
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  have nR : (((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) : ℚ) < 1/4 := by
    have h := SampleBound.cap_bound U.n e (A.compatCount ρ) Λ he hΛ16
    rw [← hKdef'] at h
    have : ((((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast
      rw [← mul_div_assoc]
      unfold tR; rw [← hedef, ← hΛ, add_comm (A.compatCount ρ) e]
      convert h using 4
      ring_nf
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  unfold Greedy.phi
  rw [show A.capList ρ p = _ ++ _ from rfl, List.map_append, List.sum_append]
  linarith

/-- Any sample of candidates that hits every cover set and meets every cap meets the corrected
spec. -/
theorem sampleOK_of (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) (S : A.Sample)
    (hcovS : ∀ p, ∀ c ∈ A.coverList ρ p, (S p).any c = true)
    (hcapS : ∀ p, ∀ a ∈ A.capList ρ p, (S p).countP a.1 < a.2)
    (hmemS : ∀ p ω, ω ∈ S p → ω ∈ A.cands ρ p) :
    A.Covers ρ S ∧ A.Shaped ρ S ∧
      (∀ p κ, (A.copyCount ρ S p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ S p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  have he := A.eligCount_pos ρ hρ
  have hepos : (0:ℝ) < A.eligCount ρ := by exact_mod_cast he
  -- a count below a threshold `⌊Λ (X + e)/e⌋ + 1` meets the real bound
  have hthr : ∀ (c X : ℕ), c < listFactor U * (X + A.eligCount ρ) / A.eligCount ρ + 1 →
      (c : ℝ) ≤ listFactor U * ((X : ℝ) / A.eligCount ρ + 1) := by
    intro c X hc
    have h1 : c ≤ listFactor U * (X + A.eligCount ρ) / A.eligCount ρ := by omega
    have h2 : (c : ℝ) ≤ ((listFactor U * (X + A.eligCount ρ) : ℕ) : ℝ) / A.eligCount ρ :=
      (Nat.cast_le.mpr h1).trans (Nat.cast_div_le)
    refine h2.trans (le_of_eq ?_)
    push_cast
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- cover
    intro q b hinc
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hinc.2.1
    obtain ⟨p, hp⟩ := A.prefixIdx_exists hfp
    refine ⟨p, hp, ?_⟩
    have hmem : (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) ∈ A.coverList ρ p := by
      unfold coverList
      refine List.mem_flatMap.mpr ⟨q, mem_allWords q, List.mem_filterMap.mpr
        ⟨b, mem_allWords b, ?_⟩⟩
      rw [if_pos ⟨hinc, hp⟩]
    have := hcovS p _ hmem
    obtain ⟨ω, hω, hel⟩ := List.any_eq_true.mp this
    exact ⟨ω, hω, of_decide_eq_true hel⟩
  · -- shape
    intro p ω hω
    have h := hmemS p ω hω
    unfold cands at h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · -- copies
    intro p κ
    by_cases hex : ∃ ω, A.KeyFits ρ p ω κ
    · obtain ⟨ω0, hω0⟩ := hex
      have h2 := congrArg Prod.snd (A.keyFits_eq hω0)
      have hκ : κ = (κ.1, A.canonKey ρ) := Prod.ext rfl (h2 : κ.2 = A.canonKey ρ)
      apply hthr
      have hcap : ((fun ω => decide (A.KeyFits ρ p ω (κ.1, A.canonKey ρ))), A.tK ρ) ∈
          A.capList ρ p :=
        List.mem_append_left _ (List.mem_map.mpr ⟨κ.1, mem_allWords _, rfl⟩)
      have hlt := hcapS p _ hcap
      unfold copyCount
      refine lt_of_le_of_lt ?_ hlt
      refine le_trans (Finset.card_le_card ?_) (card_toFinset_filter_le (S p)
        (fun ω => A.KeyFits ρ p ω (κ.1, A.canonKey ρ)))
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hκ ▸ hx.2⟩
    · have h0 : A.copyCount ρ S p κ = 0 := by
        unfold copyCount
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ω hω =>
          hex ⟨ω, by simp only [Finset.mem_filter] at hω; exact hω.2⟩)
      rw [h0, Nat.cast_zero]
      positivity
  · -- routes
    intro p q hp
    apply hthr
    have hcap : ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ) ∈ A.capList ρ p :=
      List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, mem_allWords _, by rw [if_pos hp]⟩)
    have hlt := hcapS p _ hcap
    refine lt_of_le_of_lt ?_ hlt
    refine le_trans ?_ (card_toFinset_filter_le (S p) (fun ω => A.RouteOK ρ p q ω))
    unfold routeCount
    refine Finset.card_le_card_of_injOn (fun ω => ω.1) ?_ ?_
    · intro ω hω
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hω
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨ω.2, hω⟩
    · intro ω _ ω' _ h
      exact Subtype.ext h


end UnitAct


end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Fixed-point greedy (generic): the potential in `ℕ` scaled by `2^b`

The same pessimistic estimator as `Greedy.phi`, with rate `π = 1/K`, but every term is
computed as an upward-rounded `b`-bit fixed-point number and saturated at `1`:
* uncovered cover term `(1-π)^u`: `covHat`, iterated `⌈v (K-1)/K⌉` from `2^b`;
* cap term `min 1 (2^X (1+π)^u / 2^t)`: `capHat`, from a float `(1+π)^u ≈ m·2^e/2^b` (`powF`:
  `⌈m (K+1)/K⌉`, halved upward when `≥ 2^(b+1)`), then shifted right by `t-X-e`, upward.

All operations are `ℕ` multiply, add, divide by `K` or by a power of two, and compare.

Proof (`runFix_spec`). The saturated exact potential `phiS` still has the convex step
inequality (`phiS_cons`; `min 1 ·` is concave). Each computed term is within `(4u+1)/2^b`
above its exact value (`covHat_bounds`, `capHat_bounds`). So each greedy step raises `phiS` by
at most `N (4ℓ+1)/2^b` (`N` = number of terms, `ℓ` = number of candidates). Since
`phiS ≤ phi`, `phi₀ + ℓ N (4ℓ+1)/2^b < 1` gives covers and caps as before.
-/

namespace APSPResearch.Mix.Greedy

/-! ## Fixed-point primitives -/

/-- `⌈v·a/d⌉`. -/
def mulUp (v a d : ℕ) : ℕ := (v * a + d - 1) / d

/-- `⌈v/2^k⌉`. -/
def shrUp (v k : ℕ) : ℕ := (v + 2^k - 1) / 2^k

theorem ceilDiv_bounds (x d : ℕ) (hd : 0 < d) :
    (x : ℚ) / d ≤ (((x + d - 1) / d : ℕ) : ℚ) ∧ (((x + d - 1) / d : ℕ) : ℚ) ≤ x / d + 1 := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have h1 := Nat.div_mul_le_self (x + d - 1) d
  have h2 := Nat.lt_div_mul_add (a := x + d - 1) hd
  constructor
  · rw [div_le_iff₀ hdq]
    have : x ≤ (x + d - 1) / d * d := by omega
    exact_mod_cast this
  · rw [← sub_le_iff_le_add, sub_eq_add_neg]
    have : (x + d - 1) / d * d ≤ x + d := by omega
    have hq : ((((x + d - 1) / d : ℕ) : ℚ)) * d ≤ x + d := by exact_mod_cast this
    have : ((((x + d - 1) / d : ℕ) : ℚ)) ≤ (x + d) / d := by rw [le_div_iff₀ hdq]; exact hq
    rw [add_div, div_self hdq.ne'] at this
    linarith

theorem mulUp_bounds (v a d : ℕ) (hd : 0 < d) :
    (v : ℚ) * a / d ≤ mulUp v a d ∧ (mulUp v a d : ℚ) ≤ v * a / d + 1 := by
  have := ceilDiv_bounds (v * a) d hd
  push_cast at this
  exact this

theorem shrUp_bounds (v k : ℕ) :
    (v : ℚ) / 2^k ≤ shrUp v k ∧ (shrUp v k : ℚ) ≤ v / 2^k + 1 := by
  have := ceilDiv_bounds v (2^k) (by positivity)
  push_cast at this
  exact this

/-- `(1+ε)^m ≤ 1 + 2mε` when `2mε ≤ 1`. -/
theorem one_add_pow_le (ε : ℚ) (hε : 0 ≤ ε) :
    ∀ m : ℕ, 2 * m * ε ≤ 1 → (1 + ε)^m ≤ 1 + 2 * m * ε := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    have h := ih (by nlinarith)
    rw [pow_succ]
    calc (1 + ε)^m * (1 + ε) ≤ (1 + 2 * m * ε) * (1 + ε) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ _ := by nlinarith

/-! ## Cover terms -/

/-- `(1-1/K)^u` in fixed point, rounded up. -/
def covHat (K b u : ℕ) : ℕ := (fun v => mulUp v (K-1) K)^[u] (2^b)

theorem covHat_bounds (K b : ℕ) (hK : 1 ≤ K) : ∀ u : ℕ,
    (2:ℚ)^b * (1 - 1/K)^u ≤ covHat K b u ∧ (covHat K b u : ℚ) ≤ 2^b * (1 - 1/K)^u + u := by
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK
  have hr0 : (0:ℚ) ≤ 1 - 1/K := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hKq
  have hr1 : (1:ℚ) - 1/K ≤ 1 := by have : (0:ℚ) ≤ 1/K := by positivity
                                   linarith
  have hcast : ((K - 1 : ℕ) : ℚ) / K = 1 - 1/K := by
    rw [Nat.cast_sub hK, Nat.cast_one]; field_simp
  intro u
  induction u with
  | zero => simp [covHat]
  | succ u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : covHat K b (u+1) = mulUp (covHat K b u) (K-1) K := by
      simp only [covHat, Function.iterate_succ_apply']
    rw [hstep]
    obtain ⟨m1, m2⟩ := mulUp_bounds (covHat K b u) (K-1) K (by omega)
    rw [mul_div_assoc, hcast] at m1 m2
    constructor
    · calc (2:ℚ)^b * (1 - 1/K)^(u+1) = (2^b * (1 - 1/K)^u) * (1 - 1/K) := by ring
        _ ≤ covHat K b u * (1 - 1/K) := mul_le_mul_of_nonneg_right ih1 hr0
        _ ≤ _ := m1
    · calc (mulUp (covHat K b u) (K-1) K : ℚ) ≤ covHat K b u * (1 - 1/K) + 1 := m2
        _ ≤ (2^b * (1 - 1/K)^u + u) * (1 - 1/K) + 1 :=
          by gcongr
        _ = 2^b * (1 - 1/K)^(u+1) + u * (1 - 1/K) + 1 := by ring
        _ ≤ _ := by
          have hu : (0:ℚ) ≤ u := Nat.cast_nonneg _
          have : (u:ℚ) * (1 - 1/K) ≤ u := by nlinarith
          push_cast
          linarith

/-! ## Cap terms -/

/-- `(1+1/K)^u` as a float `m·2^e/2^b` with `m ≥ 2^b`, rounded up. -/
def powF (K b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2^b, 0)
  | u+1 =>
    let me := powF K b u
    let m' := mulUp me.1 (K+1) K
    if 2^(b+1) ≤ m' then (shrUp m' 1, me.2 + 1) else (m', me.2)

theorem powF_spec (K b : ℕ) (hK : 1 ≤ K) : ∀ u : ℕ,
    2^b ≤ (powF K b u).1 ∧
    (2:ℚ)^b * (1 + 1/K)^u ≤ (powF K b u).1 * 2^(powF K b u).2 ∧
    ((powF K b u).1 : ℚ) * 2^(powF K b u).2 ≤ 2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u) := by
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK
  have hq1 : (1:ℚ) ≤ 1 + 1/K := by have : (0:ℚ) ≤ 1/K := by positivity
                                   linarith
  have hcast : ((K + 1 : ℕ) : ℚ) / K = 1 + 1/K := by
    push_cast; field_simp
  have hε : (0:ℚ) ≤ 1/2^b := by positivity
  intro u
  induction u with
  | zero => simp [powF]
  | succ u ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    set m := (powF K b u).1
    set e := (powF K b u).2
    set m' := mulUp m (K+1) K with hm'
    obtain ⟨m1, m2⟩ := mulUp_bounds m (K+1) K (by omega)
    rw [mul_div_assoc, hcast] at m1 m2
    have hm0 : (2:ℚ)^b ≤ m := by exact_mod_cast ih0
    have hb0 : (0:ℚ) < 2^b := by positivity
    -- one rounding costs a factor `1 + 2^-b` on anything `≥ 2^b`
    have hround : ∀ y : ℚ, 2^b ≤ y → y + 1 ≤ y * (1 + 1/2^b) := by
      intro y hy
      have : 1 ≤ y * (1/2^b) := by rw [mul_one_div, le_div_iff₀ hb0]; linarith
      nlinarith
    have hmq : (2:ℚ)^b ≤ m * (1 + 1/K) := by nlinarith
    have hm'up : (m' : ℚ) ≤ m * (1 + 1/K) * (1 + 1/2^b) := (m2.trans (hround _ hmq))
    have hsucc : powF K b (u+1) =
        if 2^(b+1) ≤ m' then (shrUp m' 1, e + 1) else (m', e) := rfl
    rw [hsucc]
    have hpow : (1 + 1/(2:ℚ)^b)^(2*(u+1)) = (1 + 1/2^b)^(2*u) * (1 + 1/2^b)^2 := by
      rw [← pow_add]; ring_nf
    split_ifs with hbig
    · obtain ⟨s1, s2⟩ := shrUp_bounds m' 1
      have hbigq : (2:ℚ)^(b+1) ≤ m' := by exact_mod_cast hbig
      refine ⟨?_, ?_, ?_⟩
      · have : (2:ℚ)^b ≤ shrUp m' 1 := by
          refine le_trans ?_ s1; rw [pow_succ] at hbigq; rw [le_div_iff₀ (by norm_num)]
          simpa using hbigq
        exact_mod_cast this
      · calc (2:ℚ)^b * (1 + 1/K)^(u+1) = (2^b * (1 + 1/K)^u) * (1 + 1/K) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) := mul_le_mul_of_nonneg_right ih1 (by linarith)
          _ = (m * (1 + 1/K)) * 2^e := by ring
          _ ≤ m' * 2^e := mul_le_mul_of_nonneg_right m1 (by positivity)
          _ = (m' / 2^1) * 2^(e+1) := by rw [pow_succ]; ring
          _ ≤ (shrUp m' 1 : ℚ) * 2^(e+1) := mul_le_mul_of_nonneg_right s1 (by positivity)
      · have hh : (2:ℚ)^b ≤ m' / 2^1 := by
          rw [le_div_iff₀ (by norm_num)]; rw [pow_succ] at hbigq; simpa using hbigq
        have hs : (shrUp m' 1 : ℚ) ≤ (m' / 2^1) * (1 + 1/2^b) := s2.trans (hround _ hh)
        calc (shrUp m' 1 : ℚ) * 2^(e+1) ≤ (m' / 2^1) * (1 + 1/2^b) * 2^(e+1) :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = m' * 2^e * (1 + 1/2^b) := by rw [pow_succ]; ring
          _ ≤ m * (1 + 1/K) * (1 + 1/2^b) * 2^e * (1 + 1/2^b) := by gcongr
          _ = (m * 2^e) * (1 + 1/K) * (1 + 1/2^b)^2 := by ring
          _ ≤ (2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u)) * (1 + 1/K) * (1 + 1/2^b)^2 := by gcongr
          _ = _ := by rw [hpow]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have : (2:ℚ)^b ≤ m' := hmq.trans m1
        exact_mod_cast this
      · calc (2:ℚ)^b * (1 + 1/K)^(u+1) = (2^b * (1 + 1/K)^u) * (1 + 1/K) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) := mul_le_mul_of_nonneg_right ih1 (by linarith)
          _ = (m * (1 + 1/K)) * 2^e := by ring
          _ ≤ m' * 2^e := mul_le_mul_of_nonneg_right m1 (by positivity)
      · have h1 : (1:ℚ) ≤ (1 + 1/2^b) := by linarith
        calc (m' : ℚ) * 2^e ≤ m * (1 + 1/K) * (1 + 1/2^b) * 2^e := by gcongr
          _ = (m * 2^e) * (1 + 1/K) * (1 + 1/2^b) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) * (1 + 1/2^b)^2 := by
              gcongr; nlinarith
          _ ≤ (2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u)) * (1 + 1/K) * (1 + 1/2^b)^2 := by gcongr
          _ = _ := by rw [hpow]; ring

/-- `min 1 (2^X (1+1/K)^u / 2^t)` in fixed point, rounded up. -/
def capHat (K b X u t : ℕ) : ℕ :=
  if t ≤ X + (powF K b u).2 then 2^b
  else min (2^b) (shrUp (powF K b u).1 (t - (X + (powF K b u).2)))

theorem capHat_bounds (K b X u t : ℕ) (hK : 1 ≤ K) (hu : 4 * u ≤ 2^b) :
    let T : ℚ := 2^X * (1 + 1/K)^u / 2^t
    min 1 T ≤ (capHat K b X u t : ℚ) / 2^b ∧
      (capHat K b X u t : ℚ) / 2^b ≤ min 1 T + (4*u+1) / 2^b := by
  intro T
  obtain ⟨h0, h1, h2⟩ := powF_spec K b hK u
  set m := (powF K b u).1
  set e := (powF K b u).2
  have hb0 : (0:ℚ) < 2^b := by positivity
  have hε : (0:ℚ) ≤ 1/2^b := by positivity
  have hpowε : (1 + 1/(2:ℚ)^b)^(2*u) ≤ 1 + 4*u/2^b := by
    have := one_add_pow_le (1/2^b) hε (2*u) (by
      push_cast; rw [show (2:ℚ) * (2 * u) * (1/2^b) = 4*u/2^b by ring, div_le_one hb0]
      exact_mod_cast hu)
    push_cast at this
    calc _ ≤ 1 + 2 * (2 * (u:ℚ)) * (1/2^b) := this
      _ = _ := by ring
  have hm0 : (2:ℚ)^b ≤ m := by exact_mod_cast h0
  have hq : (0:ℚ) < (1 + 1/K)^u := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hmin : min 1 T ≤ 1 := min_le_left _ _
  have hu0 : (0:ℚ) ≤ 4*u/2^b := by positivity
  unfold capHat
  split_ifs with hte
  · -- saturated: the true value is at least `1/(1+ε)^(2u)`
    push_cast
    rw [div_self hb0.ne']
    refine ⟨hmin, ?_⟩
    by_cases hT1 : 1 ≤ T
    · rw [min_eq_left hT1]; have : (0:ℚ) ≤ (4*u+1)/2^b := by positivity
      linarith
    · push Not at hT1
      rw [min_eq_right hT1.le]
      -- T ≥ 2^(X+e-t) / (1+ε)^(2u) ≥ 1 - 4u/2^b
      have hTlow : 1 ≤ T * (1 + 1/2^b)^(2*u) := by
        have hme : (2:ℚ)^b * 2^e ≤ 2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u) :=
          le_trans (mul_le_mul_of_nonneg_right hm0 (by positivity)) h2
        have he : (2:ℚ)^e ≤ (1 + 1/K)^u * (1 + 1/2^b)^(2*u) := by
          exact le_of_mul_le_mul_left (by linarith [hme] : (2:ℚ)^b * 2^e ≤
            2^b * ((1 + 1/K)^u * (1 + 1/2^b)^(2*u))) hb0
        have hXt : (2:ℚ)^t ≤ 2^X * 2^e := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h2t : (0:ℚ) < 2^t := by positivity
        calc (1:ℚ) = 2^t / 2^t := (div_self h2t.ne').symm
          _ ≤ 2^X * 2^e / 2^t := by gcongr
          _ ≤ 2^X * ((1 + 1/K)^u * (1 + 1/2^b)^(2*u)) / 2^t := by gcongr
          _ = T * (1 + 1/2^b)^(2*u) := by simp only [T]; ring
      have : 1 ≤ T * (1 + 4*u/2^b) := hTlow.trans (mul_le_mul_of_nonneg_left hpowε hT0)
      have : T * (4*u/2^b) ≤ 4*u/2^b := by nlinarith
      rw [add_div]
      have : (0:ℚ) ≤ 1/2^b := hε
      nlinarith
  · push Not at hte
    set k := t - (X + e)
    obtain ⟨s1, s2⟩ := shrUp_bounds m k
    have hk : t = X + e + k := by omega
    have hT : T * 2^b = 2^b * (1 + 1/K)^u / (2^e * 2^k) := by
      simp only [T]; rw [hk, pow_add, pow_add]; field_simp
    have h2k : (0:ℚ) < 2^k := by positivity
    have h2e : (0:ℚ) < 2^e := by positivity
    -- `T·2^b ≤ m/2^k ≤ T·2^b (1+ε)^(2u)`
    have hlow : T * 2^b ≤ m / 2^k := by
      rw [hT, div_le_div_iff₀ (by positivity) h2k]
      nlinarith
    have hup : (m : ℚ) / 2^k ≤ T * 2^b * (1 + 1/2^b)^(2*u) := by
      rw [hT, div_mul_eq_mul_div, div_le_div_iff₀ h2k (by positivity)]
      nlinarith
    have hval : ((min (2^b) (shrUp m k) : ℕ) : ℚ) / 2^b = min 1 ((shrUp m k : ℚ) / 2^b) := by
      push_cast
      rw [← min_div_div_right hb0.le, div_self hb0.ne']
    rw [hval]
    have hs1 : T ≤ (shrUp m k : ℚ) / 2^b := by
      rw [le_div_iff₀ hb0]; exact hlow.trans s1
    have hs2 : (shrUp m k : ℚ) / 2^b ≤ T + T * (4*u/2^b) + 1/2^b := by
      rw [div_le_iff₀ hb0]
      have : (shrUp m k : ℚ) ≤ T * 2^b * (1 + 4*u/2^b) + 1 :=
        s2.trans (by gcongr; exact hup.trans (mul_le_mul_of_nonneg_left hpowε (by positivity)))
      have e1 : (T + T * (4*u/2^b) + 1/2^b) * 2^b = T * 2^b * (1 + 4*u/2^b) + 1 := by
        field_simp
      rw [e1]; exact this
    refine ⟨min_le_min_left _ hs1, ?_⟩
    by_cases hT1 : 1 ≤ T
    · rw [min_eq_left hT1]
      have : (0:ℚ) ≤ (4*u+1)/2^b := by positivity
      linarith [min_le_left 1 ((shrUp m k : ℚ) / 2^b)]
    · push Not at hT1
      rw [min_eq_right hT1.le]
      have : T * (4*u/2^b) ≤ 4*u/2^b := by nlinarith
      have e2 : (4*(u:ℚ)+1)/2^b = 4*u/2^b + 1/2^b := by ring
      rw [e2]
      linarith [min_le_right 1 ((shrUp m k : ℚ) / 2^b)]

end APSPResearch.Mix.Greedy

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Fixed-point greedy pass (generic)

`runFix K b` decides candidates by the computed potential `phiHat` (`ℕ`, scale `2^b`). The
exact saturated potential `phiS` is a supermartingale (`phiS_cons`), `phiHat` is within
`N (4ℓ+1)` units above it (`phiHat_bounds`), and `phiS ≤ phi`. So `runFix_spec` holds:
if `phi₀ + ℓ N (4ℓ+1)/2^b < 1`, every cover set is hit and every cap holds.
-/

namespace APSPResearch.Mix.Greedy

variable {α : Type*}

/-- The exact saturated potential, rate `1/K`. -/
def phiS (K : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℚ :=
  (covers.map fun c => if S.any c then 0 else (1 - 1/(K:ℚ))^(rest.countP c)).sum +
  (caps.map fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1 + 1/(K:ℚ))^(rest.countP a.1) / 2^a.2)).sum

/-- The computed potential, in units of `2^-b`. -/
def phiHat (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℕ :=
  (covers.map fun c => if S.any c then 0 else covHat K b (rest.countP c)).sum +
  (caps.map fun a => capHat K b (S.countP a.1) (rest.countP a.1) a.2).sum

/-- The fixed-point greedy pass. -/
def runFix (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    List α → List α → List α
  | S, [] => S
  | S, x :: rest =>
    if phiHat K b covers caps (x :: S) rest ≤ phiHat K b covers caps S rest then
      runFix K b covers caps (x :: S) rest
    else runFix K b covers caps S rest

theorem sum_map_div {β : Type*} (l : List β) (f : β → ℚ) (c : ℚ) :
    (l.map f).sum / c = (l.map fun x => f x / c).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [add_div, ih]

theorem sum_bounds {β : Type*} (l : List β) (f g : β → ℚ) (δ : ℚ)
    (h : ∀ x ∈ l, f x ≤ g x ∧ g x ≤ f x + δ) :
    (l.map f).sum ≤ (l.map g).sum ∧ (l.map g).sum ≤ (l.map f).sum + l.length * δ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h x (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith

theorem phiHat_bounds (K b : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (hb : 4 * rest.length ≤ 2^b) :
    phiS K covers caps S rest ≤ (phiHat K b covers caps S rest : ℚ) / 2^b ∧
      (phiHat K b covers caps S rest : ℚ) / 2^b ≤ phiS K covers caps S rest +
        (covers.length + caps.length) * ((4 * rest.length + 1) / 2^b) := by
  have hb0 : (0:ℚ) < 2^b := by positivity
  have hδ : (0:ℚ) ≤ (4 * rest.length + 1) / 2^b := by positivity
  unfold phiHat phiS
  push_cast [Nat.cast_list_sum, List.map_map]
  rw [add_div, sum_map_div, sum_map_div]
  obtain ⟨c1, c2⟩ := sum_bounds covers
    (fun c => if S.any c then 0 else (1 - 1/(K:ℚ))^(rest.countP c))
    (fun c => (((fun c => ((if S.any c then 0 else covHat K b (rest.countP c) : ℕ) : ℚ)) c) / 2^b))
    ((4 * rest.length + 1) / 2^b) (by
      intro c _
      dsimp only
      split_ifs
      · simp [hδ]
      · obtain ⟨l1, l2⟩ := covHat_bounds K b hK (rest.countP c)
        have hu : ((rest.countP c : ℕ) : ℚ) ≤ rest.length := by
          exact_mod_cast List.countP_le_length
        constructor
        · rw [le_div_iff₀ hb0]; linarith
        · rw [div_le_iff₀ hb0]
          have : ((rest.countP c : ℕ) : ℚ) ≤ (4 * rest.length + 1) / 2^b * 2^b := by
            rw [div_mul_cancel₀ _ hb0.ne']; linarith
          nlinarith)
  obtain ⟨k1, k2⟩ := sum_bounds caps
    (fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1 + 1/(K:ℚ))^(rest.countP a.1) / 2^a.2))
    (fun a => (((fun a => ((capHat K b (S.countP a.1) (rest.countP a.1) a.2 : ℕ) : ℚ)) a) / 2^b))
    ((4 * rest.length + 1) / 2^b) (by
      intro a _
      dsimp only
      have hu : rest.countP a.1 ≤ rest.length := List.countP_le_length
      obtain ⟨l1, l2⟩ := capHat_bounds K b (S.countP a.1) (rest.countP a.1) a.2 hK (by omega)
      refine ⟨l1, l2.trans ?_⟩
      gcongr)
  simp only [Function.comp_def] at c1 c2 k1 k2 ⊢
  push_cast at c1 c2 k1 k2 ⊢
  constructor
  · linarith
  · nlinarith

theorem phiS_cons (K : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S : List α) (x : α) (rest : List α) :
    (1 - 1/(K:ℚ)) * phiS K covers caps S rest + (1/(K:ℚ)) * phiS K covers caps (x :: S) rest ≤
      phiS K covers caps S (x :: rest) := by
  set π : ℚ := 1/(K:ℚ) with hπ
  have hπ0 : 0 ≤ π := by positivity
  have hπ1 : π ≤ 1 := by
    rw [hπ, div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  unfold phiS
  rw [← hπ]
  have hc : ∀ c : α → Bool,
      (1-π) * (if S.any c then 0 else (1-π)^(rest.countP c)) +
          π * (if (x :: S).any c then 0 else (1-π)^(rest.countP c)) ≤
        (if S.any c then 0 else (1-π)^((x :: rest).countP c)) := by
    intro c
    by_cases hS : S.any c = true
    · have : (x :: S).any c = true := by simp [List.any_cons, hS]
      simp [hS, this]
    · simp only [Bool.not_eq_true] at hS
      by_cases hx : c x = true
      · have : (x :: S).any c = true := by simp [List.any_cons, hx]
        simp [hS, this, List.countP_cons_of_pos hx, pow_succ]
        nlinarith [pow_nonneg (by linarith : (0:ℚ) ≤ 1 - π) (rest.countP c)]
      · simp only [Bool.not_eq_true] at hx
        have hx' : ¬ c x = true := by rw [hx]; simp
        have : (x :: S).any c = false := by simp [List.any_cons, hx, hS]
        simp only [hS, this, List.countP_cons_of_neg hx', Bool.false_eq_true, ↓reduceIte]
        nlinarith
  have hk : ∀ a : (α → Bool) × ℕ,
      (1-π) * min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) +
          π * min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) ≤
        min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^((x :: rest).countP a.1) / 2^a.2) := by
    intro a
    set A : ℚ := (2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2 with hA
    by_cases hx : a.1 x = true
    · rw [List.countP_cons_of_pos hx, List.countP_cons_of_pos hx]
      have e1 : (2:ℚ)^(S.countP a.1 + 1) * (1+π)^(rest.countP a.1) / 2^a.2 = 2 * A := by
        rw [hA, pow_succ]; ring
      have e2 : (2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1 + 1) / 2^a.2 =
          (1-π) * A + π * (2 * A) := by rw [hA, pow_succ]; ring
      rw [e1, e2]
      apply le_min
      · nlinarith [min_le_left (1:ℚ) A, min_le_left (1:ℚ) (2*A)]
      · nlinarith [min_le_right (1:ℚ) A, min_le_right (1:ℚ) (2*A)]
    · rw [List.countP_cons_of_neg hx, List.countP_cons_of_neg hx, ← hA]
      ring_nf; rfl
  calc (1-π) * ((covers.map fun c => if S.any c then 0 else (1-π)^(rest.countP c)).sum +
        (caps.map fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2)).sum) +
      π * ((covers.map fun c => if (x :: S).any c then 0 else (1-π)^(rest.countP c)).sum +
        (caps.map fun a => min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2)).sum)
      = (covers.map fun c => (1-π) * (if S.any c then 0 else (1-π)^(rest.countP c)) +
          π * (if (x :: S).any c then 0 else (1-π)^(rest.countP c))).sum +
        (caps.map fun a => (1-π) * min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2) + π * min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2)).sum := by
        simp only [List.sum_map_add, List.sum_map_mul_left]; ring
    _ ≤ _ := add_le_add (List.sum_le_sum fun c _ => hc c) (List.sum_le_sum fun a _ => hk a)

theorem phiS_le_phi (K : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) :
    phiS K covers caps S rest ≤ phi (1/(K:ℚ)) covers caps S rest := by
  unfold phiS phi
  exact add_le_add le_rfl (List.sum_le_sum fun a _ => min_le_right _ _)

theorem runFix_phiS (K b : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α), 4 * rest.length ≤ 2^b →
      phiS K covers caps (runFix K b covers caps S rest) [] ≤ phiS K covers caps S rest +
        rest.length * ((covers.length + caps.length) * ((4 * rest.length + 1) / 2^b)) := by
  set N : ℚ := covers.length + caps.length
  have hN : 0 ≤ N := by positivity
  intro rest
  induction rest with
  | nil => intro S _; simp [runFix]
  | cons x rest ih =>
    intro S hb
    simp only [List.length_cons] at hb ⊢
    have hb' : 4 * rest.length ≤ 2^b := by omega
    set D : ℚ := N * ((4 * rest.length + 1) / 2^b) with hD
    have hD' : D ≤ N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b) := by
      rw [hD]; gcongr; push_cast; linarith
    have hD0 : 0 ≤ D := by positivity
    obtain ⟨ex1, ex2⟩ := phiHat_bounds K b hK covers caps S rest hb'
    obtain ⟨in1, in2⟩ := phiHat_bounds K b hK covers caps (x :: S) rest hb'
    have hcons := phiS_cons K hK covers caps S x rest
    have hπ0 : (0:ℚ) ≤ 1/K := by positivity
    have hπ1 : (1:ℚ)/K ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
    -- the cheaper exact option is at most the current potential
    have hmin : min (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest) ≤
        phiS K covers caps S (x :: rest) := by
      refine le_trans ?_ hcons
      nlinarith [min_le_left (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest),
        min_le_right (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)]
    simp only [runFix]
    have hlen : ((rest.length + 1 : ℕ) : ℚ) = rest.length + 1 := by push_cast; ring
    split_ifs with hle
    · have hleq : (phiHat K b covers caps (x :: S) rest : ℚ) / 2^b ≤
          (phiHat K b covers caps S rest : ℚ) / 2^b := by
        gcongr
      have hstep : phiS K covers caps (x :: S) rest ≤ phiS K covers caps S (x :: rest) + D := by
        rcases min_choice (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)
          with h | h <;> rw [h] at hmin <;> linarith
      have := ih (x :: S) hb'
      have hrest : (rest.length : ℚ) * D ≤ rest.length *
          (N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b)) := by gcongr
      push_cast at hrest hD' ⊢
      nlinarith
    · push Not at hle
      have hleq : (phiHat K b covers caps S rest : ℚ) / 2^b ≤
          (phiHat K b covers caps (x :: S) rest : ℚ) / 2^b := by
        gcongr
      have hstep : phiS K covers caps S rest ≤ phiS K covers caps S (x :: rest) + D := by
        rcases min_choice (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)
          with h | h <;> rw [h] at hmin <;> linarith
      have := ih S hb'
      have hrest : (rest.length : ℚ) * D ≤ rest.length *
          (N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b)) := by gcongr
      push_cast at hrest hD' ⊢
      nlinarith

theorem phiS_lt_one {K : ℕ} (hK : 1 ≤ K) {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {R : List α} (h : phiS K covers caps R [] < 1) :
    (∀ c ∈ covers, R.any c = true) ∧ (∀ a ∈ caps, R.countP a.1 < a.2) := by
  unfold phiS at h
  simp only [List.countP_nil, pow_zero, mul_one] at h
  have hA : 0 ≤ (covers.map fun c => if R.any c then (0:ℚ) else 1).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    split_ifs <;> norm_num
  have hB : 0 ≤ (caps.map fun a => min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2)).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    positivity
  constructor
  · intro c hc
    by_contra hne
    have hle := List.single_le_sum (l := covers.map fun c =>
        if R.any c then (0:ℚ) else 1) (by
      intro y hy
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
      split_ifs <;> norm_num) _ (List.mem_map_of_mem hc)
    simp only [hne, ↓reduceIte] at hle
    linarith
  · intro a ha
    have hle := List.single_le_sum (l := caps.map fun a =>
        min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2)) (by
      intro y hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
      positivity) _ (List.mem_map_of_mem ha)
    have hlt : min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2) < 1 := by linarith
    have hlt' : (2:ℚ)^(R.countP a.1) / 2^a.2 < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hlt; linarith
    rw [div_lt_one (by positivity)] at hlt'
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp hlt'

theorem runFix_mem (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α) (x : α), x ∈ runFix K b covers caps S rest → x ∈ S ∨ x ∈ rest := by
  intro rest
  induction rest with
  | nil => intro S x hx; exact Or.inl hx
  | cons y rest ih =>
    intro S x hx
    simp only [runFix] at hx
    split_ifs at hx
    · rcases ih _ _ hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases ih _ _ hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The fixed-point pass meets every cover set and cap if the exact start potential plus the
accumulated rounding slack is below `1`. -/
theorem runFix_spec {K b : ℕ} (hK : 1 ≤ K) {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {xs : List α} (hb : 4 * xs.length ≤ 2^b)
    (h : phi (1/(K:ℚ)) covers caps [] xs +
      xs.length * ((covers.length + caps.length) * ((4 * xs.length + 1) / 2^b)) < 1) :
    (∀ c ∈ covers, (runFix K b covers caps [] xs).any c = true) ∧
      (∀ a ∈ caps, (runFix K b covers caps [] xs).countP a.1 < a.2) :=
  phiS_lt_one hK (lt_of_le_of_lt ((runFix_phiS K b hK covers caps xs [] hb).trans
    (by linarith [phiS_le_phi K hK covers caps [] xs])) h)

end APSPResearch.Mix.Greedy


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The fixed-point sampler `UnitAct.smpFix`

Same candidates, cover sets, caps and rate `1/K` as `smpOf`. The greedy decisions use the
`ℕ` fixed-point potential `Greedy.phiHat` with `b = fixBits U = 10n+6` bits, and the same
cover-completion pass follows.

* `smpFix_ok`: the corrected spec, the same conclusion as `smpOf_ok`. The exact start
  potential is `< 3/4` (`phi0_lt`), and the rounding slack `ℓ·N·(4ℓ+1)/2^b` is `< 1/4`
  (`fix_slack_lt`, `ℓ ≤ 5^n` candidates, `N ≤ 3·25^n` terms).
* `smpFix_correct_of`: Covers and Shaped for every profile, as long as each incidence has an
  eligible word. This needs no rate or precision fact; completion guarantees it.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- The fixed-point precision `b = 10n + 6`. -/
def fixBits (U : UnitSpec) : ℕ := 10 * U.n + 6

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- The fixed-point deterministic sample. -/
def smpFix (ρ : Fin (U.L+1) → ℕ) : A.Sample := fun p =>
  Greedy.complete (A.coverList ρ p) (A.cands ρ p)
    (Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))

theorem length_cands_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : (A.cands ρ p).length ≤ 5 ^ U.n :=
  (List.length_filter_le _ _).trans (length_allWords _).le

theorem length_capList_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.capList ρ p).length ≤ 2 * 5 ^ U.n := by
  unfold capList
  rw [List.length_append, List.length_map, length_allWords]
  have := (List.length_filterMap_le (fun q => if A.prefixIdx q = some p then
    some ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ) else none) (allWords U.n)).trans
    (length_allWords U.n).le
  omega

theorem fix_bits_ge (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    4 * (A.cands ρ p).length ≤ 2 ^ fixBits U := by
  have h1 := A.length_cands_le ρ p
  have h2 : 5 ^ U.n ≤ 8 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
  have h4 : 8 ^ U.n ≤ 2 ^ (10 * U.n) := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold fixBits
  rw [pow_add]
  omega

/-- The accumulated rounding slack is below `1/4`. -/
theorem fix_slack_lt (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    ((A.cands ρ p).length : ℚ) * (((A.coverList ρ p).length + (A.capList ρ p).length) *
      ((4 * (A.cands ρ p).length + 1) / 2 ^ fixBits U)) < 1/4 := by
  set ℓ := (A.cands ρ p).length
  set N := (A.coverList ρ p).length + (A.capList ρ p).length
  have hℓ : ℓ ≤ 5 ^ U.n := A.length_cands_le ρ p
  have hN : N ≤ 3 * 25 ^ U.n := by
    have := A.length_coverList_le ρ p
    have := A.length_capList_le ρ p
    have : 5 ^ U.n ≤ 25 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h1 : 1 ≤ 5 ^ U.n := Nat.one_le_pow _ _ (by norm_num)
  have hnat : ℓ * N * (4 * ℓ + 1) * 4 < 2 ^ fixBits U := by
    have e1 : 2 ^ fixBits U = 64 * 1024 ^ U.n := by
      unfold fixBits; rw [pow_add, pow_mul]; norm_num; ring
    have e2 : 5 ^ U.n * 25 ^ U.n * 5 ^ U.n = 625 ^ U.n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have h625 : 625 ^ U.n ≤ 1024 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
    calc ℓ * N * (4 * ℓ + 1) * 4 ≤ 5 ^ U.n * (3 * 25 ^ U.n) * (5 * 5 ^ U.n) * 4 := by
          gcongr; omega
      _ = 60 * (5 ^ U.n * 25 ^ U.n * 5 ^ U.n) := by ring
      _ = 60 * 625 ^ U.n := by rw [e2]
      _ < 64 * 1024 ^ U.n := by
          have : 0 < 625 ^ U.n := by positivity
          omega
      _ = _ := e1.symm
  have hq : ((ℓ * N * (4 * ℓ + 1) : ℕ) : ℚ) * 4 < 2 ^ fixBits U := by
    have : ((ℓ * N * (4 * ℓ + 1) * 4 : ℕ) : ℚ) < ((2 ^ fixBits U : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul (ℓ * N * (4 * ℓ + 1)) 4] at this
    push_cast at this ⊢
    exact this
  have hb : (0:ℚ) < 2 ^ fixBits U := by positivity
  have heq : (ℓ : ℚ) * (((A.coverList ρ p).length + (A.capList ρ p).length) *
      ((4 * ℓ + 1) / 2 ^ fixBits U)) = ((ℓ * N * (4 * ℓ + 1) : ℕ) : ℚ) / 2 ^ fixBits U := by
    simp only [N]; push_cast; ring
  rw [heq, div_lt_iff₀ hb]
  linarith

/-- The fixed-point sampler meets the corrected spec. -/
theorem smpFix_ok (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    A.Covers ρ (A.smpFix ρ) ∧ A.Shaped ρ (A.smpFix ρ) ∧
      (∀ p κ, (A.copyCount ρ (A.smpFix ρ) p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ (A.smpFix ρ) p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  have hK : 1 ≤ A.rateK ρ := le_max_left _ _
  have hrun := fun p => Greedy.runFix_spec hK (A.fix_bits_ge ρ p)
    (lt_of_lt_of_eq (add_lt_add (A.phi0_lt ρ hρ p) (A.fix_slack_lt ρ p)) (by norm_num))
  have hS : ∀ p, A.smpFix ρ p = Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p)
      (A.capList ρ p) [] (A.cands ρ p) :=
    fun p => Greedy.complete_of_covered _ _ _ (hrun p).1
  refine A.sampleOK_of ρ hρ _ (fun p => by rw [hS]; exact (hrun p).1)
    (fun p => by rw [hS]; exact (hrun p).2) (fun p ω hω => ?_)
  rw [hS] at hω
  rcases Greedy.runFix_mem _ _ _ _ _ _ ω hω with h | h
  · simp at h
  · exact h


end UnitAct

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the run of the bank body (generic in the callees)

`l2wbBody_iends`: an initialized run of `l2wbBody` from the frame `[0,r,fr]`, given the plan
header words at `r+1`, `r+2` and callbacks for the alloc and fill procedures.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- The bank body (frame `[0,r,fr]`; locals `len, bt, lay, B, e, f`). -/
def l2wbBody (pCopy pAlloc pFill : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;;
  .set 4 ((v 2 +' k 5) +' k 8 *' v 3) ;;
  .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;;
  .store (v 2 +' k 1) (v 2 +' k 5) ;;
  .store (v 2 +' k 2) (v 3) ;;
  .store (v 2 +' k 3) (v 5) ;;
  .store (v 2 +' k 4) (v 6) ;;
  .call pCopy [M (v 1 +' k 1), v 2 +' k 5, k 8 *' v 3] 7 ;;
  .call pAlloc [v 1, v 4] 7 ;;
  .call pFill [v 1, v 4, v 7] 8 ;;
  .store (v 2) (v 8) ;;
  .store (v 8) (v 8 +' k 5) ;;
  .store (v 8 +' k 1) (v 2) ;;
  .store (v 8 +' k 2) (v 4) ;;
  .store (v 8 +' k 3) (v 5) ;;
  .store (v 8 +' k 4) (v 6) ;;
  .set 0 (v 8)

/-- The memory after the header stores and the table copy. -/
def L2WBCopied (mem : ℕ → ℤ) (live : Set ℤ) (fr tab len lay B : ℕ) (μ : ℕ → ℤ) (live' : Set ℤ) :
    Prop :=
  live ⊆ live' ∧ (∀ z, (z < fr ∨ fr+5+8*len ≤ z) → μ z = mem z) ∧
  μ (fr+1) = ((fr+5 : ℕ) : ℤ) ∧ μ (fr+2) = (len : ℤ) ∧ μ (fr+3) = (lay : ℤ) ∧ μ (fr+4) = (B : ℤ) ∧
  (∀ i < 8*len, μ (fr+5+i) = mem (tab+i)) ∧
  ((fr+1 : ℕ) : ℤ) ∈ live' ∧ ((fr+2 : ℕ) : ℤ) ∈ live' ∧ ((fr+3 : ℕ) : ℤ) ∈ live' ∧
  ((fr+4 : ℕ) : ℤ) ∈ live' ∧ oracleLightDenseSpan live' (fr+5) (8*len)

section

variable {lim : Limits} {P : Program} {d : ℕ}


set_option maxHeartbeats 8000000 in
theorem l2wbBody_iends {pCopy pAlloc pFill : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr tab len lay B e keep scr TA TF : ℕ}
    {RA RF : (ℕ → ℤ) → Set ℤ → Prop}
    (hCopy : P[pCopy]? = some copyBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hm1 : mem (r+1) = (tab : ℤ)) (hm2 : mem (r+2) = (len : ℤ))
    (hm3 : mem (r+3) = (lay : ℤ)) (hm4 : mem (r+4) = (B : ℤ))
    (hl1 : ((r+1 : ℕ) : ℤ) ∈ live) (hl2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (hl3 : ((r+3 : ℕ) : ℤ) ∈ live) (hl4 : ((r+4 : ℕ) : ℤ) ∈ live)
    (hr : r+5 ≤ fr) (htab : tab+8*len ≤ fr) (hspT : oracleLightDenseSpan live tab (8*len))
    (he : fr+5+8*len ≤ e) (hkeep : keep ≤ e) (hspace : e+scr+5 ≤ lim.space)
    (hA : ∀ μ₂ live₂, L2WBCopied mem live fr tab len lay B μ₂ live₂ →
      IMeets lim P pAlloc (d+1) [(r : ℤ),((fr+5+8*len : ℕ) : ℤ)] μ₂ live₂ TA fun ret μ₃ live₃ =>
        ret = (e : ℤ) ∧ live₂ ⊆ live₃ ∧
        (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) ∧ RA μ₃ live₃)
    (hF : ∀ μ₂ live₂ μ₃ live₃, L2WBCopied mem live fr tab len lay B μ₂ live₂ → live₂ ⊆ live₃ →
      (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) → RA μ₃ live₃ →
      IMeets lim P pFill (d+1) [(r : ℤ),((fr+5+8*len : ℕ) : ℤ),(e : ℤ)] μ₃ live₃ TF fun ret μ₄ live₄ =>
        ∃ f : ℕ, ret = (f : ℤ) ∧ e ≤ f ∧ f ≤ e+scr ∧ live₃ ⊆ live₄ ∧
          (∀ z < keep, μ₄ z = μ₃ z) ∧ RF μ₄ live₄) :
    IEnds lim P d (l2wbBody pCopy pAlloc pFill) ⟨frame [0,(r : ℤ),(fr : ℤ)], mem⟩ live
      (150+128*len+TA+TF) fun σ' live' =>
        ∃ (f : ℕ) (μ₂ μ₃ μ₄ : ℕ → ℤ) (live₂ live₃ live₄ : Set ℤ),
          σ'.loc 0 = (f : ℤ) ∧ e ≤ f ∧ f ≤ e+scr ∧
          L2WBCopied mem live fr tab len lay B μ₂ live₂ ∧ live₂ ⊆ live₃ ∧
          (∀ z, (z < fr+5+8*len ∨ e ≤ z) → μ₃ z = μ₂ z) ∧ RA μ₃ live₃ ∧
          live₃ ⊆ live₄ ∧ (∀ z < keep, μ₄ z = μ₃ z) ∧ RF μ₄ live₄ ∧
          σ'.mem = Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update μ₄
            fr (f : ℤ)) f ((f+5 : ℕ) : ℤ)) (f+1) (fr : ℤ)) (f+2) ((fr+5+8*len : ℕ) : ℤ))
            (f+3) (lay : ℤ)) (f+4) (B : ℤ) ∧
          live' = insert ((f+4 : ℕ) : ℤ) (insert ((f+3 : ℕ) : ℤ) (insert ((f+2 : ℕ) : ℤ)
            (insert ((f+1 : ℕ) : ℤ) (insert (f : ℤ) (insert (fr : ℤ) live₄))))) := by
  have hfr : fr+5+8*len+5 ≤ lim.space := by omega
  have hspw (z : ℕ) (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hl1' : (r : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hl2' : (r : ℤ)+2 ∈ live := by exact_mod_cast hl2
  have hl3' : (r : ℤ)+3 ∈ live := by exact_mod_cast hl3
  have hl4' : (r : ℤ)+4 ∈ live := by exact_mod_cast hl4
  have hm2' : mem ((r : ℤ)+2).toNat = (len : ℤ) := by
    rw [show ((r : ℤ)+2).toNat = r+2 by omega]; exact hm2
  have hm3' : mem ((r : ℤ)+3).toNat = (lay : ℤ) := by
    rw [show ((r : ℤ)+3).toNat = r+3 by omega]; exact hm3
  have hm4' : mem ((r : ℤ)+4).toNat = (B : ℤ) := by
    rw [show ((r : ℤ)+4).toNat = r+4 by omega]; exact hm4
  unfold l2wbBody
  -- v3 := len
  refine IEnds.setToThen (len : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm2']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl2']
  -- v4 := bt
  refine IEnds.setToThen ((fr+5+8*len : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  -- v5 := lay, v6 := B
  refine IEnds.setToThen (lay : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm3']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl3']
  refine IEnds.setToThen (B : ℤ) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [hm4']
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl4']
  -- the new header
  refine IEnds.storeToThen (fr+1) ((fr+5 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+2) (len : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+3) (lay : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (fr+4) (B : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side []
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  -- copy the job table
  set μ₁ := Function.update (Function.update (Function.update (Function.update mem (fr+1)
    ((fr+5 : ℕ) : ℤ)) (fr+2) (len : ℤ)) (fr+3) (lay : ℤ)) (fr+4) (B : ℤ) with hμ₁
  have hμ₁o : ∀ z, (z < fr ∨ fr+5 ≤ z) → μ₁ z = mem z := by
    intro z hz
    rw [hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  have hmU : μ₁ ((r : ℤ)+1).toNat = (tab : ℤ) := by
    rw [show ((r : ℤ)+1).toNat = r+1 by omega,hμ₁o _ (Or.inl (by omega))]
    exact hm1
  have hlU : oracleLightDenseSpan (insert ((fr+4 : ℕ) : ℤ) (insert ((fr+3 : ℕ) : ℤ)
      (insert ((fr+2 : ℕ) : ℤ) (insert ((fr+1 : ℕ) : ℤ) live)))) tab (8*len) :=
    fun i h1 h2 => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hspT i h1 h2))))
  refine IEnds.callToThen (copy_imeets (d := d+1) (src := tab) (dst := fr+5) (n := 8*len) hCopy hsw
    (by omega) (by omega) (Or.inl (by omega)) (by exact_mod_cast hlU)) ⟨?_,?_⟩ ?_ hd
    (by simp [Expr.cost,copyTime]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side [hmU]
  · simp only [List.map_cons,List.map_nil]
    have := hmU
    simp [Expr.val,Op.eval,frame,setLocal] at this ⊢
    exact this
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl1']
  rintro ret₁ μ₂ live₂ ⟨hc1,hc2,hc3,hc4⟩
  have hCop : L2WBCopied mem live fr tab len lay B μ₂ live₂ := by
    have ins : ∀ z ∈ live, z ∈ live₂ := fun z hz => hc3 (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))))
    refine ⟨ins,fun z hz => ?_,?_,?_,?_,?_,fun i hi => ?_,hc3 (by simp),hc3 (by simp),
      hc3 (by simp),hc3 (by simp),by exact_mod_cast hc4⟩
    · rw [hc2 z (by omega),hμ₁o z (by omega)]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_of_ne (by omega),Function.update_self]
    · rw [hc2 _ (by omega),hμ₁,Function.update_self]
    · rw [hc1 i hi,hμ₁o _ (Or.inl (by omega))]
  -- alloc
  refine IEnds.callToThen (hA μ₂ live₂ hCop) ⟨?_,?_⟩ ?_ hd (by simp [Expr.cost]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₃ live₃ ⟨rfl,ha1,ha2,ha3⟩
  -- fill
  refine IEnds.callToThen (hF μ₂ live₂ μ₃ live₃ hCop ha1 ha2 ha3) ⟨?_,?_⟩ ?_ hd
    (by simp [Expr.cost]; omega) ?_
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₄ live₄ ⟨f,rfl,hf1,hf2,hf3,hf4,hf5⟩
  -- the record
  refine IEnds.storeToThen fr (f : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen f ((f+5 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+1) (fr : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+2) ((fr+5+8*len : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+3) (lay : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.storeToThen (f+4) (B : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.setTo (f : ℤ) ?_ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]; omega) ?_
  · lp_side [setLocal]
  exact ⟨f,μ₂,μ₃,μ₄,live₂,live₃,live₄,by simp [frame,setLocal],hf1,hf2,hCop,ha1,ha2,ha3,hf3,hf4,
    hf5,rfl,rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: a word radix sort (`np` stable counting passes)

`l2bkRadixBody np pc pp` from `[n, key, stride, cnt, nb, perm]`: write the identity at `perm`, then
for `t < np` one stable counting pass (`radixPass`, library) by the digit at `key+i·stride+t`
(digits `< nb`). The list at `perm` ends sorted by `Σ_{t<np} dig i t · nb^t`: offset `np-1` is
the most significant digit. Generalizes `selectorGoodCatalogRadixBody` (binary digits).
-/

namespace APSPResearch
open Light ThreeSumApsp

def l2bkRadixBody (np pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (k np) (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) ;;
  .set 0 (k 0)

def l2bkRadixTime (n np nb : ℕ) : ℕ := 24*n+np*(84*n+58*nb+215)+60

/-- The code of item `i` after the passes `< p`. -/
def l2bkCode (dig : ℕ → ℕ → ℕ) (nb p i : ℕ) : ℕ := ∑ t ∈ Finset.range p, dig i t*nb^t

theorem l2bkCode_lt {dig : ℕ → ℕ → ℕ} {nb i : ℕ} (h : ∀ t, dig i t < nb) (p : ℕ) :
    l2bkCode dig nb p i < nb^p := by
  induction p with
  | zero => simp [l2bkCode]
  | succ p ih =>
    unfold l2bkCode at ih ⊢
    rw [Finset.sum_range_succ,pow_succ]
    have := Nat.mul_le_mul_right (nb^p) (Nat.succ_le_of_lt (h p))
    rw [Nat.succ_mul] at this
    have : nb^p*nb = nb*nb^p := Nat.mul_comm _ _
    nlinarith

set_option maxHeartbeats 2400000 in
theorem l2bkRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (l2bkRadixBody np pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb) :
    Meets lim P entry d [n,key,stride,cnt,nb,perm] μ (l2bkRadixTime n np nb)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN out perm π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·) ∧
        (∀ z < perm, out z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → out z = μ z) := by
  let dg (i t : ℕ) : ℕ := if t < np then dig i t else 0
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN mem perm π ∧
    (π.map (l2bkCode dg nb j)).Pairwise (· ≤ ·) ∧
    (∀ z < perm, mem z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → mem z = μ z
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hKeyW : (key : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hNbW : (nb : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold l2bkRadixBody l2bkRadixTime
  let input : List ℤ := [n,key,stride,cnt,nb,perm,n]
  refine Ends.pieceThen (T₁ := 24*n+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f n)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) n 16 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_ (by light_time)
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm) (f := f) (j := j))
      (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time
  · rintro ⟨_,initMem⟩ ⟨rfl,hInit⟩
    change initMem = wrote μ perm f n at hInit
    refine Ends.pieceThen (T₁ := np*(84*n+58*nb+215)+25)
      (Ends.forScratch (Q := fun σ => inv np σ.mem) [7] inv np (84*n+58*nb+200) ?_ ?_ ?_ ?_ ?_ ?_ hNp ?_) ?_
        (by light_time)
    · refine ⟨List.range n,List.Perm.refl _,?_,?_,?_,?_⟩
      · intro j hj
        have hj' : j < n := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · have h0 : l2bkCode dg nb 0 = fun _ => 0 := by funext i; simp [l2bkCode]
        rw [h0,List.pairwise_map]
        exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inr (by omega))
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep,hKeep'⟩ := hInv
      let kd (i : ℕ) : ℕ := dg i j
      let args : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
      have hLen : π.length = n := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < n := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
        have hs := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at hs
        have := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
        omega
      have hKeyV (i : ℕ) (hi : i < n) : mem (key+i*stride+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi j hj]
        simp [kd,dg,hj]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKeyV,fun i hi => by simp [args,kd,dg,hj]; exact hDig i hi j hj,
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := v 4) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz),
        fun z hz => (hPost.2.same z (Or.inr (by dsimp [args]; omega))).trans (hKeep' z hz)⟩
      have hPair := hStable.sorted (B := nb^j)
        (fun i _ => l2bkCode_lt (fun t => by
          by_cases ht : t < np
          · simp only [dg,ht,ite_true]
            exact hDig i (hLt i ‹_›) t ht
          · simp only [dg,ht,ite_false]
            rcases Nat.eq_zero_or_pos nb with h0|h0
            · exfalso; exact absurd (hDig i (hLt i ‹_›) j hj) (by omega)
            · exact h0) j) hSorted
      have hNext (i : ℕ) : l2bkCode dg nb (j+1) i = kd i*nb^j+l2bkCode dg nb j i := by
        rw [l2bkCode,Finset.sum_range_succ,← l2bkCode,Nat.add_comm]
      have hfun : l2bkCode dg nb (j+1) = fun i => kd i*nb^j+l2bkCode dg nb j i := funext hNext
      rw [hfun]
      exact hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩
        (by light_side [input]) (by light_time)

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem l2bkRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ a.loc 4 = A.nb)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t ready final ∧
      OracleWalshInitializedRange final A.perm A.w ∧
      (∃ π', IsStablePass kd π π' ∧ SegN b.mem A.perm π') ∧
      ∀ z < A.perm, b.mem z = a.mem z := by
  obtain ⟨hN,hP,hK,hS,hO,hC,hNb⟩ := hABI
  have hAllKeys (i : ℕ) (hi : i < A.sort.n) :
      (A.sort.keyCell (π.getD i 0) : ℤ) ∈ ready := by
    have hl : i < π.length := by rw [hPre.len]; exact hi
    have hlt : π.getD i 0 < A.w := by
      rw [List.getD_eq_getElem _ _ hl]
      exact hPre.lt _ (List.getElem_mem hl)
    exact hKeys _ hlt
  unfold radixPass at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ counted _ _ _ _ _ hSafe hCode hDepth hRun =>
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  have hStart :
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,v 4,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,v 4,v 3] =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] from hStart] at hRun
  obtain ⟨rCount,hTrack,hTemp,_,hPost,_⟩ :=
    oracleLightCountSort_initialized hCount hPre.sort hPerm hAllKeys hRun
  have hPlaced (j : ℕ) (hj : j < π.length) :
      counted.mem (A.perm+A.w+sortPos (keyAt kd π) π.length j) = (π[j] : ℤ) := by
    have hh : j < A.sort.n := by rw [hPre.len] at hj; exact hj
    have hp := hPost.placed j hh
    simpa only [← hPre.len,List.getD_eq_getElem _ _ hj] using hp
  obtain ⟨π',hStable,hSorted⟩ := exists_stablePass hPlaced
  cases hSecond with | @call _ _ copied _ _ _ _ _ hSafe' hCode' hDepth' hRun' =>
  rw [hCopy,Option.some.injEq] at hCode'
  cases hCode'
  have hCopyArgs :
      ([v 5 +' v 0,v 5,v 0] : List Expr).map
        (Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩) =
        [↑(A.perm+A.w),↑A.perm,↑A.w] := by
    simp [Expr.val,Op.eval,Function.update_of_ne,hP,hN,Nat.cast_add]
  rw [show List.map
      (fun x => Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩ x)
      [v 5 +' v 0,v 5,v 0] = [↑(A.perm+A.w),↑A.perm,↑A.w] from hCopyArgs] at hRun'
  obtain ⟨final,hTrackCopy,hLive⟩ := oracleLightCopy_initialized hRun'
    (by simpa [frame] using hTemp)
  have hDisj : Apart (A.perm+A.w) A.w A.perm A.w := Or.inr le_rfl
  have hW : A.perm+2*A.w ≤ lim.space := by
    have hh := hPre.cntAfter
    have hi := hPre.cntIn
    have hj := hPre.space
    omega
  obtain ⟨_,hCode,ref,_,hRef,_,hCopied,hCopyFrame⟩ := copy_meets (d := d+1) (μ := counted.mem)
    hCopy hPre.hw (show A.perm+A.w+A.w ≤ lim.space by omega)
    (show A.perm+A.w ≤ lim.space by omega) hDisj
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  rw [(oracleNativeExec_unique hRef hRun').1] at hCopied hCopyFrame
  refine ⟨final,.seq (.call (r' := rCount) hSafe (by simp [OracleNativeExpressionReads,radixPass]) hCount hDepth ?_)
    (.call (r := rCount) hSafe' (by simp [OracleNativeExpressionReads,radixPass]) hCopy hDepth' ?_),?_,?_,?_⟩
  · rw [hStart]
    exact hTrack
  · rw [hCopyArgs]
    exact hTrackCopy
  · simpa [OracleWalshInitializedRange,frame] using hLive
  · refine ⟨π',hStable,?_⟩
    intro j hj
    have hlen : π'.length = A.w := hStable.perm.length_eq.trans hPre.len
    have hlt : j < A.w := by simpa [hlen] using hj
    exact (hCopied j hlt).trans (hSorted j hj)
  · intro z hz
    have h1 : Outside A.sort.dst A.sort.n z := by
      change Outside (A.perm+A.w) A.w z
      exact Or.inl (by omega)
    have h2 : Outside A.sort.cnt (A.sort.nb+1) z := by
      change Outside A.cnt (A.nb+1) z
      exact Or.inl (by have := hPre.cntAfter; omega)
    exact (hCopyFrame z (Or.inl hz)).trans (hPost.same z ⟨h1,h2⟩)



theorem l2bkRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy np n key stride cnt nb perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' k np)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = key ∧ a.loc 2 = stride ∧ a.loc 3 = cnt ∧ a.loc 4 = nb ∧
      a.loc 5 = perm)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hFrame : ∀ z < perm, a.mem z = μ z)
    (hPermLive : OracleWalshInitializedRange ready perm n)
    (hPerm : ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN a.mem perm π) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hStop ⟨trivial,trivial⟩,hPermLive,hPerm⟩
  | @whileTrue dep a mid _ _ _ _ _ hSafe hOn hRun hTail _ ihTail =>
    cases hCode
    have hj : a.loc 6 < np := by simpa [Cond.Holds,Expr.val] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < np := by exact_mod_cast (show (j : ℤ) < np by simpa [hjEq] using hj)
    let A : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
    let kd (i : ℕ) : ℕ := dig i j
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
      have hh := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (key+i*stride+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi j hj']
      · intro i hi
        exact hDig i hi j hj'
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      l2bkRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2.2,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,hLoc.2.2.2.2.1⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi j hj')) hPass
    have hElse : ∀ i, i ≠ 7 → passOut.loc i = a.loc i := by
      intro i hi
      unfold radixPass at hPass
      cases hPass with | seq h1 h2 =>
      cases h1 with | call =>
      cases h2 with | call =>
      simpa [Function.update_of_ne,hi]
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail',hFinal,hPerm'⟩ := ihTail (ready := next) rfl
      (by simpa [Function.update_of_ne,hElse] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; rw [hElse 6 (by decide)]; omega)
      (hKnown.trans hTrack.keeps)
      (fun z hz => (hStableFrame z hz).trans (hFrame z hz))
      hSpan ⟨π',hStable.perm.trans hπ,hSeg'⟩
    exact ⟨final,.whileTrue hSafe hOn ⟨trivial,trivial⟩
      (.seq hTrack (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hFinal,hPerm'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private def l2bkIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem l2bkIdentity_ends
    {lim : Limits} {P : Program} {d n key stride cnt nb perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([key,stride,cnt,nb] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d l2bkIdentity ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,key,stride,cnt,nb,perm,n] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have h1 := hMisc key (by simp)
  have h2 := hMisc stride (by simp)
  have h3 := hMisc cnt (by simp)
  have h4 := hMisc nb (by simp)
  unfold l2bkIdentity
  refine Ends.forScratch [] (fun j mem => mem = wrote μ perm (fun i => (i : ℤ)) j) n 16
    wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm)
      (f := fun i => (i : ℤ)) (j := j)) (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time

/-- The radix body only reads initialized keys, and the final permutation is initialized. -/
theorem l2bkRadix_initialized
    {lim : Limits} {P : Program} {d t np pCount pCopy n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+nb+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hStrideW : (stride : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (h : Exec lim P d (l2bkRadixBody np pCount pCopy) ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (l2bkRadixBody np pCount pCopy)
      ⟨frame [n,key,stride,cnt,nb,perm],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n := by
  unfold l2bkRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d l2bkIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    l2bkIdentity_ends (P := P) (d := d) (n := n) (key := key) (stride := stride)
      (cnt := cnt) (nb := nb) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> omega)
  rw [(oracleNativeExec_unique hRef hInit).1] at hLoc hWrote
  obtain ⟨first,hInitTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(perm : ℤ)+i} : Set ℤ)) hInit (ready := ready) (by
      intro next live hLoc' _ _ _
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc' 5 (by decide)]
      exact Set.mem_insert _ _)
  have hInitReady : OracleWalshInitializedRange first perm n := by
    intro i hi hlt
    simpa [frame] using hWrites i hi (by simpa [frame] using hlt) (Set.mem_singleton _)
  have hInitSeg : SegN initOut.mem perm (List.range n) := by
    intro i hi
    have hi' : i < n := by simpa using hi
    simpa [hWrote] using (wrote_done (μ := μ) (dst := perm) (f := fun i => (i : ℤ)) hi')
  cases hRest with | seq hFor hRet =>
  unfold Stmt.for at hFor
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hLive,-⟩ := l2bkRadixLoop_initialized dig hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hStride hKey hCnt hRoom
    hInitTrack.keeps hDigits hData hDig (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),hLive⟩

end APSPResearch

namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp

theorem l2bkRadix_imeets {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (l2bkRadixBody np pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ)] μ r
      (l2bkRadixTime n np nb) (fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n) := by
  have hM := l2bkRadix_meets (d := d) dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom
    hData hDig
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl⟩ := l2bkRadix_initialized (ready := r) dig hc hp hRoom hSpace hStride hKey hCnt
      hStrideW hLive hData hDig hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨h0,π,h1,h2,h3,h4,h5⟩,h6,h7⟩
    exact ⟨h0,⟨π,h1,h2,h3⟩,h4,h5,h6,h7⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialization statements for the tables phase

Initialized forms of `oracleLightPhysicalRegionalPackedInversesConcrete_meets` and
`oracleLightPhysicalRegionalCatalogTablesConcrete_meets`: under the hypotheses of the Meets lemma,
when every input and scratch region of the procedure is already live, each execution of the
body is an initialized execution. The binders are copied from the two Meets lemmas.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate
open scoped Matrix

set_option linter.unusedVariables false

/-- (T-init-1) Initialization of the packed inversion driver. -/
def PCPackedInversesInit : Prop :=
  ∀
    {lim : Limits} {P : Program}
    {d entry pSites pLocator pBits pLists pRestrictInvert pRestrictCatalog pRestrict pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      dst src work scratch M k blocks source ordered packed powers siteScratch : ℕ}
    {μ : ℕ → ℤ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (he : P[entry]? = some (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert))
    (hSiteCode : P[pSites]? = some (oracleLightPhysicalRegionalOrderedSitesBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hRestrictInvert : P[pRestrictInvert]? = some (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog))
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some (oracleLightPhysicalRegionalCatalogInversesBody pInverse))
    (hInverse : P[pInverse]? = some (oracleLightPhysicalRegionalInverseMatrixBody pRow))
    (hRowCode : P[pRow]? = some (oracleLightPhysicalRegionalInverseRowBody pEntry))
    (hEntry : P[pEntry]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet))
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+9 < lim.depth)
    (hDst : dst+M*M*blocks ≤ lim.space) (hSrc : src+M*M*blocks ≤ lim.space)
    (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hWork : work+M*M+M ≤ lim.space) (hScratch : scratch+M ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hWidth : (M : ℤ) ≤ lim.word)
    (hDstWork : Apart dst (M*M*blocks) work (M*M)) (hDstScratch : Apart dst (M*M*blocks) scratch M)
    (hSrcDst : Apart src (M*M*blocks) dst (M*M*blocks)) (hSrcWork : Apart src (M*M*blocks) work (M*M))
    (hSrcScratch : Apart src (M*M*blocks) scratch M) (hWorkScratch : Apart work (M*M) scratch M)
    (hSource : source+M*(M+k) ≤ lim.space) (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hSourceSep : Apart src (M*M*blocks) source (M*(M+k)))
    (hOrderSep : Apart src (M*M*blocks) ordered ((M+k)*blocks))
    (hCols : ((M+k : ℕ) : ℤ) ≤ lim.word)
    (hProduct : ((M*M : ℕ) : ℤ) ≤ lim.word)
    (hΓ : ∀ i j, μ (source+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hPacked : packed+blocks ≤ lim.space)
    (hPowerRoom : powers+(M+k) ≤ lim.space) (hSiteScratch : siteScratch+(M+k) ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart siteScratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) siteScratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) siteScratch (M+k))
    (hΓOrder : Apart ordered ((M+k)*blocks) source (M*(M+k)))
    (hΓScratch : Apart siteScratch (M+k) source (M*(M+k)))
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ)),
    ∀ (live : Set ℤ) (out : State) (t : ℕ),
    oracleLightDenseSpan live packed blocks → oracleLightDenseSpan live powers (M+k) →
    oracleLightDenseSpan live siteScratch (M+k) → oracleLightDenseSpan live ordered ((M+k)*blocks) →
    oracleLightDenseSpan live source (M*(M+k)) → oracleLightDenseSpan live src (M*M*blocks) →
    oracleLightDenseSpan live dst (M*M*blocks) → oracleLightDenseSpan live work (M*M+M) →
    oracleLightDenseSpan live scratch M →
    Exec lim P d (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert)
      ⟨frame [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch],μ⟩ out t →
    ∃ live', OracleNativeInitializedExec lim P d
      (oracleLightPhysicalRegionalPackedInversesBody pSites pRestrictInvert)
      ⟨frame [packed,powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch],μ⟩ out t
      live live'

/-- (T-init-2) Initialization of the table builder over the catalog. -/
def PCCatalogTablesInit : Prop :=
  ∀
    {d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M k tables blocks contexts scratch powers count : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock M k)
    (B : ℕ → Matrix (Fin M) (Fin M) (ZMod 2))
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (matrix rows : ℕ → ℕ) (mask : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCatalogTablesBody pBuild))
    (hBuild : P[pBuild]? = some (walshTranslationTableBody pEval))
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+4 < lim.depth)
    (hGood : ∀ b < blocks, goodRestriction (binaryLocatorIndex M k (Q b)) Γ = true)
    (hInverse : ∀ b < blocks, ∀ z, (walshInnerRestriction Γ (Q b)) *ᵥ (B b *ᵥ z) = z)
    (hTables : tables+2^M*blocks ≤ lim.space) (hContexts : contexts+6*blocks ≤ lim.space)
    (hApart : Apart tables (2^M*blocks) scratch M)
    (hScratch : scratch+M ≤ lim.space) (hPowers : powers+M ≤ lim.space)
    (hMatrix : ∀ b < blocks, matrix b+M*M ≤ lim.space)
    (hRows : ∀ b < blocks, rows b+2*count ≤ lim.space)
    (hMask : ∀ b < blocks, ∀ r < count, mask b r+M ≤ lim.space)
    (hKeep : ∀ base len, (base = powers ∧ len = M) ∨ (base = contexts ∧ len = 6*blocks) ∨
      (∃ b < blocks, (base = matrix b ∧ len = M*M) ∨ (base = rows b ∧ len = 2*count) ∨
        ∃ r < count, base = mask b r ∧ len = M) →
      Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
    (hPowData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hMatrixData : ∀ b < blocks, ∀ i j : Fin M, μ (matrix b+i.val*M+j.val) = ((B b i j).val : ℤ))
    (hCtxData : ∀ b < blocks, Seg μ (contexts+6*b) [scratch,powers,M,matrix b,count,rows b])
    (hMaskData : ∀ b < blocks, ∀ r < count, ∀ j : Fin M, μ (mask b r+j.val) =
      walshLocatorBitWord (decide ((binaryLocatorIndex M k (Q b)) (.inl j) ∈ sites r)))
    (hRecords : ∀ b < blocks, ∀ r < count, Seg μ (rows b+2*r) [mask b r,cap r])
    (hCap : ∀ r < count, (cap r : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWidth : ((2^M : ℕ) : ℤ) ≤ lim.word) (hBlocks : (blocks : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word),
    ∀ (live : Set ℤ) (out : State) (t : ℕ),
    oracleLightDenseSpan live tables (2^M*blocks) → oracleLightDenseSpan live contexts (6*blocks) →
    oracleLightDenseSpan live scratch M → oracleLightDenseSpan live powers M →
    (∀ b < blocks, oracleLightDenseSpan live (matrix b) (M*M)) →
    (∀ b < blocks, oracleLightDenseSpan live (rows b) (2*count)) →
    (∀ b < blocks, ∀ r < count, oracleLightDenseSpan live (mask b r) M) →
    Exec lim P d (oracleLightPhysicalRegionalCatalogTablesBody pBuild)
      ⟨frame [tables,((2^M : ℕ) : ℤ),blocks,contexts],μ⟩ out t →
    ∃ live', OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalCatalogTablesBody pBuild)
      ⟨frame [tables,((2^M : ℕ) : ℤ),blocks,contexts],μ⟩ out t live live'

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Inversion init, part A: the native inverse side

Initialized-execution lemmas for the inverse side of the packed inversion driver:
basis column, Cramer preparation, inverse entry, inverse row, inverse matrix and the catalog
inversion loop. None of these needs memory contents: every heap read lands in a region that is
live from the start (the restricted catalog and the determinant work area).
-/

namespace APSPResearch
namespace Frontier

open Light

/-- A procedure body runs initialized from every state satisfying `pre`, at every depth. -/
def PCInvInitOn (lim : Limits) (P : Program) (body : Stmt) (pre : State → Set ℤ → Prop) : Prop :=
  ∀ dep σ after work live, pre σ live → Exec lim P dep body σ after work →
    ∃ final, OracleNativeInitializedExec lim P dep body σ after work live final

theorem pcInvDense_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hr : r ⊆ r') : oracleLightDenseSpan r' base len :=
  fun i hi hl => hr (h i hi hl)

/-- One block of a dense span of `B` blocks of length `n`. -/
theorem pcInvDense_block {r : Set ℤ} {base n B b : ℤ} (h : oracleLightDenseSpan r base (n*B))
    (hn : 0 ≤ n) (hb0 : 0 ≤ b) (hb : b < B) : oracleLightDenseSpan r (base+n*b) n := by
  intro i hi hl
  have h1 : 0 ≤ n*b+i := by positivity
  have h2 : n*b+i < n*B := by nlinarith
  simpa [add_assoc] using h (n*b+i) h1 h2

theorem pcInvBasis_init {lim : Limits} {P : Program} :
    PCInvInitOn lim P oracleLightPhysicalRegionalBasisColumnBody (fun _ _ => True) := by
  intro dep σ after work live _ h
  exact oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (fun _ _ h _ => by simp at h) (by decide) live

/-- Cramer preparation: copy the restriction, then rewrite one column. -/
theorem pcInvPrepare_init {lim : Limits} {P : Program} {pCopy pBasis : ℕ}
    (hCopy : P[pCopy]? = some copyBody)
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis)
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2)) := by
  intro dep σ after work live hSrc h
  unfold oracleLightPhysicalRegionalCramerPrepareBody at h ⊢
  cases h with | seq hC hB =>
  cases hC with | call hArgs hCode hDepth hRun =>
  rw [hCopy,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨r1,hT1,_⟩ := oracleLightCopy_initialized (r := live) hRun
    (fun i hi hl => by
      simpa [frame,Expr.val,Op.eval] using hSrc i hi (by simpa [frame,Expr.val,Op.eval] using hl))
  cases hB with | call hArgs' hCode' hDepth' hRun' =>
  rw [hBasis,Option.some.injEq] at hCode'
  subst hCode'
  obtain ⟨r2,hT2⟩ := pcInvBasis_init _ _ _ _ r1 trivial hRun'
  exact ⟨r2,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hCopy hDepth hT1)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hBasis hDepth' hT2)⟩

/-- An inverse entry: Cramer preparation, then the determinant on the work area. -/
theorem pcInvEntry_init {lim : Limits} {P : Program}
    {pPrepare pDet pBasis pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd : ℕ}
    (hPrep : P[pPrepare]? = some (oracleLightPhysicalRegionalCramerPrepareBody pCopy pBasis))
    (hBasis : P[pBasis]? = some oracleLightPhysicalRegionalBasisColumnBody)
    (hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage))
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalComputeInverseEntryBody pPrepare pDet)
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2) ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 2*σ.loc 2)) := by
  intro dep σ after work live ⟨hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalComputeInverseEntryBody at h ⊢
  cases h with | seq hC hD =>
  cases hC with | call hArgs hCode hDepth hRun =>
  rw [hPrep,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨r1,hT1⟩ := pcInvPrepare_init hCopy hBasis _ _ _ _ live
    (by simpa [frame,Expr.val,Op.eval] using hSrc) hRun
  cases hD with | call hArgs' hCode' hDepth' hRun' =>
  rw [hDet,Option.some.injEq] at hCode'
  subst hCode'
  obtain ⟨r2,hT2⟩ := oracleLightGoodBinaryDeterminant_initialized (ready := r1)
    hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd hRun'
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using pcInvDense_mono hWork hT1.keeps)
  exact ⟨r2,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hPrep hDepth hT1)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hDet hDepth' hT2)⟩

/-- An inverse row: one entry call and one output store per column. -/
theorem pcInvRow_init {lim : Limits} {P : Program} {pEntry : ℕ} {entry : Stmt}
    (hEntry : P[pEntry]? = some entry)
    (hEntryInit : PCInvInitOn lim P entry
      (fun σ live => oracleLightDenseSpan live (σ.loc 0) (σ.loc 2*σ.loc 2) ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 2*σ.loc 2))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalInverseRowBody pEntry)
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalInverseRowBody at h ⊢
  cases h with | seq hFor hRet =>
  let Inv : ℕ → State → Set ℤ → Prop := fun j st r =>
    (∀ i, i ≠ 6 → i ≠ 7 → st.loc i = σ.loc i) ∧ st.loc 6 = (j : ℤ) ∧
      oracleLightDenseSpan r (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
      oracleLightDenseSpan r (σ.loc 2) (σ.loc 3*σ.loc 3)
  obtain ⟨final,hT,_⟩ := oracleNativeFor_initialized (m := (σ.loc 3).toNat) (r := live) _ _ Inv hFor
    ⟨fun i h6 _ => by simp [Function.update_of_ne h6],by simp,hSrc,hWork⟩
    (by
      intro i st r ⟨hLoc,hIdx,_,_⟩
      refine ⟨hIdx,?_,trivial⟩
      simp only [Expr.val,hLoc 3 (by decide) (by decide)]
      omega)
    (by
      intro j hj a b work' r ⟨hLoc,hIdx,hS,hW⟩ hRun
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hArgs hCode hDepth hSub =>
      rw [hEntry,Option.some.injEq] at hCode
      subst hCode
      obtain ⟨r1,hT1⟩ := hEntryInit _ _ _ _ r
        (by
          simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
            hLoc 1 (by decide) (by decide),hLoc 2 (by decide) (by decide),
            hLoc 3 (by decide) (by decide)]
          exact ⟨hS,hW⟩) hSub
      cases hStore with | store ha he haddr =>
      refine ⟨_,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hEntry hDepth hT1)
        (.store ha he haddr (by simp [OracleNativeExpressionReads])
          (by simp [OracleNativeExpressionReads])),?_⟩
      refine ⟨fun i h6 h7 => ?_,?_,pcInvDense_mono hS (hT1.keeps.trans (Set.subset_insert _ _)),
        pcInvDense_mono hW (hT1.keeps.trans (Set.subset_insert _ _))⟩
      · simp [Function.update_of_ne h6,Function.update_of_ne h7,hLoc i h6 h7]
      · simp [Expr.val,Op.eval,hIdx])
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

/-- The inverse matrix: one row call per row. -/
theorem pcInvMatrix_init {lim : Limits} {P : Program} {pRow : ℕ} {row : Stmt}
    (hRowCode : P[pRow]? = some row)
    (hRowInit : PCInvInitOn lim P row
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalInverseMatrixBody pRow)
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalInverseMatrixBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_⟩ := oracleTrackedCallFor_initialized (ready := live) (by decide) (by decide)
    (by decide) (fun _ => ∅) hRowCode hFor (by
      intro τ after' live' work' hLoc hKeep _ _ hRun
      refine ⟨by simp [OracleNativeExpressionReads],?_⟩
      obtain ⟨fin,hT⟩ := hRowInit _ _ _ _ live'
        (by
          simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
            hLoc 1 (by decide) (by decide),hLoc 2 (by decide) (by decide),
            hLoc 3 (by decide) (by decide)]
          exact ⟨hM,pcInvDense_mono hSrc hKeep,pcInvDense_mono hWork hKeep⟩) hRun
      exact ⟨fin,hT,Set.empty_subset _⟩)
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

/-- The catalog inversion loop: one inverse-matrix call per block. -/
theorem pcInvCatalog_init {lim : Limits} {P : Program} {pInverse : ℕ} {inverse : Stmt}
    (hInvCode : P[pInverse]? = some inverse)
    (hInvInit : PCInvInitOn lim P inverse
      (fun σ live => 0 ≤ σ.loc 3 ∧ oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3))) :
    PCInvInitOn lim P (oracleLightPhysicalRegionalCatalogInversesBody pInverse)
      (fun σ live => 0 ≤ σ.loc 3 ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3*σ.loc 5) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)) := by
  intro dep σ after work live ⟨hM,hSrc,hWork⟩ h
  unfold oracleLightPhysicalRegionalCatalogInversesBody at h ⊢
  cases h with | seq hSet hRest =>
  cases hSet with | set hSet =>
  cases hRest with | seq hFor hRet =>
  obtain ⟨final,hT,_⟩ := oracleTrackedCallFor_initialized (ready := live) (by decide) (by decide)
    (by decide) (fun _ => ∅) hInvCode hFor (by
      intro τ after' live' work' hLoc hKeep hLo hHi hRun
      have hL (i : ℕ) (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) : τ.loc i = σ.loc i := by
        rw [hLoc i h7 h8]
        simp [Function.update_of_ne h6]
      have h6 : τ.loc 6 = σ.loc 3*σ.loc 3 := by
        rw [hLoc 6 (by decide) (by decide)]
        simp [Expr.val,Op.eval]
      have hHi' : τ.loc 7 < σ.loc 5 := by
        simpa [Function.update_of_ne] using hHi
      refine ⟨by simp [OracleNativeExpressionReads],?_⟩
      obtain ⟨fin,hT⟩ := hInvInit _ _ _ _ live'
        (by
          simp only [List.map,Expr.val,Op.eval,frame,List.getD_cons_succ,List.getD_cons_zero,
            hL 1 (by decide) (by decide) (by decide),hL 2 (by decide) (by decide) (by decide),
            hL 3 (by decide) (by decide) (by decide),h6]
          exact ⟨hM,pcInvDense_block (pcInvDense_mono hSrc hKeep) (by positivity) hLo hHi',
            pcInvDense_mono hWork hKeep⟩) hRun
      exact ⟨fin,hT,Set.empty_subset _⟩)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.set hSet (by trivial)) (.seq hT (.set hRet (by trivial)))⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Inversion init, part B: restrictions, ordered sites and the packed driver

The restriction reader dereferences the ordered site array, so these lemmas carry memory facts:
the site words are in range and are not overwritten by the restriction output. The existing
`oracleLightGoodRestriction_initialized` asks for `sites+size ≤ dst`; here the two regions are
only `Apart`, so the row and matrix readers are tracked again with that weaker separation.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- A verified procedure specification applies to any execution of its body. -/
theorem pcInvMeets_post {lim : Limits} {P : Program} {p d T t : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} {body : Stmt} {out : State}
    (hMeets : Meets lim P p d vals μ T Q) (hCode : P[p]? = some body)
    (h : Exec lim P d body ⟨frame vals,μ⟩ out t) : Q (out.loc 0) out.mem := by
  obtain ⟨b,hb,ref,tRef,hRef,_,hPost⟩ := hMeets
  rw [hCode,Option.some.injEq] at hb
  subst hb
  obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef h
  exact hPost

theorem pcInvDense_sub {r : Set ℤ} {base len base' len' : ℕ}
    (h : oracleLightDenseSpan r base len) (hb : base ≤ base') (hl : base'+len' ≤ base+len) :
    oracleLightDenseSpan r base' len' := by
  intro i hi hl'
  have := h (base'-base+i) (by omega) (by omega)
  convert this using 1
  omega

/-- One restriction row, with the site array merely apart from the output row. -/
theorem pcInvRestrictRow_init {lim : Limits} {P : Program} {d t src dst size sites columns : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorGoodRestrictionRowBody ⟨frame [src,dst,size,sites],μ⟩ out t)
    (hSource : oracleLightDenseSpan r src columns) (hSites : oracleLightDenseSpan r sites size)
    (hApart : Apart dst size sites size)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d selectorGoodRestrictionRowBody
      ⟨frame [src,dst,size,sites],μ⟩ out t r final ∧ ∀ z, Outside dst size z → out.mem z = μ z := by
  unfold selectorGoodRestrictionRowBody at h ⊢
  cases h with | seq hFor hRet =>
  let Inv : ℕ → State → Set ℤ → Prop := fun j st live =>
    (∀ i, i ≠ 4 → st.loc i = frame [(src : ℤ),dst,size,sites] i) ∧ st.loc 4 = (j : ℤ) ∧ r ⊆ live ∧
      ∀ z, Outside dst size z → st.mem z = μ z
  obtain ⟨final,hT,_,_,_,hMem⟩ := oracleNativeFor_initialized (m := size) (r := r) _ _ Inv hFor
    ⟨fun i h4 => by simp [Function.update_of_ne h4],by simp,subset_rfl,fun _ _ => rfl⟩
    (by
      intro i st live ⟨hLoc,hIdx,_,_⟩
      refine ⟨hIdx,?_,trivial⟩
      simp [Expr.val,hLoc 2 (by decide),frame])
    (by
      intro j hj a b work live ⟨hLoc,hIdx,hKeep,hMem⟩ hRun
      cases hRun with | store ha he haddr =>
      have hS : a.mem (sites+j) = μ (sites+j) :=
        hMem _ (by simp only [Outside]; simp only [Apart] at hApart; omega)
      have hI := hItem j hj
      obtain ⟨c,hc⟩ : ∃ c : ℕ, μ (sites+j) = c := ⟨(μ (sites+j)).toNat,by omega⟩
      have hc' : c < columns := by omega
      have e1 : ((sites : ℤ)+(j : ℤ)).toNat = sites+j := by omega
      have hL0 := hLoc 0 (by decide)
      have hL1 := hLoc 1 (by decide)
      have hL3 := hLoc 3 (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL3
      refine ⟨_,.store ha he haddr (by simp [OracleNativeExpressionReads]) ?_,?_⟩
      · refine ⟨⟨trivial,⟨⟨trivial,trivial⟩,?_⟩⟩,?_⟩
        · simpa [Expr.val,Op.eval,hL3,hIdx] using
            hKeep (hSites j (by positivity) (by exact_mod_cast hj))
        · simpa [Expr.val,Op.eval,hL0,hL3,hIdx,e1,hS,hc] using
            hKeep (hSource c (by positivity) (by exact_mod_cast hc'))
      · refine ⟨fun i h4 => ?_,?_,hKeep.trans (Set.subset_insert _ _),fun z hz => ?_⟩
        · simp [Function.update_of_ne h4,hLoc i h4]
        · simp [Expr.val,Op.eval,hIdx]
        · simp only [Expr.val,Op.eval,hL1,hIdx]
          rw [Function.update_of_ne (by simp only [Outside] at hz; omega)]
          exact hMem z hz)
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial)),hMem⟩

/-- The restriction reader, with the site array merely apart from the output matrix. -/
theorem pcInvRestrict_init {lim : Limits} {P : Program} {d t pRow src columns size sites dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (selectorGoodRestrictionBody pRow) ⟨frame [src,columns,size,sites,dst],μ⟩ out t)
    (hSource : oracleLightDenseSpan r src (size*columns : ℕ))
    (hSites : oracleLightDenseSpan r sites size)
    (hApart : Apart dst (size*size) sites size)
    (hItem : ∀ i < size, 0 ≤ μ (sites+i) ∧ μ (sites+i) < columns) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorGoodRestrictionBody pRow)
      ⟨frame [src,columns,size,sites,dst],μ⟩ out t r final ∧
      ∀ z, Outside dst (size*size) z → out.mem z = μ z := by
  unfold selectorGoodRestrictionBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_,hMem⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside dst (size*size) z → mem z = μ z) hRow hFor (fun _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL0 := hLoc 0 (by decide) (by decide)
      have hL1 := hLoc 1 (by decide) (by decide)
      have hL2 := hLoc 2 (by decide) (by decide)
      have hL3 := hLoc 3 (by decide) (by decide)
      have hL4 := hLoc 4 (by decide) (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4 hHi
      have hnS : n < size := by omega
      have hRowEnd : n*size+size ≤ size*size := by
        have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hnS)
        rwa [Nat.succ_mul] at this
      have hColEnd : n*columns+columns ≤ size*columns := by
        have := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt hnS)
        rwa [Nat.succ_mul] at this
      have hEq : [v 0 +' v 5 *' v 1,v 4 +' v 5 *' v 2,v 2,v 3].map (·.val τ) =
          [((src+n*columns : ℕ) : ℤ),((dst+n*size : ℕ) : ℤ),(size : ℤ),(sites : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,hn]
      rw [hEq] at hRun ⊢
      obtain ⟨fin,hTr,hFr⟩ := pcInvRestrictRow_init (r := live) (columns := columns) hRun
        (pcInvDense_sub (pcInvDense_mono hSource hKeep) (by omega) (by omega))
        (pcInvDense_mono hSites hKeep)
        (by simp only [Apart] at hApart ⊢; omega)
        (by
          intro i hi
          rw [hInv _ (by simp only [Outside]; simp only [Apart] at hApart; omega)]
          exact hItem i hi)
      refine ⟨by simp [OracleNativeExpressionReads],fin,hTr,Set.empty_subset _,fun z hz => ?_⟩
      exact (hFr z (by simp only [Outside] at hz ⊢; omega)).trans (hInv z hz))
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial)),hMem⟩

/-- The catalog restriction loop. -/
theorem pcInvRestrictions_init {lim : Limits} {P : Program} {d t pRestrict pRow : ℕ}
    {source cols M ordered restricted blocks : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalRestrictionsBody pRestrict)
      ⟨frame [source,cols,M,ordered,restricted,blocks],μ⟩ out t)
    (hSource : oracleLightDenseSpan r source (M*cols : ℕ))
    (hOrdered : oracleLightDenseSpan r ordered (cols*blocks : ℕ))
    (hM : M ≤ cols)
    (hOrderSep : Apart restricted (M*M*blocks) ordered (cols*blocks))
    (hItem : ∀ b < blocks, ∀ i < M,
      0 ≤ μ (ordered+cols*b+i) ∧ μ (ordered+cols*b+i) < cols) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRestrictionsBody pRestrict)
      ⟨frame [source,cols,M,ordered,restricted,blocks],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalRestrictionsBody at h ⊢
  cases h with | seq hSet hRest =>
  cases hSet with | set hSet =>
  cases hRest with | seq hFor hRet =>
  obtain ⟨final,hT,_,_⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside restricted (M*M*blocks) z → mem z = μ z) hRestrict hFor
    (fun _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL (i : ℕ) (h6 : i ≠ 6) (h7 : i ≠ 7) (h8 : i ≠ 8) :
          τ.loc i = frame [(source : ℤ),cols,M,ordered,restricted,blocks] i := by
        rw [hLoc i h7 h8]
        simp [Function.update_of_ne h6]
      have hL0 := hL 0 (by decide) (by decide) (by decide)
      have hL1 := hL 1 (by decide) (by decide) (by decide)
      have hL2 := hL 2 (by decide) (by decide) (by decide)
      have hL3 := hL 3 (by decide) (by decide) (by decide)
      have hL4 := hL 4 (by decide) (by decide) (by decide)
      have h6 : τ.loc 6 = (M : ℤ)*M := by
        rw [hLoc 6 (by decide) (by decide)]
        simp [Expr.val,Op.eval,frame]
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4
      have hnB : n < blocks := by
        simp [Function.update_of_ne,frame] at hHi
        omega
      have hMatEnd : M*M*n+M*M ≤ M*M*blocks := by
        have := Nat.mul_le_mul_left (M*M) (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hSiteEnd : cols*n+cols ≤ cols*blocks := by
        have := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hEq : [v 0,v 1,v 2,v 3 +' v 1 *' v 7,v 4 +' v 6 *' v 7].map (·.val τ) =
          [(source : ℤ),(cols : ℤ),(M : ℤ),((ordered+cols*n : ℕ) : ℤ),
            ((restricted+M*M*n : ℕ) : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,h6,hn]
      rw [hEq] at hRun ⊢
      obtain ⟨fin,hTr,hFr⟩ := pcInvRestrict_init (r := live) hRow hRun
        (pcInvDense_mono hSource hKeep)
        (pcInvDense_sub (pcInvDense_mono hOrdered hKeep) (by omega) (by omega))
        (by simp only [Apart] at hOrderSep ⊢; omega)
        (by
          intro i hi
          rw [hInv _ (by simp only [Outside]; simp only [Apart] at hOrderSep; omega)]
          exact hItem n hnB i hi)
      refine ⟨by simp [OracleNativeExpressionReads],fin,hTr,Set.empty_subset _,fun z hz => ?_⟩
      exact (hFr z (by simp only [Outside] at hz ⊢; omega)).trans (hInv z hz))
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.set hSet (by trivial)) (.seq hT (.set hRet (by trivial)))⟩

/-- Restrict, then invert the restricted catalog. -/
theorem pcInvRestrictInvert_init {lim : Limits} {P : Program}
    {d t pRestrictCatalog pRestrict pRestrictRow pInvertCatalog : ℕ} {invBody : Stmt}
    {source cols M ordered restricted blocks inverses work scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hRestrictCatalog : P[pRestrictCatalog]? = some (oracleLightPhysicalRegionalRestrictionsBody pRestrict))
    (hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRestrictRow))
    (hRestrictRow : P[pRestrictRow]? = some selectorGoodRestrictionRowBody)
    (hInvertCatalog : P[pInvertCatalog]? = some invBody)
    (hInvInit : PCInvInitOn lim P invBody
      (fun σ live => 0 ≤ σ.loc 3 ∧
        oracleLightDenseSpan live (σ.loc 1) (σ.loc 3*σ.loc 3*σ.loc 5) ∧
        oracleLightDenseSpan live (σ.loc 2) (σ.loc 3*σ.loc 3)))
    (h : Exec lim P d (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog)
      ⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ out t)
    (hSource : oracleLightDenseSpan r source (M*cols : ℕ))
    (hOrdered : oracleLightDenseSpan r ordered (cols*blocks : ℕ))
    (hRestricted : oracleLightDenseSpan r restricted (M*M*blocks : ℕ))
    (hWork : oracleLightDenseSpan r work (M*M : ℕ))
    (hM : M ≤ cols)
    (hOrderSep : Apart restricted (M*M*blocks) ordered (cols*blocks))
    (hItem : ∀ b < blocks, ∀ i < M,
      0 ≤ μ (ordered+cols*b+i) ∧ μ (ordered+cols*b+i) < cols) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightPhysicalRegionalRestrictInvertBody pRestrictCatalog pInvertCatalog)
      ⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalRestrictInvertBody at h ⊢
  cases h with | seq hC1 hC2 =>
  cases hC1 with | call hArgs1 hCode1 hDepth1 hRun1 =>
  rw [hRestrictCatalog,Option.some.injEq] at hCode1
  subst hCode1
  have hEq1 : [v 0,v 1,v 2,v 3,v 4,v 5].map (·.val
      (⟨frame [source,cols,M,ordered,restricted,blocks,inverses,work,scratch],μ⟩ : State)) =
      [(source : ℤ),(cols : ℤ),(M : ℤ),(ordered : ℤ),(restricted : ℤ),(blocks : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEq1] at hRun1
  obtain ⟨r1,hT1⟩ := pcInvRestrictions_init hRestrict hRestrictRow hRun1 hSource hOrdered hM
    hOrderSep hItem
  rw [← hEq1] at hT1
  cases hC2 with | call hArgs2 hCode2 hDepth2 hRun2 =>
  rw [hInvertCatalog,Option.some.injEq] at hCode2
  subst hCode2
  obtain ⟨r2,hT2⟩ := hInvInit _ _ _ _ r1
    (by
      simp only [List.map,Expr.val,frame,List.getD_cons_succ,List.getD_cons_zero,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),Function.update_of_ne (by decide : (2 : ℕ) ≠ 9),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 9),Function.update_of_ne (by decide : (7 : ℕ) ≠ 9)]
      refine ⟨by positivity,?_,?_⟩
      · have := pcInvDense_mono hRestricted hT1.keeps
        push_cast at this
        exact this
      · have := pcInvDense_mono hWork hT1.keeps
        push_cast at this
        exact this) hRun2
  exact ⟨r2,.seq (.call hArgs1 (by simp [OracleNativeExpressionReads]) hRestrictCatalog hDepth1 hT1)
    (.call hArgs2 (by simp [OracleNativeExpressionReads]) hInvertCatalog hDepth2 hT2)⟩

/-- The ordered-site decoder: one packed mask locator call per block. -/
theorem pcInvOrderedSites_init {lim : Limits} {P : Program}
    {d t pLocator pBits pLists packed powers scratch ordered M k blocks : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} (Q : ℕ → WalshBandBlock M k)
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth)
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hOrder : ordered+(M+k)*blocks ≤ lim.space)
    (hPackOrder : Apart ordered ((M+k)*blocks) packed blocks)
    (hPackScratch : Apart scratch (M+k) packed blocks)
    (hPowOrder : Apart ordered ((M+k)*blocks) powers (M+k))
    (hPowScratch : Apart powers (M+k) scratch (M+k))
    (hOrderScratch : Apart ordered ((M+k)*blocks) scratch (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hMask : ∀ b < blocks, μ (packed+b) =
      ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ))
    (hPackedLive : oracleLightDenseSpan r packed blocks)
    (hPowLive : oracleLightDenseSpan r powers (M+k : ℕ))
    (h : Exec lim P d (oracleLightPhysicalRegionalOrderedSitesBody pLocator)
      ⟨frame [packed,powers,scratch,ordered,M,k,blocks],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalOrderedSitesBody pLocator)
      ⟨frame [packed,powers,scratch,ordered,M,k,blocks],μ⟩ out t r final := by
  unfold oracleLightPhysicalRegionalOrderedSitesBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨final,hT,_,_⟩ := oracleTrackedCallFor_withFrame_initialized (ready := r)
    (by decide) (by decide) (by decide) (fun _ => ∅)
    (fun mem => ∀ z, Outside ordered ((M+k)*blocks) z → Outside scratch (M+k) z → mem z = μ z)
    hLocator hFor (fun _ _ _ => rfl) (by
      intro τ after live work hLoc hKeep hLo hHi hInv hRun
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hLo
      have hL0 := hLoc 0 (by decide) (by decide)
      have hL1 := hLoc 1 (by decide) (by decide)
      have hL2 := hLoc 2 (by decide) (by decide)
      have hL3 := hLoc 3 (by decide) (by decide)
      have hL4 := hLoc 4 (by decide) (by decide)
      have hL5 := hLoc 5 (by decide) (by decide)
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hL0 hL1 hL2 hL3 hL4 hL5 hHi
      have hnB : n < blocks := by omega
      have hEnd : (M+k)*n+(M+k) ≤ (M+k)*blocks := by
        have := Nat.mul_le_mul_left (M+k) (Nat.succ_le_of_lt hnB)
        rwa [Nat.mul_succ] at this
      have hPk : τ.mem (packed+n) =
          ((walshWordIndex (M+k) (fun j => decide (j ∈ (Q n).val))).val : ℤ) := by
        rw [hInv _ (by simp only [Outside]; simp only [Apart] at hPackOrder; omega)
          (by simp only [Outside]; simp only [Apart] at hPackScratch; omega)]
        exact hMask n hnB
      have hPowersτ (i : ℕ) (hi : i < M+k) : τ.mem (powers+i) = ((2^i : ℕ) : ℤ) := by
        rw [hInv _ (by simp only [Outside]; simp only [Apart] at hPowOrder; omega)
          (by simp only [Outside]; simp only [Apart] at hPowScratch; omega)]
        exact hPowers i hi
      have e1 : ((packed : ℤ)+(n : ℤ)).toNat = packed+n := by omega
      have hEq : [Light.M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5].map (·.val τ) =
          [((walshWordIndex (M+k) (fun j => decide (j ∈ (Q n).val))).val : ℤ),(powers : ℤ),
            (scratch : ℤ),((ordered+(M+k)*n : ℕ) : ℤ),(M : ℤ),(k : ℤ)] := by
        simp [Expr.val,Op.eval,hL0,hL1,hL2,hL3,hL4,hL5,hn,e1,hPk]
      have hReads : ∀ e ∈ [Light.M (v 0 +' v 7),v 1,v 2,v 3 +' (v 4 +' v 5) *' v 7,v 4,v 5],
          OracleNativeExpressionReads τ live e := by
        have hIn := hKeep (hPackedLive n (by positivity) (by exact_mod_cast hnB))
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hL0,hn]
        exact hIn
      rw [hEq] at hRun ⊢
      have hDstSep : Apart scratch (M+k) (ordered+(M+k)*n) (M+k) := by
        simp only [Apart] at hOrderScratch ⊢; omega
      obtain ⟨fin,hTr,_⟩ := oracleLightWalshPackedMaskLocator_initialized (r := live) (Q n)
        hBits hLists hPowersτ hPow hScratch hPowScratch hDstSep hSpace hOne hBound
        (pcInvDense_mono hPowLive hKeep) hRun
      obtain ⟨_,_,hFr⟩ := pcInvMeets_post (walshPackedMaskLocator_meets (d := d+1) (Q n) hLocator
        hBits hLists hDepth hPowersτ hPow hScratch (by omega) hPowScratch hDstSep hSpace hOne
        hBound) hLocator hRun
      refine ⟨hReads,fin,hTr,Set.empty_subset _,fun z h1 h2 => ?_⟩
      exact (hFr z h2 (by simp only [Outside] at h1 ⊢; omega)).trans (hInv z h1 h2))
  cases hRet with | set hRet =>
  exact ⟨final,.seq hT (.set hRet (by trivial))⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialization of the packed inversion driver

`pcPackedInversesInit_proof` proves `PCPackedInversesInit`. The ordered-site decoder is tracked
with the mask and power words; its functional specification
(`oracleLightPhysicalRegionalOrderedSites_meets`) then supplies the in-range site words that the
restriction reader dereferences. The inverse side reads only live regions.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem pcPackedInversesInit_proof : PCPackedInversesInit := by
  intro lim P d entry pSites pLocator pBits pLists pRestrictInvert pRestrictCatalog pRestrict
    pRestrictRow pInvertCatalog pInverse pRow pEntry pPrepare pBasis pDet pStage pFind pChooseSwap
    pSwap pCopy pEliminate pAdd dst src work scratch M k blocks source ordered packed powers
    siteScratch μ Γ Q he hSiteCode hLocator hBits hLists hRestrictInvert hRestrictCatalog hRestrict
    hRestrictRow hInvertCatalog hInverse hRowCode hEntry hPrep hBasis hDet hStage hFind hChooseSwap
    hSwap hCopy hEliminate hAdd hDepth hDst hSrc hBlocks hWork hScratch hSpace hOne hWidth hDstWork
    hDstScratch hSrcDst hSrcWork hSrcScratch hWorkScratch hSource hOrder hSourceSep hOrderSep hCols
    hProduct hΓ hPacked hPowerRoom hSiteScratch hPackOrder hPackScratch hPowOrder hPowScratch
    hOrderScratch hΓOrder hΓScratch hBound hPowers hMask live out t lPacked lPowers lSiteScratch
    lOrdered lSource lSrc lDst lWork lScratch h
  -- the inverse side
  have hEntryI := pcInvEntry_init (lim := lim) hPrep hBasis hDet hStage hFind hChooseSwap hSwap
    hCopy hEliminate hAdd
  have hRowI := pcInvRow_init hEntry hEntryI
  have hMatI := pcInvMatrix_init hRowCode hRowI
  have hCatI := pcInvCatalog_init hInverse hMatI
  unfold oracleLightPhysicalRegionalPackedInversesBody at h ⊢
  cases h with | seq hC1 hC2 =>
  cases hC1 with | @call _ _ sites _ _ _ _ tS hArgs1 hCode1 hDepth1 hRun1 =>
  rw [hSiteCode,Option.some.injEq] at hCode1
  subst hCode1
  have hEq1 : [v 0,v 1,v 2,v 3,v 4,v 5,v 6].map (·.val (⟨frame [packed,powers,siteScratch,ordered,
      M,k,blocks,source,src,dst,work,scratch],μ⟩ : State)) =
      [(packed : ℤ),(powers : ℤ),(siteScratch : ℤ),(ordered : ℤ),(M : ℤ),(k : ℤ),(blocks : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEq1] at hRun1
  obtain ⟨r1,hT1⟩ := pcInvOrderedSites_init (r := live) Q hLocator hBits hLists (by omega)
    hPowerRoom hSiteScratch hOrder hPackOrder hPackScratch hPowOrder hPowScratch hOrderScratch
    hSpace hOne hBound hPowers hMask lPacked lPowers hRun1
  obtain ⟨_,hSiteVals,_⟩ := pcInvMeets_post
    (oracleLightPhysicalRegionalOrderedSites_meets (d := d+1) Q hSiteCode hLocator hBits hLists
      (by omega) hPacked hPowerRoom hSiteScratch hOrder hPackOrder hPackScratch hPowOrder
      hPowScratch hOrderScratch hSpace hOne hCols hBound hPowers hMask) hSiteCode hRun1
  rw [← hEq1] at hT1
  cases hC2 with | call hArgs2 hCode2 hDepth2 hRun2 =>
  rw [hRestrictInvert,Option.some.injEq] at hCode2
  subst hCode2
  have hEq2 : [v 7,v 4 +' v 5,v 4,v 3,v 8,v 6,v 9,v 10,v 11].map (·.val (⟨Function.update
      (frame [(packed : ℤ),powers,siteScratch,ordered,M,k,blocks,source,src,dst,work,scratch]) 12
      (sites.loc 0),sites.mem⟩ : State)) =
      [(source : ℤ),((M+k : ℕ) : ℤ),(M : ℤ),(ordered : ℤ),(src : ℤ),(blocks : ℤ),(dst : ℤ),
        (work : ℤ),(scratch : ℤ)] := by
    simp [Expr.val,Op.eval,frame,Function.update_of_ne]
  rw [hEq2] at hRun2
  have hk := pcInvDense_mono lWork hT1.keeps
  obtain ⟨r2,hT2⟩ := pcInvRestrictInvert_init (cols := M+k) hRestrictCatalog hRestrict hRestrictRow
    hInvertCatalog hCatI hRun2
    (pcInvDense_mono lSource hT1.keeps) (pcInvDense_mono lOrdered hT1.keeps)
    (pcInvDense_mono lSrc hT1.keeps) (pcInvDense_sub hk le_rfl (by omega)) (by omega) hOrderSep
    (by
      intro b hb i hi
      rw [hSiteVals b hb ⟨i,hi⟩]
      exact ⟨by positivity,by exact_mod_cast (Fin.isLt _)⟩)
  rw [← hEq2] at hT2
  exact ⟨r2,.seq (.call hArgs1 (by simp [OracleNativeExpressionReads]) hSiteCode hDepth1 hT1)
    (.call hArgs2 (by simp [OracleNativeExpressionReads]) hRestrictInvert hDepth2 hT2)⟩

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# T-init-2, part A: initialized runs of the inverse decoder and the cap scan

Leaves of the catalog table builder: the frequency factor (register-only reads), the
frequency factor driver (reads the power table), the sign conversion (reads scratch),
the inverse decoder, and the retained-cap scan (reads cap records, masks and scratch).
Every read lands in a region that is live on entry; the live set only grows.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- Memory agrees with `μ` away from the cells `base+i`, `0 ≤ i < n`. -/
def pcTabFrame (base n : ℤ) (μ μ' : ℕ → ℤ) : Prop :=
  ∀ z : ℕ, (∀ i : ℤ, 0 ≤ i → i < n → (base+i).toNat ≠ z) → μ' z = μ z

theorem pcTabFrame.trans {base n : ℤ} {μ μ' μ'' : ℕ → ℤ}
    (h₁ : pcTabFrame base n μ μ') (h₂ : pcTabFrame base n μ' μ'') : pcTabFrame base n μ μ'' :=
  fun z hz => (h₂ z hz).trans (h₁ z hz)

theorem pcTabFrame.rfl' {base n : ℤ} {μ : ℕ → ℤ} : pcTabFrame base n μ μ := fun _ _ => rfl

/-- The frequency factor stores one sign at `a.loc 2`; it reads registers only. -/
theorem pcTabFactor_initialized {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshFrequencyFactorBody a b t) :
    ∃ r', OracleNativeInitializedExec lim P d walshFrequencyFactorBody a b t r r' ∧
      ∀ z, z ≠ (a.loc 2).toNat → b.mem z = a.mem z := by
  unfold walshFrequencyFactorBody at h ⊢
  cases h with
  | iteTrue hs hc hb =>
    cases hb with | seq hSt hSet =>
    cases hSt with | store h1 h2 h3 =>
    cases hSet with | set h4 =>
    exact ⟨_,.iteTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
      (.seq (.store h1 h2 h3 (by simp [OracleNativeExpressionReads])
        (by simp [OracleNativeExpressionReads])) (.set h4 (by simp [OracleNativeExpressionReads]))),
      fun z hz => by simp [Expr.val] at hz ⊢; exact Function.update_of_ne hz ..⟩
  | iteFalse hs hc hb =>
    cases hb with | store h1 h2 h3 =>
    exact ⟨_,.iteFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
      (.store h1 h2 h3 (by simp [OracleNativeExpressionReads])
        (by simp [OracleNativeExpressionReads])),
      fun z hz => by simp [Expr.val] at hz ⊢; exact Function.update_of_ne hz ..⟩

/-- The factor driver reads `powers+i` and writes `dst+i` for `i < bits`
(frame `[w,dst,powers,bits]`). -/
theorem pcTabFactors_initialized {lim : Limits} {P : Program} {d t pFactor : ℕ}
    {a b : State} {r : Set ℤ}
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (h : Exec lim P d (walshFrequencyFactorsBody pFactor) a b t)
    (hPow : OracleWalshInitializedRange r (a.loc 2) (a.loc 3)) :
    ∃ r', OracleNativeInitializedExec lim P d (walshFrequencyFactorsBody pFactor) a b t r r' ∧
      pcTabFrame (a.loc 1) (a.loc 3) a.mem b.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (k 0 <' v 3) (.set 3 (v 3 -' k 1) ;;
        .call pFactor [v 0,M (v 2 +' v 3),v 1 +' v 3] 0))
      (live : Set ℤ) (hLive : r ⊆ live)
      (h1 : before.loc 1 = a.loc 1) (h2 : before.loc 2 = a.loc 2)
      (h3 : before.loc 3 ≤ a.loc 3)
      (hMem : pcTabFrame (a.loc 1) (a.loc 3) a.mem before.mem) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work live r' ∧
        pcTabFrame (a.loc 1) (a.loc 3) a.mem after.mem := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hPos : 0 < before.loc 3 := by simpa [Cond.Holds,Expr.val] using hCond
      cases hStep with | seq hDec hCall =>
      cases hDec with | set hDec =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hFactor,Option.some.injEq] at hLink
      cases hLink
      obtain ⟨ready,hTrace,hFr⟩ := pcTabFactor_initialized (r := live) hSub
      have hRead : OracleNativeExpressionReads
          { before with loc := Function.update before.loc 3 ((v 3 -' k 1).val before) } live
          (M (v 2 +' v 3)) := by
        have := hLive (hPow (before.loc 3 - 1) (by omega) (by omega))
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h2] using this
      have hCallTrace := OracleNativeInitializedExec.call (x := 0) hArgs
        (by simpa [OracleNativeExpressionReads] using hRead) hFactor hDepth hTrace
      obtain ⟨final,hTail,hEnd⟩ := ih rfl ready (hLive.trans hTrace.keeps)
        (by simpa using h1) (by simpa using h2) (by simp [Expr.val,Op.eval]; omega)
        (by
          refine hMem.trans ?_
          intro z hz
          refine hFr z ?_
          have := hz (before.loc 3 - 1) (by omega) (by omega)
          exact Ne.symm (by simpa [frame,Expr.val,Op.eval,h1] using this))
      exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]) (.seq (.set hDec (by simp [OracleNativeExpressionReads]))
          hCallTrace) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshFrequencyFactorsBody at h ⊢
  exact loop h rfl r subset_rfl rfl rfl le_rfl pcTabFrame.rfl'

/-- The sign conversion reads and writes `dst+i` for `i < bits` (frame `[dst,bits]`). -/
theorem pcTabSigns_initialized {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshSignsToBitsBody a b t)
    (hDst : OracleWalshInitializedRange r (a.loc 0) (a.loc 1)) :
    ∃ r', OracleNativeInitializedExec lim P d walshSignsToBitsBody a b t r r' ∧
      pcTabFrame (a.loc 0) (a.loc 1) a.mem b.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (v 2 <' v 1) (.ite (M (v 0 +' v 2) <' k 0)
        (.store (v 0 +' v 2) (k 1)) (.store (v 0 +' v 2) (k 0)) ;; .set 2 (v 2 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (h0 : before.loc 0 = a.loc 0) (h1 : before.loc 1 = a.loc 1) (h2 : 0 ≤ before.loc 2)
      (hMem : pcTabFrame (a.loc 0) (a.loc 1) a.mem before.mem) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work live r' ∧
        pcTabFrame (a.loc 0) (a.loc 1) a.mem after.mem := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 2 < a.loc 1 := by simpa [Cond.Holds,Expr.val,h1] using hCond
      have hIn : a.loc 0 + before.loc 2 ∈ live := hLive (hDst _ h2 hLt)
      have hRead : OracleNativeExpressionReads before live (M (v 0 +' v 2)) := by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h0] using hIn
      have hCondR : OracleNativeConditionReads before live (M (v 0 +' v 2) <' k 0) :=
        ⟨hRead,trivial⟩
      have hFr : ∀ z, (∀ i : ℤ, 0 ≤ i → i < a.loc 1 → (a.loc 0+i).toNat ≠ z) →
          (a.loc 0 + before.loc 2).toNat ≠ z := fun z hz => hz _ h2 hLt
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      cases hBody with
      | iteTrue hs hc hSt =>
        cases hSt with | store s1 s2 s3 =>
        obtain ⟨final,hTail,hEnd⟩ := ih rfl _ (hLive.trans (Set.subset_insert _ _))
          (by simpa using h0) (by simpa using h1) (by simp [Expr.val,Op.eval]; omega)
          (by
            refine hMem.trans ?_
            intro z hz
            have := hFr z hz
            simp only [Expr.val,Op.eval,h0] at this ⊢
            exact Function.update_of_ne (Ne.symm this) ..)
        exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.iteTrue hs hc hCondR
            (.store s1 s2 s3 (by simp [OracleNativeExpressionReads]) trivial))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
      | iteFalse hs hc hSt =>
        cases hSt with | store s1 s2 s3 =>
        obtain ⟨final,hTail,hEnd⟩ := ih rfl _ (hLive.trans (Set.subset_insert _ _))
          (by simpa using h0) (by simpa using h1) (by simp [Expr.val,Op.eval]; omega)
          (by
            refine hMem.trans ?_
            intro z hz
            have := hFr z hz
            simp only [Expr.val,Op.eval,h0] at this ⊢
            exact Function.update_of_ne (Ne.symm this) ..)
        exact ⟨final,.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.iteFalse hs hc hCondR
            (.store s1 s2 s3 (by simp [OracleNativeExpressionReads]) trivial))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshSignsToBitsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hFr⟩ := loop hLoop rfl r subset_rfl (by simp) (by simp) (by simp [Expr.val])
    pcTabFrame.rfl'
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by simp [OracleNativeExpressionReads])) hTrace)
    (.set hRet (by simp [OracleNativeExpressionReads])),hFr⟩

/-- The inverse decoder (frame `[w,scratch,powers,bits,matrix]`) reads the power table,
the scratch column and the matrix rows; it writes only the scratch column. -/
theorem pcTabDecode_initialized {lim : Limits} {P : Program}
    {d t pFactors pFactor pConvert pRank pRow : ℕ} {a b : State} {r : Set ℤ}
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (walshInverseDecodeBody pFactors pConvert pRank) a b t)
    (hS : OracleWalshInitializedRange r (a.loc 1) (a.loc 3))
    (hP : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      OracleWalshInitializedRange r (a.loc 4+i*a.loc 3) (a.loc 3)) :
    ∃ r', OracleNativeInitializedExec lim P d (walshInverseDecodeBody pFactors pConvert pRank)
      a b t r r' ∧ pcTabFrame (a.loc 1) (a.loc 3) a.mem b.mem := by
  have reg (σ : State) (live : Set ℤ) (es : List Expr)
      (hes : ∀ e ∈ es, oracleNativeRegisterExpr e = true) :
      ∀ e ∈ es, OracleNativeExpressionReads σ live e :=
    fun e he => oracleNativeRegisterExpr_reads (hes e he) σ live
  unfold walshInverseDecodeBody at h ⊢
  cases h with | seq c1 h =>
  cases h with | seq c2 h =>
  cases h with | seq c3 h =>
  cases h with | seq c4 h =>
  cases h with | seq c5 c6 =>
  -- first factor expansion
  cases c1 with | call a1 l1 d1 s1 =>
  rw [hFactors,Option.some.injEq] at l1
  cases l1
  obtain ⟨r1,t1,f1⟩ := pcTabFactors_initialized hFactor s1 (by simpa [frame,Expr.val] using hP)
  -- first conversion
  cases c2 with | call a2 l2 d2 s2 =>
  rw [hConvert,Option.some.injEq] at l2
  cases l2
  obtain ⟨r2,t2,f2⟩ := pcTabSigns_initialized (r := r1) s2
    (by simpa [frame,Expr.val] using hS.mono t1.keeps)
  -- rank
  cases c3 with | call a3 l3 d3 s3 =>
  rw [hRank,Option.some.injEq] at l3
  cases l3
  obtain ⟨t3,f3⟩ := oracleLightWalshLocatorRank_initialized (r := r2) hRow
    (by simpa [frame,Expr.val,Function.update_of_ne] using hS.mono (t1.keeps.trans t2.keeps))
    (by
      intro i hi hb
      have := hRows i hi (by simpa [frame,Expr.val,Function.update_of_ne] using hb)
      simpa [frame,Expr.val,Function.update_of_ne] using this.mono (t1.keeps.trans t2.keeps)) s3
  -- second factor expansion
  cases c4 with | call a4 l4 d4 s4 =>
  rw [hFactors,Option.some.injEq] at l4
  cases l4
  obtain ⟨r4,t4,f4⟩ := pcTabFactors_initialized (r := r2) hFactor s4
    (by simpa [frame,Expr.val,Function.update_of_ne] using hP.mono (t1.keeps.trans t2.keeps))
  -- second conversion
  cases c5 with | call a5 l5 d5 s5 =>
  rw [hConvert,Option.some.injEq] at l5
  cases l5
  obtain ⟨r5,t5,f5⟩ := pcTabSigns_initialized (r := r4) s5
    (by simpa [frame,Expr.val,Function.update_of_ne] using
      hS.mono (t1.keeps.trans (t2.keeps.trans t4.keeps)))
  cases c6 with | set a6 =>
  refine ⟨r5,.seq (.call a1 (reg _ _ _ (by decide)) hFactors d1 t1)
    (.seq (.call a2 (reg _ _ _ (by decide)) hConvert d2 t2)
    (.seq (.call a3 (reg _ _ _ (by decide)) hRank d3 t3)
    (.seq (.call a4 (reg _ _ _ (by decide)) hFactors d4 t4)
    (.seq (.call a5 (reg _ _ _ (by decide)) hConvert d5 t5)
      (.set a6 (by simp [OracleNativeExpressionReads])))))),?_⟩
  simp only [frame,Expr.val,List.map,List.getD_cons_succ,List.getD_cons_zero,
    Function.update_of_ne (show (1:ℕ) ≠ 5 by decide),
    Function.update_of_ne (show (3:ℕ) ≠ 5 by decide),
    Function.update_of_ne (show (1:ℕ) ≠ 6 by decide),
    Function.update_of_ne (show (3:ℕ) ≠ 6 by decide)]
    at f1 f2 f3 f4 f5 ⊢
  exact f1.trans (f2.trans (fun z _ => by rw [f3]) |>.trans (f4.trans f5))

/-- Statements without stores or calls. -/
def pcTabPure : Stmt → Bool
  | .skip | .set _ _ => true
  | .store _ _ | .call _ _ _ => false
  | .seq s t => pcTabPure s && pcTabPure t
  | .ite _ s t => pcTabPure s && pcTabPure t
  | .while _ s => pcTabPure s

theorem pcTabPure_mem {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State}
    (h : Exec lim P d s a b t) (hs : pcTabPure s = true) : b.mem = a.mem := by
  induction h with
  | skip | set => rfl
  | store => simp [pcTabPure] at hs
  | call => simp [pcTabPure] at hs
  | seq _ _ ih₁ ih₂ =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact (ih₂ hs.2).trans (ih₁ hs.1)
  | iteTrue _ _ _ ih =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact ih hs.1
  | iteFalse _ _ _ ih =>
    simp only [pcTabPure,Bool.and_eq_true] at hs
    exact ih hs.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ =>
    exact (ih₂ hs).trans (ih₁ (by simpa [pcTabPure] using hs))

/-- The retained-cap scan (frame `[scratch,count,bits,rows]`) reads each cap record, the
mask it points to and the scratch column; it writes nothing. -/
theorem pcTabCaps_initialized {lim : Limits} {P : Program} {d t pCount : ℕ}
    {a b : State} {r : Set ℤ}
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalRetainedCapsBody pCount) a b t)
    (hS : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hRec : OracleWalshInitializedRange r (a.loc 3) (2*a.loc 1))
    (hMask : ∀ j : ℤ, 0 ≤ j → j < a.loc 1 →
      OracleWalshInitializedRange r (a.mem (a.loc 3+2*j).toNat) (a.loc 2)) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRetainedCapsBody pCount)
      a b t r r ∧ b.mem = a.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (v 6 <' v 1)
        ((.call pCount [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1] 5 ;;
          .ite (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) (.set 4 (k 0)) .skip ;;
          .set 5 (k 0)) ;; .set 6 (v 6 +' k 1)))
      (hLoc : ∀ j < 4, before.loc j = a.loc j) (h6 : 0 ≤ before.loc 6)
      (hMem : before.mem = a.mem) :
      OracleNativeInitializedExec lim P dep code before after work r r ∧ after.mem = a.mem := by
    induction hRun with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨.whileFalse hSafe hStop (by simp [OracleNativeConditionReads,
        OracleNativeExpressionReads]),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have h0 := hLoc 0 (by decide)
      have h1 := hLoc 1 (by decide)
      have h2 := hLoc 2 (by decide)
      have h3 := hLoc 3 (by decide)
      have hLt : before.loc 6 < a.loc 1 := by simpa [Cond.Holds,Expr.val,h1] using hCond
      have hR0 : a.loc 3 + 2*before.loc 6 ∈ r := hRec _ (by omega) (by omega)
      have hR1 : a.loc 3 + 2*before.loc 6 + 1 ∈ r := by
        have := hRec (2*before.loc 6+1) (by omega) (by omega)
        rwa [← add_assoc] at this
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      cases hBody with | seq hCall hRest =>
      cases hRest with | seq hIte hZero =>
      cases hZero with | set hZero =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hCount,Option.some.injEq] at hLink
      cases hLink
      have hSubMem := pcTabPure_mem hSub (by decide)
      have hTrace := walshRegionalCount_initialized (r := r) hSub (by
        intro i hi hb
        simp only [frame,Expr.val,Op.eval,List.map,List.getD_cons_succ,List.getD_cons_zero,
          h0,h2,h3,hMem] at hb ⊢
        exact ⟨hMask _ h6 hLt i hi hb,hS i hi hb⟩)
      have hReadArgs : ∀ e ∈ [v 0,M (v 3 +' k 2 *' v 6),v 2,k 1],
          OracleNativeExpressionReads before r e := by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval,h3] using hR0
      have hCallTrace :=
        OracleNativeInitializedExec.call (x := 5) hArgs hReadArgs hCount hDepth hTrace
      have hCondR (σ : State) (hσ3 : σ.loc 3 = a.loc 3) (hσ6 : σ.loc 6 = before.loc 6) :
          OracleNativeConditionReads σ r (M (v 3 +' k 2 *' v 6 +' k 1) <' v 5) := by
        simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,
          hσ3,hσ6] using hR1
      cases hIte with
      | iteTrue hs hc hSet =>
        cases hSet with | set hSet =>
        obtain ⟨hTail,hEnd⟩ := ih rfl
          (fun j hj => by
            have : j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 := by omega
            simp [Function.update_of_ne this.1,Function.update_of_ne this.2.1,
              Function.update_of_ne this.2.2,hLoc j hj])
          (by simp [Expr.val,Op.eval]; omega) (by simpa using hSubMem.trans hMem)
        exact ⟨.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.seq hCallTrace (.seq (.iteTrue hs hc
            (hCondR _ (by simp [Function.update_of_ne,h3]) (by simp [Function.update_of_ne]))
            (.set hSet (by simp [OracleNativeExpressionReads])))
            (.set hZero (by simp [OracleNativeExpressionReads]))))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
      | iteFalse hs hc hSkip =>
        cases hSkip
        obtain ⟨hTail,hEnd⟩ := ih rfl
          (fun j hj => by
            have : j ≠ 5 ∧ j ≠ 6 := by omega
            simp [Function.update_of_ne this.1,Function.update_of_ne this.2,hLoc j hj])
          (by simp [Expr.val,Op.eval]; omega) (by simpa using hSubMem.trans hMem)
        exact ⟨.whileTrue hSafe hCond (by simp [OracleNativeConditionReads,
          OracleNativeExpressionReads]) (.seq (.seq hCallTrace (.seq (.iteFalse hs hc
            (hCondR _ (by simp [Function.update_of_ne,h3]) (by simp [Function.update_of_ne])) .skip)
            (.set hZero (by simp [OracleNativeExpressionReads]))))
            (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hEnd⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalRetainedCapsBody Stmt.for at h ⊢
  cases h with | seq hOne h =>
  cases hOne with | set hOne =>
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨hTrace,hMem⟩ := loop hLoop rfl
    (fun j hj => by
      have : j ≠ 4 ∧ j ≠ 6 := by omega
      simp [Function.update_of_ne this.1,Function.update_of_ne this.2])
    (by simp [Expr.val]) rfl
  cases hRet with | set hRet =>
  exact ⟨.seq (.set hOne (by simp [OracleNativeExpressionReads]))
    (.seq (.seq (.set hZero (by simp [OracleNativeExpressionReads])) hTrace)
      (.set hRet (by simp [OracleNativeExpressionReads]))),hMem⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# T-init-2, part B: the address evaluator, the table builder and the catalog loop

The address evaluator reads its six-word context, runs the decoder (which writes only the
scratch column) and the cap scan. The table builder is the ordinal-row loop with a callee
that may write outside a kept region (`pcTabTranslation_initialized`, the scratch-writing
analogue of `oracleLightWalshTranslationTable_initialized`). The catalog loop gives each
block its table row and context. Together they prove `PCCatalogTablesInit`.
-/

namespace APSPResearch
namespace Frontier

open Light

theorem pcTabFrame.outside {base n z : ℕ} {μ μ' : ℕ → ℤ}
    (h : pcTabFrame (base : ℤ) (n : ℤ) μ μ') (hz : Outside base n z) : μ' z = μ z :=
  h z fun i hi hb => by unfold Outside at hz; omega

/-- The address evaluator (frame `[_,_,w,ctx]`) reads the context `ctx..ctx+5`, then the
decoder and cap-scan inputs; it writes only the scratch column. -/
theorem pcTabAddress_initialized {lim : Limits} {P : Program}
    {d t pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M scratch powers matrix count rows ctx : ℕ} {mask : ℕ → ℕ} {a b : State} {r : Set ℤ}
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (oracleLightPhysicalRegionalAddressBody pDecode pCaps) a b t)
    (hA3 : a.loc 3 = (ctx : ℤ))
    (hCtx : Seg a.mem ctx [scratch,powers,M,matrix,count,rows])
    (hRecs : ∀ j < count, a.mem (rows+2*j) = (mask j : ℤ))
    (hCtxApart : Apart scratch M ctx 6) (hRowsApart : Apart scratch M rows (2*count))
    (hCtxL : OracleWalshInitializedRange r ctx 6)
    (hSL : OracleWalshInitializedRange r scratch M)
    (hPL : OracleWalshInitializedRange r powers M)
    (hML : OracleWalshInitializedRange r matrix ((M*M : ℕ) : ℤ))
    (hRL : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hMaskL : ∀ j < count, OracleWalshInitializedRange r (mask j) M) :
    ∃ r', OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalAddressBody pDecode pCaps)
      a b t r r' ∧ pcTabFrame scratch M a.mem b.mem := by
  have hc (j : ℕ) (hj : j < 6) : a.mem ((ctx : ℤ)+j).toNat =
      [(scratch : ℤ),powers,M,matrix,count,rows].getD j 0 := by
    rw [show ((ctx : ℤ)+j).toNat = ctx+j by omega]
    have := hCtx j (by simpa using hj)
    rw [this]
    interval_cases j <;> rfl
  have h0 := hc 0 (by decide)
  have h0' : a.mem ctx = scratch := by simpa using hCtx 0 (by simp)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat,Nat.cast_one,List.getD_cons_zero,
    List.getD_cons_succ] at h0 h1 h2 h3 h4 h5
  have hcl (j : ℕ) (hj : j < 6) : (ctx : ℤ)+j ∈ r := hCtxL j (by omega) (by omega)
  unfold oracleLightPhysicalRegionalAddressBody at h ⊢
  cases h with | seq c1 c2 =>
  cases c1 with | call a1 l1 d1 s1 =>
  rw [hDecoder,Option.some.injEq] at l1
  cases l1
  have hArgs1 : [v 2,Light.M (v 3),Light.M (v 3 +' k 1),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 3)].map (·.val a) =
      [a.loc 2,(scratch : ℤ),powers,M,matrix] := by
    have e0 : a.mem ((ctx : ℤ)).toNat = scratch := by simpa using h0
    simp only [List.map,Expr.val,Op.eval,hA3,e0,Nat.cast_one,Nat.cast_ofNat,h1,h2,h3]
  rw [hArgs1] at s1
  obtain ⟨r1,t1,f1⟩ := pcTabDecode_initialized hFactors hFactor hConvert hRank hRow s1
    (by simpa [frame] using hSL) (by simpa [frame] using hPL)
    (by
      intro i hi hb
      simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at hb ⊢
      intro j hj hjb
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hn : n < M := by exact_mod_cast hb
      have hm : m < M := by exact_mod_cast hjb
      have hlt : n*M+m < M*M := by nlinarith
      have := hML ((n*M+m : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt)
      simpa [add_assoc] using this)
  simp only [frame,List.getD_cons_succ,List.getD_cons_zero] at f1
  rw [← hArgs1] at t1
  have hReads1 : ∀ e ∈ [v 2,Light.M (v 3),Light.M (v 3 +' k 1),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 3)],
      OracleNativeExpressionReads a r e := by
    have := hcl 0 (by decide); have := hcl 1 (by decide); have := hcl 2 (by decide)
    have := hcl 3 (by decide)
    simp_all [OracleNativeExpressionReads,Expr.val,Op.eval]
  have T1 := OracleNativeInitializedExec.call (x := 4) a1 hReads1 hDecoder d1 t1
  -- memory after the decoder
  set σ1 : State := ⟨Function.update a.loc 4 _,_⟩ with hσ1
  have hKeepCtx (j : ℕ) (hj : j < 6) : σ1.mem ((ctx : ℤ)+j).toNat = a.mem ((ctx : ℤ)+j).toNat := by
    rw [show ((ctx : ℤ)+j).toNat = ctx+j by omega]
    exact f1.outside (by unfold Apart at hCtxApart; unfold Outside; omega)
  have hσ3 : σ1.loc 3 = (ctx : ℤ) := by simp [hσ1,Function.update_of_ne,hA3]
  cases c2 with | call a2 l2 d2 s2 =>
  rw [hCaps,Option.some.injEq] at l2
  cases l2
  have hArgs2 : [Light.M (v 3),Light.M (v 3 +' k 4),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 5)].map (·.val σ1) =
      [(scratch : ℤ),count,M,rows] := by
    have k0 := hKeepCtx 0 (by decide); have k2 := hKeepCtx 2 (by decide)
    have k4 := hKeepCtx 4 (by decide); have k5 := hKeepCtx 5 (by decide)
    simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat] at k0 k2 k4 k5
    simp only [List.map,Expr.val,Op.eval,hσ3,Nat.cast_ofNat,k0,k2,k4,k5,h0,h2,h4,h5]
  rw [hArgs2] at s2
  obtain ⟨t2,m2⟩ := pcTabCaps_initialized (r := r1) hCount s2
    (by simpa [frame] using hSL.mono t1.keeps)
    (by simpa [frame] using hRL.mono t1.keeps)
    (by
      intro j hj hjb
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hn : n < count := by simpa [frame] using hjb
      have hEq : σ1.mem ((rows : ℤ)+2*(n : ℤ)).toNat = (mask n : ℤ) := by
        rw [show ((rows : ℤ)+2*(n : ℤ)).toNat = rows+2*n by omega]
        rw [f1.outside (by unfold Apart at hRowsApart; unfold Outside; omega)]
        exact hRecs n hn
      simpa [frame,hEq] using (hMaskL n hn).mono t1.keeps)
  rw [← hArgs2] at t2
  have hReads2 : ∀ e ∈ [Light.M (v 3),Light.M (v 3 +' k 4),Light.M (v 3 +' k 2),
      Light.M (v 3 +' k 5)],
      OracleNativeExpressionReads σ1 r1 e := by
    have := t1.keeps (hcl 0 (by decide)); have := t1.keeps (hcl 2 (by decide))
    have := t1.keeps (hcl 4 (by decide)); have := t1.keeps (hcl 5 (by decide))
    simp_all [OracleNativeExpressionReads,Expr.val,Op.eval]
  exact ⟨r1,.seq T1 (.call a2 hReads2 hCaps d2 t2),fun z hz => by simp only [m2]; exact f1 z hz⟩

/-- The ordinal-row loop when the callee may write outside a kept region: each callee run
is initialized and preserves the kept cells. -/
theorem pcTabTranslation_initialized
    {lim : Limits} {P : Program} {d t pRoute : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hRoute : P[pRoute]? = some callee)
    (h : Exec lim P d (walshTranslationTableBody pRoute) a b t)
    (hSearch : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ mem after work live, r ⊆ live →
      (∀ z, keep z → mem z = a.mem z) →
      Exec lim P (d+1) callee ⟨frame [a.loc 2,a.loc 3,i,a.loc 4],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame [a.loc 2,a.loc 3,i,a.loc 4],mem⟩ after work live final ∧
        ∀ z, keep z → after.mem z = mem z) :
    ∃ final, OracleNativeInitializedExec lim P d (walshTranslationTableBody pRoute) a b t r final ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  let body := .call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 5 <' v 1) (body ;; .set 5 (v 5 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j ≠ 5, j ≠ 6 → before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 5)
      (hStable : ∀ z, keep z → before.mem z = a.mem z) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        (∀ z, keep z → after.mem z = a.mem z) := by
    induction hRun generalizing live with
    | @whileFalse dep before c step hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by trivial),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 5 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide) (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j ≠ 5) (hk : j ≠ 6) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by simp [body,hj,hk])).trans (hLoc j hj hk)
      cases hStep with | seq hBody hInc =>
      change Exec lim P dep
        (.call pRoute [v 2,v 3,v 5,v 4] 6 ;; .store (v 0 +' v 5) (v 6)) _ _ _ at hBody
      cases hBody with | seq hCall hStore =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hRoute,Option.some.injEq] at hLink
      cases hLink
      subst dep
      have hArgsEq : [v 2,v 3,v 5,v 4].map (·.val before) =
          [a.loc 2,a.loc 3,before.loc 5,a.loc 4] := by
        simp [Expr.val,hLoc 2 (by decide) (by decide),hLoc 3 (by decide) (by decide),
          hLoc 4 (by decide) (by decide)]
      rw [hArgsEq] at hSub
      obtain ⟨ready,hTrace,hKept⟩ := hSearch _ hIndex hLt _ _ _ live hLive hStable hSub
      cases hStore with | store hs0 hs1 hs2 =>
      cases hInc with | set hSet =>
      have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := ready)
        hs0 hs1 hs2 (by trivial) (by trivial)
      obtain ⟨final,hTail,hPreserved⟩ := ih rfl rfl _
        (hLive.trans (hTrace.keeps.trans hStored.keeps))
        hFixed (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz
          simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 6),
            Function.update_of_ne (by decide : 5 ≠ 6),hLoc 0 (by decide) (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hKept z hz]
          exact hStable z hz)
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRoute hDepth
          (by rwa [hArgsEq])) hStored) (.set hSet (by trivial))) hTail,hPreserved⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshTranslationTableBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hPreserved⟩ := loop hLoop rfl rfl r Set.Subset.rfl
    (fun j hj _ => by simp [Function.update_of_ne hj]) (by simp [Expr.val]) (fun _ _ => rfl)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial)),hPreserved⟩

/-- One block's table row (frame `[dst,2^M,_,_,ctx]`): writes only `dst..dst+2^M` and
the scratch column. -/
theorem pcTabBuild_initialized {lim : Limits} {P : Program}
    {d t pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow
      M scratch powers matrix count rows ctx dst : ℕ} {mask : ℕ → ℕ} {a b : State} {r : Set ℤ}
    (hEval : P[pEval]? = some (oracleLightPhysicalRegionalAddressBody pDecode pCaps))
    (hCaps : P[pCaps]? = some (oracleLightPhysicalRegionalRetainedCapsBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDecoder : P[pDecode]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d (walshTranslationTableBody pEval) a b t)
    (hA0 : a.loc 0 = (dst : ℤ)) (hA1 : a.loc 1 = ((2^M : ℕ) : ℤ)) (hA4 : a.loc 4 = (ctx : ℤ))
    (hCtx : Seg a.mem ctx [scratch,powers,M,matrix,count,rows])
    (hRecs : ∀ j < count, a.mem (rows+2*j) = (mask j : ℤ))
    (hCtxApart : Apart scratch M ctx 6) (hRowsApart : Apart scratch M rows (2*count))
    (hCtxDst : Apart dst (2^M) ctx 6) (hRowsDst : Apart dst (2^M) rows (2*count))
    (hCtxL : OracleWalshInitializedRange r ctx 6)
    (hSL : OracleWalshInitializedRange r scratch M)
    (hPL : OracleWalshInitializedRange r powers M)
    (hML : OracleWalshInitializedRange r matrix ((M*M : ℕ) : ℤ))
    (hRL : OracleWalshInitializedRange r rows ((2*count : ℕ) : ℤ))
    (hMaskL : ∀ j < count, OracleWalshInitializedRange r (mask j) M) :
    ∃ r', OracleNativeInitializedExec lim P d (walshTranslationTableBody pEval) a b t r r' ∧
      ∀ z, Outside dst (2^M) z → Outside scratch M z → b.mem z = a.mem z := by
  let keep : ℕ → Prop := fun z => Outside dst (2^M) z ∧ Outside scratch M z
  obtain ⟨final,hTrace,hKeep⟩ := pcTabTranslation_initialized keep
    (by
      intro i hi hb z hz
      rw [hA0]
      rw [hA1] at hb
      have := hz.1
      unfold Outside at this
      omega) hEval h
    (by
      intro i hi hb mem after work live hLive hStable hRun
      have hCtx' : Seg mem ctx [scratch,powers,M,matrix,count,rows] := by
        intro j hj
        have hj' : j < 6 := by simpa using hj
        rw [hStable _ ⟨by unfold Apart at hCtxDst; unfold Outside; omega,
          by unfold Apart at hCtxApart; unfold Outside; omega⟩]
        exact hCtx j hj
      have hRecs' : ∀ j < count, mem (rows+2*j) = (mask j : ℤ) := by
        intro j hj
        rw [hStable _ ⟨by unfold Apart at hRowsDst; unfold Outside; omega,
          by unfold Apart at hRowsApart; unfold Outside; omega⟩]
        exact hRecs j hj
      obtain ⟨r',hT,hF⟩ := pcTabAddress_initialized (ctx := ctx) (mask := mask)
        hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hRun
        (by simp [frame,hA4]) hCtx' hRecs' hCtxApart hRowsApart (hCtxL.mono hLive)
        (hSL.mono hLive) (hPL.mono hLive) (hML.mono hLive) (hRL.mono hLive)
        (fun j hj => (hMaskL j hj).mono hLive)
      exact ⟨r',hT,fun z hz => hF.outside hz.2⟩)
  exact ⟨final,hTrace,fun z h1 h2 => hKeep z ⟨h1,h2⟩⟩

/-- (T-init-2) Every catalog table run with dense-live inputs is initialized. -/
theorem pcCatalogTablesInit_proof : PCCatalogTablesInit := by
  intro d entry pBuild pEval pDecode pCaps pCount pFactors pFactor pConvert pRank pRow M kk
    tables blocks contexts scratch powers count lim P μ Γ Q B sites cap matrix rows mask
    he hBuild hEval hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hDepth hGood
    hInverse hTables hContexts hApart hScratch hPowers hMatrix hRows hMask hKeep hPowData
    hMatrixData hCtxData hMaskData hRecords hCap hSpace hWidth hBlocks hSix live out t
    hTL hCL hSL hPL hML hRL hMkL hExec
  have hc := hKeep contexts (6*blocks) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 4 <' v 2)
        (.call pBuild [v 0 +' v 1 *' v 4,v 1,k 1,k 0,v 3 +' k 6 *' v 4] 5 ;; .set 4 (v 4 +' k 1)))
      (cur : Set ℤ) (hLive : live ⊆ cur)
      (h0 : before.loc 0 = tables) (h1 : before.loc 1 = ((2^M : ℕ) : ℤ))
      (h2 : before.loc 2 = blocks) (h3 : before.loc 3 = contexts) (h4 : 0 ≤ before.loc 4)
      (hMem : ∀ z, Outside tables (2^M*blocks) z → Outside scratch M z → before.mem z = μ z) :
      ∃ r', OracleNativeInitializedExec lim P dep code before after work cur r' := by
    induction hRun generalizing cur with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨cur,.whileFalse hSafe hStop (by trivial)⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 4 < blocks := by simpa [Cond.Holds,Expr.val,h2] using hCond
      obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h4
      have hnb : n < blocks := by omega
      have hW := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hnb)
      rw [Nat.mul_succ] at hW
      have hm := hKeep (matrix n) (M*M) (Or.inr (Or.inr ⟨n,hnb,Or.inl ⟨rfl,rfl⟩⟩))
      have hr := hKeep (rows n) (2*count) (Or.inr (Or.inr ⟨n,hnb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
      have hRead {base len : ℕ}
          (h : Apart tables (2^M*blocks) base len ∧ Apart scratch M base len)
          (j : ℕ) (hj : j < len) : before.mem (base+j) = μ (base+j) := by
        obtain ⟨hd,hs⟩ := h
        unfold Apart at hd hs
        exact hMem _ (by unfold Outside; omega) (by unfold Outside; omega)
      cases hStep with | seq hCall hInc =>
      cases hInc with | set hInc =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hBuild,Option.some.injEq] at hLink
      cases hLink
      subst dep
      obtain ⟨r',hT,hF⟩ := pcTabBuild_initialized (r := cur) (dst := tables+2^M*n)
        (ctx := contexts+6*n) (matrix := matrix n) (rows := rows n) (mask := mask n)
        (scratch := scratch) (powers := powers) (count := count)
        hEval hCaps hCount hDecoder hFactors hFactor hConvert hRank hRow hSub
        (by simp [frame,Expr.val,Op.eval,h0,h1,hn])
        (by simp [frame,Expr.val,h1])
        (by simp [frame,Expr.val,Op.eval,h3,hn])
        (by
          intro j hj
          have hj' : j < 6 := by simpa using hj
          rw [Nat.add_assoc,hRead hc _ (by omega),← Nat.add_assoc]
          exact hCtxData n hnb j hj)
        (by
          intro j hj
          rw [hRead hr _ (by omega)]
          simpa using hRecords n hnb j hj 0 (by simp))
        (by have := hc.2; unfold Apart at this ⊢; omega)
        hr.2
        (by have := hc.1; unfold Apart at this ⊢; omega)
        (by have := hr.1; unfold Apart at this ⊢; omega)
        (fun i hi hb => hLive (by
          have := hCL (6*n+i) (by omega) (by omega)
          push_cast at this ⊢
          rwa [add_assoc]))
        (fun i hi hb => hLive (hSL i hi hb)) (fun i hi hb => hLive (hPL i hi hb))
        (fun i hi hb => hLive (by
          have := hML n hnb i hi (by push_cast at hb ⊢; exact hb)
          exact this))
        (fun i hi hb => hLive (by
          have := hRL n hnb i hi (by push_cast at hb ⊢; exact hb)
          exact this))
        (fun j hj i hi hb => hLive (hMkL n hnb j hj i hi hb))
      obtain ⟨final,hTail⟩ := ih rfl rfl r' (hLive.trans hT.keeps)
        (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
        (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
        (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz hs
          refine (hF z (by unfold Outside at hz ⊢; omega) hs).trans (hMem z hz hs))
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.call hArgs (fun e he => oracleNativeRegisterExpr_reads
          (by simp at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hBuild hDepth hT)
          (.set hInc (by trivial))) hTail⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalCatalogTablesBody Stmt.for at hExec ⊢
  cases hExec with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace⟩ := loop hLoop rfl rfl live subset_rfl (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [Expr.val])
    (fun _ _ _ => rfl)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial))⟩

end Frontier
end APSPResearch

end
