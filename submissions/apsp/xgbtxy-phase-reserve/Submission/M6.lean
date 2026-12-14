import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.Basic
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas
import Submission.M4
import Submission.M5
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate.PriceTreeReplay

open Lean
open ActionReplay

/- Check a closed equality by kernel conversion, keeping a reflexivity
proof instead of serializing the arithmetic reduction trace. -/
open Lean Meta Elab Tactic in
elab "price_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 && !target.hasFVar && !target.hasMVar do
      throwError "price_kernel_rfl expects a closed equality"
    let proof ← mkEqRefl target.appArg!
    let name ← withOptions (Elab.async.set · false) do
      mkAuxLemma [] target proof
    goal.assign (mkConst name)
    replaceMainGoal []

def rat (j : Json) : Except String ℚ := do
  let number ← match j with
    | .str s =>
      match (s.splitOn "/") with
      | [a,b] =>
        let some a := a.toInt? | throw "invalid rational numerator"
        let some b := b.toNat? | throw "invalid rational denominator"
        if b = 0 then throw "zero rational denominator"
        else return (a : ℚ)/b
      | _ =>
        let normalized := if s.startsWith "." then "0" ++ s
          else if s.startsWith "-." then "-0" ++ String.ofList (s.toList.drop 1) else s
        (← Json.parse normalized).getNum?
    | _ => j.getNum?
  return (number.mantissa : ℚ) / 10^number.exponent

private def rats (j : Json) : Except String (List ℚ) :=
  j.getArr?.bind fun a => a.toList.mapM rat

private def fieldRat (j : Json) (key : String) : Except String ℚ :=
  j.getObjVal? key >>= rat

private def dot (x y : List ℚ) : ℚ := (List.zipWith (· * ·) x y).sum

private def clip (polygon : List (List ℚ)) (normal : List ℚ) (sign : ℚ) :
    List (List ℚ) :=
  (polygon.zip (polygon.drop 1 ++ polygon.take 1)).flatMap fun (p,q) =>
    let a := sign * dot p normal
    let b := sign * dot q normal
    (if 0 ≤ a then [p] else []) ++
    (if a*b < 0 then [List.zipWith (fun x y => (a*y-b*x)/(a-b)) p q] else [])

private def listPrice (x : List ℚ) : RationalPrice 3 :=
  fun i => x[i.val]?.getD 0

def checkedClip (polygon : List (List ℚ)) (normal : List ℚ) (sign : ℚ) :
    Except String (List (List ℚ)) :=
  let kept := clip polygon normal sign
  if checkPricePruning
    (clipRationalPrices (fun i => -(sign * listPrice normal i)) (polygon.map listPrice))
    (kept.map listPrice) then .ok kept
  else .error "adjacent-edge clip does not cover the all-pairs clip"

private theorem checkedClip_covers (polygon kept : List (List ℚ)) (normal : List ℚ)
    (sign : ℚ) (price : Fin 3 → ℝ) (hcheck : checkedClip polygon normal sign = .ok kept)
    (hp : price ∈ convexHull ℝ (priceSet (polygon.map listPrice)))
    (hside : realPriceSide (fun i => -(sign * listPrice normal i)) price ≤ 0) :
    price ∈ convexHull ℝ (priceSet (kept.map listPrice)) := by
  dsimp only [checkedClip] at hcheck
  split at hcheck
  next hc =>
    have h := Except.ok.inj hcheck
    rw [← h]
    exact checkedPriceClip_covers _ _ _ _ hc hp hside
  next _ => contradiction

structure Action where
  depth : ℕ
  owners : List ℚ
  a : ℚ
  k : ℚ
  weight : ℚ

private def parseAction (j : Json) : Except String Action := do
  return ⟨← (← j.getArrVal? 0).getNat?, ← rats (← j.getArrVal? 1),
    ← rat (← j.getArrVal? 2), ← rat (← j.getArrVal? 3), ← rat (← j.getArrVal? 4)⟩

structure ReplayLeaf where
  actions : List Action
  reference : List ℚ
  hints : List (List ℚ × List ℚ) := []

private def parseLeaf (node : Json) : Except String ReplayLeaf := do
  let actions ← (← (← node.getObjVal? "mix").getArr?).toList.mapM parseAction
  let reference ← rats (← node.getObjVal? "r")
  let hints := ((node.getObjValD "refs").getArr?).toOption.getD #[]
  let hints ← hints.toList.mapM fun hint => do
    let seed ← rats (← hint.getArrVal? 0)
    if seed.length ≠ 3 then throw "invalid price hint"
    let r ← rats (← hint.getArrVal? 1)
    return (seed,r)
  return ⟨actions,reference,hints⟩

private def referenceAt (node : ReplayLeaf) (p : List ℚ) : Except String (List ℚ) :=
  match node.hints.find? (fun (seed,_) => (seed.zip p).all (fun (a,b) => |a-b| < 1/10^10)) with
  | some (_,r) => .ok r
  | none => .ok node.reference

inductive ReplayTree where
  | leaf (data : ReplayLeaf)
  | cut (normal : List ℚ) (inside outside : ReplayTree)

private def ReplayTree.leaves : ReplayTree → List ReplayLeaf
  | .leaf data => [data]
  | .cut _ inside outside => inside.leaves ++ outside.leaves

private def parseTree : ℕ → Json → Except String ReplayTree
  | 0, _ => .error "price tree exceeds its input size"
  | fuel+1, node => do
    if let .ok cut := node.getObjVal? "cut" then
      let normal ← rats cut
      if normal.length ≠ 3 then throw "invalid cut"
      return .cut normal (← parseTree fuel (← node.getObjVal? "inside"))
        (← parseTree fuel (← node.getObjVal? "outside"))
    else return .leaf (← parseLeaf node)

private def checkedLeaves (check : ReplayLeaf → List (List ℚ) → Prop) :
    ReplayTree → List (List ℚ) → Prop
  | .leaf data, polygon => polygon = [] ∨ check data polygon
  | .cut normal inside outside, polygon => polygon = [] ∨
    ∃ left right, checkedClip polygon normal (-1) = .ok left ∧
      checkedClip polygon normal 1 = .ok right ∧
      checkedLeaves check inside left ∧ checkedLeaves check outside right

/-- Coverage survives every checked pruning operation, including empty children.
The leaf hypothesis can be discharged by a vertex-cost checker. -/
private theorem checkedLeaves_cover (check : ReplayLeaf → List (List ℚ) → Prop)
    (valid : ReplayLeaf → (Fin 3 → ℝ) → Prop)
    (leaf_sound : ∀ data polygon, check data polygon → ∀ p,
      p ∈ convexHull ℝ (priceSet (polygon.map listPrice)) → valid data p)
    (tree : ReplayTree) (polygon : List (List ℚ)) (h : checkedLeaves check tree polygon)
    (price : Fin 3 → ℝ) (hp : price ∈ convexHull ℝ (priceSet (polygon.map listPrice))) :
    ∃ data ∈ tree.leaves, valid data price := by
  have nonempty (xs : List (List ℚ))
      (hx : price ∈ convexHull ℝ (priceSet (xs.map listPrice))) : xs ≠ [] := by
    intro he
    simp [he, priceSet] at hx
  induction tree generalizing polygon with
  | leaf data => exact ⟨data, by simp [ReplayTree.leaves], leaf_sound data polygon (h.resolve_left (nonempty polygon hp)) price hp⟩
  | cut normal inside outside ihl ihr =>
    obtain ⟨left,right,hleft,hright,hl,hr⟩ := h.resolve_left (nonempty polygon hp)
    let direction : RationalPrice 3 := fun i => listPrice normal i
    rcases le_total (realPriceSide direction price) 0 with hs | hs
    · have hs' : realPriceSide (fun i => -((-1 : ℚ)*listPrice normal i)) price ≤ 0 := by
        simpa [direction] using hs
      obtain ⟨data, hm, hd⟩ := ihl left hl (checkedClip_covers polygon left normal (-1) price hleft hp hs')
      exact ⟨data, List.mem_append_left _ hm, hd⟩
    · have hs' : realPriceSide (fun i => -((1 : ℚ)*listPrice normal i)) price ≤ 0 := by
        simpa [realPriceSide, direction, Finset.sum_neg_distrib] using neg_nonpos.mpr hs
      obtain ⟨data, hm, hd⟩ := ihr right hr (checkedClip_covers polygon right normal 1 price hright hp hs')
      exact ⟨data, List.mem_append_right _ hm, hd⟩

private def primeGain (c v : ℚ) : Interval :=
  let smul := fun (x : ℚ) y => Interval.mul scale (Interval.point x) y
  let a := smul (c-1+v) (logInterval (c-1+v))
  let b := smul (c-1) (logInterval (c-1))
  let d := smul (1-v) (logInterval (1-v))
  let ln₂ := logInterval 2
  let e := smul v (smul 2 ln₂)
  Interval.div scale (Interval.add scale (Interval.add scale
    (Interval.add scale a b.neg) d) e.neg) ln₂

noncomputable def realPrimeGain (c v : ℝ) : ℝ :=
  ((c-1+v)*Real.log (c-1+v) - (c-1)*Real.log (c-1) +
    (1-v)*Real.log (1-v) - v*(2*Real.log 2)) / Real.log 2

theorem primeGain_sound (c v : ℚ) (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    (primeGain c v).Contains (realPrimeGain c v) := by
  have hs : 0 < scale := by decide
  have smul (a : ℚ) (iv : Interval) (x : ℝ) (h : iv.Contains x) :
      (Interval.mul scale (Interval.point a) iv).Contains ((a : ℝ)*x) :=
    Interval.mul_sound scale hs (Interval.point_sound a) h
  have hA := logInterval_sound_pos (c-1+v) (by linarith)
  have hB := logInterval_sound_pos (c-1) (by linarith)
  have hD := logInterval_sound_pos (1-v) (by linarith)
  have h₂ : (logInterval 2).Contains (Real.log 2) := by
    simpa only [Rat.cast_ofNat] using logInterval_sound_pos 2 (by decide)
  have hE := smul v _ _ (smul 2 _ _ h₂)
  have hnum := Interval.add_sound scale hs
    (Interval.add_sound scale hs
      (Interval.add_sound scale hs (smul (c-1+v) _ _ hA)
        (Interval.neg_sound (smul (c-1) _ _ hB)))
      (smul (1-v) _ _ hD)) (Interval.neg_sound hE)
  have hbound := Interval.div_sound scale hs hnum h₂ (Or.inl logInterval_two_pos)
  simpa only [realPrimeGain, primeGain, Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_neg,
    Rat.cast_ofNat, sub_eq_add_neg] using hbound

def replayBudgets (b c v reference decrease : ℚ) : List ℚ :=
  let reserve : ℚ := 3/10^10
  let delta := 3-reference+reserve
  [(primeGain c v).lo-delta/(2*b)-decrease,
    (b-delta)/(2*b)-decrease, (1-b-reserve)/(2*b)]

theorem replayBudgets_spec (b c v reference decrease : ℚ)
    (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    let budgets := replayBudgets b c v reference decrease
    let delta := 3-(reference : ℝ)+3/10^10
    (((budgets[0]?.getD 0 : ℚ) : ℝ) ≤ realPrimeGain c v-delta/(2*(b : ℝ))-decrease) ∧
    (((budgets[1]?.getD 0 : ℚ) : ℝ) = ((b : ℝ)-delta)/(2*(b : ℝ))-decrease) ∧
    (((budgets[2]?.getD 0 : ℚ) : ℝ) = (1-(b : ℝ)-3/10^10)/(2*(b : ℝ))) := by
  have h := (primeGain_sound c v hc hv hv').1
  dsimp only
  simp only [replayBudgets, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one]
  exact ⟨sub_le_sub_right (sub_le_sub_right h _) _, trivial, trivial⟩

structure Geometry where
  sizes : List ℚ
  c : ℚ
  v : ℚ
  xi : ℚ
  budgets : List ℚ

def addWeightedRows (weight : ℚ) (acc atom : List (List Interval)) : List (List Interval) :=
  List.zipWith (addWeightedRow weight) acc atom

private def zeroRows (n : ℕ) : List (List Interval) :=
  List.replicate 3 (List.replicate (n+1) (Interval.point 0))

def boundsRows (n : ℕ) (profile : List ℝ) (rows : List (List Interval))
    (costs : List ℝ) : Prop :=
  List.Forall₂ (fun row cost => row.length = n+1 ∧ cost ≤ evalUpperRow row profile) rows costs

private theorem zeroRows_upper (n : ℕ) (profile : List ℝ) :
    boundsRows n profile (zeroRows n) [0,0,0] := by
  have hrow : (List.replicate (n+1) (Interval.point 0)).length = n+1 ∧
      (0 : ℝ) ≤ evalUpperRow (List.replicate (n+1) (Interval.point 0)) profile :=
    ⟨List.length_replicate, (evalUpperRow_zero n profile).symm.le⟩
  exact .cons hrow (.cons hrow (.cons hrow .nil))

theorem addWeightedRows_upper (n : ℕ) (profile : List ℝ) (q : ℚ)
    (hq : 0 ≤ q) (hr : ∀ r ∈ profile, 0 ≤ r)
    (left right : List (List Interval)) (leftCost rightCost : List ℝ)
    (hl : boundsRows n profile left leftCost) (hh : boundsRows n profile right rightCost) :
    boundsRows n profile (addWeightedRows q left right)
      (leftCost.zipWith (fun x y => x + (q : ℝ)*y) rightCost) := by
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  induction hl generalizing right rightCost with
  | nil => exact .nil
  | @cons leftRow cl left cls hleft _ ih =>
    cases hh with
    | nil => exact .nil
    | @cons rightRow cr right crs hright hrest =>
      have hne : leftRow ≠ [] := by
        intro hz
        have hs := hleft.1
        rw [hz] at hs
        simp at hs
      refine .cons ⟨?_, ?_⟩ (ih right crs hrest)
      · rw [addWeightedRow_length, hleft.1, hright.1, min_self]
      · exact (add_le_add hleft.2 (mul_le_mul_of_nonneg_left hright.2 hqR)).trans
          (addWeightedRow_upper q leftRow rightRow (hleft.1.trans hright.1.symm) hne
            profile hr)

/-- Combine certified action rows using the mixture's weights. -/
def mixRows (n : ℕ) (actions : List (ℚ × List (List Interval))) :
    List (List Interval) :=
  actions.foldl (fun acc (weight, atom) => addWeightedRows weight acc atom) (zeroRows n)

private noncomputable def mixCosts (actions : List (ℚ × List ℝ)) : List ℝ :=
  actions.foldl (fun acc (weight, cost) =>
    acc.zipWith (fun x y => x + (weight : ℝ)*y) cost) [0,0,0]

private theorem mixCosts_coordinates (items : List (ℚ × List ℝ))
    (hlen : ∀ item ∈ items, item.2.length = 3) :
    (mixCosts items).length = 3 ∧ ∀ i : Fin 3,
      (mixCosts items)[i.val]?.getD 0 =
        (items.map fun (w,c) => (w : ℝ)*c[i.val]?.getD 0).sum := by
  have fold (acc : List ℝ) (ha : acc.length = 3) :
      let out := items.foldl (fun r (w,c) => r.zipWith (fun s t => s + (w : ℝ)*t) c) acc
      out.length = 3 ∧ ∀ i : Fin 3, out[i.val]?.getD 0 = acc[i.val]?.getD 0 +
        (items.map fun (w,c) => (w : ℝ)*c[i.val]?.getD 0).sum := by
    induction items generalizing acc with
    | nil => exact ⟨ha, fun _ => by simp⟩
    | cons item rest ih =>
      obtain ⟨w,c⟩ := item
      let next := acc.zipWith (fun s t => s + (w : ℝ)*t) c
      have hclen := hlen (w,c) List.mem_cons_self
      have hnext : next.length = 3 := by simp only [next, List.length_zipWith, ha, hclen, min_self]
      obtain ⟨hl,hget⟩ := ih (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) next hnext
      refine ⟨hl, ?_⟩
      intro i
      have hi₁ : i.val < acc.length := by rw [ha]; exact i.isLt
      have hi₂ : i.val < c.length := by rw [hclen]; exact i.isLt
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc, next,
        List.getElem?_zipWith, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.getD_some] using hget i
  obtain ⟨hlen,hget⟩ := fold [0,0,0] rfl
  refine ⟨hlen, ?_⟩
  intro i
  have zero : ([0,0,0] : List ℝ)[i.val]?.getD 0 = 0 := by fin_cases i <;> rfl
  simpa only [mixCosts, zero, zero_add] using hget i

private def validAction (g : Geometry) (a : Action) : Prop :=
  a.depth < g.sizes.length ∧ a.depth+a.owners.length = g.sizes.length ∧
    a.weight > 0 ∧ a.a > 0 ∧ a.k > 1 ∧
    (a.owners.all fun u => 0 < u ∧ u < 1) = true

private instance (g : Geometry) (a : Action) : Decidable (validAction g a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ = true))

/-- One weighted action's interval rows, before summing the mixture. -/
def actionAtomWith (log : ℚ → Interval) (g : Geometry) (reference : List ℚ)
    (a : Action) : ℚ × List (List Interval) :=
  (a.weight, coefficientsWith log g.sizes reference g.c g.v a.depth a.owners a.a a.k g.xi)

private def actionRows (log : ℚ → Interval) (g : Geometry) (actions : List Action)
    (reference : List ℚ) : List (List Interval) :=
  mixRows g.sizes.length (actions.map (actionAtomWith log g reference))

noncomputable def actionMixtureCosts (g : Geometry) (actions : List Action)
    (profile : List ℝ) : List ℝ :=
  mixCosts (actions.map fun a =>
    (a.weight, replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi profile))

private theorem mixCosts_continuous (g : Geometry) (actions : List Action) (n : ℕ) :
    (∀ x : Fin n → ℝ, (actionMixtureCosts g actions (List.ofFn x)).length = 3) ∧
    (∀ i : Fin 3, Continuous (fun x : Fin n → ℝ =>
      (actionMixtureCosts g actions (List.ofFn x))[i.val]?.getD 0)) := by
  let cost (a : Action) (x : Fin n → ℝ) :=
    replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi (List.ofFn x)
  have fold (acc : (Fin n → ℝ) → List ℝ) (hlen : ∀ x, (acc x).length = 3)
      (hc : ∀ i : Fin 3, Continuous (fun x => (acc x)[i.val]?.getD 0)) :
      let out (x : Fin n → ℝ) := (actions.map fun a => (a.weight, cost a x)).foldl
        (fun r (w,c) => r.zipWith (fun s t => s + (w : ℝ)*t) c) (acc x)
      (∀ x, (out x).length = 3) ∧ (∀ i : Fin 3, Continuous (fun x => (out x)[i.val]?.getD 0)) := by
    induction actions generalizing acc with
    | nil => exact ⟨hlen,hc⟩
    | cons a rest ih =>
      let next (x : Fin n → ℝ) := (acc x).zipWith (fun s t => s + (a.weight : ℝ)*t) (cost a x)
      have hcostLen (x : Fin n → ℝ) : (cost a x).length = 3 := by simp [cost, replayActionCosts]
      have hnext (x : Fin n → ℝ) : (next x).length = 3 := by
        simp only [next, List.length_zipWith, hlen, hcostLen, min_self]
      have hnextCont (i : Fin 3) : Continuous (fun x => (next x)[i.val]?.getD 0) := by
        have heq (x : Fin n → ℝ) : (next x)[i.val]?.getD 0 =
            (acc x)[i.val]?.getD 0 + (a.weight : ℝ)*(cost a x)[i.val]?.getD 0 := by
          have hi₁ : i.val < (acc x).length := by rw [hlen]; exact i.isLt
          have hi₂ : i.val < (cost a x).length := by rw [hcostLen]; exact i.isLt
          simp only [next, List.getElem?_zipWith, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂, Option.getD_some]
        simp only [heq]
        exact (hc i).add (continuous_const.mul
          (continuous_replayActionCosts n g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi i.val))
      exact ih next hnext hnextCont
  exact fold (fun _ => [0,0,0]) (fun _ => rfl) (fun _ => continuous_const)

/-- The replay fold bounds the weighted real costs under row-width and per-action bounds. -/
theorem mixRows_upper (n : ℕ) (profile : List ℝ) (hr : ∀ r ∈ profile, 0 ≤ r)
    (rows : List (ℚ × List (List Interval))) (costs : List (ℚ × List ℝ))
    (h : List.Forall₂ (fun row cost =>
      row.1 = cost.1 ∧ 0 ≤ row.1 ∧ boundsRows n profile row.2 cost.2) rows costs) :
    boundsRows n profile (mixRows n rows) (mixCosts costs) := by
  have main (acc : List (List Interval)) (base : List ℝ)
      (ha : boundsRows n profile acc base) :
      boundsRows n profile (rows.foldl (fun a (q,row) => addWeightedRows q a row) acc)
        (costs.foldl (fun a (q,cost) => a.zipWith (fun x y => x + (q : ℝ)*y) cost) base) := by
    induction h generalizing acc base with
    | nil => exact ha
    | @cons row cost rows costs hc _ ih =>
      obtain ⟨q, row⟩ := row
      obtain ⟨w, cost⟩ := cost
      obtain ⟨he, hpos, hb⟩ := hc
      change q = w at he
      subst w
      exact ih _ _ (addWeightedRows_upper n profile q hpos hr _ _ _ _ ha hb)
  exact main _ _ (zeroRows_upper n profile)

private theorem actionRows_upper (g : Geometry) (actions : List Action)
    (reference : List ℚ) (profile : List ℝ)
    (ha : ∀ a ∈ actions, validAction g a)
    (hvalid : List.Forall₂ (fun (n : ℚ) r => 0 ≤ r ∧ r ≤ (n : ℝ)) g.sizes profile)
    (hn : ∀ r ∈ profile, 0 ≤ r)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (href : reference.length = g.sizes.length) :
    boundsRows g.sizes.length profile (actionRows logInterval g actions reference)
      (actionMixtureCosts g actions profile) := by
  apply mixRows_upper g.sizes.length profile hn
  induction actions with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨_, hlen, hweight, hshape₁, hshape₂, howners⟩ := ha a List.mem_cons_self
    have hu : ∀ u ∈ a.owners, 0 ≤ u ∧ u ≤ 1 := by
      intro u hu
      have hb := of_decide_eq_true (List.all_eq_true.mp howners u hu)
      exact ⟨hb.1.le,hb.2.le⟩
    have hrow := coefficients_bound_action g.sizes reference g.c g.v a.depth a.owners
      a.a a.k g.xi profile hvalid hc hs hprofile hlen href hu hshape₁ hshape₂ hxi
    rw [replayActionCosts_reference g.sizes reference g.sizes g.c g.v a.depth
      a.owners a.a a.k g.xi profile href] at hrow
    exact .cons ⟨rfl,hweight.le,hrow⟩ (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)))

private def greedySupport : List (ℚ × ℚ) → ℚ → ℚ × ℚ
  | [], mass => (mass, 0)
  | (slope, cap) :: rest, mass =>
    let take := min mass cap
    let tail := greedySupport rest (mass-take)
    (tail.1, slope*take + tail.2)

private theorem greedySupport_zero (sorted : List (ℚ × ℚ))
    (hcaps : ∀ sc ∈ sorted, 0 ≤ sc.2) :
    greedySupport sorted 0 = (0, 0) := by
  induction sorted with
  | nil => rfl
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    have hc := hcaps (s,c) List.mem_cons_self
    have ht := ih (fun x hx => hcaps x (List.mem_cons_of_mem _ hx))
    simp [greedySupport, min_eq_left hc, ht]

private def supportPenalty (threshold : ℚ) (shells : List (ℚ × ℚ)) : ℚ :=
  (shells.map fun sc => max 0 (sc.1-threshold) * sc.2).sum

private theorem greedySupport_remaining (shells : List (ℚ × ℚ)) (mass : ℚ)
    (hm : 0 ≤ mass) (hc : ∀ sc ∈ shells, 0 ≤ sc.2) :
    (greedySupport shells mass).1 = max 0 (mass - (shells.map Prod.snd).sum) := by
  induction shells generalizing mass with
  | nil => simp [greedySupport, max_eq_right hm]
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    have hc' := hc (s,c) List.mem_cons_self
    have htail : ∀ a ∈ rest, 0 ≤ a.2 := fun a ha => hc a (List.mem_cons_of_mem _ ha)
    have hsum : 0 ≤ (rest.map Prod.snd).sum := List.sum_nonneg fun cap hmem => by
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hmem
      exact he ▸ htail a ha
    simp only [greedySupport, List.map_cons, List.sum_cons]
    rw [ih _ (sub_nonneg.mpr (min_le_left _ _)) htail]
    by_cases h : mass ≤ c
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith : _ - _ ≤ (0 : ℚ)),
        max_eq_left (by linarith : mass - (c + _) ≤ (0 : ℚ))]
    · rw [min_eq_right (le_of_not_ge h), sub_sub]

private theorem greedySupport_threshold (shells : List (ℚ × ℚ)) (mass threshold : ℚ)
    (hm : 0 ≤ mass) (hc : ∀ sc ∈ shells, 0 ≤ sc.2) :
    (greedySupport shells mass).2 ≤
      threshold * (mass - (greedySupport shells mass).1) + supportPenalty threshold shells := by
  induction shells generalizing mass with
  | nil => simp [greedySupport, supportPenalty]
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    let take := min mass c
    let tail := greedySupport rest (mass-take)
    have hc' : 0 ≤ c := hc (s,c) List.mem_cons_self
    have htake : 0 ≤ take := le_min hm hc'
    have ht : tail.2 ≤ threshold * (mass-take-tail.1) + supportPenalty threshold rest :=
      ih _ (sub_nonneg.mpr (min_le_left _ _)) (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hpen : (s-threshold)*take ≤ max 0 (s-threshold)*c := calc
      _ ≤ max 0 (s-threshold)*take := mul_le_mul_of_nonneg_right (le_max_right _ _) htake
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_left _ _)
    change s*take + tail.2 ≤ threshold * (mass-tail.1) +
      (max 0 (s-threshold)*c + supportPenalty threshold rest)
    nlinarith only [ht, hpen]

private theorem greedySupport_dual (sorted : List (ℚ × ℚ))
    (hs : sorted.Pairwise (fun a b => b.1 ≤ a.1))
    (hc : ∀ sc ∈ sorted, 0 ≤ sc.2)
    (mass : ℚ) (hm : 0 ≤ mass) (hfilled : (greedySupport sorted mass).1 = 0)
    (hne : sorted ≠ []) :
    ∃ threshold ∈ sorted.map Prod.fst,
      (greedySupport sorted mass).2 = threshold*mass + supportPenalty threshold sorted := by
  induction sorted generalizing mass with
  | nil => contradiction
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    obtain ⟨horder, hsorted⟩ := List.pairwise_cons.mp hs
    have htail : ∀ x ∈ rest, 0 ≤ x.2 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    by_cases hsmall : mass ≤ c
    · refine ⟨s, by simp, ?_⟩
      have hpen : supportPenalty s rest = 0 := by
        unfold supportPenalty
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        rw [max_eq_left (sub_nonpos.mpr (horder q hq)), zero_mul]
      simp [greedySupport, min_eq_left hsmall, greedySupport_zero rest htail,
        supportPenalty, show (List.map (fun sc => max 0 (sc.1-s) * sc.2) rest).sum = 0
          from hpen]
    · have hcM : c < mass := lt_of_not_ge hsmall
      have hremain : (greedySupport rest (mass-c)).1 = 0 := by
        simpa only [greedySupport, min_eq_right hcM.le] using hfilled
      have htne : rest ≠ [] := by
        intro he
        rw [he, greedySupport] at hremain
        linarith
      obtain ⟨t, ht, hsupport⟩ := ih hsorted htail (mass-c) (sub_nonneg.mpr hcM.le) hremain htne
      have ht' : t ≤ s := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact horder x hx
      refine ⟨t, by simp [ht], ?_⟩
      simp only [greedySupport, min_eq_right hcM.le, hsupport, supportPenalty, List.map_cons,
        List.sum_cons, max_eq_right (sub_nonneg.mpr ht')]
      unfold supportPenalty at hsupport
      ring

private def rankedShells (shells : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  shells.mergeSort (fun a b => a.1 ≥ b.1)

/-- The optimizer used at a price vertex. The first output is the unfilled mass. -/
def maximizeCappedProfile (shells : List (ℚ × ℚ)) (mass : ℚ) : ℚ × ℚ :=
  greedySupport (rankedShells shells) mass

private theorem realProfile_dual (shells : List (ℚ × ℚ)) (profile : List ℝ)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ)) shells profile)
    (t : ℚ) :
    (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      (t : ℝ)*profile.sum + (supportPenalty t shells : ℝ) := by
  induction hv with
  | nil => simp [supportPenalty]
  | @cons x r xs rs hx _ ih =>
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 ((x.1 : ℝ)-(t : ℝ))) hx.1
    have h₂ := mul_le_mul_of_nonneg_left hx.2 (le_max_left 0 ((x.1 : ℝ)-(t : ℝ)))
    have ht := h₁.trans h₂
    simp only [List.zipWith_cons_cons, List.sum_cons, supportPenalty, List.map_cons,
      Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    rw [mul_add]
    unfold supportPenalty at ih
    linarith only [ht, ih, sub_mul (x.1 : ℝ) (t : ℝ) r]

/-- If the rational greedy scan fills the requested mass, its returned
support is an upper bound for every feasible real profile. -/
theorem maximizeCappedProfile_upper (shells : List (ℚ × ℚ)) (mass : ℚ) (profile : List ℝ)
    (hcap : ∀ sc ∈ shells, 0 ≤ sc.2) (hm : 0 ≤ mass)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ)) shells profile)
    (hMass : profile.sum = (mass : ℝ)) (hfilled : (maximizeCappedProfile shells mass).1 = 0) :
    (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      ((maximizeCappedProfile shells mass).2 : ℝ) := by
  cases shells with
  | nil => simp [maximizeCappedProfile, rankedShells, greedySupport]
  | cons x xs =>
    let shells := x :: xs
    let sorted := rankedShells shells
    have hp : sorted.Perm shells := List.mergeSort_perm _ _
    have hsortedBool : sorted.Pairwise (fun (a b : ℚ × ℚ) => decide (b.1 ≤ a.1) = true) := by
      unfold sorted rankedShells
      apply List.pairwise_mergeSort
      · intro a b c hab hbc
        exact decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
      · intro a b
        rcases le_total b.1 a.1 with h | h <;> simp [h]
    have hs : sorted.Pairwise (fun a b => b.1 ≤ a.1) := by
      simpa only [decide_eq_true_eq] using hsortedBool
    have hne : sorted ≠ [] := by
      intro he
      have hlen := hp.length_eq
      simp [he, shells] at hlen
    obtain ⟨t, _, hdual⟩ := greedySupport_dual sorted hs
      (fun sc hsc => hcap sc (hp.mem_iff.mp hsc)) mass hm hfilled hne
    have hpen : supportPenalty t sorted = supportPenalty t shells :=
      (hp.map (fun (sc : ℚ × ℚ) => max 0 (sc.1-t)*sc.2)).sum_eq
    change (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      ((greedySupport sorted mass).2 : ℝ)
    rw [hdual, hpen, Rat.cast_add, Rat.cast_mul]
    exact (realProfile_dual shells profile hv t).trans_eq (by rw [hMass])

/-- The intercept plus the greedy support is the excess checked at a vertex. -/
def cappedRowExcess (row caps : List ℚ) (mass : ℚ) : ℚ × ℚ :=
  let result := maximizeCappedProfile (row.tail.zip caps) mass
  (result.1, row.headD 0 + result.2)

theorem cappedRowExcess_upper (row caps : List ℚ) (mass : ℚ) (profile : List ℝ)
    (hcap : ∀ cap ∈ caps, 0 ≤ cap) (hm : 0 ≤ mass)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (row.tail.zip caps) profile)
    (hMass : profile.sum = (mass : ℝ)) (hfilled : (cappedRowExcess row caps mass).1 = 0) :
    evalRationalRow row profile ≤ ((cappedRowExcess row caps mass).2 : ℝ) := by
  have hzip (slopes caps : List ℚ) (prof : List ℝ)
      (h : (slopes.zip caps).length = prof.length) :
      ((slopes.zip caps).zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) prof).sum =
        (slopes.zipWith (fun (s : ℚ) r => (s : ℝ)*r) prof).sum := by
    induction prof generalizing slopes caps with
    | nil => simp
    | cons r rs ih =>
      cases slopes <;> cases caps <;> simp_all
  have h := maximizeCappedProfile_upper (row.tail.zip caps) mass profile
    (fun sc hsc => hcap sc.2 (List.of_mem_zip hsc).2) hm hv hMass hfilled
  rw [hzip row.tail caps profile hv.length_eq] at h
  unfold evalRationalRow cappedRowExcess
  push_cast
  exact add_le_add le_rfl h

private def addPricedRow (acc row : List ℚ) (price : ℚ) : List ℚ :=
  acc.zipWith (fun a b => a + price*b) row

private def priceRows (n : ℕ) (rows : List (List ℚ)) (prices : List ℚ) : List ℚ :=
  (rows.zip prices).foldl (fun acc (row,p) => addPricedRow acc row p)
    (List.replicate (n+1) 0)

private theorem rationalDot_addPriced (left right : List ℚ)
    (hlen : left.length = right.length) (p : ℚ) (profile : List ℝ) :
    ((addPricedRow left right p).zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum =
      (left.zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum +
        (p : ℝ)*(right.zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum := by
  induction left generalizing right profile with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hlen.symm
    simp [he, addPricedRow]
  | cons l ls ih =>
    cases right with
    | nil => simp at hlen
    | cons r rs =>
      cases profile with
      | nil => simp
      | cons x xs =>
        simp only [addPricedRow, List.zipWith_cons_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
        have ht := ih rs (by simpa using hlen) xs
        unfold addPricedRow at ht
        rw [ht]
        ring

private theorem evalRationalRow_addPriced (left right : List ℚ)
    (hlen : left.length = right.length) (p : ℚ) (profile : List ℝ) :
    evalRationalRow (addPricedRow left right p) profile =
      evalRationalRow left profile + (p : ℝ)*evalRationalRow right profile := by
  cases left with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hlen.symm
    simp [he, addPricedRow, evalRationalRow]
  | cons l ls =>
    cases right with
    | nil => simp at hlen
    | cons r rs =>
      simp only [evalRationalRow, addPricedRow, List.zipWith_cons_cons, List.headD_cons,
        List.tail_cons, Rat.cast_add, Rat.cast_mul]
      have ht := rationalDot_addPriced ls rs (by simpa using hlen) p profile
      unfold addPricedRow at ht
      rw [ht]
      ring

private theorem evalRationalRow_zero (n : ℕ) (profile : List ℝ) :
    evalRationalRow (List.replicate (n+1) 0) profile = 0 := by
  have h (n : ℕ) (profile : List ℝ) :
      ((List.replicate n (0 : ℚ)).zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum = 0 := by
    induction n generalizing profile with
    | zero => simp
    | succ n ih => cases profile <;> simp [List.replicate_succ, ih]
  simp only [evalRationalRow, List.replicate_succ, List.headD_cons, List.tail_cons,
    Rat.cast_zero, zero_add]
  exact h n profile

private def budgetRows (weight : ℚ) (rows : List (List Interval)) (budgets : List ℚ) :
    List (List ℚ) :=
  (rows.zip budgets).map fun (row,budget) => budgetUpperRow row (weight*budget)

private theorem priceRows_width (n : ℕ) (profile : List ℝ) (weight : ℚ)
    (rows : List (List Interval)) (costs : List ℝ)
    (h : boundsRows n profile rows costs) (prices budgets : List ℚ) :
    (priceRows n (budgetRows weight rows budgets) prices).length = n+1 := by
  have hfold (acc : List ℚ) (ha : acc.length = n+1) :
      (((budgetRows weight rows budgets).zip prices).foldl
        (fun a (row,p) => addPricedRow a row p) acc).length = n+1 := by
    induction h generalizing acc prices budgets with
    | nil => exact ha
    | @cons row cost rows costs hrow _ ih =>
      cases prices with
      | nil => simpa using ha
      | cons p prices =>
        cases budgets with
        | nil => exact ha
        | cons b budgets =>
          have hrowlen : (budgetUpperRow row (weight*b)).length = n+1 := by
            cases row <;> simp_all [budgetUpperRow]
          have hstep : (addPricedRow acc (budgetUpperRow row (weight*b)) p).length = n+1 := by
            simp [addPricedRow, ha, hrowlen]
          exact ih prices budgets _ hstep
  exact hfold _ List.length_replicate

private theorem cappedProfile_zip (slopes caps : List ℚ) (profile : List ℝ)
    (h : List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) caps profile)
    (hwidth : slopes.length = caps.length) :
    List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (slopes.zip caps) profile := by
  induction h generalizing slopes with
  | nil => simp
  | @cons c r caps profile hv _ ih =>
    cases slopes with
    | nil => simp at hwidth
    | cons s slopes =>
      exact .cons hv (ih slopes (by simpa using hwidth))

private noncomputable def pricedCost (weight : ℚ) (prices budgets : List ℚ)
    (costs : List ℝ) : ℝ :=
  ((costs.zip budgets).zipWith
    (fun (cost, budget) (price : ℚ) => (price : ℝ)*(cost-((weight*budget : ℚ) : ℝ)))
    prices).sum

private noncomputable def budgetExcess (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    List ℝ :=
  (costs.zip budgets).map fun (cost,budget) => cost-((weight*budget : ℚ) : ℝ)

noncomputable def mixtureExcess (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    Fin 3 → ℝ := fun i => (budgetExcess weight budgets costs)[i.val]?.getD 0

noncomputable def priceFunctional (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, ((listPrice [1,1,1/1000] i : ℝ) *
    mixtureExcess weight budgets costs i) • ContinuousLinearMap.proj i

private theorem priceFunctional_eq_sum (weight : ℚ) (budgets : List ℚ) (costs : List ℝ)
    (price : Fin 3 → ℝ) :
    priceFunctional weight budgets costs price =
      ∑ i, price i * ((listPrice [1,1,1/1000] i : ℝ) * mixtureExcess weight budgets costs i) := by
  unfold priceFunctional
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem priceFunctional_vertex (weight : ℚ) (budgets p : List ℚ) (costs : List ℝ)
    (hlen : p.length = 3) :
    priceFunctional weight budgets costs (realPrice (listPrice p)) =
      pricedCost weight (List.zipWith (· * ·) p [1,1,1/1000]) budgets costs := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hlen
  let e := budgetExcess weight budgets costs
  have he : pricedCost weight (List.zipWith (· * ·) [x,y,z] [1,1,1/1000]) budgets costs =
      (e.zipWith (fun c (p : ℚ) => (p : ℝ)*c)
        (List.zipWith (· * ·) [x,y,z] [1,1,1/1000])).sum := by
    simp only [pricedCost, e, budgetExcess, List.zipWith_map_left]
  rw [he]
  simp only [priceFunctional, Fin.sum_univ_three]
  change (↑(listPrice [1,1,1/1000] 0) * e[0]?.getD 0) * (x : ℝ) +
      (↑(listPrice [1,1,1/1000] 1) * e[1]?.getD 0) * (y : ℝ) +
      (↑(listPrice [1,1,1/1000] 2) * e[2]?.getD 0) * (z : ℝ) = _
  cases e with
  | nil => simp
  | cons e₀ es =>
    cases es with
    | nil => simp [listPrice]; ring
    | cons e₁ es =>
      cases es with
      | nil => simp [listPrice]; ring
      | cons e₂ es => simp [listPrice, Rat.cast_mul]; ring

private theorem priceRows_upper (n : ℕ) (profile : List ℝ) (weight : ℚ)
    (rows : List (List Interval)) (costs : List ℝ)
    (h : boundsRows n profile rows costs) (prices budgets : List ℚ)
    (hp : ∀ p ∈ prices, 0 ≤ p) :
    pricedCost weight prices budgets costs ≤
      evalRationalRow (priceRows n (budgetRows weight rows budgets) prices) profile := by
  have main (acc : List ℚ) (ha : acc.length = n+1) :
      evalRationalRow acc profile + pricedCost weight prices budgets costs ≤
        evalRationalRow (((budgetRows weight rows budgets).zip prices).foldl
          (fun a (row,p) => addPricedRow a row p) acc) profile := by
    induction h generalizing acc prices budgets with
    | nil => simp [pricedCost, budgetRows]
    | @cons row cost rows costs hrow _ ih =>
      cases prices with
      | nil => simp [pricedCost]
      | cons p prices =>
        cases budgets with
        | nil => simp [pricedCost, budgetRows]
        | cons b budgets =>
          let bounded := budgetUpperRow row (weight*b)
          have hsize : bounded.length = n+1 := by
            have hne : row ≠ [] := by
              intro hnil
              rw [hnil] at hrow
              simp at hrow
            cases row <;> simp_all [bounded, budgetUpperRow]
          have hstep : (addPricedRow acc bounded p).length = n+1 := by
            simp [addPricedRow, ha, hsize]
          have hnext := ih prices budgets (fun q hq => hp q (List.mem_cons_of_mem _ hq))
            (addPricedRow acc bounded p) hstep
          have hprice : 0 ≤ (p : ℝ) := by exact_mod_cast hp p List.mem_cons_self
          have hlocal : (p : ℝ)*(cost-((weight*b : ℚ) : ℝ)) ≤
              (p : ℝ)*evalRationalRow bounded profile :=
            mul_le_mul_of_nonneg_left
              ((sub_le_sub_right hrow.2 _).trans (budgetUpperRow_sound row profile (weight*b))) hprice
          have heval := evalRationalRow_addPriced acc bounded (ha.trans hsize.symm) p profile
          rw [heval] at hnext
          change evalRationalRow acc profile + ((p : ℝ)*(cost-((weight*b : ℚ) : ℝ)) +
            pricedCost weight prices budgets costs) ≤ _
          exact (show _ ≤ evalRationalRow acc profile +
              (p : ℝ)*evalRationalRow bounded profile + pricedCost weight prices budgets costs
            by linarith only [hlocal]).trans hnext
  simpa only [priceRows, evalRationalRow_zero, zero_add] using
    main (List.replicate (n+1) 0) List.length_replicate

/-- A successful support replay at a price vertex bounds its weighted real cost excess. -/
theorem cappedPrice_upper (n : ℕ) (rows : List (List Interval)) (costs : List ℝ)
    (profile : List ℝ) (prices budgets caps : List ℚ) (weight mass : ℚ)
    (h : boundsRows n profile rows costs) (hp : ∀ p ∈ prices, 0 ≤ p)
    (hcap : ∀ c ∈ caps, 0 ≤ c) (hm : 0 ≤ mass) (hMass : profile.sum = (mass : ℝ)) :
    let coeff := priceRows n (budgetRows weight rows budgets) prices
    List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (coeff.tail.zip caps) profile →
    (cappedRowExcess coeff caps mass).1 = 0 →
    pricedCost weight prices budgets costs ≤ ((cappedRowExcess coeff caps mass).2 : ℝ) := by
  intro coeff hv hfilled
  exact (priceRows_upper n profile weight rows costs h prices budgets hp).trans
    (cappedRowExcess_upper coeff caps mass profile hcap hm hv hMass hfilled)

def checkedPriceExcess (n : ℕ) (rows : List (List Interval))
    (prices budgets caps : List ℚ) (weight mass : ℚ) : Except String ℚ :=
  let coeff := priceRows n (budgetRows weight rows budgets) prices
  let (remaining, excess) := cappedRowExcess coeff caps mass
  if remaining ≠ 0 then .error "infeasible profile mass"
  else if 0 ≤ excess then .error "nonnegative priced excess"
  else .ok excess

private def thresholdPriceCheck (coeff caps : List ℚ) (mass threshold : ℚ) : Bool :=
  let shells := coeff.tail.zip caps
  decide (0 ≤ mass) && shells.all (fun sc => decide (0 ≤ sc.2)) &&
    decide (mass ≤ (shells.map Prod.snd).sum) &&
    decide (coeff.headD 0 + threshold*mass + supportPenalty threshold shells < 0)

private theorem thresholdPriceCheck_sound (coeff caps : List ℚ) (mass threshold : ℚ)
    (h : thresholdPriceCheck coeff caps mass threshold = true) :
    (cappedRowExcess coeff caps mass).1 = 0 ∧ (cappedRowExcess coeff caps mass).2 < 0 := by
  let shells := coeff.tail.zip caps
  let sorted := rankedShells shells
  simp only [thresholdPriceCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hcap⟩,hfit⟩,hbound⟩ := h
  have hp : sorted.Perm shells := List.mergeSort_perm _ _
  have hcap' : ∀ sc ∈ sorted, 0 ≤ sc.2 := fun sc hsc => hcap sc (hp.mem_iff.mp hsc)
  have hfit' : mass ≤ (sorted.map Prod.snd).sum := by
    rw [(hp.map Prod.snd).sum_eq]
    exact hfit
  have hf : (greedySupport sorted mass).1 = 0 := by
    rw [greedySupport_remaining sorted mass hm hcap', max_eq_left (sub_nonpos.mpr hfit')]
  have hb := greedySupport_threshold sorted mass threshold hm hcap'
  have hpen : supportPenalty threshold sorted = supportPenalty threshold shells :=
    (hp.map (fun (sc : ℚ × ℚ) => max 0 (sc.1-threshold)*sc.2)).sum_eq
  rw [hf, sub_zero, hpen] at hb
  change (greedySupport sorted mass).1 = 0 ∧ coeff.headD 0 + (greedySupport sorted mass).2 < 0
  exact ⟨hf, by linarith only [hb, hbound]⟩

/-- Acceptance of the exact rational vertex check implies a strict negative
upper bound on the real priced excess at every feasible profile. -/
theorem checkedPriceExcess_sound (n : ℕ) (rows : List (List Interval)) (costs : List ℝ)
    (profile : List ℝ) (prices budgets caps : List ℚ) (weight mass excess : ℚ)
    (h : boundsRows n profile rows costs) (hp : ∀ p ∈ prices, 0 ≤ p)
    (hcap : ∀ c ∈ caps, 0 ≤ c) (hm : 0 ≤ mass) (hMass : profile.sum = (mass : ℝ))
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      ((priceRows n (budgetRows weight rows budgets) prices).tail.zip caps) profile)
    (accepted : checkedPriceExcess n rows prices budgets caps weight mass = .ok excess) :
    pricedCost weight prices budgets costs ≤ (excess : ℝ) ∧ excess < 0 := by
  let result := cappedRowExcess (priceRows n (budgetRows weight rows budgets) prices) caps mass
  change (if result.1 ≠ 0 then _ else if 0 ≤ result.2 then _ else _) = _ at accepted
  split at accepted
  · contradiction
  next hfilled =>
    have hf : result.1 = 0 := not_ne_iff.mp hfilled
    split at accepted
    · contradiction
    next hneg =>
      have he : result.2 = excess := Except.ok.inj accepted
      rw [← he]
      exact ⟨cappedPrice_upper n rows costs profile prices budgets caps weight mass
        h hp hcap hm hMass hv hf, lt_of_not_ge hneg⟩

private def cachedLog (logs : Std.HashMap ℚ Interval) (y : ℚ) : Interval :=
  logs[y]?.getD (logInterval y)

private def cacheSound (logs : Std.HashMap ℚ Interval) : Prop :=
  ∀ y value, logs[y]? = some value → value = logInterval y

private theorem cachedLog_eq (logs : Std.HashMap ℚ Interval) (h : cacheSound logs) :
    cachedLog logs = logInterval := by
  funext y
  cases he : logs[y]? with
  | none => simp [cachedLog, he]
  | some value => simpa [cachedLog, he] using h y value he

private def fillLogCache (logs : Std.HashMap ℚ Interval) (args : List ℚ) :
    Std.HashMap ℚ Interval :=
  args.foldl (fun cache y => if cache.contains y then cache else cache.insert y (logInterval y)) logs


private def pricedVertexFromRows (g : Geometry) (weights : ℚ) (p r : List ℚ)
    (rows : List (List Interval)) : Except String (ℚ × ℚ) := do
  if p.length ≠ 3 || !(p.all (· ≥ 0)) then
    throw "invalid price vertex"
  if r.length ≠ g.sizes.length || !(r.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n) then
    throw "invalid reference profile"
  let pi := List.zipWith (· * ·) p [1,1,1/1000]
  let excess ← checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v
  return (excess, (p.take 2).sum * weights)

private def pricedVertexWith (log : ℚ → Interval) (g : Geometry) (actions : List Action)
    (weights : ℚ) (p r : List ℚ) : Except String (ℚ × ℚ) :=
  pricedVertexFromRows g weights p r (actionRows log g actions r)

private def pricedVertex (logs : Std.HashMap ℚ Interval) :=
  pricedVertexWith (cachedLog logs)

private theorem pricedVertex_guards (logs : Std.HashMap ℚ Interval) (g : Geometry)
    (actions : List Action) (weights : ℚ) (p r : List ℚ) (value : ℚ × ℚ)
    (h : pricedVertex logs g actions weights p r = .ok value) :
    p.length = 3 ∧ ∀ x ∈ p, 0 ≤ x := by
  simp only [pricedVertex, pricedVertexWith, pricedVertexFromRows] at h
  split at h
  · contradiction
  next hguard =>
    have flags : p.length = 3 ∧ (p.all fun x => decide (0 ≤ x)) = true := by
      simpa using hguard
    exact ⟨flags.1, fun x hx => of_decide_eq_true (List.all_eq_true.mp flags.2 x hx)⟩

private theorem pricedVertex_uncached_check (g : Geometry) (actions : List Action) (weights : ℚ)
    (p r : List ℚ) (value : ℚ × ℚ)
    (h : pricedVertex {} g actions weights p r = .ok value) :
    let rows := mixRows g.sizes.length (actions.map fun a =>
      (a.weight, coefficients g.sizes r g.c g.v a.depth a.owners a.a a.k g.xi))
    let pi := List.zipWith (· * ·) p [1,1,1/1000]
    r.length = g.sizes.length ∧
      checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v = .ok value.1 := by
  have he : cachedLog ({} : Std.HashMap ℚ Interval) = logInterval :=
    cachedLog_eq _ (by intro y v hv; simp at hv)
  obtain ⟨hwidth, hsign⟩ := pricedVertex_guards {} g actions weights p r value h
  have hsign' : (p.all fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hsign x hx))
  simp only [pricedVertex, pricedVertexWith, pricedVertexFromRows, he] at h
  simp only [hwidth, ne_self_iff_false, decide_false, hsign', Bool.not_true,
    Bool.false_or, Bool.false_eq_true, ite_false] at h
  split at h
  · contradiction
  next hg =>
    have hlen : r.length = g.sizes.length := by
      by_contra hn
      simp [hn] at hg
    refine ⟨hlen, ?_⟩
    let rows := mixRows g.sizes.length (actions.map fun a =>
      (a.weight, coefficients g.sizes r g.c g.v a.depth a.owners a.a a.k g.xi))
    let pi := List.zipWith (· * ·) p [1,1,1/1000]
    change Functor.map (fun e => (e, (p.take 2).sum * weights))
      (checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v) = .ok value at h
    cases hv : checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v with
    | error err => simp [hv, Functor.map, Except.map] at h
    | ok excess =>
      have hv' : (excess, (p.take 2).sum * weights) = value := by
        simpa [hv, Functor.map, Except.map] using h
      exact congrArg (fun pair : ℚ × ℚ => Except.ok pair.1) hv'

private theorem profile_signs (caps : List ℚ) (profile : List ℝ)
    (h : List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) caps profile) :
    (∀ c ∈ caps, 0 ≤ c) ∧ (∀ r ∈ profile, 0 ≤ r) ∧ 0 ≤ profile.sum := by
  induction h with
  | nil => simp
  | @cons cap r caps profile hv _ ih =>
    have hc : 0 ≤ cap := by exact_mod_cast hv.1.trans hv.2
    exact ⟨fun c hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hc) (ih.1 c),
      fun x hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hv.1) (ih.2.1 x),
      add_nonneg hv.1 ih.2.2⟩

/-- An accepted uncached vertex check bounds the true priced cost of its
fixed action mixture, regardless of the chosen reference profile. -/
private theorem pricedVertex_real_sound (g : Geometry) (actions : List Action)
    (p r : List ℚ) (value : ℚ × ℚ) (profile : List ℝ)
    (ha : ∀ a ∈ actions, validAction g a)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (hp : ∀ x ∈ p, 0 ≤ x)
    (accepted : pricedVertex {} g actions (actions.map Action.weight).sum p r = .ok value) :
    pricedCost (actions.map Action.weight).sum (List.zipWith (· * ·) p [1,1,1/1000])
      g.budgets (actionMixtureCosts g actions profile) ≤ (value.1 : ℝ) ∧ value.1 < 0 := by
  let rows := actionRows logInterval g actions r
  let prices := List.zipWith (· * ·) p [1,1,1/1000]
  let weight := (actions.map Action.weight).sum
  obtain ⟨href, hcheck⟩ := pricedVertex_uncached_check g actions weight p r value accepted
  obtain ⟨hcap, hn, hmass⟩ := profile_signs g.sizes profile hvalid
  have hmass' : 0 ≤ g.v := by rw [hprofile] at hmass; exact_mod_cast hmass
  have hb := actionRows_upper g actions r profile ha hvalid hn hc hxi hs hprofile href
  have hprices : ∀ x ∈ prices, 0 ≤ x := by
    intro x hx
    change x ∈ p.zipWith (· * ·) [1,1,1/1000] at hx
    have he := List.map_zip_eq_zipWith (f := fun q : ℚ × ℚ => q.1*q.2)
      (l := p) (l' := [1,1,1/1000])
    change (p.zip [1,1,1/1000]).map (fun q : ℚ × ℚ => q.1*q.2) =
      p.zipWith (· * ·) [1,1,1/1000] at he
    rw [← he] at hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    exact mul_nonneg (hp a ha) (by simp at hb; rcases hb with rfl | rfl <;> norm_num)
  let coeff := priceRows g.sizes.length (budgetRows weight rows g.budgets) prices
  have hwidth : coeff.tail.length = g.sizes.length := by
    rw [List.length_tail, priceRows_width _ _ _ _ _ hb]
    omega
  exact checkedPriceExcess_sound g.sizes.length rows _ profile prices g.budgets g.sizes
    weight g.v value.1 hb hprices hcap hmass' hprofile
    (cappedProfile_zip coeff.tail g.sizes profile hvalid hwidth) hcheck

structure Summary where
  leaves : ℕ := 0
  vertices : ℕ := 0
  headroom : Option ℚ := none
  deriving Repr

private def minOption (a b : Option ℚ) : Option ℚ :=
  match a,b with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, other => other

private def leafActions (g : Geometry) (node : ReplayLeaf) : Except String (List Action) := do
  let actions := node.actions
  if actions.isEmpty || !actions.all (fun a => decide (validAction g a)) then
    throw "invalid action mixture"
  return actions

private theorem leafActions_guards (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (h : leafActions g node = .ok actions) :
    actions ≠ [] ∧ ∀ a ∈ actions, validAction g a := by
  simp only [leafActions] at h
  split at h
  · contradiction
  next hcheck =>
    have heq : node.actions = actions := Except.ok.inj h
    subst actions
    have hflags : node.actions.isEmpty = false ∧
        (node.actions.all fun a => decide (validAction g a)) = true := by
      simpa using hcheck
    exact ⟨by intro hnil; simp [hnil] at hflags,
      fun a ha => of_decide_eq_true (List.all_eq_true.mp hflags.2 a ha)⟩

private def replayVertex (g : Geometry) (node : ReplayLeaf) (actions : List Action) (weights : ℚ)
    (price : List ℚ) (logs : Std.HashMap ℚ Interval) :
    Except String ((ℚ × ℚ) × Std.HashMap ℚ Interval) := do
  let r ← referenceAt node price
  let cache := actions.foldl (fun acc a =>
    fillLogCache acc (requiredLogs g.sizes r g.c g.v a.depth a.owners)) logs
  let result ← pricedVertex cache g actions weights price r
  return (result, cache)

private def replayVertices (g : Geometry) (node : ReplayLeaf) (actions : List Action) (weights : ℚ) :
    List (List ℚ) → Option ℚ → Std.HashMap ℚ Interval →
      Except String (Option ℚ × Std.HashMap ℚ Interval)
  | [], headroom, logs => .ok (headroom, logs)
  | price :: rest, headroom, logs => do
    let ((excess, sensitivity), logs) ← replayVertex g node actions weights price logs
    let next := if sensitivity > 0 then minOption headroom (some (-excess/sensitivity)) else headroom
    replayVertices g node actions weights rest next logs



private def walkLeaf (clipOnly : Bool) (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) : Except String (Summary × Std.HashMap ℚ Interval) := do
  if clipOnly then return (⟨1, polygon.length, none⟩, logs)
  let actions ← leafActions g node
  let (headroom, logs) ← replayVertices g node actions (actions.map Action.weight).sum polygon none logs
  return (⟨1, polygon.length, headroom⟩, logs)


private def walk (clipOnly : Bool) (g : Geometry) (tree : ReplayTree) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) : Except String (Summary × Std.HashMap ℚ Interval) := do
  if polygon.isEmpty then return ({}, logs)
  match tree with
  | .cut normal insideTree outsideTree =>
    let inside ← checkedClip polygon normal (-1)
    let outside ← checkedClip polygon normal 1
    let (x, logs) ← walk clipOnly g insideTree inside logs
    let (y, logs) ← walk clipOnly g outsideTree outside logs
    return (⟨x.leaves+y.leaves, x.vertices+y.vertices, minOption x.headroom y.headroom⟩, logs)
  | .leaf node => walkLeaf clipOnly g node polygon logs

private def leafAccepted (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) : Prop :=
  ∃ actions, leafActions g node = .ok actions ∧
    ∀ p ∈ polygon, ∃ r value, referenceAt node p = .ok r ∧
      pricedVertex {} g actions (actions.map Action.weight).sum p r = .ok value


private def rootPolygon : List (List ℚ) := [[1,0,0],[0,1,0],[0,0,1]]

private theorem leaf_priced_sound (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (h : leafAccepted g node polygon)
    (profile : List ℝ)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) :
    ∃ actions, leafActions g node = .ok actions ∧
      ∀ price ∈ convexHull ℝ (priceSet (polygon.map listPrice)),
        priceFunctional (actions.map Action.weight).sum g.budgets
          (actionMixtureCosts g actions profile) price < 0 := by
  obtain ⟨actions, ha, hvertices⟩ := h
  let measure := priceFunctional (actions.map Action.weight).sum g.budgets
    (actionMixtureCosts g actions profile)
  have hsub : priceSet (polygon.map listPrice) ⊆ {p | measure p < 0} := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,value,_,hcheck⟩ := hvertices p hp
    obtain ⟨hlen,hsign⟩ := pricedVertex_guards {} g actions _ p r value hcheck
    obtain ⟨hbound,hneg⟩ := pricedVertex_real_sound g actions p r value profile
      (leafActions_guards g node actions ha).2 hvalid hc hxi hs hprofile hsign hcheck
    change measure (realPrice (listPrice p)) < 0
    dsimp only [measure]
    rw [priceFunctional_vertex _ _ _ _ hlen]
    exact hbound.trans_lt (by exact_mod_cast hneg)
  exact ⟨actions,ha,fun _ hp =>
    convexHull_min hsub (convex_halfSpace_lt measure.toLinearMap.isLinear 0) hp⟩


private def leafMenu (g : Geometry) (tree : ReplayTree) : List (List Action) :=
  tree.leaves.filterMap fun data => (leafActions g data).toOption

private theorem checked_priced_sound (g : Geometry) (tree : ReplayTree)
    (checked : checkedLeaves (leafAccepted g) tree rootPolygon)
    (profile : List ℝ)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ))
    (price : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ leafMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 := by
  let valid (data : ReplayLeaf) (p : Fin 3 → ℝ) := ∃ actions,
    leafActions g data = .ok actions ∧
    priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) p < 0
  have root : rootPolygon.map listPrice = simplexPriceVertices 3 := by decide
  have hroot : price ∈ convexHull ℝ (priceSet (rootPolygon.map listPrice)) := by
    rw [root]
    exact simplexPriceVertices_cover price hn hp
  obtain ⟨data, hmem, actions, hactions, h⟩ := checkedLeaves_cover _ valid
    (fun data polygon ha p hm => by
      obtain ⟨actions, ha, hs⟩ := leaf_priced_sound g data polygon ha profile hvalid hc hxi
        hs hprofile
      exact ⟨actions, ha, hs p hm⟩) tree rootPolygon checked price hroot
  exact ⟨actions, List.mem_filterMap.mpr ⟨data, hmem, by simp [hactions, Except.toOption]⟩, h⟩


private def decodeReplay (decrease : ℚ) (witness : Json) : Except String (Geometry × ReplayTree) := do
  let b ← fieldRat witness "b"
  let c ← fieldRat witness "c"
  let v ← fieldRat witness "v"
  let xi ← fieldRat witness "matrix_exponent_slack"
  let reference ← fieldRat witness "dual_budget_reference"
  let edges := 0 :: (← rats (← witness.getObjVal? "balanced_mask_prefixes")) ++ [1]
  let sizes := List.zipWith (· - ·) edges.tail edges
  let budgets := replayBudgets b c v reference decrease
  if !(sizes.all (· > 0)) || b ≤ 0 || v ≤ 0 || 1 ≤ v then
    throw "invalid witness geometry"
  let treeJson ← witness.getObjVal? "dual_price_partition"
  let tree ← parseTree treeJson.compress.length treeJson
  return (⟨sizes,c,v,xi,budgets⟩, tree)

def witnessGeometry (witness : Json) (decrease : ℚ := 0) : Except String Geometry :=
  (decodeReplay decrease witness).map Prod.fst

def witnessMenu (witness : Json) (decrease : ℚ := 0) : Except String (List (List Action)) :=
  (decodeReplay decrease witness).map fun (g, tree) => leafMenu g tree

private theorem pricedVertex_empty (g : Geometry) (actions : List Action)
    (weights : ℚ) (p r : List ℚ) :
    pricedVertexWith logInterval g actions weights p r = pricedVertex {} g actions weights p r := by
  have he : cachedLog ({} : Std.HashMap ℚ Interval) = logInterval :=
    cachedLog_eq _ (by intro y value h; simp at h)
  simp only [pricedVertex, he]

private def checkVertexWithActions (log : ℚ → Interval) (g : Geometry)
    (node : ReplayLeaf) (actions : List Action)
    (price : List ℚ) : Bool :=
  ((referenceAt node price).bind fun r =>
    pricedVertexWith log g actions (actions.map Action.weight).sum price r).isOk

private def checkLeafVertexWith (log : ℚ → Interval) (g : Geometry)
    (node : ReplayLeaf) (price : List ℚ) : Bool :=
  match leafActions g node with
  | .error _ => false
  | .ok actions => checkVertexWithActions log g node actions price

/-- Verify one vertex and its leaf's common action list independently. -/
def checkLeafVertex (g : Geometry) (node : ReplayLeaf) (price : List ℚ) : Bool :=
  checkLeafVertexWith logInterval g node price

/-- Check the priced sum for already combined interval rows. -/
def checkVertexMixed (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) : Bool :=
  (pricedVertexFromRows g (actions.map Action.weight).sum price reference
    rows).isOk

/-- A dual support threshold certifies the price check without sorting the
shells in the concrete proof. -/
def checkVertexThreshold (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) (threshold : ℚ) : Bool :=
  let prices := List.zipWith (· * ·) price [1,1,1/1000]
  let weight := (actions.map Action.weight).sum
  let coeff := priceRows g.sizes.length (budgetRows weight rows g.budgets) prices
  !(price.length ≠ 3 || !(price.all (· ≥ 0))) &&
    !(reference.length ≠ g.sizes.length || !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) &&
    thresholdPriceCheck coeff g.sizes g.v threshold

theorem checkVertexThreshold_sound (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) (threshold : ℚ)
    (h : checkVertexThreshold g actions price reference rows threshold = true) :
    checkVertexMixed g actions price reference rows = true := by
  simp only [checkVertexThreshold, Bool.and_eq_true] at h
  obtain ⟨⟨hp,hr⟩,ht⟩ := h
  obtain ⟨hzero,hneg⟩ := thresholdPriceCheck_sound _ _ _ _ ht
  have hp' : (decide (price.length ≠ 3) || !(price.all (· ≥ 0))) = false := by simpa using hp
  have hr' : (decide (reference.length ≠ g.sizes.length) ||
      !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) = false := by simpa using hr
  simp only [checkVertexMixed, pricedVertexFromRows, hp', hr', Bool.false_eq_true,
    ↓reduceIte, checkedPriceExcess, hzero, hneg.not_ge, ne_self_iff_false]
  rfl

/-- Check the priced sum once the individual action rows have been computed. -/
def checkVertexAtoms (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (atoms : List (ℚ × List (List Interval))) : Bool :=
  checkVertexMixed g actions price reference (mixRows g.sizes.length atoms)

theorem checkVertexAtoms_of_mixed (g : Geometry) (actions : List Action)
    (price reference : List ℚ) (atoms : List (ℚ × List (List Interval)))
    (rows : List (List Interval)) (computed : mixRows g.sizes.length atoms = rows)
    (checked : checkVertexMixed g actions price reference rows = true) :
    checkVertexAtoms g actions price reference atoms = true := by
  simpa only [checkVertexAtoms, computed] using checked

/-- Certified action rows compose into the original vertex check. -/
theorem checkLeafVertexFromAtoms_sound (g : Geometry) (node : ReplayLeaf)
    (price reference : List ℚ) (actions : List Action) (atoms : List (ℚ × List (List Interval)))
    (hact : leafActions g node = .ok actions) (href : referenceAt node price = .ok reference)
    (hatoms : actions.map (actionAtomWith logInterval g reference) = atoms)
    (accepted : checkVertexAtoms g actions price reference atoms = true) :
    checkLeafVertex g node price = true := by
  simp only [checkLeafVertex, checkLeafVertexWith, hact, checkVertexWithActions, href,
    Except.bind, pricedVertexWith, actionRows, hatoms]
  exact accepted

def certifiedLogTable (entries : List (ℚ × Interval)) : Prop :=
  ∀ entry ∈ entries, entry.2 = logInterval entry.1



private def tableLog (entries : List (ℚ × Interval)) (y : ℚ) : Interval :=
  match entries.find? (fun entry => entry.1 == y) with
  | some entry => entry.2
  | none => logInterval y


/-- Check a vertex with explicitly supplied interval values. -/
def checkLeafVertexFromTable (entries : List (ℚ × Interval)) (g : Geometry)
    (node : ReplayLeaf) (price : List ℚ) : Bool :=
  checkLeafVertexWith (tableLog entries) g node price


def checkDecodedAt (g : Geometry) : ReplayTree → List (List ℚ) → Bool
  | _, [] => true
  | .leaf node, polygon => polygon.all (checkLeafVertex g node)
  | .cut normal inside outside, polygon =>
    match checkedClip polygon normal (-1), checkedClip polygon normal 1 with
    | .ok left, .ok right => checkDecodedAt g inside left && checkDecodedAt g outside right
    | _, _ => false

/-- A cache-free Boolean checker for typed data. -/
def checkDecoded (g : Geometry) (tree : ReplayTree) : Bool :=
  checkDecodedAt g tree rootPolygon

/-- Independently checked vertices compose into a leaf check. -/
theorem checkDecodedAt_leaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ))
    (h : ∀ p ∈ polygon, checkLeafVertex g node p = true) :
    checkDecodedAt g (.leaf node) polygon = true := by
  cases polygon with
  | nil => rfl
  | cons p rest =>
    simpa only [checkDecodedAt] using List.all_eq_true.mpr h

/-- Independently checked clips and children compose into a cut check. -/
theorem checkDecodedAt_cut (g : Geometry) (normal : List ℚ) (inside outside : ReplayTree)
    (polygon left right : List (List ℚ))
    (hl : checkedClip polygon normal (-1) = .ok left)
    (hr : checkedClip polygon normal 1 = .ok right)
    (hin : checkDecodedAt g inside left = true)
    (hout : checkDecodedAt g outside right = true) :
    checkDecodedAt g (.cut normal inside outside) polygon = true := by
  cases polygon with
  | nil => rfl
  | cons p rest => simp [checkDecodedAt, hl, hr, hin, hout]

private theorem checkDecodedAt_leaves (g : Geometry) (tree : ReplayTree)
    (polygon : List (List ℚ)) (h : checkDecodedAt g tree polygon = true) :
    checkedLeaves (leafAccepted g) tree polygon := by
  induction tree generalizing polygon with
  | leaf node =>
    cases polygon with
    | nil => exact Or.inl rfl
    | cons head tail =>
      generalize he : leafActions g node = parsed
      simp only [checkDecodedAt] at h
      cases parsed with
      | error err =>
        have hv := List.all_eq_true.mp h head List.mem_cons_self
        simp [checkLeafVertex, checkLeafVertexWith, he] at hv
      | ok actions =>
        refine Or.inr ⟨actions,he,?_⟩
        intro p hp
        have hv := List.all_eq_true.mp h p hp
        simp only [checkLeafVertex, checkLeafVertexWith, he, checkVertexWithActions] at hv
        cases href : referenceAt node p with
        | error err => simp [href, Except.bind, Except.isOk, Except.toBool] at hv
        | ok r =>
          rw [show (referenceAt node p).bind _ =
            pricedVertexWith logInterval g actions (actions.map Action.weight).sum p r by
              rw [href]; rfl] at hv
          rw [pricedVertex_empty] at hv
          cases hr : pricedVertex {} g actions (actions.map Action.weight).sum p r with
          | error err => simp [hr, Except.isOk, Except.toBool] at hv
          | ok value => exact ⟨r,value,rfl,hr⟩
  | cut normal inside outside ihl ihr =>
    cases polygon with
    | nil => exact Or.inl rfl
    | cons head tail =>
      simp only [checkDecodedAt] at h
      cases hl : checkedClip (head :: tail) normal (-1) <;>
        cases hr : checkedClip (head :: tail) normal 1 <;> simp [hl,hr] at h
      case ok.ok left right =>
        exact Or.inr ⟨left,right,hl,hr,ihl left h.1,ihr right h.2⟩

theorem checkDecoded_sound (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true)
    (profile : List ℝ)
    (valid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (price : Fin 3 → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ leafMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 :=
  checked_priced_sound g tree (checkDecodedAt_leaves g tree _ accepted)
    profile valid hc hxi hs hprofile price hn hp

/-- Check a typed rational witness without JSON parsing. -/
def replayDecoded (g : Geometry) (tree : ReplayTree) : Except String Summary :=
  (walk false g tree rootPolygon {}).map Prod.fst

def decodedMenu (g : Geometry) (tree : ReplayTree) : List (List Action) := leafMenu g tree

/-- Unnormalized budget excess of one stored mixture in the decoded menu. -/
noncomputable def decodedMixtureExcess (g : Geometry) (tree : ReplayTree) (profile : List ℝ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) : ℝ :=
  let actions := (decodedMenu g tree).get a
  mixtureExcess (actions.map Action.weight).sum g.budgets (actionMixtureCosts g actions profile) i

/-- Index action occurrences by the leaf mixture containing them and their
position in that mixture. Repeated actions keep their individual weights. -/
abbrev MenuAction (g : Geometry) (tree : ReplayTree) :=
  Σ a : Fin (decodedMenu g tree).length, Fin ((decodedMenu g tree).get a).length

def MenuAction.action {g : Geometry} {tree : ReplayTree} (b : MenuAction g tree) : Action :=
  ((decodedMenu g tree).get b.1).get b.2

def menuActionWeight (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) (b : MenuAction g tree) : ℚ :=
  if b.1 = a then b.action.weight else 0

noncomputable def actionBudgetExcess (g : Geometry) (profile : List ℝ)
    (a : Action) (i : Fin 3) : ℝ :=
  mixtureExcess 1 g.budgets
    (replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi profile) i

private theorem menu_actions_valid (g : Geometry) (tree : ReplayTree) (actions : List Action)
    (hm : actions ∈ decodedMenu g tree) : actions ≠ [] ∧ ∀ a ∈ actions, validAction g a := by
  obtain ⟨node,_,ha⟩ := List.mem_filterMap.mp hm
  cases he : leafActions g node with
  | error err => simp [he, Except.toOption] at ha
  | ok row =>
    have eq : row = actions := Option.some.inj (by simpa [he, Except.toOption] using ha)
    subst actions
    exact leafActions_guards g node row he

theorem menuActionWeight_nonneg (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) (b : MenuAction g tree) :
    0 ≤ menuActionWeight g tree a b := by
  have hr := (menu_actions_valid g tree _ (List.get_mem _ b.1)).2 _ (List.get_mem _ b.2)
  have hw : 0 < b.action.weight := hr.2.2.1
  unfold menuActionWeight
  split <;> simp [hw.le]

theorem menuActionWeight_total_pos (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) : 0 < ∑ b, menuActionWeight g tree a b := by
  let row := (decodedMenu g tree).get a
  have hvalid := menu_actions_valid g tree row (List.get_mem _ a)
  let _ : Nonempty (Fin row.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr hvalid.1)
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [menuActionWeight, ↓reduceIte]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro j _
    exact (hvalid.2 (row.get j) (List.get_mem _ j)).2.2.1
  · intro b _ hne
    simp [menuActionWeight,hne]
  · simp

private theorem mixtureExcess_get (weight : ℚ) (budgets : List ℚ) (costs : List ℝ)
    (i : Fin 3) (hc : i.val < costs.length) (hb : i.val < budgets.length) :
    mixtureExcess weight budgets costs i = costs[i.val]?.getD 0 -
      ((weight : ℝ) * (budgets[i.val] : ℝ)) := by
  simp only [mixtureExcess, budgetExcess, List.getElem?_map, List.zip, List.getElem?_zipWith,
    List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some,
    Rat.cast_mul]

theorem decodedMixtureExcess_eq_action_sum (g : Geometry) (tree : ReplayTree)
    (hbudgets : g.budgets.length = 3) (profile : List ℝ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) :
    decodedMixtureExcess g tree profile a i =
      ∑ b : MenuAction g tree, (menuActionWeight g tree a b : ℝ)*actionBudgetExcess g profile b.action i := by
  classical
  let row := (decodedMenu g tree).get a
  let costs (act : Action) := replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi profile
  let entries := row.map fun act => (act.weight, costs act)
  have hlen (act : Action) : (costs act).length = 3 := by simp [costs, replayActionCosts]
  obtain ⟨hwidth,hcoord⟩ := mixCosts_coordinates entries (by
    intro item hmem
    obtain ⟨act,_,rfl⟩ := List.mem_map.mp hmem
    exact hlen act)
  have hb : i.val < g.budgets.length := by rw [hbudgets]; exact i.isLt
  have hw : i.val < (mixCosts entries).length := by rw [hwidth]; exact i.isLt
  have hex (act : Action) : actionBudgetExcess g profile act i =
      (costs act)[i.val]?.getD 0 - (g.budgets[i.val] : ℝ) := by
    have hi : i.val < (costs act).length := by rw [hlen]; exact i.isLt
    change mixtureExcess 1 g.budgets (costs act) i = _
    rw [mixtureExcess_get _ _ _ _ hi hb, Rat.cast_one, one_mul]
  have hsum : decodedMixtureExcess g tree profile a i =
      ∑ j : Fin row.length, (row.get j).weight * actionBudgetExcess g profile (row.get j) i := by
    change mixtureExcess (row.map Action.weight).sum g.budgets (mixCosts entries) i = _
    rw [mixtureExcess_get _ _ _ _ hw hb, hcoord i]
    simp only [entries, List.map_map, Function.comp_def, ← Fin.sum_univ_fun_getElem,
      List.get_eq_getElem, hex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Rat.cast_sum]
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp [menuActionWeight, MenuAction.action, row]
  · intro b _ hne
    simp [menuActionWeight,hne]
  · simp

theorem continuous_decodedMixtureExcess (g : Geometry) (tree : ReplayTree) (n : ℕ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) :
    Continuous (fun x : Fin n → ℝ => decodedMixtureExcess g tree (List.ofFn x) a i) := by
  let actions := (decodedMenu g tree).get a
  obtain ⟨hlen,hcont⟩ := mixCosts_continuous g actions n
  have hi (x : Fin n → ℝ) :
      i.val < (actionMixtureCosts g ((decodedMenu g tree).get a) (List.ofFn x)).length := by
    change i.val < (actionMixtureCosts g actions (List.ofFn x)).length
    rw [hlen]
    exact i.isLt
  cases hbudget : g.budgets[i.val]? with
  | none =>
    have heq (x : Fin n → ℝ) : decodedMixtureExcess g tree (List.ofFn x) a i = 0 := by
      simp only [decodedMixtureExcess, mixtureExcess, budgetExcess,
        List.getElem?_map, List.zip, List.getElem?_zipWith, List.getElem?_eq_getElem (hi x),
        hbudget, Option.map_none, Option.getD_none]
    simp only [heq]
    exact continuous_const
  | some b =>
    have heq (x : Fin n → ℝ) : decodedMixtureExcess g tree (List.ofFn x) a i =
        (actionMixtureCosts g actions (List.ofFn x))[i.val]?.getD 0 -
          (((actions.map Action.weight).sum*b : ℚ) : ℝ) := by
      simp only [decodedMixtureExcess, mixtureExcess, budgetExcess, actions,
        List.getElem?_map, List.zip, List.getElem?_zipWith, List.getElem?_eq_getElem (hi x),
        hbudget, Option.map_some, Option.getD_some]
    simp only [heq]
    exact (hcont i).sub continuous_const

/-- On a compact family of feasible profiles with continuous costs, typed
certificate acceptance gives one denominator for all mixtures. -/
theorem checkDecoded_uniform_grid {X : Type*} [TopologicalSpace X]
    (g : Geometry) (tree : ReplayTree) (accepted : checkDecoded g tree = true)
    (profiles : Set X) (compact : IsCompact profiles) (hne : profiles.Nonempty)
    (profile : X → List ℝ)
    (valid : ∀ x ∈ profiles, List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) g.sizes (profile x))
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (mass : ∀ x ∈ profiles, (profile x).sum = (g.v : ℝ))
    (cont : ∀ a i, ContinuousOn (fun x => decodedMixtureExcess g tree (profile x) a i) profiles) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ profiles, ∃ q : Fin (decodedMenu g tree).length → ℤ,
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * decodedMixtureExcess g tree (profile x) a i) ≤ 0 := by
  let factor (i : Fin 3) : ℝ := (listPrice [1,1,1/1000] i : ℚ)
  let cost (x : X) (a : Fin (decodedMenu g tree).length) (i : Fin 3) :=
    factor i * decodedMixtureExcess g tree (profile x) a i
  have hprice (x : X) (hx : x ∈ profiles) (p : Fin 3 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 3)) :
      ∃ a, (∑ i, p i * cost x a i) < 0 := by
    obtain ⟨actions, hmem, hlt⟩ := checkDecoded_sound g tree accepted (profile x)
      (valid x hx) hc hxi hs (mass x hx) p hp.1 hp.2
    change actions ∈ decodedMenu g tree at hmem
    obtain ⟨a, rfl⟩ := List.get_of_mem hmem
    rw [priceFunctional_eq_sum] at hlt
    exact ⟨a,hlt⟩
  let _ : Nonempty (Fin (decodedMenu g tree).length) := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,_⟩ := hprice x hx _ (single_mem_stdSimplex ℝ (0 : Fin 3))
    exact ⟨a⟩
  obtain ⟨D,hD,grid⟩ := strict_prices_imply_uniform_grid profiles compact hne cost
    (fun a i => continuousOn_const.mul (cont a i)) hprice
  refine ⟨D,hD,?_⟩
  intro x hx
  obtain ⟨q,hn,hsum,hcost⟩ := grid x hx
  refine ⟨q,hn,hsum,?_⟩
  intro i
  have hpos : 0 < factor i := by fin_cases i <;> norm_num [factor, listPrice]
  apply nonpos_of_mul_nonpos_left _ hpos
  rw [Finset.sum_mul]
  exact (Finset.sum_congr rfl (fun a _ => by unfold cost; ring)).le.trans (hcost i)

/-- The fixed-dimensional shell box with the prescribed total mass is the
compact profile domain needed by the uniform grid theorem. -/
theorem checkDecoded_shell_grid (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) :
    let profiles := cappedProfiles (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ)
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ profiles, ∃ q : Fin (decodedMenu g tree).length → ℤ,
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * decodedMixtureExcess g tree (List.ofFn x) a i) ≤ 0 := by
  let caps (i : Fin g.sizes.length) : ℝ := (g.sizes.get i : ℚ)
  have hsum : ∑ i, caps i = 1 := by
    unfold caps
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, hs, Rat.cast_one]
  have hne := cappedProfiles_nonempty caps (g.v : ℝ)
    (fun i => Rat.cast_nonneg.mpr (nonnegative i)) hsum (by exact_mod_cast hv) (by exact_mod_cast hv')
  refine checkDecoded_uniform_grid g tree accepted _ (isCompact_cappedProfiles caps _) hne
    List.ofFn ?_ hc hxi hs ?_ (fun a i => (continuous_decodedMixtureExcess g tree _ a i).continuousOn)
  · intro x hx
    apply List.forall₂_iff_get.mpr
    refine ⟨List.length_ofFn.symm, ?_⟩
    intro j hj hj'
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨hx.1.1 ⟨j,hj⟩, hx.1.2 ⟨j,hj⟩⟩
  · intro x hx
    rw [List.sum_ofFn]
    exact hx.2

/-- Accepted price data supplies action budgets and realizable quotas for
every shell profile using the same, arbitrarily large fixed part count. -/
theorem checkDecoded_shell_assignment (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) (minParts : ℕ) :
    let profiles := cappedProfiles (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ)
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ x ∈ profiles, ∃ quota : Fin H → ℕ,
      (∑ b, quota b = F) ∧
      (∀ i, (∑ b, (quota b : ℝ)/F*actionBudgetExcess g (List.ofFn x) (decode b).action i) ≤ 0) ∧
      ∀ (dim : ℕ) (counts : Fin F → Fin dim → ℚ) (unit : Fin dim) (B : ℚ),
        (∀ f, counts f unit = 1) → 0 ≤ B → (∀ f j, |counts f j| ≤ B) →
        ∃ a, chooseAssignment counts (fun b => (quota b : ℚ)/F) quota B = some a := by
  classical
  let decode := (Fintype.equivFin (MenuAction g tree)).symm
  let weight (a : Fin (decodedMenu g tree).length) (b : Fin (Fintype.card (MenuAction g tree))) :=
    menuActionWeight g tree a (decode b)
  obtain ⟨D,hD,grid⟩ := checkDecoded_shell_grid g tree accepted hc hxi hs nonnegative hv hv'
  have hweight (a : Fin (decodedMenu g tree).length) : 0 < ∑ b, weight a b := by
    exact (decode.sum_comp (menuActionWeight g tree a)).symm ▸ menuActionWeight_total_pos g tree a
  obtain ⟨F,hF,hsize,assign⟩ := uniform_assignment_for_rational_menu (I := Fin 3)
    _ D minParts hD weight (fun a b => menuActionWeight_nonneg g tree a (decode b)) hweight
  refine ⟨F,hF,hsize,?_⟩
  intro x hx
  obtain ⟨q,hq,hsum,hex⟩ := grid x hx
  let qn (a : Fin (decodedMenu g tree).length) := (q a).toNat
  have hqn (a : Fin (decodedMenu g tree).length) : (qn a : ℤ) = q a := Int.toNat_of_nonneg (hq a)
  have hqsum : ∑ a, qn a = D := by
    have hh : ((∑ a, qn a : ℕ) : ℤ) = (D : ℤ) := by
      rw [Nat.cast_sum]
      simpa only [hqn] using hsum
    exact_mod_cast hh
  obtain ⟨quota,hquota,hcost,hsearch⟩ := assign qn hqsum
  refine ⟨quota,hquota,?_,hsearch⟩
  apply hcost (fun b => actionBudgetExcess g (List.ofFn x) (decode b).action)
  intro i
  have he (a : Fin (decodedMenu g tree).length) :
      (∑ b, (weight a b : ℝ)*actionBudgetExcess g (List.ofFn x) (decode b).action i) =
        decodedMixtureExcess g tree (List.ofFn x) a i := by
    rw [decodedMixtureExcess_eq_action_sum g tree hbudgets]
    exact decode.sum_comp (fun b => (menuActionWeight g tree a b : ℝ)*
      actionBudgetExcess g (List.ofFn x) b.action i)
  simp only [he]
  have hcast (a : Fin (decodedMenu g tree).length) : (qn a : ℝ) = (q a : ℝ) := by exact_mod_cast hqn a
  simp only [hcast]
  have hr := hex i
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hr
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  simpa only [zero_mul] using (div_le_iff₀ hD').mp hr

private theorem continuous_actionBudgetExcess (g : Geometry) (n : ℕ)
    (a : Action) (i : Fin 3) :
    Continuous (fun x : Fin n → ℝ => actionBudgetExcess g (List.ofFn x) a i) := by
  let cost (x : Fin n → ℝ) :=
    replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi (List.ofFn x)
  have hi (x) : i.val < (cost x).length := by simpa [cost, replayActionCosts] using i.isLt
  dsimp only [cost] at hi
  cases h : g.budgets[i.val]? with
  | none =>
    have he (x : Fin n → ℝ) : actionBudgetExcess g (List.ofFn x) a i = 0 := by
      simp only [actionBudgetExcess, mixtureExcess, budgetExcess, List.getElem?_map, List.zip,
        List.getElem?_zipWith, List.getElem?_eq_getElem (hi x), h, Option.map_none, Option.getD_none]
    simp only [he]
    exact continuous_const
  | some b =>
    have he (x : Fin n → ℝ) : actionBudgetExcess g (List.ofFn x) a i =
        (cost x)[i.val]?.getD 0 - (b : ℝ) := by
      simp only [actionBudgetExcess, mixtureExcess, budgetExcess, List.getElem?_map, List.zip,
        List.getElem?_zipWith, List.getElem?_eq_getElem (hi x), h, Option.map_some, Option.getD_some, cost,
        one_mul]
    simp only [he, cost]
    exact (continuous_replayActionCosts n g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi
      i.val).sub continuous_const





private def replayWith (clipOnly : Bool) (decrease : ℚ) (witness : Json) : Except String Summary := do
  let (g, tree) ← decodeReplay decrease witness
  if clipOnly then return (← walk true g tree rootPolygon {}).1
  else replayDecoded g tree

/-- Check the price certificate directly at tightened startup and read budgets. -/
def replayAtBudgetDecrease (decrease : ℚ) : Json → Except String Summary :=
  replayWith false decrease

def replay : Json → Except String Summary := replayAtBudgetDecrease 0

def replayClipCoverage : Json → Except String Summary := replayWith true 0



end APSP.PriceCertificate.PriceTreeReplay

def main (args : List String) : IO Unit := do
  let (path, replay) ← match args with
    | [path] => pure (path, APSP.PriceCertificate.PriceTreeReplay.replay)
    | ["--clip-only", path] => pure (path, APSP.PriceCertificate.PriceTreeReplay.replayClipCoverage)
    | ["--decrease", amount, path] =>
      match APSP.PriceCertificate.PriceTreeReplay.rat (.str amount) with
      | .ok value => pure (path, APSP.PriceCertificate.PriceTreeReplay.replayAtBudgetDecrease value)
      | .error err => throw (IO.userError err)
    | _ => throw (IO.userError "usage: PriceTreeReplay [--clip-only | --decrease RATIONAL] WITNESS.json")
  let raw ← IO.FS.readFile path
  match Lean.Json.parse raw >>= replay with
  | .ok report => IO.println (repr report)
  | .error err => throw (IO.userError err)

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open Filter
open ActionReplay (logInterval logInterval_sound_pos)

/-- Reserve one rational grid unit below the computed headroom. -/
def budgetDecrease (headroom : ℚ) : ℚ :=
  (max 0 (⌊headroom * 10^14⌋ - 1) : ℤ) / (10^14 : ℚ)





/-- A rational threshold sufficient for the final startup and read savings of
the saved endpoint, with the stated balance, prime-pool and overhead charges. -/
theorem savedEndpoint_savings (decrease : ℝ) (h : (20342514 : ℝ)/10^15 ≤ decrease) :
    3 - (299135195 : ℝ)/10^8 + 3/10^10 +
      (8920555190270674 / 10^17 : ℝ)*(decrease - 1/10^10) -
      (4460277595135337 / 10^17 : ℝ)/10^12 - 1/10^13 >
      3 - (29913519478954 : ℝ)/10^13 + 1/10^12 := by
  linarith only [h]


/-- The rational value returned by the full executable replay. The
comparison here is checked by the kernel. -/
def reportedHeadroom : ℚ :=
  7010785692179398146858626046833894349462541772736082948875 /
  344636228365349063198918105481875550285966391204794871179225595904


/-- A direct budget decrease that suffices for the saved endpoint. -/
def savedBudgetDecrease : ℚ := 20342514 / 10^15


/-- The two final-phase savings follow directly from the tightened budgets
used by the executable price checker. -/
theorem saved_replay_final_phase :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let e : ℝ := 2*(b : ℝ)
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    target < e*(PriceTreeReplay.realPrimeGain c v -
      ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10) - (b : ℝ)/10^12 - 1/10^13 ∧
    target < (b : ℝ)-e*(((budgets[1]?.getD 0 : ℚ) : ℝ)+1/10^10) -
      (b : ℝ)/10^12 - 1/10^13 := by
  dsimp only
  obtain ⟨hstart, hread, _⟩ := PriceTreeReplay.replayBudgets_spec
    (4460277595135337/10^17) (10107/1000) (8024864471460624/10^17)
    (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num) (by norm_num)
  have hmargin := savedEndpoint_savings (savedBudgetDecrease : ℝ) (by
    norm_num [savedBudgetDecrease])
  norm_num [savedBudgetDecrease] at hstart hread hmargin ⊢
  constructor <;> linarith only [hstart, hread, hmargin]

/-- The saved high-group startup and read savings and the high-column
guard hold throughout the full-fold prime schedule. -/
theorem saved_replay_high_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let startup : ℝ := PriceTreeReplay.realPrimeGain c v -
      ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10
    let reads : ℝ := ((budgets[1]?.getD 0 : ℚ) : ℝ) + 1/10^10
    let columns : ℝ := ((budgets[2]?.getD 0 : ℚ) : ℝ) + 1/10^10
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*startup-charge ∧
      target < (b : ℝ)-((b : ℝ)+x)*reads-charge ∧
      1/10^12 < 1-(b : ℝ)-((b : ℝ)+x)*columns := by
  dsimp only
  intro hx hxb
  obtain ⟨hgroup, hread⟩ := saved_replay_final_phase
  obtain ⟨_, _, hcolumns⟩ := PriceTreeReplay.replayBudgets_spec
    (4460277595135337/10^17) (10107/1000) (8024864471460624/10^17)
    (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num) (by norm_num)
  try dsimp only at hcolumns
  rw [hcolumns]
  set b : ℝ := ((4460277595135337 / 10^17 : ℚ) : ℝ)
  have hb : b = 4460277595135337 / 10^17 := by norm_num [b]
  have hleft : -b ≤ x := by linarith [hx, hb]
  set target : ℝ := 3-29913519478954/10^13+1/10^12
  have hendL : target < 2*b-(b/10^12+1/10^13) := by norm_num [target, hb]
  have hendR : target < b-(b/10^12+1/10^13) := by norm_num [target, hb]
  constructor
  · by_cases hs : 0 ≤ PriceTreeReplay.realPrimeGain (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ) -
        ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
          (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) -
          1/10^10 - 1
    · have hp := mul_nonneg (show 0 ≤ x+b by linarith) hs
      nlinarith
    · have hp := mul_nonneg (show 0 ≤ b-x by linarith) (neg_nonneg.mpr (le_of_not_ge hs))
      nlinarith
  · constructor
    · by_cases hs : 0 ≤ ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
          (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ) + (1/10^10 : ℝ)
      · have hp := mul_nonneg (show 0 ≤ b-x by linarith) hs
        nlinarith
      · have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b+x by linarith) (le_of_not_ge hs)
        nlinarith
    · have hpos : 0 ≤ (1-b-3/10^10)/(2*b)+1/10^10 := by norm_num [hb]
      have hp := mul_nonneg (show 0 ≤ b-x by linarith) hpos
      have hf : (1/10^12 : ℝ) < 1-b-(2*b)*((1-b-3/10^10)/(2*b)+1/10^10) := by
        norm_num [hb]
      nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The mask-preparation positive part uses the saved startup budget
itself, since that rational budget is positive. -/
theorem saved_replay_startup_budget_pos :
    0 < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
  decide +kernel

/-- Mask preparation obeys the charged endpoint throughout the prime
schedule, using the same startup budget as the high groups. -/
theorem saved_replay_mask_preparation (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*(PriceTreeReplay.realPrimeGain c v -
        max 0 ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10)-charge := by
  dsimp only
  intro hx hxb
  have hpos : (0 : ℝ) < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
    exact_mod_cast saved_replay_startup_budget_pos
  rw [max_eq_right hpos.le]
  exact (saved_replay_high_phases x hx hxb).1

/-- The high-base, dense initialization, bookkeeping, and witness-scan
charges meet the saved endpoint throughout the full-fold phases. -/
theorem saved_replay_full_fold_basic_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*PriceTreeReplay.realPrimeGain c v-charge ∧
      target < 1-(3/2 : ℝ)*x-charge ∧
      target < (b : ℝ)-charge ∧
      target < 1-(b : ℝ)-charge := by
  dsimp only
  intro hx hxb
  have hstartup := (saved_replay_high_phases x hx hxb).1
  have hpos : (0 : ℝ) < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
    exact_mod_cast saved_replay_startup_budget_pos
  have he : 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) := by positivity
  have hdiff := mul_nonneg he (show 0 ≤
      (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
        (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) : ℝ)
        + 1/10^10 by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hstartup, hdiff]
  · norm_num at hxb ⊢
    linarith
  · norm_num
  · norm_num

/-- Band-width exponent per unit folded dimension at the saved aspect. -/
noncomputable def savedFullFoldBandRate : ℝ :=
  9107/1000 + ((10107/1000)*Real.log (10107/1000) -
    (9107/1000)*Real.log (9107/1000))/(2*Real.log 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldBandRate_upper : savedFullFoldBandRate < 57300323/5000000 := by
  have hq : (10107/1000 : ℚ)*(logInterval (10107/1000)).hi -
      (9107/1000 : ℚ)*(logInterval (9107/1000)).lo <
        (57300323/5000000-9107/1000)*2*(logInterval 2).lo := by
    decide +kernel
  have hqR : (10107/1000 : ℝ)*((logInterval (10107/1000)).hi : ℝ) -
      (9107/1000 : ℝ)*((logInterval (9107/1000)).lo : ℝ) <
        (57300323/5000000-9107/1000)*2*((logInterval 2).lo : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt.mpr hq : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
  have h₁ := (logInterval_sound_pos (10107/1000) (by norm_num)).2
  have h₂ := (logInterval_sound_pos (9107/1000) (by norm_num)).1
  have h₃ := (logInterval_sound_pos 2 (by norm_num)).1
  have hden : 0 < 2*Real.log 2 := by positivity
  unfold savedFullFoldBandRate
  rw [add_comm]
  apply (lt_sub_iff_add_lt).mp
  rw [div_lt_iff₀ hden]
  norm_num at h₁ h₂ h₃
  linarith only [hqR, h₁, h₂, h₃]

/-- The saved band and low-column guards hold at every full-fold phase.
Combining the band margin with the base-product saving pays for the
high encoder in the same phases. -/
theorem saved_replay_band_encoder_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      1/10^12 < 1+x/2-((b : ℝ)+x)*savedFullFoldBandRate ∧
      1/10^12 < 1-(b : ℝ)-((b : ℝ)+x)*(1/5)*11 ∧
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*
        (savedFullFoldBandRate-PriceTreeReplay.realPrimeGain c v)-charge := by
  dsimp only
  intro hx hxb
  have hbase := (saved_replay_full_fold_basic_phases x hx hxb).1
  have hp := mul_nonneg (show 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) by positivity)
    (le_of_lt (sub_pos.mpr savedFullFoldBandRate_upper))
  have hband : (1/10^12 : ℝ) < 1+x/2-
      (((4460277595135337 / 10^17 : ℚ) : ℝ)+x)*savedFullFoldBandRate := by
    norm_num at hxb hp ⊢
    nlinarith only [hp, hxb]
  refine ⟨hband, ?_, ?_⟩
  · norm_num at hxb ⊢
    linarith only [hxb]
  · nlinarith only [hbase, hband]

private theorem binaryEntropy_upper_from_logs (p bound : ℚ) (hp : 0 < p) (hp' : p < 1)
    (hbound : 0 ≤ bound)
    (h : -p*(logInterval p).lo-(1-p)*(logInterval (1-p)).lo <
      bound*(logInterval 2).lo) :
    binomialEntropy 1 (p : ℝ) < (bound : ℝ) := by
  have hR : -(p : ℝ)*((logInterval p).lo : ℝ) - (1-(p : ℝ))*((logInterval (1-p)).lo : ℝ) <
      (bound : ℝ)*((logInterval 2).lo : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_neg, Rat.cast_one] using
      (Rat.cast_lt.mpr h : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
  have h₁ := (logInterval_sound_pos p hp).1
  have h₂ := (logInterval_sound_pos (1-p) (by linarith)).1
  have h₃ := (logInterval_sound_pos 2 (by decide)).1
  have hpR : 0 ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hqR : 0 ≤ 1-(p : ℝ) := by exact_mod_cast (show 0 ≤ 1-p by linarith)
  have hbR : 0 ≤ (bound : ℝ) := by exact_mod_cast hbound
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at h₂ h₃
  have ha := mul_le_mul_of_nonneg_left h₁ hpR
  have hb := mul_le_mul_of_nonneg_left h₂ hqR
  have hc := mul_le_mul_of_nonneg_left h₃ hbR
  rw [binomialEntropy_mul_log, div_lt_iff₀ (Real.log_pos (by norm_num))]
  simp only [Real.log_one, mul_zero, zero_sub]
  linarith only [hR, ha, hb, hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldLowEntropy_upper :
    binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) < 40305471/10^8 := by
  have h := binaryEntropy_upper_from_logs (8024864471460624/10^17) (40305471/10^8)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

/-- The saved low-read phase uses the rational rectangular bound
12.1 at shape (1.1, 1, 11), with its positive multiplication loss. -/
theorem saved_replay_low_read_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    let W : ℝ := 121/10+1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-((b : ℝ)+x)*(binomialEntropy 1 v + (1/5)*(W-11-11/10))-charge := by
  dsimp only
  intro hx hxb
  have hp := mul_nonneg (show 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) by positivity)
    (le_of_lt (sub_pos.mpr savedFullFoldLowEntropy_upper))
  norm_num at hxb hp ⊢
  nlinarith only [hxb, hp]

noncomputable def savedFullFoldGamma : ℝ :=
  binomialEntropy 1 (((1/2-8024864471460624/10^17)/(9107/1000) : ℚ) : ℝ)/2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldGamma_bounds : 0 < savedFullFoldGamma ∧ savedFullFoldGamma < 135/1000 := by
  let p : ℚ := (1/2-8024864471460624/10^17)/(9107/1000)
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp' : (p : ℝ) < 1 := by norm_num [p]
  have hu := binaryEntropy_upper_from_logs p (27/100)
    (by norm_num [p]) (by norm_num [p]) (by norm_num) (by decide +kernel)
  change 0 < binomialEntropy 1 (p : ℝ)/2 ∧ binomialEntropy 1 (p : ℝ)/2 < 135/1000
  constructor
  · unfold binomialEntropy
    simp only [div_one, one_mul]
    have h₁ := Real.log_neg hp hp'
    have h₂ := Real.log_neg (show 0 < 1-(p : ℝ) by linarith) (show 1-(p : ℝ) < 1 by linarith)
    have he : 0 < -(p : ℝ)*Real.log (p : ℝ) - (1-(p : ℝ))*Real.log (1-(p : ℝ)) := by
      exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg (by linarith) h₂)
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) h₁))
    exact div_pos (div_pos he (Real.log_pos (by norm_num))) (by norm_num)
  · norm_num at hu ⊢
    linarith

/-- The root and residual encoder rates fit the saved endpoint at all
full-fold phases. -/
theorem saved_replay_low_encoder_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    let W : ℝ := 121/10+1/10^13
    let root := savedFullFoldBandRate-2*(9107/1000) +
      (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) + binomialEntropy 1 v
    let residual := savedFullFoldBandRate+binomialEntropy 1 v+(1/5)*(W-11) -
      (1/5)/(2*savedFullFoldGamma)
    0 ≤ x → x ≤ (b : ℝ) →
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*root-charge ∧
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*residual-charge := by
  dsimp only
  intro hx hxb
  have hlog := Real.log_lt_log (show 0 < (3 : ℝ)^5 by positivity)
    (show (3 : ℝ)^5 < (2 : ℝ)^8 by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hrootlog : (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) < 16 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)]
    norm_num at hlog ⊢
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  obtain ⟨hg, hg'⟩ := savedFullFoldGamma_bounds
  have hrebate : (74/100 : ℝ) < (1/5)/(2*savedFullFoldGamma) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*savedFullFoldGamma)]
    linarith
  have ht := savedFullFoldBandRate_upper
  have hv := savedFullFoldLowEntropy_upper
  have he : 0 ≤ (((4460277595135337/10^17 : ℚ) : ℝ) + x) := by positivity
  have hroot : savedFullFoldBandRate-2*(9107/1000) +
      (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) +
      binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) ≤ 10 := by
    linarith only [ht, hv, hrootlog]
  have hres : savedFullFoldBandRate+binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) +
      (1/5)*(121/10+1/10^13-11) - (1/5)/(2*savedFullFoldGamma) ≤ 11344/1000 := by
    linarith only [ht, hv, hrebate]
  have hR := mul_le_mul_of_nonneg_left hroot he
  have hS := mul_le_mul_of_nonneg_left hres he
  constructor <;> norm_num at hxb hR hS ⊢ <;> nlinarith only [hxb, hR, hS]






/-- Charged savings for the eleven terms of the saved full-fold ledger. -/
noncomputable def savedFullFoldPhaseSavings (x : ℝ) : List ℝ :=
  let b : ℚ := 4460277595135337 / 10^17
  let c : ℚ := 10107 / 1000
  let v : ℚ := 8024864471460624 / 10^17
  let e := (b : ℝ)+x
  let charge := (b : ℝ)/10^12+1/10^13
  let gain := PriceTreeReplay.realPrimeGain c v
  let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
  let startup := ((budgets[0]?.getD 0 : ℚ) : ℝ)
  let reads := ((budgets[1]?.getD 0 : ℚ) : ℝ)
  let W : ℝ := 121/10+1/10^13
  let psi := binomialEntropy 1 v
  let root := savedFullFoldBandRate-2*(9107/1000) +
    (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2)+psi
  let residual := savedFullFoldBandRate+psi+(1/5)*(W-11)-(1/5)/(2*savedFullFoldGamma)
  [(b : ℝ)-x+e*gain-charge,
    1-(3/2 : ℝ)*x-charge,
    (b : ℝ)-charge,
    1-(b : ℝ)-charge,
    (b : ℝ)-x+e*(gain-startup-1/10^10)-charge,
    (b : ℝ)-e*(reads+1/10^10)-charge,
    (b : ℝ)-x+e*(gain-max 0 startup-1/10^10)-charge,
    1+(b : ℝ)-x/2-e*(savedFullFoldBandRate-gain)-charge,
    (b : ℝ)-e*(psi+(1/5)*(W-11-11/10))-charge,
    1+(b : ℝ)-x/2-e*root-charge,
    1+(b : ℝ)-x/2-e*residual-charge]

theorem savedFullFoldPhaseSavings_lower (x : ℝ)
    (hx : 0 ≤ x) (hxb : x ≤ ((4460277595135337/10^17 : ℚ) : ℝ))
    (s : ℝ) (hs : s ∈ savedFullFoldPhaseSavings x) :
    3-29913519478954/10^13+1/10^12 < s := by
  obtain ⟨hbase, hdense, hbook, hwitness⟩ := saved_replay_full_fold_basic_phases x hx hxb
  obtain ⟨hgroup, hread, _⟩ := saved_replay_high_phases x hx hxb
  have hmask := saved_replay_mask_preparation x hx hxb
  have hhigh := (saved_replay_band_encoder_phases x hx hxb).2.2
  have hlow := saved_replay_low_read_phases x hx hxb
  obtain ⟨hroot, hresidual⟩ := saved_replay_low_encoder_phases x hx hxb
  simp only [savedFullFoldPhaseSavings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h <;> subst s <;> assumption












/-- The equality-stage budget is logarithmic in the matrix dimension when
the input incidence count is bounded by a fixed polynomial. -/
theorem equalityStageBudget_log_le {n incidences degree : ℕ} (hn : 2 ≤ n)
    (hincidences : incidences ≤ n^degree) :
    ((Nat.log 2 incidences+1 : ℕ) : ℝ) ≤
      ((degree : ℝ)+1) / Real.log 2 * Real.log n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hpow : (2 : ℝ)^(Nat.log 2 incidences) ≤ (n : ℝ)^degree := by
    exact_mod_cast (show 2^(Nat.log 2 incidences) ≤ n^degree by
      by_cases hzero : incidences = 0
      · subst incidences
        simp only [Nat.log_zero_right, pow_zero]
        exact Nat.succ_le_of_lt (by positivity)
      · exact (Nat.pow_log_le_self 2 hzero).trans hincidences)
  have hm := Real.log_le_log (show 0 < (2 : ℝ)^(Nat.log 2 incidences) by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hm
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith only [hm, hlogn]


end APSP.PriceCertificate

end

section

/-!
Kernel-friendly exact rational arithmetic for the price certificate.

`F` stores the rational `num / (den+1)` without normalization, so each
operation is a few GMP-accelerated `Nat`/`Int` steps in the kernel. Every
operation has a value lemma, so mirrored computations equal the original
`ℚ` computations exactly, including outward rounding.
-/

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate

/-- The rational `num / (den+1)`. -/
structure F where
  num : Int
  den : Nat

namespace F

def val (x : F) : ℚ := (x.num : ℚ) / ((x.den : ℚ) + 1)

theorem den_pos (x : F) : (0 : ℚ) < (x.den : ℚ) + 1 := by positivity

def ofRat (q : ℚ) : F := ⟨q.num, q.den - 1⟩
def ofInt (n : Int) : F := ⟨n, 0⟩
def zero : F := ⟨0, 0⟩

def add (x y : F) : F :=
  if Nat.beq x.den y.den then ⟨x.num + y.num, x.den⟩
  else ⟨x.num * ((y.den + 1 : Nat) : Int) + y.num * ((x.den + 1 : Nat) : Int),
    x.den * y.den + x.den + y.den⟩

def neg (x : F) : F := ⟨-x.num, x.den⟩
def sub (x y : F) : F := add x (neg y)
def mul (x y : F) : F := ⟨x.num * y.num, x.den * y.den + x.den + y.den⟩

def inv (x : F) : F :=
  match x.num with
  | .ofNat 0 => zero
  | .ofNat (n+1) => ⟨((x.den + 1 : Nat) : Int), n⟩
  | .negSucc n => ⟨-((x.den + 1 : Nat) : Int), n⟩

def div (x y : F) : F := mul x (inv y)

def le (x y : F) : Bool := decide (x.num * ((y.den + 1 : Nat) : Int) ≤ y.num * ((x.den + 1 : Nat) : Int))
def lt (x y : F) : Bool := decide (x.num * ((y.den + 1 : Nat) : Int) < y.num * ((x.den + 1 : Nat) : Int))

def min (x y : F) : F := if le x y then x else y
def max (x y : F) : F := if le x y then y else x

def floor (x : F) : Int := x.num / ((x.den + 1 : Nat) : Int)

/-- Signed power through the accelerated `Nat.pow`. -/
def pow (x : F) (n : Nat) : F :=
  let m : Int := ((x.num.natAbs ^ n : Nat) : Int)
  ⟨if x.num < 0 ∧ n % 2 = 1 then -m else m, (x.den + 1) ^ n - 1⟩

theorem den_cast (x : F) : (((x.den + 1 : Nat) : Int) : ℚ) = (x.den : ℚ) + 1 := by push_cast; ring

theorem val_eq (x : F) : x.val = (x.num : ℚ) / (((x.den + 1 : Nat) : Int) : ℚ) := by
  rw [den_cast]; rfl

@[simp] theorem val_ofRat (q : ℚ) : (ofRat q).val = q := by
  have h : ((q.den - 1 : ℕ) : ℚ) + 1 = q.den := by
    have := q.den_pos
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [val, ofRat, h, Rat.num_div_den]

@[simp] theorem val_ofInt (n : Int) : (ofInt n).val = n := by simp [val, ofInt]

@[simp] theorem val_zero : zero.val = 0 := by simp [val, zero]

@[simp] theorem val_add (x y : F) : (add x y).val = x.val + y.val := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold add
  split
  next h =>
    have h' : x.den = y.den := Nat.eq_of_beq_eq_true h
    simp only [val, h', Int.cast_add, add_div]
  next =>
    simp only [val]
    push_cast
    field_simp
    ring

@[simp] theorem val_neg (x : F) : (neg x).val = -x.val := by
  simp [val, neg, neg_div]

@[simp] theorem val_sub (x y : F) : (sub x y).val = x.val - y.val := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (x y : F) : (mul x y).val = x.val * y.val := by
  have hx := x.den_pos
  have hy := y.den_pos
  simp only [val, mul]
  push_cast
  field_simp
  ring

@[simp] theorem val_inv (x : F) : (inv x).val = x.val⁻¹ := by
  obtain ⟨num, den⟩ := x
  have hd : (0 : ℚ) < (den : ℚ) + 1 := by positivity
  cases num with
  | ofNat n =>
    cases n with
    | zero => simp [inv, val, zero]
    | succ n =>
      simp only [inv, val, Int.ofNat_eq_natCast]
      push_cast
      field_simp
  | negSucc n =>
    simp only [inv, val, Int.cast_negSucc]
    push_cast
    have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    field_simp

@[simp] theorem val_div (x y : F) : (div x y).val = x.val / y.val := by
  simp [div, div_eq_mul_inv]

theorem le_iff (x y : F) : le x y = decide (x.val ≤ y.val) := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold le
  congr 1
  apply propext
  rw [val, val, div_le_div_iff₀ hx hy, ← den_cast, ← den_cast]
  exact_mod_cast Iff.rfl

theorem lt_iff (x y : F) : lt x y = decide (x.val < y.val) := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold lt
  congr 1
  apply propext
  rw [val, val, div_lt_div_iff₀ hx hy, ← den_cast, ← den_cast]
  exact_mod_cast Iff.rfl

@[simp] theorem val_min (x y : F) : (min x y).val = Min.min x.val y.val := by
  unfold min
  rw [le_iff]
  by_cases h : x.val ≤ y.val
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

@[simp] theorem val_max (x y : F) : (max x y).val = Max.max x.val y.val := by
  unfold max
  rw [le_iff]
  by_cases h : x.val ≤ y.val
  · simp [h, max_eq_right h]
  · simp [h, max_eq_left (le_of_not_ge h)]

theorem floor_eq (x : F) : floor x = ⌊x.val⌋ := by
  rw [val_eq, show (((x.den + 1 : Nat) : Int) : ℚ) = ((x.den + 1 : Nat) : ℚ) by push_cast; ring,
    Rat.floor_intCast_div_natCast]
  rfl

@[simp] theorem val_pow (x : F) (n : Nat) : (pow x n).val = x.val ^ n := by
  have hx := x.den_pos
  have hden : (((x.den + 1) ^ n - 1 : ℕ) : ℚ) + 1 = ((x.den : ℚ) + 1) ^ n := by
    have : 1 ≤ (x.den + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub this]; push_cast; ring
  have habs : (((x.num.natAbs ^ n : ℕ) : ℤ) : ℚ) = |(x.num : ℚ)| ^ n := by
    push_cast
    rfl
  simp only [val, pow, hden, div_pow]
  congr 1
  split
  next h =>
    obtain ⟨hneg, hodd⟩ := h
    have hodd' : Odd n := Nat.odd_iff.mpr hodd
    rw [Int.cast_neg, habs, abs_of_neg (by exact_mod_cast hneg), hodd'.neg_pow, neg_neg]
  next h =>
    rw [habs]
    by_cases hneg : x.num < 0
    · have heven : Even n := by
        rw [Nat.even_iff]
        by_contra hc
        exact h ⟨hneg, by omega⟩
      rw [abs_of_neg (by exact_mod_cast hneg), heven.neg_pow]
    · rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp hneg))]

end F

/-- The certificate's rounding scale as a fraction denominator. -/
abbrev scaleDen : Nat := 2^96 - 1

namespace F

/-- `roundDown (2^96)`, short-circuiting values already on the grid. -/
def down (x : F) : F :=
  if Nat.beq x.den scaleDen then x
  else ⟨(x.num * ((2^96 : Nat) : Int)) / ((x.den + 1 : Nat) : Int), scaleDen⟩

def up (x : F) : F := neg (down (neg x))

theorem val_down (x : F) : (down x).val = roundDown ActionReplay.scale x.val := by
  have hS : ((scaleDen : ℕ) : ℚ) + 1 = ((2^96 : ℕ) : ℚ) := by norm_num [scaleDen]
  unfold down roundDown
  split
  next h =>
    have h' : x.den = scaleDen := Nat.eq_of_beq_eq_true h
    have hv : x.val = (x.num : ℚ) / ((2^96 : ℕ) : ℚ) := by simp only [val, h', hS]
    rw [hv, show (ActionReplay.scale : ℚ) = ((2^96 : ℕ) : ℚ) from rfl,
      div_mul_cancel₀ _ (by norm_num), Int.floor_intCast]
  next =>
    have hfl : (x.num * ((2^96 : Nat) : Int)) / ((x.den + 1 : Nat) : Int) =
        ⌊x.val * (ActionReplay.scale : ℚ)⌋ := by
      have := floor_eq ⟨x.num * ((2^96 : Nat) : Int), x.den⟩
      simp only [floor] at this
      rw [this]
      congr 1
      simp only [val, ActionReplay.scale]
      push_cast
      ring
    simp only [val, hfl, hS]

theorem val_up (x : F) : (up x).val = roundUp ActionReplay.scale x.val := by
  simp [up, val_down, roundUp]

end F

/-- Intervals with `F` endpoints. -/
structure FI where
  lo : F
  hi : F

namespace FI

def val (a : FI) : Interval := ⟨a.lo.val, a.hi.val⟩

def point (x : F) : FI := ⟨x, x⟩
def enclose (lo hi : F) : FI := ⟨F.down lo, F.up hi⟩
def addSlow (a b : FI) : FI := enclose (F.add a.lo b.lo) (F.add a.hi b.hi)
def onGrid (a : FI) : Bool := Nat.beq a.lo.den scaleDen && Nat.beq a.hi.den scaleDen
def add (a b : FI) : FI :=
  if onGrid a && onGrid b then ⟨⟨a.lo.num + b.lo.num, scaleDen⟩, ⟨a.hi.num + b.hi.num, scaleDen⟩⟩
  else addSlow a b
def neg (a : FI) : FI := ⟨F.neg a.hi, F.neg a.lo⟩
def sub (a b : FI) : FI := add a (neg b)
def mul (a b : FI) : FI :=
  enclose (F.min (F.min (F.mul a.lo b.lo) (F.mul a.lo b.hi)) (F.min (F.mul a.hi b.lo) (F.mul a.hi b.hi)))
    (F.max (F.max (F.mul a.lo b.lo) (F.mul a.lo b.hi)) (F.max (F.mul a.hi b.lo) (F.mul a.hi b.hi)))
/-- Multiplication by a point interval, with two products instead of four. -/
def mulPtSlow (x : F) (b : FI) : FI :=
  let p := F.mul x b.lo
  let q := F.mul x b.hi
  if F.le p q then enclose p q else enclose q p

/-- Grid case: one integer product and one division per endpoint. -/
def mulPtGrid (x : F) (L H : Int) : FI :=
  let D : Int := ((x.den + 1 : Nat) : Int)
  let p := x.num * L
  let q := x.num * H
  if p ≤ q then ⟨⟨p / D, scaleDen⟩, ⟨-((-q) / D), scaleDen⟩⟩
  else ⟨⟨q / D, scaleDen⟩, ⟨-((-p) / D), scaleDen⟩⟩

def mulPt (x : F) (b : FI) : FI :=
  if Nat.beq b.lo.den scaleDen && Nat.beq b.hi.den scaleDen then mulPtGrid x b.lo.num b.hi.num
  else mulPtSlow x b
def inv (a : FI) : FI := enclose (F.inv a.hi) (F.inv a.lo)
def div (a b : FI) : FI := mul a (inv b)

@[simp] theorem val_point (x : F) : (point x).val = Interval.point x.val := rfl

theorem val_enclose (lo hi : F) : (enclose lo hi).val = Interval.enclose ActionReplay.scale lo.val hi.val := by
  simp [enclose, val, Interval.enclose, F.val_down, F.val_up]

theorem val_addSlow (a b : FI) : (addSlow a b).val = Interval.add ActionReplay.scale a.val b.val := by
  unfold addSlow; rw [val_enclose]; simp [Interval.add, val]

@[simp] theorem val_add (a b : FI) : (add a b).val = Interval.add ActionReplay.scale a.val b.val := by
  unfold add
  split
  next h =>
    simp only [onGrid, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [← val_addSlow]
    unfold addSlow enclose F.up F.down F.add F.neg
    simp [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]
  next => exact val_addSlow a b

@[simp] theorem val_neg (a : FI) : (neg a).val = a.val.neg := by
  simp [neg, val, Interval.neg]

@[simp] theorem val_sub (a b : FI) :
    (sub a b).val = Interval.add ActionReplay.scale a.val b.val.neg := by
  simp [sub]

@[simp] theorem val_mul (a b : FI) : (mul a b).val = Interval.mul ActionReplay.scale a.val b.val := by
  unfold mul; rw [val_enclose]; simp [Interval.mul, val]

theorem val_sorted (p q : F) :
    (if F.le p q then enclose p q else enclose q p).val =
      Interval.enclose ActionReplay.scale (Min.min p.val q.val) (Max.max p.val q.val) := by
  rw [F.le_iff]
  by_cases h : p.val ≤ q.val
  · simp only [h, decide_true, ite_true, val_enclose, min_eq_left h, max_eq_right h]
  · have h' := le_of_not_ge h
    simp only [h, decide_false, Bool.false_eq_true, ite_false, val_enclose,
      min_eq_right h', max_eq_left h']

theorem val_mulPtSlow (x : F) (b : FI) :
    (mulPtSlow x b).val = Interval.mul ActionReplay.scale (Interval.point x.val) b.val := by
  simp only [mulPtSlow]
  rw [val_sorted]
  simp [Interval.mul, Interval.point, val]

theorem hS96 : ((scaleDen : ℕ) : ℚ) + 1 = (2 : ℚ)^96 := by norm_num [scaleDen]

theorem grid_down (n : Int) (d : Nat) :
    (⟨n / ((d + 1 : Nat) : Int), scaleDen⟩ : F).val =
      roundDown ActionReplay.scale ((⟨n, d⟩ : F).val / (2 : ℚ)^96) := by
  have h := F.floor_eq ⟨n, d⟩
  simp only [F.floor] at h
  simp only [roundDown, F.val, hS96, h, ActionReplay.scale]
  push_cast
  congr 3
  field_simp
  norm_num

theorem grid_up (n : Int) (d : Nat) :
    (⟨-((-n) / ((d + 1 : Nat) : Int)), scaleDen⟩ : F).val =
      roundUp ActionReplay.scale ((⟨n, d⟩ : F).val / (2 : ℚ)^96) := by
  have h := grid_down (-n) d
  simp only [roundUp]
  rw [← neg_div, show -(⟨n, d⟩ : F).val = (⟨-n, d⟩ : F).val by simp [F.val, neg_div], ← h]
  simp [F.val, neg_div]

theorem val_mulPtGrid (x : F) (L H : Int) :
    (mulPtGrid x L H).val = Interval.mul ActionReplay.scale (Interval.point x.val)
      ⟨(⟨L, scaleDen⟩ : F).val, (⟨H, scaleDen⟩ : F).val⟩ := by
  have hP : ∀ M : Int, (⟨x.num * M, x.den⟩ : F).val / (2 : ℚ)^96 = x.val * (⟨M, scaleDen⟩ : F).val := by
    intro M
    simp only [F.val, hS96]
    push_cast
    ring
  have hpos : (0 : ℚ) < ((x.den : ℚ) + 1) * (2 : ℚ)^96 := by positivity
  have hcmp : (x.num * L ≤ x.num * H) ↔ x.val * (⟨L, scaleDen⟩ : F).val ≤ x.val * (⟨H, scaleDen⟩ : F).val := by
    rw [← hP, ← hP]
    simp only [F.val]
    rw [div_div, div_div, div_le_div_iff_of_pos_right hpos]
    exact_mod_cast Iff.rfl
  unfold mulPtGrid
  simp only [Interval.mul, Interval.point, min_self, max_self, Interval.enclose]
  split
  next h =>
    have h' := hcmp.mp h
    simp only [val, grid_down, grid_up, hP, min_eq_left h', max_eq_right h']
  next h =>
    have h' := le_of_lt (lt_of_not_ge (fun hh => h (hcmp.mpr hh)))
    simp only [val, grid_down, grid_up, hP, min_eq_right h', max_eq_left h']

@[simp] theorem val_mulPt (x : F) (b : FI) :
    (mulPt x b).val = Interval.mul ActionReplay.scale (Interval.point x.val) b.val := by
  unfold mulPt
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    have h1 : b.lo.den = scaleDen := Nat.eq_of_beq_eq_true h.1
    have h2 : b.hi.den = scaleDen := Nat.eq_of_beq_eq_true h.2
    rw [val_mulPtGrid]
    congr 2
    · show (⟨b.lo.num, scaleDen⟩ : F).val = b.lo.val
      rw [← h1]
    · show (⟨b.hi.num, scaleDen⟩ : F).val = b.hi.val
      rw [← h2]
  next => exact val_mulPtSlow x b

@[simp] theorem val_inv (a : FI) : (inv a).val = Interval.inv ActionReplay.scale a.val := by
  unfold inv; rw [val_enclose]; simp [Interval.inv, val]

@[simp] theorem val_div (a b : FI) : (div a b).val = Interval.div ActionReplay.scale a.val b.val := by
  simp [div, Interval.div]

end FI

end APSP.PriceCertificate.CertificateReflection

end

section

/-!
Exact `F`-arithmetic mirror of `ActionReplay.logInterval` and of the
certificate's entropy tangents, with a lazily built memo trie over the
16-bit tangent index. The kernel caches the evaluated trie leaves, so each
tangent pair is computed at most once per kernel check.
-/

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate ActionReplay

open private logPartialSum from Submission.M5
open private logTwo pt from Submission.M5

namespace F
def one : F := ⟨1, 0⟩
def two : F := ⟨2, 0⟩
@[simp] theorem val_one : one.val = 1 := by simp [one, val]
@[simp] theorem val_two : two.val = 2 := by norm_num [two, val]
end F

/-! ### Logarithm -/

def fsum : List F → F
  | [] => F.zero
  | x :: xs => F.add x (fsum xs)

@[simp] theorem val_fsum (xs : List F) : (fsum xs).val = (xs.map F.val).sum := by
  induction xs with
  | nil => simp [fsum]
  | cons x xs ih => simp [fsum, ih]

def fLogPartial (N : Nat) (z : F) : F :=
  fsum ((List.range N).map fun k => F.div (F.mul F.two (F.pow z (2*k+1))) ⟨(2*k+1 : Nat), 0⟩)

theorem val_fLogPartial (N : Nat) (z : F) : (fLogPartial N z).val = logPartialSum N z.val := by
  simp only [fLogPartial, val_fsum, logPartialSum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, F.val_div, F.val_mul, F.val_two, F.val_pow]
  congr 1
  simp [F.val]

def fLogUnit (y : F) : F × F :=
  let z := F.div (F.sub y F.one) (F.add y F.one)
  let truncated := fLogPartial 32 z
  let tail := F.div (F.mul F.two (F.pow z (2*32+1)))
    (F.mul ⟨(2*32+1 : Nat), 0⟩ (F.sub F.one (F.pow z 2)))
  (F.down truncated, F.up (F.add truncated tail))

theorem val_fLogUnit (y : F) :
    ((fLogUnit y).1.val, (fLogUnit y).2.val) = logUnitInterval scale 32 y.val := by
  simp only [fLogUnit, logUnitInterval, F.val_down, F.val_up, F.val_add, F.val_div, F.val_mul,
    F.val_sub, F.val_one, F.val_two, F.val_pow, val_fLogPartial]
  congr 3
  norm_num [F.val]

/-! Single-denominator evaluation of the series for `y ≥ 1`. -/

def oddLcm : Nat := 18472920064106597929865025

theorem odd_dvd_oddLcm : ∀ k < 32, (2*k+1) ∣ 2 * oddLcm := by decide +kernel

theorem oddLcm_pos : 0 < oddLcm := by decide +kernel

attribute [irreducible] oddLcm

def seriesNum (p q : Nat) : Nat :=
  ((List.range 32).map fun k => (2 * oddLcm / (2*k+1)) * p^(2*k+1) * q^(62-2*k)).sum

theorem sum_div_map (ks : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℚ) (D : ℚ)
    (h : ∀ k ∈ ks, (f k : ℚ)/D = g k) : (((ks.map f).sum : ℕ) : ℚ)/D = (ks.map g).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [h k List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem seriesNum_eq (p q : Nat) (hq : 0 < q) :
    (seriesNum p q : ℚ) / ((oddLcm : ℚ) * (q : ℚ)^63) = logPartialSum 32 ((p : ℚ)/q) := by
  unfold seriesNum logPartialSum
  apply sum_div_map
  intro k hk
  have hk' : k < 32 := List.mem_range.mp hk
  have hdvd := odd_dvd_oddLcm k hk'
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hL : (0 : ℚ) < oddLcm := by exact_mod_cast oddLcm_pos
  have hc : ((2 * oddLcm / (2*k+1) : ℕ) : ℚ) = 2 * (oddLcm : ℚ) / (2*k+1) := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h63 : (q : ℚ)^63 = (q : ℚ)^(2*k+1) * (q : ℚ)^(62-2*k) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hc, h63, div_pow]
  field_simp

theorem toNat_val (y : F) (hy : ((y.den + 1 : Nat) : Int) ≤ y.num) :
    y.val = ((y.num.toNat : ℕ) : ℚ) / ((y.den + 1 : ℕ) : ℚ) := by
  have h : ((y.num.toNat : ℕ) : ℤ) = y.num := Int.toNat_of_nonneg (by omega)
  rw [F.val]
  congr 1
  · exact_mod_cast h.symm
  · push_cast; ring

/-- `logUnitInterval scale 32` with a single exact denominator when `y ≥ 1`. -/
def fLogUnitFast (y : F) : F × F :=
  if ((y.den + 1 : Nat) : Int) ≤ y.num then
    let b : Nat := y.den + 1
    let a : Nat := y.num.toNat
    let p := a - b
    let q := a + b
    let trunc : F := ⟨seriesNum p q, oddLcm * q^63 - 1⟩
    let tail : F := ⟨2 * p^65, 65 * q^63 * (q^2 - p^2) - 1⟩
    (F.down trunc, F.up (F.add trunc tail))
  else fLogUnit y

theorem val_fLogUnitFast (y : F) :
    ((fLogUnitFast y).1.val, (fLogUnitFast y).2.val) = logUnitInterval scale 32 y.val := by
  unfold fLogUnitFast
  split
  next hy =>
    set b : ℕ := y.den + 1 with hb
    set a : ℕ := y.num.toNat with ha
    have hab : b ≤ a := by
      have : ((a : ℕ) : ℤ) = y.num := Int.toNat_of_nonneg (by omega)
      omega
    have hb0 : 0 < b := by omega
    set p := a - b
    set q := a + b
    have hq : 0 < q := by omega
    have hpq : p < q := by omega
    have hyv : y.val = (a : ℚ) / b := toNat_val y hy
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
    have hz : (y.val - 1) / (y.val + 1) = (p : ℚ) / q := by
      rw [hyv]
      have hp : (p : ℚ) = a - b := by push_cast [p, Nat.cast_sub hab]; ring
      have hq' : (q : ℚ) = a + b := by push_cast [q]; ring
      rw [hp, hq']
      have : (a : ℚ) + b ≠ 0 := by positivity
      field_simp
    have hL : 1 ≤ oddLcm * q^63 := Nat.mul_pos oddLcm_pos (pow_pos hq 63)
    have htrunc : (⟨seriesNum p q, oddLcm * q^63 - 1⟩ : F).val = logPartialSum 32 ((p : ℚ)/q) := by
      have hD : ((oddLcm * q^63 - 1 : ℕ) : ℚ) + 1 = (oddLcm : ℚ) * (q : ℚ)^63 := by
        rw [Nat.cast_sub hL]; push_cast; ring
      rw [← seriesNum_eq p q hq]
      simp only [F.val, hD, Int.cast_natCast]
    have hsq : p^2 < q^2 := Nat.pow_lt_pow_left hpq (by norm_num)
    have hT : 1 ≤ 65 * q^63 * (q^2 - p^2) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq 63)) (Nat.sub_pos_of_lt hsq)
    have htail : (⟨2 * p^65, 65 * q^63 * (q^2 - p^2) - 1⟩ : F).val =
        2 * ((p : ℚ)/q)^(2*32+1) / ((2*(32 : ℚ)+1) * (1 - ((p : ℚ)/q)^2)) := by
      rw [F.val, Nat.cast_sub hT]
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      have hsq' : ((p : ℚ))^2 < (q : ℚ)^2 := by exact_mod_cast hsq
      have hne : (q : ℚ)^2 - (p : ℚ)^2 ≠ 0 := (sub_pos.mpr hsq').ne'
      have h1 : 1 - ((p : ℚ)/q)^2 = ((q : ℚ)^2 - (p : ℚ)^2)/(q : ℚ)^2 := by
        field_simp
      push_cast [Nat.cast_sub hsq.le]
      rw [h1, div_pow]
      field_simp
      ring
    simp only [logUnitInterval, hz, F.val_down, F.val_up, F.val_add]
    rw [show a - b = p from rfl, show a + b = q from rfl, htrunc, htail]
    norm_num
  next => exact val_fLogUnit y

def logTwoLo : F := F.ofRat certificateLogTwo.1
def logTwoHi : F := F.ofRat certificateLogTwo.2

def fLogReduced (y : F) (e : Int) : FI :=
  let u := fLogUnitFast y
  let ef := F.ofInt e
  let prodLo := F.down (F.min (F.mul ef logTwoLo) (F.mul ef logTwoHi))
  let prodHi := F.up (F.max (F.mul ef logTwoLo) (F.mul ef logTwoHi))
  ⟨F.down (F.add u.1 prodLo), F.up (F.add u.2 prodHi)⟩

theorem val_fLogReduced (y : F) (e : Int) :
    (fLogReduced y e).val = reducedLogInterval scale 32 y.val e := by
  have hu := val_fLogUnitFast y
  simp only [reducedLogInterval, logReducedInterval, scale, logTwoInterval_exact,
    logReducedIntervalWithTwo]
  rw [← hu]
  simp [fLogReduced, FI.val, F.val_down, F.val_up, logTwoLo, logTwoHi, scale]

def fNormLoop : Nat → F → Int → F × Int
  | 0, y, e => (y, e)
  | fuel+1, y, e =>
    if F.lt y F.one then fNormLoop fuel (F.mul F.two y) (e-1)
    else if F.lt F.two y then fNormLoop fuel (F.div y F.two) (e+1)
    else (y, e)

theorem fNormLoop_val (fuel : Nat) (y : F) (e : Int) :
    ((fNormLoop fuel y e).1.val, (fNormLoop fuel y e).2) = normalizeLoop fuel y.val e := by
  induction fuel generalizing y e with
  | zero => rfl
  | succ fuel ih =>
    simp only [fNormLoop, normalizeLoop, F.lt_iff, F.val_one, F.val_two]
    by_cases h₁ : y.val < 1
    · simp only [h₁, decide_true, ite_true]
      rw [ih]; simp
    · by_cases h₂ : 2 < y.val
      · simp only [h₁, h₂, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
        rw [ih]; simp
      · simp [h₁, h₂]

/-- Exact mirror of `logInterval`. -/
def fLog (y : F) : FI :=
  let q := y.val
  let r := fNormLoop (Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2) y 0
  fLogReduced r.1 r.2

theorem val_fLog (y : F) : (fLog y).val = logInterval y.val := by
  have h := fNormLoop_val (Nat.log 2 y.val.num.natAbs + Nat.log 2 y.val.den + 2) y 0
  simp only [fLog, logInterval, val_fLogReduced]
  rw [show ActionReplay.normalize y.val = normalizeLoop
    (Nat.log 2 y.val.num.natAbs + Nat.log 2 y.val.den + 2) y.val 0 from rfl, ← h]

/-! ### Entropy terms -/

def logTwoF : FI := ⟨logTwoLo, logTwoHi⟩

theorem val_logTwoF : logTwoF.val = logTwo := by
  simp [logTwoF, FI.val, logTwo, logTwoLo, logTwoHi]

def fEntropy (p : F) (logP logC : FI) : FI :=
  if p.num == 0 || p.num == ((p.den + 1 : Nat) : Int) then FI.point F.zero
  else FI.add (FI.mulPt (F.neg p) logP) (FI.mulPt (F.neg (F.sub F.one p)) logC)

theorem F.val_eq_zero (p : F) : p.val = 0 ↔ p.num = 0 := by
  have := p.den_pos
  simp [F.val, div_eq_zero_iff, this.ne']

theorem F.val_eq_one (p : F) : p.val = 1 ↔ p.num = ((p.den + 1 : Nat) : Int) := by
  have := p.den_pos
  rw [F.val, div_eq_one_iff_eq this.ne', ← F.den_cast]
  exact_mod_cast Iff.rfl

theorem val_fEntropy (p : F) (logP logC : FI) :
    (fEntropy p logP logC).val = entropyInterval scale p.val logP.val logC.val := by
  unfold fEntropy entropyInterval
  by_cases h : p.val = 0 ∨ p.val = 1
  · have h' : (p.num == 0 || p.num == ((p.den + 1 : Nat) : Int)) = true := by
      rw [Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (beq_iff_eq.mpr ((F.val_eq_zero p).mp h))
      · exact Or.inr (beq_iff_eq.mpr ((F.val_eq_one p).mp h))
    rw [if_pos h', if_pos h]
    simp [FI.val, FI.point, Interval.point]
  · have h1 : p.num ≠ 0 := fun e => h (Or.inl ((F.val_eq_zero p).mpr e))
    have h2 : p.num ≠ ((p.den + 1 : Nat) : Int) := fun e => h (Or.inr ((F.val_eq_one p).mpr e))
    have h' : (p.num == 0 || p.num == ((p.den + 1 : Nat) : Int)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2⟩
    rw [if_neg (by rw [h']; exact Bool.false_ne_true), if_neg h]
    simp

def fBinary (y : F) : FI :=
  FI.div (fEntropy y (fLog y) (fLog (F.sub F.one y))) logTwoF

theorem val_fBinary (y : F) : (fBinary y).val = binaryWith logInterval y.val := by
  simp [fBinary, binaryWith, val_fEntropy, val_fLog, val_logTwoF]

def fBinomial (n k : F) : FI :=
  if n.num == 0 then FI.point F.zero
  else FI.div (FI.mulPt n (fEntropy (F.div k n) (fLog (F.div k n))
    (fLog (F.sub F.one (F.div k n))))) logTwoF

theorem val_fBinomial (n k : F) : (fBinomial n k).val = binomialWith logInterval n.val k.val := by
  unfold fBinomial binomialWith
  by_cases h : n.val = 0
  · rw [if_pos (by simp [(F.val_eq_zero n).mp h]), if_pos h]
    simp [FI.val, FI.point, pt, Interval.point]
  · rw [if_neg (by simpa [F.val_eq_zero] using h), if_neg h]
    simp [val_fEntropy, val_fLog, val_logTwoF, pt]

/-! ### Tangent pairs and their memo trie -/

def fTangentPair (k : Nat) : FI × FI :=
  let first := FI.div (FI.neg (fLog ⟨65536 - (k : Int), 65535⟩)) logTwoF
  let second := FI.div (FI.neg (fLog ⟨k, 65535⟩)) logTwoF
  (first, FI.add second (FI.neg first))

theorem fTangentPair_val (k : Nat) :
    ((fTangentPair k).1.val, (fTangentPair k).2.val) =
      tangentIntervals scale logTwo (logInterval ((k : ℚ)/65536)) (logInterval (1 - (k : ℚ)/65536)) := by
  have h₁ : (⟨65536 - (k : Int), 65535⟩ : F).val = 1 - (k : ℚ)/65536 := by
    simp only [F.val]; push_cast; ring
  have h₂ : (⟨k, 65535⟩ : F).val = (k : ℚ)/65536 := by
    simp only [F.val]; push_cast; ring
  simp [fTangentPair, tangentIntervals, val_fLog, h₁, h₂, val_logTwoF]

inductive Trie (α : Type) where
  | leaf (a : α)
  | node (l r : Trie α)

def mkTrie {α : Type} (f : Nat → α) : Nat → Nat → Nat → Trie α
  | 0, acc, _ => .leaf (f acc)
  | d+1, acc, pow => .node (mkTrie f d acc (2*pow)) (mkTrie f d (acc+pow) (2*pow))

def Trie.get {α : Type} : Trie α → Nat → α
  | .leaf a, _ => a
  | .node l r, i => if i % 2 = 0 then l.get (i/2) else r.get (i/2)

theorem mkTrie_get {α : Type} (f : Nat → α) (d : Nat) :
    ∀ acc pow i, (mkTrie f d acc pow).get i = f (acc + pow * (i % 2^d)) := by
  induction d with
  | zero => intro acc pow i; simp [mkTrie, Trie.get, Nat.mod_one]
  | succ d ih =>
    intro acc pow i
    have hmod : i % 2^(d+1) = i % 2 + 2 * (i / 2 % 2^d) := by
      rw [pow_succ, mul_comm, Nat.mod_mul]
    simp only [mkTrie, Trie.get]
    split
    next h => rw [ih, hmod, h]; congr 1; ring
    next h =>
      have h1 : i % 2 = 1 := by omega
      rw [ih, hmod, h1]; congr 1; ring

/-- The lazily expanded memo table of tangent pairs. -/
def tanTrie : Trie (FI × FI) := mkTrie fTangentPair 16 0 1

theorem tanTrie_get (i : Nat) (hi : i < 65536) : tanTrie.get i = fTangentPair i := by
  rw [tanTrie, mkTrie_get, Nat.mod_eq_of_lt (by simpa using hi)]
  simp

def fTangentIdx (n k : F) : Int :=
  if n.num == 0 then 32768
  else max 1 (min 65535 (F.floor (F.add (F.div (F.mul ⟨65536, 0⟩ k) n) ⟨1, 1⟩)))

theorem fTangentIdx_range (n k : F) : 1 ≤ fTangentIdx n k ∧ fTangentIdx n k ≤ 65535 := by
  unfold fTangentIdx
  split
  · omega
  · constructor
    · exact le_max_left _ _
    · exact max_le (by omega) (min_le_left _ _)

theorem tangentPoint_eq (n k : F) :
    tangentPoint n.val k.val = (fTangentIdx n k : ℚ)/65536 := by
  unfold tangentPoint fTangentIdx
  by_cases h : n.val = 0
  · rw [if_pos h, if_pos (by simp [(F.val_eq_zero n).mp h])]
  · have hv : (F.add (F.div (F.mul ⟨65536, 0⟩ k) n) ⟨1, 1⟩).val = 65536 * k.val / n.val + 1/2 := by
      simp only [F.val_add, F.val_div, F.val_mul]
      norm_num [F.val]
    rw [if_neg h, if_neg (by simpa [F.val_eq_zero] using h), F.floor_eq, hv]

def fTangent (n k : F) : FI × FI := tanTrie.get (fTangentIdx n k).toNat

theorem fTangent_val (n k : F) :
    ((fTangent n k).1.val, (fTangent n k).2.val) = tangentWith logInterval n.val k.val := by
  obtain ⟨h1, h2⟩ := fTangentIdx_range n k
  have hlt : (fTangentIdx n k).toNat < 65536 := by omega
  have hcast : (((fTangentIdx n k).toNat : ℕ) : ℚ) = (fTangentIdx n k : ℚ) := by
    have : ((fTangentIdx n k).toNat : ℤ) = fTangentIdx n k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  unfold fTangent tangentWith
  rw [tanTrie_get _ hlt, fTangentPair_val, hcast, tangentPoint_eq]

/-! ### Precomputed tangent tables

A sparse binary trie of literal values, checked once against `fTangentPair`
in separate modules and then shared by every shard. -/

def FI.eqb (a b : FI) : Bool :=
  a.lo.num == b.lo.num && Nat.beq a.lo.den b.lo.den && a.hi.num == b.hi.num &&
    Nat.beq a.hi.den b.hi.den

theorem FI.eq_of_eqb {a b : FI} (h : FI.eqb a b = true) : a = b := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
  simp only [FI.eqb, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

inductive OTrie where
  | none
  | leaf (v : FI × FI)
  | node (l r : OTrie)

def OTrie.get : OTrie → Nat → Option (FI × FI)
  | .none, _ => Option.none
  | .leaf v, i => if Nat.beq i 0 then some v else Option.none
  | .node l r, i => if Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

/-- Every stored value agrees with `fTangentPair` at its index `acc + pow * path`. -/
def OTrie.ok : OTrie → Nat → Nat → Bool
  | .none, _, _ => true
  | .leaf v, acc, _ => (FI.eqb v.1 (fTangentPair acc).1) && (FI.eqb v.2 (fTangentPair acc).2)
  | .node l r, acc, pow => l.ok acc (2 * pow) && r.ok (acc + pow) (2 * pow)

theorem OTrie.get_sound : ∀ (t : OTrie) (acc pow i : Nat) (v : FI × FI),
    t.ok acc pow = true → t.get i = some v → v = fTangentPair (acc + pow * i)
  | .none, _, _, _, _, _, h => by simp [OTrie.get] at h
  | .leaf w, acc, pow, i, v, hok, h => by
    simp only [OTrie.get] at h
    split at h
    next hi =>
      have hi' : i = 0 := Nat.eq_of_beq_eq_true hi
      subst hi'
      simp only [Option.some.injEq] at h
      subst h
      simp only [OTrie.ok, Bool.and_eq_true] at hok
      obtain ⟨⟨w1, w2⟩⟩ := w
      have e1 := FI.eq_of_eqb hok.1
      have e2 := FI.eq_of_eqb hok.2
      simp only at e1 e2
      simp [e1, e2]
    next => contradiction
  | .node l r, acc, pow, i, v, hok, h => by
    simp only [OTrie.ok, Bool.and_eq_true] at hok
    simp only [OTrie.get] at h
    have hdm := Nat.div_add_mod i 2
    split at h
    next he =>
      have he' : i % 2 = 0 := Nat.eq_of_beq_eq_true he
      rw [OTrie.get_sound l acc (2 * pow) (i / 2) v hok.1 h]
      congr 1
      rw [he'] at hdm
      calc acc + 2 * pow * (i / 2) = acc + pow * (2 * (i / 2)) := by ring
        _ = acc + pow * i := by rw [show 2 * (i / 2) = i by omega]
    next he =>
      have he' : i % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one i
        rcases this with h0 | h1
        · exact absurd (by simp [h0]) he
        · exact h1
      rw [OTrie.get_sound r (acc + pow) (2 * pow) (i / 2) v hok.2 h]
      congr 1
      rw [he'] at hdm
      calc acc + pow + 2 * pow * (i / 2) = acc + pow * (2 * (i / 2) + 1) := by ring
        _ = acc + pow * i := by rw [show 2 * (i / 2) + 1 = i by omega]

/-- Tangent lookup through a checked table, falling back to the lazy trie. -/
def fTangentWith (t : OTrie) (n k : F) : FI × FI :=
  match t.get (fTangentIdx n k).toNat with
  | some v => v
  | Option.none => fTangent n k

theorem fTangentWith_eq (t : OTrie) (ht : t.ok 0 1 = true) (n k : F) :
    fTangentWith t n k = fTangent n k := by
  unfold fTangentWith
  split
  next v hv =>
    have := OTrie.get_sound t 0 1 _ v ht hv
    simp only [zero_add, one_mul] at this
    rw [this]
    unfold fTangent
    have hr := fTangentIdx_range n k
    have hlt : (fTangentIdx n k).toNat < 65536 := by omega
    rw [tanTrie_get _ hlt]
  next => rfl

/-! ### Normalisation -/

/-- Divide out the common factor of numerator and denominator. -/
def F.norm (x : F) : F :=
  let g := Nat.gcd x.num.natAbs (x.den + 1)
  ⟨x.num / (g : Int), (x.den + 1) / g - 1⟩

@[simp] theorem F.val_norm (x : F) : x.norm.val = x.val := by
  unfold F.norm F.val
  set g := Nat.gcd x.num.natAbs (x.den + 1) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgd : g ∣ x.den + 1 := Nat.gcd_dvd_right _ _
  have hgn : (g : Int) ∣ x.num := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_left _ _)
  have hq : 1 ≤ (x.den + 1) / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hgpos
  have hden : (((x.den + 1) / g - 1 : ℕ) : ℚ) + 1 = ((x.den : ℚ) + 1) / g := by
    rw [Nat.cast_sub hq, Nat.cast_div hgd (by exact_mod_cast hgpos.ne')]
    push_cast; ring
  have hnum : ((x.num / (g : Int) : Int) : ℚ) = (x.num : ℚ) / g := by
    rw [Int.cast_div hgn (by exact_mod_cast hgpos.ne')]; rfl
  rw [hden, hnum]
  have : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  field_simp

/-! ### Checked value tables keyed by exact rationals

Entries are `(key, argument, value)`; the routing keys only guide the search,
soundness comes from the structural comparison of the argument. -/

def F.eqb (x y : F) : Bool := x.num == y.num && Nat.beq x.den y.den

theorem F.eq_of_eqb {x y : F} (h : F.eqb x y = true) : x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [F.eqb, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Routing key of a nonnegative rational argument. -/
def ekey (x : F) : Nat := x.den * 2^64 + x.num.toNat

inductive ETree where
  | none
  | branch (key : Nat) (l r : ETree)
  | chunk (entries : List (Nat × F × FI))

def ETree.find (k : Nat) (q : F) : List (Nat × F × FI) → Option FI
  | [] => Option.none
  | e :: es => if Nat.beq e.1 k && F.eqb e.2.1 q then some e.2.2 else ETree.find k q es

def ETree.get : ETree → Nat → F → Option FI
  | .none, _, _ => Option.none
  | .branch key l r, k, q => if Nat.blt k key then l.get k q else r.get k q
  | .chunk es, k, q => ETree.find k q es

def ETree.okList (f : F → FI) : List (Nat × F × FI) → Bool
  | [] => true
  | e :: es => FI.eqb e.2.2 (f e.2.1) && ETree.okList f es

def ETree.ok (f : F → FI) : ETree → Bool
  | .none => true
  | .branch _ l r => l.ok f && r.ok f
  | .chunk es => ETree.okList f es

theorem ETree.find_sound (f : F → FI) (k : Nat) (q : F) (v : FI) :
    ∀ es, ETree.okList f es = true → ETree.find k q es = some v → v = f q
  | [], _, h => by simp [ETree.find] at h
  | e :: es, hok, h => by
    simp only [ETree.okList, Bool.and_eq_true] at hok
    simp only [ETree.find] at h
    split at h
    next he =>
      simp only [Bool.and_eq_true] at he
      have hq := F.eq_of_eqb he.2
      simp only [Option.some.injEq] at h
      rw [← h, FI.eq_of_eqb hok.1, hq]
    next => exact ETree.find_sound f k q v es hok.2 h

theorem ETree.get_sound (f : F → FI) :
    ∀ (t : ETree) (k : Nat) (q : F) (v : FI), t.ok f = true → t.get k q = some v → v = f q
  | .none, _, _, _, _, h => by simp [ETree.get] at h
  | .branch _ l r, k, q, v, hok, h => by
    simp only [ETree.ok, Bool.and_eq_true] at hok
    simp only [ETree.get] at h
    split at h
    · exact ETree.get_sound f l k q v hok.1 h
    · exact ETree.get_sound f r k q v hok.2 h
  | .chunk es, k, q, v, hok, h => ETree.find_sound f k q v es hok h

/-- Lookup with fallback to direct evaluation. -/
def ETree.eval (t : ETree) (f : F → FI) (q : F) : FI :=
  match t.get (ekey q) q with
  | some v => v
  | Option.none => f q

theorem ETree.eval_eq (t : ETree) (f : F → FI) (ht : t.ok f = true) (q : F) :
    t.eval f q = f q := by
  unfold ETree.eval
  split
  next v hv => exact ETree.get_sound f t _ q v ht hv
  next => rfl

/-- The binomial combination of a prefix mass, tabulated per geometry. -/
def fBin (c v d : F) : FI :=
  FI.sub (FI.sub (fBinomial c d) (fBinomial F.one d)) (fBinomial c (F.sub F.one v))

end APSP.PriceCertificate.CertificateReflection

end

section

/-!
Kernel-reduction-friendly versions of the `F`/`FI` arithmetic.

The kernel only accelerates `Nat` literals. `Int` arithmetic through the
`HAdd`/`HMul`/`HDiv` instances, `decide` on `Int` comparisons and the
equation-compiled `List` functions (`brecOn`) cost many reduction steps
each. The definitions here match directly on `Int` constructors, call the
`Nat` primitives, branch with `cond`, and recurse through the raw
recursors. Each one is proved equal to its `F`/`FI`/`List` counterpart, so
a computation written with them can be rewritten into the original.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-! ### Lists through the raw recursor -/

def lmap {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ r => f x :: r) l

def lzw {α β γ : Type} (f : α → β → γ) (l : List α) : List β → List γ :=
  List.rec (fun _ => []) (fun x _ r ys => List.rec (motive := fun _ => List γ) [] (fun y ys _ => f x y :: r ys) ys) l

def lfoldl {α β : Type} (f : α → β → α) (l : List β) : α → α :=
  List.rec (fun a => a) (fun x _ r a => r (f a x)) l

def lrep {α : Type} (n : Nat) (a : α) : List α := Nat.rec [] (fun _ r => a :: r) n

def lapp {α : Type} (l m : List α) : List α := List.rec m (fun x _ r => x :: r) l

def ltake {α : Type} (l : List α) : Nat → List α :=
  List.rec (fun _ => []) (fun x _ r n => Nat.rec (motive := fun _ => List α) [] (fun n _ => x :: r n) n) l

def llen {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => Nat.succ r) l

@[simp] theorem lmap_eq {α β : Type} (f : α → β) (l : List α) : lmap f l = l.map f := by
  induction l <;> simp_all [lmap]

@[simp] theorem lzw_eq {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) :
    lzw f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih => cases m <;> simp_all [lzw]

@[simp] theorem lfoldl_eq {α β : Type} (f : α → β → α) (l : List β) (a : α) :
    lfoldl f l a = l.foldl f a := by
  induction l generalizing a <;> simp_all [lfoldl]

@[simp] theorem lrep_eq {α : Type} (n : Nat) (a : α) : lrep n a = List.replicate n a := by
  induction n <;> simp_all [lrep, List.replicate_succ]

@[simp] theorem lapp_eq {α : Type} (l m : List α) : lapp l m = l ++ m := by
  induction l <;> simp_all [lapp]

@[simp] theorem ltake_eq {α : Type} (l : List α) (n : Nat) : ltake l n = l.take n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp_all [ltake]

@[simp] theorem llen_eq {α : Type} (l : List α) : llen l = l.length := by
  induction l <;> simp_all [llen]

/-! ### Integers: equation-compiled specifications -/

def sisubNN (m n : Nat) : Int :=
  cond (Nat.ble n m) (Int.ofNat (Nat.sub m n)) (Int.negSucc (Nat.sub (Nat.sub n m) 1))

def sinegN (n : Nat) : Int := cond (Nat.beq n 0) (Int.ofNat 0) (Int.negSucc (Nat.sub n 1))

def sineg : Int → Int
  | .ofNat m => sinegN m
  | .negSucc m => .ofNat (Nat.succ m)

def siadd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => sisubNN m (Nat.succ n)
  | .negSucc m, .ofNat n => sisubNN n (Nat.succ m)
  | .negSucc m, .negSucc n => .negSucc (Nat.succ (Nat.add m n))

def simul : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => sinegN (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => sinegN (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

/-- `a * (d+1)`. -/
def simulS : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.mul m (Nat.succ d))
  | .negSucc m, d => .negSucc (Nat.sub (Nat.mul (Nat.succ m) (Nat.succ d)) 1)

/-- `a / (d+1)` (floor). -/
def sidivS : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.div m (Nat.succ d))
  | .negSucc m, d => .negSucc (Nat.div m (Nat.succ d))

/-- `-((-a) / (d+1))` (ceiling). -/
def siceilS : Int → Nat → Int
  | .ofNat m, d => cond (Nat.beq m 0) (Int.ofNat 0)
      (Int.ofNat (Nat.succ (Nat.div (Nat.sub m 1) (Nat.succ d))))
  | .negSucc m, d => sinegN (Nat.div (Nat.succ m) (Nat.succ d))

/-- `a / g`. -/
def sidivN : Int → Nat → Int
  | .ofNat m, g => .ofNat (Nat.div m g)
  | .negSucc m, g => cond (Nat.beq g 0) (Int.ofNat 0) (.negSucc (Nat.div m g))

def sile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def silt : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.blt m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.blt n m

def sieq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

def siz : Int → Bool
  | .ofNat m => Nat.beq m 0
  | .negSucc _ => false

attribute [local simp] Nat.sub_eq Nat.add_eq Nat.mul_eq Nat.div_eq Int.ofNat_eq_natCast
  Int.negSucc_eq Nat.succ_eq_add_one

@[simp] theorem sisubNN_eq (m n : Nat) : sisubNN m n = (m : Int) - n := by
  unfold sisubNN
  cases h : Nat.ble n m
  · have : m < n := Nat.lt_of_not_le (fun h' => by simp [Nat.ble_eq_true_of_le h'] at h)
    simp only [Bool.cond_false, Nat.sub_eq, Int.negSucc_eq]; omega
  · have : n ≤ m := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true, Nat.sub_eq, Int.ofNat_eq_natCast]; omega

@[simp] theorem sinegN_eq (n : Nat) : sinegN n = -(n : Int) := by
  unfold sinegN
  cases n with
  | zero => rfl
  | succ n => simp [Nat.beq]

@[simp] theorem sineg_eq (a : Int) : sineg a = -a := by
  cases a <;> simp [sineg] <;> omega

@[simp] theorem siadd_eq (a b : Int) : siadd a b = a + b := by
  cases a <;> cases b <;> simp [siadd] <;> omega

@[simp] theorem simul_eq (a b : Int) : simul a b = a * b := by
  cases a <;> cases b <;> simp [simul] <;> ring

@[simp] theorem simulS_eq (a : Int) (d : Nat) : simulS a d = a * ((d + 1 : Nat) : Int) := by
  cases a with
  | ofNat m => simp [simulS]
  | negSucc m =>
    simp only [simulS, Int.negSucc_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    have h : 1 ≤ (m+1)*(d+1) := Nat.mul_pos (by omega) (by omega)
    push_cast [Nat.cast_sub h]
    ring

@[simp] theorem sidivS_eq (a : Int) (d : Nat) : sidivS a d = a / ((d + 1 : Nat) : Int) := by
  cases a <;> rfl

theorem siceilS_eq' (a : Int) (d : Nat) : siceilS a d = sineg (sidivS (sineg a) d) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      show Int.ofNat 0 = sineg (Int.ofNat (Nat.div 0 (d+1)))
      rw [show Nat.div 0 (d+1) = 0 from Nat.zero_div _]; rfl
    | succ m => rfl
  | negSucc m => rfl

@[simp] theorem siceilS_eq (a : Int) (d : Nat) :
    siceilS a d = -((-a) / ((d + 1 : Nat) : Int)) := by
  rw [siceilS_eq', sineg_eq, sidivS_eq, sineg_eq]

@[simp] theorem sidivN_eq (a : Int) (g : Nat) : sidivN a g = a / (g : Int) := by
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    cases g with
    | zero => rfl
    | succ g => rfl

@[simp] theorem sile_eq (a b : Int) : sile a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [sile] <;> omega

@[simp] theorem silt_eq (a b : Int) : silt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [silt] <;> omega

@[simp] theorem sieq_eq (a b : Int) : sieq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [sieq] <;> omega

@[simp] theorem siz_eq (a : Int) : siz a = (a == 0) := by
  rw [Bool.eq_iff_iff]; cases a <;> simp [siz] <;> omega

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
Raw-recursor `Int` operations (see `CertificateReflectionKArith`), each proved
equal to the `Int` instance operation.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

attribute [local simp] Nat.sub_eq Nat.add_eq Nat.mul_eq Nat.div_eq Int.ofNat_eq_natCast
  Int.negSucc_eq Nat.succ_eq_add_one

/-! ### Integers: raw recursors

`kif c then a else b` is a raw `Bool.rec`, avoiding the matcher of `cond`. -/

scoped macro "kif " c:term " then " a:term " else " b:term : term =>
  `(Bool.rec (motive := fun _ => _) $b $a $c)

scoped macro "kand " a:term:max b:term:max : term => `(Bool.rec (motive := fun _ => Bool) false $b $a)

@[simp] theorem kif_eq {α : Type} (c : Bool) (a b : α) :
    (Bool.rec (motive := fun _ => α) b a c) = cond c a b := by cases c <;> rfl

@[simp] theorem kand_eq (a b : Bool) : (Bool.rec (motive := fun _ => Bool) false b a) = (a && b) := by
  cases a <;> rfl

theorem kcond_and (a b : Bool) : cond a b false = (a && b) := by cases a <;> rfl

theorem kite_and (a b : Bool) : (if a = true then b else false) = (a && b) := by cases a <;> rfl

def isubNN (m n : Nat) : Int :=
  kif Nat.ble n m then Int.ofNat (Nat.sub m n) else Int.negSucc (Nat.sub (Nat.sub n m) 1)

def inegN (n : Nat) : Int := kif Nat.beq n 0 then Int.ofNat 0 else Int.negSucc (Nat.sub n 1)

def ineg (a : Int) : Int := Int.rec (motive := fun _ => Int) (fun m => inegN m)
  (fun m => Int.ofNat (Nat.succ m)) a

def iadd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n))
      (fun n => isubNN m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => isubNN n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

def imul (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mul m n))
      (fun n => inegN (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => inegN (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

def imulS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.mul m (Nat.succ d)))
    (fun m => Int.negSucc (Nat.sub (Nat.mul (Nat.succ m) (Nat.succ d)) 1)) a

def idivS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.div m (Nat.succ d)))
    (fun m => Int.negSucc (Nat.div m (Nat.succ d))) a

def iceilS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => kif Nat.beq m 0 then Int.ofNat 0
      else Int.ofNat (Nat.succ (Nat.div (Nat.sub m 1) (Nat.succ d))))
    (fun m => inegN (Nat.div (Nat.succ m) (Nat.succ d))) a

def idivN (a : Int) (g : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.div m g))
    (fun m => kif Nat.beq g 0 then Int.ofNat 0 else Int.negSucc (Nat.div m g)) a

def ile (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) b) a

def ilt (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.blt m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.blt n m) b) a

def ieq (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a

def iz (a : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun m => Nat.beq m 0) (fun _ => false) a

@[simp] theorem isubNN_eq (m n : Nat) : isubNN m n = (m : Int) - n := by
  rw [← sisubNN_eq]; unfold isubNN sisubNN; cases Nat.ble n m <;> rfl

@[simp] theorem inegN_eq (n : Nat) : inegN n = -(n : Int) := by
  rw [← sinegN_eq]; unfold inegN sinegN; cases Nat.beq n 0 <;> rfl

@[simp] theorem ineg_eq (a : Int) : ineg a = -a := by
  cases a with
  | ofNat m => show inegN m = _; rw [inegN_eq]; rfl
  | negSucc m => rfl

@[simp] theorem iadd_eq (a b : Int) : iadd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => show isubNN m (Nat.succ n) = _; rw [isubNN_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n => show isubNN n (Nat.succ m) = _; rw [isubNN_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc n => rfl

@[simp] theorem imul_eq (a b : Int) : imul a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      show inegN (Nat.mul m (Nat.succ n)) = _; rw [inegN_eq, Int.negSucc_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      show inegN (Nat.mul (Nat.succ m) n) = _; rw [inegN_eq, Int.negSucc_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc n => rfl

@[simp] theorem imulS_eq (a : Int) (d : Nat) : imulS a d = a * ((d + 1 : Nat) : Int) := by
  rw [← simulS_eq]; cases a <;> rfl

@[simp] theorem idivS_eq (a : Int) (d : Nat) : idivS a d = a / ((d + 1 : Nat) : Int) := by
  rw [← sidivS_eq]; cases a <;> rfl

@[simp] theorem iceilS_eq (a : Int) (d : Nat) :
    iceilS a d = -((-a) / ((d + 1 : Nat) : Int)) := by
  rw [← siceilS_eq]
  cases a with
  | ofNat m =>
    show (kif Nat.beq m 0 then _ else _) = siceilS (Int.ofNat m) d
    simp only [siceilS]; cases Nat.beq m 0 <;> rfl
  | negSucc m => show inegN _ = _; simp only [siceilS, inegN_eq, sinegN_eq]

@[simp] theorem idivN_eq (a : Int) (g : Nat) : idivN a g = a / (g : Int) := by
  rw [← sidivN_eq]
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    show (kif Nat.beq g 0 then _ else _) = sidivN (Int.negSucc m) g
    simp only [sidivN]; cases Nat.beq g 0 <;> rfl

@[simp] theorem ile_eq (a b : Int) : ile a b = decide (a ≤ b) := by
  rw [← sile_eq]; cases a <;> cases b <;> rfl

@[simp] theorem ilt_eq (a b : Int) : ilt a b = decide (a < b) := by
  rw [← silt_eq]; cases a <;> cases b <;> rfl

@[simp] theorem ieq_eq (a b : Int) : ieq a b = (a == b) := by
  rw [← sieq_eq]; cases a <;> cases b <;> rfl

@[simp] theorem iz_eq (a : Int) : iz a = (a == 0) := by
  rw [← siz_eq]; cases a <;> rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
Kernel-friendly `F`/`FI` operations, each equal to its `CertificateReflection` original.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-- `scaleDen` as a literal. -/
def SD : Nat := 79228162514264337593543950335

theorem SD_eq : SD = scaleDen := by norm_num [SD, scaleDen]


def fadd (x y : F) : F :=
  (kif Nat.beq x.den y.den then ⟨iadd x.num y.num, x.den⟩ else ⟨iadd (imulS x.num y.den) (imulS y.num x.den),
      Nat.add (Nat.add (Nat.mul x.den y.den) x.den) y.den⟩)

def fneg (x : F) : F := ⟨ineg x.num, x.den⟩

def fsub (x y : F) : F := fadd x (fneg y)

def fmul (x y : F) : F :=
  ⟨imul x.num y.num, Nat.add (Nat.add (Nat.mul x.den y.den) x.den) y.den⟩

def finv (x : F) : F :=
  match x with
  | ⟨.ofNat m, d⟩ => (kif Nat.beq m 0 then ⟨.ofNat 0, 0⟩ else ⟨.ofNat (Nat.succ d), Nat.sub m 1⟩)
  | ⟨.negSucc n, d⟩ => ⟨.negSucc d, n⟩

def fdiv (x y : F) : F := fmul x (finv y)

def fle (x y : F) : Bool := ile (imulS x.num y.den) (imulS y.num x.den)

def flt (x y : F) : Bool := ilt (imulS x.num y.den) (imulS y.num x.den)

def fmin (x y : F) : F := (kif fle x y then x else y)

def fmax (x y : F) : F := (kif fle x y then y else x)

def ffloor (x : F) : Int := idivS x.num x.den

def fdown (x : F) : F := (kif Nat.beq x.den SD then x else ⟨idivS (imulS x.num SD) x.den, SD⟩)

def fup (x : F) : F := fneg (fdown (fneg x))

def fnorm (x : F) : F :=
  let g := Nat.gcd (Int.natAbs x.num) (Nat.succ x.den)
  ⟨idivN x.num g, Nat.sub (Nat.div (Nat.succ x.den) g) 1⟩

def feqb (x y : F) : Bool := kand (ieq x.num y.num) (Nat.beq x.den y.den)

attribute [local simp] Bool.cond_eq_ite Nat.add_eq Nat.mul_eq Nat.sub_eq Nat.div_eq

@[simp] theorem fadd_eq (x y : F) : fadd x y = F.add x y := by
  unfold fadd F.add; simp only [kif_eq]; cases Nat.beq x.den y.den <;> simp

@[simp] theorem fneg_eq (x : F) : fneg x = F.neg x := by simp [fneg, F.neg]

@[simp] theorem fsub_eq (x y : F) : fsub x y = F.sub x y := by simp [fsub, F.sub]

@[simp] theorem fmul_eq (x y : F) : fmul x y = F.mul x y := by simp [fmul, F.mul]

@[simp] theorem finv_eq (x : F) : finv x = F.inv x := by
  obtain ⟨num, d⟩ := x
  cases num with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m => simp [finv, F.inv]
  | negSucc n => simp [finv, F.inv]; rw [Int.negSucc_eq]; ring

@[simp] theorem fdiv_eq (x y : F) : fdiv x y = F.div x y := by simp [fdiv, F.div]

@[simp] theorem fle_eq (x y : F) : fle x y = F.le x y := by simp [fle, F.le]

@[simp] theorem flt_eq (x y : F) : flt x y = F.lt x y := by simp [flt, F.lt]

@[simp] theorem fmin_eq (x y : F) : fmin x y = F.min x y := by simp [fmin, F.min]

@[simp] theorem fmax_eq (x y : F) : fmax x y = F.max x y := by simp [fmax, F.max]

@[simp] theorem ffloor_eq (x : F) : ffloor x = F.floor x := by simp [ffloor, F.floor]

@[simp] theorem fdown_eq (x : F) : fdown x = F.down x := by
  unfold fdown F.down
  simp only [kif_eq]
  rw [← SD_eq]
  cases Nat.beq x.den SD <;> simp [SD]

@[simp] theorem fup_eq (x : F) : fup x = F.up x := by simp [fup, F.up]

@[simp] theorem fnorm_eq (x : F) : fnorm x = F.norm x := by
  unfold fnorm F.norm; simp only [idivN_eq]; rfl

@[simp] theorem feqb_eq (x y : F) : feqb x y = F.eqb x y := by
  simp only [feqb, F.eqb, kand_eq, kcond_and, kite_and, ieq_eq]

/-! ### Intervals -/

def ienclose (lo hi : F) : FI := ⟨fdown lo, fup hi⟩

def ionGrid (a : FI) : Bool := kand (Nat.beq a.lo.den SD) (Nat.beq a.hi.den SD)

def iaddI (a b : FI) : FI :=
  (kif kand (ionGrid a) (ionGrid b) then ⟨⟨iadd a.lo.num b.lo.num, SD⟩, ⟨iadd a.hi.num b.hi.num, SD⟩⟩ else (ienclose (fadd a.lo b.lo) (fadd a.hi b.hi)))

def inegI (a : FI) : FI := ⟨fneg a.hi, fneg a.lo⟩

def isubI (a b : FI) : FI := iaddI a (inegI b)

def imulPtSlow (x : F) (b : FI) : FI :=
  let p := fmul x b.lo
  let q := fmul x b.hi
  (kif fle p q then (ienclose p q) else (ienclose q p))

def imulPtGrid (x : F) (L H : Int) : FI :=
  let p := imul x.num L
  let q := imul x.num H
  (kif ile p q then ⟨⟨idivS p x.den, SD⟩, ⟨iceilS q x.den, SD⟩⟩ else ⟨⟨idivS q x.den, SD⟩, ⟨iceilS p x.den, SD⟩⟩)

def imulPt (x : F) (b : FI) : FI :=
  (kif kand (Nat.beq b.lo.den SD) (Nat.beq b.hi.den SD) then (imulPtGrid x b.lo.num b.hi.num) else (imulPtSlow x b))

def ieqbI (a b : FI) : Bool :=
  kand (kand (kand (ieq a.lo.num b.lo.num) (Nat.beq a.lo.den b.lo.den)) (ieq a.hi.num b.hi.num))
    (Nat.beq a.hi.den b.hi.den)

@[simp] theorem ienclose_eq (lo hi : F) : ienclose lo hi = FI.enclose lo hi := by
  simp [ienclose, FI.enclose]

@[simp] theorem ionGrid_eq (a : FI) : ionGrid a = FI.onGrid a := by
  simp only [ionGrid, kand_eq, kcond_and, kite_and]; simp [ionGrid, FI.onGrid, SD_eq]

@[simp] theorem iaddI_eq (a b : FI) : iaddI a b = FI.add a b := by
  unfold iaddI FI.add
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  rw [ionGrid_eq, ionGrid_eq, ← SD_eq]
  cases FI.onGrid a && FI.onGrid b <;> simp [FI.addSlow]

@[simp] theorem inegI_eq (a : FI) : inegI a = FI.neg a := by simp [inegI, FI.neg]

@[simp] theorem isubI_eq (a b : FI) : isubI a b = FI.sub a b := by simp [isubI, FI.sub]

@[simp] theorem imulPtSlow_eq (x : F) (b : FI) : imulPtSlow x b = FI.mulPtSlow x b := by
  unfold imulPtSlow FI.mulPtSlow
  simp only [kif_eq]
  simp only [fmul_eq, fle_eq, ienclose_eq]
  cases F.le (F.mul x b.lo) (F.mul x b.hi) <;> simp

@[simp] theorem imulPtGrid_eq (x : F) (L H : Int) : imulPtGrid x L H = FI.mulPtGrid x L H := by
  unfold imulPtGrid FI.mulPtGrid
  simp only [kif_eq]
  rw [← SD_eq]
  by_cases h : x.num * L ≤ x.num * H <;> simp [h]

@[simp] theorem imulPt_eq (x : F) (b : FI) : imulPt x b = FI.mulPt x b := by
  unfold imulPt FI.mulPt
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  rw [← SD_eq]
  cases Nat.beq b.lo.den SD && Nat.beq b.hi.den SD <;> simp

@[simp] theorem ieqbI_eq (a b : FI) : ieqbI a b = FI.eqb a b := by
  simp only [ieqbI, FI.eqb, kand_eq, kcond_and, kite_and, ieq_eq]

/-! ### Constants -/

def kone : F := ⟨.ofNat 1, 0⟩

@[simp] theorem kone_eq : kone = F.one := rfl

def kzero : F := ⟨.ofNat 0, 0⟩

@[simp] theorem kzero_eq : kzero = F.zero := rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

/-!
Kernel-friendly mirror of the logarithm, entropy, binomial and tangent
evaluations, and of the table checks `OTrie.ok`/`ETree.ok`. The generated
table modules check `kOOk`/`kEOk` and rewrite back with `kOOk_eq`/`kEOk_eq`.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

open private logPartialSum from Submission.M5

/-! ### Series and unit logarithm -/

def kseriesTerm (p q k : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.div (Nat.mul 2 oddLcm) (Nat.succ (Nat.mul 2 k))) (Nat.pow p (Nat.succ (Nat.mul 2 k))))
    (Nat.pow q (Nat.sub 62 (Nat.mul 2 k)))

def kseriesN (p q n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k acc => Nat.add acc (kseriesTerm p q k)) n

theorem kseriesN_eq (p q n : Nat) :
    kseriesN p q n = ((List.range n).map fun k => (2 * oddLcm / (2*k+1)) * p^(2*k+1) * q^(62-2*k)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (kseriesN p q n) (kseriesTerm p q n) = _
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

theorem kseries_eq (p q : Nat) : kseriesN p q 32 = seriesNum p q := by
  rw [kseriesN_eq]; rfl

def kLogUnitFast (y : F) : F × F :=
  kif ile (Int.ofNat (Nat.succ y.den)) y.num then
    (let b := Nat.succ y.den
     let a := Int.toNat y.num
     let p := Nat.sub a b
     let q := Nat.add a b
     let trunc : F := ⟨Int.ofNat (kseriesN p q 32), Nat.sub (Nat.mul oddLcm (Nat.pow q 63)) 1⟩
     let tail : F := ⟨Int.ofNat (Nat.mul 2 (Nat.pow p 65)),
       Nat.sub (Nat.mul (Nat.mul 65 (Nat.pow q 63)) (Nat.sub (Nat.pow q 2) (Nat.pow p 2))) 1⟩
     (fdown trunc, fup (fadd trunc tail)))
  else fLogUnit y

theorem kLogUnitFast_eq (y : F) : kLogUnitFast y = fLogUnitFast y := by
  unfold kLogUnitFast fLogUnitFast
  simp only [kif_eq, ile_eq, Bool.cond_decide]
  by_cases h : ((y.den + 1 : Nat) : Int) ≤ y.num
  · have h' : Int.ofNat (Nat.succ y.den) ≤ y.num := h
    rw [if_pos h', if_pos h]
    simp only [kseries_eq, fdown_eq, fup_eq, fadd_eq]
    rfl
  · have h' : ¬ Int.ofNat (Nat.succ y.den) ≤ y.num := h
    rw [if_neg h', if_neg h]

/-! ### Reduction and normalisation -/

def kLogReduced (y : F) (e : Int) : FI :=
  let u := kLogUnitFast y
  let ef : F := ⟨e, 0⟩
  let m1 := fmul ef logTwoLo
  let m2 := fmul ef logTwoHi
  ⟨fdown (fadd u.1 (fdown (fmin m1 m2))), fup (fadd u.2 (fup (fmax m1 m2)))⟩

theorem kLogReduced_eq (y : F) (e : Int) : kLogReduced y e = fLogReduced y e := by
  simp only [kLogReduced, fLogReduced, kLogUnitFast_eq, fdown_eq, fup_eq, fadd_eq, fmul_eq,
    fmin_eq, fmax_eq]
  rfl

def ktwo : F := ⟨.ofNat 2, 0⟩

def kNormLoop (fuel : Nat) : F → Int → F × Int :=
  Nat.rec (motive := fun _ => F → Int → F × Int) (fun y e => (y, e))
    (fun _ r y e =>
      kif flt y kone then r (fmul ktwo y) (iadd e (Int.negSucc 0))
      else kif flt ktwo y then r (fdiv y ktwo) (iadd e (Int.ofNat 1)) else (y, e)) fuel

theorem kNormLoop_eq (fuel : Nat) (y : F) (e : Int) : kNormLoop fuel y e = fNormLoop fuel y e := by
  induction fuel generalizing y e with
  | zero => rfl
  | succ n ih =>
    show (kif flt y kone then kNormLoop n (fmul ktwo y) (iadd e (Int.negSucc 0))
      else kif flt ktwo y then kNormLoop n (fdiv y ktwo) (iadd e (Int.ofNat 1)) else (y, e)) = _
    simp only [ih, kif_eq, flt_eq, fmul_eq, fdiv_eq, iadd_eq, fNormLoop, Bool.cond_eq_ite]
    rfl

theorem val_num_natAbs (y : F) :
    y.val.num.natAbs = Int.natAbs y.num / Nat.gcd (Int.natAbs y.num) (y.den + 1) ∧
      y.val.den = (y.den + 1) / Nat.gcd (Int.natAbs y.num) (y.den + 1) := by
  have hv : y.val = mkRat y.num (y.den + 1) := by
    rw [Rat.mkRat_eq_div, F.val]; push_cast; ring
  rw [hv, Rat.num_mkRat, Rat.den_mkRat, if_neg (by omega), Nat.gcd_comm]
  refine ⟨?_, by simp⟩
  rw [Int.natAbs_ediv_of_dvd]
  · simp
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)

def kLog (y : F) : FI :=
  let g := Nat.gcd (Int.natAbs y.num) (Nat.succ y.den)
  let fuel := Nat.add (Nat.add (Nat.log2 (Nat.div (Int.natAbs y.num) g))
    (Nat.log2 (Nat.div (Nat.succ y.den) g))) 2
  let r := kNormLoop fuel y (Int.ofNat 0)
  kLogReduced r.1 r.2

theorem kLog_eq (y : F) : kLog y = fLog y := by
  obtain ⟨h1, h2⟩ := val_num_natAbs y
  simp only [kLog, fLog, kNormLoop_eq, kLogReduced_eq, h1, h2, ← Nat.log2_eq_log_two]
  rfl

/-! ### Interval division, entropy, binomials, tangents -/

def imulI (a b : FI) : FI :=
  let p1 := fmul a.lo b.lo
  let p2 := fmul a.lo b.hi
  let p3 := fmul a.hi b.lo
  let p4 := fmul a.hi b.hi
  ienclose (fmin (fmin p1 p2) (fmin p3 p4)) (fmax (fmax p1 p2) (fmax p3 p4))

theorem imulI_eq (a b : FI) : imulI a b = FI.mul a b := by
  simp only [imulI, FI.mul, fmul_eq, fmin_eq, fmax_eq, ienclose_eq]

def idivI (a b : FI) : FI := imulI a (ienclose (finv b.hi) (finv b.lo))

theorem idivI_eq (a b : FI) : idivI a b = FI.div a b := by
  simp only [idivI, FI.div, FI.inv, imulI_eq, ienclose_eq, finv_eq]

def kEntropy (p : F) (logP logC : FI) : FI :=
  kif iz p.num then FI.point kzeroF
  else kif ieq p.num (Int.ofNat (Nat.succ p.den)) then FI.point kzeroF
  else iaddI (imulPt (fneg p) logP) (imulPt (fneg (fsub kone p)) logC)
where kzeroF : F := ⟨.ofNat 0, 0⟩

theorem kEntropy_eq (p : F) (logP logC : FI) : kEntropy p logP logC = fEntropy p logP logC := by
  unfold kEntropy fEntropy
  simp only [kif_eq, iz_eq, ieq_eq, iaddI_eq, imulPt_eq, fneg_eq, fsub_eq, kone_eq]
  cases h1 : p.num == 0 <;> cases h2 : p.num == ((p.den + 1 : Nat) : Int) <;>
    simp_all [kEntropy.kzeroF, F.zero] <;> rfl

def kBinary (y : F) : FI := idivI (kEntropy y (kLog y) (kLog (fsub kone y))) logTwoF

theorem kBinary_eq (y : F) : kBinary y = fBinary y := by
  simp only [kBinary, fBinary, idivI_eq, kEntropy_eq, kLog_eq, fsub_eq, kone_eq]

def kBinomial (n k : F) : FI :=
  kif iz n.num then FI.point ⟨.ofNat 0, 0⟩
  else
    (let r := fdiv k n
     idivI (imulPt n (kEntropy r (kLog r) (kLog (fsub kone r)))) logTwoF)

theorem kBinomial_eq (n k : F) : kBinomial n k = fBinomial n k := by
  unfold kBinomial fBinomial
  simp only [kif_eq, iz_eq, idivI_eq, imulPt_eq, kEntropy_eq, kLog_eq, fsub_eq, fdiv_eq, kone_eq]
  cases n.num == 0 <;> rfl

def kBin (c v d : F) : FI :=
  isubI (isubI (kBinomial c d) (kBinomial kone d)) (kBinomial c (fsub kone v))

theorem kBin_eq (c v d : F) : kBin c v d = fBin c v d := by
  simp only [kBin, fBin, isubI_eq, kBinomial_eq, fsub_eq, kone_eq]

def kTangentPair (k : Nat) : FI × FI :=
  let first := idivI (inegI (kLog ⟨isubNN 65536 k, 65535⟩)) logTwoF
  let second := idivI (inegI (kLog ⟨Int.ofNat k, 65535⟩)) logTwoF
  (first, iaddI second (inegI first))

theorem kTangentPair_eq (k : Nat) : kTangentPair k = fTangentPair k := by
  simp only [kTangentPair, fTangentPair, idivI_eq, inegI_eq, kLog_eq, iaddI_eq, isubNN_eq]
  rfl

/-! ### Table checks -/

def kOOk (t : OTrie) : Nat → Nat → Bool :=
  OTrie.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun v acc _ =>
      let w := kTangentPair acc
      kand (ieqbI v.1 w.1) (ieqbI v.2 w.2))
    (fun _ _ gl gr acc pow => kand (gl acc (Nat.mul 2 pow)) (gr (Nat.add acc pow) (Nat.mul 2 pow))) t

theorem kOOk_eq (t : OTrie) (acc pow : Nat) : kOOk t acc pow = t.ok acc pow := by
  induction t generalizing acc pow with
  | none => rfl
  | leaf v =>
    show kand (ieqbI v.1 (kTangentPair acc).1) (ieqbI v.2 (kTangentPair acc).2) = _
    simp only [kand_eq, kcond_and, kif_eq, ieqbI_eq, kTangentPair_eq, OTrie.ok]
  | node l r ihl ihr =>
    show kand (kOOk l acc (Nat.mul 2 pow)) (kOOk r (Nat.add acc pow) (Nat.mul 2 pow)) = _
    simp only [kand_eq, kcond_and, kif_eq, ihl, ihr, OTrie.ok]
    rfl

def kEOkList (f : F → FI) (es : List (Nat × F × FI)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ r => kand (ieqbI e.2.2 (f e.2.1)) r) es

def kEOk (f : F → FI) (t : ETree) : Bool :=
  ETree.rec (motive := fun _ => Bool) true (fun _ _ _ gl gr => kand gl gr)
    (fun es => kEOkList f es) t

theorem kEOk_eq (f : F → FI) (t : ETree) : kEOk f t = t.ok f := by
  induction t with
  | none => rfl
  | branch key l r ihl ihr =>
    show kand (kEOk f l) (kEOk f r) = _
    simp only [kand_eq, kcond_and, kif_eq, ihl, ihr, ETree.ok]
  | chunk es =>
    show kEOkList f es = _
    simp only [ETree.ok]
    induction es with
    | nil => rfl
    | cons e es ih =>
      show kand (ieqbI e.2.2 (f e.2.1)) (kEOkList f es) = _
      simp only [kand_eq, kcond_and, kif_eq, ieqbI_eq, ih, ETree.okList]

theorem kBinary_fun : kBinary = fBinary := funext kBinary_eq

theorem kBin_fun (c v : F) : kBin c v = fBin c v := funext (kBin_eq c v)

end APSP.PriceCertificate.CertificateReflection.K

end
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix

/-- Each folded middle index contributes one exactly when its two selectors agree. -/
theorem folded_middle_selector {D : Type*} [Fintype D] [DecidableEq D] (a b : D) :
    (∑ s : D, (if s = a then (1 : ℕ) else 0) * (if s = b then 1 else 0)) =
      (if a = b then 1 else 0) := by
  calc
    _ = ∑ s : D, if s = a then (if s = b then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = a <;> simp [h]
    _ = _ := by simp

private theorem folded_agreement (d : ℕ) (a b T left right : ℤ)
    (digits : (left + right : ZMod d) = (-T : ℤ)) :
    ((a : ZMod d) + (left : ZMod d) = -(b : ZMod d) - (right : ZMod d)) ↔
      (d : ℤ) ∣ a+b-T := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at digits ⊢
  constructor <;> intro h
  · linear_combination h - digits
  · linear_combination h + digits


/-- Euclidean digits for the folded request fit any padded rectangle whose
area covers the modulus. The row and column digits depend only on the target. -/
theorem fullFold_digits (d : ℕ) [NeZero d] (T width height : ℤ)
    (hw : 0 < width) (harea : (d : ℤ) ≤ height * width) :
    let r := (-T) % (d : ℤ)
    let row := r % width
    let col := r / width
    (0 ≤ row ∧ row < width) ∧ (0 ≤ col ∧ col < height) ∧
      (row : ZMod d) + (width * col : ℤ) = (-T : ℤ) := by
  have hd : 0 < (d : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  dsimp
  refine ⟨⟨Int.emod_nonneg _ hw.ne', Int.emod_lt_of_pos _ hw⟩,
    ⟨Int.ediv_nonneg (Int.emod_nonneg _ hd.ne') hw.le,
      (Int.ediv_lt_iff_lt_mul hw).2 ((Int.emod_lt_of_pos _ hd).trans_le harea)⟩, ?_⟩
  rw [← Int.cast_add, mul_comm width, Int.emod_add_ediv_mul]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (Int.emod_emod _ _)

/-- Block-major specification matching `Light.Filter2.cntOf` in the
verified APSP submission. The addresses are the flattened triangle matrices. -/
def blockMajorModularCount (n blockSize modulus : ℕ)
    (ab bc ac : List ℤ) (index : ℕ) : ℕ :=
  let block := index / (n*n)
  let pair := index % (n*n)
  ((Finset.range n).filter fun k =>
    block*blockSize ≤ k ∧ k < (block+1)*blockSize ∧ k < n ∧
      (modulus : ℤ) ∣ ab.getD pair 0 + bc.getD (pair % n*n+k) 0 +
        ac.getD (pair / n*n+k) 0).card

/-- A middle vertex has a unique block, including in the truncated final
block. The constructed incidence lies inside the oracle payload. -/
theorem blockMajorWitnessIndex (n blockSize pair k : ℕ)
    (hs : 0 < blockSize) (hp : pair < n*n) (hk : k < n) :
    let index := pair + (k/blockSize)*(n*n)
    index < (n + blockSize - 1) / blockSize * (n*n) ∧
      index % (n*n) = pair ∧
      index / (n*n) * blockSize ≤ k ∧
      k < (index / (n*n)+1)*blockSize := by
  dsimp only
  have hn2 : 0 < n*n := by omega
  have hlo := Nat.div_mul_le_self k blockSize
  have hhi : k < (k/blockSize+1)*blockSize := (Nat.div_lt_iff_lt_mul hs).1 (Nat.lt_succ_self _)
  have hblocks : k/blockSize+1 ≤ (n+blockSize-1)/blockSize := by
    apply (Nat.le_div_iff_mul_le hs).2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hid : (pair + (k/blockSize)*(n*n))/(n*n) = k/blockSize := by
    rw [Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hp, zero_add]
  refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp], ?_, ?_⟩
  · calc
      _ < n*n + (k/blockSize)*(n*n) := Nat.add_lt_add_right hp _
      _ = (k/blockSize+1)*(n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hblocks
  · rwa [hid]
  · rwa [hid]


/-- A count fits within both the input vertex bound and the block size,
including when the last block is shorter than the others. -/
theorem blockMajorModularCount_bounds (n blockSize modulus : ℕ)
    (ab bc ac : List ℤ) (index : ℕ) :
    blockMajorModularCount n blockSize modulus ab bc ac index ≤ n ∧
      blockMajorModularCount n blockSize modulus ab bc ac index ≤ blockSize := by
  let block := index / (n*n)
  let pair := index % (n*n)
  let hits := (Finset.range n).filter fun k =>
    block*blockSize ≤ k ∧ k < (block+1)*blockSize ∧ k < n ∧
      (modulus : ℤ) ∣ ab.getD pair 0 + bc.getD (pair % n*n+k) 0 +
        ac.getD (pair / n*n+k) 0
  change hits.card ≤ n ∧ hits.card ≤ blockSize
  constructor
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · have h : hits ⊆ Finset.Ico (block*blockSize) ((block+1)*blockSize) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Ico.mpr ⟨hk'.1, hk'.2.1⟩
    calc
      hits.card ≤ (Finset.Ico (block*blockSize) ((block+1)*blockSize)).card :=
        Finset.card_le_card h
      _ = blockSize := by simp [Nat.card_Ico, Nat.add_mul]

/-- One full-fold selected entry implements the block-major count, including
the truncated last block and signed triangle weights. -/
theorem fullFold_blockMajorCount (n blockSize modulus : ℕ) [NeZero modulus]
    (ab bc ac : List ℤ) (index : ℕ) (left right : ℤ)
    (digits : (left + right : ZMod modulus) = (ab.getD (index % (n*n)) 0 : ℤ)) :
    let block := index / (n*n)
    let pair := index % (n*n)
    (∑ k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize),
      ∑ x : ZMod modulus,
        (if x = (bc.getD (pair % n*n+k) 0 : ℤ) + (left : ZMod modulus) then (1 : ℕ) else 0) *
        (if x = -(ac.getD (pair / n*n+k) 0 : ZMod modulus) - (right : ZMod modulus) then 1 else 0)) =
      blockMajorModularCount n blockSize modulus ab bc ac index := by
  classical
  dsimp only
  let pair := index % (n*n)
  let block := index / (n*n)
  let inside (k : ℕ) := block*blockSize ≤ k ∧ k < (block+1)*blockSize
  let a (k : ℕ) := bc.getD (pair % n*n+k) 0
  let b (k : ℕ) := ac.getD (pair / n*n+k) 0
  let t := -(ab.getD pair 0)
  have hd : (left + right : ZMod modulus) = (-t : ℤ) := by simpa [t, pair] using digits
  change (∑ k ∈ (Finset.range n).filter inside, ∑ x : ZMod modulus,
      (if x = (a k : ℤ) + (left : ZMod modulus) then (1 : ℕ) else 0) *
      (if x = -(b k : ZMod modulus) - (right : ZMod modulus) then 1 else 0)) = _
  simp_rw [folded_middle_selector, folded_agreement modulus _ _ t left right hd]
  rw [← Finset.card_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  dsimp [inside, block, a, b, t, pair]
  rw [show bc.getD (index % (n*n) % n*n+k) 0 + ac.getD (index % (n*n) / n*n+k) 0 -
      -ab.getD (index % (n*n)) 0 =
      ab.getD (index % (n*n)) 0 + bc.getD (index % (n*n) % n*n+k) 0 +
        ac.getD (index % (n*n) / n*n+k) 0 by ring]
  tauto

/-- Derive the folded selector offsets from the signed entry of the AB
matrix at the pair address of a block-major request. -/
theorem blockMajor_requestDigits (n modulus : ℕ) [NeZero modulus]
    (ab : List ℤ) (index : ℕ) (width height : ℤ)
    (hw : 0 < width) (harea : (modulus : ℤ) ≤ height * width) :
    let residue := ab.getD (index % (n*n)) 0 % (modulus : ℤ)
    let row := residue % width
    let col := residue / width
    (0 ≤ row ∧ row < width) ∧ (0 ≤ col ∧ col < height) ∧
      (row : ZMod modulus) + (width * col : ℤ) = (ab.getD (index % (n*n)) 0 : ℤ) := by
  simpa using fullFold_digits modulus (-(ab.getD (index % (n*n)) 0)) width height hw harea

/-- Read the prescribed selector entries in the caller's block-major order.
The callback takes a block, a pair, and the two selector coordinates. -/
def readBlockMajorFoldedCounts (n blockSize modulus : ℕ)
    (ab : List ℤ) (width : ℤ) (read : ℕ → ℕ → ℤ → ℤ → ℤ) : List ℤ :=
  (List.range ((n + blockSize - 1) / blockSize * (n*n))).map fun index =>
    let pair := index % (n*n)
    let residue := ab.getD pair 0 % (modulus : ℤ)
    read (index / (n*n)) pair (residue % width) (residue / width)



/-- The low and high selectors return signed numerators in the same
Walsh normalization. Decode after adding the two numerators. -/
def normalizeFoldedSelectors (depth : ℕ)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ) (block pair : ℕ) (row col : ℤ) : ℤ :=
  (low block pair row col + high block pair row col) / (4 : ℤ)^depth



/-- Materialize a natural-count payload by reading only the requested
entries of the signed selectors. The zero-modulus branch keeps the
reference interface total. Scheduled prime products are positive. -/
def foldedSelectorPayload (n blockSize modulus depth : ℕ) (ab bc ac : List ℤ)
    (width : ℤ) (low high : ℕ → ℕ → ℤ → ℤ → ℤ) : Array ℕ :=
  if modulus = 0 then
    (Array.range ((n+blockSize-1)/blockSize*(n*n))).map
      (blockMajorModularCount n blockSize modulus ab bc ac)
  else
    (readBlockMajorFoldedCounts n blockSize modulus ab width
      (normalizeFoldedSelectors depth low high)).toArray.map Int.toNat




/-- Walsh characters as products of coordinate signs. -/
def binaryWalsh {R : Type*} [CommRing R] {n : ℕ} (x p : Fin n → Bool) : R :=
  ∏ i, if x i && p i then -1 else 1

theorem binaryWalsh_intCast {R : Type*} [CommRing R] {n : ℕ}
    (x p : Fin n → Bool) :
    ((binaryWalsh x p : ℤ) : R) = binaryWalsh x p := by
  simp [binaryWalsh, Int.cast_prod, apply_ite]

theorem binaryWalsh_orthogonality {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a p * (binaryWalsh b p : R)) =
      if a = b then (2 : R)^n else 0 := by
  classical
  let localSign (x p : Bool) : R := if x && p then -1 else 1
  have hlocal (x y : Bool) :
      ∑ p : Bool, localSign x p * localSign y p = if x = y then 2 else 0 := by
    cases x <;> cases y <;> simp [localSign]; ring
  calc
    _ = ∑ p : Fin n → Bool, ∏ i, localSign (a i) (p i) * localSign (b i) (p i) := by
      simp only [binaryWalsh, localSign, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ p : Bool, localSign (a i) p * localSign (b i) p :=
      (Fintype.prod_sum (fun (i : Fin n) (p : Bool) => localSign (a i) p * localSign (b i) p)).symm
    _ = _ := by
      simp only [hlocal]
      by_cases h : a = b
      · subst b
        simp
      · have hex : ∃ i, a i ≠ b i := by
          by_contra! he
          exact h (funext he)
        obtain ⟨i, hi⟩ := hex
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Inverting the Walsh transform contributes a factor of (2^n), without
needing to divide in the coefficient ring. -/
theorem binaryWalsh_inversion {R : Type*} [CommRing R] {n : ℕ}
    (f : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a p * ∑ b : Fin n → Bool, binaryWalsh b p * f b) =
      (2 : R)^n * f a := by
  classical
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, binaryWalsh_orthogonality]
  simp [ite_mul]

/-- The normal forms, indexed by the private label or two ordinary bits.
The raw coordinates are ordered as (x_1,x_2,p_1,p_2). -/
def alignedNormalForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (x : Fin 4 → R) : R :=
  match label with
  | none => -x 0 - x 1 + x 2
  | some (false, false) => x 0 + x 3
  | some (false, true) => x 0
  | some (true, false) => x 1 - x 3
  | some (true, true) => x 1

/-- The opposite forms, on raw coordinates (s_o,v_o,w_o). -/
def alignedOppositeForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (y : Fin 3 → R) : R :=
  match label with
  | none => 2*y 0
  | some (false, false) => y 0 + y 1
  | some (false, true) => y 0 - y 1
  | some (true, false) => y 0 + y 1 - y 2
  | some (true, true) => y 0 - y 1 + y 2

def alignedInnerKernel {R : Type*} [Ring R] (x : Fin 4 → R) (y : Fin 3 → R) : R :=
  2*x 2*y 0 + x 3*y 2

theorem alignedFiveTerm {R : Type*} [CommRing R] (x : Fin 4 → R) (y : Fin 3 → R) :
    (∑ label : Option (Bool × Bool), alignedNormalForm label x * alignedOppositeForm label y) =
      alignedInnerKernel x y := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [alignedNormalForm, alignedOppositeForm, alignedInnerKernel]
  ring

/-- Expanding all inner levels with the five aligned forms preserves the tensor kernel. -/
theorem alignedFiveTerm_tensor {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (x : I → Fin 4 → R) (y : I → Fin 3 → R) :
    (∑ labels : I → Option (Bool × Bool),
      ∏ i, alignedNormalForm (labels i) (x i) * alignedOppositeForm (labels i) (y i)) =
      ∏ i, alignedInnerKernel (x i) (y i) := by
  rw [← Fintype.prod_sum (fun i label => alignedNormalForm label (x i) * alignedOppositeForm label (y i))]
  simp only [alignedFiveTerm]

/-- Equal run indices rule out extra opposite rare letters on both sides. -/
theorem alignedRun_no_extraRare (normalL normalR outsideL outsideR : ℕ)
    (h : (normalR : ℤ) + outsideL - normalL = (normalR : ℤ) - normalL - outsideR) :
    outsideL = 0 ∧ outsideR = 0 := by
  omega

/-- Coefficient of a raw normal/opposite letter pair in the inner kernel. -/
def alignedInnerCoefficient (a : Fin 4) (b : Fin 3) : ℤ :=
  alignedInnerKernel (fun i => if i = a then 1 else 0) (fun j => if j = b then 1 else 0)

theorem alignedInnerCoefficient_ne_zero (a : Fin 4) (b : Fin 3) :
    alignedInnerCoefficient a b ≠ 0 ↔ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> decide

def alignedNormalPrivate {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 2 ∨ normal i = 3

def alignedNormalRare {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 3

def alignedOppositeRare {I : Type*} [Fintype I] (opposite : I → Fin 3) : Finset I :=
  Finset.univ.filter fun i => opposite i = 2

/-- On a surviving half-word, the inner positions are exactly the private
normal positions, and their opposite rare letters match the normal rare sites. -/
theorem alignedHalf_support {I : Type*} [Fintype I] [DecidableEq I] (inner : Finset I)
    (normal : I → Fin 4) (opposite : I → Fin 3)
    (hcard : (alignedNormalPrivate normal).card = inner.card)
    (hnz : ∀ i ∈ inner, alignedInnerCoefficient (normal i) (opposite i) ≠ 0) :
    alignedNormalPrivate normal = inner ∧
      inner ∩ alignedOppositeRare opposite = alignedNormalRare normal := by
  have hsub : inner ⊆ alignedNormalPrivate normal := by
    intro i hi
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · simp [alignedNormalPrivate, h.1]
    · simp [alignedNormalPrivate, h.1]
  have heq := (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  refine ⟨heq, ?_⟩
  ext i
  simp only [Finset.mem_inter, alignedOppositeRare, alignedNormalRare, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hw⟩
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · exact (by omega : False).elim
    · exact h.1
  · intro hr
    have hi : i ∈ inner := by rw [← heq]; simp [alignedNormalPrivate, hr]
    refine ⟨hi, ?_⟩
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · exact (by omega : False).elim
    · exact h.2

/-- A term supported by both inner kernels and one common run has opposite
rare supports exactly equal to the matching normal rare supports. -/
theorem alignedWordPair_support {I : Type*} [Fintype I] [DecidableEq I]
    (innerL innerR : Finset I) (normalL normalR : I → Fin 4) (oppositeL oppositeR : I → Fin 3)
    (hsizeL : (alignedNormalPrivate normalL).card = innerL.card)
    (hsizeR : (alignedNormalPrivate normalR).card = innerR.card)
    (hnzL : ∀ i ∈ innerL, alignedInnerCoefficient (normalL i) (oppositeR i) ≠ 0)
    (hnzR : ∀ i ∈ innerR, alignedInnerCoefficient (normalR i) (oppositeL i) ≠ 0)
    (hrun : ((alignedOppositeRare oppositeL).card : ℤ) - (alignedNormalRare normalL).card =
      ((alignedNormalRare normalR).card : ℤ) - (alignedOppositeRare oppositeR).card) :
    alignedNormalPrivate normalL = innerL ∧ alignedNormalPrivate normalR = innerR ∧
      alignedOppositeRare oppositeL = alignedNormalRare normalR ∧
      alignedOppositeRare oppositeR = alignedNormalRare normalL := by
  obtain ⟨hpL, hmatchL⟩ := alignedHalf_support innerL normalL oppositeR hsizeL hnzL
  obtain ⟨hpR, hmatchR⟩ := alignedHalf_support innerR normalR oppositeL hsizeR hnzR
  have hcL := Finset.card_sdiff_add_card_inter (alignedOppositeRare oppositeL) innerR
  have hcR := Finset.card_sdiff_add_card_inter (alignedOppositeRare oppositeR) innerL
  rw [Finset.inter_comm, hmatchR] at hcL
  rw [Finset.inter_comm, hmatchL] at hcR
  obtain ⟨hzL, hzR⟩ := alignedRun_no_extraRare (alignedNormalRare normalL).card
    (alignedNormalRare normalR).card ((alignedOppositeRare oppositeL) \ innerR).card
    ((alignedOppositeRare oppositeR) \ innerL).card (by omega)
  refine ⟨hpL, hpR, ?_, ?_⟩
  · rw [← hmatchR]
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hmatchR]; omega)).symm
  · rw [← hmatchL]
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hmatchL]; omega)).symm

/-- Reconstruct the two half-words from the free inner rare bits, the
free outer frequency bits, and the fixed outer normal bits. -/
def alignedHalfWords {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3) :=
  (Sum.elim (fun i => if bits.1 i then 3 else 2) (fun j => if normalBits j then 1 else 0),
   Sum.elim (fun i => if bits.1 i then 2 else 0) (fun j => if bits.2 j then 1 else 0))

def alignedHalfWordSupported {M k : ℕ} (normalBits : Fin k → Bool)
    (words : (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)) : Prop :=
  (∀ i, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i)) ≠ 0) ∧
  (∀ j, words.1 (.inr j) = if normalBits j then 1 else 0) ∧
  (∀ j, words.2 (.inr j) = 0 ∨ words.2 (.inr j) = 1)

/-- The surviving raw half-words have exactly the two independent bit indices
used by the contraction after the run constraint. -/
def alignedHalfWordEquiv {M k : ℕ} (normalBits : Fin k → Bool) :
    ((Fin M → Bool) × (Fin k → Bool)) ≃
      {words // alignedHalfWordSupported (M := M) normalBits words} where
  toFun bits := ⟨alignedHalfWords normalBits bits, by
    refine ⟨?_ , fun _ => rfl, ?_⟩
    · intro i
      rw [alignedInnerCoefficient_ne_zero]
      cases bits.1 i <;> simp [alignedHalfWords, *]
    · intro j
      cases bits.2 j <;> simp [alignedHalfWords, *]⟩
  invFun words := (fun i => decide (words.val.1 (.inl i) = 3),
    fun j => decide (words.val.2 (.inr j) = 1))
  left_inv bits := by
    apply Prod.ext <;> funext i
    · cases hb : bits.1 i <;> simp [alignedHalfWords, hb]
    · cases hb : bits.2 i <;> simp [alignedHalfWords, hb]
  right_inv words := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> cases i with
    | inl i =>
      rcases (alignedInnerCoefficient_ne_zero _ _).mp (words.property.1 i) with h | h <;>
        simp [alignedHalfWords, h.1, h.2]
    | inr j => first
      | exact (words.property.2.1 j).symm
      | rcases words.property.2.2 j with h | h <;> simp [alignedHalfWords, h]

def alignedOuterCoefficient (label : Bool × Bool) (a : Fin 4) (b : Fin 3) : ℤ :=
  alignedNormalForm (some label) (fun i => if i = a then 1 else 0) *
    alignedOppositeForm (some label) (fun j => if j = b then 1 else 0)

theorem alignedOuterCoefficient_normal (i j : Bool) (a : Fin 4) (b : Fin 3) :
    a ≠ 2 → a ≠ 3 → alignedOuterCoefficient (i,j) a b ≠ 0 →
      a = if i then 1 else 0 := by
  cases i <;> cases j <;> fin_cases a <;> fin_cases b <;> decide

private def alignedInnerSites (M k : ℕ) : Finset (Fin M ⊕ Fin k) :=
  (Finset.univ : Finset (Fin M)).map ⟨Sum.inl, Sum.inl_injective⟩

theorem alignedWordPair_supported {M k : ℕ} (normalBitsL normalBitsR signsL signsR : Fin k → Bool)
    (normalL normalR : Fin M ⊕ Fin k → Fin 4) (oppositeL oppositeR : Fin M ⊕ Fin k → Fin 3)
    (hsizeL : (alignedNormalPrivate normalL).card = M)
    (hsizeR : (alignedNormalPrivate normalR).card = M)
    (hinL : ∀ i, alignedInnerCoefficient (normalL (.inl i)) (oppositeR (.inl i)) ≠ 0)
    (hinR : ∀ i, alignedInnerCoefficient (normalR (.inl i)) (oppositeL (.inl i)) ≠ 0)
    (houtL : ∀ j, alignedOuterCoefficient (normalBitsL j, signsL j)
      (normalL (.inr j)) (oppositeR (.inr j)) ≠ 0)
    (houtR : ∀ j, alignedOuterCoefficient (normalBitsR j, signsR j)
      (normalR (.inr j)) (oppositeL (.inr j)) ≠ 0)
    (hrun : ((alignedOppositeRare oppositeL).card : ℤ) - (alignedNormalRare normalL).card =
      ((alignedNormalRare normalR).card : ℤ) - (alignedOppositeRare oppositeR).card) :
    alignedHalfWordSupported normalBitsL (normalL, oppositeR) ∧
      alignedHalfWordSupported normalBitsR (normalR, oppositeL) := by
  let inner := alignedInnerSites M k
  have hcard : inner.card = M := by simp [inner, alignedInnerSites]
  have liftInner (u : Fin M ⊕ Fin k → Fin 4) (v : Fin M ⊕ Fin k → Fin 3)
      (h : ∀ i, alignedInnerCoefficient (u (.inl i)) (v (.inl i)) ≠ 0) :
      ∀ i ∈ inner, alignedInnerCoefficient (u i) (v i) ≠ 0 := by
    intro i hi
    cases i with
    | inl i => exact h i
    | inr j => simp [inner, alignedInnerSites] at hi
  obtain ⟨hPL, hPR, hWL, hWR⟩ := alignedWordPair_support inner inner
    normalL normalR oppositeL oppositeR (hsizeL.trans hcard.symm) (hsizeR.trans hcard.symm)
    (liftInner _ _ hinL) (liftInner _ _ hinR) hrun
  have finish (bits signs : Fin k → Bool) (u : Fin M ⊕ Fin k → Fin 4)
      (v : Fin M ⊕ Fin k → Fin 3) (hp : alignedNormalPrivate u = inner)
      (hw : alignedOppositeRare v = alignedNormalRare u)
      (hi : ∀ i, alignedInnerCoefficient (u (.inl i)) (v (.inl i)) ≠ 0)
      (ho : ∀ j, alignedOuterCoefficient (bits j, signs j) (u (.inr j)) (v (.inr j)) ≠ 0) :
      alignedHalfWordSupported bits (u,v) := by
    have hnormal (j : Fin k) : ¬(u (.inr j) = 2 ∨ u (.inr j) = 3) := by
      intro h
      have hm : Sum.inr j ∈ alignedNormalPrivate u := by simp [alignedNormalPrivate, h]
      simp [hp, inner, alignedInnerSites] at hm
    refine ⟨hi, fun j => alignedOuterCoefficient_normal (bits j) (signs j) _ _
      (fun h => hnormal j (Or.inl h)) (fun h => hnormal j (Or.inr h)) (ho j), ?_⟩
    intro j
    have hn : v (.inr j) ≠ 2 := by
      intro h
      have hm : Sum.inr j ∈ alignedOppositeRare v := by simp [alignedOppositeRare, h]
      rw [hw] at hm
      exact hnormal j (Or.inr (by simpa [alignedNormalRare] using hm))
    change v (.inr j) = 0 ∨ v (.inr j) = 1
    generalize v (.inr j) = z at hn ⊢
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn rfl).elim
  exact ⟨finish _ _ _ _ hPL hWR hinL houtL, finish _ _ _ _ hPR hWL hinR houtR⟩

theorem alignedHalfWords_outerWeight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (∏ i : Fin k, alignedOuterCoefficient (normalBits i, signs i)
      (words.1 (.inr i)) (words.2 (.inr i))) = binaryWalsh signs bits.2 := by
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [alignedHalfWords, Sum.elim_inr]
  cases normalBits i <;> cases signs i <;> cases bits.2 i <;> decide

theorem alignedHalfWords_innerWeight {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (∏ i : Fin M, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i))) =
      (2 : ℤ)^((Finset.univ.filter fun i => bits.1 i = false).card) := by
  have h (i : Fin M) : alignedInnerCoefficient
      ((alignedHalfWords normalBits bits).1 (.inl i))
      ((alignedHalfWords normalBits bits).2 (.inl i)) = if bits.1 i = false then 2 else 1 := by
    dsimp only [alignedHalfWords, Sum.elim_inl]
    cases bits.1 i <;> decide
  simp only [h, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]

/-- The array multiplier supplies one factor of two at each normal rare site. -/
def alignedHalfWordWeight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (words : (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)) : ℤ :=
  (2 : ℤ)^((Finset.univ.filter fun i : Fin M => words.1 (.inl i) = 3).card) *
    (∏ i : Fin M, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i))) *
    (∏ j : Fin k, alignedOuterCoefficient (normalBits j, signs j)
      (words.1 (.inr j)) (words.2 (.inr j)))

theorem alignedHalfWordWeight_reindex {M k : ℕ} (normalBits signs : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedHalfWordWeight normalBits signs (alignedHalfWords normalBits bits) =
      (2 : ℤ)^M * binaryWalsh signs bits.2 := by
  have hrare : (Finset.univ.filter fun i : Fin M =>
      (alignedHalfWords normalBits bits).1 (.inl i) = 3) =
      Finset.univ.filter fun i : Fin M => bits.1 i = true := by
    ext i
    cases hb : bits.1 i <;> simp [alignedHalfWords, hb]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun i => bits.1 i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hcard
  unfold alignedHalfWordWeight
  rw [hrare, alignedHalfWords_innerWeight, alignedHalfWords_outerWeight, ← pow_add, hcard]

instance alignedHalfWordFintype {M k : ℕ} (normalBits : Fin k → Bool) :
    Fintype {w // alignedHalfWordSupported (M := M) normalBits w} :=
  Fintype.ofEquiv _ (alignedHalfWordEquiv normalBits)

/-- The two-half contraction can be summed over the rare and frequency bits
instead of the supported raw words. -/
theorem alignedSupportedPair_sum {R : Type*} [AddCommMonoid R] {M k : ℕ}
    (normalL normalR : Fin k → Bool)
    (f : {w // alignedHalfWordSupported (M := M) normalL w} →
      {w // alignedHalfWordSupported (M := M) normalR w} → R) :
    (∑ l, ∑ r, f l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool),
        ∑ b : (Fin M → Bool) × (Fin k → Bool),
          f (alignedHalfWordEquiv normalL a) (alignedHalfWordEquiv normalR b) := by
  classical
  symm
  apply Fintype.sum_equiv (alignedHalfWordEquiv normalL)
  intro a
  exact Fintype.sum_equiv (alignedHalfWordEquiv normalR) _ _ (fun _ => rfl)

abbrev AlignedRawHalf (M k : ℕ) :=
  (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)

/-- The two raw halves are written in kernel order: the opposite word
paired with the left normal word comes from the right operand. -/
def alignedRawPairAllowed {M k : ℕ} (l r : AlignedRawHalf M k) : Prop :=
  (alignedNormalPrivate l.1).card = M ∧ (alignedNormalPrivate r.1).card = M ∧
    ((alignedOppositeRare r.2).card : ℤ) - (alignedNormalRare l.1).card =
      ((alignedNormalRare r.1).card : ℤ) - (alignedOppositeRare l.2).card

instance alignedRawPairAllowedDecidable {M k : ℕ} (l r : AlignedRawHalf M k) :
    Decidable (alignedRawPairAllowed l r) := by
  unfold alignedRawPairAllowed
  infer_instance

def alignedRawPairTerm {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k) : R :=
  if alignedRawPairAllowed l r then
    (↑(alignedHalfWordWeight normalL signsL l * alignedHalfWordWeight normalR signsR r) : R) * payload l r
  else 0

theorem alignedRawPairTerm_supported {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k)
    (h : alignedRawPairTerm normalL normalR signsL signsR payload l r ≠ 0) :
    alignedHalfWordSupported normalL l ∧ alignedHalfWordSupported normalR r := by
  unfold alignedRawPairTerm at h
  split at h
  · rename_i ha
    obtain ⟨hL, hR, hr⟩ := ha
    have hweight : alignedHalfWordWeight normalL signsL l * alignedHalfWordWeight normalR signsR r ≠ 0 := by
      intro hz
      exact h (by rw [hz, Int.cast_zero, zero_mul])
    simp only [alignedHalfWordWeight, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hweight
    exact alignedWordPair_supported normalL normalR signsL signsR l.1 r.1 r.2 l.2 hL hR
      (fun i => hweight.1.1.2 i (Finset.mem_univ _)) (fun i => hweight.2.1.2 i (Finset.mem_univ _))
      (fun i => hweight.1.2 i (Finset.mem_univ _)) (fun i => hweight.2.2 i (Finset.mem_univ _)) hr
  · exact (h rfl).elim

theorem alignedRawPair_sum_supported {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ l : {w // alignedHalfWordSupported (M := M) normalL w},
        ∑ r : {w // alignedHalfWordSupported (M := M) normalR w},
          alignedRawPairTerm normalL normalR signsL signsR payload l.val r.val := by
  classical
  let term := alignedRawPairTerm normalL normalR signsL signsR payload
  let L := Finset.univ.filter (alignedHalfWordSupported (M := M) normalL)
  let R := Finset.univ.filter (alignedHalfWordSupported (M := M) normalR)
  calc
    _ = ∑ l ∈ L, ∑ r, term l r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      apply Finset.sum_eq_zero
      intro r _
      by_contra h
      exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (alignedRawPairTerm_supported _ _ _ _ _ _ _ h).1⟩)
    _ = ∑ l ∈ L, ∑ r ∈ R, term l r := by
      apply Finset.sum_congr rfl
      intro l _
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      by_contra h
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (alignedRawPairTerm_supported _ _ _ _ _ _ _ h).2⟩)
    _ = _ := by
      rw [Finset.sum_subtype (p := alignedHalfWordSupported normalL) L (by simp [L])]
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_subtype (p := alignedHalfWordSupported normalR) R (by simp [R]) _

theorem alignedRawPair_sum_reindex {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool), ∑ b : (Fin M → Bool) × (Fin k → Bool),
        alignedRawPairTerm normalL normalR signsL signsR payload
          (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  rw [alignedRawPair_sum_supported]
  exact alignedSupportedPair_sum normalL normalR
    (fun l r => alignedRawPairTerm normalL normalR signsL signsR payload l.val r.val)

private theorem alignedHalfWords_counts {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (alignedNormalPrivate words.1).card = M ∧
      (alignedNormalRare words.1).card = (alignedOppositeRare words.2).card := by
  let words := alignedHalfWords normalBits bits
  have hpriv : alignedNormalPrivate words.1 = alignedInnerSites M k := by
    ext j
    cases j with
    | inl i => cases hb : bits.1 i <;> simp [words, alignedHalfWords, alignedNormalPrivate, alignedInnerSites, hb]
    | inr i => cases hb : normalBits i <;> simp [words, alignedHalfWords, alignedNormalPrivate, alignedInnerSites, hb]
  have hrare : alignedNormalRare words.1 = alignedOppositeRare words.2 := by
    ext j
    cases j with
    | inl i => cases hb : bits.1 i <;> simp [words, alignedHalfWords, alignedNormalRare, alignedOppositeRare, hb]
    | inr i =>
      cases hl : normalBits i <;> cases hr : bits.2 i <;>
        simp [words, alignedHalfWords, alignedNormalRare, alignedOppositeRare, hl, hr]
  exact ⟨(congrArg Finset.card hpriv).trans (by simp [alignedInnerSites]), congrArg Finset.card hrare⟩

theorem alignedHalfWords_pairAllowed {M k : ℕ} (normalL normalR : Fin k → Bool)
    (a b : (Fin M → Bool) × (Fin k → Bool)) :
    alignedRawPairAllowed (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  obtain ⟨ha, hra⟩ := alignedHalfWords_counts normalL a
  obtain ⟨hb, hrb⟩ := alignedHalfWords_counts normalR b
  exact ⟨ha, hb, by rw [← hra, ← hrb]⟩

theorem alignedRawPair_sum_weights {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool), ∑ b : (Fin M → Bool) × (Fin k → Bool),
        (2 : R)^(2*M) * binaryWalsh signsL a.2 * binaryWalsh signsR b.2 *
          payload (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  rw [alignedRawPair_sum_reindex]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [alignedRawPairTerm, if_pos (alignedHalfWords_pairAllowed normalL normalR a b),
    alignedHalfWordWeight_reindex, alignedHalfWordWeight_reindex,
    show 2*M = M+M by omega, pow_add]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, binaryWalsh_intCast]
  ring

def alignedRareBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin M → Bool :=
  fun i => decide (w.1 (.inl i) = 3)

def alignedFrequencyBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin k → Bool :=
  fun j => decide (w.2 (.inr j) = 1)

@[simp] theorem alignedRareBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedRareBits (alignedHalfWords normal bits) = bits.1 := by
  funext i
  cases hb : bits.1 i <;> simp [alignedRareBits, alignedHalfWords, hb]

@[simp] theorem alignedFrequencyBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedFrequencyBits (alignedHalfWords normal bits) = bits.2 := by
  funext i
  cases hb : bits.2 i <;> simp [alignedFrequencyBits, alignedHalfWords, hb]


/-- Walsh inversion is unchanged by enumerating the frequencies through
an invertible coordinate map. -/
theorem binaryWalsh_inversion_reindex {R : Type*} [CommRing R] {n : ℕ}
    (freq : (Fin n → Bool) ≃ (Fin n → Bool))
    (f : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a (freq p) *
      ∑ b : Fin n → Bool, binaryWalsh b (freq p) * f b) = (2 : R)^n * f a := by
  rw [← binaryWalsh_inversion f a]
  exact Fintype.sum_equiv freq _ _ (fun _ => rfl)

/-- Once the run constraints have identified the surviving terms, the
reindexed double Walsh contraction has the required component normalization. -/
theorem alignedSurvivingContraction {R : Type*} [CommRing R] (M k : ℕ)
    (middle : (Fin M → Bool) × (Fin M → Bool) ≃ (Fin M → Bool) × (Fin M → Bool))
    (freqL freqR : (Fin k → Bool) ≃ (Fin k → Bool))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (aL aR : Fin k → Bool) :
    (∑ j : (Fin M → Bool) × (Fin M → Bool),
      (2 : R)^(2*M) *
        (∑ p : Fin k → Bool, binaryWalsh aL (freqL p) *
          ∑ b : Fin k → Bool, binaryWalsh b (freqL p) * left (middle j) b) *
        (∑ p : Fin k → Bool, binaryWalsh aR (freqR p) *
          ∑ b : Fin k → Bool, binaryWalsh b (freqR p) * right (middle j) b)) =
      (4 : R)^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR := by
  simp only [binaryWalsh_inversion_reindex]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv middle
  intro j
  have hpow : (4 : R)^(M+k) = 2^(2*M) * 2^k * 2^k := by
    rw [show (4 : R) = 2^2 by norm_num, ← pow_mul, Nat.mul_add, pow_add,
      show 2*k = k+k by omega, pow_add]
    ring
  rw [hpow]
  ring

/-- The raw contraction with the Walsh-transformed operand reads recovers
the component product, given the character identity for the locator signs. -/
theorem alignedRawWalshContraction {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (middle : (Fin M → Bool) × (Fin M → Bool) ≃ (Fin M → Bool) × (Fin M → Bool))
    (freqL freqR : (Fin k → Bool) ≃ (Fin k → Bool))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (aL aR : Fin k → Bool)
    (hL : ∀ p, binaryWalsh signsL p = (binaryWalsh aR (freqR p) : R))
    (hR : ∀ p, binaryWalsh signsR p = (binaryWalsh aL (freqL p) : R)) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
      let h := middle (alignedRareBits l, alignedRareBits r)
      (∑ b, binaryWalsh b (freqL (alignedFrequencyBits r)) * left h b) *
      (∑ b, binaryWalsh b (freqR (alignedFrequencyBits l)) * right h b)) l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR := by
  rw [alignedRawPair_sum_weights, ← alignedSurvivingContraction M k middle freqL freqR left right aL aR]
  simp only [alignedRareBits_halfWords, alignedFrequencyBits_halfWords, hL, hR,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Bool)))
    (t := (Finset.univ : Finset (Fin M → Bool)))]
  apply Finset.sum_congr rfl
  intro j _
  let lf (p : Fin k → Bool) := ∑ b, binaryWalsh b (freqL p) * left (middle (i,j)) b
  let rf (p : Fin k → Bool) := ∑ b, binaryWalsh b (freqR p) * right (middle (i,j)) b
  let sl (p : Fin k → Bool) : R := binaryWalsh aL (freqL p)
  let sr (p : Fin k → Bool) : R := binaryWalsh aR (freqR p)
  change (∑ p, ∑ q, (2 : R)^(2*M) * sr p * sl q * (lf q * rf p)) =
    (2 : R)^(2*M) * (∑ q, sl q * lf q) * ∑ p, sr p * rf p
  rw [Finset.mul_sum Finset.univ (fun p => sr p * rf p) ((2 : R)^(2*M) * ∑ q, sl q * lf q)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum Finset.univ (fun q => sl q * lf q) ((2 : R)^(2*M)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  ring

def walshBitEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    have h : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h with rfl | rfl <;> rfl

def walshVectorEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => walshBitEquiv

def binaryParitySign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

theorem binaryParitySign_add (x y : ZMod 2) :
    binaryParitySign (x+y) = binaryParitySign x * binaryParitySign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem binaryWalsh_eq_paritySign {n : ℕ} (a p : Fin n → Bool) :
    (binaryWalsh a p : ℤ) = binaryParitySign (walshVectorEquiv n a ⬝ᵥ walshVectorEquiv n p) := by
  have hsign (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
      binaryParitySign (∑ i ∈ s, f i) = ∏ i ∈ s, binaryParitySign (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [binaryParitySign]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, binaryParitySign_add, ih]
  rw [dotProduct, hsign]
  apply Finset.prod_congr rfl
  intro i _
  change (if a i && p i then -1 else 1) = binaryParitySign (walshBitEquiv (a i) * walshBitEquiv (p i))
  cases a i <;> cases p i <;> decide

/-- Transposing a locator matrix transfers the matrix from the frequency
argument of a Walsh character to the sign argument. -/
theorem binaryWalsh_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (a p : Fin n → Bool) :
    (binaryWalsh ((walshVectorEquiv n).symm (Aᵀ *ᵥ walshVectorEquiv n a)) p : ℤ) =
      binaryWalsh a ((walshVectorEquiv n).symm (A *ᵥ walshVectorEquiv n p)) := by
  simp only [binaryWalsh_eq_paritySign, Equiv.apply_symm_apply]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]

noncomputable def binaryWalshMatrixEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : IsUnit A) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  (walshVectorEquiv n).trans ((Equiv.ofBijective (fun x => A *ᵥ x)
    ⟨Matrix.mulVec_injective_of_isUnit h, Finite.injective_iff_surjective.mp
      (Matrix.mulVec_injective_of_isUnit h)⟩).trans (walshVectorEquiv n).symm)

theorem binaryWalsh_matrixLocator {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : IsUnit A) (a p : Fin n → Bool) :
    (binaryWalsh ((walshVectorEquiv n).symm (Aᵀ *ᵥ walshVectorEquiv n a)) p : ℤ) =
      binaryWalsh a (binaryWalshMatrixEquiv A h p) :=
  binaryWalsh_transpose A a p

theorem alignedRawMatrixContraction {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR aL aR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    let middle := Equiv.prodCongr (binaryWalshMatrixEquiv ΓL hΓL) (binaryWalshMatrixEquiv ΓR hΓR)
    let freqL := binaryWalshMatrixEquiv ΞR hΞR
    let freqR := binaryWalshMatrixEquiv ΞL hΞL
    let signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
      let h := middle (alignedRareBits l, alignedRareBits r)
      (∑ b, binaryWalsh b (freqL (alignedFrequencyBits r)) * left h b) *
      (∑ b, binaryWalsh b (freqR (alignedFrequencyBits l)) * right h b)) l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR :=
  alignedRawWalshContraction _ _ _ _ _ _ _ _ _ _ _
    (fun p => by
      simpa only [binaryWalsh_intCast] using
        congrArg (fun z : ℤ => (z : R)) (binaryWalsh_matrixLocator ΞL hΞL aR p))
    (fun p => by
      simpa only [binaryWalsh_intCast] using
        congrArg (fun z : ℤ => (z : R)) (binaryWalsh_matrixLocator ΞR hΞR aL p))

/-- The signed prefix sum over the subsets of the remaining inner sites.
This is the coefficient multiplying a fixed set of inner kernels. -/
theorem alignedResidual_alternating {I : Type*} [DecidableEq I]
    (remaining : Finset I) (cutoff : ℕ) (hne : remaining.Nonempty) (ht : 0 < cutoff) :
    (∑ s ∈ remaining.powerset.filter (fun s => s.card < cutoff), (-1 : ℤ)^s.card) =
      (-1 : ℤ)^(cutoff-1) * (remaining.card-1).choose (cutoff-1) := by
  let small := remaining.powerset.filter (fun s => s.card < cutoff)
  have hsum : (∑ s ∈ small, (-1 : ℤ)^s.card) =
      ∑ j ∈ Finset.range cutoff, (-1 : ℤ)^j * remaining.card.choose j := by
    have hmap : ∀ s ∈ small, s.card ∈ Finset.range cutoff := fun _ hs =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun s => (-1 : ℤ)^s.card)]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have he : small.filter (fun s => s.card = j) = remaining.powersetCard j := by
      ext s
      simp only [small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hs, _⟩, he⟩ => ⟨hs, he⟩, fun ⟨hs, he⟩ => ⟨⟨hs, he ▸ hlt⟩, he⟩⟩
    rw [he]
    calc
      _ = ∑ _s ∈ remaining.powersetCard j, (-1 : ℤ)^j := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [Finset.card_powersetCard, mul_comm]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  rw [hsum, hn]
  simp only [Nat.succ_sub_one]
  exact Int.alternating_sum_range_choose_eq_choose

/-- The coefficient of the term using the inner kernel on the selected
sites and the private kernel elsewhere. -/
theorem alignedResidual_coefficient {I : Type*} [DecidableEq I]
    (sites selected : Finset I) (cutoff : ℕ) (hsub : selected ⊆ sites)
    (hsel : selected.card < cutoff) (hcut : cutoff ≤ sites.card) :
    (∑ u ∈ sites.powerset.filter (fun u => selected ⊆ u ∧ u.card < cutoff),
      (-1 : ℤ)^(u.card-selected.card)) =
      (-1 : ℤ)^(cutoff-selected.card-1) *
        (sites.card-selected.card-1).choose (cutoff-selected.card-1) := by
  let small := sites.powerset.filter (fun u => selected ⊆ u ∧ u.card < cutoff)
  let extra := (sites \ selected).powerset.filter (fun s => s.card < cutoff-selected.card)
  have hsum : (∑ u ∈ small, (-1 : ℤ)^(u.card-selected.card)) =
      ∑ s ∈ extra, (-1 : ℤ)^s.card := by
    apply Finset.sum_bij (fun u _ => u \ selected)
    · intro u hu
      obtain ⟨hu, hsu, hcard⟩ := Finset.mem_filter.mp hu
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hu) (by rfl)), ?_⟩
      rw [Finset.card_sdiff_of_subset hsu]
      omega
    · intro u hu v hv he
      have hus := (Finset.mem_filter.mp hu).2.1
      have hvs := (Finset.mem_filter.mp hv).2.1
      rw [← Finset.sdiff_union_of_subset hus, ← Finset.sdiff_union_of_subset hvs, he]
    · intro s hs
      obtain ⟨hs, hcard⟩ := Finset.mem_filter.mp hs
      have hss := Finset.mem_powerset.mp hs
      have hd := Finset.disjoint_of_subset_left hss disjoint_sdiff_self_left
      refine ⟨s ∪ selected, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
        Finset.union_sdiff_cancel_right hd⟩
      · exact Finset.mem_powerset.mpr (Finset.union_subset (hss.trans Finset.sdiff_subset) hsub)
      · exact Finset.subset_union_right
      · rw [Finset.card_union_of_disjoint hd]
        omega
    · intro u hu
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hu).2.1]
  have hn : (sites \ selected).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  rw [hsum, alignedResidual_alternating (sites \ selected) _ hn (by omega),
    Finset.card_sdiff_of_subset hsub]


open Polynomial in
/-- Degree records the number of sites using the inner kernel. -/
theorem alignedResidualPolynomial_coeff {I R : Type*} [DecidableEq I] [CommSemiring R]
    (sites : Finset I) (inner privateKernel : I → R) (degree : ℕ) :
    (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))).coeff degree =
      ∑ s ∈ sites.powersetCard degree,
        (∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i := by
  have he :
      (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))) =
        ∑ s ∈ sites.powerset,
          C ((∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i) * X^s.card := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, map_mul]
    ring
  rw [he, Polynomial.finsetSum_coeff]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]


open Polynomial in
/-- The two operand forms for a local channel, in the order of the operands. -/
noncomputable def alignedChannelForms {R : Type*} [CommRing R] (swap rare : Bool)
    (normal : Fin 4 → R) (opposite : Fin 3 → R) : R[X] × R[X] :=
  let normalForm := if rare then C (normal 3)
    else C (alignedNormalForm none normal) + X * C (normal 2)
  let oppositeForm := if rare then C (opposite 2) else C (alignedOppositeForm none opposite)
  if swap then (oppositeForm, normalForm) else (normalForm, oppositeForm)

open Polynomial in
theorem alignedChannelForms_local {R : Type*} [CommRing R] (swap : Bool)
    (normal : Fin 4 → R) (opposite : Fin 3 → R) :
    let common := alignedChannelForms swap false normal opposite
    let rare := alignedChannelForms swap true normal opposite
    X * (rare.1*rare.2) + common.1*common.2 =
      X * C (alignedInnerKernel normal opposite) +
        C (alignedNormalForm none normal * alignedOppositeForm none opposite) := by
  cases swap <;> simp [alignedChannelForms, alignedInnerKernel, alignedOppositeForm] <;> ring

open Polynomial in
/-- Expand the residual polynomial into products of the left and right
channel values. A rare channel at one site contributes one power of X. -/
theorem alignedChannelPolynomial {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (normal : I → Fin 4 → R) (opposite : I → Fin 3 → R) :
    let forms := fun (s : Finset I) (i : I) => alignedChannelForms (swap i)
      (decide (i ∈ s)) (normal i) (opposite i)
    (∏ i ∈ sites, (X * C (alignedInnerKernel (normal i) (opposite i)) +
        C (alignedNormalForm none (normal i) * alignedOppositeForm none (opposite i)))) =
      ∑ s ∈ sites.powerset, X^s.card *
        ((∏ i ∈ sites, (forms s i).1) * ∏ i ∈ sites, (forms s i).2) := by
  let f := fun i => alignedChannelForms (swap i) true (normal i) (opposite i)
  let g := fun i => alignedChannelForms (swap i) false (normal i) (opposite i)
  have hpoint (i : I) := alignedChannelForms_local (swap i) (normal i) (opposite i)
  dsimp only at hpoint ⊢
  simp_rw [← hpoint]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  have hsu := Finset.mem_powerset.mp hs
  have hpart (read : R[X] × R[X] → R[X]) :
      (∏ i ∈ sites, read (alignedChannelForms (swap i) (decide (i ∈ s)) (normal i) (opposite i))) =
      (∏ i ∈ s, read (f i)) * ∏ i ∈ sites \ s, read (g i) := by
    have hp (i : I) : read (alignedChannelForms (swap i) (decide (i ∈ s)) (normal i) (opposite i)) =
        if i ∈ s then read (f i) else read (g i) := by
      by_cases hi : i ∈ s <;> simp [hi, f, g]
    have hf : sites.filter (· ∈ s) = s := by
      ext i
      simp [hsu]
    have hg : sites.filter (· ∉ s) = sites \ s := by ext i; simp [Finset.mem_sdiff]
    simp only [hp, Finset.prod_ite, hf, hg]
  rw [hpart Prod.fst, hpart Prod.snd]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  ring

open Polynomial in
theorem alignedChannelPolynomial_truncated {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (normal : I → Fin 4 → R) (opposite : I → Fin 3 → R)
    (degree cutoff : ℕ) (hd : degree < cutoff) :
    let forms := fun (s : Finset I) (i : I) => alignedChannelForms (swap i)
      (decide (i ∈ s)) (normal i) (opposite i)
    let term := fun s : Finset I =>
      X^s.card * ((∏ i ∈ sites, (forms s i).1) * ∏ i ∈ sites, (forms s i).2)
    (∏ i ∈ sites, (X * C (alignedInnerKernel (normal i) (opposite i)) +
        C (alignedNormalForm none (normal i) * alignedOppositeForm none (opposite i)))).coeff degree =
      (∑ s ∈ sites.powerset.filter (fun s => s.card < cutoff), term s).coeff degree := by
  dsimp only
  rw [alignedChannelPolynomial]
  simp only [Polynomial.finsetSum_coeff]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hnot
  have hbig : cutoff ≤ s.card :=
    Nat.le_of_not_gt (fun hlt => hnot (Finset.mem_filter.mpr ⟨hs, hlt⟩))
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

open Polynomial in
/-- Evaluate a normal operand form at one channel position. -/
noncomputable def alignedChannelNormal {R : Type*} [CommRing R] (rare : Bool)
    (x : Fin 4 → R) : R[X] :=
  (alignedChannelForms false rare x (fun _ => 0)).1

open Polynomial in
/-- Evaluate an opposite operand form at one channel position. -/
noncomputable def alignedChannelOpposite {R : Type*} [CommRing R] (rare : Bool)
    (y : Fin 3 → R) : R[X] :=
  (alignedChannelForms false rare (fun _ => 0) y).2

open Polynomial in
/-- The bilinear tensor at a fixed channel can be evaluated by two
independent operand contractions, even when normal sides vary by site. -/
theorem alignedChannel_operandProduct {I A B R : Type*}
    [DecidableEq I] [Fintype A] [Fintype B] [CommRing R]
    (sites channel : Finset I) (swap : I → Bool)
    (left : A → R) (right : B → R)
    (normalL : I → A → Fin 4 → R) (normalR : I → B → Fin 4 → R)
    (oppositeL : I → A → Fin 3 → R) (oppositeR : I → B → Fin 3 → R) :
    let localForms (i : I) (a : A) (b : B) :=
      alignedChannelForms (swap i) (decide (i ∈ channel))
        (if swap i then normalR i b else normalL i a)
        (if swap i then oppositeL i a else oppositeR i b)
    let L (i : I) (a : A) := if swap i then
      alignedChannelOpposite (decide (i ∈ channel)) (oppositeL i a)
      else alignedChannelNormal (decide (i ∈ channel)) (normalL i a)
    let R' (i : I) (b : B) := if swap i then
      alignedChannelNormal (decide (i ∈ channel)) (normalR i b)
      else alignedChannelOpposite (decide (i ∈ channel)) (oppositeR i b)
    (∑ a, ∑ b, C (left a * right b) * ∏ i ∈ sites, (localForms i a b).1 * (localForms i a b).2) =
      (∑ a, C (left a) * ∏ i ∈ sites, L i a) *
        ∑ b, C (right b) * ∏ i ∈ sites, R' i b := by
  let localForms (i : I) (a : A) (b : B) :=
    alignedChannelForms (swap i) (decide (i ∈ channel))
      (if swap i then normalR i b else normalL i a)
      (if swap i then oppositeL i a else oppositeR i b)
  let L (i : I) (a : A) := if swap i then
    alignedChannelOpposite (decide (i ∈ channel)) (oppositeL i a)
    else alignedChannelNormal (decide (i ∈ channel)) (normalL i a)
  let R' (i : I) (b : B) := if swap i then
    alignedChannelNormal (decide (i ∈ channel)) (normalR i b)
    else alignedChannelOpposite (decide (i ∈ channel)) (oppositeR i b)
  have hf (i : I) (a : A) (b : B) :
      (localForms i a b).1 * (localForms i a b).2 = L i a * R' i b := by
    cases hs : swap i <;>
      simp [localForms, L, R', hs, alignedChannelForms, alignedChannelNormal, alignedChannelOpposite]
  change (∑ a, ∑ b, C (left a * right b) * ∏ i ∈ sites, (localForms i a b).1 * (localForms i a b).2) =
    (∑ a, C (left a) * ∏ i ∈ sites, L i a) * ∑ b, C (right b) * ∏ i ∈ sites, R' i b
  simp only [hf, Finset.prod_mul_distrib, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

open Polynomial in
/-- The low-query coefficient is obtained by multiplying the separate
operand reads and shifting by the size of the channel. -/
theorem alignedChannel_bilinearCoeff {I A B R : Type*}
    [DecidableEq I] [Fintype A] [Fintype B] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (left : A → R) (right : B → R)
    (normalL : I → A → Fin 4 → R) (normalR : I → B → Fin 4 → R)
    (oppositeL : I → A → Fin 3 → R) (oppositeR : I → B → Fin 3 → R)
    (degree cutoff : ℕ) (hd : degree < cutoff) :
    let normal := fun i a b => if swap i then normalR i b else normalL i a
    let opposite := fun i a b => if swap i then oppositeL i a else oppositeR i b
    let residual := fun a b => ∏ i ∈ sites,
      (X * C (alignedInnerKernel (normal i a b) (opposite i a b)) +
        C (alignedNormalForm none (normal i a b) * alignedOppositeForm none (opposite i a b)))
    let L := fun (s : Finset I) i a => if swap i then
      alignedChannelOpposite (decide (i ∈ s)) (oppositeL i a)
      else alignedChannelNormal (decide (i ∈ s)) (normalL i a)
    let R' := fun (s : Finset I) i b => if swap i then
      alignedChannelNormal (decide (i ∈ s)) (normalR i b)
      else alignedChannelOpposite (decide (i ∈ s)) (oppositeR i b)
    (∑ a, ∑ b, C (left a * right b) * residual a b).coeff degree =
      (∑ s ∈ sites.powerset.filter (fun (s : Finset I) => s.card < cutoff),
        X^s.card * ((∑ a, C (left a) * ∏ i ∈ sites, L s i a) *
          ∑ b, C (right b) * ∏ i ∈ sites, R' s i b)).coeff degree := by
  let normal := fun i a b => if swap i then normalR i b else normalL i a
  let opposite := fun i a b => if swap i then oppositeL i a else oppositeR i b
  let residual := fun a b => ∏ i ∈ sites,
    (X * C (alignedInnerKernel (normal i a b) (opposite i a b)) +
      C (alignedNormalForm none (normal i a b) * alignedOppositeForm none (opposite i a b)))
  let forms (s : Finset I) (i : I) (a : A) (b : B) :=
    alignedChannelForms (swap i) (decide (i ∈ s)) (normal i a b) (opposite i a b)
  let tensor (s : Finset I) (a : A) (b : B) :=
    (∏ i ∈ sites, (forms s i a b).1) * ∏ i ∈ sites, (forms s i a b).2
  let small := sites.powerset.filter (fun s => s.card < cutoff)
  have hcoeff (a : A) (b : B) : (residual a b).coeff degree =
      (∑ s ∈ small, X^s.card * tensor s a b).coeff degree :=
    alignedChannelPolynomial_truncated sites swap (fun i => normal i a b) (fun i => opposite i a b)
      degree cutoff hd
  have hfactor (s : Finset I) := alignedChannel_operandProduct sites s swap left right
    normalL normalR oppositeL oppositeR
  change (∑ a, ∑ b, C (left a * right b) * residual a b).coeff degree = _
  have hread (a : A) (b : B) : (left a * right b) * (residual a b).coeff degree =
      ∑ s ∈ small, (left a * right b) * (X^s.card * tensor s a b).coeff degree := by
    rw [hcoeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hread]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := small)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := small)]
  apply Finset.sum_congr rfl
  intro s _
  have htensor (a : A) (b : B) : tensor s a b =
      ∏ i ∈ sites, (forms s i a b).1 * (forms s i a b).2 :=
    (Finset.prod_mul_distrib).symm
  dsimp only at hfactor
  rw [← hfactor s]
  change (∑ a, ∑ b, (left a * right b) * (X^s.card * tensor s a b).coeff degree) = _
  simp only [Finset.mul_sum, Polynomial.finsetSum_coeff, htensor]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm (X^s.card), Polynomial.coeff_C_mul]

/-- The anchors are a suffix of the ordinary sites in the fixed level order. -/
def IsLastOrdinarySites {I : Type*} [LinearOrder I] (ordinary anchors : Finset I) (t : ℕ) : Prop :=
  anchors ⊆ ordinary ∧ anchors.card = t ∧
    ∀ i ∈ ordinary, i ∉ anchors → ∀ j ∈ anchors, i < j

theorem lastOrdinarySites_unique {I : Type*} [LinearOrder I] {ordinary a b : Finset I} {t : ℕ}
    (ha : IsLastOrdinarySites ordinary a t) (hb : IsLastOrdinarySites ordinary b t) : a = b := by
  apply Finset.eq_of_subset_of_card_le _ (ha.2.1.trans hb.2.1.symm).ge
  intro i hi
  by_contra hn
  have hpos : 0 < (a \ b).card := Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩⟩
  have hcards : (a \ b).card = (b \ a).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (ha.2.1.trans hb.2.1.symm)
  rw [hcards] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjb, hjna⟩ := Finset.mem_sdiff.mp hj
  exact (ha.2.2 j (hb.1 hjb) hjna i hi).not_gt (hb.2.2 i (ha.1 hi) hn j hjb)

/-- Construct the last sites by repeatedly removing the largest remaining site. -/
def lastOrdinarySites {I : Type*} [LinearOrder I] : ℕ → Finset I → Finset I
  | 0, _ => ∅
  | t+1, ordinary =>
    if h : ordinary.Nonempty then
      let top := ordinary.max' h
      insert top (lastOrdinarySites t (ordinary.erase top))
    else ∅

theorem lastOrdinarySites_spec {I : Type*} [LinearOrder I] (t : ℕ) (ordinary : Finset I)
    (ht : t ≤ ordinary.card) : IsLastOrdinarySites ordinary (lastOrdinarySites t ordinary) t := by
  induction t generalizing ordinary with
  | zero => simp [lastOrdinarySites, IsLastOrdinarySites]
  | succ t ih =>
    have hn : ordinary.Nonempty := Finset.card_pos.mp ((Nat.succ_pos _).trans_le ht)
    let top := ordinary.max' hn
    have htop : top ∈ ordinary := Finset.max'_mem _ _
    have hsmall : t ≤ (ordinary.erase top).card := by
      have hc := Finset.card_erase_add_one htop
      omega
    obtain ⟨hs, hc, ho⟩ := ih (ordinary.erase top) hsmall
    let rest := lastOrdinarySites t (ordinary.erase top)
    have htopnot : top ∉ rest := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    rw [lastOrdinarySites, dif_pos hn]
    change IsLastOrdinarySites ordinary (insert top rest) (t+1)
    refine ⟨Finset.insert_subset htop (hs.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem htopnot, hc]
    · intro i hi hnot j hj
      have hne : i ≠ top := fun he => hnot (Finset.mem_insert.mpr (Or.inl he))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_of_le_of_ne (Finset.le_max' _ _ hi) hne
      · exact ho i (Finset.mem_erase.mpr ⟨hne, hi⟩)
          (fun hm => hnot (Finset.mem_insert_of_mem hm)) j hj

def ordinaryLeafSites {I : Type*} [Fintype I] (leaf : I → Option (Bool × Bool)) : Finset I :=
  Finset.univ.filter fun i => (leaf i).isSome

/-- A high box fixes its anchor sites and the ordinary label at each anchor. -/
abbrev AlignedHighBoxKey (I : Type*) (t : ℕ) :=
  Σ anchors : {s : Finset I // s.card = t}, ((anchors.val : Type _) : Type _) → Bool × Bool


/-- Map a high leaf to the unique box given by its last ordinary labels. -/
def alignedHighBoxKey {I : Type*} [Fintype I] [LinearOrder I] (t : ℕ)
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card) :
    AlignedHighBoxKey I t :=
  let anchors := lastOrdinarySites t (ordinaryLeafSites leaf)
  ⟨⟨anchors, (lastOrdinarySites_spec t _ h).2.1⟩,
    fun j => (leaf j.val).getD (false,false)⟩

theorem alignedHighBoxKey_spec {I : Type*} [Fintype I] [LinearOrder I] (t : ℕ)
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card) :
    let box := alignedHighBoxKey t leaf h
    IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t ∧
      ∀ j : (box.1.val : Type _), leaf j.val = some (box.2 j) := by
  let box := alignedHighBoxKey t leaf h
  have hs : IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t := lastOrdinarySites_spec t _ h
  refine ⟨hs, ?_⟩
  intro j
  have hj := (Finset.mem_filter.mp (hs.1 j.property)).2
  change leaf j.val = some ((leaf j.val).getD (false,false))
  cases he : leaf j.val <;> simp_all

open Classical in
theorem alignedHighBox_partition_sum {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t,
        ∑ leaf ∈ (Finset.univ.filter fun leaf :
          {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card} =>
            alignedHighBoxKey t leaf.val leaf.property = box), value leaf.val := by
  classical
  exact (Finset.sum_fiberwise Finset.univ (fun leaf :
    {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card} =>
      alignedHighBoxKey t leaf.val leaf.property) (fun leaf => value leaf.val)).symm

/-- The stars admit any labels before the first anchor. All other
nonanchor positions are private. -/
def AlignedBoxExpansion {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool)) : Prop :=
  (∀ j : (box.1.val : Type _), leaf j.val = some (box.2 j)) ∧
    ∀ i, i ∉ box.1.val → (∃ j ∈ box.1.val, j ≤ i) → leaf i = none

theorem alignedHighBoxKey_eq_iff_expansion {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card)
    (box : AlignedHighBoxKey I t) :
    alignedHighBoxKey t leaf h = box ↔ AlignedBoxExpansion box leaf := by
  let actual := alignedHighBoxKey t leaf h
  have ⟨hactual, hlabels⟩ := alignedHighBoxKey_spec t leaf h
  constructor
  · intro he
    subst box
    refine ⟨hlabels, ?_⟩
    intro i hi ⟨j, hj, hji⟩
    cases hl : leaf i with
    | none => rfl
    | some b =>
      have hm : i ∈ ordinaryLeafSites leaf := by simp [ordinaryLeafSites, hl]
      exact ((hactual.2.2 i hm hi j hj).not_ge hji).elim
  · intro he
    have hbox : IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t := by
      refine ⟨?_, box.1.property, ?_⟩
      · intro j hj
        have hl := he.1 ⟨j,hj⟩
        simp [ordinaryLeafSites, hl]
      · intro i hi hn j hj
        by_contra hi'
        have hl := he.2 i hn ⟨j, hj, le_of_not_gt hi'⟩
        simp [ordinaryLeafSites, hl] at hi
    have hs : actual.1 = box.1 := Subtype.ext (lastOrdinarySites_unique hactual hbox)
    change (alignedHighBoxKey t leaf h).1 = box.1 at hs
    generalize alignedHighBoxKey t leaf h = key at hlabels hs ⊢
    rcases key with ⟨a, labelsA⟩
    rcases box with ⟨b, labelsB⟩
    change a = b at hs
    subst b
    congr 1
    funext j
    exact Option.some.inj ((hlabels j).symm.trans (he.1 j))

/-- The outer option represents a star; the inner option distinguishes
private and ordinary labels. -/
abbrev AlignedStarWord (I : Type*) := I → Option (Option (Bool × Bool))

def AlignedStarExpansion {I : Type*} (word : AlignedStarWord I)
    (leaf : I → Option (Bool × Bool)) : Prop :=
  ∀ i label, word i = some label → leaf i = label

def alignedBoxStarWord {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) : AlignedStarWord I :=
  fun i => if h : i ∈ box.1.val then some (some (box.2 ⟨i,h⟩))
    else if (box.1.val.filter (· ≤ i)).Nonempty then some none else none

theorem alignedBoxStarWord_expansion {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool)) :
    AlignedStarExpansion (alignedBoxStarWord box) leaf ↔ AlignedBoxExpansion box leaf := by
  constructor
  · intro h
    refine ⟨fun j => h j.val _ (by simp [alignedBoxStarWord, j.property]), ?_⟩
    intro i hi hj
    exact h i none (by simp [alignedBoxStarWord, hi, Finset.filter_nonempty_iff.mpr hj])
  · intro h i label hi
    by_cases hm : i ∈ box.1.val
    · have he : some (box.2 ⟨i,hm⟩) = label := by simpa [alignedBoxStarWord, hm] using hi
      exact (h.1 ⟨i,hm⟩).trans he
    · by_cases hb : (box.1.val.filter (· ≤ i)).Nonempty
      · have he : none = label := by simpa [alignedBoxStarWord, hm, hb] using hi
        exact (h.2 i hm (Finset.filter_nonempty_iff.mp hb)).trans he
      · simp [alignedBoxStarWord, hm, hb] at hi

open Classical in
noncomputable def alignedStarValue {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R) : R :=
  ∑ leaf ∈ Finset.univ.filter (AlignedStarExpansion word), value leaf

/-- Replacing a star partitions its value among the private label and the
four ordinary labels. This applies in particular to the last star. -/
theorem alignedStarValue_recurrence {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R)
    (i : I) (hi : word i = none) :
    alignedStarValue word value =
      alignedStarValue (Function.update word i (some none)) value +
        ∑ label : Bool × Bool, alignedStarValue (Function.update word i (some (some label))) value := by
  classical
  have hf (label : Option (Bool × Bool)) :
      ((Finset.univ.filter (AlignedStarExpansion word)).filter (fun leaf => leaf i = label)) =
      Finset.univ.filter (AlignedStarExpansion (Function.update word i (some label))) := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hlabel⟩ j l hj
      by_cases he : j = i
      · subst j
        simp at hj
        simpa [← hj] using hlabel
      · exact hw j l (by simpa [Function.update_of_ne he] using hj)
    · intro hw
      refine ⟨?_, hw i label (by simp)⟩
      intro j l hj
      by_cases he : j = i
      · subst j
        simp [hi] at hj
      · exact hw j l (by simpa [Function.update_of_ne he] using hj)
  unfold alignedStarValue
  rw [← Finset.sum_fiberwise (Finset.univ.filter (AlignedStarExpansion word)) (fun leaf => leaf i) value]
  simp_rw [hf]
  rw [Fintype.sum_option]

theorem alignedBoxExpansion_hasEnoughOrdinary {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool))
    (h : AlignedBoxExpansion box leaf) : t ≤ (ordinaryLeafSites leaf).card := by
  rw [← box.1.property]
  apply Finset.card_le_card
  intro i hi
  have hl := h.1 ⟨i,hi⟩
  simp [ordinaryLeafSites, hl]

open Classical in
theorem alignedHighBox_sum_values {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t, alignedStarValue (alignedBoxStarWord box) value := by
  rw [alignedHighBox_partition_sum]
  apply Finset.sum_congr rfl
  intro box _
  unfold alignedStarValue
  apply Finset.sum_bij (fun leaf _ => leaf.val)
  · intro leaf hleaf
    have he := (Finset.mem_filter.mp hleaf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (alignedBoxStarWord_expansion box _).mpr
        ((alignedHighBoxKey_eq_iff_expansion _ leaf.property box).mp he)⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro leaf hleaf
    have hbox := (alignedBoxStarWord_expansion box leaf).mp (Finset.mem_filter.mp hleaf).2
    have hhigh := alignedBoxExpansion_hasEnoughOrdinary box leaf hbox
    exact ⟨⟨leaf,hhigh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (alignedHighBoxKey_eq_iff_expansion leaf hhigh box).mpr hbox⟩, rfl⟩
  · intro leaf _
    rfl

open Classical in
/-- The threshold partitions the full contraction into the low leaf sum
and the high sum of box values. -/
theorem alignedLowHigh_split {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf, value leaf) =
      (∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < t), value leaf) +
        ∑ box : AlignedHighBoxKey I t, alignedStarValue (alignedBoxStarWord box) value := by
  rw [← alignedHighBox_sum_values]
  rw [← Finset.sum_subtype (p := fun leaf => t ≤ (ordinaryLeafSites leaf).card)
    (Finset.univ.filter (fun leaf => t ≤ (ordinaryLeafSites leaf).card)) (by simp) value]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun leaf => (ordinaryLeafSites leaf).card < t) value).symm.trans (by simp [not_lt])

/-- A base replaces every star by the private label. -/
def alignedStarBase {I : Type*} (word : AlignedStarWord I) (i : I) : Option (Bool × Bool) :=
  (word i).getD none

def alignedStarSites {I : Type*} [Fintype I] (word : AlignedStarWord I) : Finset I :=
  Finset.univ.filter fun i => word i = none

def AlignedStarsBeforePrivate {I : Type*} [LinearOrder I] (word : AlignedStarWord I) : Prop :=
  ∀ i j, word i = none → word j = some none → i < j

def alignedBasePrivateSites {I : Type*} [Fintype I] (base : I → Option (Bool × Bool)) :
    Finset I :=
  Finset.univ.filter fun i => base i = none

private theorem mem_alignedBasePrivateSites {I : Type*} [Fintype I]
    (base : I → Option (Bool × Bool)) (i : I) :
    i ∈ alignedBasePrivateSites base ↔ base i = none := by
  simp only [alignedBasePrivateSites, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_alignedStarSites {I : Type*} [Fintype I] (word : AlignedStarWord I) (i : I) :
    i ∈ alignedStarSites word ↔ word i = none := by
  simp only [alignedStarSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The stars form an initial segment of the private positions in the base. -/
theorem alignedStarSites_prefix {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (h : AlignedStarsBeforePrivate word) :
    IsLastOrdinarySites (I := Iᵒᵈ) (alignedBasePrivateSites (I := I) (alignedStarBase word))
      (alignedStarSites word) (alignedStarSites word).card := by
  refine ⟨?_, rfl, ?_⟩
  · intro i hi
    have hstar := (mem_alignedStarSites word i).mp hi
    exact (mem_alignedBasePrivateSites (alignedStarBase word) i).mpr
      (by unfold alignedStarBase; rw [hstar]; rfl)
  · intro i hi hnot j hj
    have hbase := (mem_alignedBasePrivateSites (alignedStarBase word) i).mp hi
    have hstar := (mem_alignedStarSites word j).mp hj
    have hn : word i ≠ none := fun he => hnot ((mem_alignedStarSites word i).mpr he)
    have hp : word i = some none := by
      cases hw : word i with
      | none => exact (hn hw).elim
      | some label => simpa [alignedStarBase, hw] using congrArg some hbase
    exact h j i hstar hp

theorem alignedStarBase_count_injective {I : Type*} [Fintype I] [LinearOrder I]
    {a b : AlignedStarWord I} (ha : AlignedStarsBeforePrivate a) (hb : AlignedStarsBeforePrivate b)
    (hbase : alignedStarBase a = alignedStarBase b)
    (hcount : (alignedStarSites a).card = (alignedStarSites b).card) : a = b := by
  have hprefix := alignedStarSites_prefix b hb
  rw [← hbase, ← hcount] at hprefix
  have hsites : alignedStarSites a = alignedStarSites b :=
    lastOrdinarySites_unique (I := Iᵒᵈ) (alignedStarSites_prefix a ha) hprefix
  funext i
  have hmem : a i = none ↔ b i = none := by
    rw [← mem_alignedStarSites a i, ← mem_alignedStarSites b i, hsites]
  have hl := congrFun hbase i
  cases ha' : a i <;> cases hb' : b i <;> simp_all [alignedStarBase]


theorem alignedBoxStarWord_ordered {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    AlignedStarsBeforePrivate (alignedBoxStarWord box) := by
  intro i j hi hj
  have h_before : ∀ a ∈ box.1.val, i < a := by
    intro a ha
    by_contra h
    have he : (box.1.val.filter (· ≤ i)).Nonempty :=
      Finset.filter_nonempty_iff.mpr ⟨a, ha, le_of_not_gt h⟩
    by_cases hm : i ∈ box.1.val <;> simp [alignedBoxStarWord, hm, he] at hi
  have h_after : ∃ a ∈ box.1.val, a ≤ j := by
    by_contra h
    have hn : ¬(box.1.val.filter (· ≤ j)).Nonempty := fun h' => h (Finset.filter_nonempty_iff.mp h')
    by_cases hm : j ∈ box.1.val <;> simp [alignedBoxStarWord, hm, hn] at hj
  obtain ⟨a, ha, haj⟩ := h_after
  exact (h_before a ha).trans_le haj

/-- Updating a star removes exactly one element from the star set. -/
theorem alignedStarSites_update {I : Type*} [Fintype I] [DecidableEq I]
    (word : AlignedStarWord I) (i : I) (label : Option (Bool × Bool)) :
    alignedStarSites (Function.update word i (some label)) = (alignedStarSites word).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_alignedStarSites]
  · simp [mem_alignedStarSites, h, Function.update_of_ne]

theorem alignedLastStar_child_ordered {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (hw : AlignedStarsBeforePrivate word)
    (hs : (alignedStarSites word).Nonempty) (label : Option (Bool × Bool)) :
    let i := (alignedStarSites word).max' hs
    AlignedStarsBeforePrivate (Function.update word i (some label)) := by
  let i := (alignedStarSites word).max' hs
  change AlignedStarsBeforePrivate (Function.update word i (some label))
  intro a b ha hb
  have hne : a ≠ i := by
    intro h
    subst a
    simp at ha
  have ha' : word a = none := by simpa [Function.update_of_ne hne] using ha
  by_cases he : b = i
  · subst b
    exact lt_of_le_of_ne (Finset.le_max' _ _ ((mem_alignedStarSites word a).mpr ha')) hne
  · exact hw a b ha' (by simpa [Function.update_of_ne he] using hb)

theorem alignedLastStar_child_decreases {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (hs : (alignedStarSites word).Nonempty) (label : Option (Bool × Bool)) :
    let i := (alignedStarSites word).max' hs
    (alignedStarSites (Function.update word i (some label))).card + 1 = (alignedStarSites word).card := by
  dsimp only
  rw [alignedStarSites_update, Finset.card_erase_add_one (Finset.max'_mem _ _)]

/-- Updating any star cannot increase the number of private-or-star
positions in any group of sites. -/
theorem alignedStarChild_privateCap {I : Type*} [Fintype I] [DecidableEq I]
    (word : AlignedStarWord I) (sites : Finset I) (i : I) (hi : word i = none)
    (label : Option (Bool × Bool)) :
    (sites.filter (fun j => alignedStarBase (Function.update word i (some label)) j = none)).card ≤
      (sites.filter (fun j => alignedStarBase word j = none)).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  by_cases he : j = i
  · subst j
    simp [alignedStarBase, hi]
  · simpa [alignedStarBase, Function.update_of_ne he] using hp

theorem alignedStarValue_base {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R)
    (h : (alignedStarSites word).card = 0) :
    alignedStarValue word value = value (alignedStarBase word) := by
  classical
  have hn (i : I) : word i ≠ none := by
    intro he
    have hm := (mem_alignedStarSites word i).mpr he
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty _ hm
  have he : Finset.univ.filter (AlignedStarExpansion word) = {alignedStarBase word} := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      funext i
      cases hi : word i with
      | none => exact (hn i hi).elim
      | some label => simpa [alignedStarBase, hi] using hl i label hi
    · rintro rfl i label hi
      simp [alignedStarBase, hi]
  unfold alignedStarValue
  rw [he, Finset.sum_singleton]

theorem alignedVector_get_ofFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

/-- Evaluate indexed star states with a materialized vector per layer.
The address function identifies every child reached by the recurrence. -/
def alignedStarTable {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (state : Fin S → AlignedStarWord I) (addr : AlignedStarWord I → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) : ℕ → Vector R S
  | 0 => Vector.ofFn fun j => if (alignedStarSites (state j)).card = 0
      then baseValue (alignedStarBase (state j)) else 0
  | n+1 =>
    let prev := alignedStarTable state addr baseValue n
    Vector.ofFn fun j =>
      let word := state j
      if hs : (alignedStarSites word).Nonempty then
        if (alignedStarSites word).card = n+1 then
          let i := (alignedStarSites word).max' hs
          ∑ label : Option (Bool × Bool), prev.get (addr (Function.update word i (some label)))
        else prev.get j
      else prev.get j


/-- Reconstruct a state by starring the first requested number of private
sites of its base. Excess counts are capped by the number of private sites. -/
def alignedStarRestore {I : Type*} [Fintype I] [LinearOrder I]
    (base : I → Option (Bool × Bool)) (count : ℕ) : AlignedStarWord I :=
  let privateSites := alignedBasePrivateSites base
  let stars : Finset I := lastOrdinarySites (I := Iᵒᵈ) (min count privateSites.card) privateSites
  fun i => if i ∈ stars then none else some (base i)

theorem alignedStarRestore_spec {I : Type*} [Fintype I] [LinearOrder I]
    (base : I → Option (Bool × Bool)) (count : ℕ) :
    let word := alignedStarRestore base count
    AlignedStarsBeforePrivate word ∧ alignedStarBase word = base ∧
      (alignedStarSites word).card = min count (alignedBasePrivateSites base).card := by
  let privateSites := alignedBasePrivateSites base
  let stars : Finset I := lastOrdinarySites (I := Iᵒᵈ) (min count privateSites.card) privateSites
  let word := alignedStarRestore base count
  have ⟨hsub, hcard, horder⟩ := lastOrdinarySites_spec (I := Iᵒᵈ)
    (min count privateSites.card) privateSites (min_le_right _ _)
  have hm (i : I) : word i = none ↔ i ∈ stars := by
    change (if i ∈ stars then none else some (base i)) = none ↔ _
    by_cases h : i ∈ stars <;> simp [h]
  have hst : alignedStarSites word = stars :=
    Finset.ext fun i => (mem_alignedStarSites word i).trans (hm i)
  refine ⟨?_, ?_, hst ▸ hcard⟩
  · intro i j hi hj
    change word j = some none at hj
    have hjn : j ∉ stars := by
      intro hs
      rw [(hm j).mpr hs] at hj
      contradiction
    have hbase : base j = none := by
      change (if j ∈ stars then none else some (base j)) = some none at hj
      simpa [hjn] using hj
    exact horder j ((mem_alignedBasePrivateSites base j).mpr hbase) hjn i ((hm i).mp hi)
  · funext i
    change (if i ∈ stars then none else some (base i)).getD none = base i
    by_cases hi : i ∈ stars
    · rw [if_pos hi]
      exact ((mem_alignedBasePrivateSites base i).mp (hsub hi)).symm
    · simp [hi]

theorem alignedStarRestore_roundTrip {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (h : AlignedStarsBeforePrivate word) :
    alignedStarRestore (alignedStarBase word) (alignedStarSites word).card = word := by
  have hw := alignedStarSites_prefix word h
  have ⟨ho, hb, hc⟩ := alignedStarRestore_spec (alignedStarBase word) (alignedStarSites word).card
  have hle : (alignedStarSites word).card ≤ (alignedBasePrivateSites (alignedStarBase word)).card :=
    Finset.card_le_card hw.1
  exact alignedStarBase_count_injective ho h hb (hc.trans (min_eq_left hle))


/-- Decode a slot in the rectangular array of base indices and star counts. -/
def alignedStarSlotState {I : Type*} [Fintype I] [LinearOrder I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (j : Fin (S * (Fintype.card I + 1))) : AlignedStarWord I :=
  let slot := finProdFinEquiv.symm j
  alignedStarRestore (bases slot.1) slot.2.val

/-- Address a word by its base index and the number of starred sites. -/
def alignedStarSlotAddr {I : Type*} [Fintype I] {S : ℕ}
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (word : AlignedStarWord I) : Fin (S * (Fintype.card I + 1)) :=
  finProdFinEquiv (lookup (alignedStarBase word),
    ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)



/-- A base is admitted when each prescribed set of sites meets its private-site cap. -/
def AlignedBaseWithinCaps {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (base : I → Option (Bool × Bool)) : Prop :=
  ∀ group, ((sites group).filter (fun i => base i = none)).card ≤ cap group



/-- The private mask determines admissibility, and the ordinary sites carry
one of four labels each. -/
def alignedCappedBaseKeyEquiv {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Σ mask : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group},
        {i : I // i ∉ mask.val} → Bool × Bool where
  toFun base :=
    ⟨⟨alignedBasePrivateSites base.val, by
        intro group
        simpa only [mem_alignedBasePrivateSites] using base.property group⟩,
      fun i => (base.val i.val).getD (false, false)⟩
  invFun key :=
    ⟨fun i => if hi : i ∈ key.1.val then none else some (key.2 ⟨i, hi⟩), by
      intro group
      convert key.1.property group using 2
      ext i
      by_cases hi : i ∈ key.1.val <;> simp [hi]⟩
  left_inv base := by
    apply Subtype.ext
    funext i
    cases hi : base.val i <;> simp [mem_alignedBasePrivateSites, hi]
  right_inv key := by
    have hm : alignedBasePrivateSites
        (fun i => if hi : i ∈ key.1.val then none else some (key.2 ⟨i, hi⟩)) = key.1.val := by
      ext i
      rw [mem_alignedBasePrivateSites]
      by_cases hi : i ∈ key.1.val <;> simp [hi]
    apply Sigma.ext (Subtype.ext hm)
    have hval (a b : Finset I) (hab : a = b)
        (i : {i : I // i ∉ a}) (j : {i : I // i ∉ b}) (h : HEq i j) :
        i.val = j.val := by
      subst b
      exact congrArg Subtype.val (eq_of_heq h)
    apply Function.hfunext
    · exact congrArg (fun mask : Finset I => {i : I // i ∉ mask}) hm
    · intro i j hij
      have he := hval _ _ hm i j hij
      have hn : i.val ∉ key.1.val := fun h => j.property (he ▸ h)
      simpa only [dif_neg hn, Option.getD_some, heq_eq_eq] using
        congrArg key.2 (Subtype.ext he : (⟨i.val, hn⟩ : {i : I // i ∉ key.1.val}) = j)


/-- Put the labels of each admissible private mask in one consecutive block.
The mask order and the order of labels within each block are supplied by
their respective rankings. -/
def alignedCappedBaseBlockRank {I G : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M)
    (labels : ∀ j : Fin M,
      ({i : I // i ∉ (masks.symm j).val} → Bool × Bool) ≃
        Fin (4 ^ (Fintype.card I - (masks.symm j).val.card))) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  (alignedCappedBaseKeyEquiv sites cap).trans <|
    (Equiv.sigmaCongrLeft' masks).trans <|
      (Equiv.sigmaCongrRight labels).trans finSigmaFinEquiv

/-- Positional ranking of words on an ordered list of sites. -/
def alignedWordRank {A : Type*} {q : ℕ} (digit : A ≃ Fin q) :
    (n : ℕ) → (Fin n → A) ≃ Fin (q ^ n)
  | 0 => (Equiv.ofUnique (Fin 0 → A) (Fin 1)).trans (finCongr (by simp))
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm.trans <|
      (Equiv.prodComm _ _).trans <|
        ((alignedWordRank digit n).prodCongr digit).trans <|
          finProdFinEquiv.trans (finCongr (Nat.pow_succ q n).symm)

/-- Base-four ranking of ordinary labels on an ordered list of sites. -/
def alignedLabelRank (n : ℕ) : (Fin n → Bool × Bool) ≃ Fin (4 ^ n) :=
  alignedWordRank ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv) n

/-- Rank capped bases from a ranked mask family and an ordering of the
ordinary sites of each mask. Label ranks use base four. -/
def alignedCappedBaseRank {I G : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M)
    (ordinary : ∀ j : Fin M, {i : I // i ∉ (masks.symm j).val} ≃
      Fin (Fintype.card I - (masks.symm j).val.card)) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  alignedCappedBaseBlockRank sites cap masks fun j =>
    (Equiv.arrowCongr (ordinary j) (Equiv.refl _)).trans (alignedLabelRank _)

/-- Number the ordinary sites of a private mask in their ambient order. -/
def alignedOrdinarySiteRank {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) :
    {i : I // i ∉ mask} ≃ Fin (Fintype.card I - mask.card) :=
  (Equiv.subtypeEquivRight (fun i => (Finset.mem_compl : i ∈ maskᶜ ↔ i ∉ mask).symm)).trans
    ((maskᶜ).orderIsoOfFin (Finset.card_compl mask)).symm.toEquiv

/-- Rank the labels in the ambient order of the sites, leaving only the mask
ranking as input. -/
def alignedOrderedCappedBaseRank {I G : Type*} [Fintype I] [LinearOrder I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  alignedCappedBaseRank sites cap masks fun j => alignedOrdinarySiteRank (masks.symm j).val

/-- Mask codes are the binary membership words in ambient site order. -/
def alignedMaskCode {I : Type*} [Fintype I] [LinearOrder I] :
    Finset I ≃ Fin (2 ^ Fintype.card I) :=
  let membership : Finset I ≃ (I → Bool) :=
    { toFun := fun mask i => decide (i ∈ mask)
      invFun := fun bits => Finset.univ.filter (fun i => bits i = true)
      left_inv := by intro mask; ext i; simp
      right_inv := by intro bits; funext i; cases h : bits i <;> simp [h] }
  let ordered : I ≃ Fin (Fintype.card I) :=
    (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (Finset.univ : Finset I))
      (fun _ => Finset.mem_univ _)).symm.trans
      ((Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv)
  membership.trans <|
    (Equiv.arrowCongr ordered (Equiv.refl Bool)).trans
      (alignedWordRank finTwoEquiv.symm _)

/-- The valid binary mask codes, in the order used to assign base blocks. -/
def alignedCappedMaskCodes {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    Finset (Fin (2 ^ Fintype.card I)) :=
  Finset.univ.filter fun code =>
    ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group

def alignedCappedMaskRank {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
      Fin (alignedCappedMaskCodes sites cap).card :=
  (alignedMaskCode.subtypeEquiv (by
    intro mask
    simp [alignedCappedMaskCodes])).trans
    (((alignedCappedMaskCodes sites cap).orderIsoOfFin rfl).symm.toEquiv)

/-- The number of bases owned by a code. Rejected codes own an empty block. -/
def alignedMaskBlockSize {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (code : Fin (2 ^ Fintype.card I)) : ℕ :=
  let mask := alignedMaskCode.symm code
  if ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group then
    4 ^ (Fintype.card I - mask.card)
  else 0

/-- Scan the block sizes once and store the offsets for indexed access. -/
def alignedBlockOffsets {m : ℕ} (size : Fin m → ℕ) : Vector ℕ (m + 1) :=
  ⟨((List.ofFn size).scanl (· + ·) 0).toArray, by simp⟩

@[simp] theorem alignedBlockOffsets_zero {m : ℕ} (size : Fin m → ℕ) :
    (alignedBlockOffsets size).get 0 = 0 := by
  change ((List.ofFn size).scanl (· + ·) 0)[0]'(by simp) = 0
  exact List.getElem_scanl_zero

theorem alignedBlockOffsets_succ {m : ℕ} (size : Fin m → ℕ) (i : Fin m) :
    (alignedBlockOffsets size).get i.succ =
      (alignedBlockOffsets size).get i.castSucc + size i := by
  change ((List.ofFn size).scanl (· + ·) 0)[i.val + 1]'(by simp) =
    ((List.ofFn size).scanl (· + ·) 0)[i.val]'(by simp) + size i
  simpa using
    (List.getElem_succ_scanl (f := (· + ·)) (b := 0) (l := List.ofFn size)
      (i := i.val) (by simp))

theorem alignedBlockOffsets_eq_sum {m : ℕ} (size : Fin m → ℕ) (i : Fin (m + 1)) :
    (alignedBlockOffsets size).get i =
      ∑ j : Fin i.val, size (Fin.castLE (Nat.le_of_lt_succ i.isLt) j) := by
  induction i using Fin.induction with
  | zero =>
    rw [alignedBlockOffsets_zero]
    change 0 = ∑ j : Fin 0, size (Fin.castLE (Nat.zero_le m) j)
    simp
  | succ i ih =>
    rw [alignedBlockOffsets_succ, ih]
    change _ = ∑ j : Fin (i.val + 1), size (Fin.castLE _ j)
    rw [Fin.sum_univ_castSucc]
    rfl

theorem alignedBlockOffsets_address {m : ℕ} {size : Fin m → ℕ}
    (slot : Σ i : Fin m, Fin (size i)) :
    (finSigmaFinEquiv slot).val =
      (alignedBlockOffsets size).get slot.1.castSucc + slot.2.val := by
  rw [finSigmaFinEquiv_apply, alignedBlockOffsets_eq_sum]
  rfl

/-- Scanning every binary mask uses at most as many entries as the base
blocks themselves, since the empty private mask contributes all ordinary words. -/
theorem alignedMaskScan_le_blocks {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    2 ^ Fintype.card I ≤ ∑ code, alignedMaskBlockSize sites cap code := by
  let emptyCode := alignedMaskCode (∅ : Finset I)
  have hsize : alignedMaskBlockSize sites cap emptyCode = 4 ^ Fintype.card I := by
    simp [alignedMaskBlockSize, emptyCode]
  calc
    _ ≤ 4 ^ Fintype.card I := Nat.pow_le_pow_left (by decide) _
    _ = alignedMaskBlockSize sites cap emptyCode := hsize.symm
    _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ emptyCode)

/-- Represent a capped base as a binary mask code and a position within its
block. An invalid mask has an empty block, so decoding always gives a valid base. -/
def alignedCappedBaseOffsetKey {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Σ code : Fin (2 ^ Fintype.card I), Fin (alignedMaskBlockSize sites cap code) :=
  let valid := fun code : Fin (2 ^ Fintype.card I) =>
    ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group
  let maskEquiv :
      {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
        Subtype valid :=
    alignedMaskCode.subtypeEquiv (by intro mask; simp)
  (alignedCappedBaseKeyEquiv sites cap).trans <|
    (Equiv.sigmaCongrLeft' maskEquiv).trans <|
      (Equiv.sigmaCongrRight fun code : Subtype valid =>
        ((Equiv.arrowCongr (alignedOrdinarySiteRank (alignedMaskCode.symm code.val))
          (Equiv.refl _)).trans (alignedLabelRank _)).trans
          (finCongr (m := alignedMaskBlockSize sites cap code.val) (by
            exact (if_pos code.property).symm))).trans <|
        Equiv.sigmaSubtypeEquivOfSubset (fun code => Fin (alignedMaskBlockSize sites cap code))
          valid (by
          intro code pos
          by_contra h
          have hsize : alignedMaskBlockSize sites cap code = 0 := by
            exact if_neg h
          exact (Fin.cast hsize pos).elim0)

/-- Forward dense addressing using a cached offset array. -/
def alignedBlockAddress {m : ℕ} (offsets : Vector ℕ (m + 1)) {size : Fin m → ℕ}
    (slot : Σ i : Fin m, Fin (size i))
    (h : offsets = alignedBlockOffsets size) : Fin (∑ i, size i) :=
  ⟨offsets.get slot.1.castSucc + slot.2.val, by
    rw [h, ← alignedBlockOffsets_address slot]
    exact (finSigmaFinEquiv slot).isLt⟩

theorem alignedBlockAddress_roundTrip {m : ℕ} {size : Fin m → ℕ}
    (offsets : Vector ℕ (m + 1)) (h : offsets = alignedBlockOffsets size)
    (slot : Σ i : Fin m, Fin (size i)) :
    finSigmaFinEquiv.symm (alignedBlockAddress offsets slot h) = slot := by
  have he : alignedBlockAddress offsets slot h = finSigmaFinEquiv slot :=
    Fin.ext (h.symm ▸ (alignedBlockOffsets_address slot).symm)
  rw [he, Equiv.symm_apply_apply]

private theorem alignedBlockProbe_step {width subwidth reads : ℕ}
    (hwide : 1 < width) (hhalf : subwidth ≤ (width + 1) / 2)
    (hreads : ∀ bits : ℕ, subwidth ≤ 2 ^ bits → reads ≤ bits) :
    ∀ bits : ℕ, width ≤ 2 ^ bits → reads + 1 ≤ bits := by
  intro bits hb
  cases bits with
  | zero => simp at hb; omega
  | succ bits =>
    rw [Nat.pow_succ] at hb
    have hs : subwidth ≤ 2 ^ bits := by omega
    exact Nat.succ_le_succ (hreads bits hs)

/-- Binary search for the half-open offset interval containing an address,
with the number of midpoint reads. On equality the search goes right. -/
def alignedFindBlockCounted {m : ℕ} (offsets : Vector ℕ (m + 1)) (address : ℕ)
    (lo hi : Fin (m + 1)) (hlo : offsets.get lo ≤ address)
    (hhi : address < offsets.get hi) (horder : lo.val < hi.val) :
    {result : Fin m × ℕ // (offsets.get result.1.castSucc ≤ address ∧
      address < offsets.get result.1.succ) ∧
      ∀ bits : ℕ, hi.val - lo.val ≤ 2 ^ bits → result.2 ≤ bits} :=
  if hadj : lo.val + 1 = hi.val then
    let code : Fin m := ⟨lo.val, by omega⟩
    have he : code.succ = hi := Fin.ext hadj
    ⟨(code, 0), ⟨hlo, he ▸ hhi⟩, fun _ _ => Nat.zero_le _⟩
  else
    let mid : Fin (m + 1) := ⟨(lo.val + hi.val) / 2, by omega⟩
    if hm : offsets.get mid ≤ address then
      let found := alignedFindBlockCounted offsets address mid hi hm hhi (by dsimp [mid]; omega)
      ⟨(found.val.1, found.val.2 + 1), found.property.1,
        alignedBlockProbe_step (by omega) (by dsimp [mid]; omega) found.property.2⟩
    else
      let found := alignedFindBlockCounted offsets address lo mid hlo
        (Nat.lt_of_not_ge hm) (by dsimp [mid]; omega)
      ⟨(found.val.1, found.val.2 + 1), found.property.1,
        alignedBlockProbe_step (by omega) (by dsimp [mid]; omega) found.property.2⟩
termination_by hi.val - lo.val
decreasing_by all_goals omega


def alignedFindBlock {m : ℕ} (offsets : Vector ℕ (m + 1)) (address : ℕ)
    (lo hi : Fin (m + 1)) (hlo : offsets.get lo ≤ address)
    (hhi : address < offsets.get hi) (horder : lo.val < hi.val) :
    {code : Fin m // offsets.get code.castSucc ≤ address ∧ address < offsets.get code.succ} :=
  let found := alignedFindBlockCounted offsets address lo hi hlo hhi horder
  ⟨found.val.1, found.property.1⟩

theorem alignedBlockOffsets_last {m : ℕ} (size : Fin m → ℕ) :
    (alignedBlockOffsets size).get (Fin.last m) = ∑ i, size i := by
  rw [alignedBlockOffsets_eq_sum]
  rfl

def alignedBlockDecode {m : ℕ} {size : Fin m → ℕ} (offsets : Vector ℕ (m + 1))
    (h : offsets = alignedBlockOffsets size) (address : Fin (∑ i, size i)) :
    Σ i : Fin m, Fin (size i) :=
  have hlo : offsets.get 0 ≤ address.val := by rw [h, alignedBlockOffsets_zero]; omega
  have hhi : address.val < offsets.get (Fin.last m) := by
    rw [h, alignedBlockOffsets_last]
    exact address.isLt
  have hm : 0 < m := by
    by_contra hn
    have he : (0 : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
    rw [he] at hlo
    omega
  let code := alignedFindBlock offsets address.val 0 (Fin.last m) hlo hhi hm
  ⟨code.val, ⟨address.val - offsets.get code.val.castSucc, by
    have he : offsets.get code.val.succ = offsets.get code.val.castSucc + size code.val := by
      exact congrArg (fun v : Vector ℕ (m + 1) => v.get code.val.succ) h |>.trans
        ((alignedBlockOffsets_succ size code.val).trans
          (congrArg (fun v : Vector ℕ (m + 1) => v.get code.val.castSucc + size code.val) h).symm)
    have hl := code.property.1
    have hh := code.property.2
    omega⟩⟩

theorem alignedBlockDecode_eq {m : ℕ} {size : Fin m → ℕ} (offsets : Vector ℕ (m + 1))
    (h : offsets = alignedBlockOffsets size) (address : Fin (∑ i, size i)) :
    alignedBlockDecode offsets h address = finSigmaFinEquiv.symm address := by
  apply finSigmaFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [alignedBlockOffsets_address, ← h]
  unfold alignedBlockDecode
  dsimp only
  exact Nat.add_sub_of_le (alignedFindBlock _ _ _ _ _ _ _).property.1

/-- Rank capped bases through the cached mask offsets and decode through the
same dense block partition. -/
def alignedCappedBaseOffsetRank {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (offsets : Vector ℕ (2 ^ Fintype.card I + 1))
    (h : offsets = alignedBlockOffsets (alignedMaskBlockSize sites cap)) :
    {base // AlignedBaseWithinCaps sites cap base} ≃ Fin (∑ code, alignedMaskBlockSize sites cap code) :=
  let slots := alignedCappedBaseOffsetKey sites cap
  let dense : (Σ code, Fin (alignedMaskBlockSize sites cap code)) ≃
      Fin (∑ code, alignedMaskBlockSize sites cap code) :=
    { toFun := fun slot => alignedBlockAddress offsets slot h
      invFun := alignedBlockDecode offsets h
      left_inv := by
        intro slot
        rw [alignedBlockDecode_eq]
        exact alignedBlockAddress_roundTrip offsets h slot
      right_inv := by
        intro address
        rw [alignedBlockDecode_eq]
        apply finSigmaFinEquiv.symm.injective
        exact alignedBlockAddress_roundTrip offsets h (finSigmaFinEquiv.symm address) }
  slots.trans dense



theorem alignedBlockOffsets_le_total {m : ℕ} (size : Fin m → ℕ) (i : Fin (m + 1)) :
    (alignedBlockOffsets size).get i ≤ ∑ code, size code := by
  have hm : Monotone (alignedBlockOffsets size).get := Fin.monotone_iff_le_succ.mpr (by
    intro code
    rw [alignedBlockOffsets_succ]
    exact Nat.le_add_right _ _)
  rw [← alignedBlockOffsets_last]
  exact hm (Fin.le_last i)



/-- A layer contains one slot per base. When a count exceeds the private
site count, the state is unchanged and its value is read from the previous layer. -/
def alignedStarBaseLayerStep {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (n : ℕ) (prev : Vector R S) : Vector R S :=
    Vector.ofFn fun j =>
      if hn : n + 1 ≤ (alignedBasePrivateSites (bases j)).card then
        let word := alignedStarRestore (bases j) (n+1)
        have hs : (alignedStarSites word).Nonempty := Finset.card_pos.mp (by
          rw [(alignedStarRestore_spec (bases j) (n+1)).2.2, min_eq_left hn]
          omega)
        let i := (alignedStarSites word).max' hs
        ∑ label : Option (Bool × Bool),
          prev.get (lookup (alignedStarBase (Function.update word i (some label))))
      else prev.get j

def alignedStarBaseLayer {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) : ℕ → Vector R S
  | 0 => Vector.ofFn fun j => baseValue (bases j)
  | n+1 => alignedStarBaseLayerStep bases lookup n (alignedStarBaseLayer bases lookup baseValue n)

theorem alignedStarBaseLayer_correct {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (hlookup : ∀ j n (hs : (alignedStarSites (alignedStarRestore (bases j) (n+1))).Nonempty)
      (label : Option (Bool × Bool)),
      let word := alignedStarRestore (bases j) (n+1)
      let child := Function.update word ((alignedStarSites word).max' hs) (some label)
      bases (lookup (alignedStarBase child)) = alignedStarBase child)
    (n : ℕ) (j : Fin S) :
    (alignedStarBaseLayer bases lookup baseValue n).get j =
      alignedStarValue (alignedStarRestore (bases j) n) baseValue := by
  induction n generalizing j with
  | zero =>
    rw [alignedStarBaseLayer, alignedVector_get_ofFn,
      alignedStarValue_base _ _ (by simp [(alignedStarRestore_spec (bases j) 0).2.2]),
      (alignedStarRestore_spec (bases j) 0).2.1]
  | succ n ih =>
    rw [alignedStarBaseLayer, alignedStarBaseLayerStep, alignedVector_get_ofFn]
    dsimp only
    split
    · rename_i hn
      let word := alignedStarRestore (bases j) (n+1)
      have hw := alignedStarRestore_spec (bases j) (n+1)
      have hr : (alignedStarSites word).card = n+1 := hw.2.2.trans (min_eq_left hn)
      have hs : (alignedStarSites word).Nonempty := Finset.card_pos.mp (by omega)
      let i := (alignedStarSites word).max' hs
      have hi := (mem_alignedStarSites word i).mp (Finset.max'_mem _ _)
      rw [alignedStarValue_recurrence _ _ i hi, ← Fintype.sum_option
        (fun label => alignedStarValue (Function.update word i (some label)) baseValue)]
      apply Finset.sum_congr rfl
      intro label _
      let child := Function.update word i (some label)
      have hc : (alignedStarSites child).card = n := by
        have hd := alignedLastStar_child_decreases word hs label
        dsimp only at hd
        change (alignedStarSites child).card + 1 = _ at hd
        omega
      have he : alignedStarRestore (bases (lookup (alignedStarBase child))) n = child := by
        have hb : bases (lookup (alignedStarBase child)) = alignedStarBase child :=
          hlookup j n hs label
        exact (congrArg (fun base => alignedStarRestore base n) hb).trans <|
          (congrArg (alignedStarRestore (alignedStarBase child)) hc.symm).trans <|
            alignedStarRestore_roundTrip child (alignedLastStar_child_ordered word hw.1 hs label)
      exact (ih _).trans (congrArg (fun w => alignedStarValue w baseValue) he)
    · rename_i hn
      rw [ih]
      congr 1
      apply alignedStarBase_count_injective
        (alignedStarRestore_spec (bases j) n).1 (alignedStarRestore_spec (bases j) (n+1)).1
      · rw [(alignedStarRestore_spec (bases j) n).2.1, (alignedStarRestore_spec (bases j) (n+1)).2.1]
      · rw [(alignedStarRestore_spec (bases j) n).2.2, (alignedStarRestore_spec (bases j) (n+1)).2.2]
        omega

theorem alignedStarBaseLayer_correct_of_caps
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, AlignedBaseWithinCaps sites cap (bases k))
    (hlookup : ∀ base, AlignedBaseWithinCaps sites cap base → bases (lookup base) = base)
    (baseValue : (I → Option (Bool × Bool)) → R) (n : ℕ) (j : Fin S) :
    (alignedStarBaseLayer bases lookup baseValue n).get j =
      alignedStarValue (alignedStarRestore (bases j) n) baseValue := by
  apply alignedStarBaseLayer_correct
  intro k level hs label
  let word := alignedStarRestore (bases k) (level+1)
  let i := (alignedStarSites word).max' hs
  have hi : word i = none := (mem_alignedStarSites word i).mp (Finset.max'_mem _ _)
  have hbase : alignedStarBase word = bases k := (alignedStarRestore_spec _ _).2.1
  apply hlookup
  intro group
  exact (alignedStarChild_privateCap word (sites group) i hi label).trans
    (by rw [hbase]; exact hbases _ group)

/-- Materialize each layer once and keep it available by its star count. -/
def alignedStarBaseLayers {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) :
    (n : ℕ) → Vector (Vector R S) (n + 1)
  | 0 => Vector.singleton (alignedStarBaseLayer bases lookup baseValue 0)
  | n+1 =>
    let layers := alignedStarBaseLayers bases lookup baseValue n
    let prev := layers.get (Fin.last n)
    layers.push (alignedStarBaseLayerStep bases lookup n prev)

theorem alignedStarBaseLayers_get {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (n : ℕ) (k : Fin (n + 1)) :
    (alignedStarBaseLayers bases lookup baseValue n).get k =
      alignedStarBaseLayer bases lookup baseValue k.val := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by simp)
    subst k
    rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [alignedStarBaseLayers]
      change ((alignedStarBaseLayers bases lookup baseValue n).push _)[n + 1] = _
      rw [Vector.getElem_push_eq, ih]
      rfl
    · rw [alignedStarBaseLayers]
      change ((alignedStarBaseLayers bases lookup baseValue n).push _)[j.val] = _
      rw [Vector.getElem_push_lt j.isLt]
      exact ih j

/-- Query a saved layer by the actual number of stars, then by the base index. -/
theorem alignedStarBaseLayers_query {I G R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, AlignedBaseWithinCaps sites cap (bases k))
    (hlookup : ∀ base, AlignedBaseWithinCaps sites cap base → bases (lookup base) = base)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (word : AlignedStarWord I) (hordered : AlignedStarsBeforePrivate word)
    (hcaps : AlignedBaseWithinCaps sites cap (alignedStarBase word)) :
    let layer : Fin (Fintype.card I + 1) :=
      ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    ((alignedStarBaseLayers bases lookup baseValue (Fintype.card I)).get layer).get
      (lookup (alignedStarBase word)) = alignedStarValue word baseValue := by
  dsimp only
  rw [alignedStarBaseLayers_get,
    alignedStarBaseLayer_correct_of_caps sites cap bases lookup hbases hlookup,
    hlookup _ hcaps, alignedStarRestore_roundTrip word hordered]



/-- The base of a high box has ordinary labels exactly on the anchors.
Every other site is initially private or starred. -/
theorem alignedBoxStarBase_ordinarySites {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    ordinaryLeafSites (alignedStarBase (alignedBoxStarWord box)) = box.1.val := by
  ext i
  simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ box.1.val
  · simp [alignedStarBase, alignedBoxStarWord, hi]
  · by_cases hbefore : (box.1.val.filter (· ≤ i)).Nonempty <;>
      simp [alignedStarBase, alignedBoxStarWord, hi, hbefore]

theorem alignedBoxStarBase_privateCard {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    (alignedBasePrivateSites (alignedStarBase (alignedBoxStarWord box))).card = Fintype.card I - t := by
  have he : alignedBasePrivateSites (alignedStarBase (alignedBoxStarWord box)) = box.1.valᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl, ← alignedBoxStarBase_ordinarySites box]
    cases h : alignedStarBase (alignedBoxStarWord box) i <;> simp [ordinaryLeafSites, h]
  rw [he, Finset.card_compl, box.1.property]

/-- All high boxes can query the saved table for the global private-site
cap induced by the threshold. -/
theorem alignedHighBox_sum_savedLayers {I R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] (t : ℕ) (value : (I → Option (Bool × Bool)) → R)
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, (alignedBasePrivateSites (bases k)).card ≤ Fintype.card I - t)
    (hlookup : ∀ base, (alignedBasePrivateSites base).card ≤ Fintype.card I - t →
      bases (lookup base) = base) :
    let layers := alignedStarBaseLayers bases lookup value (Fintype.card I)
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t,
        let word := alignedBoxStarWord box
        let layer : Fin (Fintype.card I + 1) :=
          ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
        (layers.get layer).get (lookup (alignedStarBase word)) := by
  dsimp only
  rw [alignedHighBox_sum_values]
  apply Finset.sum_congr rfl
  intro box _
  exact (alignedStarBaseLayers_query
    (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => Fintype.card I - t)
    bases lookup (fun k _ => hbases k) (fun base h => hlookup base (h ()))
    value (alignedBoxStarWord box) (alignedBoxStarWord_ordered box)
    (fun _ => (alignedBoxStarBase_privateCard box).le)).symm

/-- Evaluate the high part with the global private cap, using the same
cached base ranking during table construction and all box queries. -/
def alignedHighSavedSum {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) : R :=
  let sites := fun _ : Unit => (Finset.univ : Finset I)
  let cap := fun _ : Unit => Fintype.card I - t
  let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
  let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
  let bases := fun j => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
    ⟨fun _ => some (false, false), by intro group; simp [sites]⟩
  let lookup := fun base =>
    if h : (alignedBasePrivateSites base).card ≤ Fintype.card I - t then
      ranking ⟨base, fun _ => h⟩ else ranking fallback
  let layers := alignedStarBaseLayers bases lookup value (Fintype.card I)
  ∑ box : AlignedHighBoxKey I t,
    let word := alignedBoxStarWord box
    let layer : Fin (Fintype.card I + 1) :=
      ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    (layers.get layer).get (lookup (alignedStarBase word))

theorem alignedHighSavedSum_correct {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    alignedHighSavedSum t value =
      ∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val := by
  unfold alignedHighSavedSum
  dsimp only
  symm
  apply alignedHighBox_sum_savedLayers
  · intro k
    exact ((alignedCappedBaseOffsetRank _ _ _ rfl).symm k).property ()
  · intro base hb
    rw [dif_pos hb, Equiv.symm_apply_apply]

theorem alignedLowHighSaved_split {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf, value leaf) =
      (∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < t), value leaf) +
        alignedHighSavedSum t value := by
  rw [alignedHighSavedSum_correct, alignedHighBox_sum_values]
  exact alignedLowHigh_split t value

/-- Exact number of base slots under a single global private-site cap. -/
theorem alignedGlobalMaskBlocks_eq_choose {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) :
    (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
      ∑ j ∈ Finset.range (p + 1), (Fintype.card I).choose j * 4 ^ (Fintype.card I - j) := by
  let small := (Finset.univ : Finset (Finset I)).filter (fun mask => mask.card ≤ p)
  have hreindex :
      (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
        ∑ mask ∈ small, 4 ^ (Fintype.card I - mask.card) := by
    rw [show (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
        ∑ mask : Finset I, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
          (fun _ => p) (alignedMaskCode mask) from
      (Fintype.sum_equiv alignedMaskCode _ _ (fun _ => rfl)).symm]
    dsimp only [small]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro mask _
    simp [alignedMaskBlockSize]
  rw [hreindex]
  have hmap : ∀ mask ∈ small, mask.card ∈ Finset.range (p + 1) := fun _ h =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : small.filter (fun mask => mask.card = j) =
      (Finset.univ : Finset I).powersetCard j := by
    ext mask
    simp only [small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hjp, h⟩⟩
  rw [he]
  calc
    _ = ∑ _ ∈ (Finset.univ : Finset I).powersetCard j, 4 ^ (Fintype.card I - j) := by
      apply Finset.sum_congr rfl
      intro mask hm
      rw [(Finset.mem_powersetCard.mp hm).2]
    _ = _ := by simp [Finset.card_powersetCard]

/-- In the increasing part of the weighted binomial row, the last
admissible mask size bounds every summand in the global cap count. -/
theorem alignedWeightedChoose_mono {N j p : ℕ} (hjp : j ≤ p) (hp : 5 * p ≤ N + 1) :
    N.choose j * 4 ^ (N - j) ≤ N.choose p * 4 ^ (N - p) := by
  have hstep (k : ℕ) (hk : 5 * (k + 1) ≤ N + 1) :
      N.choose k * 4 ^ (N - k) ≤ N.choose (k+1) * 4 ^ (N - (k+1)) := by
    have hn : k + 1 ≤ N := by omega
    have hexp : N - k = (N - (k + 1)) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    rw [show N.choose k * (4 ^ (N - (k+1)) * 4) =
      (N.choose k * 4) * 4 ^ (N - (k+1)) by ac_rfl]
    apply Nat.mul_le_mul_right
    apply Nat.le_of_mul_le_mul_right (c := k + 1)
    · calc
        (N.choose k * 4) * (k+1) = N.choose k * (4 * (k+1)) := by ac_rfl
        _ ≤ N.choose k * (N-k) := Nat.mul_le_mul_left _ (by omega)
        _ = N.choose (k+1) * (k+1) := (Nat.choose_succ_right_eq N k).symm
    · omega
  induction p with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    exact le_rfl
  | succ p ih =>
    by_cases hj : j ≤ p
    · exact (ih hj (by omega)).trans (hstep p hp)
    · have he : j = p + 1 := by omega
      subst j
      exact le_rfl

theorem alignedGlobalMaskBlocks_le_cutoff {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) (hp : 5 * p ≤ Fintype.card I + 1) :
    (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) ≤
      (p + 1) * ((Fintype.card I).choose p * 4 ^ (Fintype.card I - p)) := by
  rw [alignedGlobalMaskBlocks_eq_choose]
  calc
    _ ≤ ∑ _ ∈ Finset.range (p + 1), (Fintype.card I).choose p * 4 ^ (Fintype.card I - p) := by
      apply Finset.sum_le_sum
      intro j hj
      exact alignedWeightedChoose_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hp
    _ = _ := by simp

theorem alignedGlobalMaskBlocks_ge_cutoff {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) :
    (Fintype.card I).choose p * 4 ^ (Fintype.card I - p) ≤
      ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code := by
  rw [alignedGlobalMaskBlocks_eq_choose]
  exact Finset.single_le_sum (f := fun j => (Fintype.card I).choose j * 4 ^ (Fintype.card I - j))
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self p))







/-- Descendants retain every ordinary label already fixed by their ancestor. -/
def AlignedDescends {I : Type*} (base terminal : I → Option (Bool × Bool)) : Prop :=
  ∀ i label, base i = some label → terminal i = some label

/-- Within one terminal descendant, the resolved sites determine all labels
of a compatible intermediate descendant. -/
def alignedIntermediateDescendantEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I → Option (Bool × Bool)) (a : ℕ) :
    {base // (ordinaryLeafSites base).card = a ∧ AlignedDescends base terminal} ≃
      ↥((ordinaryLeafSites terminal).powersetCard a) where
  toFun base := ⟨ordinaryLeafSites base.val, Finset.mem_powersetCard.mpr ⟨by
    intro i hi
    cases h : base.val i with
    | none => simp [ordinaryLeafSites, h] at hi
    | some label => simp [ordinaryLeafSites, base.property.2 i label h],
    base.property.1⟩⟩
  invFun mask :=
    let base := fun i => if i ∈ mask.val then terminal i else none
    have h := Finset.mem_powersetCard.mp mask.property
    have hsites : ordinaryLeafSites base = mask.val := by
      ext i
      by_cases hi : i ∈ mask.val
      · have ht := h.1 hi
        simpa [ordinaryLeafSites, base, hi] using ht
      · simp [ordinaryLeafSites, base, hi]
    ⟨base, hsites ▸ h.2, by
      intro i label hi
      by_cases hm : i ∈ mask.val
      · simpa [base, hm] using hi
      · simp [base, hm] at hi⟩
  left_inv base := by
    apply Subtype.ext
    funext i
    cases h : base.val i with
    | none => simp [ordinaryLeafSites, h]
    | some label => simp [ordinaryLeafSites, h, base.property.2 i label h]
  right_inv mask := by
    apply Subtype.ext
    ext i
    have h := Finset.mem_powersetCard.mp mask.property
    by_cases hi : i ∈ mask.val
    · have ht := h.1 hi
      simpa [ordinaryLeafSites, hi] using ht
    · simp [ordinaryLeafSites, hi]

theorem alignedIntermediateDescendant_card {I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I → Option (Bool × Bool)) (a : ℕ) :
    Nat.card {base // (ordinaryLeafSites base).card = a ∧ AlignedDescends base terminal} =
      (ordinaryLeafSites terminal).card.choose a := by
  rw [Nat.card_congr (alignedIntermediateDescendantEquiv terminal a),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]


/-- Star only the private positions in the processed set. -/
def alignedZetaWord {I : Type*} [DecidableEq I] (processed : Finset I)
    (base : I → Option (Bool × Bool)) : AlignedStarWord I :=
  fun i => if i ∈ processed ∧ base i = none then none else some (base i)

/-- The coordinate update retains the private contribution and adds its four
ordinary children. Ordinary entries are copied. -/
def alignedZetaStep {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (i : I) (values : (I → Option (Bool × Bool)) → R) (base : I → Option (Bool × Bool)) : R :=
  if base i = none then
    values base + ∑ label : Bool × Bool, values (Function.update base i (some label))
  else values base

private theorem alignedZetaWord_insert_update {I : Type*} [DecidableEq I]
    (processed : Finset I) (i : I) (hi : i ∉ processed)
    (base : I → Option (Bool × Bool))
    (label : Option (Bool × Bool)) :
    Function.update (alignedZetaWord (insert i processed) base) i (some label) =
      alignedZetaWord processed (Function.update base i label) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [alignedZetaWord, hi]
  · simp [alignedZetaWord, Finset.mem_insert, hj]

theorem alignedZetaStep_spec {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (processed : Finset I) (i : I) (hi : i ∉ processed)
    (value : (I → Option (Bool × Bool)) → R) (base : I → Option (Bool × Bool)) :
    alignedZetaStep i (fun b => alignedStarValue (alignedZetaWord processed b) value) base =
      alignedStarValue (alignedZetaWord (insert i processed) base) value := by
  by_cases hb : base i = none
  · have hs : alignedZetaWord (insert i processed) base i = none := by
      simp [alignedZetaWord, hb]
    rw [alignedStarValue_recurrence _ _ i hs]
    simp only [alignedZetaStep, if_pos hb]
    have he : Function.update base i none = base := by
      rw [← hb, Function.update_eq_self]
    rw [alignedZetaWord_insert_update processed i hi base none, he]
    congr 1
    apply Finset.sum_congr rfl
    intro label _
    rw [alignedZetaWord_insert_update processed i hi base]
  · rw [alignedZetaStep, if_neg hb]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [alignedZetaWord, hb]
    · simp [alignedZetaWord, Finset.mem_insert, hj]

/-- Perform one materialized table pass for each coordinate in the schedule. -/
def alignedZetaTable {I R : Type*} [DecidableEq I] [AddCommMonoid R] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → R) : List I → Vector R S
  | [] => Vector.ofFn fun j => value (bases j)
  | i :: rest =>
    let previous := alignedZetaTable bases lookup value rest
    Vector.ofFn fun j => alignedZetaStep i (fun b => previous.get (lookup b)) (bases j)

theorem alignedZetaTable_correct {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbase : ∀ j, bases (lookup (bases j)) = bases j)
    (hchild : ∀ j i (label : Bool × Bool),
      let child := Function.update (bases j) i (some label)
      bases (lookup child) = child)
    (value : (I → Option (Bool × Bool)) → R) (schedule : List I) (hs : schedule.Nodup)
    (j : Fin S) :
    (alignedZetaTable bases lookup value schedule).get j =
      alignedStarValue (alignedZetaWord schedule.toFinset (bases j)) value := by
  induction schedule generalizing j with
  | nil =>
    rw [alignedZetaTable, alignedVector_get_ofFn]
    have hz : (alignedStarSites (alignedZetaWord ([] : List I).toFinset (bases j))).card = 0 := by
      simp [alignedStarSites, alignedZetaWord]
    rw [alignedStarValue_base _ _ hz]
    rfl
  | cons i rest ih =>
    have hn := List.nodup_cons.mp hs
    rw [alignedZetaTable, alignedVector_get_ofFn, List.toFinset_cons,
      ← alignedZetaStep_spec rest.toFinset i (by simpa using hn.1)]
    have he := ih hn.2
    unfold alignedZetaStep
    simp only [he, hbase, hchild]

theorem alignedZetaWord_univ_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (base terminal : I → Option (Bool × Bool)) :
    AlignedStarExpansion (alignedZetaWord Finset.univ base) terminal ↔
      AlignedDescends base terminal := by
  constructor
  · intro h i label hi
    exact h i (some label) (by simp [alignedZetaWord, hi])
  · intro h i label hi
    cases hb : base i with
    | none => simp [alignedZetaWord, hb] at hi
    | some v =>
      have he : some v = label := by simpa [alignedZetaWord, hb] using hi
      exact (h i v hb).trans he

open Classical in
/-- After all coordinates have been processed, each table entry sums the
input values on the descendants of its base. -/
theorem alignedZetaTable_descendant_sum
    {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbase : ∀ j, bases (lookup (bases j)) = bases j)
    (hchild : ∀ j i (label : Bool × Bool),
      let child := Function.update (bases j) i (some label)
      bases (lookup child) = child)
    (value : (I → Option (Bool × Bool)) → R)
    (schedule : List I) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (j : Fin S) :
    (alignedZetaTable bases lookup value schedule).get j =
      ∑ u ∈ Finset.univ.filter (AlignedDescends (bases j)), value u := by
  rw [alignedZetaTable_correct bases lookup hbase hchild value schedule hs, hall]
  unfold alignedStarValue
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, alignedZetaWord_univ_expansion]

/-- Ordinary updates can only remove private positions from any region. -/
theorem alignedBaseWithinCaps_update {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (base : I → Option (Bool × Bool))
    (h : AlignedBaseWithinCaps sites cap base) (i : I) (label : Bool × Bool) :
    AlignedBaseWithinCaps sites cap (Function.update base i (some label)) := by
  intro group
  refine (Finset.card_le_card ?_).trans (h group)
  intro k hk
  obtain ⟨hsite, hprivate⟩ := Finset.mem_filter.mp hk
  have hne : k ≠ i := by
    intro he
    subst k
    simp at hprivate
  exact Finset.mem_filter.mpr ⟨hsite, by simpa [Function.update_of_ne hne] using hprivate⟩

/-- Run all coordinate passes on the ranked capped base table. -/
def alignedCappedZetaTable {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (value : (I → Option (Bool × Bool)) → R) :
    Vector R (∑ code, alignedMaskBlockSize sites cap code) :=
  let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
  let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
  let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
    ⟨fun _ => some (false, false), by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
  alignedZetaTable (fun k => (ranking.symm k).val) lookup value Finset.univ.sort

open Classical in
theorem alignedCappedZetaTable_correct
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (value : (I → Option (Bool × Bool)) → R)
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let base := (ranking.symm j).val
    (alignedCappedZetaTable sites cap value).get j =
      ∑ u ∈ Finset.univ.filter (AlignedDescends base), value u := by
  unfold alignedCappedZetaTable
  dsimp only
  apply alignedZetaTable_descendant_sum
  · intro k
    rw [dif_pos ((alignedCappedBaseOffsetRank sites cap _ rfl).symm k).property,
      Equiv.symm_apply_apply]
  · intro k i label
    have hc := alignedBaseWithinCaps_update sites cap _
      ((alignedCappedBaseOffsetRank sites cap _ rfl).symm k).property i label
    dsimp only
    rw [dif_pos hc, Equiv.symm_apply_apply]
  · exact Finset.sort_nodup _ (· ≤ ·)
  · simp

/-- Seed only terminal orders at or above the cutoff and apply the exact
integer redistribution weight before the coordinate passes. -/
def alignedRedistributionSeed {I : Type*} [Fintype I]
    (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card
  if t ≤ d then (((Fintype.card I).factorial / d.choose a : ℕ) : ℤ) * value word else 0



/-- The target-order bases on a query's private coordinates meet the
global cap given by the number of unresolved positions. -/
theorem alignedTargetOrder_withinGlobalCap {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → Option (Bool × Bool)) (a : ℕ) (h : (ordinaryLeafSites base).card = a) :
    AlignedBaseWithinCaps (fun _ : Unit => (Finset.univ : Finset I))
      (fun _ => Fintype.card I - a) base := by
  have he : alignedBasePrivateSites base = (ordinaryLeafSites base)ᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl]
    cases hi : base i <;> simp [ordinaryLeafSites, hi]
  have hc : (alignedBasePrivateSites base).card = Fintype.card I - a := by
    rw [he, Finset.card_compl, h]
  exact fun _ => hc.le

/-- Enumerate exactly the words of order `a` by their resolved sites and
their four-way labels, using the same key type as the high boxes. -/
def alignedTargetOrderEquiv {I : Type*} [Fintype I] [DecidableEq I] (a : ℕ) :
    {word : I → Option (Bool × Bool) // (ordinaryLeafSites word).card = a} ≃ AlignedHighBoxKey I a where
  toFun word := ⟨⟨ordinaryLeafSites word.val, word.property⟩,
    fun i => (word.val i.val).getD (false, false)⟩
  invFun key :=
    ⟨fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none, by
      have he : ordinaryLeafSites
          (fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none) = key.1.val := by
        ext i
        by_cases hi : i ∈ key.1.val <;> simp [ordinaryLeafSites, hi]
      exact (congrArg Finset.card he).trans key.1.property⟩
  left_inv word := by
    apply Subtype.ext
    funext i
    cases h : word.val i <;> simp [ordinaryLeafSites, h]
  right_inv key := by
    have hm : ordinaryLeafSites
        (fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none) = key.1.val := by
      ext i
      by_cases hi : i ∈ key.1.val <;> simp [ordinaryLeafSites, hi]
    apply Sigma.ext (Subtype.ext hm)
    have hval (a b : Finset I) (hab : a = b)
        (i : {i : I // i ∈ a}) (j : {i : I // i ∈ b}) (h : HEq i j) :
        i.val = j.val := by
      subst b
      exact congrArg Subtype.val (eq_of_heq h)
    apply Function.hfunext
    · exact congrArg (fun mask : Finset I => {i : I // i ∈ mask}) hm
    · intro i j hij
      have he := hval _ _ hm i j hij
      have hj : i.val ∈ key.1.val := he.symm ▸ j.property
      simpa only [dif_pos hj, Option.getD_some, heq_eq_eq] using
        congrArg key.2 (Subtype.ext he : (⟨i.val, hj⟩ : (key.1.val : Type _)) = j)

open Classical in
theorem alignedTargetOrder_sum {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (a : ℕ) (value : {word : I → Option (Bool × Bool) // (ordinaryLeafSites word).card = a} → R) :
    (∑ word, value word) = ∑ key, value ((alignedTargetOrderEquiv a).symm key) :=
  Fintype.sum_equiv (alignedTargetOrderEquiv a) _ _ (fun word => by simp)


/-- A full descendant is determined by its values on the private sites of
the query. The other coordinates retain the query's ordinary labels. -/
def alignedDescendantEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) :
    {word // AlignedDescends query word} ≃
      (alignedBasePrivateSites query → Option (Bool × Bool)) where
  toFun word i := word.val i.val
  invFun localWord :=
    ⟨fun i => if h : i ∈ alignedBasePrivateSites query then localWord ⟨i, h⟩ else query i, by
      intro i label hi
      have hn : i ∉ alignedBasePrivateSites query := by
        rw [mem_alignedBasePrivateSites, hi]
        simp
      simp [hn, hi]⟩
  left_inv word := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ alignedBasePrivateSites query
    · simp [h]
    · have hn := fun hn => h ((mem_alignedBasePrivateSites query i).mpr hn)
      cases hi : query i with
      | none => exact (hn hi).elim
      | some label => simpa only [dif_neg h, hi] using (word.property i label hi).symm
  right_inv localWord := by
    funext i
    simp [i.property]

theorem alignedDescendantEquiv_rel {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (b u : {word // AlignedDescends query word}) :
    AlignedDescends b.val u.val ↔
      AlignedDescends (alignedDescendantEquiv query b) (alignedDescendantEquiv query u) := by
  constructor
  · intro h i label hi
    exact h i.val label hi
  · intro h i label hi
    by_cases hm : i ∈ alignedBasePrivateSites query
    · exact h ⟨i, hm⟩ label hi
    · have hn := fun hn => hm ((mem_alignedBasePrivateSites query i).mpr hn)
      cases hq : query i with
      | none => exact (hn hq).elim
      | some v => exact (u.property i v hq).trans ((b.property i v hq).symm.trans hi)

/-- The order measured on the private-coordinate word equals the number of
new ordinary sites in the full descendant. -/
theorem alignedDescendantEquiv_order {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (word : {w // AlignedDescends query w}) :
    (ordinaryLeafSites (alignedDescendantEquiv query word)).card =
      (ordinaryLeafSites word.val).card - (ordinaryLeafSites query).card := by
  let embed : alignedBasePrivateSites query ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (ordinaryLeafSites (alignedDescendantEquiv query word)).map embed =
      ordinaryLeafSites word.val \ ordinaryLeafSites query := by
    ext i
    rw [Finset.mem_map, Finset.mem_sdiff]
    have hprivate : i ∈ alignedBasePrivateSites query ↔ i ∉ ordinaryLeafSites query := by
      rw [mem_alignedBasePrivateSites]
      cases h : query i <;> simp [ordinaryLeafSites, h]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
        hprivate.mp j.property⟩
    · rintro ⟨hw, hq⟩
      exact ⟨⟨i, hprivate.mpr hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
  have hsub : ordinaryLeafSites query ⊆ ordinaryLeafSites word.val := by
    intro i hi
    cases h : query i with
    | none => simp [ordinaryLeafSites, h] at hi
    | some label => simp [ordinaryLeafSites, word.property i label h]
  rw [← Finset.card_map (f := embed), he, Finset.card_sdiff_of_subset hsub]

/-- Queries with the same private-site count and baseline order share this
seed on full words. Its threshold is measured in newly resolved sites. -/
def alignedSharedRedistributionSeed {I : Type*} [Fintype I]
    (privateCount baseline a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card - baseline
  if t ≤ d then ((privateCount.factorial / d.choose a : ℕ) : ℤ) * value word else 0






theorem alignedPrivateOrdinary_card_add {I : Type*} [Fintype I] [DecidableEq I]
    (word : I → Option (Bool × Bool)) :
    (alignedBasePrivateSites word).card + (ordinaryLeafSites word).card = Fintype.card I := by
  have he : alignedBasePrivateSites word = (ordinaryLeafSites word)ᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl]
    cases hi : word i <;> simp [ordinaryLeafSites, hi]
  rw [he, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]


open Classical in
/-- Sum every copied value into the compressed key for its owner group. -/
noncomputable def alignedCompressedOwnerValue {B G R : Type*} {K : G → Type*} [Fintype B]
    [AddCommMonoid R] (copied : G → B → Prop) (key : ∀ g, B → K g) (value : B → R)
    (group : G) (k : K group) : R :=
  ∑ b ∈ Finset.univ.filter (fun b => copied group b ∧ key group b = k), value b

open Classical in
/-- A single selector bit per compressed key suffices whenever it agrees
with canonical ownership on the copied entries. Each incident base has
one owner, and that owner has a copy. -/
theorem alignedCompressedOwner_sum
    {B G R : Type*} {K : G → Type*} [Fintype B] [Fintype G] [∀ g, Fintype (K g)] [AddCommMonoid R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (incident : B → Prop) (owner : B → G) (select : ∀ g, K g → Prop) (value : B → R)
    (hcopy : ∀ b, incident b → copied (owner b) b)
    (hselect : ∀ group b, copied group b →
      (select group (key group b) ↔ incident b ∧ owner b = group)) :
    (∑ group, ∑ k, if select group k then
      alignedCompressedOwnerValue copied key value group k else 0) =
      ∑ b, if incident b then value b else 0 := by
  have hgroup (group : G) :
      (∑ k, if select group k then alignedCompressedOwnerValue copied key value group k else 0) =
        ∑ b, if incident b ∧ owner b = group then value b else 0 := by
    let entries := Finset.univ.filter (copied group)
    have hf (k : K group) : entries.filter (fun b => key group b = k) =
        Finset.univ.filter (fun b => copied group b ∧ key group b = k) := by
      ext b
      simp [entries]
    calc
      _ = ∑ k, ∑ b ∈ entries.filter (fun b => key group b = k),
          if select group (key group b) then value b else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        unfold alignedCompressedOwnerValue
        rw [← hf]
        by_cases hs : select group k
        · rw [if_pos hs]
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.mp hb).2, if_pos hs]
        · rw [if_neg hs]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          rw [(Finset.mem_filter.mp hb).2, if_neg hs]
      _ = ∑ b ∈ entries, if select group (key group b) then value b else 0 :=
        Finset.sum_fiberwise entries (key group) _
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : copied group b
        · simp [hb, hselect group b hb]
        · have hn : ¬ (incident b ∧ owner b = group) :=
            fun h => hb (h.2 ▸ hcopy b h.1)
          simp [hb, hn]
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : incident b <;> simp [hb, eq_comm]

/-- The compressed key retains the base's private mask and its labels on
sites that are ordinary in the owner. -/
def alignedOwnerCompressionKey {I : Type*} [Fintype I]
    (owner base : I → Option (Bool × Bool)) :
    Finset I × (I → Option (Bool × Bool)) :=
  (alignedBasePrivateSites base, fun i => if owner i = none then none else base i)

/-- A selector must reject a group key if it hides a base-ordinary label
on a query-ordinary site. This test depends only on the private mask. -/
def AlignedOwnerHiddenSafe {I : Type*} (query owner base : I → Option (Bool × Bool)) : Prop :=
  ∀ i, owner i = none → base i ≠ none → query i = none





/-- Choose the least sampled eligible mask, then the least eligible owner
label within that mask. -/
def alignedCanonicalOwner {M L : Type*} [LinearOrder M] [LinearOrder L]
    (masks : Finset M) (labels : M → Finset L) : Option (M × L) :=
  if hm : masks.Nonempty then
    let m := masks.min' hm
    if hl : (labels m).Nonempty then some (m, (labels m).min' hl) else none
  else none





/-- Candidate owner masks resolve `l` base-private sites and hide `d`
base-ordinary sites. With zero ordinary-to-private query edits, the
owner's private mask must be contained in the query's private mask. -/
def AlignedOwnerMaskEligible {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ) : Prop :=
  ownerPrivate ⊆ queryPrivate ∧
    (basePrivate \ ownerPrivate).card = l ∧ (ownerPrivate \ basePrivate).card = d

/-- Relabeling is measured only on ordinary sites retained by both words,
split according to whether the query had resolved the site. -/
def alignedOwnerRelabelSites {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (queryPrivate : Bool) : Finset I :=
  Finset.univ.filter fun i =>
    owner i ≠ none ∧ base i ≠ none ∧ base i ≠ owner i ∧
      decide (query i = none) = queryPrivate



/-- A nonempty compressed fiber has one free four-way label at each
owner-private, base-ordinary site. -/
def alignedOwnerCompressionFiberEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) :
    {word // alignedOwnerCompressionKey owner word = alignedOwnerCompressionKey owner base} ≃
      ((alignedBasePrivateSites owner \ alignedBasePrivateSites base : Finset I) → Bool × Bool) := by
  let hidden := alignedBasePrivateSites owner \ alignedBasePrivateSites base
  have hhidden (i : I) : i ∈ hidden ↔ owner i = none ∧ base i ≠ none := by
    simp only [hidden, Finset.mem_sdiff, mem_alignedBasePrivateSites]
  let fill := fun (labels : hidden → Bool × Bool) i =>
    if hi : i ∈ hidden then some (labels ⟨i, hi⟩) else base i
  have hfill (labels : hidden → Bool × Bool) :
      alignedOwnerCompressionKey owner (fill labels) = alignedOwnerCompressionKey owner base := by
    apply Prod.ext
    · ext i
      change i ∈ alignedBasePrivateSites (fill labels) ↔ i ∈ alignedBasePrivateSites base
      rw [mem_alignedBasePrivateSites, mem_alignedBasePrivateSites]
      by_cases hi : i ∈ hidden
      · simp [fill, hi, ((hhidden i).mp hi).2]
      · simp [fill, hi]
    · funext i
      change (if owner i = none then none else fill labels i) =
        (if owner i = none then none else base i)
      by_cases hi : i ∈ hidden
      · simp [((hhidden i).mp hi).1]
      · simp [fill, hi]
  refine
    { toFun := fun word i => (word.val i.val).getD (false, false)
      invFun := fun labels => ⟨fill labels, hfill labels⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro word
    apply Subtype.ext
    funext i
    have hm : alignedBasePrivateSites word.val = alignedBasePrivateSites base :=
      congrArg Prod.fst word.property
    have hnone : word.val i = none ↔ base i = none := by
      rw [← mem_alignedBasePrivateSites, hm, mem_alignedBasePrivateSites]
    change (if hi : i ∈ hidden then some ((word.val i).getD (false, false)) else base i) = word.val i
    by_cases hi : i ∈ hidden
    · have hn : word.val i ≠ none := fun hn => ((hhidden i).mp hi).2 (hnone.mp hn)
      cases hw : word.val i with
      | none => exact (hn hw).elim
      | some v => simp [hi]
    · rw [dif_neg hi]
      by_cases ho : owner i = none
      · have hb : base i = none := by
          by_contra hn
          exact hi ((hhidden i).mpr ⟨ho, hn⟩)
        exact hb.trans (hnone.mpr hb).symm
      · have hv := congrFun (congrArg Prod.snd word.property) i
        simpa [alignedOwnerCompressionKey, ho] using hv.symm
  · intro labels
    funext i
    change (fill labels i.val).getD _ = labels i
    simp [fill]



/-- Copies are assigned by a base-mask admission test and the three local
edit counts. Relabeling counts are measured on jointly ordinary sites. -/
def AlignedOwnerCopyProfile {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (owner base : I → Option (Bool × Bool))
    (l d changes : ℕ) : Prop :=
  admit (alignedBasePrivateSites base) ∧
    (alignedBasePrivateSites base \ alignedBasePrivateSites owner).card = l ∧
    (alignedBasePrivateSites owner \ alignedBasePrivateSites base).card = d ∧
    (alignedOwnerRelabelSites (fun _ => none) owner base true).card = changes





/-- An eligible owner mask independently chooses the base-private sites to
resolve and the newly resolved sites to hide. -/
def alignedOwnerMaskEligibleEquiv {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate : Finset I) (hsub : basePrivate ⊆ queryPrivate) (l d : ℕ) :
    {owner // AlignedOwnerMaskEligible queryPrivate basePrivate owner l d} ≃
      (↥(basePrivate.powersetCard l) × ↥((queryPrivate \ basePrivate).powersetCard d)) := by
  let ownerMask := fun (resolved hidden : Finset I) => (basePrivate \ resolved) ∪ hidden
  have hresolved (resolved hidden : Finset I) (hr : resolved ⊆ basePrivate)
      (hh : hidden ⊆ queryPrivate \ basePrivate) :
      basePrivate \ ownerMask resolved hidden = resolved := by
    ext i
    specialize @hr i
    specialize @hh i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  have hhidden (resolved hidden : Finset I) (hh : hidden ⊆ queryPrivate \ basePrivate) :
      ownerMask resolved hidden \ basePrivate = hidden := by
    ext i
    specialize @hh i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  refine
    { toFun := fun owner =>
        (⟨basePrivate \ owner.val,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, owner.property.2.1⟩⟩,
          ⟨owner.val \ basePrivate, Finset.mem_powersetCard.mpr ⟨by
            intro i hi
            obtain ⟨ho, hb⟩ := Finset.mem_sdiff.mp hi
            exact Finset.mem_sdiff.mpr ⟨owner.property.1 ho, hb⟩,
            owner.property.2.2⟩⟩)
      invFun := fun pair =>
        let hr := Finset.mem_powersetCard.mp pair.1.property
        let hh := Finset.mem_powersetCard.mp pair.2.property
        ⟨ownerMask pair.1.val pair.2.val,
          (Finset.union_subset (Finset.sdiff_subset.trans hsub) (hh.1.trans Finset.sdiff_subset)),
          (congrArg Finset.card (hresolved _ _ hr.1 hh.1)).trans hr.2,
          (congrArg Finset.card (hhidden _ _ hh.1)).trans hh.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro owner
    apply Subtype.ext
    ext i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union]
    tauto
  · intro pair
    have hr := Finset.mem_powersetCard.mp pair.1.property
    have hh := Finset.mem_powersetCard.mp pair.2.property
    exact Prod.ext (Subtype.ext (hresolved _ _ hr.1 hh.1)) (Subtype.ext (hhidden _ _ hh.1))


theorem alignedDescends_private_subset {I : Type*} [Fintype I]
    {query base : I → Option (Bool × Bool)} (h : AlignedDescends query base) :
    alignedBasePrivateSites base ⊆ alignedBasePrivateSites query := by
  intro i hi
  have hb := (mem_alignedBasePrivateSites base i).mp hi
  apply (mem_alignedBasePrivateSites query i).mpr
  cases hq : query i with
  | none => rfl
  | some label => rw [h i label hq] at hb; contradiction


/-- Support of the labels changed relative to a reference word. -/
def alignedLabelChanges {I A : Type*} [Fintype I] [DecidableEq A]
    (reference word : I → A) : Finset I :=
  Finset.univ.filter fun i => word i ≠ reference i

/-- Extend the labels on a chosen edit set by the reference labels
elsewhere. This map is injective on the chosen labels. -/
def alignedExtendChangedLabels {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) : (changed → A) ↪ (I → A) where
  toFun labels i := if h : i ∈ changed then labels ⟨i,h⟩ else reference i
  inj' := by
    intro a b h
    funext i
    simpa [i.property] using congrFun h i.val

@[simp] theorem alignedExtendChangedLabels_apply {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) (labels : changed → A) (i : I) :
    alignedExtendChangedLabels reference changed labels i =
      if h : i ∈ changed then labels ⟨i,h⟩ else reference i := rfl

/-- Enumerate the relabelings for one fixed edit set. The product uses only
edited sites and omits the original label at each one. -/
def alignedFixedLabelEdits {I A : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (reference : I → A) (changed : Finset I) : Finset (I → A) :=
  (Fintype.piFinset (fun i : changed => Finset.univ.filter (· ≠ reference i.val))).map
    (alignedExtendChangedLabels reference changed)

theorem alignedFixedLabelEdits_spec {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] [DecidableEq I] (reference word : I → A) (changed : Finset I) :
    word ∈ alignedFixedLabelEdits reference changed ↔ alignedLabelChanges reference word = changed := by
  unfold alignedFixedLabelEdits
  rw [Finset.mem_map]
  constructor
  · rintro ⟨labels,hl,rfl⟩
    ext i
    rw [alignedLabelChanges, Finset.mem_filter]
    have hl' := Fintype.mem_piFinset.mp hl
    by_cases hi : i ∈ changed
    · have hn := (Finset.mem_filter.mp (hl' ⟨i,hi⟩)).2
      simp [hi, hn]
    · simp [hi]
  · intro hm
    have he (i : I) : word i ≠ reference i ↔ i ∈ changed := by
      rw [← hm]
      simp [alignedLabelChanges]
    refine ⟨fun i => word i.val, Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i.val).mpr i.property⟩), ?_⟩
    funext i
    by_cases hi : i ∈ changed
    · simp [hi]
    · have hw : word i = reference i := not_ne_iff.mp (mt (he i).mp hi)
      simp [hi, hw]

/-- Generate exactly the words with the prescribed number of relabelings. -/
def alignedLabelEditWords {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (reference : I → A) (count : ℕ) : Finset (I → A) :=
  (Finset.univ.powersetCard count).disjiUnion (alignedFixedLabelEdits reference) (by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro word ha hb
    exact hne (((alignedFixedLabelEdits_spec reference word a).mp ha).symm.trans
      ((alignedFixedLabelEdits_spec reference word b).mp hb)))

theorem alignedLabelEditWords_spec {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    [DecidableEq A] (reference word : I → A) (count : ℕ) :
    word ∈ alignedLabelEditWords reference count ↔
      (alignedLabelChanges reference word).card = count := by
  unfold alignedLabelEditWords
  refine Finset.mem_disjiUnion.trans ?_
  simp [Finset.mem_powersetCard, alignedFixedLabelEdits_spec]




/-- The labeling regions for an incident owner mask partition its ordinary
sites. They contain the newly resolved base-private sites, the retained
query-private ordinary sites, and the query-ordinary sites. -/
theorem alignedOwnerLabelRegions {I : Type*} [Fintype I] [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ)
    (hbase : basePrivate ⊆ queryPrivate)
    (howner : AlignedOwnerMaskEligible queryPrivate basePrivate ownerPrivate l d) :
    let free := basePrivate \ ownerPrivate
    let newly := (queryPrivate \ basePrivate) \ ownerPrivate
    let ordinary := queryPrivateᶜ
    free.card = l ∧ newly.card = queryPrivate.card - basePrivate.card - d ∧
      ordinary.card = Fintype.card I - queryPrivate.card ∧
      Disjoint free newly ∧ Disjoint (free ∪ newly) ordinary ∧
      (free ∪ newly) ∪ ordinary = ownerPrivateᶜ := by
  dsimp only
  have hor := howner.1
  refine ⟨howner.2.1, ?_, Finset.card_compl _, ?_, ?_, ?_⟩
  · have he : (queryPrivate \ basePrivate) \ ownerPrivate =
        (queryPrivate \ basePrivate) \ (ownerPrivate \ basePrivate) := by
      ext i
      simp only [Finset.mem_sdiff]
      tauto
    have hs : ownerPrivate \ basePrivate ⊆ queryPrivate \ basePrivate := by
      intro i hi
      obtain ⟨ho, hb⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hor ho, hb⟩
    rw [he, Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset hbase, howner.2.2]
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_sdiff] at hi hj
    exact hj.1.2 hi.1
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at hi hj
    exact hj (hi.elim (fun h => hbase h.1) (fun h => h.1.1))
  · ext i
    have hh := @hor i
    have hb := @hbase i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    tauto

/-- Glue the three disjoint labeling regions onto the ordinary sites of
the owner mask. -/
def alignedOwnerLabelSplitEquiv {I A : Type*} [Fintype I] [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ)
    (hbase : basePrivate ⊆ queryPrivate)
    (howner : AlignedOwnerMaskEligible queryPrivate basePrivate ownerPrivate l d) :
    ((basePrivate \ ownerPrivate : Finset I) → A) ×
      (((queryPrivate \ basePrivate) \ ownerPrivate : Finset I) → A) ×
      ((queryPrivateᶜ : Finset I) → A) ≃ ((ownerPrivateᶜ : Finset I) → A) := by
  have h := alignedOwnerLabelRegions queryPrivate basePrivate ownerPrivate l d hbase howner
  exact (Equiv.prodAssoc _ _ _).symm.trans <|
    ((Equiv.piFinsetUnion (fun _ => A) h.2.2.2.1).prodCongr (Equiv.refl _)).trans <|
      (Equiv.piFinsetUnion (fun _ => A) h.2.2.2.2.1).trans <|
        Equiv.arrowCongr (Equiv.subtypeEquivRight (fun i => by rw [h.2.2.2.2.2])) (Equiv.refl A)

/-- Relabeling tests on full words count exactly the label mismatches on
the corresponding region of jointly ordinary sites. -/
theorem alignedOwnerRelabelSites_card_eq_changes {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (side : Bool) (region : Finset I)
    (hr : ∀ i, i ∈ region ↔ owner i ≠ none ∧ base i ≠ none ∧
      decide (query i = none) = side) :
    (alignedOwnerRelabelSites query owner base side).card =
      (alignedLabelChanges (fun i : region => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card := by
  let embed : region ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let changes := alignedLabelChanges
    (fun i : region => (base i.val).getD (false,false))
    (fun i => (owner i.val).getD (false,false))
  have he : changes.map embed = alignedOwnerRelabelSites query owner base side := by
    ext i
    rw [Finset.mem_map]
    simp only [alignedOwnerRelabelSites, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨ho, hb, hs⟩ := (hr k.val).mp k.property
      have hd := (Finset.mem_filter.mp hk).2
      exact ⟨ho, hb, fun h => hd (congrArg (fun x : Option (Bool × Bool) =>
        x.getD (false,false)) h.symm), hs⟩
    · rintro ⟨ho, hb, hd, hs⟩
      refine ⟨⟨i, (hr i).mpr ⟨ho,hb,hs⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change (owner i).getD (false,false) ≠ (base i).getD (false,false)
      cases h₁ : owner i with
      | none => exact (ho h₁).elim
      | some x =>
        cases h₂ : base i with
        | none => exact (hb h₂).elim
        | some y =>
          intro h
          have hh : x = y := by simpa [h₁, h₂] using h
          exact hd (h₂.trans (congrArg some hh.symm) |>.trans h₁.symm)
  rw [← he, Finset.card_map]

theorem alignedOwnerRelabelSites_concrete_regions {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool))
    (hq : AlignedDescends query base)
    (ho : alignedBasePrivateSites owner ⊆ alignedBasePrivateSites query) :
    let newly := (alignedBasePrivateSites query \ alignedBasePrivateSites base) \
      alignedBasePrivateSites owner
    let ordinary := (alignedBasePrivateSites query)ᶜ
    (alignedOwnerRelabelSites query owner base true).card =
      (alignedLabelChanges (fun i : newly => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card ∧
    (alignedOwnerRelabelSites query owner base false).card =
      (alignedLabelChanges (fun i : ordinary => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card := by
  dsimp only
  constructor <;> apply alignedOwnerRelabelSites_card_eq_changes
  · intro i
    simp only [Finset.mem_sdiff, mem_alignedBasePrivateSites, decide_eq_true_eq]
    tauto
  · intro i
    have hob := @ho i
    have hqb : i ∈ alignedBasePrivateSites base → i ∈ alignedBasePrivateSites query :=
      fun hi => alignedDescends_private_subset hq hi
    simp only [mem_alignedBasePrivateSites] at hob hqb
    simp only [Finset.mem_compl, mem_alignedBasePrivateSites, decide_eq_false_iff_not]
    tauto

/-- At a fixed private mask, owner words are exactly the ordinary
labelings of its complement. -/
def alignedOwnerFixedMaskEquiv {I : Type*} [Fintype I] [DecidableEq I] (mask : Finset I) :
    {owner // alignedBasePrivateSites owner = mask} ≃
      ((maskᶜ : Finset I) → Bool × Bool) where
  toFun owner i := (owner.val i.val).getD (false,false)
  invFun labels :=
    ⟨fun i => if hi : i ∈ (maskᶜ : Finset I) then some (labels ⟨i,hi⟩) else none, by
      ext i
      rw [mem_alignedBasePrivateSites]
      by_cases hi : i ∈ mask <;> simp [hi]⟩
  left_inv owner := by
    apply Subtype.ext
    funext i
    have hm : i ∈ mask ↔ owner.val i = none := by
      exact (Finset.ext_iff.mp owner.property i).symm.trans (mem_alignedBasePrivateSites owner.val i)
    cases hi : owner.val i <;> simp [hi, hm]
  right_inv labels := by
    funext i
    simp [i.property]

theorem alignedOwnerLabelSplitEquiv_eval {I A : Type*} [Fintype I] [DecidableEq I]
    (Q B O : Finset I) (l d : ℕ) (hB : B ⊆ Q)
    (hO : AlignedOwnerMaskEligible Q B O l d)
    (f : (B \ O : Finset I) → A) (p : ((Q \ B) \ O : Finset I) → A)
    (q : (Qᶜ : Finset I) → A) :
    let labels := alignedOwnerLabelSplitEquiv (A := A) Q B O l d hB hO (f,p,q)
    (∀ (i : ((Q \ B) \ O : Finset I)) (hi : i.val ∈ (Oᶜ : Finset I)), labels ⟨i.val, hi⟩ = p i) ∧
      (∀ (i : (Qᶜ : Finset I)) (hi : i.val ∈ (Oᶜ : Finset I)), labels ⟨i.val, hi⟩ = q i) := by
  unfold alignedOwnerLabelSplitEquiv
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply]
  constructor
  · intro i hi
    change Equiv.piFinsetUnion (fun _ => A) _
      (Equiv.piFinsetUnion (fun _ => A) _ (f,p), q) ⟨i.val, _⟩ = p i
    exact (Equiv.piFinsetUnion_left (fun _ => A) _
      (Finset.mem_union_right (B \ O) i.property) _).trans
        (Equiv.piFinsetUnion_right (fun _ => A) _ i.property _)
  · intro i hi
    change Equiv.piFinsetUnion (fun _ => A) _
      (Equiv.piFinsetUnion (fun _ => A) _ (f,p), q) ⟨i.val, _⟩ = q i
    exact Equiv.piFinsetUnion_right (fun _ => A) _ i.property _


/-- Enumerate labelings of a prescribed owner mask by listing the free
labels and the two independent prescribed-edit lists. -/
def alignedOwnerEditedLabelings {I : Type*} [Fintype I] [DecidableEq I]
    (query base : I → Option (Bool × Bool)) (O : Finset I) (l d j₀ j₁ : ℕ)
    (hq : AlignedDescends query base)
    (ho : AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base) O l d) :
    Finset (I → Option (Bool × Bool)) :=
  let Q := alignedBasePrivateSites query
  let B := alignedBasePrivateSites base
  let F := B \ O
  let P := (Q \ B) \ O
  let U := Qᶜ
  let A := Bool × Bool
  let refP := fun i : P => (base i.val).getD (false,false)
  let refU := fun i : U => (base i.val).getD (false,false)
  let join := (alignedOwnerLabelSplitEquiv (A := A) Q B O l d
    (alignedDescends_private_subset hq) ho).trans (alignedOwnerFixedMaskEquiv O).symm
  ((Finset.univ : Finset (F → A)) ×ˢ (alignedLabelEditWords refP j₀ ×ˢ
    alignedLabelEditWords refU j₁)).map (join.toEmbedding.trans (Function.Embedding.subtype _))

theorem alignedOwnerEditedLabelings_spec {I : Type*} [Fintype I] [DecidableEq I]
    (query base : I → Option (Bool × Bool)) (O : Finset I) (l d j₀ j₁ : ℕ)
    (hq : AlignedDescends query base)
    (ho : AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base) O l d)
    (word : I → Option (Bool × Bool)) :
    word ∈ alignedOwnerEditedLabelings query base O l d j₀ j₁ hq ho ↔
      alignedBasePrivateSites word = O ∧
      (alignedOwnerRelabelSites query word base true).card = j₀ ∧
      (alignedOwnerRelabelSites query word base false).card = j₁ := by
  let Q := alignedBasePrivateSites query
  let B := alignedBasePrivateSites base
  let F := B \ O
  let P := (Q \ B) \ O
  let U := Qᶜ
  let A := Bool × Bool
  let refP := fun i : P => (base i.val).getD (false,false)
  let refU := fun i : U => (base i.val).getD (false,false)
  let join := (alignedOwnerLabelSplitEquiv (A := A) Q B O l d
    (alignedDescends_private_subset hq) ho).trans (alignedOwnerFixedMaskEquiv O).symm
  let eligible := fun (ow : I → Option A) =>
    (alignedOwnerRelabelSites query ow base true).card = j₀ ∧
      (alignedOwnerRelabelSites query ow base false).card = j₁
  have hsplit (x : (F → A) × (P → A) × (U → A)) :
      (alignedLabelChanges refP x.2.1).card = j₀ ∧ (alignedLabelChanges refU x.2.2).card = j₁ ↔
        eligible (join x).val := by
    let ow := join x
    have hO : alignedBasePrivateSites ow.val = O := ow.property
    have hr := alignedOwnerRelabelSites_concrete_regions query ow.val base hq
      (fun i hi => ho.1 ((Finset.ext_iff.mp hO _).mp hi))
    dsimp only at hr
    rw [hO] at hr
    have he := alignedOwnerLabelSplitEquiv_eval (A := A) Q B O l d
      (alignedDescends_private_subset hq) ho x.1 x.2.1 x.2.2
    have hp : (fun i : P => (ow.val i.val).getD (false,false)) = x.2.1 := by
      funext i
      have hi : i.val ∈ Oᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).2
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.1 i hi
    have hu : (fun i : U => (ow.val i.val).getD (false,false)) = x.2.2 := by
      funext i
      have hi : i.val ∈ Oᶜ :=
        Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp i.property (ho.1 h))
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.2 i hi
    change _ ↔ eligible ow.val
    unfold eligible
    rw [hr.1, hr.2, hp, hu]
  unfold alignedOwnerEditedLabelings
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have he := (Finset.mem_product.mp (Finset.mem_product.mp hx).2)
    exact ⟨(join x).property, (hsplit x).mp
      ⟨(alignedLabelEditWords_spec _ _ _).mp he.1, (alignedLabelEditWords_spec _ _ _).mp he.2⟩⟩
  · rintro ⟨hm,he⟩
    let w : {word // alignedBasePrivateSites word = O} := ⟨word,hm⟩
    obtain ⟨x,hx⟩ := join.surjective w
    have he' := (hsplit x).mpr (show eligible (join x).val by rw [hx]; exact he)
    exact ⟨x, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨(alignedLabelEditWords_spec _ _ _).mpr he'.1, (alignedLabelEditWords_spec _ _ _).mpr he'.2⟩⟩,
      congrArg Subtype.val hx⟩

/-- The integer numerator of a conditional potential term when the
Bernoulli rate is `takeRate / denominator` and skipped factors are one. -/
def alignedSamplingIntegerTerm {C : Type*} (remaining : Finset C)
    (denominator takeRate cap bound priorWeight : ℕ) (take : C → ℕ) : ℕ :=
  2 ^ (cap - bound) * priorWeight *
    ∏ c ∈ remaining, (denominator - takeRate + takeRate * take c)



/-- A conditional potential with one multiplicative factor for each
unassigned choice and a current weight for each bad event. -/
def alignedSamplingPotential {C E : Type*} (remaining : Finset C) (events : Finset E)
    (p : ℚ) (skip take : E → C → ℚ) (weight : E → ℚ) : ℚ :=
  ∑ e ∈ events, weight e * ∏ c ∈ remaining, ((1-p) * skip e c + p * take e c)



/-- Assign each candidate to the branch with smaller conditional
potential. Choosing the skip branch resolves ties deterministically. -/
def alignedSampleChoices {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ) :
    List C → (E → ℚ) → Finset C
  | [], _ => ∅
  | c :: rest, weight =>
    let wSkip := fun e => weight e * skip e c
    let wTake := fun e => weight e * take e c
    if alignedSamplingPotential rest.toFinset events p skip take wSkip ≤
        alignedSamplingPotential rest.toFinset events p skip take wTake then
      alignedSampleChoices events p skip take rest wSkip
    else insert c (alignedSampleChoices events p skip take rest wTake)


/-- Count event terms and candidate factors visited when evaluating both
potentials at each decision. Weight evaluation and rational arithmetic
are charged separately. -/
def alignedSampleChoicesCounted {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ) :
    List C → (E → ℚ) → Finset C × ℕ
  | [], _ => (∅, 0)
  | c :: rest, weight =>
    let wSkip := fun e => weight e * skip e c
    let wTake := fun e => weight e * take e c
    let work := 2 * events.card * (rest.toFinset.card + 1)
    if alignedSamplingPotential rest.toFinset events p skip take wSkip ≤
        alignedSamplingPotential rest.toFinset events p skip take wTake then
      let result := alignedSampleChoicesCounted events p skip take rest wSkip
      (result.1, work + result.2)
    else
      let result := alignedSampleChoicesCounted events p skip take rest wTake
      (insert c result.1, work + result.2)




/-- Cache each event's contribution including the factors for all
remaining choices. A decision removes the current factor by division,
then applies the two possible event updates. -/
def alignedSampleChoicesCachedWork {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) : List C → Vector ℚ n → Finset C × ℕ
  | [], _ => (∅, 0)
  | c :: rest, current =>
    let tail := Vector.ofFn fun e => current.get e / ((1-p) * skip e c + p * take e c)
    let wSkip := Vector.ofFn fun e => tail.get e * skip e c
    let wTake := Vector.ofFn fun e => tail.get e * take e c
    let stepWork := 5 * n + 1
    if wSkip.toList.sum ≤ wTake.toList.sum then
      let result := alignedSampleChoicesCachedWork p skip take rest wSkip
      (result.1, stepWork + result.2)
    else
      let result := alignedSampleChoicesCachedWork p skip take rest wTake
      (insert c result.1, stepWork + result.2)


def alignedSampleChoicesCached {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (current : Vector ℚ n) : Finset C :=
  (alignedSampleChoicesCachedWork p skip take schedule current).1



/-- Construct the initial event terms once, then update the cached terms
throughout the sampler. -/
def alignedSampleChoicesIndexedWork {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (weight : Fin n → ℚ) :
    Finset C × ℕ :=
  let candidates := schedule.toFinset
  let initial := Vector.ofFn fun e =>
    weight e * ∏ c ∈ candidates, ((1-p) * skip e c + p * take e c)
  alignedSampleChoicesCachedWork p skip take schedule initial


def alignedSampleChoicesIndexed {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (weight : Fin n → ℚ) : Finset C :=
  (alignedSampleChoicesIndexedWork p skip take schedule weight).1


/-- The integer cache removes the current Bernoulli factor exactly, then
compares the two candidate sums at their common scale. -/
def alignedSampleChoicesIntegerWork {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ) :
    List C → Vector ℕ n → List C × ℕ
  | [], _ => ([], 0)
  | c :: rest, current =>
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    let work := 7 * n + 1
    if skip.toList.sum ≤ chosen.toList.sum then
      let result := alignedSampleChoicesIntegerWork denominator takeRate take rest skip
      (result.1, work + result.2)
    else
      let result := alignedSampleChoicesIntegerWork denominator takeRate take rest chosen
      (c :: result.1, work + result.2)

theorem alignedSampleChoicesIntegerWork_sublist {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (schedule : List C) (current : Vector ℕ n) :
    (alignedSampleChoicesIntegerWork denominator takeRate take schedule current).1.Sublist
      schedule := by
  induction schedule generalizing current with
  | nil => exact List.Sublist.slnil
  | cons c rest ih =>
    simp only [alignedSampleChoicesIntegerWork]
    split
    · exact (ih _).cons c
    · exact (ih _).cons_cons c

def alignedSampleChoicesIntegerLoop {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (schedule : List C) (current : Vector ℕ n) : Finset C :=
  (alignedSampleChoicesIntegerWork denominator takeRate take schedule current).1.toFinset






/-- Initialize the cache in one pass per event over a duplicate-free schedule. -/
def alignedSamplingIntegerInitial {C : Type*} {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ) (schedule : List C)
    (bound weight : Fin n → ℕ) : Vector ℕ n :=
  let skipRate := denominator - takeRate
  Vector.ofFn fun e =>
    schedule.foldl (fun product c => product * (skipRate + takeRate * take e c))
      (2 ^ (cap - bound e) * weight e)


/-- Initialize and run the integer sampler on a duplicate-free schedule. -/
def alignedSampleChoicesInteger {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ) (schedule : List C)
    (unique : schedule.Nodup) (bound weight : Fin n → ℕ) : Finset C :=
  let initial := alignedSamplingIntegerInitial denominator takeRate cap take schedule bound weight
  let result := alignedSampleChoicesIntegerWork denominator takeRate take schedule initial
  ⟨result.1, (alignedSampleChoicesIntegerWork_sublist denominator takeRate take schedule initial).nodup unique⟩







/-- A coverage event has weight one until hit. A list-cap event starts at
`2^(-bound)` and doubles for each selected member. -/
def alignedCoverCapWeight {E : Type*} (cover : E → Bool) (bound : E → ℕ) (e : E) : ℚ :=
  if cover e then 1 else 1 / (2 : ℚ) ^ bound e

def alignedCoverCapTake {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (members : E → Finset C) (e : E) (c : C) : ℚ :=
  if c ∈ members e then (if cover e then 0 else 2) else 1










/-- Generate masks with prescribed deletion and insertion counts by
enumerating only subsets of the two required sizes. -/
def alignedOwnerEditMasks {I : Type*} [Fintype I] [DecidableEq I]
    (original : Finset I) (remove add : ℕ) : Finset (Finset I) :=
  let e := alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add
  ((original.powersetCard remove).attach ×ˢ ((Finset.univ \ original).powersetCard add).attach).map
    (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem alignedOwnerEditMasks_spec {I : Type*} [Fintype I] [DecidableEq I]
    (original : Finset I) (remove add : ℕ) (mask : Finset I) :
    mask ∈ alignedOwnerEditMasks original remove add ↔
      (original \ mask).card = remove ∧ (mask \ original).card = add := by
  let e := alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add
  rw [alignedOwnerEditMasks, Finset.mem_map]
  constructor
  · rintro ⟨edits,_,rfl⟩
    exact (e.symm edits).property.2
  · intro hm
    let target : {m // AlignedOwnerMaskEligible Finset.univ original m remove add} :=
      ⟨mask, Finset.subset_univ mask, hm⟩
    refine ⟨e target, Finset.mem_product.mpr ⟨by simp, by simp⟩, ?_⟩
    exact congrArg Subtype.val (e.symm_apply_apply target)









theorem alignedOwnerTotalRelabelSites_comm {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) :
    alignedOwnerRelabelSites (fun _ => none) owner base true =
      alignedOwnerRelabelSites (fun _ => none) base owner true := by
  ext i
  simp only [alignedOwnerRelabelSites, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_true, and_true]
  tauto


private theorem alignedAllPrivateSites {I : Type*} [Fintype I] :
    alignedBasePrivateSites (fun _ : I => none) = Finset.univ := by
  ext i
  simp [alignedBasePrivateSites]

/-- Enumerate the copied bases of one sampled owner. Reject disallowed
regional masks before enumerating their labels. -/
def alignedOwnerCopies {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ) : Finset (I → Option (Bool × Bool)) :=
  let masks := (alignedOwnerEditMasks (alignedBasePrivateSites owner) d l).filter admit
  let labels (mask : masks) :=
    alignedOwnerEditedLabelings (fun _ => none) owner mask.val d l j 0
      (by intro i label h; simp at h)
      ⟨by rw [alignedAllPrivateSites]; exact Finset.subset_univ _,
        (alignedOwnerEditMasks_spec _ _ _ _).mp (Finset.mem_filter.mp mask.property).1⟩
  Finset.univ.disjiUnion labels (by
    intro m _ n _ hne
    apply Finset.disjoint_left.mpr
    intro w hm hn
    have hw₁ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hm
    have hw₂ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hn
    exact hne (Subtype.ext (hw₁.1.symm.trans hw₂.1)))

theorem alignedOwnerCopies_spec {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner word : I → Option (Bool × Bool)) (l d j : ℕ) :
    word ∈ alignedOwnerCopies admit owner l d j ↔ AlignedOwnerCopyProfile admit owner word l d j := by
  unfold alignedOwnerCopies
  refine Finset.mem_disjiUnion.trans ?_
  constructor
  · rintro ⟨mask,_,hw⟩
    obtain ⟨hm,hj,_⟩ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hw
    obtain ⟨he,ha⟩ := Finset.mem_filter.mp mask.property
    obtain ⟨hd,hl⟩ := (alignedOwnerEditMasks_spec _ _ _ _).mp he
    refine ⟨hm ▸ ha, hm ▸ hl, hm ▸ hd, ?_⟩
    rw [alignedOwnerTotalRelabelSites_comm]
    exact hj
  · rintro ⟨ha,hl,hd,hj⟩
    let mask := alignedBasePrivateSites word
    have hm : mask ∈ (alignedOwnerEditMasks (alignedBasePrivateSites owner) d l).filter admit :=
      Finset.mem_filter.mpr ⟨(alignedOwnerEditMasks_spec _ _ _ _).mpr ⟨hd,hl⟩,ha⟩
    refine ⟨⟨mask,hm⟩,Finset.mem_univ _,(alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mpr
      ⟨rfl, ?_, ?_⟩⟩
    · rw [alignedOwnerTotalRelabelSites_comm]
      exact hj
    · have he : alignedOwnerRelabelSites (fun _ => none) word owner false = ∅ := by
        ext i
        simp [alignedOwnerRelabelSites]
      simp [he]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

inductive Certificate where
  | yes
  | no
  | undecided
  deriving DecidableEq

def classifyTrial (pool cutoff minimum count : ℕ) : Certificate :=
  if minimum = 0 then .no
  else if cutoff * count < pool * minimum then .yes
  else .undecided

theorem classifyTrial_yes {pool cutoff minimum z f : ℕ}
    (bound : pool*minimum ≤ pool*z + cutoff*f)
    (h : classifyTrial pool cutoff minimum (z+f) = .yes) : 0 < z := by
  unfold classifyTrial at h
  split at h
  · contradiction
  · split at h
    next accept => exact trueCertificate_sound bound accept
    next => contradiction

theorem classifyTrial_no {pool cutoff minimum z f : ℕ}
    (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .no) : z = 0 := by
  unfold classifyTrial at h
  split at h
  next reject => exact falseCertificate_sound bound reject
  next => split at h <;> contradiction

theorem classifyTrial_charge {pool cutoff minimum z f : ℕ}
    (hcut : cutoff ≤ pool) (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .undecided) :
    pool-cutoff ≤ cutoff*f := by
  unfold classifyTrial at h
  split at h
  · contradiction
  next nonzero =>
    split at h
    · contradiction
    next undecided =>
      exact undecided_charge hcut bound (Nat.pos_of_ne_zero nonzero) (Nat.le_of_not_gt undecided)

structure EqualityState (I P : Type*) where
  active : Finset I
  marked : Finset P

namespace EqualityState

variable {I P : Type*} [DecidableEq P]

def next (pair : I → P) (classify : I → Certificate) (s : EqualityState I P) :
    EqualityState I P :=
  let marked := s.marked ∪ (s.active.filter fun i => classify i = .yes).image pair
  ⟨s.active.filter fun i => classify i = .undecided ∧ pair i ∉ marked, marked⟩

def Invariant (initial : Finset I) (pair : I → P) (z : I → ℕ)
    (s : EqualityState I P) : Prop :=
  s.active ⊆ initial ∧
  (∀ p ∈ s.marked, ∃ i ∈ initial, pair i = p ∧ 0 < z i) ∧
  (∀ i ∈ initial, 0 < z i → pair i ∈ s.marked ∨ i ∈ s.active)

omit [DecidableEq P] in
theorem initial_invariant (initial : Finset I) (pair : I → P) (z : I → ℕ) :
    Invariant initial pair z ⟨initial, ∅⟩ := by
  simp [Invariant]
  exact fun _ hi _ => hi

theorem next_invariant {initial : Finset I} {pair : I → P} {z : I → ℕ}
    {s : EqualityState I P} {classify : I → Certificate}
    (h : Invariant initial pair z s)
    (yes : ∀ i ∈ s.active, classify i = .yes → 0 < z i)
    (no : ∀ i ∈ s.active, classify i = .no → z i = 0) :
    Invariant initial pair z (next pair classify s) := by
  obtain ⟨sub, sound, complete⟩ := h
  refine ⟨fun i hi => sub (Finset.mem_filter.mp hi).1, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with old | newMarked
    · exact sound p old
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp newMarked
      have mem := Finset.mem_filter.mp hi
      exact ⟨i, sub mem.1, rfl, yes i mem.1 mem.2⟩
  · intro i hi hz
    rcases complete i hi hz with old | active
    · exact Or.inl (Finset.mem_union_left _ old)
    · by_cases marked : pair i ∈ (next pair classify s).marked
      · exact Or.inl marked
      · right
        apply Finset.mem_filter.mpr
        refine ⟨active, ?_, marked⟩
        cases state : classify i
        · exact (marked (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨active, state⟩, rfl⟩))).elim
        · exact ((Nat.ne_of_gt hz) (no i active state)).elim
        · rfl

omit [DecidableEq P] in
theorem answer_exact {initial : Finset I} {pair : I → P} {z : I → ℕ}
    {s : EqualityState I P} (h : Invariant initial pair z s) (empty : s.active = ∅) (p : P) :
    p ∈ s.marked ↔ ∃ i ∈ initial, pair i = p ∧ 0 < z i := by
  refine ⟨h.2.1 p, ?_⟩
  rintro ⟨i, hi, rfl, hz⟩
  simpa [empty] using h.2.2 i hi hz

def run (pair : I → P) (trial : ℕ → EqualityState I P → I → Certificate)
    (initial : Finset I) : ℕ → EqualityState I P
  | 0 => ⟨initial, ∅⟩
  | j+1 => let s := run pair trial initial j; next pair (trial j s) s




end EqualityState
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- The final certificate uses the smallest modular count over the unused primes. -/
def trialMinimum {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) : ℕ :=
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  score (choosePrime pool score hne)

/-- Scan one whole oracle payload per unused prime, keeping a vector
of pointwise minima. The initial vector can use the block-size cap. -/
def scanTrialMinima {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) : Vector ℕ cells :=
  trials.foldl (fun minima p =>
    let counts := read p
    Vector.ofFn fun i => min (minima.get i) (counts.get i)) initial

private theorem scanTrialMinima_get {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) (i : Fin cells) :
    (scanTrialMinima trials read initial).get i =
      trials.foldl (fun m p => min m ((read p).get i)) (initial.get i) := by
  induction trials generalizing initial with
  | nil => rfl
  | cons p rest ih =>
    unfold scanTrialMinima
    simp only [List.foldl_cons]
    rw [← scanTrialMinima, ih]
    have h : (Vector.ofFn fun j => min (initial.get j) ((read p).get j)).get i =
        min (initial.get i) ((read p).get i) := by
      change (Vector.ofFn fun j => min (initial.get j) ((read p).get j))[i.val] = _
      simp
    rw [h]

theorem scanTrialMinima_correct {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i) :
    (scanTrialMinima trials read initial).get i =
      trialMinimum trials.toFinset hne witnesses gap m := by
  rw [scanTrialMinima_get]
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let best := choosePrime trials.toFinset score hne
  have hb := choosePrime_spec trials.toFinset score hne
  have inList : best ∈ trials := List.mem_toFinset.mp hb.1
  have foldSpec (l : List ℕ) (a : ℕ) :
      let result := l.foldl (fun v p => min v ((read p).get i)) a
      result ≤ a ∧ (∀ p ∈ l, result ≤ (read p).get i) ∧
        (score best ≤ a → (∀ p ∈ l, score best ≤ (read p).get i) → score best ≤ result) := by
    induction l generalizing a with
    | nil => simp
    | cons p rest ih =>
      dsimp only
      rw [List.foldl_cons]
      obtain ⟨h₁,h₂,h₃⟩ := ih (min a ((read p).get i))
      refine ⟨h₁.trans (min_le_left _ _), ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h₁.trans (min_le_right _ _)
        · exact h₂ _ hq
      · intro ha hall
        exact h₃ (le_min ha (hall _ List.mem_cons_self))
          (fun q hq => hall q (List.mem_cons_of_mem _ hq))
  obtain ⟨_, upper, lower⟩ := foldSpec trials (initial.get i)
  change _ = score best
  apply le_antisymm
  · exact (upper best inList).trans_eq (correct best inList)
  · apply lower cap
    intro p hp
    rw [correct p hp]
    exact hb.2 p (List.mem_toFinset.mpr hp)

/-- The prime cutoff and actual modular counts discharge both count
hypotheses needed by the equality state transition. -/
theorem trialMinimum_bounds {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let mu := trialMinimum pool hne witnesses gap m
    exactWitnessCount witnesses gap ≤ mu ∧
      pool.card * mu ≤ pool.card * exactWitnessCount witnesses gap +
        cutoff * (falseWitnesses witnesses gap m).card := by
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let p := choosePrime pool score hne
  change exactWitnessCount witnesses gap ≤ score p ∧
    pool.card * score p ≤ pool.card * exactWitnessCount witnesses gap +
      cutoff * (falseWitnesses witnesses gap m).card
  have eq : score p = exactWitnessCount witnesses gap +
      (falseWitnesses witnesses gap (m*p)).card :=
    totalWitnessCount_split witnesses gap _
  have contraction := greedyPrime_contract pool hne witnesses gap m P U cutoff
    hP next prime large bound
  change pool.card * (falseWitnesses witnesses gap (m*p)).card ≤ _ at contraction
  rw [eq, Nat.mul_add]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left contraction _⟩

/-- A computable classifier stated entirely in terms of modular counts. -/
def certifyIncidence {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m cutoff : ℕ) : Certificate :=
  classifyTrial pool.card cutoff (trialMinimum pool hne witnesses gap m)
    (totalWitnessCount witnesses gap m)


/-- Use the streamed minima and the stored winning payload to classify
one cell. The caller can reuse the same two vectors for all active cells. -/
theorem scannedTrialClassification {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial previous : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i)
    (old : previous.get i = totalWitnessCount witnesses gap m)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ trials.toFinset.card)
    (prime : ∀ p ∈ trials.toFinset, p.Prime) (large : ∀ p ∈ trials.toFinset, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let certificate := classifyTrial trials.toFinset.card cutoff
      ((scanTrialMinima trials read initial).get i) (previous.get i)
    (certificate = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (certificate = .no → exactWitnessCount witnesses gap = 0) ∧
      (certificate = .undecided →
        trials.toFinset.card-cutoff ≤ cutoff*(falseWitnesses witnesses gap m).card) := by
  dsimp only
  rw [scanTrialMinima_correct trials hne read initial i witnesses gap m correct cap,
    old, totalWitnessCount_split]
  obtain ⟨hlower, hupper⟩ := trialMinimum_bounds trials.toFinset hne witnesses gap m P U cutoff
    hP next prime large bound
  exact ⟨classifyTrial_yes hupper, classifyTrial_no hlower, classifyTrial_charge hcut hlower⟩

/-- Run the certification scan against the winning modulus and its saved
payload. The remaining prime list is duplicate-free when drawn from the sieve. -/
def certifyGreedyPayload (cells cap cutoff : ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Vector Certificate cells :=
  let minima := scanTrialMinima state.remaining
    (fun p => Vector.ofFn fun i => (read (state.modulus*p))[i.val]?.getD 0)
    (Vector.replicate cells cap)
  Vector.ofFn fun i => classifyTrial state.remaining.length cutoff
    (minima.get i) (state.payload[i.val]?.getD 0)

theorem certifyGreedyPayload_sound {W : Type*} (cells cap cutoff : ℕ)
    (read : ℕ → Array ℕ) (state : GreedyPayloadState) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (P U : ℕ)
    (hne : state.remaining.toFinset.Nonempty) (distinct : state.remaining.Nodup)
    (stored : state.payload = read state.modulus)
    (correct : ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount witnesses gap m)
    (hcap : witnesses.card ≤ cap)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ p ∈ state.remaining, p.Prime) (large : ∀ p ∈ state.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let c := (certifyGreedyPayload cells cap cutoff read state).get i
    (c = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (c = .no → exactWitnessCount witnesses gap = 0) ∧
      (c = .undecided →
        state.remaining.length-cutoff ≤ cutoff*(falseWitnesses witnesses gap state.modulus).card) := by
  let asVector := fun a : Array ℕ => Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0
  have get (a : Array ℕ) : (asVector a).get i = a[i.val]?.getD 0 := by
    change (Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0)[i.val] = _
    simp
  have hlength : state.remaining.toFinset.card = state.remaining.length :=
    List.toFinset_card_of_nodup distinct
  have hlimit (m : ℕ) : totalWitnessCount witnesses gap m ≤ witnesses.card := by
    unfold totalWitnessCount
    rw [← Finset.card_filter]
    exact Finset.card_filter_le _ _
  have hi : (Vector.replicate cells cap).get i = cap := by
    change (Vector.replicate cells cap)[i.val] = _
    simp
  have h := scannedTrialClassification state.remaining hne
    (fun p => asVector (read (state.modulus*p))) (Vector.replicate cells cap)
    (asVector state.payload) i witnesses gap state.modulus P U cutoff
    (fun p _ => (get _).trans (correct _))
    (by rw [hi]; exact (hlimit _).trans hcap)
    (by rw [get, stored, correct]) hP next (by rwa [hlength])
    (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound
  have hget :
      (certifyGreedyPayload cells cap cutoff read state).get i =
        classifyTrial state.remaining.length cutoff
          ((scanTrialMinima state.remaining (fun p => asVector (read (state.modulus*p)))
            (Vector.replicate cells cap)).get i) (state.payload[i.val]?.getD 0) := by
    change (certifyGreedyPayload cells cap cutoff read state)[i.val] = _
    simp [certifyGreedyPayload, asVector]
  simpa only [hget, hlength, get] using h

/-- One stage consumes the greedy rounds' saved state directly. -/
def runGreedyCertification (cells cap cutoff rounds : ℕ) (active : List ℕ)
    (read : ℕ → Array ℕ) (start : GreedyPayloadState) : Option (Vector Certificate cells) :=
  (runGreedyPayloadRounds active read rounds start).map (certifyGreedyPayload cells cap cutoff read)




/-- Initialize the executable stage at modulus one using the verified
sieve interval and the computable per-gap trial cutoff. -/
def scheduledGreedyCertification {cells : ℕ} (threshold U gapBits cap rounds : ℕ)
    (active : Finset (Fin cells)) (read : ℕ → Array ℕ) : Option (Vector Certificate cells) :=
  let P := foldedPrimePoolStart threshold gapBits cap (rounds+1)
  runGreedyCertification cells cap (Nat.log P U) rounds ((active.sort (· ≤ ·)).map Fin.val) read
    ⟨1, foldedPrimePoolList P, read 1⟩


/-- Execute one shared certification scan at each stage before updating
the active incidences and marked pairs. -/
def runScheduledEquality {cells : ℕ} {Pair : Type*} [DecidableEq Pair]
    (threshold U gapBits cap rounds : ℕ) (pair : Fin cells → Pair)
    (read : ℕ → Array ℕ) (initial : Finset (Fin cells)) :
    ℕ → EqualityState (Fin cells) Pair
  | 0 => ⟨initial, ∅⟩
  | stages+1 =>
    let state := runScheduledEquality threshold U gapBits cap rounds pair read initial stages
    match scheduledGreedyCertification threshold U gapBits cap rounds state.active read with
    | none => state
    | some output => state.next pair output.get


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 0: abstract owner systems

An *owner system* for queries `Q` and bases `B` is the data that Plan2's anchor certificate
(`H2AnchorCert`) consumes: owner groups with compressed keys, the copy relation, the owner of
an incidence, the selector predicate and the routed groups of a query. `MixSys.Correct inc`
is exactly the three owner facts `hCopy`, `hSelect` and `hRoute` of `H2AOwnerAt` for the
incidence relation `inc`. With them `alignedCompressedOwner_sum` recovers the signed sum.

The mixture construction is assembled from local systems by three combinators. All three
preserve correctness, and their counts are explicit. Everything here is proved.

* `MixSys.pi`: the Cartesian product over the units of a site partition. Groups, keys and
  routes multiply.
* `MixSys.sigma`: the disjoint union over incidence classes (numerical profiles). The class
  of an incidence must be decided by the selector, which is why the local selectors test the
  class (the key-determines property).
* `MixSys.comap`: transport along maps of queries and bases (site equivalences and the
  capped-base subtype).
-/

namespace APSPResearch.Mix

open scoped BigOperators

universe u v

/-- An owner system for queries `Q` and bases `B`. -/
structure MixSys (Q : Type u) (B : Type v) where
  G : Type
  fG : Fintype G
  dG : DecidableEq G
  K : G → Type
  fK : ∀ g, Fintype (K g)
  copied : G → B → Prop
  key : ∀ g, B → K g
  owner : Q → B → G
  select : Q → ∀ g, K g → Prop
  route : Q → Finset G

attribute [instance] MixSys.fG MixSys.dG MixSys.fK

namespace MixSys

variable {Q : Type u} {B : Type v}

/-- The owner facts of `H2AOwnerAt` (`hCopy`, `hSelect`, `hRoute`) for the incidence `inc`. -/
def Correct (S : MixSys Q B) (inc : Q → B → Prop) : Prop :=
  (∀ q b, inc q b → S.copied (S.owner q b) b) ∧
  (∀ q g b, S.copied g b → (S.select q g (S.key g b) ↔ inc q b ∧ S.owner q b = g)) ∧
  (∀ q g k, S.select q g k → g ∈ S.route q)

/-- Number of compressed keys of group `g` (the inner dimension of its tiles). -/
def keys (S : MixSys Q B) (g : S.G) : ℕ := Fintype.card (S.K g)

/-! ## Product over units -/

/-- The Cartesian product of owner systems over a finite index type of units. -/
def pi {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) : MixSys (∀ i, Qi i) (∀ i, Bi i) where
  G := ∀ i, (S i).G
  fG := inferInstance
  dG := inferInstance
  K g := ∀ i, (S i).K (g i)
  fK _ := inferInstance
  copied g b := ∀ i, (S i).copied (g i) (b i)
  key g b i := (S i).key (g i) (b i)
  owner q b i := (S i).owner (q i) (b i)
  select q g k := ∀ i, (S i).select (q i) (g i) (k i)
  route q := Fintype.piFinset fun i => (S i).route (q i)

theorem pi_correct {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (inc : ∀ i, Qi i → Bi i → Prop)
    (h : ∀ i, (S i).Correct (inc i)) :
    (pi S).Correct (fun q b => ∀ i, inc i (q i) (b i)) := by
  refine ⟨fun q b hb i => (h i).1 _ _ (hb i), fun q g b hc => ?_, fun q g k hs => ?_⟩
  · change (∀ i, (S i).select (q i) (g i) ((S i).key (g i) (b i))) ↔
      (∀ i, inc i (q i) (b i)) ∧ (fun i => (S i).owner (q i) (b i)) = g
    constructor
    · intro hs
      have hh := fun i => ((h i).2.1 (q i) (g i) (b i) (hc i)).1 (hs i)
      exact ⟨fun i => (hh i).1, funext fun i => (hh i).2⟩
    · rintro ⟨hi, rfl⟩ i
      exact ((h i).2.1 (q i) _ (b i) (hc i)).2 ⟨hi i, rfl⟩
  · exact Fintype.mem_piFinset.mpr fun i => (h i).2.2 (q i) (g i) (k i) (hs i)



/-! ## Disjoint union over classes -/

/-- The disjoint union of owner systems over incidence classes `C`. The owner of an
incidence lives in the system of its class `cls q b`. -/
def sigma {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B) (cls : Q → B → C) :
    MixSys Q B where
  G := Σ c, (S c).G
  fG := inferInstance
  dG := inferInstance
  K g := (S g.1).K g.2
  fK _ := inferInstance
  copied g b := (S g.1).copied g.2 b
  key g b := (S g.1).key g.2 b
  owner q b := ⟨cls q b, (S (cls q b)).owner q b⟩
  select q g k := (S g.1).select q g.2 k
  route q := Finset.univ.sigma fun c => (S c).route q

theorem sigma_correct {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B)
    (cls : Q → B → C) (inc : Q → B → Prop)
    (h : ∀ c, (S c).Correct (fun q b => inc q b ∧ cls q b = c)) :
    (sigma S cls).Correct inc := by
  refine ⟨fun q b hb => (h (cls q b)).1 q b ⟨hb, rfl⟩, ?_, fun q g k hs => ?_⟩
  · rintro q ⟨c, g⟩ b hc
    change (S c).select q g ((S c).key g b) ↔
      inc q b ∧ (⟨cls q b, (S (cls q b)).owner q b⟩ : Σ c, (S c).G) = ⟨c, g⟩
    rw [(h c).2.1 q g b hc]
    constructor
    · rintro ⟨⟨hi, rfl⟩, rfl⟩
      exact ⟨hi, rfl⟩
    · rintro ⟨hi, he⟩
      cases he
      exact ⟨⟨hi, rfl⟩, rfl⟩
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (h g.1).2.2 q g.2 k hs⟩


/-! ## Transport -/

/-- Pull an owner system back along maps of queries and bases. -/
def comap {Q' : Type u} {B' : Type v} (S : MixSys Q B) (fq : Q' → Q) (fb : B' → B) :
    MixSys Q' B' where
  G := S.G
  fG := S.fG
  dG := S.dG
  K := S.K
  fK := S.fK
  copied g b := S.copied g (fb b)
  key g b := S.key g (fb b)
  owner q b := S.owner (fq q) (fb b)
  select q := S.select (fq q)
  route q := S.route (fq q)

theorem comap_correct {Q' : Type u} {B' : Type v} (S : MixSys Q B) (fq : Q' → Q)
    (fb : B' → B) (inc : Q → B → Prop) (inc' : Q' → B' → Prop)
    (hinc : ∀ q b, inc' q b ↔ inc (fq q) (fb b)) (h : S.Correct inc) :
    (S.comap fq fb).Correct inc' := by
  refine ⟨fun q b hb => h.1 _ _ ((hinc q b).1 hb), fun q g b hc => ?_,
    fun q g k hs => h.2.2 _ g k hs⟩
  change S.select (fq q) g (S.key g (fb b)) ↔ inc' q b ∧ S.owner (fq q) (fb b) = g
  rw [h.2.1 _ g _ hc, hinc]

/-- Correctness is monotone in the incidence relation only through equivalence. -/
theorem Correct.congr {S : MixSys Q B} {inc inc' : Q → B → Prop}
    (h : S.Correct inc) (he : ∀ q b, inc q b ↔ inc' q b) : S.Correct inc' := by
  have : inc = inc' := funext fun q => funext fun b => propext (he q b)
  exact this ▸ h

end MixSys
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

/-- Split a length into balanced parts, putting one extra site in each of
the first remainder parts. -/
def balancedPartSize (F N : ℕ) (part : Fin F) : ℕ :=
  N / F + if part.val < N % F then 1 else 0

theorem balancedPartSize_bounds (F N : ℕ) (part : Fin F) :
    N / F ≤ balancedPartSize F N part ∧ balancedPartSize F N part ≤ N / F + 1 := by
  unfold balancedPartSize
  split <;> omega

private theorem balancedPartIndex_lt {F N q : ℕ} (i : Fin F) :
    q*F+i.val < N ↔ q < balancedPartSize F N i := by
  have hN := Nat.div_add_mod' N F
  have hr := Nat.mod_lt N (Nat.zero_lt_of_lt i.isLt)
  rcases lt_trichotomy q (N/F) with hlt | rfl | hgt
  · have hstep := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hstep
    exact iff_of_true (by omega) (hlt.trans_le (balancedPartSize_bounds F N i).1)
  · unfold balancedPartSize
    split <;> omega
  · have hstep := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hstep
    exact iff_of_false (by omega) (not_lt_of_ge ((balancedPartSize_bounds F N i).2.trans hgt))

/-- Quotient and remainder give deterministic balanced block coordinates.
Both directions work for empty blocks and for fewer sites than parts. -/
def balancedPartsEquiv (F N : ℕ) [NeZero F] :
    Fin N ≃ Σ i : Fin F, Fin (balancedPartSize F N i) := by
  let e := Nat.divModEquiv F
  refine {
    toFun := fun x => ⟨(e x.val).2, ⟨(e x.val).1,
      (balancedPartIndex_lt (e x.val).2).mp (show e.symm (e x.val) < N by simp [x.isLt])⟩⟩
    invFun := fun y => ⟨e.symm (y.2.val,y.1), (balancedPartIndex_lt y.1).mpr y.2.isLt⟩
    left_inv := fun x => Fin.ext (e.symm_apply_apply x.val)
    right_inv := ?_ }
  intro y
  have hinj : Function.Injective (fun z : Σ i : Fin F, Fin (balancedPartSize F N i) => (z.2.val,z.1)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hi : i = i' := congrArg Prod.snd he
    subst i'
    have hj : j = j' := Fin.ext (congrArg Prod.fst he)
    subst j'
    rfl
  exact hinj (e.apply_symm_apply (y.2.val,y.1))

theorem balancedPartSize_sum (F N : ℕ) [NeZero F] :
    ∑ i : Fin F, balancedPartSize F N i = N := by
  have h := Fintype.card_congr (balancedPartsEquiv F N)
  simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm

theorem balancedPartSize_mono {F M N : ℕ} (h : M ≤ N) (i : Fin F) :
    balancedPartSize F M i ≤ balancedPartSize F N i := by
  by_contra! hbad
  have hi := (balancedPartIndex_lt (N := M) i).mpr hbad
  exact (not_lt_of_ge (le_refl _)) ((balancedPartIndex_lt (N := N) i).mp (hi.trans_le h))



/-- Assemble a locator from its independently chosen subsets in the parts. -/
def assemblePrivateSites (F N : ℕ) [NeZero F]
    (privateSites : ∀ i : Fin F, Finset (Fin (balancedPartSize F N i))) : Finset (Fin N) :=
  (Finset.univ.sigma privateSites).map (balancedPartsEquiv F N).symm.toEmbedding


/-- Each independent selection of good sets gives a different locator. -/
noncomputable def goodLocatorBand (F N : ℕ) [NeZero F]
    (good : ∀ i : Fin F, Finset (Finset (Fin (balancedPartSize F N i)))) : Finset (Finset (Fin N)) :=
  Finset.univ.image (fun sets : ∀ i, (good i : Type) =>
    assemblePrivateSites F N (fun i => (sets i).val))





/-- Count each shell or private-site channel in a joined geometric part,
with a leading unit coordinate for the exact assignment quotas. -/
def geometricAssignmentCounts {I : Type*} [Fintype I] (F : ℕ) [NeZero F] (length : I → ℕ)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (i : Fin F) : Fin (dim+1) → ℚ :=
  Fin.cases 1 (fun j => ∑ r, (((sites j r).filter fun x =>
    (balancedPartsEquiv F (length r) x).1 = i).card : ℚ))





/-- Normalize geometric counts by the ambient length per part, while
retaining the unit coordinate used by the quota constraints. -/
def normalizedGeometricCounts {I : Type*} [Fintype I] (F N : ℕ) [NeZero F]
    (length : I → ℕ) {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r)))
    (f : Fin F) : Fin (dim+1) → ℚ :=
  Fin.cases 1 (fun d => (F : ℚ)/N * geometricAssignmentCounts F length sites f d.succ)





/-- The physical shell channels are the fibers of the shell index
on resolved sites, so summing over them counts the resolved sites once. -/
def geometricShellChannels {I : Type*} (length : I → ℕ) {dim : ℕ}
    (resolved : ∀ r, Finset (Fin (length r))) (shell : ∀ r, Fin (length r) → Fin dim) :
    Fin dim → ∀ r, Finset (Fin (length r)) :=
  fun d r => (resolved r).filter (fun x => shell r x = d)



end APSP.PriceCertificate

end

section

/-! `stub_pi% @c.stmt`: the statement recorded by a packaging-time statement holder.
-/

open Lean Elab Term Meta in
elab "stub_pi% " "@" c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let ci ← getConstInfo n
  let us ← mkFreshLevelMVarsFor ci
  let ty := ci.type.instantiateLevelParams ci.levelParams us
  forallTelescope ty fun xs _ => do
    let some last := xs.back? | throwError "stub_pi%: {n} has no statement argument"
    mkForallFVars xs.pop (← inferType last)

end
