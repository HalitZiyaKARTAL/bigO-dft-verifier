import Submission.Sharp.ActionRate
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.EquivFin
import Submission.Sharp.ActionWeight

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Counting small images under a socket assignment -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {d l a b : ℕ}

abbrev Socket (d a : ℕ) := Fin d × Fin a
abbrev Matching (d a l b : ℕ) := Socket d a ↪ Socket l b

def bundle (a : ℕ) (S : Finset (Fin d)) : Finset (Socket d a) :=
  S ×ˢ (univ : Finset (Fin a))

theorem mem_bundle {S : Finset (Fin d)} {x : Socket d a} : x ∈ bundle a S ↔ x.1 ∈ S := by
  simp [bundle]

theorem size (a : ℕ) (S : Finset (Fin d)) : (bundle a S).card = S.card*a := by
  simp [bundle]

def neighbors (f : Matching d a l b) (S : Finset (Fin d)) :=
  (bundle a S).image (fun x => (f x).1)

def forbidden (d a l b j k : ℕ) : Finset (Matching d a l b) :=
  (powersetCard j univ).biUnion fun S =>
    (powersetCard k univ).biUnion fun T => hit (bundle a S) (bundle b T)

theorem neighbors_big {j k : ℕ} (hk : k ≤ l)
    {f : Matching d a l b} (avoid : f ∉ forbidden d a l b j k)
    (S : Finset (Fin d)) (hc : S.card = j) : k < (neighbors f S).card := by
  by_contra! small
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ (neighbors f S))
    small (by simpa using hk)
  apply avoid
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,fun x hx => mem_bundle.mpr (sub (mem_image_of_mem _ hx))⟩

theorem ratio_bundle (hl : 0 < l) (hb : 0 < b) (S : Finset (Fin d)) (T : Finset (Fin l)) :
    ((hit (bundle a S) (bundle b T)).card:ℝ) ≤ (Fintype.card (Matching d a l b) : ℝ) *
      ((T.card:ℝ)/l)^(S.card*a) := by
  let _ : Nonempty (Socket l b) := ⟨⟨⟨0,hl⟩,⟨0,hb⟩⟩⟩
  refine (ratio (bundle a S) (bundle b T)).trans_eq ?_
  rw [size,size]
  change _ * ((↑(T.card*b):ℝ)/Fintype.card (Fin l × Fin b))^_ = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul]
  have ne : (b:ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ ne]

theorem union_bound {I X : Type} [DecidableEq X] {S : Finset I} {A : I → Finset X} {r : ℝ}
    (bound : ∀ i ∈ S, ((A i).card:ℝ) ≤ r) :
    ((S.biUnion A).card:ℝ) ≤ (S.card:ℝ) * r := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum bound

theorem risk (d a l b j k : ℕ) (hl : 0 < l) (hb : 0 < b) :
    ((forbidden d a l b j k).card:ℝ) ≤ (Fintype.card (Matching d a l b):ℝ) *
      ((d.choose j : ℝ)*l.choose k*((k:ℝ)/l)^(j*a)) := by
  unfold forbidden
  let r := (Fintype.card (Matching d a l b):ℝ)*((k:ℝ)/l)^(j*a)
  have e (S : Finset (Fin d)) (hs : S ∈ powersetCard j univ) :
      (((powersetCard k (univ : Finset (Fin l))).biUnion
        fun T => hit (bundle a S) (bundle b T)).card:ℝ) ≤
        ((powersetCard k (univ : Finset (Fin l))).card:ℝ)*r := by
    apply union_bound
    intro T ht
    simpa only [r,(mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2] using
      ratio_bundle (a:=a) hl hb S T
  refine (union_bound e).trans_eq ?_
  rw [card_powersetCard,card_powersetCard,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin]
  unfold r
  ring
end Sampling
end
end Sharp

/-! # Existence of a left-expanding assignment -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l : ℕ}

theorem pick {I : Type} [Fintype I] (S : Finset I)
    (small : (S.card:ℝ) < (Fintype.card I:ℝ)) : ∃ i, i ∉ S := by
  have p : S.card < (univ : Finset I).card := by
    rw [card_univ]
    exact_mod_cast small
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card p
  exact ⟨i,hi⟩

abbrev Checks (l : ℕ) := Matching (2*l) 8 l 16

def radius (l : ℕ) := l / 10000000

def Expands (f : Checks l) : Prop :=
  ∀ S : Finset (Fin (2*l)), S.card ≤ 16*radius l → 5*S.card ≤ (neighbors f S).card

theorem base_sum (n : ℕ) : ∑ j ∈ range n, (1/4:ℝ)^(j+1) < 1 := by
  simp only [pow_succ,← sum_mul]
  have h := geom_sum_mul (1/4:ℝ) n
  have p : 0 < (1/4:ℝ)^n := by positivity
  linarith

theorem expands (l : ℕ) (hl : 0 < l) : ∃ f : Checks l, Expands f := by
  let R := 16*radius l
  let B (j : ℕ) := forbidden (2*l) 8 l 16 (j+1) (5*(j+1))
  have h (j : ℕ) (hj : j ∈ range R) : 10000*(j+1) ≤ 2*l := by
    have z : j < 16*(l/10000000) := mem_range.mp hj
    omega
  have ne : Nonempty (Checks l) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Socket,Fintype.card_prod,Fintype.card_fin]
    omega
  have u : (((range R).biUnion B).card:ℝ) < (Fintype.card (Checks l):ℝ) := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    have pos : 0 < (Fintype.card (Checks l):ℝ) := by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ ∑ j ∈ range R, (Fintype.card (Checks l):ℝ)*(1/4:ℝ)^(j+1) := by
        refine sum_le_sum fun j hj => ?_
        exact (risk (2*l) 8 l 16 (j+1) (5*(j+1)) hl (by decide)).trans
          (mul_le_mul_of_nonneg_left (incidence_bound l (j+1) (by omega) (h j hj)) pos.le)
      _ < _ := by rw [← mul_sum]; exact mul_lt_of_lt_one_right pos (base_sum R)
  obtain ⟨f,hf⟩ := pick _ u
  refine ⟨f,?_⟩
  intro S hs
  cases hc : S.card with
  | zero => simp
  | succ j =>
    have hj := mem_range.mpr (show j < R by unfold R; omega)
    have low := h j hj
    have bad : f ∉ B j := fun e => hf (mem_biUnion.mpr ⟨j,hj,e⟩)
    exact (neighbors_big (by omega : 5*(j+1) ≤ l) bad S hc).le
end Sampling
end
end Sharp

/-! # Bounded-degree relation with no large empty rectangle -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l : ℕ}

def degree : ℕ := 400000000000000

abbrev Edges (l : ℕ) := Matching l degree l degree

def NoHole (e : Edges l) : Prop :=
  ∀ S T : Finset (Fin l), (∀ x, x.1 ∈ S → (e x).1 ∈ T → False) →
    S.card ≤ 2 * radius l ∨ T.card ≤ 2 * radius l

private theorem subset_bound (l k : ℕ) : (l.choose k : ℝ) ≤ Real.exp l := by
  calc
    _ ≤ (2:ℝ)^l := by exact_mod_cast Nat.choose_le_two_pow l k
    _ ≤ Real.exp 1 ^ l := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]

private theorem exponent (l s : ℝ) (hl : 0 < l) (h : l ≤ 10000000*s) :
    l+l+s*400000000000000*(-s/l) < 0 := by
  have u : l^2 ≤ (10000000*s)^2 := pow_le_pow_left₀ hl.le h 2
  field_simp
  nlinarith

private theorem hole_bound (l s : ℕ) (hl : 0 < l) (h : l ≤ 10000000*s) (hs : s ≤ l) :
    (l.choose s:ℝ)*l.choose (l-s)*(((l-s:ℕ):ℝ)/l)^(s*degree) < 1 := by
  have pos : 0 < (l:ℝ) := by positivity
  have h' : ((l-s:ℕ):ℝ)/l ≤ Real.exp (-(s:ℝ)/l) := by
    rw [Nat.cast_sub hs,sub_div,div_self pos.ne',neg_div]
    linarith [Real.add_one_le_exp (-((s:ℝ)/l))]
  refine lt_of_le_of_lt (mul_le_mul
    (mul_le_mul (subset_bound l s) (subset_bound l (l-s)) (by positivity)
      (Real.exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) h' (s*degree))
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  unfold degree
  push_cast
  exact exponent _ _ pos (by exact_mod_cast h)

theorem noHole (l : ℕ) (hl : 0 < l) : ∃ e : Edges l, NoHole e := by
  let s := 2 * radius l + 1
  have hs : s ≤ l := by unfold s radius; omega
  have big : l ≤ 10000000*s := by unfold s radius; omega
  have pos : 0 < (Fintype.card (Edges l):ℝ) := by
    let _ : Nonempty (Edges l) := ⟨Function.Embedding.refl _⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨e,avoid⟩ := pick _ ((risk l degree l degree s (l-s) hl (by unfold degree; omega)).trans_lt
    (mul_lt_of_lt_one_right pos (hole_bound l s hl big hs)))
  refine ⟨e,?_⟩
  intro S T he
  by_contra! bad
  obtain ⟨U,_,sub,card⟩ := exists_subsuperset_card_eq (empty_subset S)
    (by simp : (∅ : Finset (Fin l)).card ≤ s) (show s ≤ S.card from bad.1)
  have large := neighbors_big (Nat.sub_le l s) avoid U card
  have dis : Disjoint (neighbors e U) T := by
    apply disjoint_left.mpr
    intro j hj ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact he _ (sub (mem_bundle.mp hx)) ht
  have le := card_le_univ (neighbors e U ∪ T)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at le
  have st : s ≤ T.card := bad.2
  omega
end Sampling
end
end Sharp

/-! # Local detection by a sparse binary syndrome -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {l : ℕ}
open Binary

def syndrome (h : Checks l) (x : Cube (2*l)) : Cube l :=
  fun j => ∑ u : Socket (2*l) 8, if (h u).1 = j then x u.1 else 0

theorem syndrome_add (h : Checks l) (x y : Cube (2*l)) :
    syndrome h (x+y) = syndrome h x + syndrome h y := by
  funext i
  simp only [Pi.add_apply,syndrome,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  split <;> simp

@[simp] theorem syndrome_zero (h : Checks l) : syndrome h 0 = 0 := by
  funext j
  simp [syndrome]

def incidences (h : Checks l) (x : Cube (2*l)) (j : Fin l) :=
  (bundle 8 (mask x)).filter (fun u => (h u).1 = j)

theorem syndrome_card (h : Checks l) (x : Cube (2*l)) (j : Fin l) :
    syndrome h x j = ((incidences h x j).card : ZMod 2) := by
  have e : bundle 8 (mask x) =
      univ.filter (fun u : Socket (2*l) 8 => x u.1 ≠ 0) := by
    ext u
    simp [mem_bundle]
  unfold syndrome incidences
  rw [e,card_filter,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : x u.1 = 0
  · simp [h]
  · simp [dichotomy _ h]

theorem support (h : Checks l) (x : Cube (2*l)) :
    mask (syndrome h x) ⊆ neighbors h (mask x) := by
  intro j hj
  by_contra out
  have hv : incidences h x j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact out (mem_image.mpr ⟨u,mem_filter.mp hu⟩)
  have e := mem_mask.mp hj
  rw [syndrome_card,hv,card_empty,Nat.cast_zero] at e
  exact e rfl

theorem detect {h : Checks l} (good : Expands h) (x : Cube (2*l))
    (small : wt x ≤ 16 * radius l) : 2 * wt x ≤ wt (syndrome h x) := by
  let U := neighbors h (mask x)
  have bound (j : Fin l) (hj : j ∈ U) :
      2 ≤ (incidences h x j).card + if syndrome h x j ≠ 0 then 1 else 0 := by
    have u : 0 < (incidences h x j).card := by
      obtain ⟨v,hv,e⟩ := mem_image.mp hj
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
    by_cases r : (incidences h x j).card = 1
    · simp [syndrome_card,r]
    · split <;> omega
  have m := sum_le_sum bound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at m
  have p : (∑ j ∈ U, (incidences h x j).card) ≤ (bundle 8 (mask x)).card := by
    unfold incidences
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [size] at p
  have t : (U.filter (fun j => syndrome h x j ≠ 0)).card ≤ (mask (syndrome h x)).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have g : 5*(mask x).card ≤ U.card := good _ small
  unfold wt
  omega
end Sampling
end
end Sharp

/-! # A linear-sized list of exceptional ordered pairs -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {d l a b : ℕ}
open Binary

def Separate (e : Edges l) (s t : Cube l) : Prop :=
  ∀ u, s u.1 ≠ 0 → t (e u).1 ≠ 0 → False
variable {e : Edges l} {s t u : Cube l}

theorem noRectangle (g : NoHole e) (st : Separate e s t) :
    wt s ≤ 2*radius l ∨ wt t ≤ 2*radius l :=
  g (mask s) (mask t) fun x h k => st x (mem_mask.mp h) (mem_mask.mp k)

@[simp] theorem sep_left (e : Edges l) (s : Cube l) : Separate e 0 s := by
  intro _ h
  exact False.elim (h rfl)

@[simp] theorem sep_right (e : Edges l) (s : Cube l) : Separate e s 0 := by
  intro _ _ h
  exact h rfl

theorem Separate.add_left (hs : Separate e s u) (ht : Separate e t u) :
    Separate e (s+t) u := by
  intro x h k
  apply h
  have es := not_not.mp (fun p => hs x p k)
  have et := not_not.mp (fun p => ht x p k)
  simp [es,et]

theorem Separate.add_right (hs : Separate e u s) (ht : Separate e u t) :
    Separate e u (s+t) := by
  intro x h k
  apply k
  have es := not_not.mp (hs x h)
  have et := not_not.mp (ht x h)
  simp [es,et]

theorem Separate.plus_left (hs : Separate e t u) : Separate e (s+t) u ↔ Separate e s u :=
  ⟨fun h => by simpa [cancel_right] using h.add_left hs,fun h => h.add_left hs⟩

theorem Separate.plus_right (hs : Separate e u t) : Separate e u (s+t) ↔ Separate e u s :=
  ⟨fun h => by simpa [cancel_right] using h.add_right hs,fun h => h.add_right hs⟩

def invert (h : Checks l) : Socket (2*l) 8 ≃ Socket l 16 :=
  Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h.injective,by simp only [Socket,Fintype.card_prod,Fintype.card_fin]; omega⟩)

def links (h : Checks l) (e : Edges l) :=
  univ.image fun x : Socket l degree × Fin 16 × Fin 16 =>
    (((invert h).symm (x.1.1,x.2.1)).1, ((invert h).symm ((e x.1).1,x.2.2)).1)

def diag (d : ℕ) := univ.image fun i : Fin d => (i,i)

def graph (h : Checks l) (e : Edges l) := links h e ∪ diag (2*l)

def linksConstant := degree * 16 * 16 + 1

theorem graph_bound (h : Checks l) (e : Edges l) :
    (graph h e).card ≤ (2*l)*linksConstant := by
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp only [card_univ,Socket,Fintype.card_prod,Fintype.card_fin,linksConstant]
  nlinarith [Nat.zero_le (l*degree)]

theorem diagonal (h : Checks l) (e : Edges l) (i : Fin (2*l)) : (i,i) ∈ graph h e :=
  mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem incidence (h : Checks l) {i : Fin (2*l)} {j : Fin l}
    (hij : syndrome h (bit i) j ≠ 0) : ∃ a : Fin 16, ((invert h).symm (j,a)).1 = i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (support h _ (mem_mask.mpr hij))
  have e : x.1 = i := by simpa [bit_mask] using mem_bundle.mp hx
  refine ⟨(h x).2,?_⟩
  change ((invert h).symm ((invert h) x)).1 = _
  exact (congrArg Prod.fst ((invert h).symm_apply_apply x)).trans e

theorem commute_away {h : Checks l} {i j : Fin (2*l)}
    (away : (i,j) ∉ graph h e) : Separate e (syndrome h (bit i)) (syndrome h (bit j)) := by
  intro x u v
  obtain ⟨a,ha⟩ := incidence h u
  obtain ⟨b,hb⟩ := incidence h v
  exact away (mem_union_left _ (mem_image.mpr ⟨(x,a,b),mem_univ _,Prod.ext ha hb⟩))
end Sampling
end
end Sharp
