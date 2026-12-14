/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Routing

noncomputable section
open scoped Classical
namespace Boost.Raw
open Finset

variable {l n d j : ℕ} {D : Domain} (C : Cover l D)

abbrev Map (C : Cover l D) := Fin C.maps → D.W → ZMod C.p

def label (m : Map C) (μ : Sequence C j) (x : Fin j → D.W) : Fin j → ZMod C.p :=
  fun k => m (μ k) (x k)

def source (D : Domain) (x : Fin j → D.W) := ∀ k, x k ∈ D.src

def fits (m : Map C) (μ : Sequence C j) (G : Rows C.p j d)
    (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) (x : Fin j → D.W) (a : Fin n) : Prop :=
  a ∈ S ∧ source D x ∧ label C m μ x = hash G (V a)

def aggregate (m : Map C) (μ : Sequence C j) (G : Rows C.p j d)
    (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) (f : Fin n → ℤ) (x : Fin j → D.W) : ℤ :=
  ∑ a, if fits C m μ G S V x a then f a else 0

theorem src (m : Map C) (μ : Sequence C j) (G : Rows C.p j d)
    (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) (f : Fin n → ℤ) (x : Fin j → D.W)
    (hne : aggregate C m μ G S V f x ≠ 0) : ∀ k, x k ∈ D.src := by
  by_contra h
  exact hne (by simp [aggregate, fits, source, h])

variable (T : Trial n d) (G : Rows C.p j d) (q : Request C n j)

theorem record_iff (a b : Fin n) (x y : Fin j → D.W) :
    (a, b, x, y) ∈ records C T G q ↔ (∀ k, D.add (x k) (y k) (q.2.2 k)) ∧
      fits C C.left q.1 G T.Ls T.L x a ∧ fits C C.right q.1 G T.Rs T.R y b := by
  rw [mem_records]
  constructor
  · rintro ⟨ha, hb, hall⟩
    exact ⟨fun k => (hall k).2.2.1,
      ⟨ha, fun k => (hall k).1, funext fun k => (hall k).2.2.2.1⟩,
      ⟨hb, fun k => (hall k).2.1, funext fun k => (hall k).2.2.2.2⟩⟩
  · rintro ⟨hd, ⟨ha, hx, hl⟩, ⟨hb, hy, hr⟩⟩
    exact ⟨ha, hb, fun k => ⟨hx k, hy k, hd k, congrFun hl k, congrFun hr k⟩⟩

theorem pair_prod (f g : Fin n → ℤ) (x y : Fin j → D.W) :
    (if ∀ k, D.add (x k) (y k) (q.2.2 k) then
      aggregate C C.left q.1 G T.Ls T.L f x * aggregate C C.right q.1 G T.Rs T.R g y else 0) =
    ∑ a : Fin n, ∑ b : Fin n, if (a,b,x,y) ∈ records C T G q then f a * g b else 0 := by
  by_cases h : ∀ k, D.add (x k) (y k) (q.2.2 k)
  · rw [if_pos h, aggregate, aggregate, sum_mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hl : fits C C.left q.1 G T.Ls T.L x a <;>
      by_cases hr : fits C C.right q.1 G T.Rs T.R y b <;>
      simp [record_iff, h, hl, hr]
  · simp [record_iff, h]

theorem swap {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (F : A → B → X → Y → ℤ) :
    (∑ a, ∑ b, ∑ x, ∑ y, F a b x y) = ∑ x, ∑ y, ∑ a, ∑ b, F a b x y := by
  have ha (a : A) : (∑ b, ∑ x, ∑ y, F a b x y) = ∑ x, ∑ b, ∑ y, F a b x y := sum_comm
  have hb (a : A) (x : X) : (∑ b, ∑ y, F a b x y) = ∑ y, ∑ b, F a b x y := sum_comm
  simp_rw [ha, hb]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem conv_eq (f g : Fin n → ℤ) {μ : Sequence C j} (hμ : q.1 = μ) :
    D.conv (aggregate C C.left μ G T.Ls T.L f) (aggregate C C.right μ G T.Rs T.R g) q.2.2 =
    channel C T G q f g := by
  subst μ
  have hch : channel C T G q f g =
      ∑ r : Record D n j, if r ∈ records C T G q then f r.1 * g r.2.1 else 0 := by
    let _ : DecidablePred (fun r => r ∈ records C T G q) := fun r => Finset.decidableMem r _
    simpa only [channel, filter_mem_eq_inter, univ_inter] using
      sum_filter (s := univ) (fun r => r ∈ records C T G q) (fun r => f r.1 * g r.2.1)
  rw [hch]
  simp only [Domain.conv, pair_prod, Record, Fintype.sum_prod_type]
  exact (swap fun (a b : Fin n) (x y : Fin j → D.W) =>
    if (a,b,x,y) ∈ records C T G q then f a * g b else 0).symm

variable [NeZero C.p]

def lookup (G : Rows C.p j d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
    (f : Fin n → ℤ) (key : ℕ) : ℤ :=
  ∑ a, if Radix.code (hash G (V a)) = key then if a ∈ S then f a else 0 else 0

def hist (G : Rows C.p j d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
    (f : Fin n → ℤ) : Val := .arr fun key => .num (lookup C G S V f key)

theorem lookup_eq (m : Map C) (μ : Sequence C j) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
    (f : Fin n → ℤ) (x : Fin j → D.W) :
    (if source D x then lookup C G S V f (Radix.code (label C m μ x)) else 0) =
      aggregate C m μ G S V f x := by
  by_cases hx : source D x
  · rw [if_pos hx, lookup, aggregate]
    apply sum_congr rfl
    intro a _
    by_cases hl : label C m μ x = hash G (V a)
    · simp [fits, hx, hl]
    · simp [fits, hx, hl, Radix.code_injective.eq_iff, Ne.symm hl]
  · simp [aggregate, fits, hx]

end Boost.Raw
