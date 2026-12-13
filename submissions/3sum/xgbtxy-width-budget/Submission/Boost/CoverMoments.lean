/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverRank
import Submission.ThreeSum.Greedy
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open scoped Classical
open Finset ThreeSum.HashFamily ThreeSum.TernaryCoverHashes
namespace Boost.Cone

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m p : ℕ} [Fact p.Prime]

def hitCount (s t : ZMod p) (w : MapSpace m p) :=
  incidenceCount (event (m := m) s t) w

theorem first_moment (s t : ZMod p) :
    p^2 * (∑ w : MapSpace m p, hitCount s t w) =
      Fintype.card (Edge m) * Fintype.card (MapSpace m p) := by
  unfold hitCount
  rw [sum_incidenceCount, mul_sum, ← card_univ]
  exact sum_const_nat (fun e _ => event_size s t e)

theorem joint_charge (hp : 110 < p) (s t : ZMod p) (e d : Edge m) :
    p^4 * (event s t e ∩ event s t d).card ≤ Fintype.card (MapSpace m p) +
      (if d ∈ partners p e then p * Fintype.card (MapSpace m p) else 0) +
      (if d = e then p^2 * Fintype.card (MapSpace m p) else 0) := by
  by_cases he : d = e
  · subst d
    rw [inter_self, if_pos rfl, show p^4 = p^2 * p^2 by ring, mul_assoc, event_size]
    exact Nat.le_add_left _ _
  rw [if_neg he, add_zero]
  by_cases ho : d ∈ partners p e
  · rw [if_pos ho, show p^4 = p * p^3 by ring, mul_assoc]
    exact (Nat.mul_le_mul_left _ (rank_three hp s t he)).trans (Nat.le_add_left _ _)
  · rw [if_neg ho, add_zero, rank_four hp s t he ho]

theorem second_moment (hp : 110 < p) (s t : ZMod p)
    (hdiag : p^2 ≤ Fintype.card (Edge m))
    (hproj : 62^2 * 2^(1372000*(120*m)) * p ≤ Fintype.card (Edge m)) :
    p^4 * (∑ w : MapSpace m p, hitCount s t w ^ 2) ≤
      3 * (Fintype.card (Edge m))^2 * Fintype.card (MapSpace m p) := by
  let N := Fintype.card (Edge m)
  let W := Fintype.card (MapSpace m p)
  have hrow (e : Edge m) : (∑ d : Edge m, p^4 * (event s t e ∩ event s t d).card) ≤
      N * W + N * W + N * W := by
    have h := sum_le_sum (s := univ) (fun d _ => joint_charge hp s t e d)
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
      sum_ite_eq', if_pos (mem_univ _), Fintype.sum_ite_mem (partners p e)
        (fun _ => p * Fintype.card (MapSpace m p)),
      sum_const, smul_eq_mul, ← mul_assoc] at h
    have hb := (Nat.mul_le_mul_right p (partners_card hp e)).trans hproj
    exact h.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hb))
      (Nat.mul_le_mul_right _ hdiag))
  unfold hitCount
  rw [sum_incidenceCount_sq, mul_sum]
  calc
    _ ≤ ∑ _e : Edge m, (N*W + N*W + N*W) := by
      refine sum_le_sum (fun e _ => ?_)
      rw [mul_sum]
      exact hrow e
    _ = _ := by rw [sum_const, smul_eq_mul, card_univ]; unfold N W; ring

theorem support_arithmetic {Ω : Type} [Fintype Ω] [Nonempty Ω] {N q : ℕ}
    (hN : 0 < N) (f : Ω → ℕ)
    (hfirst : q^2 * (∑ w, f w) = N * Fintype.card Ω)
    (hsecond : q^4 * (∑ w, f w^2) ≤ 3 * N^2 * Fintype.card Ω) :
    Fintype.card Ω ≤ 3 * (univ.filter (fun w => f w ≠ 0)).card := by
  let S := univ.filter (fun w => f w ≠ 0)
  have hs : ∑ w ∈ S, f w = ∑ w, f w := by
    unfold S
    rw [sum_filter]
    exact sum_congr rfl (fun w _ => by by_cases hw : f w = 0 <;> simp [hw])
  have hsq : ∑ w ∈ S, f w^2 ≤ ∑ w, f w^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  rw [hs, Nat.cast_id] at h
  have h' := h.trans (Nat.mul_le_mul_left _ hsq)
  apply Nat.le_of_mul_le_mul_left (c := N^2 * Fintype.card Ω) _
    (Nat.mul_pos (Nat.pow_pos hN) Fintype.card_pos)
  calc
    _ = (N * Fintype.card Ω)^2 := by ring
    _ = q^4 * (∑ w, f w)^2 := by rw [← hfirst]; ring
    _ ≤ q^4 * (S.card * ∑ w, f w^2) := Nat.mul_le_mul_left _ h'
    _ = S.card * (q^4 * ∑ w, f w^2) := mul_left_comm ..
    _ ≤ S.card * (3*N^2*Fintype.card Ω) := Nat.mul_le_mul_left _ hsecond
    _ = _ := by unfold S; ring

def outHash (w : MapSpace m p) (z : Word m) : ZMod p :=
  linearHash (outputVector (labelVec p z)) w

def load (u : ZMod p) (w : MapSpace m p) :=
  ((typed m counts).filter (fun z => outHash w z = u)).card

theorem load_sum (u : ZMod p) :
    p * (∑ w : MapSpace m p, load u w) = (typed m counts).card * Fintype.card (MapSpace m p) := by
  unfold load
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  refine sum_const_nat (fun z _ => ?_)
  have hh := target_count (labelVec p z) u
  rw [ZMod.card, card_filter] at hh
  exact hh

def coversPair (w : MapSpace m p) (ab : ZMod p × ZMod p) : Prop :=
  hitCount ab.1 ab.2 w ≠ 0 ∧ load (ab.1 + ab.2) w ≤ 2^(819548*(120*m))

theorem cover_frequency (hp : 110 < p)
    (hdiag : p^2 ≤ Fintype.card (Edge m))
    (hproj : 62^2 * 2^(1372000*(120*m)) * p ≤ Fintype.card (Edge m))
    (hload : 6 * (typed m counts).card ≤ p * 2^(819548*(120*m))) (ab : ZMod p × ZMod p) :
    Fintype.card (MapSpace m p) ≤ 6 * (univ.filter (fun w : MapSpace m p => coversPair w ab)).card := by
  let u := ab.1 + ab.2
  let cap := 2^(819548*(120*m))
  let heavy := univ.filter fun w : MapSpace m p => cap < load u w
  have hN : 0 < Fintype.card (Edge m) := (Nat.pow_pos (by omega : 0 < p)).trans_le hdiag
  have hs := support_arithmetic hN (hitCount (m := m) ab.1 ab.2)
    (first_moment ab.1 ab.2) (second_moment hp ab.1 ab.2 hdiag hproj)
  have hh : 6 * heavy.card ≤ Fintype.card (MapSpace m p) := by
    have ht : heavy.card * cap ≤ ∑ w : MapSpace m p, load u w := by
      rw [← sum_const_nat (f := fun _ => cap) (s := heavy) (fun _ _ => rfl)]
      exact (sum_le_sum (g := load u) (fun _ hw => (mem_filter.mp hw).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    apply Nat.le_of_mul_le_mul_left (c := p*cap) _
      (Nat.mul_pos (by omega) (by unfold cap; positivity))
    calc
      _ = 6 * (p * (heavy.card * cap)) := by ring
      _ ≤ 6 * (p * ∑ w : MapSpace m p, load u w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
      _ = 6 * (typed m counts).card * Fintype.card (MapSpace m p) := by rw [load_sum, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hload
  have hsub : (univ.filter fun w : MapSpace m p => hitCount ab.1 ab.2 w ≠ 0) ⊆
      (univ.filter fun w => coversPair w ab) ∪ heavy := by
    intro w hw
    by_cases h : load u w ≤ cap
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  omega

end Boost.Cone
