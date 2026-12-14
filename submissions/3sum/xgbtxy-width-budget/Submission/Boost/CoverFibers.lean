/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverEdges

noncomputable section
open scoped Classical
open Finset
namespace Boost.Cone

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m p : ℕ}

theorem weighted_edges (S : Finset (Edge m)) (f : Fin (length m) → Cell → ℕ) (v : ℕ)
    (hv : ∀ e ∈ S, (∏ i, f i (e.val i)) = v) : S.card * v ≤ ∏ i, ∑ c, f i c := by
  rw [Fintype.prod_sum, ← sum_const_nat hv]
  have hi : Set.InjOn (fun e : Edge m => e.val) ↑S := fun _ _ _ _ h => Subtype.ext h
  have he := sum_image (f := fun w : Fin (length m) → Cell => ∏ i, f i (w i)) hi
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem pure_bound (S : Finset (Edge m)) (side : Cell → Letter)
    (hs : ∀ a, (∑ c, if side c = a then cellFreq c else 0) = ends a)
    (w : Word m) (hw : w ∈ typed m ends) (he : ∀ e ∈ S, ∀ i, side (e.val i) = w i) :
    S.card ≤ 2^(1372000*(120*m)) := by
  let f := fun i c => if side c = w i then cellFreq c else 0
  have hv (e : Edge m) (he' : e ∈ S) :
      (∏ i, f i (e.val i)) = (∏ a, edgeMult a ^ counts a)^m := by
    have hf (i : Fin (length m)) : f i (e.val i) = edgeMult (targetWord e i) := by
      rw [show f i (e.val i) = _ from if_pos (he e he' i)]
      rfl
    simp_rw [hf]
    exact typed_prod (edge_target e) edgeMult
  have hb := weighted_edges S f _ hv
  have hf (i : Fin (length m)) : (∑ c, f i c) = ends (w i) := hs (w i)
  simp_rw [hf] at hb
  rw [typed_prod hw ends] at hb
  have hc := Nat.pow_le_pow_left pure_numeric m
  rw [mul_pow, ← pow_mul 2, mul_assoc] at hc
  have hp : ∀ i, 0 < edgeMult i := by decide +kernel
  exact Nat.le_of_mul_le_mul_right (hb.trans hc)
    (Nat.pow_pos (prod_pos fun i _ => Nat.pow_pos (hp i)))

theorem mixedCost_bound : ∀ c, mixedCost (cellOut c) ≤
    1 + (if cellL c = 0 then 128 else 0) + (if cellR c = 0 then 128 else 0) := by
  decide +kernel

theorem mixed_partition (S : Finset Cell) (hl : Set.InjOn cellL ↑S) (hr : Set.InjOn cellR ↑S) :
    (∑ c ∈ S, mixedCost (cellOut c)) ≤ 270 := by
  have hc : S.card ≤ 14 := by
    simpa using card_le_card_of_injOn cellL (t := univ) (fun _ _ => mem_univ _) hl
  have hzero (side : Cell → Letter) (hs : Set.InjOn side ↑S) :
      (∑ c ∈ S, if side c = 0 then 128 else 0 : ℕ) ≤ 128 := by
    have hn : (S.filter (fun c => side c = 0)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      obtain ⟨hb, hb'⟩ := mem_filter.mp hb
      exact hs ha hb (ha'.trans hb'.symm)
    rw [← sum_filter, sum_const, smul_eq_mul]
    omega
  have hh := sum_le_sum (s := S) (fun c _ => mixedCost_bound c)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hh
  have h1 := hzero _ hl
  have h2 := hzero _ hr
  omega

variable [Fact p.Prime]

def labelVec (p : ℕ) (w : Word m) (i : Fin (length m)) : ZMod p := label (w i)

def project (b c : ZMod p) (d : Cell) : ZMod p :=
  b * (label (cellL d) : ZMod p) + c * (label (cellR d) : ZMod p)

theorem mixed_digit (hp : 110 < p) {b c : ZMod p} (hb : b ≠ 0) (hc : c ≠ 0) (v : ZMod p) :
    (∑ d, if project b c d = v then mixedCost (cellOut d) else 0) ≤ 270 := by
  rw [← sum_filter]
  apply mixed_partition
  · intro d hd e he h
    have hp' := (mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm
    unfold project at hp'
    rw [h] at hp'
    exact cell_inj _ _ h (cast_inj hp (mul_left_cancel₀ hc (add_left_cancel hp')))
  · intro d hd e he h
    have hp' := (mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm
    unfold project at hp'
    rw [h] at hp'
    exact cell_inj _ _ (cast_inj hp (mul_left_cancel₀ hb (add_right_cancel hp'))) h

theorem mixed_bound (hp : 110 < p) (S : Finset (Edge m)) {b c : ZMod p}
    (hb : b ≠ 0) (hc : c ≠ 0) (w : Fin (length m) → ZMod p)
    (he : ∀ e ∈ S, ∀ i, project b c (e.val i) = w i) :
    S.card ≤ 2^(1372000*(120*m)) := by
  let f := fun i d => if project b c d = w i then mixedCost (cellOut d) else 0
  have hv (e : Edge m) (he' : e ∈ S) :
      (∏ i, f i (e.val i)) = (∏ a, mixedCost a ^ counts a)^m := by
    have hf (i : Fin (length m)) : f i (e.val i) = mixedCost (targetWord e i) :=
      if_pos (he e he' i)
    simp_rw [hf]
    exact typed_prod (edge_target e) mixedCost
  have h := weighted_edges S f _ hv
  have hh : (∏ i, ∑ d, f i d) ≤ 270 ^ length m := by
    have h' := prod_le_prod' (s := univ) (fun i _ => mixed_digit hp hb hc (w i))
    simpa only [prod_const, card_univ, Fintype.card_fin] using h'
  have hn := Nat.pow_le_pow_left mixed_numeric m
  rw [← pow_mul 270, mul_pow, ← pow_mul 2, mul_assoc] at hn
  have hp' : ∀ i, 0 < mixedCost i := by decide +kernel
  exact (Nat.le_of_mul_le_mul_right ((h.trans hh).trans hn)
    (Nat.pow_pos (prod_pos fun i _ => Nat.pow_pos (hp' i)))).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))

def shared (e : Edge m) (b c : ZMod p) : Finset (Edge m) :=
  univ.filter fun d => ∀ i, project b c (d.val i) = project b c (e.val i)

theorem shared_bound (hp : 110 < p) (e : Edge m) {b c : ZMod p} (hn : ¬(b=0 ∧ c=0)) :
    (shared e b c).card ≤ 2^(1372000*(120*m)) := by
  by_cases hb : b = 0
  · have hc : c ≠ 0 := fun h => hn ⟨hb,h⟩
    apply pure_bound _ cellR cell_right (rightWord e) (edge_right e)
    intro d hd i
    have hh := (mem_filter.mp hd).2 i
    simp only [project, hb, zero_mul, zero_add] at hh
    exact cast_inj hp (mul_left_cancel₀ hc hh)
  by_cases hc : c = 0
  · apply pure_bound _ cellL cell_left (leftWord e) (edge_left e)
    intro d hd i
    have hh := (mem_filter.mp hd).2 i
    simp only [project, hc, zero_mul, add_zero] at hh
    exact cast_inj hp (mul_left_cancel₀ hb hh)
  exact mixed_bound hp _ hb hc (fun i => project b c (e.val i))
    (fun _ hd => (mem_filter.mp hd).2)

end Boost.Cone
