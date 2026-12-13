/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverFibers
import Submission.ThreeSum.TernaryCoverHashes

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryCoverHashes
namespace Boost.Cone

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section Field

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]

theorem four_count (x y u v : ι → K) (s t : K)
    (h : ∀ b c : K, (∀ i, b*x i + c*y i = b*u i + c*v i) → b=0 ∧ c=0) :
    Fintype.card K ^ 4 * (pairEvent x y s t ∩ pairEvent u v s t).card =
      Fintype.card (Coordinate ι → K) := by
  have hi : LinearIndependent K ![leftVector x, rightVector y, leftVector u, rightVector v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have he (i : Coordinate ι) :
        g 0 * leftVector x i + g 1 * rightVector y i +
          g 2 * leftVector u i + g 3 * rightVector v i = 0 := by
      simpa [Fin.sum_univ_succ, add_assoc] using congrFun hg i
    have h02 : g 0 + g 2 = 0 := by simpa [leftVector, rightVector] using he (.inr false)
    have h13 : g 1 + g 3 = 0 := by simpa [leftVector, rightVector] using he (.inr true)
    obtain ⟨h0,h1⟩ := h (g 0) (g 1) (fun i => by
      have he' : g 0 * x i + g 1 * y i + g 2 * u i + g 3 * v i = 0 := he (.inl i)
      linear_combination he' - u i * h02 - v i * h13)
    have h2 : g 2 = 0 := by simpa [h0] using h02
    have h3 : g 3 = 0 := by simpa [h1] using h13
    fin_cases j <;> simp [h0,h1,h2,h3]
  have he : pairEvent x y s t ∩ pairEvent u v s t = univ.filter (fun w =>
      ThreeSum.HashFamily.hashMap ![leftVector x, rightVector y, leftVector u, rightVector v] w =
        ![s,t,s,t]) := by
    ext w
    simp only [pairEvent, mem_inter, mem_filter, mem_univ, true_and]
    rw [funext_iff]
    simp [linearHash, ThreeSum.HashFamily.hashMap_apply, Fin.forall_fin_succ, and_assoc]
  rw [he]
  simpa using ThreeSum.HashFamily.hash_fiber_card hi ![s,t,s,t]

theorem target_count (x : ι → K) (s : K) :
    Fintype.card K * (univ.filter (fun w => linearHash (outputVector x) w = s)).card =
      Fintype.card (Coordinate ι → K) := by
  have hi : LinearIndependent K ![outputVector x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simpa [Fin.sum_univ_succ, outputVector] using congrFun hg (.inr false)
  have he : univ.filter (fun w => linearHash (outputVector x) w = s) = univ.filter (fun w =>
      ThreeSum.HashFamily.hashMap ![outputVector x] w = ![s]) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [funext_iff]
    simp [linearHash, ThreeSum.HashFamily.hashMap_apply]
  rw [he]
  simpa using ThreeSum.HashFamily.hash_fiber_card hi ![s]

omit [Fintype K] [DecidableEq K] in
private theorem normalize_direction {b c : K} (hn : ¬(b = 0 ∧ c = 0))
    (x y u v X Y U V : K) (hi : b*x+c*y=b*u+c*v) (hj : b*X+c*Y=b*U+c*V) :
    (y-v)*X + (u-x)*Y = (y-v)*U + (u-x)*V := by
  by_cases hb : b = 0
  · have hc : c ≠ 0 := fun h => hn ⟨hb,h⟩
    apply mul_left_cancel₀ hc
    linear_combination (X-U)*hi + (u-x)*hj
  · apply mul_left_cancel₀ hb
    linear_combination (y-v)*hj - (Y-V)*hi

end Field

variable {m p : ℕ} [Fact p.Prime]

def direction (p : ℕ) (a : Cell × Cell) : ZMod p × ZMod p :=
  ((label (cellR a.1) : ZMod p) - label (cellR a.2), (label (cellL a.2) : ZMod p) - label (cellL a.1))

def partners (p : ℕ) [Fact p.Prime] (e : Edge m) : Finset (Edge m) :=
  univ.biUnion (fun a => if direction p a = (0,0) then ∅
    else shared e (direction p a).1 (direction p a).2)

theorem partners_card (hp : 110 < p) (e : Edge m) :
    (partners p e).card ≤ 62^2 * 2^(1372000*(120*m)) := by
  unfold partners
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _a : Cell × Cell, 2^(1372000*(120*m)) := by
      refine sum_le_sum fun a _ => ?_
      split
      · simp
      · rename_i h
        exact shared_bound hp e (fun hh => h (Prod.ext hh.1 hh.2))
    _ = _ := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, cell_size, sq]

theorem outside_partners (hp : 110 < p) {e d : Edge m} (hd : d ≠ e) (ho : d ∉ partners p e)
    (b c : ZMod p) (h : ∀ i, project b c (e.val i) = project b c (d.val i)) :
    b=0 ∧ c=0 := by
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, d.val i ≠ e.val i := by
    by_contra! he
    exact hd (Subtype.ext (funext he))
  let a := (e.val i, d.val i)
  have ha : direction p a ≠ (0,0) := by
    intro he
    have hy := sub_eq_zero.mp (congrArg Prod.fst he)
    have hx := sub_eq_zero.mp (congrArg Prod.snd he)
    exact hi (cell_inj _ _ (cast_inj hp hx) (cast_inj hp hy.symm))
  apply ho
  unfold partners
  refine mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩
  rw [if_neg ha]
  refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  exact (normalize_direction hn _ _ _ _ _ _ _ _ (h i) (h j)).symm

abbrev MapSpace (m p : ℕ) := Coordinate (Fin (length m)) → ZMod p

def event (s t : ZMod p) (e : Edge m) : Finset (MapSpace m p) :=
  pairEvent (labelVec p (leftWord e)) (labelVec p (rightWord e)) s t

theorem event_size (s t : ZMod p) (e : Edge m) :
    p^2 * (event s t e).card = Fintype.card (MapSpace m p) := by
  simpa only [ZMod.card, event] using pairEvent_card (labelVec p (leftWord e)) (labelVec p (rightWord e)) s t

theorem rank_four (hp : 110 < p) (s t : ZMod p) {e d : Edge m}
    (hd : d ≠ e) (ho : d ∉ partners p e) :
    p^4 * (event s t e ∩ event s t d).card = Fintype.card (MapSpace m p) := by
  simpa only [ZMod.card, event] using four_count (labelVec p (leftWord e)) (labelVec p (rightWord e))
    (labelVec p (leftWord d)) (labelVec p (rightWord d)) s t (outside_partners hp hd ho)

theorem rank_three (hp : 110 < p) (s t : ZMod p) {e d : Edge m} (hd : d ≠ e) :
    p^3 * (event s t e ∩ event s t d).card ≤ Fintype.card (MapSpace m p) := by
  by_cases h : labelVec p (leftWord e) = labelVec p (leftWord d)
  · have h' : labelVec p (rightWord e) ≠ labelVec p (rightWord d) := by
      intro he
      exact hd (edge_inj (funext fun i => cast_inj hp (congrFun h.symm i))
        (funext fun i => cast_inj hp (congrFun he.symm i)))
    have hk := right_triple_card (labelVec p (leftWord e)) h' s t t
    rw [ZMod.card] at hk
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hk.le
    intro w hw
    exact mem_filter.mpr ⟨(mem_inter.mp hw).1, (mem_filter.mp (mem_inter.mp hw).2).2.2⟩
  · have hk := left_triple_card h (labelVec p (rightWord e)) s t s
    rw [ZMod.card] at hk
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hk.le
    intro w hw
    exact mem_filter.mpr ⟨(mem_inter.mp hw).1, (mem_filter.mp (mem_inter.mp hw).2).2.1⟩

end Boost.Cone
