/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverMoments

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryCoverHashes
namespace Boost.Cone

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m p : ℕ} [Fact p.Prime]

def leftHash (w : MapSpace m p) (x : Word m) := linearHash (leftVector (labelVec p x)) w
def rightHash (w : MapSpace m p) (y : Word m) := linearHash (rightVector (labelVec p y)) w

theorem hash_add (w : MapSpace m p) {x y z : Word m} (h : (domain m).add x y z) :
    leftHash w x + rightHash w y = outHash w z := by
  have he : ∀ i, labelVec p x i + labelVec p y i = labelVec p z i := by
    intro i
    unfold labelVec
    rw [← Nat.cast_add, h i]
  unfold leftHash rightHash outHash linearHash
  rw [← vector_sum he, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (add_mul _ _ _).symm)

def allowedWords (w : MapSpace m p) : Finset (Word m) :=
  (typed m counts).filter (fun z => load (outHash w z) w ≤ 2^(819548*(120*m)))

theorem allowed_fiber (w : MapSpace m p) (v : ZMod p) :
    ((allowedWords w).filter (fun z => outHash w z = v)).card ≤ 2^(819548*(120*m)) := by
  by_cases hv : load v w ≤ 2^(819548*(120*m))
  · apply le_trans _ hv
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
  · have he : (allowedWords w).filter (fun z => outHash w z = v) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      obtain ⟨ha,hz⟩ := mem_filter.mp hz
      exact hv (hz ▸ (mem_filter.mp ha).2)
    rw [he, card_empty]
    exact Nat.zero_le _

theorem allowed_total (w : MapSpace m p) : (allowedWords w).card ≤ 2^(2194680*(120*m)) :=
  ((card_le_card (filter_subset ..)).trans (output_bound m)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))

theorem hit_witness {s t : ZMod p} {w : MapSpace m p} (hw : coversPair w (s,t)) :
    ∃ x ∈ typed m ends, ∃ y ∈ typed m ends, ∃ z ∈ allowedWords w,
      (domain m).add x y z ∧ leftHash w x = s ∧ rightHash w y = t := by
  obtain ⟨h,hcap⟩ := hw
  unfold hitCount ThreeSum.HashFamily.incidenceCount at h
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hev := (mem_filter.mp (mem_filter.mp he).2).2
  have hx : leftHash w (leftWord e) = s := hev.1
  have hy : rightHash w (rightWord e) = t := hev.2
  refine ⟨leftWord e, edge_left e, rightWord e, edge_right e, targetWord e, ?_, edge_add e, hx, hy⟩
  refine mem_filter.mpr ⟨edge_target e, ?_⟩
  rw [← hash_add w (edge_add e), hx, hy]
  exact hcap

theorem cover_build (hp : 110 < p)
    (hl : 2^(1375127*(120*m)) ≤ p) (hu : p ≤ 2^(1375140*(120*m)))
    (hdiag : p^2 ≤ Fintype.card (Edge m))
    (hproj : 62^2 * 2^(1372000*(120*m)) * p ≤ Fintype.card (Edge m))
    (hload : 6 * (typed m counts).card ≤ p * 2^(819548*(120*m)))
    (hsize : 6 * (Nat.log2 (p^2) + 1) ≤ 2^(120*m)) :
    Nonempty (Boost.Cover (120*m) (domain m)) := by
  let allMaps := (univ : Finset (MapSpace m p)).toList
  let targets := (univ : Finset (ZMod p × ZMod p))
  let result := ThreeSum.Cover.greedyChoices allMaps coversPair targets
    (6 * (targets.card.log2 + 1))
  have hr : result.length ≤ 2^(120*m) := by
    unfold result targets
    rw [ThreeSum.Cover.greedyChoices_length, card_univ, Fintype.card_prod, ZMod.card, ← sq]
    exact hsize
  have hfull (a b : ZMod p) : ∃ i, coversPair (result.get i) (a,b) := by
    have hg : ∀ w, w ∈ allMaps := fun _ => mem_toList.mpr (mem_univ _)
    obtain ⟨w,hw,hcov⟩ := ThreeSum.Cover.greedy_cover allMaps hg coversPair targets 6
      (by decide) (fun ab _ => cover_frequency hp hdiag hproj hload ab) (a,b) (mem_univ _)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
    exact ⟨i, by rw [show result.get i = w from hi]; exact hcov⟩
  refine ⟨{
    p := p
    prime := Fact.out
    prime_lb := hl
    prime_ub := hu
    maps := result.length
    maps_le := hr
    left := fun i => leftHash (result.get i)
    right := fun i => rightHash (result.get i)
    target := fun i => outHash (result.get i)
    allowed := fun i => allowedWords (result.get i)
    sub := fun _ => filter_subset ..
    fibers := fun i v => allowed_fiber (result.get i) v
    total := fun i => allowed_total (result.get i)
    source := source_bound m
    splits := fun z hz => split_bound z hz
    hom := fun i _ _ _ h => hash_add (result.get i) h
    full := ?_ }⟩
  intro a b
  obtain ⟨i,hi⟩ := hfull a b
  exact ⟨i, hit_witness hi⟩

end Boost.Cone
