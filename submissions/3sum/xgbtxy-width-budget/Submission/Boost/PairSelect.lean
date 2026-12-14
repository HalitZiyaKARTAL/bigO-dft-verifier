/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairContraction
import Submission.Boost.PairSupport

noncomputable section
open scoped Classical
open Finset
namespace Boost

private theorem pair_bad_bound {N : ℕ} (hN : 0 < N) (f : Fin N → ℕ) (B : ℕ)
    (hf : ∑ a, f a ≤ 2*N*B) : 2*(univ.filter fun a => 8*B < f a).card < N := by
  let S := univ.filter fun a => 8*B < f a
  change 2*S.card < N
  by_contra! h
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hlt : (∑ _ ∈ S, 8*B) < ∑ a ∈ S, f a := by
    apply sum_lt_sum_of_nonempty hn
    exact fun _ ha => (mem_filter.mp ha).2
  have hle := hlt.trans_le ((sum_le_sum_of_subset (subset_univ S)).trans hf)
  rw [sum_const,smul_eq_mul,← mul_assoc] at hle
  exact (not_lt_of_ge (Nat.mul_le_mul_right B (show 2*N ≤ S.card*8 by omega))) hle

private theorem exists_pair_good {N : ℕ} (hN : 0 < N) (f g : Fin N → ℕ) (A B : ℕ)
    (hf : ∑ a, f a ≤ 2*N*A) (hg : ∑ a, g a ≤ 2*N*B) :
    ∃ a, f a ≤ 8*A ∧ g a ≤ 8*B := by
  let S := univ.filter fun a => 8*A < f a
  let T := univ.filter fun a => 8*B < g a
  have hs : 2*S.card < N := pair_bad_bound hN f A hf
  have ht : 2*T.card < N := pair_bad_bound hN g B hg
  have h : (S ∪ T).card < (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨a,ha,hout⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨a,le_of_not_gt (fun he => hout (mem_union_left T (mem_filter.mpr ⟨ha,he⟩))),
    le_of_not_gt (fun he => hout (mem_union_right S (mem_filter.mpr ⟨ha,he⟩)))⟩

variable {n d j l : ℕ} {D : Domain}

theorem exists_good_step (C : Cover l D) [Fact C.p.Prime] (T : Trial n d) (G : Rows C.p j d)
    {m g : ℕ} (M : Menu C.p m d) (hm : 0 < m) (hb : T.Bounded g) (hp : 2*g < C.p)
    (hdet : (2*m).factorial*g^(2*m) < C.p) :
    ∃ a, C.p * collisions T (step G (M.row a)) ≤ 8 * collisions T G ∧
      C.p^(2*m) * potential C T (step G (M.row a)) m ≤
        8*C.maps*2^(2194680*l)*2^(555584*l*m)*potential C T G m := by
  have h₁ := collisions_sum_le T G M hm hb hp
  have h₂ := potential_sum_le C T G M hb hdet
  rw [mul_sum] at h₁ h₂
  obtain ⟨a,ha,ha'⟩ := exists_pair_good M.pos _ _ _ _ h₁ h₂
  exact ⟨a,ha,by simpa only [mul_assoc] using ha'⟩

end Boost
