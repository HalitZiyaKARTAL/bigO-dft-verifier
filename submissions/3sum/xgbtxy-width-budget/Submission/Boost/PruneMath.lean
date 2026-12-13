/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Batch

noncomputable section
open scoped Classical
open Finset
namespace Boost.Prune

variable {n p j d : ℕ}

def freq (S : Finset (Fin n)) (key : Fin n → ℕ) (q : ℕ) : ℕ :=
  (S.filter fun a => key a = q).card

theorem freq_le (S : Finset (Fin n)) (key : Fin n → ℕ) (q : ℕ) : freq S key q ≤ n := by
  simpa [freq] using card_le_univ (S.filter fun a => key a = q)

theorem freq_pos (S : Finset (Fin n)) (key : Fin n → ℕ) (q : ℕ) :
    0 < freq S key q ↔ ∃ a ∈ S, key a = q := by
  rw [freq, card_pos, filter_nonempty_iff]

theorem freq_sum (S : Finset (Fin n)) (key : Fin n → ℕ) (q : ℕ) :
    (freq S key q : ℤ) = ∑ a, if key a = q then (if a ∈ S then 1 else 0) else 0 := by
  rw [freq, ← sum_boole]
  conv_lhs => rw [← show univ.filter (· ∈ S) = S by ext; simp, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ S <;> simp [ha]

def degree (G : Rows p j d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) (a : Fin n) :=
  (univ.filter fun b => (a,b) ∈ clashes G S V).card

variable (G : Rows p j d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)

theorem degree_le (a : Fin n) : degree G S V a ≤ n := by
  simpa [degree] using card_le_univ (univ.filter fun b => (a,b) ∈ clashes G S V)

theorem degree_pos (a : Fin n) : 0 < degree G S V a ↔ a ∈ (clashes G S V).image Prod.fst := by
  rw [degree, card_pos, filter_nonempty_iff, mem_image]
  constructor
  · rintro ⟨b,_,hab⟩
    exact ⟨(a,b),hab,rfl⟩
  · rintro ⟨⟨x,b⟩,hab,rfl⟩
    exact ⟨b,mem_univ _,hab⟩

theorem sum_degree : ∑ a, degree G S V a = (clashes G S V).card := by
  unfold degree
  simp_rw [card_filter]
  rw [← sum_product univ univ (fun ab : Fin n × Fin n => if ab ∈ clashes G S V then 1 else 0)]
  simp

theorem degree_eq (kh kv : Fin n → ℕ)
    (hh : ∀ a b, kh a = kh b ↔ hash G (V a) = hash G (V b))
    (hv : ∀ a b, kv a = kv b ↔ V a = V b) (a : Fin n) :
    (degree G S V a : ℤ) = if a ∈ S then (freq S kh (kh a) : ℤ) - freq S kv (kv a) else 0 := by
  rw [degree, ← sum_boole, freq_sum, freq_sum, ← sum_sub_distrib]
  by_cases ha : a ∈ S
  · rw [if_pos ha]
    apply sum_congr rfl
    intro b _
    by_cases he : V a = V b
    · simp [mem_clashes, hh, hv, he]
    · simp only [mem_clashes, ha, true_and, he, ne_eq, not_false_eq_true, hh, hv,
        Ne.symm he, if_false, sub_zero]
      by_cases hb : b ∈ S <;> simp [hb, eq_comm]
  · simp [mem_clashes, ha]

def signed (z : ℤ) : ℕ := 2 * z.natAbs + if z < 0 then 1 else 0

theorem signed_inj : Function.Injective signed := by
  intro x y h
  unfold signed at h
  split_ifs at h <;> omega

def hit (A B U : Finset (Fin n)) (x y u : Fin n → ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ U, x a + y b = u c

theorem removed_sub : (clashes G S V).image Prod.fst ⊆ S := by
  intro a ha
  obtain ⟨ab,hab,rfl⟩ := mem_image.mp ha
  exact (mem_clashes.mp hab).1.1

theorem yes_iff (T : Trial n d) : T.yes ↔ (clean T G).yes ∨
    hit ((clashes G T.Ls T.L).image Prod.fst) T.Rs T.Us T.l T.r T.u ∨
    hit ((clashes G T.Rs T.R).image Prod.fst) T.Ls T.Us T.r T.l T.u := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    by_cases hl : a ∈ (clashes G T.Ls T.L).image Prod.fst
    · exact .inr (.inl ⟨a,hl,b,hb,c,hc,he⟩)
    by_cases hr : b ∈ (clashes G T.Rs T.R).image Prod.fst
    · exact .inr (.inr ⟨b,hr,a,ha,c,hc,(add_comm ..).trans he⟩)
    exact .inl ⟨a,mem_sdiff.mpr ⟨ha,hl⟩,b,mem_sdiff.mpr ⟨hb,hr⟩,c,hc,he⟩
  · rintro (⟨a,ha,b,hb,c,hc,he⟩ | ⟨a,ha,b,hb,c,hc,he⟩ | ⟨b,hb,a,ha,c,hc,he⟩)
    · exact ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,c,hc,he⟩
    · exact ⟨a,removed_sub _ _ _ ha,b,hb,c,hc,he⟩
    · exact ⟨a,ha,b,removed_sub _ _ _ hb,c,hc,(add_comm ..).trans he⟩

theorem sound_clean (T : Trial n d) (h : T.Sound) : (clean T G).Sound := by
  intro a ha b hb c hc he
  exact h a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c hc he

end Boost.Prune
