/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBasic

noncomputable section
open scoped Classical
open Finset
namespace Boost

variable {n d j p l m g : ℕ} {D : Domain}

namespace Paired

theorem sum_candidates_le {A B Ω : Type} [Fintype Ω] [DecidableEq B]
    (old : Finset B) (next : Ω → Finset A) (split : A → B) (hs : Function.Injective split)
    (w : B → ℕ) (event : B → Ω → Prop) [∀ b, DecidablePred (event b)]
    (hin : ∀ a, ∀ x ∈ next a, split x ∈ old ∧ event (split x) a)
    (den num : ℕ) (he : ∀ b ∈ old, 0 < w b → den * (univ.filter (event b)).card ≤ num) :
    den * (∑ a, ∑ x ∈ next a, w (split x)) ≤ num * (∑ b ∈ old, w b) := by
  have hone (a : Ω) : (∑ x ∈ next a, w (split x)) ≤
      ∑ b ∈ old, if event b a then w b else 0 := by
    rw [← sum_image hs.injOn,← sum_filter]
    apply sum_le_sum_of_subset
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr (hin a x hx)
  apply (Nat.mul_le_mul_left den (sum_le_sum (fun a _ => hone a))).trans
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro b hb
  by_cases hz : w b = 0
  · simp [hz]
  · rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (he b hb (Nat.pos_of_ne_zero hz))

theorem diff_nonzero {v w : Fin d → ℤ} (hv : ∀ i, (v i).natAbs ≤ g)
    (hw : ∀ i, (w i).natAbs ≤ g) (hp : 2*g < p) (hne : v ≠ w) :
    (fun i => (v i : ZMod p) - w i) ≠ 0 := by
  intro he
  apply hne
  funext i
  have hzero : ((v i - w i : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    exact congrFun he i
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  rw [Int.natAbs_natCast]
  exact (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (hv i) (hw i)).trans_lt
    (by rwa [← two_mul]))

theorem clashes_sum_le [Fact p.Prime] (G : Rows p j d) (M : Menu p m d)
    (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ)
    (hm : 0 < m) (hb : ∀ a ∈ S, ∀ i, (V a i).natAbs ≤ g) (hp : 2*g < p) :
    p * (∑ a, (clashes (step G (M.row a)) S V).card) ≤ 2*M.len*(clashes G S V).card := by
  let dif : Fin n × Fin n → Fin d → ZMod p := fun b i => (V b.1 i : ZMod p) - V b.2 i
  let event := fun b (a : Fin M.len) => ∀ _ : Fin 1, ∑ i, M.row a i * dif b i = 0
  have hin (a : Fin M.len) (b) (h : b ∈ clashes (step G (M.row a)) S V) :
      b ∈ clashes G S V ∧ event b a := by
    obtain ⟨hs,hne,he⟩ := mem_clashes.mp h
    refine ⟨mem_clashes.mpr ⟨hs,hne,?_⟩,?_⟩
    · funext i
      simpa only [hash_step_init] using congrFun he i.castSucc
    · intro _
      simp only [dif,mul_sub,sum_sub_distrib]
      apply sub_eq_zero.mpr
      simpa only [hash_step_last] using congrFun he (Fin.last j)
  have hcard (b) (hb' : b ∈ clashes G S V) (_ : 0 < 1) :
      p * (univ.filter (event b)).card ≤ 2*M.len := by
    obtain ⟨⟨hl,hr⟩,hne,_⟩ := mem_clashes.mp hb'
    have hn : dif b ≠ 0 := diff_nonzero (hb _ hl) (hb _ hr) hp hne
    have hli : LinearIndependent (ZMod p) (fun _ : Fin 1 => dif b) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      rw [Fin.sum_univ_one] at hf
      rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp hf).resolve_right hn
    have hh := M.even 1 (by omega) _ hli (fun _ => 0)
    rw [pow_one] at hh
    exact hh
  have h := sum_candidates_le (clashes G S V) (fun a => clashes (step G (M.row a)) S V)
    id Function.injective_id (fun _ => 1) event hin p (2*M.len) hcard
  simpa only [sum_const,smul_eq_mul,mul_one] using h

end Paired

theorem collisions_sum_le [Fact p.Prime] (T : Trial n d) (G : Rows p j d) (M : Menu p m d)
    (hm : 0 < m) (hb : T.Bounded g) (hp : 2*g < p) :
    p * (∑ a, collisions T (step G (M.row a))) ≤ 2*M.len*collisions T G := by
  unfold collisions
  rw [sum_add_distrib,mul_add,mul_add]
  exact Nat.add_le_add (Paired.clashes_sum_le G M T.Ls T.L hm hb.1 hp)
    (Paired.clashes_sum_le G M T.Rs T.R hm hb.2 hp)

end Boost
