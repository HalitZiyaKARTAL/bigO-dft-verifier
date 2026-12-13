/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Cone
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

noncomputable section
open scoped Classical
open Finset
namespace Boost.Cone

variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

def wordsOfType (n : ℕ) (f : α → ℕ) : Finset (Fin n → α) :=
  univ.filter (fun w => ∀ a, (univ.filter (fun i => w i = a)).card = f a)

theorem hist_prod {M : Type} [CommMonoid M] {f : α → ℕ} {w : Fin n → α}
    (hw : w ∈ wordsOfType n f) (g : α → M) :
    (∏ i, g (w i)) = ∏ a, g a ^ f a := by
  rw [← prod_fiberwise univ w (fun i => g (w i))]
  refine prod_congr rfl (fun a _ => ?_)
  rw [← (mem_filter.mp hw).2 a, ← prod_const]
  exact prod_congr rfl (fun i hi => congrArg g (mem_filter.mp hi).2)

theorem hist_sum {M : Type} [AddCommMonoid M] {f : α → ℕ} {w : Fin n → α}
    (hw : w ∈ wordsOfType n f) (g : α → M) :
    (∑ i, g (w i)) = ∑ a, f a • g a := by
  rw [← sum_fiberwise univ w (fun i => g (w i))]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← (mem_filter.mp hw).2 a, ← sum_const]
  exact sum_congr rfl (fun i hi => congrArg g (mem_filter.mp hi).2)

theorem words_weight_upper (n : ℕ) (f g : α → ℕ) :
    (wordsOfType n f).card * (∏ a, g a ^ f a) ≤ (∑ a, g a) ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (a : α) => g a)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [h, ← sum_const_nat (f := fun w : Fin n → α => ∏ i, g (w i))
    (s := wordsOfType n f) (fun _ hw => hist_prod hw g)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem words_count_lower (f : α → ℕ) (hn : ∑ a, f a = n) :
    Nat.multinomial univ f ≤ (wordsOfType n f).card := by
  let Slots := Σ a, Fin (f a)
  let Codes := Σ w : ↥(wordsOfType n f), (a : α) → (Fin (f a) ≃ {i // w.val i = a})
  have hs : Fintype.card Slots = n := by simpa [Slots, Fintype.card_sigma] using hn
  have he (w : ↥(wordsOfType n f)) (a : α) :
      Fintype.card (Fin (f a)) = Fintype.card {i // w.val i = a} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact ((mem_filter.mp w.property).2 a).symm
  have hc : Fintype.card Codes = (wordsOfType n f).card * ∏ a, (f a).factorial := by
    unfold Codes
    rw [Fintype.card_sigma, ← Fintype.card_coe, ← card_univ]
    apply sum_const_nat
    intro w _
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro a _
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (he w a)), Fintype.card_fin]
  let word (e : Slots ≃ Fin n) (i : Fin n) := (e.symm i).1
  let part (e : Slots ≃ Fin n) (a : α) (j : Fin (f a)) : {i // word e i = a} :=
    ⟨e ⟨a, j⟩, by simp [word]⟩
  have hb (e : Slots ≃ Fin n) (a : α) : Function.Bijective (part e a) := by
    constructor
    · intro j k h
      have hh := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj hh).2
    · rintro ⟨i, hi⟩
      change (e.symm i).1 = a at hi
      subst a
      exact ⟨(e.symm i).2, Subtype.ext (e.apply_symm_apply i)⟩
  have hw (e : Slots ≃ Fin n) : word e ∈ wordsOfType n f := by
    refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
    have h := Fintype.card_congr (Equiv.ofBijective _ (hb e a))
    rw [Fintype.card_fin, Fintype.card_subtype] at h
    exact h.symm
  let code (e : Slots ≃ Fin n) : Codes :=
    ⟨⟨word e, hw e⟩, fun a => Equiv.ofBijective _ (hb e a)⟩
  let decode (c : Codes) (s : Slots) : Fin n := (c.2 s.1 s.2).val
  have hi : Function.Injective code := by
    intro e e' h
    apply Equiv.ext
    intro s
    exact congrArg (fun c => decode c s) h
  have hk := Fintype.card_le_of_injective code hi
  have hse : Slots ≃ Fin n := Fintype.equivOfCardEq (hs.trans (Fintype.card_fin _).symm)
  rw [Fintype.card_equiv hse, hs, hc] at hk
  apply Nat.le_of_mul_le_mul_left (c := ∏ a, (f a).factorial) _
    (prod_pos fun a _ => Nat.factorial_pos _)
  rw [Nat.multinomial_spec, hn, mul_comm]
  exact hk

private theorem mode_factor (a b : ℕ) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial, mul_comm (a ^ a), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.le_succ a) k).trans (Nat.pow_succ_le_ascFactorial _ _)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← Nat.factorial_mul_ascFactorial, pow_add, mul_comm ((b+k)^b), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _))

omit [DecidableEq α] in
private theorem mode_term (f g : α → ℕ) (h : ∑ a, g a = ∑ a, f a) :
    Nat.multinomial univ g * (∏ a, f a ^ g a) ≤
      Nat.multinomial univ f * (∏ a, f a ^ f a) := by
  have hprod := prod_le_prod' (s := univ) (fun a _ => mode_factor (f a) (g a))
  rw [prod_mul_distrib, prod_mul_distrib] at hprod
  apply Nat.le_of_mul_le_mul_left (c := ∏ a, (f a).factorial) _
    (prod_pos fun _ _ => Nat.factorial_pos _)
  rw [← mul_assoc (∏ a, (f a).factorial) (Nat.multinomial _ f), Nat.multinomial_spec, ← h,
    ← Nat.multinomial_spec, mul_left_comm, mul_comm _ (Nat.multinomial _ g), mul_assoc]
  exact Nat.mul_le_mul_left _ hprod

theorem words_weight_lower (f : α → ℕ) (hn : ∑ a, f a = n) :
    n ^ n ≤ (n+1) ^ Fintype.card α * (wordsOfType n f).card * (∏ a, f a ^ f a) := by
  have hcard : (univ.piAntidiag n : Finset (α → ℕ)).card ≤ (n+1)^Fintype.card α := by
    let encode (g : α → ℕ) (a : α) := (⟨g a % (n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1))
    have hall (g : α → ℕ) (hg : g ∈ univ.piAntidiag n) (a : α) : (encode g a).val = g a := by
      have h := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ a)
      rw [(mem_piAntidiag.mp hg).1] at h
      exact Nat.mod_eq_of_lt (by omega)
    have hi : Set.InjOn encode ↑(univ.piAntidiag n : Finset (α → ℕ)) := by
      intro g hg k hk h
      funext a
      rw [← hall g hg a, ← hall k hk a, h]
    simpa [Fintype.card_fun] using card_le_card_of_injOn encode
      (t := univ) (fun _ _ => mem_univ _) hi
  have hexp := sum_pow_eq_sum_piAntidiag univ f n
  rw [hn] at hexp
  rw [hexp, mul_assoc]
  calc
    _ ≤ ∑ _g ∈ univ.piAntidiag n, (wordsOfType n f).card * ∏ a, f a ^ f a := by
      refine sum_le_sum (fun g hg => ?_)
      simp only [Nat.cast_id]
      exact (mode_term f g ((mem_piAntidiag.mp hg).1.trans hn.symm)).trans
        (Nat.mul_le_mul_right _ (words_count_lower f hn))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

end Boost.Cone
