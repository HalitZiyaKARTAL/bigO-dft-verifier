/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Algebra
import Submission.Boost.TensorBounds

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {l : ℕ}

def groups (l s : ℕ) := (2^l+1)^s
def bank (l s : ℕ) := (2^(2106639*l))^s
def extra (l s : ℕ) := (2^(189754*l))^s
def meter (l s J : ℕ) := groups l s * bank l s + J * (groups l s * extra l s)

theorem meter_pos (l s J : ℕ) : 0 < meter l s J := by
  unfold meter groups bank extra
  positivity

theorem meter_ge (l s J : ℕ) : J ≤ meter l s J := by
  exact (Nat.le_mul_of_pos_right J (show 0 < groups l s * extra l s by
    unfold groups extra; positivity)).trans (Nat.le_add_left _ _)

private theorem overhead {r : ℕ} (s : ℕ) (hl : 0 < l) :
    (2^l)^s * (groups l s * (2^(r*l))^s) ≤ 2^(((r+3)*l)*s) := by
  unfold groups
  rw [← mul_pow, ← mul_pow, pow_mul 2 ((r+3)*l) s]
  apply Nat.pow_le_pow_left
  have hg : 2^l+1 ≤ 2^(2*l) := by
    rw [two_mul, pow_add]
    have hb : 2 ≤ 2^l := by simpa using Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hl
    exact (show 2^l+1 ≤ 2^l * 2 by omega).trans (Nat.mul_le_mul_left _ hb)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)).trans ?_
  rw [← pow_add, ← pow_add, Nat.add_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem meter_bound (s J : ℕ) (hl : 0 < l) :
    (2^l)^s * meter l s J ≤ 2^((2106642*l)*s) + J * 2^((189757*l)*s) := by
  rw [meter, mul_add, mul_left_comm _ J]
  exact Nat.add_le_add (overhead (r := 2106639) s hl)
    (Nat.mul_le_mul_left J (overhead (r := 189754) s hl))

variable {I : Type} {n t b len : I → ℕ} {e f g : I → Val}

theorem serial (hf : Can n e t f) (hg : Can n f t g) : Can n e t g :=
  (Can.comp hf hg).mono (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

theorem keep (hf : Can n e t f) : Can n e t (fun i => .pair (e i) (f i)) :=
  (Can.pair .id hf).le (by simp)

theorem parallel (hf : Can n e t f) (hg : Can n e t g) : Can n e t (fun i => .pair (f i) (g i)) :=
  (Can.pair hf hg).mono (.add (.of_le fun _ => le_rfl) (.of_le fun _ => le_rfl))

theorem pullFast {R : Type} {d : R → Val} (p : R → I)
    (hd : Fast (n ∘ p) d (e ∘ p)) (hf : Fast n e f) : Fast (n ∘ p) d (f ∘ p) :=
  Fast.comp hd (hf.pull p)

def Eval (n : I → ℕ) (e : I → Val) {A : Type} [Fintype A] {s : I → ℕ}
    (P : ∀ i, (Fin (s i) → A) → Prop) (h : ∀ i, (Fin (s i) → A) → ℤ) : Prop :=
  ∀ ⦃R : Type⦄ (p : R → I) {d : R → Val} (x : ∀ u, Fin (s (p u)) → A),
    Fast (n ∘ p) d (e ∘ p) → FastV (n ∘ p) d x → (∀ u, P (p u) (x u)) →
    FastZ (n ∘ p) d (fun u => h (p u) (x u))

theorem Eval.fromAll {s : I → ℕ} {A : Type} [Fintype A]
    {h : ∀ i, (Fin (s i) → A) → ℤ} (P : ∀ i, (Fin (s i) → A) → Prop)
    (hf : FastZ (n ∘ Sigma.fst) (fun j : Σ i, Fin (s i) → A => .pair (e j.1) (vec j.2))
      (fun j => h j.1 j.2)) : Eval n e P h := by
  intro R p d x hd hx _
  exact Fast.comp (Fast.pair hd hx) (hf.pull (fun u => ⟨p u, x u⟩))

theorem Eval.transport {s : I → ℕ} {A : Type} [Fintype A]
    {h : ∀ i, (Fin (s i) → A) → ℤ} {P : ∀ i, (Fin (s i) → A) → Prop}
    (ev : Eval n e P h) {R : Type} (p : R → I) {d : R → Val}
    (hd : Fast (n ∘ p) d (e ∘ p)) :
    Eval (n ∘ p) d (fun u => P (p u)) (fun u => h (p u)) := by
  intro S q g x hg hx hp
  exact ev (p ∘ q) x (pullFast q hg hd) hx hp

end Boost.Tensor
