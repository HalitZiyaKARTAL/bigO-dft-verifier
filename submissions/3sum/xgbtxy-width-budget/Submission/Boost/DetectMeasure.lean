/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DetectCore

noncomputable section
open scoped Classical
namespace Boost.Detect

open Finset ThreeSum.FiniteMomentZeroDetector

section
variable {A : Type} (s : Finset A) (f : A → ℤ)

def modes : Fin (s.image f).card → ℤ := fun j => ((s.image f).equivFin.symm j).val

def masses : Fin (s.image f).card → ℤ :=
  fun j => (s.filter fun x => f x = modes s f j).card

theorem modes_inj : Function.Injective (modes s f) :=
  fun _ _ h => (s.image f).equivFin.symm.injective (Subtype.ext h)

theorem masses_ne (j : Fin (s.image f).card) : masses s f j ≠ 0 := by
  have h : modes s f j ∈ s.image f := ((s.image f).equivFin.symm j).property
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  have hp : 0 < (s.filter fun x => f x = modes s f j).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  unfold masses
  exact_mod_cast hp.ne'

theorem modes_mem (a : ℤ) : (∃ j, modes s f j = a) ↔ a ∈ s.image f := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ((s.image f).equivFin.symm j).property
  · intro ha
    refine ⟨(s.image f).equivFin ⟨a,ha⟩, ?_⟩
    simp [modes]

theorem moment_eq (k : ℕ) :
    moment (modes s f) (masses s f) k = ∑ x ∈ s, f x ^ k := by
  let g (z : ℤ) := ((s.filter fun x => f x = z).card : ℤ) * z ^ k
  calc
    _ = ∑ z : ↥(s.image f), g z.val := (s.image f).equivFin.symm.sum_comp (fun z => g z.val)
    _ = ∑ z ∈ s.image f, g z := sum_attach _ _
    _ = ∑ z ∈ s.image f, ∑ _x ∈ s.filter (fun x => f x = z), z ^ k := by
      simp only [g, sum_const, nsmul_eq_mul]
    _ = _ := sum_fiberwise_of_maps_to' (fun _ hx => mem_image_of_mem f hx) (fun z => z ^ k)

end

theorem membership_fast {I : Type} {n : I → ℕ} {e : I → Val} {A : I → Type}
    (s : ∀ i, Finset (A i)) (f : ∀ i, A i → ℤ) (a : I → ℤ) (K : ℕ)
    (ha : Value n e a) (hs : ∀ i, ((s i).image (f i)).card ≤ K)
    (hm : ∀ k ≤ 2*K, Value n e (fun i => ∑ x ∈ s i, f i x ^ k)) :
    FastP n e (fun i => a i ∈ (s i).image (f i)) := by
  have he (i : I) : test (modes (s i) (f i)) (masses (s i) (f i)) (a i) K ↔
      a i ∈ (s i).image (f i) :=
    (test_iff _ _ _ (modes_inj (s i) (f i)) (masses_ne (s i) (f i)) (hs i)).trans (modes_mem ..)
  simp_rw [← he]
  refine test_fast _ _ _ _ ha (fun k hk => ?_)
  simp_rw [moment_eq]
  exact hm k hk

end Boost.Detect
