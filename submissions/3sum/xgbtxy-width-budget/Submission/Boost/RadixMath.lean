/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Algebra

noncomputable section
open scoped Classical
namespace Boost.Radix

open Finset

variable {A : Type} {s : ℕ}

def initial (s t : ℕ) : Finset (Fin s) := univ.filter (fun j => j.val < t)

theorem initial_zero (s : ℕ) : initial s 0 = ∅ := by simp [initial]

theorem initial_full (s : ℕ) : initial s s = univ := by simp [initial]

theorem initial_succ (j : Fin s) : initial s (j.val+1) = insert j (initial s j.val) := by
  ext i
  simp only [initial, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem initial_notMem (j : Fin s) : j ∉ initial s j.val := by simp [initial]

def place (a : Fin s → Finset A) (t : ℕ) := ∏ j ∈ initial s t, (a j).card

theorem place_succ (a : Fin s → Finset A) (j : Fin s) :
    place a (j.val+1) = place a j.val * (a j).card := by
  rw [place, initial_succ, prod_insert (initial_notMem j), mul_comm]
  rfl

def digit (u : Finset A) (x : A) : ℕ := if h : x ∈ u then (u.equivFin ⟨x,h⟩).val else 0

def partialRank (a : Fin s → Finset A) (x : Fin s → A) (t : ℕ) :=
  ∑ j ∈ initial s t, place a j.val * digit (a j) (x j)

theorem partialRank_succ (a : Fin s → Finset A) (x : Fin s → A) (j : Fin s) :
    partialRank a x (j.val+1) = partialRank a x j.val + place a j.val * digit (a j) (x j) := by
  rw [partialRank, initial_succ, sum_insert (initial_notMem j), add_comm]
  rfl

def index (a : Fin s → Finset A) (k : Fin (∏ i, (a i).card)) (j : Fin s) : Fin (a j).card :=
  ⟨k.val / place a j.val % (a j).card, Nat.mod_lt _ (by
    by_contra! hn
    have h := k.isLt
    have he : (∏ i, (a i).card) = 0 := prod_eq_zero (mem_univ j) (Nat.eq_zero_of_le_zero hn)
    omega)⟩

def decode (a : Fin s → Finset A) (k : Fin (∏ i, (a i).card)) :
    {x : Fin s → A // ∀ j, x j ∈ a j} :=
  ⟨fun j => ((a j).equivFin.symm (index a k j)).val,
    fun j => ((a j).equivFin.symm (index a k j)).property⟩

theorem digit_decode (a : Fin s → Finset A) (k : Fin (∏ i, (a i).card)) (j : Fin s) :
    digit (a j) ((decode a k).val j) = (index a k j).val := by
  rw [digit, dif_pos ((decode a k).property j)]
  exact congrArg Fin.val ((a j).equivFin.apply_symm_apply _)

theorem reconstruct (a : Fin s → Finset A) (k : Fin (∏ i, (a i).card)) :
    partialRank a (decode a k).val s = k.val := by
  have aux (t : ℕ) (ht : t ≤ s) :
      partialRank a (decode a k).val t + place a t * (k.val / place a t) = k.val := by
    induction t with
    | zero => simp [partialRank, place, initial_zero]
    | succ t ih =>
      let j : Fin s := ⟨t,ht⟩
      change partialRank a _ (j.val+1) + place a (j.val+1) * (k.val / place a (j.val+1)) = _
      rw [partialRank_succ, digit_decode, place_succ, ← Nat.div_div_eq_div_mul,
        add_assoc, mul_assoc, ← mul_add]
      simp only [index, Nat.mod_add_div]
      exact ih (Nat.le_of_succ_le ht)
  have h := aux s le_rfl
  have he : place a s = ∏ i, (a i).card := by rw [place, initial_full]
  simpa only [he, Nat.div_eq_of_lt k.isLt, mul_zero, add_zero] using h

variable [Fintype A]

def enum (a : Fin s → Finset A) : Fin (∏ i, (a i).card) ≃ {x : Fin s → A // ∀ j, x j ∈ a j} :=
  Equiv.ofBijective (decode a) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro k l h
      apply Fin.ext
      rw [← reconstruct a k, ← reconstruct a l, h]
    · rw [Fintype.card_fin, Fintype.card_subtype, ← Fintype.card_piFinset]
      congr 1
      ext x
      simp [Fintype.mem_piFinset])

def all (s : ℕ) : Fin (Fintype.card A ^ s) ≃ (Fin s → A) :=
  (finCongr (by simp : Fintype.card A ^ s = ∏ _ : Fin s, (univ : Finset A).card)).trans
    ((enum (fun _ : Fin s => (univ : Finset A))).trans
      (Equiv.subtypeUnivEquiv (fun _ _ => mem_univ _)))

def code (x : Fin s → A) : ℕ := ((all s).symm x).val

theorem code_injective : Function.Injective (code (A := A) (s := s)) :=
  fun _ _ h => (all s).symm.injective (Fin.ext h)

theorem code_eq (x : Fin s → A) : code x = partialRank (fun _ => univ) x s := by
  obtain ⟨k,rfl⟩ := (all s).surjective x
  rw [code, Equiv.symm_apply_apply]
  exact (reconstruct (fun _ : Fin s => (univ : Finset A)) ⟨k.val,by simp⟩).symm

end Boost.Radix
