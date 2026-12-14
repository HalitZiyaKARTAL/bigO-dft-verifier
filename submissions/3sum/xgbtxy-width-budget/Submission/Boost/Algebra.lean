/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Tools
import Mathlib.Tactic

noncomputable section
namespace Boost

variable {I J : Type} {n f g h : I → ℕ} {e u v : I → Val}

theorem Poly.comp (hf : Poly n f) (p : J → I) : Poly (n ∘ p) (f ∘ p) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun j => hk (p j)⟩

theorem Poly.mono (hf : Poly n f) (h : ∀ i, g i ≤ f i) : Poly n g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem Poly.self (n : I → ℕ) : Poly n n := ⟨1,by simp⟩

theorem Poly.const (k : ℕ) : Poly n (fun _ => k) := by
  exact ⟨k,fun i => (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.mul (hf : Poly n f) (hg : Poly n g) : Poly n (fun i => f i * g i) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,fun i => by rw [pow_add]; exact Nat.mul_le_mul (hk i) (hl i)⟩

theorem Poly.add (hf : Poly n f) (hg : Poly n g) : Poly n (fun i => f i + g i) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l+1,fun i => ?_⟩
  rw [pow_succ]
  have ha := (hk i).trans (Nat.pow_le_pow_right (by omega) (le_max_left k l))
  have hb := (hl i).trans (Nat.pow_le_pow_right (by omega) (le_max_right k l))
  nlinarith

theorem Poly.pow (hf : Poly n f) (k : ℕ) : Poly n (fun i => f i ^ k) := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨l*k,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (hl i) _⟩

theorem Poly.index (hf : Poly n f) : Poly (n ∘ Sigma.fst) (fun j : Idx f => j.2.val) :=
  (hf.comp Sigma.fst).mono fun j => j.2.isLt.le

theorem Slow.comp (hf : Slow n f) (p : J → I) : Slow (n ∘ p) (f ∘ p) :=
  Poly.comp (n := fun i => (n i).log2) hf p

theorem Slow.mono (hf : Slow n f) (h : ∀ i, g i ≤ f i) : Slow n g :=
  Poly.mono (n := fun i => (n i).log2) hf h

theorem Slow.const (k : ℕ) : Slow n (fun _ => k) := Poly.const (n := fun i => (n i).log2) k

theorem Slow.mul (hf : Slow n f) (hg : Slow n g) : Slow n (fun i => f i * g i) :=
  Poly.mul (n := fun i => (n i).log2) hf hg

theorem Slow.add (hf : Slow n f) (hg : Slow n g) : Slow n (fun i => f i + g i) :=
  Poly.add (n := fun i => (n i).log2) hf hg

theorem Slow.pow (hf : Slow n f) (k : ℕ) : Slow n (fun i => f i ^ k) :=
  Poly.pow (n := fun i => (n i).log2) hf k

theorem Slow.poly (hf : Slow n f) : Poly n f := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,fun i => (hk i).trans (Nat.pow_le_pow_left ?_ k)⟩
  rw [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_le_self ..) _

theorem Slow.index (hf : Slow n f) : Slow (n ∘ Sigma.fst) (fun j : Idx f => j.2.val) :=
  (hf.comp Sigma.fst).mono fun j => j.2.isLt.le

theorem Short.comp (hf : Short n f) (p : J → I) : Short (n ∘ p) (f ∘ p) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun j => hk (p j)⟩

theorem Short.mono (hf : Short n f) (h : ∀ i, g i ≤ f i) : Short n g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem Short.const (k : ℕ) : Short n (fun _ => k) :=
  ⟨k, fun _ => Nat.le_mul_of_pos_right k (by omega)⟩

theorem Short.add (hf : Short n f) (hg : Short n g) : Short n (fun i => f i + g i) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,fun i => by rw [add_mul]; exact Nat.add_le_add (hk i) (hl i)⟩

theorem Short.mul (hf : Short n f) (k : ℕ) : Short n (fun i => k * f i) := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨k*l,fun i => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hl i)⟩

theorem Short.index (hf : Short n f) : Short (n ∘ Sigma.fst) (fun j : Idx f => j.2.val) :=
  (hf.comp Sigma.fst).mono fun j => j.2.isLt.le

theorem Short.slow (hf : Short n f) : Slow n f := by
  obtain ⟨k,hk⟩ := hf
  exact ((Slow.const k).mul (show Slow n (fun i => (n i).log2 + 2) from ⟨1,by simp⟩)).mono hk

theorem Short.poly (hf : Short n f) : Poly n f := hf.slow.poly

theorem Short.pow (hf : Short n f) (k : ℕ) : Poly n (fun i => k ^ f i) := by
  obtain ⟨l,hl⟩ := hf.mul k
  have hn : Poly n (fun i => 2 ^ ((n i).log2 + 2)) := by
    apply (((Poly.self n).add (.const 1)).mul (.const 4)).mono
    intro i
    rw [pow_add, Nat.log2_eq_log_two]
    exact Nat.mul_le_mul_right _ ((Nat.pow_log_le_self 2 (show n i + 1 ≠ 0 by omega)).trans' <|
      Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (by omega)))
  apply (hn.pow l).mono
  intro i
  rw [← pow_mul, mul_comm _ l]
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _).trans <|
    by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (hl i)

theorem Within.of_le (h : ∀ i, f i ≤ g i) : Within n f g :=
  ⟨0,fun i => by simp only [pow_zero, mul_one]; exact (h i).trans (Nat.le_succ _)⟩

theorem Within.slow (hf : Slow n f) : Within n f g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun i => (hk i).trans (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem Within.mul (hf : Slow n f) : Within n (fun i => f i * g i) g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun i => by dsimp only; rw [mul_comm (f i)]; exact Nat.mul_le_mul (by omega) (hk i)⟩

theorem Within.add {s : I → ℕ} (hf : Within n f s) (hg : Within n g s) : Within n (f+g) s := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l+1,fun i => ?_⟩
  rw [Pi.add_apply,pow_succ, ← mul_assoc]
  have ha := (hk i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left k l)))
  have hb := (hl i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right k l)))
  exact (Nat.add_le_add ha hb).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem Can.le {s : I → ℕ} (hu : Can n e f u) (hs : ∀ i, f i ≤ s i) : Can n e s u :=
  hu.mono (.of_le hs)

theorem Can.fast (hu : Can n e f u) (hs : Slow n f) : Fast n e u := hu.mono (.slow hs)

theorem Fast.any (hu : Fast n e u) (s : I → ℕ) : Can n e s u := hu.le fun _ => Nat.zero_le _

theorem Fast.comp (hu : Fast n e u) (hv : Fast n u v) : Fast n e v := Can.comp hu hv |>.le (by simp)

theorem Fast.pair (hu : Fast n e u) (hv : Fast n e v) : Fast n e (fun i => .pair (u i) (v i)) :=
  Can.pair hu hv |>.le (by simp)

theorem Fast.pull (hu : Fast n e u) (p : J → I) : Fast (n ∘ p) (e ∘ p) (u ∘ p) := hu.weaken p

theorem Fast.fst (hu : Fast n e (fun i => Val.pair (u i) (v i))) : Fast n e u :=
  Fast.comp hu (Can.fst u v)

theorem Fast.snd (hu : Fast n e (fun i => Val.pair (u i) (v i))) : Fast n e v :=
  Fast.comp hu (Can.snd u v)

theorem Fast.extend (hu : Fast n e u) (len : I → ℕ) :
    Fast (n ∘ Sigma.fst) (ext e len) (u ∘ Sigma.fst) :=
  Fast.comp (Can.fst _ _) (hu.pull Sigma.fst)

theorem FastN.idx {len : I → ℕ} : FastN (n ∘ Sigma.fst) (ext e len) (fun j => j.2.val) :=
  Can.snd _ _

end Boost
