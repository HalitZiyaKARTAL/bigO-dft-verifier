import Mathlib.Analysis.SpecificLimits.Normed
import Submission.Sharp.Sizes

set_option autoImplicit false

/-! # Elementary polynomial envelopes and logarithmic substitutions -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m l : ℕ}

open Filter
variable {p q b a e u v c g k : ℕ}

def big (k m : ℕ) := (m+2)^k
theorem big_pos (k m : ℕ) : 1 ≤ big k m := Nat.one_le_pow _ _ (by omega)
theorem big_mono (p : k ≤ l) (e : m ≤ n) : big k m ≤ big l n :=
  (Nat.pow_le_pow_left (Nat.add_le_add_right e _) _).trans (Nat.pow_le_pow_right (by omega) p)

theorem grow (k : ℕ) : ∀ᶠ m : ℕ in atTop, big k m ≤ 2^m := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (k+1)
    (by norm_num : (1:ℝ) < 2)).eventuallyLE
  filter_upwards [h,eventually_ge_atTop (2^k),eventually_ge_atTop 2] with m e u v
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at e
  have g : m^(k+1) ≤ 2^m := by exact_mod_cast e
  unfold big
  apply (Nat.pow_le_pow_left (show m+2 ≤ m*2 by omega) k).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ u).trans ((pow_succ m k).ge.trans g)

theorem logTop : Tendsto Nat.log2 atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with m h
  by_contra! e
  have p : 0 < m := lt_of_lt_of_le (by positivity) h
  exact (Nat.not_lt_of_ge h) ((Nat.log2_lt p.ne').mp e)

theorem log_mono (e : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases v : m = 0
  · subst m; simp
  exact Nat.le_of_lt_succ ((Nat.log2_lt v).mpr (lt_of_le_of_lt e Nat.lt_log2_self))

theorem under_log (k : ℕ) : ∀ᶠ m : ℕ in atTop, big k m.log2 ≤ m := by
  filter_upwards [logTop.eventually (grow k),eventually_ge_atTop 1] with m h p
  exact h.trans (Nat.log2_self_le (by omega))

def Poly (v h : ℕ → ℕ) := ∃ k : ℕ, ∀ᶠ m in atTop, h m ≤ big k (v m)
namespace Poly
variable {x y w : ℕ → ℕ}

theorem const (x : ℕ → ℕ) (c : ℕ) : Poly x (fun _ => c) := by
  refine ⟨c,Eventually.of_forall fun m => ?_⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
theorem self (x : ℕ → ℕ) : Poly x x := by
  exact ⟨1,Eventually.of_forall fun m => by simp [big]⟩
theorem mono (h : Poly x y) (e : ∀ᶠ n in atTop, w n ≤ y n) : Poly x w := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,(e.and p).mono fun _ q => q.1.trans q.2⟩
theorem mul (a : Poly x y) (b : Poly x w) : Poly x (fun n => y n * w n) := by
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := b
  refine ⟨k+l,?_⟩
  filter_upwards [p,q] with n h i
  simpa only [big,pow_add] using Nat.mul_le_mul h i
theorem pow (a : Poly x y) (d : ℕ) : Poly x (fun n => y n ^ d) := by
  obtain ⟨k,p⟩ := a
  refine ⟨k*d,?_⟩
  filter_upwards [p] with n h
  simpa only [big,pow_mul] using Nat.pow_le_pow_left h d
theorem add (a : Poly x y) (b : Poly x w) : Poly x (fun n => y n + w n) := by
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := b
  refine ⟨max k l + 1,?_⟩
  filter_upwards [p,q] with n h i
  apply (Nat.add_le_add (h.trans (big_mono (le_max_left k l) le_rfl))
    (i.trans (big_mono (le_max_right k l) le_rfl))).trans
  unfold big
  rw [pow_succ,← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)
theorem chain (a : Poly x y) (b : Poly y w) : Poly x w := by
  obtain ⟨l,h⟩ := b
  exact (((a.add (const x 2)).pow l)).mono h
theorem log (a : Poly x y) : Poly x (fun n => (y n).log2) :=
  a.mono (Eventually.of_forall fun _ => Nat.log2_le_self _)
theorem exp_le (a : Poly id y) : ∀ᶠ n in atTop, y n ≤ 2^n := by
  obtain ⟨l,g⟩ := a
  exact (g.and (grow l)).mono fun _ h => h.1.trans h.2
theorem small (a : Poly Nat.log2 y) : ∀ᶠ n in atTop, y n ≤ n := by
  obtain ⟨l,g⟩ := a
  exact (g.and (under_log l)).mono fun _ h => h.1.trans h.2

theorem bigOf (a : Poly x y) (k : ℕ) : Poly x (fun n => big k (y n)) :=
  (a.add (const x 2)).pow k

theorem from_log (a : Poly Nat.log2 y) : Poly id y :=
  ((self id).log).chain a

theorem pow_log : Poly id (fun n => 2^n.log2) := by
  apply (self id).mono
  filter_upwards [eventually_ge_atTop 1] with n h
  exact Nat.log2_self_le (by omega)

theorem log_of_pow (a : Poly x y) : Poly (fun n => (x n).log2) (fun n => (y n).log2) := by
  obtain ⟨k,h⟩ := a
  let w n := (x n).log2
  apply (((self w).add (const _ 2)).mul (const _ k)).mono
  filter_upwards [h] with n p
  have e : x n + 2 ≤ 2^((x n).log2+2) := by
    rw [pow_succ]
    have := Nat.lt_log2_self (n:=x n)
    omega
  have g := log_mono (p.trans (Nat.pow_le_pow_left e k))
  rwa [←pow_mul,Nat.log2_two_pow] at g

theorem pull (a : Poly x y) (p : Tendsto w atTop atTop) :
    Poly (fun n => x (w n)) (fun n => y (w n)) := by
  obtain ⟨k,h⟩ := a
  exact ⟨k,p.eventually h⟩
end Poly
end
end Sharp
