/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Tables
import Submission.ThreeSum.FiniteMomentZeroDetector

noncomputable section
open scoped Classical
namespace Boost.Detect

open Finset ThreeSum.FiniteMomentZeroDetector

variable {I : Type} {n : I → ℕ} {e : I → Val} {x y : I → ℤ}

structure Value (n : I → ℕ) (e : I → Val) (x : I → ℤ) : Prop where
  fast : FastZ n e x
  poly : Poly n (fun i => (x i).natAbs)

theorem Value.const (c : ℤ) : Value n e (fun _ => c) := ⟨.const _, .const _⟩

theorem Value.add (hx : Value n e x) (hy : Value n e y) :
    Value n e (fun i => x i + y i) :=
  ⟨hx.fast.add hy.fast, (hx.poly.add hy.poly).mono fun _ => Int.natAbs_add_le ..⟩

theorem Value.sub (hx : Value n e x) (hy : Value n e y) :
    Value n e (fun i => x i - y i) :=
  ⟨hx.fast.sub hy.fast, (hx.poly.add hy.poly).mono fun _ => by omega⟩

theorem Value.mul (hx : Value n e x) (hy : Value n e y) :
    Value n e (fun i => x i * y i) :=
  ⟨hx.fast.mul hy.fast, (hx.poly.mul hy.poly).mono fun _ => (Int.natAbs_mul ..).le⟩

theorem Value.pow (hx : Value n e x) (k : ℕ) : Value n e (fun i => x i ^ k) := by
  induction k with
  | zero => simpa using (Value.const (n := n) (e := e) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hx

theorem Value.sum {A : Type} (s : Finset A) (f : I → A → ℤ)
    (hf : ∀ a ∈ s, Value n e (fun i => f i a)) : Value n e (fun i => ∑ a ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Value.const (n := n) (e := e) 0)
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact (hf a (mem_insert_self ..)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

theorem Value.prod {A : Type} (s : Finset A) (f : I → A → ℤ)
    (hf : ∀ a ∈ s, Value n e (fun i => f i a)) : Value n e (fun i => ∏ a ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Value.const (n := n) (e := e) 1)
  | @insert a s h ih =>
    simp only [prod_insert h]
    exact (hf a (mem_insert_self ..)).mul (ih fun b hb => hf b (mem_insert_of_mem hb))

theorem Value.det {d : ℕ} (f : I → Matrix (Fin d) (Fin d) ℤ)
    (hf : ∀ a b, Value n e (fun i => f i a b)) : Value n e (fun i => (f i).det) := by
  simp_rw [Matrix.det_apply']
  apply Value.sum
  intro σ _
  apply (Value.const _).mul
  exact Value.prod _ _ fun j _ => hf _ _

theorem Value.zero (hx : Value n e x) : FastP n e (fun i => x i = 0) :=
  hx.fast.eq (.const 0) hx.poly (.const 0)

def test {t : ℕ} (v w : Fin t → ℤ) (a : ℤ) : ℕ → Prop
  | 0 => False
  | k+1 => ((hankel v w (k+1)).det = 0 ∧ test v w a k) ∨
    ((hankel v w (k+1)).det ≠ 0 ∧ (modifiedHankel v w a (k+1)).det = 0)

theorem test_iff {t K : ℕ} (v w : Fin t → ℤ) (a : ℤ) (hv : Function.Injective v)
    (hw : ∀ j, w j ≠ 0) (ht : t ≤ K) : test v w a K ↔ ∃ j, v j = a := by
  induction K with
  | zero =>
    have : t = 0 := by omega
    subst t
    simp [test]
  | succ k ih =>
    rcases ht.eq_or_lt with he|hl
    · subst t
      simp only [test, det_hankel_support_ne_zero v w hv hw, false_and, ne_eq, not_false_eq_true,
        true_and, false_or, modified_det_zero_iff v w a hv hw]
    · have hz := det_hankel_eq_zero_of_support_lt v w hl
      rw [test]
      simp only [hz, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact ih (by omega)

theorem test_fast {t : I → ℕ} (v w : ∀ i, Fin (t i) → ℤ) (a : I → ℤ) (K : ℕ)
    (ha : Value n e a) (hm : ∀ k ≤ 2*K, Value n e (fun i => moment (v i) (w i) k)) :
    FastP n e (fun i => test (v i) (w i) (a i) K) := by
  induction K with
  | zero =>
    simp only [test]
    simpa [FastP] using (FastZ.const (n := n) (e := e) 0)
  | succ k ih =>
    have hbase : Value n e (fun i => (hankel (v i) (w i) (k+1)).det) := by
      apply Value.det
      intro u r
      exact hm (u.val+r.val) (by omega)
    have hmod : Value n e (fun i => (modifiedHankel (v i) (w i) (a i) (k+1)).det) := by
      apply Value.det
      intro u r
      let z := u.val+r.val
      exact ((hm (z+2) (by unfold z; omega)).sub
        (((Value.const 2).mul ha).mul (hm (z+1) (by unfold z; omega)))).add
          ((ha.pow 2).mul (hm z (by unfold z; omega)))
    simp only [test]
    exact (hbase.zero.and (ih fun r hr => hm r (by omega))).or (hbase.zero.not.and hmod.zero)

end Boost.Detect
