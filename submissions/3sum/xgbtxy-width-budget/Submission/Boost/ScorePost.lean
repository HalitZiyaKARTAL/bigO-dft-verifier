/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.ScoreLoop
import Submission.Boost.ScoreWeights

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedTensor ThreeSum.TernaryPairedPotential
namespace Boost.Score

def expand (m : ℕ) {d : ℕ} (table : Fin (count d) → ℤ) : ℤ :=
  ∑ cols : PairedIndex m → Fin d,
    ∑ σ : Equiv.Perm (PairedIndex m), ∑ τ : Equiv.Perm (PairedIndex m),
      ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) *
      ∏ i : Fin m, table (key (cols (σ (.inl i))) (cols (τ (.inl i)))
        (cols (σ (.inr i))) (cols (τ (.inr i))))

theorem expand_fast (m : ℕ) {I : Type} {n d : I → ℕ} {e : I → Val}
    (sd : Slow n d) (fd : FastN n e d) (table : ∀ i, Fin (count (d i)) → ℤ)
    (ht : Fast n e (fun i => .tab fun k => .num (table i k))) :
    FastZ n e (fun i => expand m (table i)) := by
  unfold expand
  apply sum_tuples sd fd
  intro J p u hu x hx
  have fd' : FastN (n ∘ p) u (d ∘ p) := Fast.comp hu (Fast.pull fd p)
  have ht' : Fast (n ∘ p) u (fun j => .tab fun k => .num (table (p j) k)) :=
    Fast.comp hu (Fast.pull ht p)
  apply sum_fixed
  intro σ
  apply sum_fixed
  intro τ
  apply FastZ.mul (FastZ.const _)
  apply prod_fixed
  intro i
  let a := σ (.inl i)
  let b := τ (.inl i)
  let c := σ (.inr i)
  let z := τ (.inr i)
  have hk := key_fast fd' (fun j => x j a) (fun j => x j b) (fun j => x j c) (fun j => x j z)
    (hx a) (hx b) (hx c) (hx z)
  exact Fast.get (f := fun j k => .num (table (p j) k)) ht'
    (fun j => key (x j a) (x j b) (x j c) (x j z)) hk ((count_slow sd).poly.comp p)

variable {n d j l : ℕ} {D : Domain} (C : Cover l D) (T : Trial n d) (G : Rows C.p j d)
  (q : Request C n j)

def mixed (k : Fin (count d)) : ℤ :=
  channel C T G q (weight true T.L k) (weight false T.R k)

theorem tensor_eq (a b c z : Fin d) :
    tensor (fun r : ↥(records C T G q) => T.L r.val.1) (fun r => T.R r.val.2.1) a b c z =
      mixed C T G q (key a b c z) := by
  unfold tensor mixed channel
  rw [← sum_coe_sort (records C T G q)]
  apply sum_congr rfl
  intro r _
  simp only [weight_left,weight_right,mul_assoc]

theorem expansion (m : ℕ) :
    (potential C T G m : ℤ) = ∑ q ∈ requests C T G, expand m (mixed C T G q) := by
  unfold potential
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro q _
  rw [Nat.cast_sum]
  have he := full_potential_tensor_expansion (m := m)
    (fun r : ↥(records C T G q) => T.L r.val.1) (fun r => T.R r.val.2.1)
  simp only [tensor_eq] at he
  exact he

end Boost.Score
