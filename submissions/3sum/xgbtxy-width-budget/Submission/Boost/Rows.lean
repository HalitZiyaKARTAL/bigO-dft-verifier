/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Tools
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.ZMod

noncomputable section
open scoped Classical
namespace Boost

structure Menu (p m d : ℕ) [Fact p.Prime] where
  len : ℕ
  pos : 0 < len
  row : Fin len → Fin d → ZMod p
  even : ∀ k : ℕ, k ≤ 2*m → ∀ v : Fin k → Fin d → ZMod p,
    LinearIndependent (ZMod p) v → ∀ r : Fin k → ZMod p,
    p^k * (Finset.univ.filter (fun a => ∀ i, ∑ j : Fin d, row a j * v i j = r i)).card ≤ 2*len

def MenuOK (p m : ℕ) [Fact p.Prime] (M : ∀ d, Menu p m d) : Prop :=
  ∀ {I : Type} {n d : I → ℕ} {e : I → Val}, Slow n d → FastN n e d →
    Slow n (fun i => (M (d i)).len) ∧ FastN n e (fun i => (M (d i)).len) ∧
    ∀ (a : ∀ i, Fin (M (d i)).len) (j : ∀ i, Fin (d i)), FastN n e (fun i => (a i).val) →
      FastN n e (fun i => (j i).val) → FastN n e (fun i => ((M (d i)).row (a i) (j i)).val)

end Boost
