/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Machine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Boost

variable {I : Type}

def Short (n s : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, s i ≤ k * ((n i).log2 + 2)
abbrev Fast (n : I → ℕ) (e f : I → Val) := Can n e 0 f
abbrev FastN (n : I → ℕ) (e : I → Val) (f : I → ℕ) := Fast n e (fun i => .nat (f i))
abbrev FastZ (n : I → ℕ) (e : I → Val) (f : I → ℤ) := Fast n e (fun i => .num (f i))
open scoped Classical in
abbrev FastP (n : I → ℕ) (e : I → Val) (f : I → Prop) := FastZ n e (fun i => if f i then 1 else 0)

def enc {A : Type} [Fintype A] (x : A) : ℕ := ((Fintype.equivFin A) x).val
def item {A : Type} [Fintype A] (x : A) : Val := .nat (enc x)
def vec {A : Type} [Fintype A] {k : ℕ} (x : Fin k → A) : Val := .tab (fun i => item (x i))
abbrev FastF (n : I → ℕ) (e : I → Val) {A : Type} [Fintype A] (f : I → A) :=
  Fast n e (fun i => item (f i))
abbrev FastV (n : I → ℕ) (e : I → Val) {A : Type} [Fintype A] {s : I → ℕ}
    (f : ∀ i, Fin (s i) → A) := Fast n e (fun i => vec (f i))

abbrev ext (e : I → Val) (len : I → ℕ) (j : Idx len) := Val.pair (e j.1) (.nat j.2.val)

end Boost
