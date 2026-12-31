import Submission.Sharp.Sizes

set_option autoImplicit false

/-! # Interface for the short-product calculation
Here `Ready X A e m g` means price ≤ g on A with auxiliary sizes ≤ tower e (m+2).
`available m t` supplies the adjacency (or sparse) estimates up to width m.
A product schedule with ≤ C h involutions per term needs d bits to index
each term's support; h ≤ d absorbs the number of terms. -/
namespace Sharp.Clock
open Finset

def word {I X : Type} [Fintype X] [DecidableEq X]
    (V : I → Matrix X X ℚ) (w : List I) := (w.map V).prod

def supportBound {X : Type} [Fintype X] (A : Matrix X X ℚ) (s : ℕ) : Prop :=
    (∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ s) ∧
    (∀ j, (univ.filter fun i => A i j ≠ 0).card ≤ s)
end Sharp.Clock
