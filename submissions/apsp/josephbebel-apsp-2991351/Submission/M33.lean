module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Submission.EndStatement
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Further statements of the paper

Statements of the paper «Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse
Lopsided Graphs» (Josh Alman, Virginia Vassilevska Williams) beyond the five claims of
`EndStatement.lean`, each as a proposition, with the definitions that they use; and statements that
the notions which this file and `EndStatement.lean` both define agree. The file imports
`EndStatement.lean` and Mathlib. It proves none of the statements: the proofs are in the library,
the folder `ThreeSumApsp/`. The five claims do not depend on this file: it is for a reader who wants
to believe a further lemma, equation, table or theorem of the paper.

The parts, in this order:

* Section 2: definitions
* Section 2: statements
* Section 3: definitions
* The reduction of Chan and He: definitions
* Section 3: statements
* Section 4: definitions
* Section 4: statements
* Section 5: definitions
* Section 5: statements
* The word RAM: problems
* Agreement with the definitions of EndStatement.lean
* The word RAM: running times

In a comment, "this part" means the part in which the comment stands.
-/

@[expose] public section

/-!
## Section 2: definitions

Definitions used by the statements of Section 2, "Quickly computing certain entries of a thin matrix
product".  They follow the paper's order and names.  Only what the statements need, directly or
through another definition, is defined here; the other notions of the section, among them the tiling
of Section 2.3.4, are defined with the proofs.

Conventions used throughout.

* The paper numbers indices from 1; Lean's `Fin n` starts at 0.  So the paper's `x₁, x₂, x₃` are
  `LeftVar.x 0, LeftVar.x 1, LeftVar.x 2`, the paper's `p₂₁` is `LeftVar.p 1 0`, and so on.
* A string of length `L` over an alphabet `α` is a function `Fin L → α`.  The paper's level
  `ℓ ∈ {1, …, L}` is the element `ℓ - 1` of `Fin L`; the order of the levels is the order of
  `Fin L`.
* The string `s u'` (the variable `s` followed by the string `u'`) is `Fin.cons s u'`; the first
  variable of `u` is `u 0` and the rest of it is `Fin.tail u`.  The empty string is `Fin.elim0`.
* A linear form is given by the vector of its coefficients: a linear form in the left variables is a
  function `LeftVar → ℤ`.  `Pi.single s 1` is the form consisting of the single variable `s`.
-/

section Sec2Definitions

open Finset

namespace ThreeSumApsp

/-! ### 2.2 Schönhage's identity for an inner product and an outer product -/

/-- Section 2.2: "We call x₁, x₂, x₃, p₁₁, p₁₂, p₂₁, p₂₂ the seven left variables". -/
inductive LeftVar : Type
  | x (i : Fin 3)
  | p (i j : Fin 2)
  deriving DecidableEq, Fintype

/-- Section 2.2: "and y₁, y₂, y₃, q₁₁, q₁₂, q₂₁, q₂₂ the seven right variables". -/
inductive RightVar : Type
  | y (j : Fin 3)
  | q (i j : Fin 2)
  deriving DecidableEq, Fintype

/-- Section 2.2: "We will also use ten output variables z_ij (for 1 ≤ i, j ≤ 3) and z₀". -/
inductive OutVar : Type
  | z (i j : Fin 3)
  | z0
  deriving DecidableEq, Fintype

/-- Section 2.2: "Schönhage's identity has ten terms, which we name P_ij (for 1 ≤ i, j ≤ 3,
corresponding to the entries of p̂ and q̂) and P₀". -/
inductive Term : Type
  | P (i j : Fin 3)
  | P0
  deriving DecidableEq, Fintype

/-- The linear form consisting of the single left variable `x_i`. -/
def xForm (i : Fin 3) : LeftVar → ℤ := Pi.single (LeftVar.x i) 1
/-- The linear form consisting of the single left variable `p_ij`. -/
def pForm (i j : Fin 2) : LeftVar → ℤ := Pi.single (LeftVar.p i j) 1
/-- The linear form consisting of the single right variable `y_j`. -/
def yForm (j : Fin 3) : RightVar → ℤ := Pi.single (RightVar.y j) 1
/-- The linear form consisting of the single right variable `q_ij`. -/
def qForm (i j : Fin 2) : RightVar → ℤ := Pi.single (RightVar.q i j) 1
/-- The linear form consisting of the single output variable `z_ij`. -/
def zForm (i j : Fin 3) : OutVar → ℤ := Pi.single (OutVar.z i j) 1
/-- The linear form consisting of the single output variable `z₀`. -/
def z0Form : OutVar → ℤ := Pi.single OutVar.z0 1

/-- Section 2.2: the 3 × 3 matrix `p̂` of linear forms,
"p̂ = (p₁₁, p₁₂, 0; p₂₁, p₂₂, 0; -p₁₁-p₂₁, -p₁₂-p₂₂, 0)". -/
def pHat : Matrix (Fin 3) (Fin 3) (LeftVar → ℤ) :=
  !![pForm 0 0, pForm 0 1, 0;
     pForm 1 0, pForm 1 1, 0;
     -pForm 0 0 - pForm 1 0, -pForm 0 1 - pForm 1 1, 0]

/-- Section 2.2: the 3 × 3 matrix `q̂` of linear forms,
"q̂ = (q₁₁, q₁₂, -q₁₁-q₁₂; q₂₁, q₂₂, -q₂₁-q₂₂; 0, 0, 0)". -/
def qHat : Matrix (Fin 3) (Fin 3) (RightVar → ℤ) :=
  !![qForm 0 0, qForm 0 1, -qForm 0 0 - qForm 0 1;
     qForm 1 0, qForm 1 1, -qForm 1 0 - qForm 1 1;
     0, 0, 0]

/-- Section 2.2: the linear form `φ_λ` in the left variables,
"φ_{P_ij} = x_i + p̂_ij" and "φ_{P₀} = -(x₁ + x₂ + x₃)".
Section 2.3.1: "let φ_λ(s) ∈ {0, ±1} denote the coefficient of s in φ_λ"; this is `phi lam s`. -/
def phi : Term → LeftVar → ℤ
  | .P i j => xForm i + pHat i j
  | .P0 => -(xForm 0 + xForm 1 + xForm 2)

/-- Section 2.2: the linear form `ψ_λ` in the right variables,
"ψ_{P_ij} = y_j + q̂_ij" and "ψ_{P₀} = y₁ + y₂ + y₃".
Section 2.3.1: `ψ_λ(t)`, the coefficient of `t` in `ψ_λ`, is `psi lam t`. -/
def psi : Term → RightVar → ℤ
  | .P i j => yForm j + qHat i j
  | .P0 => yForm 0 + yForm 1 + yForm 2

/-- Section 2.2: the linear form `χ_λ` in the output variables,
"χ_{P_ij} = z_ij + z₀" and "χ_{P₀} = z₀". -/
def chi : Term → OutVar → ℤ
  | .P i j => zForm i j + z0Form
  | .P0 => z0Form

/-- All 24 variables of the identity: the left, the right and the output variables. -/
abbrev Var : Type := LeftVar ⊕ RightVar ⊕ OutVar

/-- The polynomials in which Schönhage's identity is an identity. -/
abbrev TriPoly : Type := MvPolynomial Var ℤ

/-- A left variable, as a polynomial. -/
noncomputable def polyL (s : LeftVar) : TriPoly := MvPolynomial.X (Sum.inl s)
/-- A right variable, as a polynomial. -/
noncomputable def polyR (t : RightVar) : TriPoly := MvPolynomial.X (Sum.inr (Sum.inl t))
/-- An output variable, as a polynomial. -/
noncomputable def polyO (z : OutVar) : TriPoly := MvPolynomial.X (Sum.inr (Sum.inr z))

/-- A linear form in the left variables, as a polynomial. -/
noncomputable def formL (f : LeftVar → ℤ) : TriPoly := ∑ s, MvPolynomial.C (f s) * polyL s
/-- A linear form in the right variables, as a polynomial. -/
noncomputable def formR (f : RightVar → ℤ) : TriPoly := ∑ t, MvPolynomial.C (f t) * polyR t
/-- A linear form in the output variables, as a polynomial. -/
noncomputable def formO (f : OutVar → ℤ) : TriPoly := ∑ z, MvPolynomial.C (f z) * polyO z

/-- Section 2.2: "G := ∑_{i,j=1}^{3} x_i y_j z_ij + (∑_{i,j=1}^{2} p_ij q_ij) z₀". -/
noncomputable def G : TriPoly :=
  (∑ i : Fin 3, ∑ j : Fin 3, polyL (.x i) * polyR (.y j) * polyO (.z i j))
    + (∑ i : Fin 2, ∑ j : Fin 2, polyL (.p i j) * polyR (.q i j)) * polyO .z0

/-- Lemma 6: "E := ∑_{i,j=1}^{3} (x_i q̂_ij + p̂_ij y_j + p̂_ij q̂_ij) z_ij". -/
noncomputable def E : TriPoly :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (polyL (.x i) * formR (qHat i j) + formL (pHat i j) * polyR (.y j)
      + formL (pHat i j) * formR (qHat i j)) * polyO (.z i j)

/-- Section 2.2: "We call the variables of the inner product, p, q, and z₀, inner". -/
def LeftVar.IsInner : LeftVar → Prop
  | .x _ => False
  | .p _ _ => True
/-- Section 2.2: the right variables `q` are inner, the `y` are outer. -/
def RightVar.IsInner : RightVar → Prop
  | .y _ => False
  | .q _ _ => True
/-- Section 2.2: the output variable `z₀` is inner, the `z_ij` are outer. -/
def OutVar.IsInner : OutVar → Prop
  | .z _ _ => False
  | .z0 => True

instance LeftVar.instDecidablePredIsInner : DecidablePred LeftVar.IsInner
  | .x _ => isFalse fun h => h
  | .p _ _ => isTrue trivial
instance RightVar.instDecidablePredIsInner : DecidablePred RightVar.IsInner
  | .y _ => isFalse fun h => h
  | .q _ _ => isTrue trivial
instance OutVar.instDecidablePredIsInner : DecidablePred OutVar.IsInner
  | .z _ _ => isFalse fun h => h
  | .z0 => isTrue trivial

/-- Section 2.2: "We say that a term λ contributes to an output variable z if z appears in χ_λ." -/
def Term.Contributes (lam : Term) (z : OutVar) : Prop := chi lam z ≠ 0

instance Term.instDecidableContributes (lam : Term) (z : OutVar) : Decidable (lam.Contributes z) :=
  inferInstanceAs (Decidable (chi lam z ≠ 0))

/-! ### 2.3.1 The recursion -/

/-- Section 2.3.1: "A left string of length L is a string u = u₁ u₂ ⋯ u_L of L left variables, and
we call u_ℓ its variable at level ℓ." -/
abbrev LeftStr (L : ℕ) : Type := Fin L → LeftVar
/-- Section 2.3.1: right strings of length `L`. -/
abbrev RightStr (L : ℕ) : Type := Fin L → RightVar
/-- Section 2.3.1: output strings of length `L`. -/
abbrev OutStr (L : ℕ) : Type := Fin L → OutVar
/-- Section 2.3.1: "We refer to the call reached by choosing the terms τ₁, …, τ_k at levels 1, …, k
as the vertex τ₁ ⋯ τ_k, a string of k terms. It is at depth k". -/
abbrev Vertex (k : ℕ) : Type := Fin k → Term
/-- Section 2.3.1: "the leaves, the vertices τ = τ₁ ⋯ τ_L at depth L". -/
abbrev Leaf (L : ℕ) : Type := Vertex L

/-- Section 2.3.1: "An array a on the left strings of length L assigns an integer a[u] to each u
that is a left string of length L."  So such an array is a function `LeftStr L → ℤ`, and likewise
for right strings, output strings and leaves.

"the slice of a at a left variable s is the array a_s on the strings of length L - 1 given by
a_s[u'] := a[s u']"; the same definition is used for every alphabet. -/
def sliceAt {α β : Type} {L : ℕ} (a : (Fin (L + 1) → α) → β) (s : α) : (Fin L → α) → β :=
  fun u' => a (Fin.cons s u')

/-- Section 2.3.1, step (2) of `Full`: "A_λ := ∑_s φ_λ(s) a_s". -/
def encodeStepL {L : ℕ} (lam : Term) (a : LeftStr (L + 1) → ℤ) : LeftStr L → ℤ :=
  fun u' => ∑ s, phi lam s * sliceAt a s u'

/-- Section 2.3.1, step (2) of `Full`: "B_λ := ∑_t ψ_λ(t) b_t". -/
def encodeStepR {L : ℕ} (lam : Term) (b : RightStr (L + 1) → ℤ) : RightStr L → ℤ :=
  fun v' => ∑ t, psi lam t * sliceAt b t v'

/-- Section 2.3.1: "The recursion Full(a, b), for arrays a, b on the left and right strings of
length L, returns an array on the output strings of length L:
(1) If L = 0, return the number ab.
(2) For each term λ of Schönhage's identity, form A_λ := ∑_s φ_λ(s) a_s and B_λ := ∑_t ψ_λ(t) b_t.
(3) For each term λ, recursively compute C_λ := Full(A_λ, B_λ).
(4) Return the array c whose slices are c_{z_ij} := C_{P_ij} and c_{z₀} := ∑_λ C_λ."

`Full.run` is this recursion, and it also keeps a record of the multiplications.  Its first
component is the array that is returned.  Its second component gives, for each leaf `τ`, the two
numbers that step (1) multiplies at `τ`: the leaf `λ τ'` of a call is the leaf `τ'` of its recursive
call for `λ`.

An array on the strings of length 0 has one entry, at the empty string `Fin.elim0`; that entry is
"the number". -/
def Full.run : (L : ℕ) → (LeftStr L → ℤ) → (RightStr L → ℤ) → (OutStr L → ℤ) × (Leaf L → ℤ × ℤ)
  | 0, a, b => (fun _ => a Fin.elim0 * b Fin.elim0, fun _ => (a Fin.elim0, b Fin.elim0))
  | L + 1, a, b =>
    let R : Term → (OutStr L → ℤ) × (Leaf L → ℤ × ℤ) := fun lam =>
      Full.run L (encodeStepL lam a) (encodeStepR lam b)
    (fun w =>
        match w 0 with
        | .z i j => (R (.P i j)).1 (Fin.tail w)
        | .z0 => ∑ lam, (R lam).1 (Fin.tail w),
      fun τ => (R (τ 0)).2 (Fin.tail τ))

/-- The array that `Full(a, b)` returns. -/
def Full (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) : OutStr L → ℤ := (Full.run L a b).1

/-- The two numbers that `Full(a, b)` multiplies at the leaf `τ`, the left one first. -/
def Full.multipliedAt (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) : ℤ × ℤ :=
  (Full.run L a b).2 τ

/-! ### 2.3.2 Unraveling the recursion computation -/

/-- Section 2.3.2: "Φ_τ(a) := ∑_u a[u] ∏_{ℓ=1}^{L} φ_{τ_ℓ}(u_ℓ)", the sum over all left strings
`u`. -/
def Phi {L : ℕ} (τ : Leaf L) (a : LeftStr L → ℤ) : ℤ := ∑ u, a u * ∏ ℓ, phi (τ ℓ) (u ℓ)

/-- Section 2.3.2: "Ψ_τ(b) := ∑_v b[v] ∏_{ℓ=1}^{L} ψ_{τ_ℓ}(v_ℓ)", the sum over all right strings
`v`. -/
def Psi {L : ℕ} (τ : Leaf L) (b : RightStr L → ℤ) : ℤ := ∑ v, b v * ∏ ℓ, psi (τ ℓ) (v ℓ)

/-- Section 2.3.2: "a vertex τ₁ ⋯ τ_k contributes to an output string w if τ_ℓ contributes to w_ℓ at
every level ℓ ≤ k", for a leaf, that is, for `k = L`: the leaf `τ` contributes to `w` if `τ_ℓ`
contributes to `w_ℓ` at every level `ℓ`. -/
def Leaf.Contributes {L : ℕ} (τ : Leaf L) (w : OutStr L) : Prop :=
  ∀ ℓ, (τ ℓ).Contributes (w ℓ)

instance Leaf.instDecidableContributes {L : ℕ} (τ : Leaf L) (w : OutStr L) :
    Decidable (Leaf.Contributes τ w) :=
  inferInstanceAs (Decidable (∀ ℓ, (τ ℓ).Contributes (w ℓ)))

/-- Equation (2): "Mult(a, b)[w] := ∑_{τ contributing to w} Φ_τ(a) Ψ_τ(b)". -/
def Mult {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) : OutStr L → ℤ :=
  fun w => ∑ τ : Leaf L with Leaf.Contributes τ w, Phi τ a * Psi τ b

/-- Equation (3): "γ(s, t, z) := ∑_{λ contributing to z} φ_λ(s) ψ_λ(t)". -/
def gamma (s : LeftVar) (t : RightVar) (z : OutVar) : ℤ :=
  ∑ lam : Term with lam.Contributes z, phi lam s * psi lam t

/-! ### 2.3.3 Batch computation of multiple matrix products -/

/-- Section 2.3.3: "The inner set of a left string is the set of levels at which it has a p (as
opposed to an x)." -/
def innerSetL {L : ℕ} (u : LeftStr L) : Finset (Fin L) := univ.filter fun ℓ => (u ℓ).IsInner
/-- Section 2.3.3: "the inner set of a right string is the set of levels at which it has a q (as
opposed to a y)". -/
def innerSetR {L : ℕ} (v : RightStr L) : Finset (Fin L) := univ.filter fun ℓ => (v ℓ).IsInner
/-- Section 2.3.3: "the inner set of an output string is the set of levels at which it has z₀ (as
opposed to a z_ij)". -/
def innerSetO {L : ℕ} (w : OutStr L) : Finset (Fin L) := univ.filter fun ℓ => (w ℓ).IsInner

/-- Section 2.3.3: "N₀ := 3^{L-m}".  Meant for `m ≤ L`; for `m > L` the subtraction of natural
numbers is cut off at 0 and the value is 1. -/
def N0 (L m : ℕ) : ℕ := 3 ^ (L - m)
/-- Section 2.3.3: "D := 4^m". -/
def D (m : ℕ) : ℕ := 4 ^ m
/-- Section 2.3.3: "K := binom(L, m)", the number of subsets of `{1, …, L}` of size `m`. -/
def K (L m : ℕ) : ℕ := L.choose m

/-- The index `i` of an outer left variable `x_i` (the value at a `p` is never used). -/
def LeftVar.outerIndex : LeftVar → Fin 3
  | .x i => i
  | .p _ _ => 0
/-- The index pair `(i, j)` of an inner left variable `p_ij` (the value at an `x` is never used). -/
def LeftVar.innerIndex : LeftVar → Fin 2 × Fin 2
  | .x _ => (0, 0)
  | .p i j => (i, j)
/-- The index `j` of an outer right variable `y_j` (the value at a `q` is never used). -/
def RightVar.outerIndex : RightVar → Fin 3
  | .y j => j
  | .q _ _ => 0
/-- The index pair `(i, j)` of an inner right variable `q_ij` (the value at a `y` is never used). -/
def RightVar.innerIndex : RightVar → Fin 2 × Fin 2
  | .y _ => (0, 0)
  | .q i j => (i, j)
/-- The first index `i` of an outer output variable `z_ij` (the value at `z₀` is never used). -/
def OutVar.rowIndex : OutVar → Fin 3
  | .z i _ => i
  | .z0 => 0
/-- The second index `j` of an outer output variable `z_ij` (the value at `z₀` is never used). -/
def OutVar.colIndex : OutVar → Fin 3
  | .z _ j => j
  | .z0 => 0

/-- A string of `L - m` outer left variables `x_{i₁} ⋯ x_{i_{L-m}}`, written as the string of its
indices `i₁ ⋯ i_{L-m}`.  The same type is used for strings `y_{j₁} ⋯ y_{j_{L-m}}` of outer right
variables.  Section 2.3.3: these strings index the `N₀` rows of an `N₀ × D` matrix and the `N₀`
columns of a `D × N₀` matrix. -/
abbrev OuterStr (L m : ℕ) : Type := Fin (L - m) → Fin 3

/-- A string of `m` inner left variables `π = p_{i₁j₁} ⋯ p_{i_m j_m}`, written as the string of its
index pairs.  The same type is used for strings `π' = q_{i₁j₁} ⋯ q_{i_m j_m}` of inner right
variables, so that the paper's `π'`, "with the same indices" as `π`, is the same element of this
type as `π`. Section 2.3.3: these strings index the `D` columns of an `N₀ × D` matrix and the `D`
rows of a `D × N₀` matrix. With this convention the paper's "(AB)[r, c] := ∑_π A[r, π] B[π', c]" is
the usual matrix product. -/
abbrev InnerStr (m : ℕ) : Type := Fin m → Fin 2 × Fin 2

/-- The levels of a set `Q` of `m` levels "in the order of the levels" (Section 2.3.3): the `k`-th
lowest level of `Q`. -/
def innerLevel {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) : Fin m ↪o Fin L :=
  Q.orderEmbOfFin hQ

/-- The number of levels outside a set of `m` levels is `L - m`. -/
theorem card_compl_of_card_eq {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) :
    Qᶜ.card = L - m := by
  rw [Finset.card_compl, Fintype.card_fin, hQ]

/-- The levels outside a set `Q` of `m` levels, in the order of the levels: the `k`-th lowest level
outside `Q`. -/
def outerLevel {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) : Fin (L - m) ↪o Fin L :=
  Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ)

/-- Section 2.3.3: "its outer part is the string of its variables at the other levels", for a left
string whose inner set has `m` elements. -/
def outerPartL {L m : ℕ} (u : LeftStr L) (h : (innerSetL u).card = m) : OuterStr L m :=
  fun k => (u (outerLevel (innerSetL u) h k)).outerIndex
/-- Section 2.3.3: "The inner part of a string is the string of its variables at the levels of its
inner set, in the order of the levels", for a left string whose inner set has `m` elements. -/
def innerPartL {L m : ℕ} (u : LeftStr L) (h : (innerSetL u).card = m) : InnerStr m :=
  fun k => (u (innerLevel (innerSetL u) h k)).innerIndex
/-- The outer part of a right string whose inner set has `m` elements. -/
def outerPartR {L m : ℕ} (v : RightStr L) (h : (innerSetR v).card = m) : OuterStr L m :=
  fun k => (v (outerLevel (innerSetR v) h k)).outerIndex
/-- The inner part of a right string whose inner set has `m` elements. -/
def innerPartR {L m : ℕ} (v : RightStr L) (h : (innerSetR v).card = m) : InnerStr m :=
  fun k => (v (innerLevel (innerSetR v) h k)).innerIndex

/-- Section 2.3.3: "if the variables of w at the levels outside Q are z_{i₁j₁}, …, z_{i_{L-m}
j_{L-m}}, in the order of the levels, then the row of w is the string x_{i₁} ⋯ x_{i_{L-m}}". -/
def rowO {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m) : OuterStr L m :=
  fun k => (w (outerLevel (innerSetO w) h k)).rowIndex
/-- Section 2.3.3: "and its column is the string y_{j₁} ⋯ y_{j_{L-m}}". -/
def colO {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m) : OuterStr L m :=
  fun k => (w (outerLevel (innerSetO w) h k)).colIndex

/-- An `N₀ × D` matrix, its rows and columns indexed by strings as in Section 2.3.3. -/
abbrev LeftMat (L m : ℕ) : Type := Matrix (OuterStr L m) (InnerStr m) ℤ
/-- A `D × N₀` matrix, its rows and columns indexed by strings as in Section 2.3.3. -/
abbrev RightMat (L m : ℕ) : Type := Matrix (InnerStr m) (OuterStr L m) ℤ

/-- Section 2.3.3: "a[u] := X_Q[u] […] for all the left strings u […] whose inner set Q has exactly
m elements, and a[u] := 0 […] at every other string", where "X_Q[u]" is the entry of `X_Q` "at the
row and the column of u": the row is the outer part of `u` and the column is its inner part. The
family `X` gives a matrix `X Q` for every set `Q` of levels; only those with `|Q| = m` are used. -/
def arrayL {L : ℕ} (m : ℕ) (X : Finset (Fin L) → LeftMat L m) : LeftStr L → ℤ :=
  fun u =>
    if h : (innerSetL u).card = m then X (innerSetL u) (outerPartL u h) (innerPartL u h) else 0

/-- Section 2.3.3: "b[v] := Y_Q[v]" for the right strings `v` whose inner set `Q` has exactly `m`
elements, "the row given by the inner part of v and the column by the outer part", and `b[v] := 0`
at every other string. -/
def arrayR {L : ℕ} (m : ℕ) (Y : Finset (Fin L) → RightMat L m) : RightStr L → ℤ :=
  fun v =>
    if h : (innerSetR v).card = m then Y (innerSetR v) (innerPartR v h) (outerPartR v h) else 0

/-! ### 2.3.4 Tiling the N × D × N product by products of shape N₀ × D × N₀: the number `M` -/

/-- Section 2.3.4: "M := K N₀²". -/
def M (L m : ℕ) : ℕ := K L m * N0 L m ^ 2

/-! ### 2.4.1 Sharing the encoding -/

/-- Section 2.4.1: "The encoding of a is the array of the 10^L numbers Φ_τ(a), indexed by the leaves
τ." -/
def encodingL {L : ℕ} (a : LeftStr L → ℤ) : Leaf L → ℤ := fun τ => Phi τ a

/-- Section 2.4.1: "The encoding of b, the array of the numbers Ψ_τ(b)". -/
def encodingR {L : ℕ} (b : RightStr L → ℤ) : Leaf L → ℤ := fun τ => Psi τ b

/-! ### 2.4.2 Skipping the calls that are not needed -/

/-- Section 2.4.2: "for a set S of output strings and an output variable z, the slice S_z is the set
of output strings w' with z w' ∈ S". -/
def sliceSet {n : ℕ} (S : Finset (OutStr (n + 1))) (z : OutVar) : Finset (OutStr n) :=
  univ.filter fun w' => (Fin.cons z w' : OutStr (n + 1)) ∈ S

/-- Section 2.4.2, step (2) of `Pruned`: "let S_λ be the union of the slices S_z over the z to which
λ contributes". -/
def childSet {n : ℕ} (S : Finset (OutStr (n + 1))) (lam : Term) : Finset (OutStr n) :=
  (univ.filter fun z => lam.Contributes z).biUnion fun z => sliceSet S z

/-- Section 2.4.2: "an array on S assigns an integer to each string of S".  We write such an array
as a function on all output strings that is 0 outside `S`; this restricts an array to `S`. -/
def restrictTo {n : ℕ} (S : Finset (OutStr n)) (c : OutStr n → ℤ) : OutStr n → ℤ :=
  fun w => if w ∈ S then c w else 0

/-- A call of `Pruned`.  `vertex` is the vertex `τ₁⋯τ_k` at which it is made, as the pair of its
depth `k` and the string of terms.  `passed` is the set that is passed to it, as the pair of the
length of its strings and the set. -/
structure PrunedCall where
  vertex : Σ k, Vertex k
  passed : Σ n, Finset (OutStr n)

/-- The same call, seen from one level higher: the vertex `τ₁⋯τ_k` below the child `λ` is the vertex
`λ τ₁⋯τ_k`. -/
def PrunedCall.under (lam : Term) (c : PrunedCall) : PrunedCall where
  vertex := ⟨c.vertex.1 + 1, (Fin.cons lam c.vertex.2 : Vertex (c.vertex.1 + 1))⟩
  passed := c.passed

/-- Section 2.4.2: "Pruned_{τ₁⋯τ_k}(S), for a set S of output strings of length L - k, returns the
array returned by the vertex τ₁⋯τ_k of Full, restricted to the strings in S: (1) If k = L, then look
up Φ_τ(a) and Ψ_τ(b) from the precomputed encodings (Section 2.4.1) and return Φ_τ(a) Ψ_τ(b) for the
leaf τ = τ₁⋯τ_L. (2) For each term λ of Schönhage's identity, let S_λ be the union of the slices S_z
over the z to which λ contributes, i.e., S_{P_ij} := S_{z_ij} ∪ S_{z₀} and S_{P₀} := S_{z₀}. (3) For
each term λ of Schönhage's identity with S_λ ≠ ∅, compute C_λ := Pruned_{τ₁⋯τ_k λ}(S_λ), an array on
S_λ. (4) Return the array c on S whose slices are c_{z_ij} := C_{P_ij} and c_{z₀} := ∑_λ C_λ,
restricted to S_{z_ij} and to S_{z₀}."

`Pruned.run` is this recursion, and it also keeps a record of the calls.  Its first component is the
array that is returned.  Its second component lists all the calls that are made, this one included,
each with the set passed to it.  Vertices are named relative to the call we start from, so for the
call at the root they are the vertices of the paper.

Here `n = L - k`.  The vertex `τ₁⋯τ_k` enters only through the look-ups of step (1), so it is passed
as the parts of the two encodings that lie below it: `encA τ'` is the entry of the encoding of `a`
at the leaf `τ₁⋯τ_k τ'`, and likewise `encB`.  At the root these are the two encodings themselves,
and the child `λ` receives their slices at `λ`.  For a term `λ` with `S_λ = ∅` no call is made:
nothing is recorded, and `C_λ` is written as the zero array; step (4) does not read it, because then
`S_{z₀}`, and `S_{z_ij}` if `λ = P_ij`, are empty.  In step (1) the number is returned as an array
on `S`, like every other result; `S` then consists of the empty string, except when `Pruned` is
called at the root with `L = 0` and `S = ∅`. -/
def Pruned.run : (n : ℕ) → (Leaf n → ℤ) → (Leaf n → ℤ) → Finset (OutStr n) →
    (OutStr n → ℤ) × Multiset PrunedCall
  | 0, encA, encB, S =>
    (restrictTo S fun _ => encA Fin.elim0 * encB Fin.elim0, {⟨⟨0, Fin.elim0⟩, ⟨0, S⟩⟩})
  | n + 1, encA, encB, S =>
    let R : Term → (OutStr n → ℤ) × Multiset PrunedCall := fun lam =>
      if (childSet S lam).Nonempty then
        Pruned.run n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam)
      else (0, 0)
    (restrictTo S fun w =>
        match w 0 with
        | .z i j => (R (.P i j)).1 (Fin.tail w)
        | .z0 => ∑ lam, (R lam).1 (Fin.tail w),
      ⟨⟨0, Fin.elim0⟩, ⟨n + 1, S⟩⟩ ::ₘ
        univ.val.bind fun lam => ((R lam).2).map (PrunedCall.under lam))

/-- The array that `Pruned(S)` returns. -/
def Pruned (n : ℕ) (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) : OutStr n → ℤ :=
  (Pruned.run n encA encB S).1

/-- All the calls that `Pruned(S)` makes, itself included, each with the set passed to it. -/
def Pruned.calls (n : ℕ) (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) : Multiset PrunedCall :=
  (Pruned.run n encA encB S).2

/-- The leaves that `Pruned(U)`, called at the root, visits: the vertices at depth `L` among its
calls. -/
def Pruned.Visits {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) (τ : Leaf L) : Prop :=
  ∃ c ∈ Pruned.calls L encA encB U, c.vertex = ⟨L, τ⟩

/-- The total size of the sets passed to the calls that `Pruned(U)` makes. -/
def Pruned.totalSize {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) : ℕ :=
  ((Pruned.calls L encA encB U).map fun c => c.passed.2.card).sum

/-- Section 2.4.2: "For a set U of output strings of length L, we write Leaves(U) for the set of
leaves that contribute to some output string of U." -/
def Leaves {L : ℕ} (U : Finset (OutStr L)) : Finset (Leaf L) :=
  univ.filter fun τ => ∃ w ∈ U, Leaf.Contributes τ w

/-! ### 2.4.3 Few leaves contribute to a sparse set of entries -/

/-- The term that the private leaf has at a level where the output string has the variable `z`:
`P₀` for `z₀` and `P_ij` for `z_ij`. -/
def OutVar.privateTerm : OutVar → Term
  | .z i j => .P i j
  | .z0 => .P0

/-- Section 2.4.3: "the leaves contributing to an output string with inner set Q are the 10^m leaves
that choose any term at each of the m levels of Q, but P_ij at every level outside Q where the
output string has z_ij. We call the one that chooses P₀ at every level of Q the private leaf of the
output string." -/
def privateLeaf {L : ℕ} (w : OutStr L) : Leaf L := fun ℓ => (w ℓ).privateTerm

/-- The set of levels at which a leaf chooses `P₀`. -/
def P0Levels {L : ℕ} (τ : Leaf L) : Finset (Fin L) := univ.filter fun ℓ => τ ℓ = Term.P0

/-- Section 2.4.3: "we define the order of a leaf as m minus the number of levels at which it
chooses P₀." The order is an integer; it is negative for a leaf that chooses `P₀` at more than `m`
levels. -/
def order {L : ℕ} (m : ℕ) (τ : Leaf L) : ℤ := (m : ℤ) - ((P0Levels τ).card : ℤ)

/-- Section 2.4.3: "α_d := binom(m, d) 9^d". -/
def alpha (m d : ℕ) : ℕ := m.choose d * 9 ^ d

/-- Section 2.4.3: "β_d := binom(L, m-d) 9^{L-m+d}".  Meant for `d ≤ m ≤ L`; outside this range the
subtractions of natural numbers are cut off at 0 and the value has no meaning. -/
def beta (L m d : ℕ) : ℕ := L.choose (m - d) * 9 ^ (L - m + d)

end ThreeSumApsp

end Sec2Definitions

/-!
## Section 2: statements

The numbered lemmas and equations of Section 2 of the paper, and the figures that
assert something of their own.

* Equation (1) is `Eq_1`. Equations (2) and (3) are the definitions `Mult` and `gamma`. Equation (4)
  is the display of `Lemma_9`. Equation (5) is stated in three pieces: `Eq_5_ratio`, `Eq_5_bound`,
  `Eq_5`. Equation (6) is `Eq_6`.
* Lemmas 6 to 11 are `Lemma_6` to `Lemma_11`, each as one statement.
* Of Figure 3 the two worked examples of the caption are stated: `Figure_3`. Of Figure 4 the worked
  example is stated: `Figure_4`. Figure 6 is `Figure_6`; the two counts
  `Sec2_card_contributing_of_order` and `Sec2_card_outStr_of_leaf` say what its numbers count.
* Theorem 5 is a sentence about a machine. It is `Items.Theorem_5`. So of the tiling (Section 2.3.4)
  and of the proof of Theorem 5 (Section 2.4.4) nothing is stated here but the number `M` and
  equation (6): the statements of this part are about a single run of the recursion.
* Remark 12 makes no mathematical claim. Figure 2 recalls Strassen's recursion for intuition; only
  identity (1) is stated. Figure 5 makes no claim of its own. Figure 7 draws the count of Lemma 11;
  two remarks of its caption, that "the bound |U|α_d grows with d up to d ≈ 0.9m" and that the proof
  splits at a point "which is not necessarily where the two bounds cross", are not stated.

A hypothesis that is not in the printed text is marked NOTE in the docstring. A hypothesis of the
printed text that is not needed (such as m ≥ 1, Section 2.3.3) is left out without a mark.
-/

section Sec2Statements

open Finset

namespace PaperStatements

open ThreeSumApsp

/-! ### 2.1 Strassen's recursive algorithm -/

/-- Equation (1) and the display after it: Strassen's seven products give the product of
two 2 × 2 matrices.  The entries may be blocks, so they are taken in a ring that need not be
commutative. -/
def Eq_1 : Prop :=
  ∀ {R : Type} [Ring R] (a11 a12 a21 a22 b11 b12 b21 b22 : R),
    !![a11, a12; a21, a22] * !![b11, b12; b21, b22] =
      !![(a11 + a22) * (b11 + b22) + a22 * (b21 - b11) - (a11 + a12) * b22
            + (a12 - a22) * (b21 + b22),
         a11 * (b12 - b22) + (a11 + a12) * b22;
         (a21 + a22) * b11 + a22 * (b21 - b11),
         (a11 + a22) * (b11 + b22) - (a21 + a22) * b11 + a11 * (b12 - b22)
            + (a21 - a11) * (b11 + b12)]

/-! ### 2.2 Schönhage's identity for an inner product and an outer product -/

/-- **Lemma 6**.  "Summing over the ten terms, ∑_λ φ_λ ψ_λ χ_λ = G + E, where E :=
∑_{i,j=1}^{3} (x_i q̂_ij + p̂_ij y_j + p̂_ij q̂_ij) z_ij."  An identity of polynomials with integer
coefficients in the 24 variables. -/
def Lemma_6 : Prop :=
  ∑ lam, formL (phi lam) * formR (psi lam) * formO (chi lam) = G + E

/-! ### 2.3.1 The recursion -/

/-- Figure 3: "For instance, A_{P₃₁} = a_{x₃} - a_{p₁₁} - a_{p₂₁} and
A_{P₀} = -a_{x₁} - a_{x₂} - a_{x₃}."  (Indices are counted from 0 in Lean.) -/
def Figure_3 : Prop :=
  ∀ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (u' : LeftStr L),
    encodeStepL (.P 2 0) a u' = sliceAt a (.x 2) u' - sliceAt a (.p 0 0) u' - sliceAt a (.p 1 0) u'
      ∧ encodeStepL .P0 a u'
        = -sliceAt a (.x 0) u' - sliceAt a (.x 1) u' - sliceAt a (.x 2) u'

/-! ### 2.3.2 Unraveling the recursion computation -/

/-- **Lemma 7**.  "At the leaf τ, Full(a, b) multiplies Φ_τ(a) by Ψ_τ(b), and it returns
Mult(a, b)." -/
def Lemma_7 : Prop :=
  ∀ {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ),
    (∀ τ : Leaf L, Full.multipliedAt L a b τ = (Phi τ a, Psi τ b)) ∧ Full L a b = Mult a b

/-- **Lemma 8**.  "For all arrays a, b and every output string w,
Mult(a, b)[w] = ∑_{u,v} γ(u₁, v₁, w₁) γ(u₂, v₂, w₂) ⋯ γ(u_L, v_L, w_L) a[u] b[v],
the sum over all left strings u and right strings v." -/
def Lemma_8 : Prop :=
  ∀ {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : OutStr L),
    Mult a b w = ∑ u, ∑ v, (∏ ℓ, gamma (u ℓ) (v ℓ) (w ℓ)) * a u * b v

/-! ### 2.3.3 Batch computation of multiple matrix products -/

/-- Figure 4, for `L = 6` and `m = 2`.  This docstring counts levels and indices from 1,
as the paper does; the Lean text counts them from 0, so that the inner set {2, 5} is `{1, 4}` and x₁
is `.x 0`.  The strings `u = x₁ p₁₁ x₂ x₃ p₂₂ x₁`, `v = y₃ q₁₁ y₁ y₃ q₂₂ y₂` and
`w = z₁₃ z₀ z₂₁ z₃₃ z₀ z₁₂` have the inner set `{2, 5}`; `u` has the outer part `x₁x₂x₃x₁` and the
inner part `p₁₁p₂₂`; `v` has the inner part `q₁₁q₂₂` and the outer part `y₃y₁y₃y₂`; `w` has the row
`x₁x₂x₃x₁` and the column `y₃y₁y₃y₂`.  The sizes `81 × 16`, `16 × 81` and `81 × 81` of the matrices
and the number `binom(6, 2) = 15` of products, which the figure also shows, are not stated here. -/
def Figure_4 : Prop :=
  innerSetL (![.x 0, .p 0 0, .x 1, .x 2, .p 1 1, .x 0] : LeftStr 6) = {1, 4}
    ∧ innerSetR (![.y 2, .q 0 0, .y 0, .y 2, .q 1 1, .y 1] : RightStr 6) = {1, 4}
    ∧ innerSetO (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6) = {1, 4}
    ∧ ∃ (hu : (innerSetL (![.x 0, .p 0 0, .x 1, .x 2, .p 1 1, .x 0] : LeftStr 6)).card = 2)
        (hv : (innerSetR (![.y 2, .q 0 0, .y 0, .y 2, .q 1 1, .y 1] : RightStr 6)).card = 2)
        (hw : (innerSetO (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6)).card = 2),
        outerPartL _ hu = ![0, 1, 2, 0] ∧ innerPartL _ hu = ![(0, 0), (1, 1)]
          ∧ innerPartR _ hv = ![(0, 0), (1, 1)] ∧ outerPartR _ hv = ![2, 0, 2, 1]
          ∧ rowO _ hw = ![0, 1, 2, 0] ∧ colO _ hw = ![2, 0, 2, 1]

/-- **Lemma 9**.  "For the input arrays a, b above and every output string w whose inner
set Q has exactly m elements, Mult(a, b)[w] = (X_Q Y_Q)[w]."  (Equation (4).) -/
def Lemma_9 : Prop :=
  ∀ {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Y : Finset (Fin L) → RightMat L m)
    (w : OutStr L) (h : (innerSetO w).card = m),
    Mult (arrayL m X) (arrayR m Y) w
      = (X (innerSetO w) * Y (innerSetO w)) (rowO w h) (colO w h)

/-! ### 2.4.2 Skipping the calls that are not needed -/

/-- **Lemma 10**, its three claims together.  "Let a and b be input arrays, and let U be a
set of output strings of length L. Called at the root, Pruned(U) returns Mult(a, b) restricted to U.
The leaves it visits are exactly those of Leaves(U), and the sets passed to the calls it makes have
total size at most (L+1) |Leaves(U)|."

NOTE.  The hypothesis `0 < L ∨ U.Nonempty` of the second claim is not in the paper.  It excludes
only the case `L = 0`, `U = ∅`, in which the root is itself a leaf, so that the call at the root
visits it, while `Leaves(∅)` is empty.  In the paper `L ≥ m ≥ 1`, and `Pruned` is run only on
nonempty sets (Section 2.4.4). -/
def Lemma_10 : Prop :=
  ∀ {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (U : Finset (OutStr L)),
    Pruned L (encodingL a) (encodingR b) U = restrictTo U (Mult a b)
      ∧ (0 < L ∨ U.Nonempty →
          ∀ τ : Leaf L, Pruned.Visits (encodingL a) (encodingR b) U τ ↔ τ ∈ Leaves U)
      ∧ Pruned.totalSize (encodingL a) (encodingR b) U ≤ (L + 1) * (Leaves U).card

/-! ### 2.4.3 Few leaves contribute to a sparse set of entries -/

/-- Section 2.4.3: "exactly α_d := binom(m, d) 9^d leaves of order d contribute to an output
string".  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements. -/
def Sec2_card_contributing_of_order : Prop :=
  ∀ {L m : ℕ} (w : OutStr L), (innerSetO w).card = m →
  ∀ d : ℕ,
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card = alpha m d

/-- Section 2.4.3: "A leaf of order d contributes to binom(L-m+d, d) output strings, one for each
inner set of size m that contains the m-d levels at which it chooses P₀."  Only the number is
stated.  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements.

NOTE.  `m ≤ L` is left implicit in the paper. -/
def Sec2_card_outStr_of_leaf : Prop :=
  ∀ {L m : ℕ}, m ≤ L →
  ∀ (d : ℕ) (τ : Leaf L), order m τ = d →
    (univ.filter fun w : OutStr L => (innerSetO w).card = m ∧ Leaf.Contributes τ w).card
      = (L - m + d).choose d

/-- Section 2.4.3, the equality in equation (5), for every `L ≥ m` (it is used again as equation (7)
in Section 4.3): "β_d / β_{d-1} = 9(m-d+1) / (L-m+d)" for `1 ≤ d ≤ m`.

NOTE.  The paper prints the equality under `L = 19m` in (5) and under `L ≥ 10m` in (7); here it is
stated for every `L ≥ m`. -/
def Eq_5_ratio : Prop :=
  ∀ {L m : ℕ}, m ≤ L →
  ∀ d : ℕ, 1 ≤ d → d ≤ m →
    (beta L m d : ℚ) / (beta L m (d - 1) : ℚ)
      = 9 * ((m : ℚ) - (d : ℚ) + 1) / ((L : ℚ) - (m : ℚ) + (d : ℚ))

/-- Section 2.4.3, the inequalities in equation (5): "if L = 19m, then for 1 ≤ d ≤ m we have
β_d / β_{d-1} = 9(m-d+1)/(L-m+d) ≤ 9m/(18m+1) < 1/2". -/
def Eq_5_bound : Prop :=
  ∀ m d : ℕ, 1 ≤ d → d ≤ m →
    (beta (19 * m) m d : ℚ) / (beta (19 * m) m (d - 1) : ℚ) ≤ 9 * (m : ℚ) / (18 * (m : ℚ) + 1)
      ∧ 9 * (m : ℚ) / (18 * (m : ℚ) + 1) < 1 / 2

/-- **Equation (5)**, conclusion: if `L = 19m` then "β_d ≤ 2^{-d} M", for `0 ≤ d ≤ m`.
The inequality is multiplied out. -/
def Eq_5 : Prop :=
  ∀ m d : ℕ, d ≤ m → 2 ^ d * beta (19 * m) m d ≤ M (19 * m) m

/-- Figure 6, for `L = 6`, `m = 2` and the output string `w = z₁₃ z₀ z₂₁ z₃₃ z₀ z₁₂` of
Figure 4: its private leaf is `P₁₃ P₀ P₂₁ P₃₃ P₀ P₁₂`, and the numbers of the figure, evaluated:
`α₀ = 1`, `α₁ = 18`, `α₂ = 81`, `binom(5, 1) = 5` and `binom(6, 2) = 15` (the "1 output string" of
the private leaf, `binom(4, 0) = 1`, is left out).  That `α_d` leaves of order `d` contribute to
`w`, and that a leaf of order `d` contributes to `binom(L-m+d, d)` output strings, is stated in
general by `sec2_card_contributing_of_order` and `sec2_card_outStr_of_leaf`. -/
def Figure_6 : Prop :=
  privateLeaf (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6)
      = ![.P 0 2, .P0, .P 1 0, .P 2 2, .P0, .P 0 1]
    ∧ alpha 2 0 = 1 ∧ alpha 2 1 = 18 ∧ alpha 2 2 = 81
    ∧ (6 - 2 + 1).choose 1 = 5 ∧ (6 - 2 + 2).choose 2 = 15

/-- **Lemma 11**, both inequalities together.  "For every set U of output strings whose inner
sets have exactly m elements, |Leaves(U)| ≤ ∑_{d=0}^{m} min{|U| α_d, β_d}, and if L = 19m,
then |Leaves(U)| ≤ 2^{-m/9} (2^m |U| + 2M)." -/
def Lemma_11 : Prop :=
  ∀ {L m : ℕ} (U : Finset (OutStr L)), (∀ w ∈ U, (innerSetO w).card = m) →
    (Leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d)
      ∧ (L = 19 * m →
          ((Leaves U).card : ℝ)
            ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M L m : ℝ)))

/-! ### 2.4.4 Proof of Theorem 5 -/

/-- **Equation (6)**, the second consequence of `N ≥ D^18`: "10^L ≤ 2^{-m/9} N N₀", for
`L = 19m`. -/
def Eq_6 : Prop :=
  ∀ m N : ℕ, D m ^ 18 ≤ N →
    (10 : ℝ) ^ (19 * m) ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * (N : ℝ) * (N0 (19 * m) m : ℝ)

end PaperStatements

end Sec2Statements

/-!
## Section 3: definitions

Definitions used by the statements of Section 3, "Exact Triangle reduces to computing certain
entries of a thin matrix product".  They follow the paper's order and names.  Only what the
statements need, directly or through another definition, is defined here; some of the definitions
are used by the statements about programs and not by those of Section 3.

Conventions used throughout.

* A part of `n` vertices is the type `Fin n`.  A pair `(a, b) ∈ A × B` is an element of
  `Fin n × Fin n`, a triple `(a, b, c) ∈ A × B × C` an element of `Fin n × Fin n × Fin n`.
* The paper numbers the pieces from 1; here pieces and chunks are numbered from 0.
* `√D` is the real square root `Real.sqrt D`, `⌊·⌋` and `⌈·⌉` are `Nat.floor` and `Nat.ceil` of real
  numbers, and `log` is the natural logarithm `Real.log` unless a base is written.
* `x ≡ y (mod p)` is `Int.ModEq`, written `x ≡ y [ZMOD p]`.  A residue or label in `ℤ_p` is an
  element of `Fin p`.
* No definition of this part mentions time. -/

section Sec3Definitions

namespace ThreeSumApsp

/-! ### 3.1 The Lopsided All-Edges Sparse Triangle problem -/

/-- **Definition 13**, the input: "an unweighted undirected tripartite graph with two parts
A and B of n vertices each and a middle part M [...], with arbitrary edges in M × A and M × B.  Let
W ⊆ A × B be the set of edges between A and B."  The bound "of at most D vertices" on the middle
part is `LopInstance.MiddleAtMost`. -/
structure LopInstance (n : ℕ) where
  /-- The middle part `M`. -/
  M : Type
  /-- The middle part is finite. -/
  [fintypeM : Fintype M]
  /-- `adjA a v`: the vertex `a ∈ A` and the middle vertex `v ∈ M` are adjacent. -/
  adjA : Fin n → M → Prop
  /-- `adjB v b`: the middle vertex `v ∈ M` and the vertex `b ∈ B` are adjacent. -/
  adjB : M → Fin n → Prop
  /-- The set `W ⊆ A × B` of edges between `A` and `B`; Section 3.1 calls its elements the query
  pairs. -/
  W : Finset (Fin n × Fin n)

attribute [instance] LopInstance.fintypeM

/-- Definition 13: "a middle part M of at most D vertices".  An instance of Lop-AE-SparseTri(n, D),
and of #Lop-AE-SparseTri(n, D), is an `I : LopInstance n` with `I.MiddleAtMost D`. -/
def LopInstance.MiddleAtMost {n : ℕ} (I : LopInstance n) (D : ℕ) : Prop :=
  Fintype.card I.M ≤ D

/-- Definitions 13 and 14: the common neighbors of `a` and `b` in `M`. -/
def LopInstance.commonNeighbors {n : ℕ} (I : LopInstance n) (a b : Fin n) : Set I.M :=
  {v | I.adjA a v ∧ I.adjB v b}

/-- Definition 13: the pair `(a, b)` "lies in a triangle with some vertex of M, that is, [...] a and
b have a common neighbor in M". -/
def LopInstance.InTriangle {n : ℕ} (I : LopInstance n) (a b : Fin n) : Prop :=
  ∃ v : I.M, I.adjA a v ∧ I.adjB v b

/-- **Definition 14**: "the number of triangles it lies in, that is, the number of common
neighbors of a and b in M". -/
noncomputable def LopInstance.numTriangles {n : ℕ} (I : LopInstance n) (a b : Fin n) : ℕ :=
  (I.commonNeighbors a b).ncard

/-- **Definition 13**, the task: "Decide, for every edge (a, b) ∈ W, whether it lies in a triangle
with some vertex of M".  `ans` is a correct answer to the instance `I` of Lop-AE-SparseTri; its
values outside `W` are not constrained. -/
def LopInstance.IsDetectionAnswer {n : ℕ} (I : LopInstance n) (ans : Fin n × Fin n → Bool) : Prop :=
  ∀ q ∈ I.W, (ans q = true ↔ I.InTriangle q.1 q.2)

/-- Footnote 8, Section 3.1: "An instance of #Lop-AE-SparseTri(n,D) asks for the wanted entries of a
thin matrix product of two 0/1 matrices."  This is the instance that two matrices and a set `W` of
positions describe: the middle part is the set of the `D` column indices of `X`, and adjacency means
that the entry is 1. -/
def LopInstance.ofMatrices {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ) (Y : Matrix (Fin D) (Fin n) ℤ)
    (W : Finset (Fin n × Fin n)) : LopInstance n where
  M := Fin D
  adjA a v := X a v = 1
  adjB v b := Y v b = 1
  W := W

/-! #### Cutting a set of pairs into sets of bounded size

Corollary 15 ("splitting W into sets of at most n²/√D query pairs") and the proof of Theorem 17
("cut it into chunks of at most n²/√D query pairs") cut a set of pairs into smaller sets.  The paper
does not say how; we cut along the row-major order of the pairs. -/

/-- The position of the pair `(a, b)` in the row-major order of `A × B`. -/
def pairIndex {n : ℕ} (q : Fin n × Fin n) : ℕ := q.1.val * n + q.2.val

/-- The number of pairs of `S` that come before `q` in row-major order. -/
def rankIn {n : ℕ} (S : Finset (Fin n × Fin n)) (q : Fin n × Fin n) : ℕ :=
  (S.filter fun r => pairIndex r < pairIndex q).card

/-- The `j`-th chunk (`j = 0, 1, …`) of `S` when `S` is cut, in row-major order, into chunks of
`cap` pairs each (the last one may be smaller). -/
def chunk {n : ℕ} (S : Finset (Fin n × Fin n)) (cap j : ℕ) : Finset (Fin n × Fin n) :=
  S.filter fun q => rankIn S q / cap = j

/-- The number `⌈|S| / cap⌉` of nonempty chunks of `S` (for `cap ≥ 1`). -/
noncomputable def numChunks {n : ℕ} (S : Finset (Fin n × Fin n)) (cap : ℕ) : ℕ :=
  ⌈(S.card : ℝ) / (cap : ℝ)⌉₊

/-- The largest number of query pairs that is "at most n²/√D" (Corollary 15 and Theorem 17;
Theorem 5 has "at most N²/√D"): `⌊n²/√D⌋`. -/
noncomputable def queryCap (n D : ℕ) : ℕ := ⌊(n : ℝ) ^ 2 / Real.sqrt D⌋₊

/-! ### 3.2 A deterministic reduction from Exact Triangle to Lop-AE-SparseTri -/

/-- Section 3.2: "An instance of Exact Triangle [...] consists of a complete tripartite graph on
vertex parts A, B, C of n vertices each, and an integer weight w(e) on every edge".  The three
fields are the weights `w(a,b)`, `w(b,c)` and `w(a,c)`.  The type `R` of the weights is `ℤ` in
Section 3; Section 5 also uses real weights.  The bound on the weights is a separate predicate
(`WeightsBoundedBy`, `WeightsPolyBounded`). -/
structure TriangleInstance (R : Type) (n : ℕ) where
  /-- `wAB a b` is the weight `w(a,b)` of the edge between `a ∈ A` and `b ∈ B`. -/
  wAB : Fin n → Fin n → R
  /-- `wBC b c` is the weight `w(b,c)` of the edge between `b ∈ B` and `c ∈ C`. -/
  wBC : Fin n → Fin n → R
  /-- `wAC a c` is the weight `w(a,c)` of the edge between `a ∈ A` and `c ∈ C`. -/
  wAC : Fin n → Fin n → R

namespace TriangleInstance

/-- Section 3.2: "Let S(a,b,c) := w(a,b) + w(b,c) + w(a,c)." -/
def S {R : Type} [Add R] {n : ℕ} (T : TriangleInstance R n) (a b c : Fin n) : R :=
  T.wAB a b + T.wBC b c + T.wAC a c

/-- Section 3.2: "A zero triangle is a triangle (a,b,c) ∈ A × B × C with S(a,b,c) = 0". -/
def IsZeroTriangle {R : Type} [Add R] [Zero R] {n : ℕ} (T : TriangleInstance R n) (a b c : Fin n) :
    Prop :=
  T.S a b c = 0

/-- Section 3.2: "the task is to decide whether one exists". -/
def HasZeroTriangle {R : Type} [Add R] [Zero R] {n : ℕ} (T : TriangleInstance R n) : Prop :=
  ∃ a b c : Fin n, T.IsZeroTriangle a b c

/-- Every weight has absolute value at most `U`. -/
def WeightsBoundedBy {R : Type} [Lattice R] [AddGroup R] {n : ℕ} (T : TriangleInstance R n)
    (U : R) : Prop :=
  (∀ a b, |T.wAB a b| ≤ U) ∧ (∀ b c, |T.wBC b c| ≤ U) ∧ (∀ a c, |T.wAC a c| ≤ U)

/-- Section 3.2: "with |w(e)| ≤ n^ν for some constant ν ≥ 1".  `κ`, the paper's ν, is a real
number. -/
def WeightsPolyBounded {n : ℕ} (T : TriangleInstance ℤ n) (κ : ℝ) : Prop :=
  (∀ a b, ((|T.wAB a b| : ℤ) : ℝ) ≤ (n : ℝ) ^ κ) ∧ (∀ b c, ((|T.wBC b c| : ℤ) : ℝ) ≤ (n : ℝ) ^ κ) ∧
    (∀ a c, ((|T.wAC a c| : ℤ) : ℝ) ≤ (n : ℝ) ^ κ)

/-- A correct answer to the search version, Section 3.2: "the search version, which asks the
algorithm to find a zero triangle if one exists".  `some (a, b, c)` must be a zero triangle, and
`none` means that there is none. -/
def IsSearchAnswer {R : Type} [Add R] [Zero R] {n : ℕ} (T : TriangleInstance R n)
    (r : Option (Fin n × Fin n × Fin n)) : Prop :=
  (∀ a b c, r = some (a, b, c) → T.IsZeroTriangle a b c) ∧ (r = none → ¬ T.HasZeroTriangle)

end TriangleInstance

/-- Section 3.2: a zero triangle of "an instance on an arbitrary n-vertex
graph": three pairwise adjacent vertices whose three edge weights sum to zero.  `w u v` is the
weight of the edge `{u, v}`; only the values `w u v`, `w v x`, `w u x`, in this order of the
arguments, are read, so `w` need not be assumed symmetric. -/
def GraphHasZeroTriangle {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℤ) : Prop :=
  ∃ u v x : Fin n, G.Adj u v ∧ G.Adj v x ∧ G.Adj u x ∧ w u v + w v x + w u x = 0

/-! #### Hashing modulo a prime (proof of Theorem 17) -/

open Classical in
/-- Proof of Theorem 17: the primes "p ∈ [√D/2, √D)", called "the primes in the range". -/
noncomputable def primesInRange (D : ℕ) : Finset ℕ :=
  (Finset.range D).filter fun p => p.Prime ∧ Real.sqrt D / 2 ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D

namespace TriangleInstance

/-- Proof of Theorem 17: "For every prime p in the range we count the triples with S(a,b,c) ≡ 0 (mod
p)."  This is that count. -/
def countZeroMod {n : ℕ} (T : TriangleInstance ℤ n) (p : ℕ) : ℕ :=
  (Finset.univ.filter fun ((a, b, c) : Fin n × Fin n × Fin n) => T.S a b c ≡ 0 [ZMOD (p : ℤ)]).card

/-- Proof of Theorem 17: "We select the prime with the smallest count [...] and call it p."  The
paper does not say how ties are broken, so this is a predicate: `p` is a prime in the range whose
count is smallest. -/
def IsSelectedPrime {n : ℕ} (T : TriangleInstance ℤ n) (D p : ℕ) : Prop :=
  p ∈ primesInRange D ∧ ∀ q ∈ primesInRange D, T.countZeroMod p ≤ T.countZeroMod q

end TriangleInstance

/-! #### The instances (proof of Theorem 17) -/

/-- Proof of Theorem 17: "let s := ⌊√D⌋". -/
noncomputable def sOf (D : ℕ) : ℕ := ⌊Real.sqrt D⌋₊

/-- Proof of Theorem 17: the bound "⌈s/g⌉" on the number of vertices of a piece. -/
noncomputable def pieceSize (D g : ℕ) : ℕ := ⌈(sOf D : ℝ) / (g : ℝ)⌉₊

/-- Proof of Theorem 17: "split C into pieces C₁, …, C_h of at most ⌈s/g⌉ vertices each".  The paper
does not say how; we take blocks of `⌈s/g⌉` consecutive vertices.  `piece n D g k` is the paper's
`C_{k+1}`. -/
noncomputable def piece (n D g k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun c : Fin n => c.val / pieceSize D g = k

/-- Proof of Theorem 17: the number `h` of pieces, `⌈n / ⌈s/g⌉⌉` for the blocks of `piece`
(meaningful when `⌈s/g⌉ ≥ 1`). -/
noncomputable def numPieces (n D g : ℕ) : ℕ := ⌈(n : ℝ) / (pieceSize D g : ℝ)⌉₊

/-- The index of an instance built by the reduction of Theorem 17: a residue `ϱ ∈ ℤ_p`, the number
`j` of a chunk of `W_ϱ`, and the number `k` of a piece of `C`. -/
abbrev InstanceIndex (p : ℕ) : Type := Fin p × ℕ × ℕ

namespace TriangleInstance

/-- Proof of Theorem 17: "For ϱ ∈ ℤ_p let W_ϱ be the set of edges (a,b) ∈ A × B with w(a,b) ≡ ϱ (mod
p)". -/
def residueClass {n : ℕ} (T : TriangleInstance ℤ n) (p : ℕ) (ϱ : Fin p) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q : Fin n × Fin n => T.wAB q.1 q.2 ≡ ((ϱ : ℕ) : ℤ) [ZMOD (p : ℤ)]

/-- Proof of Theorem 17: "and cut it into chunks of at most n²/√D query pairs".  The `j`-th chunk of
`W_ϱ`. -/
noncomputable def chunkOf {n : ℕ} (T : TriangleInstance ℤ n) (D p : ℕ) (ϱ : Fin p) (j : ℕ) :
    Finset (Fin n × Fin n) :=
  chunk (T.residueClass p ϱ) (queryCap n D) j

/-- Proof of Theorem 17: "For each chunk 𝒬 ⊆ W_ϱ and each piece C_k form the instance of
Lop-AE-SparseTri(n, D) with query pairs W := 𝒬 and middle part C_k × ℤ_p [...], whose middle
vertices are pairs (vertex, label) [...], with a ∼ (c, σ) ⟺ σ ≡ w(a,c) + ϱ,   (c, σ) ∼ b ⟺ σ ≡
−w(b,c)   (mod p)." -/
noncomputable def lopInstance {n : ℕ} (T : TriangleInstance ℤ n) (D g p : ℕ) :
    InstanceIndex p → LopInstance n
  | (ϱ, j, k) =>
    { M := {c : Fin n // c ∈ piece n D g k} × Fin p
      adjA := fun a (c, σ) => ((σ : ℕ) : ℤ) ≡ T.wAC a c + ((ϱ : ℕ) : ℤ) [ZMOD (p : ℤ)]
      adjB := fun (c, σ) b => ((σ : ℕ) : ℤ) ≡ -T.wBC b c [ZMOD (p : ℤ)]
      W := T.chunkOf D p ϱ j }

/-- Proof of Theorem 17: "For each chunk 𝒬 ⊆ W_ϱ and each piece C_k" there is an instance; these
are the indices of all the instances. This set depends only on the Exact Triangle instance and on
`D`, `g`, `p`, not on any answer of the oracle. -/
noncomputable def instanceIndices {n : ℕ} (T : TriangleInstance ℤ n) (D g p : ℕ) :
    Finset (InstanceIndex p) :=
  Finset.univ.biUnion fun ϱ : Fin p =>
    ((Finset.range (numChunks (T.residueClass p ϱ) (queryCap n D))) ×ˢ
      (Finset.range (numPieces n D g))).image fun jk => (ϱ, jk)

/-! #### Witnesses (proof of Theorem 17) -/

/-- Proof of Theorem 17: "scan the piece C_k of its instance for a c with S(a,b,c) = 0".  The
vertices of the piece are tried in increasing order; the result is the first `c` found, or `none` if
the scan fails. -/
noncomputable def scanPiece {n : ℕ} (T : TriangleInstance ℤ n) (D g k : ℕ) (a b : Fin n) :
    Option (Fin n) :=
  ((List.finRange n).filter fun c => c ∈ piece n D g k).find? fun c => T.S a b c = 0

/-- Proof of Theorem 17: "For every query pair that the oracle accepts".  `ans ι` is the oracle's
answer to the instance with index `ι`.  The result is the set of all (instance, query pair of that
instance) that the oracle accepts; each of them calls for one scan. -/
noncomputable def acceptedPairs {n : ℕ} (T : TriangleInstance ℤ n) (D g p : ℕ)
    (ans : InstanceIndex p → Fin n × Fin n → Bool) : Finset (InstanceIndex p × (Fin n × Fin n)) :=
  ((T.instanceIndices D g p) ×ˢ Finset.univ).filter fun (ι, q) =>
    q ∈ (T.lopInstance D g p ι).W ∧ ans ι q = true

/-- Proof of Theorem 17: the scans, one after the other, over a list of accepted pairs: "We stop as
soon as a zero triangle is found."  The result is the triangle found (or `none`) together with the
number of scans that were carried out. -/
noncomputable def runScans {n : ℕ} (T : TriangleInstance ℤ n) (D g : ℕ) {p : ℕ} :
    List (InstanceIndex p × (Fin n × Fin n)) → Option (Fin n × Fin n × Fin n) × ℕ
  | [] => (none, 0)
  | ((_, _, k), a, b) :: rest =>
    match T.scanPiece D g k a b with
    | some c => (some (a, b, c), 1)
    | none => ((runScans T D g rest).1, (runScans T D g rest).2 + 1)

/-- Proof of Theorem 17: "For every query pair that the oracle accepts, scan [...]".  The paper does
not say in which order.  `L` is an order of the scans: a list in which every accepted pair occurs
exactly once. -/
def IsScanOrder {n : ℕ} (T : TriangleInstance ℤ n) (D g p : ℕ)
    (ans : InstanceIndex p → Fin n × Fin n → Bool) (L : List (InstanceIndex p × (Fin n × Fin n))) :
    Prop :=
  L.Nodup ∧ ∀ x, x ∈ L ↔ x ∈ T.acceptedPairs D g p ans

end TriangleInstance

/-! ### 3.4 3SUM and APSP reduce to Exact Triangle: the problems -/

/-- **3SUM**, Section 1: "Given n numbers, decide whether three of them sum to 0."  This is the
question that the problem `EndStatement.ThreeSum` asks.

NOTE.  We read "three of them" as three numbers at three different positions of the input. -/
abbrev ThreeSum {n : ℕ} (x : Fin n → ℤ) : Prop := EndStatement.ThreeSum.yes x

/-- **Convolution-3SUM**, Section 1.2: "do x₀, …, x_{n−1} satisfy x_i + x_j = x_{i+j} for some
i, j?" -/
def Convolution3SUM {R : Type} [Add R] {N : ℕ} (x : Fin N → R) : Prop :=
  ∃ (i j : Fin N) (h : i.val + j.val < N), x i + x j = x ⟨i.val + j.val, h⟩

/-- **Negative Triangle**, Section 1.2: "asks whether an edge-weighted graph has a triangle of
negative total weight".  The instances here are those of Exact Triangle. -/
def TriangleInstance.HasNegativeTriangle {R : Type} [Add R] [Zero R] [LT R] {n : ℕ}
    (T : TriangleInstance R n) : Prop :=
  ∃ a b c : Fin n, T.S a b c < 0

/-- **The (min,+)-product** of Theorems 21 and 22, "defined by (A⋆B)[i,j] = min_k(A[i,k] + B[k,j])"
(Section 1): `C` is the (min,+)-product of `A` and `B` if `C[i,j] = min_k (A[i,k] + B[k,j])` for all
`i, j`.  Stated for rectangular matrices because Section 5 uses them. -/
def IsMinPlusProduct {R : Type} [Add R] [LE R] {n m l : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin l) R) (C : Matrix (Fin n) (Fin l) R) : Prop :=
  ∀ i j, (∃ k, C i j = A i k + B k j) ∧ ∀ k, C i j ≤ A i k + B k j

/-- The (min,+)-product as a function, for matrices whose entries may be `+∞` (`⊤`): the minimum
over the empty set, and any sum with `+∞`, is `+∞`. -/
def minPlus {R : Type} [Add R] [LinearOrder R] {n m l : ℕ} (A : Matrix (Fin n) (Fin m) (WithTop R))
    (B : Matrix (Fin m) (Fin l) (WithTop R)) : Matrix (Fin n) (Fin l) (WithTop R) :=
  Matrix.of fun i j => Finset.univ.inf fun k => A i k + B k j

/-! A directed graph on the vertices `Fin n` with edge weights in `R` is a function
`w : Fin n → Fin n → WithTop R`: `w i j` is the weight of the edge from `i` to `j`, and `⊤` (that
is, `+∞`) if there is no such edge.  A walk that starts at `i` is given by the list of the vertices
it visits after `i`. -/

/-- The vertex at which the walk that starts at `i` and then visits `rest` ends. -/
def walkEnd {n : ℕ} : Fin n → List (Fin n) → Fin n
  | i, [] => i
  | _, j :: rest => walkEnd j rest

/-- The total weight of the walk that starts at `i` and then visits `rest`; it is `⊤` if one of its
edges is missing, and the empty walk has weight 0. -/
def walkWeight {R : Type} [Add R] [Zero R] {n : ℕ} (w : Fin n → Fin n → WithTop R) :
    Fin n → List (Fin n) → WithTop R
  | _, [] => 0
  | i, j :: rest => w i j + walkWeight w j rest

/-- Section 1 and Theorems 21 and 22: "no negative cycles".  Stated for closed walks, which is the
same thing: a closed walk decomposes into cycles. -/
def NoNegativeCycle {R : Type} [Add R] [Zero R] [LE R] {n : ℕ} (w : Fin n → Fin n → WithTop R) :
    Prop :=
  ∀ (i : Fin n) (rest : List (Fin n)), walkEnd i rest = i → 0 ≤ walkWeight w i rest

/-- **APSP**, Section 1: "compute the shortest-path distance between every pair of vertices".  `d i
j` is the least weight of a walk from `i` to `j`, and `⊤` if `j` cannot be reached from `i`. -/
def IsDistanceMatrix {R : Type} [Add R] [Zero R] [Preorder R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (d : Fin n → Fin n → WithTop R) : Prop :=
  ∀ i j, IsLeast {x | ∃ rest : List (Fin n), walkEnd i rest = j ∧ walkWeight w i rest = x} (d i j)

/-- Every edge weight of the directed graph has absolute value at most `U`. -/
def EdgeWeightsBoundedBy {R : Type} [Lattice R] [AddGroup R] {n : ℕ} (w : Fin n → Fin n → WithTop R)
    (U : R) : Prop :=
  ∀ (i j : Fin n) (x : R), w i j = (x : WithTop R) → |x| ≤ U

/-- The weight matrix of the graph, for the repeated squaring behind Theorem 21(b).  Its diagonal
entries are 0, without which repeated squaring would compute walks of exactly `2^t` edges. -/
def weightMatrix {R : Type} [Zero R] {n : ℕ} (w : Fin n → Fin n → WithTop R) :
    Matrix (Fin n) (Fin n) (WithTop R) :=
  Matrix.of fun i j => if i = j then 0 else w i j

/-- Repeated squaring, for Theorem 21(b): `minPlusSquares w t` is the weight matrix after `t`
squarings in the (min,+)-product. -/
def minPlusSquares {R : Type} [Add R] [Zero R] [LinearOrder R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) : ℕ → Matrix (Fin n) (Fin n) (WithTop R)
  | 0 => weightMatrix w
  | t + 1 => minPlus (minPlusSquares w t) (minPlusSquares w t)

/-! #### The shape of the two reductions of [VW13] that Theorem 21 cites -/

/-- The instance on the same vertices obtained from `T` by applying one function to every weight
`w(a,b)`, one to every `w(b,c)` and one to every `w(a,c)`. -/
def TriangleInstance.mapWeights {n : ℕ} (T : TriangleInstance ℤ n) :
    (ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ) → TriangleInstance ℤ n
  | (fAB, fBC, fAC) =>
    { wAB := fun a b => fAB (T.wAB a b)
      wBC := fun b c => fBC (T.wBC b c)
      wAC := fun a c => fAC (T.wAC a c) }

/-- A rule that says where each edge weight of a triangle instance on `t` vertices per part is
copied from, given an input `x₀, …, x_{N−1}`: `some (false, i)` stands for `x_i`, `some (true, i)`
for `−x_i`, and `none` for a filler weight.  The rule does not depend on the numbers `x_i`. -/
structure TriangleTemplate (t N : ℕ) where
  /-- The source of `w(a,b)`. -/
  eAB : Fin t → Fin t → Option (Bool × Fin N)
  /-- The source of `w(b,c)`. -/
  eBC : Fin t → Fin t → Option (Bool × Fin N)
  /-- The source of `w(a,c)`. -/
  eAC : Fin t → Fin t → Option (Bool × Fin N)

/-- The weight that a source stands for, given the input `x` and the filler weight `fill`. -/
def templateWeight {N : ℕ} (x : Fin N → ℤ) (fill : ℤ) : Option (Bool × Fin N) → ℤ
  | none => fill
  | some (false, i) => x i
  | some (true, i) => -x i

/-- The triangle instance that a template produces from the input `x` and the filler weight
`fill`. -/
def TriangleTemplate.instantiate {t N : ℕ} (τ : TriangleTemplate t N) (x : Fin N → ℤ) (fill : ℤ) :
    TriangleInstance ℤ t where
  wAB a b := templateWeight x fill (τ.eAB a b)
  wBC b c := templateWeight x fill (τ.eBC b c)
  wAC a c := templateWeight x fill (τ.eAC a c)

/-! #### Asymptotic notation of Section 3 -/

/-- `f(n) = n^{a+o(1)}`.

NOTE.  We read it as an upper bound, as the paper uses it for times and for numbers and sizes of
instances: there is a sequence `ε(n) → 0` with `|f(n)| ≤ n^{a+ε(n)}` for all large `n`. -/
def IsPowLittleO (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in Filter.atTop, |f n| ≤ (n : ℝ) ^ (a + ε n)

/-- `f(n) = O(n^a (log n)^{O(1)})`. -/
def IsPowPolylog (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ e : ℕ, Asymptotics.IsBigO Filter.atTop f fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ e

/-- `f(n) = O(n^a)`. -/
def IsBigOPow (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Asymptotics.IsBigO Filter.atTop f fun n : ℕ => (n : ℝ) ^ a

end ThreeSumApsp

end Sec3Definitions

/-!
## The reduction of Chan and He: definitions

[CH20] is Timothy M. Chan and Qizheng He, *Reducing 3SUM to Convolution-3SUM*, Proc. 3rd SIAM
Symposium on Simplicity in Algorithms (SOSA 2020).  Theorem 21(a) of the paper cites [CH20].  What
is used is the reduction in the proof of its Theorem 5.1, a deterministic reduction from 3SUM to
polylogarithmically many instances of Convolution-3SUM.  The theorem itself is a statement about
running times, for 3SUM on three sets and Convolution-3SUM on three arrays.

This part defines such a reduction, as a function from inputs to lists of instances.  What is proved
about it is stated by `Theorem_21a_threeSum_to_convolution` and `Theorem_21a_threeSum_to_exact`.
The construction follows the proof of Theorem 5.1.

### Why all these definitions are trusted

The list of instances depends on the input.  A statement of the form "there is a list of instances
such that the input has a solution iff one of them has" would be true for trivial reasons.  So the
statements are about the explicitly defined function `instances`, which is built from `reduction`,
and their worth rests on the definitions of this part.

* `reduction` takes three sets of at most n integers.  It returns the nodes of a recursion tree, and
  each node stands for one instance of Convolution-3SUM on three arrays.  3SUM on three sets (are
  there a, b, c, one from each set, with a + b + c = 0?) and Convolution-3SUM on three arrays (are
  there i, j with X i + Y j = Z (i + j)?) are the problems of Definitions 2.1 and 2.2 of [CH20], for
  which Theorem 5.1 is stated.
* `instances` takes n numbers, for the problem whether three of them, at three different positions,
  sum to 0.  It returns instances of Convolution-3SUM on one array.  These are the problems of the
  paper, 3SUM in the reading fixed at `ThreeSum`.

Evaluated literally, `coll` and `heavy` compare all pairs of elements, and each search tests all its
candidates, so the definitions are a specification and not the algorithm.  Nothing in this part is
about a machine.

Every choice that the two functions make depends only on which elements collide and how many pairs
do, on which sets are empty, on binary digits of the numbers and on how often a number occurs.  None
depends on whether a solution exists, with one exception: the solution 0, 0, 0 exists exactly when 0
occurs at three positions.  So it is detected by counting, and it is reported through the three-set
input (`zeroSet x`, {0}, {0}), which has a solution exactly in that case.

In this part `ν` is a node of the recursion tree.  It is not the exponent ν of Theorem 21, which
the statements call `κ`.
-/

section ChanHeDefinitions

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ### Collisions and heavy elements -/

/-- The number of ordered pairs of distinct elements of `S` that are congruent modulo `M`. -/
def coll (S : Finset ℤ) (M : ℕ) : ℕ := #{p ∈ S.offDiag | (M : ℤ) ∣ p.1 - p.2}

/-- The elements of `S` that share their residue modulo `M` with another element of `S`.  They play
the role of the bad elements of [CH20].  The other elements of `S`, those that are alone in their
residue class modulo `M`, are called light below; they play the role of the good elements of [CH20].
-/
def heavy (S : Finset ℤ) (M : ℕ) : Finset ℤ := {x ∈ S | ∃ y ∈ S, y ≠ x ∧ (M : ℤ) ∣ x - y}

/-! ### The arrays of one node -/

/-- The elements of `S` with remainder `r` modulo `M`. -/
def bucket (S : Finset ℤ) (M : ℕ) (r : ℤ) : Finset ℤ := {x ∈ S | x % (M : ℤ) = r}

/-- The array of the light elements of `S`.  Cell `i` holds the element of the bucket of `i` if that
bucket has exactly one element, and the padding value `pad` otherwise. -/
def arr (S : Finset ℤ) (M : ℕ) (pad : ℤ) (i : ℕ) : ℤ :=
  if #(bucket S M i) = 1 then ∑ x ∈ bucket S M i, x else pad

/-- The padding value `2U + 1`.  It is too large to take part in a solution among numbers of
absolute value at most `U`. -/
def pad (U : ℕ) : ℤ := 2 * U + 1

/-- The array made from the first or the second set of a node. -/
def arrXY (S : Finset ℤ) (M U : ℕ) : ℕ → ℤ := arr S M (pad U)

/-- The third array of a node.  A light element `c` of `S` is written as `-c` into the two cells `r`
and `r + M`, where `r` is the remainder of `-c`.  All other cells, and all cells from `2M` on, hold
`-pad U`. -/
def arrZ (S : Finset ℤ) (M U : ℕ) (k : ℕ) : ℤ :=
  if k < 2 * M then arr (S.image fun c => -c) M (-pad U) (k % M) else -pad U

/-! ### The choice of the modulus -/

/-- The least element of a finite set of natural numbers, and 1 if the set is empty. -/
def pick (T : Finset ℕ) : ℕ := if h : T.Nonempty then T.min' h else 1

/-- The first prime: the least `p` in `Q` modulo which each of the three sets has at most
`3Λ|S|²/|Q|` colliding pairs.  Here and below, `Q` is the set of candidate primes, and `Λ` bounds
how many of them divide a nonzero difference of two elements.  `reduction` takes the primes up to
`mPar n U` for `Q`, and `Lam U` for `Λ`. -/
def firstP (Q : Finset ℕ) (Λ : ℕ) (S₁ S₂ S₃ : Finset ℤ) : ℕ :=
  pick {p ∈ Q | coll S₁ p * #Q ≤ 3 * Λ * #S₁ ^ 2 ∧ coll S₂ p * #Q ≤ 3 * Λ * #S₂ ^ 2 ∧
    coll S₃ p * #Q ≤ 3 * Λ * #S₃ ^ 2}

/-- The second prime, given the first: the least `q` in `Q` such that, in each of the three sets, at
most the fraction `3Λ/|Q|` of the pairs that collide modulo `p` still collide modulo `pq`. -/
def secondP (Q : Finset ℕ) (Λ : ℕ) (S₁ S₂ S₃ : Finset ℤ) (p : ℕ) : ℕ :=
  pick {q ∈ Q | coll S₁ (p * q) * #Q ≤ 3 * Λ * coll S₁ p ∧
    coll S₂ (p * q) * #Q ≤ 3 * Λ * coll S₂ p ∧ coll S₃ (p * q) * #Q ≤ 3 * Λ * coll S₃ p}

/-- The modulus of a node: the product of the two primes. -/
def modulus (Q : Finset ℕ) (Λ : ℕ) (S₁ S₂ S₃ : Finset ℤ) : ℕ :=
  firstP Q Λ S₁ S₂ S₃ * secondP Q Λ S₁ S₂ S₃ (firstP Q Λ S₁ S₂ S₃)

/-! ### The recursion tree -/

/-- A node of the recursion tree: three sets and the modulus chosen for them. -/
structure Node where
  /-- The first set. -/
  S₁ : Finset ℤ
  /-- The second set. -/
  S₂ : Finset ℤ
  /-- The third set. -/
  S₃ : Finset ℤ
  /-- The modulus. -/
  M : ℕ

/-- The nodes on the first `f` levels of the recursion tree with root `(S₁, S₂, S₃)`; for `f = 0`
there are none.  A triple with an empty set is not a node and has no children.  Any other triple is
a node, and each of its three children replaces one of the sets by its heavy elements. -/
def nodes (Q : Finset ℕ) (Λ : ℕ) : ℕ → Finset ℤ → Finset ℤ → Finset ℤ → List Node
  | 0, _, _, _ => []
  | f + 1, S₁, S₂, S₃ =>
    if S₁ = ∅ ∨ S₂ = ∅ ∨ S₃ = ∅ then [] else
      let M := modulus Q Λ S₁ S₂ S₃
      ⟨S₁, S₂, S₃, M⟩ ::
        (nodes Q Λ f (heavy S₁ M) S₂ S₃ ++ nodes Q Λ f S₁ (heavy S₂ M) S₃ ++
          nodes Q Λ f S₁ S₂ (heavy S₃ M))

/-! ### The parameters -/

/-- `⌊log₂(2U)⌋ + 1`.  A nonzero difference of two numbers in `[-U, U]` has fewer prime divisors
than this, and this many binary digits are enough for every number in `[0, 2U]`. -/
def Lam (U : ℕ) : ℕ := Nat.log 2 (2 * U) + 1

/-- `⌈log₂(⌊log₂ n⌋ + 2)⌉`.  In the recursion tree of `reduction n U`, for three sets of at most
`n ≥ 1` elements each, all of absolute value at most `U` (the hypotheses of the library's lemma
`ChanHe.reduction_correct`), a set is empty after this many replacements by its heavy elements. -/
def height (n : ℕ) : ℕ := Nat.clog 2 (Nat.log 2 n + 2)

/-- The number of levels of the recursion tree that are built.  Under the hypotheses named at
`height`, each of the three sets of a node has been replaced at most `height n - 1` times, because
it is not empty.  So a node has at most `3 (height n - 1)` nodes above it. -/
def fuel (n : ℕ) : ℕ := 3 * height n - 2

/-- The number of primes that we want to choose from. -/
def wPar (n U : ℕ) : ℕ := 5 * Lam U * (Nat.sqrt n + 1)

/-- The bound `m` on the primes.  There are at least `wPar n U` primes up to `m` (the library's
lemma `ChanHe.wPar_le_card_primesLE`). -/
def mPar (n U : ℕ) : ℕ := (wPar n U + 1) * (2 * Nat.log 2 (wPar n U + 1) + 4)

/-! ### The reduction for three sets -/

/-- **The reduction for three sets.**  Here `n` is an upper bound on the sizes of the three sets and
`U` on the absolute values of their elements; both stay fixed through the recursion.  The result is
a list of nodes.  The Convolution-3SUM instance of a node `ν` consists of the arrays
`arrXY ν.S₁ ν.M U`, `arrXY ν.S₂ ν.M U` and `arrZ ν.S₃ ν.M U`, read at any length
`N ≥ 2 * mPar n U ^ 2`. -/
def reduction (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) : List Node :=
  nodes (Nat.primesLE (mPar n U)) (Lam U) (fuel n) S₁ S₂ S₃

/-! ### From n numbers to three sets -/

/-- The label of an element of `[-U, U]`: its value shifted into `[0, 2U]`. -/
def lab (U : ℕ) (x : ℤ) : ℕ := (x + U).toNat

/-- The elements of `S` whose label has the binary digit `v` at position `β`. -/
def splitA (U β : ℕ) (v : Bool) (S : Finset ℤ) : Finset ℤ := {x ∈ S | (lab U x).testBit β = v}

/-- The elements of `S` whose label has the other digit, `!v`, at position `β`, and the digit `w` at
position `β'`. For fixed `β`, `β'` and `v` the three sets `splitA U β v S`,
`splitB U β β' v false S` and `splitB U β β' v true S` are pairwise disjoint. -/
def splitB (U β β' : ℕ) (v w : Bool) (S : Finset ℤ) : Finset ℤ :=
  {x ∈ S | (lab U x).testBit β = !v ∧ (lab U x).testBit β' = w}

/-- The numbers `2a`, for the values `a ≠ 0` that occur at two positions or more. -/
def twiceSet {n : ℕ} (x : Fin n → ℤ) : Finset ℤ :=
  ({a ∈ univ.image x | a ≠ 0 ∧ 2 ≤ #{i : Fin n | x i = a}}).image fun a => 2 * a

/-- The set `{0}` if 0 occurs at three positions or more, and the empty set otherwise.  This is the
one place where the reduction decides a case by itself: 0 occurs at three positions exactly when
`0, 0, 0` is a solution. -/
def zeroSet {n : ℕ} (x : Fin n → ℤ) : Finset ℤ := if 3 ≤ #{i : Fin n | x i = 0} then {0} else ∅

/-! ### Three arrays in one -/

/-- **Three arrays in one.**  With `G = 3W + 1`, where `W` bounds the entries of the three arrays,
cell `4i + 1` holds `X i + G`, cell `4i + 2` holds `Y i + 3G`, cell `4i + 3` holds `Z i + 4G`, and
cell `4i` holds `10G`.  In an equation `y_u + y_v = y_{u+v}` the multiples of `G` have to cancel,
and they do so only when `u` and `v` have the remainders 1 and 2 modulo 4. -/
def oneArray (W : ℕ) (X Y Z : ℕ → ℤ) (u : ℕ) : ℤ :=
  let G : ℤ := 3 * W + 1
  if u % 4 = 1 then X (u / 4) + G else if u % 4 = 2 then Y (u / 4) + 3 * G
  else if u % 4 = 3 then Z (u / 4) + 4 * G else 10 * G

/-- The one-array instance of a node. -/
def Node.oneArray (ν : Node) (U : ℕ) : ℕ → ℤ :=
  ChanHe.oneArray (2 * U + 1) (arrXY ν.S₁ ν.M U) (arrXY ν.S₂ ν.M U) (arrZ ν.S₃ ν.M U)

/-! ### The whole reduction -/

/-- All nodes that the reduction makes from `n` numbers of absolute value at most `U`.  The set of
values is split in all `2 (Lam (2U))²` ways by two binary digits, for the solutions with three
distinct values.  Two further three-set inputs are for the solutions that repeat a value.  The bound
on absolute values is `2U` throughout, because `twiceSet x` needs it. -/
def allNodes (n U : ℕ) (x : Fin n → ℤ) : List Node :=
  ((List.range (Lam (2 * U))).flatMap fun β => (List.range (Lam (2 * U))).flatMap fun β' =>
    [false, true].flatMap fun v =>
      reduction n (2 * U) (splitA (2 * U) β v (univ.image x))
        (splitB (2 * U) β β' v false (univ.image x))
        (splitB (2 * U) β β' v true (univ.image x))) ++
  (reduction n (2 * U) (twiceSet x) {0} (univ.image x) ++ reduction n (2 * U) (zeroSet x) {0} {0})

/-- **The whole reduction**: the list of one-array Convolution-3SUM instances made from `n` numbers
of absolute value at most `U`.  Each is read at length `8 * mPar n (2 * U) ^ 2`. -/
def instances (n U : ℕ) (x : Fin n → ℤ) : List (ℕ → ℤ) :=
  (allNodes n U x).map fun ν => ν.oneArray (2 * U)

/-- **The count for the searches.**  Each node runs two searches, each search tries at most the
primes up to `m = mPar n (2 * U)`, and a trial can be decided from one remainder for each element of
the node's three sets (the library's lemma `ChanHe.coll_eq_sum`).  This is the total number of pairs
(candidate prime, element) if every search runs through all its candidates.  The definitions above
do not compute collision counts in this way (`coll` runs through all ordered pairs); the count is
for a program that would.

It is a count that we define, not a running time that we derive.  Each remainder counts as one,
whatever the size of the numbers.  The count leaves out the sieve for the primes, the sorting or
counting of the remainders, the acceptance tests of the searches, the extraction of the heavy
elements, the splitting of the input, the counting of repeated values, the computation of the
parameters, and the writing of the arrays. -/
def scanPairs (n U : ℕ) (x : Fin n → ℤ) : ℕ :=
  ((allNodes n U x).map fun ν => 2 * #(Nat.primesLE (mPar n (2 * U))) * (#ν.S₁ + #ν.S₂ + #ν.S₃)).sum

/-! ### Sizes for inputs of absolute value at most n ^ κ -/

/-- The common length of the instances made from `n` numbers of absolute value at most `n ^ κ`. -/
def lenOf (κ n : ℕ) : ℕ := 8 * mPar n (2 * n ^ κ) ^ 2

/-- An upper bound on the number of instances made from `n ≥ 2` numbers of absolute value at most
`n ^ κ` (the library's lemma `ChanHe.length_instances_pow_le`). -/
def numBound (κ n : ℕ) : ℕ := 128 * (κ + 2) ^ 2 * (Nat.log 2 n + 1) ^ 7

/-- An upper bound on `scanPairs` for `n ≥ 2` numbers of absolute value at most `n ^ κ`: the product
of `numBound κ n` nodes, `2m` candidate primes for each node, and `3n` elements. -/
def workBound (κ n : ℕ) : ℕ := numBound κ n * (2 * mPar n (2 * n ^ κ) * (3 * n))

end ChanHe

end ThreeSumApsp

end ChanHeDefinitions

/-!
## Section 3: statements

The claims of Section 3 of the paper, proved or cited there, that are
mathematics and not sentences about a machine.

* Theorem 17, everything but the running time: `Theorem_17`, with `Theorem_17_scanOrder_exists` (its
  hypothesis on the order of the scans can be met) and two pieces of arithmetic behind two terms of
  the additional time, `Theorem_17_hashing_sum_sq_le` and `Theorem_17_write_cost`.
* Remark 18 compares the instances of Theorem 17 with graphs of [VX20]. Stated is what the
  comparison says about the paper's own instance, namely which residues its edges and query pairs
  have: `Remark_18_block`.
* Remark 20: `Remark_20_balance`, `Remark_20_brute_force`.
* Theorem 21, which the paper cites from the literature without a proof: the correctness, the
  numbers and the sizes of the instances of the reductions, and the arithmetic behind the printed
  forms (stated for arbitrary functions, and not applied to the bounds of the reductions). Part (b):
  `Theorem_21b_repeated_squaring`, `Theorem_21b_entries_bounded`, `Theorem_21b_negative_to_exact`,
  `Theorem_21b_log_factors`. Part (a): `Theorem_21a_convolution_to_exact`, `Theorem_21a_compose`,
  and, for the reduction that the paper cites from Chan and He,
  `Theorem_21a_threeSum_to_convolution` and `Theorem_21a_threeSum_to_exact`.
* Definitions 13 and 14 are rendered by definitions. Corollaries 15 and 16 and Theorems 19 and 22
  are sentences about running time; they are stated about programs (`Items.Corollary_15` to
  `Items.Theorem_22_threeSum`).

Not stated here:

* The running time of the reduction of Theorem 17, the time bound of Theorem 21(a), and Theorem
  21(b) in its printed form ("If a deterministic algorithm solves Exact Triangle [...] in time T(s)
  [...], then [...]") have no statement.
* [VW18, Theorem 4.2] has no mathematical statement.
* Remark 23, where the paper indicates the method in one sentence and gives no proof, and
  footnote 9.
* The other sentences inside proofs, and unnumbered claims, are lemmas of the library or are not
  formalized.

Lower bounds that only exclude empty or degenerate cases (`1 ≤ N`, `1 ≤ U`, `0 ≤ U`,
`2 ≤ n`, `0 ≤ κ`, `0 ≤ τ` in the statements for Theorem 21) carry no NOTE.
-/

section Sec3Statements

namespace PaperStatements

open ThreeSumApsp

/-! ### 3.2 A deterministic reduction from Exact Triangle to Lop-AE-SparseTri -/

/-! #### Theorem 17, first step: hashing modulo a prime -/

/-- Proof of Theorem 17: "each of them O(p²) word operations, so n^{ω+o(1)} D^{3/2} time over the
fewer than √D primes in the range": the sum of `p²` over the primes in the range is at most
`D^{3/2}`.  Only this sum is stated.  That the counts are read off a product of matrices over
ℤ[x]/(x^p − 1) (proof of Theorem 17) is a lemma of the library. -/
def Theorem_17_hashing_sum_sq_le : Prop :=
  ∀ D : ℕ, 16 ≤ D →
    ((∑ p ∈ primesInRange D, p ^ 2 : ℕ) : ℝ) ≤ (D : ℝ) ^ (3 / 2 : ℝ)

/-! #### Theorem 17, second step: the instances -/

/-- Proof of Theorem 17: "Writing them down costs O(n² D g): the two bipartite graphs of an instance
have O(nD) entries".  The two biadjacency matrices of an instance have `2nD` entries, and there are
at most `4ng` instances.  The statement is arithmetic on the number of instances: `2nD` is a number
here, not the size of an object.  The query pairs are not counted; the paper goes on "and the chunks
are computed once and shared by the pieces".

NOTE.
* `g ≤ √D` is not needed.
* `p` is any prime of the range, selected or not. -/
def Theorem_17_write_cost : Prop :=
  ∀ {n D g p : ℕ}, 16 ≤ D → D ≤ n → 1 ≤ g →
  ∀ T : TriangleInstance ℤ n, p ∈ primesInRange D →
    ((T.instanceIndices D g p).card : ℝ) * (2 * (n : ℝ) * (D : ℝ))
      ≤ 8 * ((n : ℝ) ^ 2 * (D : ℝ) * (g : ℝ))

/-! #### Theorem 17, third step: witnesses -/

/-- Proof of Theorem 17: the accepted pairs can be put in some order, so the statements about every
order of the scans are not empty. -/
def Theorem_17_scanOrder_exists : Prop :=
  ∀ {n D g p : ℕ} (T : TriangleInstance ℤ n)
    (ans : InstanceIndex p → Fin n × Fin n → Bool), ∃ L, T.IsScanOrder D g p ans L

/-- **Theorem 17** (Exact Triangle to Lop-AE-SparseTri, deterministically), everything
except the running time: "Let 16 ≤ D ≤ n, and let 1 ≤ g ≤ √D be an integer.  Exact Triangle on n
vertices per part with weights of absolute value at most n^ν reduces deterministically to at most
4ng instances of Lop-AE-SparseTri(n, D), each with at most n²/√D query pairs [...].  The reduction
is non-adaptive: it produces all the instances before it makes any oracle call".

The reduction is defined step by step as in the proof: a selected prime `p`, the instances
`T.lopInstance D g p ι` for `ι ∈ T.instanceIndices D g p`, and the scans `T.runScans D g L` of the
accepted pairs in any order `L`.  Non-adaptivity is visible in the statement: the instances do not
depend on `ans`.  The answer is that of the search version (Section 3.2): a zero triangle, or the
report that there is none.  The last clause bounds the number of scans times the size of a piece, an
upper bound on the number of triples that the scans look at; this count is behind the term
`O(ν n³ log n/g)` of the additional time (`κ` is the paper's ν).  Its constant `C` depends on
nothing. Arithmetic behind the other two terms is in `theorem_17_hashing_sum_sq_le` and
`theorem_17_write_cost`.

NOTE.  The paper does not say that `D` is an integer; here it is a natural number, as in every use
of the theorem, and the bound on the number of chunks uses this (see the library's lemma
`TriangleInstance.totalChunks_le`). -/
def Theorem_17 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {n D g : ℕ} {κ : ℝ}, 16 ≤ D → D ≤ n → 1 ≤ g → (g : ℝ) ≤ Real.sqrt D → 1 ≤ κ →
  ∀ T : TriangleInstance ℤ n, T.WeightsPolyBounded κ →
  (∃ p, T.IsSelectedPrime D p) ∧
  ∀ p, T.IsSelectedPrime D p →
    ((T.instanceIndices D g p).card : ℝ) ≤ 4 * (n : ℝ) * (g : ℝ) ∧
    (∀ ι ∈ T.instanceIndices D g p, (T.lopInstance D g p ι).MiddleAtMost D ∧
      ((T.lopInstance D g p ι).W.card : ℝ) ≤ (n : ℝ) ^ 2 / Real.sqrt D) ∧
    ∀ ans : InstanceIndex p → Fin n × Fin n → Bool,
      (∀ ι ∈ T.instanceIndices D g p, (T.lopInstance D g p ι).IsDetectionAnswer (ans ι)) →
      ∀ L : List (InstanceIndex p × (Fin n × Fin n)), T.IsScanOrder D g p ans L →
        T.IsSearchAnswer (T.runScans D g L).1 ∧
        ((T.runScans D g L).2 : ℝ) * (pieceSize D g : ℝ)
          ≤ C * (κ * (n : ℝ) ^ 3 * Real.log n / (g : ℝ))

/-- **Remark 18**: "With residues in place of their intervals, the block C_k × {−j} of our
instance for ϱ and C_k is their graph G_{−ϱ−j,j,ϱ}, and our instance puts the p graphs with the same
ϱ side by side."  The half of the sentence that is about our instance: a middle vertex `(c, σ)` with
`σ ≡ −j` is adjacent to `a` exactly if `w(a,c) ≡ −ϱ − j` and to `b` exactly if `w(b,c) ≡ j`, while
the query pairs have `w(a,b) ≡ ϱ`; these three residues, in this order, are the index of the graph.
The instance has the index `(ϱ, i, k)`: residue, chunk, piece.  The comparison with the graphs of
[VX20] is not formalized. -/
def Remark_18_block : Prop :=
  ∀ {n D g p : ℕ} (T : TriangleInstance ℤ n) (ϱ : Fin p) (i k : ℕ)
    (c : {c : Fin n // c ∈ piece n D g k}) (σ : Fin p) (j : ℤ),
  ((σ : ℕ) : ℤ) ≡ -j [ZMOD (p : ℤ)] →
    (∀ a, (T.lopInstance D g p (ϱ, i, k)).adjA a (c, σ) ↔
      T.wAC a c ≡ -((ϱ : ℕ) : ℤ) - j [ZMOD (p : ℤ)]) ∧
    (∀ b, (T.lopInstance D g p (ϱ, i, k)).adjB (c, σ) b ↔ T.wBC b c ≡ j [ZMOD (p : ℤ)]) ∧
    (∀ q ∈ (T.lopInstance D g p (ϱ, i, k)).W, T.wAB q.1 q.2 ≡ ((ϱ : ℕ) : ℤ) [ZMOD (p : ℤ)])

/-! ### 3.3 Exact Triangle in truly subcubic time

Theorem 19 is a statement about running time: `Items.Theorem_19`.
Stated here: Remark 20. -/

/-- **Remark 20**: "With g = D^η and a saving D^γ per instance, the instances cost n³
D^{η−γ} and the scans n³ D^{−η} [...].  They balance at η = γ/2": the larger of the two exponents
`η − γ` and `−η` is smallest, namely `−γ/2`, exactly at `η = γ/2`. -/
def Remark_20_balance : Prop :=
  ∀ (γ η : ℝ),
    -(γ / 2) ≤ max (η - γ) (-η) ∧ (max (η - γ) (-η) = -(γ / 2) ↔ η = γ / 2)

/-- **Remark 20**: "With the straightforward algorithm (O(n²/g) per instance, since every
vertex of A has O(√D/g) neighbors in the middle part) the reduction recovers the brute-force bound
n³": `n²/√D` query pairs times `⌈s/g⌉` neighbors is at most `2n²/g`, and `4ng` instances at `2n²/g`
each come to `8n³`.  (That a vertex of `A` has at most `⌈s/g⌉` neighbors in the middle part is the
library's lemma `TriangleInstance.ncard_nbr_lopInstance_le`.)  The paper adds "up to a logarithmic
factor".  The cost of the instances has no such factor; the term ν n³ log n/g of Theorem 17, for the
scans, has one.  Only the cost of the instances is treated here. -/
def Remark_20_brute_force : Prop :=
  ∀ {n D g : ℕ}, 16 ≤ D → 1 ≤ g → (g : ℝ) ≤ Real.sqrt D →
    (n : ℝ) ^ 2 / Real.sqrt D * (pieceSize D g : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (g : ℝ) ∧
    4 * (n : ℝ) * (g : ℝ) * (2 * (n : ℝ) ^ 2 / (g : ℝ)) = 8 * (n : ℝ) ^ 3

/-! ### 3.4 3SUM and APSP reduce to Exact Triangle

Theorem 22 is a statement about running time (`Items.Theorem_22_first`, `Items.Theorem_22_second`,
`Items.Theorem_22_threeSum`).  Theorem 21 is cited from the literature, part (a) from [CH20, VW13]
and part (b) from [VW10, VW18, VW13], and the paper gives no proof.  The route taken here:

* for (a), from 3SUM to Convolution-3SUM [CH20, Theorem 5.1], and from there to Exact Triangle
  [VW13, Theorem 4.3];
* for (b), from Negative Triangle to Exact Triangle [VW13, Theorem 3.3], from the (min,+)-product to
  Negative Triangle [VW18, Theorem 4.2], and from APSP to the (min,+)-product by repeated squaring.

Stated here: the parts of this route that are mathematics, among them the combinatorial content of
the two reductions of [VW13]. -/

/-- For **Theorem 21(b)**, repeated squaring: if no closed walk has negative weight, then squaring
the weight matrix `⌈log₂ n⌉` times in the (min,+)-product yields the distance matrix.
(`Nat.clog 2 n` is `⌈log₂ n⌉`.)  Stated for weights in any linearly ordered commutative group, so
that it covers integer and real weights. -/
def Theorem_21b_repeated_squaring : Prop :=
  ∀ {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R),
  NoNegativeCycle w →
    IsDistanceMatrix w (minPlusSquares w (Nat.clog 2 n))

/-- For **Theorem 21(b)**, repeated squaring: a bound on the entries.  If the edge weights have
absolute value at most `U`, every finite entry of every matrix of the repeated squaring has absolute
value at most `nU`; with `U = n^ν` this is `n^{ν+1}`.

NOTE.  A missing edge has the weight `⊤` here, while the (min,+)-product of Theorem 21(b) is on
integer matrices with entries of absolute value at most `U` (`IsMinPlusProduct`).  Nothing is stated
here about replacing `⊤` by a large number. -/
def Theorem_21b_entries_bounded : Prop :=
  ∀ {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R),
  NoNegativeCycle w →
  ∀ U : R, 0 ≤ U → EdgeWeightsBoundedBy w U →
  ∀ (t : ℕ) (i j : Fin n) (x : R), minPlusSquares w t i j = (x : WithTop R) →
    |x| ≤ n • U

/-- For **Theorem 21(b)**: the logarithmic factors.  Let `τ` be the time of Exact Triangle and `τ'`
that of Negative Triangle, both on `n^{1/3}` vertices per part.  With `τ' = O(τ log U)`, the bound
`O(n² τ' log U)` of [VW18, Theorem 4.2] becomes `O(n² τ log² U)`, and `⌈log₂ n⌉` products with
`U = n^{κ+1}` cost `O(n² τ log³ n)`.  Here `κ` is the paper's ν, and `τ` stands for the `T(n^{1/3})`
of Theorem 21(b); `τ` and `τ'` are arbitrary numbers, so the statement is arithmetic only.

NOTE.
* Both halves are stated for `U = n^{κ+1}`, the first one too.
* The condition that T(s)/s is nondecreasing, and the like condition of [VW18, Theorem 4.2], do not
  occur. -/
def Theorem_21b_log_factors : Prop :=
  ∀ {n : ℕ} {κ c τ τ' : ℝ}, 2 ≤ n → 0 ≤ κ → 0 ≤ τ → τ' ≤ c * (τ * Real.log ((n : ℝ) ^ (κ + 1))) →
    (n : ℝ) ^ 2 * τ' * Real.log ((n : ℝ) ^ (κ + 1))
      ≤ c * ((n : ℝ) ^ 2 * τ * Real.log ((n : ℝ) ^ (κ + 1)) ^ 2) ∧
    (Nat.clog 2 n : ℝ) * ((n : ℝ) ^ 2 * τ * Real.log ((n : ℝ) ^ (κ + 1)) ^ 2)
      ≤ 3 * (κ + 1) ^ 2 * ((n : ℝ) ^ 2 * τ * Real.log n ^ 3)

/-- The combinatorial content of [VW13, Theorem 3.3] in the form needed for **Theorem 21(b)**:
whether an instance with weights in `[−U, U]` has a negative triangle is decided by asking
`O(log U)` times whether there is a zero triangle, each time after changing the weights, edge by
edge, to numbers of absolute value `O(U)`.  The instances are obtained from the given one by
applying to each weight a function that depends only on `U`, on the number of the instance and on
which of the three parts' pairs the edge joins.  There are at most `2⌊log₂ U⌋ + 6` of them, and
their weights are at most `6U` in absolute value. -/
def Theorem_21b_negative_to_exact : Prop :=
  ∀ U : ℕ, 1 ≤ U →
    ∃ L : List ((ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ)),
      L.length ≤ 2 * Nat.log 2 U + 6 ∧
      (∀ fAB fBC fAC, (fAB, fBC, fAC) ∈ L → ∀ x : ℤ, |x| ≤ (U : ℤ) →
        |fAB x| ≤ 6 * (U : ℤ) ∧ |fBC x| ≤ 6 * (U : ℤ) ∧ |fAC x| ≤ 6 * (U : ℤ)) ∧
      ∀ (n : ℕ) (T : TriangleInstance ℤ n), T.WeightsBoundedBy (U : ℤ) →
        (T.HasNegativeTriangle ↔ ∃ f ∈ L, (T.mapWeights f).HasZeroTriangle)

/-- The combinatorial content of [VW13, Theorem 4.3] in the form needed for **Theorem 21(a)**:
whether an array of `N` integers is a yes-instance of Convolution-3SUM is decided by asking `O(√N)`
times whether there is a zero triangle, each time in an instance with `O(√N)` vertices in each part
whose weights are entries of the array, up to sign, or a filler.  There are at most `2t` instances,
each with `t ≤ √N + 1` vertices in every part.  Each of their weights is a copy of some `±x_i`, at a
position `i` that does not depend on the numbers, or the filler `2U + 1`, where `U` bounds the
`|x_i|`. -/
def Theorem_21a_convolution_to_exact : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∃ (t : ℕ) (L : List (TriangleTemplate t N)),
      (t : ℝ) ≤ Real.sqrt N + 1 ∧
      L.length ≤ 2 * t ∧
      ∀ (x : Fin N → ℤ) (U : ℤ), (∀ i, |x i| ≤ U) →
        (Convolution3SUM x ↔ ∃ τ ∈ L, (τ.instantiate x (2 * U + 1)).HasZeroTriangle)

/-- For **Theorem 21(a)**: the arithmetic of the composition of the two reductions.  The first
reduction [CH20] takes time `E₁ = Õ(n^{3/2})` and produces `Num₁` arrays, polylogarithmically many,
of length `N = Õ(n)`; the second [VW13], on an array of length `N`, takes time `E₂ = N^{3/2+o(1)}`
and produces `Num₂ = O(√N)` instances with `size₂ = O(√N)` vertices in each part.  Together:
`n^{1/2+o(1)}` instances, each on `n^{1/2+o(1)}` vertices per part, in `n^{3/2+o(1)}` time, as
Theorem 21(a) says.  The six functions are arbitrary, so the statement is arithmetic only; it is not
applied to the bounds of the two reductions.

NOTE.  The hypothesis on `E₂` is what the time `n^{3/2+o(1)}` of Theorem 21(a) asks of the second
reduction. -/
def Theorem_21a_compose : Prop :=
  ∀ {E₁ Num₁ E₂ Num₂ : ℕ → ℝ} {N size₂ : ℕ → ℕ}, IsPowPolylog E₁ (3 / 2) → IsPowPolylog Num₁ 0 →
  IsPowPolylog (fun n => (N n : ℝ)) 1 → IsPowLittleO E₂ (3 / 2) → IsBigOPow Num₂ (1 / 2) →
  IsBigOPow (fun m => (size₂ m : ℝ)) (1 / 2) →
    IsPowLittleO (fun n => Num₁ n * Num₂ (N n)) (1 / 2) ∧
    IsPowLittleO (fun n => (size₂ (N n) : ℝ)) (1 / 2) ∧
    IsPowLittleO (fun n => E₁ n + Num₁ n * E₂ (N n)) (3 / 2)

/-! #### Theorem 21(a): the reduction from 3SUM to Convolution-3SUM, after Chan and He

The first step towards Theorem 21(a), after [CH20, Theorem 5.1]: from n integers bounded by a power
of n, a deterministic reduction computes polylogarithmically many arrays of length Õ(n), whose
entries are again bounded by a power of n, in Õ(n^{3/2}) time; three of the integers sum to 0
exactly if one of the arrays is a yes-instance of Convolution-3SUM.

The namespace `ChanHe` defines a reduction of this kind, as a function from inputs to lists of
instances, in two versions: `ChanHe.reduction` for three sets and three arrays, and
`ChanHe.instances` for n numbers and one array.  Nothing is stated here about `ChanHe.reduction`.

Nothing here is about a machine. That the functions can be evaluated deterministically in n^(3/2)
polylog n time on a word RAM is not stated. Theorem 5.1 of [CH20] as printed is a statement about
running times, so it is not stated here. The easy converse reduction, from Convolution-3SUM to
3SUM, is not treated. -/

section ChanHe

open Finset

/-- The reduction from 3SUM to Convolution-3SUM in the form needed for **Theorem 21(a)**.  The list
of instances may depend on the input, so a statement that such a list exists would be true for
trivial reasons.  The statement is therefore about the explicitly defined function
`ChanHe.instances`, and it is to be read together with the definitions of the namespace `ChanHe`.

What is stated: the input (`n ≥ 2` integers of absolute value at most `n^κ`, for a natural number
`κ`, the ν of Theorem 21, to which a real exponent can be rounded up; 3SUM asks for three numbers at
different positions), the number of instances, `(log n)^{O(1)}` (at most `ChanHe.numBound κ n`),
their length, `Õ(n)` (`ChanHe.lenOf κ n`, the common length), the absolute value of their numbers,
`n^{O(1)}` (at most `120 n^κ + 40`), and the one-array problem.

What is not stated: that the reduction is deterministic and takes `Õ(n^{3/2})` time.  This is about
a machine, and nothing here is about a machine.  In its place stands `ChanHe.scanPairs`, the number
of pairs (candidate prime, element) that the searches for the moduli go through.  It is a count that
we define, not a running time that we derive. It is at most `ChanHe.workBound κ n`, which is
`n^{3/2}` times a polylogarithm.

NOTE.
* `κ` is a natural number.
* Theorem 5.1 of [CH20] is a statement about running times, for 3SUM on three sets and
  Convolution-3SUM on three arrays. -/
def Theorem_21a_threeSum_to_convolution : Prop :=
  ∀ (κ : ℕ),
    IsPowPolylog (fun n => (ChanHe.numBound κ n : ℝ)) 0 ∧
    IsPowPolylog (fun n => (ChanHe.lenOf κ n : ℝ)) 1 ∧
    IsPowPolylog (fun n => (ChanHe.workBound κ n : ℝ)) (3 / 2) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), 2 ≤ n → (∀ i, |x i| ≤ (n : ℤ) ^ κ) →
      (ChanHe.instances n (n ^ κ) x).length ≤ ChanHe.numBound κ n ∧
      ChanHe.scanPairs n (n ^ κ) x ≤ ChanHe.workBound κ n ∧
      (∀ y ∈ ChanHe.instances n (n ^ κ) x, ∀ u < ChanHe.lenOf κ n,
        |y u| ≤ 120 * (n : ℤ) ^ κ + 40) ∧
      (ThreeSum x ↔
        ∃ y ∈ ChanHe.instances n (n ^ κ) x,
          Convolution3SUM fun i : Fin (ChanHe.lenOf κ n) => y i)

/-- The two reductions of **Theorem 21(a)** composed.  For `n ≥ 2` put
`N = ChanHe.lenOf κ n`. There are `t ≤ √N + 1` and at most `2t` templates such that, for every input
`x` of `n` integers of absolute value at most `n^κ`: the list `ChanHe.instances n (n^κ) x` has at
most `ChanHe.numBound κ n` arrays; each template turns each array into an instance of Exact Triangle
on `t` vertices per part, with the filler weight `240 n^κ + 81` and all weights of absolute value at
most that; and three entries of `x` at different positions sum to 0 iff one of these instances has a
zero triangle.

So there are at most `2t · ChanHe.numBound κ n` triangle instances.  As above, `κ` is a natural
number; it is the paper's ν.

What is not stated.  The words "deterministically, in n^{3/2+o(1)} time" are about a machine, and
nothing here is about a machine. The forms `n^{1/2+o(1)}` of Theorem 21(a) for the number of
instances and for `t` are not part of this statement: they follow from the bounds on `numBound` and
`lenOf` in `theorem_21a_threeSum_to_convolution` by the arithmetic of `theorem_21a_compose`, but
this last step is not carried out here.  No lower bound on `t` is stated, so the weights are not
bounded by a power of the number of vertices, which is the form in which Theorem 19 takes them. -/
def Theorem_21a_threeSum_to_exact : Prop :=
  ∀ κ n : ℕ, 2 ≤ n →
    ∃ (t : ℕ) (L : List (TriangleTemplate t (ChanHe.lenOf κ n))),
      (t : ℝ) ≤ Real.sqrt (ChanHe.lenOf κ n) + 1 ∧
      L.length ≤ 2 * t ∧
      ∀ x : Fin n → ℤ, (∀ i, |x i| ≤ (n : ℤ) ^ κ) →
        (ChanHe.instances n (n ^ κ) x).length ≤ ChanHe.numBound κ n ∧
        (∀ y ∈ ChanHe.instances n (n ^ κ) x, ∀ τ ∈ L,
          (τ.instantiate (fun i : Fin (ChanHe.lenOf κ n) => y i)
            (240 * (n : ℤ) ^ κ + 81)).WeightsBoundedBy (240 * (n : ℤ) ^ κ + 81)) ∧
        (ThreeSum x ↔ ∃ y ∈ ChanHe.instances n (n ^ κ) x, ∃ τ ∈ L,
          (τ.instantiate (fun i : Fin (ChanHe.lenOf κ n) => y i)
            (240 * (n : ℤ) ^ κ + 81)).HasZeroTriangle)

end ChanHe

end PaperStatements

end Sec3Statements

/-!
## Section 4: definitions

Definitions used by the statements of Section 4, "The matrix theorem in general: a data structure".
They follow the paper's order and names, with three exceptions: `Cube.starsToP0`, from the proof of
Lemma 29, stands with the cubes of Section 4.2; `epsStar`, from Section 4.1, stands with `Rc`; and
the definitions for Table 2, which is printed in Section 4.1, come last. Every notion of Section 2
(terms, leaves, output strings, inner sets, private leaf, order, `α_d`, `β_d`, `Φ_τ`, `Ψ_τ`) is the
one defined for Section 2 and is not redefined.

Conventions, in addition to those of the definitions of Section 2.

* Table 1: `m` and `L` are natural-number variables, and `D = 4^m`, `N₀ = 3^{L-m}`,
  `K = binom(L, m)`, `M = K N₀²`, `α_d`, `β_d` are `D m`, `N0 L m`, `K L m`, `M L m`, `alpha m d`,
  `beta L m d` of Section 2. The remaining rows of Table 1: `ρ` is `rho L m`, and `γ`, `q`, `R_c(γ)`
  are `gammaOf c θ`, `qOf θ`, `Rc c γ`, all defined below; the switching order is a natural number
  `t`, and the ratio `c`, `ε` and `κ` are real numbers.
* "we say that level ℓ is lower than level ℓ' if ℓ < ℓ'" (Section 4): levels are compared in the
  order of `Fin L`.
* An output string is `η` in the Lean text; the paper writes w.
* The paper fixes `0 ≤ t ≤ m` (Section 4.2) and `L ≥ 10m` (Section 4). The definitions below make
  sense for all natural numbers; the statements carry `t ≤ m` and `10 * m ≤ L` as explicit
  hypotheses where they are needed. `m - t` is subtraction of natural numbers, which is the ordinary
  difference because `t ≤ m`.
-/

section Sec4Definitions

open Finset

namespace ThreeSumApsp

/-! ### Notions from Section 2 -/

/-- Section 4: "For a leaf τ of a tile with input arrays a and b, we call Φ_τ(a) Ψ_τ(b) the product
at τ." -/
def productAt {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) : ℤ := Phi τ a * Psi τ b

/-! ### 4.2 Boxes -/

/-- Section 4.2: the symbols of a cube, "each of which is one of the ten terms of Schönhage's
identity or a star ∗". -/
inductive CubeSymbol : Type
  | term (lam : Term)
  | star
  deriving DecidableEq, Fintype

/-- Section 4.2: "A cube is a string π = π₁ ⋯ π_L of L symbols, each of which is one of the ten
terms of Schönhage's identity or a star ∗." -/
abbrev Cube (L : ℕ) : Type := Fin L → CubeSymbol

/-- Section 4.2: "Its leaves are the leaves obtained by replacing each star by any of the ten
terms". So `τ` is a leaf of `π` if at every level `π` has a star or has the term of `τ`. -/
def Cube.HasLeaf {L : ℕ} (π : Cube L) (τ : Leaf L) : Prop :=
  ∀ ℓ, π ℓ = CubeSymbol.star ∨ π ℓ = CubeSymbol.term (τ ℓ)

instance Cube.instDecidableHasLeaf {L : ℕ} (π : Cube L) (τ : Leaf L) :
    Decidable (Cube.HasLeaf π τ) :=
  inferInstanceAs (Decidable (∀ ℓ, π ℓ = CubeSymbol.star ∨ π ℓ = CubeSymbol.term (τ ℓ)))

/-- Section 4.2: the set of the leaves of a cube. -/
def Cube.leaves {L : ℕ} (π : Cube L) : Finset (Leaf L) := univ.filter fun τ => Cube.HasLeaf π τ

/-- The set of levels at which a cube has a star. -/
def Cube.starLevels {L : ℕ} (π : Cube L) : Finset (Fin L) :=
  univ.filter fun ℓ => π ℓ = CubeSymbol.star

/-- The set of levels at which a cube has the symbol `P₀`. -/
def Cube.P0Levels {L : ℕ} (π : Cube L) : Finset (Fin L) :=
  univ.filter fun ℓ => π ℓ = CubeSymbol.term Term.P0

/-- Section 4.2: "The value of a cube π is the sum of the products at its leaves,
val(π) := ∑_{τ a leaf of π} Φ_τ(a) Ψ_τ(b)." -/
def Cube.val {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L) : ℤ :=
  ∑ τ ∈ Cube.leaves π, productAt a b τ

/-- Section 4.2: "A box is a cube π = π₁ ⋯ π_L such that (i) at most m - t of its symbols are P₀ or
stars, and (ii) every star is at a lower level than every P₀." -/
def IsBox {L : ℕ} (m t : ℕ) (π : Cube L) : Prop :=
  (Cube.starLevels π).card + (Cube.P0Levels π).card ≤ m - t ∧
    ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ'

instance IsBox.instDecidable {L : ℕ} (m t : ℕ) (π : Cube L) : Decidable (IsBox m t π) :=
  inferInstanceAs (Decidable ((Cube.starLevels π).card + (Cube.P0Levels π).card ≤ m - t ∧
    ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ'))

/-- The `k` lowest levels of `S` (Section 4.2 and Lemma 27: "the m - t - |Z| lowest levels of Q ∖
Z"): the levels of `S` with fewer than `k` levels of `S` below them. (All of `S` if `S` has at most
`k` levels.) -/
def lowest {L : ℕ} (k : ℕ) (S : Finset (Fin L)) : Finset (Fin L) :=
  S.filter fun ℓ => (S.filter fun ℓ' => ℓ' < ℓ).card < k

/-- Proof of Lemma 29: "the leaf we get by replacing its stars with P₀". -/
def Cube.starsToP0 {L : ℕ} (π : Cube L) : Leaf L :=
  fun ℓ =>
    match π ℓ with
    | .term lam => lam
    | .star => Term.P0

/-- Section 4.2: "V := Z ∪ {the m - t - |Z| lowest levels of Q ∖ Z} (Z padded from the bottom)". -/
def Vof {L : ℕ} (m t : ℕ) (Q Z : Finset (Fin L)) : Finset (Fin L) :=
  Z ∪ lowest (m - t - Z.card) (Q \ Z)

/-- Section 4.2: "F_V := {ℓ ∈ Q : ℓ < min(Q ∖ V)} (the levels that we have not reached)", and "We
define F_V by the same formula for every V ⊆ Q, with F_V := Q if V = Q." The condition "ℓ < min(Q ∖
V)" is written as "ℓ is below every level of Q ∖ V", which also gives the convention `F_V = Q` when
`Q ∖ V` is empty. (That this agrees with the paper's formula in both cases is the library's lemma
`FV_eq`.) -/
def FV {L : ℕ} (Q V : Finset (Fin L)) : Finset (Fin L) := Q.filter fun ℓ => ∀ ℓ' ∈ Q \ V, ℓ < ℓ'

/-- Section 4.2: "For V ⊆ Q with |V| = m - t, let 𝓑_V be the set of the 9^t cubes π with π_ℓ = ∗ if
ℓ ∈ F_V, P₀ if ℓ ∈ V ∖ F_V, one of the nine terms P_ij if ℓ ∈ Q ∖ V, the term P_ij with w_ℓ = z_ij
if ℓ ∉ Q", where `Q` is the inner set of the output string w, here `η`. The term of the last case is
the term of the private leaf of `η` (so the caption of Figure 10: "at every other level, they have
the term of the private leaf of w"). The boxes in these sets are "the boxes of w". -/
def BV {L : ℕ} (η : OutStr L) (V : Finset (Fin L)) : Finset (Cube L) :=
  univ.filter fun π => ∀ ℓ,
    (ℓ ∈ FV (innerSetO η) V → π ℓ = CubeSymbol.star) ∧
    (ℓ ∈ V \ FV (innerSetO η) V → π ℓ = CubeSymbol.term Term.P0) ∧
    (ℓ ∈ innerSetO η \ V → ∃ i j, π ℓ = CubeSymbol.term (Term.P i j)) ∧
    (ℓ ∉ innerSetO η → π ℓ = CubeSymbol.term (privateLeaf η ℓ))

/-- Lemma 28: the index set of the union and of the sum, "all V ⊆ Q with |V| = m - t". -/
def Vsets {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Finset (Fin L)) :=
  (innerSetO η).powersetCard (m - t)

/-- Lemma 28: the leaves "τ contributing to w of order < t". -/
def lowLeaves {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Leaf L) :=
  univ.filter fun τ => Leaf.Contributes τ η ∧ order m τ < (t : ℤ)

/-- The right-hand side of the equation of Lemma 28: "∑_{τ contributing to w, of order < t} Φ_τ(a)
Ψ_τ(b) + ∑_{V ⊆ Q, |V| = m - t} ∑_{π ∈ 𝓑_V} val(π)". It is what a query computes in its steps (2)
and (3) (Section 4.3): "Add up the products at the leaves of order below t contributing to w", "Add
to this the values of the α_t boxes of w". -/
def querySum {L : ℕ} (m t : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (η : OutStr L) : ℤ :=
  ∑ τ ∈ lowLeaves m t η, productAt a b τ + ∑ V ∈ Vsets m t η, ∑ π ∈ BV η V, Cube.val a b π

/-! ### 4.3 The data structure, in terms of the parameters -/

/-- The set of all boxes (of a tile), for the parameters `L`, `m`, `t`. -/
def boxes (L m t : ℕ) : Finset (Cube L) := univ.filter fun π => IsBox m t π

/-- "the boxes with e stars" (proof of Lemma 29, which computes "the values of the boxes in
increasing order of their number of stars"). -/
def boxesWithStars (L m t e : ℕ) : Finset (Cube L) :=
  (boxes L m t).filter fun π => (Cube.starLevels π).card = e

/-- Proof of Lemma 29: "the ten strings π[ℓ ← λ] obtained by replacing that star by a term λ". -/
def Cube.replace {L : ℕ} (π : Cube L) (ℓ : Fin L) (lam : Term) : Cube L :=
  Function.update π ℓ (CubeSymbol.term lam)

/-- The dynamic program of Lemma 29 (proof, "The values"), which computes the value of a box with
`e` stars from the two encodings of the tile, `encA τ = Φ_τ(a)` and `encB τ = Ψ_τ(b)`: "The boxes
without stars are the leaves with at most m - t symbols P₀, and the value of each of them is the
product of its two numbers in the encodings. For a box π with e ≥ 1 stars, let ℓ be the highest
level at which π has a star. […] Hence we compute val(π) = ∑_λ val(π[ℓ ← λ]) with ten lookups in the
trie". A cube without stars is the leaf `Cube.starsToP0 π`. (The last case, a cube without stars
when `e ≥ 1`, does not occur for a box with `e` stars.) `dpValue` is the recurrence of this dynamic
program, not a program with a trie: where the paper looks a value up, `dpValue` computes it
again. -/
def dpValue {L : ℕ} (encA encB : Leaf L → ℤ) : ℕ → Cube L → ℤ
  | 0, π => encA (Cube.starsToP0 π) * encB (Cube.starsToP0 π)
  | e + 1, π =>
    if h : (Cube.starLevels π).Nonempty then
      ∑ lam : Term, dpValue encA encB e (Cube.replace π ((Cube.starLevels π).max' h) lam)
    else 0

/-- The decay rate of the `β_d` (Table 1, and Section 4.3): "ρ := 9m / (L - m + 1)". -/
noncomputable def rho (L m : ℕ) : ℝ := 9 * (m : ℝ) / ((L : ℝ) - (m : ℝ) + 1)

/-- The expression inside the `O(·)` of (8) (preprocessing time and space of Theorem 30):
"L m ρ^t/(1 - ρ) N² + N · 10^L / (√K N₀)". -/
noncomputable def cost8 (L m t N : ℕ) : ℝ :=
  (L : ℝ) * (m : ℝ) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2
    + (N : ℝ) * (10 : ℝ) ^ L / (Real.sqrt (K L m : ℝ) * (N0 L m : ℝ))

/-- The expression inside the `O(·)` of the query time of Theorem 30:
"L ∑_{d=0}^{t} α_d". -/
noncomputable def costQuery (L m t : ℕ) : ℝ := (L : ℝ) * ∑ d ∈ range (t + 1), (alpha m d : ℝ)

/-- The expression inside the `O(·)` of (9), Theorem 30, for a set of `W` positions:
"L |W| ∑_{d=0}^{t} α_d + L m ρ^t/(1 - ρ) N² + N · 10^L / (√K N₀)". The paper labels the three terms
"queries", "boxes" and "encodings". -/
noncomputable def cost9 (L m t N W : ℕ) : ℝ :=
  (L : ℝ) * (W : ℝ) * ∑ d ∈ range (t + 1), (alpha m d : ℝ) + cost8 L m t N

/-! ### 4.4 Choosing the parameters -/

/-- Proof of Corollary 26: "pad the inner dimension to 4^m < 4D with zero columns of X". The padded
matrix has `D'` columns. This is a padding if `D₀ ≤ D'`; for `D' < D₀` the function drops the last
columns. -/
def padInnerCols {N D₀ : ℕ} (D' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) : Matrix (Fin N) (Fin D') ℤ :=
  fun I k => if h : (k : ℕ) < D₀ then X I ⟨k, h⟩ else 0

/-- Proof of Corollary 26: "and zero rows of Y".  The padded matrix has `D'` rows.  This is a
padding if `D₀ ≤ D'`; for `D' < D₀` the function drops the last rows. -/
def padInnerRows {N D₀ : ℕ} (D' : ℕ) (Y : Matrix (Fin D₀) (Fin N) ℤ) : Matrix (Fin D') (Fin N) ℤ :=
  fun k J => if h : (k : ℕ) < D₀ then Y ⟨k, h⟩ J else 0

/-- Section 4.4: "let H(x) := -x ln x - (1 - x) ln(1 - x) be the entropy function (with natural
logarithms)". (Lean's `Real.log 0 = 0` gives `H(0) = H(1) = 0`, the usual convention.) -/
noncomputable def entropy (θ : ℝ) : ℝ := -θ * Real.log θ - (1 - θ) * Real.log (1 - θ)

/-- The denominator of equation (11), which the paper calls `ln Λ`:
`c ln 10 - (1/2) c H(1/c) - (c - 1) ln 3 + γ ln 4`, where "Λ := 10^c e^{-(1/2) c H(1/c)} 3^{-(c-1)}
4^γ" (Section 4.4). -/
noncomputable def lnΛ (c γ : ℝ) : ℝ :=
  c * Real.log 10 - (1 / 2) * c * entropy (1 / c) - (c - 1) * Real.log 3 + γ * Real.log 4

/-- Equation (11): "R_c(γ) := ln 4 / ln Λ". -/
noncomputable def Rc (c γ : ℝ) : ℝ := Real.log 4 / lnΛ c γ

/-- Section 4.1: "Let ε* := ln 4 / (5 ln 10)". -/
noncomputable def epsStar : ℝ := Real.log 4 / (5 * Real.log 10)

/-- Corollary 31: "ρ_c := 9/(c - 1)". -/
noncomputable def rhoC (c : ℝ) : ℝ := 9 / (c - 1)

/-- Corollary 31: "γ := θ ln(1/ρ_c) / ln 4". -/
noncomputable def gammaOf (c θ : ℝ) : ℝ := θ * Real.log (1 / rhoC c) / Real.log 4

/-- Corollary 31: "q := (H(θ) + θ ln 9) / ln 4". -/
noncomputable def qOf (θ : ℝ) : ℝ := (entropy θ + θ * Real.log 9) / Real.log 4

/-- Table 1: "L and t are cm and θm rounded up to integers"; the proof of Corollary 31: "L := ⌈cm⌉".
(Only `L` gets a name here.) -/
noncomputable def levelsOf (c : ℝ) (m : ℕ) : ℕ := ⌈c * (m : ℝ)⌉₊

/-! #### Table 2 -/

/-- What the caption of Table 2 claims for a number `γ₀` of the left half, in the row of `c` and `ε`
and the column of `q` ("a value γ for which Theorem 24 holds, meaning that after O(N² log² D/D^γ)
preprocessing, a query takes O(D^q log D) time", "whenever D ≤ N^ε"), as a consequence of Corollary
31: the corollary applies to `c`, some `θ ∈ (0, 0.9)` and `ε`, its `q` is at most the `q` of the
column, and its `γ` is at least `γ₀`. -/
def ValidQueryEntry (c ε q γ₀ : ℝ) : Prop :=
  10 < c ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ ε < Rc c (gammaOf c θ) ∧ qOf θ ≤ q ∧ γ₀ ≤ gammaOf c θ

/-- What the caption of Table 2 claims for a number `γ₀` of the right half, in the row of `c` and
`ε` and the column of `κ` ("a value γ for which Theorem 25 holds, meaning that any |W| ≤ N²/D^κ
wanted entries take O(N² log² D/D^γ) time"), as a consequence of Corollary 32: the corollary applies
to `c`, some `θ ∈ (0, 0.9)`, `ε` and `κ`, and its exponent `min{γ, κ - q}` is at least `γ₀`. -/
def ValidDensityEntry (c ε κ γ₀ : ℝ) : Prop :=
  10 < c ∧ 0 < κ ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ ε < Rc c (gammaOf c θ) ∧
    γ₀ ≤ min (gammaOf c θ) (κ - qOf θ)

/-- How the left half of Table 2 is computed. Section 4.4, on Corollary 31: "which we use for the
left half of Table 2, with the c of the row and the θ that gives the q of the column"; the caption:
"We round all values down" (to four decimals); and the `ε` of the row is below `R_c(γ)`. -/
def Table2Query (c ε q γ₀ : ℝ) : Prop :=
  10 < c ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ qOf θ = q ∧
    γ₀ ≤ gammaOf c θ ∧ gammaOf c θ < γ₀ + 0.0001 ∧ ε < Rc c (gammaOf c θ)

/-- How the column `q = 0.43` of Table 2 is computed: "(θ = 1/9 for q = 0.43)" (Section 4.4). As in
the other columns, the entry is rounded down to four decimals, and the `ε` of the row is below
`R_c(γ)`. -/
def Table2Ninth (c ε γ₀ : ℝ) : Prop :=
  10 < c ∧ γ₀ ≤ gammaOf c (1 / 9) ∧ gammaOf c (1 / 9) < γ₀ + 0.0001 ∧ ε < Rc c (gammaOf c (1 / 9))

/-- How the right half of Table 2 is computed. Section 4.4, on the exponents of Corollary 32: "which
we use for the right half of Table 2, with the θ at which γ = κ - q". The entry is this `γ`, rounded
down to four decimals, and the `ε` of the row is below `R_c(γ)`. -/
def Table2Density (c ε κ γ₀ : ℝ) : Prop :=
  10 < c ∧ 0 < κ ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ gammaOf c θ = κ - qOf θ ∧
    γ₀ ≤ gammaOf c θ ∧ gammaOf c θ < γ₀ + 0.0001 ∧ ε < Rc c (gammaOf c θ)

/-- A row of Table 2.  The arguments stand in the order in which the row is printed: the
ratio `c`, the exponent `ε`, the six values of `γ` in the columns
`q = 0.10, 0.25, 0.43, 0.50, 0.75, 0.90` and the five values of `γ` in the columns
`κ = 0.10, 0.25, 0.50, 0.75, 1.00`.  Each entry is computed as Section 4.4 prescribes, is rounded
down to four decimals, and has `ε < R_c(γ)`. -/
structure Table2Row (c ε γq010 γq025 γq043 γq050 γq075 γq090 γk010 γk025 γk050 γk075 γk100 : ℝ) :
    Prop where
  q010 : Table2Query c ε 0.10 γq010
  q025 : Table2Query c ε 0.25 γq025
  /-- The entry of the column `q = 0.43`, which uses `θ = 1/9`. -/
  q043 : Table2Ninth c ε γq043
  q050 : Table2Query c ε 0.50 γq050
  q075 : Table2Query c ε 0.75 γq075
  q090 : Table2Query c ε 0.90 γq090
  k010 : Table2Density c ε 0.10 γk010
  k025 : Table2Density c ε 0.25 γk025
  k050 : Table2Density c ε 0.50 γk050
  k075 : Table2Density c ε 0.75 γk075
  k100 : Table2Density c ε 1.00 γk100
  /-- Section 4.4: "The ε of a row of the table is the smallest R_c(γ) over its entries." The
  caption: "We round all values down". The fields above give `ε < R_c(γ)` at every entry; this field
  gives the other half, that the smallest `R_c(γ)` of the row is below `ε + 0.001`, by exhibiting
  the entry of the column `q = 0.90` (which need not be the smallest: in the rows `c = 15, 12, 10.5`
  the smallest is in the column `κ = 1.00`). -/
  eps : ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ qOf θ = 0.90 ∧ Rc c (gammaOf c θ) < ε + 0.001

end ThreeSumApsp

end Sec4Definitions

/-!
## Section 4: statements

The order is the paper's, with these exceptions. Figure 10 and `Lemma_28_boxes` come after Lemma 28.
`Eq_10`, from the proof of Corollary 31, stands with equation (10). `Sec4_epsStar_numeric` (Section
4.1) and `Sec4_Rc_lt_epsStar` (Table 1) stand with the clauses of Corollary 31 on ε*. The statements
on Table 2, `Table_1_section_2_column` and `Corollary_26_W` come at the end.

* Sentences about running time and space are sentences about a machine. Those of Theorems 24, 25 and
  30 and of Corollaries 26, 31 and 32 are stated about programs: `Items.Theorem_24` to
  `Items.Corollary_32`. The bound of the second sentence of Lemma 29 ("in O(L) time and space per
  box") has no statement; Theorem 30 about programs has its consequence, the first term of (8).
* Expressions (8) and (9) are the definitions `cost8` and `cost9`. Equation (11) is the definition
  `Rc`.
* Figure 9 draws the cube and the boxes of one output string in a small example (L = 3, t = 1).
  Nothing is stated for it.
* No statement says that q increases with θ on (0, 0.9), or that there is only one θ with
  γ = κ - q. So "the θ that gives the q of the column" and "the θ at which γ = κ - q" (Section 4.4)
  are rendered by "some θ with ..." in `Table2Query`, `Table2Density` and the field `eps` of
  `Table2Row`.
* The standing assumptions of the section, `0 ≤ t ≤ m` (Section 4.2) and `L ≥ 10m` (Section 4),
  appear as the explicit hypotheses `t ≤ m` and `10 * m ≤ L` in the statements that need them. "As
  in Section 2.4.3, all output strings in this section have inner sets of exactly m elements"
  (Section 4) is the hypothesis `(innerSetO η).card = m`.
* An output string is `η` in the Lean text; the paper writes w.
* `D m = 4 ^ m` is the paper's `D` after "from now on D = 4^m" (the proof of Corollary 26). The
  inner dimension of the given matrices, before it is padded to a power of four, is written `D₀`.
* Where a statement renders an `O(·)`, it has an explicit constant and an explicit order of
  quantifiers, and the docstring says how the sentence was read.
-/

section Sec4Statements

open Finset

namespace PaperStatements

open ThreeSumApsp

/-! ### 4.2 Boxes -/

/-- **Lemma 27**. "Let Q be a set of m levels, and let 0 ≤ t ≤ m. For every Z ⊆ Q
with |Z| ≤ m - t, there is exactly one set V ⊆ Q with |V| = m - t and V ∖ F_V ⊆ Z ⊆ V, namely Z
together with the m - t - |Z| lowest levels of Q ∖ Z." This set is `Vof m t Q Z`. -/
def Lemma_27 : Prop :=
  ∀ {L : ℕ} (m t : ℕ), t ≤ m →
  ∀ Q Z : Finset (Fin L), Q.card = m → Z ⊆ Q → Z.card ≤ m - t →
  ∀ V : Finset (Fin L),
    (V ⊆ Q ∧ V.card = m - t ∧ V \ FV Q V ⊆ Z ∧ Z ⊆ V) ↔ V = Vof m t Q Z

/-- **Lemma 28**, first sentence, first half. "Let w be an output string, with inner set
Q. The leaves of order at least t contributing to w are exactly the leaves of the boxes in ⋃_V 𝓑_V,
the union over all V ⊆ Q with |V| = m - t". -/
def Lemma_28_leaves : Prop :=
  ∀ {L : ℕ} (m t : ℕ), t ≤ m →
  ∀ η : OutStr L, (innerSetO η).card = m →
  ∀ τ : Leaf L,
    (Leaf.Contributes τ η ∧ (t : ℤ) ≤ order m τ) ↔
      ∃ π ∈ (Vsets m t η).biUnion (BV η), τ ∈ Cube.leaves π

/-- **Lemma 28**, first sentence, second half: "and each of them is a leaf of exactly one
of these boxes." -/
def Lemma_28_unique : Prop :=
  ∀ {L : ℕ} (m t : ℕ), t ≤ m →
  ∀ η : OutStr L, (innerSetO η).card = m →
  ∀ τ : Leaf L, Leaf.Contributes τ η → (t : ℤ) ≤ order m τ →
    ∃! π : Cube L, π ∈ (Vsets m t η).biUnion (BV η) ∧ τ ∈ Cube.leaves π

/-- **Lemma 28**, the displayed equation. "Hence (X_Q Y_Q)[w] = ∑_{τ contributing to w, of
order < t} Φ_τ(a) Ψ_τ(b) + ∑_{V ⊆ Q, |V| = m - t} ∑_{π ∈ 𝓑_V} val(π)", for the input arrays `a`, `b`
built from the matrices `X_Q`, `Y_Q` as in Section 2.3.3. The right-hand side is `querySum`. -/
def Lemma_28 : Prop :=
  ∀ {L : ℕ} (m t : ℕ), t ≤ m →
  ∀ (X : Finset (Fin L) → LeftMat L m) (Y : Finset (Fin L) → RightMat L m) (η : OutStr L)
    (hη : (innerSetO η).card = m),
    (X (innerSetO η) * Y (innerSetO η)) (rowO η hη) (colO η hη) =
      querySum m t (arrayL m X) (arrayR m Y) η

/-- **Lemma 28**, last line: "a sum of ∑_{d=0}^{t-1} α_d products and α_t values of
boxes."  The third clause says that these α_t cubes are different, that is, that the sets 𝓑_V are
disjoint; Section 4.2 has it in the words "w has exactly α_t boxes". -/
def Lemma_28_counts : Prop :=
  ∀ {L : ℕ} (m t : ℕ), t ≤ m →
  ∀ η : OutStr L, (innerSetO η).card = m →
    (lowLeaves m t η).card = ∑ d ∈ range t, alpha m d ∧
      ∑ V ∈ Vsets m t η, (BV η V).card = alpha m t ∧
      ((Vsets m t η).biUnion (BV η)).card = alpha m t

/-- Section 4.2, on the cubes of 𝓑_V, which Lemma 28 calls "the boxes in ⋃_V 𝓑_V": "Every cube in
𝓑_V is a box: it satisfies condition (i) of the definition because it has |V| = m - t symbols P₀ or
stars, and condition (ii) because its stars are below its symbols P₀, since F_V is an initial
segment of Q."  Moreover "a box of 𝓑_V has stars at the levels of F_V", so it is one of the boxes
with |F_V| stars (`boxesWithStars`). -/
def Lemma_28_boxes : Prop :=
  ∀ {L : ℕ} (m t : ℕ) (η : OutStr L) (V : Finset (Fin L)), V ∈ Vsets m t η →
  ∀ π : Cube L, π ∈ BV η V →
    π ∈ boxesWithStars L m t (FV (innerSetO η) V).card

/-- Figure 10, for `m = 4` and `t = 2`: "these 6 · 81 = 486 = α₂ boxes contain each of the
α₂ + α₃ + α₄ = 9963 leaves of order at least 2". -/
def Figure_10_counts : Prop :=
  6 * 81 = 486 ∧ alpha 4 2 = 486 ∧ alpha 4 2 + alpha 4 3 + alpha 4 4 = 9963

/-- Figure 10, the six rows, with the four levels `ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄` of `Q` taken as
`0, 1, 2, 3`: the levels of `F_V`, which carry the stars; and the column "leaves per box" adds up,
over the 81 boxes of each row, to `81 · (10² + 10 + 10 + 1 + 1 + 1) = 9963`. (Here 81 and the powers
of ten are numerals.) -/
def Figure_10_rows : Prop :=
  FV (univ : Finset (Fin 4)) {0, 1} = {0, 1} ∧
    FV (univ : Finset (Fin 4)) {0, 2} = {0} ∧
    FV (univ : Finset (Fin 4)) {0, 3} = {0} ∧
    FV (univ : Finset (Fin 4)) {1, 2} = ∅ ∧
    FV (univ : Finset (Fin 4)) {1, 3} = ∅ ∧
    FV (univ : Finset (Fin 4)) {2, 3} = ∅ ∧
    81 * (10 ^ 2 + 10 + 10 + 1 + 1 + 1) = 9963

/-- Figure 10, column "sets Z of its leaves": the row `V` in which each set `Z` of at most
one level appears. (A set `Z` of two levels appears in the row `V = Z`; these six cases are not
written out.) -/
def Figure_10_Vof : Prop :=
  Vof 4 2 (univ : Finset (Fin 4)) ∅ = {0, 1} ∧
    Vof 4 2 (univ : Finset (Fin 4)) {0} = {0, 1} ∧
    Vof 4 2 (univ : Finset (Fin 4)) {1} = {0, 1} ∧
    Vof 4 2 (univ : Finset (Fin 4)) {2} = {0, 2} ∧
    Vof 4 2 (univ : Finset (Fin 4)) {3} = {0, 3}

/-! ### 4.3 The data structure, in terms of the parameters -/

/-- **Lemma 29**, first sentence.  "There are at most (m+1) ∑_{d=t}^{m} β_d boxes." -/
def Lemma_29_count : Prop :=
  ∀ L m t : ℕ, 10 * m ≤ L → t ≤ m →
    (boxes L m t).card ≤ (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d

/-- **Lemma 29**, second sentence, correctness: "Given the two encodings of a tile, we can compute
the values of all these boxes". The recurrence of the dynamic program of the proof (`dpValue`), run
on the two encodings, returns `val(π)` for every box `π` with `e` stars. That the ten strings π[ℓ ←
λ] are boxes with `e - 1` stars, so that their values can be looked up, is `lemma_29_split`. -/
def Lemma_29_values : Prop :=
  ∀ (L m t e : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L),
  π ∈ boxesWithStars L m t e →
    dpValue (encodingL a) (encodingR b) e π = Cube.val a b π

/-- Proof of **Lemma 29**, "The values": "For a box π with e ≥ 1 stars, let ℓ be the highest
level at which π has a star. [...] each of these strings is again a box, with e - 1 stars."  The
strings are the `π[ℓ ← λ]`, and `e + 1` stands for the paper's `e`. -/
def Lemma_29_split : Prop :=
  ∀ {L m t e : ℕ} {π : Cube L}, π ∈ boxesWithStars L m t (e + 1) →
  ∀ (hne : (Cube.starLevels π).Nonempty) (lam : Term),
    Cube.replace π ((Cube.starLevels π).max' hne) lam ∈ boxesWithStars L m t e

/-! #### The decay rate ρ and equation (7) -/

/-- Section 4.3: `ρ = 9m/(L-m+1)` "is less than 1 since L ≥ 10m". -/
def Sec4_rho_lt_one : Prop :=
  ∀ L m : ℕ, 10 * m ≤ L → rho L m < 1

/-- Equation (7), first half: for `1 ≤ d ≤ m`,
`β_d / β_{d-1} = 9(m-d+1)/(L-m+d) ≤ 9m/(L-m+1) = ρ`. -/
def Eq_7_ratio : Prop :=
  ∀ L m d : ℕ, 10 * m ≤ L → 1 ≤ d → d ≤ m →
    (beta L m d : ℝ) / (beta L m (d - 1) : ℝ)
        = 9 * ((m : ℝ) - (d : ℝ) + 1) / ((L : ℝ) - (m : ℝ) + (d : ℝ)) ∧
      9 * ((m : ℝ) - (d : ℝ) + 1) / ((L : ℝ) - (m : ℝ) + (d : ℝ)) ≤ rho L m

/-- Equation (7), second half: "so β_d ≤ ρ^d M" (for `0 ≤ d ≤ m`). -/
def Eq_7 : Prop :=
  ∀ L m d : ℕ, 10 * m ≤ L → d ≤ m →
    (beta L m d : ℝ) ≤ rho L m ^ d * (M L m : ℝ)

/-! ### 4.4 Choosing the parameters -/

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, where it is printed, in the proof of Corollary 26.
There `D = 4^m`, "L := 21m", "γ := ln(20/9)/(9 ln 4)", "K = binom(21m, m)", "N₀ = 3^{20m}", and "the
assumption N ≥ D^18 now reads N ≥ 4^{18(m-1)}". The inequality "holds whenever
1.63^m ≥ 4^18 √(21m+1), which is the case for all m ≥ 60". -/
def Eq_10_corollary_26 : Prop :=
  ∀ m N : ℕ, 60 ≤ m → 4 ^ (18 * (m - 1)) ≤ N →
    (D m : ℝ) ^ (Real.log (20 / 9) / (9 * Real.log 4)) * (10 : ℝ) ^ (21 * m)
        / (Real.sqrt (K (21 * m) m) * (N0 (21 * m) m : ℝ))
      ≤ (N : ℝ)

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, with the parameters of Corollary 31, whose proof
says: "the inequality (10) thus holds once m exceeds a constant depending on c, θ, and ε". Here `D₀`
is the original inner dimension, `m = ⌈log_4 D₀⌉` (that is, `4^{m-1} < D₀ ≤ 4^m`), the `D` of (10)
is the padded `4^m`, `L = ⌈cm⌉`, `γ = θ ln(1/ρ_c)/ln 4`, and `D₀ ≤ N^ε` with `ε < R_c(γ)`. The
threshold `m₀` depends only on `c`, `θ`, `ε`. No hypothesis `ε > 0` is needed: for `ε ≤ 0` no
natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`. -/
def Eq_10 : Prop :=
  ∀ c θ ε : ℝ, 10 < c → 0 < θ → θ < 0.9 → ε < Rc c (gammaOf c θ) →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ D₀ N : ℕ, 4 ^ (m - 1) < D₀ → D₀ ≤ D m → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
        (D m : ℝ) ^ gammaOf c θ * (10 : ℝ) ^ levelsOf c m
            / (Real.sqrt (K (levelsOf c m) m) * (N0 (levelsOf c m) m : ℝ))
          ≤ (N : ℝ)

/-- Equation (11) defines `R_c(γ) := ln 4/ln Λ` (the definition `Rc`, where `lnΛ c γ` is `ln Λ`).
The proof of Corollary 31 uses it in this form: "ε < R_c(γ) says that Λ < 4^{1/ε}".  Here `c ≥ 10`,
`γ ≥ 0`, and `ε > 0`, which the hypothesis 2 ≤ D ≤ N^ε of the corollary implies; for `ε ≤ 0`,
ε < R_c(γ) holds and Λ < 4^{1/ε} does not. -/
def Eq_11_iff : Prop :=
  ∀ c γ ε : ℝ, 10 ≤ c → 0 ≤ γ → 0 < ε →
    (Real.exp (lnΛ c γ) < (4 : ℝ) ^ (1 / ε) ↔ ε < Rc c γ)

/-! #### Corollary 31: the clauses that are not about time -/

/-- Corollary 31: "γ := θ ln(1/ρ_c)/ln 4 > 0". -/
def Corollary_31_gamma_pos : Prop :=
  ∀ c θ : ℝ, 10 < c → 0 < θ → 0 < gammaOf c θ

/-- Corollary 31: "R_c(0) increases [...] as c decreases to 10": the monotonicity.  It holds for
every fixed `γ ≥ 0`; the paper says it for `γ = 0` ("for γ = 0, ln Λ increases with c", proof of
Corollary 31). -/
def Sec4_Rc_strictAntiOn : Prop :=
  ∀ γ : ℝ, 0 ≤ γ →
    StrictAntiOn (fun c : ℝ => Rc c γ) (Set.Ici 10)

/-- Corollary 31: "Moreover, R_c(0) increases to ε* = ln 4/(5 ln 10) = 0.1204… as c decreases to
10": the limit. (The monotonicity is `sec4_Rc_strictAntiOn` at `γ = 0`.) -/
def Sec4_Rc_zero_tendsto : Prop :=
  Filter.Tendsto (fun c : ℝ => Rc c 0) (nhdsWithin 10 (Set.Ioi 10)) (nhds epsStar)

/-- Section 4.1: "Let ε* := ln 4/(5 ln 10) = 0.1204…". -/
def Sec4_epsStar_numeric : Prop :=
  0.1204 < epsStar ∧ epsStar < 0.1205

/-- Table 1, row `ε`: "R_c(γ) < 0.1204…", that is `R_c(γ) < ε*`, for `c > 10` and
`γ ≥ 0`. -/
def Sec4_Rc_lt_epsStar : Prop :=
  ∀ c γ : ℝ, 10 < c → 0 ≤ γ → Rc c γ < epsStar

/-! #### Corollary 32 -/

/-- Corollary 32: `N² log² D (D^{-γ} + D^{q-κ})` is "a saving of D^{min{γ, κ-q}}, up to logarithmic
factors, over the size N² of the product":
`D^{-min{γ,κ-q}} ≤ D^{-γ} + D^{q-κ} ≤ 2 D^{-min{γ,κ-q}}`. -/
def Corollary_32_saving : Prop :=
  ∀ (D₀ : ℕ) (γ q κ : ℝ), 2 ≤ D₀ →
    (D₀ : ℝ) ^ (-(min γ (κ - q))) ≤ (D₀ : ℝ) ^ (-γ) + (D₀ : ℝ) ^ (q - κ) ∧
      (D₀ : ℝ) ^ (-γ) + (D₀ : ℝ) ^ (q - κ) ≤ 2 * (D₀ : ℝ) ^ (-(min γ (κ - q)))

/-! #### Table 2, and the column of Table 1 on Section 2 -/

/-- Caption of Table 2, left half: "the numerical entry is a value γ for which Theorem 24 holds,
meaning that after O(N² log² D/D^γ) preprocessing, a query takes O(D^q log D) time", "whenever
D ≤ N^ε". For an entry computed as Section 4.4 prescribes (`Table2Query`), Corollary 31 gives these
bounds (`ValidQueryEntry`). -/
def Table_2_query_valid : Prop :=
  ∀ c ε q γ₀ : ℝ, Table2Query c ε q γ₀ →
    ValidQueryEntry c ε q γ₀

/-- Caption of Table 2: "the column q = 0.43 uses the switching order t = m/9 of Section 2 (more
precisely, q = 0.4277…)". For an entry of this column, computed at `θ = 1/9` (`Table2Ninth`),
Corollary 31 gives the bounds of the caption with `q = 0.43`. -/
def Table_2_ninth_valid : Prop :=
  ∀ c ε γ₀ : ℝ, Table2Ninth c ε γ₀ →
    ValidQueryEntry c ε 0.43 γ₀

/-- Caption of Table 2, right half: "the numerical entry is a value γ for which Theorem 25 holds,
meaning that any |W| ≤ N²/D^κ wanted entries take O(N² log² D/D^γ) time". For an entry computed as
Section 4.4 prescribes (`Table2Density`), Corollary 32 gives this bound (`ValidDensityEntry`). -/
def Table_2_density_valid : Prop :=
  ∀ c ε κ γ₀ : ℝ, Table2Density c ε κ γ₀ →
    ValidDensityEntry c ε κ γ₀

/-! ##### The six rows of Table 2

Each statement has the numbers of a row in the order in which the paper prints them: the first line
has `c`, `ε` and the left half, the second line the right half. It says that every entry is computed
as Section 4.4 prescribes and is rounded down to four decimals, and that the `ε` of the row is below
`R_c(γ)` at every entry and is rounded down to three decimals. By `Table_2_query_valid`,
`Table_2_ninth_valid` and `Table_2_density_valid`, Corollary 31 or 32 then gives what the caption
claims for the entry. -/

/-- Table 2, the row `c = 40`. -/
def Table_2_c40 : Prop :=
  Table2Row 40 0.029 0.0205 0.0608 0.1175 0.1429 0.2417 0.3095
    0.0166 0.0473 0.1060 0.1720 0.2442

/-- Table 2, the row `c = 21`. -/
def Table_2_c21 : Prop :=
  Table2Row 21 0.056 0.0112 0.0331 0.0640 0.0778 0.1316 0.1685
    0.0099 0.0286 0.0653 0.1074 0.1546

/-- Table 2, the row `c = 19`. -/
def Table_2_c19 : Prop :=
  Table2Row 19 0.062 0.0097 0.0287 0.0555 0.0675 0.1142 0.1463
    0.0087 0.0253 0.0578 0.0954 0.1379

/-- Table 2, the row `c = 15`. -/
def Table_2_c15 : Prop :=
  Table2Row 15 0.079 0.0061 0.0183 0.0354 0.0430 0.0728 0.0932
    0.0057 0.0168 0.0389 0.0646 0.0941

/-- Table 2, the row `c = 12`. -/
def Table_2_c12 : Prop :=
  Table2Row 12 0.099 0.0028 0.0083 0.0160 0.0195 0.0330 0.0423
    0.0027 0.0080 0.0186 0.0312 0.0459

/-- Table 2, the row `c = 10.5`. -/
def Table_2_c10_5 : Prop :=
  Table2Row 10.5 0.114 0.0007 0.0022 0.0043 0.0052 0.0089 0.0114
    0.0007 0.0022 0.0052 0.0087 0.0129

/-- Caption of Table 2: "A larger c gives a larger γ but a smaller ε" (at a fixed `θ > 0`). A fixed
`θ` is a fixed column of the left half of the table: there `γ` increases with `c` and `R_c(γ)`
decreases. In the right half `θ` changes with `c`; for it the sentence is not stated. Nor is it
stated for the `ε` of a row, which is the smallest `R_c(γ)` over all entries of the row. -/
def Table_2_larger_c : Prop :=
  ∀ θ : ℝ, 0 < θ →
    StrictMonoOn (fun c : ℝ => gammaOf c θ) (Set.Ioi 10) ∧
      StrictAntiOn (fun c : ℝ => Rc c (gammaOf c θ)) (Set.Ioi 10)

/-- Table 1 (column "in Section 2"), Table 2's caption and Section 4.1: at `L = 19m` one has
"ρ < 1/2"; the bold entry `c = 19`, `θ = 1/9` is Theorem 5, "where γ = 1/18 = 0.0555…"; Theorem 5's
`ε = 1/18` is below `R_19(1/18)`; and "Theorem 5 is the entry c = 19, q = 0.43, applied to a set W
of N²/√D wanted entries (that is, κ = 1/2)", where the exponent `min{γ, κ - q}` of Corollary 32 is
still `1/18`. -/
def Table_1_section_2_column : Prop :=
  (∀ m : ℕ, rho (19 * m) m < 1 / 2) ∧
    gammaOf 19 (1 / 9) = 1 / 18 ∧
    1 / 18 < Rc 19 (1 / 18) ∧
    min (gammaOf 19 (1 / 9)) (1 / 2 - qOf (1 / 9)) = 1 / 18

/-! #### Corollary 26 -/

/-- Corollary 26: `|W| D^{0.437} + N²/D^{0.063}` "is O(N²/D^{0.063}) whenever |W| ≤ N²/√D"
(with constant 2).

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, as in `Items.Corollary_26`. -/
def Corollary_26_W : Prop :=
  ∀ N D₀ W : ℕ, 1 ≤ D₀ → (W : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D₀ : ℝ) →
    (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) + (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)
      ≤ 2 * ((N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ))

end PaperStatements

end Sec4Statements

/-!
## Section 5: definitions

Definitions used by the statements about Section 5, in the paper's order. Only what the statements
need is defined: blocks of matrices (5.1, 5.2, 5.4), comparison counts, the two counting
problems, and the construction of Lemma 37 (5.2), and the three hinted matrix-vector problems with
the conjectures about them (5.4). The definitions of 5.4 are used by the statements about programs.
The weighted `k`-Clique problems of 5.3 are `EndStatement.ZeroWeightKClique`,
`WordRam.MinKClique` and `WordRam.MaxKClique`.

Conventions.

* The paper numbers indices from 1; Lean's `Fin n` starts at 0.
* The paper treats n^μ, n/d, n/t₂ as integers.  Here a matrix that is cut into `b` blocks of `m`
  consecutive rows has `b * m` rows, and row `i` of block `p` is row `p * m + i`, which is
  `finProdFinEquiv (p, i)`.  The arithmetic of Theorem 35 has `d = ⌊n^{1/40}⌋` and the real quotient
  `n/d`; nothing is stated about cutting into blocks of `d` when `d` does not divide `n`.
* Definitions shared with Section 3 (`TriangleInstance`, `IsMinPlusProduct`, ...) and Section 4
  (`epsStar`, `padInnerCols`, `padInnerRows`) stand with the definitions of these sections.
-/

section Sec5Definitions

open Finset

namespace ThreeSumApsp

/-! ### Blocks of consecutive rows and columns (used in 5.1, 5.2 and 5.4) -/

/-- Proof of Theorem 34: "Cut the n × n^μ matrix into n^{1-μ} blocks of n^μ consecutive
rows". Also the proof of Lemma 36 ("blocks B' ... of d consecutive rows") and the proof of Corollary
40 ("Cut the n rows of U into n/t₂ blocks of t₂ rows"). `blockOfRows A p` is block number `p`: its
row `i` is row `p * m + i` of `A`. -/
def blockOfRows {R : Type} {b m l : ℕ} (A : Matrix (Fin (b * m)) (Fin l) R) (p : Fin b) :
    Matrix (Fin m) (Fin l) R :=
  fun i k => A (finProdFinEquiv (p, i)) k

/-- Proof of Theorem 34: "and the n^μ × n matrix into n^{1-μ} blocks of n^μ consecutive
columns". Also the proof of Lemma 36 ("cut A into n/d blocks A' ... of d consecutive columns").
`blockOfCols B q` is block number `q`: its column `j` is column `q * m + j` of `B`. -/
def blockOfCols {R : Type} {b m l : ℕ} (B : Matrix (Fin l) (Fin (b * m)) R) (q : Fin b) :
    Matrix (Fin l) (Fin m) R :=
  fun k j => B k (finProdFinEquiv (q, j))

/-! ### 5.2 Comparison counts -/

namespace ComparisonCounts

/-- Lemma 36: "A comparison count may have ≤ in place of <."  `Cmp.lt` is the version with `<`,
`Cmp.le` the version with `≤`. -/
inductive Cmp : Type
  | lt
  | le

/-- Lemma 36.  The comparison itself: `x < y`, or `x ≤ y`. -/
def Cmp.Holds : Cmp → ℝ → ℝ → Prop
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y

/-- Section 5.2, "Comparison counts": "We are given n row lists: for every r ∈ [n], a list R_r of at
most d real numbers x, where each x ∈ R_r has a color χ(x) ∈ [d] associated with it.  Similarly, we
are given n column lists: for every c ∈ [n], a list C_c of at most d real numbers y, each y ∈ C_c
again with a color χ(y) ∈ [d]". An entry of a list is the pair (number, color).  The bound "at most
d" is the separate predicate `Lists.Valid`.

NOTE.  The color belongs to the entry (the place in the list), not to the real number: the same
number may occur twice in a list, and the two occurrences are counted separately. -/
structure Lists (n d : ℕ) : Type where
  /-- the row lists R_r -/
  row : Fin n → List (ℝ × Fin d)
  /-- the column lists C_c -/
  col : Fin n → List (ℝ × Fin d)

/-- Section 5.2: every list has "at most d" numbers. -/
def Lists.Valid {n d : ℕ} (Ls : Lists n d) : Prop :=
  (∀ r, (Ls.row r).length ≤ d) ∧ (∀ c, (Ls.col c).length ≤ d)

/-- Section 5.2.  A number of a row list: the row `r` and a place in the list R_r. -/
abbrev RowItem {n d : ℕ} (Ls : Lists n d) : Type := Σ r : Fin n, Fin (Ls.row r).length

/-- Section 5.2.  A number of a column list: the column `c` and a place in the list C_c. -/
abbrev ColItem {n d : ℕ} (Ls : Lists n d) : Type := Σ c : Fin n, Fin (Ls.col c).length

/-- Section 5.2.  A number of any of the lists. -/
abbrev Item {n d : ℕ} (Ls : Lists n d) : Type := RowItem Ls ⊕ ColItem Ls

/-- Section 5.2.  The real number at an item. -/
def Item.val {n d : ℕ} {Ls : Lists n d} : Item Ls → ℝ
  | .inl x => ((Ls.row x.1).get x.2).1
  | .inr y => ((Ls.col y.1).get y.2).1

/-- Section 5.2.  The color χ of an item. -/
def Item.color {n d : ℕ} {Ls : Lists n d} : Item Ls → Fin d
  | .inl x => ((Ls.row x.1).get x.2).2
  | .inr y => ((Ls.col y.1).get y.2).2

/-- Section 5.2.  A number of a row list, as a number of one of the lists. -/
def Item.ofRow {n d : ℕ} {Ls : Lists n d} (x : RowItem Ls) : Item Ls := .inl x

/-- Section 5.2.  A number of a column list, as a number of one of the lists. -/
def Item.ofCol {n d : ℕ} {Ls : Lists n d} (y : ColItem Ls) : Item Ls := .inr y

/-- Section 5.2.  The number at place `i` of the row list R_r. -/
def rowItem {n d : ℕ} {Ls : Lists n d} (r : Fin n) (i : Fin (Ls.row r).length) : Item Ls :=
  Item.ofRow ⟨r, i⟩

/-- Section 5.2.  The number at place `i` of the column list C_c. -/
def colItem {n d : ℕ} {Ls : Lists n d} (c : Fin n) (i : Fin (Ls.col c).length) : Item Ls :=
  Item.ofCol ⟨c, i⟩

open Classical in
/-- Section 5.2: "γ(r,c) := |{(x,y) : x ∈ R_r, y ∈ C_c, χ(x) = χ(y), x < y}|" (with `≤` for
`Cmp.le`). The pairs are pairs of places in the two lists. -/
noncomputable def comparisonCount {n d : ℕ} (cmp : Cmp) (Ls : Lists n d) (r c : Fin n) : ℕ :=
  (univ.filter fun p : Fin (Ls.row r).length × Fin (Ls.col c).length =>
    (rowItem r p.1).color = (colItem c p.2).color ∧
      cmp.Holds ((rowItem r p.1).val) ((colItem c p.2).val)).card

/-! #### The objects in the proof of Lemma 36 -/

/-- Proof of Lemma 36, [CVX22, Problem 3.2]: "find, for every (i,j), the predecessor and the
successor of C[i,j] among the d sums A'[i,k] + B'[k,j], where a sum equal to C[i,j] counts as its
predecessor". `IsPredecessor sums c v`: the value `v` is the predecessor of `c` among the numbers
`sums k`, that is, the largest of them that is at most `c`. -/
def IsPredecessor {d : ℕ} (sums : Fin d → ℝ) (c v : ℝ) : Prop :=
  (∃ k, sums k = v) ∧ v ≤ c ∧ ∀ k, sums k ≤ c → sums k ≤ v

/-- Proof of Lemma 36, [CVX22, Problem 3.2], see `IsPredecessor`.  `IsSuccessor sums c v`: the value
`v` is the successor of `c` among the numbers `sums k`, that is, the smallest of them that is larger
than `c`. -/
def IsSuccessor {d : ℕ} (sums : Fin d → ℝ) (c v : ℝ) : Prop :=
  (∃ k, sums k = v) ∧ c < v ∧ ∀ k, c < sums k → v ≤ sums k

/-- Proof of Lemma 36.  The elements of a subset `S ⊆ [d]`, listed in increasing order. -/
def listOf {d : ℕ} (S : Finset (Fin d)) : List (Fin d) :=
  (List.finRange d).filter fun k => k ∈ S

open Classical in
/-- Proof of Lemma 36, the counting problem [CVX22, Problem 4.1]: "we are given a pivot k_ij ∈ [d]
for every (i,j) ∈ [n]² and a subset S ⊆ [d], and we must count, for every (i,j), the indices k' ∈ S
with A'[i,k'] + B'[k',j] < A'[i,k_ij] + B'[k_ij,j]; a call of the problem may also have ≤ in place
of <." -/
noncomputable def count41 {n d : ℕ} (cmp : Cmp) (A' : Matrix (Fin n) (Fin d) ℝ)
    (B' : Matrix (Fin d) (Fin n) ℝ) (pivot : Fin n → Fin n → Fin d) (S : Finset (Fin d))
    (i j : Fin n) : ℕ :=
  (S.filter fun k' => cmp.Holds (A' i k' + B' k' j) (A' i (pivot i j) + B' (pivot i j) j)).card

/-- Proof of Lemma 36: "we group the pairs by their pivot, P_k := {(i,j) : k_ij = k}". -/
def pairs41 {n d : ℕ} (pivot : Fin n → Fin n → Fin d) (k : Fin d) : Finset (Fin n × Fin n) :=
  univ.filter fun ij => pivot ij.1 ij.2 = k

/-- Proof of Lemma 36: "For k ∈ [d], let the row list R_i consist of the numbers A'[i,k'] - A'[i,k],
k' ∈ S, each with color k', and let the column list C_j consist of the numbers B'[k,j] - B'[k',j],
k' ∈ S, again with color k'." -/
def lists41 {n d : ℕ} (A' : Matrix (Fin n) (Fin d) ℝ) (B' : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin d)) (k : Fin d) : Lists n d where
  row i := (listOf S).map fun k' => (A' i k' - A' i k, k')
  col j := (listOf S).map fun k' => (B' k j - B' k' j, k')

open Classical in
/-- Proof of Lemma 36, the counting problem [CVX22, Problem 4.5]: "we must count, for every
(i,j,k,ℓ) ∈ Q, the pairs (k',ℓ') ∈ [d]² with A_i[k'] + B_j[ℓ'] < A_i[k] + B_j[ℓ]; again, a call may
have ≤ in place of <, and it may restrict k' and ℓ' to subsets of [d]."  Here `A i k` is A_i[k], the
k-th number of block A_i, and `K'`, `L'` are the subsets to which k' and ℓ' are restricted
(`Finset.univ` for no restriction), one pair of subsets for the whole call. -/
noncomputable def count45 {b d : ℕ} (cmp : Cmp) (A B : Fin b → Fin d → ℝ) (K' L' : Finset (Fin d))
    (i j : Fin b) (k l : Fin d) : ℕ :=
  ((K' ×ˢ L').filter fun kl => cmp.Holds (A i kl.1 + B j kl.2) (A i k + B j l)).card

/-- Proof of Lemma 36: "the rows are the n pairs (i,k) and the columns are the n pairs (j,ℓ), the
row list R_(i,k) consists of the d numbers A_i[k'] - A_i[k], k' ∈ [d], the column list C_(j,ℓ) of
the d numbers B_j[ℓ] - B_j[ℓ'], ℓ' ∈ [d], all numbers have the same color ...  A restriction of k'
or of ℓ' deletes numbers from the lists." Here n = b * d, the pair (i,k) is row number
`finProdFinEquiv (i, k)`, and `χ₀` is the common color. -/
def lists45 {b d : ℕ} (A B : Fin b → Fin d → ℝ) (K' L' : Finset (Fin d)) (χ₀ : Fin d) :
    Lists (b * d) d where
  row r := (listOf K').map fun k' =>
    (A (finProdFinEquiv.symm r).1 k' - A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2, χ₀)
  col c := (listOf L').map fun l' =>
    (B (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 - B (finProdFinEquiv.symm c).1 l', χ₀)

/-! #### The construction of Lemma 37 -/

/-- Lemma 37: "D'' := ⌈2nd/s⌉ + d". -/
def D'' (n d s : ℕ) : ℕ := ⌈(2 * n * d : ℚ) / s⌉₊ + d

/-- Proof of Lemma 37.  The number of numbers of color `k` in all the lists. -/
def numOfColor {n d : ℕ} (Ls : Lists n d) (k : Fin d) : ℕ :=
  (univ.filter fun x : Item Ls => x.color = k).card

/-- Proof of Lemma 37: "For each color k, sort the numbers of color k of all the lists, and
break ties so that, among equal numbers, those from column lists precede those from row lists.  Let
pos(x) be the position of x in this order. ... (For ≤, we reverse the tie-breaking rule.)" The paper
does not say how the remaining ties (equal numbers from two row lists, or from two column lists) are
broken, so a `SortedOrder` is any outcome of such a sort.

NOTE.  Positions are counted from 0 within each color, so that "blk(x) := ⌊pos(x)/s⌋" gives "blocks
of s consecutive positions". -/
structure SortedOrder {n d : ℕ} (cmp : Cmp) (Ls : Lists n d) : Type where
  /-- pos(x), the position of x among the numbers of its color -/
  pos : Item Ls → ℕ
  /-- two numbers of the same color have different positions -/
  pos_injective : ∀ x y : Item Ls, x.color = y.color → pos x = pos y → x = y
  /-- the positions of the numbers of color k are 0, 1, ..., (number of numbers of color k) - 1 -/
  pos_lt : ∀ x : Item Ls, pos x < numOfColor Ls x.color
  /-- the order is sorted -/
  sorted : ∀ x y : Item Ls, x.color = y.color → x.val < y.val → pos x < pos y
  /-- the tie-breaking rule for `<`: a number y of a column list precedes an equal number x of a row
  list -/
  ties_lt : cmp = Cmp.lt → ∀ (x : RowItem Ls) (y : ColItem Ls),
    (Item.ofRow x).color = (Item.ofCol y).color →
    (Item.ofRow x).val = (Item.ofCol y).val → pos (Item.ofCol y) < pos (Item.ofRow x)
  /-- the reversed tie-breaking rule for `≤`: a number x of a row list precedes an equal number y of
  a column list -/
  ties_le : cmp = Cmp.le → ∀ (x : RowItem Ls) (y : ColItem Ls),
    (Item.ofRow x).color = (Item.ofCol y).color →
    (Item.ofRow x).val = (Item.ofCol y).val → pos (Item.ofRow x) < pos (Item.ofCol y)

/-- Proof of Lemma 37: "Cut the order into blocks of s consecutive positions, and let blk(x) :=
⌊pos(x)/s⌋." -/
def blk {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ) (x : Item Ls) : ℕ :=
  o.pos x / s

/-- Proof of Lemma 37: the "pairs (color, block)": all pairs (χ(x), blk(x)), x a number of one of
the lists. -/
def blockPairs {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ) :
    Finset (Fin d × ℕ) :=
  univ.image fun x : Item Ls => (x.color, blk o s x)

/-- Proof of Lemma 37: "Let X[r,(k,β)] be the number of numbers of color k in R_r that lie in block
β". -/
def xCount {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (r : Fin n) (k : Fin d) (β : ℕ) : ℕ :=
  (univ.filter fun i : Fin (Ls.row r).length =>
    (rowItem r i).color = k ∧ blk o s (rowItem r i) = β).card

/-- Proof of Lemma 37: "let Y[(k,β),c] be the number of numbers of color k in C_c that lie in a
block after β". -/
def yCount {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (k : Fin d) (β : ℕ) (c : Fin n) : ℕ :=
  (univ.filter fun i : Fin (Ls.col c).length =>
    (colItem c i).color = k ∧ β < blk o s (colItem c i)).card

/-- Proof of Lemma 37: "there are at most 2nd/s + d ≤ D'' pairs (color, block), and we index the
columns of X and the rows of Y by the pairs, padding with zeros if needed."  `idx` is the indexing;
the statements assume that it is injective on `blockPairs`. Column `j` of `X` is the column of the
pair (k,β) with `idx (k,β) = j`, and it is zero if there is no such pair. -/
def matX {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (idx : Fin d × ℕ → Fin (D'' n d s)) :
    Matrix (Fin n) (Fin (D'' n d s)) ℤ :=
  fun r j => ∑ kβ ∈ (blockPairs o s).filter (fun kβ => idx kβ = j), (xCount o s r kβ.1 kβ.2 : ℤ)

/-- Proof of Lemma 37.  The matrix `Y`, indexed like `matX`: row `j` of `Y` is the row of the pair
(k,β) with `idx (k,β) = j`, and it is zero if there is no such pair. -/
def matY {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (idx : Fin d × ℕ → Fin (D'' n d s)) :
    Matrix (Fin (D'' n d s)) (Fin n) ℤ :=
  fun j c => ∑ kβ ∈ (blockPairs o s).filter (fun kβ => idx kβ = j), (yCount o s kβ.1 kβ.2 c : ℤ)

/-- Proof of Lemma 37, "Same block": "For every color k and block β, let I be the numbers x of row
lists in the block, each with its row". -/
def blockRowItems {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (kβ : Fin d × ℕ) : Finset (RowItem Ls) :=
  univ.filter fun x => (Item.ofRow x).color = kβ.1 ∧ blk o s (Item.ofRow x) = kβ.2

/-- Proof of Lemma 37: "and let J be the numbers y of column lists in the block, each with its
column". -/
def blockColItems {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (kβ : Fin d × ℕ) : Finset (ColItem Ls) :=
  univ.filter fun y => (Item.ofCol y).color = kβ.1 ∧ blk o s (Item.ofCol y) = kβ.2

/-- Proof of Lemma 37: "For every (x,y) ∈ I × J with pos(x) < pos(y) whose row and column form a
pair (r,c) ∈ P ... we add 1 to γ₂(r,c)."  The sum is over the pairs (color, block). -/
def sameBlockCount {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ)
    (P : Finset (Fin n × Fin n)) (r c : Fin n) : ℤ :=
  ∑ kβ ∈ blockPairs o s,
    (((blockRowItems o s kβ ×ˢ blockColItems o s kβ).filter fun xy =>
      o.pos (Item.ofRow xy.1) < o.pos (Item.ofCol xy.2) ∧ (xy.1.1, xy.2.1) ∈ P ∧ xy.1.1 = r ∧
        xy.2.1 = c).card : ℤ)

/-- Proof of Lemma 37: the number of pairs (x,y) ∈ I × J that are enumerated, over all colors and
blocks. -/
def enumeratedPairs {n d : ℕ} {cmp : Cmp} {Ls : Lists n d} (o : SortedOrder cmp Ls) (s : ℕ) : ℕ :=
  ∑ kβ ∈ blockPairs o s, (blockRowItems o s kβ).card * (blockColItems o s kβ).card

/-! #### The parameters of Corollary 38 and of the proof of Theorem 35 -/

/-- Proof of Corollary 38: "s := ⌈n^{1-1/440}/d⌉". -/
noncomputable def blockLen (n d : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 - 1 / 440 : ℝ) / d⌉₊

/-- Proof of Corollary 38: "D* := ⌈3d²n^{1/440}⌉". -/
noncomputable def Dstar (n d : ℕ) : ℕ := ⌈3 * (d : ℝ) ^ 2 * (n : ℝ) ^ (1 / 440 : ℝ)⌉₊

/-- Proof of Theorem 35: "Let d := ⌊n^{1/40}⌋". -/
noncomputable def listLen (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 40 : ℝ)⌋₊

end ComparisonCounts

/-! ### 5.4 Three conjectures of van den Brand, Nanongkai, and Saranurak -/

namespace HintedMv

/-- Section 5.4: "All three are over the Boolean semiring".  The product of two Boolean matrices. -/
def boolMul {l m r : ℕ} (M : Matrix (Fin l) (Fin m) Bool) (V : Matrix (Fin m) (Fin r) Bool) :
    Matrix (Fin l) (Fin r) Bool :=
  fun i j => decide (∃ k, M i k = true ∧ V k j = true)

/-- Proof of Corollary 40: "We compute over ℤ with 0/1 matrices".  The 0/1 integer matrix
of a Boolean matrix. -/
def toInt {l m : ℕ} (M : Matrix (Fin l) (Fin m) Bool) : Matrix (Fin l) (Fin m) ℤ :=
  fun i j => if M i j = true then 1 else 0

/-- Section 5.4, v-hinted Mv (Definition 5.1 of [vdBNS19]): "Phase 1: an n × t matrix M.  Phase 2: a
t × n matrix V. Phase 3: an index i, after which the algorithm outputs MV_{[n],i}, the product of M
and column i of V." -/
def vHintedOutput {n t : ℕ} (M : Matrix (Fin n) (Fin t) Bool) (V : Matrix (Fin t) (Fin n) Bool)
    (i : Fin n) : Fin n → Bool :=
  fun r => boolMul M V r i

/-- Section 5.4, Mv-hinted Mv (Definition 5.6 of [vdBNS19]): "Phase 1: N ∈ {0,1}^{n×n} and V ∈
{0,1}^{t×n}.  Phase 2: a vector I ∈ [n]^t of column indices.  Phase 3: an index j, after which the
algorithm outputs N_{[n],I} V_{[t],j}, where N_{[n],I} is the n × t matrix whose k-th column is
column I_k of N." -/
def MvHintedOutput {n t : ℕ} (N : Matrix (Fin n) (Fin n) Bool) (V : Matrix (Fin t) (Fin n) Bool)
    (I : Fin t → Fin n) (j : Fin n) : Fin n → Bool :=
  fun r => boolMul (N.submatrix id I) V r j

/-- Section 5.4, uMv-hinted uMv (Definition 5.11 of [vdBNS19]): "Phase 1: U ∈ {0,1}^{n×t₁}, N ∈
{0,1}^{n×n}, and V ∈ {0,1}^{t₂×n}.  Phase 2: I ∈ [n]^{t₁}.  Phase 3: J ∈ [n]^{t₂}.  Phase 4: indices
i and j, after which the algorithm outputs (U N_{I,J} V)_{i,j}, where N_{I,J} is the t₁ × t₂
submatrix of N with the rows I and the columns J." -/
def uMvHintedOutput {n t₁ t₂ : ℕ} (U : Matrix (Fin n) (Fin t₁) Bool)
    (N : Matrix (Fin n) (Fin n) Bool) (V : Matrix (Fin t₂) (Fin n) Bool) (I : Fin t₁ → Fin n)
    (J : Fin t₂ → Fin n) (i j : Fin n) : Bool :=
  boolMul (boolMul U (N.submatrix I J)) V i j

/-- Section 5.4: "Each conjecture asserts that no algorithm simultaneously beats all of its listed
bounds, for any ε > 0." v-hinted Mv (Conjecture 5.2 of [vdBNS19]): "Bounds conjectured to be
impossible to achieve simultaneously: n^{ω(1,1,τ)-ε} for Phase 2 and n^{1+τ-ε} for Phase 3."

Running times are not defined here, so the conjecture is stated relative to a parameter:
`Achieves a₂ a₃` stands for "some algorithm solves the problem with t = n^τ, with polynomial time in
Phase 1, O(n^{a₂}) time in Phase 2 and O(n^{a₃}) time in Phase 3".  `ω` stands for the number
ω(1,1,τ).  For programs of the word RAM the parameter is `AchievesVHinted τ`.  The exponents of
rectangular matrix multiplication are not defined in Lean: `ω` is an arbitrary real number here, and
the definition says something only together with a condition on it. The statement that the
conjecture fails (`Items.Corollary_40_fail`) is made for every `ω ≥ 2`.

[vdBNS19] words the bounds as lower bounds Ω(n^{x-ε}) on the time of a phase.  That wording implies
the one used here, "not O(n^{x-ε})" (apply it with ε/2), so a refutation of the conjecture in this
form refutes it as worded there.  The same holds for `Conjecture57` and `Conjecture512`. -/
def Conjecture52 (Achieves : ℝ → ℝ → Prop) (ω τ : ℝ) : Prop :=
  ∀ ε > 0, ¬ Achieves (ω - ε) (1 + τ - ε)

/-- Section 5.4, Mv-hinted Mv (Conjecture 5.7 of [vdBNS19]): "n^{ω(1,τ,1)-ε} for Phase 2 and
n^{1+τ-ε} for Phase 3." `Achieves` is as in `Conjecture52`, for the Mv-hinted Mv problem
(`AchievesMvHinted τ`); `ω` stands for ω(1,τ,1). -/
def Conjecture57 (Achieves : ℝ → ℝ → Prop) (ω τ : ℝ) : Prop :=
  ∀ ε > 0, ¬ Achieves (ω - ε) (1 + τ - ε)

/-- Section 5.4, uMv-hinted uMv (Conjecture 5.12 of [vdBNS19]): "n^{ω(1,τ₁,1)-ε} for Phase 2,
n^{ω(τ₂,τ₁,1)-ε} for Phase 3, and n^{τ₁+τ₂-ε} for Phase 4."  `Achieves a₂ a₃ a₄` stands for "some
algorithm solves the problem with t₁ = n^{τ₁} and t₂ = n^{τ₂}, with polynomial time in Phase 1 and
O(n^{a₂}), O(n^{a₃}), O(n^{a₄}) time in Phases 2, 3, 4"; `ω₂` stands for ω(1,τ₁,1) and `ω₃` for
ω(τ₂,τ₁,1).  For programs of the word RAM the parameter is `AchievesUMvHinted τ₁ τ₂`. -/
def Conjecture512 (Achieves : ℝ → ℝ → ℝ → Prop) (ω₂ ω₃ τ₁ τ₂ : ℝ) : Prop :=
  ∀ ε > 0, ¬ Achieves (ω₂ - ε) (ω₃ - ε) (τ₁ + τ₂ - ε)

end HintedMv

end ThreeSumApsp

end Sec5Definitions

/-!
## Section 5: statements

* The sentences of the form "can be solved in O(...) time" are not stated here. Those of Corollaries
  39 and 40 are stated about programs of the word RAM (`Items.Corollary_39_zero` to
  `Items.Corollary_40_fail`), and nothing else of Sections 5.3 and 5.4 is stated. Those of Theorem
  35 and of Corollary 38 are about randomized algorithms or real numbers, and the machine has
  neither random bits nor real numbers. That of Theorem 34 rests on Theorem 33, which the paper
  proves and which is not proved here, and on μ, which is defined through ω(1, μ, 1). Three lemmas
  of the library (the files that hold the proofs), `conditional_theorem_34`,
  `conditional_corollary_38` and `conditional_theorem_35`, say how each follows from the results
  that its proof uses, which are taken as hypotheses. The running time of Lemma 37 and Lemma 36 as a
  whole occur only as hypotheses of these lemmas.
  In particular the randomized reductions behind Lemma 36 are cited.
  Nothing of Theorem 33 and of its proof is stated.
* Of Lemma 36, the size O(n²/d) of the pair set of part (b) is not stated;
  `Theorem_35_three_sum_count` puts n²/d in its place. The last sentence of the lemma, on the
  operations applied to real numbers, is not stated.
* The other sentences inside proofs are lemmas of the library or are not formalized.
* The statements on blocks have n = b * d; the paper's proof treats n/d as an integer.
* "Õ(f)" is read as "O(f · (log n)^c) for some constant c".
-/

section Sec5Statements

open Finset Asymptotics Filter

namespace PaperStatements

open ThreeSumApsp

/-! ### 5.1 Directed APSP with small integer weights -/

/-- Proof of Theorem 34: "Cut the n × n^μ matrix into n^{1-μ} blocks of n^μ
consecutive rows, and the n^μ × n matrix into n^{1-μ} blocks of n^μ consecutive columns.  The
(min,+)-product then consists of n^{2-2μ} products of two n^μ × n^μ matrices, one for each pair of
blocks."  Here m = n^μ and b = n^{1-μ}, so that n = b * m. -/
def Theorem_34_blocks : Prop :=
  ∀ {b m : ℕ} (A : Matrix (Fin (b * m)) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin (b * m)) ℤ) (C : Matrix (Fin (b * m)) (Fin (b * m)) ℤ),
    IsMinPlusProduct A B C ↔
      ∀ p q : Fin b,
        IsMinPlusProduct (blockOfRows A p) (blockOfCols B q)
          (fun i j => C (finProdFinEquiv (p, i)) (finProdFinEquiv (q, j)))

/-- Proof of Theorem 34: "Their entries have absolute value Õ(n^{1-μ}) ≤ Õ(n^μ), because μ ≥ 1/2".
Stated is the inequality between the two powers, which is what `μ ≥ 1/2` gives; the logarithmic
factors are the same on both sides.  How Theorem 22 is applied to entries of this size is said at
the library's lemma `conditional_theorem_34`. -/
def Theorem_34_entries : Prop :=
  ∀ n μ : ℝ, 1 ≤ n → 1 / 2 ≤ μ → n ^ (1 - μ) ≤ n ^ μ

/-- Proof of Theorem 34: "Theorem 22 computes each of them in Õ((n^μ)^{3-ε'/3}) time, and
all of them in Õ(n^{2+μ-με'/3}) time", with ε' = 0.00175. -/
def Theorem_34_total : Prop :=
  ∀ n μ : ℝ, 0 < n →
    n ^ (2 - 2 * μ) * (n ^ μ) ^ (3 - 0.00175 / 3 : ℝ) = n ^ (2 + μ - μ * 0.00175 / 3)

/-- Proof of Theorem 34: "This is O(n^{2+μ-ε₁}) for any constant ε₁ < με'/3". -/
def Theorem_34_absorb : Prop :=
  ∀ μ ε₁ : ℝ, ε₁ < μ * 0.00175 / 3 →
  ∀ c : ℕ,
    (fun n : ℕ => (n : ℝ) ^ (2 + μ - μ * 0.00175 / 3) * Real.log n ^ c) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 + μ - ε₁))

/-! ### 5.2 3SUM, APSP, and Exact Triangle with real inputs -/

section ComparisonCounts

open ComparisonCounts

/-! #### Lemma 36(a): the parts argued in the paper -/

/-- Proof of Lemma 36(a): "For Exact Triangle, A[i,k] := w(i,k), B[k,j] := w(k,j), and
C[i,j] := -w(i,j), and there is a triangle of weight zero if and only if, in some block, some C[i,j]
is its own predecessor." The instance has n = b * d vertices per part; A is cut into b blocks of d
consecutive columns and B into the corresponding blocks of d consecutive rows.  In the notation of
Section 3.2, i, k, j run over the parts A, B, C of the instance. -/
def Lemma_36a_exact_triangle : Prop :=
  ∀ {b d : ℕ} (T : TriangleInstance ℝ (b * d)),
    T.HasZeroTriangle ↔
      ∃ (p : Fin b) (i j : Fin (b * d)),
        IsPredecessor
          (fun k : Fin d =>
            blockOfCols (fun i k => T.wAB i k) p i k + blockOfRows (fun k j => T.wBC k j) p k j)
          (-T.wAC i j) (-T.wAC i j)

/-- Proof of Lemma 36(a): "For the (min,+)-product of A and B, we take every C[i,j] smaller
than all the sums, for instance C[i,j] := min_k A[i,k] + min_k B[k,j] - 1."  `rowMin i` is min_k
A[i,k] and `colMin j` is min_k B[k,j]. -/
def Lemma_36a_min_plus_below : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (rowMin colMin : Fin n → ℝ),
  (∀ i, IsLeast (Set.range fun k => A i k) (rowMin i)) →
  (∀ j, IsLeast (Set.range fun k => B k j) (colMin j)) →
  ∀ i j k : Fin n,
    rowMin i + colMin j - 1 < A i k + B k j

/-- Proof of Lemma 36(a): "Then the successor of C[i,j] in a block is the smallest sum of
the block". `sums` are the d sums of the block and `c` is a number smaller than all of them. -/
def Lemma_36a_min_plus_successor : Prop :=
  ∀ {d : ℕ} (sums : Fin d → ℝ) (c : ℝ), (∀ k, c < sums k) →
  ∀ v : ℝ,
    IsSuccessor sums c v ↔ IsLeast (Set.range sums) v

/-- Proof of Lemma 36(a): "and the product is the entrywise minimum over the n/d blocks".
`M p` is the matrix of the smallest sums of block `p`, that is, the (min,+)-product of the p-th
blocks. -/
def Lemma_36a_min_plus_blocks : Prop :=
  ∀ {b d : ℕ} (A B C : Matrix (Fin (b * d)) (Fin (b * d)) ℝ)
    (M : Fin b → Matrix (Fin (b * d)) (Fin (b * d)) ℝ),
  (∀ p, IsMinPlusProduct (blockOfCols A p) (blockOfRows B p) (M p)) →
    (IsMinPlusProduct A B C ↔ ∀ i j, IsLeast (Set.range fun p => M p i j) (C i j))

/-! Proof of Lemma 36(a): "APSP with real weights and no negative cycles can be computed by
successive squaring of the weight matrix, performing ⌈log₂ n⌉ such products." This is
`Theorem_21b_repeated_squaring` (Theorem 21(b)), which is stated for weights in any linearly ordered
commutative group, in particular for real weights. -/

/-- Proof of Lemma 36(a): "By Fredman's trick, A'[i,k'] + B'[k',j] < A'[i,k] + B'[k,j] if
and only if A'[i,k'] - A'[i,k] < B'[k,j] - B'[k',j] ...  Thus the count of a pair (i,j) ∈ P_k is the
comparison count γ(i,j) of these lists with P := P_k."  Also with ≤. -/
def Lemma_36a_count : Prop :=
  ∀ {n d : ℕ} (cmp : Cmp) (A' : Matrix (Fin n) (Fin d) ℝ) (B' : Matrix (Fin d) (Fin n) ℝ)
    (pivot : Fin n → Fin n → Fin d) (S : Finset (Fin d)) (k : Fin d) (i j : Fin n),
  (i, j) ∈ pairs41 pivot k →
    count41 cmp A' B' pivot S i j = comparisonCount cmp (lists41 A' B' S k) i j

/-- Lemma 36(a): the comparison counts of a counting call have "n row lists and n column
lists of at most d numbers". -/
def Lemma_36a_valid : Prop :=
  ∀ {n d : ℕ} (A' : Matrix (Fin n) (Fin d) ℝ) (B' : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin d)) (k : Fin d), (lists41 A' B' S k).Valid

/-- Lemma 36(a): "with at most one number of each color in a list". -/
def Lemma_36a_colors : Prop :=
  ∀ {n d : ℕ} (A' : Matrix (Fin n) (Fin d) ℝ) (B' : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin d)) (k : Fin d),
    (∀ i, (((lists41 A' B' S k).row i).map Prod.snd).Nodup) ∧
      (∀ j, (((lists41 A' B' S k).col j).map Prod.snd).Nodup)

/-- Lemma 36(a): "with pair sets P_1, …, P_d satisfying ∑_k |P_k| = n²". -/
def Lemma_36a_pairs : Prop :=
  ∀ {n d : ℕ} (pivot : Fin n → Fin n → Fin d),
    ∑ k : Fin d, (pairs41 pivot k).card = n ^ 2

/-- Lemma 36(a): "forming its lists costs O(nd²) subtractions" (the proof of Lemma 36: "O(nd)
subtractions for each k").  Every number in a list is formed by one subtraction, so the number of
subtractions is the total length of the lists. -/
def Lemma_36a_subtractions : Prop :=
  ∀ {n d : ℕ} (A' : Matrix (Fin n) (Fin d) ℝ)
    (B' : Matrix (Fin d) (Fin n) ℝ) (S : Finset (Fin d)),
    (∀ k,
        ∑ i, ((lists41 A' B' S k).row i).length + ∑ j, ((lists41 A' B' S k).col j).length
          ≤ 2 * n * d) ∧
      ∑ k : Fin d,
          (∑ i, ((lists41 A' B' S k).row i).length + ∑ j, ((lists41 A' B' S k).col j).length)
        ≤ 2 * n * d ^ 2

/-! #### Lemma 36(b): the parts argued in the paper -/

/-- Proof of Lemma 36(b): "By Fredman's trick, the condition is A_i[k'] - A_i[k] < B_j[ℓ] -
B_j[ℓ'].  So a call is one comparison count: the rows are the n pairs (i,k) and the columns are the
n pairs (j,ℓ) ... and P := Q."  Also with ≤, and with k' and ℓ' restricted to subsets K' and L' of
[d]. -/
def Lemma_36b_count : Prop :=
  ∀ {b d : ℕ} (cmp : Cmp) (A B : Fin b → Fin d → ℝ) (K' L' : Finset (Fin d))
    (χ₀ : Fin d) (i j : Fin b) (k l : Fin d),
    count45 cmp A B K' L' i j k l =
      comparisonCount cmp (lists45 A B K' L' χ₀)
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))

/-- Lemma 36(b): the comparison counts have "n row lists and n column lists of at most d numbers,
all of the same color"; the proof of Lemma 36: "A restriction of k' or of ℓ' deletes numbers from
the lists." -/
def Lemma_36b_lists : Prop :=
  ∀ {b d : ℕ} (A B : Fin b → Fin d → ℝ) (K' L' : Finset (Fin d)) (χ₀ : Fin d),
    (lists45 A B K' L' χ₀).Valid ∧
      (∀ r, ((lists45 A B K' L' χ₀).row r).length = K'.card) ∧
      (∀ c, ((lists45 A B K' L' χ₀).col c).length = L'.card) ∧
      (∀ r, ∀ x ∈ (lists45 A B K' L' χ₀).row r, x.2 = χ₀) ∧
      (∀ c, ∀ y ∈ (lists45 A B K' L' χ₀).col c, y.2 = χ₀)

/-- Lemma 36(b): "forming the lists of a comparison count costs O(nd) subtractions", with
n = b * d. -/
def Lemma_36b_subtractions : Prop :=
  ∀ {b d : ℕ} (A B : Fin b → Fin d → ℝ) (K' L' : Finset (Fin d))
    (χ₀ : Fin d),
    ∑ r, ((lists45 A B K' L' χ₀).row r).length + ∑ c, ((lists45 A B K' L' χ₀).col c).length
      ≤ 2 * (b * d) * d

/-! #### Lemma 37

The lemma says "we can build matrices X [...] and Y [...] and compute integers γ₂(r,c), (r,c) ∈ P,
with" γ(r,c) = (XY)[r,c] + γ₂(r,c). Read as a bare existence statement this would be trivial (take
X = Y = 0), so the statements below are about the matrices and the integers that the proof
constructs: `matX`, `matY`, `sameBlockCount`, for an arbitrary outcome `o` of the sort and an
arbitrary indexing `idx` of the pairs (color, block). The running time of the lemma is a hypothesis
of the library's lemma `conditional_corollary_38`. -/

/-- Proof of Lemma 37: the sort can be carried out, that is, an order as described
exists. -/
def Lemma_37_order_exists : Prop :=
  ∀ {n d : ℕ} (cmp : Cmp) (Ls : Lists n d),
    Nonempty (SortedOrder cmp Ls)

/-- Proof of Lemma 37: "and we index the columns of X and the rows of Y by the pairs": an indexing
exists. -/
def Lemma_37_index_exists : Prop :=
  ∀ {n d : ℕ} {cmp : Cmp} {Ls : Lists n d}, Ls.Valid →
  ∀ (o : SortedOrder cmp Ls) (s : ℕ), 1 ≤ s →
    ∃ idx : Fin d × ℕ → Fin (D'' n d s), Set.InjOn idx (blockPairs o s)

/-- **Lemma 37** (after Matoušek), the part that is not a running time.  "Let s ≥ 1 be an
integer and D'' := ⌈2nd/s⌉ + d.  Given row lists R_r and column lists C_c as above and a set P ⊆
[n]², we can build matrices X ∈ {0,…,d}^{n×D''} and Y ∈ {0,…,d}^{D''×n} and compute integers
γ₂(r,c), (r,c) ∈ P, with γ(r,c) = (XY)[r,c] + γ₂(r,c) for every (r,c) ∈ P ...  The same holds with ≤
in place of < in the definition of γ." The matrices and the integers γ₂ depend on the real numbers
only through the positions `o.pos`, in accordance with "The only operations on real numbers are the
comparisons made when sorting the numbers of each color." -/
def Lemma_37 : Prop :=
  ∀ {n d : ℕ} (cmp : Cmp) (Ls : Lists n d), Ls.Valid →
  ∀ s : ℕ, 1 ≤ s →
  ∀ (P : Finset (Fin n × Fin n)) (o : SortedOrder cmp Ls) (idx : Fin d × ℕ → Fin (D'' n d s)),
  Set.InjOn idx (blockPairs o s) →
    (∀ r j, 0 ≤ matX o s idx r j ∧ matX o s idx r j ≤ d) ∧
      (∀ j c, 0 ≤ matY o s idx j c ∧ matY o s idx j c ≤ d) ∧
      ∀ r c, (r, c) ∈ P →
        (comparisonCount cmp Ls r c : ℤ) =
          (matX o s idx * matY o s idx) r c + sameBlockCount o s P r c

/-- Proof of Lemma 37: "Since |I||J| ≤ s²/4 and there are at most 2nd/s + d blocks, we
enumerate at most (2nd/s + d)s²/4 ≤ nds + ds² pairs (x,y)". -/
def Lemma_37_enumerated : Prop :=
  ∀ {n d : ℕ} {cmp : Cmp} {Ls : Lists n d}, Ls.Valid →
  ∀ (o : SortedOrder cmp Ls) (s : ℕ), 1 ≤ s →
    (∀ kβ, ((blockRowItems o s kβ).card * (blockColItems o s kβ).card : ℚ) ≤ (s : ℚ) ^ 2 / 4) ∧
      (enumeratedPairs o s : ℚ) ≤ ((2 * n * d : ℚ) / s + d) * (s : ℚ) ^ 2 / 4 ∧
      ((2 * n * d : ℚ) / s + d) * (s : ℚ) ^ 2 / 4 ≤ (n * d * s + d * s ^ 2 : ℚ)

/-! #### Corollary 38: correctness and parameter arithmetic -/

/-- Proof of Corollary 38: "Corollary 26 ... computes (XY)[r,c] for all (r,c) ∈ P
deterministically in O(|P|(D*)^{0.437} + n²/(D*)^{0.063}) time" and "the time of Lemma 37 itself is
O(nD* + (|P| + nds + ds²) log n) = O(|P| n^{0.0229} + n^{2-1/440} log n)"; together these are at
most a constant times the bound |P| n^{0.0229} + n²/d^{0.126} + n^{2-1/440} log n of the corollary.
`p` is |P|.  The hypothesis 1 ≤ d is the standing assumption of Section 5.2: "Throughout, d ∈ [n] is
a parameter".

NOTE. The time of Lemma 37 is taken as in the library's `Claim.Lemma_37`, so that this is the
arithmetic of `conditional_corollary_38`: it has `log n + 1` in place of `log n`, which makes the
statement stronger. -/
def Corollary_38_bound : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), ∀ n d p : ℕ, n₀ ≤ n → 1 ≤ d → (d : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) →
    ((p : ℝ) * (Dstar n d : ℝ) ^ (0.437 : ℝ) + (n : ℝ) ^ 2 / (Dstar n d : ℝ) ^ (0.063 : ℝ)) +
        ((n : ℝ) * Dstar n d +
          ((n : ℝ) * d * blockLen n d + (d : ℝ) * (blockLen n d : ℝ) ^ 2 + (p : ℝ)) *
            (Real.log n + 1))
      ≤ K * ((p : ℝ) * (n : ℝ) ^ (0.0229 : ℝ) + (n : ℝ) ^ 2 / (d : ℝ) ^ (0.126 : ℝ) +
        (n : ℝ) ^ (2 - 1 / 440 : ℝ) * Real.log n)

/-- Corollary 38, the part that is not a running time: the counts γ(r,c), (r,c) ∈ P, "with < or with
≤", are the wanted entries of a product with inner dimension D*, which satisfies the hypotheses of
Corollary 26 with N = n (second to fourth conjunct: (D*)^18 ≤ n, and entries of absolute value at
most n), plus the integers γ₂(r,c) of Lemma 37. The first conjunct, D'' ≤ D* (proof of Corollary 38:
"D'' ≤ 2d²n^{1/440} + d + 1 ≤ 3d²n^{1/440}"), says that "pad the product to the inner dimension D*"
only adds zero columns and zero rows: `padInnerCols` and `padInnerRows` would cut off a larger
matrix. `n₀` is the "suitable constant" of the corollary.  The hypothesis 1 ≤ d is the standing
assumption of Section 5.2: "Throughout, d ∈ [n] is a parameter". -/
def Corollary_38_correct : Prop :=
  ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → 1 ≤ d → (d : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) →
    ∀ (cmp : Cmp) (Ls : Lists n d), Ls.Valid →
    ∀ (P : Finset (Fin n × Fin n)) (o : SortedOrder cmp Ls)
      (idx : Fin d × ℕ → Fin (D'' n d (blockLen n d))),
    Set.InjOn idx (blockPairs o (blockLen n d)) →
      D'' n d (blockLen n d) ≤ Dstar n d ∧
      (Dstar n d) ^ 18 ≤ n ∧
      (∀ r j, |(padInnerCols (Dstar n d) (matX o (blockLen n d) idx)) r j| ≤ n) ∧
      (∀ j c, |(padInnerRows (Dstar n d) (matY o (blockLen n d) idx)) j c| ≤ n) ∧
      ∀ r c, (r, c) ∈ P →
        (comparisonCount cmp Ls r c : ℤ) =
          ((padInnerCols (Dstar n d) (matX o (blockLen n d) idx)) *
            (padInnerRows (Dstar n d) (matY o (blockLen n d) idx))) r c
          + sameBlockCount o (blockLen n d) P r c

/-! #### Proof of Theorem 35: the arithmetic, with d := ⌊n^{1/40}⌋ -/

/-- Proof of Theorem 35: "Let d := ⌊n^{1/40}⌋, apply Lemma 36 with this d, and answer every
comparison count by Corollary 38." This d satisfies the hypotheses 1 ≤ d ≤ n of Lemma 36 and d ≤
n^{1/40} of Corollary 38. -/
def Theorem_35_d : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    1 ≤ listLen n ∧ listLen n ≤ n ∧ (listLen n : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ)

/-- Proof of Theorem 35: "the d comparison counts of a counting call cost ∑_{k ∈ [d]} O(|P_k|
n^{0.0229} + n²/d^{0.126} + n^{2-1/440} log n) = O(n^{2.0229} log n), since ∑_k |P_k| = n²". `p k`
is |P_k|. -/
def Theorem_35_counting_call : Prop :=
  ∃ (K : ℝ) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∀ p : Fin (listLen n) → ℕ, ∑ k, p k = n ^ 2 →
    ∑ k, ((p k : ℝ) * (n : ℝ) ^ (0.0229 : ℝ) + (n : ℝ) ^ 2 / (listLen n : ℝ) ^ (0.126 : ℝ)
        + (n : ℝ) ^ (2 - 1 / 440 : ℝ) * Real.log n)
      ≤ K * ((n : ℝ) ^ (2.0229 : ℝ) * Real.log n)

/-- Proof of Theorem 35: "forming the lists costs O(nd²) = O(n^{1.05})". -/
def Theorem_35_forming_lists : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * (listLen n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1.05 : ℝ)

/-- Proof of Theorem 35: "So the Õ(n/d) counting calls of Lemma 36(a) cost Õ((n/d) n^{2.0229}) =
Õ(n^{3-1/40+0.0229}) ≤ O(n^{2.998})". -/
def Theorem_35_min_plus_total : Prop :=
  ∀ (c : ℕ),
    ((fun n : ℕ => (n : ℝ) / listLen n * (n : ℝ) ^ (2.0229 : ℝ) * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 - 1 / 40 + 0.0229 : ℝ) * Real.log n ^ c)) ∧
      ((fun n : ℕ => (n : ℝ) ^ (3 - 1 / 40 + 0.0229 : ℝ) * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2.998 : ℝ)))

/-- Proof of Theorem 35: "and its additional time is Õ(n³/d) = Õ(n^{2.975})" (which is
O(n^{2.998})). -/
def Theorem_35_further_time : Prop :=
  ∀ (c : ℕ),
    ((fun n : ℕ => (n : ℝ) ^ 3 / listLen n * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2.975 : ℝ) * Real.log n ^ c)) ∧
      ((fun n : ℕ => (n : ℝ) ^ (2.975 : ℝ) * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2.998 : ℝ)))

/-- Proof of Theorem 35, 3SUM: "a comparison count of Lemma 36(b) costs O((n²/d) n^{0.0229} +
n²/d^{0.126} + n^{2-1/440} log n) = O(n^{2-1/40+0.0229} log n) = O(n^{1.9979} log n)". -/
def Theorem_35_three_sum_count : Prop :=
  ((fun n : ℕ => (n : ℝ) ^ 2 / listLen n * (n : ℝ) ^ (0.0229 : ℝ) +
        (n : ℝ) ^ 2 / (listLen n : ℝ) ^ (0.126 : ℝ) + (n : ℝ) ^ (2 - 1 / 440 : ℝ) * Real.log n)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (2 - 1 / 40 + 0.0229 : ℝ) * Real.log n)) ∧
    (2 - 1 / 40 + 0.0229 : ℝ) = 1.9979

/-- Proof of Theorem 35, 3SUM: "so 3SUM can also be solved in Õ(n^{1.9979}) ≤ O(n^{1.998}) expected
time"; the further time Õ(n²/d) of Lemma 36(b) is within the same bound. -/
def Theorem_35_three_sum_total : Prop :=
  ∀ (c : ℕ),
    ((fun n : ℕ => (n : ℝ) ^ (1.9979 : ℝ) * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1.998 : ℝ))) ∧
      ((fun n : ℕ => (n : ℝ) ^ 2 / listLen n * Real.log n ^ c) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1.998 : ℝ)))

/-- Proof of Theorem 35, "Las Vegas, and high probability": "we stop a run that exceeds twice the
bound on its expected time".  By Markov's inequality such a run is stopped with probability at most
1/2.  `T` is the running time of a run and `B` the bound on its expectation. -/
def Theorem_35_one_run : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Pr] (T : Ω → ℝ),
  MeasureTheory.Integrable T Pr → (∀ ω, 0 ≤ T ω) →
  ∀ B : ℝ, 0 < B → (∫ ω, T ω ∂Pr ≤ B) →
    Pr {ω | 2 * B < T ω} ≤ 1 / 2

/-- Proof of Theorem 35: "and start again, and c log₂ n runs all fail with probability at most
n^{-c}".  `T i` is the running time of the i-th run; the runs are independent, and there are m ≥ c
log₂ n of them. (The m runs take 2Bm time in all, a factor O(log n) more than B; the bounds of
Theorem 35 still hold because `theorem_35_min_plus_total` and `theorem_35_three_sum_total` hold for
every power of the logarithm.) -/
def Theorem_35_restarts : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Pr] (m : ℕ) (T : Fin m → Ω → ℝ),
  ProbabilityTheory.iIndepFun T Pr →
  ∀ B : ℝ, (∀ i, Pr {ω | 2 * B < T i ω} ≤ 1 / 2) →
  ∀ n : ℕ, 2 ≤ n →
  ∀ c : ℝ, c * Real.logb 2 n ≤ m →
    Pr {ω | ∀ i, 2 * B < T i ω} ≤ ENNReal.ofReal ((n : ℝ) ^ (-c))

end ComparisonCounts

end PaperStatements

end Sec5Statements

/-!
## The word RAM: problems

First comes what it means that a program of the machine of `EndStatement.lean` solves a problem
within a time bound.  Then come the problems: which number lies in which cell at the start, and
what a right answer is.  No sentence of the paper is stated here; the sentences are the item
statements `Items.Theorem_5`, …, in the terms that are defined here.

**What a reader of the statements about programs can skip.**  Of the definitions of Sections 2 to 5
the statements `wordRam_theorem_5`, … use only these 28:
* Section 2: `N0`, `K`, `alpha`;
* Section 3: `LopInstance`, `LopInstance.commonNeighbors`, `LopInstance.InTriangle`,
  `LopInstance.numTriangles`, `LopInstance.ofMatrices`, `GraphHasZeroTriangle`;
* Section 4: `rho`, `cost8`, `costQuery`, `cost9`, `entropy`, `rhoC`, `gammaOf`, `qOf`, `lnΛ`, `Rc`,
  `epsStar`;
* Section 5, namespace `HintedMv`: `boolMul`, `toInt`, `vHintedOutput`, `MvHintedOutput`,
  `uMvHintedOutput`, `Conjecture52`, `Conjecture57`, `Conjecture512`.

NOTE.  Eight notions are defined twice: in `EndStatement.lean`, and with Mathlib for the statements
on the reductions and about programs.  For each of them a statement, named in brackets, says that
the two definitions agree (a further form of `O(n^a)`, the bound `Within` on the steps of a phase,
is not compared):
* "a program solves a problem": there `Problem`, `Problem.SolvedBy` and the word sizes of
  `Problem.SolvedInTime`, for one size `n`; here `Problem`, `Admissible`, `output` and `Solves`, for
  several sizes (`Agreement_solves`);
* `O(n^r)`: there `BigO`, for a rational exponent and from `n = 2` on; in Section 3 `IsBigOPow`, for
  a real exponent and all large `n` (`Agreement_bigO`, for `r ≥ 0`);
* "solved in time": there `Problem.SolvedInTime` and `BigO`, with a rational exponent and a bound
  `T(n)` that is `O(n^r)` from `n = 2` on; here `SolvesWithin`, `SolvedInTimeAt` and `SolvedInTime`,
  with a real exponent and the bound `C (n^a (log n)^e + 1)` at every size
  (`Agreement_solvedInTime`, for a rational exponent `r ≥ 0` and `e = 0`); both are stated through
  `Problem.SolvedBy`;
* Exact Triangle: `EndStatement.ExactTriangle` and `TriangleInstance.HasZeroTriangle`
  (`Agreement_exactTriangle`);
* the (min,+)-product: `EndStatement.MinPlusProduct` and `IsMinPlusProduct`
  (`Agreement_minPlusProduct`);
* APSP: `EndStatement.Path` and `EndStatement.APSP`, where a missing edge is `none`, and
  `walkWeight`, `NoNegativeCycle` and `IsDistanceMatrix`, where it is `⊤`
  (`Agreement_apsp_noNegativeCycle`, `Agreement_apsp_output`);
* a matrix written row by row: `EndStatement.rowByRow` and `rowMajor` (`Agreement_rowByRow`);
* the weight of a `k`-clique: the sum in `EndStatement.ZeroWeightKClique` and `cliqueWeight`
  (`Agreement_cliqueWeight`).

**The machine** is defined in `EndStatement.lean` and nowhere else: `Instr`, `exec` and
`loadWords`.  The paper works "in the standard word RAM model with O(log N)-bit words", and so
counts "operations on O(log N)-bit integers" (Section 2).  There is no division, no shift, no
bitwise operation and no constant but 1: in its instructions the machine is weaker than the standard
word RAM.

NOTE.  On four points the machine is generous; none of them changes an exponent:
* Every cell outside the input, with a positive or a negative name, holds 0 at the start, and
  `Solves`, `SolvesWithin` and `RunsPhases` charge no space, so a table that is addressed directly
  by a number costs nothing to set up (on a machine without this, lazy initialisation costs a
  constant factor).
* The finitely many cells that a program names in its text need not be addressable by a word.
* The slope `b` of the word size is chosen after the exponent `κ` of the magnitude of the numbers.
* The inputs of phases and the queries arrive at no cost. -/

section WordRamProblems

namespace ThreeSumApsp.WordRam

open EndStatement (Instr exec loadWords)

/-! ### What it means to solve a problem

**The order of the choices.**  In every statement the order is: the constants of the problem (the
exponent `κ` of the magnitude of the numbers, the `k` of `k`-Clique); then the program, the slope
`b` of the word size and the constant `C` of the time bound; then the instance; then the word size,
any number of bits that is admissible for the slope.  So the program cannot depend on the instance
or on its size, and it cannot rely on long words. -/

/-! #### The word size and the output cells -/

/-- The word size `W` is admissible against the slope `b` for an input with the parameters `params`
(its sizes): `W` is at least `b · (⌊log₂ p₁⌋ + ⌊log₂ p₂⌋ + … + 1)`.  If every parameter is at most a
fixed power of the size `n`, the smallest admissible word size is a constant times `log n`: "O(log
n)-bit words".  A statement fixes only the slope `b`, together with the program, and the program has
to work, within the same bound on the number of steps, at every admissible word size. -/
def Admissible (b : Nat) (params : List Nat) (W : Nat) : Prop :=
  b * ((params.map Nat.log2).sum + 1) ≤ W

/-- The output of a function problem: the cells right after the input, read as signed words.
`output c len i` is the number in the `i`-th cell of the memory `c` after an input of `len`
cells. -/
def output {W : Nat} (c : Int → BitVec W) (len : Nat) (i : Nat) : Int :=
  (c ((len : Int) + (i : Int))).toInt

/-! #### Problems, and solving a problem within a time bound -/

/-- A computational problem on the word RAM. -/
structure Problem where
  /-- The instances. -/
  Inst : Type
  /-- The parameters of an instance on which the word size depends: its sizes. -/
  params : Inst → List ℕ
  /-- The input: the numbers written into the cells 0, 1, 2, … -/
  input : Inst → List ℤ
  /-- `IsAnswer x verdict out`: the verdict, and the numbers `out 0, out 1, …` in the cells right
  after the input, are a correct answer to the instance `x`. -/
  IsAnswer : Inst → Bool → (ℕ → ℤ) → Prop

/-- **Solving a problem within a time bound.**  The program `P` with slope `b` solves the problem on
the instances in `dom` within time `T`: on every such instance `x` and at every admissible word size
`bits`, the run from the first instruction on the starting memory (input in the cells 0, 1, 2, …,
zeros elsewhere) gives a verdict after at most `T x` steps, and the verdict and the output are a
correct answer. -/
def Solves (prob : Problem) (P : List Instr) (b : ℕ) (dom : prob.Inst → Prop) (T : prob.Inst → ℝ) :
    Prop :=
  ∀ x : prob.Inst, dom x → ∀ bits : ℕ, Admissible b (prob.params x) bits →
    ∃ (t : ℕ) (verdict : Bool) (c : ℤ → BitVec bits), (t : ℝ) ≤ T x ∧
      exec P t 0 (loadWords bits (prob.input x)) = some (verdict, c) ∧
      prob.IsAnswer x verdict (output c (prob.input x).length)

/-! #### Time bounds in one size `n`, for the problems of `EndStatement.lean` -/

/-- The program `P` with slope `b` solves the problem `Q` within `T(n)` steps when all numbers are
integers of absolute value at most `n^κ`.  This is what `EndStatement.Problem.SolvedInTime` asks of
the runs of `P`, for a real bound `T`: on every such instance, of any size `n`, and at every word
size of at least `b (⌊log₂ n⌋ + 1)` bits, `P` halts within `T(n)` steps with the right verdict and
output (`EndStatement.Problem.SolvedBy`).

NOTE.  As in `EndStatement.Problem.SolvedInTime`, the bound speaks of every number of the input
list.  Where the input contains an adjacency matrix, its entries 1 count too; `n^κ` is at least 1 as
soon as there is a vertex. -/
def SolvesWithin (Q : EndStatement.Problem) (κ : ℕ) (P : List Instr) (b : ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) → ∀ W ≥ b * (Nat.log2 n + 1),
    ∃ t : ℕ, (t : ℝ) ≤ T n ∧ Q.SolvedBy x P W t

/-- The problem `Q`, a value of `EndStatement.Problem`, is solved by a deterministic algorithm in
`O(n^a (log n)^e)` time when all numbers are integers of absolute value at most `n^κ`: there are a
program, a slope and a constant `C` such that the program solves `Q` within `C (n^a (log n)^e + 1)`
steps.  (For `a ≥ 0` the `+ 1` matters only at `n ≤ 1`, where `n^a (log n)^e` may be 0.) -/
def SolvedInTimeAt (Q : EndStatement.Problem) (κ : ℕ) (a : ℝ) (e : ℕ) : Prop :=
  ∃ (P : List Instr) (b : ℕ) (C : ℝ),
    SolvesWithin Q κ P b fun n => C * ((n : ℝ) ^ a * Real.log n ^ e + 1)

/-- The same for every constant `κ`: "all numbers in the input are integers of absolute value
n^{O(1)}" (Theorem 2).  The program, the slope and the constant may depend on `κ`.

NOTE.  `κ` is the paper's ν.  Where the paper has ν ≥ 1 (Theorem 19, Corollary 39), `κ = 0` is
included here. -/
def SolvedInTime (Q : EndStatement.Problem) (a : ℝ) (e : ℕ) : Prop :=
  ∀ κ : ℕ, SolvedInTimeAt Q κ a e

/-- The same in `O(n^a (log n)^{O(1)})` time, which Theorem 22 writes Õ(n^a).

NOTE.  The exponent of the logarithm may depend on `κ` too: this is the weaker reading of the
Õ of Theorem 22. -/
def SolvedInPolylogTime (Q : EndStatement.Problem) (a : ℝ) : Prop :=
  ∀ κ : ℕ, ∃ e : ℕ, SolvedInTimeAt Q κ a e

/-- The problem `Q` is solved by a deterministic algorithm in `n^{a+o(1)}` time when all numbers are
integers of absolute value at most `n^κ`, for every constant `κ`: as `SolvedInTime`, with the bound
`C (n^{a+o(n)} + 1)` for a function `o` that tends to 0.  The program, the slope, the constant and
the function may depend on `κ`.  (The constant is needed at `n ≤ 1`, where `n^{a+o(n)}` is 0 or 1;
the `+ 1` keeps the form of `SolvedInTimeAt`.  For `a < 0` the bound means `O(1)`.) -/
def SolvedInLittleOTime (Q : EndStatement.Problem) (a : ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ) (o : ℕ → ℝ), Filter.Tendsto o Filter.atTop (nhds 0) ∧
    SolvesWithin Q κ P b fun n => C * ((n : ℝ) ^ (a + o n) + 1)

/-! #### A query program that serves one query after the other -/

/-- The memory on which a query starts: the memory `c`, left behind by the preprocessing or by the
previous query, with the row `I` and the column `J` written into the two query cells `qI` and
`qJ`. -/
def withQuery {bits : ℕ} (c : ℤ → BitVec bits) (qI qJ : ℤ) (I J : ℕ) : ℤ → BitVec bits :=
  fun a => if a = qI then BitVec.ofInt bits I else if a = qJ then BitVec.ofInt bits J else c a

/-- The query program `Q` serves the queries of the list one after the other, starting from the
memory `c`: each run starts at the first instruction, accepts within `tq` steps and leaves the right
entry in the cell `qOut`; the next query starts from the memory that this run leaves. -/
def Serves {bits : ℕ} (Q : List Instr) (qI qJ qOut : ℤ) (tq : ℕ) (entry : ℕ → ℕ → ℤ) :
    (ℤ → BitVec bits) → List (ℕ × ℕ) → Prop
  | _, [] => True
  | c, q :: rest =>
    ∃ c' : ℤ → BitVec bits, exec Q tq 0 (withQuery c qI qJ q.1 q.2) = some (true, c') ∧
      (c' qOut).toInt = entry q.1 q.2 ∧ Serves Q qI qJ qOut tq entry c' rest

/-! #### Programs that receive their input in phases

A problem in phases has one program for each phase.  The inputs of the phases are laid
out one after the other in the cells 0, 1, 2, …, but the input of a phase is written into its cells
only when the phase starts.  Each program starts at its first instruction on the memory that the
previous phase has left; the first one starts on a memory of zeros.  So a phase cannot see the input
of a later phase, and nothing is reset between phases.  The output is read from the cells after the
last input.  Receiving an input takes no steps, and the inputs of earlier phases stay in memory
unless a program overwrites them.  What an earlier phase has left in the cells of a later input is
lost; the earlier phase knows which cells these are, since all sizes are given in Phase 1.  (In the
running times of Corollary 40 the bound of a phase is at least the length of its input, if the
exponent `γ` of `Items.Corollary_40_general_times` is at most 1; so they do not depend on inputs
being free.) -/

/-- The memory on which a phase starts: the memory `c` with the list `ws` written into the cells
`off, off + 1, …`. -/
def withInput {bits : ℕ} (c : ℤ → BitVec bits) (off : ℕ) (ws : List ℤ) : ℤ → BitVec bits :=
  fun a =>
    if (off : ℤ) ≤ a ∧ a < (off : ℤ) + (ws.length : ℤ) then
      BitVec.ofInt bits (ws.getD (a - (off : ℤ)).toNat 0)
    else c a

/-- The phases of the list, each given by its program, its input and a number of steps, run one
after the other from the memory `c`: every phase starts at its first instruction and accepts within
its number of steps, the inputs are written one after the other from the cell `off` on, and the last
memory, with the address of the first cell after the last input, satisfies `good`.
-/
def RunsPhases {bits : ℕ} (good : (ℤ → BitVec bits) → ℕ → Prop) :
    (ℤ → BitVec bits) → ℕ → List (List Instr × List ℤ × ℕ) → Prop
  | c, off, [] => good c off
  | c, off, (P, ws, s) :: rest =>
    ∃ c' : ℤ → BitVec bits, exec P s 0 (withInput c off ws) = some (true, c') ∧
      RunsPhases good c' (off + ws.length) rest

/-- A number `s` of steps is `O(n^a)` with the constant `C`: `s ≤ C (n^a + 1)`.  For `n ≥ 1` and
`a ≥ 0` the `+ 1` only changes the constant; for `a < 0` the bound means `O(1)`. -/
def Within (s : ℕ) (C : ℝ) (n : ℕ) (a : ℝ) : Prop := (s : ℝ) ≤ C * ((n : ℝ) ^ a + 1)

/-! ### The problems of the paper, their inputs and their answers

**Layout.**  Matrices are written row by row, one number per cell, as signed words.  Booleans are
written as 0 and 1, and indices and vertices count from 0.  The first cells hold the sizes.  The
bound on the absolute values of the numbers is not written into memory.  For the matrix problems it
is a number `U` that is part of the instance as a mathematical object (`ThinPair`); for the problems
in the form of `EndStatement.Problem` it is a hypothesis of `SolvesWithin`.  In the statements it is
a fixed power of the size, with an exponent that is fixed before the program (and 1 for the 0/1
matrices of the lopsided triangle problems).  A program for a problem with an output has to accept,
and to leave the output in the cells right after the input. -/

/-! #### How matrices and Booleans are written -/

/-- A matrix written row by row. -/
def rowMajor {n m : ℕ} (A : Fin n → Fin m → ℤ) : List ℤ :=
  (List.finRange n).flatMap fun i => (List.finRange m).map fun j => A i j

/-- A Boolean as a number. -/
def bit (p : Bool) : ℤ := if p then 1 else 0

/-! #### The wanted entries of a thin matrix product (Theorems 1, 5, 25 and 30, Corollaries 26 and
32) -/

/-- Two matrices `X ∈ ℤ^{N×D}` and `Y ∈ ℤ^{D×N}` with entries of absolute value at most `U`. -/
structure ThinPair where
  /-- The long side. -/
  N : ℕ
  /-- The short side. -/
  D : ℕ
  /-- The bound on the absolute values of the entries. -/
  U : ℕ
  /-- The first matrix. -/
  X : Matrix (Fin N) (Fin D) ℤ
  /-- The second matrix. -/
  Y : Matrix (Fin D) (Fin N) ℤ
  /-- The entries of `X` are bounded. -/
  boundX : ∀ i j, |X i j| ≤ (U : ℤ)
  /-- The entries of `Y` are bounded. -/
  boundY : ∀ i j, |Y i j| ≤ (U : ℤ)

/-- Theorem 5: two such matrices and "a set W of [...] positions of an N × N matrix".

NOTE.  The paper does not say how a set is given.  Here it is a list without repetitions, in any
order. -/
structure ThinInstance extends ThinPair where
  /-- The wanted positions. -/
  W : List (Fin N × Fin N)
  /-- No position is listed twice. -/
  nodup : W.Nodup

/-- The input of the matrix problems: `N`, `D`, `|W|`, then further parameters `extra` (none, except
in Theorem 30), then `X`, then `Y`, then the rows `I` of the wanted positions, then their columns
`J`. -/
def ThinInstance.input (x : ThinInstance) (extra : List ℤ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ), (x.W.length : ℤ)] ++ extra ++ rowMajor x.X ++ rowMajor x.Y ++
    x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map (fun q => (q.2.val : ℤ))

/-- **The wanted entries of a thin matrix product** (Theorem 5): accept, and leave `(XY)[I,J]` for
the `i`-th wanted position `(I,J)` in the `i`-th output cell. -/
def thinProduct (extra : List ℤ) : Problem where
  Inst := ThinInstance
  params x := [x.N, x.D]
  input x := x.input extra
  IsAnswer x verdict out :=
    verdict = true ∧ ∀ (i : ℕ) (h : i < x.W.length), out i = (x.X * x.Y) x.W[i].1 x.W[i].2

/-! #### The two-stage data structure for a thin matrix product (Section 4) -/

/-- The input of the preprocessing: `N`, `D`, further parameters `extra` (none, except in
Theorem 30), then `X`, then `Y`.  The list `extra` is fixed before the instance. -/
def ThinPair.input (x : ThinPair) (extra : List ℤ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ)] ++ extra ++ rowMajor x.X ++ rowMajor x.Y

/-- **A data structure for the entries of a thin matrix product** (Theorem 30, Corollary 26): "After
preprocessing X and Y [...], the data structure answers a query for any single entry of XY, not
known in advance" (Section 4).

`P` is the preprocessing program, `Q` the query program, `qI`, `qJ`, `qOut` the three cells through
which queries are put and answered; all of them, and the slope `b`, are fixed before the instance.
On every instance in `dom` and at every admissible word size:

* time: the preprocessing accepts within `Tp x` steps;
* space: it leaves unchanged every cell `a` with `a < -Sp x` or `a > len + Sp x`, where the input
  occupies the cells 0 to `len - 1` (so the cells of the input are not counted);
* queries: then every sequence of queries `(I, J)` with `I, J < N` is served, each query within
  `Tq x` steps.  A query starts on the memory left behind; nothing is reset for it.

NOTE.  The paper says "time and space" and does not define space.  Here space is the extent of the
memory in which the preprocessing leaves the data structure, not the number of cells written, which
is at most the time anyway; a structure that is scattered over a large range of addresses does not
count as small.  Cells that the preprocessing restores, and cells that the queries write, are not
constrained. -/
def IsDataStructure (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (extra : List ℤ)
    (dom : ThinPair → Prop) (Tp Sp Tq : ThinPair → ℝ) : Prop :=
  ∀ x : ThinPair, dom x → ∀ bits : ℕ, Admissible b [x.N, x.D] bits →
    ∃ (tp tq : ℕ) (c : ℤ → BitVec bits), (tp : ℝ) ≤ Tp x ∧ (tq : ℝ) ≤ Tq x ∧
      exec P tp 0 (loadWords bits (x.input extra)) = some (true, c) ∧
      (∀ a : ℤ, ((a : ℝ) < -Sp x ∨ ((x.input extra).length : ℝ) + Sp x < (a : ℝ)) →
        c a = loadWords bits (x.input extra) a) ∧
      ∀ queries : List (ℕ × ℕ), (∀ q ∈ queries, q.1 < x.N ∧ q.2 < x.N) →
        Serves Q qI qJ qOut tq
          (fun I J => if h : I < x.N ∧ J < x.N then (x.X * x.Y) ⟨I, h.1⟩ ⟨J, h.2⟩ else 0) c queries

/-! #### The lopsided triangle problems (Definitions 13 and 14) -/

/-- The entries of both matrices are 0 or 1: the two biadjacency matrices of an instance of
Lop-AE-SparseTri(N, D) (Section 3.1). -/
def ThinInstance.ZeroOne (x : ThinInstance) : Prop :=
  (∀ i j, x.X i j = 0 ∨ x.X i j = 1) ∧ (∀ i j, x.Y i j = 0 ∨ x.Y i j = 1)

/-- The instance of the lopsided triangle problems that two 0/1 matrices and a list of query pairs
describe.

NOTE.  Definition 13 has "a middle part M of at most D vertices"; here the middle part has exactly
`D` vertices, the columns of `X`.  A smaller middle part is written with zero columns of `X` and
zero rows of `Y`: vertices without edges, which lie in no triangle. -/
def ThinInstance.lop (x : ThinInstance) : LopInstance x.N :=
  LopInstance.ofMatrices x.X x.Y x.W.toFinset

/-- **#Lop-AE-SparseTri** (Definition 14), with the graph given by its two biadjacency matrices: the
`i`-th output cell holds the number of triangles through the `i`-th query pair. -/
def lopCount : Problem where
  Inst := ThinInstance
  params x := [x.N, x.D]
  input x := x.input []
  IsAnswer x verdict out :=
    verdict = true ∧ ∀ (i : ℕ) (h : i < x.W.length),
      out i = (x.lop.numTriangles x.W[i].1 x.W[i].2 : ℤ)

/-- **Lop-AE-SparseTri** (Definition 13): the `i`-th output cell holds 1 if the `i`-th query pair
lies in a triangle, and 0 if not. -/
def lopDetect : Problem where
  Inst := ThinInstance
  params x := [x.N, x.D]
  input x := x.input []
  IsAnswer x verdict out :=
    verdict = true ∧ ∀ (i : ℕ) (h : i < x.W.length),
      (x.lop.InTriangle x.W[i].1 x.W[i].2 → out i = 1) ∧
        (¬ x.lop.InTriangle x.W[i].1 x.W[i].2 → out i = 0)

/-! #### Exact Triangle, 3SUM, the (min,+)-product and APSP

These four are the problems `ExactTriangle`, `ThreeSum`, `MinPlusProduct` and `APSP` of
`EndStatement.lean`. -/

/-! #### Exact Triangle on `n`-vertex graphs -/

/-- A graph on `n` vertices with integer edge weights: an instance of Exact Triangle "on an
arbitrary n-vertex graph" (Section 3.2); Theorem 2 has "Exact Triangle on n-vertex graphs". -/
structure WeightedGraph (n : ℕ) where
  /-- The graph. -/
  G : SimpleGraph (Fin n)
  /-- The weight of the edge `{u, v}`. -/
  w : Fin n → Fin n → ℤ
  /-- The graph is undirected. -/
  symm : ∀ u v, w u v = w v u

open Classical in
/-- **Exact Triangle on `n`-vertex graphs**, stated as the problems of `EndStatement.lean` are: the
input is the adjacency matrix (1 for an edge, 0 for none), then the matrix of the weights (0 where
there is no edge); accept exactly if three pairwise adjacent vertices have edge weights that sum to
zero. -/
noncomputable def GraphExactTriangle : EndStatement.Problem where
  Instance := WeightedGraph
  input x := rowMajor (fun u v => if x.G.Adj u v then 1 else 0) ++
    rowMajor (fun u v => if x.G.Adj u v then x.w u v else 0)
  yes x := GraphHasZeroTriangle x.G x.w

/-! #### Zero-Weight, Min-Weight and Max-Weight `k`-Clique (Corollary 39)

Zero-Weight `k`-Clique is the problem `ZeroWeightKClique k` of `EndStatement.lean`.  The other two
have its input: for each ordered pair of parts `(p, q)`, in row-major order, an `n × n` block of
numbers, where `w p q u v` is the weight between vertex `u` of part `p` and vertex `v` of part `q`.

NOTE.  All `k²` blocks are input, but only the blocks with `p < q` count; the others may hold
anything within the bound on the numbers of the input.  The paper does not fix a layout. -/

/-- The total edge weight of the `k`-clique that has the vertex `v p` in part `p` (Corollary 39):
the sum, over the pairs of parts `p < q`, of the weight between `v p` and `v q`. -/
def cliqueWeight {k n : ℕ} (w : Fin k → Fin k → Fin n → Fin n → ℤ) (v : Fin k → Fin n) : ℤ :=
  ∑ p : Fin k, ∑ q ∈ Finset.univ.filter (fun q : Fin k => p < q), w p q (v p) (v q)

/-- **Min-Weight `k`-Clique** (Corollary 39): accept, and leave in the `p`-th of the `k`
output cells (`p = 0, …, k − 1`) the number, below `n`, of the vertex chosen in part `p`, so that
the `k` vertices form a `k`-clique of minimum total edge weight.  Every such clique is accepted.

NOTE.  The parts have at least one vertex: at `n = 0` there is no clique to output. -/
def MinKClique (k : ℕ) : EndStatement.Problem where
  Instance n := {_w : Fin k → Fin k → Fin n → Fin n → ℤ // 1 ≤ n}
  input w := (EndStatement.ZeroWeightKClique k).input w.1
  output {n} w out := ∃ v : Fin k → Fin n, (∀ p : Fin k, out p.val = ((v p).val : ℤ)) ∧
    ∀ v', cliqueWeight w.1 v ≤ cliqueWeight w.1 v'

/-- **Max-Weight `k`-Clique** (Corollary 39): the same with maximum total edge weight. -/
def MaxKClique (k : ℕ) : EndStatement.Problem where
  Instance n := {_w : Fin k → Fin k → Fin n → Fin n → ℤ // 1 ≤ n}
  input w := (EndStatement.ZeroWeightKClique k).input w.1
  output {n} w out := ∃ v : Fin k → Fin n, (∀ p : Fin k, out p.val = ((v p).val : ℤ)) ∧
    ∀ v', cliqueWeight w.1 v' ≤ cliqueWeight w.1 v

/-! #### The three hinted matrix-vector problems of [vdBNS19] (Corollary 40) -/

/-- Section 5.4: the hint dimension "t = n^τ".

NOTE.  The paper treats `n^τ` as an integer; here it is rounded down, which keeps what the proof of
Corollary 40 needs, for `n ≥ 1`: `t ≥ 1` if `τ ≥ 0`, and `t^18 ≤ n` if `0 ≤ τ ≤ 1/18`.  The number
`t` is given to the programs in Phase 1, after `n`; they need not compute it. -/
noncomputable def hintSize (τ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ τ⌋₊

open HintedMv in
/-- **v-hinted Mv** (Section 5.4; Definition 5.1 of [vdBNS19]) with `t = n^τ` is solved with
polynomial time in Phase 1, `O(n^{a₂})` time in Phase 2 and `O(n^{a₃})` time in Phase 3.  Phase 1
receives `n`, `t` and the `n × t` matrix `M`; Phase 2 the `t × n` matrix `V`; Phase 3 the index `i`;
the output is the `n` entries of the Boolean product of `M` and column `i` of `V`. -/
def AchievesVHinted (τ a₂ a₃ : ℝ) : Prop :=
  ∃ (P₁ P₂ P₃ : List Instr) (b : ℕ) (C a₁ : ℝ), ∀ n : ℕ, 1 ≤ n →
    ∀ (M : Matrix (Fin n) (Fin (hintSize τ n)) Bool) (V : Matrix (Fin (hintSize τ n)) (Fin n) Bool)
      (i : Fin n) (bits : ℕ), Admissible b [n] bits →
      ∃ s₁ s₂ s₃ : ℕ, Within s₁ C n a₁ ∧ Within s₂ C n a₂ ∧ Within s₃ C n a₃ ∧
        RunsPhases (fun c off => ∀ r : Fin n, output c off r.val = bit (vHintedOutput M V i r))
          (loadWords bits []) 0
          [(P₁, [(n : ℤ), (hintSize τ n : ℤ)] ++ rowMajor (toInt M), s₁),
            (P₂, rowMajor (toInt V), s₂), (P₃, [(i.val : ℤ)], s₃)]

open HintedMv in
/-- **Mv-hinted Mv** (Section 5.4; Definition 5.6 of [vdBNS19]) with `t = n^τ`, in the same sense.
Phase 1 receives `n`, `t`, the `n × n` matrix `N` and the `t × n` matrix `V`; Phase 2 the `t` column
indices `I`; Phase 3 the index `j`; the output is the `n` entries of `N_{[n],I} V_{[t],j}`. -/
def AchievesMvHinted (τ a₂ a₃ : ℝ) : Prop :=
  ∃ (P₁ P₂ P₃ : List Instr) (b : ℕ) (C a₁ : ℝ), ∀ n : ℕ, 1 ≤ n →
    ∀ (N : Matrix (Fin n) (Fin n) Bool) (V : Matrix (Fin (hintSize τ n)) (Fin n) Bool)
      (I : Fin (hintSize τ n) → Fin n) (j : Fin n) (bits : ℕ), Admissible b [n] bits →
      ∃ s₁ s₂ s₃ : ℕ, Within s₁ C n a₁ ∧ Within s₂ C n a₂ ∧ Within s₃ C n a₃ ∧
        RunsPhases (fun c off => ∀ r : Fin n, output c off r.val = bit (MvHintedOutput N V I j r))
          (loadWords bits []) 0
          [(P₁, [(n : ℤ), (hintSize τ n : ℤ)] ++ rowMajor (toInt N) ++ rowMajor (toInt V), s₁),
            (P₂, List.ofFn fun k => ((I k).val : ℤ), s₂), (P₃, [(j.val : ℤ)], s₃)]

open HintedMv in
/-- **uMv-hinted uMv** (Section 5.4; Definition 5.11 of [vdBNS19]) with `t₁ = n^{τ₁}` and `t₂ =
n^{τ₂}` is solved with polynomial time in Phase 1 and `O(n^{a₂})`, `O(n^{a₃})`, `O(n^{a₄})` time in
Phases 2, 3, 4.  Phase 1 receives `n`, `t₁`, `t₂` and the matrices `U` (`n × t₁`), `N` (`n × n`),
`V` (`t₂ × n`); Phase 2 the `t₁` row indices `I`; Phase 3 the `t₂` column indices `J`; Phase 4 the
indices `i` and `j`; the output is the one entry `(U N_{I,J} V)_{i,j}`. -/
def AchievesUMvHinted (τ₁ τ₂ a₂ a₃ a₄ : ℝ) : Prop :=
  ∃ (P₁ P₂ P₃ P₄ : List Instr) (b : ℕ) (C a₁ : ℝ), ∀ n : ℕ, 1 ≤ n →
    ∀ (U : Matrix (Fin n) (Fin (hintSize τ₁ n)) Bool) (N : Matrix (Fin n) (Fin n) Bool)
      (V : Matrix (Fin (hintSize τ₂ n)) (Fin n) Bool) (I : Fin (hintSize τ₁ n) → Fin n)
      (J : Fin (hintSize τ₂ n) → Fin n)
      (i j : Fin n) (bits : ℕ), Admissible b [n] bits →
      ∃ s₁ s₂ s₃ s₄ : ℕ, Within s₁ C n a₁ ∧ Within s₂ C n a₂ ∧ Within s₃ C n a₃ ∧ Within s₄ C n a₄ ∧
        RunsPhases (fun c off => output c off 0 = bit (uMvHintedOutput U N V I J i j))
          (loadWords bits []) 0
          [(P₁, [(n : ℤ), (hintSize τ₁ n : ℤ), (hintSize τ₂ n : ℤ)] ++ rowMajor (toInt U) ++
              rowMajor (toInt N) ++ rowMajor (toInt V), s₁),
            (P₂, List.ofFn fun k => ((I k).val : ℤ), s₂),
            (P₃, List.ofFn fun k => ((J k).val : ℤ), s₃),
            (P₄, [(i.val : ℤ), (j.val : ℤ)], s₄)]

end ThreeSumApsp.WordRam

end WordRamProblems

/-!
## Agreement with the definitions of EndStatement.lean

Eight notions have two definitions each.  `EndStatement.lean` defines them for the five claims, with
Lean's core library only, for integers and square matrices.  The statements on the reductions and
the statements about programs use definitions with Mathlib: the paper needs Exact Triangle and the
(min,+)-product also over the real numbers, matrices that are not square, problems with several
sizes, and time bounds with real exponents and logarithmic factors.  The statements below say that
the two definitions of each notion agree.  APSP has two statements, one for the promise and one for
the output.
-/

section AgreementStatements

open ThreeSumApsp.WordRam

namespace PaperStatements

open ThreeSumApsp

/-- Exact Triangle: `EndStatement.ExactTriangle`, on the three matrices of weights of `T`, asks
whether `T` has a zero triangle. -/
def Agreement_exactTriangle : Prop :=
  ∀ {n : ℕ} (T : TriangleInstance ℤ n),
    EndStatement.ExactTriangle.yes (T.wAB, T.wBC, T.wAC) ↔ T.HasZeroTriangle

/-- The (min,+)-product: the output cells are right for `EndStatement.MinPlusProduct` exactly if,
read row by row as a matrix, they are the (min,+)-product in the sense of `IsMinPlusProduct`. -/
def Agreement_minPlusProduct : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (out : ℕ → ℤ),
    EndStatement.MinPlusProduct.output (A, B) out ↔
      IsMinPlusProduct A B (Matrix.of fun i j => out (i.val * n + j.val))

/-- APSP, the promise.  A missing edge is `none` in `EndStatement.APSP` and `⊤` in
`NoNegativeCycle`.  No closed `EndStatement.Path` has negative weight exactly if `NoNegativeCycle`
holds. -/
def Agreement_apsp_noNegativeCycle : Prop :=
  ∀ {n : ℕ} (w : Fin n → Fin n → Option ℤ),
    (∀ i d, EndStatement.Path w i i d → 0 ≤ d) ↔
      NoNegativeCycle fun i j => (w i j).elim ⊤ fun z => (z : WithTop ℤ)

/-- APSP, the output.  The output cells are right for `EndStatement.APSP` exactly if the first cell
of every pair of vertices holds 0 or 1, and the matrix that has the second cell where the first
holds 1, and `⊤` elsewhere, is the distance matrix in the sense of `IsDistanceMatrix`. -/
def Agreement_apsp_output : Prop :=
  ∀ {n : ℕ} (x : EndStatement.APSP.Instance n) (out : ℕ → ℤ),
    EndStatement.APSP.output x out ↔
      (∀ i j : Fin n, out (2 * (i.val * n + j.val)) = 0 ∨ out (2 * (i.val * n + j.val)) = 1) ∧
      IsDistanceMatrix (fun i j => (x.1 i j).elim ⊤ fun z => (z : WithTop ℤ)) fun i j =>
        if out (2 * (i.val * n + j.val)) = 1 then (out (2 * (i.val * n + j.val) + 1) : WithTop ℤ)
        else ⊤

/-- A square matrix written row by row: `EndStatement.rowByRow` and `rowMajor` give the same
list. -/
def Agreement_rowByRow : Prop :=
  ∀ {n : ℕ} (w : Fin n → Fin n → ℤ),
    EndStatement.rowByRow w = rowMajor w

/-- The weight of a `k`-clique: the sum in `EndStatement.ZeroWeightKClique` is `cliqueWeight`, for
every choice `v` of one vertex in each part.  So that problem asks whether some clique has
`cliqueWeight` 0. -/
def Agreement_cliqueWeight : Prop :=
  ∀ {k n : ℕ} (w : Fin k → Fin k → Fin n → Fin n → ℤ),
    (∀ v : Fin k → Fin n,
      (List.ofFn fun j => (List.ofFn fun i => if i < j then w i j (v i) (v j) else 0).sum).sum =
        cliqueWeight w v) ∧
    ((EndStatement.ZeroWeightKClique k).yes w ↔ ∃ v, cliqueWeight w v = 0)

/-- "A program solves a problem".  `Problem`, `Admissible`, `output` and `Solves` are the form for
problems with several sizes.  Write a problem `Q` of `EndStatement.lean` in this form: the instances
are those whose numbers have absolute value at most `n^κ`, the size is the one parameter of the word
size and stands in front of the input, and a right answer is a right verdict and a right output.
Then `Solves` says the same as `SolvesWithin`, which is stated through
`EndStatement.Problem.SolvedBy`. -/
def Agreement_solves : Prop :=
  ∀ (Q : EndStatement.Problem) (κ : ℕ) (P : List EndStatement.Instr) (b : ℕ)
    (T : ℕ → ℝ),
    SolvesWithin Q κ P b T ↔
      Solves
        ⟨Σ n, {x : Q.Instance n // ∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ},
          fun ⟨n, _⟩ => [n],
          fun ⟨n, x, _⟩ => (n : ℤ) :: Q.input x,
          fun ⟨_, x, _⟩ verdict out => (verdict = true ↔ Q.yes x) ∧ Q.output x out⟩
        P b (fun _ => True) fun ⟨n, _⟩ => T n

/-- `T(n) = O(n^r)`, for a rational exponent `r ≥ 0`: `EndStatement.BigO` says the same as
`IsBigOPow`. -/
def Agreement_bigO : Prop :=
  ∀ (T : ℕ → ℕ) (r : ℚ), 0 ≤ r →
    (EndStatement.BigO T r ↔ IsBigOPow (fun n => (T n : ℝ)) (r : ℝ))

/-- "Solved in time `O(n^r)`", for a rational exponent `r ≥ 0`: `EndStatement.Problem.SolvedInTime`
says the same as `SolvedInTime` with the real exponent `r` and no logarithmic factor. -/
def Agreement_solvedInTime : Prop :=
  ∀ (Q : EndStatement.Problem) (r : ℚ), 0 ≤ r →
    (Q.SolvedInTime r ↔ SolvedInTime Q (r : ℝ) 0)

end PaperStatements

end AgreementStatements

/-!
## The word RAM: running times

An item statement is a running-time sentence of the paper, written as a proposition about programs
of the machine of `EndStatement.lean` and named after its item, such as `Items.Theorem_5` or
`Items.Corollary_26`.  Its docstring quotes the sentence.  The notions of solving are `Solves`,
`IsDataStructure`, `SolvesWithin` and `RunsPhases`, and the forms derived from them (`SolvedInTime`,
`AchievesVHinted`, …); the layouts of the inputs and the order of the choices are explained with
them.  The definitions only say what the sentences mean.  That they hold is stated by the theorems
`wordRam_theorem_5`, `wordRam_corollary_26`, ….  The five claims of `EndStatement.lean` are five of
the bounds of `Theorem_19`, `Theorem_22_second` and `Corollary_39_zero`.

* **Order.**  Sections 2 to 5 in the paper's order, then the introduction.  Its Theorems 1 to 4
  restate and combine the later items (here Theorem 3 is stated through Corollary 26, and Theorem 4
  through Corollary 40), so they stand last.
* **Items and propositions.**  Some items have several propositions, for instance `Corollary_26` for
  the data structure and `Corollary_26_wanted` for the entries at a given set of positions; and some
  propositions hold several bounds of their item, joined by "and", for instance `Theorem_19`.
* **Definitions that are not items.**  `thinDom`, `HasDataStructure` and `theorem30Dom` abbreviate
  hypotheses or sentences that occur in more than one proposition.  `DataStructureBelow` and
  `WantedBelow` state the last sentences of Theorems 3 and 1 ("More generally, …") with a bound `ε₀`
  in the place of 0.1204.
* **Departures.**  Where a proposition departs from the printed sentence, for instance by a lower
  bound `D ≥ 1` that the paper leaves out, its docstring, or that of the definition through which it
  is stated, says so, mostly in a paragraph that begins with NOTE.
* **Real parameters.**  Corollaries 31 and 32 have real parameters `c` and `θ`.  The statements do
  not mention the numbers `⌈cm⌉` and `⌈θm⌉` of the proof; they only say that programs with certain
  time bounds exist.  So they make sense, and are stated, for all real `c` and `θ`, although a
  program is a finite text: a proof may use rational parameters close to `c` and `θ`, which the
  strict inequality `ε < R_c(γ)` leaves room for.
* **Not stated about programs.**  The other sentences of the paper about running time are not stated
  about programs.  The machine has neither random bits nor real numbers: Theorem 35 (with the half
  of Theorem 2 on real inputs) needs both, and Corollary 38 needs real numbers.  Theorem 34 rests on
  Theorem 33, which the paper proves and which is not proved here, and on μ, which is defined
  through ω(1, μ, 1). For these three items see the library's lemmas `conditional_theorem_34`,
  `conditional_corollary_38` and `conditional_theorem_35`, where Theorem 33 and Lemmas 36 and 37 are
  hypotheses.  Theorems 17 and 21 speak of an arbitrary solver, while each item statement is about
  one fixed program.  The time bound of Lemma 29 enters the bound (8) of Theorem 30. -/

section WordRamItems

namespace ThreeSumApsp.WordRam

open EndStatement (Instr)

namespace Items

/-! ### Section 2: Theorem 5 -/

/-- **Theorem 5**: "Let D ≥ 4 be a power of four and N ≥ D^18.  Given as input matrices X ∈
ℤ^{N×D} and Y ∈ ℤ^{D×N}, whose entries are integers of absolute value at most N^{O(1)}, as well as a
set W of at most N²/√D positions of an N × N matrix, the entries (XY)[I,J], (I,J) ∈ W, can be
computed deterministically in time O(N² log² D/D^{1/18})."  `c` is the exponent hidden in
`N^{O(1)}`.  (As a statement about the existence of programs, this follows from
`Corollary_26_wanted`, whose bound is smaller on these inputs: a statement of this kind cannot say
by which algorithm a bound is reached.) -/
def Theorem_5 : Prop :=
  ∀ c : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
    Solves (thinProduct []) P b
      (fun x => (∃ k : ℕ, x.D = 4 ^ k) ∧ 4 ≤ x.D ∧ x.D ^ 18 ≤ x.N ∧
        (x.W.length : ℝ) ≤ (x.N : ℝ) ^ 2 / Real.sqrt x.D ∧ x.U = x.N ^ c)
      (fun x => C * ((x.N : ℝ) ^ 2 * Real.log x.D ^ 2 / (x.D : ℝ) ^ (1 / 18 : ℝ)))

/-! ### Section 3: Corollaries 15 and 16, Theorems 19 and 22 -/

/-- **Corollary 15**: "Let D ≥ 4 be a power of four with n ≥ D^18, and consider an instance
of #Lop-AE-SparseTri(n,D) or of Lop-AE-SparseTri(n,D) with |W| query pairs.  If |W| ≤ n²/√D, then
the instance can be solved deterministically in O(n² log² D/D^{1/18}) time.  In general, [...] in
time O((n² + |W|√D) log² D/D^{1/18})." The general bound contains the first one, since
`|W|√D ≤ n²` there.  (As a statement about the existence of programs, this follows from
`Corollary_16`, whose bound is smaller; see the remark at `Theorem_5`.) -/
def Corollary_15 : Prop :=
  ∃ (Pc Pd : List Instr) (b : ℕ) (C : ℝ),
    Solves lopCount Pc b
      (fun x => x.ZeroOne ∧ x.U = 1 ∧ (∃ k : ℕ, x.D = 4 ^ k) ∧ 4 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
      (fun x => C * (((x.N : ℝ) ^ 2 + (x.W.length : ℝ) * Real.sqrt x.D) * Real.log x.D ^ 2 /
        (x.D : ℝ) ^ (1 / 18 : ℝ))) ∧
    Solves lopDetect Pd b
      (fun x => x.ZeroOne ∧ x.U = 1 ∧ (∃ k : ℕ, x.D = 4 ^ k) ∧ 4 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
      (fun x => C * (((x.N : ℝ) ^ 2 + (x.W.length : ℝ) * Real.sqrt x.D) * Real.log x.D ^ 2 /
        (x.D : ℝ) ^ (1 / 18 : ℝ)))

/-- **Corollary 16**: "Let n ≥ D^18, and consider an instance of #Lop-AE-SparseTri(n,D) or
of Lop-AE-SparseTri(n,D) with |W| query pairs.  It can be solved deterministically in O(|W|
D^{0.437} + n²/D^{0.063}) time."

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, as in `Corollary_26` below. -/
def Corollary_16 : Prop :=
  ∃ (Pc Pd : List Instr) (b : ℕ) (C : ℝ),
    Solves lopCount Pc b (fun x => x.ZeroOne ∧ x.U = 1 ∧ 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
      (fun x => C * ((x.W.length : ℝ) * (x.D : ℝ) ^ (0.437 : ℝ) +
        (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ))) ∧
    Solves lopDetect Pd b (fun x => x.ZeroOne ∧ x.U = 1 ∧ 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
      (fun x => C * ((x.W.length : ℝ) * (x.D : ℝ) ^ (0.437 : ℝ) +
        (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ)))

/-- **Theorem 19**: "For every constant ν ≥ 1, Exact Triangle on n vertices per part with
integer weights of absolute value at most n^ν can be solved by a deterministic algorithm in
O(n^{3−1/648} log² n) time [...], and in O(n^{3−ε'} log n) ≤ O(n^{3−ε_T}) time", with `ε' = 0.00175`
and `ε_T = 0.0017`.  (The paper reaches the first bound using Theorem 5 and the second using
Corollary 26.  This cannot be said by "there is a program": as statements about the existence of
programs, the first and the third bound follow from the second, which is smaller.) -/
def Theorem_19 : Prop :=
  SolvedInTime EndStatement.ExactTriangle (3 - 1 / 648) 2 ∧
  SolvedInTime EndStatement.ExactTriangle (3 - 0.00175) 1 ∧
  SolvedInTime EndStatement.ExactTriangle (3 - 0.0017) 0

/-- **Theorem 22**, the bounds "Using Theorem 5": 3SUM in `O(n^{1.99923})` time, "and the
(min,+)-product [...] as well as APSP [...] in Õ(n^{3−1/1944}) ≤ O(n^{2.99949}) time".  (The
intermediate form `n^{2−1/1296+o(1)}` for 3SUM is `Theorem_22_threeSum` below.  "Using Theorem 5"
cannot be said by "there is a program": as statements about the existence of programs, all five
bounds follow from those of `Theorem_22_second`, which are smaller.) -/
def Theorem_22_first : Prop :=
  SolvedInTime EndStatement.ThreeSum 1.99923 0 ∧
  SolvedInPolylogTime EndStatement.MinPlusProduct (3 - 1 / 1944) ∧
  SolvedInPolylogTime EndStatement.APSP (3 - 1 / 1944) ∧
  SolvedInTime EndStatement.MinPlusProduct 2.99949 0 ∧
  SolvedInTime EndStatement.APSP 2.99949 0

/-- **Theorem 22**, the bounds "Using Corollary 26 instead": 3SUM in `O(n^{1.9992})` time,
the (min,+)-product and APSP in "Õ(n^{3−ε'/3}) ≤ O(n^{2.99942})" time, with
`ε' = 0.00175`.  (The intermediate form `n^{2−ε'/2+o(1)}` for 3SUM is `Theorem_22_threeSum`
below.) -/
def Theorem_22_second : Prop :=
  SolvedInTime EndStatement.ThreeSum 1.9992 0 ∧
  SolvedInPolylogTime EndStatement.MinPlusProduct (3 - 0.00175 / 3) ∧
  SolvedInPolylogTime EndStatement.APSP (3 - 0.00175 / 3) ∧
  SolvedInTime EndStatement.MinPlusProduct 2.99942 0 ∧
  SolvedInTime EndStatement.APSP 2.99942 0

/-- **Theorem 22**, the two bounds for 3SUM before rounding: "Using Theorem 5 (through
Theorem 19), deterministic algorithms solve 3SUM on n integers of absolute value at most n^ν in
n^{2−1/1296+o(1)} ≤ O(n^{1.99923}) time [...].  Using Corollary 26 instead, the times are
n^{2−ε'/2+o(1)} ≤ O(n^{1.9992}) [...]", with `ε' = 0.00175`. The rounded bounds are in
`Theorem_22_first` and `Theorem_22_second`.  (As a statement about the existence of programs, the
first bound follows from the second, which is smaller.) -/
def Theorem_22_threeSum : Prop :=
  SolvedInLittleOTime EndStatement.ThreeSum (2 - 1 / 1296) ∧
  SolvedInLittleOTime EndStatement.ThreeSum (2 - 0.00175 / 2)

/-! ### Section 4: Theorems 24 and 25, Corollary 26, Theorem 30, Corollaries 31 and 32 -/

/-- The hypotheses on the input in Corollaries 31 and 32 and Theorems 24 and 25: "where 2 ≤ D ≤
N^ε", with entries "of absolute value at most N^{O(1)}".  `lo` is the lower bound on `D`, which is 2
there.  (`N ≥ 1` follows if `lo = 2`; for `lo = 1` it excludes `N = 0`, `D = 1`, `ε = 0`, where the
bounds with the factor `N²` would be 0.) -/
def thinDom (lo : ℕ) (ε : ℝ) (c₀ : ℕ) (x : ThinPair) : Prop :=
  1 ≤ x.N ∧ lo ≤ x.D ∧ (x.D : ℝ) ≤ (x.N : ℝ) ^ ε ∧ x.U = x.N ^ c₀

/-- The conclusion of Theorem 24 and Corollary 31: there is a data structure for the inputs with
`2 ≤ D ≤ N^ε` with preprocessing in `O(N² log² D/D^γ)` time and space and queries in
`O(D^q log D)` time. -/
def HasDataStructure (ε γ q : ℝ) : Prop :=
  ∀ c₀ : ℕ, ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ),
    IsDataStructure P Q qI qJ qOut b [] (thinDom 2 ε c₀)
      (fun x => C * ((x.N : ℝ) ^ 2 * Real.log x.D ^ 2 / (x.D : ℝ) ^ γ))
      (fun x => C * ((x.N : ℝ) ^ 2 * Real.log x.D ^ 2 / (x.D : ℝ) ^ γ))
      (fun x => C * ((x.D : ℝ) ^ q * Real.log x.D))

/-- **Theorem 24**: "For every ε < ε*, and every q > 0, there is a γ > 0 such that the
following holds. Given as input matrices X ∈ ℤ^{N×D} and Y ∈ ℤ^{D×N}, where 2 ≤ D ≤ N^ε, whose
entries are integers of absolute value at most N^{O(1)}, we can preprocess them deterministically in
O(N² log² D/D^γ) time and space, after which any single entry (XY)[I,J] can be computed
deterministically in O(D^q log D) time." -/
def Theorem_24 : Prop :=
  ∀ ε q : ℝ, ε < epsStar → 0 < q → ∃ γ : ℝ, 0 < γ ∧ HasDataStructure ε γ q

/-- **Theorem 25**: "For every ε < ε* and every κ > 0 there is a γ > 0 such that the
following holds. Given as input matrices [...], where 2 ≤ D ≤ N^ε, [...] as well as a set W of at
most N²/D^κ positions of an N × N matrix, the entries (XY)[I,J], (I,J) ∈ W, can be computed
deterministically in time O(N² log² D/D^γ)." -/
def Theorem_25 : Prop :=
  ∀ ε κ : ℝ, ε < epsStar → 0 < κ → ∃ γ : ℝ, 0 < γ ∧
    ∀ c₀ : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
      Solves (thinProduct []) P b
        (fun x => thinDom 2 ε c₀ x.toThinPair ∧ (x.W.length : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ κ)
        (fun x => C * ((x.N : ℝ) ^ 2 * Real.log x.D ^ 2 / (x.D : ℝ) ^ γ))

/-- **Corollary 26**, first two sentences: "Let N ≥ D^18, and let X ∈ ℤ^{N×D} and Y ∈ ℤ^{D×N}
have entries of absolute value at most N^{O(1)}.  We can preprocess them deterministically in
O(N²/D^{0.063}) time and space, after which any single entry (XY)[I,J] can be computed
deterministically in O(D^{0.437}) time."

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed (for `D = 0` the bound
`O(D^{0.437})` would be 0 steps). -/
def Corollary_26 : Prop :=
  ∀ c : ℕ, ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ),
    IsDataStructure P Q qI qJ qOut b [] (fun x => 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N ∧ x.U = x.N ^ c)
      (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ)))
      (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ)))
      (fun x => C * (x.D : ℝ) ^ (0.437 : ℝ))

/-- **Corollary 26**, last sentence: "Hence, for every set W of positions of an N × N
matrix, the entries (XY)[I,J], (I,J) ∈ W, can be computed deterministically in O(|W| D^{0.437} +
N²/D^{0.063}) time".  (With `D ≥ 1`, as in `Corollary_26`.) -/
def Corollary_26_wanted : Prop :=
  ∀ c : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
    Solves (thinProduct []) P b (fun x => 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N ∧ x.U = x.N ^ c)
      (fun x => C * ((x.W.length : ℝ) * (x.D : ℝ) ^ (0.437 : ℝ) +
        (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ)))

/-- The hypotheses of **Theorem 30**: "Let m ≥ 1, D = 4^m, L ≥ 10m, 0 ≤ t ≤ m, and N ≥ √K
N₀", with entries "of absolute value at most N^{O(1)}". -/
def theorem30Dom (c m L t : ℕ) (x : ThinPair) : Prop :=
  1 ≤ m ∧ x.D = 4 ^ m ∧ 10 * m ≤ L ∧ t ≤ m ∧ Real.sqrt (K L m) * (N0 L m : ℝ) ≤ (x.N : ℝ) ∧
    x.U = x.N ^ c

/-- **Theorem 30**: "we can preprocess them deterministically in time and space" (8).  "After
this, any single entry (XY)[I,J] can be computed deterministically in O(L ∑_{d=0}^{t}
α_d) time."  "The constants hidden in the O(·) depend only on the exponent in N^{O(1)}": the
constant `C` is chosen after the exponent `c` and before `m`, `L`, `t`.  These parameters are given
to the preprocessing after `N` and `D`; the two programs do not depend on them. -/
def Theorem_30 : Prop :=
  ∀ c : ℕ, ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ), ∀ m L t : ℕ,
    IsDataStructure P Q qI qJ qOut b [(m : ℤ), (L : ℤ), (t : ℤ)] (theorem30Dom c m L t)
      (fun x => C * cost8 L m t x.N) (fun x => C * cost8 L m t x.N) (fun _ => C * costQuery L m t)

/-- **Theorem 30**, the offline form (9): "In particular, for every set W of positions of
an N × N matrix, the entries (XY)[I,J], (I,J) ∈ W, can be computed deterministically in time O(L |W|
∑_{d=0}^{t} α_d + L m ρ^t/(1 − ρ) N² + N·10^L/(√K N₀))." -/
def Theorem_30_wanted : Prop :=
  ∀ c : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ), ∀ m L t : ℕ,
    Solves (thinProduct [(m : ℤ), (L : ℤ), (t : ℤ)]) P b
      (fun x => theorem30Dom c m L t x.toThinPair)
      (fun x => C * cost9 L m t x.N x.W.length)

/-- **Corollary 31**: "Let c > 10 and 0 < θ < 0.9, let ρ_c := 9/(c−1), and let γ := θ
ln(1/ρ_c)/ln 4 > 0 and q := (H(θ) + θ ln 9)/ln 4.  Given as input matrices X ∈ ℤ^{N×D} and Y ∈
ℤ^{D×N} whose entries are integers of absolute value at most N^{O(1)}, where 2 ≤ D ≤ N^ε and ε <
R_c(γ), with R_c as in (11), we can preprocess them deterministically in O(N² log² D/D^γ) time and
space, after which any single entry (XY)[I,J] can be computed deterministically in O(D^q log D)
time.  The constants hidden in the O(·) depend on c, θ, and ε." -/
def Corollary_31 : Prop :=
  ∀ c θ ε : ℝ, 10 < c → 0 < θ → θ < 0.9 → ε < Rc c (gammaOf c θ) →
    HasDataStructure ε (gammaOf c θ) (qOf θ)

/-- For every `ε < ε₀` and every `q > 0` there is a `γ > 0` such that, whenever `D ≤ N^ε`, the pair
can be preprocessed in `O(N²/D^γ)` time (and space), after which any single entry can be computed in
`O(D^q)` time.  The paper has this sentence with `ε₀ = 0.1204` (Theorem 3).

NOTE.  The paper states no lower bound on `D` and `N` here, and speaks of time only; `D ≥ 1` and
`N ≥ 1` are assumed, and the space is bounded like the time.  Theorem 24 has logarithmic factors and
assumes `D ≥ 2`; on the step from there Section 4.1 says: "The logarithmic factors in both theorems
can be removed by halving γ and applying Theorem 24 with q/2 in place of q; for D = 1 the bounds are
trivial." -/
def DataStructureBelow (ε₀ : ℝ) : Prop :=
  ∀ ε q : ℝ, ε < ε₀ → 0 < q → ∃ γ : ℝ, 0 < γ ∧
    ∀ c₀ : ℕ, ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ),
      IsDataStructure P Q qI qJ qOut b [] (thinDom 1 ε c₀)
        (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ))
        (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ))
        (fun x => C * (x.D : ℝ) ^ q)

/-- **Corollary 32**: "Let c, θ, γ, q, X, Y, D, and ε be as in Corollary 31, and let κ > 0.
For every set W of at most N²/D^κ positions of an N × N matrix, the entries (XY)[I,J], (I,J) ∈ W,
can be computed deterministically in time O(N² log² D (D^{−γ} + D^{q−κ}))". -/
def Corollary_32 : Prop :=
  ∀ c θ ε κ : ℝ, 10 < c → 0 < θ → θ < 0.9 → ε < Rc c (gammaOf c θ) → 0 < κ →
    ∀ c₀ : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
      Solves (thinProduct []) P b
        (fun x => thinDom 2 ε c₀ x.toThinPair ∧ (x.W.length : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ κ)
        (fun x => C * ((x.N : ℝ) ^ 2 * Real.log x.D ^ 2 *
          ((x.D : ℝ) ^ (-gammaOf c θ) + (x.D : ℝ) ^ (qOf θ - κ))))

/-- For every `ε < ε₀` and every `κ > 0` there is a `γ > 0` such that, whenever `D ≤ N^ε`, the
entries at any set of at most `N²/D^κ` positions can be computed in `O(N²/D^γ)` time.  The paper has
this sentence with `ε₀ = 0.1204` (Theorem 1).

NOTE.  The paper states no lower bound on `D` and `N` here; `D ≥ 1` and `N ≥ 1` are assumed.  On the
case `D = 1`, which Theorem 25 and Corollary 32 exclude, see the NOTE at `DataStructureBelow`. -/
def WantedBelow (ε₀ : ℝ) : Prop :=
  ∀ ε κ : ℝ, ε < ε₀ → 0 < κ → ∃ γ : ℝ, 0 < γ ∧
    ∀ c₀ : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
      Solves (thinProduct []) P b
        (fun x => thinDom 1 ε c₀ x.toThinPair ∧ (x.W.length : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ κ)
        (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ))

/-! ### Section 5: Corollaries 39 and 40 -/

/-- **Corollary 39**, the case of Zero-Weight k-Clique.  The paper: "Let k ≥ 3 and ν ≥ 1 be
constants.  Given a complete k-partite graph with parts of n vertices and integer edge weights of
absolute value at most n^ν, deterministic algorithms decide in O(n^{k−ε_T⌊k/3⌋}) time whether some
k-clique, with one vertex in each part, has total edge weight zero". -/
def Corollary_39_zero : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    SolvedInTime (EndStatement.ZeroWeightKClique k) ((k : ℝ) - 0.0017 * ((k / 3 : ℕ) : ℝ)) 0

/-- **Corollary 39**, the other two cases: "deterministic algorithms [...] in
O(n^{k−ε_T⌊k/3⌋}) time [...] find a k-clique of minimum, or of maximum, total edge weight."  The
hypotheses are those of `Corollary_39_zero`; `ε_T = 0.0017` (Theorem 19).  That the time bound
covers finding, and not only deciding, is confirmed by the end of the paper's proof. -/
def Corollary_39_min_max : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    SolvedInTime (MinKClique k) ((k : ℝ) - 0.0017 * ((k / 3 : ℕ) : ℝ)) 0 ∧
    SolvedInTime (MaxKClique k) ((k : ℝ) - 0.0017 * ((k / 3 : ℕ) : ℝ)) 0

/-- **Corollary 40**, the running times of its first paragraph (also in **Theorem 4**): for
Conjectures 5.2 and 5.7 and "every 0 < τ < 1/18: Phase 2 takes O(n^{2−0.063τ}) time and Phase 3
takes O(n^{1+0.437τ}) time"; for Conjecture 5.12 and "every 0 < τ₁ < τ₂/18: Phase 3 takes
O(n^{1+τ₂−0.063τ₁}) time and Phase 4 takes O(n^{τ₂+0.437τ₁}) time, with polynomial Phase 1 and a
Phase 2 that only stores I".  (Theorem 4 prints the first two bounds only.)

NOTE.  `τ₂ < 1` is assumed: it is the standing assumption of Section 5.4 ("for constants τ, τ_i ∈
(0,1)").  The words "only stores I" are read as `O(n^{τ₁})` time. -/
def Corollary_40_times : Prop :=
  (∀ τ : ℝ, 0 < τ → τ < 1 / 18 →
    AchievesVHinted τ (2 - 0.063 * τ) (1 + 0.437 * τ) ∧
      AchievesMvHinted τ (2 - 0.063 * τ) (1 + 0.437 * τ)) ∧
  ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < τ₂ / 18 → τ₂ < 1 →
    AchievesUMvHinted τ₁ τ₂ τ₁ (1 + τ₂ - 0.063 * τ₁) (τ₂ + 0.437 * τ₁)

/-- **The proof of Corollary 40**, paragraph "General τ": the running times.  (For this range the
corollary itself says only that the conjectures fail: `Corollary_40_fail`.)  For every `0 < τ < ε*`
there is a `γ > 0` with "Phase 2 in O(n²/D^γ) = O(n^{2−γτ}) time and Phase 3 in O(n D^{1/2}) =
O(n^{1+τ/2}) time"; and for every `0 < τ₁ < ε* τ₂` (and `τ₂ < 1`) there is a `γ > 0` with Phase 2 in
`O(n^{τ₁})`, Phase 3 in `O(n^{1+τ₂−γτ₁})` and Phase 4 in `O(n^{τ₂+τ₁/2})` time.

NOTE.  For Conjecture 5.12 ("we use the same blocks") the three bounds are those that the argument
gives, with `D^γ` and `D^{1/2}` in place of `D^{0.063}` and `D^{0.437}`.  On `τ₂ < 1` see the NOTE
at `Corollary_40_times`. -/
def Corollary_40_general_times : Prop :=
  (∀ τ : ℝ, 0 < τ → τ < epsStar → ∃ γ : ℝ, 0 < γ ∧
    AchievesVHinted τ (2 - γ * τ) (1 + τ / 2) ∧ AchievesMvHinted τ (2 - γ * τ) (1 + τ / 2)) ∧
  ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < epsStar * τ₂ → τ₂ < 1 → ∃ γ : ℝ, 0 < γ ∧
    AchievesUMvHinted τ₁ τ₂ τ₁ (1 + τ₂ - γ * τ₁) (τ₂ + τ₁ / 2)

/-- **Corollary 40** (also **Theorem 4**), "fail": Conjectures 5.2 and 5.7 of
[vdBNS19], read as statements about programs of this machine, fail for every `0 < τ < τ₀`, and
Conjecture 5.12 fails for every `0 < τ₁ < τ₀ τ₂` (with `τ₂ < 1`), "whatever the value of ω".

The exponents of rectangular matrix multiplication are not defined here.  `ω`, `ω₂`, `ω₃` stand for
`ω(1,1,τ) = ω(1,τ,1)`, `ω(1,τ₁,1)`, `ω(τ₂,τ₁,1)`, and the statement is made for all real numbers
that satisfy the lower bounds of Corollary 40, "ω(1,1,τ) = ω(1,τ,1) ≥ 2 and ω(τ₂,τ₁,1) ≥ 1 + τ₂
because of the input and output sizes"; the bound `2 ≤ ω₂` is the first of these at `τ = τ₁`.  That
the true exponents satisfy these bounds is not proved here. The paper has `τ₀ = 1/18` in the first
paragraph, `ε*` in the second, and `0.1204` in Theorem 4.

NOTE.  `τ₂ < 1` is assumed; see the NOTE at `Corollary_40_times`. -/
def Corollary_40_fail (τ₀ : ℝ) : Prop :=
  (∀ τ ω : ℝ, 0 < τ → τ < τ₀ → 2 ≤ ω →
    ¬ HintedMv.Conjecture52 (AchievesVHinted τ) ω τ ∧
      ¬ HintedMv.Conjecture57 (AchievesMvHinted τ) ω τ) ∧
  ∀ τ₁ τ₂ ω₂ ω₃ : ℝ, 0 < τ₁ → τ₁ < τ₀ * τ₂ → τ₂ < 1 → 2 ≤ ω₂ → 1 + τ₂ ≤ ω₃ →
    ¬ HintedMv.Conjecture512 (AchievesUMvHinted τ₁ τ₂) ω₂ ω₃ τ₁ τ₂

/-! ### Section 1, the introduction: Theorems 1 to 4 -/

/-- **Theorem 1**: "Let N ≥ D^18, let X ∈ ℤ^{N×D} and Y ∈ ℤ^{D×N} have entries of absolute
value N^{O(1)}, and let W be any set of |W| ≤ N²/√D positions.  The entries (XY)[I,J], (I,J) ∈ W,
can be computed deterministically in O(N²/D^{0.063}) operations on O(log N)-bit integers.  More
generally, for every ε < 0.1204 and every κ > 0 there is a γ > 0 such that, whenever D ≤ N^ε
and |W| ≤ N²/D^κ, the task takes O(N²/D^γ) operations."

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, and in the last sentence also
`N ≥ 1` (see `WantedBelow`). -/
def Theorem_1 : Prop :=
  (∀ c₀ : ℕ, ∃ (P : List Instr) (b : ℕ) (C : ℝ),
    Solves (thinProduct []) P b
      (fun x => 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N ∧ (x.W.length : ℝ) ≤ (x.N : ℝ) ^ 2 / Real.sqrt x.D ∧
        x.U = x.N ^ c₀)
      (fun x => C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (0.063 : ℝ)))) ∧
  WantedBelow 0.1204

/-- **Theorem 2**, the deterministic half: "On a word RAM with O(log n)-bit words,
deterministic algorithms solve the following problems, where all numbers in the input are integers
of absolute value n^{O(1)}: Exact Triangle on n-vertex graphs in O(n^{2.9983}) time, APSP on
directed n-vertex graphs with no negative cycles in O(n^{2.9995}) time, the (min,+)-product of two
n × n matrices in O(n^{2.9995}) time, and 3SUM on n numbers in O(n^{1.9992}) time."  (For APSP and
the (min,+)-product, Theorem 22 prints the smaller exponent 2.99942: `Theorem_22_second`.)

NOTE.  Here Exact Triangle has the tripartite form of Section 3.2, with `n` vertices per part; for
`n`-vertex graphs see `Theorem_2_graphs`. -/
def Theorem_2 : Prop :=
  SolvedInTime EndStatement.ExactTriangle 2.9983 0 ∧
  SolvedInTime EndStatement.APSP 2.9995 0 ∧
  SolvedInTime EndStatement.MinPlusProduct 2.9995 0 ∧
  SolvedInTime EndStatement.ThreeSum 1.9992 0

/-- **Theorem 2**, first line, as printed: "Exact Triangle on n-vertex graphs in
O(n^{2.9983}) time". -/
def Theorem_2_graphs : Prop :=
  SolvedInTime GraphExactTriangle 2.9983 0

/-- **Theorem 3**: "Let N ≥ D^18, and let X ∈ ℤ^{N×D}, Y ∈ ℤ^{D×N} have entries of absolute
value N^{O(1)}. The pair (X,Y) can be preprocessed deterministically in O(N²/D^{0.063}) time [...].
After this, any single entry (XY)[I,J] can be computed deterministically in O(D^{0.437}) time [...].
More generally, for every ε < 0.1204 and every q > 0 there is a γ > 0 such that, whenever D ≤ N^ε,
the pair can be preprocessed in O(N²/D^γ) time, after which any single entry can be computed in
O(D^q) time."  The first part is `Corollary_26`.

NOTE.  The departures are those of the two definitions: `D ≥ 1` in the first part; `D ≥ 1` and
`N ≥ 1` in the second; and in both the space is bounded like the time, while the theorem speaks of
time only. -/
def Theorem_3 : Prop :=
  Corollary_26 ∧ DataStructureBelow 0.1204

/-- **Theorem 4**: "The v-hinted Mv, Mv-hinted Mv, and uMv-hinted uMv conjectures of
[vdBNS19] [...] are refuted in the regime of thin hints.  For hint dimension t = n^τ with 0 < τ <
1/18, the phase after the hint takes O(n^{2−0.063τ}) time and the phase after the vector
O(n^{1+0.437τ}) time [...]. Correspondingly, the uMv version [...] fails for τ₁ < τ₂/18.  All three
fail, with smaller savings, for every τ < 0.1204 (for the uMv version, τ₁ < 0.1204 τ₂)."  The three
parts follow the sentences of the theorem.  (The first contains also the running times of the uMv
version, which are printed in Corollary 40 only; the second follows from the third.)

NOTE.  For the uMv version `τ₂ < 1` is assumed; see the NOTE at `Corollary_40_times`. -/
def Theorem_4 : Prop :=
  Corollary_40_times ∧ Corollary_40_fail (1 / 18) ∧ Corollary_40_fail 0.1204

end Items

end ThreeSumApsp.WordRam

end WordRamItems

end
end

section

/-!
# A polynomial bound in the parameters fits in a word

The running-time claims hold at every word size W ≥ b (log₂ p₁ + ⋯ + log₂ p_r + 1), where p₁, …, p_r
are the parameters of the instance and the slope b is chosen with the program (`Admissible`).  A
light program states its limits as a polynomial in the parameters,
`polyBound s k params` = 2^s ((p₁ + 1) ⋯ (p_r + 1))^k.

The main fact is `polyBound_le`: this bound is at most 2^W as soon as b ≥ s + k r + k.  Each factor
p + 1 is at most 2^(log₂ p + 1) (`prod_succ_le`), so with S the sum of the logarithms the bound is
at most 2^(s + k (S + r)), and s + k (S + r) ≤ (s + k r + k) (S + 1) ≤ W.
-/

@[expose] public section

namespace Light

open ThreeSumApsp.WordRam

/-- The bound 2^s · ((p₁ + 1) (p₂ + 1) ⋯)^k in the parameters of an instance. -/
def polyBound (s k : ℕ) (params : List ℕ) : ℕ := 2 ^ s * ((params.map (· + 1)).prod) ^ k

private theorem prod_succ_le (params : List ℕ) :
    (params.map (· + 1)).prod ≤ 2 ^ ((params.map Nat.log2).sum + params.length) := by
  induction params with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    calc (p + 1) * (ps.map (· + 1)).prod
        ≤ 2 ^ (p.log2 + 1) * 2 ^ ((ps.map Nat.log2).sum + ps.length) :=
          Nat.mul_le_mul Nat.lt_log2_self ih
      _ = 2 ^ (p.log2 + (ps.map Nat.log2).sum + (ps.length + 1)) := by
          rw [← pow_add]
          congr 1
          omega

/-- At an admissible word size, words have room for a polynomial bound in the parameters, if the
slope is large enough. -/
theorem polyBound_le {b W s k r : ℕ} {params : List ℕ} (h : Admissible b params W)
    (hr : params.length ≤ r) (hb : s + k * r + k ≤ b) : polyBound s k params ≤ 2 ^ W := by
  set S := (params.map Nat.log2).sum
  have hexp : s + (S + params.length) * k ≤ W :=
    calc s + (S + params.length) * k ≤ s + (S + r) * k := by gcongr
      -- the difference is s S + k r S + k
      _ ≤ (s + k * r + k) * (S + 1) := Nat.le.intro (k := s * S + k * r * S + k) (by ring)
      _ ≤ b * (S + 1) := Nat.mul_le_mul_right _ hb
      _ ≤ W := h
  calc polyBound s k params ≤ 2 ^ s * (2 ^ (S + params.length)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_succ_le params) k)
    _ = 2 ^ (s + (S + params.length) * k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hexp

/-- The bound is positive. -/
theorem one_le_polyBound (s k : ℕ) (params : List ℕ) : 1 ≤ polyBound s k params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_pos (by positivity) (by positivity)

/-- The bound grows with its first parameter. -/
theorem polyBound_cons_le {p p' : ℕ} (h : p ≤ p') (s k : ℕ) (params : List ℕ) :
    polyBound s k (p :: params) ≤ polyBound s k (p' :: params) := by
  simp only [polyBound, List.map_cons, List.prod_cons]
  gcongr

/-- The bound grows with its two exponents. -/
theorem polyBound_mono {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (params : List ℕ) :
    polyBound s k params ≤ polyBound s' k' params := by
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right this hk)

/-- A number that is at most A (n + 1)^e with e ≤ k has a bound of this form in n. -/
theorem le_polyBound_of_le_pow {n A s m e k : ℕ} (he : e ≤ k) (h : m ≤ A * (n + 1) ^ e) :
    m ≤ polyBound (s + Nat.size A) k [n] := by
  have hA : A ≤ 2 ^ (s + Nat.size A) :=
    (Nat.lt_size_self A).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : (n + 1) ^ e ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) he
  have hbound : polyBound (s + Nat.size A) k [n] = 2 ^ (s + Nat.size A) * (n + 1) ^ k := by
    simp [polyBound]
  rw [hbound]
  exact h.trans (Nat.mul_le_mul hA hn)

/-- A bound in two parameters is a bound in n, of twice the degree, if both are at most n. -/
theorem polyBound_pair_le {s k p₁ p₂ n : ℕ} (h₁ : p₁ ≤ n) (h₂ : p₂ ≤ n) :
    polyBound s k [p₁, p₂] ≤ polyBound s (2 * k) [n] := by
  have hprod : (p₁ + 1) * (p₂ + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hpair : polyBound s k [p₁, p₂] = 2 ^ s * ((p₁ + 1) * (p₂ + 1)) ^ k := by simp [polyBound]
  have hone : polyBound s (2 * k) [n] = 2 ^ s * ((n + 1) * (n + 1)) ^ k := by
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← pow_two, ← pow_mul]
  rw [hpair, hone]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod k)

/-- A power of two times the bound is a bound of the same form. -/
theorem polyBound_mul (s s' k : ℕ) (params : List ℕ) :
    2 ^ s' * polyBound s k params = polyBound (s' + s) k params := by
  simp only [polyBound, pow_add, mul_assoc]

/-- The sum of two numbers with such bounds has such a bound. -/
theorem add_le_polyBound {a b s s' k k' : ℕ} {params : List ℕ} (ha : a ≤ polyBound s k params)
    (hb : b ≤ polyBound s' k' params) : a + b ≤ polyBound (1 + (s + s')) (k + k') params := by
  have ha' := ha.trans (polyBound_mono (Nat.le_add_right s s') (Nat.le_add_right k k') params)
  have hb' := hb.trans (polyBound_mono (Nat.le_add_left s' s) (Nat.le_add_left k' k) params)
  rw [← polyBound_mul]
  omega

end Light

end
end

section

/-!
# Theorem 21(b): Negative Triangle reduces to Exact Triangle

[VW13, Theorem 3.3] in the form needed for Theorem 21(b): one question about a negative triangle
becomes `O(log U)` questions about a zero triangle.  Shifting the weights turns "the triangle is
negative" into `x + y < v` for natural numbers (`S_neg_iff`).  Let the gap at level `ℓ` be
`⌊2v/2^ℓ⌋ - ⌊2x/2^ℓ⌋ - ⌊2y/2^ℓ⌋` (`prefixGap`).  If `x + y < v`, the gap at level 0 is
`2(v - x - y) ≥ 2`, which is why the numbers are doubled; from one level to the next a gap of at
least 4 stays at least 2, and the gap is below 2 once `2^ℓ > v`.  So at some level the gap is
exactly 2 or exactly 3, and conversely a gap of at least 2 gives `x + y < v`
(`lt_iff_exists_prefixGap`).  "The gap is `e`" is an exact condition on a triangle (`negToExact`,
`negToExact_isZeroTriangle_iff`).  Together: `hasNegativeTriangle_iff` and
`theorem_21b_negative_to_exact`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace Theorem21

/-- The gap at level `ℓ`: the difference `⌊2v/2^ℓ⌋ - ⌊2x/2^ℓ⌋ - ⌊2y/2^ℓ⌋` of the prefixes of `2v`,
`2x` and `2y`. -/
private def prefixGap (x y v ℓ : ℕ) : ℤ :=
  ((2 * v / 2 ^ ℓ : ℕ) : ℤ) - ((2 * x / 2 ^ ℓ : ℕ) : ℤ) - ((2 * y / 2 ^ ℓ : ℕ) : ℤ)

/-- A gap of at least 2 gives `x + y < v`: with `X`, `Y`, `V` for the three prefixes,
`2x + 2y < (X + Y + 2) 2^ℓ ≤ V 2^ℓ ≤ 2v`. -/
private theorem add_lt_of_two_le_prefixGap {x y v ℓ : ℕ} (h : 2 ≤ prefixGap x y v ℓ) :
    x + y < v := by
  unfold prefixGap at h
  have hpos : 0 < 2 ^ ℓ := Nat.pow_pos (by norm_num)
  have hV := Nat.mul_div_le (2 * v) (2 ^ ℓ)
  have hX := Nat.div_add_mod (2 * x) (2 ^ ℓ)
  have hXrem := Nat.mod_lt (2 * x) hpos
  have hY := Nat.div_add_mod (2 * y) (2 ^ ℓ)
  have hYrem := Nat.mod_lt (2 * y) hpos
  have hmul : 2 ^ ℓ * (2 * x / 2 ^ ℓ + 2 * y / 2 ^ ℓ + 2) ≤ 2 ^ ℓ * (2 * v / 2 ^ ℓ) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_add] at hmul
  omega

/-- A gap of at least 2 needs `2^ℓ ≤ v`: the prefix `V` of `2v` is at least 2, so
`2 · 2^ℓ ≤ V 2^ℓ ≤ 2v`. -/
private theorem pow_le_of_two_le_prefixGap {x y v ℓ : ℕ} (h : 2 ≤ prefixGap x y v ℓ) :
    2 ^ ℓ ≤ v := by
  unfold prefixGap at h
  have hX := Int.natCast_nonneg (2 * x / 2 ^ ℓ)
  have hY := Int.natCast_nonneg (2 * y / 2 ^ ℓ)
  have hV := Nat.mul_div_le (2 * v) (2 ^ ℓ)
  have hmul : 2 ^ ℓ * 2 ≤ 2 ^ ℓ * (2 * v / 2 ^ ℓ) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A gap of at least 4 leaves a gap of at least 2 at the next level: a prefix at level `ℓ + 1` is
half the prefix at level `ℓ`, rounded down, so the new gap is at least `(4 - 1)/2`. -/
private theorem two_le_prefixGap_succ {x y v ℓ : ℕ} (h : 4 ≤ prefixGap x y v ℓ) :
    2 ≤ prefixGap x y v (ℓ + 1) := by
  unfold prefixGap at h ⊢
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

/-- Climbing from a level at which the gap is at least 2, the first level at which the gap is below
4 has gap 2 or 3.  There is such a level, because a gap of at least 2 needs `2^ℓ ≤ v`. -/
private theorem exists_prefixGap_eq {x y v ℓ : ℕ} (h : 2 ≤ prefixGap x y v ℓ) :
    ∃ ℓ' : ℕ, prefixGap x y v ℓ' = 2 ∨ prefixGap x y v ℓ' = 3 := by
  induction hk : v + 1 - ℓ generalizing ℓ with
  | zero =>
    -- The level cannot be above `v`, since `ℓ < 2^ℓ ≤ v`.
    have hle := pow_le_of_two_le_prefixGap h
    have hlt : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    omega
  | succ k ih =>
    by_cases h4 : 4 ≤ prefixGap x y v ℓ
    · exact ih (two_le_prefixGap_succ h4) (by omega)
    · exact ⟨ℓ, by omega⟩

/-- For Theorem 21(b), after [VW13, Proposition 3.4]: whether a triangle has negative weight is
expressed by O(log U) equations between binary prefixes of the shifted weights.
One way to write this: for natural numbers with `v < 2^L`, `x + y < v` if and only if
at one of the levels `ℓ < L` the gap `⌊2v/2^ℓ⌋ - ⌊2x/2^ℓ⌋ - ⌊2y/2^ℓ⌋` is exactly 2 or exactly 3.
(This form need not be literally the one of [VW13].) -/
private theorem lt_iff_exists_prefixGap {x y v L : ℕ} (hL : v < 2 ^ L) :
    x + y < v ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧ prefixGap x y v ℓ = e := by
  constructor
  · intro h
    -- At level 0 the gap is `2(v - x - y) ≥ 2`.
    have hzero : 2 ≤ prefixGap x y v 0 := by
      simp only [prefixGap, pow_zero, Nat.div_one]
      omega
    obtain ⟨ℓ, hℓ⟩ := exists_prefixGap_eq hzero
    have hle : 2 ^ ℓ ≤ v := pow_le_of_two_le_prefixGap (x := x) (y := y) (by omega)
    exact ⟨ℓ, (Nat.pow_lt_pow_iff_right (by norm_num)).mp (hle.trans_lt hL), _, hℓ, rfl⟩
  · rintro ⟨ℓ, -, e, he, h⟩
    exact add_lt_of_two_le_prefixGap (ℓ := ℓ) (by omega)

/-- The Exact Triangle instance for the level `ℓ` and the exact value `e`.  The weights `w(a,b)`,
`w(b,c)` and `w(a,c)` in `[-U, U]` are first shifted to the natural numbers `x = w(a,b) + U`,
`y = w(b,c) + U` and `v = 2U - w(a,c)`, so that the triangle is negative exactly if `x + y < v`;
then `x` and `y` are replaced by the prefixes `⌊2x/2^ℓ⌋` and `⌊2y/2^ℓ⌋`, and `v` by `e - ⌊2v/2^ℓ⌋`.
-/
def negToExact (U ℓ : ℕ) (e : ℤ) : (ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ) :=
  (fun wAB => ((2 * (wAB + U).toNat / 2 ^ ℓ : ℕ) : ℤ),
    fun wBC => ((2 * (wBC + U).toNat / 2 ^ ℓ : ℕ) : ℤ),
    fun wAC => e - ((2 * (2 * U - wAC).toNat / 2 ^ ℓ : ℕ) : ℤ))

/-- The weights of these instances are at most `6U` in absolute value. -/
private theorem negToExact_bound (U ℓ : ℕ) (hU : 1 ≤ U) (e : ℤ) (he : e = 2 ∨ e = 3) (x : ℤ)
    (hx : |x| ≤ (U : ℤ)) :
    |(negToExact U ℓ e).1 x| ≤ 6 * (U : ℤ) ∧ |(negToExact U ℓ e).2.1 x| ≤ 6 * (U : ℤ) ∧
      |(negToExact U ℓ e).2.2 x| ≤ 6 * (U : ℤ) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hxy := Nat.div_le_self (2 * (x + U).toNat) (2 ^ ℓ)
  have hv := Nat.div_le_self (2 * (2 * U - x).toNat) (2 ^ ℓ)
  simp only [negToExact, abs_le]
  generalize 2 * (x + U).toNat / 2 ^ ℓ = q at hxy ⊢
  generalize 2 * (2 * U - x).toNat / 2 ^ ℓ = r at hv ⊢
  omega

/-- A triangle has weight zero in the instance for `ℓ` and `e` exactly if the gap at level `ℓ` is
`e`. -/
private theorem negToExact_isZeroTriangle_iff {n : ℕ} (T : TriangleInstance ℤ n) (U ℓ : ℕ) (e : ℤ)
    (a b c : Fin n) :
    (T.mapWeights (negToExact U ℓ e)).IsZeroTriangle a b c ↔
      prefixGap (T.wAB a b + U).toNat (T.wBC b c + U).toNat (2 * U - T.wAC a c).toNat ℓ = e := by
  simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleInstance.mapWeights,
    negToExact, prefixGap]
  constructor <;> intro h <;> linarith [h]

/-- A triangle is negative exactly if the shifted weights satisfy `x + y < v`. -/
private theorem S_neg_iff {n : ℕ} (T : TriangleInstance ℤ n) (U : ℕ)
    (hT : T.WeightsBoundedBy (U : ℤ)) (a b c : Fin n) :
    T.S a b c < 0 ↔
      (T.wAB a b + U).toNat + (T.wBC b c + U).toNat < (2 * U - T.wAC a c).toNat := by
  obtain ⟨hTAB, hTBC, hTAC⟩ := hT
  have hAB := abs_le.mp (hTAB a b)
  have hBC := abs_le.mp (hTBC b c)
  have hAC := abs_le.mp (hTAC a c)
  simp only [TriangleInstance.S]
  omega

/-- The reduction of [VW13, Theorem 3.3], for weights in `[-U, U]` with `3U < 2^L`: there is a
negative triangle if and only if, at one of the levels `ℓ < L` and for `e = 2` or `e = 3`, the
instance made of the prefixes has a zero triangle. -/
theorem hasNegativeTriangle_iff {n U L : ℕ} (T : TriangleInstance ℤ n)
    (hT : T.WeightsBoundedBy (U : ℤ)) (hL : 3 * U < 2 ^ L) :
    T.HasNegativeTriangle ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧
      (T.mapWeights (negToExact U ℓ e)).HasZeroTriangle := by
  have hv (a c : Fin n) : (2 * U - T.wAC a c).toNat < 2 ^ L := by
    obtain ⟨-, -, hTAC⟩ := hT
    have := abs_le.mp (hTAC a c)
    omega
  constructor
  · rintro ⟨a, b, c, h⟩
    obtain ⟨ℓ, hℓ, e, he, hgap⟩ :=
      (lt_iff_exists_prefixGap (hv a c)).1 ((S_neg_iff T U hT a b c).1 h)
    exact ⟨ℓ, hℓ, e, he, a, b, c, (negToExact_isZeroTriangle_iff T U ℓ e a b c).2 hgap⟩
  · rintro ⟨ℓ, hℓ, e, he, a, b, c, h⟩
    exact ⟨a, b, c, (S_neg_iff T U hT a b c).2 ((lt_iff_exists_prefixGap (hv a c)).2
      ⟨ℓ, hℓ, e, he, (negToExact_isZeroTriangle_iff T U ℓ e a b c).1 h⟩)⟩

/-- The list of the instances for all levels `ℓ < L` and `e = 2` or `e = 3`. -/
private def negToExactList (U L : ℕ) : List ((ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ)) :=
  (List.range L).map (negToExact U · 2) ++ (List.range L).map (negToExact U · 3)

private theorem mem_negToExactList {U L : ℕ} {f : (ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ)} :
    f ∈ negToExactList U L ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧ negToExact U ℓ e = f := by
  simp only [negToExactList, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩)
    exacts [⟨ℓ, hℓ, 2, .inl rfl, rfl⟩, ⟨ℓ, hℓ, 3, .inr rfl, rfl⟩]
  · rintro ⟨ℓ, hℓ, e, rfl | rfl, rfl⟩
    exacts [.inl ⟨ℓ, hℓ, rfl⟩, .inr ⟨ℓ, hℓ, rfl⟩]

end Theorem21

/-- The combinatorial content of [VW13, Theorem 3.3] in the form needed for **Theorem 21(b)**:
whether an instance with weights in `[−U, U]` has a negative triangle is decided by asking
`O(log U)` times whether there is a zero triangle, each time after changing the weights, edge by
edge, to numbers of absolute value `O(U)`.  The instances are obtained from the given one by
applying to each weight a function that depends only on `U`, on the number of the instance and on
which of the three parts' pairs the edge joins.  There are at most `2⌊log₂ U⌋ + 6` of them, and
their weights are at most `6U` in absolute value. -/
theorem theorem_21b_negative_to_exact (U : ℕ) (hU : 1 ≤ U) :
    ∃ L : List ((ℤ → ℤ) × (ℤ → ℤ) × (ℤ → ℤ)),
      L.length ≤ 2 * Nat.log 2 U + 6 ∧
      (∀ fAB fBC fAC, (fAB, fBC, fAC) ∈ L → ∀ x : ℤ, |x| ≤ (U : ℤ) →
        |fAB x| ≤ 6 * (U : ℤ) ∧ |fBC x| ≤ 6 * (U : ℤ) ∧ |fAC x| ≤ 6 * (U : ℤ)) ∧
      ∀ (n : ℕ) (T : TriangleInstance ℤ n), T.WeightsBoundedBy (U : ℤ) →
        (T.HasNegativeTriangle ↔ ∃ f ∈ L, (T.mapWeights f).HasZeroTriangle) := by
  -- The levels `ℓ < ⌊log₂ U⌋ + 3` are enough, because `3U < 4 · 2^{⌊log₂ U⌋ + 1}`.
  have hlevels : 3 * U < 2 ^ (Nat.log 2 U + 3) := by
    have hlog : U < 2 ^ (Nat.log 2 U + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
    rw [pow_add] at hlog ⊢
    omega
  refine ⟨Theorem21.negToExactList U (Nat.log 2 U + 3), ?_, ?_, ?_⟩
  · simp only [Theorem21.negToExactList, List.length_append, List.length_map, List.length_range]
    omega
  · intro fAB fBC fAC hf x hx
    obtain ⟨ℓ, -, e, he, hfe⟩ := Theorem21.mem_negToExactList.1 hf
    have hbound := Theorem21.negToExact_bound U ℓ hU e he x hx
    rwa [hfe] at hbound
  · intro n T hT
    rw [Theorem21.hasNegativeTriangle_iff T hT hlevels]
    constructor
    · rintro ⟨ℓ, hℓ, e, he, h⟩
      exact ⟨_, Theorem21.mem_negToExactList.2 ⟨ℓ, hℓ, e, he, rfl⟩, h⟩
    · rintro ⟨f, hf, h⟩
      obtain ⟨ℓ, hℓ, e, he, rfl⟩ := Theorem21.mem_negToExactList.1 hf
      exact ⟨ℓ, hℓ, e, he, h⟩

end ThreeSumApsp

end
end

section

/-!
# Theorem 17, first step: hashing modulo a prime

The first step of the proof of Theorem 17 reduces the weights modulo a prime `p` in the range
`[√D/2, √D)` with few false positives.

* **Counting.**  The number of triples with `S(a,b,c) ≡ 0 (mod p)` is `F(p) + Z₀`
  (`TriangleInstance.countZeroMod_eq`), and it can be read off the product of two matrices over
  `ℤ[x]/(x^p − 1)` (`TriangleInstance.coeff_matP_mul_matQ`,
  `TriangleInstance.F_add_Z₀_eq_sum_coeff`).  There are fewer than `√D` primes in the range
  (`card_primesInRange_lt`).
* **Selecting.**  The prime with the smallest count exists
  (`TriangleInstance.exists_isSelectedPrime`) and has the fewest false positives
  (`TriangleInstance.IsSelectedPrime.F_le`).
* **The bound on `F(p)`**, `TriangleInstance.F_le_of_le_card_primesInRange` and
  `TriangleInstance.exists_F_le`.  A triple is a false positive of at most `log_{√D/2}(3n^ν)` primes
  in the range (`TriangleInstance.card_falsePositive_primes_le`), so the numbers `F(q)` add up to at
  most `n³` times that (`TriangleInstance.sum_F_le`); there are `Ω(√D/log D)` primes in the range
  (`exists_le_card_primesInRange`); `F(p)` is at most the average
  (`TriangleInstance.IsSelectedPrime.F_mul_card_le_sum`); and `log D ≤ 4 log(√D/2)`
  (`log_le_four_mul_log_sqrt_div_two`).  The constant of the bound has a name,
  `Hashing.falsePositiveConst`.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ### The primes in the range -/

/-- Proof of Theorem 17, "a prime p ∈ [√D/2, √D)": the primes in the range are the primes `p` with
`√D/2 ≤ p < √D`.  (The bound `p < D` in the definition excludes none of them.) -/
theorem mem_primesInRange {D p : ℕ} :
    p ∈ primesInRange D ↔ p.Prime ∧ Real.sqrt D / 2 ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D := by
  unfold primesInRange
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  -- From `p < √D` we get `p ≤ p² < D`.
  have hsq : p ^ 2 < D := by exact_mod_cast (Real.lt_sqrt (Nat.cast_nonneg p)).1 h.2.2
  exact (Nat.le_self_pow two_ne_zero p).trans_lt hsq

/-! ### The ring `ℤ[x]/(x^p − 1)` -/

open Polynomial in
/-- Proof of Theorem 17: "the ring ℤ[x]/(x^p − 1)".  (`Polynomial.C 1` is the constant polynomial
1.) -/
abbrev CyclicRing (p : ℕ) : Type := AdjoinRoot ((X : ℤ[X]) ^ p - C 1)

namespace CyclicRing

open Polynomial

variable {p : ℕ}

/-- The element `x` of `ℤ[x]/(x^p − 1)`. -/
noncomputable def x (p : ℕ) : CyclicRing p := AdjoinRoot.root _

/-- Proof of Theorem 17: "the coefficient of x^r" in an element `z` of `ℤ[x]/(x^p − 1)`, for `0 ≤ r
< p`, as a linear map: the coefficient of `x^r` in the unique polynomial of degree less than `p`
that represents `z` (Mathlib's `AdjoinRoot.modByMonicHom` gives that polynomial; it asks for the
fact that `x^p − 1` is monic, which holds as `p ≠ 0`). -/
noncomputable def coeff (hp : p ≠ 0) (r : ℕ) : CyclicRing p →ₗ[ℤ] ℤ :=
  lcoeff ℤ r ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (1 : ℤ) hp)

/-- The coefficient, in terms of the representing polynomial. -/
theorem coeff_apply (hp : p ≠ 0) (r : ℕ) (z : CyclicRing p) :
    coeff hp r z = (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (1 : ℤ) hp) z).coeff r :=
  rfl

/-- In `ℤ[x]/(x^p − 1)` we have `x^p = 1`. -/
private theorem x_pow_self (p : ℕ) : x p ^ p = 1 := by
  have h : AdjoinRoot.mk ((X : ℤ[X]) ^ p - C 1) ((X : ℤ[X]) ^ p - C 1) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one] at h
  exact sub_eq_zero.1 h

/-- The coefficient of `x^r` in the power `x^k` of `ℤ[x]/(x^p − 1)` is 1 if `r = k mod p` and 0
otherwise. -/
theorem coeff_x_pow (hp : p ≠ 0) (k r : ℕ) :
    coeff hp r (x p ^ k) = if r = k % p then 1 else 0 := by
  have hred : x p ^ k = x p ^ (k % p) := by
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, x_pow_self, one_pow, one_mul]
  have hdeg : ((X : ℤ[X]) ^ (k % p)).degree < ((X : ℤ[X]) ^ p - C 1).degree := by
    rw [degree_X_pow, degree_X_pow_sub_C (Nat.pos_of_ne_zero hp)]
    exact_mod_cast Nat.mod_lt k (Nat.pos_of_ne_zero hp)
  rw [coeff_apply, hred, x, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (monic_X_pow_sub_C (1 : ℤ) hp)).2 hdeg, coeff_X_pow]

end CyclicRing

/-- A number `r < p` is the sum of the residues of `u` and `v` in `{0, …, p − 1}`, reduced modulo
`p`, exactly if `u + v ≡ r`. -/
private theorem eq_add_toNat_emod_iff {p r : ℕ} (hp : p ≠ 0) (hr : r < p) (u v : ℤ) :
    r = ((u % (p : ℤ)).toNat + (v % (p : ℤ)).toNat) % p ↔ u + v ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  rw [← Int.natCast_inj, Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr),
    eq_comm]
  push_cast
  rw [Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp),
    Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp),
    ← Int.add_emod]

/-! ### Counting the triples with `S(a,b,c) ≡ 0 (mod p)` -/

namespace TriangleInstance

variable {n : ℕ} (T : TriangleInstance ℤ n)

/-- Proof of Theorem 17: "A false positive of p is a triple (a,b,c) with S(a,b,c) ≠ 0 and p ∣
S(a,b,c)". -/
def IsFalsePositive (p : ℕ) (t : Fin n × Fin n × Fin n) : Prop :=
  T.S t.1 t.2.1 t.2.2 ≠ 0 ∧ (p : ℤ) ∣ T.S t.1 t.2.1 t.2.2

open Classical in
/-- Proof of Theorem 17: "let F(p) denote the number of false positives of p". -/
noncomputable def F (p : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n => T.IsFalsePositive p t).card

open Classical in
/-- Proof of Theorem 17: "Z₀, the number of zero triangles". -/
noncomputable def Z₀ : ℕ :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n => T.IsZeroTriangle t.1 t.2.1 t.2.2).card

/-- Proof of Theorem 17: "This number is the number of false positives F(p) plus Z₀, the number of
zero triangles, which does not depend on p." -/
theorem countZeroMod_eq (p : ℕ) : T.countZeroMod p = T.F p + T.Z₀ := by
  classical
  simp only [countZeroMod, F, Z₀, Finset.card_filter, ← Finset.sum_add_distrib]
  -- A triple with `p ∣ S(a,b,c)` is a zero triangle or a false positive, and not both.
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h0 : T.S t.1 t.2.1 t.2.2 = 0 <;>
    simp [IsFalsePositive, IsZeroTriangle, Int.modEq_zero_iff_dvd, h0]

/-- Proof of Theorem 17: "let P[a,c] := x^{w(a,c) mod p}", a matrix over `ℤ[x]/(x^p − 1)`.  `w mod
p` is the residue in `{0, …, p − 1}`. -/
noncomputable def matP (p : ℕ) : Matrix (Fin n) (Fin n) (CyclicRing p) :=
  Matrix.of fun a c => CyclicRing.x p ^ (T.wAC a c % (p : ℤ)).toNat

/-- Proof of Theorem 17: "and Q[c,b] := x^{w(b,c) mod p}". -/
noncomputable def matQ (p : ℕ) : Matrix (Fin n) (Fin n) (CyclicRing p) :=
  Matrix.of fun c b => CyclicRing.x p ^ (T.wBC b c % (p : ℤ)).toNat

/-- Proof of Theorem 17: "the coefficient of x^r in (PQ)[a,b] is the number of c ∈ C with w(a,c) +
w(b,c) ≡ r (mod p)". -/
theorem coeff_matP_mul_matQ {p : ℕ} (hp : p ≠ 0) (a b : Fin n) (r : ℕ) (hr : r < p) :
    CyclicRing.coeff hp r ((T.matP p * T.matQ p) a b) =
      ((Finset.univ.filter fun c : Fin n =>
        T.wAC a c + T.wBC b c ≡ (r : ℤ) [ZMOD (p : ℤ)]).card : ℤ) := by
  classical
  -- `(PQ)[a,b]` is the sum over `c` of `x^(w(a,c) mod p + w(b,c) mod p)`, and the coefficient of
  -- `x^r` in each term is 1 or 0.
  rw [Matrix.mul_apply]
  simp only [matP, matQ, Matrix.of_apply, ← pow_add]
  rw [map_sum]
  simp only [CyclicRing.coeff_x_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [eq_add_toNat_emod_iff hp hr]

/-- Proof of Theorem 17: "then F(p) + Z₀ is the sum over the pairs (a,b) ∈ A × B of the coefficient
of x^{−w(a,b) mod p} in (PQ)[a,b]". -/
theorem F_add_Z₀_eq_sum_coeff {p : ℕ} (hp : p ≠ 0) :
    ((T.F p + T.Z₀ : ℕ) : ℤ) =
      ∑ a : Fin n, ∑ b : Fin n,
        CyclicRing.coeff hp ((-T.wAB a b) % (p : ℤ)).toNat ((T.matP p * T.matQ p) a b) := by
  classical
  rw [← countZeroMod_eq]
  unfold countZeroMod
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcast := Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp) (-T.wAB a b)
  rw [T.coeff_matP_mul_matQ hp a b _ (Int.toNat_emod_lt (Nat.pos_of_ne_zero hp) _),
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  -- `S(a,b,c) ≡ 0` says the same as `w(a,c) + w(b,c) ≡ -w(a,b)`, and `-w(a,b)` is congruent to its
  -- residue.
  have hres : (-T.wAB a b) % (p : ℤ) ≡ -T.wAB a b [ZMOD (p : ℤ)] := Int.mod_modEq _ _
  have hiff : T.S a b c ≡ 0 [ZMOD (p : ℤ)] ↔
      T.wAC a c + T.wBC b c ≡ ((((-T.wAB a b) % (p : ℤ)).toNat : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    rw [hcast, show T.wAC a c + T.wBC b c ≡ (-T.wAB a b) % (p : ℤ) [ZMOD (p : ℤ)] ↔
        T.wAC a c + T.wBC b c ≡ -T.wAB a b [ZMOD (p : ℤ)] from
      ⟨fun h => h.trans hres, fun h => h.trans hres.symm⟩,
      Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show 0 - T.S a b c = -T.wAB a b - (T.wAC a c + T.wBC b c) by
        simp only [S]; ring]
  simp only [hiff]

end TriangleInstance

/-- Proof of Theorem 17: "the fewer than √D primes in the range". -/
theorem card_primesInRange_lt (D : ℕ) (hD : 16 ≤ D) :
    ((primesInRange D).card : ℝ) < Real.sqrt D := by
  have hpos : 0 < Real.sqrt D := by linarith [Real.four_le_sqrt_natCast_of_sixteen_le hD]
  -- The primes in the range are among the numbers `1, …, ⌈√D⌉ - 1`.
  have hsub : primesInRange D ⊆ Finset.Ico 1 ⌈Real.sqrt D⌉₊ := by
    intro p hp
    obtain ⟨hprime, -, hlt⟩ := mem_primesInRange.1 hp
    exact Finset.mem_Ico.2 ⟨hprime.one_lt.le, Nat.lt_ceil.2 hlt⟩
  have hcard : (primesInRange D).card + 1 ≤ ⌈Real.sqrt D⌉₊ := by
    have hle := Finset.card_le_card hsub
    have hone : 1 ≤ ⌈Real.sqrt D⌉₊ := Nat.one_le_ceil_iff.2 hpos
    rw [Nat.card_Ico] at hle
    omega
  have hcast : ((primesInRange D).card : ℝ) + 1 ≤ (⌈Real.sqrt D⌉₊ : ℝ) := by exact_mod_cast hcard
  linarith [Nat.ceil_lt_add_one hpos.le]

/-! ### Selecting the prime -/

namespace TriangleInstance

variable {n D p : ℕ} {κ : ℝ} (T : TriangleInstance ℤ n)

/-- Proof of Theorem 17.  There is a prime to select. -/
theorem exists_isSelectedPrime (D : ℕ) (hD : 16 ≤ D) : ∃ p, T.IsSelectedPrime D p := by
  obtain ⟨q, hq⟩ :=
    Nat.exists_prime_half_le_and_lt (Real.sqrt D) (Real.four_le_sqrt_natCast_of_sixteen_le hD)
  exact Finset.exists_min_image (primesInRange D) T.countZeroMod ⟨q, mem_primesInRange.2 hq⟩

/-- Proof of Theorem 17: "We select the prime with the smallest count, which is also the prime with
the fewest false positives". -/
theorem IsSelectedPrime.F_le {T : TriangleInstance ℤ n} (hp : T.IsSelectedPrime D p) :
    ∀ q ∈ primesInRange D, T.F p ≤ T.F q := by
  intro q hq
  have h := hp.2 q hq
  rw [countZeroMod_eq, countZeroMod_eq] at h
  omega

/-! ### The bound on the number of false positives of the selected prime -/

/-- Proof of Theorem 17: "|S(a,b,c)| ≤ 3n^ν". -/
theorem abs_S_le (hT : T.WeightsPolyBounded κ) (a b c : Fin n) :
    ((|T.S a b c| : ℤ) : ℝ) ≤ 3 * (n : ℝ) ^ κ := by
  obtain ⟨hAB, hBC, hAC⟩ := hT
  have habs : |T.S a b c| ≤ |T.wAB a b| + |T.wBC b c| + |T.wAC a c| := abs_add_three _ _ _
  have hcast : ((|T.S a b c| : ℤ) : ℝ)
      ≤ ((|T.wAB a b| : ℤ) : ℝ) + ((|T.wBC b c| : ℤ) : ℝ) + ((|T.wAC a c| : ℤ) : ℝ) := by
    exact_mod_cast habs
  linarith [hAB a b, hBC b c, hAC a c]

open Classical in
/-- Proof of Theorem 17: "a triple with S(a,b,c) ≠ 0 is a false positive exactly of the primes in
the range that divide S(a,b,c).  Since 0 < |S(a,b,c)| ≤ 3n^ν and these primes are at least √D/2,
there are at most log_{√D/2}(3n^ν) of them." -/
theorem card_falsePositive_primes_le (hD : 16 ≤ D) (hT : T.WeightsPolyBounded κ)
    (t : Fin n × Fin n × Fin n) (ht : T.S t.1 t.2.1 t.2.2 ≠ 0) :
    (((primesInRange D).filter fun p => T.IsFalsePositive p t).card : ℝ)
      ≤ Real.logb (Real.sqrt D / 2) (3 * (n : ℝ) ^ κ) := by
  have hsqrt := Real.four_le_sqrt_natCast_of_sixteen_le hD
  set divisors := (primesInRange D).filter fun p => T.IsFalsePositive p t
  have hmem : ∀ p ∈ divisors,
      p.Prime ∧ Real.sqrt D / 2 ≤ (p : ℝ) ∧ (p : ℤ) ∣ T.S t.1 t.2.1 t.2.2 := by
    intro p hp
    obtain ⟨hrange, -, hdvd⟩ := Finset.mem_filter.1 hp
    obtain ⟨hprime, hge, -⟩ := mem_primesInRange.1 hrange
    exact ⟨hprime, hge, hdvd⟩
  -- The product of these primes divides `S(a,b,c)`, so it is at most `|S(a,b,c)| ≤ 3n^κ`.
  have hdvd : ∏ p ∈ divisors, p ∣ (T.S t.1 t.2.1 t.2.2).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hmem p hp).1.prime)
      fun p hp => Int.natCast_dvd.1 (hmem p hp).2.2
  have hprod : ∏ p ∈ divisors, (p : ℝ) ≤ 3 * (n : ℝ) ^ κ :=
    calc ∏ p ∈ divisors, (p : ℝ) = ((∏ p ∈ divisors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ ((T.S t.1 t.2.1 t.2.2).natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 ht) hdvd
      _ = ((|T.S t.1 t.2.1 t.2.2| : ℤ) : ℝ) := Nat.cast_natAbs _
      _ ≤ 3 * (n : ℝ) ^ κ := T.abs_S_le hT _ _ _
  -- Each of these primes is at least `√D/2`.
  have hpow : (Real.sqrt D / 2) ^ divisors.card ≤ ∏ p ∈ divisors, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) fun p hp => (hmem p hp).2.1
  have hY : 0 < 3 * (n : ℝ) ^ κ := lt_of_lt_of_le (by positivity) (hpow.trans hprod)
  rw [Real.le_logb_iff_rpow_le (by linarith) hY, Real.rpow_natCast]
  exact hpow.trans hprod

/-- Proof of Theorem 17: "Hence the numbers of false positives of all the primes in the range add up
to at most n³ log_{√D/2}(3n^ν)." -/
theorem sum_F_le (hD : 16 ≤ D) (hκ : 1 ≤ κ) (hT : T.WeightsPolyBounded κ) :
    ((∑ p ∈ primesInRange D, T.F p : ℕ) : ℝ)
      ≤ (n : ℝ) ^ 3 * Real.logb (Real.sqrt D / 2) (3 * (n : ℝ) ^ κ) := by
  classical
  have hsqrt := Real.four_le_sqrt_natCast_of_sixteen_le hD
  -- Count the pairs (prime, false positive of that prime) triple by triple.
  have hswap : ∑ p ∈ primesInRange D, T.F p = ∑ t : Fin n × Fin n × Fin n,
      ((primesInRange D).filter fun p => T.IsFalsePositive p t).card := by
    simp only [F, Finset.card_filter]
    exact Finset.sum_comm
  have hterm : ∀ t : Fin n × Fin n × Fin n,
      (((primesInRange D).filter fun p => T.IsFalsePositive p t).card : ℝ)
        ≤ Real.logb (Real.sqrt D / 2) (3 * (n : ℝ) ^ κ) := by
    intro t
    by_cases ht : T.S t.1 t.2.1 t.2.2 = 0
    · -- A zero triangle is a false positive of no prime.
      rw [Finset.filter_eq_empty_iff.2 fun p _ h => h.1 ht, Finset.card_empty, Nat.cast_zero]
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos t.1
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ κ := Real.one_le_rpow hn (by linarith)
      exact Real.logb_nonneg (by linarith) (by linarith)
    · -- Otherwise this is the bound of `card_falsePositive_primes_le` for this triple.
      convert T.card_falsePositive_primes_le hD hT t ht
  rw [hswap, Nat.cast_sum]
  calc ∑ t : Fin n × Fin n × Fin n,
        (((primesInRange D).filter fun p => T.IsFalsePositive p t).card : ℝ)
      ≤ ∑ _t : Fin n × Fin n × Fin n, Real.logb (Real.sqrt D / 2) (3 * (n : ℝ) ^ κ) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (n : ℝ) ^ 3 * Real.logb (Real.sqrt D / 2) (3 * (n : ℝ) ^ κ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end TriangleInstance

/-- Proof of Theorem 17: "By the prime number theorem there are Ω(√D/log D) primes in the range".

NOTE.  The proof of Theorem 17 needs this for every `D ≥ 16`, not only for large `D`, and so it is
stated.  It follows from a counting form of Bertrand's postulate; the prime number theorem is not
needed. -/
theorem exists_le_card_primesInRange :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 16 ≤ D →
      c * (Real.sqrt D / Real.log D) ≤ ((primesInRange D).card : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := Nat.exists_forall_mul_sqrt_div_log_le_card_primes
  exact ⟨c, hc, fun D hD => hcount D hD _
    fun _ hp hge hlt => mem_primesInRange.2 ⟨hp, hge, hlt⟩⟩

/-- Proof of Theorem 17: "F(p) is at most the average over them", multiplied out. -/
theorem TriangleInstance.IsSelectedPrime.F_mul_card_le_sum {n D p : ℕ} {T : TriangleInstance ℤ n}
    (hp : T.IsSelectedPrime D p) :
    T.F p * (primesInRange D).card ≤ ∑ q ∈ primesInRange D, T.F q := by
  rw [mul_comm, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ hp.F_le

/-- Proof of Theorem 17: "log D = O(log(√D/2)) for D ≥ 16". -/
theorem log_le_four_mul_log_sqrt_div_two (D : ℕ) (hD : 16 ≤ D) :
    Real.log D ≤ 4 * Real.log (Real.sqrt D / 2) := by
  have hD16 : (16 : ℝ) ≤ D := by exact_mod_cast hD
  have hsqrt : 0 < Real.sqrt D := by linarith [Real.four_le_sqrt_natCast_of_sixteen_le hD]
  -- `log(√D/2) = (log D)/2 - log 2`, and `4 log 2 = log 16 ≤ log D`.
  have hlog16 : 4 * Real.log 2 ≤ Real.log D := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 4 ≤ D by linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  rw [Real.log_div hsqrt.ne' (by norm_num), Real.log_sqrt (by linarith)]
  linarith [hlog16]

/-- Proof of Theorem 17: "F(p) is at most the average over them, so [...] F(p) = O(n³
log(3n^ν)/√D)": if there are at least `c √D/log D` primes in the range, then `F(p) ≤ (4/c) n³
log(3n^κ)/√D`. -/
theorem TriangleInstance.F_le_of_le_card_primesInRange {n D p : ℕ} {κ c : ℝ}
    (T : TriangleInstance ℤ n) (hc : 0 < c)
    (hcard : c * (Real.sqrt D / Real.log D) ≤ ((primesInRange D).card : ℝ)) (hD : 16 ≤ D)
    (hDn : D ≤ n) (hκ : 1 ≤ κ) (hT : T.WeightsPolyBounded κ) (hp : T.IsSelectedPrime D p) :
    (T.F p : ℝ) ≤ 4 / c * ((n : ℝ) ^ 3 * Real.log (3 * (n : ℝ) ^ κ) / Real.sqrt D) := by
  -- The quantities of the paper's sentence: `r = √D`, `Y = 3n^κ`, and the number of primes in the
  -- range.
  set r := Real.sqrt D
  set Y := 3 * (n : ℝ) ^ κ with hY
  set numPrimes := (primesInRange D).card
  have hr : 4 ≤ r := Real.four_le_sqrt_natCast_of_sixteen_le hD
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hD.trans hDn
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogr_pos : 0 < Real.log (r / 2) := Real.log_pos (by linarith)
  have hlogY_nonneg : 0 ≤ Real.log Y := by
    have : 1 ≤ (n : ℝ) ^ κ := Real.one_le_rpow (by linarith) (by linarith)
    exact Real.log_nonneg (by rw [hY]; linarith)
  -- "F(p) is at most the average", multiplied out; the false positives of all the primes in the
  -- range add up to at most `n³ log_{r/2} Y`.
  have average : (T.F p : ℝ) * numPrimes ≤ (n : ℝ) ^ 3 * Real.logb (r / 2) Y :=
    le_trans (by exact_mod_cast hp.F_mul_card_le_sum) (T.sum_F_le hD hκ hT)
  -- The base of the logarithm changes: `log_{r/2} Y ≤ 4 log Y / log D`.
  have hlogD_le : Real.log D ≤ 4 * Real.log (r / 2) := log_le_four_mul_log_sqrt_div_two D hD
  have changeBase : Real.logb (r / 2) Y ≤ 4 * Real.log Y / Real.log D := by
    rw [Real.logb, div_le_div_iff₀ hlogr_pos hlogD_pos]
    linarith [mul_le_mul_of_nonneg_left hlogD_le hlogY_nonneg]
  rw [show 4 / c * ((n : ℝ) ^ 3 * Real.log Y / r) = 4 * (n : ℝ) ^ 3 * Real.log Y / (c * r) by
    field_simp, le_div_iff₀ (by positivity)]
  calc (T.F p : ℝ) * (c * r) = T.F p * (c * (r / Real.log D)) * Real.log D := by field_simp
    _ ≤ T.F p * numPrimes * Real.log D := by gcongr
    _ ≤ (n : ℝ) ^ 3 * Real.logb (r / 2) Y * Real.log D := by gcongr
    _ ≤ (n : ℝ) ^ 3 * (4 * Real.log Y / Real.log D) * Real.log D := by gcongr
    _ = 4 * (n : ℝ) ^ 3 * Real.log Y := by field_simp

/-- Proof of Theorem 17: "F(p) = O(n³ log(3n^ν)/√D) = O(ν n³ log n/√D)". -/
theorem TriangleInstance.exists_F_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n D p : ℕ} {κ : ℝ}, 16 ≤ D → D ≤ n → 1 ≤ κ → ∀ T : TriangleInstance ℤ n,
      T.WeightsPolyBounded κ → T.IsSelectedPrime D p →
      (T.F p : ℝ) ≤ C * (κ * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) := by
  obtain ⟨c, hc, hcard⟩ := exists_le_card_primesInRange
  refine ⟨max 1 (8 / c), le_max_left _ _, fun {n D p κ} hD hDn hκ T hT hp => ?_⟩
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hD.trans hDn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  -- `log(3n^κ) = log 3 + κ log n ≤ 2κ log n`, because `3 ≤ n` and `κ ≥ 1`.
  have hlog : Real.log (3 * (n : ℝ) ^ κ) ≤ 2 * κ * Real.log n := by
    have hlog3 : Real.log 3 ≤ κ * Real.log n :=
      (Real.log_le_log (by norm_num) (by linarith)).trans (le_mul_of_one_le_left hlogn hκ)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]
    linarith [hlog3]
  calc (T.F p : ℝ) ≤ 4 / c * ((n : ℝ) ^ 3 * Real.log (3 * (n : ℝ) ^ κ) / Real.sqrt D) :=
        T.F_le_of_le_card_primesInRange hc (hcard D hD) hD hDn hκ hT hp
    _ ≤ 4 / c * ((n : ℝ) ^ 3 * (2 * κ * Real.log n) / Real.sqrt D) := by gcongr
    _ = 8 / c * (κ * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) := by ring
    _ ≤ max 1 (8 / c) * (κ * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) := by
        gcongr
        exact le_max_right _ _

/-- A name for the constant in "F(p) = [...] = O(ν n³ log n/√D)", for the bounds on running times
that are built on this one. -/
noncomputable def Hashing.falsePositiveConst : ℝ := Classical.choose TriangleInstance.exists_F_le

/-- The constant is at least 1. -/
theorem Hashing.one_le_falsePositiveConst : 1 ≤ Hashing.falsePositiveConst :=
  (Classical.choose_spec TriangleInstance.exists_F_le).1

/-- Proof of Theorem 17: "F(p) = [...] = O(ν n³ log n/√D)", with `Hashing.falsePositiveConst` as the
constant. -/
theorem Hashing.F_le_falsePositiveConst_mul {n D p : ℕ} {κ : ℝ} (hD : 16 ≤ D) (hDn : D ≤ n)
    (hκ : 1 ≤ κ) (T : TriangleInstance ℤ n) (hT : T.WeightsPolyBounded κ)
    (hp : T.IsSelectedPrime D p) :
    (T.F p : ℝ) ≤ Hashing.falsePositiveConst * (κ * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) :=
  (Classical.choose_spec TriangleInstance.exists_F_le).2 hD hDn hκ T hT hp

end ThreeSumApsp

end
end

section

/-!
# The ring `ℤ[x]/(x^p − 1)` as vectors of `p` integers

The proof of Theorem 17 computes with matrices over the ring `ℤ[x]/(x^p − 1)`.  For a program an
element of the ring is the list of its `p` coefficients (`cycVec`).  This file shows that the
operations of the ring are operations on lists that use no division:

* zero, sums and differences are entrywise (`cycVec_zero`, `cycVec_add`, `cycVec_sub`);
* a power of `x` is a unit vector (`cycVec_x_pow`);
* multiplication is cyclic convolution, "O(p²) word operations" (`cycVec_mul`).  For the proof both
  factors are expanded in powers of `x` (`eq_sum_coeff`), and `x^i x^j` contributes to the
  coefficient of `x^r` exactly if `i + j ≡ r (mod p)`.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- An element of `ℤ[x]/(x^p − 1)` as the list of its coefficients of `x^0, …, x^{p-1}`. -/
noncomputable def cycVec {p : ℕ} (hp : p ≠ 0) (z : CyclicRing p) : List ℤ :=
  (List.range p).map fun r => CyclicRing.coeff hp r z

/-- Entrywise sum. -/
def vadd (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v

/-- Entrywise difference. -/
def vsub (u v : List ℤ) : List ℤ := List.zipWith (· - ·) u v

/-- The vector of `x^k`, for `k < p`. -/
def vunit (p k : ℕ) : List ℤ := (List.range p).map fun i => if i = k then 1 else 0

/-- Cyclic convolution: entry `r` is the sum of `u_i v_j` over `i + j ≡ r (mod p)`.  The index `j`
is `r - i` or `r + p - i`. -/
def cconv (p : ℕ) (u v : List ℤ) : List ℤ :=
  (List.range p).map fun r =>
    ((List.range p).map fun i => u.getD i 0 * v.getD (if i ≤ r then r - i else r + p - i) 0).sum

variable {p : ℕ} (hp : p ≠ 0)

/-! ## Coefficients -/

/-- The representative of degree less than `p` has no coefficients from `p` on. -/
theorem coeff_eq_zero_of_le (z : CyclicRing p) {r : ℕ} (hr : p ≤ r) :
    CyclicRing.coeff hp r z = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [CyclicRing.coeff_apply, AdjoinRoot.modByMonicHom_mk]
  refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
    (Polynomial.degree_modByMonic_lt f (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp)) ?_)
  rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hp)]
  exact_mod_cast hr

/-- An element of the ring is the combination of the powers of `x` with its coefficients. -/
theorem eq_sum_coeff (z : CyclicRing p) :
    z = ∑ i ∈ Finset.range p, CyclicRing.coeff hp i z • CyclicRing.x p ^ i := by
  have hmk := AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp) z
  set f := AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp) z with hf
  have hdeg : f.natDegree < p := by
    by_contra hc
    have hlead : f.coeff f.natDegree = 0 := coeff_eq_zero_of_le hp z (not_lt.mp hc)
    rw [Polynomial.leadingCoeff_eq_zero.mp hlead, Polynomial.natDegree_zero] at hc
    exact hc (Nat.pos_of_ne_zero hp)
  conv_lhs => rw [← hmk, Polynomial.as_sum_range' f p hdeg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    zsmul_eq_mul]
  simp [CyclicRing.coeff_apply, CyclicRing.x, hf]

/-- For `i, j, r < p`: `i + j ≡ r (mod p)` exactly if `j` is `r - i` or `r + p - i`. -/
private theorem eq_add_mod_iff {p i j r : ℕ} (hi : i < p) (hj : j < p) (hr : r < p) :
    r = (i + j) % p ↔ j = if i ≤ r then r - i else r + p - i := by
  by_cases h : i + j < p
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

/-! ## Vectors -/

/-- A vector has `p` entries. -/
theorem length_cycVec (z : CyclicRing p) : (cycVec hp z).length = p := by
  simp [cycVec]

/-- Entry `r` of the vector is the coefficient of `x^r`. -/
theorem getD_cycVec (z : CyclicRing p) {r : ℕ} (hr : r < p) :
    (cycVec hp z).getD r 0 = CyclicRing.coeff hp r z :=
  List.getD_map_range _ hr 0

/-- The vector of 0. -/
theorem cycVec_zero : cycVec hp 0 = List.replicate p 0 := by
  rw [cycVec, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
  exact map_zero (CyclicRing.coeff hp r)

/-- The vector of a sum. -/
theorem cycVec_add (z w : CyclicRing p) :
    cycVec hp (z + w) = vadd (cycVec hp z) (cycVec hp w) := by
  refine List.ext_getElem (by simp [vadd, length_cycVec]) fun r _ _ => ?_
  simp only [vadd, cycVec, List.getElem_zipWith, List.getElem_map, List.getElem_range]
  exact map_add (CyclicRing.coeff hp r) z w

/-- The vector of a difference. -/
theorem cycVec_sub (z w : CyclicRing p) :
    cycVec hp (z - w) = vsub (cycVec hp z) (cycVec hp w) := by
  refine List.ext_getElem (by simp [vsub, length_cycVec]) fun r _ _ => ?_
  simp only [vsub, cycVec, List.getElem_zipWith, List.getElem_map, List.getElem_range]
  exact map_sub (CyclicRing.coeff hp r) z w

/-- The vector of a power of `x`. -/
theorem cycVec_x_pow (k : ℕ) : cycVec hp (CyclicRing.x p ^ k) = vunit p (k % p) :=
  List.map_congr_left fun r _ => CyclicRing.coeff_x_pow hp k r

/-- Multiplication in the ring is cyclic convolution. -/
theorem cycVec_mul (z w : CyclicRing p) :
    cycVec hp (z * w) = cconv p (cycVec hp z) (cycVec hp w) := by
  refine List.map_congr_left fun r hr => ?_
  have hr' := List.mem_range.mp hr
  -- Expand both factors in powers of x.
  conv_lhs => rw [eq_sum_coeff hp z, eq_sum_coeff hp w, Finset.sum_mul_sum]
  rw [map_sum, List.sum_map_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  -- For each i, only one j contributes to the coefficient of x^r.
  have hj : (if i ≤ r then r - i else r + p - i) < p := by split_ifs <;> omega
  rw [getD_cycVec hp z hi', getD_cycVec hp w hj, map_sum]
  simp only [smul_mul_smul_comm, ← pow_add, map_zsmul, CyclicRing.coeff_x_pow, smul_eq_mul]
  rw [Finset.sum_eq_single (if i ≤ r then r - i else r + p - i)]
  · rw [if_pos ((eq_add_mod_iff hi' hj hr').mpr rfl), mul_one]
  · intro j hj' hne
    rw [if_neg fun h => hne ((eq_add_mod_iff hi' (Finset.mem_range.mp hj') hr').mp h), mul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr hj) h

end ThreeSumApsp.Spec

end
end

section

/-!
# Hashing modulo a prime (proof of Theorem 17), on numbers and lists

The reduction of Theorem 17 hashes the weights modulo a prime `p` of the window `√D/2 ≤ p < √D` and
selects the prime with the fewest triples `(a,b,c)` with `S(a,b,c) ≡ 0 (mod p)`, where
`S(a,b,c) = w(a,b) + w(b,c) + w(a,c)`.  This file has the parts of this step that a program
computes:

* the residue of a weight as a natural number below `p` (`resid`, `residList`);
* the entries of the matrices `P` and `Q` of the proof of Theorem 17 as unit vectors (`cycVec_matP`,
  `cycVec_matQ`), and the count of the triples, read off the vectors of `PQ` (`countZeroMod_eq`);
* the primes of the window by comparisons of integers (`primesList`, `primesInRange_eq`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Residues -/

/-- The residue of `w` modulo `p` in `{0, …, p − 1}`. -/
def resid (p : ℕ) (w : ℤ) : ℕ := (w % (p : ℤ)).toNat

/-- The residue, as an integer. -/
theorem resid_cast {p : ℕ} (hp : p ≠ 0) (w : ℤ) : (resid p w : ℤ) = w % (p : ℤ) :=
  Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp) w

/-- The residue is less than `p`. -/
theorem resid_lt {p : ℕ} (hp : p ≠ 0) (w : ℤ) : resid p w < p :=
  Int.toNat_emod_lt (Nat.pos_of_ne_zero hp) w

/-- The residue is the number below `p` that is congruent to `w`. -/
theorem resid_eq_iff {p : ℕ} (hp : p ≠ 0) (w : ℤ) {r : ℕ} (hr : r < p) :
    resid p w = r ↔ w ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.2 hr), ← resid_cast hp,
    Nat.cast_inj]

/-- The residue of `-w` from the residue of `w`. -/
theorem resid_neg {p : ℕ} (hp : p ≠ 0) (w : ℤ) : resid p (-w) = (p - resid p w) % p := by
  refine (resid_eq_iff hp _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hp))).2 ?_
  have hself : (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.emod_self.trans (Int.zero_emod _).symm
  have hsub := (Int.mod_modEq ((p : ℤ) - w % p) p).trans (hself.sub (Int.mod_modEq w p))
  rw [Int.natCast_mod, Nat.cast_sub (resid_lt hp w).le, resid_cast hp]
  rw [zero_sub] at hsub
  exact hsub.symm

/-- The residues of a list. -/
def residList (p : ℕ) (l : List ℤ) : List ℕ := l.map (resid p)

/-- The residues of a list, read with a default: beyond the end of the list both sides are 0. -/
theorem getD_residList (p : ℕ) (l : List ℤ) (i : ℕ) :
    (residList p l).getD i 0 = resid p (l.getD i 0) := by
  rw [residList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [resid]

/-- The table `p, 2p, 4p, …, 2^len p`. -/
def dblList (p len : ℕ) : List ℤ := (List.range (len + 1)).map fun j : ℕ => ((p * 2 ^ j : ℕ) : ℤ)

/-- The number of binary digits of `U`: the least `len` with `U < 2^len`. -/
def bitLen (U : ℕ) : ℕ := Nat.size U

/-! ## The count of the proof of Theorem 17 -/

/-- Proof of Theorem 17: the entry `P[a,c] = x^{w(a,c) mod p}` is a unit vector. -/
theorem cycVec_matP {n : ℕ} (T : TriangleInstance ℤ n) {p : ℕ} (hp : p ≠ 0) (a c : Fin n) :
    cycVec hp (T.matP p a c) = vunit p (resid p (T.wAC a c)) := by
  rw [TriangleInstance.matP, Matrix.of_apply, cycVec_x_pow]
  exact congrArg (vunit p) (Nat.mod_eq_of_lt (resid_lt hp _))

/-- Proof of Theorem 17: the entry `Q[c,b] = x^{w(b,c) mod p}` is a unit vector. -/
theorem cycVec_matQ {n : ℕ} (T : TriangleInstance ℤ n) {p : ℕ} (hp : p ≠ 0) (c b : Fin n) :
    cycVec hp (T.matQ p c b) = vunit p (resid p (T.wBC b c)) := by
  rw [TriangleInstance.matQ, Matrix.of_apply, cycVec_x_pow]
  exact congrArg (vunit p) (Nat.mod_eq_of_lt (resid_lt hp _))

/-- Proof of Theorem 17: the count of the triples with `S(a,b,c) ≡ 0 (mod p)` is "the sum over the
pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod p} in (PQ)[a,b]". -/
theorem countZeroMod_eq {n : ℕ} (T : TriangleInstance ℤ n) {p : ℕ} (hp : p ≠ 0) :
    (T.countZeroMod p : ℤ) =
      ∑ a, ∑ b, (cycVec hp ((T.matP p * T.matQ p) a b)).getD (resid p (-T.wAB a b)) 0 := by
  rw [TriangleInstance.countZeroMod_eq, TriangleInstance.F_add_Z₀_eq_sum_coeff T hp]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (getD_cycVec hp _ (resid_lt hp _)).symm

/-! ## The primes of the window -/

/-- The primes `p` with `√D/2 ≤ p < √D`, by integer comparisons: `D ≤ 4p²` and `p² < D`. -/
def primesList (D : ℕ) : List ℕ :=
  (List.range D).filter fun p => p.Prime ∧ D ≤ 4 * p ^ 2 ∧ p ^ 2 < D

/-- The comparisons with `√D` are comparisons of integers. -/
theorem primesInRange_eq (D : ℕ) : primesInRange D = (primesList D).toFinset := by
  ext q
  have hlow : Real.sqrt D / 2 ≤ (q : ℝ) ↔ D ≤ 4 * q ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_left (by positivity),
      show ((q : ℝ) * 2) ^ 2 = ((4 * q ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.cast_le]
  have hhigh : (q : ℝ) < Real.sqrt D ↔ q ^ 2 < D := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast Iff.rfl
  simp [primesInRange, primesList, hlow, hhigh]

/-- The primes of the window, without the bound `q < D` of the search. -/
theorem mem_primesList {D q : ℕ} : q ∈ primesList D ↔ q.Prime ∧ D ≤ 4 * q ^ 2 ∧ q ^ 2 < D := by
  simp only [primesList, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun h => (Nat.le_self_pow (by norm_num) q).trans_lt h.2.2

/-- A prime of the window is at most `⌊√D⌋`. -/
theorem le_sqrt_of_mem_primesList {D q : ℕ} (h : q ∈ primesList D) : q ≤ Nat.sqrt D :=
  Nat.le_sqrt'.2 (mem_primesList.1 h).2.2.le

/-- The window has at most `⌊√D⌋` primes. -/
theorem length_primesList_le (D : ℕ) : (primesList D).length ≤ Nat.sqrt D := by
  have hnodup : (primesList D).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  calc (primesList D).toFinset.card ≤ (Finset.Icc 1 (Nat.sqrt D)).card := by
        refine Finset.card_le_card fun q hq => ?_
        rw [List.mem_toFinset] at hq
        exact Finset.mem_Icc.2 ⟨(mem_primesList.1 hq).1.one_le, le_sqrt_of_mem_primesList hq⟩
    _ = Nat.sqrt D := by simp

end ThreeSumApsp.Spec

end
end

section

/-!
# Cardinalities of finite sets

General facts about finite sets.

* A product with one value on `S` and another elsewhere (`Finset.prod_ite_mem_const`); two products
  that vanish unless one set lies in another (`Finset.prod_ite_ite_subset`,
  `Finset.prod_ite_ite_superset`); the number of sets of `k` elements inside a set or around a set
  (`Finset.sum_powersetCard_ite_subset`, `Finset.card_powersetCard_superset`).
* At most `c` elements of a set have a given quotient by `c` under an injective function
  (`Finset.card_filter_div_eq_le`).
* A finite subset of `Fin L` has `j` elements below its `j`-th lowest element
  (`Finset.card_filter_lt_orderEmbOfFin`, from `Finset.card_filter_lt_map` for any increasing
  sequence).

* A function `f : ι → α` has a property `p` at the place `i` if `p (f i)` holds. The number of
  functions `f` with `f i ∈ A i` that have `p` exactly at the places of a set `S` is a product over
  the places (`Finset.card_pi_places_eq`). The number of those that have `p` at exactly `k` places
  is the sum of these products over the sets `S` of `k` places (`Finset.card_pi_places_card`).
  Without the restriction to `A` it is a binomial coefficient times two powers
  (`Finset.card_places_card`).
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product that takes the value `a` on `S` and `b` elsewhere. -/
theorem prod_ite_mem_const {M : Type*} [CommMonoid M] (S : Finset ι) (a b : M) :
    (∏ i, if i ∈ S then a else b) = a ^ #S * b ^ (Fintype.card ι - #S) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
    filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl]

/-- A product with the factors `1` on `S ∩ Q`, `0` on `S \ Q`, `c` on `Q \ S` and `1` elsewhere: it
is `0` unless `S ⊆ Q`. -/
theorem prod_ite_ite_subset {M : Type*} [CommMonoidWithZero M] (Q S : Finset ι) (c : M) :
    (∏ i, if i ∈ S then (if i ∈ Q then 1 else 0) else (if i ∈ Q then c else 1))
      = if S ⊆ Q then c ^ (#Q - #S) else 0 := by
  split_ifs with h
  · have hterm : ∀ i, (if i ∈ S then (if i ∈ Q then 1 else 0) else (if i ∈ Q then c else 1))
        = if i ∈ Q \ S then c else 1 := fun i => by
      by_cases hS : i ∈ S
      · simp [hS, h hS]
      · simp [hS]
    simp_rw [hterm]
    rw [prod_ite_mem_const, one_pow, mul_one, card_sdiff_of_subset h]
  · obtain ⟨i, hiS, hiQ⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hiQ])

/-- A product with the factor `0` on `T \ S` and `1` elsewhere: it is `0` unless `T ⊆ S`. -/
theorem prod_ite_ite_superset {M : Type*} [CommMonoidWithZero M] (T S : Finset ι) :
    (∏ i, if i ∈ S then 1 else (if i ∈ T then 0 else 1)) = if T ⊆ S then (1 : M) else 0 := by
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hS : i ∈ S
    · simp [hS]
    · have hT : i ∉ T := fun hT => hS (h hT)
      simp [hS, hT]
  · obtain ⟨i, hiT, hiS⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hiT])

/-- The number of sets of `k` elements inside `Q`, each counted `c` times. -/
theorem sum_powersetCard_ite_subset (Q : Finset ι) (k c : ℕ) :
    (∑ S ∈ powersetCard k (univ : Finset ι), if S ⊆ Q then c else 0) = (#Q).choose k * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, ← card_powersetCard]
  congr 2
  ext S
  simp [mem_powersetCard, and_comm]

/-- The number of sets of `k` elements that contain `T`: choose the complement outside `T`. -/
theorem card_powersetCard_superset (T : Finset ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    #{S ∈ powersetCard k (univ : Finset ι) | T ⊆ S} =
      (Fintype.card ι - #T).choose (Fintype.card ι - k) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _)
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    simp [mem_powersetCard, hS.1, hS.2, card_compl]
  · intro S hS
    simp only [mem_powersetCard] at hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_compl, hS.2]
    exact ⟨by omega, by rw [← compl_subset_compl, compl_compl]; exact hS.1⟩

/-- At most `c` elements `x` of `s` have `⌊f x / c⌋ = k`, if `f` is injective on `s`: their values
lie in `[kc, kc + c)`. -/
theorem card_filter_div_eq_le {α : Type*} (s : Finset α) {f : α → ℕ} (hf : Set.InjOn f s)
    {c : ℕ} (hc : 0 < c) (k : ℕ) : (s.filter fun x => f x / c = k).card ≤ c := by
  have hmaps : ∀ x ∈ s.filter fun x => f x / c = k, f x ∈ Finset.Ico (k * c) (k * c + c) := by
    intro x hx
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_Ico, ← Nat.succ_mul]
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)⟩
  calc (s.filter fun x => f x / c = k).card ≤ (Finset.Ico (k * c) (k * c + c)).card :=
        Finset.card_le_card_of_injOn f hmaps (hf.mono fun x hx => (Finset.mem_filter.mp hx).1)
    _ = c := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-! ## The elements below a bound -/

/-- An increasing sequence has `j` members below its member number `j`. -/
theorem card_filter_lt_map {L k : ℕ} (f : Fin k ↪o Fin L) (j : Fin k) :
    ((Finset.univ.map f.toEmbedding).filter fun x : Fin L => (x : ℕ) < (f j : ℕ)).card = j := by
  have hbelow : (Finset.univ.filter ((fun x : Fin L => (x : ℕ) < (f j : ℕ)) ∘ f.toEmbedding))
      = Finset.Iio j := by
    ext i
    simp
  rw [Finset.filter_map, Finset.card_map, hbelow, Fin.card_Iio]

/-- The number of elements of `s` below its `j`-th lowest element is `j`. -/
theorem card_filter_lt_orderEmbOfFin {L k : ℕ} (s : Finset (Fin L)) (h : s.card = k) (j : Fin k) :
    (s.filter fun x : Fin L => (x : ℕ) < (s.orderEmbOfFin h j : ℕ)).card = j := by
  simpa only [Finset.map_orderEmbOfFin_univ] using card_filter_lt_map (s.orderEmbOfFin h) j

/-! ## Functions by the set of places with a property -/

variable {α : Type*} [Fintype α]

/-- The number of functions `f` with `f i ∈ A i` whose set of places with `p` is exactly `S`: choose
a value with `p` at each place of `S` and one without `p` at every other place. -/
theorem card_pi_places_eq [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (S : Finset ι) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ ({i | p (f i)} : Finset ι) = S} =
      ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  have hmem (i : ι) (x : α) : (x ∈ if i ∈ S then {a ∈ A i | p a} else {a ∈ A i | ¬ p a}) ↔
      x ∈ A i ∧ (p x ↔ i ∈ S) := by
    split_ifs with hi <;> simp [hi]
  simp_rw [← apply_ite Finset.card, ← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hmem, forall_and,
    Finset.ext_iff]

/-- The number of functions `f` with `f i ∈ A i` that have `p` at exactly `k` places, as a sum over
the possible sets of these places. -/
theorem card_pi_places_card [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (k : ℕ) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ #{i | p (f i)} = k} =
      ∑ S ∈ powersetCard k (univ : Finset ι),
        ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  rw [card_eq_sum_card_fiberwise (f := fun f : ι → α => ({i | p (f i)} : Finset ι))
    (t := powersetCard k (univ : Finset ι))
    fun f hf => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2.2⟩)]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_pi_places_eq, filter_filter]
  exact congrArg card (filter_congr fun f _ =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_powersetCard.1 hS).2⟩, h.2⟩⟩)

/-- The number of functions `ι → α` that have `p` at exactly `k` places. -/
theorem card_places_card (p : α → Prop) [DecidablePred p] (k : ℕ) :
    #{f : ι → α | #{i | p (f i)} = k} =
      (Fintype.card ι).choose k * (#{a | p a} ^ k * #{a | ¬ p a} ^ (Fintype.card ι - k)) := by
  classical
  have h := card_pi_places_card (ι := ι) (fun _ => (univ : Finset α)) p k
  simp only [mem_univ, implies_true, true_and] at h
  rw [h, sum_congr rfl fun S hS => by
    rw [prod_ite_mem_const, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ,
    smul_eq_mul]

end Finset

end
end

section

/-!
# Strings cut along a set of levels

Section 2.3.3 cuts a string of `L` variables along a set `Q` of `m` levels: its variables
at the levels of `Q`, in the order of the levels, form a string of length `m`, and its variables at
the other levels form a string of length `L - m`. The first three parts of this file hold for every
alphabet; the last part specializes them to left, right and output strings.

* Every level is the `k`-th lowest level of `Q` or the `k`-th lowest level outside `Q` for some `k`.
  So a statement about all levels is checked on these two kinds of levels (`forall_level_iff`), and
  so is the statement that a set of levels is `Q` (`filter_eq_iff_forall_level`).
* `glue Q hQ f g` is the string with the letters of `f` at the levels of `Q` and the letters of `g`
  at the other levels. It is the only such string (`eq_glue_iff`), and `f` and `g` can be read off
  it (`glue_inj`).
* If the letters are of two kinds, inner and outer, and each is given by its kind and an index, then
  a string can be rebuilt from its inner set and the indices of its letters (`glue_index`).
* "A string is determined by its inner set, its outer part, and its inner part": the strings
  `leftStrOf Q hQ r π`, `rightStrOf Q hQ π c` and `outStrOf Q hQ r c` have the parts that their
  names say, and no other string has them (`existsUnique_leftStr`, `existsUnique_rightStr`,
  `existsUnique_outStr`). No later proof uses these three statements; the later proofs use the
  lemmas from which they follow.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)

/-! ### The levels of a set and of its complement, in order -/

/-- The `k`-th lowest level of `Q` is a level of `Q`. -/
theorem innerLevel_mem (k : Fin m) : innerLevel Q hQ k ∈ Q :=
  Q.orderEmbOfFin_mem hQ k

/-- The `k`-th lowest level outside `Q` is not a level of `Q`. -/
theorem outerLevel_notMem (k : Fin (L - m)) : outerLevel Q hQ k ∉ Q :=
  mem_compl.mp (Qᶜ.orderEmbOfFin_mem (card_compl_of_card_eq Q hQ) k)

/-- Every level of `Q` is the `k`-th lowest level of `Q` for some `k`. -/
theorem exists_innerLevel {ℓ : Fin L} (hℓ : ℓ ∈ Q) : ∃ k, innerLevel Q hQ k = ℓ :=
  (Q.range_orderEmbOfFin hQ).ge hℓ

/-- Every level outside `Q` is the `k`-th lowest level outside `Q` for some `k`. -/
theorem exists_outerLevel {ℓ : Fin L} (hℓ : ℓ ∉ Q) : ∃ k, outerLevel Q hQ k = ℓ :=
  (Qᶜ.range_orderEmbOfFin (card_compl_of_card_eq Q hQ)).ge (mem_coe.mpr (mem_compl.mpr hℓ))

/-- The levels of `Q` in order depend only on the set `Q`. -/
theorem innerLevel_congr {Q' : Finset (Fin L)} (h : Q' = Q) (hQ' : Q'.card = m) :
    innerLevel Q' hQ' = innerLevel Q hQ := by
  subst h
  rfl

/-- The levels outside `Q` in order depend only on the set `Q`. -/
theorem outerLevel_congr {Q' : Finset (Fin L)} (h : Q' = Q) (hQ' : Q'.card = m) :
    outerLevel Q' hQ' = outerLevel Q hQ := by
  subst h
  rfl

/-- A property holds at every level if and only if it holds at the levels of `Q` and at the levels
outside `Q`. -/
theorem forall_level_iff {P : Fin L → Prop} :
    (∀ ℓ, P ℓ) ↔ (∀ k, P (innerLevel Q hQ k)) ∧ ∀ k, P (outerLevel Q hQ k) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨hin, hout⟩ ℓ => ?_⟩
  by_cases hℓ : ℓ ∈ Q
  · obtain ⟨k, rfl⟩ := exists_innerLevel Q hQ hℓ
    exact hin k
  · obtain ⟨k, rfl⟩ := exists_outerLevel Q hQ hℓ
    exact hout k

/-- A property cuts out the set `Q` if and only if it holds at the levels of `Q` and fails at the
other levels. -/
theorem filter_eq_iff_forall_level {P : Fin L → Prop} [DecidablePred P] :
    univ.filter P = Q ↔ (∀ k, P (innerLevel Q hQ k)) ∧ ∀ k, ¬ P (outerLevel Q hQ k) := by
  simp only [Finset.ext_iff, forall_level_iff Q hQ, mem_filter, mem_univ, true_and,
    innerLevel_mem, outerLevel_notMem, iff_true, iff_false]

/-- A property that holds at the `m` levels of `Q`, and at `m` levels in all, cuts out `Q`. -/
theorem filter_eq_of_forall_innerLevel {P : Fin L → Prop} [DecidablePred P]
    (hin : ∀ k, P (innerLevel Q hQ k)) (hcard : (univ.filter P).card = m) : univ.filter P = Q := by
  refine (eq_of_subset_of_card_le (fun ℓ hℓ => ?_) (hcard.trans hQ.symm).le).symm
  obtain ⟨k, rfl⟩ := exists_innerLevel Q hQ hℓ
  exact mem_filter.mpr ⟨mem_univ _, hin k⟩

/-! ### Gluing two strings along a set of levels -/

variable {α : Type*}

/-- The string that has the letters of `f` at the levels of `Q` and the letters of `g` at the other
levels, both in the order of the levels. -/
def glue (f : Fin m → α) (g : Fin (L - m) → α) : Fin L → α :=
  fun ℓ =>
    if hℓ : ℓ ∈ Q then f ((Q.orderIsoOfFin hQ).symm ⟨ℓ, hℓ⟩)
    else g ((Qᶜ.orderIsoOfFin (card_compl_of_card_eq Q hQ)).symm ⟨ℓ, mem_compl.mpr hℓ⟩)

/-- At the `k`-th lowest level of `Q`, the glued string has the `k`-th letter of `f`. -/
@[simp]
theorem glue_innerLevel (f : Fin m → α) (g : Fin (L - m) → α) (k : Fin m) :
    glue Q hQ f g (innerLevel Q hQ k) = f k := by
  rw [glue, dif_pos (innerLevel_mem Q hQ k)]
  exact congrArg f ((OrderIso.symm_apply_eq _).mpr (Subtype.ext rfl))

/-- At the `k`-th lowest level outside `Q`, the glued string has the `k`-th letter of `g`. -/
@[simp]
theorem glue_outerLevel (f : Fin m → α) (g : Fin (L - m) → α) (k : Fin (L - m)) :
    glue Q hQ f g (outerLevel Q hQ k) = g k := by
  rw [glue, dif_neg (outerLevel_notMem Q hQ k)]
  exact congrArg g ((OrderIso.symm_apply_eq _).mpr (Subtype.ext rfl))

/-- At the `k`-th lowest level of a set `Q'` that is equal to `Q`, the string glued along `Q` has
the `k`-th letter of `f`. -/
private theorem glue_innerLevel_of_eq (f : Fin m → α) (g : Fin (L - m) → α) {Q' : Finset (Fin L)}
    (h : Q' = Q) (hQ' : Q'.card = m) (k : Fin m) : glue Q hQ f g (innerLevel Q' hQ' k) = f k := by
  rw [innerLevel_congr Q hQ h, glue_innerLevel]

/-- At the `k`-th lowest level outside a set `Q'` that is equal to `Q`, the string glued along `Q`
has the `k`-th letter of `g`. -/
private theorem glue_outerLevel_of_eq (f : Fin m → α) (g : Fin (L - m) → α) {Q' : Finset (Fin L)}
    (h : Q' = Q) (hQ' : Q'.card = m) (k : Fin (L - m)) :
    glue Q hQ f g (outerLevel Q' hQ' k) = g k := by
  rw [outerLevel_congr Q hQ h, glue_outerLevel]

variable {f f' : Fin m → α} {g g' : Fin (L - m) → α}

/-- The glued string is the only string with the letters of `f` at the levels of `Q` and the letters
of `g` at the other levels. -/
theorem eq_glue_iff {u : Fin L → α} :
    u = glue Q hQ f g
      ↔ (∀ k, u (innerLevel Q hQ k) = f k) ∧ ∀ k, u (outerLevel Q hQ k) = g k := by
  simp only [funext_iff, forall_level_iff Q hQ, glue_innerLevel, glue_outerLevel]

/-- The two strings can be read off the glued string. -/
theorem glue_inj : glue Q hQ f g = glue Q hQ f' g' ↔ f = f' ∧ g = g' := by
  rw [eq_glue_iff]
  simp only [glue_innerLevel, glue_outerLevel, funext_iff]

/-- A map applied to a glued string, letter by letter. -/
theorem map_glue {β : Type*} (φ : α → β) :
    (fun ℓ => φ (glue Q hQ f g ℓ)) = glue Q hQ (fun k => φ (f k)) (fun k => φ (g k)) := by
  simp only [eq_glue_iff, glue_innerLevel, glue_outerLevel, implies_true, and_self]

/-! ### Alphabets with inner and outer letters -/

variable (IsInner : α → Prop) [DecidablePred IsInner]

/-- If the letters of `f` are inner and those of `g` are outer, then the glued string has its inner
letters exactly at the levels of `Q`. -/
theorem filter_glue (hf : ∀ k, IsInner (f k)) (hg : ∀ k, ¬ IsInner (g k)) :
    (univ.filter fun ℓ => IsInner (glue Q hQ f g ℓ)) = Q := by
  simpa only [filter_eq_iff_forall_level Q hQ, glue_innerLevel, glue_outerLevel] using
    And.intro hf hg

/-- Let every inner letter `s` be `inner i` for its index `i = innerIndex s`, and every outer letter
be `outer o` for its index `o = outerIndex s`. Then a string whose inner letters are at the levels
of `Q` is rebuilt by gluing the letters `inner i` and `outer o` for the indices of its letters. -/
theorem glue_index {I O : Type*} {inner : I → α} {outer : O → α} {innerIndex : α → I}
    {outerIndex : α → O} (hI : ∀ s, IsInner s → inner (innerIndex s) = s)
    (hO : ∀ s, ¬ IsInner s → outer (outerIndex s) = s) {u : Fin L → α}
    (hu : (univ.filter fun ℓ => IsInner (u ℓ)) = Q) :
    u = glue Q hQ (fun k => inner (innerIndex (u (innerLevel Q hQ k))))
      (fun k => outer (outerIndex (u (outerLevel Q hQ k)))) := by
  obtain ⟨hin, hout⟩ := (filter_eq_iff_forall_level Q hQ).mp hu
  exact (eq_glue_iff Q hQ).mpr ⟨fun k => (hI _ (hin k)).symm, fun k => (hO _ (hout k)).symm⟩

/-! ### Left, right and output strings with a given inner set, outer part and inner part -/

/-- The left string with inner set `Q`, outer part `r` and inner part `π`. -/
def leftStrOf (r : OuterStr L m) (π : InnerStr m) : LeftStr L :=
  glue Q hQ (fun k => .p (π k).1 (π k).2) (fun k => .x (r k))

/-- The right string with inner set `Q`, inner part `π` and outer part `c`. -/
def rightStrOf (π : InnerStr m) (c : OuterStr L m) : RightStr L :=
  glue Q hQ (fun k => .q (π k).1 (π k).2) (fun k => .y (c k))

/-- The output string with inner set `Q`, row `r` and column `c` (Section 2.3.3: "the output strings
with inner set Q index the entries of the product X_Q Y_Q"): it has `z₀` at the levels of `Q`, and
at the `k`-th lowest level outside `Q` it has `z_{r_k c_k}`. -/
def outStrOf (r c : OuterStr L m) : OutStr L :=
  glue Q hQ (fun _ => .z0) (fun k => .z (r k) (c k))

/-- The inner set of `leftStrOf Q hQ r π` is `Q`. -/
@[simp]
theorem innerSetL_leftStrOf (r : OuterStr L m) (π : InnerStr m) :
    innerSetL (leftStrOf Q hQ r π) = Q :=
  filter_glue Q hQ LeftVar.IsInner (fun _ => trivial) fun _ => id

/-- The inner set of `rightStrOf Q hQ π c` is `Q`. -/
@[simp]
theorem innerSetR_rightStrOf (π : InnerStr m) (c : OuterStr L m) :
    innerSetR (rightStrOf Q hQ π c) = Q :=
  filter_glue Q hQ RightVar.IsInner (fun _ => trivial) fun _ => id

/-- The inner set of `outStrOf Q hQ r c` is `Q`. -/
@[simp]
theorem innerSetO_outStrOf (r c : OuterStr L m) : innerSetO (outStrOf Q hQ r c) = Q :=
  filter_glue Q hQ OutVar.IsInner (fun _ => trivial) fun _ => id

/-- The outer part of `leftStrOf Q hQ r π` is `r`. -/
@[simp]
theorem outerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : outerPartL (leftStrOf Q hQ r π) h = r :=
  funext fun k => congrArg LeftVar.outerIndex
    (glue_outerLevel_of_eq Q hQ _ _ (innerSetL_leftStrOf Q hQ r π) h k)

/-- The inner part of `leftStrOf Q hQ r π` is `π`. -/
@[simp]
theorem innerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : innerPartL (leftStrOf Q hQ r π) h = π :=
  funext fun k => congrArg LeftVar.innerIndex
    (glue_innerLevel_of_eq Q hQ _ _ (innerSetL_leftStrOf Q hQ r π) h k)

/-- The inner part of `rightStrOf Q hQ π c` is `π`. -/
@[simp]
theorem innerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : innerPartR (rightStrOf Q hQ π c) h = π :=
  funext fun k => congrArg RightVar.innerIndex
    (glue_innerLevel_of_eq Q hQ _ _ (innerSetR_rightStrOf Q hQ π c) h k)

/-- The outer part of `rightStrOf Q hQ π c` is `c`. -/
@[simp]
theorem outerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : outerPartR (rightStrOf Q hQ π c) h = c :=
  funext fun k => congrArg RightVar.outerIndex
    (glue_outerLevel_of_eq Q hQ _ _ (innerSetR_rightStrOf Q hQ π c) h k)

/-- The variable of `outStrOf Q hQ r c` at the `k`-th lowest level outside its inner set. -/
private theorem outStrOf_outerLevel (r c : OuterStr L m)
    (h : (innerSetO (outStrOf Q hQ r c)).card = m) (k : Fin (L - m)) :
    outStrOf Q hQ r c (outerLevel (innerSetO (outStrOf Q hQ r c)) h k) = .z (r k) (c k) := by
  rw [outerLevel_congr Q hQ (innerSetO_outStrOf Q hQ r c), outStrOf, glue_outerLevel]

/-- The row of `outStrOf Q hQ r c` is `r`. -/
@[simp]
theorem rowO_outStrOf (r c : OuterStr L m) (h : (innerSetO (outStrOf Q hQ r c)).card = m) :
    rowO (outStrOf Q hQ r c) h = r :=
  funext fun k => congrArg OutVar.rowIndex (outStrOf_outerLevel Q hQ r c h k)

/-- The column of `outStrOf Q hQ r c` is `c`. -/
@[simp]
theorem colO_outStrOf (r c : OuterStr L m) (h : (innerSetO (outStrOf Q hQ r c)).card = m) :
    colO (outStrOf Q hQ r c) h = c :=
  funext fun k => congrArg OutVar.colIndex (outStrOf_outerLevel Q hQ r c h k)

variable {Q}

/-- A left string with inner set `Q` is the string `leftStrOf` of its outer part and its inner
part. -/
theorem leftStr_eq_leftStrOf {u : LeftStr L} (hu : innerSetL u = Q) (h : (innerSetL u).card = m) :
    u = leftStrOf Q hQ (outerPartL u h) (innerPartL u h) := by
  subst hu
  refine glue_index _ h LeftVar.IsInner (inner := fun π : Fin 2 × Fin 2 => .p π.1 π.2) ?_ ?_ rfl
  · rintro (i | ⟨i, j⟩) hs
    exacts [hs.elim, rfl]
  · rintro (i | ⟨i, j⟩) hs
    exacts [rfl, (hs trivial).elim]

/-- A right string with inner set `Q` is the string `rightStrOf` of its inner part and its outer
part. -/
theorem rightStr_eq_rightStrOf {v : RightStr L} (hv : innerSetR v = Q)
    (h : (innerSetR v).card = m) : v = rightStrOf Q hQ (innerPartR v h) (outerPartR v h) := by
  subst hv
  refine glue_index _ h RightVar.IsInner (inner := fun π : Fin 2 × Fin 2 => .q π.1 π.2) ?_ ?_ rfl
  · rintro (j | ⟨i, j⟩) ht
    exacts [ht.elim, rfl]
  · rintro (j | ⟨i, j⟩) ht
    exacts [rfl, (ht trivial).elim]

/-- An output string with inner set `Q` is the string `outStrOf` of its row and its column. -/
theorem outStr_eq_outStrOf {w : OutStr L} (hw : innerSetO w = Q) (h : (innerSetO w).card = m) :
    w = outStrOf Q hQ (rowO w h) (colO w h) := by
  subst hw
  refine glue_index _ h OutVar.IsInner (inner := fun _ : Unit => .z0)
    (outer := fun rc : Fin 3 × Fin 3 => .z rc.1 rc.2) (innerIndex := fun _ => ())
    (outerIndex := fun z => (z.rowIndex, z.colIndex)) ?_ ?_ rfl
  · rintro (⟨i, j⟩ | _) hz
    exacts [hz.elim, rfl]
  · rintro (⟨i, j⟩ | _) hz
    exacts [rfl, (hz trivial).elim]

variable {hQ}

/-- Left strings with the same inner set and different outer or inner parts are different. -/
theorem leftStrOf_inj {r r' : OuterStr L m} {π π' : InnerStr m} :
    leftStrOf Q hQ r π = leftStrOf Q hQ r' π' ↔ r = r' ∧ π = π' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨hp, hx⟩ := (glue_inj Q hQ).mp h
  exact ⟨funext fun k => LeftVar.x.inj (congrFun hx k),
    funext fun k => Prod.ext (LeftVar.p.inj (congrFun hp k)).1 (LeftVar.p.inj (congrFun hp k)).2⟩

/-- Output strings with different inner sets, rows or columns are different. -/
theorem outStrOf_inj {Q' : Finset (Fin L)} {hQ' : Q'.card = m} {r c r' c' : OuterStr L m} :
    outStrOf Q hQ r c = outStrOf Q' hQ' r' c' ↔ Q = Q' ∧ r = r' ∧ c = c' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  obtain rfl : Q = Q' := by rw [← innerSetO_outStrOf Q hQ r c, h, innerSetO_outStrOf]
  have hz := fun k => OutVar.z.inj (congrFun ((glue_inj Q hQ).mp h).2 k)
  exact ⟨rfl, funext fun k => (hz k).1, funext fun k => (hz k).2⟩

variable (Q) (hQ)
include hQ

/-- Section 2.3.3: "A string is determined by its inner set, its outer part, and its inner part",
and "the left strings with inner set Q index the entries of such a matrix": for each set `Q` of `m`
levels, each row `r` and each column `π` there is exactly one left string with inner set `Q`, outer
part `r` and inner part `π`. -/
theorem existsUnique_leftStr (r : OuterStr L m) (π : InnerStr m) :
    ∃! u : LeftStr L, innerSetL u = Q
      ∧ ∃ h : (innerSetL u).card = m, outerPartL u h = r ∧ innerPartL u h = π := by
  have hset := innerSetL_leftStrOf Q hQ r π
  refine ⟨leftStrOf Q hQ r π, ⟨hset, hset.symm ▸ hQ, outerPartL_leftStrOf Q hQ r π _,
    innerPartL_leftStrOf Q hQ r π _⟩, ?_⟩
  rintro u ⟨hu, h, rfl, rfl⟩
  exact leftStr_eq_leftStrOf hQ hu h

/-- Section 2.3.3: "Similarly, the right strings v with inner set Q index the entries of a D × N₀
matrix". -/
theorem existsUnique_rightStr (π : InnerStr m) (c : OuterStr L m) :
    ∃! v : RightStr L, innerSetR v = Q
      ∧ ∃ h : (innerSetR v).card = m, innerPartR v h = π ∧ outerPartR v h = c := by
  have hset := innerSetR_rightStrOf Q hQ π c
  refine ⟨rightStrOf Q hQ π c, ⟨hset, hset.symm ▸ hQ,
    innerPartR_rightStrOf Q hQ π c _, outerPartR_rightStrOf Q hQ π c _⟩, ?_⟩
  rintro v ⟨hv, h, rfl, rfl⟩
  exact rightStr_eq_rightStrOf hQ hv h

/-- Section 2.3.3: "Finally, the output strings with inner set Q index the entries of the product
X_Q Y_Q". -/
theorem existsUnique_outStr (r c : OuterStr L m) :
    ∃! w : OutStr L, innerSetO w = Q
      ∧ ∃ h : (innerSetO w).card = m, rowO w h = r ∧ colO w h = c := by
  have hset := innerSetO_outStrOf Q hQ r c
  refine ⟨outStrOf Q hQ r c, ⟨hset, hset.symm ▸ hQ, rowO_outStrOf Q hQ r c _,
    colO_outStrOf Q hQ r c _⟩, ?_⟩
  rintro w ⟨hw, h, rfl, rfl⟩
  exact outStr_eq_outStrOf hQ hw h

end ThreeSumApsp

end
end

section

/-!
# Definitions for the tiling of the `N × D × N` product

* Section 2.3.4: `K₀`, the choices that the paper makes once and for all (`Layout`), bands, padding,
  row and column blocks, the matrices `X_Q` and `Y_Q` and the input arrays of a tile, and the
  position of a row or column in its band and block.
* Section 2.4.4: the output string of a position, the wanted strings of a tile, and the set of all
  tiles.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-- Section 2.3.4: "K₀ := ⌊√K⌋". -/
def K0 (L m : ℕ) : ℕ := Nat.sqrt (K L m)

/-- `N₀ = 3^{L-m}` is positive. -/
theorem N0_pos (L m : ℕ) : 0 < N0 L m := Nat.pow_pos (by decide)

/-- `K₀ = ⌊√binom(L, m)⌋` is positive when `m ≤ L`. -/
theorem K0_pos {L m : ℕ} (h : m ≤ L) : 0 < K0 L m := Nat.sqrt_pos.mpr (Nat.choose_pos h)

/-- The choices that the paper makes once and for all without naming them.

* `hmL`: `m ≤ L`. The paper never states this; it follows from `L = 19m` (Section 2) and from
  `L ≥ 10m` (Section 4). It makes `K₀ ≥ 1`.
* Section 2.3.3: "we index its N₀ rows by the N₀ strings of L - m outer left variables, and its D
  columns by the D strings of m inner left variables", and similarly for a `D × N₀` matrix.
  `rowIdx`, `colIdx` and `innerIdx` say which string indexes which row or column, counted from 0.
* Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m, one for each block product
  of the grid, the same in every tile." `table (g, h)` is the subset of the block product of the
  `g`-th row block of a row band and the `h`-th column block of a column band.

Every statement about the tiling holds for every such choice. -/
structure Layout (L m : ℕ) where
  hmL : m ≤ L
  rowIdx : Fin (N0 L m) ≃ OuterStr L m
  colIdx : Fin (N0 L m) ≃ OuterStr L m
  innerIdx : Fin (D m) ≃ InnerStr m
  table : Fin (K0 L m) × Fin (K0 L m) → Finset (Fin L)
  table_card : ∀ gh, (table gh).card = m
  table_injective : Function.Injective table

/-- The number `K₀ N₀` of rows of a row band (Section 2.3.4: a band is `K₀` consecutive blocks of
`N₀` consecutive rows), which is also the number of columns of a column band. -/
def bandSize (L m : ℕ) : ℕ := K0 L m * N0 L m

/-- The number of row bands (and of column bands) after padding: `N / (K₀ N₀)` rounded up. -/
def numBands (L m N : ℕ) : ℕ := (N + bandSize L m - 1) / bandSize L m

/-- Section 2.3.4: "we first pad N to a multiple of K₀ N₀".  The padded size. -/
def padN (L m N : ℕ) : ℕ := numBands L m N * bandSize L m

/-- Section 2.3.4: `X` padded "with zero rows".  Rows are numbered from 0. -/
def padRows {N D' : ℕ} (X : Matrix (Fin N) (Fin D') ℤ) (I : ℕ) (k : Fin D') : ℤ :=
  if h : I < N then X ⟨I, h⟩ k else 0

/-- Section 2.3.4: `Y` padded with "zero columns".  Columns are numbered from 0. -/
def padCols {N D' : ℕ} (Y : Matrix (Fin D') (Fin N) ℤ) (k : Fin D') (J : ℕ) : ℤ :=
  if h : J < N then Y k ⟨J, h⟩ else 0

/-- Section 2.3.4: "Cut X into row blocks of N₀ consecutive rows".  The `B`-th row block (counted
from 0) consists of the rows `B N₀, …, B N₀ + N₀ - 1`. -/
def rowBlock {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (B : ℕ) :
    LeftMat L m :=
  fun r π => padRows X (B * N0 L m + lay.rowIdx.symm r) (lay.innerIdx.symm π)

/-- Section 2.3.4: "and Y into column blocks of N₀ consecutive columns". -/
def colBlock {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (B : ℕ) :
    RightMat L m :=
  fun π c => padCols Y (lay.innerIdx.symm π) (B * N0 L m + lay.colIdx.symm c)

/-- Section 2.3.4: "In a tile, let X_Q and Y_Q be the row block and the column block of the block
product with subset Q, and let X_Q = Y_Q = 0 for the other subsets Q." The row band `β` (counted
from 0) consists of the row blocks `β K₀, …, β K₀ + K₀ - 1`. The subsets in the table are distinct,
so at most one summand is nonzero. -/
def bandFamilyL {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) :
    Finset (Fin L) → LeftMat L m :=
  fun Q => ∑ gh, if lay.table gh = Q then rowBlock lay X (β * K0 L m + gh.1) else 0

/-- The matrices `Y_Q` of a tile; they depend only on its column band `β`. -/
def bandFamilyR {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) :
    Finset (Fin L) → RightMat L m :=
  fun Q => ∑ gh, if lay.table gh = Q then colBlock lay Y (β * K0 L m + gh.2) else 0

/-- Section 2.3.4: "the left input array of a tile depends only on its row band". -/
def bandArrayL {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) :
    LeftStr L → ℤ :=
  arrayL m (bandFamilyL lay X β)

/-- Section 2.3.4: "and the right one only on its column band". -/
def bandArrayR {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) :
    RightStr L → ℤ :=
  arrayR m (bandFamilyR lay Y β)

/-- The band that contains row (or column) `I`. -/
def bandOf (L m I : ℕ) : ℕ := I / bandSize L m

/-- The position, within its band, of the block that contains row (or column) `I`. -/
def blockOf {L m : ℕ} (lay : Layout L m) (I : ℕ) : Fin (K0 L m) :=
  ⟨I / N0 L m % K0 L m, Nat.mod_lt _ (K0_pos lay.hmL)⟩

/-- The position of row (or column) `I` within its block. -/
def offsetOf (L m I : ℕ) : Fin (N0 L m) := ⟨I % N0 L m, Nat.mod_lt _ (N0_pos L m)⟩

/-- Section 2.4.4: "Each wanted position (I, J) ∈ W lies in one tile T and is indexed by one output
string of T, the string whose inner set is the subset Q of the block product containing (I, J) and
whose row and column are those of (I, J) within that block product". The tile is the pair
`(bandOf L m I, bandOf L m J)`, and this is the output string. -/
def outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) : OutStr L :=
  outStrOf (lay.table (blockOf lay I, blockOf lay J)) (lay.table_card _)
    (lay.rowIdx (offsetOf L m I)) (lay.colIdx (offsetOf L m J))

/-- Section 2.4.4: "For each tile T, let W_T be the set of the output strings of the wanted
positions in T."  The tile `T` is given by its row band `β` and its column band `β'`. -/
def wantedStrings {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N)) (β β' : ℕ) :
    Finset (OutStr L) :=
  (W.filter fun IJ => bandOf L m IJ.1 = β ∧ bandOf L m IJ.2 = β').image
    fun IJ => outStrOfPos lay IJ.1 IJ.2

/-- All the tiles: pairs of a row band and a column band. -/
def tiles (L m N : ℕ) : Finset (ℕ × ℕ) := range (numBands L m N) ×ˢ range (numBands L m N)

end ThreeSumApsp

end
end

section

/-!
# Theorem 5 in the light language: sizes and places

The sizes of the tables and arrays of Theorem 5's program, and their places in the memory. No
program occurs here.

The program for Theorem 5 (the solver) and the data structure of Section 4 begin with the same
stage, the shared stage, which fills the shared block: a directory of 32 cells with the sizes and
the addresses of the areas (`dirList`), then the tables, then the encodings of all bands, then two
scratch areas. The solver has a private block behind it. The areas lie one after the other:
`Par.places` (the shared block) and `Par.places5` (the private block) say where every area begins
and ends. `Par.sizes` collects the inequalities between the sizes, each of which has a name of its
own.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## Sizes -/

/-- The parameters of the recursion and of the matrices: `L` levels, `m` of them inner, matrices
`N × D` and `D × N` with `D = 4^m`. -/
structure Par where
  /-- The number of levels of the recursion. -/
  L : ℕ
  /-- The number of inner levels. -/
  m : ℕ
  /-- The number of rows of `X` and of columns of `Y`. -/
  N : ℕ

namespace Par

/-- `D = 4^m`. -/
def D (p : Par) : ℕ := ThreeSumApsp.D p.m
/-- The number `L - m` of outer levels. -/
def Lo (p : Par) : ℕ := p.L - p.m
/-- `N₀ = 3^{L-m}`. -/
def N0 (p : Par) : ℕ := ThreeSumApsp.N0 p.L p.m
/-- `K = binom(L, m)`. -/
def K (p : Par) : ℕ := ThreeSumApsp.K p.L p.m
/-- `K₀ = ⌊√K⌋`. -/
def K0 (p : Par) : ℕ := ThreeSumApsp.K0 p.L p.m
/-- The number `K₀²` of subsets in the table. -/
def KK (p : Par) : ℕ := p.K0 * p.K0
/-- The number of row bands, and of column bands. -/
def nB (p : Par) : ℕ := numBands p.L p.m p.N
/-- The number of tiles. -/
def nT (p : Par) : ℕ := p.nB * p.nB
/-- The number `10^L` of leaves: the length of an encoding. -/
def T (p : Par) : ℕ := 10 ^ p.L
/-- The number `7^L` of left strings: the length of an input array. -/
def S7 (p : Par) : ℕ := 7 ^ p.L

/-! ## The shared block, from its base address `b0` on -/

/-- The directory: 32 cells, see `dirList`. -/
def aDIR (_p : Par) (b0 : ℕ) : ℕ := b0
/-- Powers of 3: `L + 1` cells. -/
def aP3 (_p : Par) (b0 : ℕ) : ℕ := b0 + 32
/-- Powers of 4: `L + 1` cells. -/
def aP4 (p : Par) (b0 : ℕ) : ℕ := p.aP3 b0 + (p.L + 1)
/-- Powers of 7: `L + 1` cells. -/
def aP7 (p : Par) (b0 : ℕ) : ℕ := p.aP4 b0 + (p.L + 1)
/-- Powers of 10: `L + 1` cells. -/
def aP10 (p : Par) (b0 : ℕ) : ℕ := p.aP7 b0 + (p.L + 1)
/-- Scratch for a row of Pascal's triangle: `L + 2` cells. -/
def aPAS (p : Par) (b0 : ℕ) : ℕ := p.aP10 b0 + (p.L + 1)
/-- The coefficients `φ_λ(s)`: 70 cells, row `λ` at `7 λ`. -/
def aPHI (p : Par) (b0 : ℕ) : ℕ := p.aPAS b0 + (p.L + 2)
/-- The coefficients `ψ_λ(t)`: 70 cells. -/
def aPSI (p : Par) (b0 : ℕ) : ℕ := p.aPHI b0 + 70
/-- The table of subsets: `K₀²` rows of `L` bits, the subset of the block product `(g, h)` in row
`g K₀ + h`. -/
def aMASK (p : Par) (b0 : ℕ) : ℕ := p.aPSI b0 + 70
/-- The band of every row: `N` cells. -/
def aBAND (p : Par) (b0 : ℕ) : ℕ := p.aMASK b0 + p.KK * p.L
/-- The block, within its band, of every row: `N` cells. -/
def aBLOCK (p : Par) (b0 : ℕ) : ℕ := p.aBAND b0 + p.N
/-- The base-3 digits of the offset of every row within its block: `N` rows of `L - m` cells, most
significant digit first. -/
def aDIG3 (p : Par) (b0 : ℕ) : ℕ := p.aBLOCK b0 + p.N
/-- The base-4 digits of every column of `X`: `D` rows of `m` cells, most significant digit first.
-/
def aDIG4 (p : Par) (b0 : ℕ) : ℕ := p.aDIG3 b0 + p.N * p.Lo
/-- The encodings of the row bands: band `β` at `β 10^L`. -/
def aENCA (p : Par) (b0 : ℕ) : ℕ := p.aDIG4 b0 + p.D * p.m
/-- The encodings of the column bands. -/
def aENCB (p : Par) (b0 : ℕ) : ℕ := p.aENCA b0 + p.nB * p.T
/-- The input array of the band that is being encoded: `7^L` cells.  Dead after the shared stage.
-/
def aARR (p : Par) (b0 : ℕ) : ℕ := p.aENCB b0 + p.nB * p.T
/-- Scratch of the recursive encoding: `7^L` cells (`7^{L-1} + … + 1` are used). Dead after the
shared stage. -/
def aZS (p : Par) (b0 : ℕ) : ℕ := p.aARR b0 + p.S7
/-- The first address after the shared block. -/
def sharedEnd (p : Par) (b0 : ℕ) : ℕ := p.aZS b0 + p.S7

end Par

/-- The content of the first 31 cells of the directory (the shared stage does not use the last one);
`aX` and `aY` are the addresses of `X` and `Y`. -/
def dirList (p : Par) (aX aY b0 : ℕ) : List ℕ :=
  [p.L, p.m, p.N, p.D, p.Lo, p.N0, p.K, p.K0, p.KK, p.nB, p.T, p.S7, aX, aY, p.aP3 b0, p.aP4 b0,
    p.aP7 b0, p.aP10 b0, p.aPAS b0, p.aPHI b0, p.aPSI b0, p.aMASK b0, p.aBAND b0, p.aBLOCK b0,
    p.aDIG3 b0, p.aDIG4 b0, p.aENCA b0, p.aENCB b0, p.aARR b0, p.aZS b0, p.sharedEnd b0]

/-! ## The private block of Theorem 5

The solver receives `N`, `D`, the number `w` of wanted positions, a bound `U` on the entries, the
addresses of `X`, `Y` (row by row), of the rows `WI` and the columns `WJ` of the wanted positions
and of the output, and as last argument the free pointer `fr`. All inputs and the output lie below
`fr`. The solver may write the output and the cells from `fr` on, and nothing is assumed about these
cells: a routine clears what it needs cleared. The shared block starts at `fr`, the private block
follows it. -/

namespace Par

/-- The tile number `band(I) nB + band(J)` of every wanted position: `w` cells. -/
def aTID (p : Par) (fr _w : ℕ) : ℕ := p.sharedEnd fr
/-- The code of the output string of every wanted position: `w` cells. -/
def aCODE (p : Par) (fr w : ℕ) : ℕ := p.aTID fr w + w
/-- The `L` digits of the code of the output string of every wanted position, most significant
first: `w` rows of `L` cells. -/
def aDGT (p : Par) (fr w : ℕ) : ℕ := p.aCODE fr w + w
/-- The permutation that sorts the wanted positions by tile and, within a tile, by code: `w` cells.
-/
def aPERM (p : Par) (fr w : ℕ) : ℕ := p.aDGT fr w + w * p.L
/-- The second buffer of the sort: `w` cells. -/
def aPERM2 (p : Par) (fr w : ℕ) : ℕ := p.aPERM fr w + w
/-- The counters of the sort: `nT + 11` cells. -/
def aCNT (p : Par) (fr w : ℕ) : ℕ := p.aPERM2 fr w + w
/-- For every tile the number of wanted positions in earlier tiles: `nT + 1` cells. -/
def aSTART (p : Par) (fr w : ℕ) : ℕ := p.aCNT fr w + (p.nT + 11)
/-- The codes in sorted order: `w` cells. -/
def aSC (p : Par) (fr w : ℕ) : ℕ := p.aSTART fr w + (p.nT + 1)
/-- The values in sorted order: `w` cells. -/
def aSV (p : Par) (fr w : ℕ) : ℕ := p.aSC fr w + w
/-- The stack of the pruned recursion: `L` frames of at most `3 w + 11` cells. -/
def aSTK (p : Par) (fr w : ℕ) : ℕ := p.aSV fr w + w
/-- The first address that Theorem 5's program does not use. -/
def end5 (p : Par) (fr w : ℕ) : ℕ := p.aSTK fr w + p.L * (3 * w + 11)
/-- The number of cells, from the free pointer on, that Theorem 5's program uses. -/
def cells5 (p : Par) (w : ℕ) : ℕ := p.end5 0 w

end Par

/-! ## The places and the sizes, as equations and inequalities -/

/-- The places of the shared block: each area begins where the one before it ends. -/
theorem Par.places (p : Par) (b0 : ℕ) :
    p.aDIR b0 = b0 ∧ p.aP3 b0 = b0 + 32 ∧ p.aP4 b0 = p.aP3 b0 + (p.L + 1)
      ∧ p.aP7 b0 = p.aP4 b0 + (p.L + 1)
      ∧ p.aP10 b0 = p.aP7 b0 + (p.L + 1) ∧ p.aPAS b0 = p.aP10 b0 + (p.L + 1)
      ∧ p.aPHI b0 = p.aPAS b0 + (p.L + 2) ∧ p.aPSI b0 = p.aPHI b0 + 70
      ∧ p.aMASK b0 = p.aPSI b0 + 70 ∧ p.aBAND b0 = p.aMASK b0 + p.KK * p.L
      ∧ p.aBLOCK b0 = p.aBAND b0 + p.N ∧ p.aDIG3 b0 = p.aBLOCK b0 + p.N
      ∧ p.aDIG4 b0 = p.aDIG3 b0 + p.N * p.Lo ∧ p.aENCA b0 = p.aDIG4 b0 + p.D * p.m
      ∧ p.aENCB b0 = p.aENCA b0 + p.nB * p.T ∧ p.aARR b0 = p.aENCB b0 + p.nB * p.T
      ∧ p.aZS b0 = p.aARR b0 + p.S7 ∧ p.sharedEnd b0 = p.aZS b0 + p.S7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Par
variable (p : Par)

theorem one_le_T : 1 ≤ p.T := Nat.one_le_pow _ _ (by omega)

theorem L_lt_T : p.L < p.T := Nat.lt_pow_self (by omega)

/-- `2^L ≤ 10^L`. -/
theorem two_pow_le_T : 2 ^ p.L ≤ p.T := Nat.pow_le_pow_left (by omega) _

theorem K_le_T : p.K ≤ p.T := (Nat.choose_le_two_pow _ _).trans p.two_pow_le_T

theorem N0_le_T : p.N0 ≤ p.T :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))

theorem D_le_T (hmL : p.m ≤ p.L) : p.D ≤ p.T :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hmL)

theorem K0_le_K : p.K0 ≤ p.K := Nat.sqrt_le_self _

/-- `K₀² ≤ K`. -/
theorem KK_le_K : p.KK ≤ p.K := Nat.sqrt_le _

/-- The sizes: 1, `L`, `2^L`, `K`, `N₀` and `D` are at most `T = 10^L`; `K₀` and `K₀²` are at most
`K`; `K₀` and `N₀` are positive; and the definition of `Lo`. -/
theorem sizes (hmL : p.m ≤ p.L) :
    1 ≤ p.T ∧ p.L < p.T ∧ 2 ^ p.L ≤ p.T ∧ p.K ≤ p.T ∧ p.N0 ≤ p.T ∧ p.D ≤ p.T ∧ p.K0 ≤ p.K
      ∧ p.KK ≤ p.K ∧ 0 < p.K0 ∧ 0 < p.N0 ∧ p.Lo = p.L - p.m :=
  ⟨p.one_le_T, p.L_lt_T, p.two_pow_le_T, p.K_le_T, p.N0_le_T, p.D_le_T hmL, p.K0_le_K, p.KK_le_K,
    ThreeSumApsp.K0_pos hmL, ThreeSumApsp.N0_pos _ _, rfl⟩

end Par

/-- The places of the private block of Theorem 5, which follows the shared block. -/
theorem Par.places5 (p : Par) (fr w : ℕ) :
    p.aTID fr w = p.sharedEnd fr ∧ p.aCODE fr w = p.aTID fr w + w ∧ p.aDGT fr w = p.aCODE fr w + w
      ∧ p.aPERM fr w = p.aDGT fr w + w * p.L ∧ p.aPERM2 fr w = p.aPERM fr w + w
      ∧ p.aCNT fr w = p.aPERM2 fr w + w ∧ p.aSTART fr w = p.aCNT fr w + (p.nB * p.nB + 11)
      ∧ p.aSC fr w = p.aSTART fr w + (p.nB * p.nB + 1) ∧ p.aSV fr w = p.aSC fr w + w
      ∧ p.aSTK fr w = p.aSV fr w + w ∧ p.end5 fr w = p.aSTK fr w + p.L * (3 * w + 11)
      ∧ p.nT = p.nB * p.nB :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Light.Sec2

end
end

section

/-!
# Lemma 6: Schönhage's identity

Sections 2.1 and 2.2. After Strassen's identity (equation (1)), which the paper
recalls, this file treats Schönhage's. It has ten terms `λ`, each the product of a linear form `φ_λ`
in the seven left variables, a linear form `ψ_λ` in the seven right variables and a linear form
`χ_λ` in the ten output variables. Lemma 6 says that `∑_λ φ_λ ψ_λ χ_λ = G + E`, an identity of
polynomials in the 24 variables: `G` holds the outer product and the inner product that are wanted,
and `E` is an error.

* A linear form is the vector of its coefficients. `formL`, `formR` and `formO` turn it into a
  polynomial, and they are linear (`formL_eq_linearCombination` and its two companions).
* The proof of `lemma_6` is the paper's. The coefficient of `z_ij` comes only from the term `P_ij`.
  In the coefficient of `z₀` the products `x_i y_j` cancel, the cross terms vanish because the
  columns of `p̂` and the rows of `q̂` sum to zero (`pHat_column_sum`, `qHat_row_sum`), and what
  remains is the inner product (`sum_pHat_mul_qHat`).
* Second observation after the lemma: every term contributes to `z₀`, and only `P_ij` contributes to
  `z_ij` (`Term.contributes_z0`, `Term.contributes_z_iff`).

The later files on Section 2 use the second observation and the coefficients of the forms; none of
their proofs uses `lemma_6`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-- Equation (1) and the display after it: Strassen's seven products give the product of
two 2 × 2 matrices.  The entries may be blocks, so they are taken in a ring that need not be
commutative. -/
theorem eq_1 {R : Type} [Ring R] (a11 a12 a21 a22 b11 b12 b21 b22 : R) :
    !![a11, a12; a21, a22] * !![b11, b12; b21, b22] =
      !![(a11 + a22) * (b11 + b22) + a22 * (b21 - b11) - (a11 + a12) * b22
            + (a12 - a22) * (b21 + b22),
         a11 * (b12 - b22) + (a11 + a12) * b22;
         (a21 + a22) * b11 + a22 * (b21 - b11),
         (a11 + a22) * (b11 + b22) - (a21 + a22) * b11 + a11 * (b12 - b22)
            + (a21 - a11) * (b11 + b12)] := by
  simp only [Matrix.mul_fin_two, EmbeddingLike.apply_eq_iff_eq, Matrix.vecCons_inj, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> noncomm_ring

/-! ### The alphabets -/

/-- The left variables, listed: `x i` is `.inl i`, and `p i j` is `.inr (i, j)`. -/
def LeftVar.equiv : LeftVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .x i => .inl i
    | .p i j => .inr (i, j)
  invFun
    | .inl i => .x i
    | .inr (i, j) => .p i j
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

/-- The right variables, listed: `y j` is `.inl j`, and `q i j` is `.inr (i, j)`. -/
def RightVar.equiv : RightVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .y j => .inl j
    | .q i j => .inr (i, j)
  invFun
    | .inl j => .y j
    | .inr (i, j) => .q i j
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- The terms, listed: `P i j` is `some (i, j)`, and `P0` is `none`. -/
def Term.equiv : Term ≃ Option (Fin 3 × Fin 3) where
  toFun
    | .P i j => some (i, j)
    | .P0 => none
  invFun
    | some (i, j) => .P i j
    | none => .P0
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- Section 2.2: there are "seven left variables". -/
theorem card_leftVar : Fintype.card LeftVar = 7 := by
  simp [Fintype.card_congr LeftVar.equiv]

/-- Section 2.2: there are "seven right variables". -/
theorem card_rightVar : Fintype.card RightVar = 7 := by
  simp [Fintype.card_congr RightVar.equiv]

/-- Section 2.2: "Schönhage's identity has ten terms". -/
theorem card_term : Fintype.card Term = 10 := by
  simp [Fintype.card_congr Term.equiv]

/-- A sum over the ten terms, split into the `P_ij` and `P₀`. -/
private theorem sum_term {A : Type*} [AddCommMonoid A] (f : Term → A) :
    ∑ lam, f lam = ∑ i, ∑ j, f (.P i j) + f .P0 := by
  rw [← Term.equiv.symm.sum_comp f, Fintype.sum_option, Fintype.sum_prod_type, add_comm]
  rfl

/-! ### Linear forms as polynomials -/

/-- `formL` is the linear map that sends the form consisting of the single variable `s` to the
polynomial `s`. -/
theorem formL_eq_linearCombination (f : LeftVar → ℤ) :
    formL f = Fintype.linearCombination ℤ polyL f := by
  simp only [formL, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formR` is the linear map that sends the form consisting of the single variable `t` to the
polynomial `t`. -/
theorem formR_eq_linearCombination (f : RightVar → ℤ) :
    formR f = Fintype.linearCombination ℤ polyR f := by
  simp only [formR, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formO` is the linear map that sends the form consisting of the single variable `z` to the
polynomial `z`. -/
theorem formO_eq_linearCombination (f : OutVar → ℤ) :
    formO f = Fintype.linearCombination ℤ polyO f := by
  simp only [formO, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- The form consisting of a single left variable is that variable. -/
theorem formL_single (s : LeftVar) : formL (Pi.single s 1) = polyL s := by
  simp [formL_eq_linearCombination]

/-- The form consisting of a single right variable is that variable. -/
theorem formR_single (t : RightVar) : formR (Pi.single t 1) = polyR t := by
  simp [formR_eq_linearCombination]

/-- The form consisting of a single output variable is that variable. -/
theorem formO_single (z : OutVar) : formO (Pi.single z 1) = polyO z := by
  simp [formO_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `φ_{P_ij} = x_i + p̂_ij`. -/
theorem formL_phi_P (i j : Fin 3) : formL (phi (.P i j)) = polyL (.x i) + formL (pHat i j) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `ψ_{P_ij} = y_j + q̂_ij`. -/
theorem formR_psi_P (i j : Fin 3) : formR (psi (.P i j)) = polyR (.y j) + formR (qHat i j) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `χ_{P_ij} = z_ij + z₀`. -/
theorem formO_chi_P (i j : Fin 3) : formO (chi (.P i j)) = polyO (.z i j) + polyO .z0 := by
  simp [chi, zForm, z0Form, formO_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `φ_{P₀} = -(x₁ + x₂ + x₃)`. -/
theorem formL_phi_P0 : formL (phi .P0) = -(polyL (.x 0) + polyL (.x 1) + polyL (.x 2)) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `ψ_{P₀} = y₁ + y₂ + y₃`. -/
theorem formR_psi_P0 : formR (psi .P0) = polyR (.y 0) + polyR (.y 1) + polyR (.y 2) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `χ_{P₀} = z₀`. -/
theorem formO_chi_P0 : formO (chi .P0) = polyO .z0 :=
  formO_single .z0

/-! ### Lemma 6 -/

/-- Section 2.2: "every column of p̂ […] sums to zero". -/
theorem pHat_column_sum (j : Fin 3) : ∑ i, pHat i j = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three, pHat]

/-- Section 2.2: "every row of q̂ sums to zero". -/
theorem qHat_row_sum (i : Fin 3) : ∑ j, qHat i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, qHat]

/-- Section 2.2: "Notice that ∑_{i,j=1}^{3} p̂_ij q̂_ij = ∑_{i,j=1}^{2} p_ij q_ij is the desired
inner product." -/
theorem sum_pHat_mul_qHat :
    ∑ i : Fin 3, ∑ j : Fin 3, formL (pHat i j) * formR (qHat i j)
      = ∑ i : Fin 2, ∑ j : Fin 2, polyL (.p i j) * polyR (.q i j) := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, pHat, qHat, pForm, qForm,
    formL_eq_linearCombination, formR_eq_linearCombination]

/-- **Lemma 6**.  "Summing over the ten terms, ∑_λ φ_λ ψ_λ χ_λ = G + E, where E :=
∑_{i,j=1}^{3} (x_i q̂_ij + p̂_ij y_j + p̂_ij q̂_ij) z_ij."  An identity of polynomials with integer
coefficients in the 24 variables. -/
theorem lemma_6 : ∑ lam, formL (phi lam) * formR (psi lam) * formO (chi lam) = G + E := by
  -- The column sums of p̂ and the row sums of q̂, as identities of polynomials.
  have hcol : ∀ j, ∑ i, formL (pHat i j) = 0 := fun j => by
    simp only [formL_eq_linearCombination, ← map_sum, pHat_column_sum, map_zero]
  have hrow : ∀ i, ∑ j, formR (qHat i j) = 0 := fun i => by
    simp only [formR_eq_linearCombination, ← map_sum, qHat_row_sum, map_zero]
  simp only [Fin.sum_univ_three] at hcol hrow
  -- Write out the ten terms, and write the inner product in G as ∑ p̂_ij q̂_ij.
  simp only [sum_term, formL_phi_P, formR_psi_P, formO_chi_P, formL_phi_P0, formR_psi_P0,
    formO_chi_P0, G, E, ← sum_pHat_mul_qHat, Fin.sum_univ_three]
  -- The coefficients of the z_ij agree term by term.  In the coefficient of z₀ the products x_i y_j
  -- cancel, and the cross terms are ∑_i x_i ∑_j q̂_ij + ∑_j y_j ∑_i p̂_ij = 0.
  linear_combination polyO .z0 * (polyL (.x 0) * hrow 0 + polyL (.x 1) * hrow 1
    + polyL (.x 2) * hrow 2 + polyR (.y 0) * hcol 0 + polyR (.y 1) * hcol 1 + polyR (.y 2) * hcol 2)

/-! ### Which terms contribute to which output variables -/

/-- Section 2.2, second observation: "every term contributes to z₀". -/
@[simp]
theorem Term.contributes_z0 (lam : Term) : lam.Contributes .z0 := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form]

/-- Section 2.2, second observation: "only P_ij contributes to z_ij". -/
@[simp]
theorem Term.contributes_z_iff (lam : Term) (i j : Fin 3) :
    lam.Contributes (.z i j) ↔ lam = .P i j := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form, Pi.single_apply, eq_comm]

/-- The second observation in one statement: a term contributes to `z` if and only if `z` is inner,
that is `z₀`, or the term is `z.privateTerm`, which is `P_ij` for `z = z_ij`. (This is the term that
the private leaf of Section 2.4.3 has at a level with the variable `z`.) -/
theorem Term.contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ z.IsInner ∨ lam = z.privateTerm := by
  decide +revert

/-- A sum over the terms contributing to `z` has the one summand `P_ij` for `z = z_ij`, and runs
over all terms for `z = z₀`. This is how step (4) of the recursions assembles the slice at `z`. -/
theorem Term.sum_contributes {A : Type*} [AddCommMonoid A] (c : Term → A) (z : OutVar) :
    ∑ lam : Term with lam.Contributes z, c lam
      = match z with
        | .z i j => c (.P i j)
        | .z0 => ∑ lam, c lam := by
  cases z with
  | z i j => simp [filter_eq']
  | z0 => simp

/-- Section 2.2: "the χ_λ forms are all sums of output variables (without any minus signs or other
coefficients)". -/
theorem chi_eq_ite (lam : Term) (z : OutVar) :
    chi lam z = if lam.Contributes z then 1 else 0 := by
  decide +revert

end ThreeSumApsp

end
end

section

/-!
# Lemmas 7 and 8: what `Full` computes

Section 2.3.2. Lemma 7: at the leaf `τ`, `Full(a, b)` multiplies `Φ_τ(a)` by
`Ψ_τ(b)`, and it returns `Mult(a, b)`, whose entry at `w` is the sum of these products over the
leaves contributing to `w` (equation (2)). Lemma 8:
`Mult(a, b)[w] = ∑_{u,v} γ(u₁, v₁, w₁) ⋯ γ(u_L, v_L, w_L) a[u] b[v]`, with the `γ` of equation (3).

* `Φ_τ` and `Ψ_τ` are the same expression for two families of linear forms (`encodeWith`), so what
  holds for both is proved once.
* Lemma 7 is proved by induction on `L`, as in the paper. Step (2) is the encoding:
  `Φ_{λτ'}(a) = Φ_{τ'}(A_λ)` and `Ψ_{λτ'}(b) = Ψ_{τ'}(B_λ)` (`Phi_cons`, `Psi_cons`). Step (4) is
  the decoding: the leaves contributing to `z w'` are the `λτ'` with `λ` contributing to `z` and
  `τ'` to `w'` (`Leaf.contributes_succ`), so `Full` and `Mult` both satisfy
  `c[z w'] = ∑_{λ contributing to z} C_λ[w']` (`Full_succ`, `Mult_succ`).
* Lemma 8: the leaves contributing to `w` choose a term contributing to `w_ℓ` independently at each
  level `ℓ` (`Leaf.filter_contributes_eq_piFinset`), so the sum over these leaves of a product over
  the levels is a product of sums (`prod_gamma_eq_sum_contributes`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Which leaves contribute to an output string -/

/-- In the proof of Lemma 7: "the leaves contributing to zw' are the λτ' with λ
contributing to z and τ' contributing to w'".  Here `λ = τ 0`, `τ' = Fin.tail τ`, `z = w 0` and
`w' = Fin.tail w`. -/
theorem Leaf.contributes_succ {L : ℕ} {τ : Leaf (L + 1)} {w : OutStr (L + 1)} :
    Leaf.Contributes τ w
      ↔ (τ 0).Contributes (w 0) ∧ Leaf.Contributes (Fin.tail τ) (Fin.tail w) := by
  simp only [Leaf.Contributes, Fin.forall_fin_succ, Fin.tail]

/-- A sum over the strings of length `L + 1` is a sum over the first variable `s` and the rest `u'`
of the string `s u'`. -/
private theorem sum_strings_succ {α : Type*} [Fintype α] {L : ℕ} (f : (Fin (L + 1) → α) → ℤ) :
    ∑ u, f u = ∑ s, ∑ u', f (Fin.cons s u') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

/-- A sum over the leaves contributing to `w`, split by the first term of the leaf. -/
theorem Leaf.sum_contributes_succ {L : ℕ} (w : OutStr (L + 1)) (f : Leaf (L + 1) → ℤ) :
    ∑ τ : Leaf (L + 1) with Leaf.Contributes τ w, f τ
      = ∑ lam : Term with lam.Contributes (w 0),
          ∑ τ' : Leaf L with Leaf.Contributes τ' (Fin.tail w), f (Fin.cons lam τ') := by
  simp only [sum_filter, sum_strings_succ, Leaf.contributes_succ, Fin.cons_zero,
    Fin.tail_cons]
  refine sum_congr rfl fun lam _ => ?_
  by_cases h : lam.Contributes (w 0) <;> simp [h]

/-- In the proof of Lemma 8: the leaves contributing to `w` "are the leaves whose term at
level ℓ contributes to w_ℓ, independently for each ℓ". -/
theorem Leaf.filter_contributes_eq_piFinset {L : ℕ} (w : OutStr L) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w)
      = Fintype.piFinset fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ) := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rfl

/-- Membership in `Leaves(U)`. -/
@[simp]
theorem mem_Leaves {L : ℕ} {U : Finset (OutStr L)} {τ : Leaf L} :
    τ ∈ Leaves U ↔ ∃ w ∈ U, Leaf.Contributes τ w := by
  simp [Leaves]

/-! ### The two encodings at once -/

section encodeWith

variable {α : Type} [Fintype α] (c : Term → α → ℤ) {L : ℕ}

/-- The number `∑_u a[u] ∏_ℓ c_{τ_ℓ}(u_ℓ)`, for an array `a` on the strings over a finite alphabet
and the coefficients `c` of a family of linear forms, one for each term. By definition it is
`Φ_τ(a)` for `c = φ` and `Ψ_τ(b)` for `c = ψ`. -/
def encodeWith (τ : Leaf L) (a : (Fin L → α) → ℤ) : ℤ := ∑ u, a u * ∏ ℓ, c (τ ℓ) (u ℓ)

/-- For `L = 0` the only string is empty, and so are the products over the levels. -/
theorem encodeWith_zero (τ : Leaf 0) (a : (Fin 0 → α) → ℤ) : encodeWith c τ a = a Fin.elim0 := by
  simp [encodeWith, Subsingleton.elim (default : Fin 0 → α) Fin.elim0]

/-- The number at the leaf `λτ'` for `a` is the number at the leaf `τ'` for `∑_s c_λ(s) a_s`. -/
theorem encodeWith_cons (lam : Term) (τ' : Leaf L) (a : (Fin (L + 1) → α) → ℤ) :
    encodeWith c (Fin.cons lam τ' : Leaf (L + 1)) a
      = encodeWith c τ' fun u' => ∑ s, c lam s * sliceAt a s u' := by
  simp only [encodeWith, sum_strings_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    sliceAt, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u' _ => sum_congr rfl fun s _ => by ring

end encodeWith

/-! ### Lemma 7 -/

/-- In the proof of Lemma 7: "for every leaf λτ' we have
Φ_{λτ'}(a) = ∑_s φ_λ(s) Φ_{τ'}(a_s) = Φ_{τ'}(A_λ)". -/
theorem Phi_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (a : LeftStr (L + 1) → ℤ) :
    Phi (Fin.cons lam τ' : Leaf (L + 1)) a = Phi τ' (encodeStepL lam a) :=
  encodeWith_cons phi lam τ' a

/-- In the proof of Lemma 7: "and similarly Ψ_{λτ'}(b) = Ψ_{τ'}(B_λ)". -/
theorem Psi_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (b : RightStr (L + 1) → ℤ) :
    Psi (Fin.cons lam τ' : Leaf (L + 1)) b = Psi τ' (encodeStepR lam b) :=
  encodeWith_cons psi lam τ' b

/-- "For L = 0, the only leaf is the empty string τ, and Φ_τ(a) = a […], as the products over the
levels are empty" (proof of Lemma 7). -/
private theorem Phi_zero (τ : Leaf 0) (a : LeftStr 0 → ℤ) : Phi τ a = a Fin.elim0 :=
  encodeWith_zero phi τ a

/-- "and Ψ_τ(b) = b" (proof of Lemma 7). -/
private theorem Psi_zero (τ : Leaf 0) (b : RightStr 0 → ℤ) : Psi τ b = b Fin.elim0 :=
  encodeWith_zero psi τ b

/-- **Lemma 7**, first half.  "At the leaf τ, Full(a, b) multiplies Φ_τ(a) by Ψ_τ(b)". -/
theorem Lemma7.multiplied_at_leaf {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) :
    Full.multipliedAt L a b τ = (Phi τ a, Psi τ b) := by
  induction L with
  | zero =>
    rw [Phi_zero, Psi_zero]
    rfl
  | succ L ih =>
    -- The leaf `τ` is `λ τ'` with `λ = τ 0` and `τ' = Fin.tail τ`. By steps (2) and (3) it is the
    -- leaf `τ'` of `Full(A_λ, B_λ)`.
    have hstep : Full.multipliedAt (L + 1) a b τ
        = Full.multipliedAt L (encodeStepL (τ 0) a) (encodeStepR (τ 0) b) (Fin.tail τ) := rfl
    rw [hstep, ih, ← Phi_cons, ← Psi_cons, Fin.cons_self_tail]

/-- Step (4) of `Full`, as it is read in the proof of Lemma 7:
`c[z w'] = ∑_{λ contributing to z} C_λ[w']`. -/
theorem Full_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    Full (L + 1) a b w = ∑ lam : Term with lam.Contributes (w 0),
      Full L (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  rw [Term.sum_contributes]
  rfl

/-- In the proof of Lemma 7:
`Mult(a, b)[z w'] = ∑_{λ contributing to z} Mult(A_λ, B_λ)[w']`. -/
theorem Mult_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    Mult a b w = ∑ lam : Term with lam.Contributes (w 0),
      Mult (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  simp only [Mult, Leaf.sum_contributes_succ, Phi_cons, Psi_cons]

/-- **Lemma 7**, second half.  "and it returns Mult(a, b)." -/
theorem Lemma7.returns_Mult {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    Full L a b = Mult a b := by
  induction L with
  | zero =>
    funext w
    simp [Full, Full.run, Mult, Leaf.Contributes, Phi_zero, Psi_zero]
  | succ L ih =>
    funext w
    simp only [Full_succ, Mult_succ, ih]

/-- **Lemma 7**.  "At the leaf τ, Full(a, b) multiplies Φ_τ(a) by Ψ_τ(b), and it returns
Mult(a, b)." -/
theorem lemma_7 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    (∀ τ : Leaf L, Full.multipliedAt L a b τ = (Phi τ a, Psi τ b)) ∧ Full L a b = Mult a b :=
  ⟨Lemma7.multiplied_at_leaf a b, Lemma7.returns_Mult a b⟩

/-! ### Lemma 8 -/

/-- The display in the proof of Lemma 8: the sum, over the leaves `τ` contributing
to `w`, of `∏_ℓ φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ)` "is the product of sums ∏_ℓ ∑_{τ_ℓ contributing to w_ℓ}
φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ) = ∏_ℓ γ(u_ℓ, v_ℓ, w_ℓ) by (3)". -/
theorem prod_gamma_eq_sum_contributes {L : ℕ} (u : LeftStr L) (v : RightStr L) (w : OutStr L) :
    ∏ ℓ, gamma (u ℓ) (v ℓ) (w ℓ)
      = ∑ τ : Leaf L with Leaf.Contributes τ w, (∏ ℓ, phi (τ ℓ) (u ℓ)) * ∏ ℓ, psi (τ ℓ) (v ℓ) := by
  simp only [gamma]
  rw [prod_univ_sum, Leaf.filter_contributes_eq_piFinset]
  exact sum_congr rfl fun τ _ => prod_mul_distrib

/-- **Lemma 8**.  "For all arrays a, b and every output string w,
Mult(a, b)[w] = ∑_{u,v} γ(u₁, v₁, w₁) γ(u₂, v₂, w₂) ⋯ γ(u_L, v_L, w_L) a[u] b[v],
the sum over all left strings u and right strings v." -/
theorem lemma_8 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : OutStr L) :
    Mult a b w = ∑ u, ∑ v, (∏ ℓ, gamma (u ℓ) (v ℓ) (w ℓ)) * a u * b v := by
  -- "the coefficient of a[u] b[v] in (2) is ∑_τ ∏_ℓ φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ), summed over the
  -- leaves τ contributing to w": expand `Φ_τ(a) Ψ_τ(b)` and sum over `τ` last.
  simp only [Mult, Phi, Psi, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_gamma_eq_sum_contributes, sum_mul, sum_mul]
  exact sum_congr rfl fun τ _ => by ring

end ThreeSumApsp

end
end

section

/-!
# Lemma 9: one run of `Full` computes all the products `X_Q Y_Q`

Section 2.3.3. The inner set of a string is the set of the levels at which it has
an inner variable (`p`, `q` or `z₀`). For a set `Q` of `m` levels, the left strings with inner set
`Q` index the entries of an `N₀ × D` matrix `X_Q`, the right strings those of a `D × N₀` matrix
`Y_Q`, and the output strings those of the product `X_Q Y_Q`. The arrays `a` and `b` hold all the
`X_Q` and all the `Y_Q` side by side. Lemma 9 says that `Mult(a, b)[w] = (X_Q Y_Q)[w]` for every
output string `w` with such an inner set.

* The strings with inner set `Q` are `leftStrOf Q hQ r π`, `rightStrOf Q hQ π c` and
  `outStrOf Q hQ r c` (`existsUnique_leftStr`, `existsUnique_rightStr`, `existsUnique_outStr`). At
  the first two the arrays hold `X_Q[r, π]` and `Y_Q[π, c]` (`arrayL_leftStrOf`,
  `arrayR_rightStrOf`).
* The two facts about `γ` that the proof needs are finite checks on the definition of `gamma`
  (`gamma_z0`, `gamma_x_y_z`); no other lemma is used for them.
* The proof of Lemma 9. By Lemma 8 the entry at `w` is a sum over all pairs `(u, v)`. In a summand
  that is not zero, `u` has inner set `Q`, the row of `w` as its outer part and some inner part `π`,
  and `v` has inner set `Q`, the column of `w` as its outer part and the same inner part
  (`exists_of_summand_ne_zero`). Each of these summands has coefficient 1 (`prod_gamma_eq_one`).
  Their sum is the entry of the matrix product (`Mult_arrays_eq_mul`, `lemma_9`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### The sizes of the matrices, and Figure 4 -/

/-- Section 2.3.3: there are `N₀` strings of `L - m` outer left (or right) variables. -/
theorem card_outerStr (L m : ℕ) : Fintype.card (OuterStr L m) = N0 L m := by
  simp [N0]

/-- Section 2.3.3: there are `D` strings of `m` inner left (or right) variables. -/
theorem card_innerStr (m : ℕ) : Fintype.card (InnerStr m) = D m := by
  simp [D]

/-- Section 2.3.3: there are `K = binom(L, m)` subsets `Q` of `{1, …, L}` of size `m`. -/
theorem card_subsets_eq_K (L m : ℕ) :
    (univ.filter fun Q : Finset (Fin L) => Q.card = m).card = K L m := by
  rw [univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_fin, K]

/-- Figure 4, for `L = 6` and `m = 2`.  This docstring counts levels and indices from 1,
as the paper does; the Lean text counts them from 0, so that the inner set {2, 5} is `{1, 4}` and x₁
is `.x 0`.  The strings `u = x₁ p₁₁ x₂ x₃ p₂₂ x₁`, `v = y₃ q₁₁ y₁ y₃ q₂₂ y₂` and
`w = z₁₃ z₀ z₂₁ z₃₃ z₀ z₁₂` have the inner set `{2, 5}`; `u` has the outer part `x₁x₂x₃x₁` and the
inner part `p₁₁p₂₂`; `v` has the inner part `q₁₁q₂₂` and the outer part `y₃y₁y₃y₂`; `w` has the row
`x₁x₂x₃x₁` and the column `y₃y₁y₃y₂`.  The sizes `81 × 16`, `16 × 81` and `81 × 81` of the matrices
and the number `binom(6, 2) = 15` of products, which the figure also shows, are not stated here. -/
theorem figure_4 :
    innerSetL (![.x 0, .p 0 0, .x 1, .x 2, .p 1 1, .x 0] : LeftStr 6) = {1, 4}
      ∧ innerSetR (![.y 2, .q 0 0, .y 0, .y 2, .q 1 1, .y 1] : RightStr 6) = {1, 4}
      ∧ innerSetO (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6) = {1, 4}
      ∧ ∃ (hu : (innerSetL (![.x 0, .p 0 0, .x 1, .x 2, .p 1 1, .x 0] : LeftStr 6)).card = 2)
          (hv : (innerSetR (![.y 2, .q 0 0, .y 0, .y 2, .q 1 1, .y 1] : RightStr 6)).card = 2)
          (hw : (innerSetO (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6)).card = 2),
          outerPartL _ hu = ![0, 1, 2, 0] ∧ innerPartL _ hu = ![(0, 0), (1, 1)]
            ∧ innerPartR _ hv = ![(0, 0), (1, 1)] ∧ outerPartR _ hv = ![2, 0, 2, 1]
            ∧ rowO _ hw = ![0, 1, 2, 0] ∧ colO _ hw = ![2, 0, 2, 1] := by
  have hQ : ({1, 4} : Finset (Fin 6)).card = 2 := by decide
  -- The paper's levels 2 and 5 are the levels 1 and 4 here. These two and the other four, in order:
  have hinn : ⇑(innerLevel ({1, 4} : Finset (Fin 6)) hQ) = ![1, 4] :=
    (orderEmbOfFin_unique hQ (by decide) (by decide)).symm
  have hout : ⇑(outerLevel ({1, 4} : Finset (Fin 6)) hQ) = (![0, 2, 3, 5] : Fin (6 - 2) → Fin 6) :=
    (orderEmbOfFin_unique (card_compl_of_card_eq _ hQ) (by decide) (by decide)).symm
  have hL : innerSetL (![.x 0, .p 0 0, .x 1, .x 2, .p 1 1, .x 0] : LeftStr 6) = {1, 4} := by decide
  have hR : innerSetR (![.y 2, .q 0 0, .y 0, .y 2, .q 1 1, .y 1] : RightStr 6) = {1, 4} := by decide
  have hO : innerSetO (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6) = {1, 4} := by decide
  refine ⟨hL, hR, hO, hL.symm ▸ hQ, hR.symm ▸ hQ, hO.symm ▸ hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    funext k
    simp only [outerPartL, innerPartL, innerPartR, outerPartR, rowO, colO, hinn, hout,
      innerLevel_congr _ hQ hL, outerLevel_congr _ hQ hL, innerLevel_congr _ hQ hR,
      outerLevel_congr _ hQ hR, outerLevel_congr _ hQ hO]
    decide +revert

/-! ### The input arrays -/

/-- The entry of the left input array at the string with inner set `Q`, outer part `r` and inner
part `π` is `X_Q[r, π]`. -/
@[simp]
theorem arrayL_leftStrOf {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (r : OuterStr L m) (π : InnerStr m) :
    arrayL m X (leftStrOf Q hQ r π) = X Q r π := by
  have h : (innerSetL (leftStrOf Q hQ r π)).card = m := by rw [innerSetL_leftStrOf, hQ]
  rw [arrayL, dif_pos h, outerPartL_leftStrOf, innerPartL_leftStrOf, innerSetL_leftStrOf]

/-- The entry of the right input array at the string with inner set `Q`, inner part `π` and outer
part `c` is `Y_Q[π, c]`. -/
@[simp]
theorem arrayR_rightStrOf {L m : ℕ} (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (π : InnerStr m) (c : OuterStr L m) :
    arrayR m Y (rightStrOf Q hQ π c) = Y Q π c := by
  have h : (innerSetR (rightStrOf Q hQ π c)).card = m := by rw [innerSetR_rightStrOf, hQ]
  rw [arrayR, dif_pos h, innerPartR_rightStrOf, outerPartR_rightStrOf, innerSetR_rightStrOf]

/-! ### The proof of Lemma 9 -/

/-- In the proof of Lemma 9: "the only monomials of G + E that contain z₀ are the p_ij q_ij
z₀, with coefficient 1." Stated for `γ(s, t, z₀)`, which is the coefficient of `s t z₀` in `G + E`
by `gamma_eq_coeff`. -/
theorem gamma_z0 (s : LeftVar) (t : RightVar) :
    gamma s t .z0 = if ∃ i j, s = .p i j ∧ t = .q i j then 1 else 0 := by
  decide +revert

/-- In the proof of Lemma 9: "The only monomial of G + E that contains z_ij and no inner
variable is x_i y_j z_ij, with coefficient 1". Stated for `γ(x_i', y_j', z_ij)`, which is the
coefficient of `x_i' y_j' z_ij` in `G + E` by `gamma_eq_coeff`. -/
theorem gamma_x_y_z (i' j' i j : Fin 3) :
    gamma (.x i') (.y j') (.z i j) = if i' = i ∧ j' = j then 1 else 0 := by
  decide +revert

/-- The statement on `γ(x_i', y_j', z_ij)` as it is used: if `s` and `t` are outer and
`γ(s, t, z_ij) ≠ 0`, then `(s, t) = (x_i, y_j)`. -/
private theorem eq_x_y_of_gamma_ne_zero {s : LeftVar} {t : RightVar} {i j : Fin 3}
    (hs : ¬ s.IsInner) (ht : ¬ t.IsInner) (h : gamma s t (.z i j) ≠ 0) : s = .x i ∧ t = .y j := by
  rcases s with i' | _
  · rcases t with j' | _
    · by_contra hne
      exact h ((gamma_x_y_z i' j' i j).trans
        (if_neg fun ⟨hi, hj⟩ => hne ⟨hi ▸ rfl, hj ▸ rfl⟩))
    · exact (ht trivial).elim
  · exact (hs trivial).elim

/-- The summands of Lemma 8 that can be nonzero. Let `w` be the output string with inner
set `Q`, row `r` and column `c`. If `γ(u_ℓ, v_ℓ, w_ℓ) ≠ 0` at every level and the inner sets of `u`
and `v` have `m` elements, then `u` has inner set `Q`, outer part `r` and some inner part `π`, and
`v` has inner set `Q`, outer part `c` and the inner part with the same indices. -/
private theorem exists_of_summand_ne_zero {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) {u : LeftStr L} {v : RightStr L}
    (hγ : ∀ ℓ, gamma (u ℓ) (v ℓ) (outStrOf Q hQ r c ℓ) ≠ 0) (hu : (innerSetL u).card = m)
    (hv : (innerSetR v).card = m) : ∃ π, u = leftStrOf Q hQ r π ∧ v = rightStrOf Q hQ π c := by
  simp only [outStrOf, forall_level_iff Q hQ, glue_innerLevel, glue_outerLevel] at hγ
  obtain ⟨hγin, hγout⟩ := hγ
  -- "at a level ℓ ∈ Q we have w_ℓ = z₀ […] So (u_ℓ, v_ℓ) = (p_ij, q_ij) for some i, j."
  have hin : ∀ k, ∃ ij : Fin 2 × Fin 2,
      u (innerLevel Q hQ k) = .p ij.1 ij.2 ∧ v (innerLevel Q hQ k) = .q ij.1 ij.2 := fun k => by
    by_contra hne
    exact hγin k ((gamma_z0 _ _).trans (if_neg fun ⟨i, j, h⟩ => hne ⟨(i, j), h⟩))
  choose π hπ using hin
  -- "Thus u and v have an inner variable at every level of Q, and their inner sets are therefore
  -- exactly Q."  So "u_ℓ and v_ℓ are outer" at the levels outside Q.
  have huQ : innerSetL u = Q :=
    filter_eq_of_forall_innerLevel Q hQ (fun k => by rw [(hπ k).1]; trivial) hu
  have hvQ : innerSetR v = Q :=
    filter_eq_of_forall_innerLevel Q hQ (fun k => by rw [(hπ k).2]; trivial) hv
  have huout := ((filter_eq_iff_forall_level Q hQ).mp huQ).2
  have hvout := ((filter_eq_iff_forall_level Q hQ).mp hvQ).2
  -- "at a level ℓ ∉ Q we have w_ℓ = z_ij for some i, j […] so (u_ℓ, v_ℓ) = (x_i, y_j)."
  have hout : ∀ k, u (outerLevel Q hQ k) = .x (r k) ∧ v (outerLevel Q hQ k) = .y (c k) :=
    fun k => eq_x_y_of_gamma_ne_zero (huout k) (hvout k) (hγout k)
  exact ⟨π, (eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).1, fun k => (hout k).1⟩,
    (eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).2, fun k => (hout k).2⟩⟩

/-- In the proof of Lemma 9: the coefficient of the summand of `π` "is 1". -/
private theorem prod_gamma_eq_one {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) (π : InnerStr m) :
    ∏ ℓ, gamma (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ) (outStrOf Q hQ r c ℓ) = 1 := by
  have hone : ∀ ℓ,
      gamma (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ) (outStrOf Q hQ r c ℓ) = 1 := by
    simp only [forall_level_iff Q hQ, leftStrOf, rightStrOf, outStrOf, glue_innerLevel,
      glue_outerLevel]
    exact ⟨fun _ => (gamma_z0 _ _).trans (if_pos ⟨_, _, rfl, rfl⟩),
      fun _ => (gamma_x_y_z _ _ _ _).trans (if_pos ⟨rfl, rfl⟩)⟩
  exact prod_eq_one fun ℓ _ => hone ℓ

/-- Lemma 9 for the output string with inner set `Q`, row `r` and column `c`: by Lemma 8 the entry
is a sum over all pairs `(u, v)`, and the summands that remain are those of the matrix product. -/
theorem Mult_arrays_eq_mul {L m : ℕ} (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) :
    Mult (arrayL m X) (arrayR m Y) (outStrOf Q hQ r c) = (X Q * Y Q) r c := by
  -- To show: `∑_{(u,v)} ∏_ℓ γ(u_ℓ, v_ℓ, w_ℓ) a[u] b[v] = ∑_π X_Q[r, π] Y_Q[π, c]`. The right-hand
  -- side is the part of the left-hand side over the pairs `(u, v)` that belong to some `π`.
  rw [lemma_8, Matrix.mul_apply, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun π => (leftStrOf Q hQ r π, rightStrOf Q hQ π c)) ?_ _ _ ?_ ?_
  · -- "There is one such summand for each of the D strings π".
    exact fun π π' h => (leftStrOf_inj.mp (congrArg Prod.fst h)).2
  · -- Every other summand is zero.  "a[u] b[v] ≠ 0 requires the inner sets of u and v to have
    -- exactly m elements."
    rintro ⟨u, v⟩ hnot
    by_contra hne
    obtain ⟨⟨hγ, ha⟩, hb⟩ : ((∏ ℓ, gamma (u ℓ) (v ℓ) (outStrOf Q hQ r c ℓ)) ≠ 0
        ∧ arrayL m X u ≠ 0) ∧ arrayR m Y v ≠ 0 := by
      simpa only [mul_ne_zero_iff] using hne
    obtain ⟨π, rfl, rfl⟩ := exists_of_summand_ne_zero Q hQ r c
      (fun ℓ => prod_ne_zero_iff.mp hγ ℓ (mem_univ ℓ))
      (by_contra fun h => ha (dif_neg h)) (by_contra fun h => hb (dif_neg h))
    exact hnot ⟨π, rfl⟩
  · -- The summand of `π` is `1 · X_Q[r, π] · Y_Q[π, c]`.
    intro π
    rw [prod_gamma_eq_one, one_mul, arrayL_leftStrOf, arrayR_rightStrOf]

/-- **Lemma 9**.  "For the input arrays a, b above and every output string w whose inner
set Q has exactly m elements, Mult(a, b)[w] = (X_Q Y_Q)[w]."  (Equation (4).) -/
theorem lemma_9 {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Y : Finset (Fin L) → RightMat L m)
    (w : OutStr L) (h : (innerSetO w).card = m) :
    Mult (arrayL m X) (arrayR m Y) w
      = (X (innerSetO w) * Y (innerSetO w)) (rowO w h) (colO w h) := by
  -- `w` is the output string with the inner set, the row and the column of `w`.
  conv_lhs => rw [outStr_eq_outStrOf h rfl h]
  exact Mult_arrays_eq_mul X Y (innerSetO w) h (rowO w h) (colO w h)

/-- Section 2.3.3: "one run of Full […] computes all K of the products X_Q Y_Q." -/
theorem Full_arrays_eq_mul {L m : ℕ} (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) :
    Full L (arrayL m X) (arrayR m Y) (outStrOf Q hQ r c) = (X Q * Y Q) r c := by
  rw [Lemma7.returns_Mult]
  exact Mult_arrays_eq_mul X Y Q hQ r c

end ThreeSumApsp

end
end

section

/-!
# The tiling of the `N × D × N` product

Section 2.3.4. One run of `Full` computes `K` products of shape `N₀ × D × N₀` (Lemma 9).
To multiply an `N × D` matrix `X` by a `D × N` matrix `Y`, cut `X` into row blocks and `Y` into
column blocks of size `N₀`, group the blocks into bands of `K₀ = ⌊√K⌋` blocks, and call a row band
together with a column band a tile. Each tile is one run of `Full`, on a `K₀ × K₀` grid of block
products.

* The numbers: `K₀² ≤ K ≤ 4 K₀²` (`K0_sq_le_K`, `K_le_four_mul_K0_sq`), padding `N ≥ K₀ N₀` to
  a multiple of `K₀ N₀` at most doubles it (`le_padN`, `padN_lt_add_bandSize`, `padN_le_two_mul`),
  and there are at most `4N²/M` tiles, where `N` is the padded size (`card_tiles_mul_M_le`).
* A table of `K₀²` distinct subsets of size `m` exists (`nonempty_layout`; no later proof uses
  this).
* One run computes all the block products of a tile (`Full_bandArray_eq_block_mul`, from Lemma 9),
  and the entry `(XY)[I, J]` is the output of the run on the tile of `(I, J)` at the output string
  of `(I, J)` (`Full_bandArray_eq_mul`).
* Different positions of a tile have different output strings (`outStrOfPos_injective`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### The numbers -/

/-- Section 2.3.4: "K₀² ≤ K". -/
theorem K0_sq_le_K (L m : ℕ) : K0 L m ^ 2 ≤ K L m :=
  Nat.sqrt_le' _

/-- Section 2.3.4: "K₀ ≥ √K / 2", squared. -/
theorem K_le_four_mul_K0_sq (L m : ℕ) : K L m ≤ 4 * K0 L m ^ 2 := by
  have hlt : K L m < (K0 L m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  rcases Nat.eq_zero_or_pos (K0 L m) with h0 | h0
  · rw [h0] at hlt ⊢
    omega
  · calc K L m ≤ (K0 L m + 1) ^ 2 := hlt.le
      _ ≤ (2 * K0 L m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * K0 L m ^ 2 := by ring

/-- A band has at least one row. -/
theorem bandSize_pos {L m : ℕ} (hmL : m ≤ L) : 0 < bandSize L m :=
  Nat.mul_pos (K0_pos hmL) (N0_pos L m)

/-- Section 2.3.4: "we first pad N to a multiple of K₀ N₀". -/
theorem bandSize_dvd_padN (L m N : ℕ) : bandSize L m ∣ padN L m N :=
  Dvd.intro_left _ rfl

/-- The padded size is at least `N`.

NOTE. `m ≤ L` is left implicit in the paper. For `m > L` there is no subset of size `m` and
`K₀ = 0`. -/
theorem le_padN {L m : ℕ} (hmL : m ≤ L) (N : ℕ) : N ≤ padN L m N := by
  have h := Nat.lt_div_mul_add (a := N + bandSize L m - 1) (bandSize_pos hmL)
  unfold padN numBands
  omega

/-- The padded size is the least multiple of `K₀ N₀` that is at least `N`: it is less than
`N + K₀ N₀`.

NOTE. `m ≤ L` is left implicit in the paper. -/
theorem padN_lt_add_bandSize {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    padN L m N < N + bandSize L m := by
  have h := Nat.div_mul_le_self (N + bandSize L m - 1) (bandSize L m)
  have hb := bandSize_pos hmL
  unfold padN numBands
  omega

/-- Section 2.3.4: the padding "at most doubles N since N ≥ K₀ N₀". -/
theorem padN_le_two_mul (L m N : ℕ) (hN : K0 L m * N0 L m ≤ N) : padN L m N ≤ 2 * N := by
  rcases Nat.lt_or_ge L m with hLm | hmL
  · -- for `m > L` there are no subsets, `K₀ = 0`, and the padded size is 0
    have hK : K0 L m = 0 := by simp [K0, K, Nat.choose_eq_zero_of_lt hLm]
    simp [padN, bandSize, hK]
  · have h := padN_lt_add_bandSize hmL N
    have hN' : bandSize L m ≤ N := hN
    omega

/-- The number of tiles is the square of the number of bands. -/
theorem card_tiles (L m N : ℕ) : (tiles L m N).card = numBands L m N ^ 2 := by
  simp [tiles, sq]

/-- Section 2.3.4: "there are (N / K₀N₀)² ≤ 4N²/M tiles", where `N` is the padded size.  The
inequality is multiplied out. -/
theorem card_tiles_mul_M_le (L m N : ℕ) : (tiles L m N).card * M L m ≤ 4 * padN L m N ^ 2 := by
  rw [card_tiles]
  calc numBands L m N ^ 2 * M L m
      = numBands L m N ^ 2 * N0 L m ^ 2 * K L m := by unfold M; ring
    _ ≤ numBands L m N ^ 2 * N0 L m ^ 2 * (4 * K0 L m ^ 2) :=
        Nat.mul_le_mul_left _ (K_le_four_mul_K0_sq L m)
    _ = 4 * padN L m N ^ 2 := by unfold padN bandSize; ring

/-! ### The table of subsets and the matrices of a tile -/

/-- Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m": this can be done.

NOTE.  `m ≤ L` is left implicit in the paper; it is a field of `Layout`. -/
theorem nonempty_layout {L m : ℕ} (hmL : m ≤ L) : Nonempty (Layout L m) := by
  have hcard : Fintype.card (Fin (K0 L m) × Fin (K0 L m))
      ≤ Fintype.card {Q : Finset (Fin L) // Q.card = m} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, card_subsets_eq_K, ← sq]
    exact K0_sq_le_K L m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨{ hmL := hmL
           rowIdx := (Fintype.equivFinOfCardEq (card_outerStr L m)).symm
           colIdx := (Fintype.equivFinOfCardEq (card_outerStr L m)).symm
           innerIdx := (Fintype.equivFinOfCardEq (card_innerStr m)).symm
           table := fun gh => (e gh).1
           table_card := fun gh => (e gh).2
           table_injective := fun _ _ h => e.injective (Subtype.ext h) }⟩

/-- The subsets in the table are distinct, so a sum over the table that selects the subset of the
block product `gh` has one term. -/
private theorem sum_table_eq {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (∑ gh', if lay.table gh' = lay.table gh then F gh' else 0) = F gh := by
  simp [lay.table_injective.eq_iff]

/-- Section 2.3.4: "In a tile, let X_Q and Y_Q be the row block and the column block of the block
product with subset Q".  For `X_Q`: it is the `g`-th row block of the row band. -/
@[simp]
theorem bandFamilyL_table {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) :
    bandFamilyL lay X β (lay.table (g, h)) = rowBlock lay X (β * K0 L m + g) :=
  sum_table_eq lay _ (g, h)

/-- The matrix `Y_Q` of the block product in position `(g, h)` is the `h`-th column block of the
column band. -/
@[simp]
theorem bandFamilyR_table {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) :
    bandFamilyR lay Y β (lay.table (g, h)) = colBlock lay Y (β * K0 L m + h) :=
  sum_table_eq lay _ (g, h)

/-- Section 2.3.4: "and let X_Q = Y_Q = 0 for the other subsets Q."  For `X_Q`. -/
theorem bandFamilyL_eq_zero {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (β : ℕ) {Q : Finset (Fin L)} (hQ : ∀ gh, lay.table gh ≠ Q) : bandFamilyL lay X β Q = 0 :=
  sum_eq_zero fun gh _ => if_neg (hQ gh)

/-- Section 2.3.4: "and let X_Q = Y_Q = 0 for the other subsets Q."  For `Y_Q`. -/
theorem bandFamilyR_eq_zero {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (β : ℕ) {Q : Finset (Fin L)} (hQ : ∀ gh, lay.table gh ≠ Q) : bandFamilyR lay Y β Q = 0 :=
  sum_eq_zero fun gh _ => if_neg (hQ gh)

/-! ### One run of `Full` for each tile -/

/-- Section 2.3.4: "Then one run of Full computes all K₀² block products of the tile (Lemma 9)".
The tile is that of the row band `β` and the column band `β'`; the block product in position `(g,
h)` of its grid is the product of the row block `β K₀ + g` by the column block `β' K₀ + h`. -/
theorem Full_bandArray_eq_block_mul {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β β' : ℕ)
    (g h : Fin (K0 L m)) (r c : OuterStr L m) :
    Full L (bandArrayL lay X β) (bandArrayR lay Y β')
        (outStrOf (lay.table (g, h)) (lay.table_card (g, h)) r c)
      = (rowBlock lay X (β * K0 L m + g) * colBlock lay Y (β' * K0 L m + h)) r c := by
  rw [bandArrayL, bandArrayR, Full_arrays_eq_mul, bandFamilyL_table, bandFamilyR_table]

/-- A row (or column) is recovered from its band, the position of its block in the band and its
position in the block. -/
private theorem position_decomp {L m : ℕ} (lay : Layout L m) (I : ℕ) :
    (bandOf L m I * K0 L m + (blockOf lay I : ℕ)) * N0 L m + (offsetOf L m I : ℕ) = I := by
  have hband : bandOf L m I = I / N0 L m / K0 L m := by
    rw [bandOf, bandSize, Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hblock : bandOf L m I * K0 L m + (blockOf lay I : ℕ) = I / N0 L m := by
    rw [hband]
    exact Nat.div_add_mod' _ _
  rw [hblock]
  exact Nat.div_add_mod' _ _

/-- Section 2.3.4: "and running it on every tile computes all of XY." The entry `(XY)[I, J]` is the
output of the run on the tile of `(I, J)` at the output string of `(I, J)`. -/
theorem Full_bandArray_eq_mul {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    Full L (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J)) (outStrOfPos lay I J)
      = (X * Y) I J := by
  unfold outStrOfPos
  rw [Full_bandArray_eq_block_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp lay.innerIdx]
  -- Both sides are sums over the `D` inner indices; the summands agree because row `I` is recovered
  -- from its band, block and place in the block, and likewise column `J`.
  refine sum_congr rfl fun k _ => ?_
  simp only [rowBlock, colBlock, Equiv.symm_apply_apply, position_decomp, padRows, padCols,
    I.isLt, J.isLt, dif_pos, Fin.eta]

/-- The entry `(XY)[I, J]` as a value of `Mult`, that is, as a sum over leaves (equation (2)). This
is the form in which Section 4 uses the tiling ("by (2) and Lemma 9, (X_Q Y_Q)[w] is the sum of the
products at the leaves contributing to w"). -/
theorem Mult_bandArray_eq_mul {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    Mult (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J)) (outStrOfPos lay I J)
      = (X * Y) I J := by
  rw [← Lemma7.returns_Mult]
  exact Full_bandArray_eq_mul lay X Y I J

/-- Every row and every column lies in one of the bands.

NOTE.  `m ≤ L` is left implicit in the paper. -/
theorem bandOf_lt_numBands {L m : ℕ} (hmL : m ≤ L) (N I : ℕ) (hI : I < N) :
    bandOf L m I < numBands L m N := by
  rw [bandOf, Nat.div_lt_iff_lt_mul (bandSize_pos hmL)]
  exact hI.trans_le (le_padN hmL N)

/-! ### The output string of a position -/

/-- Section 2.4.4: the inner set of the output string of a position is "the subset Q of the block
product containing (I, J)". -/
theorem innerSetO_outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) :
    innerSetO (outStrOfPos lay I J) = lay.table (blockOf lay I, blockOf lay J) :=
  innerSetO_outStrOf _ _ _ _

/-- The inner set of the output string of a position has exactly `m` elements. -/
theorem card_innerSetO_outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) :
    (innerSetO (outStrOfPos lay I J)).card = m :=
  innerSetO_outStrOfPos lay I J ▸ lay.table_card _

/-- Used implicitly in Section 2.4.4 ("is indexed by one output string of T", "report […] the value
at its output string"): different positions of the same tile have different output strings. -/
theorem outStrOfPos_injective {L m : ℕ} (lay : Layout L m) (I J I' J' : ℕ)
    (hI : bandOf L m I = bandOf L m I') (hJ : bandOf L m J = bandOf L m J')
    (h : outStrOfPos lay I J = outStrOfPos lay I' J') : I = I' ∧ J = J' := by
  -- The two strings have the same inner set, row and column; so the two positions lie in the same
  -- block product and at the same place in it.
  obtain ⟨hQ, hr, hc⟩ := outStrOf_inj.mp h
  obtain ⟨hblockI, hblockJ⟩ := Prod.mk.inj (lay.table_injective hQ)
  constructor
  · rw [← position_decomp lay I, ← position_decomp lay I', hI, hblockI,
      lay.rowIdx.injective hr]
  · rw [← position_decomp lay J, ← position_decomp lay J', hJ, hblockJ,
      lay.colIdx.injective hc]

end ThreeSumApsp

end
end

section

/-!
# Strings of digits as numbers

The paper indexes its arrays by strings (Section 2.3.1).  A program indexes them by numbers: the
string `d₁ d₂ ⋯ d_n` of digits in base `b` is coded by the number `d₁ b^{n-1} + ⋯ + d_n`.  The first
digit (the paper's level 1) is the most significant one, so the strings that begin with a given
digit have consecutive codes, and a slice of an array is a contiguous part of it.

* `code` is the number of a string, `digit` reads one digit of a number, `digitList` all of them,
  and `ofDigitList` is Horner's rule.
* `code` and `digit` undo each other (`digit_code`, `code_digit`), so the strings of length `n`
  correspond to the numbers below `b^n` (`codeEquiv`).
* For lists of digits, `digitList` undoes `ofDigitList` (`digitList_ofDigitList`). A list of `n`
  digits has a value below `b^n` (`ofDigitList_lt`), which determines it (`eq_of_ofDigitList_eq`).
  One more digit at the end is one more step of Horner's rule (`ofDigitList_append_singleton`,
  `ofDigitList_take_succ`).
* For an alphabet `α` whose letters are numbered by `e : α ≃ Fin b`, `codeStr e` and `decodeStr e`
  go from strings over `α` to numbers and back, so these strings, too, correspond to the numbers
  below `b^n` (`strEquiv`).  `digitsStr e` is the list of the digits of such a string; Horner's rule
  computes the code from it (`ofDigitList_digitsStr`).

Mathlib's `Nat.ofDigits` and `finFunctionFinEquiv` put the least significant digit first, so they
would make a slice a scattered part of an array; this is why the codes are defined here.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Strings of numbers below `b` -/

/-- The number with the digits `d 0, d 1, …, d (n-1)` in base `b`, most significant digit first. -/
def code (b : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => d 0 * b ^ n + code b (Fin.tail d)

/-- The digit number `ℓ` (counted from 0, most significant first) of the `n`-digit number `c` in
base `b`. -/
def digit (b n c ℓ : ℕ) : ℕ := c / b ^ (n - 1 - ℓ) % b

/-- The `n` digits of `c` in base `b`, most significant first, as a list. -/
def digitList (b n c : ℕ) : List ℕ := (List.range n).map (digit b n c)

/-- Horner's rule: the number with the given list of digits, most significant first. -/
def ofDigitList (b : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc x => acc * b + x) 0

/-- The code of the digit `s` followed by the string `d`. -/
theorem code_cons (b : ℕ) {n : ℕ} (s : ℕ) (d : Fin n → ℕ) :
    code b (Fin.cons s d : Fin (n + 1) → ℕ) = s * b ^ n + code b d := by
  rw [code, Fin.cons_zero, Fin.tail_cons]

/-- Horner's rule, started with `acc`, shifts `acc` by `n` digits and adds the code. -/
private theorem foldl_ofFn (b : ℕ) {n : ℕ} (d : Fin n → ℕ) (acc : ℕ) :
    (List.ofFn d).foldl (fun acc x => acc * b + x) acc = acc * b ^ n + code b d := by
  induction n generalizing acc with
  | zero => simp [code]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, code, pow_succ, Fin.tail_def]
    ring

/-- The code is computed by Horner's rule, with one multiplication by `b` and one addition for each
digit. -/
theorem code_eq_ofDigitList (b : ℕ) {n : ℕ} (d : Fin n → ℕ) :
    code b d = ofDigitList b (List.ofFn d) := by
  rw [ofDigitList, foldl_ofFn, Nat.zero_mul, Nat.zero_add]

/-- An `n`-digit number is less than `b^n`. -/
theorem code_lt {b n : ℕ} {d : Fin n → ℕ} (hd : ∀ ℓ, d ℓ < b) : code b d < b ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have hrest : code b (Fin.tail d) < b ^ n := ih fun ℓ => hd _
    have hfirst : d 0 * b ^ n + b ^ n ≤ b * b ^ n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (hd 0)
    rw [code, pow_succ']
    omega

/-- The first digit and the rest, by division. -/
theorem code_div_mod {b n : ℕ} {d : Fin (n + 1) → ℕ} (hd : ∀ ℓ, d ℓ < b) :
    code b d / b ^ n = d 0 ∧ code b d % b ^ n = code b (Fin.tail d) := by
  have hrest : code b (Fin.tail d) < b ^ n := code_lt fun ℓ => hd _
  have hpos : 0 < b ^ n := Nat.zero_lt_of_lt hrest
  rw [code, Nat.add_comm]
  exact ⟨by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrest, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrest]⟩

/-- The digits after the first one are the digits of the remainder modulo `b^n`. -/
theorem digit_succ (b n c k : ℕ) (hk : k < n) :
    digit b (n + 1) c (k + 1) = digit b n (c % b ^ n) k := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [digit, digit, show e + (k + 1) + 1 - 1 - (k + 1) = e by omega,
    show e + (k + 1) - 1 - k = e by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self b k.succ_ne_zero)]

/-- The digits of the code are the digits. -/
theorem digit_code {b n : ℕ} {d : Fin n → ℕ} (hd : ∀ ℓ, d ℓ < b) (ℓ : Fin n) :
    digit b n (code b d) ℓ = d ℓ := by
  induction n with
  | zero => exact ℓ.elim0
  | succ n ih =>
    obtain ⟨hdiv, hmod⟩ := code_div_mod hd
    refine Fin.cases ?_ (fun k => ?_) ℓ
    · rw [digit, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hdiv, Nat.mod_eq_of_lt (hd 0)]
    · rw [Fin.val_succ, digit_succ b n _ k k.isLt, hmod]
      exact ih (d := Fin.tail d) (fun ℓ => hd _) k

/-- A digit is less than the base. -/
theorem digit_lt {b : ℕ} (hb : 0 < b) (n c ℓ : ℕ) : digit b n c ℓ < b :=
  Nat.mod_lt _ hb

/-- A number below `b^n` is the code of its digits. -/
theorem code_digit {b n c : ℕ} (hc : c < b ^ n) : code b (fun ℓ : Fin n => digit b n c ℓ) = c := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero, Nat.lt_one_iff] at hc
    rw [hc, code]
  | succ n ih =>
    rw [pow_succ'] at hc
    have hpos : 0 < b ^ n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hc)
    have hfirst : digit b (n + 1) c 0 = c / b ^ n := by
      rw [digit, Nat.sub_zero, Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hpos).mpr hc)
    have hrest : (Fin.tail fun ℓ : Fin (n + 1) => digit b (n + 1) c ℓ)
        = fun ℓ : Fin n => digit b n (c % b ^ n) ℓ :=
      funext fun k => digit_succ b n c k k.isLt
    rw [code, hrest, ih (Nat.mod_lt _ hpos), Fin.val_zero, hfirst]
    exact Nat.div_add_mod' c (b ^ n)

/-- Different strings have different codes. -/
theorem eq_of_code_eq {b n : ℕ} {d d' : Fin n → ℕ} (hd : ∀ ℓ, d ℓ < b) (hd' : ∀ ℓ, d' ℓ < b)
    (h : code b d = code b d') : d = d' := by
  funext ℓ
  rw [← digit_code hd ℓ, ← digit_code hd' ℓ, h]

/-- If some number is below `b^n` and `n` is not 0, the base is not 0. -/
theorem pos_of_lt_pow {b n c : ℕ} (hc : c < b ^ n) (hn : n ≠ 0) : 0 < b := by
  refine Nat.pos_of_ne_zero fun hb => ?_
  rw [hb, zero_pow hn] at hc
  exact Nat.not_lt_zero _ hc

/-- The strings of `n` digits in base `b` correspond to the numbers below `b^n`. -/
def codeEquiv (b n : ℕ) : (Fin n → Fin b) ≃ Fin (b ^ n) where
  toFun d := ⟨code b fun ℓ => (d ℓ : ℕ), code_lt fun ℓ => (d ℓ).isLt⟩
  invFun c := fun ℓ =>
    ⟨digit b n c ℓ, digit_lt (pos_of_lt_pow c.isLt (Nat.ne_zero_of_lt ℓ.isLt)) n c ℓ⟩
  left_inv d := funext fun ℓ => Fin.ext (digit_code (fun ℓ => (d ℓ).isLt) ℓ)
  right_inv c := Fin.ext (code_digit c.isLt)

/-! ## Lists of digits -/

/-- The list of the `n` digits of a number has `n` entries. -/
@[simp]
theorem length_digitList (b n c : ℕ) : (digitList b n c).length = n := by
  simp [digitList]

/-- Entry `i` of the list of digits is digit `i`. -/
@[simp]
theorem getElem_digitList (b n c : ℕ) {i : ℕ} (hi : i < (digitList b n c).length) :
    (digitList b n c)[i] = digit b n c i := by
  simp [digitList]

/-- The digits are below the base. -/
theorem lt_of_mem_digitList {b : ℕ} (hb : 0 < b) {n c x : ℕ} (hx : x ∈ digitList b n c) :
    x < b := by
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hx
  exact digit_lt hb n c ℓ

/-- The list of digits of a code. -/
theorem digitList_code {b n : ℕ} {d : Fin n → ℕ} (hd : ∀ ℓ, d ℓ < b) :
    digitList b n (code b d) = List.ofFn d := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simpa using digit_code hd ⟨i, by simpa using hi⟩

/-- The empty list of digits has the value `0`. -/
@[simp]
theorem ofDigitList_nil (b : ℕ) : ofDigitList b [] = 0 :=
  rfl

/-- One more digit at the end multiplies the value by `b` and adds the digit. -/
theorem ofDigitList_append_singleton (b : ℕ) (l : List ℕ) (x : ℕ) :
    ofDigitList b (l ++ [x]) = ofDigitList b l * b + x := by
  simp [ofDigitList]

/-- The value of the first `i + 1` digits, from the value of the first `i` digits. -/
theorem ofDigitList_take_succ (b : ℕ) (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    ofDigitList b (l.take (i + 1)) = ofDigitList b (l.take i) * b + l.getD i 0 := by
  rw [List.take_succ_getD l hi 0, ofDigitList_append_singleton]

/-- The value of a list of digits is the code of the list, read as a string. -/
theorem ofDigitList_eq_code (b : ℕ) (l : List ℕ) :
    ofDigitList b l = code b fun ℓ : Fin l.length => l[(ℓ : ℕ)] := by
  rw [code_eq_ofDigitList, List.ofFn_getElem]

/-- A number with `n` digits below `b` is below `b^n`. -/
theorem ofDigitList_lt {b : ℕ} (l : List ℕ) (hd : ∀ d ∈ l, d < b) :
    ofDigitList b l < b ^ l.length := by
  rw [ofDigitList_eq_code]
  exact code_lt fun ℓ => hd _ (List.getElem_mem ℓ.isLt)

/-- The digits of the value of a list of digits below `b` are the list. -/
theorem digitList_ofDigitList {b : ℕ} (l : List ℕ) (hd : ∀ d ∈ l, d < b) :
    digitList b l.length (ofDigitList b l) = l := by
  rw [ofDigitList_eq_code, digitList_code fun ℓ => hd _ (List.getElem_mem ℓ.isLt),
    List.ofFn_getElem]

/-- Two lists of the same length of digits below `b` with the same value are equal. -/
theorem eq_of_ofDigitList_eq {b : ℕ} (l l' : List ℕ) (hlen : l.length = l'.length)
    (hl : ∀ d ∈ l, d < b) (hl' : ∀ d ∈ l', d < b) (hval : ofDigitList b l = ofDigitList b l') :
    l = l' := by
  rw [← digitList_ofDigitList l hl, ← digitList_ofDigitList l' hl', hlen, hval]

/-! ## Strings over a numbered alphabet -/

variable {α : Type} {b : ℕ} (e : α ≃ Fin b)

/-- Strings over an alphabet `α` whose letters are numbered by `e : α ≃ Fin b`: the code of a
string. -/
def codeStr {n : ℕ} (u : Fin n → α) : ℕ := code b fun ℓ => (e (u ℓ) : ℕ)

/-- The string with a given code. -/
def decodeStr [NeZero b] (n c : ℕ) : Fin n → α :=
  fun ℓ => e.symm ⟨digit b n c ℓ, digit_lt (NeZero.pos b) n c ℓ⟩

/-- The code of the letter `s` followed by the string `u'`. -/
theorem codeStr_cons {n : ℕ} (s : α) (u' : Fin n → α) :
    codeStr e (Fin.cons s u' : Fin (n + 1) → α) = e s * b ^ n + codeStr e u' := by
  rw [codeStr, codeStr, ← code_cons]
  congr 1
  funext ℓ
  refine Fin.cases ?_ (fun k => ?_) ℓ <;> simp

/-- The code of a string of length `n` is less than `b^n`. -/
theorem codeStr_lt {n : ℕ} (u : Fin n → α) : codeStr e u < b ^ n :=
  code_lt fun ℓ => (e (u ℓ)).isLt

/-- Decoding undoes coding. -/
@[simp]
theorem decodeStr_codeStr [NeZero b] {n : ℕ} (u : Fin n → α) :
    decodeStr e n (codeStr e u) = u := by
  funext ℓ
  have hdigit := digit_code (d := fun ℓ => (e (u ℓ) : ℕ)) (fun ℓ => (e (u ℓ)).isLt) ℓ
  simp only [decodeStr, codeStr, hdigit, Fin.eta, Equiv.symm_apply_apply]

/-- Coding undoes decoding, for a number below `b^n`. -/
theorem codeStr_decodeStr [NeZero b] {n c : ℕ} (hc : c < b ^ n) :
    codeStr e (decodeStr e n c) = c := by
  simp only [codeStr, decodeStr, Equiv.apply_symm_apply]
  exact code_digit hc

/-- Different strings have different codes. -/
theorem codeStr_injective (n : ℕ) : Function.Injective (codeStr e : (Fin n → α) → ℕ) := by
  intro u u' h
  have hdigits := eq_of_code_eq (fun ℓ => (e (u ℓ)).isLt) (fun ℓ => (e (u' ℓ)).isLt) h
  exact funext fun ℓ => e.injective (Fin.ext (congrFun hdigits ℓ))

/-- The list of digits of the code of a string. -/
@[simp]
theorem digitList_codeStr {n : ℕ} (u : Fin n → α) :
    digitList b n (codeStr e u) = List.ofFn fun ℓ => (e (u ℓ) : ℕ) :=
  digitList_code fun ℓ => (e (u ℓ)).isLt

/-- The string with the code `s · b^n + c` is the letter with the digit `s` followed by the string
with the code `c`. -/
theorem decodeStr_cons [NeZero b] {n : ℕ} (s : α) {c : ℕ} (hc : c < b ^ n) :
    decodeStr e (n + 1) (e s * b ^ n + c) = Fin.cons s (decodeStr e n c) := by
  rw [← decodeStr_codeStr e (Fin.cons s (decodeStr e n c)), codeStr_cons,
    codeStr_decodeStr e hc]

/-- The strings of length `n` over `α` correspond to the numbers below `b^n`. -/
def strEquiv (n : ℕ) : (Fin n → α) ≃ Fin (b ^ n) :=
  (Equiv.arrowCongr (Equiv.refl _) e).trans (codeEquiv b n)

/-! ## The list of the digits of a string -/

/-- The digits of a string over an alphabet with numbered symbols, level 1 first. -/
def digitsStr {α : Type} {b : ℕ} (e : α ≃ Fin b) {n : ℕ} (u : Fin n → α) : List ℕ :=
  List.ofFn fun ℓ => (e (u ℓ) : ℕ)

section

variable {α : Type} {b : ℕ} (e : α ≃ Fin b) {n : ℕ}

theorem length_digitsStr (u : Fin n → α) : (digitsStr e u).length = n := List.length_ofFn

theorem digitsStr_lt (u : Fin n → α) : ∀ d ∈ digitsStr e u, d < b := by
  intro d hd
  obtain ⟨ℓ, rfl⟩ := List.mem_ofFn.mp hd
  exact (e _).isLt

theorem digitsStr_injective : Function.Injective (digitsStr e : (Fin n → α) → List ℕ) :=
  fun _ _ h => funext fun ℓ => e.injective (Fin.ext (congrFun (List.ofFn_injective h) ℓ))

/-- Every list of n digits below b is the list of digits of a string. -/
theorem exists_digitsStr (l : List ℕ) (hl : l.length = n) (hd : ∀ d ∈ l, d < b) :
    ∃ u : Fin n → α, digitsStr e u = l := by
  subst hl
  refine ⟨fun ℓ => e.symm ⟨l[ℓ], hd _ (List.getElem_mem _)⟩, ?_⟩
  simp only [digitsStr, Equiv.apply_symm_apply]
  exact List.ofFn_getElem

/-- The digit at a level. -/
theorem getD_digitsStr (u : Fin n → α) (ℓ : Fin n) : (digitsStr e u).getD ℓ 0 = e (u ℓ) := by
  simp [digitsStr, List.getD_eq_getElem?_getD]

/-- A list with n members and the right digit at every level is the list of digits of the
string. -/
theorem digitsStr_eq_of_getD (u : Fin n → α) {l : List ℕ} (hl : l.length = n)
    (h : ∀ ℓ : Fin n, l.getD ℓ 0 = e (u ℓ)) : digitsStr e u = l := by
  refine List.ext_getElem (by rw [length_digitsStr, hl]) fun i hi _ => ?_
  rw [length_digitsStr] at hi
  rw [← List.getD_eq_getElem l 0, h ⟨i, hi⟩]
  simp only [digitsStr, List.getElem_ofFn]

/-- A statement on all positions of a digit a ≠ 0 is a statement on levels (beyond the end of the
list `getD` gives 0, so a position of the digit a is a level). -/
theorem forall_getD_digitsStr (u : Fin n → α) {a : ℕ} (ha : a ≠ 0) (P : ℕ → Prop) :
    (∀ j, (digitsStr e u).getD j 0 = a → P j) ↔ ∀ ℓ : Fin n, (e (u ℓ) : ℕ) = a → P ℓ := by
  refine ⟨fun h ℓ hℓ => h ℓ ((getD_digitsStr e u ℓ).trans hℓ), fun h j hj => ?_⟩
  have hjn : j < n := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by rw [length_digitsStr]; omega)] at hj
    exact ha hj.symm
  exact h ⟨j, hjn⟩ ((getD_digitsStr e u ⟨j, hjn⟩).symm.trans hj)

/-- The code is computed from the digits by Horner's rule. -/
theorem ofDigitList_digitsStr (u : Fin n → α) : ofDigitList b (digitsStr e u) = codeStr e u :=
  (code_eq_ofDigitList b fun ℓ => (e (u ℓ) : ℕ)).symm

end

end ThreeSumApsp

end
end

section

/-!
# The alphabets of Schönhage's identity as digits

Section 2.2 names seven left variables, seven right variables, ten output variables and
ten terms; Section 2.3.1 indexes arrays by strings over these alphabets.  Here every
letter gets a digit, so that a string becomes a number (`codeStr`).

* The left variables `x₁ x₂ x₃ p₁₁ p₁₂ p₂₁ p₂₂` are the digits `0, …, 6`; likewise the right
  variables.
* The output variables `z₁₁ z₁₂ … z₃₃ z₀` are the digits `0, …, 9`, and the terms `P₁₁ … P₃₃ P₀`
  likewise, so that `z_ij` and `P_ij` have the same digit `3(i-1) + (j-1)`, and `z₀` and `P₀` have
  the digit 9.
* Left and right strings are numbers in base 7 (`codeL`, `codeR`), output strings, vertices and
  leaves in base 10 (`codeO`, `codeT`), strings of indices of outer variables in base 3
  (`codeOuter`) and of inner variables in base 4 (`codeInner`), always with level 1 most
  significant.
* Which output variables are inner, and which term contributes to which output variable (Section
  2.2), is read off the digits (`outVar_isInner_iff`, `contributes_iff`).
* The coefficients of the linear forms `φ_λ` and `ψ_λ` (Section 2.2) are written out as the rows of
  two 10 × 7 tables, `phiTable` and `psiTable`, which the programs store row after row
  (`phiFlat_spec`, `psiFlat_spec`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Digits -/

/-- The digit of a left variable. -/
def leftIdx : LeftVar → Fin 7
  | .x i => ⟨i, by omega⟩
  | .p i j => ⟨3 + 2 * i + j, by omega⟩

/-- The left variable with a given digit. -/
def leftOfIdx (k : Fin 7) : LeftVar :=
  if h : (k : ℕ) < 3 then .x ⟨k, h⟩
  else .p ⟨((k : ℕ) - 3) / 2, by omega⟩ ⟨((k : ℕ) - 3) % 2, by omega⟩

/-- The digit of a right variable. -/
def rightIdx : RightVar → Fin 7
  | .y j => ⟨j, by omega⟩
  | .q i j => ⟨3 + 2 * i + j, by omega⟩

/-- The right variable with a given digit. -/
def rightOfIdx (k : Fin 7) : RightVar :=
  if h : (k : ℕ) < 3 then .y ⟨k, h⟩
  else .q ⟨((k : ℕ) - 3) / 2, by omega⟩ ⟨((k : ℕ) - 3) % 2, by omega⟩

/-- The digit of an output variable. -/
def outIdx : OutVar → Fin 10
  | .z i j => ⟨3 * i + j, by omega⟩
  | .z0 => 9

/-- The output variable with a given digit. -/
def outOfIdx (k : Fin 10) : OutVar :=
  if h : (k : ℕ) < 9 then .z ⟨(k : ℕ) / 3, by omega⟩ ⟨(k : ℕ) % 3, by omega⟩ else .z0

/-- The digit of a term. -/
def termIdx : Term → Fin 10
  | .P i j => ⟨3 * i + j, by omega⟩
  | .P0 => 9

/-- The term with a given digit. -/
def termOfIdx (k : Fin 10) : Term :=
  if h : (k : ℕ) < 9 then .P ⟨(k : ℕ) / 3, by omega⟩ ⟨(k : ℕ) % 3, by omega⟩ else .P0

/-- The digit of an index pair `(i, j)` of an inner variable. -/
def pairIdx (p : Fin 2 × Fin 2) : Fin 4 := ⟨2 * p.1 + p.2, by omega⟩

/-- The index pair with a given digit. -/
def pairOfIdx (k : Fin 4) : Fin 2 × Fin 2 := (⟨(k : ℕ) / 2, by omega⟩, ⟨(k : ℕ) % 2, by omega⟩)

/-- The left variables and their digits. -/
def leftEquiv : LeftVar ≃ Fin 7 where
  toFun := leftIdx
  invFun := leftOfIdx
  left_inv := by decide
  right_inv := by decide

/-- The right variables and their digits. -/
def rightEquiv : RightVar ≃ Fin 7 where
  toFun := rightIdx
  invFun := rightOfIdx
  left_inv := by decide
  right_inv := by decide

/-- The output variables and their digits. -/
def outEquiv : OutVar ≃ Fin 10 where
  toFun := outIdx
  invFun := outOfIdx
  left_inv := by decide
  right_inv := by decide

/-- The terms and their digits. -/
def termEquiv : Term ≃ Fin 10 where
  toFun := termIdx
  invFun := termOfIdx
  left_inv := by decide
  right_inv := by decide

/-- The term with the digit `t`, for a natural number `t` below 10 (and `P₀` from 10 on). -/
def termOfNat (t : ℕ) : Term := if h : t < 10 then termEquiv.symm ⟨t, h⟩ else .P0

/-- The digit of the term with the digit `t`. -/
theorem termIdx_termOfNat {t : ℕ} (h : t < 10) : ((termIdx (termOfNat t) : Fin 10) : ℕ) = t := by
  rw [termOfNat, dif_pos h]
  exact congrArg Fin.val (termEquiv.apply_symm_apply ⟨t, h⟩)

/-- The term with the digit of `λ` is `λ`. -/
theorem termOfNat_termIdx (lam : Term) : termOfNat (termIdx lam) = lam := by
  rw [termOfNat, dif_pos (termIdx lam).isLt]
  exact termEquiv.symm_apply_apply lam

/-- The index pairs and their digits. -/
def pairEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun := pairIdx
  invFun := pairOfIdx
  left_inv := by decide
  right_inv := by decide

/-! Applying one of the five bijections gives the digit. -/

@[simp] theorem leftEquiv_apply (s : LeftVar) : leftEquiv s = leftIdx s := rfl

@[simp] theorem rightEquiv_apply (t : RightVar) : rightEquiv t = rightIdx t := rfl

@[simp] theorem outEquiv_apply (z : OutVar) : outEquiv z = outIdx z := rfl

@[simp] theorem termEquiv_apply (lam : Term) : termEquiv lam = termIdx lam := rfl

@[simp] theorem pairEquiv_apply (p : Fin 2 × Fin 2) : pairEquiv p = pairIdx p := rfl

/-! ## Codes of strings -/

/-- The code of a left string, in base 7. -/
def codeL {n : ℕ} (u : LeftStr n) : ℕ := codeStr leftEquiv u

/-- The code of a right string, in base 7. -/
def codeR {n : ℕ} (v : RightStr n) : ℕ := codeStr rightEquiv v

/-- The code of an output string, in base 10. -/
def codeO {n : ℕ} (w : OutStr n) : ℕ := codeStr outEquiv w

/-- The code of a vertex or a leaf, in base 10. -/
def codeT {n : ℕ} (τ : Vertex n) : ℕ := codeStr termEquiv τ

/-- The code of a string of indices of outer variables, in base 3. -/
def codeOuter {n : ℕ} (r : Fin n → Fin 3) : ℕ := codeStr (Equiv.refl (Fin 3)) r

/-- The code of a string of index pairs of inner variables, in base 4. -/
def codeInner {n : ℕ} (π : Fin n → Fin 2 × Fin 2) : ℕ := codeStr pairEquiv π

/-- The output string with a given code. -/
def decodeO (n c : ℕ) : OutStr n := decodeStr outEquiv n c

/-- The vertex or leaf with a given code. -/
def decodeT (n c : ℕ) : Vertex n := decodeStr termEquiv n c

/-! ### Codes of output strings and of vertices

The general facts about `codeStr`, under names of their own for the two codes that occur most. -/

/-- The code of the output variable `z` followed by the output string `w'`. -/
theorem codeO_cons {n : ℕ} (z : OutVar) (w' : OutStr n) :
    codeO (Fin.cons z w' : OutStr (n + 1)) = outIdx z * 10 ^ n + codeO w' :=
  codeStr_cons outEquiv z w'

/-- The code of an output string of length `n` is less than `10^n`. -/
theorem codeO_lt {n : ℕ} (w : OutStr n) : codeO w < 10 ^ n :=
  codeStr_lt outEquiv w

/-- Decoding undoes coding. -/
theorem decodeO_codeO {n : ℕ} (w : OutStr n) : decodeO n (codeO w) = w :=
  decodeStr_codeStr outEquiv w

/-- Coding undoes decoding, for a number below `10^n`. -/
theorem codeO_decodeO {n c : ℕ} (hc : c < 10 ^ n) : codeO (decodeO n c) = c :=
  codeStr_decodeStr outEquiv hc

/-- Different output strings have different codes. -/
theorem codeO_injective (n : ℕ) : Function.Injective (codeO : OutStr n → ℕ) :=
  codeStr_injective outEquiv n

/-- The output string with the code `z · 10^n + c`, where `c` is the code of `w'`, is `z w'`. -/
theorem decodeO_cons {n : ℕ} (z : OutVar) (w' : OutStr n) :
    decodeO (n + 1) (outIdx z * 10 ^ n + codeO w') = Fin.cons z w' := by
  rw [← codeO_cons, decodeO_codeO]

/-- The code of the term `λ` followed by the vertex `τ'`. -/
theorem codeT_cons {n : ℕ} (lam : Term) (τ' : Vertex n) :
    codeT (Fin.cons lam τ' : Vertex (n + 1)) = termIdx lam * 10 ^ n + codeT τ' :=
  codeStr_cons termEquiv lam τ'

/-- The code of a vertex at depth `n` is less than `10^n`. -/
theorem codeT_lt {n : ℕ} (τ : Vertex n) : codeT τ < 10 ^ n :=
  codeStr_lt termEquiv τ

/-! ## The structure of the identity, in digits -/

/-- An output variable is inner exactly if its digit is 9. -/
theorem outVar_isInner_iff (z : OutVar) : z.IsInner ↔ (outIdx z : ℕ) = 9 := by
  revert z
  decide

/-- A term contributes to an output variable exactly if the variable has the digit 9 or the two
digits are equal. -/
theorem contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ (outIdx z : ℕ) = 9 ∨ (termIdx lam : ℕ) = (outIdx z : ℕ) := by
  revert lam z
  decide

/-- The digit of `z_ij` is `3 (i - 1) + (j - 1)`. -/
theorem outIdx_z (i j : Fin 3) : ((outIdx (.z i j) : Fin 10) : ℕ) = 3 * i + j := rfl

/-- The digit of `P_ij` is `3 (i - 1) + (j - 1)`. -/
theorem termIdx_P (i j : Fin 3) : ((termIdx (.P i j) : Fin 10) : ℕ) = 3 * i + j := rfl

/-- The digit of `z₀` is 9. -/
theorem outIdx_z0 : ((outIdx .z0 : Fin 10) : ℕ) = 9 := rfl

/-- The digit of `P₀` is 9. -/
theorem termIdx_P0 : ((termIdx .P0 : Fin 10) : ℕ) = 9 := rfl

/-- The digit of the inner left variable `p_ij` is 3 plus the digit of the pair `(i, j)`. -/
theorem leftIdx_p (i j : Fin 2) : (leftIdx (.p i j) : ℕ) = 3 + pairIdx (i, j) :=
  Nat.add_assoc _ _ _

/-- The digit of the inner right variable `q_ij` is 3 plus the digit of the pair `(i, j)`. -/
theorem rightIdx_q (i j : Fin 2) : (rightIdx (.q i j) : ℕ) = 3 + pairIdx (i, j) :=
  Nat.add_assoc _ _ _

/-! ## The coefficients of the linear forms, as tables -/

/-- The coefficients of the forms `φ_λ`: row `λ`, column `s`, both by digits. -/
def phiTable : List (List ℤ) :=
  [[1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, -1, 0, -1, 0], [0, 0, 1, 0, -1, 0, -1], [0, 0, 1, 0, 0, 0, 0],
   [-1, -1, -1, 0, 0, 0, 0]]

/-- The coefficients of the forms `ψ_λ`: row `λ`, column `t`, both by digits. -/
def psiTable : List (List ℤ) :=
  [[1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0], [0, 0, 1, -1, -1, 0, 0],
   [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, -1, -1],
   [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 0]]

/-- The table of the coefficients `φ_λ(s)`, row after row, as a program stores it. -/
def phiFlat : List ℤ := phiTable.flatten

/-- The table of the coefficients `ψ_λ(t)`, row after row, as a program stores it. -/
def psiFlat : List ℤ := psiTable.flatten

/-- The table of the `φ_λ(s)` has 70 entries. -/
@[simp] theorem length_phiFlat : phiFlat.length = 70 := rfl

/-- The table of the `ψ_λ(t)` has 70 entries. -/
@[simp] theorem length_psiFlat : psiFlat.length = 70 := rfl

/-- The entry number `7 λ + s` of the table, by digits, is the coefficient `φ_λ(s)`. -/
theorem phiFlat_spec (lam : Term) (s : LeftVar) :
    phiFlat.getD (7 * (termIdx lam : ℕ) + (leftIdx s : ℕ)) 0 = phi lam s := by
  revert lam s
  decide

/-- The entry number `7 λ + t` of the table, by digits, is the coefficient `ψ_λ(t)`. -/
theorem psiFlat_spec (lam : Term) (t : RightVar) :
    psiFlat.getD (7 * (termIdx lam : ℕ) + (rightIdx t : ℕ)) 0 = psi lam t := by
  revert lam t
  decide

end ThreeSumApsp.Spec

end
end

section

/-!
# Arrays on strings as lists

Section 2.3.1: "An array a on the left strings of length L assigns an integer a[u] to each u that is
a left string of length L."  In a program such an array is a list: an array on the strings of length
`n` over an alphabet of `b` letters is the list of its `b^n` entries in the order of the codes
(`arrStr`), so the entry at a string is the entry of the list at the code of the string
(`getD_arrStr`), and an entry of the list is 0 if the array is 0 at the string with that code
(`getD_arrStr_eq_zero`).  The arrays on left strings, on right strings and on leaves are the cases
`arrL`, `arrR` and `arrT`.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Arrays on the strings over any numbered alphabet -/

section
variable {α : Type} {b : ℕ} (e : α ≃ Fin b) [NeZero b] {n : ℕ} (a : (Fin n → α) → ℤ)

/-- An array on the strings of length `n` over an alphabet numbered by `e : α ≃ Fin b`, as the list
of its `b^n` entries in the order of the codes. -/
def arrStr : List ℤ :=
  (List.range (b ^ n)).map fun c => a (decodeStr e n c)

/-- The list has `b^n` entries. -/
theorem length_arrStr : (arrStr e a).length = b ^ n := by
  simp [arrStr]

/-- The entry of the list at a number below `b^n`. -/
theorem getD_arrStr_of_lt {c : ℕ} (hc : c < b ^ n) :
    (arrStr e a).getD c 0 = a (decodeStr e n c) := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_arrStr])]
  simp [arrStr]

/-- The entry at a string is the entry of the list at its code. -/
theorem getD_arrStr (u : Fin n → α) : (arrStr e a).getD (codeStr e u) 0 = a u := by
  rw [getD_arrStr_of_lt e a (codeStr_lt e u), decodeStr_codeStr]

/-- The entry of the list at `c` is 0 if the array is 0 at every string with the code `c`. -/
theorem getD_arrStr_eq_zero {c : ℕ} (h : ∀ u, codeStr e u = c → a u = 0) :
    (arrStr e a).getD c 0 = 0 := by
  rcases Nat.lt_or_ge c (b ^ n) with hlt | hge
  · rw [getD_arrStr_of_lt e a hlt]
    exact h _ (codeStr_decodeStr e hlt)
  · exact List.getD_eq_default _ _ (by rwa [length_arrStr])

end

/-! ## The three kinds of arrays of Section 2 that the programs store -/

/-- An array on the left strings of length `n`, as the list of its `7^n` entries. -/
def arrL {n : ℕ} (a : LeftStr n → ℤ) : List ℤ := arrStr leftEquiv a

/-- An array on the right strings of length `n`, as the list of its `7^n` entries. -/
def arrR {n : ℕ} (b : RightStr n → ℤ) : List ℤ := arrStr rightEquiv b

/-- An array on the leaves (for example an encoding), as the list of its `10^n` entries. -/
def arrT {n : ℕ} (enc : Leaf n → ℤ) : List ℤ := arrStr termEquiv enc

/-- The list of an array on the left strings has `7^n` entries. -/
theorem length_arrL {n : ℕ} (a : LeftStr n → ℤ) : (arrL a).length = 7 ^ n :=
  length_arrStr leftEquiv a

/-- The list of an array on the right strings has `7^n` entries. -/
theorem length_arrR {n : ℕ} (b : RightStr n → ℤ) : (arrR b).length = 7 ^ n :=
  length_arrStr rightEquiv b

/-- The list of an array on the leaves has `10^n` entries. -/
theorem length_arrT {n : ℕ} (enc : Leaf n → ℤ) : (arrT enc).length = 10 ^ n :=
  length_arrStr termEquiv enc

/-- The entry at a left string is the entry of the list at its code. -/
theorem getD_arrL {n : ℕ} (a : LeftStr n → ℤ) (u : LeftStr n) : (arrL a).getD (codeL u) 0 = a u :=
  getD_arrStr leftEquiv a u

/-- The entry at a right string is the entry of the list at its code. -/
theorem getD_arrR {n : ℕ} (b : RightStr n → ℤ) (v : RightStr n) :
    (arrR b).getD (codeR v) 0 = b v :=
  getD_arrStr rightEquiv b v

/-- The entry at a leaf is the entry of the list at its code. -/
theorem getD_arrT {n : ℕ} (enc : Leaf n → ℤ) (τ : Leaf n) :
    (arrT enc).getD (codeT τ) 0 = enc τ :=
  getD_arrStr termEquiv enc τ

end ThreeSumApsp.Spec

end
end

section

/-!
# The subsets of size `m` of `{1, …, L}`, enumerated

Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m, one for each block product
of the grid, the same in every tile."  A subset is a *mask*: the list of `L` truth values saying
which levels belong to it, level 1 first (`maskSet`, `maskOf`).  The subsets of size `m` are
enumerated with those containing level 1 first, and so on recursively: `unrank L m r` is number `r`
in this order.

* The masks `unrank L m r` with `r < (L choose m)` have length `L` and `m` entries `true`, and they
  are distinct, because `rank` recovers `r` (`length_unrank`, `count_unrank`, `rank_unrank`).  So
  their sets of levels are distinct subsets of size `m` (`card_maskSet_unrank`,
  `eq_of_maskSet_unrank_eq`).
* A program lists them in a table without arithmetic, each mask from the one before it: the first
  mask is `true^m false^{L-m}` (`unrank_zero`), and two consecutive masks are
  `pre true false false^a true^b` and `pre false true true^b false^a` (`unrank_succ_shape`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The enumeration -/

/-- The mask number `r` (counted from 0) among the masks of length `L` with `m` entries `true`. -/
def unrank : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | L + 1, 0, _ => false :: unrank L 0 0
  | L + 1, m + 1, r =>
    if r < L.choose m then true :: unrank L m r else false :: unrank L (m + 1) (r - L.choose m)

/-- The position of a mask in the enumeration.  A mask that begins with `false` comes after all the
masks with the same number of entries `true` that begin with `true`; if the rest `l` of the mask has
`k > 0` entries `true`, there are `(|l| choose k - 1)` of them. -/
private def rank : List Bool → ℕ
  | [] => 0
  | true :: l => rank l
  | false :: l => (if l.count true = 0 then 0 else l.length.choose (l.count true - 1)) + rank l

/-- A mask of the enumeration has length `L`. -/
@[simp] theorem length_unrank (L m r : ℕ) : (unrank L m r).length = L := by
  fun_induction unrank L m r <;> simp [*]

/-- A mask of the enumeration has `m` entries `true`. -/
theorem count_unrank {L m r : ℕ} (hr : r < L.choose m) : (unrank L m r).count true = m := by
  -- Along the recursion of `unrank`; by Pascal's rule the number passed on is again in range.
  fun_induction unrank L m r <;> grind [Nat.choose_succ_succ']

/-- A mask of the enumeration has `L - m` entries `false`. -/
theorem count_false_unrank {L m r : ℕ} (hr : r < L.choose m) :
    (unrank L m r).count false = L - m := by
  have hall := List.count_not_add_count (unrank L m r) true
  rw [count_unrank hr, length_unrank, Bool.not_true] at hall
  omega

/-- `rank` undoes `unrank`. -/
private theorem rank_unrank {L m r : ℕ} (hr : r < L.choose m) : rank (unrank L m r) = r := by
  fun_induction unrank L m r with
  | case1 m r =>
    -- No levels: the only mask is the empty one, and `r = 0`.
    cases m <;> simp_all [rank]
  | case2 L r ih =>
    -- The empty set: the only mask has no entry `true`, and `r = 0`.
    simp_all [rank, count_unrank]
  | case3 L m r h ih =>
    -- Level 1 belongs to the set.
    simpa [rank] using ih h
  | case4 L m r h ih =>
    -- Level 1 does not belong to the set: the `(L choose m)` masks with level 1 come before.
    rw [Nat.choose_succ_succ'] at hr
    have hrest : r - L.choose m < L.choose (m + 1) := by omega
    simp only [rank, count_unrank hrest, length_unrank, ih hrest, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel]
    omega

/-- Different numbers give different masks. -/
private theorem eq_of_unrank_eq {L m r r' : ℕ} (hr : r < L.choose m) (hr' : r' < L.choose m)
    (h : unrank L m r = unrank L m r') : r = r' := by
  rw [← rank_unrank hr, ← rank_unrank hr', h]

/-! ## Masks and sets of levels -/

/-- The set of levels of a mask. -/
def maskSet (L : ℕ) (mask : List Bool) : Finset (Fin L) :=
  Finset.univ.filter fun ℓ => mask.getD ℓ false

/-- The mask of a set of levels. -/
def maskOf {L : ℕ} (Q : Finset (Fin L)) : List Bool := List.ofFn fun ℓ => decide (ℓ ∈ Q)

/-- The mask of a set of levels has one entry for each level. -/
theorem length_maskOf {L : ℕ} (Q : Finset (Fin L)) : (maskOf Q).length = L := by
  simp [maskOf]

/-- The entry of the mask at a level says whether the level belongs to the set. -/
theorem getD_maskOf {L n : ℕ} (Q : Finset (Fin L)) (hn : n < L) :
    (maskOf Q).getD n false = decide ((⟨n, hn⟩ : Fin L) ∈ Q) := by
  simp [maskOf, hn]

/-- The number of levels of a mask is the number of its entries `true`. -/
private theorem card_maskSet {L : ℕ} (mask : List Bool) (h : mask.length = L) :
    (maskSet L mask).card = mask.count true := by
  induction mask generalizing L with
  | nil =>
    subst h
    simp [maskSet]
  | cons x l ih =>
    -- Split off level 1.
    subst h
    have hrest := ih rfl
    unfold maskSet at hrest ⊢
    rw [List.length_cons, Fin.card_filter_univ_succ]
    cases x <;> simpa using hrest

/-- The set of levels of a mask of the enumeration has `m` elements. -/
theorem card_maskSet_unrank {L m r : ℕ} (hr : r < L.choose m) :
    (maskSet L (unrank L m r)).card = m := by
  rw [card_maskSet _ (length_unrank L m r), count_unrank hr]

/-- The mask of the set of levels of a mask of length `L` is that mask. -/
theorem maskOf_maskSet {L : ℕ} (mask : List Bool) (h : mask.length = L) :
    maskOf (maskSet L mask) = mask := by
  subst h
  refine List.ext_getElem (by simp [maskOf]) fun i _ _ => ?_
  simp [maskOf, maskSet]

/-- Different numbers give different sets of levels. -/
theorem eq_of_maskSet_unrank_eq {L m r r' : ℕ} (hr : r < L.choose m) (hr' : r' < L.choose m)
    (h : maskSet L (unrank L m r) = maskSet L (unrank L m r')) : r = r' := by
  refine eq_of_unrank_eq hr hr' ?_
  rw [← maskOf_maskSet _ (length_unrank L m r), h, maskOf_maskSet _ (length_unrank L m r')]

/-! ## From one mask to the next -/

/-- The first mask: `m` times `true`, then `L - m` times `false`. -/
theorem unrank_zero {L m : ℕ} (hm : m ≤ L) :
    unrank L m 0 = List.replicate m true ++ List.replicate (L - m) false := by
  induction L generalizing m with
  | zero => simp [unrank, Nat.le_zero.mp hm]
  | succ L ih =>
    cases m with
    | zero => simpa [unrank, List.replicate_succ] using ih (Nat.zero_le L)
    | succ m =>
      have hm' : m ≤ L := Nat.le_of_succ_le_succ hm
      simp [unrank, Nat.choose_pos hm', ih hm', List.replicate_succ]

/-- The last mask: `L - m` times `false`, then `m` times `true`. -/
private theorem unrank_last {L m : ℕ} (hm : m ≤ L) :
    unrank L m (L.choose m - 1) = List.replicate (L - m) false ++ List.replicate m true := by
  induction L generalizing m with
  | zero => simp [unrank, Nat.le_zero.mp hm]
  | succ L ih =>
    cases m with
    | zero => simpa [unrank, List.replicate_succ] using ih (Nat.zero_le L)
    | succ m =>
      rcases Nat.lt_or_ge m L with hlt | hge
      · have hpos : 0 < L.choose (m + 1) := Nat.choose_pos hlt
        have hnot : ¬ (L + 1).choose (m + 1) - 1 < L.choose m := by
          rw [Nat.choose_succ_succ']
          omega
        have hrank : (L + 1).choose (m + 1) - 1 - L.choose m = L.choose (m + 1) - 1 := by
          rw [Nat.choose_succ_succ']
          omega
        rw [unrank, if_neg hnot, hrank, ih hlt, show L + 1 - (m + 1) = L - (m + 1) + 1 by omega]
        -- `replicate (a + 1) false` is `false :: replicate a false`.
        rfl
      · obtain rfl : m = L := by omega
        simpa [unrank, List.replicate_succ] using ih le_rfl

/-- Two consecutive masks of the enumeration: write the first one as
`pre ++ [true, false] ++ false^a ++ true^b`, with the last occurrence of `true, false`; then the
next one is `pre ++ [false, true] ++ true^b ++ false^a`. -/
theorem unrank_succ_shape {L m r : ℕ} (hr : r + 1 < L.choose m) :
    ∃ (pre : List Bool) (a b : ℕ), L = pre.length + 2 + a + b ∧
      unrank L m r = pre ++ true :: false :: (List.replicate a false ++ List.replicate b true) ∧
      unrank L m (r + 1)
        = pre ++ false :: true :: (List.replicate b true ++ List.replicate a false) := by
  induction L generalizing m r with
  | zero => cases m <;> simp at hr
  | succ L ih =>
    cases m with
    | zero => simp at hr
    | succ m =>
      rw [Nat.choose_succ_succ'] at hr
      rcases Nat.lt_trichotomy (r + 1) (L.choose m) with hboth | hlast | hneither
      · -- Both masks contain the first level.
        obtain ⟨pre, a, b, hlen, hthis, hnext⟩ := ih hboth
        refine ⟨true :: pre, a, b, by rw [List.length_cons]; omega, ?_, ?_⟩
        · rw [unrank, if_pos (by omega), hthis, List.cons_append]
        · rw [unrank, if_pos hboth, hnext, List.cons_append]
      · -- The last mask with the first level, and the first one without it.
        have hmL : m + 1 ≤ L := by
          by_contra hcon
          rw [Nat.choose_eq_zero_of_lt (by omega : L < m + 1)] at hr
          omega
        refine ⟨[], L - m - 1, m, by rw [List.length_nil]; omega, ?_, ?_⟩
        · rw [unrank, if_pos (by omega), show r = L.choose m - 1 by omega, unrank_last (by omega),
            show L - m = L - m - 1 + 1 by omega]
          rfl
        · rw [unrank, if_neg (by omega), hlast, Nat.sub_self, unrank_zero hmL, Nat.sub_sub]
          rfl
      · -- Neither mask contains the first level.
        obtain ⟨pre, a, b, hlen, hthis, hnext⟩ := ih (m := m + 1) (r := r - L.choose m) (by omega)
        refine ⟨false :: pre, a, b, by rw [List.length_cons]; omega, ?_, ?_⟩
        · rw [unrank, if_neg (by omega), hthis, List.cons_append]
        · rw [unrank, if_neg (by omega), show r + 1 - L.choose m = r - L.choose m + 1 by omega,
            hnext, List.cons_append]

end ThreeSumApsp.Spec

end
end

section

/-!
# Interleaving two strings of digits along a mask

A mask is a list of truth values, one for each level.  `weaveList mask outer inner` runs through the
levels and takes the next digit of `inner` at a level with the entry `true` and the next digit of
`outer` at a level with the entry `false`.  A program that forms the number with these digits by
Horner's rule needs one pass over the mask and two pointers: at level `ℓ` the pointer into `inner`
has passed as many digits as there are entries `true` among the first `ℓ` entries of the mask, and
the pointer into `outer` as many as there are entries `false` (`getD_weaveList`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- Two lists of digits interleaved along a mask: at a level with the entry `true` stands the next
digit of `inner`, at a level with the entry `false` the next digit of `outer`.  A missing digit
counts as 0. -/
def weaveList : List Bool → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | true :: mask, outer, inner => inner.headD 0 :: weaveList mask outer inner.tail
  | false :: mask, outer, inner => outer.headD 0 :: weaveList mask outer.tail inner

/-- `weaveList` has one digit for each level. -/
@[simp] theorem length_weaveList (mask : List Bool) (outer inner : List ℕ) :
    (weaveList mask outer inner).length = mask.length := by
  induction mask generalizing outer inner with
  | nil => simp [weaveList]
  | cons x mask ih => cases x <;> simp [weaveList, ih]

/-- The digit of `weaveList` at level `ℓ`: the next unused digit of `inner` or of `outer`. -/
theorem getD_weaveList (mask : List Bool) (outer inner : List ℕ) (ℓ : ℕ) :
    (weaveList mask outer inner).getD ℓ 0 =
      if ℓ < mask.length then
        if mask.getD ℓ false then inner.getD ((mask.take ℓ).count true) 0
        else outer.getD ((mask.take ℓ).count false) 0
      else 0 := by
  induction mask generalizing outer inner ℓ with
  | nil => simp [weaveList]
  | cons x mask ih =>
    cases ℓ with
    | zero =>
      cases x
      · cases outer <;> simp [weaveList]
      · cases inner <;> simp [weaveList]
    | succ ℓ =>
      cases x
      · cases outer with
        | nil => simpa [weaveList] using ih [] inner ℓ
        | cons o outer => simpa [weaveList] using ih outer inner ℓ
      · cases inner with
        | nil => simpa [weaveList] using ih outer [] ℓ
        | cons i inner => simpa [weaveList] using ih outer inner ℓ

/-- If the digits of both lists are below a positive number `b`, so are the interleaved digits. -/
theorem lt_of_mem_weaveList {b : ℕ} (hb : 0 < b) {mask : List Bool} {outer inner : List ℕ}
    (houter : ∀ d ∈ outer, d < b) (hinner : ∀ d ∈ inner, d < b) :
    ∀ d ∈ weaveList mask outer inner, d < b := by
  intro d hd
  obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem hd
  rw [← List.getD_eq_getElem _ 0 hℓ, getD_weaveList]
  split_ifs
  · exact List.getD_of_forall_mem (p := (· < b)) hb hinner _
  · exact List.getD_of_forall_mem (p := (· < b)) hb houter _
  · exact hb

end ThreeSumApsp

end
end

section

/-!
# Binomial coefficients

Upper bounds. A single summand of the binomial expansion of `(a + b) ^ n` is at most the whole sum
(`Nat.choose_mul_pow_mul_pow_le`); with `a = 1` this is `binom(n, k) * b ^ (n - k) ≤ (b + 1) ^ n`
(`Nat.choose_mul_pow_le`), which the paper uses with `b = 9`. And `binom(n, k) ≤ (e n / k) ^ k`
(`Nat.choose_le_exp_mul_div_pow`).

A lower bound. For `k ≤ n`, the largest of the `n + 1` terms `binom(n, j) k^j (n-k)^{n-j}` of the
expansion of `n^n = (k + (n-k))^n` is the one with `j = k`: the terms increase up to `j = k` and
decrease from there on. This gives the standard lower bound on a binomial coefficient
(`Nat.pow_self_le_mul_choose_mul_pow_mul_pow`), which Section 4.4 uses in the proof of Corollary 26
and, written with the entropy function as `e^{n H(k/n)}/(n+1) ≤ binom(n, k)`, in the proof of
Corollary 31.
-/

public section

namespace Nat

/-! ## Upper bounds -/

/-- One summand of the binomial expansion of `(a + b) ^ n` is at most `(a + b) ^ n`. -/
theorem choose_mul_pow_mul_pow_le (a b n k : ℕ) :
    n.choose k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n := by
  obtain hk | hk := le_or_gt k n
  · rw [add_pow]
    calc n.choose k * a ^ k * b ^ (n - k) = a ^ k * b ^ (n - k) * n.choose k := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun k => a ^ k * b ^ (n - k) * n.choose k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [Nat.choose_eq_zero_of_lt hk, zero_mul, zero_mul]
    exact Nat.zero_le _

/-- `binom(n, k) * b ^ (n - k) ≤ (b + 1) ^ n`. -/
theorem choose_mul_pow_le (b n k : ℕ) : n.choose k * b ^ (n - k) ≤ (b + 1) ^ n := by
  simpa only [one_pow, mul_one, add_comm] using choose_mul_pow_mul_pow_le 1 b n k

/-- `binom(n, k) ≤ (e n / k) ^ k`: indeed `binom(n, k) ≤ n ^ k / k!`, and
`k ^ k / k! ≤ e ^ k` is one term of the exponential series. For `k = 0` both sides are `1`. -/
theorem choose_le_exp_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  obtain rfl | hk := k.eq_zero_or_pos
  · rw [choose_zero_right, pow_zero, cast_one]
  have hk' : (0 : ℝ) < k := cast_pos.2 hk
  have hfact : (0 : ℝ) < k.factorial := cast_pos.2 k.factorial_pos
  have hexp : (k : ℝ) ^ k ≤ Real.exp k * k.factorial :=
    (div_le_iff₀ hfact).1 (Real.pow_div_factorial_le_exp _ hk'.le k)
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  refine (choose_le_pow_div k n).trans ?_
  rw [div_le_div_iff₀ hfact (pow_pos hk' k)]
  calc (n : ℝ) ^ k * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * (Real.exp k * k.factorial) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg n.cast_nonneg k)
    _ = Real.exp k * (n : ℝ) ^ k * k.factorial := by ring

/-! ## The largest term of a binomial expansion -/

/-- The term number `j` of the expansion of `n^n = (k + (n-k))^n`. -/
private def modeTerm (n k j : ℕ) : ℕ := n.choose j * k ^ j * (n - k) ^ (n - j)

/-- The quotient of two consecutive terms is `(n - j) k / ((n - k) (j + 1))`. -/
private theorem modeTerm_succ_mul {n j : ℕ} (k : ℕ) (hj : j < n) :
    modeTerm n k (j + 1) * ((n - k) * (j + 1)) = modeTerm n k j * ((n - j) * k) := by
  have he : n - j = n - (j + 1) + 1 := by omega
  calc modeTerm n k (j + 1) * ((n - k) * (j + 1))
      = n.choose (j + 1) * (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1) + 1) := by
        rw [modeTerm]; ring
    _ = n.choose j * (n - j) * k ^ (j + 1) * (n - k) ^ (n - j) := by
        rw [Nat.choose_succ_right_eq, ← he]
    _ = modeTerm n k j * ((n - j) * k) := by rw [modeTerm]; ring

/-- The terms increase up to `j = k`. -/
private theorem modeTerm_le_succ {n k j : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    modeTerm n k j ≤ modeTerm n k (j + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (by omega : 0 < n - j) (by omega : 0 < k))
  rw [← modeTerm_succ_mul k (by omega)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

/-- The terms decrease from `j = k` on. -/
private theorem modeTerm_succ_le {n k j : ℕ} (hkj : k ≤ j) (hjn : j < n) :
    modeTerm n k (j + 1) ≤ modeTerm n k j := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (by omega : 0 < n - k) j.succ_pos)
  rw [modeTerm_succ_mul k hjn]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

/-- Every term is at most the term with `j = k`. -/
private theorem modeTerm_le_mode {n k j : ℕ} (hkn : k ≤ n) (hjn : j ≤ n) :
    modeTerm n k j ≤ modeTerm n k k := by
  rcases le_total j k with hjk | hkj
  · induction hjk using Nat.decreasingInduction with
    | self => rfl
    | of_succ j hjk ih => exact (modeTerm_le_succ hjk hkn).trans (ih (by omega))
  · induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih => exact (modeTerm_succ_le hkj hjn).trans (ih (by omega))

/-- Proof of Corollary 26: "the standard bound binom(n, k) ≥ 1/(n+1) · n^n/(k^k (n-k)^{n-k})",
without fractions.  Of the `n + 1` terms of the expansion of `n^n = (k + (n-k))^n`, the one with
`binom(n, k)` is the largest. -/
theorem pow_self_le_mul_choose_mul_pow_mul_pow {n k : ℕ} (hkn : k ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) :=
  calc n ^ n = (k + (n - k)) ^ n := by rw [Nat.add_sub_cancel' hkn]
    _ = ∑ j ∈ Finset.range (n + 1), modeTerm n k j := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [modeTerm, Nat.cast_id]
        ring
    _ ≤ ∑ _j ∈ Finset.range (n + 1), modeTerm n k k :=
        Finset.sum_le_sum fun _ hj => modeTerm_le_mode hkn (Finset.mem_range_succ_iff.1 hj)
    _ = (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, modeTerm]

end Nat

end
end
