import Submission.Sharp.CTone
import Submission.Sharp.CPaid

set_option autoImplicit false

/-! # Interface for shared Fourier phases -/
namespace Sharp.Abel
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {X J L W : Type} {q b k m : ℕ}

namespace Shared

def digit : ℕ := 2^32
def rounds (q : ℕ) := q.log2 + 1
/-- The addition order keeps the exponent stuck on a variable when the
kernel compares two products at level zero. Reducing a successor power
would expose multiplication by the numeral 2^32. -/
def count (q i : ℕ) := if i < rounds q then digit^(1+q.log2-i) else q

theorem count_rule (q i : ℕ) : count q i = if i < rounds q then digit^(rounds q-i) else q := by
  unfold count
  rw [Nat.add_comm 1 q.log2]
  rfl

def width (q b i : ℕ) := q*q*(count q i*b)
def reserve (c q b : ℕ) := 2^(c*width q b 0 + 2^(c*q))
def rate (c q b L A : ℕ) := c*(L*((width q b 0).sqrt+1)) + (q+1)^c*(A+1)
def ceiling (c q b x y τ : ℕ) := tower c (q+b+x+y+τ+2)

abbrev GroupAt (D : Type) (q i : ℕ) := Fin (count q i) → D
abbrev Rows (q : ℕ) := Fin q × Fin q
variable {D C : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  {ζ : ℂ} {S : Spectrum X} {Z₀ : X → Sq C} {G : Tone D}

def cells (T : Tone D) (q i : ℕ) :=
  tensor (fun _ : Rows q => (T.power (Fin (count q i))).matrix)

def tag (K : Type) [DecidableEq K] (A : Sq X) := (1 : Sq K) ⊗ₖ A

def Characters (S : Spectrum X) (G : Tone D) (x : X → D) : Prop :=
  ∀ z, S.Phase fun ξ => G.χ (x ξ) z

structure Request (J : Type) (S : Spectrum X) (C : Type) [Fintype C]
    (G : Tone D) (q : ℕ) (Z₀ : X → Sq C) where
  P : J → Sq C
  sparse : ∀ j, Sparse (P j) 1
  comm : ∀ j ξ, Commute (P j) (Z₀ ξ)

  x : J → Fin q → X → D
  y : J → Fin q → X → D
  px : ∀ j i, Characters S G (x j i)
  py : ∀ j i, Characters S G (y j i)

namespace Request
variable (a : Request J S C G q Z₀)

def sign (j : J) (ξ : X) := ∏ i, G.χ (a.x j i ξ) (a.y j i ξ)
def K (j : J) := S.scalar (a.sign j)
def target [Fintype J] := ∑ j, a.P j ⊗ₖ a.K j
end Request

variable {T : Type} [Fintype T] [DecidableEq T] [Fintype J]

def Supply (ζ : ℂ) (f : Flag T) (c q size A τ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (M : Sq W),
    Fintype.card W ≤ size → Sparse M (2^(c*q)) →
    ∀ σ, CBound ζ M σ → CRate ζ f M A ((τ+1)*(σ+1))

def Calls (ζ : ℂ) (f : Flag T) (G : Tone D) (q b L τ : ℕ) : Prop :=
  ∀ i, i ≤ rounds q → CRate ζ f (cells G q i)
    (L*((width q b i).sqrt+1)) τ

structure Access (K : Type) [Fintype K] [DecidableEq K] (ζ : ℂ)
    (G : Tone D) (c q b : ℕ)
    (a : Request J S C (G.power (Fin (count q 0))) q Z₀) : Prop where

  rate : ∀ (T : Type) [Fintype T] [DecidableEq T] (f : Flag T) (L A τ : ℕ), 1 ≤ L →
    CBound ζ S.U τ → CBound ζ S.V τ →
    Supply ζ f c q (Fintype.card K * (Fintype.card C * Fintype.card X)) A τ →
    Calls ζ f G q b L τ →
    CRate ζ f (tag K a.target) (Shared.rate c q b L A)
      (ceiling c q b (Fintype.card X) (Fintype.card C) τ)
  paid : ∀ (T : Type) [Fintype T] [DecidableEq T] (f : Flag T) (L A τ : ℕ), 1 ≤ L →
    CBound ζ S.U τ → CBound ζ S.V τ → 2^(c*q) ≤ A →
    Calls ζ f G q b L τ →
    CPaid ζ f (tag K (S.lift Z₀)) (tag K a.target) (Shared.rate c q b L A)
      (ceiling c q b (Fintype.card X) (Fintype.card C) τ)

def Bound (c : ℕ) : Prop :=
  ∀ (q b : ℕ), c ≤ q → 1 ≤ b →
    ∀ (D : Type) [AddCommGroup D] [Fintype D] [DecidableEq D] (G : Tone D),
      Fintype.card D ≤ 2^b →
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
      0 < Fintype.card K ∧ Fintype.card K ≤ reserve c q b ∧
      ∀ (ζ : ℂ) (m : ℕ), 2 ≤ m → m ≤ 2^(q/4) → G.Valid ζ m →

      ∀ (C X J : Type) [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]
        [Nonempty X] [Fintype J] (S : Spectrum X) (Z₀ : X → Sq C)
        (a : Request J S C (G.power (Fin (count q 0))) q Z₀),
        Fintype.card J ≤ 2^q → (∀ j, CBound ζ (a.P j) 1) →
        Access K ζ G c q b a

def Sharing := ∃ c : ℕ, 1 ≤ c ∧ Bound c
end Shared
end
end Sharp.Abel
