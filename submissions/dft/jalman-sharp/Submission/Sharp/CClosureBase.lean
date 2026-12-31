import Submission.Sharp.CProfileCells
import Submission.Sharp.CProfileShape

set_option autoImplicit false

/-! # Numerical contract for the small-order induction -/
namespace Sharp.Abel.Product
open Sharp.Abel.Shared
noncomputable section

namespace Plan

def copies (q r g : ℕ) := 2*(g*(r*r))*count q 0

def height (C n M q r g L z H τ : ℕ) :=
  tower C (n+M+q+r+g+L+z+H+τ+2)

def length (q H : ℕ) := 1+(rounds q+1)*H

def reserveBits (C q b : ℕ) := C*Shared.width q b 0 + 2^(C*q)

def privateBits (C q r g b : ℕ) :=
  g*(1 + C*r*r + r*r*(1+2*(count q 0*b)))

def sparsePrice (coarse : Bool) (C q : ℕ) :=
  if coarse then (C*q+1)^C else 2^(C*q)

def sparseBits (coarse : Bool) (C q r g b : ℕ) :=
  if coarse then (2^(C*q) + (reserveBits C q b + privateBits C q r g b)+2)^C else 0

def storage (coarse : Bool) (C q r g b z : ℕ) :=
  (rounds q+1)*z + sparseBits coarse C q r g b + reserveBits C q b +
    g + C*r*r*g + g*(r*r)

def work (coarse exact : Bool) (C M q r g b L H remBits : ℕ) :=
  let y := Shared.rate C q b L (sparsePrice coarse C q)
  let slow := Shared.rate C q b (C*M^2) (2^(C*q))
  let p := y + (if exact then length q H else 1)
  let u := if exact then length q H * (y+slow+3) else 0
  C*(g.sqrt+1)*(2*C*C*p) + 2^(C*(r.log2+1)^2)*(2*C*(C*p+u+1)) +
    C*M^2*(remBits.sqrt+1)

def Initial : Prop :=
  ∃ A h n₀ : ℕ, 1 ≤ A ∧ ∀ (M : ℕ) (v : Profile M),
    2 ≤ M → n₀ ≤ bits v → M ≤ (bits v).log2 →
    Bill v (A*((bits v).sqrt+1)) (tower h (bits v+2)) (tower h (bits v+2)) (tower h (bits v+2))

def Step (C : ℕ) : Prop :=
  ∀ (M : ℕ) (v u w : Profile M) (q r g L z H τ : ℕ) (coarse exact : Bool),
  2 ≤ M → 1 ≤ bits u → 1 ≤ r → 1 ≤ g → 1 ≤ L → C ≤ q →
  g*2^(2*C*r) ≤ 2^q → order M ≤ 2^(q/4) →
  (exact = true → coarse = false) →
  v = copies q r g • u + w →
  (∀ i ≤ rounds q, Bill (child u q i) (L*((bits (child u q i)).sqrt+1)) z H τ) →
  Bill v (work coarse exact C M q r g (2*bits u) L H (bits w))
    (storage coarse C q r g (2*bits u) z) (if exact then 1 else length q H)
    (height C (bits v) M q r g L z H τ)

def Closure : Prop :=
  Initial → (∃ C : ℕ, 1 ≤ C ∧ Step C) →
    ∃ A h j N₀ : ℕ, Cyclic.Leaf A h j N₀
end Plan
end
end Sharp.Abel.Product
