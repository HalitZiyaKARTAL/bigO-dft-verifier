/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Tools
import Submission.Boost.Block

noncomputable section
open scoped Classical
namespace Boost

def Domain.conv (D : Domain) {s : ℕ} (f g : (Fin s → D.W) → ℤ) (z : Fin s → D.W) : ℤ :=
  ∑ x : Fin s → D.W, ∑ y : Fin s → D.W, if ∀ i, D.add (x i) (y i) (z i) then f x * g y else 0

def TensorOK {l : ℕ} {D : Domain} (K : Kernel l D) : Prop :=
  ∀ {I : Type} {n s J : I → ℕ} {e : I → Val}
    (f g : ∀ i, (Fin (s i) → D.W) → ℤ) (z : ∀ i, Fin (J i) → Fin (s i) → D.W),
    0 < l → Short n s → FastN n e s → Poly n J → FastN n e J →
    (∀ i x, f i x ≠ 0 → ∀ j, x j ∈ D.src) → (∀ i x, g i x ≠ 0 → ∀ j, x j ∈ D.src) →
    (∀ i q j, z i q j ∈ D.tgt) →
    (FastZ (n ∘ Sigma.fst) (fun j : Σ i, Fin (s i) → D.W => .pair (e j.1) (vec j.2))
      (fun j => f j.1 j.2)) →
    (FastZ (n ∘ Sigma.fst) (fun j : Σ i, Fin (s i) → D.W => .pair (e j.1) (vec j.2))
      (fun j => g j.1 j.2)) →
    (Fast (n ∘ Sigma.fst) (ext e J) (fun j => vec (z j.1 j.2))) →
    Can n e (fun i => 2^((2106642*l)*s i) + J i * 2^((189757*l)*s i))
      (fun i => .tab (fun q : Fin (J i) => .num
        ((K.scale : ℤ)^s i * D.conv (f i) (g i) (z i q))))

end Boost
