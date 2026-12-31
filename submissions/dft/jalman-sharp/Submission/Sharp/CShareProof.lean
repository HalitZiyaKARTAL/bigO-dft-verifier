import Submission.Sharp.CShareClose
import Submission.Sharp.CDeviceExists

set_option autoImplicit false

/-! # Nonuniform sharing for simultaneous Fourier phase sums -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {X Y Z J L : Type} {p q b k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
attribute [local irreducible] digit dense load tags budget tower count rounds
variable {R : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [Nonempty Y]

theorem fixed_device (V : Digit.Device Y R)
    (small : 2^(dense*digit) * Fintype.card R ≤ Fintype.card Y)
    {c : ℕ} (k : Large Y R c) : Bound c := by
  intro q b l h D _ _ _ G s
  have big : 128 ≤ q := by have := k.basic;omega
  have len : load Y ≤ c := by have := k.length;omega
  obtain ⟨B,sz⟩ := marker q (by omega)
  refine ⟨Fin (stock B Y D (rounds q)),inferInstance,inferInstance,?_,?_,?_⟩
  · rw [Fintype.card_fin]
    exact stock_pos _ _
  · rw [Fintype.card_fin]
    exact stock_size B s (by omega) l k.digitIndex k.signs k.length
  intro ζ m pm lm valid C X J _ _ _ _ _ _ _ S Z₀ r j w
  constructor
  · intro T _ _ f L A τ _ u v sup calls
    have a : Plan Y R B ζ f S G c b L A m τ :=
      ⟨big,len,pm,lm,valid,sz,small,u,v,calls⟩
    rw [Fintype.card_fin] at sup
    exact (a.close V r (Z:=fun _ => 0) (fun _ _ => .zero_right _) j w
      (Or.inr ⟨fun _ => rfl,sup⟩) k l h s).rate
  · intro T _ _ f L A τ _ u v le calls
    have a : Plan Y R B ζ f S G c b L A m τ :=
      ⟨big,len,pm,lm,valid,sz,small,u,v,calls⟩
    exact a.close V r r.comm j w (Or.inl le) k l h s

/-- The sharing theorem for bounded-order symmetric abelian pairings.
A single auxiliary type works for every request and every substitution. -/
theorem sharing : Sharing := by
  obtain ⟨Y,R,fy,dy,fr,dr,V,p,_,s⟩ := Digit.devices (dense*digit)
  let _ := Fintype.card_pos_iff.mp p
  obtain ⟨c,k⟩ := large Y R
  exact ⟨c,le_trans (by decide) k.basic,fixed_device V s k⟩
end
end Sharp.Abel.Shared
