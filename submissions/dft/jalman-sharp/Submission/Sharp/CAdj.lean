import Submission.Sharp.HSharpWalsh
import Submission.Sharp.CStarHeight

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n l : ℕ}

set_option synthInstance.maxSize 1024

namespace Star
attribute [local irreducible] tower

theorem adj_bound :
    ∃ K e : ℕ, 1 ≤ K ∧ ∀ q, 1 ≤ q →
      Cluster.HPrice (adj ((2*2^q+1)*(2*2^q+1))) (K*q) (tower e (q+2)) (tower e (q+2)) := by
  obtain ⟨A,a,ha,w⟩ := Sharp.hsquare_root
  obtain ⟨C,H,hC,h⟩ := Sharp.hadjacency
  refine ⟨C*14*A,C+a+H+45,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro q hq
  let n := (2*2^q+1)*(2*2^q+1)
  let d := 2*Nat.clog 2 (n+1)
  obtain ⟨_,hd⟩ := Thin.bits n hq rfl
  let l := C*d^2
  have p : HExactHyp l A (tower a (l+2)) := fun j h => (w j).grow
    (tower.mono _ (Nat.add_le_add_right h 2))
  have cost := (h n A d _ ha rfl p).price
  have g := tower.const 2 (q+2)
  have e := hd.trans (tower.mul' (tower.const 14 _) (tower.dim q))
  have f := tower.apply (tower.add' e g) H
  have v := tower.apply (tower.add' (tower.mul' (tower.const C _) (tower.pow' e g)) g) a
  apply (cost.mono _ (tower.elevate f (by omega))).grow
  · exact tower.elevate (tower.mul' f (tower.add' v (tower.one _))) (by omega)
  · exact (Nat.mul_le_mul_right A (Nat.mul_le_mul_left C hd)).trans (le_of_eq (by ring))
end Star
end
end Sharp.Abel
