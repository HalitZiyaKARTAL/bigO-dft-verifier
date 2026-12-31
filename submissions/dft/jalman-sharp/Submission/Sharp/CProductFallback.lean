import Submission.Sharp.CFallback

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I : Type} {n l : ℕ}

set_option synthInstance.maxSize 1024

open OAI.PowerSaving (knot)

variable [Fintype I] [DecidableEq I] {t e k a b d M : ℕ}

namespace Product
variable {v : Profile M} {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}

attribute [local irreducible] tower

def Slow (C : ℕ) : Prop :=
  ∀ (M : ℕ) (v : Profile M) (n : ℕ), bits v ≤ n →
    Plain (knot (order M)) (tone v).matrix (C*M^2*(n.sqrt+1)) (tower C (n+M+2))

theorem slow : ∃ C : ℕ, 1 ≤ C ∧ Slow C := by
  obtain ⟨t,e,ht,p⟩ := tilt_law
  refine ⟨48*t+e+60,by omega,?_⟩
  intro M v n hn
  have a : n ≤ tower 0 (n+M+2) := by rw [tower_zero];omega
  have b : M ≤ tower 0 (n+M+2) := by rw [tower_zero];omega
  have d := tower.mul' (tower.const 2 _) b
  have ht : order M ≤ tower 8 (n+M+2) := tower.elevate (tower.fct d) (by decide)
  have f (i : Fin M) :
      Plain (knot (order M)) ((cyclic (rad i)).power (Fin (v i))).matrix
        (24*(2*M)*t*n.sqrt) (tower (e+8+25) (n+M+2)) := by
    have r := ((cyclic_rooted _ (Nat.dvd_factorial (NeZero.pos _) (rad_le i))).valid
      (Nat.factorial_pos _)).2
    have z : 2 ≤ Fintype.card (ZMod (rad i)) := by rw [ZMod.card];unfold rad;omega
    have k := Slide.fallback (cyclic (rad i)) (I:=Fin (v i)) p r z
      (tower.elevate ((le_of_eq (ZMod.card _)).trans ((rad_le i).trans d)) (by decide))
      ht (tower.elevate a (by decide)) (by rw [Fintype.card_fin];exact (part v i).trans hn)
    exact k.mono (by rw [ZMod.card];gcongr;exact rad_le i)
  have l := bundle_rate (fun i => (cyclic (rad i)).power (Fin (v i))) f
  rw [Fintype.card_fin] at l
  apply (l.mono ?_).grow
  · exact tower.elevate (tower.mul' b le_rfl) (by omega)
  · rw [show M*(24*(2*M)*t*n.sqrt) = 48*t*M^2*n.sqrt by ring]
    gcongr <;> omega
end Product
end
end Sharp.Abel
