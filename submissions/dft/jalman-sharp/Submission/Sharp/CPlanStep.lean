import Submission.Sharp.CHFinal

set_option autoImplicit false

namespace Sharp.Abel.Product.Plan
open scoped Classical
open Finset
open Sharp.Abel.Shared Sharp.Abel.RowBatch

noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
attribute [local irreducible] tower

variable {M q r g L z H τ C c s p : ℕ}
open Sharp.Abel.Schedule.Sweep

/-- Implement the Fourier induction step, including exact readout on a flat flag. -/
theorem step (sharing : Sharing) : ∃ C : ℕ, 1 ≤ C ∧ Step C := by
  obtain ⟨c,_,bc⟩ := sharing
  obtain ⟨d,_,sh⟩ := schedules
  obtain ⟨B,_,sw⟩ := hband
  obtain ⟨s,hs,sl⟩ := slow
  let C := s+c+d+B+2318
  have large : s+c+300 ≤ C := by unfold C;omega
  have hc : 2318 ≤ C := by unfold C;omega
  have e : d ≤ C := by unfold C;omega
  have eb : B ≤ C := by unfold C;omega
  refine ⟨C,by omega,?_⟩
  intro M V U W q r g L z H τ coarse exact hm hb hr hg hl hq cnt ho ex eq kids
  have a := service (r:=r) (g:=g) coarse exact bc sl hs (by omega) (by omega)
    hc hq hm ho hl ex U hb kids
  have p := rows (tune (sh _) e) (tune_band (sw _) eb) hr hg cnt a
  have j := p.plain_right (sl M W (bits W) le_rfl)
  have k := ((standard (copies q r g • U)).kron (standard W)).eq eq.symm
  have x := (k.batch (standard V) j).grow (copy_height hg hr hq large eq L z H τ)
  exact x.mono (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (M^2) (show s ≤ C by omega)))) le_rfl le_rfl
end
end Sharp.Abel.Product.Plan
