import Submission.Sharp.UniformCut
import Submission.Sharp.UniformMarks
import Submission.Sharp.UniformZCostCopy
import Submission.Sharp.UniformRelabel
import Submission.Sharp.PanelReduce

set_option autoImplicit false

/-! # Decoding indices and counting the points selected by a mask -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 140000
set_option maxRecDepth 7800
open Sharp.Walsh Marker RowBatch
set_option synthInstance.maxSize 1400
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {I : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {s : Space b I}

omit [(i : ι) → Fintype (I i)] [(i : ι) → DecidableEq (I i)] in
theorem Space.decode {u : ∀ i, Fin (s.n i)} (p : b.PolyWord fun i => (u i).val) :
    b.PolyWord fun i => s.rank i ((s.id i).symm (u i)) := p.congr fun i => by
  simp [Space.rank]

abbrev Mask.points {A : ∀ i, Finset (I i)} (M : Mask s A) :
    Space b (fun i => (A i : Type)) := Pred.sub M

theorem Mask.count {A : ∀ i, Finset (I i)} (M : Mask s A) (i : ι) :
    M.points.n i = (A i).card :=
  (M.points.card i).symm.trans (Fintype.card_coe _)
end
end Sharp.Uniform
