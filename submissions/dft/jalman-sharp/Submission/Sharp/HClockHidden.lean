import Submission.Sharp.ClockBoundary
import Submission.Sharp.HPrice

set_option autoImplicit false

namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

variable {X : Type} [DecidableEq X] [Fintype X] {h m k : ℕ}
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

omit [DecidableEq D] in
theorem hbundle_circuit (A : I → Mat D) (ha : ∀ i, HCircuit (A i) k 0) :
    HCircuit (bundle A) (Fintype.card I * k) 0 := by
  intro R _ _ v
  rw [← show (∑ _i : I, k) = Fintype.card I * k by simp]
  let w (i : I) := act (A i) (fun x => v (i,x))
  have p : ∀ i ∈ univ, HMake (Set.range v) (Set.range (w i)) k 0 := by
    intro i _
    apply (ha i R (fun x => v (i,x))).input
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  refine (HMake.all univ (fun i => Set.range (w i)) (fun _ => k) p).output ?_
  rintro _ ⟨⟨i,x⟩,rfl⟩
  refine ⟨i,mem_univ _,x,?_⟩
  simp [w,act,bundle,Fintype.sum_prod_type,ite_smul]

theorem hpred_cheap (h : ℕ) (i : X) : HCircuit (pred h i) 0 0 := by
  apply HCircuit.cheap
  · intro i j
    simp only [pred,Matrix.of_apply]
    split
    · exact Weak.one
    · exact Weak.zero
  intro p q r a b
  simp [pred] at a b
  exact Prod.ext (Fin.ext (by omega)) (a.2.2.trans b.2.2.symm)

theorem hbool_cheap (f : D → Bool) : HCircuit (boolDiag f) 0 0 := by
  apply HCircuit.diagonal
  intro i
  split
  · exact Weak.one
  · exact Weak.zero

theorem hhidden_cheap (m : ℕ) :
    HCircuit (hides (openClock (Fin m) (3*m)) (undo (Fin m) (3*m)) (slots m))
      (labels m * Fintype.card (Long m)) 0 := by
  conv => arg 2; rw [← Fintype.card_fin (labels m)]
  refine hbundle_circuit _ ?_
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [slots,Fin.addCases_left,bit_mask]
    simpa using (hbool_cheap (bit i)).sub (hpred_cheap (3*m) i)
  | right i =>
    simp only [slots,Fin.addCases_right,offset_mask]
    exact (hbool_cheap _).mono (Nat.zero_le _)
end
end Sharp.Clock
