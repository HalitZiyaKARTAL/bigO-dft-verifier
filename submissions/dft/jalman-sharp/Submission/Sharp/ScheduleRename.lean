import Submission.Sharp.ScheduleMoves

set_option autoImplicit false

/-! # Numbering the finite control set by integers -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : ℕ}

omit [DecidableEq I] [DecidableEq J] in
theorem sparse_cut {A : Mat I} (h : Sparse A 1) (f : J → I) (hf : Function.Injective f) :
    Sparse (A.submatrix f f) 1 :=
  ⟨width.of_single (fun i _ _ u v => hf (h.rows.single (f i) _ _ u v)),
    width.of_single (fun i _ _ u v => hf (h.cols.single (f i) _ _ u v))⟩

namespace Step

def labels (e : I ≃ J) (S : Finset I) : S ≃ (S.map e.toEmbedding : Finset J) :=
  e.subtypeEquiv (fun x => by simp)

def rename (s : Step I X) (e : I ≃ J) : Step J X where
  active := s.active.map e.toEmbedding
  R := s.R.submatrix ((labels e s.active).symm.prodCongr (Equiv.refl X))
    ((labels e s.active).symm.prodCongr (Equiv.refl X))
  mono := s.mono.submatrix e.symm e.symm

theorem ValidBounded.rename {s : Step I X} (h : s.ValidBounded V p) (e : I ≃ J) :
    (s.rename e).ValidBounded V p := by
  obtain ⟨u,v,w,n,P,t,cap,b,c,d,a⟩ := h
  let f := (labels e s.active).symm
  refine ⟨sparse_cut u e.symm e.symm.injective,fun i j => v _ _,?_,n,
    fun i => (P i).submatrix f f,t,cap,fun i => sparse_cut (b i) f f.injective,
    fun i x y => c i _ _,d,?_⟩
  · let g := f.prodCongr (Equiv.refl X)
    change s.R.submatrix g g * s.R.submatrix g g = 1
    rw [Matrix.submatrix_mul_equiv,w,Matrix.submatrix_one_equiv]
  let g := f.prodCongr (Equiv.refl X)
  change s.R.submatrix g g = ∑ i, (P i).submatrix f f ⊗ₖ word V (t i)
  ext i j
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,a]
  rfl

theorem rename_inside (s : Step I X) (e : I ≃ J) :
    (s.rename e).inside = s.inside.submatrix (e.symm.prodCongr (Equiv.refl X))
      (e.symm.prodCongr (Equiv.refl X)) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases u : e.symm i ∈ s.active
  · by_cases v : e.symm j ∈ s.active
    · simp [inside,rename,u,v,labels]
    simp [inside,rename,u,v]
  simp [inside,rename,u]

theorem rename_eval (s : Step I X) (e : I ≃ J) :
    (s.rename e).eval = s.eval.submatrix (e.symm.prodCongr (Equiv.refl X))
      (e.symm.prodCongr (Equiv.refl X)) := by
  rw [eval,rename_inside,eval,← Matrix.submatrix_mul_equiv _ _ _ (e.symm.prodCongr (Equiv.refl X)) _]
  rfl

theorem rename_list (s : List (Step I X)) (e : I ≃ J) :
    ((s.map (fun z => z.rename e)).map Step.eval).prod =
      (s.map Step.eval).prod.submatrix (e.symm.prodCongr (Equiv.refl X))
        (e.symm.prodCongr (Equiv.refl X)) := by
  induction s with
  | nil => simp only [List.map_nil,List.prod_nil,Matrix.submatrix_one_equiv]
  | cons z s ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,
      rename_eval,Matrix.submatrix_mul_equiv]
end Step

theorem Cost.renumber {T : Mat X} {n : ℕ} {w : ℝ}
    (h : Cost V p ((1 : Mat I) ⊗ₖ T) n w) (e : I ≃ J) :
    Cost V p ((1 : Mat J) ⊗ₖ T) n w := by
  obtain ⟨s,c,d,b,a⟩ := h
  refine ⟨s.map fun z => z.rename e,by simpa,?_,?_,?_⟩
  · simpa [List.map_map,Function.comp_def,Step.rename] using d
  · intro z hz
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp hz
    exact (b _ u).rename e
  rw [Step.rename_list,a]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.one_apply]
end
end Sharp.Schedule
