import Submission.Sharp.SharedBound
import Submission.Sharp.UniformZBundleRun

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Moving copy labels through direct sums and Kronecker products -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y T : ι → Type} {x : Space b X}
    {y : Space b Y} {t : Space b T} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

def interchange (T Y X : Type) : (T × Y × X) ≃ (Y × T × X) where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem Func.interchange (t : Space b T) (y : Space b Y) (x : Space b X) :
    Func (t.prod (y.prod x)) (y.prod (t.prod x))
      (fun i => Uniform.interchange (T i) (Y i) (X i)) := by
  have f := Func.snd t (y.prod x)
  exact (f.comp (Func.fst y x)).pair ((Func.fst t (y.prod x)).pair (f.comp (Func.snd y x)))
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem Func.assoc (t : Space b T) (y : Space b Y) (x : Space b X) :
    Func ((t.prod y).prod x) (t.prod (y.prod x)) (fun i => Equiv.prodAssoc (T i) (Y i) (X i)) := by
  have f := Func.fst (t.prod y) x
  exact (f.comp (Func.fst t y)).pair ((f.comp (Func.snd t y)).pair (Func.snd (t.prod y) x))
end
end Sharp.Uniform

/-! # Moving copy labels through direct sums and Kronecker products -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 340000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y T : ι → Type} {x : Space b X}
    {y : Space b Y} {t : Space b T} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {r : Tariff ι} {A : Mat X X} {n : ℕ}

namespace Cost
omit [∀ i, DecidableEq (X i)] in
theorem copy (h : Cost r x t A n) (y : Space b Y) :
    Cost r (y.prod x) t (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) n := by
  have p := Func.interchange t y x
  refine ((h.copies.run.copy y).perm p p).congr fun _ => ?_
  ext ⟨a,c,u⟩ ⟨b,d,v⟩
  exact mul_left_comm _ _ _
omit [∀ i, DecidableEq (X i)] in
theorem right (h : Cost r x t A n) (y : Space b Y) :
    Cost r (x.prod y) t (fun i => A i ⊗ₖ (1 : Matrix (Y i) (Y i) ℂ)) n := by
  have p := (Func.assoc t x y).inv
  refine ((h.copies.run.right y).perm p p).congr fun _ => ?_
  ext ⟨a,c,u⟩ ⟨b,d,v⟩
  exact mul_assoc _ _ _
end Cost
end
end Sharp.Uniform.Zed
