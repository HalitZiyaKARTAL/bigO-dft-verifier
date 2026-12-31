import Submission.Sharp.ProgramDispatch

set_option autoImplicit false

/-! # Uniform recursive and terminal Fourier sharing metadata

The layer at depth zero retains the given term numbering. At all positive
depths the labels consist of an original term and an ordered set of leaves
whose total ancestor count is at most four times the slot count. Each
balanced division is selected by the same bounded-search routine. The
terminal moment table is selected from a common-denominator representation.
-/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {q m l n : ι → ℕ}

open Abel.Shared (Line count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

namespace Tree
variable [∀ i, Fintype (J i)] {a : ∀ i, J i → Input (S i) (G i) (q i)}

theorem Source.series (h : Source m x s j a) :
    Nonempty (Series h.scope.word x s j S G (fun i u => Line.value (a i u))) := by
  let y := h.scope.toAllow
  refine ⟨{
    n := fun i => span (j.n i) (q i)
    value := atValue j y a
    fits := fun i _ => limit (y.big i) (j.card i) (h.size i)
    word := ?_
    root := first j
    rank := fun _ _ => rfl
    initial := at_initial j y a
    last := fun i => last_span _ _
    trivial := at_last j y a
    step := ?_}⟩
  · intro κ c f e l w _
    exact span_word (j.via e) (y.via e) w
  · intro κ c f e l w u n n' hw cap
    exact pass h e (l:=l) ⟨y.via e,w,u⟩ n n' hw cap
end Tree

theorem programTop : ∃ C, 1 ≤ C ∧ ProgramTop C := by
  refine ⟨128,by decide,?_⟩
  intro ι b D X J _ _ _ _ _ _ s G x j q m S a h cap u w v big pos small r budget sj y
  have t : Tree.Source m x s j a :=
    ⟨⟨⟨w,big,budget⟩,v,pos,small⟩,u,r,sj,h,cap,y⟩
  exact t.series
end
end Sharp.Uniform.Zed
