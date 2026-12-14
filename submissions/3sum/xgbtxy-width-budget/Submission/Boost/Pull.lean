/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Batch
import Submission.Boost.Tables
import Submission.Boost.TensorLoop

noncomputable section
open scoped Classical
namespace Boost

variable {I J : Type} {n d j : I → ℕ} {e : I → Val} {env : J → Val}
  {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {w : ∀ i, Fin (n i) → ℤ} {T : ∀ i, Trial (n i) (d i)}
  {p : ℕ} [NeZero p] {G : ∀ i, Rows p (j i) (d i)}

theorem Feed.pull (hf : Feed n d e S V w) (u : J → I) (h : Fast (n ∘ u) env (e ∘ u)) :
    Feed (n ∘ u) (d ∘ u) env (fun i => S (u i)) (fun i => V (u i)) (fun i => w (u i)) := by
  let a (z : Idx (n ∘ u)) : Idx n := ⟨u z.1,z.2⟩
  let b (z : Idx ((d ∘ u) ∘ (Sigma.fst : Idx (n ∘ u) → J))) :
      Idx (d ∘ (Sigma.fst : Idx n → I)) := ⟨a z.1,z.2⟩
  have ha : Fast ((n ∘ u) ∘ Sigma.fst) (ext env (n ∘ u)) (ext e n ∘ a) :=
    Fast.pair (Fast.extend h _) FastN.idx
  obtain ⟨g,hg⟩ := hf.small
  exact ⟨Fast.comp ha (Fast.pull hf.mask a),
    Fast.comp (Fast.pair (Fast.extend ha _) (FastN.idx (n := (n ∘ u) ∘ (Sigma.fst : Idx (n ∘ u) → J)))) (Fast.pull hf.digit b),
    ⟨g,fun _ => hg _⟩,Fast.comp ha (Fast.pull hf.mode a),hf.poly.comp a⟩

theorem Ready.pull (hf : Ready n d e T) (u : J → I) (h : Fast (n ∘ u) env (e ∘ u)) :
    Ready (n ∘ u) (d ∘ u) env (fun i => T (u i)) :=
  ⟨hf.short.comp u, Fast.comp h (Fast.pull hf.width u), hf.left.pull u h,
    hf.right.pull u h,hf.target.pull u h⟩

theorem MatrixOK.pull (hf : MatrixOK n d e j G) (u : J → I) (h : Fast (n ∘ u) env (e ∘ u)) :
    MatrixOK (n ∘ u) (d ∘ u) env (j ∘ u) (fun i => G (u i)) :=
  ⟨hf.short.comp u, Fast.comp h (Fast.pull hf.len u),Fast.comp h (Fast.pull hf.fast u)⟩

theorem Feed.entry (hf : Feed n d e S V w) (a : ∀ i, Fin (n i)) (k : ∀ i, Fin (d i))
    (fa : FastN n e (fun i => (a i).val)) (fk : FastN n e (fun i => (k i).val)) :
    FastZ n e (fun i => V i (a i) (k i)) :=
  Fast.comp (Fast.pair (Fast.pair Can.id fa) fk)
    (Fast.pull hf.digit (fun i => ⟨⟨i,a i⟩,k i⟩))

theorem MatrixOK.row (hg : MatrixOK n d e j G) (k : ∀ i, Fin (j i))
    (fk : FastN n e (fun i => (k i).val)) : FastV n e (fun i => G i (k i)) :=
  Fast.get (f := fun i t => vec (G i t)) hg.fast k fk hg.short.poly

end Boost
