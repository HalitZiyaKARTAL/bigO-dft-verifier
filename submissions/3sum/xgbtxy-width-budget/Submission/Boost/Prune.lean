/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PruneScan
import Submission.Boost.PairSupport

noncomputable section
open scoped Classical
open Finset
namespace Boost
namespace Prune

variable {I : Type} {n d s t : I → ℕ} {e : I → Val}
  {S R : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {w : ∀ i, Fin (n i) → ℤ} {p : ℕ} {G : ∀ i, Rows p (s i) (d i)}

theorem removed_fast (ht : Fast n e (fun i => .tab fun a => .nat (degree (G i) (S i) (V i) a))) :
    FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ (clashes (G a.1) (S a.1) (V a.1)).image Prod.fst) := by
  have hd := get_degree ht
  apply ((FastN.const 0).lt hd (.const 0)
    (((Poly.self n).comp Sigma.fst).mono fun _ => degree_le _ _ _ _)).congr
  intro a
  simp only [degree_pos]
  split_ifs <;> rfl

theorem restrict_feed (hf : Feed n d e S V w)
    (hr : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ R a.1)) :
    Feed n d e (fun i => S i \ R i) V w := by
  refine ⟨?_,hf.digit,hf.small,hf.mode,hf.poly⟩
  apply (hf.mask.and hr.not).congr
  intro a
  simp only [mem_sdiff]
  split_ifs <;> rfl

theorem can_or {P Q : I → Prop} (hf : Can n e t (fun i => flag (P i)))
    (hg : Can n e t (fun i => flag (Q i))) : Can n e t (fun i => flag (P i ∨ Q i)) :=
  Tensor.serial (Tensor.parallel hf hg) (Fast.any (FastP.or (p := P) (q := Q) (Can.fst _ _) (Can.snd _ _)) _)

theorem hit_bound {b : I → ℕ} {f : I → Val}
    (hf : Can n e (fun i => b i * n i + n i) f)
    (hb : ∀ i, b i * n i ≤ t i) (hn : ∀ i, n i ≤ t i) : Can n e t f :=
  hf.mono (Within.add (f := fun i => b i * n i) (g := n) (.of_le hb) (.of_le hn))

theorem size_bound {l s n : ℕ} (h : n < 2^(1097334*l*s)) : n ≤ meter l s :=
  h.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s
    (Nat.mul_le_mul_right l (by decide))))

variable {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ)

theorem finish (h : DetectOK C m) (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows C.p (s i) (d i)) [NeZero C.p]
    (ht : Ready n d e T) (hg : MatrixOK n d e s H) (hn : ∀ i, n i < 2^(1097334*l*s i))
    (htags : ∀ i, (T i).Tags) (hmodes : ∀ i, (T i).Modes C.p) (hs : ∀ i, (T i).Sound)
    (hz : ∀ i, potential C (T i) (H i) m = 0) (hc : ∀ i, collisions (T i) (H i) * n i ≤ meter l (s i))
    (hl : Fast n e (fun i => .tab fun a => .nat (degree (H i) (T i).Ls (T i).L a)))
    (hr : Fast n e (fun i => .tab fun a => .nat (degree (H i) (T i).Rs (T i).R a)))
    (hu : Fast n e (fun i => targets (T i).Us (T i).u)) :
    Can n e (fun i => meter l (s i)) (fun i => (T i).out) := by
  let _ : Fact C.p.Prime := ⟨C.prime⟩
  have fl := removed_fast hl
  have fr := removed_fast hr
  have clean_ready : Ready n d e (fun i => clean (T i) (H i)) :=
    ⟨ht.short,ht.width,restrict_feed ht.left fl,restrict_feed ht.right fr,ht.target⟩
  have det := h (fun i => clean (T i) (H i)) H clean_ready hg hn
    (fun i => sound_clean _ _ (hs i)) (fun i => support_cap C (T i) (H i) m (htags i) (hmodes i) (hz i))
  have small := fun i => size_bound (hn i)
  have left := hit_bound (hit_can fl ht.left ht.right hu)
    (fun i => (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans
      (removed_le_collisions (T i) (H i)))).trans (hc i)) small
  have right := hit_bound (hit_can fr ht.right ht.left hu)
    (fun i => (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans
      (removed_le_collisions (T i) (H i)))).trans (hc i)) small
  apply (can_or (P := fun i => (clean (T i) (H i)).yes) det (can_or left right)).congr
  intro i
  exact congrArg flag (propext (yes_iff (H i) (T i)).symm)

end Prune

theorem prune_ok {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ) (h : DetectOK C m) : PruneOK C m := by
  intro I n d s e T G _ ht hg hn htags hmodes hs hz hc
  have hl := Prune.degree_can ht.left ht.short ht.width hg
  have hr := Prune.degree_can ht.right ht.short ht.width hg
  have hu := Prune.targets_can ht.target
  have prep := Tensor.keep (Tensor.parallel (Tensor.parallel hl hr) hu)
  refine Tensor.serial (prep.le fun i => Prune.size_bound (hn i)) ?_
  exact Prune.finish C m h T G (ht.pull id (Can.fst _ _)) (hg.pull id (Can.fst _ _))
    hn htags hmodes hs hz hc (Fast.fst (Fast.fst (Can.snd _ _)))
      (Fast.snd (Fast.fst (Can.snd _ _))) (Fast.snd (Can.snd _ _))

#print axioms count_ok
#print axioms prune_ok
end Boost
