/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorBucket

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {I : Type} {n s J : I → ℕ} {e : I → Val} {l : ℕ} {D : Domain} {K : Kernel l D}
  {z : ∀ i, Fin (J i) → Fin (s i) → D.W} {h : ∀ i, (Fin (s i) → D.W) → ℤ}

theorem write_store (t : Task n e z) (ev : Ready K n e z h) :
    Can n e (fun i => meter l (s i) (J i)) (fun i => store K (z i) (h i)) := by
  have bankStep : Can n e (fun i => groups l (s i) * bank l (s i))
      (fun i => grid K false (fun _ => Finset.univ) (h i)) := by
    apply write_grid K false t.ss t.fs (Radix.univ_fast t.ss t.fs) ev.global
    · intro i; unfold bank; positivity
    · intro i c hc; exact bank_card K c hc
    · intro i c u hc hu
      unfold cheap
      rw [(mem_tile.mp hu).2]
      exact hc
  have privStep : Can (n ∘ Sigma.fst) (ext e J)
      (fun r => groups l (s r.1) * extra l (s r.1))
      (fun r => grid K true (near K (z r.1 r.2)) (h r.1)) := by
    have ss' : Short (n ∘ Sigma.fst) (fun r : Idx J => s r.1) := t.ss.comp _
    have fs' : FastN (n ∘ Sigma.fst) (ext e J) (fun r => s r.1) := Fast.extend t.fs _
    apply write_grid K true ss' fs' (fast_near K ss' fs' t.fz) ev.localEval
    · intro r; unfold extra; positivity
    · intro r c hc; exact near_card K _ (t.tgt r.1 r.2) c hc
    · intro r c u _ hu; exact mem_near.mp (mem_tile.mp hu).1
  exact Can.pair bankStep (Can.tabBound (b := fun i => groups l (s i) * extra l (s i)) t.pj t.fj
    (fun i q => grid K true (near K (z i q)) (h i))
    (fun _ => by unfold groups extra; positivity) privStep)

theorem read_store (t : Task n e z) (fh : Fast n e (fun i => store K (z i) (h i))) :
    Ready K n e z h := by
  have hb : Fast n e (fun i => grid K false (fun _ => Finset.univ) (h i)) := Fast.fst fh
  have hp : Fast n e (fun i => .tab (fun q => grid K true (near K (z i q)) (h i))) := Fast.snd fh
  have bankRead : Eval n e (fun _ => cheap K) h := by
    intro R p d x he fx hc
    exact read_grid K false (t.ss.comp p) (pullFast p he t.fs) (pullFast p he hb) fx hc
      (fun _ _ => Finset.mem_univ _)
  refine ⟨bankRead, ?_⟩
  intro R p d x he fx hx
  let proj : R → I := fun r => (p r).1
  have henv : Fast (n ∘ proj) d (e ∘ proj) := Fast.fst he
  have ss' := t.ss.comp proj
  have fs' : FastN (n ∘ proj) d (s ∘ proj) := pullFast proj henv t.fs
  have fq : FastN (n ∘ proj) d (fun r => (p r).2.val) := Fast.snd he
  have fp : Fast (n ∘ proj) d
      (fun r => grid K true (near K (z (proj r) (p r).2)) (h (proj r))) :=
    Fast.get (f := fun r q => grid K true (near K (z (proj r) q)) (h (proj r)))
      (pullFast proj henv hp) (fun r => (p r).2) fq (t.pj.comp proj)
  have hc : FastP (n ∘ proj) d (fun r => cheap K (x r)) :=
    fast_low K ss' fs' (fast_tags K ss' fs' fx)
  apply Can.cond hc
  · exact bankRead (proj ∘ Subtype.val) (fun r => x r.val) (Fast.pull henv Subtype.val)
      (Fast.pull fx Subtype.val) (fun r => r.property)
  · let idx := fun r : {r // ¬ cheap K (x r)} => r.val
    exact read_grid (I := {r // ¬ cheap K (x r)}) K true (ss'.comp idx) (Fast.pull fs' idx)
      (a := fun r => near K (z (proj r.val) (p r.val).2)) (h := fun r => h (proj r.val))
      (Fast.pull fp idx) (x := fun r => x r.val) (Fast.pull fx idx) (fun r => r.property)
      (fun r => mem_near.mpr (hx r.val))

def tape (K : Kernel l D) : Tape K where
  pack := store K
  write := write_store
  read := read_store

end Boost.Tensor
