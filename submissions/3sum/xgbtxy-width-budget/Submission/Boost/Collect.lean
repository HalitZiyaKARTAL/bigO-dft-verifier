/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Deliver

noncomputable section
open scoped Classical
namespace Boost
open Finset Bulk

theorem batch_ok {l : ℕ} {D : Domain} (C : Cover l D) (K : Kernel l D)
    (R : Route C) (h : RawOK C K) : BatchOK C := by
  intro I n d j s k e T G inst f g post ht hm hj hn sk fk hf hg hp
  change Post C T G f g e post at hp
  let M := fun i => Fintype.card (Fin C.maps) ^ j i
  let r := (Sigma.fst : Idx M → I)
  have pm : Poly n M := hm.short.pow _
  have fm : FastN n e M := (FastN.const _).pow hm.len hm.short.slow
  let μ (z : Idx M) := Radix.all (j (r z)) (z.2 : Fin (Fintype.card (Fin C.maps) ^ j (r z))) (A := Fin C.maps)
  have fμ : FastV (n ∘ r) (ext e M) μ :=
    Radix.all_fast (hm.short.comp r) (Fast.extend hm.len M) (k := fun z => z.2) FastN.idx
  have fe : Fast (n ∘ r) (ext e M) (e ∘ r) := Can.fst _ _
  have full := Bulk.run R h μ (ht.pull r fe) (hm.pull r fe) fμ (sk.comp r) (Fast.extend fk M)
    (hf.pull r fe) (hg.pull r fe) (hp.pull r fe)
  let b := fun i => expense l (n i) (j i) (capacity l (n i) (j i))
  have hw := Can.sumBound (b := b) pm fm (fun i a => forMap R (T i) (G i) (post i) (μ ⟨i,a⟩))
    (fun _ => expense_pos ..) full
  apply (hw.mono (charge C hj hn)).congr
  intro i
  apply congrArg Val.num
  exact ((Radix.all (A := Fin C.maps) (j i)).sum_comp (forMap R (T i) (G i) (post i))).trans
    (R.total (T i) (G i) (post i))

end Boost
