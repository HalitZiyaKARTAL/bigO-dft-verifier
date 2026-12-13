/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Charge

noncomputable section
open scoped Classical
namespace Boost.Bulk
open Finset

variable {l : ℕ} {D : Domain} {I : Type} {n d j k : I → ℕ} {e : I → Val}
  {C : Cover l D} {K : Kernel l D} {T : ∀ i, Trial (n i) (d i)}
  {G : ∀ i, Rows C.p (j i) (d i)} [NeZero C.p] {f g : ∀ i, Fin (k i) → Fin (n i) → ℤ}
  {post : ∀ i, Request C (n i) (j i) → ℤ}

def forMap {n d j : ℕ} (R : Route C) (T : Trial n d) (G : Rows C.p j d)
    (post : Request C n j → ℤ) (μ : Sequence C j) :=
  ∑ a, if R.live T G μ a then post (R.q T G μ a) else 0

theorem deliver (R : Route C) (μ : ∀ i, Sequence C (j i))
    (ht : Ready n d e T) (hm : MatrixOK n d e j G) (hμ : FastV n e μ)
    (sk : Slow n k) (fk : FastN n e k) (hf : Weights n k e f) (hg : Weights n k e g)
    (hp : Post C T G f g e post) (hs : Fast n e (slab C K T G f g (fun i => R.q (T i) (G i) (μ i)))) :
    Can n e (fun i => capacity l (n i) (j i)) (fun i => .num (forMap R (T i) (G i) (post i) (μ i))) := by
  let J := fun i => capacity l (n i) (j i)
  let r := (Sigma.fst : Idx J → I)
  have pj : Poly n J := (Poly.self n).mul (hm.short.pow (2^(819548*l)))
  have fj : FastN n e J := FastN.mul Can.size ((FastN.const _).pow hm.len hm.short.slow)
  let q := fun i => R.q (T i) (G i) (μ i)
  let good := fun i => R.live (T i) (G i) (μ i)
  refine Can.sum pj fj (fun i a => if good i a then post i (q i a) else 0) ?_
  have fe : Fast (n ∘ r) (ext e J) (e ∘ r) := Can.fst _ _
  obtain ⟨_,fc,fl⟩ := R.fast (fun z => T (r z)) (fun z => G (r z)) (fun z => μ (r z))
    (fun z => z.2) (ht.pull r fe) (hm.pull r fe) (Fast.extend hμ J) FastN.idx
  refine (hp.pull r fe).eval (fun z => q (r z) z.2) (fun z => good (r z) z.2) fl
    (fun z => R.mem _ _ _ _) ?_ fc
  exact read C K (fun z => T (r z)) (fun z => G (r z)) (fun z => f (r z)) (fun z => g (r z))
    (fun z => q (r z)) (hm.short.comp r) (Fast.extend hm.len J) (pj.comp r)
    (sk.comp r) (Fast.extend fk J) (hf.pull r fe) (hg.pull r fe) (Fast.extend hs J)
    (fun z => z.2) FastN.idx

theorem run (R : Route C) (h : RawOK C K) (μ : ∀ i, Sequence C (j i))
    (ht : Ready n d e T) (hm : MatrixOK n d e j G) (hμ : FastV n e μ)
    (sk : Slow n k) (fk : FastN n e k) (hf : Weights n k e f) (hg : Weights n k e g)
    (hp : Post C T G f g e post) :
    Can n e (fun i => expense l (n i) (j i) (capacity l (n i) (j i)))
      (fun i => .num (forMap R (T i) (G i) (post i) (μ i))) := by
  let J := fun i => capacity l (n i) (j i)
  let r := (Sigma.fst : Idx J → I)
  have pj : Poly n J := (Poly.self n).mul (hm.short.pow (2^(819548*l)))
  have fj : FastN n e J := FastN.mul Can.size ((FastN.const _).pow hm.len hm.short.slow)
  let q := fun i => R.q (T i) (G i) (μ i)
  have fe : Fast (n ∘ r) (ext e J) (e ∘ r) := Can.fst _ _
  have fv := (R.fast (fun z => T (r z)) (fun z => G (r z)) (fun z => μ (r z))
    (fun z => z.2) (ht.pull r fe) (hm.pull r fe) (Fast.extend hμ J) FastN.idx).1
  have hw := compute C K T G f g q h μ ht hm hμ pj fj sk fk hf hg
    (fun _ => R.seq _ _ _) (fun _ => R.tgt _ _ _) fv
  let env := fun i => Val.pair (e i) (slab C K T G f g q i)
  have hu : Fast (n ∘ id) env (e ∘ id) := Can.fst _ _
  have hv := deliver (K := K) R μ (ht.pull id hu) (hm.pull id hu) (Fast.comp hu hμ) sk
    (Fast.comp hu fk) (hf.pull id hu) (hg.pull id hu) (hp.pull id hu) (Can.snd _ _)
  exact (Can.comp (Can.pair Can.id hw) hv).mono (.add (.add (.slow (.const 0)) (.of_le fun _ => le_rfl))
    (.of_le fun _ => capacity_le ..))

end Boost.Bulk
