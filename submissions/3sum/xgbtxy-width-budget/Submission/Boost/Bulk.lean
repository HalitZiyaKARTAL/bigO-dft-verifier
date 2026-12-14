/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Channel

noncomputable section
open scoped Classical
namespace Boost.Bulk
open Finset

variable {l : ℕ} {D : Domain} {I A : Type} {n d j k J : I → ℕ} {e : I → Val} {env : A → Val}
  (C : Cover l D) (K : Kernel l D) (T : ∀ i, Trial (n i) (d i))
  (G : ∀ i, Rows C.p (j i) (d i)) [NeZero C.p] (f g : ∀ i, Fin (k i) → Fin (n i) → ℤ)
  (q : ∀ i, Fin (J i) → Request C (n i) (j i))

def slab (i : I) : Val := Val.tab fun a : Fin (k i) => Val.tab fun t : Fin (J i) =>
  .num ((K.scale : ℤ)^j i * channel C (T i) (G i) (q i t) (f i a) (g i a))

theorem expense_pos (l n j J : ℕ) : 0 < expense l n j J := by
  unfold expense
  positivity

theorem compute (h : RawOK C K) (μ : ∀ i, Sequence C (j i))
    (ht : Ready n d e T) (hm : MatrixOK n d e j G) (hμ : FastV n e μ) (pj : Poly n J) (fj : FastN n e J)
    (sk : Slow n k) (fk : FastN n e k) (hf : Weights n k e f) (hg : Weights n k e g)
    (hq : ∀ i a, (q i a).1 = μ i) (htgt : ∀ i a b, (q i a).2.2 b ∈ D.tgt)
    (fv : FastV (n ∘ Sigma.fst) (ext e J) (fun a => (q a.1 a.2).2.2)) :
    Can n e (fun i => expense l (n i) (j i) (J i)) (slab C K T G f g q) := by
  unfold slab
  apply Can.mono _ (Within.mul sk)
  apply Can.tabBound sk.poly fk _ (fun _ => expense_pos ..)
  let r := (Sigma.fst : Idx k → I)
  have fe : Fast (n ∘ r) (ext e k) (e ∘ r) := Can.fst _ _
  refine h (fun z => T (r z)) (fun z => G (r z)) (fun z => μ (r z))
    (fun z => f z.1 z.2) (fun z => g z.1 z.2) (fun z => q (r z))
    (ht.pull r fe) (hm.pull r fe) (Fast.extend hμ k) (pj.comp r) (Fast.extend fj k)
    hf.fast hg.fast (fun z => hq _) (fun z => htgt _) ?_
  let u (z : Idx (J ∘ r)) : Idx J := ⟨r z.1,z.2⟩
  exact Fast.comp (Fast.pair (Fast.extend fe (J ∘ r)) (Can.snd _ _)) (Fast.pull fv u)

omit [NeZero C.p] in
theorem read (sj : Short n j) (fj : FastN n e j) (pj : Poly n J)
    (sk : Slow n k) (fk : FastN n e k) (hf : Weights n k e f) (hg : Weights n k e g)
    (hs : Fast n e (slab C K T G f g q)) (t : ∀ i, Fin (J i))
    (ft : FastN n e (fun i => (t i).val)) :
    Fast n e (fun i => answers C (T i) (G i) (q i (t i)) (f i) (g i)) := by
  refine unscale C K T G _ sj fj sk fk hf hg ?_
  let r := (Sigma.fst : Idx k → I)
  let block (i : I) (a : Fin (k i)) (b : Fin (J i)) :=
    Val.num ((K.scale : ℤ)^j i * channel C (T i) (G i) (q i b) (f i a) (g i a))
  have hb := Fast.get (f := fun z a => Val.tab (block (r z) a)) (Fast.extend hs k)
    (fun z => z.2) FastN.idx (sk.poly.comp r)
  exact Fast.get (f := fun z => block (r z) z.2) hb (fun z => t (r z))
    (Fast.extend ft k) (pj.comp r)

def Post (e : I → Val) (post : ∀ i, Request C (n i) (j i) → ℤ) : Prop :=
  FastZ (n ∘ Sigma.fst) (fun a : ReqIdx C T G =>
    .pair (ext e n ⟨a.1,a.2.val.2.1⟩) (answers C (T a.1) (G a.1) a.2.val (f a.1) (g a.1)))
    (fun a => post a.1 a.2.val)

variable {C T G f g} {post : ∀ i, Request C (n i) (j i) → ℤ}

omit [NeZero C.p] in
theorem Post.pull (h : Post C T G f g e post) (u : A → I) (he : Fast (n ∘ u) env (e ∘ u)) :
    Post C (fun z => T (u z)) (fun z => G (u z)) (fun z => f (u z)) (fun z => g (u z))
      env (fun z => post (u z)) := by
  let v (a : ReqIdx C (fun z => T (u z)) (fun z => G (u z))) : ReqIdx C T G := ⟨u a.1,a.2⟩
  have ha := Fast.pull he (Sigma.fst : ReqIdx C (fun z => T (u z)) (fun z => G (u z)) → A)
  exact Fast.comp (Fast.pair (Fast.pair
    (Fast.comp (Fast.comp (Can.fst _ _) (Can.fst _ _)) ha)
    (Fast.comp (Can.fst _ _) (Can.snd _ _))) (Can.snd _ _)) (Fast.pull h v)

omit [NeZero C.p] in
theorem Post.eval (h : Post C T G f g e post) (r : ∀ i, Request C (n i) (j i))
    (live : I → Prop) (fl : FastP n e live) (yes : ∀ i, live i → r i ∈ requests C (T i) (G i))
    (fa : Fast n e (fun i => answers C (T i) (G i) (r i) (f i) (g i)))
    (fc : FastN n e (fun i => (r i).2.1.val)) :
    FastZ n e (fun i => if live i then post i (r i) else 0) := by
  apply Can.cond fl
  · let v (z : {i // live i}) : ReqIdx C T G := ⟨z.val, r z.val,yes _ z.property⟩
    apply (Fast.comp (Fast.pull (Fast.pair (Fast.pair Can.id fc) fa) Subtype.val) (Fast.pull h v)).congr
    intro z
    simp only [Function.comp_apply, v, if_pos z.property]
  · apply (Can.const 0).congr
    intro z
    simp only [if_neg z.property]

end Boost.Bulk
