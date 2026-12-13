/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.ScoreBound
import Submission.Boost.ScorePost

noncomputable section
open scoped Classical
namespace Boost

namespace Score

theorem post_fast {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ)
    {I : Type} {n d j : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) (ht : Ready n d e T) :
    FastZ (n ∘ Sigma.fst) (fun a : ReqIdx C T G =>
      .pair (ext e n ⟨a.1,a.2.val.2.1⟩) (answers C (T a.1) (G a.1) a.2.val
        (weight true (T a.1).L) (weight false (T a.1).R)))
      (fun a => expand m (mixed C (T a.1) (G a.1) a.2.val)) := by
  let p : ReqIdx C T G → I := Sigma.fst
  let env (a : ReqIdx C T G) := Val.pair (ext e n ⟨a.1,a.2.val.2.1⟩)
    (answers C (T a.1) (G a.1) a.2.val (weight true (T a.1).L) (weight false (T a.1).R))
  have he : Fast (n ∘ p) env (e ∘ p) := Fast.comp (Can.fst _ _) (Can.fst _ _)
  have fd : FastN (n ∘ p) env (d ∘ p) := Fast.comp he (Fast.pull ht.width p)
  exact expand_fast m (ht.short.slow.comp p) fd
    (fun a => mixed C (T a.1) (G a.1) a.2.val) (Can.snd _ _)

end Score

theorem score_ok {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ) (h : BatchOK C) : ScoreOK C m := by
  intro I n d j s e T G hp ht hg hjs hn
  have hs := h (k := fun i => Score.count (d i)) T G
    (fun i => Score.weight true (T i).L) (fun i => Score.weight false (T i).R)
    (fun i q => Score.expand m (Score.mixed C (T i) (G i) q)) ht hg hjs hn
    (Score.count_slow ht.short.slow) (Score.count_fast ht.width)
    (Score.weights ht.short.poly ht.width ht.left true)
    (Score.weights ht.short.poly ht.width ht.right false) (Score.post_fast C m T G ht)
  exact ⟨Score.poly C m T G ht hg.short,
    hs.congr fun i => congrArg Val.num (Score.expansion C (T i) (G i) m).symm⟩

end Boost
