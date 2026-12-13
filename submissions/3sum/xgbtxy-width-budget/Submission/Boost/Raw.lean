/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.RawFeed

noncomputable section
open scoped Classical
namespace Boost
open Raw

theorem raw_ok {l : ℕ} {D : Domain} (C : Cover l D) (K : Kernel l D) (hl : 0 < l)
    (h : TensorOK K) : RawOK C K := by
  intro I n d j J e T G hp μ f g q ht hg fμ pJ fJ ff fg hseq htgt fq
  let u := fun i => hist C (G i) (T i).Ls (T i).L (f i)
  let v := fun i => hist C (G i) (T i).Rs (T i).R (g i)
  let env := fun i => Val.pair (e i) (.pair (u i) (v i))
  have hu : Can n e n u := hist_can C ht.left ht.short ht.width hg ff
  have hv : Can n e n v := hist_can C ht.right ht.short ht.width hg fg
  have build : Can n e (n+n) env := (Can.pair Can.id (hu.pair hv)).le (by simp)
  have he : Fast n env e := Can.fst _ _
  have both : Fast n env (fun i => .pair (u i) (v i)) := Can.snd _ _
  have fj : FastN n env j := Fast.comp he hg.len
  have fm : FastV n env μ := Fast.comp he fμ
  have hq : FastV (n ∘ Sigma.fst) (ext env J) (fun a => (q a.1 a.2).2.2) :=
    Fast.comp (Fast.pair (Fast.extend he J) FastN.idx) fq
  let left := fun i => aggregate C C.left (μ i) (G i) (T i).Ls (T i).L (f i)
  let right := fun i => aggregate C C.right (μ i) (G i) (T i).Rs (T i).R (g i)
  have tensor := h left right (fun i a => (q i a).2.2) hl hg.short fj pJ (Fast.comp he fJ)
    (fun i x => src C C.left (μ i) (G i) (T i).Ls (T i).L (f i) x)
    (fun i x => src C C.right (μ i) (G i) (T i).Rs (T i).R (g i) x) htgt
    (agg_arg C C.left (G := G) (S := fun i => (T i).Ls) (V := fun i => (T i).L) (f := f)
      hg.short fj fm (Fast.fst both))
    (agg_arg C C.right (G := G) (S := fun i => (T i).Rs) (V := fun i => (T i).R) (f := g)
      hg.short fj fm (Fast.snd both)) hq
  apply ((Can.comp build tensor).mono ?_).congr
  · intro i
    apply congrArg Val.tab
    funext a
    exact congrArg (fun z => Val.num ((K.scale : ℤ)^j i * z))
      (conv_eq C (T i) (G i) (q i a) (f i) (g i) (hseq i a))
  · apply Within.add
    · have hb : Within n n (fun i => expense l (n i) (j i) (J i)) :=
        .of_le fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      exact Within.add hb hb
    · exact Within.of_le fun i => by unfold expense; omega

end Boost
