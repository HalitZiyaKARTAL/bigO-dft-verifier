/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DetectPost

noncomputable section
open scoped Classical
namespace Boost

open Finset

namespace Detect

variable {l : ℕ} {D : Domain} (C : Cover l D)

def total {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) : ℤ :=
  ∑ q ∈ requests C T G, post C T G q

theorem total_pos {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) (ht : T.Sound) :
    0 < total C T G ↔ T.yes := by
  constructor
  · intro hp
    by_contra hn
    have hz : total C T G = 0 := by
      apply sum_eq_zero
      intro q hq
      apply if_neg
      intro hs
      obtain ⟨r,hr,he⟩ := mem_image.mp hs
      have hm := mem_records.mp hr
      exact hn ⟨r.1, hm.1, r.2.1, hm.2.1, q.2.1, (mem_requests.mp hq).1, he⟩
    exact hp.ne' hz
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    obtain ⟨q,hq,hc',r,hr,ha',hb'⟩ := solution_covered C T G ha hb hc (ht a ha b hb c hc he)
    have hs : T.u q.2.1 ∈ support C T G q := by
      refine mem_image.mpr ⟨r,hr,?_⟩
      simpa only [ha', hb', hc'] using he
    exact sum_pos' (fun q _ => by unfold post; split <;> norm_num) ⟨q,hq,by simp [post,hs]⟩

variable {I : Type} {n d s : I → ℕ}

theorem total_poly (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (s i) (d i))
    (hs : Short n s) : Poly n (fun i => (total C (T i) (G i)).natAbs) := by
  apply ((hs.pow C.maps).mul ((Poly.self n).mul (hs.pow (Fintype.card D.W)))).mono
  intro i
  let r := requests C (T i) (G i)
  calc
    _ ≤ ∑ q ∈ r, (post C (T i) (G i) q).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _q ∈ r, 1 := sum_le_sum (fun q _ => by unfold post; split <;> simp)
    _ = r.card := by simp
    _ ≤ _ := by simpa [Request, Fintype.card_fun] using card_le_univ r

theorem output_fast (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (s i) (d i))
    (hs : Short n s) (ht : ∀ i, (T i).Sound) :
    Fast n (fun i => .num (total C (T i) (G i))) (fun i => (T i).out) := by
  have h : FastZ n (fun i => .num (total C (T i) (G i)))
      (fun i => total C (T i) (G i)) := Can.id
  apply ((FastZ.const 0).lt h (.const 0) (total_poly C T G hs)).congr
  intro i
  by_cases hy : (T i).yes <;> simp [Trial.out, total_pos C _ _ (ht i), hy]

end Detect

open Detect in
theorem detect_ok {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ) (h : BatchOK C) : DetectOK C m := by
  intro I n d s e T G inst hr hg hn ht hs
  let K := 2*C.p^m
  have hb : Can n e (fun i => meter l (s i)) (fun i => .num (total C (T i) (G i))) :=
    h (s := s) (k := fun _ => width K) T G
      (fun i => powers K Prod.fst (T i).l) (fun i => powers K Prod.snd (T i).r)
      (fun i => post C (T i) (G i)) hr hg (fun _ => le_rfl) hn
      (Slow.const _) (FastN.const _)
      (powers_ok K Prod.fst _ hr.left.mode hr.left.poly)
      (powers_ok K Prod.snd _ hr.right.mode hr.right.poly)
      (post_fast C T G K hr hg.short hs)
  exact (hb.comp (output_fast C T G hg.short ht)).le (by simp)

#print axioms detect_ok

end Boost
