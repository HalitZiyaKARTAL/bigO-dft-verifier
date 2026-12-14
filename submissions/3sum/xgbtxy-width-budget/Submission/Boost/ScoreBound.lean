/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Batch
import Submission.Boost.PairBundles

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential Boost.Paired
namespace Boost.Score

variable {l : ℕ} {D : Domain} (C : Cover l D) (m : ℕ)

theorem bound {n d j g : ℕ} (T : Trial n d) (G : Rows C.p j d) (hb : T.Bounded g) :
    potential C T G m ≤ Fintype.card (Bundle C n j m) *
      (d^(2*m)*((2*m).factorial*g^(2*m))^2) := by
  rw [potential_eq]
  calc
    _ ≤ ∑ _ ∈ bundles C T G m, d^(2*m)*((2*m).factorial*g^(2*m))^2 := by
      apply sum_le_sum
      intro b h
      simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using
        rowWeight_le _ g (endpoints_bounded hb h)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem poly {I : Type} {n d j : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) (h : Ready n d e T) (hj : Short n j) :
    Poly n (fun i => potential C (T i) (G i) m) := by
  obtain ⟨gl,hl⟩ := h.left.small
  obtain ⟨gr,hr⟩ := h.right.small
  have hb (i : I) : (T i).Bounded (max gl gr) :=
    ⟨fun a _ k => (hl i a k).trans (le_max_left _ _),
     fun a _ k => (hr i a k).trans (le_max_right _ _)⟩
  have hn := Poly.self n
  have hw := hj.pow (Fintype.card D.W)
  have hcard : Poly n (fun i => Fintype.card (Bundle C (n i) (j i) m)) := by
    simp only [Bundle,Request,Record,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact ((hj.pow C.maps).mul (hn.mul hw)).mul ((hn.mul (hn.mul (hw.mul hw))).pow m)
  exact (hcard.mul ((h.short.poly.pow (2*m)).mul
    (.const (((2*m).factorial * (max gl gr)^(2*m))^2)))).mono
      (fun i => bound C m (T i) (G i) (hb i))

end Boost.Score
