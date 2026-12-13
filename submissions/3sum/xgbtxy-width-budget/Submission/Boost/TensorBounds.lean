/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Conv
import Mathlib.Data.Fintype.Powerset

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {s l : ℕ} {D : Domain}

abbrev Group (l s : ℕ) := Fin s → Fin (2^l+1)
def tag (K : Kernel l D) (x : D.W) : Fin (2^l+1) := ⟨K.cost x, Nat.lt_succ_of_le (K.maxCost x)⟩
def tags (K : Kernel l D) (x : Fin s → D.W) : Group l s := fun j => tag K (x j)
def tile (K : Kernel l D) (a : Fin s → Finset D.W) (c : Group l s) : Fin s → Finset D.W :=
  fun j => (a j).filter (fun x => tag K x = c j)
def low (K : Kernel l D) (c : Group l s) := (∑ j, (c j).val) ≤ s * K.cut
def cheap (K : Kernel l D) (x : Fin s → D.W) := low K (tags K x)
def near (K : Kernel l D) (z : Fin s → D.W) : Fin s → Finset D.W :=
  fun j => Finset.univ.filter (fun x => K.rel x (z j))
def below (K : Kernel l D) (z x : Fin s → D.W) := ∀ j, K.rel (x j) (z j)

theorem mem_tile {K : Kernel l D} {a : Fin s → Finset D.W} {c : Group l s} {x : Fin s → D.W} :
    (∀ i, x i ∈ tile K a c i) ↔ (∀ i, x i ∈ a i) ∧ tags K x = c := by
  simp [tile, tags, funext_iff, forall_and]

theorem mem_near {K : Kernel l D} {z x : Fin s → D.W} :
    (∀ i, x i ∈ near K z i) ↔ below K z x := by
  simp [near, below]

theorem cheap_of_below {K : Kernel l D} {z x : Fin s → D.W} (hz : cheap K z)
    (h : below K z x) : cheap K x := by
  exact le_trans (Finset.sum_le_sum (fun i _ => K.mono _ _ (h i))) hz

theorem below_trans {K : Kernel l D} {z x u : Fin s → D.W} (hz : below K z u)
    (h : below K u x) : below K z x := fun i => K.trans _ _ _ (h i) (hz i)

theorem below_update {K : Kernel l D} {u : Fin s → D.W} {j : Fin s} {x : D.W}
    (h : K.rel x (u j)) : below K u (Function.update u j x) := by
  intro i
  by_cases hji : i = j
  · subst i; simpa using h
  · simp [Function.update_of_ne hji, K.refl]

private theorem weighted_card {A : Type} [Fintype A] (G : Fin s → Finset A)
    (w : Fin s → A → ℝ) (c : Fin s → ℝ) (B : ℕ)
    (hw : ∀ i x, 0 ≤ w i x) (hG : ∀ i x, x ∈ G i → w i x = Real.exp (c i))
    (hB : ∀ i, ∑ x, w i x ≤ B) (hc : 0 ≤ ∑ i, c i) :
    (∏ i, (G i).card) ≤ B^s := by
  have localBound (i : Fin s) : ((G i).card : ℝ) * Real.exp (c i) ≤ B := by
    calc
      _ = ∑ _x ∈ G i, Real.exp (c i) := by simp
      _ = ∑ x ∈ G i, w i x := Finset.sum_congr rfl (fun x hx => (hG i x hx).symm)
      _ ≤ ∑ x, w i x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => hw i x)
      _ ≤ _ := hB i
  have prodBound : (∏ i, ((G i).card : ℝ) * Real.exp (c i)) ≤ ∏ _i : Fin s, (B : ℝ) :=
    Finset.prod_le_prod (fun i _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (fun i _ => localBound i)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at prodBound
  have h := (le_mul_of_one_le_right (show (0 : ℝ) ≤ ∏ i, ((G i).card : ℝ) by positivity)
    (Real.one_le_exp_iff.mpr hc)).trans prodBound
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem bank_card (K : Kernel l D) (c : Group l s) (hc : low K c) :
    (∏ i, (tile K (fun _ => Finset.univ) c i).card) ≤ (2^(2106639*l))^s := by
  obtain ⟨a, ha, hb⟩ := K.bank
  apply weighted_card _ (fun _ x => Real.exp (a * ((K.cut : ℝ) - K.cost x)))
    (fun i => a * ((K.cut : ℝ) - (c i).val))
  · exact fun _ _ => (Real.exp_pos _).le
  · intro i x hx
    have he : K.cost x = (c i).val := congrArg Fin.val (Finset.mem_filter.mp hx).2
    rw [he]
  · intro _; simpa using hb
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    apply mul_nonneg ha
    apply sub_nonneg.mpr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast (show (∑ j, (c j).val) ≤ s * K.cut from hc)

theorem near_card (K : Kernel l D) (z : Fin s → D.W) (hz : ∀ i, z i ∈ D.tgt)
    (c : Group l s) (hc : ¬ low K c) :
    (∏ i, (tile K (near K z) c i).card) ≤ (2^(189754*l))^s := by
  obtain ⟨b, hb, hh⟩ := K.near
  apply weighted_card _ (fun i x => if K.rel x (z i) then
      Real.exp (b * ((K.cost x : ℝ) - K.cut)) else 0)
    (fun i => b * (((c i).val : ℝ) - K.cut))
  · intro i x; split <;> positivity
  · intro i x hx
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hx
    have he' : K.cost x = (c i).val := congrArg Fin.val he
    rw [if_pos (Finset.mem_filter.mp hr).2, he']
  · intro i; simpa using hh _ (hz i)
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    apply mul_nonneg hb
    apply sub_nonneg.mpr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast (show s * K.cut ≤ ∑ j, (c j).val from le_of_not_ge hc)

end Boost.Tensor
