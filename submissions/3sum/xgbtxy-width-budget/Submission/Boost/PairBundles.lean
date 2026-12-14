/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBasic

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost

variable {n d j l m g : ℕ} {D : Domain}

namespace Paired

abbrev Bundle (C : Cover l D) (n j m : ℕ) := Request C n j × (Fin m → Record D n j)

def bundles (C : Cover l D) (T : Trial n d) (G : Rows C.p j d) (m : ℕ) : Finset (Bundle C n j m) :=
  univ.filter fun b => b.1 ∈ requests C T G ∧ ∀ i, b.2 i ∈ records C T G b.1

def endpoints (T : Trial n d) (e : Fin m → Record D n j) : (Fin m ⊕ Fin m) → Fin d → ℤ :=
  Sum.elim (fun i => T.L (e i).1) (fun i => T.R (e i).2.1)

theorem mem_bundles {C : Cover l D} {T : Trial n d} {G : Rows C.p j d} {b : Bundle C n j m} :
    b ∈ bundles C T G m ↔ b.1 ∈ requests C T G ∧ ∀ i, b.2 i ∈ records C T G b.1 := by
  simp only [bundles,mem_filter,mem_univ,true_and]

theorem potential_eq (C : Cover l D) (T : Trial n d) (G : Rows C.p j d) (m : ℕ) :
    potential C T G m = ∑ b ∈ bundles C T G m, rowWeight (endpoints T b.2) := by
  calc
    _ = ∑ q ∈ requests C T G, ∑ e : Fin m → Record D n j,
        if ∀ i, e i ∈ records C T G q then rowWeight (endpoints T e) else 0 := by
      unfold potential
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
      apply sum_bij (fun e _ i => (e i).val)
      · exact fun e _ => mem_filter.mpr ⟨mem_univ _,fun i => (e i).property⟩
      · intro e _ f _ he
        exact funext fun i => Subtype.ext (congrFun he i)
      · intro e he
        exact ⟨fun i => ⟨e i,(mem_filter.mp he).2 i⟩,mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    _ = _ := by
      rw [bundles,sum_filter,Fintype.sum_prod_type]
      have hu : (univ.filter fun q => q ∈ requests C T G) = requests C T G := by ext; simp
      conv_lhs => rw [← hu,sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases h : q ∈ requests C T G <;> simp [h]

theorem endpoints_bounded {C : Cover l D} {T : Trial n d} {G : Rows C.p j d}
    {b : Bundle C n j m} (hb : T.Bounded g) (h : b ∈ bundles C T G m) :
    ∀ i k, (endpoints T b.2 i k).natAbs ≤ g := by
  intro i k
  cases i with
  | inl i => exact hb.1 _ (mem_records.mp ((mem_bundles.mp h).2 i)).1 k
  | inr i => exact hb.2 _ (mem_records.mp ((mem_bundles.mp h).2 i)).2.1 k

theorem bundles_initial (C : Cover l D) (T : Trial n d) (G : Rows C.p 0 d) (m : ℕ) :
    (bundles C T G m).card ≤ n^(2*m+1) := by
  apply (card_le_univ _).trans_eq
  simp only [Bundle,Request,Record,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    pow_zero,mul_one,one_mul,pow_succ,pow_mul]
  rw [mul_comm]

end Paired

open Paired in
theorem potential_initial (C : Cover l D) (T : Trial n d) (G : Rows C.p 0 d) (m g : ℕ)
    (hb : T.Bounded g) : potential C T G m ≤ n^(2*m+1)*d^(2*m)*((2*m).factorial*g^(2*m))^2 := by
  rw [potential_eq]
  calc
    _ ≤ ∑ _ ∈ bundles C T G m, d^(2*m)*((2*m).factorial*g^(2*m))^2 := by
      apply sum_le_sum
      intro b h
      simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using
        rowWeight_le _ g (endpoints_bounded hb h)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul, mul_assoc (n^(2*m+1))]
      exact Nat.mul_le_mul_right _ (bundles_initial C T G m)

end Boost
