import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Sampling without replacement

Each embedding into a permitted set, together with an arbitrary
new target, injects into the previous event times the permitted set.
The map swaps the new target with the last target attained.
-/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def hit (S : Finset I) (T : Finset X) :=
  univ.filter fun f : I ↪ X => ∀ i ∈ S, f i ∈ T

theorem insert_bound (S : Finset I) (T : Finset X) (i : I) (hi : i ∉ S) :
    (hit (insert i S) T).card * Fintype.card X ≤ (hit S T).card * T.card := by
  let u := hit (insert i S) T
  let v := hit S T
  let f : ((I ↪ X) × X) → ((I ↪ X) × X) := fun z =>
    (z.1.trans (Equiv.swap (z.1 i) z.2).toEmbedding,z.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨e,x⟩
    ext j
    · simp [f,Equiv.swap_comm x (e i)]
    · simp [f]
  have sub : (u ×ˢ (univ : Finset X)).image f ⊆ v ×ˢ T := by
    intro y hy
    obtain ⟨⟨e,x⟩,hz,rfl⟩ := mem_image.mp hy
    have h : ∀ j ∈ insert i S, e j ∈ T := (mem_filter.mp (mem_product.mp hz).1).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h i (mem_insert_self ..)⟩
    intro j hj
    have he : e j ≠ e i := fun eq => hi (e.injective eq ▸ hj)
    change Equiv.swap (e i) x (e j) ∈ T
    by_cases h' : e j = x
    · rw [h',Equiv.swap_apply_right]
      exact h i (mem_insert_self ..)
    rw [Equiv.swap_apply_of_ne_of_ne he h']
    exact h j (mem_insert_of_mem hj)
  have le := card_le_card sub
  rw [card_image_of_injective _ inv.injective,card_product,card_product,card_univ] at le
  exact le

theorem ratio [Nonempty X] (S : Finset I) (T : Finset X) :
    ((hit S T).card : ℝ) ≤ (Fintype.card (I ↪ X):ℝ) *
      ((T.card:ℝ)/Fintype.card X)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert i S hi ih =>
    have u : 0 < (Fintype.card X : ℝ) := by positivity
    have p : ((hit (insert i S) T).card:ℝ) * Fintype.card X ≤
        (hit S T).card * (T.card:ℝ) := by exact_mod_cast insert_bound S T i hi
    rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc]
    exact (le_div_iff₀ u).mpr p
end Sampling
end
end Sharp

/-! # Elementary bounds for bad pairs of fiber sets -/
namespace Sharp
open Finset
noncomputable section
namespace Sampling
variable {d l : ℕ}

theorem choose_upper (d j : ℕ) (hj : 0 < j) : (d.choose j : ℝ) ≤ (3*d/(j:ℝ))^j := by
  refine (Nat.choose_le_pow_div j d).trans ?_
  have h : (j:ℝ)^j / j.factorial ≤ 3^j := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ j) j).trans ?_
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
        (by norm_num : (2.7182818286:ℝ) ≤ 3)) j
  calc
    _ = ((j:ℝ)^j / j.factorial)*((d:ℝ)/j)^j := by
      rw [div_pow]
      field_simp
    _ ≤ 3^j * ((d:ℝ)/j)^j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_pow,← mul_div_assoc]

private theorem kernel {x l : ℝ} (pos : 0 < x) (small : 10000*x ≤ 2*l) :
    3*(2*l)/x*(3*l/(5*x))^5*(5*x/l)^8 ≤ 1/4 := by
  have r : 0 < l := by linarith
  calc
    _ = 182250 * (x/l)^2 := by field_simp; ring
    _ ≤ 182250 * ((1:ℝ)/5000)^2 := by
      have h : x/l ≤ 1/5000 := (div_le_iff₀ r).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num)
    _ ≤ _ := by norm_num

theorem incidence_bound (l j : ℕ) (hj : 0 < j) (small : 10000*j ≤ 2*l) :
    ((2*l).choose j : ℝ)*l.choose (5*j)*(((5*j:ℕ):ℝ)/l)^(j*8) ≤ (1/4:ℝ)^j := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_upper (2*l) j hj) (choose_upper l (5*j) (by omega)) (by positivity)
      (by positivity)) (by positivity)) ?_
  rw [Nat.mul_comm j 8,pow_mul _ 8 j,pow_mul _ 5 j,← mul_pow,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (kernel (by positivity) (by exact_mod_cast small)) j
end Sampling
end
end Sharp
