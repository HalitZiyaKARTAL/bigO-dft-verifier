import Submission.Sharp.HInverse
import Submission.Sharp.ClockBound

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # Low-degree characters fit the required variance budget -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q k m : ℕ}

/-- Degree cutoff for expansion of the error terms. -/
def cutoff (q : ℕ) := q / 2^32

abbrev BitSet (q : ℕ) := Finset (Fin q)
abbrev Row (q : ℕ) := ↥(Clock.smallSets (univ : BitSet q) (cutoff q))

theorem row_mem {S : BitSet q} (h : S.card ≤ cutoff q) :
    S ∈ Clock.smallSets (univ : BitSet q) (cutoff q) :=
  mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩

theorem row_cap (q : ℕ) :
    Fintype.card (Row q) ≤ 2^(34*(cutoff q+1)) := by
  rw [Fintype.card_coe]
  have s : Clock.smallSets (univ : BitSet q) (cutoff q) ⊆
      Clock.smallSets univ (cutoff q+1) :=
    fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,Nat.le_succ_of_le (mem_filter.mp e).2⟩
  apply (card_le_card s).trans
  refine Clock.small_pow (k:=2^32) (C:=1) (l:=32) (by decide) ?_ le_rfl
  rw [card_univ,Fintype.card_fin,one_mul,mul_comm]
  exact (Nat.lt_mul_div_succ q (by decide : 0 < 2^32)).le

theorem channels (hq : 128 ≤ q) (hm : m ≤ 2^(q/4)) :
    Fintype.card (Row q) * Fintype.card (Row q) * m < Fintype.card (BitSet q) := by
  rw [Fintype.card_finset,Fintype.card_fin]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (row_cap q) (row_cap q)) hm)
  rw [← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold cutoff
  norm_num
  omega

theorem row_full (q : ℕ) : Fintype.card (Row q) ≤ 2^q :=
  (Fintype.card_le_of_injective (fun i : Row q => i.val) Subtype.val_injective).trans
    (by rw [Fintype.card_finset,Fintype.card_fin])
end
end Sharp.Abel.Moment

/-! # Walsh characters indexed by small sets -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q b : ℕ}

def spin (S : BitSet q) (i : Fin q) : ℚ := if i ∈ S then -1 else 1

def sign (S z : BitSet q) : ℚ := ∏ i ∈ z, spin S i

theorem sign_value (S z : BitSet q) : sign S z = (-1 : ℚ)^(z ∩ S).card := by
  have e : z.filter (· ∈ S) = z ∩ S := by ext; simp
  unfold sign spin
  rw [prod_ite,e]
  simp

theorem sign_comm (S z : BitSet q) : sign S z = sign z S := by
  rw [sign_value,sign_value,inter_comm]

theorem sign_sq (S z : BitSet q) : sign S z ^ 2 = 1 := by
  rw [sign_value,←pow_mul,mul_comm,pow_mul]
  simp

theorem sign_height (S z : BitSet q) : Weak 0 (sign S z) := by
  rw [sign_value]
  simpa only [mul_zero] using
    (Weak.neg (Weak.one (t:=0))).pow (z ∩ S).card

theorem sign_ortho (S T : BitSet q) :
    ∑ z, sign S z * sign T z =
      if S = T then (Fintype.card (BitSet q) : ℚ) else 0 := by
  by_cases e : S=T
  · subst T
    simp [← sq,sign_sq]
  rw [ite_eq_right e]
  have u : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
    by_contra! a
    exact e (Finset.ext a)
  obtain ⟨i,h⟩ := u
  have b := prod_one_add (f:=fun j => spin S j * spin T j) univ
  simp only [prod_mul_distrib,powerset_univ] at b
  unfold sign
  rw [←b]
  exact prod_eq_zero (mem_univ i) (by unfold spin;split_ifs <;> first | solve | norm_num | exfalso; tauto)
end
end Sharp.Abel.Moment

/-! # Nonsingularity from a quadratic error estimate -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {I : Type}

abbrev Mat (I : Type) := Matrix I I ℚ
variable [Fintype I] [DecidableEq I]

def weight (A : Mat I) := ∑ i, ∑ j, A i j ^ 2
def energy (v : I → ℚ) := ∑ i, v i ^ 2
omit [DecidableEq I] in
theorem energy_pos {v : I → ℚ} (h : v ≠ 0) : 0 < energy v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
omit [DecidableEq I] in
theorem contraction (A : Mat I) (v : I → ℚ) :
    energy (A *ᵥ v) ≤ weight A * energy v := by
  rw [weight,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) v

theorem nonsingular {A : Mat I} {u v : ℚ}
    (h : weight (u • A - v • (1 : Mat I)) < v^2) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  apply sub_eq_zero.mp
  by_contra hz
  have bound := (contraction _ (x-y)).trans_lt (mul_lt_mul_of_pos_right h (energy_pos hz))
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.mulVec_sub,e,sub_self,smul_zero,
    zero_sub,Matrix.smul_mulVec,Matrix.one_mulVec] at bound
  have eq : energy (-(v • (x-y))) = v^2*energy (x-y) := by
    simp [energy,mul_sum,mul_pow]
  exact (ne_of_lt bound) eq
end
end Sharp.Abel.Moment

/-! # Pairwise cancellation for binary subset sums modulo an arbitrary modulus -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {p q m : ℕ}

abbrev Seed (q m : ℕ) := Fin q → ZMod m

abbrev allowed (a : Seed q m) (z : BitSet q) := ∑ i ∈ z, a i = 1

def delta (a : Seed q m) (z : BitSet q) : ℚ :=
  (if allowed a z then (m:ℚ) else 0) - 1

theorem sum_shift (a : Seed q m) (i : Fin q) (v : ZMod m) (z : BitSet q) :
    ∑ j ∈ z, (a + Pi.single i v : Seed q m) j =
      ∑ j ∈ z, a j + (if i ∈ z then v else 0) := by
  simp [Pi.single_apply,sum_add_distrib]

theorem delta_shift {z : BitSet q} {i : Fin q} (h : i ∉ z)
    (a : Seed q m) (v : ZMod m) :
    delta (a + Pi.single i v) z = delta a z := by
  simp only [delta,allowed,sum_shift,h,ite_false,add_zero]
variable [NeZero m]

theorem delta_average {z : BitSet q} {i : Fin q} (h : i ∈ z) (a : Seed q m) :
    ∑ v : ZMod m, delta (a + Pi.single i v) z = 0 := by
  simp only [delta,allowed,sum_shift,h,ite_true,sum_sub_distrib,add_comm (∑ j ∈ z, a j),
    ← eq_sub_iff_add_eq]
  simp [ZMod.card]

theorem cancel {z : BitSet q} {i : Fin q} (h : i ∈ z)
    (g : Seed q m → ℚ) (inv : ∀ a v, g (a + Pi.single i v) = g a) :
    ∑ a : Seed q m, delta a z * g a = 0 := by
  have e (v : ZMod m) : ∑ a : Seed q m, delta (a + Pi.single i v) z * g a =
      ∑ a : Seed q m, delta a z * g a := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (Pi.single i v : Seed q m))
      (fun a => delta a z * g a))
    exact sum_congr rfl fun a _ => congrArg (delta (a + Pi.single i v) z * ·) (inv a v).symm
  have y := sum_congr (s₁:=univ) rfl (fun v _ => e v)
  rw [sum_comm] at y
  simp only [← sum_mul,delta_average h,zero_mul,sum_const_zero,sum_const,card_univ,
    nsmul_eq_mul,ZMod.card] at y
  exact (mul_eq_zero.mp y.symm).resolve_left (by exact_mod_cast NeZero.ne m)

theorem delta_sum {z : BitSet q} (h : z.Nonempty) :
    ∑ a : Seed q m, delta a z = 0 := by
  obtain ⟨i,hi⟩ := h
  simpa using cancel hi (fun _ : Seed q m => 1) (by simp)

theorem delta_cross {z w : BitSet q} (h : z ≠ w) :
    ∑ a : Seed q m, delta a z * delta a w = 0 := by
  by_cases e : z ⊆ w
  · obtain ⟨i,iw,iz⟩ := not_subset.mp (show ¬ w ⊆ z from fun u => h (Subset.antisymm e u))
    simp_rw [mul_comm (delta _ z)]
    exact cancel iw (fun a => delta a z) (delta_shift iz)
  · obtain ⟨i,iz,iw⟩ := not_subset.mp e
    exact cancel iz (fun a => delta a w) (delta_shift iw)
omit [NeZero m] in
theorem delta_sq (a : Seed q m) (z : BitSet q) :
    (delta a z)^2 = ((m:ℚ)-2)*delta a z + ((m:ℚ)-1) := by
  unfold delta
  split <;> ring

theorem delta_second [Fact (1 < m)] (z : BitSet q) :
    ∑ a : Seed q m, (delta a z)^2 ≤ (Fintype.card (Seed q m) : ℚ) * m := by
  rcases z.eq_empty_or_nonempty with e|h
  · subst z
    have h : 1 ≤ (m:ℚ) := by exact_mod_cast (Fact.out (p:=1<m)).le
    simp only [delta,allowed,sum_empty,zero_ne_one,ite_false,zero_sub,neg_sq,one_pow,
      sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · simp only [delta_sq,sum_add_distrib,← mul_sum,delta_sum h,mul_zero,zero_add,
      sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)
end
end Sharp.Abel.Moment

/-! # The selected Walsh columns and their Gram matrix -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q m : ℕ}

def test (q : ℕ) : Matrix (Row q) (BitSet q) ℚ :=
  Matrix.of fun i z => sign i.val z

def selected (a : Seed q m) : Matrix (BitSet q) (Row q) ℚ :=
  Matrix.of fun z i => if allowed a z then sign i.val z else 0

def gram (a : Seed q m) : Mat (Row q) := test q * selected a

def error (a : Seed q m) : Mat (Row q) :=
  (m:ℚ) • gram a - (Fintype.card (BitSet q) : ℚ) • (1 : Mat (Row q))

theorem error_apply (a : Seed q m) (i j : Row q) :
    error a i j = ∑ z, delta a z * (sign i.val z * sign j.val z) := by
  have e : (Fintype.card (BitSet q) : ℚ) * (1 : Mat (Row q)) i j =
      ∑ z, sign i.val z * sign j.val z := by
    rw [sign_ortho,Matrix.one_apply]
    by_cases h : i=j
    · subst j; simp
    · simp [h,show i.val ≠ j.val from fun u => h (Subtype.ext u)]
  rw [error,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
    smul_eq_mul,e,gram,Matrix.mul_apply,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases u : allowed a z <;> simp [test,selected,delta,u,sub_mul]
end
end Sharp.Abel.Moment

/-! # Variance for sums with arbitrary sign weights -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q m : ℕ}
variable [NeZero m]

theorem signed_cross {g : BitSet q → ℚ} (s : ∀ z, g z ^ 2 = 1)
    (z w : BitSet q) :
    ∑ a : Seed q m, (delta a z * g z) * (delta a w * g w) =
      if z = w then ∑ a : Seed q m, (delta a z)^2 else 0 := by
  by_cases h : z=w
  · subst w
    simp only [ite_true,← sq,mul_pow,s,mul_one]
  rw [ite_eq_right h]
  simp only [mul_mul_mul_comm (delta _ z) (g z) _ (g w),← sum_mul,delta_cross h,zero_mul]

theorem variance [Fact (1 < m)] {g : BitSet q → ℚ} (s : ∀ z, g z ^ 2 = 1) :
    ∑ a : Seed q m, (∑ z, delta a z * g z)^2 ≤
      (Fintype.card (BitSet q) : ℚ) * (Fintype.card (Seed q m) * (m:ℚ)) := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs =>
    lhs
    rw [← card_univ]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  rw [sum_comm]
  simp only [signed_cross s,sum_ite_eq',mem_univ,ite_true]
  exact delta_second (m:=m) z
end
end Sharp.Abel.Moment

/-! # Existence of a full-rank set of allowed Walsh columns -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {p q d m : ℕ}
variable [NeZero m] [Fact (1<m)]

theorem gram_average (q m : ℕ) [NeZero m] [Fact (1<m)] :
    ∑ a : Seed q m, weight (error a) ≤
      (Fintype.card (Row q) : ℚ) * (Fintype.card (Row q) *
      (Fintype.card (BitSet q) * (Fintype.card (Seed q m) * (m:ℚ)))) := by
  let d := (Fintype.card (BitSet q) : ℚ) * (Fintype.card (Seed q m) * (m:ℚ))
  have h (i j : Row q) : ∑ a : Seed q m, (error a i j)^2 ≤ d := by
    simp_rw [error_apply]
    exact variance (g:=fun z => sign i.val z * sign j.val z)
      (fun z => by rw [mul_pow,sign_sq,sign_sq,mul_one])
  have p : ∑ a : Seed q m, weight (error a) ≤ ∑ _i : Row q, ∑ _j : Row q, d := by
    unfold weight
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    exact sum_le_sum fun j _ => h i j
  simpa only [sum_const,card_univ,nsmul_eq_mul] using p

theorem gram_exists (hq : 128 ≤ q) (hm : m ≤ 2^(q/4)) :
    ∃ a : Seed q m, IsUnit (gram a) := by
  by_contra! h
  have each (a : Seed q m) :
      (Fintype.card (BitSet q):ℚ)^2 ≤ weight (error a) :=
    le_of_not_gt (fun e => h a (nonsingular e))
  have low := (sum_le_sum (s:=univ) fun i _ => each i).trans (gram_average q m)
  rw [sum_const,card_univ,nsmul_eq_mul] at low
  have cap : (Fintype.card (Row q) : ℚ) * Fintype.card (Row q) * m <
      Fintype.card (BitSet q) := by exact_mod_cast channels hq hm
  have high := mul_lt_mul_of_pos_right cap
    (by positivity : 0 < (Fintype.card (BitSet q):ℚ) * Fintype.card (Seed q m))
  linarith only [low,high]
end
end Sharp.Abel.Moment
