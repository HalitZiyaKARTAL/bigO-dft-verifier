import Submission.Sharp.ClockCut
import Submission.Sharp.ClockProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

set_option autoImplicit false

set_option maxHeartbeats 800000

/-! # Interior gates of a short clock
`moves d p q` permits only raising bits from `d`, once each. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h : ℕ}

def moves (d : Finset X) (p q : Space X h) : Prop :=
  q.2 ⊆ p.2 ∧ p.1.val = q.1.val + (p.2 \ q.2).card ∧ (p.2 \ q.2) ⊆ d

instance (d : Finset X) (p q : Space X h) : Decidable (moves d p q) := by
  unfold moves
  infer_instance

def parity (d t : Finset X) : ℚ := (-1:ℚ)^(d ∩ t).card

def gate (h : ℕ) (d : Finset X) : Mat (Space X h) :=
  Matrix.of fun p q => if moves d p q then parity d q.2 else 0
omit [Fintype X] in
theorem move_comp {d e : Finset X} {p q r : Space X h}
    (a : moves d p r) (b : moves e r q) : moves (d ∪ e) p q := by
  refine ⟨b.1.trans a.1,?_,?_⟩
  · rw [a.2.1,b.2.1,add_assoc,count b.1 a.1]
  intro i hi
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
  by_cases hz : i ∈ r.2
  · exact mem_union_right _ (b.2.2 (mem_sdiff.mpr ⟨hz,hy⟩))
  · exact mem_union_left _ (a.2.2 (mem_sdiff.mpr ⟨hx,hz⟩))
omit [Fintype X] in
theorem move_join {d e : Finset X} {p q : Space X h} (a : moves (d ∪ e) p q) :
    ∃ r, moves d p r ∧ moves e r q := by
  let z := q.2 ∪ (p.2 ∩ e)
  have qz : q.2 ⊆ z := subset_union_left
  have zp : z ⊆ p.2 := union_subset a.1 inter_subset_left
  have t : p.1.val = q.1.val + (z \ q.2).card + (p.2 \ z).card := by
    rw [add_assoc,count qz zp,a.2.1]
  refine ⟨(⟨_,by omega⟩,z),⟨zp,t,?_⟩,qz,rfl,?_⟩
  · intro i hi
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hi
    have hy : i ∉ q.2 := fun u => hz (qz u)
    exact (mem_union.mp (a.2.2 (mem_sdiff.mpr ⟨hx,hy⟩))).resolve_right
      (fun he => hz (mem_union_right _ (mem_inter.mpr ⟨hx,he⟩)))
  intro i hi
  obtain ⟨hz,hy⟩ := mem_sdiff.mp hi
  exact (mem_inter.mp ((mem_union.mp hz).resolve_left hy)).2
omit [Fintype X] in
theorem move_unique {d e : Finset X} {p q r s : Space X h} (dis : Disjoint d e)
    (a : moves d p r) (b : moves e r q) (c : moves d p s) (f : moves e s q) : r = s := by
  have sub (x y : Space X h) (hx : moves d p x) (kx : moves e x q)
      (hy : moves d p y) (ky : moves e y q) : x.2 ⊆ y.2 := by
    intro i hi
    by_contra no
    exact disjoint_left.mp dis (hy.2.2 (mem_sdiff.mpr ⟨hx.1 hi,no⟩))
      (kx.2.2 (mem_sdiff.mpr ⟨hi,fun u => no (ky.1 u)⟩))
  have eq := Subset.antisymm (sub r s a b c f) (sub s r c f a b)
  exact Prod.ext (Fin.ext (by rw [b.2.1,f.2.1,eq])) eq
omit [Fintype X] in
theorem parity_join {d e : Finset X} {q r : Space X h} (dis : Disjoint d e)
    (b : moves e r q) : parity d r.2 * parity e q.2 = parity (d ∪ e) q.2 := by
  have eq : d ∩ r.2 = d ∩ q.2 := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl b.1)
    intro i hi
    obtain ⟨hd,hz⟩ := mem_inter.mp hi
    refine mem_inter.mpr ⟨hd,?_⟩
    by_contra no
    exact disjoint_left.mp dis hd (b.2.2 (mem_sdiff.mpr ⟨hz,no⟩))
  have D : Disjoint (d ∩ q.2) (e ∩ q.2) :=
    dis.mono inter_subset_left inter_subset_left
  rw [parity,parity,parity,eq,union_inter_distrib_right,card_union_of_disjoint D,pow_add]

theorem gate_join {d e : Finset X} (dis : Disjoint d e) (h : ℕ) :
    gate h d * gate h e = gate h (d ∪ e) := by
  ext p q
  simp only [Matrix.mul_apply,gate,Matrix.of_apply]
  by_cases a : moves (d ∪ e) p q
  · obtain ⟨r,b,c⟩ := move_join a
    rw [ite_eq_left a,sum_eq_single_of_mem r (mem_univ _)]
    · rw [ite_eq_left b,ite_eq_left c,parity_join dis c]
    intro u _ ne
    by_cases t : moves d p u
    · have bad : ¬ moves e u q := fun z => ne (move_unique dis t z b c)
      rw [ite_eq_right bad,mul_zero]
    · rw [ite_eq_right t,zero_mul]
  rw [ite_eq_right a]
  refine sum_eq_zero fun u _ => ?_
  by_cases t : moves d p u
  · rw [ite_eq_right (fun v => a (move_comp t v)),mul_zero]
  · rw [ite_eq_right t,zero_mul]

theorem gate_comm {d e : Finset X} (dis : Disjoint d e) (h : ℕ) :
    gate h d * gate h e = gate h e * gate h d := by
  rw [gate_join dis,gate_join dis.symm,union_comm]
end
end Sharp.Clock

/-! # The inverse of an interior gate is itself -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m k : ℕ}

omit [Fintype X] in
theorem parity_square (d x : Finset X) : parity d x * parity d x = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]
omit [Fintype X] in
theorem parity_cancel {d x y : Finset X} (a : y ⊆ x) (b : (x \ y) ⊆ d) :
    parity d x * parity d y = (-1:ℚ)^(x \ y).card := by
  have eq : d ∩ x = (x \ y) ∪ (d ∩ y) := by
    ext i
    simp only [mem_inter,mem_union,mem_sdiff]
    constructor
    · exact fun h => if m : i ∈ y then .inr ⟨h.1,m⟩ else .inl ⟨h.2,m⟩
    · exact Or.rec (fun h => ⟨b (mem_sdiff.mpr h),h.1⟩) (fun h => ⟨h.1,a h.2⟩)
  have dis : Disjoint (x \ y) (d ∩ y) := disjoint_left.mpr
    (fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)
  rw [parity,eq,card_union_of_disjoint dis,pow_add,mul_assoc,
    show (-1:ℚ)^(d ∩ y).card * parity d y = 1 from parity_square d y,mul_one]
omit [Fintype X] in
theorem same_term {d : Finset X} (p q r : Space X h) (a : (p.2 \ q.2) ⊆ d) :
    gate h d p r * gate h d r q = openClock X h p r * undo X h r q := by
  simp only [gate,moves,Matrix.of_apply,openClock,rise,undo,id_eq]
  by_cases sub : q.2 ⊆ r.2
  · by_cases sup : r.2 ⊆ p.2
    · have L := (sdiff_subset_sdiff Subset.rfl sub).trans a
      have R := (sdiff_subset_sdiff sup Subset.rfl).trans a
      simp only [L,R,sub,sup,and_true,true_and]
      split_ifs <;> simp [parity_cancel sub R]
    · simp [sup]
  · simp [sub]

theorem gate_square (h : ℕ) (d : Finset X) : gate h d * gate h d = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases a : (p.2 \ q.2) ⊆ d
  · rw [← cancel X h,Matrix.mul_apply]
    exact sum_congr rfl fun r _ => same_term p q r a
  have ne : p ≠ q := by rintro rfl; simp at a
  rw [Matrix.one_apply_ne ne]
  refine sum_eq_zero fun r _ => ?_
  by_cases b : moves d p r
  · have no : ¬ moves d r q := by
      intro c
      exact a (by simpa using (move_comp b c).2.2)
    simp [gate,no]
  · simp [gate,b]

theorem gate_empty (h : ℕ) : gate h (∅ : Finset X) = 1 := by
  ext p q
  simp only [gate,moves,Matrix.of_apply,Matrix.one_apply]
  by_cases e : p = q
  · subst q
    simp [parity]
  rw [ite_eq_right e]
  exact ite_eq_right fun a => e (Prod.ext (Fin.ext (by rw [a.2.1,
      subset_empty.mp a.2.2,card_empty,add_zero]))
    (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (subset_empty.mp a.2.2)) a.1))

def signAll (X : Type) [Fintype X] [DecidableEq X] (h : ℕ) : Mat (Space X h) :=
  Matrix.diagonal fun q => parity univ q.2

theorem gate_all (X : Type) [Fintype X] [DecidableEq X] (h : ℕ) :
    gate h (univ : Finset X) * signAll X h = openClock X h := by
  ext p q
  rw [signAll,Matrix.mul_diagonal]
  simp only [gate,Matrix.of_apply,moves,subset_univ,and_true,openClock,rise,id_eq]
  split <;> simp [parity_square]
end
end Sharp.Clock

/-! # Bounding the support of a gated word
Weight each changed coordinate by 1/k. The same bound applies to rows
and columns because either endpoint and the change set determine the other. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h k : ℕ}
variable {C l : ℕ}

def smallSets (d : Finset X) (h : ℕ) := d.powerset.filter fun t => t.card ≤ h
omit [Fintype X] [DecidableEq X] in
theorem weighted (d : Finset X) (h : ℕ) (hk : 1 ≤ k) :
    ((smallSets d h).card : ℝ) * ((k:ℝ)⁻¹)^h ≤ (1 + (k:ℝ)⁻¹)^d.card := by
  have hi : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have e := prod_one_add (f:=fun _ => (k:ℝ)⁻¹) d
  simp only [prod_const] at e
  rw [e,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro t ht
  exact pow_le_pow_of_le_one (by positivity) hi (mem_filter.mp ht).2
omit [Fintype X] [DecidableEq X] in
theorem small_bound {d : Finset X} (hk : 1 ≤ k) (hd : d.card ≤ C*h*k) :
    (smallSets d h).card ≤ 4^(C*h) * k^h := by
  have b : (1 + (k:ℝ)⁻¹)^d.card ≤ 4^(C*h) := by
    apply (pow_le_pow_right₀ (by simp) hd).trans
    rw [Nat.mul_comm (C*h) k,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_three.le.trans (by norm_num))) _
  have p := (weighted d h hk).trans b
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at p
  exact_mod_cast p
omit [Fintype X] [DecidableEq X] in
theorem small_pow {d : Finset X} (hk : 1 ≤ k) (hd : d.card ≤ C*h*k) (hl : k ≤ 2^l) :
    (smallSets d h).card ≤ 2^((2*C+l)*h) := by
  apply (small_bound hk hd).trans
  rw [add_mul,pow_add,mul_assoc, pow_mul 2 2 (C*h), pow_mul 2 l h]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hl _)
omit [Fintype X] in
theorem move_small {d : Finset X} {p q : Space X h} (a : moves d p q) :
    (p.2 \ q.2) ∈ smallSets d h :=
  mem_filter.mpr ⟨mem_powerset.mpr a.2.2,by have := a.2.1; omega⟩

theorem supported {d : Finset X} {A : Mat (Space X h)}
    (s : ∀ p q, A p q ≠ 0 → moves d p q) : supportBound A (smallSets d h).card := by
  constructor
  · intro p
    refine card_le_card_of_injOn (fun q => p.2 \ q.2)
      (fun q hq => move_small (s p q (mem_filter.mp hq).2)) ?_
    intro q hq r hr eq
    dsimp only at eq
    have a := s p q (mem_filter.mp hq).2
    have b := s p r (mem_filter.mp hr).2
    have fst := a.2.1
    rw [eq,b.2.1] at fst
    exact Prod.ext (Fin.ext (by omega)) (by rw [← Finset.sdiff_sdiff_eq_self a.1,eq,
      Finset.sdiff_sdiff_eq_self b.1])
  intro q
  refine card_le_card_of_injOn (fun p => p.2 \ q.2)
    (fun p hp => move_small (s p q (mem_filter.mp hp).2)) ?_
  intro p hp r hr eq
  dsimp only at eq
  have a := s p q (mem_filter.mp hp).2
  have b := s r q (mem_filter.mp hr).2
  exact Prod.ext (Fin.ext (by rw [a.2.1,b.2.1,eq])) (by rw [← union_sdiff_of_subset a.1,
    eq,union_sdiff_of_subset b.1])
end
end Sharp.Clock
