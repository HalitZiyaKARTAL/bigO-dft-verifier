import Submission.Sharp.ActionExist
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Permutations on cyclic prefix registers -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p : ℕ} {G : Type} [Group G] [DecidableEq G]

abbrev Tape (k p : ℕ) := Fin p → ZMod k

abbrev prepend {X : Type} (x : X) (y : Fin p → X) : Fin (p+1) → X :=
  Fin.cons (α:=fun _ => X) x y

theorem split {X : Type} (y : Fin (p+1) → X) : ∃ x u, y = prepend x (u : Fin p → X) :=
  ⟨y 0,Fin.tail y,(Fin.cons_self_tail y).symm⟩

def factor (g : G) (x : ZMod k) : G := if x.val % 2 = 0 then 1 else g

def twisted (g : G) (x : ZMod k) (s : G) := (factor g x)⁻¹ * s * factor g x

def visit : {p : ℕ} → (Fin p → G) → Tape k p → G
  | 0, _, _ => 1
  | _+1, a, y => factor (a 0) (y 0) * visit (Fin.tail a) (Fin.tail y)

def miss : {p : ℕ} → (Fin p → G) → G → Tape k p → Prop
  | 0, _, _, _ => True
  | _+1, a, s, y =>
    s ≠ a 0 ∧ miss (Fin.tail a) (twisted (a 0) (y 0) s) (Fin.tail y)

def move (b : ZMod k) : {p : ℕ} → (Fin p → G) → G → Tape k p → Tape k p
  | 0, _, _, y => y
  | _+1, a, s, y =>
    if s = a 0 then prepend (y 0+b) (Fin.tail y)
    else prepend (y 0) (move b (Fin.tail a) (twisted (a 0) (y 0) s) (Fin.tail y))
omit [DecidableEq G] in
@[simp] theorem visit_cons (g : G) (a : Fin p → G) (x : ZMod k) (y : Tape k p) :
    visit (prepend g a) (prepend x y) = factor g x * visit a y := by
  simp [visit,prepend]
omit [DecidableEq G] in
@[simp] theorem miss_cons (g : G) (a : Fin p → G) (s : G) (x : ZMod k) (y : Tape k p) :
    miss (prepend g a) s (prepend x y) ↔ s ≠ g ∧ miss a (twisted g x s) y := by
  simp [miss,prepend]

theorem move_cons (b : ZMod k) (g : G) (a : Fin p → G) (s : G)
    (x : ZMod k) (y : Tape k p) :
    move b (prepend g a) s (prepend x y) =
      if s = g then prepend (x+b) y else prepend x (move b a (twisted g x s) y) := by
  simp [move,prepend]

theorem undo (b c : ZMod k) (bc : b+c=0) (a : Fin p → G) (s : G) (y : Tape k p) :
    move c a s (move b a s y) = y := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    obtain ⟨g,a,rfl⟩ := split a
    obtain ⟨x,y,rfl⟩ := split y
    by_cases e : s=g <;>
      simp only [move_cons,ite_true,e,ite_false,ih,add_assoc,bc,add_zero]

def shift (k : ℕ) (a : Fin p → G) (s : G) : Equiv.Perm (Tape k p) :=
  ⟨move 1 a s,move (-1) a s,undo _ _ (add_neg_cancel 1) a s,
    undo _ _ (neg_add_cancel 1) a s⟩

theorem shift_apply (a : Fin p → G) (s : G) (y : Tape k p) :
    shift k a s y = move 1 a s y := rfl
end Lift
end
end Sharp

/-! # Exact commutation and readout for a single prefix shift -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p : ℕ} {G : Type} [Group G] [DecidableEq G]

omit [DecidableEq G] in
theorem twisted_fixed {s g : G} (comm : Commute s g) (x : ZMod k) :
    twisted g x s = s := by
  unfold twisted factor
  split
  · simp
  · rw [mul_assoc,comm.eq,inv_mul_cancel_left]
omit [DecidableEq G] in
theorem twisted_mul (s t g : G) (x : ZMod k) :
    twisted g x s * twisted g x t = twisted g x (s*t) := by
  simp [twisted,mul_assoc]
omit [DecidableEq G] in
theorem twisted_commute {s t : G} (comm : Commute s t) (g : G) (x : ZMod k) :
    Commute (twisted g x s) (twisted g x t) := by
  show _ * _ = _ * _
  rw [twisted_mul,twisted_mul,comm.eq]

theorem moves_commute {s t : G} (comm : Commute s t) (a : Fin p → G)
    (b c : ZMod k) (z : Tape k p) :
    move b a s (move c a t z) = move c a t (move b a s z) := by
  induction p generalizing s t with
  | zero => rfl
  | succ p ih =>
    obtain ⟨g,a,rfl⟩ := split a
    obtain ⟨x,y,rfl⟩ := split z
    by_cases es : s=g
    · subst s
      by_cases et : t=g
      · subst t
        simp only [move_cons,ite_true,add_right_comm]
      · simp only [move_cons,et,ite_false,ite_true,twisted_fixed comm.symm]
    · by_cases et : t=g
      · subst t
        simp only [move_cons,es,ite_false,ite_true,twisted_fixed comm]
      · simp only [move_cons,es,et,ite_false]
        rw [ih (twisted_commute comm g x)]

theorem commute {s t : G} (comm : Commute s t) (a : Fin p → G) :
    Commute (shift k a s) (shift k a t) :=
  Equiv.ext (moves_commute comm a 1 1)

theorem toggle [NeZero k] (hk : 2 ∣ k) (x : ZMod k) :
    (x+1).val % 2 = 0 ↔ x.val % 2 ≠ 0 := by
  have big : k > 1 := by
    have h : k ≠ 0 := NeZero.ne k
    omega
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big,Nat.mod_mod_of_dvd _ hk]
  omega
omit [DecidableEq G] in
theorem factor_step [NeZero k] (hk : 2 ∣ k) {s : G} (hs : s*s=1) (x : ZMod k) :
    factor s (x+1) = s * factor s x := by
  by_cases v : x.val % 2 = 0 <;> simp [factor,toggle hk,v,hs]

theorem hit [NeZero k] (hk : 2 ∣ k) {s : G} (hs : s*s=1) (a : Fin p → G)
    (z : Tape k p) (h : ¬miss a s z) : visit a (shift k a s z) = s * visit a z := by
  rw [shift_apply]
  induction p generalizing s with
  | zero => exact False.elim (h trivial)
  | succ p ih =>
    obtain ⟨g,a,rfl⟩ := split a
    obtain ⟨x,y,rfl⟩ := split z
    rw [move_cons]
    by_cases e : s=g
    · subst g
      rw [ite_eq_left rfl,visit_cons,visit_cons,factor_step hk hs,mul_assoc]
    · have bad : ¬miss a (twisted g x s) y := fun p => h (miss_cons .. |>.mpr ⟨e,p⟩)
      have inv : twisted g x s * twisted g x s = 1 := by
        rw [twisted_mul,hs]
        simp [twisted]
      rw [ite_eq_right e,visit_cons,visit_cons,ih inv _ _ bad]
      simp [twisted,← mul_assoc]
end Lift
end
end Sharp

/-! # Greedy prefix selection

At each step prepend the element whose test fails at the largest
number of positions. Conjugating all the other possible tests simply
permutes them, so this greedy choice decreases total failure count.
-/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p n : ℕ} {G : Type} [Group G]
open scoped Classical
variable [Fintype G] [NeZero k]

def losses (k : ℕ) [NeZero k] (a : Fin p → G) (s : G) :=
  ∑ y : Tape k p, if miss a s y then 1 else 0

def total (k : ℕ) [NeZero k] (a : Fin p → G) := ∑ s, losses k a s
omit [Fintype G] in
theorem losses_cons (g : G) (a : Fin p → G) (s : G) :
    losses k (prepend g a) s =
      ∑ x : ZMod k, if s = g then 0 else losses k a (twisted g x s) := by
  unfold losses
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p+1) => ZMod k)),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y : Tape k p, if miss (prepend g a) s (prepend x y) then 1 else 0) = _
  by_cases e : s=g <;> simp [e]

theorem total_step (g : G) (a : Fin p → G) (x : ZMod k) :
    (∑ s, if s = g then 0 else losses k a (twisted g x s)) + losses k a g = total k a := by
  let E := (Equiv.mulLeft (factor g x)⁻¹).trans (Equiv.mulRight (factor g x))
  have v : (∑ s : G, if s = g then losses k a g else 0) = losses k a g := by simp
  have n : ∑ s : G, ((if s = g then 0 else losses k a (twisted g x s)) +
      if s = g then losses k a g else 0) = total k a := by
    refine Fintype.sum_equiv E _ (losses k a) ?_
    intro s
    change _ = losses k a (twisted g x s)
    by_cases u : s=g
    · simp [u,twisted_fixed (Commute.refl g)]
    · simp [u]
  rwa [sum_add_distrib,v] at n

theorem total_cons (g : G) (a : Fin p → G) :
    total k (prepend g a) + k * losses k a g = k * total k a := by
  change (∑ s, losses k (prepend g a) s) + _ = _
  simp_rw [losses_cons]
  rw [sum_comm]
  have h := sum_congr (s₁:=univ) rfl (fun x _ => total_step g a (x : ZMod k))
  rw [sum_add_distrib,sum_const,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul] at h
  exact h

theorem greedy (a : Fin p → G) :
    ∃ g, Fintype.card G * total k (prepend g a) + k * total k a ≤
      Fintype.card G * k * total k a := by
  obtain ⟨g,_,max⟩ := exists_max_image univ (losses k a) univ_nonempty
  have b : total k a ≤ Fintype.card G * losses k a g := by
    simpa [total,card_univ,smul_eq_mul] using sum_le_card_nsmul _ _ _ max
  refine ⟨g,?_⟩
  conv_rhs => rw [mul_assoc,← total_cons g,mul_add]
  have h := Nat.mul_le_mul_left k b
  rw [mul_left_comm] at h
  exact Nat.add_le_add_left h _
end Lift
end
end Sharp

/-! # Prefix length and total miss budget -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p n d : ℕ} {G : Type} [Group G]
open scoped Classical
variable [Fintype G] [NeZero k]

theorem tape_size (k p : ℕ) [NeZero k] : Fintype.card (Tape k p) = k^p := by
  simp [Tape,ZMod.card]

private theorem increase {m x y : ℕ} (hm : 0 < m) (a : m*x + y ≤ m*y) (p : ℕ) :
    (p+1+m)*x ≤ (p+m)*y := by
  have b : x ≤ y := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans a) hm
  nlinarith [Nat.mul_le_mul_left p b]

theorem prefix_exists (G : Type) [Group G] [Fintype G] (k p : ℕ) [NeZero k] :
    ∃ a : Fin p → G, (p+Fintype.card G) * total k a ≤ Fintype.card G ^ 2 * k^p := by
  induction p with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    simp [total,losses,miss,pow_two]
  | succ p ih =>
    obtain ⟨a,u⟩ := ih
    obtain ⟨g,h⟩ := greedy (k:=k) a
    rw [mul_assoc] at h
    refine ⟨prepend g a,(increase Fintype.card_pos h p).trans ?_⟩
    rw [mul_comm k (total k a),← mul_assoc,pow_succ k,← mul_assoc]
    exact Nat.mul_le_mul_right _ u

def width (G : Type) [Fintype G] (n d : ℕ) := Fintype.card G^2 * (2*d*n)

theorem choose (G : Type) [Group G] [Fintype G] (k n d : ℕ) [NeZero k] :
    ∃ a : Fin (width G n d) → G, 2*d*n * total k a ≤ Fintype.card (Tape k (width G n d)) := by
  obtain ⟨a,le⟩ := prefix_exists G k (width G n d)
  refine ⟨a,?_⟩
  rw [tape_size]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α:=G)) 2)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans le
end Lift
end
end Sharp

/-! # Counting bad positions through compositions and inverses -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p d : ℕ} {G : Type} [Group G] [DecidableEq G]
variable [NeZero k]

def fault (a : Fin p → G) (v : G) (P : Equiv.Perm (Tape k p)) :=
  ∑ y : Tape k p, if visit a (P y) ≠ v * visit a y then 1 else 0

theorem fault_mul (a : Fin p → G) (s t : G) (P Q : Equiv.Perm (Tape k p)) :
    fault a (s*t) (P*Q) ≤ fault a s P + fault a t Q := by
  unfold fault
  conv_rhs =>
    lhs
    rw [← Equiv.sum_comp Q]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : visit a (P (Q y)) = s * visit a (Q y)
  · by_cases g : visit a (Q y) = t * visit a y
    · simp [h,g,mul_assoc]
    · simp only [g,ite_true,ne_eq,not_false_eq_true]
      split <;> omega
  · simp only [h,ite_true,ne_eq,not_false_eq_true]
    split <;> omega

theorem fault_inv (a : Fin p → G) {s : G} (hs : s*s=1) (P : Equiv.Perm (Tape k p)) :
    fault a s P⁻¹ ≤ fault a s P := by
  unfold fault
  conv_lhs => rw [← Equiv.sum_comp P]
  apply sum_le_sum
  intro y _
  by_cases h : visit a (P y) = s * visit a y
  · change (if visit a (P.symm (P y)) ≠ s * visit a (P y) then 1 else 0) ≤ _
    simp [h,← mul_assoc,hs]
  · rw [ite_eq_left h]
    split <;> omega
variable [Fintype G]

theorem fault_one (hk : 2 ∣ k) (a : Fin p → G) {s : G} (hs : s*s=1) :
    fault a s (shift k a s) ≤ total k a := by
  have u : fault a s (shift k a s) ≤ losses k a s := by
    classical
    apply sum_le_sum
    intro y _
    by_cases e : miss a s y
    · rw [ite_eq_left e]
      split <;> omega
    · simp [hit hk hs _ _ e,e]
  exact u.trans (single_le_sum (f:=losses k a) (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem fault_list (a : Fin p → G) (s : Fin d → G)
    (P : Fin d → Equiv.Perm (Tape k p)) (ok : ∀ i, fault a (s i) (P i) ≤ total k a)
    (L : List (Fin d)) : fault a (L.map s).prod (L.map P).prod ≤ L.length * total k a := by
  induction L with
  | nil => simp [fault]
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,
      add_mul,one_mul,add_comm]
    exact (fault_mul ..).trans (Nat.add_le_add (ok i) ih)

theorem fault_via (a : Fin p → G) (s : Fin d → G)
    (P : Fin d → Equiv.Perm (Tape k p)) (ok : ∀ i, fault a (s i) (P i) ≤ total k a)
    (w : Cube d) : fault a (via s w) (via P w) ≤ d * total k a :=
  (fault_list _ _ _ ok _).trans (Nat.mul_le_mul_right _ (letters_length w))
end Lift
end
end Sharp

/-! # Lifting the selected words of a permutation action -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p n d C : ℕ} {G : Type} [Group G] [DecidableEq G]
variable (A : Action n d C G) (a : Fin p → G)

def program (k : ℕ) (j : Fin n) : Equiv.Perm (Tape k p) :=
  via (fun i => (shift k a (A.b i))⁻¹) (A.x j) *
  via (fun i => shift k a (A.a i)) (A.x j)

def observe (y : Tape k p) := A.readout (visit a y)
variable [NeZero k]

def errors (k : ℕ) [NeZero k] (j : Fin n) : Finset (Tape k p) :=
  univ.filter fun y => observe A a (program A a k j y) ≠ observe A a y + bit j

theorem error_le (j : Fin n) :
    (errors A a k j).card ≤ fault a (via A.b (A.x j) * via A.a (A.x j)) (program A a k j) := by
  rw [errors,card_filter,fault]
  apply sum_le_sum
  intro y _
  split
  next h =>
    have ne : visit a (program A a k j y) ≠ via A.b (A.x j) * via A.a (A.x j) * visit a y := by
      intro eq
      exact h (by rw [observe,eq,A.read]; rfl)
    rw [ite_eq_left ne]
  · exact Nat.zero_le _
variable [Fintype G]

theorem error_bound (hk : 2 ∣ k) (j : Fin n) :
    (errors A a k j).card ≤ 2*d*total k a := by
  have b (i : Fin d) : fault a (A.b i) (shift k a (A.b i))⁻¹ ≤ total k a :=
    (fault_inv a (A.bb i) _).trans (fault_one hk a (A.bb i))
  have c (i : Fin d) : fault a (A.a i) (shift k a (A.a i)) ≤ total k a :=
    fault_one hk a (A.aa i)
  rw [two_mul,add_mul]
  exact (error_le A a j).trans ((fault_mul ..).trans (Nat.add_le_add
    (fault_via _ _ _ b _) (fault_via _ _ _ c _)))

theorem pick_program (k : ℕ) [NeZero k] (hk : 2 ∣ k) :
    ∃ (a : Fin (width G n d) → G) (u : ℕ),
      n*u ≤ Fintype.card (Tape k (width G n d)) ∧
      ∀ j, (errors A a k j).card ≤ u := by
  obtain ⟨a,le⟩ := choose G k n d
  exact ⟨a,2*d*total k a,by rwa [← mul_assoc,mul_comm n],error_bound A a hk⟩
end Lift
end
end Sharp
