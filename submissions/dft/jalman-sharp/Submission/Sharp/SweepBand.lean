import Submission.Sharp.SweepPowers
import Mathlib.Data.Finset.NoncommProd

set_option autoImplicit false

set_option maxHeartbeats 900000
set_option maxRecDepth 5500

/-! # The central rows of a product of three Boolean transforms -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h j : ℕ}

def below (n h : ℕ) : Mat (Low n h) := Matrix.of fun p q => if q.val ⊆ p.val then 1 else 0
def inverseBelow (n h : ℕ) : Mat (Low n h) := Matrix.of fun p q =>
  if q.val ⊆ p.val then (-1:ℚ)^(p.val \ q.val).card else 0
def signs (n h : ℕ) : Mat (Low n h) := Matrix.diagonal fun p => (-1:ℚ)^p.val.card

theorem below_series (n h : ℕ) :
    below n h = poly (up n h) h (fun j => (j.factorial:ℚ)⁻¹) := by
  ext p q
  rw [below,Matrix.of_apply,poly_entry]
  have lt : p.val.card-q.val.card ≤ h := le_trans (Nat.sub_le _ _) p.property
  simp only [lt,and_true]
  split
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  · rfl

theorem inverse_series (n h : ℕ) :
    inverseBelow n h = poly (up n h) h (fun j => (-1:ℚ)^j * (j.factorial:ℚ)⁻¹) := by
  ext p q
  rw [inverseBelow,Matrix.of_apply,poly_entry]
  have lt : p.val.card-q.val.card ≤ h := le_trans (Nat.sub_le _ _) p.property
  by_cases e : q.val ⊆ p.val
  · rw [ite_eq_left e,ite_eq_left ⟨e,lt⟩,card_sdiff_of_subset e,mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),mul_one]
  · rw [ite_eq_right e,ite_eq_right (fun z => e z.1)]

theorem low_sum (f : Cube n → ℚ) (zero : ∀ p, h < p.card → f p = 0) :
    (∑ p : Low n h, f p.val) = ∑ p : Cube n, f p := by
  let a := (univ : Finset (Cube n)).filter (fun p => p.card ≤ h)
  have e : ∑ p ∈ a, f p = ∑ p : Low n h, f p.val :=
    sum_subtype a (fun i => by simp [a]) f
  rw [← e]
  refine sum_subset (filter_subset _ _) ?_
  intro p _ no
  exact zero p (by simpa [a] using no)

theorem alternating (p : Cube n) :
    ∑ t ∈ p.powerset, (-1:ℚ)^t.card = if p.card = 0 then 1 else 0 := by
  rw [← cutSum_full p p.card le_rfl,cutSum]
  exact sum_congr rfl fun t ht => (ite_eq_left (card_le_card (mem_powerset.mp ht))).symm

theorem invert_below (n h : ℕ) : below n h * inverseBelow n h = 1 := by
  ext p q
  rw [Matrix.mul_apply,Matrix.one_apply]
  let f : Cube n → ℚ := fun z =>
    if q.val ⊆ z ∧ z ⊆ p.val then (-1:ℚ)^(z \ q.val).card else 0
  have e : ∀ z : Low n h, below n h p z * inverseBelow n h z q = f z.val := by
    intro z
    simp only [below,inverseBelow,Matrix.of_apply,f]
    split_ifs <;> first | rfl | simp_all
  have zero (z : Cube n) (lt : h < z.card) : f z = 0 :=
    ite_eq_right fun a => lt.not_ge ((card_le_card a.2).trans p.property)
  simp_rw [e]
  rw [low_sum f zero]
  by_cases s : q.val ⊆ p.val
  · unfold f
    rw [← sum_filter,interval_sum s (fun u => (-1:ℚ)^u.card),alternating]
    have iff : (p.val \ q.val).card = 0 ↔ p=q :=
      ⟨fun h => Subtype.ext (Subset.antisymm
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) s),by rintro rfl; simp⟩
    simp only [iff]
  · rw [ite_eq_right (by rintro rfl; exact s Subset.rfl)]
    exact sum_eq_zero fun z _ => ite_eq_right (fun u => s (u.1.trans u.2))

theorem complement_row (p r : Low n h) (ok : p.valᶜ.card ≤ h) :
    (below n h * signs n h * (below n h)ᵀ) p r = below n h ⟨p.valᶜ,ok⟩ r := by
  let f : Cube n → ℚ := fun z => if z ⊆ p.val ∩ r.val then (-1:ℚ)^z.card else 0
  have e (z : Low n h) : (below n h * signs n h) p z * (below n h)ᵀ z r = f z.val := by
    rw [signs,Matrix.mul_diagonal,Matrix.transpose_apply]
    simp only [below,Matrix.of_apply,f,subset_inter_iff]
    split_ifs <;> first | rfl | simp_all
  have zero (z : Cube n) (lt : h < z.card) : f z = 0 :=
    ite_eq_right fun a => lt.not_ge
      ((card_le_card (a.trans inter_subset_left)).trans p.property)
  have fp : (univ.filter fun z => z ⊆ p.val ∩ r.val) = (p.val ∩ r.val).powerset := by
    ext z
    simp
  rw [Matrix.mul_apply]
  simp_rw [e]
  rw [low_sum f zero]
  unfold f
  rw [← sum_filter,fp,alternating,below,Matrix.of_apply]
  have iff : (p.val ∩ r.val).card = 0 ↔ r.val ⊆ p.valᶜ := by
    rw [card_eq_zero,← disjoint_iff_inter_eq_empty]
    constructor
    · exact fun a _ b => mem_compl.mpr (fun c => disjoint_left.mp a c b)
    · exact fun a => disjoint_left.mpr (fun _ b c => (mem_compl.mp (a c)) b)
  simp only [iff]

theorem middle (p q : Low n h) (ok : p.valᶜ.card ≤ h) :
    (below n h * signs n h * (below n h)ᵀ * inverseBelow n h) p q =
      if p.valᶜ = q.val then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [complement_row p _ ok]
  rw [← Matrix.mul_apply,invert_below,Matrix.one_apply]
  simp [Subtype.ext_iff]
end
end Sharp.Schedule.Sweep

/-! # A word on each control label
Conjugation by these words decorates insertions and deletions with their
commuting involutions. -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def tag (V : Fin n → Mat X) (p : Cube n) : Mat X := word V p.toList
include comm in
theorem tag_list (w : List (Fin n)) (nd : w.Nodup) :
    tag V w.toFinset = word V w := by
  have h (t : List (Fin n)) (d : t.Nodup) : word V t =
      t.toFinset.noncommProd V (fun i _ j _ _ => comm i j) :=
    (noncommProd_toFinset t V _ d).symm
  rw [tag,h _ (nodup_toList _),h _ nd]
  simp only [toList_toFinset]
include comm in
theorem tag_comm (p : Cube n) (i : Fin n) : V i * tag V p = tag V p * V i := by
  unfold tag word
  rw [← noncommProd_toFinset _ V (fun i _ j _ _ => comm i j) (nodup_toList _)]
  exact (noncommProd_commute _ _ _ _ (fun j _ => comm i j)).eq
include comm in
theorem tag_insert (p : Cube n) (i : Fin n) (no : i ∉ p) :
    tag V (insert i p) = V i * tag V p := by
  have e := tag_list comm (i::p.toList) (List.nodup_cons.mpr
    ⟨by simpa using no,nodup_toList _⟩)
  simpa [word,tag] using e
include sq comm in
theorem tag_square (p : Cube n) : tag V p * tag V p = 1 := by
  induction p using Finset.induction_on with
  | empty => simp [tag,word]
  | @insert i p no ih =>
    rw [tag_insert comm p i no,Matrix.mul_assoc,← Matrix.mul_assoc (tag V p),
      ← tag_comm comm p i,Matrix.mul_assoc _ (tag V p),ih,Matrix.mul_one,sq]
include comm in
theorem tag_union {p q : Cube n} (dis : Disjoint p q) :
    tag V (p ∪ q) = tag V p * tag V q := by
  induction p using Finset.induction_on with
  | empty => simp [tag,word]
  | @insert i p no ih =>
    obtain ⟨a,b⟩ := disjoint_insert_left.mp dis
    rw [insert_union,tag_insert comm _ _ (by simp [a,no]),ih b,
      tag_insert comm _ _ no,Matrix.mul_assoc]
include comm in
theorem tag_compl (p : Cube n) :
    tag V p * tag V pᶜ = word V (List.finRange n) := by
  have u : (List.finRange n).toFinset = univ := by
    ext i
    simp
  rw [← tag_union comm (show Disjoint p pᶜ from disjoint_compl_right),
    union_compl,← u,tag_list comm _ (List.nodup_finRange n)]
include sq comm in
theorem tag_drop {p : Low n h} {i : Fin n} (hi : i ∈ p.val) :
    tag V p.val * tag V (drop p i).val = V i ∧
    tag V (drop p i).val * tag V p.val = V i := by
  have e : tag V p.val = V i * tag V (drop p i).val := by
    simpa [drop,insert_erase hi] using tag_insert comm (p.val.erase i) i (notMem_erase _ _)
  rw [e,Matrix.mul_assoc,tag_square sq comm,Matrix.mul_one,← Matrix.mul_assoc,
    ← tag_comm comm,Matrix.mul_assoc,tag_square sq comm,Matrix.mul_one]
  exact ⟨rfl,rfl⟩

def twist (V : Fin n → Mat X) (A : Mat (Low n h)) : Mat (Low n h × X) :=
  Matrix.of fun p q => A p.1 q.1 * (tag V p.1.val * tag V q.1.val) p.2 q.2

theorem twist_block (V : Fin n → Mat X) (A : Mat (Low n h)) (p q : Low n h) :
    block (twist V A) p q = A p q • (tag V p.val * tag V q.val) := rfl
include sq comm in
theorem twist_one : twist V (1 : Mat (Low n h)) = 1 := by
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases e : p=q
  · subst q
    simp [twist,tag_square sq comm,Matrix.one_apply]
  · simp [twist,e,Matrix.one_apply]

theorem twist_add (V : Fin n → Mat X) (A B : Mat (Low n h)) :
    twist V (A+B) = twist V A + twist V B := by
  ext
  simp [twist,add_mul]
include sq comm in
theorem twist_mul (A B : Mat (Low n h)) :
    twist V (A*B) = twist V A * twist V B := by
  have e (p q : Low n h) :
      block (twist V (A*B)) p q = block (twist V A * twist V B) p q := by
    rw [twist_block,block_mul,Matrix.mul_apply,sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [twist_block,twist_block,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc (tag V j.val),tag_square sq comm,Matrix.one_mul]
  ext ⟨p,x⟩ ⟨q,y⟩
  exact congrArg (fun N : Mat X => N x y) (e p q)
include sq comm in
theorem twist_pow (A : Mat (Low n h)) (k : ℕ) : twist V (A^k) = twist V A ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,twist_one sq comm]
  | succ k ih => rw [pow_succ,pow_succ,twist_mul sq comm,ih]
include sq comm in
theorem twist_poly (A : Mat (Low n h)) (d : ℕ) (c : ℕ → ℚ) :
    twist V (poly A d c) = poly (twist V A) d c := by
  unfold poly
  simp_rw [← twist_pow sq comm]
  ext p q
  simp [twist,Matrix.sum_apply,sum_mul,mul_assoc]
end
end Sharp.Schedule.Sweep

/-! # Padding a low-weight calculation by zero wires -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h k j : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}

variable {a : ℕ}

def conn (n h a : ℕ) (X : Type) [DecidableEq X] : Matrix (Low n h × X) (Low n a × X) ℚ :=
  Matrix.of fun p r => if p.1.val = r.1.val ∧ p.2 = r.2 then 1 else 0

theorem conn_row {Y : Type} (B : Matrix (Low n a × X) Y ℚ)
    (p : Low n h) (x : X) (y : Y) :
    (conn n h a X * B) (p,x) y =
      if hp : p.val.card ≤ a then B (⟨p.val,hp⟩,x) y else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : p.val.card ≤ a
  · rw [dite_eq_left e,sum_eq_single_of_mem (⟨p.val,e⟩,x) (mem_univ _)]
    · simp [conn]
    intro j _ ne
    have no : ¬ (p.val = j.1.val ∧ x = j.2) :=
      fun k => ne (Prod.ext (Subtype.ext k.1.symm) k.2.symm)
    rw [conn,Matrix.of_apply,ite_eq_right no,zero_mul]
  rw [dite_eq_right e]
  refine sum_eq_zero fun j _ => ?_
  have no : ¬ (p.val = j.1.val ∧ x = j.2) := fun k => e (k.1.symm ▸ j.1.property)
  rw [conn,Matrix.of_apply,ite_eq_right no,zero_mul]

theorem conn_col {Y : Type} (B : Matrix Y (Low n a × X) ℚ)
    (p : Low n h) (x : X) (y : Y) :
    (B * conn n a h X) y (p,x) =
      if hp : p.val.card ≤ a then B y (⟨p.val,hp⟩,x) else 0 := by
  have t : (conn n a h X)ᵀ = conn n h a X := by
    ext i j
    simp [conn,eq_comm]
  change (B * conn n a h X)ᵀ (p,x) y = _
  rw [Matrix.transpose_mul,t,conn_row]
  split <;> rfl

theorem twist_expand (V : Fin n → Mat X) (A : Mat (Low n a)) (h : ℕ) :
    twist V (expand h A) = conn n h a X * (twist V A * conn n a h X) := by
  ext ⟨p,x⟩ ⟨q,y⟩
  rw [conn_row]
  split
  · rw [conn_col]
    simp only [twist,Matrix.of_apply,expand]
    split_ifs <;> first | rfl | contradiction | simp
  · rename_i no
    simp [twist,expand,no]
end
end Sharp.Schedule.Sweep

/-! # Implementing the batched sweep with a fixed flag -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def letter (b : Bool) (h : ℕ) (i : Fin n) := if b then atom h i else (atom h i)ᵀ

theorem letter_comm (b : Bool) (h : ℕ) (i j : Fin n) :
    letter b h i * letter b h j = letter b h j * letter b h i := by
  cases b
  · exact atom_tcomm h i j
  · exact atom_comm h i j

theorem letter_sparse (b : Bool) (h : ℕ) (i : Fin n) : Sparse (letter b h i) 1 := by
  cases b
  · exact transpose_sparse (atom_sparse h i)
  · exact atom_sparse h i

theorem atom_sq (h : ℕ) (i : Fin n) : atom h i * atom h i = 0 := by
  ext p q
  rw [atom_mul]
  simp [atom,drop]

theorem letter_sq (b : Bool) (h : ℕ) (i : Fin n) :
    letter b h i * letter b h i = 0 := by
  cases b
  · change (atom h i)ᵀ * (atom h i)ᵀ = 0
    rw [← Matrix.transpose_mul,atom_sq,Matrix.transpose_zero]
  · exact atom_sq h i
include sq comm in
theorem twist_letter (b : Bool) (h : ℕ) (i : Fin n) :
    twist V (letter b h i) = letter b h i ⊗ₖ V i := by
  ext ⟨p,x⟩ ⟨q,y⟩
  cases b
  · simp only [letter,Bool.false_eq_true,ite_false,twist,Matrix.of_apply,
      Matrix.transpose_apply,atom,Matrix.kronecker_apply]
    split
    · rename_i e
      rw [← e.2,(tag_drop sq comm e.1).2]
    · simp
  · simp only [letter,ite_true,twist,Matrix.of_apply,atom,Matrix.kronecker_apply]
    split
    · rename_i e
      rw [← e.2,(tag_drop sq comm e.1).1]
    · simp
include sq comm in
theorem twist_direction (b : Bool) (h : ℕ) :
    twist V (direction b n h) = ∑ i, letter b h i ⊗ₖ V i := by
  have e : direction b n h = ∑ i : Fin n, letter b h i := by
    cases b <;> simp [direction,letter,up,Matrix.transpose_sum]
  rw [e]
  simp_rw [← twist_letter sq comm]
  ext
  simp [twist,Matrix.sum_apply,sum_mul]

theorem as_poly {Y : Type} [Fintype Y] [DecidableEq Y] (A : Mat Y) (w : ℕ) :
    A^w = poly A w (fun i => if i=w then 1 else 0) := by
  simp [poly,ite_smul]
end
end Sharp.Schedule.Sweep

/-! # The band sweep
Three sweeps on an initial interval produce an entire register of
independent products. We use two repetitions and select a full cube.
The proof batches powers in the decreasing cutoffs and avoids scalar
interpolation. -/
namespace Sharp.Schedule.Sweep
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {n h j : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Mat X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def coreIn (p : Core n × X) : Low n (top n) × X := (⟨p.1.val,p.1.property.1⟩,p.2)
def coreOut (p : Core n × X) : Low n (top n) × X := (⟨p.1.valᶜ,p.1.property.2⟩,p.2)
omit [Fintype X] [DecidableEq X] in
theorem coreIn_inj : Function.Injective (coreIn (n:=n) (X:=X)) := by
  intro p q e
  exact Prod.ext (Subtype.ext (congrArg (fun z : Low n (top n) × X => z.1.val) e))
    (congrArg (fun z : Low n (top n) × X => z.2) e)

def sweep (V : Fin n → Mat X) (h : ℕ) := twist V (below n h) * twist V (signs n h) *
  twist V (below n h)ᵀ * twist V (inverseBelow n h)
include sq comm in
theorem central_product :
    (sweep V (top n)).submatrix coreOut coreIn =
      (1 : Mat (Core n)) ⊗ₖ word V (List.finRange n) := by
  rw [sweep,← twist_mul sq comm,← twist_mul sq comm,← twist_mul sq comm]
  ext ⟨p,x⟩ ⟨q,y⟩
  let r : Low n (top n) := ⟨p.valᶜ,p.property.2⟩
  let t : Low n (top n) := ⟨q.val,q.property.1⟩
  have e : r.valᶜ = p.val := compl_compl _
  have lt : r.valᶜ.card ≤ top n := e.symm ▸ p.property.1
  change twist V _ (r,x) (t,y) = _
  rw [twist,Matrix.of_apply,middle r t lt,e,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases h : p=q
  · subst q
    have z : tag V r.val * tag V t.val = word V (List.finRange n) := by
      simpa [r,t] using tag_compl comm p.valᶜ
    simp [z,t]
  have ne : p.val ≠ t.val := fun u => h (Subtype.ext u)
  simp [ne,h]
include sq comm in
theorem sign_eq (h : ℕ) :
    twist V (signs n h) = Matrix.diagonal fun p => (-1:ℚ)^p.1.val.card := by
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases e : p=q
  · subst q
    simp [twist,signs,tag_square sq comm,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
  · simp [twist,signs,e,Matrix.diagonal_apply]
end
end Sharp.Schedule.Sweep
