import Submission.Sharp.CRowEngine
import Submission.Sharp.SweepBand

set_option autoImplicit false

set_option maxHeartbeats 900000
set_option maxRecDepth 5500

-- Sharp.CSweepRise
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low)

open scoped Matrix Kronecker
noncomputable section
variable {n h k j : ℕ}

def drop (p : Low n h) (i : Fin n) : Low n h :=
  ⟨p.val.erase i,(card_le_card (erase_subset _ _)).trans p.property⟩

def atom (h : ℕ) (i : Fin n) : Sq (Low n h) :=
  Matrix.of fun p q => if i ∈ p.val ∧ drop p i = q then 1 else 0

def up (n h : ℕ) : Sq (Low n h) := ∑ i : Fin n, atom h i

theorem atom_mul (i : Fin n) (A : Sq (Low n h)) (p q : Low n h) :
    (atom h i * A) p q = if i ∈ p.val then A (drop p i) q else 0 := by
  by_cases e : i ∈ p.val <;> simp [Matrix.mul_apply,atom,e,ite_mul]

theorem atom_comm (h : ℕ) (i j : Fin n) :
    atom h i * atom h j = atom h j * atom h i := by
  by_cases e : i=j
  · rw [e]
  have f (p : Low n h) : drop (drop p i) j = drop (drop p j) i :=
    Subtype.ext (erase_right_comm ..)
  ext p q
  rw [atom_mul,atom_mul]
  simp only [atom,Matrix.of_apply,f]
  have a : i ∈ (drop p j).val ↔ i ∈ p.val := by simp [drop,e]
  have b : j ∈ (drop p i).val ↔ j ∈ p.val := by simp [drop,Ne.symm e]
  simp only [a,b]
  split_ifs <;> first | rfl | grind

theorem atom_sparse (h : ℕ) (i : Fin n) : Sparse (atom h i) 1 := by
  constructor
  · intro p
    apply card_le_one.mpr
    intro q hq r hr
    simp [atom] at hq hr
    exact hq.2.symm.trans hr.2
  intro q
  apply card_le_one.mpr
  intro p hp r hr
  simp [atom] at hp hr
  have v := congrArg Subtype.val (hp.2.trans hr.2.symm)
  change p.val.erase i = r.val.erase i at v
  exact Subtype.ext (by rw [← insert_erase hp.1,v,insert_erase hr.1])

theorem transpose_sparse {Y : Type} [Fintype Y] {A : Sq Y} (s : Sparse A 1) :
    Sparse Aᵀ 1 := ⟨s.2,s.1⟩

theorem atom_tcomm (h : ℕ) (i j : Fin n) :
    (atom h i)ᵀ * (atom h j)ᵀ = (atom h j)ᵀ * (atom h i)ᵀ := by
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,atom_comm]

theorem up_mul (A : Sq (Low n h)) (p q : Low n h) :
    (up n h * A) p q = ∑ i ∈ p.val, A (drop p i) q := by
  simp only [up,Matrix.sum_mul,Matrix.sum_apply,atom_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem up_count (p q : Low n h) (k : ℕ) :
    (up n h ^ k) p q =
      if q.val ⊆ p.val ∧ p.val.card = q.val.card+k then (k.factorial:ℂ) else 0 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    by_cases eq : p=q
    · subst q
      simp
    have no : ¬ (q.val ⊆ p.val ∧ p.val.card = q.val.card+0) :=
      fun u => eq (Subtype.ext (eq_of_subset_of_card_le u.1 u.2.le).symm)
    rw [ite_eq_right eq,ite_eq_right no]
  | succ k ih =>
    rw [pow_succ',up_mul]
    by_cases a : q.val ⊆ p.val ∧ p.val.card = q.val.card+(k+1)
    · rw [ite_eq_left a]
      have e (i : Fin n) (hi : i ∈ p.val) : (up n h ^ k) (drop p i) q =
          if i ∉ q.val then (k.factorial:ℂ) else 0 := by
        have c := card_erase_add_one hi
        rw [ih]
        simp only [drop,subset_erase,a.1,true_and]
        have d : (p.val.erase i).card = q.val.card + k := by omega
        simp [d]
      rw [sum_congr rfl e,← sum_filter]
      have eq : (p.val.filter fun i => i ∉ q.val) = p.val \ q.val := by ext; simp
      rw [eq,sum_const,card_sdiff_of_subset a.1,nsmul_eq_mul,
        show p.val.card - q.val.card = k+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    rw [ite_eq_right a]
    refine sum_eq_zero fun i hi => ?_
    rw [ih]
    apply ite_eq_right
    intro e
    have c := card_erase_add_one hi
    dsimp only [drop] at e
    exact a ⟨e.1.trans (erase_subset _ _),by omega⟩
end
end Sharp.Abel.Schedule.Sweep

-- Sharp.CSweepPowers
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low)

open scoped Matrix Kronecker
noncomputable section
variable {n h j w : ℕ}
variable {a b : ℕ}

def expand (h : ℕ) (A : Sq (Low n a)) : Sq (Low n h) :=
  Matrix.of fun p q =>
    if i : p.val.card ≤ a then
      if j : q.val.card ≤ a then A ⟨p.val,i⟩ ⟨q.val,j⟩ else 0
    else 0

theorem expand_transpose (A : Sq (Low n a)) (h : ℕ) : expand h Aᵀ = (expand h A)ᵀ := by
  ext p q
  simp only [expand,Matrix.of_apply,Matrix.transpose_apply]
  split_ifs <;> rfl

theorem transpose_poly {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Sq Y) (d : ℕ) (c : ℕ → ℂ) : poly Aᵀ d c = (poly A d c)ᵀ := by
  simp [poly,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_pow]

theorem poly_entry (c : ℕ → ℂ) (p q : Low n h) (d : ℕ) :
    poly (up n h) d c p q = if q.val ⊆ p.val ∧ p.val.card-q.val.card ≤ d then
      c (p.val.card-q.val.card) * ((p.val.card-q.val.card).factorial:ℂ) else 0 := by
  rw [poly,Matrix.sum_apply]
  by_cases a : q.val ⊆ p.val ∧ p.val.card - q.val.card ≤ d
  · rw [ite_eq_left a,sum_eq_single_of_mem (p.val.card-q.val.card)
      (mem_range.mpr (by omega))]
    · have b := card_le_card a.1
      rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_left ⟨a.1,by omega⟩]
    intro i hi ne
    rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_right (by intro e; omega),mul_zero]
  rw [ite_eq_right a]
  refine sum_eq_zero fun i hi => ?_
  have e := mem_range.mp hi
  rw [Matrix.smul_apply,smul_eq_mul,up_count,ite_eq_right (fun g => a ⟨g.1,by omega⟩),mul_zero]

theorem poly_expand (c : ℕ → ℂ) (p q : Low n h) (d : ℕ) (le : p.val.card ≤ a) :
    expand h (poly (up n a) d c) p q = poly (up n h) d c p q := by
  rw [expand,Matrix.of_apply,dite_eq_left le]
  split
  · rw [poly_entry,poly_entry]
  · rename_i no
    have bad : ¬ q.val ⊆ p.val := fun e => no ((card_le_card e).trans le)
    simp [poly_entry,bad]

theorem block_up (le : w ≤ h) (n : ℕ) (c : ℕ → ℂ) :
    (up n h)^w * expand h (poly (up n (h-w)) (h-w) c) =
      (up n h)^w * poly (up n h) (h-w) c := by
  ext p q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun r _ => ?_
  by_cases t : r.val.card ≤ h-w
  · rw [poly_expand _ r q _ t]
  have b := p.property
  rw [up_count,ite_eq_right (by intro e; omega),zero_mul,zero_mul]

theorem chunks {Y : Type} [Fintype Y] [DecidableEq Y] (A : Sq Y)
    (pw : 0 < w) (le : w ≤ h) (c : ℕ → ℂ) :
    poly A h c = poly A (w-1) c + A^w * poly A (h-w) (fun i => c (w+i)) := by
  unfold poly
  rw [show h+1=w+(h-w+1) by omega,sum_range_add,Nat.sub_add_cancel pw,Matrix.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,pow_add]

def direction (b : Bool) (n h : ℕ) := if b then up n h else (up n h)ᵀ
def chain {Y : Type} [Fintype Y] (b : Bool) (A B : Sq Y) := if b then A*B else B*A

theorem blocked (pw : 0<w) (le : w ≤ h) (b : Bool) (n : ℕ) (c : ℕ → ℂ) :
    poly (direction b n h) h c = poly (direction b n h) (w-1) c +
      chain b ((direction b n h)^w)
        (expand h (poly (direction b n (h-w)) (h-w) (fun i => c (w+i)))) := by
  have e := chunks (up n h) pw le c
  rw [← block_up le] at e
  cases b
  · simpa only [direction,chain,Bool.false_eq_true,ite_false,transpose_poly,expand_transpose,
      Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_pow] using congrArg Matrix.transpose e
  · exact e
end
end Sharp.Abel.Schedule.Sweep

-- Sharp.CSweepTag
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low)

open scoped Matrix Kronecker
noncomputable section
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Sq X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def tag (V : Fin n → Sq X) (p : Sharp.Schedule.Sweep.Cube n) : Sq X := word V p.toList
include comm in
theorem tag_list (w : List (Fin n)) (nd : w.Nodup) :
    tag V w.toFinset = word V w := by
  have h (t : List (Fin n)) (d : t.Nodup) : word V t =
      t.toFinset.noncommProd V (fun i _ j _ _ => comm i j) :=
    (noncommProd_toFinset t V _ d).symm
  rw [tag,h _ (nodup_toList _),h _ nd]
  simp only [toList_toFinset]
include comm in
theorem tag_comm (p : Sharp.Schedule.Sweep.Cube n) (i : Fin n) : V i * tag V p = tag V p * V i := by
  unfold tag word
  rw [← noncommProd_toFinset _ V (fun i _ j _ _ => comm i j) (nodup_toList _)]
  exact (noncommProd_commute _ _ _ _ (fun j _ => comm i j)).eq
include comm in
theorem tag_insert (p : Sharp.Schedule.Sweep.Cube n) (i : Fin n) (no : i ∉ p) :
    tag V (insert i p) = V i * tag V p := by
  have e := tag_list comm (i::p.toList) (List.nodup_cons.mpr
    ⟨by simpa using no,nodup_toList _⟩)
  simpa [word,tag] using e
include sq comm in
theorem tag_square (p : Sharp.Schedule.Sweep.Cube n) : tag V p * tag V p = 1 := by
  induction p using Finset.induction_on with
  | empty => simp [tag,word]
  | @insert i p no ih =>
    rw [tag_insert comm p i no,Matrix.mul_assoc,← Matrix.mul_assoc (tag V p),
      ← tag_comm comm p i,Matrix.mul_assoc _ (tag V p),ih,Matrix.mul_one,sq]
include comm in
theorem tag_union {p q : Sharp.Schedule.Sweep.Cube n} (dis : Disjoint p q) :
    tag V (p ∪ q) = tag V p * tag V q := by
  induction p using Finset.induction_on with
  | empty => simp [tag,word]
  | @insert i p no ih =>
    obtain ⟨a,b⟩ := disjoint_insert_left.mp dis
    rw [insert_union,tag_insert comm _ _ (by simp [a,no]),ih b,
      tag_insert comm _ _ no,Matrix.mul_assoc]
include comm in
theorem tag_compl (p : Sharp.Schedule.Sweep.Cube n) :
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

def twist (V : Fin n → Sq X) (A : Sq (Low n h)) : Sq (Low n h × X) :=
  Matrix.of fun p q => A p.1 q.1 * (tag V p.1.val * tag V q.1.val) p.2 q.2

theorem twist_block (V : Fin n → Sq X) (A : Sq (Low n h)) (p q : Low n h) :
    block (twist V A) p q = A p q • (tag V p.val * tag V q.val) := rfl
include sq comm in
theorem twist_one : twist V (1 : Sq (Low n h)) = 1 := by
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases e : p=q
  · subst q
    simp [twist,tag_square sq comm,Matrix.one_apply]
  · simp [twist,e,Matrix.one_apply]

theorem twist_add (V : Fin n → Sq X) (A B : Sq (Low n h)) :
    twist V (A+B) = twist V A + twist V B := by
  ext
  simp [twist,add_mul]
include sq comm in
theorem twist_mul (A B : Sq (Low n h)) :
    twist V (A*B) = twist V A * twist V B := by
  have e (p q : Low n h) :
      block (twist V (A*B)) p q = block (twist V A * twist V B) p q := by
    rw [twist_block,block_mul,Matrix.mul_apply,sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [twist_block,twist_block,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc (tag V j.val),tag_square sq comm,Matrix.one_mul]
  ext ⟨p,x⟩ ⟨q,y⟩
  exact congrArg (fun N : Sq X => N x y) (e p q)
include sq comm in
theorem twist_pow (A : Sq (Low n h)) (k : ℕ) : twist V (A^k) = twist V A ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,twist_one sq comm]
  | succ k ih => rw [pow_succ,pow_succ,twist_mul sq comm,ih]
include sq comm in
theorem twist_poly (A : Sq (Low n h)) (d : ℕ) (c : ℕ → ℂ) :
    twist V (poly A d c) = poly (twist V A) d c := by
  unfold poly
  simp_rw [← twist_pow sq comm]
  ext p q
  simp [twist,Matrix.sum_apply,sum_mul,mul_assoc]
end
end Sharp.Abel.Schedule.Sweep

-- Sharp.CSweepExpand
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low)

open scoped Matrix Kronecker
noncomputable section
variable {n h k j : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Sq X}

variable {a : ℕ}

def conn (n h a : ℕ) (X : Type) [DecidableEq X] : Matrix (Low n h × X) (Low n a × X) ℂ :=
  Matrix.of fun p r => if p.1.val = r.1.val ∧ p.2 = r.2 then 1 else 0

theorem conn_row {Y : Type} (B : Matrix (Low n a × X) Y ℂ)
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

theorem conn_col {Y : Type} (B : Matrix Y (Low n a × X) ℂ)
    (p : Low n h) (x : X) (y : Y) :
    (B * conn n a h X) y (p,x) =
      if hp : p.val.card ≤ a then B y (⟨p.val,hp⟩,x) else 0 := by
  have t : (conn n a h X)ᵀ = conn n h a X := by
    ext i j
    simp [conn,eq_comm]
  change (B * conn n a h X)ᵀ (p,x) y = _
  rw [Matrix.transpose_mul,t,conn_row]
  split <;> rfl

theorem twist_expand (V : Fin n → Sq X) (A : Sq (Low n a)) (h : ℕ) :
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
end Sharp.Abel.Schedule.Sweep

-- Sharp.CSweepCalls
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low top volume volume_end volume_step low_card)
variable {ζ : ℂ}
open scoped Matrix Kronecker
noncomputable section
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Sq X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)
variable {τ σ : ℕ}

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

theorem as_poly {Y : Type} [Fintype Y] [DecidableEq Y] (A : Sq Y) (w : ℕ) :
    A^w = poly A w (fun i => if i=w then 1 else 0) := by
  simp [poly,ite_smul]

def CCalls (ζ : ℂ) {I : Type} [Fintype I] [DecidableEq I] (f : Flag I) (V : Fin n → Sq X) (D p τ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], Fintype.card W ≤ 2^n →
    ∀ P : Fin n → Matrix W W ℂ,
    (∀ j, Sparse (P j) 1) → (∀ j, CBound ζ (P j) 0) →
    (∀ i j, P i * P j = P j * P i) → (∀ i, P i * P i = 0) →
    ∀ d, d ≤ D → ∀ c : ℕ → ℂ, (∀ j ≤ d, CWeak ζ (top n).factorial (c j)) →
      CRate ζ f (poly (∑ j, P j ⊗ₖ V j) d c) p τ

theorem hletter (b : Bool) (h : ℕ) (i : Fin n) : CBound ζ (letter b h i) 0 := by
  intro x y
  cases b <;> simp [letter,atom] <;> split <;> first | exact CWeak.one | exact CWeak.zero
variable {a : ℕ}

theorem hconn_cheap (n h a : ℕ) (X : Type) [Fintype X] [DecidableEq X] :
    CCircuit ζ (conn n h a X) 0 0 := by
  apply CCircuit.cheap (t:=0) (by intro x y; simp only [conn,Matrix.of_apply]; split <;> first | exact CWeak.one | exact CWeak.zero)
  intro p q r h k
  simp [conn] at h k
  exact Prod.ext (Subtype.ext (h.1.symm.trans k.1)) (h.2.symm.trans k.2)

theorem hexpand_cost {I : Type} [Fintype I] [DecidableEq I] {f : Flag I}
    {A : Sq (Low n a)} (c : CFlagged ζ f (twist V A) k τ) (h : ℕ) :
    CFlagged ζ f (twist V (expand h A)) k τ := by
  rw [twist_expand]
  have cost (a b : ℕ) : CFlagged ζ f (conn n a b X) 0 0 := by
    simpa using (hconn_cheap (ζ:=ζ) n a b X).flag f
  simpa using (cost h a).mul (c.mul (cost a h))
variable {I : Type} [Fintype I] [DecidableEq I] {f : Flag I} {d p : ℕ}

include sq comm in
theorem hcall (supply : CCalls ζ f V d p τ) (b : Bool) (h : ℕ) (le : k ≤ d) (c : ℕ → ℂ)
    (hc : ∀ j ≤ k, CWeak ζ (top n).factorial (c j)) :
    CRate ζ f (twist V (poly (direction b n h) k c)) p τ := by
  rw [twist_poly sq comm,twist_direction sq comm]
  exact supply (Low n h) (low_card n h) _ (letter_sparse b h) (hletter b h) (letter_comm b h) (letter_sq b h) _ le _ hc
include sq comm in
theorem hchain_cost {A B : Sq (Low n h)} (b : Bool)
    (ha : CFlagged ζ f (twist V A) k τ) (hb : CFlagged ζ f (twist V B) j σ) :
    CFlagged ζ f (twist V (chain b A B)) (k+j) (τ+σ) := by
  cases b
  · rw [chain,ite_eq_right (by decide),twist_mul sq comm,add_comm,add_comm τ]
    exact hb.mul ha
  · rw [chain,ite_eq_left rfl,twist_mul sq comm]
    exact ha.mul hb
include sq comm in
theorem hsweep_cost (supply : CCalls ζ f V d p τ) (pw : 0<w) (le : w≤d) (b : Bool) (h : ℕ)
    (c : ℕ → ℂ) (hc : ∀ j ≤ h, CWeak ζ (top n).factorial (c j)) :
    CFlagged ζ f (twist V (poly (direction b n h) h c))
      (Fintype.card I * (volume n w h * Fintype.card X) * (2*p+1)) ((h+1)*(2*τ)) := by
  induction h using Nat.strong_induction_on generalizing c with
  | h h ih =>
    by_cases z : h < w
    · apply ((hcall sq comm supply b h (z.le.trans le) c hc).proof.grow
        (show τ ≤ (h+1)*(2*τ) from (by rw [add_mul,one_mul];omega))).mono
      rw [volume_end z,Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (by omega)
    have wh : w≤h := by omega
    have r := hexpand_cost (ih (h-w) (by omega) (fun i => c (w+i)) (fun j hj => hc _ (by omega))) h
    have q : CRate ζ f (twist V ((direction b n h)^w)) p τ := by
      rw [as_poly]
      exact hcall sq comm supply b h le _ (by intro j _; split <;> first | exact CWeak.one | exact CWeak.zero)
    have a := hcall sq comm supply b h (show w-1 ≤ d by omega) c (fun j hj => hc _ (by omega))
    rw [blocked pw wh,twist_add]
    apply ((a.proof.add (hchain_cost sq comm b q.proof r)).grow (by
      have x := Nat.mul_le_mul_right (2*τ) (show h-w+1 ≤ h by omega)
      rw [add_mul h,one_mul]
      omega)).mono
    rw [volume_step pw wh,Fintype.card_prod]
    exact le_of_eq (by ring)
end
end Sharp.Abel.Schedule.Sweep
