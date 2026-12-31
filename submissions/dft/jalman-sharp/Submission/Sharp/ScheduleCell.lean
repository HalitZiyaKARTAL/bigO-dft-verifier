import Submission.Sharp.ScheduleMoves

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Restriction to an active set -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {n p : ℕ} {a b : ℝ} {A : Mat (I × X)}

def select (S : Finset I) : Matrix S I ℚ :=
  Matrix.of fun i j => if j = i.val then 1 else 0
omit [Fintype I] in
theorem select_apply (S : Finset I) (i : S) (j : I) :
    select S i j = if j = i.val then 1 else 0 := rfl

theorem select_signed (S : Finset I) : Signed (select S) := by
  refine ⟨⟨width.of_single ?_,width.of_single ?_⟩,?_⟩
  · intro i j k a b
    simp [select_apply] at a b
    exact a.trans b.symm
  · intro i j k a b
    simp [select_apply] at a b
    exact Subtype.ext (a.symm.trans b)
  · intro i j
    rw [select_apply]
    split <;> simp [Sign]

theorem select_id (S : Finset I) : select S * (select S).transpose = 1 := by
  ext i j
  simp [Matrix.mul_apply,select_apply,Matrix.one_apply,eq_comm]
omit [Fintype I] in
theorem select_mask (S : Finset I) : (select S).transpose * select S = mask S := by
  ext i j
  rw [Matrix.mul_apply,mask_entry]
  by_cases a : i ∈ S
  · rw [sum_eq_single (⟨i,a⟩:S)]
    · by_cases e : i=j
      · subst j; simp [select_apply,a]
      simp [e,Ne.symm e,select_apply]
    · intro x _ ne
      have u : i ≠ x.val := fun e => ne (Subtype.ext e.symm)
      simp [select_apply,u]
    simp
  · rw [sum_eq_zero]
    · simp [a]
    intro x _
    have u : i ≠ x.val := fun e => a (e.symm ▸ x.property)
    simp [select_apply,u]

def rows (X : Type) [DecidableEq X] (S : Finset I) := rect X (select S)
def cols (X : Type) [DecidableEq X] (S : Finset I) := rect X (select S).transpose

theorem rows_cols (S : Finset I) : rows X S * cols X S = 1 := by
  rw [rows,cols,← rect_mul,select_id,rect_one]
omit [Fintype I] in
theorem cols_rows (S : Finset I) : cols X S * rows X S = cut X S := by
  rw [rows,cols,← rect_mul,select_mask]
  rfl

def onSet (S : Finset I) (A : Mat (I × X)) := rows X S * A * cols X S

theorem onSet_entry (S : Finset I) (A : Mat (I × X)) (i j : S) (x y : X) :
    onSet S A (i,x) (j,y) = A (i.val,x) (j.val,y) := by
  simp [onSet,rows,cols,rect,Matrix.mul_apply,Fintype.sum_prod_type,
    select_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem Formula.onSet_formula (h : Formula V A n p) (S : Finset I) :
    Formula V (onSet S A) n p :=
  (h.left (select_signed S)).right (select_signed S).transpose

theorem onSet_square {S : Finset I} (h : A*A=1) (c : Commute A (cut X S)) :
    onSet S A * onSet S A = 1 := by
  have e : rows X S * cut X S = rows X S := by
    rw [← cols_rows,← Matrix.mul_assoc,rows_cols,Matrix.one_mul]
  rw [onSet,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (rows X S * A) (cols X S),
    cols_rows,Matrix.mul_assoc (rows X S) A,c.eq,← Matrix.mul_assoc (rows X S) (cut X S),
    e,Matrix.mul_assoc (rows X S),h,Matrix.mul_one,rows_cols]
omit [Fintype I] [Fintype X] in
theorem cut_diag (S : Finset I) : cut X S =
    Matrix.diagonal (fun i : I × X => if i.1 ∈ S then (1:ℚ) else 0) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i=j <;> by_cases g : x=y <;>
    simp [cut,mask_entry,e,g]

theorem cut_mul (S : Finset I) (A : Mat (I × X)) (i j : I × X) :
    (cut X S*A) i j = if i.1 ∈ S then A i j else 0 := by
  rw [cut_diag,Matrix.diagonal_mul,ite_mul,one_mul,zero_mul]

theorem mul_cut (S : Finset I) (A : Mat (I × X)) (i j : I × X) :
    (A*cut X S) i j = if j.1 ∈ S then A i j else 0 := by
  rw [cut_diag,Matrix.mul_diagonal,mul_ite,mul_one,mul_zero]
end
end Sharp.Schedule

/-! # Global involutions restricted to their active coordinates -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} {a b : ℝ} {A B : Mat (I × X)}

structure Supported (S : Finset I) (A : Mat (I × X)) : Prop where
  left : cut X S * A = A
  right : A * cut X S = A
variable {S T : Finset I}

theorem cut_pair (X : Type) [Fintype X] [DecidableEq X] (h : S ⊆ T) :
    cut X T * cut X S = cut X S ∧ cut X S * cut X T = cut X S := by
  have e : cut X T * cut X S = cut X S := by
    ext i j
    rw [cut_mul,cut_diag]
    by_cases c : i.1 ∈ S
    · simp [h c]
    simp [Matrix.diagonal_apply,c]
  have g : cut X S * cut X T = cut X S := by
    ext i j
    rw [mul_cut,cut_diag]
    by_cases c : j.1 ∈ S
    · simp [h c]
    by_cases f : i=j
    · subst i
      simp [c]
    simp [f]
  exact ⟨e,g⟩

theorem cut_idem (X : Type) [Fintype X] [DecidableEq X] (S : Finset I) :
    cut X S * cut X S = cut X S := (cut_pair X (Subset.refl _)).1
omit [Fintype X] in
theorem cut_full : cut X (univ : Finset I) = 1 := by
  ext
  simp [cut_diag,Matrix.one_apply,Matrix.diagonal_apply]

namespace Supported

theorem cut_sub (X : Type) [Fintype X] [DecidableEq X] (h : S ⊆ T) :
    Supported T (cut X S) := ⟨(cut_pair X h).1,(cut_pair X h).2⟩

theorem add (a : Supported S A) (b : Supported S B) : Supported S (A+B) :=
  ⟨by rw [mul_add,a.left,b.left],by rw [add_mul,a.right,b.right]⟩

theorem sub (a : Supported S A) (b : Supported S B) : Supported S (A-B) :=
  ⟨by rw [mul_sub,a.left,b.left],by rw [sub_mul,a.right,b.right]⟩

theorem mul (a : Supported S A) (b : Supported S B) : Supported S (A*B) :=
  ⟨by rw [← mul_assoc,a.left],by rw [mul_assoc,b.right]⟩

theorem neg (a : Supported S A) : Supported S (-A) :=
  ⟨by rw [mul_neg,a.left],by rw [neg_mul,a.right]⟩

theorem comm (u : Supported S (A-1)) : Commute A (cut X S) := by
  have e := u.right.trans u.left.symm
  rw [sub_mul,mul_sub,one_mul,mul_one] at e
  rw [sub_eq_sub_iff_add_eq_add] at e
  exact add_right_cancel e

theorem outside (u : Supported S (A-1)) (i j : I × X) (v : i.1 ∉ S ∨ j.1 ∉ S) :
    A i j = (1 : Mat (I × X)) i j := by
  have w : (A-1) i j = 0 := by
    rcases v with v|v
    · rw [← u.left,cut_mul,ite_eq_right v]
    rw [← u.right,mul_cut,ite_eq_right v]
  exact sub_eq_zero.mp w

theorem inside (u : Supported S (A-1)) (U : Mat I) :
    (Step.mk S (onSet S A) U).inside = A := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases v : i ∈ S
  · by_cases w : j ∈ S
    · simp [Step.inside,v,w,onSet_entry]
    have e := u.outside (i,x) (j,y) (Or.inr w)
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [Step.inside,v,w,e,ne]
  have e := u.outside (i,x) (j,y) (Or.inl v)
  simp [Step.inside,v,e,Matrix.one_apply]

theorem localized (u : Supported S (A-1)) (h : A*A=1) {U : Mat I} (v : Signed U)
    (w : Formula V A (2^q) q) : Cost V q (rect X U * A) 1 (Real.sqrt S.card) := by
  let s : Step I X := ⟨S,onSet S A,U⟩
  have a : s.ValidBounded V q :=
    Step.of_formula v.thin v.bounded (onSet_square h u.comm) (w.onSet_formula S)
  have e : s.eval = rect X U * A := by
    change _ * (Step.mk S (onSet S A) U).inside = _
    rw [u.inside]
    rfl
  rw [← e]
  exact Cost.single s a
end Supported
end
end Sharp.Schedule

/-! # A shear as a signed involution
When an update crosses a cut in just one direction, changing the sign
on one side turns the update into an involution with the same support. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {m p q : ℕ} {a : ℝ} {A : Mat (I × X)}

variable {S T : Finset I}

def reflect (S : Finset I) : Mat I := 1 - mask S - mask S

theorem reflect_signed (S : Finset I) : Signed (reflect S) := by
  have e : reflect S = Matrix.diagonal (fun i => if i ∈ S then -1 else 1) := by
    ext i j
    by_cases c : i=j
    · subst j; by_cases a : i ∈ S <;> simp [reflect,mask_entry,a]
    simp [reflect,mask_entry,c]
  rw [e]
  refine ⟨diag_sparse _,?_⟩
  intro i j
  by_cases c : i=j
  · subst j; by_cases a : i ∈ S <;> simp [Sign,a]
  simp [Sign,c]
omit [Fintype I] [Fintype X] in
theorem reflect_rect (S : Finset I) : rect X (reflect S) = 1 - cut X S - cut X S := by
  rw [reflect,rect_sub,rect_sub,rect_one]
  rfl

theorem reflect_square (S : Finset I) : rect X (reflect S) * rect X (reflect S) = 1 := by
  rw [reflect_rect,sub_mul,sub_mul,one_mul,mul_sub,mul_sub,mul_one,cut_idem]
  abel

def Crossing (S : Finset I) (A : Mat (I × X)) :=
  (cut X S * A = A ∧ A * cut X S = 0) ∨ (cut X S * A = 0 ∧ A * cut X S = A)

namespace Crossing

theorem nilpotent (u : Crossing S A) : A*A=0 := by
  rcases u with ⟨l,r⟩|⟨l,r⟩
  · exact calc
      A*A = A*(cut X S*A) := by rw [l]
      _ = 0 := by rw [← mul_assoc,r,zero_mul]
  exact calc
    A*A = A*cut X S*A := by rw [r]
    _ = 0 := by rw [mul_assoc,l,mul_zero]

theorem neg (u : Crossing S A) : Crossing S (-A) := by
  unfold Crossing
  rcases u with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r]

theorem swap (u : Crossing S A) :
    A * rect X (reflect S) = -(rect X (reflect S) * A) := by
  rw [reflect_rect,mul_sub,mul_sub,sub_mul,sub_mul,mul_one,one_mul]
  rcases u with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> abel

theorem involution (u : Crossing S A) :
    rect X (reflect S) * (1+A) * (rect X (reflect S) * (1+A)) = 1 := by
  let Z := rect X (reflect S)
  have mid : Z * (1+A) * Z = 1-A := by
    rw [mul_assoc,add_mul,one_mul,u.swap,mul_add,mul_neg,← mul_assoc Z Z]
    have z : Z*Z=1 := reflect_square _
    rw [z,one_mul,sub_eq_add_neg]
  rw [← mul_assoc,mid,sub_mul,one_mul,mul_add,mul_one,u.nilpotent]
  abel

theorem active (sub : S ⊆ T) (v : Supported T A) :
    Supported T (rect X (reflect S) * (1+A) - 1) := by
  have g := Supported.cut_sub X sub
  have e : rect X (reflect S) * (1+A) - 1 = (A-cut X S-cut X S)-(cut X S*A+cut X S*A) := by
    rw [reflect_rect,mul_add,mul_one,sub_mul,sub_mul,one_mul]
    abel
  rw [e]
  exact ((v.sub g).sub g).sub ((g.mul v).add (g.mul v))

theorem forward (u : Crossing S A) (sub : S ⊆ T) (v : Supported T A)
    (h : Formula V A m p) (le : 1+m ≤ 2^q) (pq : p ≤ q) :
    Cost V q (1+A) 1 (Real.sqrt T.card) := by
  have f := ((Formula.one V p).add h).left (reflect_signed S)
  have w := (active sub v).localized u.involution (reflect_signed S) (f.mono le pq)
  rw [← mul_assoc,reflect_square,one_mul] at w
  exact w

theorem moves (u : Crossing S A) (sub : S ⊆ T) (v : Supported T A)
    (h : Formula V A m p) (le : 1+m ≤ 2^q) (pq : p ≤ q) :
    Moves V q (1+A) (1-A) 1 (Real.sqrt T.card) := by
  refine ⟨u.forward sub v h le pq,?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact u.neg.forward sub v.neg h.neg le pq
  · rw [sub_mul,one_mul,mul_add,mul_one,u.nilpotent]
    abel
  rw [add_mul,one_mul,mul_sub,mul_one,u.nilpotent]
  abel
end Crossing
end
end Sharp.Schedule

/-! # Partial injections used as scratch registers
Each injection reserves a distinct physical position for each live
label of a port. Reading after writing is projection onto the live labels. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

structure Cell (L I : Type) where
  live : Finset L
  pos : live ↪ I

namespace Cell

def face (s : Cell L I) := univ.map s.pos

def put (s : Cell L I) : Matrix I L ℚ :=
  Matrix.of fun i j => if hj : j ∈ s.live then if i = s.pos ⟨j,hj⟩ then 1 else 0 else 0

def get (s : Cell L I) := s.put.transpose

def save (s : Cell L I) (X : Type) [DecidableEq X] := rect X s.put
def read (s : Cell L I) (X : Type) [DecidableEq X] := rect X s.get
variable {s t : Cell L I} {i : I} {j : L}

omit [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] in
theorem size (s : Cell L I) : s.face.card = s.live.card := by simp [face]
omit [Fintype L] [Fintype I] in
theorem write (s : Cell L I) {j : L} (h : j ∈ s.live) (i : I) :
    s.put i j = if i = s.pos ⟨j,h⟩ then 1 else 0 := by simp [put,h]
omit [Fintype L] [Fintype I] in
theorem miss (s : Cell L I) {j : L} (h : j ∉ s.live) (i : I) : s.put i j = 0 := by
  simp [put,h]
omit [Fintype L] [Fintype I] in
theorem hit (s : Cell L I) (u : s.put i j ≠ 0) : ∃ h : j ∈ s.live, i = s.pos ⟨j,h⟩ := by
  by_cases h : j ∈ s.live
  · exact ⟨h,by simpa [s.write h] using u⟩
  exact False.elim (u (s.miss h _))
omit [Fintype L] [Fintype I] in
theorem here (s : Cell L I) (u : s.put i j ≠ 0) : i ∈ s.face := by
  obtain ⟨h,e⟩ := s.hit u
  exact mem_map.mpr ⟨⟨j,h⟩,mem_univ _,e.symm⟩

theorem signed (s : Cell L I) : Signed s.put := by
  refine ⟨⟨width.of_single ?_,width.of_single ?_⟩,?_⟩
  · intro i j k a b
    obtain ⟨h,u⟩ := s.hit a
    obtain ⟨g,v⟩ := s.hit b
    exact congrArg Subtype.val (s.pos.injective (u.symm.trans v))
  · intro j i k a b
    obtain ⟨h,u⟩ := s.hit a
    obtain ⟨g,v⟩ := s.hit b
    exact u.trans v.symm
  intro i j
  by_cases h : j ∈ s.live
  · rw [s.write h]
    split <;> simp [Sign]
  simp [s.miss h,Sign]
omit [Fintype L] in
theorem agree (s : Cell L I) : s.get * s.put = mask s.live := by
  ext j k
  rw [Matrix.mul_apply,mask_entry]
  by_cases h : j ∈ s.live
  · by_cases g : k ∈ s.live
    · simp [get,s.write h,s.write g,eq_comm,h]
    have ne : j ≠ k := by rintro rfl; contradiction
    simp [s.miss g,ne]
  simp [get,s.miss h,h]
omit [Fintype L] in
theorem apart (dis : Disjoint s.face t.face) : s.get * t.put = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  by_contra nz
  exact disjoint_left.mp dis (s.here (left_ne_zero_of_mul nz)) (t.here (right_ne_zero_of_mul nz))
omit [Fintype L] in
theorem read_save (s : Cell L I) : s.read X * s.save X = cut X s.live := by
  rw [read,save,← rect_mul,s.agree]
  rfl
omit [Fintype L] in
theorem read_away (dis : Disjoint s.face t.face) : s.read X * t.save X = 0 := by
  rw [read,save,← rect_mul,apart dis,rect_zero]
omit [Fintype I] in
theorem occupy (s : Cell L I) : s.put * s.get = mask s.face := by
  ext i j
  rw [Matrix.mul_apply,mask_entry]
  by_cases h : i ∈ s.face
  · obtain ⟨⟨y,v⟩,_,rfl⟩ := mem_map.mp h
    rw [sum_eq_single y]
    · simp [get,s.write v,h,eq_comm]
    · intro z _ ne
      suffices u : s.put (s.pos ⟨y,v⟩) z = 0 by rw [u,zero_mul]
      by_contra nz
      obtain ⟨g,e⟩ := s.hit nz
      exact ne (congrArg Subtype.val (s.pos.injective e.symm))
    simp
  rw [sum_eq_zero]
  · simp [h]
  intro x _
  by_contra nz
  exact h (s.here (left_ne_zero_of_mul nz))
omit [Fintype I] in
theorem save_read (s : Cell L I) : s.save X * s.read X = cut X s.face := by
  rw [save,read,← rect_mul,s.occupy]
  rfl

theorem full (s : Cell L I) (h : s.live = univ) : s.read X * s.save X = 1 := by
  rw [s.read_save,h,cut_full]
end Cell
end
end Sharp.Schedule
