import Submission.Sharp.CTagGroups
import Submission.Sharp.CCellGrid

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Complex marker operators -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {I : Type} {b : ℕ}
open Sharp.Walsh
variable [Fintype I] [DecidableEq I] {ζ : ℂ}

def rise (A : Finset I) : Sq (Bits I) := cx (Sharp.Marker.rise A)
def flip (A : Finset I) : Sq (Bits I) := cx (Sharp.Marker.flip A)

theorem rise_sparse (A : Finset I) : Sparse (rise A) 1 :=
  cx_sparse (Sharp.Marker.rise_sparse _)

theorem flip_sparse (A : Finset I) : Sparse (flip A) 1 :=
  cx_sparse (Sharp.Marker.flip_sparse _)

theorem rise_flip (A : Finset I) : rise A * flip A * rise A = rise A := by
  rw [rise,flip,← cx_mul,← cx_mul,Sharp.Marker.reverse]

theorem rise_height (A : Finset I) : CBound ζ (rise A) 0 := by
  intro i j
  rw [rise,cx_apply,Sharp.Marker.rise_apply]
  split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact CWeak.one | exact CWeak.zero

theorem flip_height (A : Finset I) : CBound ζ (flip A) 0 := by
  intro i j
  rw [flip,cx_apply,Sharp.Marker.flip,Sharp.tensor_apply,Rat.cast_prod]
  apply (CWeak.prod (t:=0) _ ?_).mono (by rw [mul_zero])
  intro x _
  split
  · rw [Sharp.Marker.Xor,Matrix.of_apply]
    split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact CWeak.one | exact CWeak.zero
  · rw [Matrix.one_apply]
    split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact CWeak.one | exact CWeak.zero

theorem rise_empty : rise (∅ : Finset I) = 1 := by
  simp [rise,Sharp.Marker.rise,Sharp.tensor_one]

theorem rise_product {A B : Finset I} (h : Disjoint A B) :
    rise A * rise B = rise (A ∪ B) := by
  rw [rise,rise,rise,←cx_mul]
  apply congrArg cx
  rw [Sharp.Marker.rise,Sharp.Marker.rise,Sharp.Marker.rise,Sharp.tensor_mul]
  apply congrArg Sharp.tensor
  funext i
  by_cases a : i ∈ A
  · simp [a,disjoint_left.mp h a]
  · simp [a]

theorem rise_comm (A B : Finset I) : Commute (rise A) (rise B) := by
  change _*_=_*_
  rw [rise,rise,←cx_mul,←cx_mul]
  apply congrArg cx
  rw [Sharp.Marker.rise,Sharp.Marker.rise,Sharp.tensor_mul,Sharp.tensor_mul]
  apply congrArg Sharp.tensor
  funext i
  by_cases a : i∈A <;> by_cases b : i∈B <;> simp [a,b]

theorem rise_kill {A B : Finset I} (h : ¬Disjoint A B) :
    rise A * rise B = 0 := by
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  rw [rise,rise,←cx_mul,Sharp.Marker.rise,Sharp.Marker.rise,Sharp.tensor_mul]
  ext x y
  rw [cx_apply,Sharp.tensor_apply,prod_eq_zero (mem_univ i) (by
    simp [hi,hj,Sharp.Marker.Esq]),Rat.cast_zero,Matrix.zero_apply]
end
end Sharp.Abel.Shared

/-! # Separate controls, markers, digits, and cell registers -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Z J : Type} {b d : ℕ}
variable {C M D : Type} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]

def atom (P : Sq C) (E : Sq M) (d : Sq D) (B : Sq Z) := (E ⊗ₖ (d ⊗ₖ B)) ⊗ₖ P
omit [DecidableEq C] [DecidableEq M] [DecidableEq D] [DecidableEq Z] in
theorem atom_mul (P Q : Sq C) (E F : Sq M) (d e : Sq D) (A B : Sq Z) :
    atom P E d A * atom Q F e B = atom (P*Q) (E*F) (d*e) (A*B) := by
  simp only [atom,Matrix.mul_kronecker_mul]
omit [Fintype C] [Fintype M] [Fintype D] [Fintype Z] in
theorem atom_one :
    atom (1:Sq C) (1:Sq M) (1:Sq D) (1:Sq Z) = 1 := by simp only [atom,Matrix.one_kronecker_one]
omit [DecidableEq C] [DecidableEq M] [DecidableEq D] [DecidableEq Z] in
theorem atom_comm {P Q : Sq C} {E F : Sq M} {d e : Sq D} {A B : Sq Z}
    (a : Commute P Q) (b : Commute E F) (c : Commute d e) (h : Commute A B) :
    Commute (atom P E d A) (atom Q F e B) := kron_comm (kron_comm b (kron_comm c h)) a
omit [Fintype C] [Fintype M] [Fintype D] [Fintype Z] [DecidableEq C] [DecidableEq M]
    [DecidableEq D] [DecidableEq Z] in
theorem atom_transfer (r : ℂ) (P : Sq C) (E : Sq M) (d : Sq D) (A : Sq Z) :
    atom P E d (r • A) = atom (r • P) E d A := by
  simp only [atom,Matrix.kronecker_smul,Matrix.smul_kronecker]
omit [Fintype C] [Fintype M] [Fintype D] [Fintype Z] [DecidableEq C] [DecidableEq M]
    [DecidableEq D] [DecidableEq Z] in
theorem atom_sum [Fintype J] (P : Sq C) (E : Sq M) (d : Sq D) (A : J → Sq Z) :
    atom P E d (∑ j, A j) = ∑ j, atom P E d (A j) := by
  ext
  simp [atom,Matrix.sum_apply,mul_sum,sum_mul]
end
end Sharp.Abel.Shared

/-! # Digit matrix units and their support -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z W : Type} {n b k : ℕ}
variable [Fintype W] [DecidableEq W] {ζ : ℂ}

def pin (x y : W) : Sq W := Matrix.of fun i j => if i=x ∧ j=y then 1 else 0

theorem pin_mul (x y z : W) : pin x y * pin y z = pin x z := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single_of_mem y (mem_univ y)]
  · by_cases a : i=x <;> by_cases b : j=z <;> simp [pin,a,b]
  · intro k _ ne
    simp [pin,ne]

theorem pin_zero (x y z w : W) (h : y ≠ z) : pin x y * pin z w = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases e : k = y
  · simp [pin,e,h]
  · simp [pin,e]
omit [Fintype W] in
theorem pin_bound (x y : W) : CBound ζ (pin x y) n := by
  intro i j
  rw [pin,Matrix.of_apply]
  split
  · exact .one
  · exact .zero

theorem pin_sparse (x y : W) (c : ℂ) : Sparse (c • pin x y) 1 := by
  constructor <;> apply width.of_single <;> intro i j k a b <;>
    simp [pin] at a b <;> grind

theorem pin_one (x y : W) : Sparse (pin x y) 1 := by
  simpa using pin_sparse x y 1
omit [Fintype W] in
theorem atom_weight (c : ℂ) (P : Sq X) (E : Sq Y) (x y : W) (A : Sq Z) :
    atom P E (c • pin x y) A = atom P E (pin x y) (c • A) := by
  simp only [atom,Matrix.smul_kronecker,Matrix.kronecker_smul]

theorem sum_pin [DecidableEq Z] (P : Sq X) (E : Sq Y) :
    (∑ x : W, ∑ y, atom P E (pin x y) (if x=y then (1:Sq Z) else 0)) =
      atom P E (1:Sq W) (1:Sq Z) := by
  ext ⟨⟨i,u,z⟩,a⟩ ⟨⟨j,v,w⟩,b⟩
  simp only [Matrix.sum_apply]
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [sum_eq_single_of_mem v (mem_univ _)]
    · by_cases h : u=v <;> simp [pin,atom,Matrix.one_apply,h]
    · intro y _ ne
      simp [atom,pin,ne.symm]
  · intro x _ ne
    simp [atom,pin,ne.symm]
end
end Sharp.Abel.Shared
