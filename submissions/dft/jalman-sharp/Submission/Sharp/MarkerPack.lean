import Submission.Sharp.DigitPack
import Submission.Sharp.ClusterIsolation

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Marker raising, flipping and isolation -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type}

namespace Marker
open Walsh Majority
open scoped Classical
variable [Fintype I] [DecidableEq I] {h b : ℕ}

abbrev Bit := ZMod 2
abbrev Sq (X : Type) := Matrix X X ℚ

def E : Sq Bit := Matrix.of fun u v => if u=1 ∧ v=0 then 1 else 0
def Xor : Sq Bit := Matrix.of fun u v => if u=v+1 then 1 else 0

theorem Esq : E * E = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : k = 0 <;> simp [E,h]

theorem EXE : E * Xor * E = E := by
  ext i j
  by_cases a : i = 1 <;> by_cases b : j = 0 <;>
    simp [E,Xor,Matrix.mul_apply,a,b]; decide

theorem E_sparse : Sparse E 1 := by
  constructor <;> apply width.of_single <;> intro i j k a b <;>
    simp [E] at a b <;> grind

theorem Xor_sparse : Sparse Xor 1 := by
  constructor <;> apply width.of_single <;> intro i j k a b <;>
    simp [Xor] at a b <;> grind

def rise (A : Finset I) : Sq (Bits I) := tensor fun i => if i ∈ A then E else 1
def flip (A : Finset I) : Sq (Bits I) := tensor fun i => if i ∈ A then Xor else 1

theorem reverse (A : Finset I) : rise A * flip A * rise A = rise A := by
  rw [rise,flip,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  split <;> simp [EXE]

theorem rise_sparse (A : Finset I) : Sparse (rise A) 1 := by
  apply Sparse.tensor
  intro i
  split
  · exact E_sparse
  · exact Sparse.one

theorem flip_sparse (A : Finset I) : Sparse (flip A) 1 := by
  apply Sparse.tensor
  intro i
  split
  · exact Xor_sparse
  · exact Sparse.one

theorem rise_apply (A : Finset I) (x y : Bits I) :
    rise A y x = if ∀ i, if i ∈ A then x i = 0 ∧ y i = 1 else x i = y i then 1 else 0 := by
  rw [rise,tensor_apply]
  have aux (i : I) : (if i ∈ A then E else 1) (y i) (x i) =
      if (if i ∈ A then x i = 0 ∧ y i = 1 else x i = y i) then (1:ℚ) else 0 := by
    by_cases hi : i ∈ A
    · simp [E,hi,and_comm]
    · simp [Matrix.one_apply,hi,eq_comm]
  simp_rw [aux]
  simp [prod_boole]
end Marker
end
end Sharp

/-! # Matrix products on controls, markers, digits and cells -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}

namespace Marker
open Walsh Majority
variable [Fintype I] [DecidableEq I] {h q b : ℕ}
open Digit Cell Binary
variable {C M D : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]

omit [Fintype Y] [DecidableEq Y] in
theorem kron_sum [Fintype J] (A : Sq X) (B : J → Sq Y) :
    A ⊗ₖ (∑ j, B j) = ∑ j, A ⊗ₖ B j := by
  ext
  simp [Matrix.sum_apply,mul_sum]
omit [Fintype Y] [DecidableEq Y] in
theorem sum_kron [Fintype J] (A : J → Sq X) (B : Sq Y) :
    (∑ j, A j) ⊗ₖ B = ∑ j, A j ⊗ₖ B := by
  ext
  simp [Matrix.sum_apply,sum_mul]
omit [Fintype Y] [DecidableEq Y] in
theorem kron_sub (A : Sq X) (B B' : Sq Y) :
    A ⊗ₖ (B-B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext
  simp [mul_sub]

def atom (P : Sq C) (E : Sq M) (d : Sq D) (Z' : Sq Z) :=
  P ⊗ₖ (E ⊗ₖ (d ⊗ₖ Z'))
omit [DecidableEq C] [DecidableEq M] [DecidableEq D] [DecidableEq Z] in
theorem atom_mul (P Q : Sq C) (E F : Sq M) (d e : Sq D) (A B : Sq Z) :
    atom P E d A * atom Q F e B = atom (P*Q) (E*F) (d*e) (A*B) := by
  simp only [atom, Matrix.mul_kronecker_mul]
omit [Fintype C] [Fintype M] [Fintype D] [Fintype Z] in
theorem atom_one : atom (1:Sq C) (1:Sq M) (1:Sq D) (1:Sq Z) = 1 := by
  simp [atom]
omit [Fintype C]
    [DecidableEq C]
    [Fintype M]
    [DecidableEq M]
    [Fintype D]
    [DecidableEq D]
    [Fintype Z]
    [DecidableEq Z] in
theorem atom_scale (r : ℚ) (P : Sq C) (E : Sq M) (d : Sq D) (A : Sq Z) :
    atom (r • P) E d A = r • atom P E d A := Matrix.smul_kronecker ..
omit [DecidableEq C] [DecidableEq M] [DecidableEq D] [DecidableEq Z] in
theorem atom_comm {P Q : Sq C} {E F : Sq M} {d e : Sq D} {A B : Sq Z}
    (p : Commute P Q) (f : Commute E F) (g : Commute d e) (h : Commute A B) :
    Commute (atom P E d A) (atom Q F e B) := by
  change _*_=_*_
  rw [atom_mul,atom_mul,p.eq,f.eq,g.eq,h.eq]

abbrev Mem (I Y : Type) (b : ℕ) := I → Bank Y b
abbrev Store (C I Y : Type) (b : ℕ) := C × Bits I × (I → Y) × Mem I Y b

def raise (P : Sq C) (A : Finset I) (M : Sq Z) := P ⊗ₖ (rise A ⊗ₖ M)
omit [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] in
theorem raise_sum [Fintype J] (P : Sq C) (A : Finset I) (M : J → Sq Z) :
    raise P A (∑ j, M j) = ∑ j, raise P A (M j) := by
  simp only [raise,kron_sum]
omit [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] in
theorem raise_smul (r : ℚ) (P : Sq C) (A : Finset I) (M : Sq Z) :
    raise P A (r • M) = raise (r • P) A M := by
  simp only [raise,Matrix.smul_kronecker,Matrix.kronecker_smul]
omit [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] in
theorem raise_sub (P : Sq C) (A : Finset I) (M N : Sq Z) :
    raise P A (M-N) = raise P A M - raise P A N := by
  simp only [raise,kron_sub]
omit [Fintype C] [DecidableEq C] in
theorem cancel_chirp (t : Placement I h) (P : Sq C) (q : ℕ) (Y : Type)
    [Fintype Y] [DecidableEq Y] (x y : ℕ → Cube b) :
    raise P t.area ((good h q).val (main t Y x y)) -
    raise (chirp q x y • P) t.area ((bad h q).val (erase t Y x y)) =
    raise (chirp q x y • P) t.area (1 : Sq (Digit.Pool I Y b)) := by
  rw [←raise_smul,←raise_sub,local_chirp,raise_smul]
end Marker
end
end Sharp

/-! # A family of marked row sets with a large identity submatrix -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {m l : ℕ}

namespace Marker
open Walsh Majority
variable [Fintype I] [DecidableEq I] {h : ℕ}
open Cluster
open scoped Classical

structure Family (I : Type) [Fintype I] [DecidableEq I] (h : ℕ) where
  Id : Type
  [fo : Fintype Id]
  [do' : DecidableEq Id]
  pick : Id → Placement I h
  count : Fintype.card Id ≤ 2^h
  Source : Type
  [fs : Fintype Source]
  [ds : DecidableEq Source]
  src : Source ↪ Bits I
  dst : Source ↪ Bits I
  bound : Fintype.card (Bits I) ≤ 10000 * Fintype.card Source
  isolate : (∑ j, rise (pick j).area).submatrix dst src = (1 : Sq Source)

attribute [instance] Family.fo Family.do' Family.fs Family.ds

def line (hh : 1 ≤ h) (i : ℕ) : Fin h := ⟨i%h, Nat.mod_lt i hh⟩

def pick (hh : 1 ≤ h) (f : Choice h) : Placement (Slot h) h where
  row i := (line hh i,f (line hh i))
  inj i j hi hj e := by
    have u := congrArg (fun z : Slot h => z.1.val) e
    simpa [line,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using u

theorem pick_area (hh : 1 ≤ h) (f : Choice h) (i : Slot h) :
    i ∈ (pick hh f).area ↔ i.2 = f i.1 := by
  constructor
  · intro a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    rfl
  · intro e
    have l : line hh i.1.val = i.1 := Fin.ext (Nat.mod_eq_of_lt i.1.isLt)
    exact mem_image.mpr ⟨i.1.val,mem_range.mpr i.1.isLt,Prod.ext l ((congrArg f l).trans e.symm)⟩

theorem pick_eq (hh : 1 ≤ h) (f : Choice h) (x y : Bits (Slot h)) :
    rise (pick hh f).area y x = if Move f x y then 1 else 0 := by
  rw [rise_apply]
  simp only [pick_area,Move]
  split
  · exact (ite_eq_left (by assumption)).symm
  · exact (ite_eq_right (by assumption)).symm

theorem exposed (hh : 1 ≤ h) (p : Isolation h Bit) :
    (∑ j : p.family, rise (pick hh j.val).area).submatrix p.target Subtype.val =
      (1 : Sq p.source) := by
  ext x y
  rw [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.one_apply]
  simp_rw [pick_eq]
  by_cases e : x=y
  · subst x
    rw [sum_eq_single (p.active y)]
    · rw [ite_eq_left (p.good y),ite_eq_left rfl]
    · intro j _ ne
      rw [ite_eq_right (fun m => ne (Subtype.ext (p.unique _ _ _ j.property m).2))]
    · simp
  · rw [ite_eq_right e]
    apply sum_eq_zero
    intro j _
    exact ite_eq_right (fun m => e (p.unique _ _ _ j.property m).1.symm)

theorem obtain_family (hh : 1 ≤ h) : Nonempty (Family (Slot h) h) := by
  obtain ⟨p⟩ := binary hh
  exact ⟨{Id := p.family, pick := fun j => pick hh j.val,
          count := by simpa [ZMod.card] using p.count
          Source := p.source, src := Function.Embedding.subtype _, dst := p.target,
          bound := by simpa using p.bound
          isolate := exposed hh p}⟩
end Marker
end
end Sharp

/-! # The return, slice and forward products in the digit register -/
namespace Sharp
open Finset
noncomputable section

variable {Y I J : Type}

namespace Marker
open Walsh Majority
variable [Fintype I] [DecidableEq I]
open Digit Cell Binary
variable [Fintype Y] [DecidableEq Y]

variable {U : J → Finset I}
variable (p : Packing U Y)

def send (j : J) (d : Cut (U j) Y) : Sq (I → Y) :=
  wire (p.slice j) * (wire (plug d)).transpose

def back (j : J) (a : Cut (U j) Y) : Sq (I → Y) :=
  wire (plug a) * (wire (p.slice j)).transpose

def slice (j : J) : Sq (I → Y) := wire (p.slice j) * (wire (p.slice j)).transpose

theorem back_sparse (j : J) (a : Cut (U j) Y) : Sparse (back p j a) 1 :=
  (wire.sparse _).mul (wire.sparse _).transpose

theorem send_sparse (j : J) (d : Cut (U j) Y) : Sparse (send p j d) 1 :=
  (wire.sparse _).mul (wire.sparse _).transpose

theorem back_slice_ne {j k : J} (ne : j ≠ k) (a : Cut (U j) Y) :
    back p j a * slice p k = 0 := by
  unfold back slice
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (wire (p.slice j)).transpose,
    wire.disjoint _ _ (p.distinct ne),Matrix.zero_mul,Matrix.mul_zero]

theorem back_slice (j : J) (a : Cut (U j) Y) :
    back p j a * slice p j = back p j a := by
  unfold back slice
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (wire (p.slice j)).transpose,
    wire.left,Matrix.one_mul]

theorem back_send_ne {j k : J} (ne : j ≠ k) (a : Cut (U j) Y) (d : Cut (U k) Y) :
    back p j a * send p k d = 0 := by
  unfold back send
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (wire (p.slice j)).transpose,
    wire.disjoint _ _ (p.distinct ne),Matrix.zero_mul,Matrix.mul_zero]

theorem back_send (j : J) (a d : Cut (U j) Y) :
    back p j a * send p j d = part a d := by
  unfold back send part
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (wire (p.slice j)).transpose,
    wire.left,Matrix.one_mul]
end Marker
end
end Sharp

/-! # Factoring the full correction through disjoint packed slices -/
namespace Sharp
open Finset
noncomputable section

variable {Y Z I J : Type}

namespace Marker
open Walsh Majority
variable [Fintype I] [DecidableEq I]
open Digit Cell Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z]

variable [Fintype J] {U : J → Finset I}
variable (p : Packing U Y) (S : J → Finset I) (P : J → Sq C)
    (F : ∀ j, Cut (U j) Y → Sq Z)

def forward (C : Type) [DecidableEq C] :=
  ∑ j, ∑ d, atom (1 : Sq C) (rise (S j)) (send p j d) (F j d)

def backward (C : Type) [DecidableEq C] :=
  ∑ j, ∑ a, atom (1 : Sq C) (rise (S j)) (back p j a) (F j a)

def middle (Z : Type) [DecidableEq Z] :=
  ∑ j, atom (P j) (flip (S j)) (slice p j) (1 : Sq Z)

def correction := ∑ j, ∑ a, ∑ d, atom (P j) (rise (S j)) (part a d) (F j a * F j d)

theorem match_back (j : J) (a : Cut (U j) Y) :
    atom (1 : Sq C) (rise (S j)) (back p j a) (F j a) * middle p S P Z =
    atom (P j) (rise (S j)*flip (S j)) (back p j a) (F j a) := by
  unfold middle
  rw [mul_sum,sum_eq_single j]
  · rw [atom_mul,back_slice,one_mul,mul_one]
  · intro i _ ne
    rw [atom_mul,back_slice_ne p (Ne.symm ne)]
    simp [atom]
  · simp
omit [DecidableEq Z] in
theorem match_forward (j : J) (a : Cut (U j) Y) :
    atom (P j) (rise (S j)*flip (S j)) (back p j a) (F j a) * forward p S F C =
    ∑ d, atom (P j) (rise (S j)) (part a d) (F j a * F j d) := by
  unfold forward
  rw [mul_sum,sum_eq_single j]
  · rw [mul_sum]
    apply sum_congr rfl
    intro d _
    rw [atom_mul,back_send,reverse,mul_one]
  · intro i _ ne
    rw [mul_sum]
    apply sum_eq_zero
    intro d _
    rw [atom_mul,back_send_ne p (Ne.symm ne)]
    simp [atom]
  · simp

theorem sandwich :
    backward p S F C * middle p S P Z * forward p S F C = correction S P F := by
  unfold backward correction
  simp only [sum_mul,match_back,match_forward]
end Marker
end
end Sharp
