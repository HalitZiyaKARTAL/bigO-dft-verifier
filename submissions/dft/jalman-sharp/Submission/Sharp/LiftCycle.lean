import Submission.Sharp.ActionWeight
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Submission.Sharp.SparseOps

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Permutation matrices and small exceptional rectangles -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {X Y : Type} [DecidableEq X] {b c : ℕ}
  {M N : Matrix X X ℚ} {P Q : Equiv.Perm X}

def perm (P : Equiv.Perm X) : Matrix X X ℚ :=
  Matrix.of fun x y => if x = P y then 1 else 0

theorem perm_apply (P : Equiv.Perm X) (x y : X) :
    perm P x y = if x = P y then 1 else 0 := rfl

theorem perm_alt (P : Equiv.Perm X) (x y : X) :
    perm P x y = if y = P.symm x then 1 else 0 := by
  simp only [perm_apply,P.eq_symm_apply,show x = P y ↔ P y = x from eq_comm]

@[simp] theorem perm_one : perm (1 : Equiv.Perm X) = 1 := by
  ext i j
  rw [perm_apply,Matrix.one_apply,Equiv.Perm.one_apply]

def Close (M : Matrix X X ℚ) (P : Equiv.Perm X) (b : ℕ) :=
  ∃ R C : Finset X, R.card ≤ b ∧ C.card ≤ b ∧
    ∀ i j, i ∉ R ∨ j ∉ C → M i j = perm P i j

theorem close_one : Close (1 : Matrix X X ℚ) 1 b :=
  ⟨∅,∅,by simp,by simp,by simp⟩
variable [Fintype X]

theorem perm_mul (P : Equiv.Perm X) (A : Matrix X Y ℚ) (i : X) (j : Y) :
    (perm P * A) i j = A (P.symm i) j := by
  simp [Matrix.mul_apply,perm_alt]

theorem mul_perm (P : Equiv.Perm X) (A : Matrix Y X ℚ) (i : Y) (j : X) :
    (A * perm P) i j = A i (P j) := by
  simp [Matrix.mul_apply,perm_apply]

theorem perm_comp (P Q : Equiv.Perm X) : perm (P*Q) = perm P * perm Q := by
  ext i j
  rw [mul_perm,perm_apply,perm_apply,Equiv.Perm.mul_apply]

theorem Close.mul (h : Close M P b) (u : Close N Q c) : Close (M*N) (P*Q) (b+c) := by
  obtain ⟨R,C,r,s,f⟩ := h
  obtain ⟨V,W,v,w,g⟩ := u
  refine ⟨R ∪ V.image P,C.image Q.symm ∪ W,?_,?_,?_⟩
  · exact (card_union_le ..).trans (Nat.add_le_add r (card_image_le.trans v))
  · exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans s) w)
  intro i j e
  rw [perm_comp]
  rcases e with e|e
  · have a : i ∉ R := fun t => e (mem_union_left _ t)
    have d : P.symm i ∉ V := fun t =>
      e (mem_union_right _ (mem_image.mpr ⟨_,t,P.apply_symm_apply i⟩))
    calc
      _ = (perm P * N) i j := sum_congr rfl fun x _ => congrArg (· * N x j) (f i x (Or.inl a))
      _ = _ := by rw [perm_mul,perm_mul,g _ _ (Or.inl d)]
  · have a : j ∉ W := fun t => e (mem_union_right _ t)
    have d : Q j ∉ C := fun t =>
      e (mem_union_left _ (mem_image.mpr ⟨_,t,Q.symm_apply_apply j⟩))
    calc
      _ = (M * perm Q) i j := sum_congr rfl fun x _ => congrArg (M i x * ·) (g x j (Or.inr a))
      _ = _ := by rw [mul_perm,mul_perm,f _ _ (Or.inr d)]

theorem Close.inverse (h : Close M P b) (a : M*N=1) (d : N*M=1) : Close N P⁻¹ b := by
  obtain ⟨R,C,r,s,f⟩ := h
  refine ⟨R.image P.symm,C.image P,card_image_le.trans r,card_image_le.trans s,?_⟩
  intro i j e
  rcases e with e|e
  · have t : P i ∉ R := fun q => e (mem_image.mpr ⟨_,q,P.symm_apply_apply i⟩)
    have u : (M*N) (P i) j = (perm P * N) (P i) j :=
      sum_congr rfl fun x _ => congrArg (· * N x j) (f (P i) x (Or.inl t))
    rw [perm_mul,P.symm_apply_apply,a,Matrix.one_apply] at u
    rw [← u,perm_alt]
    change (if P i = j then (1:ℚ) else 0) = if j = P i then 1 else 0
    simp only [show P i = j ↔ j = P i from eq_comm]
  · have t : P.symm j ∉ C := fun q => e (mem_image.mpr ⟨_,q,P.apply_symm_apply j⟩)
    have u : (N*M) i (P.symm j) = (N * perm P) i (P.symm j) :=
      sum_congr rfl fun x _ => congrArg (N i x * ·) (f x (P.symm j) (Or.inr t))
    rw [mul_perm,P.apply_symm_apply,d,Matrix.one_apply] at u
    rw [← u,perm_apply]
    rfl
end Lift
end
end Sharp

/-! # A Pascal basis for a sparse correction to a cyclic shift

Write the columns of Pascal's triangle as powers of a single unipotent
shift applied to the first coordinate. Group the coefficients of the
annihilating binomial in blocks of length L, adding each block to the
basis vectors only after an entire path of length L. Thus the change
to a cyclic step is confined to L inputs and L outputs.
-/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L : ℕ}

def coefficient (k r : ℕ) : ℚ := (-1:ℚ)^(k-r) * k.choose r

theorem vanishing {j : ℕ} (hj : j < k) :
    ∑ r ∈ range (k+1), coefficient k r * r.choose j = 0 := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ k+1)]
  have z : ∑ r ∈ range j, coefficient k r * r.choose j = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hr),Nat.cast_zero,mul_zero]
  rw [z,zero_add,sum_Ico_eq_sum_range,show k+1-j = k-j+1 by omega]
  calc
    _ = (k.choose j : ℚ) * ((1:ℚ)+(-1))^(k-j) := by
      rw [add_pow,mul_sum]
      apply sum_congr rfl
      intro i _
      have e : (k.choose (j+i) : ℚ) * (j+i).choose j = k.choose j * ((k-j).choose i : ℚ) := by
        exact_mod_cast (show k.choose (j+i) * (j+i).choose j = k.choose j * (k-j).choose i by
          rw [Nat.choose_mul (Nat.le_add_right j i),Nat.add_sub_cancel_left])
      rw [coefficient,mul_assoc,e,Nat.sub_add_eq]
      ring
    _ = 0 := by simp [zero_pow (by omega : k-j ≠ 0)]

def pascal (k m : ℕ) : ZMod k → ℚ := fun i => m.choose i.val

def segment (L r : ℕ) := r-r%L

def column (k L m : ℕ) : ZMod k → ℚ :=
  pascal k m + ∑ r ∈ range k, if k ≤ segment L r + m then
    coefficient k r • pascal k (r+m-k) else 0

theorem column_end [NeZero k] : column k L k = 0 := by
  funext i
  have h := vanishing (ZMod.val_lt i)
  rw [sum_range_succ] at h
  simp [column,Finset.sum_apply,pascal]
  simpa [add_comm,coefficient] using h

theorem column_upper {m : ℕ} {i : ZMod k} (h : m ≤ i.val) :
    column k L m i = pascal k m i := by
  rw [column,Pi.add_apply,Finset.sum_apply,add_eq_left]
  refine sum_eq_zero fun r hr => ?_
  have hr' := mem_range.mp hr
  split
  · simp [pascal,Nat.choose_eq_zero_of_lt (show r+m-k < i.val by unfold segment at *; omega)]
  · rfl
end Cycle
end
end Sharp

/-! # The unipotent shift and the block Pascal basis -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L : ℕ}
variable [NeZero k]
open Matrix

abbrev Mat (k : ℕ) := Matrix (ZMod k) (ZMod k) ℚ

def lower (k : ℕ) : Mat k :=
  Matrix.of fun i j => if 0 < i.val then (if j = ↑(i.val-1) then 1 else 0) else 0

def jordan (k : ℕ) : Mat k := 1 + lower k

theorem lower_apply (v : ZMod k → ℚ) (i : ZMod k) :
    (lower k *ᵥ v) i = if 0 < i.val then v (↑(i.val-1)) else 0 := by
  by_cases p : 0 < i.val <;>
    simp only [mulVec,dotProduct,lower,of_apply,p,ite_true,ite_false] <;> simp

theorem jordan_step (m : ℕ) : jordan k *ᵥ pascal k m = pascal k (m+1) := by
  rw [jordan,add_mulVec,one_mulVec]
  funext i
  rw [Pi.add_apply,lower_apply]
  by_cases p : 0 < i.val
  · have q := ZMod.val_lt i
    rw [ite_eq_left p,pascal,pascal,pascal,ZMod.val_natCast_of_lt (by omega : i.val-1<k)]
    have e := Nat.choose_succ_succ m (i.val-1)
    rw [show (i.val-1).succ = i.val by omega] at e
    rw [e,Nat.cast_add,add_comm]
  · simp [pascal,Nat.eq_zero_of_not_pos p]

theorem jordan_good (i j : ZMod k) (le : i.val ≤ j.val) :
    jordan k i j = if i = j then 1 else 0 := by
  have z : lower k i j = 0 := by
    by_cases p : 0 < i.val
    · have q := ZMod.val_lt i
      have h : j ≠ ↑(i.val-1) := by
        intro e
        rw [e,ZMod.val_natCast_of_lt (by omega : i.val-1<k)] at le
        omega
      simp only [lower,of_apply,p,ite_true,h,ite_false]
    · simp only [lower,of_apply,p,ite_false]
  rw [jordan,Matrix.add_apply,z,add_zero,one_apply]

def basis (k L : ℕ) : Mat k := Matrix.of fun i j => column k L j.val i
omit [NeZero k] in
theorem basis_col (j : ZMod k) : (basis k L).col j = column k L j.val := rfl

theorem basis_good (i j : ZMod k) (le : j.val ≤ i.val) :
    basis k L i j = if i = j then 1 else 0 := by
  rw [basis,of_apply,column_upper le,pascal]
  by_cases eq : i=j
  · simp [eq]
  have t : j.val < i.val := lt_of_le_of_ne le (fun h => eq (ZMod.val_injective _ h.symm))
  simp [Nat.choose_eq_zero_of_lt t,eq]

theorem det_basis : (basis k L).det = 1 := by
  let _ : LinearOrder (ZMod k) := LinearOrder.lift' ZMod.val (ZMod.val_injective _)
  have u : (basis k L).IsUpperTriangular := by
    intro i j h
    have h' : j.val < i.val := h
    rw [basis_good i j h'.le,ite_eq_right (fun e => h'.ne (congrArg ZMod.val e.symm))]
  rw [det_of_isUpperTriangular u]
  exact prod_eq_one fun i _ => by rw [basis_good _ _ le_rfl,ite_eq_left rfl]

theorem det_jordan : (jordan k).det = 1 := by
  let _ : LinearOrder (ZMod k) := LinearOrder.lift' ZMod.val (ZMod.val_injective _)
  have u : (jordan k).IsLowerTriangular := by
    intro i j h
    have h' : i.val < j.val := h
    rw [jordan_good i j h'.le,ite_eq_right (fun e => h'.ne (congrArg ZMod.val e))]
  rw [det_of_isLowerTriangular _ u]
  exact prod_eq_one fun i _ => by rw [jordan_good _ _ le_rfl,ite_eq_left rfl]
end Cycle
end
end Sharp

/-! # Connection coefficients between successive paths -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L : ℕ}
open Matrix

theorem segment_eq (L r : ℕ) : segment L r = (r/L)*L := by
  have h := Nat.div_add_mod r L
  rw [mul_comm] at h
  unfold segment
  omega

theorem segment_bound (eq : k = L*L) (pos : 0 < L) {r : ℕ} (hr : r < k) :
    segment L r + L ≤ k := by
  have v : r/L < L := (Nat.div_lt_iff_lt_mul pos).mpr (eq ▸ hr)
  rw [segment_eq,← Nat.succ_mul,eq]
  exact Nat.mul_le_mul_right _ v

theorem column_start (eq : k = L*L) {m : ℕ} (hm : m < L) :
    column k L m = pascal k m := by
  rw [column,add_eq_left]
  apply sum_eq_zero
  intro r hr
  have v := segment_bound eq (by omega) (mem_range.mp hr)
  rw [ite_eq_right (by omega)]

def kick (k L m : ℕ) : ZMod k → ℚ :=
  ∑ r ∈ range k, if k = segment L r + (m+1) then
    coefficient k r • pascal k (r%L) else 0

theorem column_step [NeZero k] (m : ℕ) :
    column k L (m+1) = jordan k *ᵥ column k L m + kick k L m := by
  rw [column,column,kick,mulVec_add,jordan_step,mulVec_sum,add_assoc,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  by_cases le : k ≤ segment L r + m
  · have le' : k ≤ segment L r + (m+1) := by omega
    have lt : k ≠ segment L r + (m+1) := by omega
    have u : segment L r ≤ r := Nat.sub_le ..
    rw [ite_eq_left le',ite_eq_left le,ite_eq_right lt,add_zero,mulVec_smul,jordan_step,
      show r+(m+1)-k = r+m-k+1 by omega]
  · by_cases eq : k = segment L r + (m+1)
    · have t : r%L ≤ r := Nat.mod_le ..
      have u : r+(m+1)-k = r%L := by unfold segment at *; omega
      rw [ite_eq_left eq.le,ite_eq_right le,ite_eq_left eq,mulVec_zero,zero_add,u]
    · rw [ite_eq_right (show ¬k ≤ segment L r + (m+1) by omega),ite_eq_right le,
        ite_eq_right eq,mulVec_zero,zero_add]

def feedback (k L m : ℕ) : ZMod k → ℚ :=
  ∑ r ∈ range k, if k = segment L r + (m+1) then
    coefficient k r • (Pi.single (↑(r%L) : ZMod k) (1:ℚ) : ZMod k → ℚ) else 0

theorem basis_feedback [NeZero k] (eq : k = L*L) (pos : 0 < L) (m : ℕ) :
    basis k L *ᵥ feedback k L m = kick k L m := by
  rw [feedback,kick,mulVec_sum]
  refine sum_congr rfl fun r _ => ?_
  have v := Nat.mod_lt r pos
  have u : L ≤ k := by rw [eq]; exact Nat.le_mul_of_pos_right _ pos
  by_cases p : k = segment L r + (m+1)
  · rw [ite_eq_left p,ite_eq_left p,mulVec_smul,mulVec_single_one,basis_col,
      ZMod.val_natCast_of_lt (v.trans_le u),column_start eq v]
  · rw [ite_eq_right p,ite_eq_right p,mulVec_zero]
end Cycle
end
end Sharp

/-! # Conjugacy of the corrected shift to a single Jordan block -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L : ℕ}
variable [NeZero k]
open Matrix Lift

def cyclic (k : ℕ) (t : ℤ) : Equiv.Perm (ZMod k) := Equiv.addRight (t : ZMod k)

def next (j : ZMod k) : ZMod k → ℚ :=
  if j.val+1 < k then Pi.single (↑(j.val+1) : ZMod k) 1 else 0

theorem cyclic_one (j : ZMod k) : cyclic k 1 j = ↑(j.val+1) := by
  change j + ((1:ℤ) : ZMod k) = _
  rw [Int.cast_one,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]

theorem basis_next (j : ZMod k) :
    basis k L *ᵥ next j = column k L (j.val+1) := by
  by_cases u : j.val+1 < k
  · rw [next,ite_eq_left u,mulVec_single_one,basis_col,ZMod.val_natCast_of_lt u]
  · have e : j.val+1 = k := by have := ZMod.val_lt j; omega
    rw [next,ite_eq_right u,mulVec_zero,e,column_end]

def corrected (k L : ℕ) [NeZero k] : Mat k :=
  Matrix.of fun i j => (next j - feedback k L j.val) i

theorem corrected_col (j : ZMod k) :
    (corrected k L).col j = next j - feedback k L j.val := rfl

theorem conjugate (eq : k = L*L) (pos : 0 < L) :
    basis k L * corrected k L = jordan k * basis k L := by
  ext i j
  change (basis k L *ᵥ (corrected k L).col j) i = (jordan k *ᵥ (basis k L).col j) i
  rw [corrected_col,mulVec_sub,basis_feedback eq pos,basis_next,column_step,
    add_sub_cancel_right,basis_col]

theorem det_corrected (eq : k = L*L) (pos : 0 < L) : (corrected k L).det = 1 := by
  have h := congrArg Matrix.det (conjugate eq pos)
  rwa [det_mul,det_mul,det_basis,det_jordan,one_mul,one_mul] at h

theorem conjugate_fwd (eq : k = L*L) (pos : 0 < L) :
    basis k L * corrected k L * (basis k L)⁻¹ = jordan k := by
  rw [conjugate eq pos,mul_assoc,Matrix.mul_nonsing_inv _ (by rw [det_basis]; exact isUnit_one),
    mul_one]

theorem conjugate_inv (eq : k = L*L) (pos : 0 < L) :
    basis k L * (corrected k L)⁻¹ * (basis k L)⁻¹ = (jordan k)⁻¹ := by
  have u : IsUnit (jordan k).det := by rw [det_jordan]; exact isUnit_one
  have v : IsUnit (corrected k L).det := by rw [det_corrected eq pos]; exact isUnit_one
  have r : IsUnit (basis k L).det := by rw [det_basis]; exact isUnit_one
  calc
    _ = (jordan k)⁻¹ * (jordan k * basis k L) * (corrected k L)⁻¹ * (basis k L)⁻¹ := by
      rw [← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]
    _ = _ := by
      rw [← conjugate eq pos,← mul_assoc,mul_assoc _ (corrected k L),
        Matrix.mul_nonsing_inv _ v,mul_one,mul_assoc,Matrix.mul_nonsing_inv _ r,mul_one]
end Cycle
end
end Sharp

/-! # Exceptional input and output labels of a cyclic step -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L b : ℕ}
variable [NeZero k]
open Matrix Lift

def inputs (k L : ℕ) : Finset (ZMod k) :=
  (range L).image fun u => ↑(k-(u*L+1))

def outputs (k L : ℕ) : Finset (ZMod k) :=
  (range L).image fun t : ℕ => (↑t : ZMod k)

theorem input_terminal (pos : 0 < L) {j : ZMod k} (h : j.val+1 = k) :
    j ∈ inputs k L := by
  refine mem_image.mpr ⟨0,mem_range.mpr pos,?_⟩
  rw [zero_mul,show k-(0+1) = j.val by omega,ZMod.natCast_zmod_val]

theorem input_link (eq : k = L*L) (pos : 0 < L) {j : ZMod k}
    {r : ℕ} (hr : r < k) (u : k = segment L r + (j.val+1)) : j ∈ inputs k L := by
  have b : r / L < L := (Nat.div_lt_iff_lt_mul pos).mpr (eq ▸ hr)
  refine mem_image.mpr ⟨r/L,mem_range.mpr b,?_⟩
  rw [← segment_eq,show k-(segment L r+1) = j.val by omega,ZMod.natCast_zmod_val]

theorem zero_feedback_column (eq : k = L*L) (pos : 0 < L) {j : ZMod k}
    (out : j ∉ inputs k L) : feedback k L j.val = 0 := by
  refine sum_eq_zero fun r hr => ?_
  exact ite_eq_right fun u => out (input_link eq pos (mem_range.mp hr) u)
omit [NeZero k] in
theorem zero_feedback_row (pos : 0 < L) {i : ZMod k} (out : i ∉ outputs k L) (m : ℕ) :
    feedback k L m i = 0 := by
  rw [feedback,Finset.sum_apply]
  refine sum_eq_zero fun r _ => ?_
  have h : i ≠ ↑(r%L) := fun w => out (mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt r pos),w.symm⟩)
  split
  · rw [Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
  · rfl

theorem off_terminal (i j : ZMod k) (small : j.val+1 < k) :
    next j i = perm (cyclic k 1) i j := by
  rw [next,ite_eq_left small,perm_apply,cyclic_one,Pi.single_apply]

theorem outside_row (pos : 0 < L) {i : ZMod k} (out : i ∉ outputs k L) (j : ZMod k) :
    next j i = perm (cyclic k 1) i j := by
  by_cases p : j.val+1 < k
  · exact off_terminal i j p
  · have v := ZMod.val_lt j
    have neq : i ≠ ↑(0:ℕ) := fun h => out (mem_image.mpr ⟨0,mem_range.mpr pos,h.symm⟩)
    rw [Nat.cast_zero] at neq
    rw [next,ite_eq_right p,perm_apply,cyclic_one,show j.val+1=k by omega,
      ZMod.natCast_self,ite_eq_right neq]
    rfl

theorem corrected_close (eq : k = L*L) (pos : 0 < L) :
    Close (corrected k L) (cyclic k 1) L := by
  refine ⟨outputs k L,inputs k L,card_image_le.trans_eq (card_range _),
    card_image_le.trans_eq (card_range _),?_⟩
  intro i j out
  rw [corrected,of_apply,Pi.sub_apply]
  rcases out with out|out
  · rw [zero_feedback_row pos out,sub_zero,outside_row pos out]
  · have v := ZMod.val_lt j
    have u : j.val+1 ≠ k := fun h => out (input_terminal pos h)
    rw [zero_feedback_column eq pos out,Pi.zero_apply,sub_zero,off_terminal _ _ (by omega)]
end Cycle
end
end Sharp

/-! # A common triangular basis for the corrected steps -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L b : ℕ}
variable [NeZero k]
open Matrix Lift

def Unitri (u : Mat k) : Prop :=
  ∀ i j, i.val ≤ j.val → u i j = if i = j then 1 else 0

theorem jordan_inverse (i j : ZMod k) (le : i.val ≤ j.val) :
    (jordan k)⁻¹ i j = if i=j then 1 else 0 := by
  induction i using WellFounded.induction (measure (fun x : ZMod k => x.val)).wf with
  | h i ih =>
    have u : IsUnit (jordan k).det := by rw [det_jordan]; exact isUnit_one
    have z : (jordan k *ᵥ ((jordan k)⁻¹).col j) i = if i=j then 1 else 0 := by
      change (jordan k * (jordan k)⁻¹) i j = _
      rw [Matrix.mul_nonsing_inv _ u,Matrix.one_apply]
    change (((1:Mat k)+lower k) *ᵥ ((jordan k)⁻¹).col j) i = _ at z
    rw [add_mulVec,one_mulVec,Pi.add_apply,lower_apply] at z
    have e : (if 0 < i.val then ((jordan k)⁻¹).col j (↑(i.val-1)) else 0) = 0 := by
      split
      next p =>
        have q := i.val_lt
        have v : (↑(i.val-1) : ZMod k).val < i.val := by
          rw [ZMod.val_natCast_of_lt (by omega : i.val - 1 < k)]
          omega
        have neq : (↑(i.val-1) : ZMod k) ≠ j := fun r => (v.trans_le le).ne (congrArg ZMod.val r)
        change (jordan k)⁻¹ _ j = 0
        rw [ih _ v (v.le.trans le),ite_eq_right neq]
      · rfl
    rw [e,add_zero] at z
    exact z

theorem Unitri.mul {M N : Mat k} (h : Unitri M) (g : Unitri N) : Unitri (M*N) := by
  intro i j le
  rw [Matrix.mul_apply,sum_eq_single i]
  · rw [h i i le_rfl,ite_eq_left rfl,one_mul,g i j le]
  · intro r _ neq
    by_cases p : i.val ≤ r.val
    · rw [h i r p,ite_eq_right (Ne.symm neq),zero_mul]
    · have t : r.val < j.val := by omega
      have ne : r ≠ j := fun e => t.ne (congrArg ZMod.val e)
      rw [g r j t.le,ite_eq_right ne,mul_zero]
  · simp

def frame (k L : ℕ) [NeZero k] : Flag (ZMod k) where
  U := basis k L
  V := (basis k L)⁻¹
  uv := Matrix.mul_nonsing_inv _ (by rw [det_basis]; exact isUnit_one)
  vu := Matrix.nonsing_inv_mul _ (by rw [det_basis]; exact isUnit_one)
  rank := ZMod.val
  len := k
  lt := ZMod.val_lt

def Aligned (L : ℕ) (A : Mat k) :=
  Unitri ((frame k L).U * A * (frame k L).V)

theorem aligned_one : Aligned L (1 : Mat k) := by
  rw [Aligned,mul_one,(frame k L).uv]
  exact fun i j _ => Matrix.one_apply

theorem Aligned.mul {M N : Mat k} (a : Aligned L M) (b : Aligned L N) : Aligned L (M*N) := by
  have u := Unitri.mul a b
  rw [mul_assoc,mul_assoc,mul_assoc (frame k L).U N,← mul_assoc (frame k L).V (frame k L).U,
    (frame k L).vu,one_mul] at u
  unfold Aligned
  simpa only [mul_assoc] using u

theorem aligned_pos (eq : k = L*L) (pos : 0 < L) : Aligned L (corrected k L) := by
  change Unitri (basis k L * corrected k L * (basis k L)⁻¹)
  rw [conjugate_fwd eq pos]
  exact jordan_good

theorem aligned_neg (eq : k = L*L) (pos : 0 < L) : Aligned L (corrected k L)⁻¹ := by
  change Unitri (basis k L * (corrected k L)⁻¹ * (basis k L)⁻¹)
  rw [conjugate_inv eq pos]
  exact jordan_inverse
end Cycle
end
end Sharp

/-! # Sparse unipotent approximation of every bounded cyclic shift -/
namespace Sharp
open Finset
noncomputable section
namespace Cycle
variable {k L : ℕ}
variable [NeZero k]
open Matrix Lift
omit [NeZero k] in
theorem cyclic_add (s t : ℤ) : cyclic k (s+t) = cyclic k s * cyclic k t := by
  apply Equiv.ext
  intro i
  change i+((s+t : ℤ) : ZMod k) = i+t+s
  rw [Int.cast_add,← add_assoc,add_right_comm]
omit [NeZero k] in
theorem cyclic_zero : cyclic k 0 = 1 := by
  apply Equiv.ext
  intro i
  change i+((0:ℤ):ZMod k) = i
  simp
omit [NeZero k] in
theorem cyclic_neg (s : ℤ) : cyclic k (-s) = (cyclic k s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cyclic_add,neg_add_cancel,cyclic_zero]

theorem iterate {M : Mat k} {s : ℤ} (a : Aligned L M) (h : Close M (cyclic k s) L)
    (m : ℕ) : Aligned L (M^m) ∧ Close (M^m) (cyclic k ((m:ℤ)*s)) (m*L) := by
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,cyclic_zero]
    exact ⟨aligned_one,close_one⟩
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,cyclic_add,Nat.succ_mul]
    exact ⟨ih.1.mul a,ih.2.mul h⟩

def step (k L : ℕ) [NeZero k] (t : ℤ) :=
  if 0 ≤ t then (corrected k L)^t.natAbs else ((corrected k L)⁻¹)^t.natAbs

theorem step_spec (eq : k = L*L) (pos : 0 < L) (t : ℤ) :
    Aligned L (step k L t) ∧ Close (step k L t) (cyclic k t) (t.natAbs*L) := by
  unfold step
  split
  next p =>
    have u := iterate (aligned_pos eq pos) (corrected_close eq pos) t.natAbs
    rwa [mul_one,show (t.natAbs:ℤ) = t by omega] at u
  next p =>
    have v : IsUnit (corrected k L).det := by rw [det_corrected eq pos]; exact isUnit_one
    have u := (corrected_close eq pos).inverse (Matrix.mul_nonsing_inv _ v)
      (Matrix.nonsing_inv_mul _ v)
    rw [← cyclic_neg] at u
    have e := iterate (aligned_neg eq pos) u t.natAbs
    rwa [mul_neg_one,show -(t.natAbs:ℤ) = t by omega] at e
end Cycle
end
end Sharp
