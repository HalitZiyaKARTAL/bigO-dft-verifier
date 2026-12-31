import Submission.Sharp.ClockWrap
import Submission.Sharp.SparseOps
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-! # Inverses respect a flag
This argument uses only the ranks, and allows several blocks at one rank. -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X} {s : ℕ}
variable {I : Type} [DecidableEq I] [Fintype I]
  {F : Flag I} {M : Mat (I × X)}

def slice (x : I × X → ℚ) (i : I) : X → ℚ := fun j => x (i,j)
omit [DecidableEq X] [DecidableEq I] in
theorem slice_mul (B : Mat (I × X)) (x : I × X → ℚ) (i : I) :
    slice (B *ᵥ x) i = ∑ j, (block B i j) *ᵥ (slice x j) := by
  funext u
  simp [slice,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply]

theorem slice_zero (h : F.Spec M A) (unit : IsUnit A) {x : I × X → ℚ} (hx : M *ᵥ x = 0)
    (i : I) : slice ((F.U ⊗ₖ (1 : Mat X)) *ᵥ x) i = 0 := by
  let y := (F.U ⊗ₖ (1 : Mat X)) *ᵥ x
  have e : ∀ j, ∑ k, (F.change M j k) *ᵥ slice y k = 0 := by
    intro j
    simp_rw [Flag.change_eq,← slice_mul]
    simp only [y,← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec x,← Matrix.mul_kronecker_mul,F.vu,Matrix.one_mul,
      Matrix.one_kronecker_one,Matrix.one_mulVec,hx,Matrix.mulVec_zero]
    rfl
  suffices ∀ d : ℕ, ∀ j, F.rank j ≤ d → slice y j = 0 from this _ i le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j le
    have s := e j
    rw [sum_eq_single_of_mem j (mem_univ _),h.diag] at s
    · exact (Matrix.mulVec_injective_iff_isUnit.mpr unit) (s.trans (Matrix.mulVec_zero _).symm)
    intro k _ ne
    by_cases r : F.rank j ≤ F.rank k
    · rw [h.off r ne.symm,Matrix.zero_mulVec]
    rw [ih (F.rank k) (by omega) k le_rfl,Matrix.mulVec_zero]

theorem flagged_unit (h : F.Spec M A) (unit : IsUnit A) : IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  have z : (F.U ⊗ₖ (1 : Mat X)) *ᵥ (x-y) = 0 := by
    funext ⟨i,j⟩
    exact congrFun (slice_zero h unit (x:=x-y) (by rw [Matrix.mulVec_sub,e,sub_self]) i) j
  apply sub_eq_zero.mp
  have q := congrArg (Matrix.mulVec (F.V ⊗ₖ (1 : Mat X))) z
  rwa [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,F.vu,Matrix.one_mul,
    Matrix.one_kronecker_one,Matrix.one_mulVec,Matrix.mulVec_zero] at q
omit [Fintype X] in
theorem change_one (F : Flag I) (i j : I) :
    F.change (1 : Mat (I × X)) i j = if i = j then 1 else 0 := by
  simpa only [Matrix.one_kronecker_one] using F.change_copy (1 : Mat X) i j

theorem flagged_inverse (h : F.Spec M A) (unit : IsUnit A) : F.Spec M⁻¹ A⁻¹ := by
  have prod := M.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det M).mp (flagged_unit h unit))
  have eq (i j : I) :
      ∑ k, F.change M i k * F.change M⁻¹ k j = if i = j then 1 else 0 := by
    rw [← Flag.change_mul,prod,change_one]
  suffices ∀ d : ℕ, ∀ i j, F.rank i ≤ d → F.rank i ≤ F.rank j →
      F.change M⁻¹ i j = if i = j then A⁻¹ else 0 from fun i j => this _ i j le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j lo le
    have e := eq i j
    rw [sum_eq_single_of_mem i (mem_univ _),h.diag] at e
    · have u := A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det A).mp unit)
      rw [← Matrix.one_mul (F.change _ _ _),← u,Matrix.mul_assoc,e]
      split <;> simp
    intro k _ ne
    by_cases r : F.rank i ≤ F.rank k
    · rw [h.off r ne.symm,Matrix.zero_mul]
    have t : F.rank k < F.rank j := by omega
    rw [ih (F.rank k) (by omega) k j le_rfl t.le,
      ite_eq_right (show k ≠ j by rintro rfl; omega),Matrix.mul_zero]
end
end Sharp.Clock

/-! # Two bases for a packet of coefficients
The binomial matrix maps the powers of t to their expansions in powers
of t-1. In the first basis all but the last column of multiplication by
t are a shift. In the second it is triangular with diagonal one. -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X} {n : ℕ}

def pascal (n : ℕ) : Mat (Fin n) := Matrix.of fun i j => j.val.choose i.val

def step (n : ℕ) : Mat (Fin n) :=
  Matrix.of fun i j => if j.val+1 = i.val then 1 else 0

theorem pascal_det (n : ℕ) : IsUnit (pascal n).det := by
  have tri : (pascal n).IsUpperTriangular := by
    intro i j e
    simp [pascal,Nat.choose_eq_zero_of_lt (show j.val < i.val from e)]
  rw [Matrix.det_of_isUpperTriangular tri]
  simp [pascal]

def packetFlag (n : ℕ) : Flag (Fin n) where
  U := pascal n
  V := (pascal n)⁻¹
  uv := Matrix.mul_nonsing_inv _ (pascal_det n)
  vu := Matrix.nonsing_inv_mul _ (pascal_det n)
  rank := Fin.val
  len := n
  lt := Fin.isLt

def timeFlag (n : ℕ) : Flag (Fin n) where
  U := 1
  V := 1
  uv := one_mul _
  vu := one_mul _
  rank := Fin.val
  len := n
  lt := Fin.isLt

def companion (n : ℕ) : Mat (Fin n) :=
  (packetFlag n).V * ((1+step n) * (packetFlag n).U)

theorem shift_pascal (i j : Fin n) :
    ((1+step n) * pascal n) i j = ((j.val+1).choose i.val : ℚ) := by
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
  by_cases z : i.val = 0
  · simp [pascal,step,z]
  let u : Fin n := ⟨i.val-1,by omega⟩
  have w : u.val+1 = i.val := by dsimp only [u]; omega
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp only [pascal,step,Matrix.of_apply,w,ite_true,one_mul,u,
      Nat.choose_succ_left _ _ (show 0 < i.val by omega),Nat.cast_add]
    exact add_comm _ _
  intro k _ ne
  have b : k.val+1 ≠ i.val := fun eq => ne (Fin.ext (by omega))
  simp [step,b]

theorem companion_step (i j : Fin n) (early : j.val+1 < n) :
    companion n i j = step n i j := by
  let k : Fin n := ⟨_,early⟩
  have h : ((packetFlag n).V * pascal n) i k = (1 : Mat (Fin n)) i k :=
    congrArg (fun M : Mat (Fin n) => M i k) (packetFlag n).vu
  rw [companion,Matrix.mul_apply]
  change (∑ r, (packetFlag n).V i r * ((1+step n) * pascal n) r j) = _
  simp_rw [shift_pascal]
  have e : (∑ r, (packetFlag n).V i r * ((j.val+1).choose r.val : ℚ)) =
      ((packetFlag n).V * pascal n) i k := rfl
  rw [e,h,Matrix.one_apply,step,Matrix.of_apply]
  simp [Fin.ext_iff,k,eq_comm]

def shifted (T : Mat (Fin n)) (P : Mat X) := (1 : Mat (Fin n × X)) - T ⊗ₖ P

theorem shifted_block (F : Flag (Fin n)) (T : Mat (Fin n)) (P : Mat X) (i j : Fin n) :
    F.change (shifted T P) i j =
      (if i = j then 1 else 0) - ((F.U * (T * F.V)) i j) • P := by
  rw [shifted,Flag.change_eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    ← Matrix.mul_kronecker_mul,F.uv,Matrix.one_mul,Matrix.one_kronecker_one,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  ext x y
  simp [Matrix.one_apply]
  split_ifs <;> simp_all [Matrix.one_apply]

theorem ordinary_spec (n : ℕ) (P : Mat X) :
    (timeFlag n).Spec (shifted (step n) P) 1 := by
  intro i j h
  have t : j.val+1 ≠ i.val := by change i.val ≤ j.val at h; omega
  rw [shifted_block]
  simp [timeFlag,step,t]

theorem packet_spec (n : ℕ) (A : Mat X) :
    (packetFlag n).Spec (shifted (companion n) (1-A)) A := by
  intro i j h
  have t : j.val+1 ≠ i.val := by change i.val ≤ j.val at h; omega
  rw [shifted_block,companion,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,(packetFlag n).uv,Matrix.one_mul,Matrix.mul_assoc,
    (packetFlag n).uv,Matrix.mul_one]
  by_cases e : i = j
  · subst j
    simp [step]
  · simp [step,t,e]
end
end Sharp.Clock

/-! # Forward substitution on an open packet of coefficients -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
variable {P : Mat X} {V : Type} [AddCommGroup V] [Module ℚ V]

omit [DecidableEq X] in
theorem step_head (P : Mat X) (v : Fin n × X → V) (i : Fin n) (z : i.val = 0) (x : X) :
    act (step n ⊗ₖ P) v (i,x) = 0 := by
  simp [act,step,z]
omit [DecidableEq X] in
theorem step_tail (P : Mat X) (v : Fin n × X → V) {i j : Fin n}
    (e : j.val+1 = i.val) (x : X) :
    act (step n ⊗ₖ P) v (i,x) = act P (fun y => v (j,y)) x := by
  rw [act,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · simp [act,step,e]
  intro l _ ne
  have b : l.val + 1 ≠ i.val := fun w => ne (Fin.ext (by omega))
  simp [step,b]

theorem forward_eq (P : Mat X) (v : Fin n × X → V) (i : Fin n) (x : X) :
    act (shifted (step n) P)⁻¹ v (i,x) =
      v (i,x) + act (step n ⊗ₖ P) (act (shifted (step n) P)⁻¹ v) (i,x) := by
  let B := shifted (step n) P
  have u : IsUnit B := flagged_unit (ordinary_spec n P) isUnit_one
  have eq := B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det B).mp u)
  have e : B⁻¹ = 1 + (step n ⊗ₖ P) * B⁻¹ := by
    have z : (1 - step n ⊗ₖ P) * B⁻¹ = 1 := eq
    rw [Matrix.sub_mul,Matrix.one_mul] at z
    exact sub_eq_iff_eq_add.mp z
  change act B⁻¹ v (i,x) = v (i,x) + act _ (act B⁻¹ v) (i,x)
  conv_lhs => rw [e,act_add,act_mul]
  congr 1
  simp [act,Matrix.one_apply,ite_smul]

def partialRows (u : Fin n × X → V) (k : ℕ) : Set V :=
  {y | ∃ i : Fin n, i.val < k ∧ ∃ x : X, u (i,x) = y}
end
end Sharp.Clock

/-! # Completing a singular system at linear cost
If a column coordinate can vary in the kernel, fix it by adding its
value to a missing row basis vector. This increases the cost by one,
preserves solvability and refines the solutions on the prior image.
After at most one step per coordinate we have an ordinary inverse. -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X}

def loose (A : Mat X) : Finset X := by
  classical
  exact univ.filter fun i => ∃ x, A *ᵥ x = 0 ∧ x i ≠ 0
omit [DecidableEq X] in
theorem loose_iff (j : X) : j ∈ loose A ↔ ∃ x, A *ᵥ x = 0 ∧ x j ≠ 0 := by
  classical
  simp [loose]

theorem missing_row (bad : ¬ IsUnit A) : ∃ i : X, ∀ x, A *ᵥ x ≠ Pi.single i 1 := by
  by_contra! no
  choose x eq using no
  apply bad
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  refine ⟨∑ i, y i • x i,?_⟩
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul,eq]
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem loose_col (bad : ¬ IsUnit A) : ∃ j, j ∈ loose A := by
  rw [← Matrix.mulVec_injective_iff_isUnit,Function.Injective] at bad
  push Not at bad
  obtain ⟨x,y,e,ne⟩ := bad
  obtain ⟨i,t⟩ := Function.ne_iff.mp ne
  exact ⟨i,(loose_iff i).mpr ⟨x-y,by rw [Matrix.mulVec_sub,e,sub_self],sub_ne_zero.mpr t⟩⟩

theorem extra_term (A : Mat X) (i j : X) (x : X → ℚ) :
    (A + Matrix.single i j 1) *ᵥ x = A *ᵥ x + x j • Pi.single i (1:ℚ) := by
  rw [Matrix.add_mulVec,Matrix.single_mulVec,one_mul]
  funext k
  by_cases e : k = i
  · subst k
    simp
  · simp [e,Function.update_of_ne]

theorem extra_forces {i : X} (miss : ∀ x, A *ᵥ x ≠ Pi.single i 1) (j : X)
    {v x : X → ℚ} (sol : (A + Matrix.single i j 1) *ᵥ x = A *ᵥ v) :
    A *ᵥ x = A *ᵥ v ∧ x j = 0 := by
  rw [extra_term] at sol
  have z : x j = 0 := by
    by_contra ne
    apply miss ((x j)⁻¹ • (v-x))
    rw [Matrix.mulVec_smul,Matrix.mulVec_sub,← sol,add_sub_cancel_left,
      inv_smul_smul₀ ne]
  exact ⟨by simpa [z] using sol,z⟩

theorem extra_solve (i : X) {j : X} (hj : j ∈ loose A) (v : X → ℚ) :
    ∃ w, (A + Matrix.single i j 1) *ᵥ w = A *ᵥ v := by
  obtain ⟨z,hz,ne⟩ := (loose_iff j).mp hj
  refine ⟨v - (v j / z j) • z,?_⟩
  rw [extra_term,Matrix.mulVec_sub,Matrix.mulVec_smul,hz,smul_zero,sub_zero,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self,zero_smul,add_zero]

theorem fewer {i j : X} (miss : ∀ x, A *ᵥ x ≠ Pi.single i 1) (hj : j ∈ loose A) :
    (loose (A + Matrix.single i j 1)).card < (loose A).card := by
  have aux (k : X) (hk : k ∈ loose (A + Matrix.single i j 1)) :
      k ∈ loose A ∧ k ≠ j := by
    obtain ⟨x,hx,hk⟩ := (loose_iff k).mp hk
    have p := extra_forces miss j (v:=0) (hx.trans (Matrix.mulVec_zero A).symm)
    exact ⟨(loose_iff k).mpr ⟨x,p.1.trans (Matrix.mulVec_zero _),hk⟩,
      fun e => hk (e.symm ▸ p.2)⟩
  exact card_lt_card ⟨fun k hk => (aux k hk).1,fun sub => (aux j (sub hj)).2 rfl⟩
end
end Sharp.Clock

/-! # Closing the packet by one dense correction
A matrix differing from an open packet by one block column needs two
forward solves and one dense packet correction. The correction's entries
are rational constants, independent of the input. -/
namespace Sharp.Clock
open Finset
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {A : Mat X} {n : ℕ}
variable {Y : Type} [Fintype Y] [DecidableEq Y] {P : Mat X}

theorem correction (A R : Mat Y) (F : Matrix Y X ℚ) (L : Matrix X Y ℚ)
    (a : IsUnit A) (r : IsUnit R) (eq : A = R + F * L) :
    R⁻¹ = A⁻¹ + A⁻¹ * F * ((1 + L * R⁻¹ * F) * L * A⁻¹) := by
  have aa := A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det A).mp a)
  have ab := A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det A).mp a)
  have rr := R.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det R).mp r)
  have rb := R.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det R).mp r)
  have left : (1 + L * R⁻¹ * F) * L = L * R⁻¹ * A := by
    rw [eq,Matrix.mul_add,Matrix.mul_assoc L _ R,rb,Matrix.mul_one,
      Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc (L * R⁻¹)]
  rw [left,Matrix.mul_assoc (L * R⁻¹),aa,Matrix.mul_one,Matrix.mul_assoc A⁻¹]
  conv_rhs => lhs; rw [← Matrix.mul_one A⁻¹]
  rw [← Matrix.mul_add]
  have right : 1 + F * (L * R⁻¹) = A * R⁻¹ := by
    rw [eq,Matrix.add_mul,rr,Matrix.mul_assoc]
  rw [right,← Matrix.mul_assoc,ab,Matrix.one_mul]

def finalIndex (n : ℕ) [NeZero n] : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩

def takeLast (X : Type) [DecidableEq X] (n : ℕ) [NeZero n] : Matrix X (Fin n × X) ℚ :=
  Matrix.of fun x p => if p.1 = finalIndex n ∧ x = p.2 then 1 else 0

def injectLast (n : ℕ) [NeZero n] (P : Mat X) : Matrix (Fin n × X) X ℚ :=
  Matrix.of fun p x => companion n p.1 (finalIndex n) * P p.2 x

theorem closed_eq (P : Mat X) (n : ℕ) [NeZero n] :
    shifted (step n) P = shifted (companion n) P + injectLast n P * takeLast X n := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [shifted,Matrix.add_apply,Matrix.sub_apply,Matrix.kronecker_apply,Matrix.mul_apply,
    takeLast,injectLast,Matrix.of_apply]
  by_cases e : j = finalIndex n
  · subst j
    have no : (finalIndex n).val + 1 ≠ i.val := by dsimp [finalIndex]; omega
    simp [step,no,mul_ite]
  · have early : j.val+1 < n := by
      by_contra w
      exact e (Fin.ext (by dsimp [finalIndex]; omega))
    simp [e,companion_step i j early]
end
end Sharp.Clock
