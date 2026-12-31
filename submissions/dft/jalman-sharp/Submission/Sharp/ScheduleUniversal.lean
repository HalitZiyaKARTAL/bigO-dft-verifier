import Submission.Sharp.ScheduleRegular
import Submission.Sharp.UniformTile

set_option autoImplicit false

set_option maxHeartbeats 1100000

/-! # Transport of matrix identities from the regular representation
Each control block intertwines the regular action and its specialization.
The row indexed by the empty set determines the specialized block. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
set_option maxRecDepth 6500
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

namespace Regular
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat (I × Bits k)} {C D : Mat (I × X)}

def Models (V : Fin k → Mat X) (A : Mat (I × Bits k)) (C : Mat (I × X)) :=
  ∀ i j s, ∑ t, A (i,s) (j,t) • pack V t = pack V s * block C i j

namespace Models
omit [Fintype I] [DecidableEq I] in
theorem unique (a : Models V A C) (b : Models V A D) : C = D := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have e := (a i j ∅).symm.trans (b i j ∅)
  rw [pack_empty,one_mul,one_mul] at e
  exact congrArg (fun M : Mat X => M x y) e
omit [Fintype I] [DecidableEq I] in
theorem term (h : Valid V) (P : Mat I) (w : List (Fin k)) :
    Models V (P ⊗ₖ word (flip k) w) (P ⊗ₖ word V w) := by
  intro i j s
  simp only [Matrix.kronecker_apply,block_kron,Matrix.mul_smul,← h.action,
    smul_sum,smul_smul]
omit [Fintype I] [DecidableEq I] in
theorem mono (P : Mat I) : Models V (P ⊗ₖ 1) (P ⊗ₖ 1) := by
  intro i j s
  simp [block_kron,Matrix.one_apply,mul_ite,ite_smul]
omit [Fintype I] in
theorem unit (V : Fin k → Mat X) : Models V (1 : Mat (I × Bits k)) 1 := by
  simpa only [Matrix.one_kronecker_one] using (mono (V:=V) (1 : Mat I))
omit [Fintype I] [DecidableEq I] in
theorem sum {J : Type} (s : Finset J) {P : J → Mat (I × Bits k)} {Q : J → Mat (I × X)}
    (h : ∀ i ∈ s, Models V (P i) (Q i)) : Models V (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  intro i j p
  have e : block (∑ t ∈ s, Q t) i j = ∑ t ∈ s, block (Q t) i j := by
    ext; simp [Matrix.sum_apply]
  simp only [e,Matrix.sum_apply,sum_smul,Matrix.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l u => h l u i j p
omit [DecidableEq I] in
theorem mul (a : Models V A C) (b : Models V B D) : Models V (A*B) (C*D) := by
  intro i j p
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,sum_smul,block_mul,Matrix.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm,← Matrix.mul_assoc,← a i l p,Matrix.sum_mul]
  apply sum_congr rfl
  intro q _
  rw [Matrix.smul_mul,← b l j q,smul_sum]
  simp only [smul_smul]

theorem square (a : Models V A C) (w : A*A=1) : C*C=1 := by
  have g := a.mul a
  rw [w] at g
  exact g.unique (unit V)

theorem extend {S : Finset I} {P : Mat (S × Bits k)} {Q : Mat (S × X)}
    (h : Models V P Q) (U : Mat I) :
    Models V (Step.mk S P U).inside (Step.mk S Q U).inside := by
  intro i j s
  by_cases u : i ∈ S
  · by_cases v : j ∈ S
    · have e : block (Step.mk S Q U).inside i j = block Q ⟨i,u⟩ ⟨j,v⟩ := by
        ext; simp [Step.inside,u,v]
      rw [e]
      simp [Step.inside,u,v]
      exact h ⟨i,u⟩ ⟨j,v⟩ s
    have e : block (Step.mk S Q U).inside i j = 0 := by
      ext; simp [Step.inside,u,v]
    rw [e,Matrix.mul_zero]
    simp [Step.inside,u,v]
  have e : block (Step.mk S Q U).inside i j = if i=j then 1 else 0 := by
    ext; simp [Step.inside,u,Matrix.one_apply,Matrix.ite_apply,ite_and]
  rw [e]
  by_cases g : i=j
  · subst j; simp [Step.inside,u,ite_smul]
  simp [Step.inside,u,g]

theorem product {J : Type} {P : J → Mat (I × Bits k)} {Q : J → Mat (I × X)}
    (h : ∀ i, Models V (P i) (Q i)) (w : List J) :
    Models V (w.map P).prod (w.map Q).prod := by
  induction w with
  | nil => exact unit _
  | cons i w ih => exact (h i).mul ih
end Models
end Regular
end
end Sharp.Schedule

/-! # Specializing a template verified on translation matrices -/
namespace Sharp.Uniform
open Finset
open Sharp.Clock (word)
open Sharp.Schedule
open Sharp.Schedule.Regular
open scoped Matrix Kronecker
noncomputable section
set_option maxRecDepth 7000
variable {k N C : ℕ} {X : Type} [Fintype X] [DecidableEq X] {V : Fin k → Matrix X X ℚ}

theorem Slot.models (s : Slot k N) (h : Schedule.Regular.Valid V) :
    Models V (s.step (Schedule.Regular.flip k)).R (s.step V).R :=
  Models.sum univ (fun i _ => Models.term h (s.P i) (s.w i))

theorem Slot.eval_models (s : Slot k N) (h : Schedule.Regular.Valid V) :
    Models V (s.step (Schedule.Regular.flip k)).eval (s.step V).eval :=
  (Models.mono s.mono).mul ((s.models h).extend s.mono)

def Tile.Regular (a : Tile k) :=
  (∀ i, ((a.stage i).step (Schedule.Regular.flip k)).R * ((a.stage i).step (Schedule.Regular.flip k)).R = 1) ∧
    (List.ofFn fun i => ((a.stage i).step (Schedule.Regular.flip k)).eval).prod =
    (1 : Matrix (Fin a.size) (Fin a.size) ℚ) ⊗ₖ word (Schedule.Regular.flip k) (List.finRange k)

theorem Tile.Regular.apply {a : Tile k} (u : a.Regular) (h : Schedule.Regular.Valid V) :
    (∀ i, ((a.stage i).step V).R * ((a.stage i).step V).R = 1) ∧
    (List.ofFn fun i => ((a.stage i).step V).eval).prod =
    (1 : Matrix (Fin a.size) (Fin a.size) ℚ) ⊗ₖ word V (List.finRange k) := by
  refine ⟨fun i => ((a.stage i).models h).square (u.1 i),?_⟩
  have g := Models.product (fun i => (a.stage i).eval_models h) (List.finRange a.len)
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,u.2] at g
  exact g.unique (Models.term h 1 _)

theorem sqrt_floor (n : ℕ) : (n.sqrt:ℝ) ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact_mod_cast Nat.sqrt_le n

theorem floor_twice (n : ℕ) : Real.sqrt n ≤ 2*(n.sqrt:ℝ) := by
  by_cases a : n=0
  · simp [a]
  have w : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr (by omega)
  have h := Nat.lt_succ_sqrt n
  have g : n ≤ (2*n.sqrt)^2 := by nlinarith
  have e := Real.sqrt_le_sqrt (show (n:ℝ) ≤ (2*n.sqrt)^2 from by exact_mod_cast g)
  rw [Real.sqrt_sq (by positivity)] at e
  exact e

def Tile.area (a : Tile k) := ∑ i, (a.stage i).active.card.sqrt

theorem Tile.area_le (a : Tile k)
    (h : ∑ i, Real.sqrt ((a.stage i).active.card : ℝ) ≤ C*Real.sqrt a.size) :
    a.area^2 ≤ C^2*a.size := by
  have e : (a.area:ℝ) ≤ C*Real.sqrt a.size := by
    rw [area,Nat.cast_sum]
    exact (sum_le_sum fun _ _ => sqrt_floor _).trans h
  have g := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at g
  exact_mod_cast g

theorem Tile.real_le (a : Tile k) (h : a.area^2 ≤ C^2*a.size) :
    ∑ i, Real.sqrt ((a.stage i).active.card : ℝ) ≤ (↑(2*C:ℕ):ℝ)*Real.sqrt a.size := by
  have e := Real.sqrt_le_sqrt
    (show (a.area:ℝ)^2 ≤ (C:ℝ)^2*a.size from by exact_mod_cast h)
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at e
  have g : ∑ i, Real.sqrt ((a.stage i).active.card : ℝ) ≤ 2*(a.area:ℝ) := by
    rw [area,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun _ _ => floor_twice _
  push_cast
  linarith only [g,e]
end
end Sharp.Uniform
