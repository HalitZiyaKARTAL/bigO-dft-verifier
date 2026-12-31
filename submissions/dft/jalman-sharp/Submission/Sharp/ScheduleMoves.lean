import Submission.Sharp.ScheduleMark

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Expansions in sparse control matrices and short words -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {m n p q : ℕ} {A B : Matrix (I × X) (J × X) ℚ}

def rect (X : Type) [DecidableEq X] (P : Matrix I J ℚ) : Matrix (I × X) (J × X) ℚ :=
  P ⊗ₖ (1 : Mat X)
omit [Fintype I] [Fintype K] in
theorem rect_mul (X : Type) [Fintype X] [DecidableEq X] (P : Matrix I J ℚ) (Q : Matrix J K ℚ) :
    rect X (P*Q) = rect X P * rect X Q := by
  rw [rect,rect,rect,← Matrix.mul_kronecker_mul,Matrix.one_mul]
omit [Fintype I] [Fintype J] [Fintype X] in
theorem rect_add (P Q : Matrix I J ℚ) : rect X (P+Q) = rect X P + rect X Q :=
  Matrix.add_kronecker _ _ _
omit [Fintype I] [Fintype J] [Fintype X] in
theorem rect_sub (P Q : Matrix I J ℚ) : rect X (P-Q) = rect X P - rect X Q := by
  ext; simp [rect,sub_mul]
omit [Fintype I] [Fintype J] [Fintype X] in
@[simp] theorem rect_zero : rect X (0 : Matrix I J ℚ) = 0 := by simp [rect]
omit [Fintype I] [Fintype X] in
@[simp] theorem rect_one [DecidableEq I] : rect X (1 : Mat I) = 1 := Matrix.one_kronecker_one

def Formula (V : Fin k → Mat X) (A : Matrix (I × X) (J × X) ℚ) (m p : ℕ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Matrix I J ℚ) (w : Fin n → List (Fin k)),
    n ≤ m ∧ (∀ i, Signed (P i)) ∧ (∀ i, (w i).length ≤ p) ∧
      A = ∑ i, P i ⊗ₖ word V (w i)

namespace Formula

theorem mono (h : Formula V A m p) (a : m ≤ n) (b : p ≤ q) : Formula V A n q := by
  obtain ⟨l,P,w,r,s,t,e⟩ := h
  exact ⟨l,P,w,r.trans a,s,fun i => (t i).trans b,e⟩

theorem zero (V : Fin k → Mat X) (m p : ℕ) :
    Formula V (0 : Matrix (I × X) (J × X) ℚ) m p :=
  ⟨0,Fin.elim0,Fin.elim0,Nat.zero_le _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩

theorem single {P : Matrix I J ℚ} {w : List (Fin k)} (s : Signed P) (r : w.length ≤ p) :
    Formula V (P ⊗ₖ word V w) 1 p :=
  ⟨1,fun _ => P,fun _ => w,le_rfl,fun _ => s,fun _ => r,by simp⟩

theorem simple {P : Matrix I J ℚ} (s : Signed P) : Formula V (rect X P) 1 p :=
  single (w:=[]) s (Nat.zero_le _)

theorem one [DecidableEq I] (V : Fin k → Mat X) (p : ℕ) :
    Formula V (1 : Mat (I × X)) 1 p := by
  rw [← rect_one]
  exact simple Signed.one

theorem add (h : Formula V A m p) (g : Formula V B n p) : Formula V (A+B) (m+n) p := by
  obtain ⟨l,P,w,r,s,t,e⟩ := h
  obtain ⟨l',P',w',r',s',t',e'⟩ := g
  refine ⟨l+l',Fin.addCases (motive:=fun _ => Matrix I J ℚ) P P',
    Fin.addCases (motive:=fun _ => List (Fin k)) w w',Nat.add_le_add r r',?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right]
    · apply s
    · apply s'
  · intro i
    induction i using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right]
    · apply t
    · apply t'
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,e,e']

theorem left (h : Formula V A m p) {S : Matrix K I ℚ} (s : Signed S) :
    Formula V (rect X S * A) m p := by
  obtain ⟨l,P,w,r,d,t,e⟩ := h
  refine ⟨l,fun i => S*P i,w,r,fun i => s.mul (d i),t,?_⟩
  rw [e,Matrix.mul_sum]
  simp [rect,← Matrix.mul_kronecker_mul]

theorem right (h : Formula V A m p) {S : Matrix J K ℚ} (s : Signed S) :
    Formula V (A * rect X S) m p := by
  obtain ⟨l,P,w,r,d,t,e⟩ := h
  refine ⟨l,fun i => P i*S,w,r,fun i => (d i).mul s,t,?_⟩
  rw [e,Matrix.sum_mul]
  simp [rect,← Matrix.mul_kronecker_mul]

theorem neg (h : Formula V A m p) : Formula V (-A) m p := by
  obtain ⟨l,P,w,r,d,t,e⟩ := h
  refine ⟨l,fun i => -P i,w,r,?_,t,?_⟩
  · intro i
    exact (d i).neg
  rw [e]
  ext
  simp [Matrix.sum_apply]
end Formula

namespace Paths
variable {a : Paths L k}

theorem unit_charge (u : n ≤ p) : (1:ℝ) ≤ 2^p * ((1:ℝ)/2)^n := by
  rw [div_pow,one_pow,← div_eq_mul_one_div,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) u
omit [DecidableEq L] in
theorem compress (V : Fin k → Mat X) (h : a.Bound p) :
    ∃ n : ℕ, Formula V (a.eval V) n p ∧ (n:ℝ) ≤ 2^p * a.mass := by
  induction a with
  | nil => exact ⟨0,Formula.zero _ _ _,by simp⟩
  | cons t a ih =>
    obtain ⟨n,e,w⟩ := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    rw [eval_cons,mass_cons,mul_add]
    by_cases le : t.cost ≤ p
    · exact ⟨1+n,(Formula.single t.thin (t.le.trans le)).add e,by
        rw [Nat.cast_add,Nat.cast_one]
        exact add_le_add (unit_charge le) w⟩
    have z : t.op = 0 := by
      ext y x
      by_contra nz
      exact le (by exact_mod_cast h t List.mem_cons_self y x nz)
    rw [Arc.eval,z,Matrix.zero_kronecker,zero_add]
    exact ⟨n,e,w.trans (le_add_of_nonneg_left (by positivity))⟩
omit [DecidableEq L] in
theorem formula (V : Fin k → Mat X) (h : a.Bound p) (s : a.mass ≤ 1) :
    Formula V (a.eval V) (2^p) p := by
  obtain ⟨n,e,w⟩ := compress V h
  apply e.mono _ le_rfl
  exact_mod_cast w.trans (mul_le_of_le_one_right (by positivity) s)
end Paths
end
end Sharp.Schedule

/-! # Lists of valid stages with a size and weight bound -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

variable {I : Type} [Fintype I] [DecidableEq I] {m n q : ℕ} {a b : ℝ} {A B C D : Mat (I × X)}

theorem Step.of_formula {s : Step I X} (t : Sparse s.mono 1)
    (u : ∀ i j, Ram.bounded 2 (s.mono i j)) (r : s.R*s.R=1)
    (w : Formula V s.R (2^q) q) : s.ValidBounded V q := by
  obtain ⟨n,P,x,h,c,l,e⟩ := w
  exact ⟨t,u,r,n,P,x,h,fun i => (c i).thin,fun i => (c i).bounded,l,e⟩

def Cost (V : Fin k → Mat X) (q : ℕ) (A : Mat (I × X)) (m : ℕ) (a : ℝ) :=
  ∃ s : List (Step I X), s.length ≤ m ∧
    (s.map fun z => Real.sqrt (z.active.card : ℝ)).sum ≤ a ∧
    (∀ z ∈ s, z.ValidBounded V q) ∧ (s.map Step.eval).prod = A

namespace Cost

theorem weaken (h : Cost V q A m a) (u : m ≤ n) (v : a ≤ b) : Cost V q A n b := by
  obtain ⟨s,c,d,w,e⟩ := h
  exact ⟨s,c.trans u,d.trans v,w,e⟩

theorem mul (h : Cost V q A m a) (u : Cost V q B n b) :
    Cost V q (A*B) (m+n) (a+b) := by
  obtain ⟨s,c,d,w,e⟩ := h
  obtain ⟨t,c',d',w',e'⟩ := u
  refine ⟨s++t,?_,?_,fun z hz => (List.mem_append.mp hz).elim (w z) (w' z),?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add c c'
  · rw [List.map_append,List.sum_append]
    exact add_le_add d d'
  rw [List.map_append,List.prod_append,e,e']

theorem cube (h : Cost V q A m a) : Cost V q (A^3) (3*m) (3*a) := by
  rw [pow_succ,pow_two]
  convert (h.mul h).mul h using 1 <;> ring

theorem single (s : Step I X) (h : s.ValidBounded V q) :
    Cost V q s.eval 1 (Real.sqrt s.active.card) :=
  ⟨[s],le_rfl,by simp,by simpa using h,by simp⟩

theorem mono {U : Mat I} (u : Sparse U 1) (w : ∀ i j, Ram.bounded 2 (U i j)) :
    Cost V q (rect X U) 1 0 := by
  let s : Step I X := ⟨∅,1,U⟩
  have v : s.ValidBounded V q :=
    Step.of_formula u w (one_mul _) ((Formula.one V q).mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) le_rfl)
  have e : s.inside = 1 := by
    ext; simp [s,Step.inside,Matrix.one_apply]
  simpa [Step.eval,e,show s.mono=U from rfl,show s.active=∅ from rfl,rect] using single s v

theorem signed {U : Mat I} (u : Signed U) : Cost V q (rect X U) 1 0 :=
  mono u.thin u.bounded
end Cost

structure Moves (V : Fin k → Mat X) (q : ℕ) (A B : Mat (I × X)) (m : ℕ) (a : ℝ) : Prop where
  forward : Cost V q A m a
  reverse : Cost V q B m a
  left : B*A = 1
  right : A*B = 1

theorem Moves.mul (h : Moves V q A B m a) (u : Moves V q C D n b) :
    Moves V q (A*C) (D*B) (m+n) (a+b) := by
  refine ⟨h.forward.mul u.forward,?_,?_,?_⟩
  · rw [add_comm m,add_comm a]
    exact u.reverse.mul h.reverse
  · rw [mul_assoc,← mul_assoc B,h.left,one_mul,u.left]
  · rw [mul_assoc,← mul_assoc C,u.right,one_mul,h.right]

theorem Moves.weaken (h : Moves V q A B m a) (u : m ≤ n) (v : a ≤ b) : Moves V q A B n b :=
  ⟨h.forward.weaken u v,h.reverse.weaken u v,h.left,h.right⟩
end
end Sharp.Schedule
