import Submission.Sharp.CRational
import Submission.Sharp.ScheduleShort

set_option autoImplicit false

set_option maxRecDepth 6500

-- Sharp.CModels
namespace Sharp.Abel.Schedule
open Finset
open Sharp.Schedule (pack pack_empty)
open Sharp.Schedule.Regular (Bits)
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1200000
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Matrix X X ℂ}
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix (I × Bits k) (I × Bits k) ℚ} {C D : Matrix (I × X) (I × X) ℂ}

def Models (V : Fin k → Matrix X X ℂ) (A : Matrix (I × Bits k) (I × Bits k) ℚ) (C : Matrix (I × X) (I × X) ℂ) :=
  ∀ i j s, ∑ t, (A (i,s) (j,t) : ℂ) • pack V t = pack V s * block C i j

namespace Models
omit [Fintype I] [DecidableEq I] in
theorem unique (a : Models V A C) (b : Models V A D) : C = D := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have e := (a i j ∅).symm.trans (b i j ∅)
  rw [pack_empty,one_mul,one_mul] at e
  exact congrArg (fun M : Matrix X X ℂ => M x y) e
omit [Fintype I] [DecidableEq I] in
theorem term (h : Valid V) (P : Matrix I I ℚ) (w : List (Fin k)) :
    Models V (P ⊗ₖ Sharp.Clock.word (Sharp.Schedule.Regular.flip k) w) (cx P ⊗ₖ word V w) := by
  intro i j s
  simp only [Matrix.kronecker_apply,cx_apply,Rat.cast_mul,block_kron,Matrix.mul_smul,← h.action,
    smul_sum,smul_smul]
omit [Fintype I] [DecidableEq I] in
theorem mono (P : Matrix I I ℚ) : Models V (P ⊗ₖ 1) (cx P ⊗ₖ 1) := by
  intro i j s
  simp [block_kron,Matrix.one_apply,mul_ite,apply_ite (fun x : ℚ => (x:ℂ)),ite_smul]
omit [Fintype I] in
theorem unit (V : Fin k → Matrix X X ℂ) : Models V (1 : Matrix (I × Bits k) (I × Bits k) ℚ) 1 := by
  simpa only [cx_one,Matrix.one_kronecker_one] using (mono (V:=V) (1 : Matrix I I ℚ))
omit [Fintype I] [DecidableEq I] in
theorem sum {J : Type} (s : Finset J) {P : J → Matrix (I × Bits k) (I × Bits k) ℚ} {Q : J → Matrix (I × X) (I × X) ℂ}
    (h : ∀ i ∈ s, Models V (P i) (Q i)) : Models V (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  intro i j p
  have e : block (∑ t ∈ s, Q t) i j = ∑ t ∈ s, block (Q t) i j := by
    ext; simp [Matrix.sum_apply]
  simp only [e,Matrix.sum_apply,Rat.cast_sum,sum_smul,Matrix.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l u => h l u i j p
omit [DecidableEq I] in
theorem mul (a : Models V A C) (b : Models V B D) : Models V (A*B) (C*D) := by
  intro i j p
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Rat.cast_sum,sum_smul,block_mul,Matrix.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm,← Matrix.mul_assoc,← a i l p,Matrix.sum_mul]
  apply sum_congr rfl
  intro q _
  rw [Matrix.smul_mul,← b l j q,smul_sum]
  simp only [Rat.cast_mul,smul_smul]

theorem square (a : Models V A C) (w : A*A=1) : C*C=1 := by
  have g := a.mul a
  rw [w] at g
  exact g.unique (unit V)

theorem extend {S : Finset I} {P : Matrix (S × Bits k) (S × Bits k) ℚ} {Q : Matrix (S × X) (S × X) ℂ}
    (h : Models V P Q) (U : Matrix I I ℚ) :
    Models V (Sharp.Schedule.Step.mk S P U).inside (Step.mk S Q (cx U)).inside := by
  intro i j s
  by_cases u : i ∈ S
  · by_cases v : j ∈ S
    · have e : block (Step.mk S Q (cx U)).inside i j = block Q ⟨i,u⟩ ⟨j,v⟩ := by
        ext; simp [Step.inside,u,v]
      rw [e]
      simp [Sharp.Schedule.Step.inside,u,v]
      exact h ⟨i,u⟩ ⟨j,v⟩ s
    have e : block (Step.mk S Q (cx U)).inside i j = 0 := by
      ext; simp [Step.inside,u,v]
    rw [e,Matrix.mul_zero]
    simp [Sharp.Schedule.Step.inside,u,v]
  have e : block (Step.mk S Q (cx U)).inside i j = if i=j then 1 else 0 := by
    ext; simp [Step.inside,u,Matrix.one_apply,Matrix.ite_apply,ite_and]
  rw [e]
  by_cases g : i=j
  · subst j; simp [Sharp.Schedule.Step.inside,u,apply_ite (fun x : ℚ => (x:ℂ)),ite_smul]
  simp [Sharp.Schedule.Step.inside,u,g]

theorem product {J : Type} {P : J → Matrix (I × Bits k) (I × Bits k) ℚ} {Q : J → Matrix (I × X) (I × X) ℂ}
    (h : ∀ i, Models V (P i) (Q i)) (w : List J) :
    Models V (w.map P).prod (w.map Q).prod := by
  induction w with
  | nil => exact unit _
  | cons i w ih => exact (h i).mul ih
end Models
end
end Sharp.Abel.Schedule

/-! # A bounded schedule valid for every complex specialization -/
namespace Sharp.Abel.Schedule
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 135000
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {k p : ℕ} {V : Fin k → Matrix X X ℂ} {ζ : ℂ}

local notation "gen" => Sharp.Schedule.Regular.flip
local notation "StepQ" => Sharp.Schedule.Step

theorem Valid.specialize (h : Valid V) (s : StepQ I (Bits k))
    (hs : s.ValidBounded (gen k) p) :
    ∃ z : Step I X, z.active = s.active ∧ z.ValidBounded ζ V p ∧ Models V s.eval z.eval := by
  obtain ⟨u,w,sq,n,P,W,l,sp,b,len,e⟩ := hs
  let A := ∑ i, cx (P i) ⊗ₖ word V (W i)
  have a : Models V s.R A := by
    rw [e]
    exact Models.sum univ (fun i _ => Models.term h (P i) (W i))
  refine ⟨⟨s.active,A,cx s.mono⟩,rfl,?_,(Models.mono s.mono).mul (a.extend s.mono)⟩
  exact ⟨cx_sparse u,fun i j => CWeak.rat (t:=1) (w i j),a.square sq,n,fun i => cx (P i),W,l,
    fun i => cx_sparse (sp i),fun i j l => CWeak.rat (t:=1) (b i j l),len,rfl⟩

theorem Valid.series (h : Valid V) (s : List (StepQ I (Bits k)))
    (hs : ∀ z ∈ s, z.ValidBounded (gen k) p) :
    ∃ v : List (Step I X), v.length = s.length ∧
      (v.map fun z => Real.sqrt (z.active.card : ℝ)) =
      (s.map fun z => Real.sqrt (z.active.card : ℝ)) ∧
      (∀ z ∈ v, z.ValidBounded ζ V p) ∧
      Models V (s.map Sharp.Schedule.Step.eval).prod (v.map Step.eval).prod := by
  induction s with
  | nil => exact ⟨[],rfl,rfl,by simp,Models.unit _⟩
  | cons i t ih =>
    obtain ⟨z,act,hz,g⟩ := h.specialize (ζ:=ζ) i (hs i List.mem_cons_self)
    obtain ⟨v,l,a,w,m⟩ := ih (fun j u => hs j (List.mem_cons_of_mem _ u))
    refine ⟨z::v,by simp [l],by simp [act,a],?_,g.mul m⟩
    intro j u
    rcases List.mem_cons.mp u with rfl | b
    · exact hz
    exact w _ b

theorem complexShort : ComplexShort := by
  obtain ⟨c,hc,ex⟩ := Sharp.Schedule.shortBounded
  refine ⟨c,hc,?_⟩
  intro ζ r hr X _ _ V s v
  have ok : Valid V := ⟨s,v⟩
  have regular := Sharp.Schedule.Regular.regular (r*r)
  obtain ⟨I,fi,di,u,hI,a,n,w,b,e⟩ := ex r hr (Bits _) (gen _) regular.sq regular.together
  obtain ⟨l,d,y,g,m⟩ := ok.series (ζ:=ζ) u b
  refine ⟨I,fi,di,l,hI,a,d.le.trans n,by rw [y]; exact w,g,?_⟩
  rw [e] at m
  have q := Models.term ok (1 : Matrix I I ℚ) (List.finRange (r*r))
  rw [cx_one] at q
  exact m.unique q
end
end Sharp.Abel.Schedule
