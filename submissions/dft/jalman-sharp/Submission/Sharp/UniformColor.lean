import Submission.Sharp.CDeviceExists
import Submission.Sharp.CCellEntries
import Submission.Sharp.UniformZCast
import Submission.Sharp.UniformAlphabet

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # A fixed erasure gadget using only signs -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000

def Trit (a : ℂ) := a = 0 ∨ a = 1 ∨ a = -1

namespace Trit

theorem mul {a d : ℂ} (h : Trit a) (g : Trit d) : Trit (a*d) := by
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> norm_num [Trit]

theorem neg {a : ℂ} (h : Trit a) : Trit (-a) := by
  rcases h with rfl|rfl|rfl <;> norm_num [Trit]

theorem sign {a : ℂ} (h : Trit a) : Sign (collapse a) := by
  have z : collapse 0 = 0 := by simpa using collapse_cast 0
  have o : collapse 1 = 1 := by simpa using collapse_cast 1
  have n : collapse (-1) = -1 := by simpa using collapse_cast (-1)
  rcases h with rfl|rfl|rfl <;> simp [z,o,n,Sign]
open Abel.Digit
variable {Y R Z U : Type} [Fintype R] [Fintype U]

structure Good (d : Factor Y R) : Prop where
  l : ∀ x y, Trit (d.U x y)
  r : ∀ x y, Trit (d.V x y)
  lr : ∀ x y, Trit ((d.U*d.V) x y)

theorem small : Good Factor.small := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Trit,Factor.small,Matrix.mul_apply,Fin.sum_univ_two]

theorem Good.prod {a : Factor Y R} {d : Factor Z U} (v : Good a) (w : Good d) :
    Good (a.prod d) := by
  refine ⟨fun _ _ => (v.l _ _).mul (w.l _ _),fun _ _ => (v.r _ _).mul (w.r _ _),?_⟩
  intro i j
  simp only [Factor.prod,←Matrix.mul_kronecker_mul,Matrix.kroneckerMap_apply]
  exact (v.lr _ _).mul (w.lr _ _)

theorem factors (N : ℕ) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : Fintype R) (a : Factor Y R),
      Good a ∧ 0 < Fintype.card Y ∧ 0 < Fintype.card R ∧
      2^N * Fintype.card R ≤ Fintype.card Y := by
  induction N with
  | zero =>
    exact ⟨Fin 3,Fin 2,inferInstance,inferInstance,Factor.small,small,by simp,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨Y,R,fy,fr,u,v,hy,hr,h⟩ := ih
    refine ⟨Y × Fin 3 × Fin 3,R × Fin 2 × Fin 2,inferInstance,inferInstance,
      u.prod (Factor.small.prod Factor.small),v.prod (small.prod small),?_,?_,?_⟩
    · simp [hy]
    · simp [hr]
    simp only [Fintype.card_prod,Fintype.card_fin,pow_succ]
    calc
      _ = 2^N * Fintype.card R * 8 := by ring
      _ ≤ Fintype.card Y * 9 := Nat.mul_le_mul h (by decide)
      _ = _ := by ring
variable [Fintype Y] [DecidableEq Y] [DecidableEq R]

structure Signed (d : Device Y R) : Prop where
  l : ∀ x y, Trit (d.U x y)
  r : ∀ x y, Trit (d.V x y)
  lr : ∀ x y, Trit ((d.U*d.V) x y)

theorem devices (N : ℕ) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (_ : Fintype R) (_ : DecidableEq R) (d : Device Y R),
      Signed d ∧ 0 < Fintype.card Y ∧ 0 < Fintype.card R ∧
      2^N * Fintype.card R ≤ Fintype.card Y := by
  classical
  obtain ⟨Y,R,fy,fr,u,v,hy,hr,h⟩ := factors N
  exact ⟨Y,R,fy,inferInstance,fr,inferInstance,u.device,⟨v.l,v.r,v.lr⟩,hy,hr,h⟩
open Abel.Cell (Block)
namespace Signed
variable {V : Device Y R} {q : ℕ} (h : Signed V)

include h

theorem normal (c : Finset (Fin q)) (i : Fin q) (x y : Y) :
    Trit (Block.normal V c i x y).weight := by
  rw [Block.normal]
  split
  · simp only [Block.keep]
    split
    · exact Or.inl rfl
    · exact (h.lr _ _).neg
  · simp only [Block.wire]
    split <;> simp [Trit]

theorem left (e : Finset (Fin q)) (i : Fin q) (x : Y) (y : Y ⊕ R) :
    Trit (Block.left V e i x y).weight := by
  cases y <;> rw [Block.left] <;> split
  · exact Or.inl rfl
  · simp only [Block.wire]
    split <;> simp [Trit]
  · exact h.l _ _
  · exact Or.inl rfl

theorem right (e c : Finset (Fin q)) (i : Fin q) (x : Y ⊕ R) (y : Y) :
    Trit (Block.right V e c i x y).weight := by
  cases x <;> rw [Block.right] <;> split
  · exact Or.inl rfl
  · exact h.normal _ _ _ _
  · exact h.r _ _
  · exact Or.inl rfl
end Signed
end Trit

theorem Money.prod {ι : Type} {mode : Bool} {b : Bench mode ι} {X : ι → Type}
    [∀ i, Fintype (X i)] {u : ∀ i, X i → ℂ} (x : Space b X)
    (h : Money x.scan (fun j => u j.1 j.2)) (s : ∀ i a, Trit (u i a)) :
    Money b (fun i => ∏ a, u i a) := by
  refine (Money.cast (Weight.prod (u:=fun i a => collapse (u i a))
    x h.weight (fun _ _ => (s _ _).sign))).congr fun i => ?_
  rw [Rat.cast_prod]
  exact prod_congr rfl fun a _ => h.exact ⟨i,a⟩
end
end Sharp.Uniform.Zed

/-! # Reading a fixed alphabet during setup -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

set_option synthInstance.maxSize 2600

structure Color {Y : Type} (b : Bench mode ι) (v : ι → Y) : Prop where
  read : ∀ y, b.Decides fun i => v i = y

theorem testConst (p : Prop) : b.Decides (fun _ => p) := by
  by_cases h : p
  · exact (Decides.eq (.wc 0) (.wc 0)).of_iff fun _ => by simp [h]
  · exact (Decides.eq (.wc 0) (.wc 1)).of_iff fun _ => by simp [h]

namespace Color
variable {Y Z : Type} {u : ι → Y} {v : ι → Z}

theorem via (h : Color b u) (e : c.PolyReads b f) :
    Color c fun j => u (f j) := ⟨fun y => decidesVia (h.read y) e⟩

theorem pair (h : Color b u) (g : Color b v) : Color b fun i => (u i,v i) :=
  ⟨fun y => ((h.read y.1).both (g.read y.2)).of_iff fun _ => Prod.ext_iff⟩

theorem ofFixed [Fintype Y] (h : b.PolyWord fun i => (Space.fixed (b:=b) Y).rank i (u i)) :
    Color b u :=
  ⟨fun y => Space.eq (x:=Space.fixed Y) (u:=u) (u':=fun _ => y)
    h (.wc ((Fintype.equivFin _) y).val)⟩

theorem bool {p : ι → Prop} [DecidablePred p] (h : b.Decides p) :
    Color b fun i => decide (p i) := by
  constructor
  rintro (_|_)
  · exact h.neg.of_iff fun _ => by simp
  · exact h.of_iff fun _ => by simp

theorem mem [DecidableEq Y] (h : Color b u) (s : Finset Y) :
    b.Decides fun i => u i ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact (testConst False).of_iff fun _ => by simp
  | insert i s ne ih =>
    exact ((h.read i).neg.both ih.neg).neg.of_iff fun _ => by simp [mem_insert]; tauto

theorem test [Fintype Y] (h : Color b u) (p : Y → Prop) :
    b.Decides fun i => p (u i) := by
  classical
  exact (h.mem (univ.filter p)).of_iff fun _ => by simp

theorem map [Fintype Y] (h : Color b u) (g : Y → Z) : Color b fun i => g (u i) :=
  ⟨fun y => h.test fun j => g j = y⟩

theorem rank [Fintype Y] (h : Color b u) :
    b.PolyWord fun i => (Space.fixed (b:=b) Y).rank i (u i) := by
  apply Space.choice
  intro κ c f e v hv
  exact ((ofFixed (u:=v) hv).pair (h.via e)).test fun v => v.1 = v.2

theorem money {a : ι → ℂ} (h : Color b a) (s : ∀ i, Trit (a i)) : Money b a := by
  classical
  refine (Money.branch (h.read 0) Money.zero
    (Money.branch (h.read 1) Money.one Money.one.neg)).congr fun i => ?_
  rcases s i with e|e|e <;> norm_num [e]
end Color
open Abel.Cell (Block)

structure Paint {Y : Type} (b : Bench mode ι) (a : ι → Block Y) : Prop where
  signed : ∀ i, Trit (a i).weight
  weight : Money b fun i => (a i).weight
  route : Color b fun i => (a i).route

namespace Paint
variable {Y Z : Type} {a : ι → Block Y}

theorem lookup [Fintype Z] {g : ι → Z} (v : Color b g) (t : Z → Block Y)
    (e : ∀ i, a i = t (g i)) (s : ∀ i, Trit (a i).weight) : Paint b a := by
  replace e := funext e
  subst a
  exact ⟨s,(v.map fun j => (t j).weight).money s,v.map fun j => (t j).route⟩
end Paint
end
end Sharp.Uniform.Zed
