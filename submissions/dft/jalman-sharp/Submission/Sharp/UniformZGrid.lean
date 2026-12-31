import Submission.Sharp.UniformPanelTop
import Submission.Sharp.UniformRelabel
import Submission.Sharp.UniformStock
import Submission.Sharp.CCellGrid

set_option autoImplicit false

set_option maxHeartbeats 180000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Integer linear forms with a fixed finite coefficient list -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {X : ι → Type} [∀ i, AddCommGroup (X i)] {x : Space b X} {u : ∀ i, X i}

namespace GroupOps
variable (g : GroupOps x)

include g

theorem integer (z : ℤ) (a : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => x.rank i (z • u i) := by
  cases z with
  | ofNat k => exact (g.scale (.wc k) a).congr fun i => by simp
  | negSucc k => exact (g.neg (g.scale (.wc (k+1)) a)).congr fun i => by simp

theorem finite {I : Type} (A : I → ∀ i, X i) (s : Finset I)
    (h : ∀ t, b.PolyWord fun i => x.rank i (A t i)) :
    b.PolyWord fun i => x.rank i (∑ t ∈ s, A t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact g.zero.congr fun _ => by simp
  | @insert a s ne ih =>
    exact (g.add (h a) ih).congr fun i => by rw [sum_insert ne]

theorem fixed {I : Type} [Fintype I] (A : I → ℤ) {z : ∀ i, I → X i}
    (h : ∀ t, b.PolyWord fun i => x.rank i (z i t)) :
    b.PolyWord fun i => x.rank i (∑ t, A t • z i t) :=
  g.finite (fun t i => A t • z i t) univ fun t => g.integer (A t) (h t)
end GroupOps
end
end Sharp.Uniform.Zed

/-! # Effective common changes of basis on cell arrays -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

open Abel.Cell (Grid Side)
variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y U : Type} [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] {x : Space b X} {r : Space b I} {s : Space b D}

structure Board (r : Space b I) (s : Space b D) (Y : Type) [Fintype Y] [DecidableEq Y] : Prop where
  group : GroupOps s
  bound : FiniteBudget b (fun i => Grid (I i) Y (D i))

namespace Board
variable (u : Board r s Y)

include u
omit [(i : ι) → DecidableEq (D i)] [∀ (i : ι), Nonempty (I i)] in
theorem via (e : c.PolyReads b f) : Board (r.via e) (s.via e) Y :=
  ⟨u.group.via e,u.bound.via e⟩
omit [(i : ι) → DecidableEq (D i)] in
theorem bankCap : Small b.size fun i => s.n i ^ Fintype.card (Option Y) :=
  (u.bound.one (fun _ => inferInstance)).array (Space.fixed (Option Y)) s

abbrev bank : Space b (fun i => Abel.Cell.Bank Y (D i)) :=
  (Space.fixed (Option Y)).arr s u.bankCap
abbrev mem : Space b (fun i => Grid (I i) Y (D i)) :=
  r.arr u.bank (u.bound.array r u.bank)

theorem cellAt (v : Option Y) : Func u.bank s (fun _ z => z v) :=
  Func.focus (s:=Space.fixed (Option Y)) (u:=fun _ => v) (.wc ((Fintype.equivFin _) v).val)

theorem shift (V : Abel.Digit.Device Y U) (l v : Option Y) :
    Func u.bank s (fun _ => Abel.Cell.phaseInput V l v) := by
  constructor
  intro κ c f e z h
  have a (t : Option Y) : c.PolyWord fun i => s.rank (f i) (z i t) :=
    (u.cellAt t).get e z h
  exact (u.group.via e).sub
    ((u.group.via e).fixed (Abel.Cell.A V v) a)
    ((u.group.via e).fixed (Abel.Cell.A V l) a)
omit u in
omit [DecidableEq Y] in
theorem separate (v : Option Y) : Pred (Space.fixed (b:=b) (Option Y)) (fun _ i => i ≠ v) := by
  constructor
  intro κ c f e a h
  exact (Space.eq (x:=Space.fixed (b:=c) (Option Y)) (u:=a) (u':=fun _ => v) h
    (.wc ((Fintype.equivFin (Option Y)) v).val)).neg
omit [∀ i, DecidableEq (D i)] in
theorem sideCap (v : Option Y) :
    Small b.size fun i => s.n i ^ ((separate (b:=b) v).sub.n i) :=
  u.bankCap.mono fun i => Nat.pow_le_pow_right (s.positive i) ((separate v).le i)

abbrev spare (v : Option Y) : Space b (fun i => Side v (D i)) :=
  (separate v).sub.arr s (u.sideCap v)

theorem side (l v : Option Y) : Func u.bank (u.spare v) (fun _ => Abel.Cell.side l v) := by
  constructor
  intro κ c f e z h
  let p := separate (b:=b) v
  apply Space.build (x:=p.sub.via e) (y:=s.via e)
    (cap:=((u.sideCap v).reindex _).trans e.size) (v:=fun j => Abel.Cell.side l v (z j))
  intro μ d g t j w
  let a := t.next e
  have known := p.forget.get a j w
  have eq := Space.eq (x:=Space.fixed (b:=d) (Option Y)) (u:=fun k => (j k).val)
    (u':=fun _ => l) known (.wc ((Fintype.equivFin _) l).val)
  have row := Space.read (x:=Space.fixed (Option Y)) (y:=s.via a)
    (cap:=(u.via a).bankCap) (u:=fun k => (j k).val) (v:=fun k => z (g k)) (draw t h) known
  have last := (u.cellAt v).get a (fun k => z (g k)) (draw t h)
  exact (iteN eq ((u.group.via a).add row last) row).congr fun i => by
    by_cases m : (j i).val = l <;> simp only [Abel.Cell.side,m,ite_true,ite_false] <;> rfl
end Board
end
end Sharp.Uniform.Zed
