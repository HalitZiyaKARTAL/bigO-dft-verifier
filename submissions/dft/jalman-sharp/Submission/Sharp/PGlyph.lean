import Submission.Sharp.CShort
import Submission.Sharp.CRowSize
import Submission.Sharp.UniformParity

set_option autoImplicit false

/-! # Complex specialization of the setup-generated schedule -/
namespace Sharp.Uniform
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 7400
variable {k L r D : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def Slot.cstep (s : Slot k L) (V : Fin k → Abel.Sq X) : Abel.Schedule.Step (Fin L) X where
  active := s.active
  R := ∑ j, Abel.cx (s.P j) ⊗ₖ Abel.word V (s.w j)
  mono := Abel.cx s.mono
open Abel.Schedule (Models)
open Sharp.Schedule.Regular (Bits)
local notation "gen" => Sharp.Schedule.Regular.flip

theorem Slot.model (s : Slot k L) {V : Fin k → Abel.Sq X} (ok : Abel.Schedule.Valid V) :
    Models V (s.step (gen k)).R (s.cstep V).R := by
  let p (i : Fin s.n) := s.P i ⊗ₖ Sharp.Clock.word (gen k) (s.w i)
  let q (i : Fin s.n) := Abel.cx (s.P i) ⊗ₖ Abel.word V (s.w i)
  have h (i : Fin s.n) : Models V (p i) (q i) := Models.term ok (s.P i) (s.w i)
  exact Models.sum (P:=p) (Q:=q) univ (fun i _ => h i)

theorem Slot.modelEval (s : Slot k L) {V : Fin k → Abel.Sq X} (ok : Abel.Schedule.Valid V) :
    Models V (s.step (gen k)).eval (s.cstep V).eval := by
  have e := (s.model ok).extend s.mono
  exact (Models.mono (V:=V) s.mono).mul e

theorem Tile.Valid.complex {a : Tile (r*r)} (h : a.Valid D)
    (V : Fin (r*r) → Abel.Sq X)
    (sq : ∀ i, V i * V i = 1) (com : ∀ i j, V i * V j = V j * V i) :
    (∀ t, ((a.stage t).cstep V).R * ((a.stage t).cstep V).R = 1) ∧
    (List.ofFn fun t => ((a.stage t).cstep V).eval).prod =
      (1 : Abel.Sq (Fin a.size)) ⊗ₖ Abel.word V (List.finRange (r*r)) := by
  have ok : Abel.Schedule.Valid V := ⟨sq,com⟩
  let k := r*r
  have regular := Sharp.Schedule.Regular.regular k
  obtain ⟨u,v⟩ := h.works (Bits _) (gen _) regular.sq regular.together
  refine ⟨fun t => ((a.stage t).model ok).square (u t),?_⟩
  have e (t) := (a.stage t).modelEval ok
  have m := Models.product e (List.finRange _)
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,v] at m
  have q := Models.term ok (1 : Matrix (Fin a.size) (Fin a.size) ℚ) (List.finRange k)
  rw [Abel.cx_one] at q
  exact m.unique q
end
end Sharp.Uniform

/-! # Local operators sharing a common register -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)

set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {i j : I}

open Function

abbrev Room (I Y X : Type) := (I → Y) × X

def push (i : I) (A : Abel.Sq (Y × X)) : Abel.Sq (Room I Y X) :=
  Matrix.of fun u v => if update u.1 i (v.1 i) = v.1 then A (u.1 i,u.2) (v.1 i,v.2) else 0
omit [Fintype Y] [Fintype X] in
@[simp] theorem push_one (i : I) : push i (1 : Abel.Sq (Y × X)) = 1 := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp [push,Matrix.one_apply,Prod.ext_iff]
  by_cases e : u i = v i
  · simp [← e]; split_ifs <;> first | rfl | tauto
  · have h : u ≠ v := fun t => e (congrFun t i)
    simp [h,e]
omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem push_add (i : I) (A B : Abel.Sq (Y × X)) : push i (A+B) = push i A + push i B := by
  ext p q
  simp [push]; split <;> simp
omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem push_sum {J : Type} [Fintype J] (i : I) (A : J → Abel.Sq (Y × X)) :
    push i (∑ j, A j) = ∑ j, push i (A j) := by
  ext p q
  simp only [push,Matrix.of_apply,Matrix.sum_apply]
  split_ifs <;> simp
omit [Fintype Y] [Fintype X] [DecidableEq X] in
theorem push_kron (i : I) (A : Abel.Sq Y) (B : Abel.Sq X) :
    push i (A ⊗ₖ B) = Abel.Sites.put i A ⊗ₖ B := by
  ext p q
  simp [push,Abel.Sites.put,ite_mul]
omit [DecidableEq X] in
theorem push_mul (i : I) (A B : Abel.Sq (Y × X)) :
    push i (A*B) = push i A * push i B := by
  ext ⟨u,x⟩ ⟨v,y⟩
  let f (z : Y × X) : Room I Y X := (update u i z.1,z.2)
  have inj : Function.Injective f := by
    intro a b e
    exact Prod.ext ((update_injective u i) (congrArg Prod.fst e)) (congrArg (fun z : Room I Y X => z.2) e)
  rw [Matrix.mul_apply]
  have e : (∑ z, push i A (u,x) (f z) * push i B (f z) (v,y)) =
      ∑ z, push i A (u,x) z * push i B z (v,y) := by
    refine Fintype.sum_of_injective f inj _ _ ?_ (fun _ => rfl)
    intro z ne
    have a : update u i (z.1 i) ≠ z.1 := fun h =>
      ne ⟨(z.1 i,z.2),Prod.ext h rfl⟩
    simp [push,a]
  rw [← e]
  by_cases t : update u i (v i) = v <;> simp [push,f,t,Matrix.mul_apply]

theorem push_word {J : Type} (i : I) (A : J → Abel.Sq (Y × X)) (w : List J) :
    push i (word A w) = word (fun a => push i (A a)) w := by
  induction w with
  | nil => simp [word]
  | cons j w ih =>
    change push i (A j * word A w) = push i (A j) * word (fun a => push i (A a)) w
    rw [push_mul,ih]
end Team
end
end Sharp.Uniform.Zed

/-! # Commuting simultaneous slots on disjoint control indices -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)
open Sharp.Abel.Schedule (Step)
set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {i j : I} {k L : ℕ}

variable {V W : Fin k → Abel.Sq X}

theorem word_left {J : Type} {B : Abel.Sq X} {V : J → Abel.Sq X}
    (h : ∀ i, Commute (V i) B) (w : List J) :
    Commute (word V w) B := by
  induction w with
  | nil => exact Commute.one_left _
  | cons i w ih => exact (h i).mul_left ih

theorem word_comm {J K : Type} {V : J → Abel.Sq X} {W : K → Abel.Sq X}
    (h : ∀ i j, Commute (V i) (W j)) (v : List J) (w : List K) :
    Commute (word V v) (word W w) :=
  word_left (fun i => (word_left (fun j => (h i j).symm) w).symm) v

def Acts (i : I) (V : Fin k → Abel.Sq X) (M : Abel.Sq (Room I Y X)) : Prop :=
  ∀ B, (∀ (P : Abel.Sq Y) (w), Commute (Abel.Sites.put i P ⊗ₖ word V w) B) → Commute M B
variable {A B : Abel.Sq (Room I Y X)}

theorem Acts.mul (a : Acts i V A) (b : Acts i V B) : Acts i V (A*B) :=
  fun M h => (a M h).mul_left (b M h)

theorem Acts.comm (a : Acts i V A) (b : Acts j W B) (ne : i ≠ j)
    (h : ∀ x y, Commute (V x) (W y)) : Commute A B := by
  apply a
  intro P v
  apply Commute.symm
  apply b
  intro Q w
  apply Commute.symm
  rw [Commute,SemiconjBy,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Abel.Sites.put_comm ne,(word_comm h v w).eq]

def outside (s : Slot k L) : Abel.Sq (Fin L) :=
  Matrix.of fun p q => if p ∉ s.active ∧ p=q then 1 else 0

def extend (s : Slot k L) (u : Fin s.n) : Abel.Sq (Fin L) :=
  Matrix.of fun p q => if hp : p ∈ s.active then
    if hq : q ∈ s.active then s.P u ⟨p,hp⟩ ⟨q,hq⟩ else 0 else 0

theorem split (s : Slot k L) (V : Fin k → Abel.Sq X) :
    (s.cstep V).inside = (outside s ⊗ₖ (1:Abel.Sq X)) + ∑ u, extend s u ⊗ₖ word V (s.w u) := by
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases a : p ∈ s.active
  · by_cases b : q ∈ s.active <;>
      simp [Step.inside,Slot.cstep,outside,extend,a,b,Matrix.sum_apply]
  by_cases e : p=q
  · subst q; simp [Step.inside,Slot.cstep,outside,extend,a,Matrix.sum_apply,Matrix.one_apply]
  simp [Step.inside,Slot.cstep,outside,extend,a,e,Matrix.sum_apply,Matrix.one_apply]

def inside (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :=
  push i (s.cstep V).inside

def mono (s : Slot k L) (i : I) (X : Type) [DecidableEq X] :=
  push i ((cx s.mono) ⊗ₖ (1:Abel.Sq X))

def eval (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :=
  push i (s.cstep V).eval

theorem eval_eq (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :
    eval s i V = mono s i X * inside s i V := by
  rw [eval,Step.eval,push_mul]
  rfl

theorem mono_acts (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :
    Acts i V (mono s i X) := by
  rw [mono,push_kron]
  intro B h
  exact h (cx s.mono) []

theorem inside_acts (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :
    Acts i V (inside s i V) := by
  rw [inside,split,push_add,push_sum,push_kron]
  intro B h
  apply Commute.add_left (h _ [])
  apply Commute.sum_left
  intro u _
  rw [push_kron]
  exact h _ _

theorem eval_acts (s : Slot k L) (i : I) (V : Fin k → Abel.Sq X) :
    Acts i V (eval s i V) := by
  rw [eval_eq]
  exact (mono_acts s i V).mul (inside_acts s i V)
end Team
end
end Sharp.Uniform.Zed

/-! # Running each slot simultaneously across the control coordinates -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)

set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] {i j : I} {k L g : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem commute_in {A : I → Abel.Sq X} {B : Abel.Sq X} {w : List I}
    (h : ∀ i ∈ w, Commute (A i) B) :
    Commute (word A w) B := by
  induction w with
  | nil => exact Commute.one_left _
  | cons i w ih =>
    exact (h i (List.mem_cons_self ..)).mul_left (ih (fun j e => h j (List.mem_cons_of_mem _ e)))
omit [DecidableEq I] [Fintype I] in
theorem word_mul {A B : I → Abel.Sq X} (h : ∀ i j, i ≠ j → Commute (A i) (B j))
    {w : List I} (nd : w.Nodup) :
    word (fun i => A i*B i) w = word A w * word B w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    obtain ⟨e,l⟩ := List.nodup_cons.mp nd
    have g : Commute (word A w) (B i) := commute_in (fun j t => h j i (fun q => e (q ▸ t)))
    change A i * B i * word _ w = A i * word A w * (B i * word B w)
    rw [ih l,← mul_assoc,← mul_assoc, mul_assoc (A i) (B i),← g.eq]
    simp [mul_assoc]
omit [DecidableEq I] [Fintype I] in
theorem grid {J : Type} (M : J → I → Abel.Sq X)
    (h : ∀ a b i j, i ≠ j → Commute (M a i) (M b j))
    {w : List I} (nd : w.Nodup) (l : List J) :
    word (fun j => word (M j) w) l = word (fun i => word (fun j => M j i) l) w := by
  induction l with
  | nil =>
    change 1 = word (fun _ => 1) w
    simp [word]
  | cons u l ih =>
    change word (M u) w * word _ l = word (fun i => M u i * word (fun j => M j i) l) w
    rw [ih,word_mul _ nd]
    intro i j ne
    exact (word_left (fun t => (h u t i j ne).symm) l).symm
omit [Fintype I] [DecidableEq I] in
theorem word_kron (A : I → Abel.Sq Y) (B : I → Abel.Sq X) (w : List I) :
    word (fun i => A i ⊗ₖ B i) w = word A w ⊗ₖ word B w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    change (A i ⊗ₖ B i)*word _ w = (A i*word A w) ⊗ₖ (B i * word B w)
    rw [ih,Matrix.mul_kronecker_mul]
omit [Fintype I] [DecidableEq I] in
theorem word_one (X : Type) [Fintype X] [DecidableEq X] (w : List I) :
    word (fun _ => (1:Abel.Sq X)) w = 1 := by simp [word]

abbrev Pad (g L : ℕ) := Fin g → Fin L
abbrev field (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) :=
  word (fun i => inside s i (V i)) (List.finRange g)

def layer (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) :=
  (Abel.RowBatch.power g (cx s.mono) ⊗ₖ (1:Abel.Sq X)) * field s V
variable {V : Fin g → Fin k → Abel.Sq X}
variable (comm : ∀ i j u v, Commute (V i u) (V j v))

include comm in
theorem together (s : Slot k L) :
    layer s V = word (fun i => eval s i (V i)) (List.finRange g) := by
  simp_rw [eval_eq]
  have e (i j : Fin g) (ne : i ≠ j) :
      Commute (mono s i X) (inside s j (V j)) :=
    (mono_acts s i (V i)).comm (inside_acts s j (V j)) ne (comm i j)
  rw [word_mul e (List.nodup_finRange _),layer]
  simp_rw [mono,push_kron]
  rw [word_kron,word_one]
  exact congrArg (fun A => (A ⊗ₖ (1:Abel.Sq X)) * field s V) (Abel.RowBatch.all_sites g (cx s.mono)).symm
include comm in
theorem play (t : Tile k)
    (ok : ∀ i, (List.ofFn (fun u => ((t.stage u).cstep (V i)).eval)).prod =
      (1 : Abel.Sq (Fin t.size)) ⊗ₖ word (V i) (List.finRange k)) :
    (List.ofFn (fun u => layer (t.stage u) V)).prod =
      (1 : Abel.Sq (Pad g t.size)) ⊗ₖ word (fun i => word (V i) (List.finRange k)) (List.finRange g) := by
  let M u i := eval (t.stage u) i (V i)
  have h (a b i j) (ne : i ≠ j) : Commute (M a i) (M b j) :=
    (eval_acts _ i (V i)).comm (eval_acts _ j (V j)) ne (comm i j)
  have e (i) : word (fun u => M u i) (List.finRange t.len) =
      (1 : Abel.Sq (Pad g t.size)) ⊗ₖ word (V i) (List.finRange k) := by
    change word (fun u => push i ((t.stage u).cstep (V i)).eval) _ = _
    rw [← push_word,word,← List.ofFn_eq_map,ok,push_kron,Abel.RowBatch.put_one]
  simp_rw [together comm]
  rw [List.ofFn_eq_map]
  change word (fun u => word (M u) _) _ = _
  rw [grid M h (List.nodup_finRange _)]
  simp_rw [e]
  rw [word_kron,word_one]
end Team
end
end Sharp.Uniform.Zed

/-! # Restriction to a single control fiber -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)

set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {i : I}

variable {J : Type} {F : Y → J} {A B : Abel.Sq (Y × X)}

def Keeps (F : Y → J) (A : Abel.Sq (Y × X)) : Prop :=
  ∀ p q, A p q ≠ 0 → F p.1 = F q.1

def pin (F : Y → J) (t : J) (A : Abel.Sq (Y × X)) : Abel.Sq ({y // F y = t} × X) :=
  A.submatrix (fun u => (u.1.val,u.2)) (fun u => (u.1.val,u.2))

namespace Keeps
variable {t : J} [DecidableEq J]

omit [Fintype Y] [Fintype X] [DecidableEq J] in
theorem one : Keeps F (1 : Abel.Sq (Y × X)) := by
  intro p q h
  by_cases e : p=q
  · rw [e]
  exact (h (by simp [e])).elim
omit [DecidableEq Y] [DecidableEq X] in
theorem mul (a : Keeps F A) (b : Keeps F B) : Keeps F (A*B) := by
  intro p q h
  by_contra ne
  apply h
  rw [Matrix.mul_apply]
  exact sum_eq_zero fun z _ => by_contra fun hz =>
    ne ((a _ _ (left_ne_zero_of_mul hz)).trans (b _ _ (right_ne_zero_of_mul hz)))
omit [Fintype I] [DecidableEq I] in
theorem product {A : I → Abel.Sq (Y × X)} (a : ∀ i, Keeps F (A i)) (w : List I) :
    Keeps F (word A w) := by
  induction w with
  | nil => exact one
  | cons i w ih => exact (a i).mul ih
omit [Fintype Y] [Fintype X] [DecidableEq J] in
theorem pin_one : pin F t (1 : Abel.Sq (Y × X)) = 1 := by
  ext ⟨a,x⟩ ⟨c,z⟩
  simp [pin,Matrix.one_apply,Subtype.ext_iff]
omit [DecidableEq Y] [DecidableEq X] in
theorem pin_mul (a : Keeps F A) (B : Abel.Sq (Y × X)) :
    pin F t (A*B) = pin F t A * pin F t B := by
  ext ⟨u,v⟩ ⟨w,z⟩
  rw [pin,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  let f (p : {y // F y = t} × X) : Y × X := (p.1.val,p.2)
  have inj : Function.Injective f :=
    Function.Injective.prodMap Subtype.val_injective Function.injective_id
  symm
  refine Fintype.sum_of_injective f inj _ _ ?_ (fun _ => rfl)
  intro p bad
  by_contra h
  have e := a _ _ (left_ne_zero_of_mul h)
  exact bad ⟨(⟨p.1,e.symm.trans u.property⟩,p.2),rfl⟩
omit [Fintype I] [DecidableEq I] in
theorem pin_word {A : I → Abel.Sq (Y × X)} (a : ∀ i, Keeps F (A i)) (w : List I) :
    pin F t (word A w) = word (fun i => pin F t (A i)) w := by
  induction w with
  | nil => exact pin_one
  | cons i w ih =>
    change pin F t (A i * word A w) = pin F t (A i) * word _ w
    rw [(a i).pin_mul,ih]
omit [DecidableEq X] [DecidableEq Y] in
theorem pin_comm (a : Keeps F A) (b : Keeps F B) (e : Commute A B) :
    Commute (pin F t A) (pin F t B) := by
  rw [Commute,SemiconjBy,← a.pin_mul,← b.pin_mul,e.eq]

theorem pin_sq (a : Keeps F A) (e : A*A=1) : pin F t A * pin F t A = 1 := by
  rw [← a.pin_mul,e,pin_one]
end Keeps
end Team
end
end Sharp.Uniform.Zed

/-! # Active words preserve the activation mask and remain involutions -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel

open Sharp.Abel.Schedule (Step)
set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] {i j : I} {k L g : ℕ}
variable {V : Fin k → Abel.Sq X} {s : Slot k L}

theorem inside_sq (S : Step Y X) (sq : S.R*S.R = 1) : S.inside*S.inside = 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.mul_apply]
  by_cases h : a ∈ S.active
  · by_cases l : b ∈ S.active
    · let f (p : S.active × X) : Y × X := (p.1.val,p.2)
      have inj : Function.Injective f :=
        Function.Injective.prodMap Subtype.val_injective Function.injective_id
      have e : (S.R * S.R) (⟨a,h⟩,x) (⟨b,l⟩,y) = (1:Abel.Sq (Y × X)) (a,x) (b,y) := by
        rw [sq]; simp [Matrix.one_apply,Subtype.ext_iff]
      rw [← e, Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective f inj
      · intro p bad
        have u : p.1 ∉ S.active := fun v => bad ⟨(⟨p.1,v⟩,p.2),rfl⟩
        simp [Step.inside,h,u]
      · intro p
        simp [f,Step.inside,h,l,p.1.property]
    have ne : a ≠ b := fun e => l (e ▸ h)
    rw [Matrix.one_apply,ite_eq_right (fun e => ne (congrArg Prod.fst e))]
    apply sum_eq_zero
    intro p _
    by_cases u : p.1 ∈ S.active <;> simp [Step.inside,h,l,u]
  rw [sum_eq_single_of_mem (a,x) (mem_univ _)]
  · simp [Step.inside,h,Matrix.one_apply]
  intro p _ ne
  simp only [Step.inside,Matrix.of_apply,dite_eq_right h,ite_eq_right (Ne.symm ne),zero_mul]

theorem push_sq (s : Slot k L) (sq : (s.cstep V).R * (s.cstep V).R = 1) (i : I) :
    inside s i V * inside s i V = 1 := by
  rw [inside,← push_mul,inside_sq _ sq,push_one]

export Sharp.Uniform.Team (mask mem_mask Fiber active head touch touch_sparse)

theorem safe (s : Slot k L) (i : Fin g) (V : Fin k → Abel.Sq X) : Keeps (mask s) (inside s i V) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ h
  simp only [inside,push,Matrix.of_apply,Step.inside,Slot.cstep] at h
  have e : Function.update u i (v i) = v := not_not.mp fun r => h (ite_eq_right r)
  rw [ite_eq_left e] at h
  ext j
  rw [mem_mask,mem_mask]
  change u j ∈ s.active ↔ v j ∈ s.active
  by_cases d : j=i
  · subst j
    by_cases a : u i ∈ s.active
    · have l : v i ∈ s.active := by
        by_contra m
        simp [a,m] at h
      exact iff_of_true a l
    have r : (u i,x) = (v i,y) := by
      by_contra ne
      simp only [dite_eq_right a,ite_eq_right ne,ne_eq,not_true_eq_false] at h
    rw [show u i = v i from congrArg Prod.fst r]
  have z : u j = v j := by simpa [d] using congrFun e j
  rw [z]

theorem safe_all (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) : Keeps (mask s) (field s V) :=
  Keeps.product (fun i => safe s i (V i)) _
end Team
end
end Sharp.Uniform.Zed

/-! # Computing the action of one active slot on its mask fiber -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)
open Sharp.Abel.Schedule (Step)
set_option synthInstance.maxSize 1100

namespace Team
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {i : I}
    {k L g : ℕ}

open Function
variable {s : Slot k L} {f : Finset (Fin g)}
    {V : Fin g → Fin k → Abel.Sq X}

def localOp (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) (f : Finset (Fin g)) (i : f) :=
  pin (mask s) f (inside s i.val (V i))

theorem local_eq (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) (f : Finset (Fin g)) (i : f) :
    localOp s V f i = ∑ t, cx (touch s i t) ⊗ₖ word (V i) (s.w t) := by
  ext ⟨p,x⟩ ⟨q,y⟩
  have a := (active p _).mpr i.property
  have b := (active q _).mpr i.property
  by_cases c : update p.val i (q.val i) = q.val <;>
    simp [localOp,pin,inside,push,touch,head,Step.inside,Slot.cstep,a,b,c,Matrix.sum_apply]

theorem off (s : Slot k L) (V : Fin g → Fin k → Abel.Sq X) {i : Fin g} (e : i ∉ f) :
    pin (mask s) f (inside s i (V i)) = 1 := by
  ext ⟨p,x⟩ ⟨q,y⟩
  have a := mt (active p i).mp e
  simp [pin,inside,push,Step.inside,Slot.cstep,a,Matrix.one_apply]
  by_cases h : p.val i = q.val i
  · simp [← h,Subtype.ext_iff]
    split_ifs <;> first | rfl | tauto
  · have ne : p ≠ q := by rintro rfl; exact h rfl
    simp [h,ne]
end Team
end
end Sharp.Uniform.Zed

/-! # Enumerating only the active rows of each fiber -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)

set_option synthInstance.maxSize 1100

namespace Team
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {i j : I}
    {k L g : ℕ}

variable {s : Slot k L} {f : Finset (Fin g)}
    {V : Fin g → Fin k → Abel.Sq X}

theorem inside_comm (s : Slot k L)
    (comm : ∀ i j u v, Commute (V i u) (V j v)) (i j : Fin g) :
    Commute (inside s i (V i)) (inside s j (V j)) := by
  by_cases h : i=j
  · subst j; exact Commute.refl _
  exact (inside_acts s i (V i)).comm (inside_acts s j (V j)) h (comm i j)

theorem local_square (s : Slot k L) (f : Finset (Fin g)) (i : f)
    (sq : (s.cstep (V i.val)).R * (s.cstep (V i.val)).R = 1) :
    localOp s V f i * localOp s V f i = 1 :=
  (safe s i.val (V i.val)).pin_sq (push_sq s sq i.val)

theorem local_comm (s : Slot k L)
    (comm : ∀ i j u v, Commute (V i u) (V j v)) (f : Finset (Fin g)) (i j : f) :
    Commute (localOp s V f i) (localOp s V f j) :=
  (safe s i.val (V i.val)).pin_comm (safe s j.val (V j.val)) (inside_comm s comm _ _)
omit [Fintype I] in
theorem filter {M : I → Abel.Sq X} (f : Finset I) (off : ∀ i ∉ f, M i = 1) (w : List I) :
    word M w = word M (w.filter (fun i => i ∈ f)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases e : i ∈ f
    · simp only [word] at *
      simp [e,ih]
    · simp only [word] at *
      simp [e,ih,off i e]
omit [Fintype I] [DecidableEq I] in
theorem permute {M : I → Abel.Sq X} (comm : ∀ i j, Commute (M i) (M j))
    {v w : List I} (p : v.Perm w) : word M v = word M w := by
  apply (p.map M).prod_eq'
  clear p
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact comm _ _

theorem measure {d : ℕ} (e : f ≃ Fin d) :
    ((List.finRange g).filter (fun i => i ∈ f)).Perm
      ((List.finRange d).map (fun i => (e.symm i).val)) := by
  have inj : Function.Injective (fun i => (e.symm i).val) :=
    Subtype.val_injective.comp e.symm.injective
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange g).filter _)
    ((List.nodup_finRange d).map inj)]
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
  constructor
  · intro hi; exact ⟨e ⟨i,hi⟩,by simp⟩
  rintro ⟨j,h⟩
  rw [← h]; exact (e.symm j).property

theorem pin_field {d : ℕ} (s : Slot k L)
    (comm : ∀ i j u v, Commute (V i u) (V j v))
    (f : Finset (Fin g)) (e : f ≃ Fin d) :
    pin (mask s) f (field s V) =
      word (fun i => localOp s V f (e.symm i)) (List.finRange d) := by
  let M i := pin (mask s) f (inside s i (V i))
  have pair (i j) : Commute (M i) (M j) :=
    (safe s i _).pin_comm (safe s j _) (inside_comm s comm _ _)
  rw [field,Keeps.pin_word (fun i => safe s i _),filter f (fun _ hi => off s V hi),
    permute pair (measure e),word,List.map_map]
  rfl
end Team
end
end Sharp.Uniform.Zed

/-! # Flattening, padding and distributing ordered products -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 7800
open Sharp.Abel
open Sharp.Abel (word)

set_option synthInstance.maxSize 1100

namespace Team
variable {I Y X : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] {i j : I} {k g : ℕ}

variable {m n d : ℕ} {J : Type} [Fintype J]

theorem sum_product (A : Fin d → J → Abel.Sq X) :
    (∑ w : Fin d → J, (List.ofFn fun i => A i (w i)).prod) =
      (List.ofFn fun i => ∑ j, A i j).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (n:=d) (fun _ => J)).sum_comp,Fintype.sum_prod_type]
    simp only [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    simp only [← mul_sum,ih (fun i => A i.succ),← sum_mul]

theorem pad_prod (A : ℕ → Abel.Sq X) (h : ∀ i, m ≤ i → A i = 1) (le : m ≤ n) :
    (List.ofFn fun i : Fin n => A i.val).prod =
      (List.ofFn fun i : Fin m => A i.val).prod := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n le ih => rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,Fin.val_last,h _ le,mul_one];exact ih

def get (A : Fin m → Abel.Sq X) (i : ℕ) := if h : i<m then A ⟨i,h⟩ else 1

def rows (A : Fin m → Abel.Sq X) (g k : ℕ) (i : Fin g) (j : Fin k) := get A (i.val*k+j.val)

theorem join (A : Fin m → Abel.Sq X) (fits : m ≤ g*k) :
    word (fun i => word (rows A g k i) (List.finRange k)) (List.finRange g) =
      word A (List.finRange m) := by
  have q := pad_prod (get A) (fun i h => dite_eq_right (Nat.not_lt.mpr h)) fits
  rw [List.ofFn_mul,List.prod_flatten,List.map_ofFn] at q
  unfold rows
  simpa [word,← List.ofFn_eq_map,Function.comp_def,rows,get] using q

theorem padded (A : Fin k → Abel.Sq X) (w : List (Fin k)) (le : w.length ≤ d) :
    (List.ofFn fun i : Fin d => if h : i.val < w.length then A (w.get ⟨i.val,h⟩) else 1).prod =
      word A w := by
  let f i := if h : i < w.length then A (w.get ⟨i,h⟩) else 1
  have q := pad_prod f (fun i h => dite_eq_right (Nat.not_lt.mpr h)) le
  refine q.trans ?_
  simp only [f,Fin.isLt,dite_true,Fin.eta]
  rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rfl

theorem kron_prod (A : Fin d → Abel.Sq X) (B : Fin d → Abel.Sq Y) :
    (List.ofFn fun i => A i ⊗ₖ B i).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod := by
  simp only [List.ofFn_eq_map]
  exact word_kron A B _
end Team
end
end Sharp.Uniform.Zed
