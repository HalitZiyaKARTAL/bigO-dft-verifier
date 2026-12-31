import Submission.Sharp.CyclicShapeCode
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # A layer of independent Fourier transforms

A group of coordinates sharing one key is one product transform.
Dummy coordinates of order one allow disjoint blocks to share the
same index set. Scale changes and row selection precede the transforms.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {X : Type}

structure Panel (X : Type) where
  n : ℕ
  key : X → X
  order : X → Fin n → ℕ
  digit : X → Fin n → ℕ
  src : X → X
  coeff : X → ℂ

namespace Panel

structure Good (P : Panel X) (M : ℕ) : Prop where
  stable : ∀ x, P.key (P.key x) = P.key x
  same : ∀ x, P.order (P.key x) = P.order x
  cap : ∀ x a, P.order x a ≤ M
  bound : ∀ x a, P.digit x a < P.order x a
  unique : ∀ x y, P.key x = P.key y → P.digit x = P.digit y → x = y
  full : ∀ x d, (∀ a, d a < P.order x a) → ∃ y, P.key y = P.key x ∧ P.digit y = d
variable (P : Panel X)

def point (x y : X) : ℂ :=
  ∏ a, knot (P.order x a) ^ (P.digit x a * P.digit y a)
section
variable [DecidableEq X]

def block : Matrix X X ℂ := Matrix.of fun x y => if P.key x = P.key y then P.point x y else 0

def weight : Matrix X X ℂ := Matrix.of fun x y => if P.src x = y then P.coeff x else 0
variable [Fintype X]

def mat := P.block * P.weight

theorem weight_vec (z : X → ℂ) (x : X) :
    (P.weight.mulVec z) x = P.coeff x * z (P.src x) := by
  simp [weight,Matrix.mulVec,dotProduct,ite_mul]

theorem eval (z : X → ℂ) (x : X) :
    P.mat.mulVec z x =
      ∑ y, if P.key x = P.key y then P.point x y * (P.coeff y * z (P.src y)) else 0 := by
  rw [mat,← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, block, Matrix.of_apply, ite_mul, zero_mul]
  refine sum_congr rfl ?_
  intro y _
  rw [show (∑ j, P.weight y j * z j) = _ from weight_vec P z y]
end

def route (f : X → X) (c : X → ℂ) : Panel X :=
  ⟨0,id,fun _ _ => 1,fun _ _ => 0,f,c⟩

theorem route_good (f : X → X) (c : X → ℂ) (M : ℕ) : (route f c).Good M :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ a => Fin.elim0 a,fun _ _ => zero_lt_one,
    fun _ _ h _ => h,fun x _ _ => ⟨x,rfl,funext fun a => Fin.elim0 a⟩⟩

theorem route_eval [Fintype X] [DecidableEq X] (f : X → X) (c : X → ℂ) (z : X → ℂ) (x : X) :
    (route f c).mat.mulVec z x = c x * z (f x) := by
  simp [eval,point,route]
end Panel

def family {I : Type} [Fintype I] {X : I → Type} (A : ∀ i, Matrix (X i) (X i) ℂ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
section
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}

omit [DecidableEq I] in
@[simp] theorem family_apply (A : ∀ i, Matrix (X i) (X i) ℂ) (x y : ∀ i, X i) :
    family A x y = ∏ i, A i (x i) (y i) := rfl
omit [DecidableEq I] in
theorem family_one [∀ i, DecidableEq (X i)] :
    family (fun i => (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  ext x y
  simp [Matrix.one_apply,prod_boole,funext_iff]

theorem family_mul [∀ i, Fintype (X i)] (A B : ∀ i, Matrix (X i) (X i) ℂ) :
    family A * family B = family (fun i => A i * B i) := by
  ext x y
  simp only [family_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ:=X)]
  simp [prod_mul_distrib]
end
end
end Sharp.Cyclic

/-! # Polynomial generation of panel descriptors -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {X : ι → Type} {x : Space b X} {P : ι → Prop}
  {z : ∀ i, X i → ℂ} {L : ∀ i, Panel (X i)}

structure Coeffs (x : Space b X) (z : ∀ i, X i → ℂ) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ i, X (f i), c.PolyWord (fun i => x.rank (f i) (u i)) →
      c.Computes sc (fun i => z (f i) (u i))

namespace Coeffs

theorem one : Coeffs x fun _ _ => 1 := ⟨fun _ _ _ => Can.one⟩

theorem const {a : ι → ℂ} (h : b.Computes sc a) :
    Coeffs x fun i _ => a i := ⟨fun e _ _ => pull e h⟩

theorem via (h : Coeffs x z) (e : c.PolyReads b f) :
    Coeffs (x.via e) (fun i => z (f i)) := ⟨fun a => h.get (a.next e)⟩

theorem scan (h : Coeffs x z) : x.scan.Computes sc fun j => z j.1 j.2 :=
  h.get x.base _ x.token
end Coeffs

structure Made (x : Space b X) (L : ∀ i, Panel (X i)) : Prop where
  len : b.PolyWord (fun i => (L i).n)
  key : Func x x (fun i => (L i).key)
  src : Func x x (fun i => (L i).src)
  coeff : Coeffs x (fun i => (L i).coeff)
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ i, X (f i), c.PolyWord (fun i => x.rank (f i) (u i)) →
      ∀ a : ∀ i, Fin (L (f i)).n, c.PolyWord (fun i => (a i).val) →
        c.PolyWord (fun i => (L (f i)).order (u i) (a i)) ∧
        c.PolyWord (fun i => (L (f i)).digit (u i) (a i))

namespace Made

theorem via (h : Made x L) (e : c.PolyReads b f) :
    Made (x.via e) (fun i => L (f i)) :=
  ⟨draw e h.len,h.key.via e,h.src.via e,h.coeff.via e,fun a => h.get (a.next e)⟩

theorem route {F : ∀ i, X i → X i} (h : Func x x F) (w : Coeffs x z) :
    Made x (fun i => Panel.route (F i) (z i)) :=
  ⟨.wc 0,Func.id _,h,w,fun _ _ _ _ _ => ⟨.wc 1,.wc 0⟩⟩

theorem cases (d : b.Decides P)
    (l : Made (x.via (restricted b P)) (fun i => L i.val))
    (r : Made (x.via (restricted b fun i => ¬P i)) (fun i => L i.val)) :
    Made x L := by
  refine ⟨casesN d l.len r.len,⟨?_⟩,⟨?_⟩,⟨?_⟩,?_⟩
  · intro κ c f e u v
    exact casesN (decidesVia d e)
      (l.key.get (restrictMap e P) (fun i => u i.val) (draw (restricted c _) v))
      (r.key.get (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) v))
  · intro κ c f e u v
    exact casesN (decidesVia d e)
      (l.src.get (restrictMap e P) (fun i => u i.val) (draw (restricted c _) v))
      (r.src.get (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) v))
  · intro κ c f e u v
    exact casesM (decidesVia d e)
      (l.coeff.get (restrictMap e P) (fun i => u i.val) (draw (restricted c _) v))
      (r.coeff.get (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) v))
  intro κ c f e u v a w
  have p := l.get (restrictMap e P) (fun i => u i.val) (draw (restricted c _) v)
    (fun i => a i.val) (draw (restricted c _) w)
  have q := r.get (restrictMap e (fun i => ¬P i)) (fun i => u i.val) (draw (restricted c _) v)
    (fun i => a i.val) (draw (restricted c _) w)
  exact ⟨casesN (decidesVia d e) p.1 q.1,casesN (decidesVia d e) p.2 q.2⟩
end Made
end
end Sharp.Cyclic

/-! # Bounded-length schedules with polynomial local setup -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X : ι → Type} {x : Space b X} {P : ι → Prop}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {m n : ℕ}
  {A B : ∀ i, Matrix (X i) (X i) ℂ}

def Flow (x : Space b X) (M : ι → ℕ) : ℕ → (∀ i, Matrix (X i) (X i) ℂ) → Prop
  | 0,A => ∀ i, A i = 1
  | n+1,A => ∃ (B : ∀ i, Matrix (X i) (X i) ℂ) (L : ∀ i, Panel (X i)),
    Flow x M n B ∧ Made x L ∧ (∀ i, (L i).Good (M i)) ∧ ∀ i, A i = (L i).mat * B i

namespace Flow

theorem refl (x : Space b X) (M : ι → ℕ) : Flow x M 0 (fun _ => 1) := fun _ => rfl

theorem congr (h : Flow x M n A) (eq : ∀ i, A i = B i) : Flow x M n B := funext eq ▸ h

theorem step {L : ∀ i, Panel (X i)} (h : Made x L) (p : ∀ i, (L i).Good (M i)) :
    Flow x M 1 (fun i => (L i).mat) :=
  ⟨_,_,refl x M,h,p,fun _ => (Matrix.mul_one _).symm⟩

theorem route {F : ∀ i, X i → X i} {z : ∀ i, X i → ℂ}
    (h : Func x x F) (w : Coeffs x z) :
    Flow x M 1 (fun i => (Panel.route (F i) (z i)).mat) :=
  step (Made.route h w) (fun _ => Panel.route_good ..)

theorem mul (h : Flow x M m A) (g : Flow x M n B) :
    Flow x M (n+m) (fun i => A i * B i) := by
  induction m generalizing A with
  | zero => exact g.congr fun i => by rw [h i, Matrix.one_mul]
  | succ m ih =>
    obtain ⟨C,L,t,u,p,eq⟩ := h
    exact ⟨_,_,ih t,u,p,fun i => by dsimp only; rw [eq i, Matrix.mul_assoc]⟩

theorem pad (h : Flow x M m A) (le : m ≤ n) : Flow x M n A := by
  induction le with
  | refl => exact h
  | step h ih =>
    refine ((route (Func.id x) Coeffs.one).mul ih).congr ?_
    intro i
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    rw [← Matrix.mulVec_mulVec]
    ext a
    rw [Panel.route_eval,one_mul]; rfl

theorem cases (d : b.Decides P)
    (l : Flow (x.via (restricted b P)) (M ∘ Subtype.val) n (fun i => A i.val))
    (r : Flow (x.via (restricted b fun i => ¬P i)) (M ∘ Subtype.val) n (fun i => A i.val)) :
    Flow x M n A := by
  classical
  induction n generalizing A with
  | zero => exact fun i => if t : P i then l ⟨i,t⟩ else r ⟨i,t⟩
  | succ n ih =>
    obtain ⟨B₁,L₁,a₁,b₁,c₁,d₁⟩ := l
    obtain ⟨B₂,L₂,a₂,b₂,c₂,d₂⟩ := r
    let B (i : ι) : Matrix (X i) (X i) ℂ := if t : P i then B₁ ⟨i,t⟩ else B₂ ⟨i,t⟩
    let L (i : ι) : Panel (X i) := if t : P i then L₁ ⟨i,t⟩ else L₂ ⟨i,t⟩
    refine ⟨B,L,ih ?_ ?_,Made.cases d ?_ ?_,?_,?_⟩
    · exact a₁.congr fun i => by simp [B,i.property]
    · exact a₂.congr fun i => by simp [B,i.property]
    · rwa [show (fun i : Subtype P => L i.val) = L₁ from
        funext fun i => by simp [L,i.property]]
    · rwa [show (fun i : {i // ¬P i} => L i.val) = L₂ from
        funext fun i => by simp [L,i.property]]
    · intro i
      by_cases t : P i
      · simpa [L,t] using c₁ ⟨i,t⟩
      · simpa [L,t] using c₂ ⟨i,t⟩
    intro i
    by_cases t : P i
    · simpa [B,L,t] using d₁ ⟨i,t⟩
    · simpa [B,L,t] using d₂ ⟨i,t⟩
end Flow
end
end Sharp.Cyclic

/-! # Schedules specified by their action on vectors -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
variable {X : ι → Type} {x : Space b X} {P : ι → Prop}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {M : ι → ℕ} {m n : ℕ}
  {A B : ∀ i, Matrix (X i) (X i) ℂ}
variable {T U : ∀ i, (X i → ℂ) → X i → ℂ}

def Acts (x : Space b X) (M : ι → ℕ) (n : ℕ) (T : ∀ i, (X i → ℂ) → X i → ℂ) : Prop :=
  ∃ A, Flow x M n A ∧ ∀ i z, (A i).mulVec z = T i z

theorem Flow.acts (h : Flow x M n A) :
    Acts x M n (fun i => (A i).mulVec) := ⟨A,h,fun _ _ => rfl⟩

namespace Acts

theorem flow (h : Acts x M n (fun i => (A i).mulVec)) : Flow x M n A := by
  obtain ⟨_,p,q⟩ := h
  exact p.congr fun i => Matrix.ext_iff_mulVec.mpr (q i)

theorem congr (h : Acts x M n T) (eq : ∀ i z u, T i z u = U i z u) : Acts x M n U :=
  (show T = U from funext fun i => funext fun z => funext (eq i z)) ▸ h

theorem pad (h : Acts x M m T) (le : m ≤ n) : Acts x M n T := by
  obtain ⟨A,p,q⟩ := h
  exact ⟨A,p.pad le,q⟩

theorem refl (x : Space b X) (M : ι → ℕ) : Acts x M 0 (fun _ => id) :=
  ⟨_,Flow.refl x M,fun _ => Matrix.one_mulVec⟩

theorem comp (h : Acts x M m T) (g : Acts x M n U) :
    Acts x M (n+m) (fun i z => T i (U i z)) := by
  obtain ⟨A,p,q⟩ := h
  obtain ⟨B,r,s⟩ := g
  refine ⟨_,p.mul r,?_⟩
  intro i z
  rw [← Matrix.mulVec_mulVec,s,q]

theorem route {F : ∀ i, X i → X i} {z : ∀ i, X i → ℂ}
    (h : Func x x F) (w : Coeffs x z) :
    Acts x M 1 (fun i v u => z i u * v (F i u)) :=
  ⟨_,Flow.route h w,fun _ _ => funext fun _ => Panel.route_eval ..⟩

theorem diag {z : ∀ i, X i → ℂ} (w : Coeffs x z) :
    Acts x M 1 (fun i v u => z i u * v u) := route (Func.id x) w

theorem read {F : ∀ i, X i → X i} (h : Func x x F) :
    Acts x M 1 (fun i v u => v (F i u)) :=
  (route h Coeffs.one).congr fun _ _ _ => one_mul _

theorem cases (d : b.Decides P)
    (l : Acts (x.via (restricted b P)) (M ∘ Subtype.val) n (fun i => T i.val))
    (r : Acts (x.via (restricted b fun i => ¬P i)) (M ∘ Subtype.val) n (fun i => T i.val)) :
    Acts x M n T := by
  classical
  obtain ⟨A₁,p₁,q₁⟩ := l
  obtain ⟨A₂,p₂,q₂⟩ := r
  let A (i : ι) : Matrix (X i) (X i) ℂ := if t : P i then A₁ ⟨i,t⟩ else A₂ ⟨i,t⟩
  refine ⟨A,Flow.cases d ?_ ?_,?_⟩
  · exact p₁.congr fun i => by simp [A,i.property]
  · exact p₂.congr fun i => by simp [A,i.property]
  intro i z
  by_cases t : P i
  · simpa [A,t] using q₁ ⟨i,t⟩ z
  · simpa [A,t] using q₂ ⟨i,t⟩ z
end Acts
end
end Sharp.Cyclic
