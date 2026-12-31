import Submission.Sharp.UniformZBundleRun
import Submission.Sharp.CRational

set_option autoImplicit false

set_option maxHeartbeats 180000
set_option maxRecDepth 7800

/-! # Recognizing a rational subalgebra of the complex setup scalars -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

set_option synthInstance.maxSize 2600

def collapse : ℂ → ℚ := Function.invFun (Rat.cast : ℚ → ℂ)

@[simp] theorem collapse_cast (a : ℚ) : collapse (a:ℂ) = a :=
  Function.leftInverse_invFun (Rat.cast_injective (α:=ℂ)) _

structure Money (b : Bench mode ι) (a : ι → ℂ) : Prop where
  weight : Weight b fun i => collapse (a i)
  exact : ∀ i, (collapse (a i):ℂ) = a i

namespace Money
variable {a d : ι → ℂ} {P : ι → Prop}

theorem via (h : Money b a) (e : c.PolyReads b f) : Money c fun j => a (f j) :=
  ⟨h.weight.via e,fun _ => h.exact _⟩

theorem congr (h : Money b a) (e : ∀ i, a i = d i) : Money b d := (funext e : a = d) ▸ h

theorem cast {u : ι → ℚ} (h : Weight b u) : Money b (fun i => (u i:ℂ)) :=
  ⟨h.congr fun _ => (collapse_cast _).symm,fun _ => by simp⟩

theorem zero : Money b (fun _ => 0) := (cast Weight.zero).congr fun _ => by simp

theorem one : Money b (fun _ => 1) := (cast Weight.one).congr fun _ => by simp

theorem neg (h : Money b a) : Money b (fun i => -a i) :=
  (cast h.weight.neg).congr fun _ => by rw [Rat.cast_neg,h.exact]

theorem mul (h : Money b a) (g : Money b d) : Money b (fun i => a i * d i) :=
  (cast (h.weight.mul g.weight)).congr fun _ => by rw [Rat.cast_mul,h.exact,g.exact]

theorem isZero (h : Money b a) : b.Decides fun i => a i = 0 :=
  h.weight.isZero.of_iff fun i => by rw [← Rat.cast_eq_zero (α:=ℂ),h.exact]

theorem cases (test : b.Decides P)
    (l : Money (b.onlyWhere P) fun i => a i.val)
    (r : Money (b.onlyWhere fun i => ¬ P i) fun i => a i.val) : Money b a := by
  refine ⟨Weight.cases test l.weight r.weight,fun i => ?_⟩
  by_cases h : P i
  · exact l.exact ⟨i,h⟩
  · exact r.exact ⟨i,h⟩

theorem branch [DecidablePred P] (test : b.Decides P)
    (h : Money b a) (g : Money b d) : Money b (fun i => if P i then a i else d i) := by
  refine cases test ((h.via (restricted b _)).congr ?_) ((g.via (restricted b _)).congr ?_)
  · intro i; exact (ite_eq_left i.property).symm
  · intro i; exact (ite_eq_right i.property).symm
end Money
end
end Sharp.Uniform.Zed

/-! # Generated rational entries and certified support inside complex operators -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y Z W : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z} {w : Space b W}
    {f : κ → ι} {A B : Mat X Y}

structure Entry (x : Space b X) (y : Space b Y) (A : Mat X Y) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, X (f j), ∀ v : ∀ j, Y (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
      c.PolyWord (fun j => y.rank (f j) (v j)) → Money c (fun j => A (f j) (u j) (v j))

namespace Entry

theorem via (h : Entry x y A) (e : c.PolyReads b f) :
    Entry (x.via e) (y.via e) (fun j => A (f j)) :=
  ⟨fun t => h.get (t.next e)⟩

theorem congr (h : Entry x y A) (e : ∀ i, A i = B i) : Entry x y B :=
  (funext e : A = B) ▸ h

theorem one [∀ i, DecidableEq (X i)] : Entry x x (fun _ => 1) := by
  constructor
  intro κ c f e u v a l
  exact (Money.branch (Space.eq (x:=x.via e) a l) Money.one Money.zero).congr fun i =>
    (Matrix.one_apply ..).symm

theorem smul {k : ι → ℂ} (h : Entry x y A) (v : Money b k) :
    Entry x y (fun i => k i • A i) :=
  ⟨fun e u t a l => (v.via e).mul (h.get e u t a l)⟩

theorem submatrix {F : ∀ i, Z i → X i} {G : ∀ i, W i → Y i}
    (h : Entry x y A) (r : Func z x F) (s : Func w y G) :
    Entry z w (fun i => (A i).submatrix (F i) (G i)) :=
  ⟨fun e u v a l => h.get e _ _ (r.get e u a) (s.get e v l)⟩

theorem kron {M : Mat Z W} (h : Entry x y A) (g : Entry z w M) :
    Entry (x.prod z) (y.prod w) (fun i => A i ⊗ₖ M i) := by
  constructor
  intro κ c f e u v a l
  exact (h.get e (fun j => (u j).1) (fun j => (v j).1)
    (Space.fst (x:=x.via e) (y:=z.via e) a)
    (Space.fst (x:=y.via e) (y:=w.via e) l)).mul
    (g.get e (fun j => (u j).2) (fun j => (v j).2)
      (Space.snd (x:=x.via e) (y:=z.via e) a)
      (Space.snd (x:=y.via e) (y:=w.via e) l))

theorem rat (h : Entry x y A) :
    Uniform.Entry x y fun i => Matrix.of fun u v => collapse (A i u v) :=
  ⟨fun e u v a d => (h.get e u v a d).weight⟩

theorem exact (h : Entry x y A) (i : ι) (u : X i) (v : Y i) :
    (collapse (A i u v):ℂ) = A i u v := by
  let s := x.prod y
  have a := (Func.fst x y).get s.base (fun t => t.2) s.token
  have d := (Func.snd x y).get s.base (fun t => t.2) s.token
  exact (h.get s.base _ _ a d).exact ⟨i,u,v⟩
end Entry
end
end Sharp.Uniform.Zed

/-! # Transport between rational sparse operators and their complex action -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

set_option synthInstance.maxSize 2600
open Abel (cx)
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y} {A : Mat X Y} {B : Uniform.Mat X Y}
    {d W : ι → ℕ}

theorem Entry.cast (h : Uniform.Entry x y B) :
    Entry x y (fun i => cx (B i)) := ⟨fun e u v a b => Money.cast (h.get e u v a b)⟩

theorem Entry.eq (h : Entry x y A) (i : ι) :
    cx (Matrix.of (fun u v => collapse (A i u v))) = A i := by
  ext u v
  exact h.exact i u v

theorem rat_sparse {U V : Type} [Fintype U] [Fintype V] {L : Matrix U V ℚ} {t : ℕ}
    (h : Abel.Sparse (cx L) t) : Sharp.Sparse L t := by
  simpa [Sharp.Sparse,Abel.Sparse] using h
variable [∀ i, Fintype (Y i)]
variable [∀ i, Fintype (X i)] {U : Uniform.Mat X X}

theorem Per.cast (h : Uniform.Per x d U W) : Per x d (fun i => cx (U i)) W := h
variable [∀ i, DecidableEq (Y i)]

theorem Copies.cast (h : Uniform.Copies x y d U W) : Copies x y d (fun i => cx (U i)) W :=
  (Per.cast h.run).congr fun i => by simp
end
end Sharp.Uniform.Zed
