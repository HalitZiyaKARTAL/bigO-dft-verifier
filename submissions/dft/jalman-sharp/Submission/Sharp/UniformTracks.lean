import Submission.Sharp.UniformPanelTop
import Submission.Sharp.UniformZCast
import Submission.Sharp.UniformZCostCopy
import Submission.Sharp.CShareNext

set_option autoImplicit false

set_option maxHeartbeats 180000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Realizing frequency multipliers as generated changes of coordinates -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {S : ∀ i, Abel.Spectrum (X i)} {a v : ∀ i, X i → ℂ}

/-- For every output label the scalar phase reads a unique, computed input. -/
def Carrier (x : Space b X) (S : ∀ i, Abel.Spectrum (X i)) (a : ∀ i, X i → ℂ) : Prop :=
  ∃ F : ∀ i, X i → X i, Func x x F ∧
    ∀ i u w, (S i).scalar (a i) u w = if F i u = w then 1 else 0

namespace Carrier

theorem congr (h : Carrier x S a) (eq : ∀ i ξ, a i ξ = v i ξ) :
    Carrier x S v := (funext fun i => funext (eq i) : a = v) ▸ h

theorem entry (h : Carrier x S a) : Entry x x (fun i => (S i).scalar (a i)) := by
  obtain ⟨p,r,d⟩ := h
  constructor
  intro κ c f e u v g k
  exact (Money.branch (Space.eq (x:=x.via e) (r.get e u g) k) Money.one Money.zero).congr
    fun _ => (d _ _ _).symm

theorem one : Carrier x S (fun _ _ => 1) := by
  refine ⟨_,Func.id x,fun i u w => ?_⟩
  rw [Abel.Spectrum.scalar_one,Matrix.one_apply]
  rfl

theorem composition {T : Type} [Fintype T] [DecidableEq T] {P : Abel.Spectrum T}
    {f g : T → T} {u v : T → ℂ}
    (h : ∀ i j, P.scalar u i j = if f i = j then 1 else 0)
    (k : ∀ i j, P.scalar v i j = if g i = j then 1 else 0)
    (i j : T) :
    P.scalar (fun z => u z * v z) i j = if g (f i) = j then 1 else 0 := by
  rw [P.scalar_mul,Matrix.mul_apply,sum_eq_single (f i)]
  · rw [h,ite_eq_left rfl,one_mul,k]
  · intro w _ ne
    rw [h,ite_eq_right (Ne.symm ne),zero_mul]
  · simp

theorem mul (h : Carrier x S a) (k : Carrier x S v) :
    Carrier x S (fun i ξ => a i ξ * v i ξ) := by
  obtain ⟨p,r,d⟩ := h
  obtain ⟨q,t,u⟩ := k
  exact ⟨_,r.comp t,fun i => composition (f:=p i) (g:=q i) (d i) (u i)⟩

theorem cases {P : ι → Prop} (test : b.Decides P)
    (l : Carrier (x.via (restricted b P)) (fun i => S i.val) (fun i => a i.val))
    (r : Carrier (x.via (restricted b fun i => ¬ P i)) (fun i => S i.val) (fun i => a i.val)) :
    Carrier x S a := by
  classical
  obtain ⟨p,u,l⟩ := l
  obtain ⟨q,t,r⟩ := r
  refine ⟨fun i => if h : P i then p ⟨i,h⟩ else q ⟨i,h⟩,?_,?_⟩
  · constructor
    intro κ c f e v w
    apply casesN (decidesVia test e)
    · let d := restricted c fun i => P (f i)
      exact (u.get (restrictMap e P) _ (draw d w)).congr fun i => by
        rw [dite_eq_left i.property]; rfl
    · let d := restricted c fun i => ¬ P (f i)
      exact (t.get (restrictMap e (fun i => ¬ P i)) _ (draw d w)).congr fun i => by
        rw [dite_eq_right i.property]; rfl
  · intro i v w
    dsimp only
    by_cases hp : P i
    · simp only [dite_eq_left hp]; exact l ⟨i,hp⟩ _ _
    · simp only [dite_eq_right hp]; exact r ⟨i,hp⟩ _ _
end Carrier
end
end Sharp.Uniform.Zed

/-! # Tensoring controls with an effectively sparse scalar phase -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {M : ι → ℕ}

variable {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {y : Space b Y} {S : ∀ i, Abel.Spectrum (X i)} {a v : ∀ i, X i → ℂ}

variable {Z : ι → Type} {z : Space b Z}
    {A : ∀ i, X i → Abel.Sq (Y i)} {B : Mat Z Z}

def Seen (x : Space b X) (y : Space b Y) (S : ∀ i, Abel.Spectrum (X i))
    (A : ∀ i, X i → Abel.Sq (Y i)) :=
  Entry (y.prod x) (y.prod x) (fun i => (S i).lift (A i))

namespace Seen
theorem entry (h : Seen x y S A) :
    Entry (y.prod x) (y.prod x) (fun i => (S i).lift (A i)) := h

theorem const (h : Entry z z B) : Seen x z S (fun i _ => B i) :=
  (h.kron Entry.one).congr fun _ => (Abel.Spectrum.lift_const _ _).symm

theorem left (h : Seen x y S A) (u : Entry z z B) :
    Seen x (z.prod y) S (fun i ξ => B i ⊗ₖ A i ξ) := by
  constructor
  intro κ c f e v w l r
  have g (i : ι) (a d : (Z i × Y i) × X i) :
      (S i).lift (fun ξ => B i ⊗ₖ A i ξ) a d =
      B i a.1.1 d.1.1 * (S i).lift (A i) (a.1.2,a.2) (d.1.2,d.2) :=
    congrArg (fun M => M a.2 d.2)
      ((S i).scalar_smul (B i a.1.1 d.1.1) (fun ξ => A i ξ a.1.2 d.1.2))
  have a := Func.assoc z y x
  exact ((u.kron h.entry).get e _ _ (a.get e v l) (a.get e w r)).congr
    fun _ => (g _ _ _).symm

theorem right (h : Seen x y S A) (u : Entry z z B) :
    Seen x (y.prod z) S (fun i ξ => A i ξ ⊗ₖ B i) := by
  let a := (Func.swap y z).prod (Func.id x)
  refine ((h.left u).entry.submatrix a a).congr fun _ => ?_
  ext ⟨⟨y₁,z₁⟩,x₁⟩ ⟨⟨y₂,z₂⟩,x₂⟩
  simp only [Matrix.submatrix_apply,Prod.map_apply,Prod.swap_prod_mk,id_eq,
    Abel.Spectrum.lift_apply,Matrix.kroneckerMap_apply,mul_comm]
end Seen
end
end Sharp.Uniform.Zed

/-! # Uniform products of a variable number of character shifts -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {f : κ → ι}

variable {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {y : Space b Y} {S : ∀ i, Abel.Spectrum (X i)} {a v : ∀ i, X i → ℂ}

namespace Carrier
variable [∀ i, Fintype (Y i)] {a : ∀ i, Y i → X i → ℂ}

def term (y : Space b Y) (a : ∀ i, Y i → X i → ℂ) (i : ι) (j : ℕ) (ξ : X i) :=
  if h : j < y.n i then a i ((y.id i).symm ⟨j,h⟩) ξ else 1
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem term_all (i : ι) (ξ : X i) :
    ∏ j ∈ range (y.n i), term y a i j ξ = ∏ k, a i k ξ := by
  rw [prod_range,← Equiv.prod_comp (y.id i) (fun j => term y a i j.val ξ)]
  simp [term]
omit [(i : ι) → Fintype (Y i)] in
theorem advance_eq {F : ∀ i, Y i → X i → X i}
    (eq : ∀ i j v w, (S i).scalar (a i j) v w = if F i j v = w then 1 else 0)
    (i : ι) (j : ℕ) (h : j ≤ y.n i) :
    ∀ u w, (S i).scalar (fun ξ => ∏ k ∈ range j, term y a i k ξ) u w =
      if Space.advance x y F i u j = w then 1 else 0 := by
  induction j with
  | zero =>
    intro u w
    by_cases a : u=w <;> simp [Space.advance,a]
  | succ j ih =>
    intro u w
    have hj : j < y.n i := h
    simp only [Space.advance,dite_eq_left hj]
    simp only [prod_range_succ]
    have same : term y a i j = a i ((y.id i).symm ⟨j,h⟩) :=
      funext fun _ => dite_eq_left h
    simp only [same]
    exact composition (f:=fun u => Space.advance x y F i u j) (g:=F i ((y.id i).symm ⟨j,h⟩)) (ih (Nat.le_of_succ_le h)) (eq i _) _ _

theorem prod (y : Space b Y)
    (h : Carrier (x.via y.base) (fun i => S i.1) (fun i => a i.1 i.2)) :
    Carrier x S (fun i ξ => ∏ j, a i j ξ) := by
  obtain ⟨f,r,d⟩ := h
  let F (i : ι) (v : Y i) := f ⟨i,v⟩
  refine ⟨_,Space.fold_assign (x:=x) (y:=y) (F:=F) r,fun i => ?_⟩
  have a' := advance_eq (x:=x) (y:=y) (S:=S) (a:=a) (F:=F)
    (fun i j => d ⟨i,j⟩) i _ le_rfl
  simp only [term_all] at a'
  exact a'
end Carrier
end
end Sharp.Uniform.Zed

/-! # Character lists with effective translation maps -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

open Abel (Tone)
variable {X D : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)} [∀ i, AddCommGroup (D i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] {G : ∀ i, Tone (D i)} {u : ∀ i, X i → D i}
    {r t : ∀ i, Abel.Shared.Pair (S i) (G i)}

structure Tracks (x : Space b X) (s : Space b D) (S : ∀ i, Abel.Spectrum (X i))
    (G : ∀ i, Tone (D i)) (u : ∀ i, X i → D i) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ z : ∀ j, D (f j), c.PolyWord (fun j => s.rank (f j) (z j)) →
      Carrier (x.via e) (fun j => S (f j)) (fun j ξ => (G (f j)).χ (u (f j) ξ) (z j))

structure Trace (x : Space b X) (s : Space b D) (r : ∀ i, Abel.Shared.Pair (S i) (G i)) : Prop where
  left : Tracks x s S G fun i => (r i).x
  right : Tracks x s S G fun i => (r i).y

namespace Tracks
theorem via (h : Tracks x s S G u) (e : c.PolyReads b f) :
    Tracks (x.via e) (s.via e) (fun j => S (f j)) (fun j => G (f j)) (fun j => u (f j)) :=
  ⟨fun w => h.get (w.next e)⟩

theorem blank : Tracks x s S G (fun _ _ => 0) :=
  ⟨fun _ _ _ => Carrier.one.congr fun _ _ => (Tone.zero _ _).symm⟩

theorem scale {n : ι → ℕ} (h : Tracks x s S G u) (g : GroupOps s) (a : b.PolyWord n) :
    Tracks x s S G (fun i ξ => n i • u i ξ) := by
  constructor
  intro κ c f e z d
  refine (h.get e _ ((g.via e).scale (draw e a) d)).congr ?_
  intro i ξ
  rw [Tone.swap,Abel.Shared.chi_scale,Tone.swap _ (z i),Abel.Shared.chi_scale]
end Tracks

namespace Trace
theorem via (h : Trace x s r) (e : c.PolyReads b f) :
    Trace (x.via e) (s.via e) (fun j => r (f j)) := ⟨h.left.via e,h.right.via e⟩

theorem blank : Trace x s (fun i => Abel.Shared.Pair.blank (S i) (G i)) :=
  ⟨Tracks.blank,Tracks.blank⟩

theorem scale {n : ι → ℕ} (h : Trace x s r) (g : GroupOps s) (a : b.PolyWord n) :
    Trace x s (fun i => (r i).scale (n i)) := ⟨Tracks.scale h.left g a,h.right⟩

theorem congr (h : Trace x s r) (eq : ∀ i, r i = t i) : Trace x s t :=
  (funext eq : r = t) ▸ h

theorem cases {P : ι → Prop} (test : b.Decides P)
    (l : Trace (x.via (restricted b P)) (s.via (restricted b P)) (fun i => r i.val))
    (j : Trace (x.via (restricted b fun i => ¬ P i))
      (s.via (restricted b fun i => ¬ P i)) (fun i => r i.val)) :
    Trace x s r := by
  constructor <;> constructor <;> intro κ c f e z w <;> apply Carrier.cases (decidesVia test e)
  · exact l.left.get (restrictMap e P) _ (draw (restricted c _) w)
  · exact j.left.get (restrictMap e (fun i => ¬ P i)) _ (draw (restricted c _) w)
  · exact l.right.get (restrictMap e P) _ (draw (restricted c _) w)
  · exact j.right.get (restrictMap e (fun i => ¬ P i)) _ (draw (restricted c _) w)
end Trace
end
end Sharp.Uniform.Zed
