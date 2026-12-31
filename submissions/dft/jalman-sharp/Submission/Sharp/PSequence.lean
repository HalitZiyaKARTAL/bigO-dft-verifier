import Submission.Sharp.PGlyph
import Submission.Sharp.UniformPiece

set_option autoImplicit false

set_option maxHeartbeats 350000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 1700

/-! # Variable price programs on the control fibers -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Uniform.Zed.Team
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {d W : ι → ℕ}
    {X Y L T : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {x : Space b X} {y : Space b Y} {l : Space b L} {t : Space b T}
    {F : ∀ i, Y i → L i} {A : ∀ i, Abel.Sq (Y i × X i)}

section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq K] {f : V → K}
    {B : Abel.Sq (V × U)}

theorem Team.Keeps.act_pin (p : Keeps f B) (v : V × U → ℂ) (y : V) (x : U) :
    act (pin f (f y) B) (fun u => v (u.1.val,u.2)) (⟨y,rfl⟩,x) = act B v (y,x) := by
  let g (u : {a // f a=f y} × U) := (u.1.val,u.2)
  have inj : Function.Injective g :=
    Function.Injective.prodMap Subtype.val_injective Function.injective_id
  refine Fintype.sum_of_injective g inj _ _ ?_ (fun _ => rfl)
  intro u h
  by_contra bad
  have e := p _ _ (left_ne_zero_of_mul bad)
  exact h ⟨(⟨u.1,e.symm⟩,u.2),rfl⟩
end

omit [∀ i, DecidableEq (X i)] in
theorem Copies.pieces (p : Func y l F) {R : ∀ i, L i → ℕ}
    (keep : ∀ i, Keeps (F i) (A i))
    (budget : ∀ i, ∑ u, R i (F i u) ≤ W i * y.n i)
    (h : Copies (p.part.prod (x.via l.base)) (t.via l.base) (fun j => d j.1)
      (fun j => pin (F j.1) j.2 (A j.1)) (fun j => R j.1 j.2)) :
    Copies (y.prod x) t d A W := by
  let G i j : Transfer (T i × Y i × X i) (T i × {a // F i a=j} × X i) :=
    fun v u => act (pin (F i) j (A i)) (fun a => v (u.1,a.1.val,a.2)) u.2
  have a := Does.pre h (p.loadBlock x t)
  have r : Does ((t.prod (y.prod x)).via l.base) (p.block x t) (fun j => d j.1)
      (fun j => G j.1 j.2) (fun j => R j.1 j.2*(p.block x t).n j) := by
    refine a.congr fun j => ?_
    rw [act_kron]
    rfl
  have s := Does.together (x:=t.prod (y.prod x)) (a:=p.assembly x t) (d:=d)
    (T:=G) (W:=fun i j => R i j * (p.block x t).n ⟨i,j⟩) r
  refine (((s.post (p.unloadBlock x t)).mono ?_).congr ?_)
  · intro i
    rw [p.blockTotal x t R]
    exact (Nat.mul_le_mul_right (x.n i) (Nat.mul_le_mul_right (t.n i) (budget i))).trans_eq
      (by change W i*y.n i*t.n i*x.n i = W i*(t.n i*(y.n i*x.n i)); ac_rfl)
  · intro i
    rw [act_kron]
    funext v u
    exact (keep i).act_pin (fun a => v (u.1,a)) u.2.1 u.2.2
end
end Sharp.Uniform.Zed

/-! # Composition and iteration on an external batch -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
open Sharp.Uniform.Zed.Team
open Sharp.Uniform.Flow (down down_succ)
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {d W : ι → ℕ} {X Y L T : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {x : Space b X} {y : Space b Y} {l : Space b L} {t : Space b T}
    {A : ∀ i, Abel.Sq (Y i × X i)}

theorem Flow.prod {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    {G : ℕ → Transfer D D} (B : Fin n → Abel.Sq D) (e : ∀ i, G i.val = act (B i)) :
    down G n = act (List.ofFn B).prod := by
  induction n generalizing G with
  | zero => simp [down]
  | succ n ih =>
    rw [down_succ,show G 0 = act (B 0) from e 0,List.ofFn_succ,List.prod_cons,act_mul]
    rw [ih (G:=fun j => G (j+1)) (fun i => B i.succ) (fun i => e i.succ)]
variable {n : ι → ℕ} {B C : ∀ i, Abel.Sq (X i)} {R : ∀ i, Fin (n i) → ℕ}
    {G : ∀ i, Fin (n i) → Abel.Sq (X i)}

theorem Per.ofFn (h : b.PolyWord n)
    (p : Per (x.via (Space.fin h).base) (fun i => d i.1)
      (fun i => G i.1 i.2) (fun i => R i.1 i.2)) :
    Per x d (fun i => (List.ofFn (G i)).prod) (fun i => ∑ j, R i j) := by
  let A i j := act (Team.get (G i) j)
  let cost i j := if v : j < n i then R i ⟨j,v⟩ * x.n i else 0
  refine ((Does.down (x:=x) (A:=A) (cost:=cost) (d:=d) h ?_).mono ?_).congr ?_
  · refine (p.work.mono ?_).congr ?_
    · rintro ⟨i,j⟩
      simp [cost,Space.via]
    · rintro ⟨i,j⟩
      simp [Team.get]
  · intro i
    rw [sum_range,sum_mul]
    simp [cost]
  · intro i
    exact Flow.prod _ (fun j => by simp [A,Team.get])

namespace Copies

theorem ofFn (h : b.PolyWord n)
    (p : Copies (x.via (Space.fin h).base) (t.via (Space.fin h).base) (fun i => d i.1)
      (fun i => G i.1 i.2) (fun i => R i.1 i.2)) :
    Copies x t d (fun i => (List.ofFn (G i)).prod) (fun i => ∑ j, R i j) := by
  refine (Per.ofFn (x:=t.prod x) (G:=fun i j => (1 : Abel.Sq (T i)) ⊗ₖ G i j) (R:=R)
    h p.run).congr fun i => ?_
  rw [kron_prod]
  simp
omit [(i : ι) → DecidableEq (X i)] in
theorem congr (p : Copies x t d B W) (e : ∀ i, B i = C i) : Copies x t d C W :=
  p.run.congr (fun i => by rw [e i])
omit [(i : ι) → DecidableEq (X i)] in
theorem mul (p : Copies x t d B W) {V : ι → ℕ} (q : Copies x t d C V) :
    Copies x t d (fun i => B i * C i) (fun i => W i + V i) :=
  (p.run.mul q.run).congr (fun i => by rw [← Matrix.mul_kronecker_mul,one_mul])
omit [(i : ι) → DecidableEq (X i)] [(i : ι) → DecidableEq (Y i)] in
theorem perm {E : ∀ i, Y i ≃ X i} (p : Copies x t d B W) (q : Func y x (fun i => E i)) :
    Copies y t d (fun i => (B i).submatrix (E i) (E i)) W := by
  let Z i := Equiv.prodCongr (Equiv.refl (T i)) (E i)
  have z : Func (t.prod y) (t.prod x) (fun i => Z i) := (Func.id t).prod q
  refine (p.run.perm (r:=Z) (s:=Z) z z).congr fun i => ?_
  ext a b
  rfl
omit [(i : ι) → DecidableEq (X i)] in
theorem cases {P : ι → Prop} (q : b.Decides P)
    (a : Copies (x.via (restricted b P)) (t.via (restricted b P))
      (fun i => d i.val) (fun i => B i.val) (fun i => W i.val))
    (c : Copies (x.via (restricted b fun i => ¬P i)) (t.via (restricted b fun i => ¬P i))
      (fun i => d i.val) (fun i => B i.val) (fun i => W i.val)) :
    Copies x t d B W := Per.cases q a c
omit [(i : ι) → DecidableEq (X i)] in
theorem merged (p : Copies (y.prod x) t d (fun i => (1 : Abel.Sq (Y i)) ⊗ₖ B i) W) :
    Copies x (t.prod y) d B W := by
  have u := Func.assoc t y x
  refine (p.run.perm u u).congr fun i => ?_
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨j,k⟩,l⟩
  by_cases w : a=j <;> by_cases v : b=k <;> simp [w,v]
end Copies
end
end Sharp.Uniform.Zed
