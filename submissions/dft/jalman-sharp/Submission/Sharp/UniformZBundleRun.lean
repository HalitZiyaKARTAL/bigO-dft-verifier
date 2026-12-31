import Submission.Sharp.UniformMono

set_option autoImplicit false

/-! # Accounting for a bounded number of calls to a uniform bank -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι κ : Type} {f : κ → ι}

structure Tariff (ι : Type) where
  d : ι → ℕ
  price : ι → ℕ
  pos : ∀ i, 1 ≤ price i

def Tariff.via (r : Tariff ι) (f : κ → ι) : Tariff κ :=
  ⟨r.d ∘ f,r.price ∘ f,fun _ => r.pos _⟩
end
end Sharp.Uniform

/-! # Realizing complex matrix identities with uniform arrays -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
open Finset
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 6000

abbrev Mat {ι : Type} (X Y : ι → Type) := ∀ i, Matrix (X i) (Y i) ℂ

theorem scOne {ι : Type} {mode : Bool} {b : Bench mode ι} :
    b.Computes sc (fun _ => (1:ℂ)) := by
  exact (Weight.one (b:=b)).scalar.congr fun _ => by simp
theorem scNeg {ι : Type} {mode : Bool} {b : Bench mode ι} :
    b.Computes sc (fun _ => (-1:ℂ)) := by
  exact (Weight.one (b:=b)).neg.scalar.congr fun _ => by simp
theorem scZero {ι : Type} {mode : Bool} {b : Bench mode ι} :
    b.Computes sc (fun _ => (0:ℂ)) := by
  exact (Weight.zero (b:=b)).scalar.congr fun _ => by simp
section
variable {X Y Z : Type} [Fintype Y]

def act (A : Matrix X Y ℂ) : Transfer Y X := fun v i => ∑ j, (A i j:ℂ)*v j

@[simp] theorem act_zero : act (0 : Matrix X Y ℂ) = fun _ _ => 0 := by
  funext v i; simp [act]

@[simp] theorem act_one [DecidableEq Y] : act (1 : Matrix Y Y ℂ) = id := by
  funext v i; simp [act,Matrix.one_apply,ite_mul]

theorem act_mul [Fintype Z] (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    act (A*B) = act A ∘ act B := by
  funext v i
  simp only [act,Function.comp_apply,Matrix.mul_apply,
    sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem act_mix (A B : Matrix X Y ℂ) (a r : ℂ) :
    act (a • A+r • B) = fun v j => (a:ℂ)*act A v j + (r:ℂ)*act B v j := by
  funext v i
  simp only [act,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_sum,add_mul,sum_add_distrib,mul_assoc]

theorem act_kron [Fintype X] [DecidableEq X] (A : Matrix Z Y ℂ) :
    act ((1 : Matrix X X ℂ) ⊗ₖ A) = fun v i => act A (fun y => v (i.1,y)) i.2 := by
  funext v i
  rw [act,Fintype.sum_prod_type,sum_eq_single i.1]
  · simp [act]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem act_perm [Fintype Z] {W : Type}
    (A : Matrix X Y ℂ) (r : W → X) (s : Z ≃ Y) :
    act (A.submatrix r s) = fun v i => act A (v ∘ s.symm) (r i) := by
  funext v i
  simp only [act,Matrix.submatrix_apply]
  rw [← Equiv.sum_comp s (fun j => (A (r i) j:ℂ)*(v ∘ s.symm) j)]
  simp
end

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {X Y Z I : ι → Type}
    {x : Space b X} {y : Space b Y} {z : Space b Z} {t : Space b I} {f : κ → ι} {d W V : ι → ℕ}
    {A B : Mat X Y}

def Work (x : Space b X) (y : Space b Y) (d : ι → ℕ) [∀ i, Fintype (Y i)]
    (A : Mat X Y) (W : ι → ℕ) := Does y x d (fun i => act (A i)) W

namespace Work
variable [∀ i, Fintype (Y i)]

theorem via (h : Work x y d A W) (e : c.PolyReads b f) :
    Work (x.via e) (y.via e) (d ∘ f) (fun j => A (f j)) (W ∘ f) :=
  Does.via h e

theorem congr (h : Work x y d A W) (eq : ∀ i, A i = B i) :
    Work x y d B W := (funext eq : A = B) ▸ h

theorem mono (h : Work x y d A W) (le : ∀ i, W i ≤ V i) : Work x y d A V :=
  Does.mono h le

theorem zero : Work x y d (fun _ => 0) W :=
  (Does.zero y x).congr fun _ => act_zero.symm

theorem one [∀ i, DecidableEq (Y i)] : Work y y d (fun _ => 1) W :=
  (Does.id y).congr fun _ => act_one.symm

theorem mul [∀ i, Fintype (Z i)] {M : Mat Y Z}
    (h : Work x y d A W) (g : Work y z d M V) :
    Work x z d (fun i => A i * M i) (fun i => W i+V i) :=
  ((Does.seq g h).congr fun _ => (act_mul ..).symm).mono fun _ => Nat.add_comm .. |>.le

theorem perm [∀ i, Fintype (I i)] {r : ∀ i, Z i → X i} {s : ∀ i, I i ≃ Y i}
    (h : Work x y d A W) (hr : Func z x r) (hs : Func t y (fun i => s i)) :
    Work z t d (fun i => (A i).submatrix (r i) (s i)) W :=
  ((Does.pre h hs.inv).post hr).congr fun _ => (act_perm ..).symm
variable [∀ i, Fintype (X i)]

theorem mix (h : Work x y d A W) (g : Work x y d B V)
    {a r : ι → ℂ} (ha : b.Computes sc a) (hr : b.Computes sc r) :
    Work x y d (fun i => a i • A i+r i • B i) (fun i => W i+V i+x.n i) :=
  (Does.mix h g (a:=fun i _ => (a i:ℂ)) (r:=fun i _ => (r i:ℂ))
    (pull x.base ha) (pull x.base hr)).congr fun _ => (act_mix ..).symm

theorem add (h : Work x y d A W) (g : Work x y d B V) :
    Work x y d (fun i => A i+B i) (fun i => W i+V i+x.n i) :=
  (h.mix g scOne scOne).congr fun _ => by simp

theorem sub (h : Work x y d A W) (g : Work x y d B V) :
    Work x y d (fun i => A i-B i) (fun i => W i+V i+x.n i) :=
  (h.mix g scOne scNeg).congr fun _ => by simp [sub_eq_add_neg]

theorem smul (h : Work x y d A W) {a : ι → ℂ} (ha : b.Computes sc a) :
    Work x y d (fun i => a i • A i) (fun i => W i+x.n i) := by
  exact ((h.mix (zero (W:=fun _ => 0)) ha scZero).congr fun i =>
    by simp).mono fun _ => by simp
end Work
end
end Sharp.Uniform.Zed

/-! # Rectangular extraction and independent copies

Insertion along an injection uses only wiring. Missing coordinates are
supplied by the blank reference, even when the source set is empty.
-/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
open Finset
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 7000
section
open Classical
variable {X Y : Type} (F : X → Y)

theorem source_term [Fintype X] [Fintype Y] {Z I : Type}
    (M : Matrix Z Y ℂ) (r : I → Z) (inj : Function.Injective F) (v : X → ℂ) (i : I) :
    act M (fun y => (source F y).elim 0 v) (r i) =
      act (M.submatrix r F) v i := by
  symm
  refine Fintype.sum_of_injective F inj _ _ ?_ ?_
  · intro y hy
    change (M (r i) y:ℂ) * (source F y).elim 0 v = 0
    change ¬∃ x, F x = y at hy
    rw [source,dite_eq_right hy]
    simp
  · intro x
    simp [source_at F inj]
end

variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y Z I : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z} {t : Space b I}
    {d W : ι → ℕ} {A : Mat X Y}

theorem Work.extract [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)]
    {r : ∀ i, Z i → X i} {s : ∀ i, I i → Y i}
    (h : Work x y d A W) (hr : Func z x r) (hs : Func t y s)
    (inj : ∀ i, Function.Injective (s i)) :
    Work z t d (fun i => (A i).submatrix (r i) (s i)) W := by
  have wire : Does t y d (fun i v j => (source (s i) j).elim 0 v) (fun _ => 0) :=
    ⟨_,hs.source inj,fun i => ⟨funext fun v => funext fun j => Plan.route_eval ..,
      Plan.route_within _ _,(Plan.route_price _).le⟩⟩
  exact (((wire.seq h).post hr).congr (fun i =>
    funext fun v => funext fun j => source_term (s i) (A i) (r i) (inj i) v j)).mono
    fun _ => (Nat.zero_add _).le
variable [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem Work.copy (h : Work x y d A W) (t : Space b I) :
    Work (t.prod x) (t.prod y) d (fun i => (1 : Matrix (I i) (I i) ℂ) ⊗ₖ A i)
      (fun i => t.n i * W i) := by
  let q := t.base
  let r : ∀ j : Σ i, I i, Y j.1 → I j.1 × Y j.1 := fun j u => (j.2,u)
  have f : Func (y.via q) ((t.prod y).via q) r :=
    Func.pair (x:=y.via q) (y:=t.via q) (z:=y.via q) (F:=fun j _ => j.2)
      ⟨fun e _ _ => draw e t.token⟩ (Func.id _)
  have run := Does.pre (Work.via h q) f
  refine ((Does.stack (x:=t.prod y) (g:=t) (y:=x) (d:=d) (L:=fun i _ => W i)
    (A:=fun i j v => act (A i) (fun u => v (j,u))) run).mono ?_).congr ?_
  · intro i; simp [t.card i]
  · intro i; exact (act_kron _).symm

theorem Work.right (h : Work x y d A W) (t : Space b I) :
    Work (x.prod t) (y.prod t) d (fun i => A i ⊗ₖ (1 : Matrix (I i) (I i) ℂ))
      (fun i => t.n i * W i) := by
  refine ((h.copy t).perm (s:=fun _ => Equiv.prodComm _ _) (Func.swap x t) (Func.swap y t)).congr ?_
  intro i; ext u v; simp [mul_comm]; exact Or.inl rfl

theorem act_diag {X : Type} [Fintype X] [DecidableEq X] (v : X → ℂ) :
    act (Matrix.diagonal v) = fun u i => (v i:ℂ)*u i := by
  funext u i
  rw [act,sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.diagonal,Ne.symm h]
  · simp

theorem Work.diag [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {v : ∀ i, X i → ℂ}
    (h : x.scan.Computes sc fun j => (v j.1 j.2:ℂ)) :
    Work x x d (fun i => Matrix.diagonal (v i)) x.n :=
  (Does.diag (a:=fun i u => (v i u:ℂ)) h (Func.id x)).congr fun _ => (act_diag _).symm
end
end Sharp.Uniform.Zed

/-! # Uniform price per entry for square matrices -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 6500
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y : ι → Type} {x : Space b X}
    {y : Space b Y} {d W V : ι → ℕ} {A B : Mat X X} [∀ i, Fintype (X i)]

def Per (x : Space b X) (d : ι → ℕ) (A : Mat X X) (W : ι → ℕ) : Prop :=
  Work x x d A (fun i => W i * x.n i)

namespace Per

theorem work (h : Per x d A W) : Work x x d A (fun i => W i * x.n i) := h

theorem congr (h : Per x d A W) (eq : ∀ i, A i = B i) :
    Per x d B W := h.work.congr eq

theorem mono (h : Per x d A W) (le : ∀ i, W i ≤ V i) : Per x d A V :=
  h.work.mono fun _ => Nat.mul_le_mul_right _ (le _)

theorem zero : Per x d (fun _ => 0) W := Work.zero

theorem one [∀ i, DecidableEq (X i)] : Per x d (fun _ => 1) W := Work.one

theorem mul (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i*B i) (fun i => W i+V i) :=
  (h.work.mul g.work).mono fun _ => (Nat.add_mul ..).ge

theorem mix (h : Per x d A W) (g : Per x d B V) {a r : ι → ℂ}
    (ha : b.Computes sc a) (hr : b.Computes sc r) :
    Per x d (fun i => a i • A i + r i • B i) (fun i => W i+V i+1) :=
  (h.work.mix g.work ha hr).mono fun _ => by rw [Nat.succ_mul,Nat.add_mul]

theorem add (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i+B i) (fun i => W i+V i+1) :=
  (h.work.add g.work).mono fun _ => by rw [Nat.succ_mul,Nat.add_mul]

theorem sub (h : Per x d A W) (g : Per x d B V) :
    Per x d (fun i => A i-B i) (fun i => W i+V i+1) :=
  (h.work.sub g.work).mono fun _ => by rw [Nat.succ_mul,Nat.add_mul]

theorem smul (h : Per x d A W) {a : ι → ℂ} (t : b.Computes sc a) :
    Per x d (fun i => a i • A i) (fun i => W i+1) :=
  (h.work.smul t).mono fun _ => by rw [Nat.succ_mul]

theorem diag [∀ i, DecidableEq (X i)] {v : ∀ i, X i → ℂ}
    (h : x.scan.Computes sc fun j => (v j.1 j.2:ℂ)) :
    Per x d (fun i => Matrix.diagonal (v i)) (fun _ => 1) :=
  (Work.diag (v:=v) h).mono fun _ => (Nat.one_mul _).ge
variable [∀ i, Fintype (Y i)]

theorem extract {r s : ∀ i, Y i → X i} (h : Per x d A W)
    (hr : Func y x r) (hs : Func y x s) (inj : ∀ i, Function.Injective (s i))
    {C : ℕ} (size : ∀ i, x.n i ≤ C * y.n i) :
    Per y d (fun i => (A i).submatrix (r i) (s i)) (fun i => C * W i) :=
  (h.work.extract hr hs inj).mono fun i =>
    (Nat.mul_le_mul_left _ (size i)).trans_eq (by dsimp only; ac_rfl)

theorem perm {r s : ∀ i, Y i ≃ X i} (h : Per x d A W)
    (hr : Func y x (fun i => r i)) (hs : Func y x (fun i => s i)) :
    Per y d (fun i => (A i).submatrix (r i) (s i)) W :=
  (h.work.perm (s:=s) hr hs).mono fun i =>
    Nat.mul_le_mul_left _ (by rw [← x.card,← y.card,Fintype.card_congr (r i)])

theorem reindex {r s : ∀ i, X i ≃ Y i} (h : Per x d A W)
    (hr : Func x y (fun i => r i)) (hs : Func x y (fun i => s i)) :
    Per y d (fun i => Matrix.reindex (r i) (s i) (A i)) W :=
  h.perm (r:=fun i => (r i).symm) (s:=fun i => (s i).symm) hr.inv hs.inv
variable [∀ i, DecidableEq (Y i)]

theorem copy (h : Per x d A W) (y : Space b Y) :
    Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) W :=
  (h.work.copy y).mono fun i => Nat.le_of_eq (by
    change y.n i*(W i*x.n i) = W i*(y.n i*x.n i); ac_rfl)

theorem right (h : Per x d A W) (y : Space b Y) :
    Per (x.prod y) d (fun i => A i ⊗ₖ (1 : Matrix (Y i) (Y i) ℂ)) W :=
  (h.work.right y).mono fun i => Nat.le_of_eq (by
    change y.n i*(W i*x.n i) = W i*(x.n i*y.n i); ac_rfl)
end Per
end
end Sharp.Uniform.Zed

/-! # Enlarging the supply of copies

Unused complete copies can be discarded by extraction. Rounding up the
required number of batches costs at most a factor two once the target
has at least the original number of copies. -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {g : Space b I}
    {d W : ι → ℕ} {A : Mat X X}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (I i)]

def Copies (x : Space b X) (y : Space b Y) (d : ι → ℕ) (A : Mat X X) (W : ι → ℕ) :=
  Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) W

namespace Copies

theorem run (h : Copies x y d A W) :
    Per (y.prod x) d (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) W := h

theorem mono (h : Copies x y d A W) {V} (le : ∀ i, W i ≤ V i) : Copies x y d A V :=
  h.run.mono le

theorem replicate (h : Copies x y d A W) (g : Space b I) :
    Copies x (g.prod y) d A W := by
  let ρ (i : ι) := Equiv.prodAssoc (I i) (Y i) (X i)
  let t := (g.prod y).prod x
  have s : Func t (g.prod (y.prod x)) (fun i => ρ i) :=
    ((Func.fst (g.prod y) x).comp (Func.fst g y)).pair
      (((Func.fst (g.prod y) x).comp (Func.snd g y)).pair (Func.snd (g.prod y) x))
  refine ((h.run.copy g).perm (r:=ρ) (s:=ρ) s s).congr ?_
  intro i
  ext ⟨⟨u,v⟩,w⟩ ⟨⟨a,b⟩,c⟩
  by_cases l : u=a <;> by_cases r : v=b <;> simp [ρ,l,r]

theorem shrink {C : ℕ} (h : Copies x y d A W) (g : Space b I)
    (low : ∀ i, g.n i ≤ y.n i) (high : ∀ i, y.n i ≤ C*g.n i) :
    Copies x g d A (fun i => C * W i) := by
  let f := g.embed y low
  have p := (Space.embed_func low).prod (Func.id x)
  have inj (i : ι) : Function.Injective (Prod.map (f i) (id : X i → X i)) :=
    Function.Injective.prodMap (Space.embed_inj low i) Function.injective_id
  refine (h.run.extract p p inj (C:=C) ?_).congr ?_
  · intro i
    exact (Nat.mul_le_mul_right (x.n i) (high i)).trans_eq (Nat.mul_assoc ..)
  · intro i
    ext ⟨u,v⟩ ⟨a,b⟩
    simp [Matrix.one_apply,(Space.embed_inj low i).eq_iff]

theorem cover (h : Copies x y d A W) (g : Space b I)
    (pos : ∀ i, 0 < y.n i) (need : ∀ i, y.n i ≤ g.n i) :
    Copies x g d A (fun i => 2 * W i) := by
  let a := Space.fin ((g.size.div y.size).add (.wc 1))
  refine (h.replicate a).shrink g ?_ ?_
  · intro i
    change g.n i ≤ (g.n i / y.n i + 1)*y.n i
    exact (Nat.div_lt_iff_lt_mul (pos _)).mp (Nat.lt_succ_self _) |>.le
  · intro i
    change (g.n i / y.n i + 1)*y.n i ≤ 2*g.n i
    rw [Nat.succ_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (need _)
end Copies
end
end Sharp.Uniform.Zed

/-! # Accounting for a bounded number of calls to a uniform bank -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y Z : ι → Type} {x : Space b X}
    {y : Space b Y} {z : Space b Z} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] {A B : Mat X X} {m n : ℕ}

def Cost (r : Tariff ι) (x : Space b X) (y : Space b Y) (A : Mat X X) (n : ℕ) : Prop :=
  Copies x y r.d A (fun i => n*r.price i)

namespace Cost
variable {r : Tariff ι}

theorem copies (h : Cost r x y A n) : Copies x y r.d A (fun i => n*r.price i) := h

theorem mono (h : Cost r x y A n) (le : n ≤ m) :
    Cost r x y A m := h.copies.mono fun _ => Nat.mul_le_mul_right _ le

theorem congr (h : Cost r x y A n) (eq : ∀ i, A i = B i) :
    Cost r x y B n := (funext eq : A = B) ▸ h

theorem mul (h : Cost r x y A n) (u : Cost r x y B m) :
    Cost r x y (fun i => A i*B i) (n+m) := by
  refine ((h.copies.run.mul u.copies.run).mono ?_).congr ?_
  · intro i; rw [Nat.add_mul]
  · intro i; rw [← Matrix.mul_kronecker_mul,one_mul]

theorem add (h : Cost r x y A n) (u : Cost r x y B m) :
    Cost r x y (fun i => A i+B i) (n+m+1) := by
  refine ((h.copies.run.add u.copies.run).mono ?_).congr ?_
  · intro i; rw [Nat.succ_mul,Nat.add_mul]; exact Nat.add_le_add_left (r.pos i) _
  · intro i; rw [Matrix.kronecker_add]

theorem sub (h : Cost r x y A n) (u : Cost r x y B m) :
    Cost r x y (fun i => A i-B i) (n+m+1) := by
  refine ((h.copies.run.sub u.copies.run).mono ?_).congr ?_
  · intro i; rw [Nat.succ_mul,Nat.add_mul]; exact Nat.add_le_add_left (r.pos i) _
  · intro i; ext; simp [mul_sub]

theorem smul (h : Cost r x y A n) {q : ι → ℂ} (v : b.Computes sc q) :
    Cost r x y (fun i => q i • A i) (n+1) := by
  refine ((h.copies.run.smul v).mono ?_).congr ?_
  · intro i; rw [Nat.succ_mul]; exact Nat.add_le_add_left (r.pos i) _
  · intro i; rw [Matrix.kronecker_smul]
variable [∀ i, Fintype (Z i)]

theorem extract {p q : ∀ i, Z i → X i} (h : Cost r x y A n)
    (hp : Func z x p) (hq : Func z x q) (inj : ∀ i, Function.Injective (q i))
    {C : ℕ} (size : ∀ i, x.n i ≤ C * z.n i) :
    Cost r z y (fun i => (A i).submatrix (p i) (q i)) (C*n) := by
  refine ((h.copies.run.extract ((Func.id y).prod hp) ((Func.id y).prod hq)
    (fun i => Function.Injective.prodMap Function.injective_id (inj i)) (C:=C) ?_).mono ?_).congr ?_
  · exact fun i => (Nat.mul_le_mul_left (y.n i) (size i)).trans_eq (Nat.mul_left_comm ..)
  · intro i; rw [Nat.mul_assoc]
  · exact fun _ => rfl

theorem perm {p q : ∀ i, Z i ≃ X i} (h : Cost r x y A n)
    (hp : Func z x (fun i => p i)) (hq : Func z x (fun i => q i)) :
    Cost r z y (fun i => (A i).submatrix (p i) (q i)) n :=
  (h.extract hp hq (fun i => (q i).injective) (C:=1) (fun i => by
    rw [one_mul,← x.card,← z.card,Fintype.card_congr (p i)])).mono (Nat.one_mul _).le
end Cost
end
end Sharp.Uniform.Zed

/-! # Running distinct generated programs on disjoint equal-size slices -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X I : ι → Type} {x : Space b X}
    {A : Mat X X} [∀ i, Fintype (X i)] {d W : ι → ℕ} {P : ι → Prop}

theorem Per.cases (t : b.Decides P)
    (l : Per (x.via (restricted b P)) (fun i => d i.val) (fun i => A i.val) (fun i => W i.val))
    (r : Per (x.via (restricted b fun i => ¬P i)) (fun i => d i.val)
      (fun i => A i.val) (fun i => W i.val)) :
    Per x d A W := Does.cases t l r

abbrev Matrices {ι : Type} (I X : ι → Type) := ∀ i, I i → Matrix (X i) (X i) ℂ
end
end Sharp.Uniform.Zed
