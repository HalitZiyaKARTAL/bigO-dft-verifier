import Submission.Sharp.UniformZCollect
import Submission.Sharp.CShareMerge

set_option autoImplicit false

set_option maxHeartbeats 180000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Operations on simultaneous transforms with variable prices -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}

variable {X Y T Z : ι → Type} {x : Space b X} {y : Space b Y} {t : Space b T} {z : Space b Z}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (T i)] [∀ i, Fintype (Z i)]
  [∀ i, DecidableEq (T i)]
  {d W V : ι → ℕ} {A B : Mat X X}

namespace Copies

theorem agrees (h : Copies x t d A W) (eq : ∀ i, A i = B i) : Copies x t d B W :=
  (funext eq : A = B) ▸ h

theorem product (h : Copies x t d A W) (g : Copies x t d B V) :
    Copies x t d (fun i => A i * B i) (fun i => W i + V i) :=
  (h.run.mul g.run).congr (fun _ => by rw [←Matrix.mul_kronecker_mul,one_mul])

theorem add (h : Copies x t d A W) (g : Copies x t d B V) :
    Copies x t d (fun i => A i + B i) (fun i => W i + V i + 1) :=
  (h.run.add g.run).congr (fun _ => by rw [Matrix.kronecker_add])

theorem mix (h : Copies x t d A W) (g : Copies x t d B V)
    {a r : ι → ℂ} (l : b.Computes sc a) (u : b.Computes sc r) :
    Copies x t d (fun i => a i • A i + r i • B i) (fun i => W i+V i+1) :=
  (h.run.mix g.run l u).congr (fun _ => by rw [Matrix.kronecker_add,
    Matrix.kronecker_smul,Matrix.kronecker_smul])

theorem extract {p q : ∀ i, Z i → X i} (h : Copies x t d A W)
    (hp : Func z x p) (hq : Func z x q) (inj : ∀ i, Function.Injective (q i))
    {C : ℕ} (size : ∀ i, x.n i ≤ C * z.n i) :
    Copies z t d (fun i => (A i).submatrix (p i) (q i)) (fun i => C*W i) := by
  exact h.run.extract ((Func.id t).prod hp) ((Func.id t).prod hq)
    (fun i => Function.Injective.prodMap Function.injective_id (inj i)) (C:=C)
    (fun i => (Nat.mul_le_mul_left (t.n i) (size i)).trans_eq (Nat.mul_left_comm ..))

theorem permute {p q : ∀ i, Z i ≃ X i} (h : Copies x t d A W)
    (hp : Func z x (fun i => p i)) (hq : Func z x (fun i => q i)) :
    Copies z t d (fun i => (A i).submatrix (p i) (q i)) W :=
  (h.extract hp hq (fun i => (q i).injective) (C:=1) (fun i => by
    rw [one_mul,←x.card,←z.card,Fintype.card_congr (p i)])).mono fun _ => (Nat.one_mul _).le

theorem reindex {p q : ∀ i, X i ≃ Z i} (h : Copies x t d A W)
    (hp : Func x z (fun i => p i)) (hq : Func x z (fun i => q i)) :
    Copies z t d (fun i => Matrix.reindex (p i) (q i) (A i)) W :=
  h.permute (p:=fun i => (p i).symm) (q:=fun i => (q i).symm) hp.inv hq.inv
variable [∀ i, DecidableEq (Y i)]

theorem copy (h : Copies x t d A W) (y : Space b Y) :
    Copies (y.prod x) t d (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) W := by
  have p := Func.interchange t y x
  refine ((h.run.copy y).perm p p).congr fun _ => ?_
  ext ⟨a,c,u⟩ ⟨b,d,v⟩
  exact mul_left_comm _ _ _

theorem expand (h : Copies x t d A W) (y : Space b Y) : Copies x (t.prod y) d A W := by
  have p := Func.assoc t y x
  refine ((h.copy y).run.perm p p).congr fun _ => ?_
  ext ⟨⟨a,c⟩,u⟩ ⟨⟨b,d⟩,v⟩
  by_cases v₁ : a=b <;> by_cases v₂ : c=d <;> simp [v₁,v₂]

theorem flatten (h : Copies (y.prod x) t d (fun i => (1 : Matrix (Y i) (Y i) ℂ) ⊗ₖ A i) W) :
    Copies x (t.prod y) d A W := by
  have p := Func.assoc t y x
  refine (h.run.perm p p).congr fun _ => ?_
  ext ⟨⟨a,c⟩,u⟩ ⟨⟨b,d⟩,v⟩
  by_cases v₁ : a=b <;> by_cases v₂ : c=d <;> simp [v₁,v₂]
end Copies
end
end Sharp.Uniform.Zed

/-! # Batches of common spectral transformations and their ancillas -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {R : ι → ℕ}

variable {X Y T Z : ι → Type} {x : Space b X} {y : Space b Y} {t : Space b T} {z : Space b Z}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (T i)] [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (T i)] {d W V : ι → ℕ}

variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Z i)]
    {S : ∀ i, Abel.Spectrum (X i)} {U R : ∀ i, X i → Abel.Sq (Z i)}
    {H : Mat Y Y}
open Abel.Shared (tag)

def Wave (x : Space b X) (z : Space b Z) (t : Space b T) (d : ι → ℕ)
    (S : ∀ i, Abel.Spectrum (X i)) (U : ∀ i, X i → Abel.Sq (Z i)) (W : ι → ℕ) :=
  Copies (z.prod x) t d (fun i => (S i).lift (U i)) W

namespace Wave
omit [(i : ι) → DecidableEq (Z i)] in
theorem run (h : Wave x z t d S U W) :
    Copies (z.prod x) t d (fun i => (S i).lift (U i)) W := h
omit [∀ i, DecidableEq (Z i)] in
theorem mono (h : Wave x z t d S U W) (le : ∀ i, W i ≤ V i) : Wave x z t d S U V :=
  h.run.mono le
omit [(i : ι) → DecidableEq (Z i)] in
theorem of_eq (h : Wave x z t d S U W) (e : ∀ i ξ, U i ξ = R i ξ) :
    Wave x z t d S R W := (funext fun i => funext (e i) : U = R) ▸ h
omit [∀ i, DecidableEq (Z i)] in
theorem add (h : Wave x z t d S U W) (a : Wave x z t d S R V) :
    Wave x z t d S (fun i ξ => U i ξ + R i ξ) (fun i => W i+V i+1) :=
  (h.run.add a.run).agrees fun _ => (Abel.Spectrum.lift_add ..).symm
omit [∀ i, DecidableEq (Z i)] in
theorem average (h : Wave x z t d S U W) (a : Wave x z t d S R V) :
    Wave x z t d S (fun i ξ => Abel.Shared.mix (U i ξ) (R i ξ))
      (fun i => 2*(W i + V i)+1) := by
  refine (((h.run.product a.run).mix (a.run.product h.run) scHalf scHalf).mono
    (fun _ => by omega)).agrees fun i => ?_
  simp only [Abel.Shared.mix,Abel.Spectrum.lift_smul,Abel.Spectrum.lift_add,
    Abel.Spectrum.lift_mul,smul_add]
omit [∀ i, DecidableEq (Z i)] in
theorem pad (h : Wave x z t d S U W) (y : Space b Y) :
    Wave x (y.prod z) t d S (fun i ξ => tag (Y i) (U i ξ)) W := by
  have r := (Func.assoc y z x).inv
  exact ((h.run.copy y).reindex r r).agrees fun i =>
    (Abel.Spectrum.lift_kron (S i) _ _).symm
omit [(i : ι) → DecidableEq (Y i)] [∀ i, DecidableEq (Z i)] in
theorem perm {p : ∀ i, Y i ≃ Z i} (h : Wave x z t d S U W)
    (g : Func y z (fun i => p i)) :
    Wave x y t d S (fun i ξ => (U i ξ).submatrix (p i) (p i)) W := by
  let e := fun i => (p i).prodCongr (Equiv.refl (X i))
  have v := g.prod (Func.id x)
  exact h.run.permute (p:=e) (q:=e) v v
omit [∀ i, DecidableEq (Z i)] in
theorem right (h : Wave x z t d S U W) (y : Space b Y) :
    Wave x (z.prod y) t d S (fun i ξ => U i ξ ⊗ₖ (1:Abel.Sq (Y i))) W := by
  refine ((h.pad y).perm (p:=fun _ => Equiv.prodComm _ _) (Func.swap z y)).of_eq fun i ξ => ?_
  ext ⟨a,c⟩ ⟨b,d⟩
  exact mul_comm _ _
omit [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Z i)] in
theorem opened (h : Wave x (y.prod z) t d S (fun i ξ => H i ⊗ₖ U i ξ) W) :
    Copies (y.prod (z.prod x)) t d (fun i => H i ⊗ₖ (S i).lift (U i)) W := by
  have r := (Func.assoc y z x).inv
  refine (h.run.permute r r).agrees fun i => ?_
  rw [Abel.Spectrum.lift_kron]
  ext
  simp [Matrix.reindex_apply]
omit [∀ i, DecidableEq (Z i)] in
theorem flatten (h : Wave x (y.prod z) t d S (fun i ξ => tag (Y i) (U i ξ)) W) :
    Wave x z (t.prod y) d S U W :=
  (opened (H:=fun _ => 1) h).flatten
omit [∀ i, DecidableEq (Z i)] in
theorem expand (h : Wave x z t d S U W) (y : Space b Y) :
    Wave x z (t.prod y) d S U W := h.run.expand y
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {j : Space b I}

omit [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (Z i)] in
theorem recover (h : Wave x (y.prod z) t d S (fun i ξ => H i ⊗ₖ U i ξ) W)
    {r s : ∀ i, I i → Y i} (l : Func j y r) (g : Func j y s)
    (inj : ∀ i, Function.Injective (s i))
    (eq : ∀ i, (H i).submatrix (r i) (s i) = 1)
    {C : ℕ} (sz : ∀ i, y.n i ≤ C * j.n i) :
    Wave x z (t.prod j) d S U (fun i => C*W i) := by
  have e := h.opened.extract (l.prod (Func.id (z.prod x))) (g.prod (Func.id (z.prod x)))
    (fun i => Function.Injective.prodMap (inj _) Function.injective_id)
    (C:=C) (fun i => (Nat.mul_le_mul_right ((z.prod x).n i) (sz i)).trans_eq (Nat.mul_assoc ..))
  refine Copies.flatten (y:=j) (x:=z.prod x) (e.agrees fun i => ?_)
  rw [←eq i]
  rfl
end Wave
end
end Sharp.Uniform.Zed
