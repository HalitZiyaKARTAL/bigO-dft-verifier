import Submission.Sharp.CDevice
import Submission.Sharp.CShareNext

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # The skew form is constant along each direction -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type}
variable {D R : Type} [AddCommGroup D]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  {V : Digit.Device Y R} {u v w : Option Y}

/-- A dummy cell lets all directions have the same two-coordinate form. -/
abbrev Bank (Y D : Type) := Option Y → D
abbrev Kind (Y : Type) := Option Y × Option Y

def A (V : Digit.Device Y R) : Option Y → Option Y → ℤ
  | some i, some j => V.A i j
  | _, _ => 0

theorem skew (V : Digit.Device Y R) (i j : Option Y) :
    A V i j = -A V j i := by
  cases i <;> cases j <;> first | rfl | exact V.skew _ _

@[simp] theorem skew_diag (V : Digit.Device Y R) (i : Option Y) : A V i i = 0 := by
  have e := skew V i i
  omega

def fieldAt (V : Digit.Device Y R) (u : Option Y) (z : Bank Y D) :=
  ∑ i, A V u i • z i

def phaseInput (V : Digit.Device Y R) (u v : Option Y) (z : Bank Y D) :=
  fieldAt V v z - fieldAt V u z

def step (u v : Option Y) (y : D) (z : Bank Y D) : Bank Y D :=
  z + Pi.single v y - Pi.single u y
omit [Fintype Y] in
@[simp] theorem step_same (u : Option Y) (y : D) (z : Bank Y D) :
    step u u y z = z := by simp [step]
omit [Fintype Y] in
theorem step_step (u v w : Option Y) (y : D) (z : Bank Y D) :
    step u v y (step v w y z) = step u w y z := by simp [step]
omit [Fintype Y] in
theorem step_apply (u v : Option Y) (y : D) (z : Bank Y D) (i : Option Y) :
    step u v y z i =
      z i + (if i=v then y else 0) - (if i=u then y else 0) := by
  simp [step,Pi.single_apply]

theorem field_step (V : Digit.Device Y R) (u v w : Option Y) (y : D) (z : Bank Y D) :
    fieldAt V u (step v w y z) =
      fieldAt V u z + A V u w • y - A V u v • y := by
  simp [fieldAt,step_apply,smul_sub,smul_add,smul_ite,sum_add_distrib,sum_sub_distrib]

theorem phase_step (V : Digit.Device Y R) (u v : Option Y) (y : D) (z : Bank Y D) :
    phaseInput V u v (step u v y z) = phaseInput V u v z := by
  rw [phaseInput,phaseInput,field_step,field_step,skew V v u,neg_smul,skew_diag,skew_diag,
    zero_smul]
  abel
end
end Sharp.Abel.Cell

/-! # The supported pair and triple identities -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y I : Type}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    [Fintype R] [DecidableEq R] {u v : Option Y}

variable (V : Digit.Device Y R) (G : Tone D)

def move (u v : Option Y) (x y : D) : Sq (Bank Y D) :=
  Matrix.of fun a z => if a = step u v y z then G.χ x (phaseInput V u v z) else 0

theorem move_apply (u v : Option Y) (x y : D) (a z : Bank Y D) :
    move V G u v x y a z =
      if a = step u v y z then G.χ x (phaseInput V u v z) else 0 := rfl

theorem mul_move (A : Matrix I (Bank Y D) ℂ) (u v : Option Y) (x y : D)
    (i : I) (z : Bank Y D) :
    (A * move V G u v x y) i z = A i (step u v y z) * G.χ x (phaseInput V u v z) := by
  simp [Matrix.mul_apply,move_apply,mul_ite]

@[simp] theorem move_same (u : Option Y) (x y : D) :
    move V G u u x y = 1 := by
  ext i j
  simp [move_apply,phaseInput,Matrix.one_apply,Shared.chi_zero]

theorem chi_add (x y z : D) : G.χ x (y + z) = G.χ x y * G.χ x z := by
  rw [G.swap,G.add,G.swap y,G.swap z]

theorem move_reverse (u v : Option Y) (x y : D) :
    move V G u v x y * move V G v u x y = 1 := by
  ext i j
  rw [mul_move,move_apply,step_step,step_same,ite_mul,zero_mul,←chi_add]
  rw [show phaseInput V u v (step v u y j) + phaseInput V v u j = 0 from
    by rw [← phase_step V v u y j]; unfold phaseInput; abel]
  rw [Shared.chi_zero,Matrix.one_apply]
omit [Fintype D] [DecidableEq D] in
theorem phase_pair (u v : Y) (e : V.A u v = 1) (y : D) (z : Bank Y D) :
    y + (phaseInput V (some u) none (step none (some v) y z) +
      phaseInput V none (some v) z) = phaseInput V (some u) (some v) z := by
  simp only [phaseInput,field_step,A,e,one_smul,zero_smul]
  abel

theorem move_pair (u v : Y) (e : V.A u v = 1) (x y : D) :
    G.χ x y • (move V G (some u) none x y * move V G none (some v) x y) =
      move V G (some u) (some v) x y := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,mul_move,move_apply,step_step,move_apply]
  split
  · rw [← chi_add,← chi_add,phase_pair _ _ _ e]
  · simp

theorem triple (u v : Y) (e : V.A u v = 1) (x y : D) :
    move V G none (some u) x y * move V G (some u) (some v) x y *
      move V G (some v) none x y = G.χ x y • (1 : Sq (Bank Y D)) := by
  rw [← move_pair V G u v e,Matrix.mul_smul,← Matrix.mul_assoc,
    move_reverse,Matrix.one_mul,Matrix.smul_mul,move_reverse]
end
end Sharp.Abel.Cell

/-! # One moving coordinate and its spectators -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {p : ℕ}
variable {D : Type} [AddCommGroup D] [DecidableEq Y] {u v : Option Y}

abbrev Side (v : Option Y) (D : Type) := {i : Option Y // i ≠ v} → D

def side (u v : Option Y) (z : Bank Y D) : Side v D :=
  fun i => if i.val = u then z i.val + z v else z i.val

def unroll (u v : Option Y) (D : Type) [AddCommGroup D] : Bank Y D ≃ D × Side v D where
  toFun z := (z v,side u v z)
  invFun s i := if h : i = v then s.1 else
    if i = u then s.2 ⟨i,h⟩ - s.1 else s.2 ⟨i,h⟩
  left_inv := by
    intro z
    funext i
    by_cases e : i = v
    · subst i; simp
    by_cases p : i = u
    · subst i; simp [side,e]
    · simp [side,p,e]
  right_inv := by
    rintro ⟨a,r⟩
    apply Prod.ext
    · simp
    · funext i
      rcases i with ⟨i,h⟩
      by_cases p : i = u
      · subst i; simp [side,h]
      · simp [side,p,h]

theorem step_v (e : u ≠ v) (y : D) (z : Bank Y D) :
    step u v y z v = z v + y := by simp [step_apply,e.symm]

theorem side_step (e : u ≠ v) (y : D) (z : Bank Y D) :
    side u v (step u v y z) = side u v z := by
  funext i
  by_cases h : i.val = u
  · simp [side,h,step_apply,e,e.symm]
  · simp [side,h,step_apply,i.property]

theorem side_eq (e : u ≠ v) {z w : Bank Y D}
    (h : side u v z = side u v w) :
    step u v (z v - w v) w = z := by
  apply (unroll u v D).injective
  exact Prod.ext ((step_v e _ _).trans (by abel)) ((side_step e _ _).trans h.symm)

theorem side_phase [Fintype Y] {R : Type} [Fintype R] [DecidableEq R]
    (V : Digit.Device Y R) (e : u ≠ v) {z w : Bank Y D}
    (h : side u v z = side u v w) :
    phaseInput V u v z = phaseInput V u v w := by
  exact (congrArg (phaseInput V u v) (side_eq e h).symm).trans (phase_step V _ _ _ _)
end
end Sharp.Abel.Cell

/-! # Inverse transforms using index reversal -/
namespace Sharp.Abel
open Finset
open scoped Classical Matrix Kronecker
noncomputable section

namespace Tone
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] (G : Tone D)

def reverse : Sq D := G.matrix.submatrix (fun i => -i) id

theorem reverse_mul :
    G.reverse * G.matrix = (Fintype.card D : ℂ) • (1 : Sq D) := by
  ext x y
  have u (z : D) : G.reverse x z * G.matrix z y = G.χ (-x + y) z := by
    change G.χ (-x) z * G.χ z y = _
    rw [G.add,G.swap z y]
  rw [Matrix.mul_apply]
  simp only [u,G.orth,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,
    mul_one,mul_zero,neg_add_eq_zero]
end Tone
end
end Sharp.Abel

/-! # A common Fourier basis for every fixed direction -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y : Type} {k m : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    [Fintype R] [DecidableEq R] {u v : Option Y}

variable (V : Digit.Device Y R) (G : Tone D)

def basis (u v : Option Y) (H : Sq D) : Sq (Bank Y D) :=
  (H ⊗ₖ (1 : Sq (Side v D))).submatrix (unroll u v D) (unroll u v D)

def shade (u v : Option Y) (x y : D) (z : Bank Y D) : ℂ :=
  if u = v then 1 else G.χ x (phaseInput V u v z) * G.χ y (z v)
omit [Fintype D] in
theorem basis_apply (u v : Option Y) (H : Sq D) (a z : Bank Y D) :
    basis u v H a z = H (a v) (z v) * if side u v a = side u v z then 1 else 0 := by
  simp [basis,unroll,Matrix.one_apply]

theorem basis_move (u v : Option Y) (x y : D) :
    basis u v G.matrix * move V G u v x y =
      Matrix.diagonal (shade V G u v x y) * basis u v G.matrix := by
  ext a z
  by_cases e : u = v
  · subst u
    simp [shade,Matrix.diagonal_mul]
  rw [mul_move,Matrix.diagonal_mul,basis_apply,basis_apply,shade,ite_eq_right e,step_v e,side_step e]
  by_cases h : side u v a = side u v z
  · rw [ite_eq_left h,side_phase V e h]
    change G.χ _ _ * _ * _ = _ * (G.χ _ _ * _)
    rw [chi_add,G.swap y]
    ring
  · simp [h]

theorem basis_reverse (u v : Option Y) :
    basis u v G.reverse * basis u v G.matrix =
      (Fintype.card D : ℂ) • (1 : Sq (Bank Y D)) := by
  rw [basis,basis,Matrix.submatrix_mul_equiv,←Matrix.mul_kronecker_mul,
    G.reverse_mul,Matrix.one_mul,Matrix.smul_kronecker,
    Matrix.one_kronecker_one,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.submatrix_one_equiv]
variable [Fintype X] [DecidableEq X] {S : Spectrum X} {H : Tone D} {ζ : ℂ}

theorem shade_phase (k : Kind Y) (a : Shared.Pair S H) (z : Bank Y D) :
    S.Phase (fun ξ => shade V H k.1 k.2 (a.x ξ) (a.y ξ) z) := by
  by_cases e : k.1 = k.2
  · simp only [shade,ite_eq_left e]; exact .const _ _
  simp only [shade,ite_eq_right e]
  exact (a.px _).mul (a.py _)

theorem shade_bound (h : ∀ x y, CWeak ζ m (H.χ x y)) (k : Kind Y) (x y : D) (z : Bank Y D) :
    CWeak ζ (m+m) (shade V H k.1 k.2 x y z) := by
  rw [shade]
  split
  · exact CWeak.one
  · exact (h _ _).mul (h _ _)
end
end Sharp.Abel.Cell

/-! # Tensoring the common cell bases -/
namespace Sharp.Abel.Cell
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I : Type} {n k m : ℕ}
variable {D R : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    [Fintype R] [DecidableEq R] {G : Tone D} {V : Digit.Device Y R} {u : Option Y}

variable [Fintype I] [DecidableEq I] {ζ : ℂ} {T : Type} [Fintype T] [DecidableEq T]
    {f : Flag T} {τ : ℕ}

abbrev Grid (I Y D : Type) := I → Bank Y D

def regrid (k : I → Kind Y) (D : Type) [AddCommGroup D] :
    Grid I Y D ≃ (I → D) × (∀ i, Side (k i).2 D) :=
  (Equiv.piCongrRight (fun i => unroll (k i).1 (k i).2 D)).trans
    (Equiv.arrowProdEquivProdArrow I (fun _ => D) (fun i => Side (k i).2 D))

def many (k : I → Kind Y) (H : Sq D) : Sq (Grid I Y D) :=
  tensor (fun i => basis (k i).1 (k i).2 H)
omit [Fintype D] [DecidableEq I] in
theorem many_eq (k : I → Kind Y) (H : Sq D) :
    many k H =
      Matrix.reindex (regrid k D).symm (regrid k D).symm
        ((tensor fun _ : I => H) ⊗ₖ (1 : Sq (∀ i, Side (k i).2 D))) := by
  ext a z
  simp [many,basis_apply,Matrix.reindex_apply,regrid,Equiv.arrowProdEquivProdArrow,
    unroll,Matrix.one_apply,prod_ite_zero,funext_iff]

theorem many_rate (k : I → Kind Y) {H : Sq D}
    (h : CRate ζ f (tensor fun _ : I => H) n τ) :
    CRate ζ f (many k H) n τ := by
  rw [many_eq]
  exact (h.copyRight _).reindex _ _

theorem reverse_rate (h : CRate ζ f (tensor fun _ : I => G.matrix) n τ) :
    CRate ζ f (tensor fun _ : I => G.reverse) n τ := by
  let r : (I → D) ≃ (I → D) := Equiv.neg (I → D)
  exact (h.reindex r (Equiv.refl _)).of_eq rfl

theorem many_reverse (k : I → Kind Y) (G : Tone D) :
    many k G.reverse * many k G.matrix =
      (Fintype.card D : ℂ) ^ Fintype.card I • (1 : Sq (Grid I Y D)) := by
  rw [many,many,tensor_mul]
  simp only [basis_reverse]
  rw [tensor_smul,tensor_one,prod_const,card_univ]
variable [Fintype X] [DecidableEq X] {S : Spectrum X} (V : Digit.Device Y R)

def moves (k : I → Kind Y) (a : I → Shared.Pair S G) (ξ : X) : Sq (Grid I Y D) :=
  tensor (fun i => move V G (k i).1 (k i).2 ((a i).x ξ) ((a i).y ξ))

def shades (k : I → Kind Y) (a : I → Shared.Pair S G) (ξ : X) : Sq (Grid I Y D) :=
  tensor (fun i => Matrix.diagonal (shade V G (k i).1 (k i).2 ((a i).x ξ) ((a i).y ξ)))

theorem many_moves (k : I → Kind Y) (a : I → Shared.Pair S G) (ξ : X) :
    many k G.matrix * moves V k a ξ = shades V k a ξ * many k G.matrix := by
  simp only [many,moves,shades,tensor_mul,basis_move]
omit [DecidableEq I] in
theorem shades_bound (h : ∀ x y, CWeak ζ m (G.χ x y)) (k : I → Kind Y)
    (a : I → Shared.Pair S G) (ξ : X) :
    CBound ζ (shades V k a ξ) (Fintype.card I * (m+m)) :=
  CBound.tensor fun _ => CBound.diagonal fun _ => shade_bound _ h _ _ _ _
omit [DecidableEq I] in
theorem shades_pattern (k : I → Kind Y) (a : I → Shared.Pair S G) :
    S.Pattern (shades V k a) := by
  apply Spectrum.Pattern.tensor
  intro i
  constructor
  · intro y z
    by_cases e : y = z
    · simp only [Matrix.diagonal_apply,ite_eq_left e]
      exact shade_phase _ _ _ _
    · simp only [Matrix.diagonal_apply,ite_eq_right e]
      exact .const _ _
  · intro y z u _ _ h l
    simp [Matrix.diagonal_apply] at h l
    exact h.1.symm.trans l.1
  · intro y z u _ _ h l
    simp [Matrix.diagonal_apply] at h l
    exact h.1.trans l.1.symm
end
end Sharp.Abel.Cell
