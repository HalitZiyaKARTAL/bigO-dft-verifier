import Submission.Sharp.CFourierAxes
import Submission.Sharp.CBatch

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CPolarity
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X : Type}

variable [Fintype X] [DecidableEq X] {a b h : ℕ}

variable [AddCommGroup X] (T : Tone X)

namespace Switch
open Slide

def pol (b : Bool) (x : X) := if b then -x else x
omit [Fintype X] [DecidableEq X] in
theorem pol_neg (b : Bool) (x : X) : pol b (-x) = -pol b x := by cases b <;> rfl
omit [Fintype X] [DecidableEq X] in
theorem pol_add (b : Bool) (x y : X) : pol b (x+y) = pol b x + pol b y := by cases b <;> simp [pol, add_comm]
omit [Fintype X] [DecidableEq X] in
@[simp] theorem pol_twice (b : Bool) (x : X) : pol b (pol b x) = x := by cases b <;> simp [pol]
omit [Fintype X] [DecidableEq X] in
theorem pol_flip (b : Bool) (x : X) : pol (!b) x = -pol b x := by cases b <;> simp [pol]
omit [DecidableEq X] [Fintype X] in
theorem pol_self (b : Bool) (x y : X) : pol b x = y ↔ x = pol b y :=
  ⟨fun h => by rw [← h,pol_twice],fun h => by rw [h,pol_twice]⟩

theorem add_right (a x y : X) : T.χ a (x+y) = T.χ a x * T.χ a y := by
  rw [T.swap,T.add,T.swap x,T.swap y]

theorem neg_move (x y : X) : T.χ (-x) y = T.χ x (-y) := by
  rw [T.swap x]
  calc
    _ = T.χ (-x) y * (T.χ y x * T.χ (-y) x) := by rw [cancel,mul_one]
    _ = T.χ (-y) x := by rw [T.swap y,←mul_assoc,mul_comm (T.χ (-x) y),cancel,one_mul]

theorem pol_move (b : Bool) (x y : X) : T.χ (pol b x) y = T.χ x (pol b y) := by
  cases b
  · rfl
  · exact neg_move T _ _

theorem pol_both (b : Bool) (x y : X) : T.χ (pol b x) (pol b y) = T.χ x y := by
  rw [pol_move,pol_twice]

def pair : Tone (X × X) where
  χ x y := T.χ x.1 y.1 * T.χ x.2 y.2
  zero _ := by simp [T.zero]
  add x y z := by simp [T.add]; ring
  swap x y := by rw [T.swap x.1,T.swap x.2]
  orth x := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul,T.orth]
    simp [ite_mul,mul_ite,←ite_and,Prod.ext_iff,and_comm]

def sign (b : Bool) (z : X × X) := T.χ (pol b z.1) z.2
def chirp (b : Bool) := (spectrum (pair T)).scalar (sign T b)

theorem sign_flip (b : Bool) (z : X × X) : sign T b z * sign T (!b) z = 1 := by
  rw [sign,sign,pol_flip,Slide.cancel]
end Switch
end
end Sharp.Abel

-- Sharp.CChirpKernel
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X : Type}

variable [Fintype X] [DecidableEq X] {e a b d h : ℕ}

variable [AddCommGroup X] (T : Tone X)

namespace Switch
open Slide

theorem inner (u v x y z : X) (b : Bool) :
    (∑ w, ((Fintype.card (X × X):ℂ)⁻¹ * (T.χ (-u) z * T.χ (-v) w) *
      T.χ (pol b z) w) * (T.χ z x * T.χ w y)) =
    if z = pol b (v-y) then (Fintype.card X:ℂ)⁻¹ * T.χ (x-u) z else 0 := by
  have h (w : X) :
      ((Fintype.card (X × X):ℂ)⁻¹ * (T.χ (-u) z * T.χ (-v) w) *
        T.χ (pol b z) w) * (T.χ z x * T.χ w y) =
      ((Fintype.card (X × X):ℂ)⁻¹ * T.χ (x-u) z) * T.χ (-v+(pol b z+y)) w := by
    rw [sub_eq_add_neg,T.add,T.add,T.add,T.swap z x,T.swap w y]
    ring
  simp_rw [h]
  have e : (-v+(pol b z+y)=0) ↔ z = pol b (v-y) := by
    rw [neg_add_eq_zero,eq_comm,←eq_sub_iff_add_eq,pol_self]
  rw [← mul_sum,T.orth]
  simp only [e,Fintype.card_prod,Nat.cast_mul]
  split
  · field_simp
  · exact mul_zero _

theorem kernel (b : Bool) (u v x y : X) :
    chirp T b (u,v) (x,y) =
      (Fintype.card X:ℂ)⁻¹ * T.χ (x-u) (pol b (v-y)) := by
  rw [chirp,Spectrum.scalar_apply,Fintype.sum_prod_type]
  change (∑ z, ∑ w, ((Fintype.card (X × X):ℂ)⁻¹ * (T.χ (-u) z * T.χ (-v) w) *
      T.χ (pol b z) w) * (T.χ z x * T.χ w y)) = _
  simp_rw [inner T]
  simp

def turn (b : Bool) (x : X × X) := (pol b x.2,pol b x.1)

theorem remove_phase (b : Bool) (x y : X × X) :
    (Fintype.card X:ℂ) * sign T b x * chirp T b (turn b x) y * sign T b y =
      (pair T).χ x y := by
  rcases x with ⟨a,d⟩
  rcases y with ⟨u,v⟩
  change _ * _ * chirp T b (pol b d,pol b a) (u,v) * _ = T.χ a u * T.χ d v
  rw [kernel,sub_eq_add_neg,sub_eq_add_neg,pol_add,pol_twice,pol_neg,T.add,
    add_right,add_right]
  change _ * T.χ (pol b a) d * _ * T.χ (pol b u) v = _
  have du : T.χ (-pol b d) (-pol b v) = T.χ d v := by
    rw [neg_move,neg_neg,pol_both]
  have da : T.χ (pol b a) d = T.χ (pol b d) a := by rw [pol_move,T.swap]
  have uv : T.χ u (-pol b v) = T.χ (-pol b u) v := by
    rw [←pol_neg,← pol_move,←neg_move]
  rw [du,da,uv,T.swap u a]
  calc
    _ = ((Fintype.card X:ℂ)*(Fintype.card X:ℂ)⁻¹) *
        (T.χ (pol b d) a * T.χ (-pol b d) a) *
        (T.χ (pol b u) v * T.χ (-pol b u) v) * (T.χ a u * T.χ d v) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (count_ne _),cancel,cancel,one_mul,one_mul,one_mul]
end Switch
end
end Sharp.Abel

-- Sharp.CSwitch
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X : Type} {n : ℕ}

variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] {e k a b h : ℕ}

variable [AddCommGroup X] (T : Tone X)

namespace Switch
open Slide

abbrev Wire (X : Type) := Bool × X × X
def step (z : X × X) : Sq Bool := Matrix.of fun i j =>
  if i = !j then sign T j z else 0

theorem step_square (z : X × X) : step T z * step T z = 1 := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single_of_mem (!j) (mem_univ _)]
  · by_cases e : i=j
    · subst i
      simpa [step,mul_comm] using sign_flip T j z
    · simp [step,e]
  · intro k _ h
    simp [step,h]

def W : Sq (Wire X) := (spectrum (pair T)).lift (step T)

theorem square : W T * W T = 1 := by
  unfold W
  rw [←Spectrum.lift_mul]
  simp_rw [step_square,Spectrum.lift_one]

theorem apply (i j : Bool) (x y : X × X) :
    W T (i,x) (j,y) = if i = !j then chirp T j x y else 0 := by
  rw [W,Spectrum.lift_apply]
  by_cases e : i= !j
  · simp [step,e,chirp]
  · simp [step,e]

theorem bound (u : CBound ζ T.matrix τ) (c : Fintype.card X ≤ 2^n) :
    CBound ζ (W T) (n+τ) := by
  rintro ⟨i,x,y⟩ ⟨j,a,b⟩
  rw [apply]
  split
  · rw [kernel]
    exact (CWeak.inv_nat c).mul (u _ _)
  · exact CWeak.zero

def row (X : Type) [AddCommGroup X] : Equiv.Perm (Wire X) where
  toFun s := (!s.1,turn (!s.1) s.2)
  invFun s := (!s.1,turn s.1 s.2)
  left_inv := by rintro ⟨b,x,y⟩;cases b <;> simp [turn,pol]
  right_inv := by rintro ⟨b,x,y⟩;cases b <;> simp [turn,pol]

def diagR (s : Wire X) := sign T s.1 s.2
def diagL (s : Wire X) := (Fintype.card X:ℂ) * diagR T s

theorem peel : Matrix.diagonal (diagL T) * Matrix.reindex (row X) (Equiv.refl _) (W T) *
    Matrix.diagonal (diagR T) = (1:Sq Bool) ⊗ₖ (T.matrix ⊗ₖ T.matrix) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.reindex_apply,Matrix.submatrix_apply]
  change _ * W T (!i,turn i x) (j,y) * _ = (1:Sq Bool) i j * (pair T).χ x y
  rw [apply,Matrix.one_apply]
  by_cases e : i=j
  · subst j
    simpa only [ite_true,one_mul,diagL,diagR] using remove_phase T i x y
  · simp [e]
end Switch
end
end Sharp.Abel
