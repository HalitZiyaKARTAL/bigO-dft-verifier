import Submission.Sharp.CTone

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X : Type}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] {k a b h : ℕ}

namespace Slide

def line (f : X → X) (v : X → ℂ) : Sq X :=
  Matrix.of fun i j => if f i = j then v i else 0

theorem line_mul (f : X → X) (v : X → ℂ) (A : Sq X) (x y : X) :
    (line f v * A) x y = v x * A (f x) y := by simp [Matrix.mul_apply,line,ite_mul]

theorem line_width (f : X → X) (v : X → ℂ) : width (line f v) 1 := by
  apply width.of_single
  intro i j k a b
  simp [line] at a b
  exact a.1.symm.trans b.1
omit [Fintype X] in
theorem line_height (f : X → X) {v : X → ℂ} (w : ∀ i, CWeak ζ τ (v i)) :
    CBound ζ (line f v) τ := by
  intro i j
  simp only [line,Matrix.of_apply]
  split
  · exact w i
  · exact CWeak.zero

theorem line_inverse {f g : X → X} {v u : X → ℂ}
    (h : ∀ i, g (f i) = i) (p : ∀ i, v i * u (f i) = 1) :
    line f v * line g u = 1 := by
  ext i j
  rw [line_mul]
  simp [line,h,mul_ite,p,Matrix.one_apply]
variable [AddCommGroup X] (T : Tone X)

def dual : Sq X := Matrix.of fun x y => (Fintype.card X:ℂ)⁻¹ * T.χ (-x) y

theorem count_ne (X : Type) [Fintype X] [Nonempty X] : (Fintype.card X:ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem cancel (x y : X) : T.χ x y * T.χ (-x) y = 1 := by
  rw [←T.add,add_neg_cancel,T.zero]

theorem dual_mul : dual T * T.matrix = 1 := by
  ext x y
  simp only [Matrix.mul_apply,dual,Tone.matrix,Matrix.of_apply,mul_assoc]
  rw [← mul_sum]
  have h (z : X) : T.χ (-x) z * T.χ z y = T.χ (-x+y) z := by rw [T.swap z,T.add]
  simp_rw [h]
  rw [T.orth,Matrix.one_apply]
  simp [neg_add_eq_zero,mul_ite]

theorem mul_dual : T.matrix * dual T = 1 := by
  ext x y
  simp only [Matrix.mul_apply,dual,Tone.matrix,Matrix.of_apply]
  have h (z : X) : T.χ x z * ((Fintype.card X:ℂ)⁻¹*T.χ (-z) y) =
      (Fintype.card X:ℂ)⁻¹ * T.χ (x+-y) z := by
    have u : T.χ (-z) y = T.χ (-y) z := by
      calc
        _ = T.χ (-z) y * (T.χ y z * T.χ (-y) z) := by rw [cancel,mul_one]
        _ = T.χ (-y) z := by rw [T.swap y,←mul_assoc,mul_comm (T.χ (-z) y),cancel,one_mul]
    rw [u,T.add]
    ring
  simp_rw [h]
  rw [← mul_sum,T.orth,Matrix.one_apply]
  simp [add_neg_eq_zero,mul_ite]

def spectrum : Spectrum X := ⟨T.matrix,dual T,mul_dual T,dual_mul T⟩

def shift (z : X) := line (fun x => x + z) (fun x => T.χ x (x+z))
def back (z : X) := line (fun x => x - z) (fun x => T.χ (-(x-z)) x)

theorem shift_mul (z : X) : shift T z * back T z = 1 :=
  line_inverse (by simp) (fun i => by simp only [add_sub_cancel_right];exact cancel T _ _)

theorem shifted : ∑ z, shift T z = T.matrix := by
  ext i j
  rw [Matrix.sum_apply,sum_eq_single_of_mem (j-i) (mem_univ _)]
  · simp [shift,line,Tone.matrix]
  · intro z _ ne
    have ns : i + z ≠ j := fun u => ne (by rw [←u,add_sub_cancel_left])
    simp [shift,line,ns]
end Slide
end
end Sharp.Abel
