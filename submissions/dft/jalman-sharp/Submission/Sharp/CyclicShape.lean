import Submission.Transfer
import Mathlib.Data.Fintype.BigOperators
import Submission.FourierTools

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # The small-order Fourier interface

An arbitrary sorted list of cyclic orders can be supplied along with the
root of a factorial order. We use the positive root convention of the
machine. The least significant axis is last, as for `axisKron`.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section

/-- The zeroth iterate is the identity. -/
def logs : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => logs j n.log2

/-- A group given by its cyclic factors, with no factors of order one. -/
structure Request (j N₀ : ℕ) where
  l : ℕ
  r : Axes
  M : ℕ
  X : Line
  orders : ∀ i < l, 2 ≤ r i ∧ r i ≤ M
  sorted : ∀ a b, a ≤ b → b < l → r a ≤ r b
  large : N₀ ≤ extent r l
  lo : 2 ≤ M
  hi : M ≤ logs j (extent r l).log2
  room : (2*M).factorial ≤ extent r l

abbrev inputTy (cl : Paint) := p w (p w (p (a w) (p sc (a (c cl)))))

def tensor (r : Axes) (l : ℕ) (X : Line) : Line :=
  idxApply (extent r l) (axisKron r (fun i => powMat (knot (r i))) l) X

namespace Request
variable {j N₀ : ℕ} (R : Request j N₀)

def N := extent R.r R.l

def input (cl : Paint) : Cell (inputTy cl) :=
  (R.l, R.M, Tape.tab R.l R.r, knot (2*R.M).factorial, Tape.tab R.N R.X)

def output (cl : Paint) : Cell (a (c cl)) :=
  Tape.tab R.N (tensor R.r R.l R.X)
end Request

/-- Small-order transforms with all setup included. Only the nonsubstituting
machine mode is needed in the cyclic transfer. -/
def Runs (j N₀ : ℕ) : Prop :=
  ∀ cl : Paint,
    Can false (fun R : Request j N₀ => R.N) (inputTy cl) (a (c cl))
      (fun R => R.input cl) (fun R => R.output cl)
      (fun R => R.N * (R.N.log2.sqrt + 1))
end
end Sharp.Cyclic

/-! # Mixed-radix coordinates for products of cyclic transforms -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Finset

structure Shape where
  l : ℕ
  r : Axes
  good : Splits r l

namespace Shape
variable {r : Axes} {l : ℕ}

def digitAt (r : Axes) (l i x : ℕ) := x / (extent r l / extent r (i+1)) % r i

theorem extent_prod (r : Axes) (l : ℕ) : extent r l = ∏ i : Fin l, r i := by
  induction l with
  | zero => simp [extent]
  | succ l ih =>
    rw [extent,ih,Fin.prod_univ_castSucc]
    rfl

theorem divides {i : ℕ} (hi : i ≤ l) (r : Axes) : extent r i ∣ extent r l := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero hi]
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hi with h|h
    · rw [h]
    exact dvd_mul_of_dvd_left (ih (Nat.le_of_lt_succ h)) _

theorem digitAt_last (g : Splits r (l+1)) (x : ℕ) : digitAt r (l+1) l x = x % r l := by
  rw [digitAt,Nat.div_self g.extent_pos,Nat.div_one]

theorem digitAt_step {i : ℕ} (hi : i < l) (r : Axes) (x : ℕ) :
    digitAt r (l+1) i x = digitAt r l i (x / r l) := by
  rw [digitAt,digitAt,Nat.div_div_eq_div_mul,show extent r (l+1)=extent r l*r l from rfl,Nat.mul_comm (extent r l),
    Nat.mul_div_assoc _ (divides hi _)]

theorem digitAt_inj (g : Splits r l) (x y : ℕ) (hx : x < extent r l) (hy : y < extent r l)
    (h : ∀ i < l, digitAt r l i x = digitAt r l i y) : x = y := by
  induction l generalizing x y with
  | zero => rw [extent] at hx hy; omega
  | succ l ih =>
    have u := h l (Nat.lt_succ_self _)
    rw [digitAt_last g,digitAt_last g] at u
    have v : x / r l = y / r l := by
      refine ih (g.cut (Nat.le_succ l)) _ _ (g.div_lt hx) (g.div_lt hy) ?_
      intro i hi
      rw [← digitAt_step hi,← digitAt_step hi]
      exact h _ (Nat.lt_succ_of_lt hi)
    exact (Nat.div_add_mod' x (r l)).symm.trans (by rw [u,v,Nat.div_add_mod'])

theorem kron_eq (g : Splits r l) (A : ℕ → IdxMat) (x y : ℕ) :
    axisKron r A l x y = ∏ i : Fin l, A i (digitAt r l i x) (digitAt r l i y) := by
  induction l generalizing x y with
  | zero => simp [axisKron]
  | succ l ih =>
    simp only [axisKron,Fin.prod_univ_castSucc,ih (g.cut (Nat.le_succ l))]
    simp only [Fin.val_castSucc,Fin.val_last,digitAt_last g]
    exact congrArg (· * A l (x % r l) (y % r l))
      (Finset.prod_congr rfl (fun i _ => by rw [digitAt_step i.isLt,digitAt_step i.isLt]))
variable (s : Shape)

abbrev N := extent s.r s.l
abbrev Coord := ∀ a : Fin s.l, Fin (s.r a)

theorem card : Fintype.card s.Coord = s.N := by
  rw [Fintype.card_pi,N,extent_prod]
  simp

def digit (x : Fin s.N) : s.Coord :=
  fun a => ⟨digitAt s.r s.l a x,Nat.mod_lt _ (lt_of_lt_of_le (by decide) (s.good a a.isLt))⟩

def decode : Fin s.N ≃ s.Coord :=
  Equiv.ofBijective s.digit ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y h => Fin.ext (digitAt_inj s.good x y x.isLt y.isLt (fun i hi =>
       congrArg Fin.val (congrFun h ⟨i,hi⟩))),by rw [Fintype.card_fin,s.card]⟩)

def fourier (x y : s.Coord) : ℂ := ∏ a : Fin s.l, knot (s.r a) ^ ((x a).val * (y a).val)

theorem tensor_eq (X : Line) (i : Fin s.N) :
    tensor s.r s.l X i = ∑ y : s.Coord, s.fourier (s.decode i) y * X (s.decode.symm y) := by
  unfold tensor idxApply
  rw [RAM.range_sum,← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp s.decode]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [kron_eq s.good,Equiv.symm_apply_apply]
  rfl
end Shape
end
end Sharp.Cyclic
