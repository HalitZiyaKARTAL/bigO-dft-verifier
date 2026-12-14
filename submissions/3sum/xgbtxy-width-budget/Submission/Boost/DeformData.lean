/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Cone
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace Boost.Cone.Deform

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def below (x z : Letter) : Prop :=
  label x % 16 ≤ label z % 16 ∧
    2 * (label x / 16) - label x % 16 ≤ 2 * (label z / 16) - label z % 16

instance (x z : Letter) : Decidable (below x z) := by unfold below; infer_instance

theorem below_refl (x : Letter) : below x x := ⟨le_rfl, le_rfl⟩

theorem below_trans (x y z : Letter) (hx : below x y) (hy : below y z) : below x z :=
  ⟨hx.1.trans hy.1, hx.2.trans hy.2⟩

theorem below_mono : ∀ x z, below x z → weight x ≤ weight z := by decide +kernel

def height : Letter → ℕ := ![0,3,1,3,6,4,6,4,6,7,9,7,9,7]

theorem height_bound : ∀ x, height x ≤ 9 := by decide +kernel

def fwZero : Letter → Letter → ℤ :=
  ![![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,1,0,0,0,0,0,0,0,0,0,0,0],
    ![1,0,0,1,0,0,0,0,0,0,0,0,0,0],
    ![1,2,0,0,2,0,0,0,0,0,0,0,0,0],
    ![1,1,1,0,0,1,0,0,0,0,0,0,0,0],
    ![1,1,0,1,0,0,1,0,0,0,0,0,0,0],
    ![1,0,1,1,0,0,0,1,0,0,0,0,0,0],
    ![1,0,0,2,0,0,0,0,2,0,0,0,0,0],
    ![1,2,1,0,2,2,0,0,0,2,0,0,0,0],
    ![1,2,0,1,2,0,2,0,0,0,2,0,0,0],
    ![1,1,1,1,0,1,1,1,0,0,0,1,0,0],
    ![1,1,0,2,0,0,2,0,2,0,0,0,2,0],
    ![1,0,1,2,0,0,0,2,2,0,0,0,0,2]]

def fwOne : Letter → Letter → ℤ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,-2,0,0,-2,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,2,0,2,0,0,0,2,0,0],
    ![0,0,-2,0,0,0,0,-2,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def bwZero : Letter → Letter → ℤ :=
  ![![2,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![-2,2,0,0,0,0,0,0,0,0,0,0,0,0],
    ![-2,0,2,0,0,0,0,0,0,0,0,0,0,0],
    ![-2,0,0,2,0,0,0,0,0,0,0,0,0,0],
    ![1,-2,0,0,1,0,0,0,0,0,0,0,0,0],
    ![2,-2,-2,0,0,2,0,0,0,0,0,0,0,0],
    ![2,-2,0,-2,0,0,2,0,0,0,0,0,0,0],
    ![2,0,-2,-2,0,0,0,2,0,0,0,0,0,0],
    ![1,0,0,-2,0,0,0,0,1,0,0,0,0,0],
    ![-1,2,1,0,-1,-2,0,0,0,1,0,0,0,0],
    ![-1,2,0,1,-1,0,-2,0,0,0,1,0,0,0],
    ![-2,2,2,2,0,-2,-2,-2,0,0,0,2,0,0],
    ![-1,1,0,2,0,0,-2,0,-1,0,0,0,1,0],
    ![-1,0,1,2,0,0,0,-2,-1,0,0,0,0,1]]

def bwOne : Letter → Letter → ℤ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![-2,0,2,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![2,-2,-2,0,0,2,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,4,0,0,0,0,-4,0,0],
    ![2,0,-2,-2,0,0,0,2,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

theorem support : ∀ x z, ¬ below x z →
    fwZero z x = 0 ∧ fwOne z x = 0 ∧ bwZero z x = 0 ∧ bwOne z x = 0 := by
  decide +kernel

def sum14 {R : Type} [AddCommMonoid R] (f : Letter → R) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
  (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + f 13))))))))))))

theorem sum14_eq {R : Type} [AddCommMonoid R] (f : Letter → R) :
    sum14 f = ∑ i, f i := by
  simp only [Letter, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

def channel (d : Fin 4) (x y z u : Letter) : ℤ :=
  let p := fwZero u x
  let q := fwOne u x
  let r := fwZero u y
  let s := fwOne u y
  let v := bwZero z u
  let w := bwOne z u
  if d = 0 then v * (p*r)
  else if d = 1 then v * (p*s + q*r) + w * (p*r)
  else if d = 2 then v * (q*s) + w * (p*s + q*r)
  else w * (q*s)

def coeff (d : Fin 4) (x y z : Letter) : ℤ := sum14 (channel d x y z)

def degree (d : Fin 4) (x y z : Letter) : ℕ :=
  30 + height z - height x - height y - 4 * d.val

def checkOne (x y z : Letter) : Prop :=
  (∀ d : Fin 4, 30 < degree d x y z → coeff d x y z = 0) ∧
  ((if degree 0 x y z = 30 then coeff 0 x y z else 0) +
   (if degree 1 x y z = 30 then coeff 1 x y z else 0) +
   (if degree 2 x y z = 30 then coeff 2 x y z else 0) +
   (if degree 3 x y z = 30 then coeff 3 x y z else 0)) =
   if label x + label y = label z then 2 else 0

instance (x y z : Letter) : Decidable (checkOne x y z) := by unfold checkOne; infer_instance

set_option maxHeartbeats 10000000 in
theorem checked : ∀ x y z, checkOne x y z := by decide +kernel

end Boost.Cone.Deform
