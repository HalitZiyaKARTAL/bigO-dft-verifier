import Submission.Sharp.CPairRates
import Submission.Sharp.CFourierAxes

set_option autoImplicit false

set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CAmplify
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 340000
open scoped Kronecker
variable {X Y I : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {t e h : ℕ}

abbrev Amp (ζ : ℂ) (I : Type) [Fintype I] [DecidableEq I] {X : Type} [Fintype X] (A : Sq X) (p τ : ℕ) :=
  Plain ζ (tensor fun _ : I => A) p τ

namespace Amp
variable {A B : Sq X} {D : Sq Y}

omit [DecidableEq X] in
theorem prod (u : Amp ζ I A n τ) (v : Amp ζ I B m σ) : Amp ζ I (A*B) (n+m) (τ+σ) := by
  apply (u.mul v).of_eq
  rw [tensor_mul]
omit [DecidableEq X] [DecidableEq Y] in
theorem change (u : Amp ζ I A n τ) (r c : X ≃ Y)
    (eq : ∀ i j, A (r.symm i) (c.symm j) = D i j) : Amp ζ I D n τ := by
  apply (u.reindex ((Equiv.refl I).arrowCongr r) ((Equiv.refl I).arrowCongr c)).of_eq
  ext x y
  exact prod_congr rfl fun i _ => eq _ _
omit [DecidableEq X] in
theorem thin (sp : width A 1) (bd : CBound ζ A τ) : Amp ζ I A 0 (Fintype.card I*τ) :=
  CRate.cheap _ (CBound.tensor fun _ => bd) (tensor_single _ (fun _ => sp)).single

theorem kron (u : Amp ζ I A n τ) (v : Amp ζ I D m σ) : Amp ζ I (A ⊗ₖ D) (n+m) (τ+σ) := by
  let α := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Y)
  apply ((CRate.kron u v).reindex α.symm α.symm).of_eq
  ext x y
  simp [Matrix.reindex_apply,α,Equiv.arrowProdEquivProdArrow,prod_mul_distrib]

theorem identity : Amp ζ I (1 : Sq X) 0 0 := by
  unfold Amp
  rw [tensor_one]
  exact CRate.one _

theorem block {P : Sq X} (h : width P 1) (w : CBound ζ P τ) :
    Amp ζ I (Matrix.fromBlocks (1 : Sq X) 0 0 P) 0 (Fintype.card I*τ) := by
  apply thin
  · apply width.of_single
    rintro (x|x) (y|y) (z|z) <;> simp [Matrix.fromBlocks,Matrix.one_apply] <;> first
      | exact h.single _ _ _
      | grind
  · rintro (x|x) (y|y)
    · exact CBound.one _ _
    · exact CWeak.zero
    · exact CWeak.zero
    · exact w _ _
end Amp

namespace Slant
open Cluster.Slots
def turn (X : Type) : ZMod 2 × X ≃ X ⊕ X where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun s := Sum.elim (fun x => (0,x)) (fun x => (1,x)) s
  left_inv := by
    rintro ⟨i,x⟩
    rcases Walsh.cases_bit i with rfl|rfl <;> simp
  right_inv := by rintro (x|x) <;> simp

def down (A : Sq X) := Matrix.fromBlocks (1 : Sq X) 0 A (1 : Sq X)
def up (A : Sq X) := Matrix.fromBlocks (1 : Sq X) A 0 (1 : Sq X)

theorem basic (p : TiltLaw t e) :
    Amp ζ I (down (1 : Sq X)) (t*(Fintype.card I).sqrt) (tower e (Fintype.card I+2)) := by
  have v := Amp.kron (I:=I) (A:=cx (tilt true)) (p ζ I) (Amp.identity (X:=X))
  rw [add_zero,add_zero] at v
  apply Amp.change v (turn X) (turn X)
  rintro (x|x) (y|y) <;>
    simp [Matrix.fromBlocks,down,turn,tilt]

theorem raise {A : Sq X} (v : Amp ζ I (down A) n τ) : Amp ζ I (up A) n τ := by
  apply Amp.change v (Equiv.sumComm X X) (Equiv.sumComm X X)
  rintro (x|x) (y|y) <;> rfl
omit [DecidableEq X] in
theorem result {A : Sq X} (v : Amp ζ I (Matrix.fromBlocks A (0 : Sq X) 0 A) n τ) :
    CRate ζ (Flag.flat (I → ZMod 2)) (tensor fun _ : I => A) n τ := by
  have h : Amp ζ I ((1 : Sq (ZMod 2)) ⊗ₖ A) n τ := by
    apply Amp.change v (turn X).symm (turn X).symm
    rintro ⟨x,u⟩ ⟨y,v⟩
    rcases Walsh.cases_bit x with rfl|rfl <;> rcases Walsh.cases_bit y with rfl|rfl <;>
      simp [Matrix.fromBlocks,turn]
  let α := Equiv.arrowProdEquivProdArrow I (fun _ => ZMod 2) (fun _ => X)
  apply CRate.flat_iff.mpr
  apply (h.reindex α α).of_eq
  rw [tensor_kron (fun _ => (1:Sq (ZMod 2))) (fun _ => A),tensor_one]
end Slant
end
end Sharp.Abel

-- Sharp.CSlant
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I : Type} {n l : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {h : ℕ}

namespace Slant
variable {P Q A : Sq X}

def Row (ζ : ℂ) (P : Sq X) (τ : ℕ) := width P 1 ∧ CBound ζ P τ

theorem adjust (v : Amp ζ I (down A) n τ) (u : Row ζ P σ) (w : Row ζ Q σ)
    (pq : P*Q=1) :
    Amp ζ I (down (P*A)) n (Fintype.card I*σ+τ+Fintype.card I*σ) := by
  have c := Amp.prod (Amp.prod (Amp.block u.1 u.2) v) (Amp.block w.1 w.2)
  simp only [zero_add,add_zero] at c
  apply c.of_eq
  simp only [down,Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,mul_one,pq]

theorem triple (v : Amp ζ I (down A) n τ) (u : Row ζ P σ) (w : Row ζ Q σ)
    (pq : P*Q=1) (qp : Q*P=1) (ba : P*A*A = -1) (ab : A*(P*A) = -1) :
    Amp ζ I (Matrix.fromBlocks A (0 : Sq X) 0 A) (3*n) (3*(Fintype.card I*σ+τ)) := by
  have c := Amp.prod (Amp.prod v (raise (adjust v u w pq))) v
  have x : down A * up (P*A) * down A = Matrix.fromBlocks 0 (P*A) A 0 := by
    simp only [down,up,Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,
      one_mul,mul_one,ab,ba,add_neg_cancel,neg_add_cancel]
  rw [x] at c
  have r := Amp.change (D:=Matrix.fromBlocks A 0 0 (P*A)) c (Equiv.sumComm X X) (Equiv.refl _) (by
    rintro (x|x) (y|y) <;> rfl)
  have l := Amp.prod (Amp.block w.1 w.2) r
  have y : Matrix.fromBlocks (1 : Sq X) 0 0 Q * Matrix.fromBlocks A 0 0 (P*A) =
      Matrix.fromBlocks A 0 0 A := by
    simp [Matrix.fromBlocks_multiply,←mul_assoc,qp]
  rw [y] at l
  convert l using 1 <;> ring

theorem pile {Y : Type} (s : Finset Y) (F : Y → Sq X) (p : ∀ y, Amp ζ I (down (F y)) n τ) :
    Amp ζ I (down (∑ y ∈ s, F y)) (s.card*n) (s.card*τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty,zero_mul,down,Matrix.fromBlocks_one];exact Amp.identity
  | @insert y s h ih =>
    rw [sum_insert h,card_insert_of_notMem h,add_mul,one_mul,add_mul,one_mul]
    apply (Amp.prod ih (p y)).of_eq
    simp [down,Matrix.fromBlocks_multiply,add_comm]
end Slant
end
end Sharp.Abel

-- Sharp.CDoubler
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type}

variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {t e a b h : ℕ}

namespace Slide
open Slant
variable [AddCommGroup X] (T : Tone X)

def negScale (X : Type) [AddCommGroup X] [DecidableEq X] (a : ℂ) : Sq X :=
  line (fun x => -x) (fun _ => -a)

theorem mul_negScale (X : Type) [AddCommGroup X] [DecidableEq X] [Fintype X] {a b : ℂ}
    (h : a*b=1) : negScale X a * negScale X b = 1 :=
  line_inverse (fun i => neg_neg i) (fun _ => by simpa using h)

theorem negScale_matrix :
    negScale X (Fintype.card X:ℂ)⁻¹ * T.matrix = - dual T := by
  ext i j
  rw [negScale,line_mul]
  simp [dual,Tone.matrix]

theorem down_all (p : TiltLaw t e) (u : CBound ζ T.matrix τ) :
    Amp ζ I (down T.matrix) (Fintype.card X*(t*(Fintype.card I).sqrt))
      (Fintype.card X*(Fintype.card I*τ+tower e (Fintype.card I+2)+Fintype.card I*τ)) := by
  have c (z : X) : Amp ζ I (down (shift T z)) (t*(Fintype.card I).sqrt)
      (Fintype.card I*τ+tower e (Fintype.card I+2)+Fintype.card I*τ) := by
    have a : Row ζ (shift T z) τ :=
      ⟨line_width _ _,line_height _ fun i => u _ _⟩
    have b : Row ζ (back T z) τ :=
      ⟨line_width _ _,line_height _ fun i => u _ _⟩
    simpa only [mul_one] using adjust (basic (I:=I) p) a b (shift_mul T z)
  simpa only [shifted,card_univ] using pile univ (shift T) c

theorem doubler (p : TiltLaw t e) (u : CBound ζ T.matrix τ) :
    CRate ζ (Flag.flat (I → ZMod 2)) (tensor fun _ : I => T.matrix)
      (3*(Fintype.card X*(t*(Fintype.card I).sqrt)))
      (3*(Fintype.card I*Fintype.card X+Fintype.card X*(Fintype.card I*τ+
        tower e (Fintype.card I+2)+Fintype.card I*τ))) := by
  let c : ℂ := Fintype.card X
  have h : c ≠ 0 := count_ne X
  have r : Row ζ (negScale X c⁻¹) (Fintype.card X) :=
    ⟨line_width _ _, line_height _ fun _ => (CWeak.inv_nat Nat.lt_two_pow_self.le).neg⟩
  have s : Row ζ (negScale X c) (Fintype.card X) :=
    ⟨line_width _ _, line_height _ fun _ => (CWeak.cast _).neg⟩
  apply result
  apply triple (down_all T p u) r s (mul_negScale _ (inv_mul_cancel₀ h)) (mul_negScale _ (mul_inv_cancel₀ h))
  · rw [negScale_matrix,neg_mul,dual_mul]
  · rw [negScale_matrix,mul_neg,mul_dual]
end Slide
end
end Sharp.Abel

-- Sharp.CFallback
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type} {n l : ℕ}

variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {t e k a b h : ℕ}

namespace Slide
attribute [local irreducible] tower
variable [AddCommGroup X] (T : Tone X)

theorem afford (p : TiltLaw t e) (u : CBound ζ T.matrix τ)
    (hx : Fintype.card X ≤ tower h n) (ht : τ ≤ tower h n)
    (hk : k ≤ tower h n) (hl : Fintype.card I ≤ k) :
    CRate ζ (Flag.flat (I → ZMod 2)) (tensor fun _ : I => T.matrix)
      (3*(Fintype.card X*(t*k.sqrt))) (tower (e+h+24) n) := by
  have i := hl.trans hk
  apply ((doubler T (I:=I) p u).mono
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt hl))))).grow
  have x := tower.mul i ht
  have b := tower.apply (tower.add' i (tower.const 2 _)) e
  have z := tower.mul' hx (tower.add' (tower.add' x b) x)
  exact tower.elevate (tower.mul' (tower.const 3 _) (tower.add' (tower.mul i hx) z)) (by omega)

theorem fallback (p : TiltLaw t e) (u : CBound ζ T.matrix τ) (hX : 2 ≤ Fintype.card X)
    (hx : Fintype.card X ≤ tower h n) (ht : τ ≤ tower h n)
    (hk : k ≤ tower h n) (hl : Fintype.card I ≤ k) :
    Plain ζ (tensor fun _ : I => T.matrix) (24*Fintype.card X*t*k.sqrt) (tower (e+h+25) n) := by
  let a := Fintype.card I / 2
  let b := Fintype.card I - a
  have i : Fintype.card (Fin a) ≤ k := by rw [Fintype.card_fin];omega
  have j : Fintype.card (Fin b) ≤ k := by rw [Fintype.card_fin];omega
  have a' : Fintype.card (Fin a) ≤ Fintype.card (Fin b)+1 := by simp only [Fintype.card_fin];omega
  have b' : Fintype.card (Fin b) ≤ Fintype.card (Fin a)+1 := by simp only [Fintype.card_fin];omega
  have l := (afford T p u hx ht hk i).pad2 Fintype.card_pos (pad_bits hX a')
  have r := (afford T p u hx ht hk j).pad2 Fintype.card_pos (pad_bits hX b')
  let α : I ≃ Fin a ⊕ Fin b := Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
  apply (((l.both r).split α).mono (le_of_eq (by ring))).grow
  exact tower.add le_rfl le_rfl
end Slide
end
end Sharp.Abel
