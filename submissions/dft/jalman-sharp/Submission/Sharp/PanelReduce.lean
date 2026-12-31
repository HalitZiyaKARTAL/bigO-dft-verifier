import Submission.Sharp.SharedBound
import Submission.Sharp.Batch
import Submission.Sharp.ScheduleShort
import Submission.Sharp.SweepBand

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Control expansion for a simultaneous polynomial call -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I : Type} {l : ℕ}

set_option synthInstance.maxSize 1024
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {b : ℕ}

namespace RowBatch
open Marker Schedule
variable {g d : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

theorem poly_index (e : X ≃ Y) {A : Sq X} {B : Sq Y} (h : Matrix.reindex e e A = B)
    (d : ℕ) (c : ℕ → ℚ) :
    Matrix.reindex e e (poly A d c) = poly B d c := by
  have hp (k : ℕ) : Matrix.reindex e e (A^k) = B^k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Matrix.reindex_apply,Matrix.submatrix_one_equiv]
    | succ k ih =>
      rw [pow_succ,pow_succ,← ih,← h,Matrix.reindex_apply,Matrix.reindex_apply,
          Matrix.reindex_apply,Matrix.submatrix_mul_equiv]
  ext x y
  have v (k : ℕ) : (A^k) (e.symm x) (e.symm y) = (B^k) x y :=
    congrArg (fun M : Sq Y => M x y) (hp k)
  simp only [poly,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,v]

def shuffle (W I X : Type) (g : ℕ) :
    (W × (Fin g → I × X)) ≃ (W × (Fin g → I)) × (Fin g → X) :=
  ((Equiv.refl W).prodCongr
    (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => I) (fun _ => X))).trans
    (Equiv.prodAssoc _ _ _).symm

def control (P : Fin g → Sq W) (M : Fin l → Sq I) (j : Fin g × Fin l) :=
  P j.1 ⊗ₖ Sites.put j.1 (M j.2)
omit [DecidableEq W] in
theorem ctrl_small {P : Fin g → Sq W} {M : Fin l → Sq I}
    (p₁ : ∀ i, Sparse (P i) 1) (p₂ : ∀ i, Sparse (M i) 1) (j : Fin g × Fin l) :
    Sparse (control P M j) 1 := (p₁ _).kron ((p₂ _).put _)
omit [DecidableEq W] in
theorem ctrl_comm {P : Fin g → Sq W} (M : Fin l → Sq I)
    (h : ∀ i j, P i * P j = P j * P i) (hz : ∀ i, P i * P i = 0)
    (i j : Fin g × Fin l) : Commute (control P M i) (control P M j) := by
  rw [Commute,SemiconjBy,control,control,←Matrix.mul_kronecker_mul,
    ←Matrix.mul_kronecker_mul]
  by_cases e : i.1 = j.1
  · rw [e,hz,Matrix.zero_kronecker,Matrix.zero_kronecker]
  · rw [h,Sites.put_comm e]

theorem put_pair (i : Fin g) (M : Sq I) (A : Sq X) (v w : Fin g → I) (x y : Fin g → X) :
    Sites.put i (M ⊗ₖ A) (fun j => (v j,x j)) (fun j => (w j,y j)) =
    Sites.put i M v w * Sites.put i A x y := by
  let e := Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => I) (fun _ => X)
  have z := tensor_kron (fun j => if j=i then M else 1) (fun j => if j=i then A else 1)
  have h (j : Fin g) :
      (if j=i then M else 1) ⊗ₖ (if j=i then A else 1) = if j=i then M ⊗ₖ A else 1 := by
    by_cases t : j=i <;> simp [t]
  simp_rw [h,tensor_point] at z
  exact congrArg (fun D : Sq ((Fin g → I) × (Fin g → X)) => D (v,x) (w,y)) z
omit [Fintype X] in
theorem put_sum (i : Fin g) (A : Fin l → Sq X) :
    Sites.put i (∑ j, A j) = ∑ j, Sites.put i (A j) := by
  ext x y
  by_cases h : Function.update x i (y i) = y <;> simp [Sites.put_apply,Matrix.sum_apply,h]
omit [Fintype W] [DecidableEq W] in
theorem expand (P : Fin g → Sq W) (M : Fin l → Sq I) (A : Fin l → Sq X)
    {R : Sq (I × X)} (e : R = ∑ j, M j ⊗ₖ A j) :
    Matrix.reindex (shuffle W I X g) (shuffle W I X g) (∑ i, P i ⊗ₖ Sites.put i R) =
    ∑ j : Fin g × Fin l, control P M j ⊗ₖ Sites.put j.1 (A j.2) := by
  ext ⟨⟨a,v⟩,x⟩ ⟨⟨b,w⟩,y⟩
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Fintype.sum_prod_type]
  change (∑ i, P i ⊗ₖ Sites.put i R) (a,fun j => (v j,x j)) (b,fun j => (w j,y j)) = _
  simp only [e,put_sum,Matrix.sum_apply,Matrix.kronecker_apply,put_pair,control,mul_sum,mul_assoc]
end RowBatch
end
end Sharp

/-! # A tensor word is a private chirp on a short list of characters -/
namespace Sharp
open Finset
noncomputable section

variable {l : ℕ}

set_option synthInstance.maxSize 300
variable {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g u : ℕ}
open Walsh Binary

abbrev Pair (b : ℕ) := Two (Fin b)
abbrev Row (r b : ℕ) := Fin r → Pair b
abbrev Tape (g r b : ℕ) := Fin g → Row r b

def chart (r b : ℕ) := (twin (Fin b)).rows (Fin r)
def spect (g r b : ℕ) := (chart r b).rows (Fin g)

def liftAt (a : Finset (Fin r)) (i : Fin g) (ξ : Tape g r b) (z : ℕ) : Pair b :=
  if h : z < a.card then
    ξ i ((Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨z,h⟩).val
  else 0

theorem select_phase (a : Finset (Fin r)) (i : Fin g) (c : Pair b → Cube b)
    (h : ∀ z, (twin (Fin b)).Phase fun x => H (Fin b) (c x) z) (hz : c 0 = 0) :
    Shared.Characters (spect g r b) (fun ξ l => c (liftAt a i ξ l)) := by
  intro l z
  by_cases hl : l < a.card
  · let j : Fin r := ((Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨l,hl⟩).val
    have u := (twin (Fin b)).row_phase j (fun x => H (Fin b) (c x) z) (h z)
    have v := (chart r b).row_phase i (fun x => H (Fin b) (c (x j)) z) u
    have e (ξ : Tape g r b) : liftAt a i ξ l = ξ i j := dite_eq_left hl
    simp_rw [e]
    exact v
  · have e (ξ : Tape g r b) : liftAt a i ξ l = 0 := dite_eq_right hl
    simp_rw [e,hz,Walsh.zero_left]
    rw [Spectrum.Phase,Spectrum.scalar_one]
    exact Sparse.one

theorem left_phase (a : Finset (Fin r)) (i : Fin g) :
    Shared.Characters (spect g r b) (fun ξ l => (liftAt a i ξ l).1) :=
  select_phase a i Prod.fst (fun z => (spec (Fin b)).first (spec (Fin b))
    (fun x => H (Fin b) x z) (Walsh.phase z)) rfl

theorem right_phase (a : Finset (Fin r)) (i : Fin g) :
    Shared.Characters (spect g r b) (fun ξ l => (liftAt a i ξ l).2) :=
  select_phase a i Prod.snd (fun z => (spec (Fin b)).second (spec (Fin b))
    (fun x => H (Fin b) x z) (Walsh.phase z)) rfl

def tone (a : Finset (Fin r)) (x : Row r b) := ∏ j ∈ a, H (Fin b) (x j).1 (x j).2

theorem sign (a : Finset (Fin r)) (i : Fin g) (ξ : Tape g r b) (h : a.card ≤ q) :
    Digit.chirp q (fun l => (liftAt a i ξ l).1) (fun l => (liftAt a i ξ l).2) =
    tone a (ξ i) := by
  unfold Digit.chirp tone
  rw [← prod_subset (range_mono h) (by
    intro j _ e
    simp [Digit.sign,liftAt,show ¬ j < a.card from mt mem_range.mpr e]),
    prod_range,← prod_attach a]
  refine Fintype.prod_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm _
    (fun j : a => H (Fin b) (ξ i j).1 (ξ i j).2) ?_
  intro j
  simp [Digit.sign,liftAt,j.isLt]

theorem tone_chart (a : Finset (Fin r)) :
    (chart r b).scalar (tone a) = stamped a (mult (Fin b)) := by
  let t := fun j : Fin r => if j ∈ a then (fun x : Pair b => H (Fin b) x.1 x.2)
      else fun _ => (1:ℚ)
  have e : (tone a : Row r b → ℚ) = fun x => ∏ j, t j (x j) := by
    ext x
    simp [tone,t,ite_apply,prod_ite_mem]
  rw [e,chart,Spectrum.across _ t]
  apply congrArg tensor
  funext j
  by_cases hj : j ∈ a <;> simp [t,hj,mult]

theorem tone_spect (a : Finset (Fin r)) (i : Fin g) :
    (spect g r b).scalar (fun ξ => tone a (ξ i)) =
    Sites.put i (stamped a (mult (Fin b))) := by
  rw [spect,Spectrum.one_row _ i (tone a),tone_chart]
end RowBatch
end
end Sharp

/-! # Specializing a shared chirp request to a sum of row operations -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {l : ℕ}

set_option synthInstance.maxSize 300
variable [Fintype I] [DecidableEq I] {q b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g : ℕ}
open Walsh Shared

variable {L : Type} [Fintype L]

def mixture (P : L → Sq I) (i : L → Fin g) (a : L → Finset (Fin r)) (ξ : Tape g r b) :=
  ∑ j, tone (a j) (ξ (i j)) • P j

def job (P : L → Sq I) (sm : ∀ j, Sparse (P j) 1) (comm : ∀ l j, Commute (P l) (P j))
    (i : L → Fin g) (a : L → Finset (Fin r)) (b : ℕ) :
    Shared.Request L (spect g r b) I b (mixture P i a) where
  P := P
  sparse := sm
  comm := fun l _ => Commute.sum_right _ _ _ fun j _ => (comm l j).smul_right _
  x := fun j ξ z => (liftAt (a j) (i j) ξ z).1
  y := fun j ξ z => (liftAt (a j) (i j) ξ z).2
  px := fun _ => left_phase _ _
  py := fun _ => right_phase _ _
variable {P : L → Sq I} {sm : ∀ j, Sparse (P j) 1} {comm : ∀ l j, Commute (P l) (P j)}
  {i : L → Fin g} {a : L → Finset (Fin r)}

theorem job_sign (ha : ∀ j, (a j).card ≤ q) (j : L) (ξ : Tape g r b) :
    (job P sm comm i a b).sign q j ξ = tone (a j) (ξ (i j)) := sign _ _ _ (ha j)

theorem job_lift (ha : ∀ j, (a j).card ≤ q) :
    (spect g r b).lift (mixture P i a) = (job P sm comm i a b).target q := by
  rw [←Shared.Request.realize]
  apply congrArg (spect g r b).lift
  funext ξ
  unfold Shared.Request.aggregate
  conv_lhs => unfold mixture
  apply sum_congr rfl
  intro j _
  rw [job_sign ha]
  rfl

theorem job_matrix (ha : ∀ j, (a j).card ≤ q) (j : L) :
    (job P sm comm i a b).K q j = Sites.put (i j) (stamped (a j) (mult (Fin b))) := by
  rw [Shared.Request.K,←tone_spect]
  exact congrArg (spect g r b).scalar (funext (job_sign ha j))
end RowBatch
end
end Sharp

/-! # Pricing the polynomial calls of an active involution -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type}

set_option synthInstance.maxSize 1536
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {b r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g : ℕ}
open Walsh Shared

open Clock
def letters (r b : ℕ) (j : Fin r) : Sq (Row r b) := Sites.put j (mult (Fin b))
def space (g t r b : ℕ) := 2^(g*(1+t+2*r*b))
variable {t a : ℕ}

omit [DecidableEq X] [DecidableEq I] in
theorem dimension (ha : a ≤ g) (hw : Fintype.card X ≤ 2^a)
    (ht : Fintype.card I ≤ 2^t) :
    Fintype.card (X × (Fin a → I)) * Fintype.card (Tape a r b) ≤ space g t r b := by
  unfold Tape Row Pair Two space
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hw (Nat.pow_le_pow_left ht a))).trans
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (1+t+2*r*b) ha)
end RowBatch
end
end Sharp

/-! # A simultaneous short schedule and sweep for the main rectangle -/
namespace Sharp
open Finset
noncomputable section

set_option synthInstance.maxSize 1024
variable {r : ℕ}

namespace RowBatch
open Marker Schedule
variable {g p u C : ℕ}
open Walsh Shared

open Clock
variable {B : ℕ}

def stages (C r : ℕ) := 2^(C*(r.log2+1)^2)

def alpha (B p : ℕ) := 2*B*B*p
def beta (B p u : ℕ) := 2*B*(B*p + u + 1)

def priceAt (C B g r p u : ℕ) :=
  C*(g.sqrt+1)*alpha B p + stages C r*beta B p u

def overhead (C r g : ℕ) := g + C*r*r*g
end RowBatch
end
end Sharp

/-! # Parameter interface for a single reduction in Walsh width -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable {p t b C P u : ℕ}

variable {B c r g : ℕ}
open RowBatch

structure Panel (C m : ℕ) where
  r : ℕ
  b : ℕ
  g : ℕ
  hr : 1 ≤ r
  hb : 1 ≤ b
  hg : 1 ≤ g
  volume : 2*g*(r*r)*b ≤ m
  rem : m - 2*g*(r*r)*b ≤ 2*(r*r)*b
  count : g ≤ 2^(2*r)
  fast : stages C r ≤ g.sqrt

namespace Panel
variable (R : Panel C m)

def q := (C+2)*R.r
def w := Shared.width R.q R.b
def edge := 2*R.q*R.b
def rest := m - 2*R.g*(R.r*R.r)*R.b
def dim := space R.g (C*R.r*R.r) (R.r*R.r) R.b
def bits (c : ℕ) := c*R.w + 2^(c*R.q) + overhead C R.r R.g
def sparseBits (c : ℕ) := c*R.w + 2^(c*R.q) + R.g*(1+C*R.r*R.r+2*(R.r*R.r)*R.b)
def cost (B p u : ℕ) := priceAt C B R.g R.r p u

theorem q_eq : R.q = C*R.r + 2*R.r := by rw [q,add_mul]
theorem hq : 1 ≤ R.q := by have := R.hr;rw [q_eq];omega
theorem qle : C*R.r ≤ R.q := by rw [q_eq];omega
theorem cnt : R.g*2^(C*R.r) ≤ 2^R.q := by
  rw [mul_comm,q_eq,pow_add]
  exact Nat.mul_le_mul_left _ R.count

theorem left_over : 2*R.g*(R.r*R.r)*R.b + R.rest = m := Nat.add_sub_of_le R.volume

theorem reserve_eq (c : ℕ) : Shared.reserve c R.q R.b * R.dim = 2^(R.sparseBits c) :=
  (pow_add _ _ _).symm

theorem pos_w : 1 ≤ R.w := by
  have := R.hq
  have := R.hb
  unfold w Shared.width
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem edge_eq : 2*R.q*R.edge = R.w := by
  unfold edge w Shared.width
  ring

theorem edge_le : R.edge ≤ R.w := by
  rw [←edge_eq]
  exact Nat.le_mul_of_pos_left _ (by have := R.hq;omega)

theorem rest_le : R.rest ≤ R.w := by
  apply R.rem.trans
  have u : R.r ≤ R.q := by rw [q_eq];omega
  unfold w Shared.width
  rw [pow_two]
  gcongr; omega

theorem bounded : R.g * R.w ≤ (2*(C+2)^2)*m := by
  apply le_trans _ (Nat.mul_le_mul_left _ R.volume)
  exact le_of_eq (by unfold w Shared.width q;ring)
end Panel
end
end Sharp
