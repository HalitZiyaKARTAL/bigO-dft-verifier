import Submission.Sharp.CRowSize
import Submission.Sharp.CSweepCalls
import Submission.Sharp.CStrip
import Submission.Sharp.CShort

set_option autoImplicit false

-- Sharp.CRowMix
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {b : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {g d : ℕ} {f : Flag J}
variable {W : Type} [Fintype W] [DecidableEq W]
variable {L : Type} [Fintype L]

theorem poly_index (e : X ≃ Y) {A : Sq X} {B : Sq Y} (h : Matrix.reindex e e A = B)
    (d : ℕ) (c : ℕ → ℂ) :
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

theorem hprice_index (e : X ≃ Y) {A : Sq X} {B : Sq Y} (h : Matrix.reindex e e A = B)
    {c : ℕ → ℂ} (v : CRate ζ f (poly B d c) n τ) : CRate ζ f (poly A d c) n τ := by
  rw [←poly_index e h] at v
  apply (v.reindex e.symm e.symm).of_eq
  ext
  simp [Matrix.reindex_apply]

def shuffle (W I X : Type) (g : ℕ) :
    (W × (Fin g → I × X)) ≃ (W × (Fin g → I)) × (Fin g → X) :=
  ((Equiv.refl W).prodCongr
    (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => I) (fun _ => X))).trans
    (Equiv.prodAssoc _ _ _).symm

def control (P : Fin g → Sq W) (M : L → Sq I) (j : Fin g × L) :=
  P j.1 ⊗ₖ Sites.put j.1 (M j.2)
omit [DecidableEq W] [Fintype L] in
theorem ctrl_small {P : Fin g → Sq W} {M : L → Sq I}
    (p₁ : ∀ i, Sparse (P i) 1) (p₂ : ∀ i, Sparse (M i) 1) (j : Fin g × L) :
    Sparse (control P M j) 1 := (p₁ _).kron ((p₂ _).put _)
omit [DecidableEq W] [Fintype L] in
theorem ctrl_comm {P : Fin g → Sq W} (M : L → Sq I)
    (h : ∀ i j, P i * P j = P j * P i) (hz : ∀ i, P i * P i = 0)
    (i j : Fin g × L) : Commute (control P M i) (control P M j) := by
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
theorem put_sum (i : Fin g) (A : L → Sq X) :
    Sites.put i (∑ j, A j) = ∑ j, Sites.put i (A j) := by
  ext x y
  by_cases h : Function.update x i (y i) = y <;> simp [Sites.put_apply,Matrix.sum_apply,h]
omit [Fintype W] [DecidableEq W] in
theorem expand (P : Fin g → Sq W) (M : L → Sq I) (A : L → Sq X)
    {R : Sq (I × X)} (e : R = ∑ j, M j ⊗ₖ A j) :
    Matrix.reindex (shuffle W I X g) (shuffle W I X g) (∑ i, P i ⊗ₖ Sites.put i R) =
    ∑ j : Fin g × L, control P M j ⊗ₖ Sites.put j.1 (A j.2) := by
  ext ⟨⟨a,v⟩,x⟩ ⟨⟨b,w⟩,y⟩
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Fintype.sum_prod_type]
  change (∑ i, P i ⊗ₖ Sites.put i R) (a,fun j => (v j,x j)) (b,fun j => (w j,y j)) = _
  simp only [e,put_sum,Matrix.sum_apply,Matrix.kronecker_apply,put_pair,control,mul_sum,mul_assoc]
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowExpand
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I : Type} {l : ℕ}

set_option synthInstance.maxSize 1024

variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g u : ℕ}
open Sharp.Abel.Switch
variable [AddCommGroup X] (T : Tone X)

def cut (I X : Type) (r : ℕ) : I × Row r X ≃ (I × Bits r) × Plane r X :=
  shuffle I Bool (X × X) r

abbrev Term (a : Fin l → Finset (Fin r)) := Σ j, Assignment (a j)

def tagged (a : Fin l → Finset (Fin r)) (M : Fin l → Sq I) (s : Term a) :=
  M s.1 ⊗ₖ label s.2
omit [Fintype I] [DecidableEq I] in
theorem cut_Row (a : Fin l → Finset (Fin r)) (M : Fin l → Sq I) :
    Matrix.reindex (cut I X r) (cut I X r) (∑ j, M j ⊗ₖ stamped (a j) (W T)) =
      ∑ s : Term a, tagged a M s ⊗ₖ payload T s.2 := by
  ext ⟨⟨i,u⟩,x⟩ ⟨⟨k,v⟩,y⟩
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Fintype.sum_sigma]
  change (∑ j, M j ⊗ₖ stamped (a j) (W T)) (i,pairAt u x) (k,pairAt v y) = _
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,expand_bits,tagged,mul_sum,mul_assoc]
omit [AddCommGroup X] in
theorem cut_sites (e : X ≃ Y) (i : Fin g) (A : Sq X) (x y : Fin g → Y) :
    Sites.put i A (fun j => e.symm (x j)) (fun j => e.symm (y j)) =
      Sites.put i (Matrix.reindex e e A) x y := by
  rw [←tensor_point,←tensor_point,tensor_apply,tensor_apply]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j=i
  · simp [h,Matrix.reindex_apply]
  · simp [h,Matrix.one_apply]
variable {U : Type} [Fintype U] [DecidableEq U]

def cutAll (W X Y : Type) (g : ℕ) (e : X ≃ Y) : W × (Fin g → X) ≃ W × (Fin g → Y) :=
  (Equiv.refl W).prodCongr ((Equiv.refl _).arrowCongr e)
omit [AddCommGroup X] in
omit [Fintype U] [DecidableEq U] in
theorem cut_pert (e : X ≃ Y) (P : Fin g → Sq U) (A : Sq X) :
    Matrix.reindex (cutAll U _ _ g e) (cutAll U _ _ g e) (∑ i, P i ⊗ₖ Sites.put i A) =
      ∑ i, P i ⊗ₖ Sites.put i (Matrix.reindex e e A) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.kronecker_apply]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z => P j a b*z) (cut_sites e j A x y)

theorem term_card {h : ℕ} (a : Fin l → Finset (Fin r)) (size : ∀ i, (a i).card ≤ h)
    (hl : l ≤ 2^h) : Fintype.card (Term a) ≤ 2^(2*h) := by
  rw [Fintype.card_sigma,two_mul,pow_add]
  apply (sum_le_sum (g:=fun _ => 2^h) (fun j _ => ?_)).trans
  · simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hl
  · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (size _)
omit [DecidableEq I] in
theorem tagged_thin (a : Fin l → Finset (Fin r)) {M : Fin l → Sq I}
    (h : ∀ j, Sparse (M j) 1) (s : Term a) :
    Sparse (tagged a M s) 1 := (h _).kron (label_thin _)
omit [Fintype I] [DecidableEq I] in
theorem tagged_bd (a : Fin l → Finset (Fin r)) {M : Fin l → Sq I}
    (h : ∀ j, CBound ζ (M j) 1) (s : Term a) :
    CBound ζ (tagged a M s) 1 := (h _).kron (label_cap _)
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowJob
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I J : Type} {l : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ ρ ξ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p d u : ℕ} {f : Flag J}
open Sharp.Abel.Switch
variable [AddCommGroup X] (T : Tone X)
variable {L : Type} [Fintype L]

def mixture (P : L → Sq I) (i : L → Fin g) (a : L → Finset (Fin r))
    (s : ∀ j, Assignment (a j)) (ξ : Tape g r X) :=
  ∑ j, tone T (s j) (ξ (i j)) • P j

def job (P : L → Sq I) (sm : ∀ j, Sparse (P j) 1) (comm : ∀ l j, Commute (P l) (P j))
    (i : L → Fin g) (a : L → Finset (Fin r)) (s : ∀ j, Assignment (a j)) (q : ℕ) :
    Shared.Request L (spect T g r) I T q (mixture T P i a s) where
  P := P
  sparse := sm
  comm := fun l _ => Commute.sum_right _ _ _ fun j _ => (comm l j).smul_right _
  x := fun j z => fieldX (s j) (i j) z
  y := fun j z => fieldY (a j) (i j) z
  px := fun _ _ => fieldX_ok T _ _ _
  py := fun _ _ => fieldY_ok T _ _ _
variable {T} {P : L → Sq I} {sm : ∀ j, Sparse (P j) 1} {comm : ∀ l j, Commute (P l) (P j)}
  {i : L → Fin g} {a : L → Finset (Fin r)} {s : ∀ j, Assignment (a j)}

theorem job_lift (ha : ∀ j, (a j).card ≤ q) :
    (spect T g r).lift (mixture T P i a s) = (job T P sm comm i a s q).target := by
  apply ((spect T g r).lift_sum (fun j ξ => tone T (s j) (ξ (i j)) • P j)).trans
  refine sum_congr rfl fun j _ => ?_
  rw [Spectrum.lift_scaled (spect T g r) (P j) (fun ξ => tone T (s j) (ξ (i j)))]
  exact congrArg (fun v => P j ⊗ₖ (spect T g r).scalar v)
    (funext fun ξ => (sign_eq T (s j) (i j) ξ (ha j)).symm)

theorem job_matrix (ha : ∀ j, (a j).card ≤ q) :
    (job T P sm comm i a s q).target =
      ∑ j, P j ⊗ₖ Sites.put (i j) (payload T (s j)) := by
  refine sum_congr rfl fun j _ => ?_
  rw [←tone_spect]
  exact congrArg (fun v => P j ⊗ₖ (spect T g r).scalar v)
    (funext fun ξ => sign_eq T (s j) (i j) ξ (ha j))
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
  {N : ℕ}
set_option synthInstance.maxSize 4096

theorem job_cost [Nonempty I] (eng : Engine ζ f G q N p u σ τ)
    (P : L → Sq I) (sm : ∀ j, Sparse (P j) 1) (light : ∀ j, CBound ζ (P j) 1)
    (comm : ∀ l j, Commute (P l) (P j)) (i : L → Fin g) (a : L → Finset (Fin r))
    (s : ∀ j, Assignment (a j)) (ha : ∀ j, (a j).card ≤ q)
    (dim : Fintype.card I * Fintype.card (Tape g r (GroupAt D q 0)) ≤ N)
    (cnt : Fintype.card L ≤ 2^q)
    (hU : CBound ζ (spect (G.power (Fin (count q 0))) g r).U σ)
    (hV : CBound ζ (spect (G.power (Fin (count q 0))) g r).V σ)
    (d : ℕ) (w : ℕ → ℂ) (hc : ∀ j ≤ d, CWeak ζ ρ (w j)) :
    CRate ζ f (poly (∑ j, P j ⊗ₖ Sites.put (i j)
      (payload (G.power (Fin (count q 0))) (s j))) d w) (d*p+u) (polyH τ ρ d) := by
  let T := G.power (Fin (count q 0))
  have z := eng I _ L (spect T g r) _ (job T P sm comm i a s q)
    dim cnt light hU hV (job_lift (s:=s) ha) d w ρ hc
  rw [job_matrix ha] at z
  exact z
end RowBatch
end
end Sharp.Abel

-- Sharp.CSweepBoolean
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low)

open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
variable {n h j : ℕ}

def below (n h : ℕ) : Sq (Low n h) := Matrix.of fun p q => if q.val ⊆ p.val then 1 else 0
def inverseBelow (n h : ℕ) : Sq (Low n h) := Matrix.of fun p q =>
  if q.val ⊆ p.val then (-1:ℂ)^(p.val \ q.val).card else 0
def signs (n h : ℕ) : Sq (Low n h) := Matrix.diagonal fun p => (-1:ℂ)^p.val.card

theorem below_series (n h : ℕ) :
    below n h = poly (up n h) h (fun j => (j.factorial:ℂ)⁻¹) := by
  ext p q
  rw [below,Matrix.of_apply,poly_entry]
  have lt : p.val.card-q.val.card ≤ h := le_trans (Nat.sub_le _ _) p.property
  simp only [lt,and_true]
  split
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  · rfl

theorem inverse_series (n h : ℕ) :
    inverseBelow n h = poly (up n h) h (fun j => (-1:ℂ)^j * (j.factorial:ℂ)⁻¹) := by
  ext p q
  rw [inverseBelow,Matrix.of_apply,poly_entry]
  have lt : p.val.card-q.val.card ≤ h := le_trans (Nat.sub_le _ _) p.property
  by_cases e : q.val ⊆ p.val
  · rw [ite_eq_left e,ite_eq_left ⟨e,lt⟩,card_sdiff_of_subset e,mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),mul_one]
  · rw [ite_eq_right e,ite_eq_right (fun z => e z.1)]

theorem low_sum (f : Sharp.Schedule.Sweep.Cube n → ℂ) (zero : ∀ p, h < p.card → f p = 0) :
    (∑ p : Low n h, f p.val) = ∑ p : Sharp.Schedule.Sweep.Cube n, f p := by
  let a := (univ : Finset (Sharp.Schedule.Sweep.Cube n)).filter (fun p => p.card ≤ h)
  have e : ∑ p ∈ a, f p = ∑ p : Low n h, f p.val :=
    sum_subtype a (fun i => by simp [a]) f
  rw [← e]
  refine sum_subset (filter_subset _ _) ?_
  intro p _ no
  exact zero p (by simpa [a] using no)

theorem alternating (p : Sharp.Schedule.Sweep.Cube n) :
    ∑ t ∈ p.powerset, (-1:ℂ)^t.card = if p.card = 0 then 1 else 0 := by
  have h := congrArg (fun x : ℚ => (x:ℂ)) (Sharp.Schedule.Sweep.alternating p)
  simpa [apply_ite (fun x : ℚ => (x:ℂ))] using h

theorem interval_sum {X : Type} [DecidableEq X] [Fintype X] {x y : Finset X} (sub : y ⊆ x) (f : Finset X → ℂ) :
    (∑ z : Finset X with y ⊆ z ∧ z ⊆ x, f (z \ y)) =
      ∑ u ∈ (x \ y).powerset, f u := by
  refine sum_bij' (fun z _ => z \ y) (fun u _ => y ∪ u) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hz).2.2 Subset.rfl)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left,
      union_subset sub ((mem_powerset.mp hu).trans sdiff_subset)⟩
  · exact fun z hz => union_sdiff_of_subset (mem_filter.mp hz).2.1
  · intro u hu
    have d := (subset_sdiff.mp (mem_powerset.mp hu)).2
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun r => disjoint_left.mp d h r⟩⟩

theorem invert_below (n h : ℕ) : below n h * inverseBelow n h = 1 := by
  ext p q
  rw [Matrix.mul_apply,Matrix.one_apply]
  let f : Sharp.Schedule.Sweep.Cube n → ℂ := fun z =>
    if q.val ⊆ z ∧ z ⊆ p.val then (-1:ℂ)^(z \ q.val).card else 0
  have e : ∀ z : Low n h, below n h p z * inverseBelow n h z q = f z.val := by
    intro z
    simp only [below,inverseBelow,Matrix.of_apply,f]
    split_ifs <;> first | rfl | simp_all
  have zero (z : Sharp.Schedule.Sweep.Cube n) (lt : h < z.card) : f z = 0 :=
    ite_eq_right fun a => lt.not_ge ((card_le_card a.2).trans p.property)
  simp_rw [e]
  rw [low_sum f zero]
  by_cases s : q.val ⊆ p.val
  · unfold f
    rw [← sum_filter,interval_sum s (fun u => (-1:ℂ)^u.card),alternating]
    have iff : (p.val \ q.val).card = 0 ↔ p=q :=
      ⟨fun h => Subtype.ext (Subset.antisymm
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) s),by rintro rfl; simp⟩
    simp only [iff]
  · rw [ite_eq_right (by rintro rfl; exact s Subset.rfl)]
    exact sum_eq_zero fun z _ => ite_eq_right (fun u => s (u.1.trans u.2))

theorem complement_row (p r : Low n h) (ok : p.valᶜ.card ≤ h) :
    (below n h * signs n h * (below n h)ᵀ) p r = below n h ⟨p.valᶜ,ok⟩ r := by
  let f : Sharp.Schedule.Sweep.Cube n → ℂ := fun z => if z ⊆ p.val ∩ r.val then (-1:ℂ)^z.card else 0
  have e (z : Low n h) : (below n h * signs n h) p z * (below n h)ᵀ z r = f z.val := by
    rw [signs,Matrix.mul_diagonal,Matrix.transpose_apply]
    simp only [below,Matrix.of_apply,f,subset_inter_iff]
    split_ifs <;> first | rfl | simp_all
  have zero (z : Sharp.Schedule.Sweep.Cube n) (lt : h < z.card) : f z = 0 :=
    ite_eq_right fun a => lt.not_ge
      ((card_le_card (a.trans inter_subset_left)).trans p.property)
  have fp : (univ.filter fun z => z ⊆ p.val ∩ r.val) = (p.val ∩ r.val).powerset := by
    ext z
    simp
  rw [Matrix.mul_apply]
  simp_rw [e]
  rw [low_sum f zero]
  unfold f
  rw [← sum_filter,fp,alternating,below,Matrix.of_apply]
  have iff : (p.val ∩ r.val).card = 0 ↔ r.val ⊆ p.valᶜ := by
    rw [card_eq_zero,← disjoint_iff_inter_eq_empty]
    constructor
    · exact fun a _ b => mem_compl.mpr (fun c => disjoint_left.mp a c b)
    · exact fun a => disjoint_left.mpr (fun _ b c => (mem_compl.mp (a c)) b)
  simp only [iff]

theorem middle (p q : Low n h) (ok : p.valᶜ.card ≤ h) :
    (below n h * signs n h * (below n h)ᵀ * inverseBelow n h) p q =
      if p.valᶜ = q.val then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [complement_row p _ ok]
  rw [← Matrix.mul_apply,invert_below,Matrix.one_apply]
  simp [Subtype.ext_iff]
end
end Sharp.Abel.Schedule.Sweep

-- Sharp.CSweepBand
namespace Sharp.Abel.Schedule.Sweep
open Finset
open Sharp.Schedule.Sweep (Low Core top width_pos volume volume_bound central_bound)
variable {ζ : ℂ}
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
variable {n h k j w : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Sq X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def coreIn (p : Core n × X) : Low n (top n) × X := (⟨p.1.val,p.1.property.1⟩,p.2)
def coreOut (p : Core n × X) : Low n (top n) × X := (⟨p.1.valᶜ,p.1.property.2⟩,p.2)
omit [Fintype X] [DecidableEq X] in
theorem coreIn_inj : Function.Injective (coreIn (n:=n) (X:=X)) := by
  intro p q e
  exact Prod.ext (Subtype.ext (congrArg (fun z : Low n (top n) × X => z.1.val) e))
    (congrArg (fun z : Low n (top n) × X => z.2) e)

def sweep (V : Fin n → Sq X) (h : ℕ) := twist V (below n h) * twist V (signs n h) *
  twist V (below n h)ᵀ * twist V (inverseBelow n h)
include sq comm in
theorem central_product :
    (sweep V (top n)).submatrix coreOut coreIn =
      (1 : Sq (Core n)) ⊗ₖ word V (List.finRange n) := by
  rw [sweep,← twist_mul sq comm,← twist_mul sq comm,← twist_mul sq comm]
  ext ⟨p,x⟩ ⟨q,y⟩
  let r : Low n (top n) := ⟨p.valᶜ,p.property.2⟩
  let t : Low n (top n) := ⟨q.val,q.property.1⟩
  have e : r.valᶜ = p.val := compl_compl _
  have lt : r.valᶜ.card ≤ top n := e.symm ▸ p.property.1
  change twist V _ (r,x) (t,y) = _
  rw [twist,Matrix.of_apply,middle r t lt,e,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases h : p=q
  · subst q
    have z : tag V r.val * tag V t.val = word V (List.finRange n) := by
      simpa [r,t] using tag_compl comm p.valᶜ
    simp [z,t]
  have ne : p.val ≠ t.val := fun u => h (Subtype.ext u)
  simp [ne,h]
include sq comm in
theorem sign_eq (h : ℕ) :
    twist V (signs n h) = Matrix.diagonal fun p => (-1:ℂ)^p.1.val.card := by
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases e : p=q
  · subst q
    simp [twist,signs,tag_square sq comm,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
  · simp [twist,signs,e,Matrix.diagonal_apply]
variable {τ : ℕ}

def sweepH (n τ : ℕ) := 3*((top n+1)*(2*τ))

def CBand (ζ : ℂ) (B : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin n → Sq X),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (f : Flag I) (p τ : ℕ),
    CCalls ζ f V (B*(n.sqrt+1)) p τ →
    CRate ζ f ((1 : Sq (Finset (Fin n))) ⊗ₖ word V (List.finRange n)) (B*(p+1)) (sweepH n τ)

theorem hsign (j : ℕ) : CWeak ζ 0 ((-1:ℂ)^j) :=
  (CWeak.one (t:=0)).neg.pow j |>.mono (by simp)

theorem hfac (j : ℕ) (e : j ≤ top n) : CWeak ζ (top n).factorial ((j.factorial:ℂ)⁻¹) :=
  (CWeak.inv_nat Nat.lt_two_pow_self.le).mono (Nat.factorial_le e)
variable {I : Type} [Fintype I] [DecidableEq I] {f : Flag I} {p d : ℕ}

include sq comm in
theorem hsweep_price (supply : CCalls ζ f V d p τ) (le : Sharp.Schedule.Sweep.width n ≤ d) :
    CFlagged ζ f (sweep V (top n))
      (Fintype.card I * (2^n*Fintype.card X) * (24*(p+1))) (sweepH n τ) := by
  let cost := Fintype.card I * (volume n (Sharp.Schedule.Sweep.width n) (top n) * Fintype.card X) * (2*p+1)
  have z : CFlagged ζ f (twist V (below n (top n))) cost ((top n+1)*(2*τ)) := by
    rw [below_series]
    exact hsweep_cost sq comm supply (width_pos n) le true _ _ hfac
  have t : CFlagged ζ f (twist V (below n (top n))ᵀ) cost ((top n+1)*(2*τ)) := by
    rw [below_series,← transpose_poly]
    exact hsweep_cost sq comm supply (width_pos n) le false _ _ hfac
  have r : CFlagged ζ f (twist V (inverseBelow n (top n))) cost ((top n+1)*(2*τ)) := by
    rw [inverse_series]
    exact hsweep_cost sq comm supply (width_pos n) le true _ _ (fun j e =>
      ((hsign (ζ:=ζ) j).mul (hfac j e)).mono (by omega))
  have g : CFlagged ζ f (twist V (signs n (top n))) 0 0 := by
    rw [sign_eq sq comm]
    exact CFlagged.diagonal _ (fun p => hsign _)
  apply ((((z.mul g).mul t).mul r).grow (by unfold sweepH; omega)).mono
  have a := Nat.mul_le_mul_left (Fintype.card I * Fintype.card X * (2*p+1)) (volume_bound n)
  have b := Nat.zero_le (Fintype.card I * 2^n * Fintype.card X)
  unfold cost
  linarith only [a,b]
omit [DecidableEq X] in
theorem hfill {A : Sq X} (h : CFlagged ζ f ((1 : Sq (Core n)) ⊗ₖ A) k τ) :
    CFlagged ζ f ((1 : Sq (Sharp.Schedule.Sweep.Cube n)) ⊗ₖ A) (2*k) τ := by
  obtain ⟨e⟩ : Nonempty (Sharp.Schedule.Sweep.Cube n ↪ (Fin 2 × Core n)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Sharp.Schedule.Sweep.Cube,Fintype.card_finset,Fintype.card_prod] using central_bound n
  let w := fun a : Sharp.Schedule.Sweep.Cube n × X => ((e a.1).1,(e a.1).2,a.2)
  have inj : Function.Injective w := by
    intro a b h
    simp [w] at h
    exact Prod.ext (e.injective (Prod.ext h.1 h.2.1)) h.2.2
  have g := (h.copies (Fin 2)).submatrix w w inj
  rw [Fintype.card_fin] at g
  apply g.of_eq
  ext ⟨p,x⟩ ⟨q,y⟩
  by_cases eq : p=q
  · subst q
    simp [w]
  have e' : (e p).1 ≠ (e q).1 ∨ (e p).2 ≠ (e q).2 := by
    by_contra! bad
    exact eq (e.injective (Prod.ext bad.1 bad.2))
  rcases e' with ne|ne <;> simp [w,Matrix.one_apply,ne,eq]

theorem hband : ∃ B, 1 ≤ B ∧ ∀ ζ : ℂ, CBand ζ B := by
  refine ⟨48,by decide,?_⟩
  intro ζ n hn X fx dx V sq comm I fi di f p τ supply
  have s := hsweep_price sq comm supply (show Sharp.Schedule.Sweep.width n ≤ 48*(n.sqrt+1) by unfold Sharp.Schedule.Sweep.width; omega)
  have r := s.submatrix coreOut coreIn coreIn_inj
  rw [central_product sq comm] at r
  apply (hfill r).rate
  simp only [Fintype.card_prod,Sharp.Schedule.Sweep.Cube,Fintype.card_finset,Fintype.card_fin]
  exact le_of_eq (by ring)
end
end Sharp.Abel.Schedule.Sweep

-- Sharp.CRowJoint
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 7000
open scoped Kronecker
variable {I J : Type} {n m l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {q b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {g p d u : ℕ} {f : Flag J}
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {c A : ℕ}

open Sharp.Abel.Schedule.Sweep
open Sharp.Schedule.Sweep (top)
variable {a h t k : ℕ}
set_option synthInstance.maxSize 4096

abbrev mainTone (G : Tone D) (q : ℕ) := G.power (Fin (count q 0))
def letters (G : Tone D) (r q : ℕ) (i : Fin r) :=
  Sites.put i (Switch.W (mainTone G q))

theorem joint (eng : Engine ζ f G q (2^window g t r b) p u σ τ)
    (ca : Fintype.card (GroupAt D q 0) ≤ 2^b)
    (c : CBound ζ (mainTone G q).matrix m) (big : sizeH g t r b m ≤ σ)
    (ha : a ≤ g) (ht : Fintype.card I ≤ 2^t) (hq : h ≤ q) (cnt : g*2^(2*h) ≤ 2^q)
    (R : Sq (I × Row r (GroupAt D q 0)))
    (ex : ∃ (l : ℕ) (M : Fin l → Sq I) (w : Fin l → List (Fin r)),
      l ≤ 2^h ∧ (∀ j, Sparse (M j) 1) ∧ (∀ j, CBound ζ (M j) 1) ∧ (∀ j, (w j).length ≤ h) ∧
      R = ∑ j, M j ⊗ₖ word (letters G r q) (w j)) :
    CCalls ζ f (fun i : Fin a => Sites.put i R) k (k*p+u) (polyH τ (top a).factorial k) := by
  intro U fu du bound P sm bp cm zero d hd co hc
  apply CRate.grow (CRate.mono (n:=d*p+u) _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _))
    (polyH.mono le_rfl le_rfl hd)
  obtain ⟨l,M,w,cap,sparse,bm,words,e⟩ := ex
  let T := mainTone G q
  choose A size eq using fun j => support (Switch.square T) (w j)
  have e' : R = ∑ j, M j ⊗ₖ stamped (A j) (Switch.W T) := by
    apply e.trans
    apply sum_congr rfl
    intro j _
    exact congrArg (fun U => M j ⊗ₖ U) (eq j)
  have hA (j : Fin l) := (size j).trans (words j)
  let V := I × Bits r
  let E := cut I (GroupAt D q 0) r
  have z := (congrArg (Matrix.reindex E E) e').trans (cut_Row T A M)
  apply hprice_index _ (cut_pert E P R)
  apply hprice_index _ (expand P (tagged A M) (fun j => payload T j.2) z)
  cases isEmpty_or_nonempty (U × (Fin a → V)) with
  | inl emp =>
    exact (CRate.cheap _ (by intro x; exact isEmptyElim x.1)
      (by intro x; exact isEmptyElim x.1)).mono (Nat.zero_le _)

  | inr ne =>
    have v := bounds_uv T ha ca c big
    refine job_cost eng (control P (tagged A M)) (ctrl_small sm (tagged_thin A sparse))
      (fun j => ((bp _).kron ((tagged_bd A bm _).put _)).grow (by omega))
      (ctrl_comm _ cm zero) Prod.fst (fun j => A j.2.1) (fun j => j.2.2)
      (fun j => (hA _).trans hq) (dimension ha bound ht ca) ?_ v.1 v.2 d co hc
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul ha (term_card A hA cap)).trans cnt
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowArray
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I J : Type} {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p u C : ℕ} {f : Flag J}
open Sharp.Abel.Shared
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}

open Sharp.Abel.Schedule.Sweep
open Sharp.Schedule.Sweep (top)
variable {a h t k : ℕ}
set_option synthInstance.maxSize 4096
variable {B z : ℕ}

def stages (C r : ℕ) := 2^(C*(r.log2+1)^2)
def alpha (B p : ℕ) := 2*B*B*p
def beta (B p u : ℕ) := 2*B*(B*p + u + 1)
def priceAt (C B g r p u : ℕ) :=
  C*(g.sqrt+1)*alpha B p + stages C r*beta B p u

def ShortAt (ζ : ℂ) (C : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin (r*r) → Sq X),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : List (Step I X)),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(C*r*r) ∧
      s.length ≤ stages C r ∧ mass s ≤ C * Real.sqrt (Fintype.card I) ∧
      (∀ z ∈ s, z.ValidBounded ζ V (C*r)) ∧
      (s.map Step.eval).prod = (1 : Sq I) ⊗ₖ word V (List.finRange (r*r))

theorem schedules : ∃ C, 1 ≤ C ∧ ∀ ζ, ShortAt ζ C := Schedule.complexShort

def caseH (B g τ : ℕ) := sweepH g (polyH τ (top g).factorial (B*(g.sqrt+1)))

theorem caseH.le {a g : ℕ} (ag : a ≤ g) (B τ : ℕ) : caseH B a τ ≤ caseH B g τ := by
  have e := Nat.sqrt_le_sqrt ag
  have z : top a ≤ top g := by unfold top Sharp.Schedule.Sweep.width; omega
  unfold caseH sweepH
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (Nat.succ_le_succ z)
  exact Nat.mul_le_mul_left _ (polyH.mono le_rfl (Nat.factorial_le z)
    (Nat.mul_le_mul_left B (Nat.succ_le_succ e)))

theorem cases_of (sw : CBand ζ B) (eng : Engine ζ f G q (2^window g t r b) p u σ τ)
    (ca : Fintype.card (GroupAt D q 0) ≤ 2^b)
    (cap : CBound ζ (mainTone G q).matrix m) (big : sizeH g t r b m ≤ σ)
    (ht : Fintype.card I ≤ 2^t) (hq : h ≤ q) (cnt : g*2^(2*h) ≤ 2^q)
    {s : Step I (Row r (GroupAt D q 0))} (val : s.ValidBounded ζ (letters G r q) h) :
    CCases ζ (f.prod (Flag.flat (Finset (Fin g)))) s g (alpha B p) (beta B p u) (caseH B g τ) := by
  intro a ha ag
  have card : Fintype.card s.active ≤ 2^t := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans ht
  have v := sw a ha _ (fun i => Sites.put i s.R) (square val.2.2.1) (commute s.R)
    J f _ _ (joint (k:=B*(a.sqrt+1)) eng ca cap big ag card hq cnt s.R val.2.2.2)
  rw [all_sites] at v
  have vm := v.grow (caseH.le ag B τ)
  apply (vm.pad (J:=Finset (Fin g)) (by simp) (by
    simp only [Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) ag)).fold.mono
  exact le_of_eq (by unfold alpha beta;ring)
end RowBatch
end
end Sharp.Abel
