import Submission.Sharp.CRatePad
import Submission.Sharp.HSharpWalsh
import Submission.Sharp.CRational
import Submission.Sharp.CTone
import Submission.Sharp.FourierLeaf
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit false

-- Sharp.CRateExtra
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

variable {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}

namespace CRate
variable {A : Sq X} {B : Sq Y}

omit [DecidableEq X] in
theorem left (h : CRate ζ f A n τ) (g : Flag J) : CRate ζ (f.prod g) A n τ :=
  (h.proof.left g).rate (by rw [Fintype.card_prod];exact le_of_eq (by ring))
omit [DecidableEq X] in
theorem right (g : Flag J) (h : CRate ζ f A n τ) : CRate ζ (g.prod f) A n τ :=
  (h.proof.right g).rate (by rw [Fintype.card_prod];exact le_of_eq (by ring))

theorem kron (ha : CRate ζ f A m τ) (hb : CRate ζ f B n σ) : CRate ζ f (A ⊗ₖ B) (m+n) (τ+σ) := by
  apply ((ha.copyRight Y).mul (hb.copies X)).of_eq
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]
end CRate
end
end
end Sharp.Abel

-- Sharp.CTilt
namespace Sharp
open Finset
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6900
variable {I : Type} [Fintype I] [DecidableEq I] {t e : ℕ}

namespace Cluster.Slots
theorem tilt_unit (b : Bool) (h : ∀ m : ℕ,
    HCircuit (walsh m) (2^m * m.sqrt * t) (tower e (m+2))) :
    HRate (Flag.flat Unit) (tensor fun _ : I => tilt b) (3*(Fintype.card I).sqrt*t)
      (3*tower e (Fintype.card I+2)+32*Fintype.card I) := by
  let r := Fintype.card I
  have w : HRate (Flag.flat Unit) (Walsh.H I) (r.sqrt*t) (tower e (r+2)) := by
    let u := (Fintype.equivFin I).symm
    rw [← Walsh.relabel u, Walsh.mask_reindex]
    refine HRate.reindex (HRate.reindex (HRate.asUnit.mpr ?_) _ _) _ _
    rw [Fintype.card_finset,Fintype.card_fin,← mul_assoc]
    exact h _
  have v (u : ZMod 2 → ℚ) (w : ∀ x, Weak 8 (u x)) : HRate (Flag.flat Unit) (tensor fun _ : I => Matrix.diagonal u) 0 (Fintype.card I*8) := by
    rw [tensor_diagonal]
    apply HRate.diagonal
    intro x
    have g := Weak.prod (univ : Finset (I)) (v:=fun i => u (x i)) (fun i _ => w _)
    simpa using g
  have e8 : Weak 4 8 := by unfold Weak Ram.bounded; decide
  have e6 : Weak 4 6 := by unfold Weak Ram.bounded; decide
  have e10 : Weak 4 10 := by unfold Weak Ram.bounded; decide
  have oo (x : ZMod 2) : Weak 8 (outer b x) := by
    unfold outer; split_ifs
    · exact (Weak.one (t:=4)).div e8
    · exact (Weak.one (t:=4)).div e10
    · exact (Weak.one (t:=4)).neg.div e10
  have ii (x : ZMod 2) : Weak 8 (inner b x) := by
    unfold inner; split_ifs
    · exact Weak.one
    · exact e10.neg.div e6
    · exact e10.div e6
  have ll (x : ZMod 2) : Weak 8 (left x) := by
    unfold left; split_ifs <;> unfold Weak Ram.bounded <;> decide
  have rr (x : ZMod 2) : Weak 8 (right x) := by
    unfold right; split_ifs <;> unfold Weak Ram.bounded <;> decide
  have a := ((((((v (outer b) oo).mul w).mul (v left ll)).mul w).mul (v right rr)).mul w).mul (v (inner b) ii)
  simp only [Walsh.H,tensor_mul,← tilt_factor] at a
  unfold r at a
  convert a using 1 <;> ring
end Cluster.Slots

namespace Abel
open Cluster.Slots
variable {ζ : ℂ}

abbrev Plain (ζ : ℂ) {X : Type} [Fintype X] (A : Sq X) (p τ : ℕ) :=
  CRate ζ (Flag.flat Unit) A p τ

def TiltLaw (t e : ℕ) :=
  ∀ (ζ : ℂ) (I : Type) [Fintype I] [DecidableEq I],
    Plain ζ (tensor fun _ : I => cx (tilt true)) (t*(Fintype.card I).sqrt)
      (tower e (Fintype.card I+2))

theorem tilt_law : ∃ t e, 1 ≤ t ∧ TiltLaw t e := by
  obtain ⟨t,e,ht,h⟩ := hsquare_root
  refine ⟨3*t,e+38,by omega,?_⟩
  intro ζ I fi di
  have u := rate_rat (ζ:=ζ) (tilt_unit (I:=I) true h)
  rw [cf_flat] at u
  apply ((u.of_eq ?_).mono (le_of_eq (by ring))).grow
  · exact tower.elevate (tower.add' (tower.mul' (tower.const 3 _) le_rfl)
      (tower.mul' (tower.const 32 _) (tower.dim _))) (by omega)
  · ext
    simp
end Abel
end
end Sharp

-- Sharp.CPairRates
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {t e d h : ℕ}

variable [Fintype J] [DecidableEq J] {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}
  {A : Sq X} {B : Sq Y}

omit [DecidableEq X] in
theorem CRate.pad2 (h : CRate ζ (Flag.flat I) A n τ) (pi : 0 < Fintype.card I)
    (le : Fintype.card I ≤ 2*Fintype.card J) : CRate ζ (Flag.flat J) A (4*n) τ := by
  have g : Fintype.card I ≤ Fintype.card (Bool × J) := by simpa using le
  have u := CRate.flat_iff.mp (h.pad_flat pi g)
  let e : J ↪ Bool × J := ⟨fun j => (false,j),fun _ _ t => (Prod.mk.inj t).2⟩
  rw [show 4*n = 2*(2*n) by ring]
  exact CRate.flat_iff.mpr (u.trim e (by simp))

theorem CRate.both (p : CRate ζ (Flag.flat Y) A n τ) (q : CRate ζ (Flag.flat X) B m σ) :
    Plain ζ (A ⊗ₖ B) (n+m) (τ+σ) := by
  have u : Plain ζ (A ⊗ₖ (1:Sq Y)) n τ := by
    let e := Equiv.prodComm Y X
    apply ((CRate.flat_iff.mp p).reindex e e).of_eq
    ext;exact mul_comm _ _
  apply (u.mul (CRate.flat_iff.mp q)).of_eq
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]
omit [DecidableEq X] in
theorem CRate.split (h : CRate ζ f (tensor (fun _ : I => A) ⊗ₖ tensor (fun _ : J => A)) n τ)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ I ⊕ J) :
    CRate ζ f (tensor (fun _ : L => A)) n τ := by
  let d := (e.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow I J X)
  apply (h.reindex d.symm d.symm).of_eq
  ext x y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
    tensor_apply]
  rw [← Equiv.prod_comp e.symm (fun i => A (x i) (y i)),Fintype.prod_sum_type]
  rfl
omit [DecidableEq X] in
theorem pad_bits (hx : 2 ≤ Fintype.card X) (u : Fintype.card I ≤ Fintype.card J + 1) :
    Fintype.card (I → ZMod 2) ≤ 2*Fintype.card (J → X) := by
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) u).trans
  rw [pow_succ',mul_comm 2]
  exact by rw [mul_comm];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
end
end Sharp.Abel

-- Sharp.CCyclicTone
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X I : Type}

set_option synthInstance.maxSize 1024

open OAI.PowerSaving (knot)
open OAI.PowerSaving.Spectral (root_primitive power_mod)
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {t e d h R : ℕ}

namespace Product

def Rooted {D : Type} [Fintype D] [DecidableEq D] [AddCommGroup D] (T : Tone D) (R : ℕ) :=
    ∀ x y, T.χ x y ^ R = 1

theorem bounded_root (h : 0 < R) {z : ℂ} (u : z^R=1) : CWeak (knot R) R z := by
  let : NeZero R := ⟨h.ne'⟩
  have p : IsPrimitiveRoot (knot R) R :=
    ⟨(root_primitive _ h _).mpr dvd_rfl,fun i t => (root_primitive _ h i).mp t⟩
  obtain ⟨i,v,rfl⟩ := p.eq_pow_of_pow_eq_one u
  exact (CWeak.root.pow i).mono (by omega)
variable [AddCommGroup X] {T : Tone X}

theorem Rooted.valid (u : Rooted T R) (h : 0 < R) : T.Valid (knot R) R :=
  ⟨u,fun x y => bounded_root h (u x y)⟩

theorem Rooted.power (u : Rooted T R) (I : Type) [Fintype I] [DecidableEq I] :
    Rooted (T.power I) R := by
  intro x y
  rw [Tone.power_χ,←prod_pow]
  exact prod_eq_one fun _ _ => u _ _
section
variable (d : ℕ) [NeZero d]

def entry (x y : ZMod d) : ℂ := knot d ^ (x.val * y.val)

theorem entry_add (x y z : ZMod d) : entry d (x+y) z = entry d x z * entry d y z := by
  have p : (knot d:ℂ)^d=1 := (root_primitive _ (NeZero.pos d) _).mpr dvd_rfl
  simp only [entry,ZMod.val_add,pow_mul,power_mod p,pow_add,mul_pow]

theorem entry_sum (x : ZMod d) :
    (∑ y, entry d x y) = if x = 0 then (Fintype.card (ZMod d):ℂ) else 0 := by
  by_cases h : x=0
  · simp [h,entry]
  rw [ite_eq_right h]
  have hp := NeZero.pos d
  have hn : x.val ≠ 0 := mt (ZMod.val_eq_zero _).mp h
  let : Fact (1 < d) := ⟨by have := x.val_lt;omega⟩
  have ne : entry d 1 x ≠ 1 := by
    simp only [entry,ZMod.val_one,one_mul]
    intro p
    exact Nat.not_le_of_lt x.val_lt (Nat.le_of_dvd (by omega) ((root_primitive _ hp _).mp p))
  have e : (∑ y, entry d x y) = (∑ y, entry d x y) * entry d 1 x := by
    rw [sum_mul,← Equiv.sum_comp (Equiv.addRight (1:ZMod d)) (fun y => entry d x y)]
    refine sum_congr rfl fun y _ => ?_
    have swap (i j : ZMod d) : entry d i j = entry d j i := by rw [entry,entry,mul_comm]
    change entry d x (y+1) = _
    rw [swap,entry_add,swap y]
  exact (mul_eq_zero.mp (show (∑ y, entry d x y) * (entry d 1 x - 1) = 0 by
    rw [mul_sub,mul_one,←e,sub_self])).resolve_right (sub_ne_zero.mpr ne)

def cyclic : Tone (ZMod d) where
  χ := entry d
  zero x := by simp [entry]
  add := entry_add d
  swap x y := by rw [entry,entry,mul_comm]
  orth := entry_sum d

theorem cyclic_rooted (u : d ∣ R) : Rooted (cyclic d) R := by
  intro x y
  change (knot d ^ (x.val*y.val))^R=1
  rw [←pow_mul,mul_comm,pow_mul,show (knot d : ℂ)^R=1 from (root_primitive d (NeZero.pos d) _).mpr u,one_pow]
end
end Product
end
end Sharp.Abel

-- Sharp.CGroupProd
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I J : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}

variable [Fintype I] [DecidableEq I] {t e h R : ℕ}

namespace Product
variable {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def all (A : ∀ i, Sq (D i)) : Sq (∀ i, D i) := Matrix.of fun x y => ∏ i, A i (x i) (y i)
omit [(i : I) → DecidableEq (D i)] in
theorem all_mul (A B : ∀ i, Sq (D i)) :
    all A * all B = all (fun i => A i * B i) := by
  ext x y
  simp only [all,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ:=D)]
  simp [prod_mul_distrib]
omit [DecidableEq I] [(i : I) → Fintype (D i)] in
theorem all_one : all (fun i => (1:Sq (D i))) = 1 := by
  ext x y
  simp [all,Matrix.one_apply,prod_boole,funext_iff]
variable {J : Type} [Fintype J] [DecidableEq J] {f : Flag J} {A : ∀ i, Sq (D i)}

theorem at_one (i : I) (r : CRate ζ f (A i) n τ) :
    CRate ζ f (all (fun j => if j=i then A j else 1)) n τ := by
  let e := Equiv.piSplitAt i D
  apply ((r.copyRight (∀ j : {j // j ≠ i}, D j)).reindex e.symm e.symm).of_eq
  ext x y
  change A i (x i) (y i) * (1 : Sq (∀ j : {j // j ≠ i}, D j)) (e x).2 (e y).2 =
    ∏ j, (if j=i then A j else 1) (x j) (y j)
  rw [←mul_prod_erase univ _ (mem_univ i),ite_eq_left rfl]
  have t : (∏ j ∈ univ.erase i, (if j=i then A j else 1) (x j) (y j)) =
      ∏ j ∈ univ.erase i, if x j = y j then (1:ℂ) else 0 := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1,Matrix.one_apply]
  rw [t,prod_boole]
  simp [Matrix.one_apply,e,funext_iff]

theorem total (r : ∀ i, CRate ζ f (A i) n τ) : CRate ζ f (all A) (Fintype.card I*n) (Fintype.card I*τ) := by
  suffices h : ∀ s : Finset I, CRate ζ f (all fun i => if i ∈ s then A i else 1)
      (s.card*n) (s.card*τ) by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [notMem_empty,ite_false,all_one,card_empty,zero_mul];exact CRate.one _
  | @insert i s ne ih =>
    rw [card_insert_of_notMem ne,add_mul,one_mul,add_mul,one_mul]
    apply (ih.mul (at_one i (r i))).of_eq
    rw [all_mul]
    congr 1
    funext j
    by_cases e : j=i
    · subst j;simp [ne]
    · simp [e]
variable [∀ i, AddCommGroup (D i)] (G : ∀ i, Tone (D i))

def bundle : Tone (∀ i, D i) where
  χ x y := ∏ i, (G i).χ (x i) (y i)
  zero _ := by simp [Tone.zero]
  add x y z := by simp [Tone.add,prod_mul_distrib]
  swap x y := prod_congr rfl fun _ _ => Tone.swap _ _ _
  orth x := by
    rw [← Fintype.prod_sum (κ:=D) (f:=fun i y => (G i).χ (x i) y)]
    simp [Tone.orth,prod_ite_zero,funext_iff,Fintype.card_pi]

theorem bundle_rooted (u : ∀ i, Rooted (G i) R) : Rooted (bundle G) R := by
  intro x y
  change (∏ i, (G i).χ (x i) (y i))^R=1
  rw [←prod_pow]
  exact prod_eq_one fun i _ => u i _ _

theorem bundle_rate (r : ∀ i, CRate ζ f (G i).matrix n τ) :
    CRate ζ f (bundle G).matrix (Fintype.card I*n) (Fintype.card I*τ) :=
  total (A:=fun i => (G i).matrix) r
end Product
end
end Sharp.Abel

-- Sharp.CProfile
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

set_option synthInstance.maxSize 1024

open OAI.PowerSaving (knot)

variable {e k a h M : ℕ}

namespace Product
abbrev Profile (M : ℕ) := Fin M → ℕ
def rad (i : Fin M) := i.val+2

instance (i : Fin M) : NeZero (rad i) := ⟨by unfold rad;omega⟩

abbrev order (M : ℕ) := (2*M).factorial
def weights (i : Fin M) := (rad i).log2
def bits (v : Profile M) := ∑ i, v i * weights i
abbrev Space (v : Profile M) := ∀ i : Fin M, Fin (v i) → ZMod (rad i)
abbrev tone (v : Profile M) : Tone (Space v) :=
  bundle (fun i => (cyclic (rad i)).power (Fin (v i)))
variable (v w : Profile M)

theorem rad_le (i : Fin M) : rad i ≤ 2*M := by unfold rad;omega

theorem wt_pos (i : Fin M) : 1 ≤ weights i := by
  by_contra! h
  have a := (Nat.log2_lt (NeZero.ne (rad i))).mp h
  unfold rad at a
  omega

theorem wt_le (i : Fin M) : weights i ≤ 2*M := by
  have e := Nat.log2_self_le (NeZero.ne (rad i))
  exact Nat.lt_two_pow_self.le.trans (e.trans (rad_le _))

theorem part (i : Fin M) : v i ≤ bits v := by
  exact (Nat.le_mul_of_pos_right _ (wt_pos i)).trans
    (single_le_sum (f:=fun j => v j * weights j) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem bits_add : bits (v+w) = bits v + bits w := by simp [bits,add_mul,sum_add_distrib]

theorem bits_scale (k : ℕ) : bits (k • v) = k*bits v := by simp [bits,mul_sum,mul_assoc]

theorem bits_upper (p : ∀ i, v i ≤ k) : bits v ≤ M*(k*(2*M)) := by
  apply (sum_le_sum (s:=univ) fun i _ => Nat.mul_le_mul (p i) (wt_le i)).trans
  simp

theorem rooted : Rooted (tone v) (order M) :=
  bundle_rooted _ fun i => (cyclic_rooted _ (Nat.dvd_factorial (NeZero.pos _) (rad_le i))).power _

theorem valid : (tone v).Valid (knot (order M)) (order M) := (rooted v).valid (Nat.factorial_pos _)

theorem size : Fintype.card (Space v) = ∏ i : Fin M, rad i ^ (v i) := by
  rw [Fintype.card_pi];simp [ZMod.card]

theorem size_lower : 2^bits v ≤ Fintype.card (Space v) := by
  rw [bits,size,←prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (NeZero.ne _)) _

theorem size_upper : Fintype.card (Space v) ≤ 2^(2*bits v) := by
  rw [bits,size,mul_sum,←prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  rw [show 2*(v i*weights i)=2*weights i*v i by ring,pow_mul]
  apply Nat.pow_le_pow_left
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
    (show weights i + 1 ≤ 2 * weights i from by have := wt_pos i;omega))

theorem reduce_mod (k : ℕ) :
    v = k • (fun i => v i / k : Profile M) + (fun i => v i % k : Profile M) := by
  ext i
  simp [Nat.div_add_mod]

theorem split (k : ℕ) (p : 0 < k) :
    ∃ u w : Profile M, v = k • u + w ∧ bits w ≤ M*(k*(2*M)) := by
  exact ⟨_,_,reduce_mod v k,bits_upper _ fun _ => (Nat.mod_lt _ p).le⟩
end Product
end
end Sharp.Abel

-- Sharp.CProfileRep
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {e k a d h M : ℕ}

namespace Product
variable {v w : Profile M} {A : Sq X} {B : Sq Y}
  {K : Type} [Fintype K] [DecidableEq K] {f : Flag K}

def Rep (A : Sq X) (v : Profile M) :=
  ∃ e : Space v ≃ X, ∀ x y, A (e x) (e y) = (tone v).χ x y

theorem standard (v : Profile M) : Rep (tone v).matrix v :=
  ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem chi_formula (v : Profile M) (x y : Space v) :
    (tone v).χ x y = ∏ i : Fin M, ∏ j : Fin (v i), entry (rad i) (x i j) (y i j) := rfl

namespace Rep
omit [DecidableEq X] in
theorem count (r : Rep A v) : Fintype.card (Space v) = Fintype.card X := by
  obtain ⟨e,_⟩ := r
  exact Fintype.card_congr e
omit [Fintype X] [DecidableEq X] in
theorem eq (h : Rep A v) {w : Profile M} (e : v=w) : Rep A w := e ▸ h
omit [DecidableEq X] [DecidableEq Y] in
theorem transport (h : Rep A v) (k : Rep B v) : CRate ζ f A n τ → CRate ζ f B n τ := by
  rintro p
  obtain ⟨g,hg⟩ := h
  obtain ⟨d,hd⟩ := k
  let e := g.symm.trans d
  apply (p.reindex e e).of_eq
  ext x y
  obtain ⟨x,rfl⟩ := d.surjective x
  obtain ⟨y,rfl⟩ := d.surjective y
  simp [Matrix.reindex_apply,e,hg,hd]
omit [DecidableEq X] in
theorem toRate (h : Rep A v) (r : CRate ζ f (tone v).matrix n τ) :
    CRate ζ f A n τ := (standard v).transport h r
omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem kron (p : Rep A v) (q : Rep B w) : Rep (A ⊗ₖ B) (v+w) := by
  obtain ⟨g,hg⟩ := p
  obtain ⟨d,hd⟩ := q
  let u (i : Fin M) : (Fin ((v+w) i) → ZMod (rad i)) ≃
      (Fin (v i) → ZMod (rad i)) × (Fin (w i) → ZMod (rad i)) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let c : Space (v+w) ≃ Space v × Space w :=
    (Equiv.piCongrRight u).trans (Equiv.arrowProdEquivProdArrow (Fin M) _ _)
  refine ⟨c.trans (g.prodCongr d),?_⟩
  intro x y
  change A (g (c x).1) (g (c y).1) * B (d (c x).2) (d (c y).2) = _
  rw [hg,hd,chi_formula,chi_formula,chi_formula,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  let z : Fin (v i) ⊕ Fin (w i) ≃ Fin ((v+w) i) := finSumFinEquiv
  rw [← Equiv.prod_comp z (fun j => entry (rad i) (x i j) (y i j)),Fintype.prod_sum_type]
  rfl
omit [Fintype X] [DecidableEq X] in
theorem tensor (p : Rep A v) (I : Type) [Fintype I] [DecidableEq I] :
    Rep (Abel.tensor fun _ : I => A) (Fintype.card I • v) := by
  obtain ⟨g,hg⟩ := p
  let z (i : Fin M) : I × Fin (v i) ≃ Fin ((Fintype.card I • v) i) :=
    Fintype.equivOfCardEq (by simp)
  let u (i : Fin M) : (Fin ((Fintype.card I • v) i) → ZMod (rad i)) ≃
      (I → Fin (v i) → ZMod (rad i)) :=
    ((z i).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)
  let c : Space (Fintype.card I • v) ≃ (I → Space v) :=
    (Equiv.piCongrRight u).trans (Equiv.piComm _)
  refine ⟨c.trans ((Equiv.refl I).arrowCongr g),?_⟩
  intro x y
  change (∏ j, A (g (c x j)) (g (c y j))) = _
  simp_rw [hg,chi_formula]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (z i) (fun j => entry (rad i) (x i j) (y i j)),Fintype.prod_prod_type]
  rfl
end Rep
end Product
end
end Sharp.Abel
