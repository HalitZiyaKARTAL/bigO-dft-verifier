import Submission.Sharp.CyclicSearchBase
import Submission.Sharp.CyclicScalar
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Flattening small cyclotomic circuits into gate lists

Rows of the list are the coefficient vectors of the linear forms.
The two source locations of a gate precede its destination.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

abbrev Form (n : ℕ) := Fin n → ℂ

def basis {n : ℕ} (i : Fin n) : Form n := fun j => if i = j then 1 else 0

structure Raw (n : ℕ) where
  row : ℕ → Form n
  left : ℕ → ℕ
  right : ℕ → ℕ
  a : ℕ → ℂ
  b : ℕ → ℂ

namespace Raw
variable {n t k l : ℕ} {ζ : ℂ} {g h r : Raw n} {x y : Form n}

structure Well (ζ : ℂ) (t k : ℕ) (g : Raw n) : Prop where
  start : ∀ i : Fin n, g.row i = basis i
  step : ∀ i < k, g.left i < n+i ∧ g.right i < n+i ∧
    CWeak ζ t (g.a i) ∧ CWeak ζ t (g.b i) ∧
    g.row (n+i) = g.a i • g.row (g.left i) + g.b i • g.row (g.right i)

def Initial (g h : Raw n) (k : ℕ) := ∀ i < n+k, g.row i = h.row i

def stock (g : Raw n) (k : ℕ) : Set (Form n) := {x | ∃ i < n+k, x = g.row i}

theorem Initial.trans (a : Initial g h k) (b : Initial h r l) (le : k ≤ l) : Initial g r k :=
  fun i hi => (a i hi).trans (b i (hi.trans_le (Nat.add_le_add_left le _)))

theorem Initial.grow (a : Initial g h k) (le : k ≤ l) : g.stock k ⊆ h.stock l := by
  rintro x ⟨i,hi,e⟩
  exact ⟨i,hi.trans_le (Nat.add_le_add_left le _),e.trans (a i hi)⟩

theorem get (p : 0 < n) (v : CWire ζ (g.stock k) x t) :
    ∃ i < n+k, ∃ c : ℂ, CWeak ζ t c ∧ x = c • g.row i := by
  rcases v with rfl|⟨_,⟨i,hi,rfl⟩,c,w,rfl⟩
  · exact ⟨0,by omega,0,CWeak.zero,(zero_smul _ _).symm⟩
  · exact ⟨i,hi,c,w,rfl⟩

theorem append (p : 0 < n) (v : Well ζ t k g)
    (a : CWire ζ (g.stock k) x t) (b : CWire ζ (g.stock k) y t) :
    ∃ h, Initial g h k ∧ Well ζ t (k+1) h ∧ h.row (n+k) = x+y := by
  obtain ⟨i,hi,c,u,rfl⟩ := get p a
  obtain ⟨j,hj,d,w,rfl⟩ := get p b
  let h : Raw n :=
    ⟨fun l => if l = n+k then c • g.row i + d • g.row j else g.row l,
      fun l => if l = k then i else g.left l,fun l => if l = k then j else g.right l,
      fun l => if l = k then c else g.a l,fun l => if l = k then d else g.b l⟩
  have init : Initial g h k := fun l hl => (ite_eq_right hl.ne).symm
  have done : h.row (n+k) = c • g.row i + d • g.row j := ite_eq_left rfl
  refine ⟨h,init,⟨fun l => (init l (by omega)).symm.trans (v.start l),?_⟩,done⟩
  intro l hl
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with e|e
  · subst l
    simp only [h,ite_true,ite_eq_right hi.ne,ite_eq_right hj.ne]
    exact ⟨hi,hj,u,w,trivial⟩
  obtain ⟨w₁,w₂,w₃,w₄,w₅⟩ := v.step l e
  simp only [h,ite_eq_right e.ne,ite_eq_right (by omega : n+l ≠ n+k),
    ite_eq_right (by omega : g.left l ≠ n+k),ite_eq_right (by omega : g.right l ≠ n+k)]
  exact ⟨w₁,w₂,w₃,w₄,w₅⟩

theorem pad (p : 0 < n) (v : Well ζ t k g) (le : k ≤ l) :
    ∃ h, Initial g h k ∧ Well ζ t l h := by
  induction le with
  | refl => exact ⟨g,fun _ _ => rfl,v⟩
  | step le ih =>
    obtain ⟨h,u,w⟩ := ih
    obtain ⟨r,e,f,_⟩ := append p w (.zero _) (.zero _)
    exact ⟨r,u.trans e le,f⟩
end Raw
end Synthesis
end
end Sharp.Cyclic

/-! # Witness lists and bounds for all intermediate coefficients -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
namespace Raw
variable {n s t σ τ k l : ℕ} {ζ : ℂ} {g h r : Raw n} {x : Form n}
variable {S T : Set (Form n)}

theorem compile_from (pos : 0 < n) (m : CMake ζ S T k τ)
    (lecap : σ + τ ≤ t) (valid : Well ζ t s g)
    (available : ∀ x ∈ S, CWire ζ (g.stock s) x σ) :
    ∃ h, Initial g h s ∧ Well ζ t (s+k) h ∧ ∀ x ∈ T, CWire ζ (h.stock (s+k)) x (σ+τ) := by
  induction m generalizing s g σ with
  | free a => exact ⟨g,fun _ _ => rfl,valid,fun x hx => (a x hx).bind available⟩
  | add a b =>
    obtain ⟨h,pre,v,eq⟩ := append pos valid ((a.bind available).grow lecap)
      ((b.bind available).grow lecap)
    refine ⟨h,pre,v,?_⟩
    intro x hx
    exact CWire.base ⟨n+s,by omega,(Set.mem_singleton_iff.mp hx).trans eq.symm⟩
  | both _ _ ih jh =>
    rw [← Nat.add_assoc]
    obtain ⟨h,u,v,w⟩ := ih lecap valid available
    obtain ⟨d,a,b,c⟩ := jh lecap v (fun x hx => (available x hx).mono (u.grow (by omega)))
    refine ⟨d,u.trans a (by omega),b,?_⟩
    rintro x (hx|hx)
    · exact (w x hx).mono (a.grow (by omega))
    · exact c x hx
  | trans _ _ ih jh =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    rw [← Nat.add_assoc] at lecap
    obtain ⟨h,u,v,w⟩ := ih ((Nat.le_add_right ..).trans lecap) valid available
    obtain ⟨d,a,b,c⟩ := jh lecap v w
    exact ⟨d,u.trans a (by omega),b,c⟩
  | @mono S T k l _ _ le ih =>
    obtain ⟨h,u,v,w⟩ := ih lecap valid available
    have le' : s+k ≤ s+l := Nat.add_le_add_left le _
    obtain ⟨d,a,b⟩ := pad pos v le'
    exact ⟨d,u.trans a (by omega),b,fun x hx => (w x hx).mono (a.grow le')⟩
  | grow _ le ih =>
    obtain ⟨h,u,v,w⟩ := ih ((Nat.add_le_add_left le σ).trans lecap) valid available
    exact ⟨h,u,v,fun x hx => (w x hx).grow (Nat.add_le_add_left le _)⟩

theorem outputs (pos : 0 < n) (v : Well ζ t s g) (A : Matrix (Fin n) (Fin n) ℂ)
    (read : ∀ i, CWire ζ (g.stock s) (A i) t) (k : ℕ) (le : k ≤ n) :
    ∃ h, Initial g h s ∧ Well ζ t (s+k) h ∧
      ∀ i : Fin n, i.val < k → h.row (n+s+i.val) = A i := by
  induction k with
  | zero => exact ⟨g,fun _ _ => rfl,v,fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨h,u,b,c⟩ := ih (by omega)
    let j : Fin n := ⟨k,le⟩
    have w := (read j).mono (u.grow (Nat.le_add_right s k))
    obtain ⟨d,a,b',e⟩ := append pos b w (.zero _)
    refine ⟨d,u.trans a (by omega),b',?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · have ij : i = j := Fin.ext eq
      rw [ij,show n+s+j.val = n+(s+k) from Nat.add_assoc ..]
      exact e.trans (add_zero _)
    · exact (a _ (by omega)).symm.trans (c i lt)

theorem compile (p : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} (a : CCircuit ζ A k t) :
    ∃ g, Well ζ t (k+n) g ∧ ∀ i : Fin n, g.row (k+n+i.val) = A i := by
  let u : Raw n := ⟨fun i => if e : i < n then basis ⟨i,e⟩ else 0,fun _ => 0,
    fun _ => 0,fun _ => 0,fun _ => 0⟩
  have v : Well ζ t 0 u := ⟨fun i => dite_eq_left i.isLt,fun _ h => by omega⟩
  have w : ∀ x ∈ Set.range (@basis n), CWire ζ (u.stock 0) x 0 := by
    rintro _ ⟨i,rfl⟩
    exact CWire.base ⟨i,i.isLt,(v.start i).symm⟩
  have m := a (Form n) basis
  have e : Abel.act A basis = fun i j => A i j := by
    funext i j
    simp [Abel.act,basis,Finset.sum_apply]
  rw [e] at m
  obtain ⟨g,_,b,r⟩ := compile_from p m (Nat.zero_add t).le v w
  simp only [Nat.zero_add] at b r
  obtain ⟨h,_,u',q⟩ := outputs p b A (fun i => r _ (Set.mem_range_self i)) n le_rfl
  exact ⟨h,u',fun i => by rw [Nat.add_comm k n]; exact q i i.isLt⟩

def lim (t k : ℕ) := (t+t+1)*2^k

theorem lim_step (t k : ℕ) :
    t+(lim t k-(t+t+1))+(t+(lim t k-(t+t+1)))+1 ≤ lim t (k+1)-(t+t+1) := by
  have p : t+t+1 ≤ (t+t+1)*2^k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  unfold lim
  rw [pow_succ,← Nat.mul_assoc]
  omega

theorem Well.bound (v : Well ζ t k g) (j : Fin n) (l : ℕ) (e : l ≤ k) :
    ∀ a < n+l, CWeak ζ (lim t l-(t+t+1)) (g.row a j) := by
  induction l with
  | zero =>
    intro a h
    rw [v.start (⟨a,h⟩:Fin n)]
    unfold basis
    split
    · exact CWeak.one
    exact CWeak.zero
  | succ l ih =>
    intro a h
    have q := ih (by omega)
    rcases Nat.eq_or_lt_of_le (by omega : a ≤ n+l) with r|r
    · obtain ⟨w₁,w₂,w₃,w₄,w₅⟩ := v.step l e
      rw [r,w₅,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      exact ((w₃.mul (q _ w₁)).add (w₄.mul (q _ w₂))).mono (lim_step t l)
    exact (q _ r).mono (le_trans (by omega) (lim_step t l))
end Raw
end Synthesis
end
end Sharp.Cyclic

/-! # Small cyclotomic coefficients as sums of powers

The order supplied by the leaf interface is even. Negative terms can
therefore be encoded by rotating exponents by half the order.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
variable {R t s : ℕ} {x y : ℂ}

def Represents (R t : ℕ) (x : ℂ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^t ∧ ∃ (I : Type) (_ : Fintype I) (f : I → ℕ),
    Fintype.card I ≤ 2^t ∧ (∑ i, knot R ^ f i) = d*x

namespace Represents

theorem grow (h : Represents R s x) (le : s ≤ t) : Represents R t x := by
  obtain ⟨d,p,g,I,a,f,u,e⟩ := h
  have m := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact ⟨d,p,g.trans m,I,a,f,u.trans m,e⟩

theorem half (p : 0 < R) (d : 2 ∣ R) : knot R ^ (R/2) = -1 :=
  (show knot R ^ (R/2) = knot 2 from root_factor p d).trans knot_two

theorem neg (p : 0 < R) (d : 2 ∣ R) (h : Represents R t x) : Represents R t (-x) := by
  obtain ⟨m,a,b,I,v,f,u,e⟩ := h
  refine ⟨m,a,b,I,v,fun i => f i + R/2,u,?_⟩
  simp only [pow_add,sum_neg_distrib,half p d,e,mul_neg,mul_one]

theorem rat (p : 0 < R) (d : 2 ∣ R) {r : ℚ} (h : Weak t r) :
    Represents R t r := by
  let a := if 0 ≤ r.num then 0 else R/2
  refine ⟨r.den,r.den_pos,h.2,Fin r.num.natAbs,inferInstance,fun _ => a,by
    simpa using h.1,?_⟩
  have q : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def,mul_div_cancel₀ _ q]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a
  split
  next w =>
    rw [pow_zero,mul_one,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg w]
  next w =>
    rw [half p d,← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge w)]
    simp

theorem root (R : ℕ) : Represents R 1 (knot R) := by
  refine ⟨1,by decide,by decide,Unit,inferInstance,fun _ => 1,by simp,by simp⟩

theorem mul (h : Represents R t x) (g : Represents R s y) : Represents R (t+s) (x*y) := by
  obtain ⟨d,p,e,I,k,f,u,a⟩ := h
  obtain ⟨c,q,l,J,v,g,w,b⟩ := g
  refine ⟨d*c,Nat.mul_pos p q,by rw [pow_add]; exact Nat.mul_le_mul e l,
    I×J,inferInstance,fun i => f i.1 + g i.2,?_,?_⟩
  · rw [pow_add,Fintype.card_prod]
    exact Nat.mul_le_mul u w
  rw [Fintype.sum_prod_type]
  simp only [pow_add,← mul_sum,← sum_mul,a,b,Nat.cast_mul]
  ring

theorem add (h : Represents R t x) (g : Represents R s y) : Represents R (t+s+1) (x+y) := by
  obtain ⟨d,p,e,I,k,f,u,a⟩ := h
  obtain ⟨c,q,l,J,v,g,w,b⟩ := g
  refine ⟨d*c,Nat.mul_pos p q,by
    rw [pow_succ,pow_add]; exact (Nat.mul_le_mul e l).trans (Nat.le_mul_of_pos_right _ (by decide)),
    (I×Fin c) ⊕ (Fin d×J),inferInstance,Sum.elim (fun i => f i.1) (fun i => g i.2),?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      pow_succ,pow_add,Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul u l) (Nat.mul_le_mul e w)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,a,b,Nat.cast_mul]
  ring

theorem of_weak (p : 0 < R) (d : 2 ∣ R) (h : CWeak (knot R) t x) :
    Represents R t x := by
  induction h with
  | rat h => exact rat p d h
  | root => exact root R
  | neg _ ih => exact neg p d ih
  | mul _ _ ih jh => exact mul ih jh
  | add _ _ ih jh => exact add ih jh
  | mono _ e ih => exact grow ih e
end Represents
end Synthesis
end
end Sharp.Cyclic

/-! # A finite alphabet for all coefficients and intermediate linear forms -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

abbrev Digits (R B : ℕ) := Fin B → Fin (R+1)
abbrev Chip (R B : ℕ) := Fin B × Digits R B
variable {R B t s : ℕ} {x : ℂ}

def term (w : ℂ) (n : Fin (R+1)) : ℂ := if n.val < R then w^n.val else 0

def numerator (w : ℂ) (d : Digits R B) : ℂ := ∑ i, term w (d i)

namespace Chip

def den (u : Chip R B) : ℕ := u.1.val+1

def number (u : Chip R B) : ℂ := numerator (knot R) u.2 / (u.den:ℂ)

theorem den_pos (u : Chip R B) : 0 < u.den := Nat.succ_pos _
theorem den_ne (u : Chip R B) : (u.den:ℂ) ≠ 0 := by exact_mod_cast u.den_pos.ne'

def nil (R : ℕ) (q : 0 < B) : Chip R B :=
  (⟨0,q⟩,fun _ => Fin.last R)

def single (p : 0 < R) (q : 0 < B) (n : ℕ) : Chip R B :=
  (⟨0,q⟩,fun i => if i.val = 0 then ⟨n%R,Nat.lt_succ_of_lt (Nat.mod_lt _ p)⟩ else Fin.last R)

theorem nil_eq (R : ℕ) (q : 0 < B) : (nil R q).number = 0 := by
  simp [number,nil,numerator,term]

theorem single_eq (p : 0 < R) (q : 0 < B) (n : ℕ) :
    (single p q n).number = knot R ^ n := by
  rw [number,show (single p q n).den = 1 by rfl,Nat.cast_one,div_one,numerator,
    sum_eq_single_of_mem (⟨0,q⟩:Fin B) (mem_univ _)]
  · simp [single,term,Nat.mod_lt _ p,knot_mod p]
  intro i _ h
  have w : i.val ≠ 0 := fun e => h (Fin.ext e)
  simp [single,w,term]

theorem exists_digits (p : 0 < R) {I : Type} [Fintype I] (f : I → ℕ) (e : Fintype.card I ≤ B) :
    ∃ z : Digits R B, numerator (knot R) z = ∑ i, knot R ^ f i := by
  let n := Fintype.card I
  let u := (Fintype.equivFin I).symm
  let z : Digits R B := fun i =>
    if t : i.val < n then
      ⟨(f (u ⟨i,t⟩))%R,Nat.lt_succ_of_lt (Nat.mod_lt _ p)⟩ else Fin.last R
  refine ⟨z,?_⟩
  rw [numerator,← sum_filter_of_ne (p:=fun i : Fin B => i.val < n) ?_,
    ← Equiv.sum_comp u (fun i => knot R ^ f i)]
  · refine sum_bij (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩:Fin n))
      (fun _ _ => mem_univ _) (fun i _ j _ h => Fin.ext (congrArg (@Fin.val n) h)) ?_ ?_
    · intro i _
      exact ⟨⟨i.val,i.isLt.trans_le e⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩
    intro i hi
    simp [z,(mem_filter.mp hi).2,term,Nat.mod_lt _ p,knot_mod p]
  intro i _ ne
  by_contra w
  exact ne (by simp [z,w,term])

theorem encode (p : 0 < R) (d : 2 ∣ R) (h : CWeak (knot R) t x) (s : 2^t ≤ B) :
    ∃ u : Chip R B, u.number = x := by
  obtain ⟨m,a,b,I,v,f,k,e⟩ := Represents.of_weak p d h
  obtain ⟨z,w⟩ := exists_digits p f (k.trans s)
  let u : Chip R B := (⟨m-1,by omega⟩,z)
  refine ⟨u,?_⟩
  rw [number,div_eq_iff u.den_ne,show u.den = m from Nat.sub_add_cancel a]
  exact w.trans (e.trans (mul_comm ..))
end Chip
end Synthesis
end
end Sharp.Cyclic

/-! # Detecting zero using only integer residues

Multiplication by `∏ 0 < j < R, (1-X^j)` kills all nonprimitive
roots. The values at primitive roots are conjugate. Thus vanishing at
the supplied primitive root can be tested by equality of all residue
counts after applying that multiplier. This uses no tests on scalars.
-/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
open Polynomial
variable {R : ℕ} {w : ℂ}

def sieve (R : ℕ) (w : ℂ) := ∏ i : Fin (R-1), (1 - w^(i.val+1))

theorem primitive (p : 0 < R) : IsPrimitiveRoot (knot R) R :=
  ⟨knot_full p,fun l h => (root_primitive _ p l).mp h⟩

theorem sieve_ne (p : 0 < R) : sieve R (knot R) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro e
  have g := Nat.le_of_dvd (Nat.succ_pos i.val) ((primitive p).dvd_of_pow_eq_one _ e.symm)
  omega

theorem sieve_zero (p : 0 < R) (f : w^R = 1) (h : ¬IsPrimitiveRoot w R) :
    sieve R w = 0 := by
  by_contra e
  apply h
  refine ⟨f,fun i t => Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra g
  have v := Nat.mod_lt i p
  let a : Fin (R-1) := ⟨i%R-1,by omega⟩
  apply e
  refine prod_eq_zero (mem_univ a) ?_
  rw [show a.val+1 = i%R by unfold a;dsimp;omega, power_mod f,t,sub_self]

def residueEval (a b : Fin R → ℕ) (w : ℂ) : ℂ :=
  ∑ i, w^i.val * ((a i:ℂ) - (b i:ℂ))

theorem conjugate (p : 0 < R) (a b : Fin R → ℕ)
    (h : residueEval a b (knot R) = 0) (v : IsPrimitiveRoot w R) :
    residueEval a b w = 0 := by
  let F : ℚ[X] := ∑ i, X^i.val * ((a i:ℚ[X]) - (b i:ℚ[X]))
  have val (z : ℂ) : aeval z F = residueEval a b z := by
    simp only [F,map_sum,map_mul,map_pow,aeval_X,map_sub,map_natCast,residueEval]
  rw [← val] at h ⊢
  have d := minpoly.dvd ℚ _ h
  rw [← cyclotomic_eq_minpoly_rat (primitive p) p,cyclotomic_eq_minpoly_rat v p] at d
  obtain ⟨g,e⟩ := d
  rw [e,map_mul,minpoly.aeval,zero_mul]

theorem invert_residues (p : 0 < R) (a b : Fin R → ℕ)
    (e : ∀ z : ℂ, z^R = 1 → residueEval a b z = 0) : ∀ i, a i = b i := by
  let f : Line := fun j => if t : j < R then ((a ⟨j,t⟩:ℂ) - (b ⟨j,t⟩:ℂ)) else 0
  have q : freq R (knot R) f = fun _ => 0 := by
    funext k
    rw [← e (knot R^k) (by rw [← pow_mul,mul_comm,pow_mul,knot_full p,one_pow])]
    unfold freq residueEval
    rw [RAM.range_sum,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [f,dite_eq_left i.isLt,pow_mul]
  intro i
  have t := freq_inv (root_primitive _ p) f i i.isLt
  change (_ : ℂ) * freq R (knot R)⁻¹ (freq R (knot R) f) i = f i at t
  rw [q] at t
  have z : f i = 0 := t.symm.trans (by simp [freq,RAM.range_sum])
  rw [show f i = (a i:ℂ)-(b i:ℂ) from dite_eq_left i.isLt, sub_eq_zero] at z
  exact_mod_cast z

theorem zero_test (p : 0 < R) (a b : Fin R → ℕ) (x : ℂ → ℂ)
    (h : ∀ z, z^R = 1 → residueEval a b z = x z * sieve R z) :
    x (knot R) = 0 ↔ ∀ i, a i = b i := by
  constructor
  · intro k
    have v := h _ (knot_full p)
    rw [k,zero_mul] at v
    apply invert_residues p
    intro z e
    by_cases u : IsPrimitiveRoot z R
    · exact conjugate p _ _ v u
    rw [h z e,sieve_zero p e u,mul_zero]
  intro k
  have v := (h _ (knot_full p)).symm
  have y : x (knot R) * sieve R (knot R) = 0 := v.trans (by simp [residueEval,k])
  exact (mul_eq_zero.mp y).resolve_right (sieve_ne p)
end Synthesis
end
end Sharp.Cyclic

/-! # Positive and negative residue counts for products of two sums -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
variable {R B : ℕ} {w : ℂ}

abbrev Mask (R : ℕ) := Fin (R-1) → Fin 2
abbrev Tile (R B : ℕ) := Fin B × Fin B × Mask R

def offset (u : Mask R) := ∑ i, (i.val+1)*(u i).val
def parity (u : Mask R) := (∑ i, (u i).val) % 2

theorem sieve_sum (R : ℕ) (w : ℂ) :
    sieve R w = ∑ u : Mask R, (-1 : ℂ) ^ parity u * w^offset u := by
  let f (i : Fin (R-1)) (j : Fin 2) := (-1 : ℂ)^j.val * w^((i.val+1)*j.val)
  have k (i : Fin (R-1)) : 1 - w^(i.val+1) = ∑ j, f i j := by
    simp [Fin.sum_univ_two,f,sub_eq_add_neg]
  rw [sieve,prod_congr rfl (fun i _ => k i),Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [f,prod_mul_distrib,parity,offset,prod_pow_eq_pow_sum,
    power_mod (show (-1:ℂ)^2 = 1 by norm_num)]

namespace Tally
variable (p : 0 < R) (a b : Digits R B)

def on (u : Tile R B) := (a u.1).val < R ∧ (b u.2.1).val < R
instance (u : Tile R B) : Decidable (on a b u) := by unfold on; infer_instance

def exponent (u : Tile R B) := (a u.1).val + (b u.2.1).val + offset u.2.2
def bucket (p : 0 < R) (a b : Digits R B) (u : Tile R B) : Fin R :=
  ⟨exponent a b u % R,Nat.mod_lt _ p⟩

def hit (p : 0 < R) (a b : Digits R B) (c : ℕ) (r : Fin R) (u : Tile R B) : ℕ :=
  if on a b u ∧ parity u.2.2 = c ∧ bucket p a b u = r then 1 else 0

def count (p : 0 < R) (a b : Digits R B) (c : ℕ) (r : Fin R) :=
  ∑ u, hit p a b c r u

theorem single (p : 0 < R) (a b : Digits R B) (u : Tile R B) (h : w^R = 1) :
    (∑ r : Fin R, w ^ r.val * ((hit p a b 0 r u:ℂ) - (hit p a b 1 r u:ℂ))) =
      term w (a u.1) * term w (b u.2.1) * ((-1 : ℂ)^parity u.2.2 * w^offset u.2.2) := by
  rw [sum_eq_single_of_mem (bucket p a b u) (mem_univ _)]
  · simp only [hit,bucket,power_mod h,exponent,pow_add,on,term]
    by_cases ha : (a u.1).val < R
    · by_cases hb : (b u.2.1).val < R
      · have eq : parity u.2.2 = 0 ∨ parity u.2.2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases eq with e|e <;> simp [ha,hb,e]
      simp [hb]
    simp [ha]
  intro j _ g
  simp [hit,Ne.symm g]

theorem evaluate (p : 0 < R) (a b : Digits R B) (h : w^R = 1) :
    residueEval (count p a b 0) (count p a b 1) w =
      numerator w a * numerator w b * sieve R w := by
  simp only [residueEval,count,Nat.cast_sum,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  simp_rw [single p a b _ h]
  rw [Fintype.sum_prod_type,sieve_sum,numerator,numerator]
  rw [sum_mul,sum_mul]
  simp only [Fintype.sum_prod_type,mul_sum,sum_mul,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm
end Tally
end Synthesis
end
end Sharp.Cyclic

/-! # Reducing a binary gate identity to a finite list of natural equalities -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
variable {R B : ℕ} {w : ℂ}

def score (p : 0 < R) (a b c d e f : Chip R B) (v u : ℕ) (r : Fin R) :=
  (c.den*d.den)*(e.den*f.den) * Tally.count p a.2 b.2 v r +
  (a.den*b.den)*(e.den*f.den) * Tally.count p c.2 d.2 v r +
  (a.den*b.den)*(c.den*d.den) * Tally.count p e.2 f.2 u r

def cleared (a b c d e f : Chip R B) (w : ℂ) : ℂ :=
  (c.den*d.den:ℂ)*(e.den*f.den) * (numerator w a.2 * numerator w b.2) +
  (a.den*b.den:ℂ)*(e.den*f.den) * (numerator w c.2 * numerator w d.2) -
  (a.den*b.den:ℂ)*(c.den*d.den) * (numerator w e.2 * numerator w f.2)

theorem score_eval (p : 0 < R) (a b c d e f : Chip R B) (h : w^R = 1) :
    residueEval (score p a b c d e f 0 1) (score p a b c d e f 1 0) w =
      cleared a b c d e f w * sieve R w := by
  let Q := fun x y : Chip R B => residueEval
    (Tally.count p x.2 y.2 0) (Tally.count p x.2 y.2 1) w
  calc
    _ = (c.den*d.den:ℂ)*(e.den*f.den)*Q a b + (a.den*b.den:ℂ)*(e.den*f.den)*Q c d -
        (a.den*b.den:ℂ)*(c.den*d.den)*Q e f := by
      simp only [Q,residueEval,score,Nat.cast_add,Nat.cast_mul,mul_sum,← sum_add_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      dsimp only [Q]
      rw [Tally.evaluate p _ _ h,Tally.evaluate p _ _ h,Tally.evaluate p _ _ h,cleared]
      ring

theorem cleared_zero (a b c d e f : Chip R B) :
    a.number*b.number+c.number*d.number = e.number*f.number ↔
    cleared a b c d e f (knot R) = 0 := by
  unfold Chip.number cleared
  have na := a.den_ne
  have nb := b.den_ne
  have nc := c.den_ne
  have nd := d.den_ne
  have ne := e.den_ne
  have nf := f.den_ne
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem binary_test (p : 0 < R) (a b c d e f : Chip R B) :
    a.number*b.number+c.number*d.number = e.number*f.number ↔
    ∀ r, score p a b c d e f 0 1 r = score p a b c d e f 1 0 r :=
  (cleared_zero ..).trans (zero_test p _ _ _ (fun _ => score_eval p a b c d e f))
end Synthesis
end
end Sharp.Cyclic

/-! # A finite certificate for a complete gate list -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis

abbrev Operand (R B m : ℕ) := Fin m × Chip R B
abbrev Command (R B m : ℕ) := Operand R B m × Operand R B m
abbrev Witness (R B n s : ℕ) :=
  (Fin s → Command R B (n+s)) × (Fin (n+s) → Fin n → Chip R B)

namespace Witness
variable {n s t k R B : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

def input (s : ℕ) (i : Fin n) : Fin (n+s) := ⟨i,by omega⟩
def target (n : ℕ) (i : Fin s) : Fin (n+s) := ⟨n+i,by omega⟩
def output (s : ℕ) (i : Fin n) : Fin (n+s) := ⟨s+i,by omega⟩
variable (v : Witness R B n s)

abbrev L (i : Fin s) := (v.1 i).1.1
abbrev U (i : Fin s) := (v.1 i).2.1
abbrev a (i : Fin s) := (v.1 i).1.2
abbrev b (i : Fin s) := (v.1 i).2.2
def row (q : Fin (n+s)) : Form n := fun j => (v.2 q j).number

def Valid (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j, v.row (input s i) j = basis i j) ∧
  (∀ i, (v.L i).val < n+i.val ∧ (v.U i).val < n+i.val ∧
    ∀ j, (v.a i).number * v.row (v.L i) j + (v.b i).number * v.row (v.U i) j =
      v.row (target n i) j) ∧
  (∀ i j, v.row (output s i) j = A i j)

theorem complete (p : 0 < n) (r : 0 < R) (d : 2 ∣ R)
    (h : CCircuit (knot R) A k t) (cap : 2^(Raw.lim t (k+n)) ≤ B) :
    ∃ v : Witness R B n (k+n), v.Valid A := by
  obtain ⟨g,u,final⟩ := Raw.compile p h
  let s := k+n
  have w : 2^t ≤ B := le_trans (Nat.pow_le_pow_right (by decide)
    (le_trans (by omega : t ≤ t+t+1) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))) cap
  have c (i : Fin s) := u.step i i.isLt
  choose a ha using fun i : Fin s => Chip.encode r d (c i).2.2.1 w
  choose b hb using fun i : Fin s => Chip.encode r d (c i).2.2.2.1 w
  choose z hz using fun i : Fin (n+s) => fun j : Fin n => Chip.encode r d
    (u.bound j s le_rfl i i.isLt) (le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) cap)
  let l (i : Fin s) : Fin (n+s) := ⟨g.left i,by have := (c i).1; omega⟩
  let m (i : Fin s) : Fin (n+s) := ⟨g.right i,by have := (c i).2.1; omega⟩
  let v : Witness R B n s := (fun i => ((l i,a i),(m i,b i)),z)
  have e (i : Fin (n+s)) : v.row i = g.row i := funext (hz i)
  refine ⟨v,?_,?_,?_⟩
  · intro i j
    exact congrFun ((e (input s i)).trans (u.start i)) j
  · intro i
    refine ⟨(c i).1,(c i).2.1,?_⟩
    intro j
    change (a i).number*v.row (l i) j + (b i).number*v.row (m i) j = v.row (target n i) j
    rw [e,e,e,ha,hb]
    exact congrFun (c i).2.2.2.2.symm j
  intro i j
  exact congrFun ((e (output s i)).trans (final i)) j
end Witness
end Synthesis
end
end Sharp.Cyclic

/-! # Reading a valid witness as a width-zero uniform plan -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Sharp.Abel
namespace Synthesis
namespace Witness
variable {n s t k R B : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
variable {v : Witness R B n s}

def port (n q : ℕ) : Ref (Fin n) :=
  if e : q < n then .input ⟨q,e⟩ else .out (q-n) 0

theorem live (q i : ℕ) (p : q < n+i) : (port n q).live i := by
  unfold port
  split
  · trivial
  change q-n < i
  omega

def gate (v : Witness R B n s) (i : Fin s) : Box (Fin n) :=
  ⟨.linear (v.a i).number (v.b i).number,
    fun j => port n (if j = 0 then (v.L i).val else (v.U i).val)⟩

def fetch (v : Witness R B n s) (k : ℕ) : Box (Fin n) :=
  if h : k < s then v.gate ⟨k,h⟩ else ⟨.linear 0 0,fun _ => .blank⟩

theorem fetch_eq (v : Witness R B n s) (i : Fin s) :
    v.fetch i = v.gate i := dite_eq_left i.isLt

def plan (h : v.Valid A) : Uniform.Plan (Fin n) (Fin n) where
  length := s
  box := v.fetch
  read i := port n (s+i)
  edges t h' j := by
    let i : Fin s := ⟨t,h'⟩
    change ((v.fetch i).src j).live i
    rw [fetch_eq]
    refine live _ _ ?_
    split
    · exact (h.2.1 i).1
    exact (h.2.1 i).2.1
  ends i := live _ _ (by omega)

theorem plan_box (h : v.Valid A) (i : Fin s) :
    (plan h).box i = v.gate i := fetch_eq v i

theorem within (h : v.Valid A) : (plan h).Within 0 := by
  intro t ht
  rw [plan_box h ⟨t,ht⟩]
  trivial

theorem price (h : v.Valid A) : (plan h).price = s := by
  rw [Uniform.Plan.price,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin s, ((plan h).box i).head.price) = s
  simp [plan_box,gate,Head.price]

theorem state (h : v.Valid A) (z : Form n) (k : ℕ) (le : k ≤ s) :
    ∀ i : Fin (n+s), i.val < n+k →
      (plan h).value z k (port n i) = dotProduct (v.row i) z := by
  induction k with
  | zero =>
    intro i e
    let j : Fin n := ⟨i,e⟩
    have eq : port n i = Ref.input j := dite_eq_left e
    have t : v.row i = basis j := funext (h.1 j)
    rw [eq,Uniform.Plan.initial,t]
    simp [dotProduct,basis]
  | succ k ih =>
    intro i e
    rcases Nat.eq_or_lt_of_le (by omega : i.val ≤ n+k) with g|g
    · let m : Fin s := ⟨k,le⟩
      have eq : port n i = Ref.out k 0 := by simp [port,g]
      have tag : i = target n m := Fin.ext g
      rw [eq,Uniform.Plan.result _ _ (Nat.lt_succ_self k),plan_box h m]
      change (v.a m).number * (plan h).value z k (port n (v.L m)) +
          (v.b m).number * (plan h).value z k (port n (v.U m)) = _
      have u := h.2.1 m
      rw [ih (by omega) (v.L m) u.1,ih (by omega) (v.U m) u.2.1,tag]
      unfold dotProduct
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [← u.2.2 j,add_mul,mul_assoc,mul_assoc]
    rw [Uniform.Plan.keep _ _ (Nat.le_succ k) (live _ _ g)]
    exact ih (by omega) i g

theorem eval (h : v.Valid A) : (plan h).eval = A.mulVec := by
  funext z i
  have e := state h z s le_rfl (output s i) (output s i).isLt
  rw [show v.row (output s i) = A i from funext (h.2.2 i)] at e
  exact e
end Witness
end Synthesis
end
end Sharp.Cyclic
