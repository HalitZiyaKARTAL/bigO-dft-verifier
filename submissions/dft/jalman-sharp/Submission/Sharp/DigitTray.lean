import Submission.Sharp.RatePad
import Mathlib.Tactic.Module

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Partial permutations and disjoint slices -/
namespace Sharp
open Finset
noncomputable section

variable {X Y Z : Type}

def wire [DecidableEq Y] (e : X ↪ Y) : Matrix Y X ℚ :=
  Matrix.of fun y x => if y = e x then 1 else 0

namespace wire
variable [Fintype X] [Fintype Y] [DecidableEq Y]
open scoped Classical

theorem sparse (e : X ↪ Y) : Sparse (wire e) 1 := by
  constructor
  · apply width.of_single
    intro y x x' a b
    simp [wire] at a b
    exact e.injective (a.symm.trans b)
  · apply width.of_single
    intro x y y' a b
    change wire e y x ≠ 0 at a
    change wire e y' x ≠ 0 at b
    simp [wire] at a b
    exact a.trans b.symm
omit [Fintype X] in
theorem left [DecidableEq X] (e : X ↪ Y) : (wire e).transpose * wire e = 1 := by
  ext x y
  simp [wire,Matrix.mul_apply,Matrix.one_apply,eq_comm]
omit [Fintype X] in
theorem disjoint (e : X ↪ Y) (f : Z ↪ Y) (h : ∀ x z, e x ≠ f z) :
    (wire e).transpose * wire f = 0 := by
  ext x z
  simp [wire,Matrix.mul_apply,Ne.symm (h x z)]
omit [Fintype Y] in
theorem pair (e f : X ↪ Y) (u v : Y) :
    (wire e * (wire f).transpose) u v = if ∃ x, u = e x ∧ v = f x then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  split
  · next h =>
    obtain ⟨x,rfl,rfl⟩ := h
    simp [wire]
  · next h =>
    apply sum_eq_zero
    intro x _
    simp [wire]
    exact fun hv hu => h ⟨x,hu,hv⟩
end wire
end
end Sharp

/-! # Digit coordinates retained by a term -/
namespace Sharp
open Finset
noncomputable section

variable {Y I : Type}

namespace Digit
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

abbrev Live (A : Finset I) (Y : Type) := {i // i ∉ A} → Y
abbrev Cut (A : Finset I) (Y : Type) := A → Y

def take (A : Finset I) (x : I → Y) : Cut A Y := fun i => x i
def rest (A : Finset I) (x : I → Y) : Live A Y := fun i => x i
def split (A : Finset I) (Y : Type) : (I → Y) ≃ Cut A Y × Live A Y :=
  Equiv.piEquivPiSubtypeProd _ (fun _ => Y)
variable {A : Finset I}

def plug (a : Cut A Y) : Live A Y ↪ (I → Y) where
  toFun y := (split A Y).symm (a,y)
  inj' _ _ e := congrArg Prod.snd ((split A Y).symm.injective e)
omit [Fintype I] [Fintype Y] [DecidableEq Y] in
theorem plug_iff {a : Cut A Y} {x : I → Y} {y : Live A Y} :
    x = plug a y ↔ take A x = a ∧ rest A x = y := by
  rw [← (split A Y).injective.eq_iff]
  change (take A x, rest A x) = split A Y ((split A Y).symm _) ↔ _
  rw [Equiv.apply_symm_apply, Prod.mk.injEq]

def part (a b : Cut A Y) := wire (plug a) * (wire (plug b)).transpose

theorem part_sparse (a b : Cut A Y) : Sparse (part a b) 1 :=
  (wire.sparse _).mul (wire.sparse _).transpose

theorem part_apply (a b : Cut A Y) (x y : I → Y) :
    part a b x y =
    if take A x = a ∧ take A y = b ∧ rest A x = rest A y then 1 else 0 := by
  unfold part
  rw [wire.pair]
  congr 1
  ext
  simp only [plug_iff]
  constructor
  · rintro ⟨z,⟨u,r⟩,v,s⟩
    exact ⟨u,v,r.trans s.symm⟩
  · rintro ⟨u,v,e⟩
    exact ⟨_,⟨u,e⟩,v,rfl⟩
omit [Fintype Y] [DecidableEq Y] in
theorem live_card (A : Finset I) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Fintype.card (Live A Y) = Fintype.card Y ^ (Fintype.card I - A.card) := by
  simp [Live,Fintype.card_subtype_compl]
end Digit
end
end Sharp

/-! # Finite expansions in noncommuting variables indexed by rows and columns -/
namespace Sharp
open Finset
noncomputable section
namespace Majority
variable {R : Type} [Ring R] [Algebra ℚ R] {I : Type}
variable {a t k n q : ℕ}

abbrev Letter := ℕ × ℕ
abbrev Record := List Letter

structure Pack where
  Index : Type
  [finite : Fintype Index]
  weight : Index → ℚ
  word : Index → Record

attribute [instance] Pack.finite

def read (w : Record) (X : Letter → R) := (w.map X).prod

namespace Pack
def val (p : Pack) (X : Letter → R) : R := ∑ i, p.weight i • read (p.word i) X

def size (p : Pack) := Fintype.card p.Index

def zero : Pack where
  Index := Empty
  weight := Empty.elim
  word := Empty.elim

def one : Pack where
  Index := Unit
  weight := fun _ => 1
  word := fun _ => []

def atom (i : Letter) : Pack where
  Index := Unit
  weight := fun _ => 1
  word := fun _ => [i]

def plus (p q : Pack) : Pack where
  Index := p.Index ⊕ q.Index
  weight := Sum.elim p.weight q.weight
  word := Sum.elim p.word q.word

def scale (p : Pack) (a : ℚ) : Pack where
  Index := p.Index
  weight := fun i => a * p.weight i
  word := p.word

def minus (p q : Pack) := p.plus (q.scale (-1))

def times (p q : Pack) : Pack where
  Index := p.Index × q.Index
  weight := fun i => p.weight i.1 * q.weight i.2
  word := fun i => p.word i.1 ++ q.word i.2

def many [Fintype I] (p : I → Pack) : Pack where
  Index := Σ i, (p i).Index
  weight := fun z => (p z.1).weight z.2
  word := fun z => (p z.1).word z.2

def chain : (n : ℕ) → (Fin n → Pack) → Pack
  | 0, _ => one
  | n+1, p => (p 0).times (chain n fun i => p i.succ)

@[simp] theorem val_zero (X : Letter → R) : zero.val X = 0 := by
  change (∑ i : Empty, zero.weight i • read (zero.word i) X) = _
  simp

@[simp] theorem val_one (X : Letter → R) : one.val X = 1 := by
  change (∑ _ : Unit, (1:ℚ) • read [] X) = _
  simp [read]

@[simp] theorem val_atom (i : Letter) (X : Letter → R) : (atom i).val X = X i := by
  change (∑ _ : Unit, (1:ℚ) • read [i] X) = _
  simp [read]

@[simp] theorem val_plus (p q : Pack) (X : Letter → R) :
    (p.plus q).val X = p.val X + q.val X := by
  unfold val
  exact Fintype.sum_sum_type (fun i : p.Index ⊕ q.Index =>
    (p.plus q).weight i • read ((p.plus q).word i) X)

@[simp] theorem val_scale (p : Pack) (a : ℚ) (X : Letter → R) :
    (p.scale a).val X = a • p.val X := by
  unfold val
  rw [smul_sum]
  exact sum_congr rfl fun _ _ => (smul_smul ..).symm

@[simp] theorem val_minus (p q : Pack) (X : Letter → R) :
    (p.minus q).val X = p.val X - q.val X := by simp [minus,sub_eq_add_neg]

@[simp] theorem val_times (p q : Pack) (X : Letter → R) :
    (p.times q).val X = p.val X * q.val X := by
  unfold val
  change (∑ i : p.Index × q.Index, (p.times q).weight i • read ((p.times q).word i) X) = _
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [times,read,List.map_append,List.prod_append,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,smul_smul]
  rw [mul_comm (q.weight j)]

@[simp] theorem val_many [Fintype I] (p : I → Pack) (X : Letter → R) :
    (many p).val X = ∑ i, (p i).val X := by
  exact Fintype.sum_sigma (fun i : Σ z, (p z).Index =>
    (many p).weight i • read ((many p).word i) X)

theorem val_chain (p : Fin n → Pack) (X : Letter → R) :
    (chain n p).val X = (List.ofFn fun i => (p i).val X).prod := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain,val_times,ih,List.ofFn_succ,List.prod_cons]
end Pack
end Majority
end
end Sharp

/-! # Row disjointness and the size of a finite expansion -/
namespace Sharp
open Finset
noncomputable section
namespace Majority
variable {I : Type}
variable {a b c d r s t k n h q l : ℕ}

namespace Pack
variable {p z : Pack} {u : ℕ}

structure Shape (p : Pack) (r s q l n : ℕ) : Prop where
  cap : p.size ≤ n
  valid : ∀ i, (p.word i |>.map Prod.fst).Nodup ∧
    (∀ j ∈ p.word i, r ≤ j.1 ∧ j.1 < s ∧ j.2 < q) ∧ l ≤ (p.word i).length

theorem Shape.mono (h : p.Shape r s q l n) (lo : a ≤ r) (hi : s ≤ b) (cols : q ≤ c)
    (short : d ≤ l) (long : n ≤ k) : p.Shape a b c d k := by
  refine ⟨h.cap.trans long,?_⟩
  intro i
  obtain ⟨ok,inside,low⟩ := h.valid i
  refine ⟨ok,?_,short.trans low⟩
  intro j hj
  obtain ⟨x,y,z⟩ := inside _ hj
  exact ⟨lo.trans x,y.trans_le hi,z.trans_le cols⟩

theorem shape_zero : zero.Shape r s q l n :=
  ⟨by change Fintype.card Empty ≤ _;simp,fun i => Empty.elim i⟩

theorem shape_one : one.Shape r s q 0 1 :=
  ⟨by change Fintype.card Unit ≤ _;simp,by intro; simp [one]⟩

theorem shape_atom (r a : ℕ) : (atom (r,a)).Shape r (r+1) (a+1) 1 1 :=
  ⟨by change Fintype.card Unit ≤ _;simp,by intro; simp [atom]⟩

theorem Shape.scale (h : p.Shape r s q l n) (a : ℚ) :
    (p.scale a).Shape r s q l n := ⟨h.cap,h.valid⟩

theorem Shape.plus (h : p.Shape r s q l n) (g : z.Shape r s q l k) :
    (p.plus z).Shape r s q l (n+k) := by
  constructor
  · change Fintype.card (p.Index ⊕ z.Index) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add h.cap g.cap
  · rintro (i|j)
    · exact h.valid i
    · exact g.valid j

theorem Shape.minus (h : p.Shape r s q l n) (g : z.Shape r s q l k) :
    (p.minus z).Shape r s q l (n+k) := h.plus (g.scale _)

theorem Shape.times (h : p.Shape r s q l n) (g : z.Shape s t q d k) (rs : r ≤ s) (st : s ≤ t) :
    (p.times z).Shape r t q (l+d) (n*k) := by
  constructor
  · change Fintype.card (p.Index × z.Index) ≤ _
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul h.cap g.cap
  · rintro ⟨i,j⟩
    obtain ⟨ok,inside,low⟩ := h.valid i
    obtain ⟨ok',inside',low'⟩ := g.valid j
    change ((p.word i ++ z.word j).map Prod.fst).Nodup ∧
      (∀ x ∈ p.word i ++ z.word j, r ≤ x.1 ∧ x.1 < t ∧ x.2 < q) ∧
        l + d ≤ (p.word i ++ z.word j).length
    simp only [List.map_append,List.nodup_append,List.mem_append,List.length_append]
    refine ⟨⟨ok,ok',?_⟩,?_,Nat.add_le_add low low'⟩
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact ne_of_lt ((inside a ha).2.1.trans_le (inside' b hb).1)
    · intro x hx
      rcases hx with hx|hx
      · obtain ⟨a,b,c⟩ := inside x hx
        exact ⟨a,b.trans_le st,c⟩
      · obtain ⟨a,b,c⟩ := inside' x hx
        exact ⟨by omega,b,c⟩

theorem shape_many [Fintype I] {p : I → Pack} (cost : I → ℕ)
    (h : ∀ i, (p i).Shape r s q l (cost i)) :
    (many p).Shape r s q l (∑ i, cost i) := by
  constructor
  · change Fintype.card (Σ i, (p i).Index) ≤ _
    rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => (h i).cap
  · rintro ⟨i,j⟩
    exact (h i).valid j

theorem shape_chain {p : Fin n → Pack} (low : Fin n → ℕ)
    (h : ∀ i, (p i).Shape (r+i.val) (r+i.val+1) q (low i) 2) :
    (chain n p).Shape r (r+n) q (∑ i, low i) (2^n) := by
  induction n generalizing r with
  | zero => simpa [chain] using (shape_one (r:=r) (s:=r) (q:=q))
  | succ n ih =>
    have ht := h 0
    have u := ih (p := fun i => p i.succ) (r:=r+1) (fun i => low i.succ)
      (fun i => by simpa only [Fin.val_succ,show r+1+i.val = r+(i.val+1) by omega] using h i.succ)
    rw [Fin.sum_univ_succ,chain,pow_succ',show r+(n+1)=r+1+n by omega]
    exact ht.times u (by simp) (by omega)
end Pack
end Majority
end
end Sharp

/-! # Majority and its complementary pairs -/
namespace Sharp
open Finset
noncomputable section
namespace Majority

variable {a b r n h : ℕ}
open Pack

abbrev Signs (n : ℕ) := Fin n → Bool

def rev (n : ℕ) : Signs n ≃ Signs n where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv := by intro w; funext i; simp
  right_inv := by intro w; funext i; simp

def negs (w : Signs n) := ∑ i, if w i then (1:ℕ) else 0

def vote (w : Signs n) : ℚ :=
  if 2*negs w < n then 1 else if n < 2*negs w then -1 else 0

theorem complement (w : Signs n) : negs (rev n w) + negs w = n := by
  unfold negs
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, (1:ℕ) := by
      apply sum_congr rfl
      intro i _
      cases h : w i <;> simp [rev,h]
    _ = _ := by simp

theorem vote_rev (w : Signs n) : vote (rev n w) = -vote w := by
  have h := complement w
  unfold vote
  split_ifs <;> first | omega | norm_num

theorem vote_low (w : Signs n) (h : vote w ≠ 1) : (n+1)/2 ≤ negs w := by
  have hn : ¬2*negs w < n := fun p => h (by simp [vote,p])
  omega

def select (z : Letter) (b : Bool) : Pack :=
  (if b then one.minus (atom z) else one.plus (atom z)).scale (1/2)

def erase (z : Letter) (b : Bool) : Pack :=
  if b then (atom z).scale (1/2) else one.minus ((atom z).scale (1/2))

def mainTerm (r a : ℕ) (w : Signs n) : Pack :=
  chain n fun i => select (r+i.val,a) (w i)

def errorTerm (r a : ℕ) (w : Signs n) : Pack :=
  chain n fun i => erase (r+i.val,a) (w i)

def major (r n a : ℕ) : Pack :=
  many fun w : Signs n => (mainTerm r a w).scale (vote w)

def tail (r n a : ℕ) : Pack :=
  many fun w : Signs n =>
    if vote w = 1 then zero else (errorTerm r a w).scale (vote w - 1)

theorem select_shape (r a : ℕ) (b : Bool) : (select (r,a) b).Shape r (r+1) (a+1) 0 2 := by
  have h := (shape_atom r a).mono le_rfl le_rfl le_rfl (Nat.zero_le _) le_rfl
  cases b
  · exact (shape_one.plus h).scale _
  · exact (shape_one.minus h).scale _

theorem erase_shape (r a : ℕ) (b : Bool) :
    (erase (r,a) b).Shape r (r+1) (a+1) (if b then 1 else 0) 2 := by
  cases b
  · exact shape_one.minus (((shape_atom r a).scale _).mono le_rfl le_rfl le_rfl (Nat.zero_le _) le_rfl)
  · exact ((shape_atom r a).scale _).mono le_rfl le_rfl le_rfl le_rfl (by decide : 1 ≤ 2)

theorem cap (n : ℕ) : (∑ _ : Signs n, 2^n) = (4:ℕ)^n := by
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,smul_eq_mul,
    ← mul_pow]
  rfl

theorem major_shape (r n a : ℕ) :
    (major r n a).Shape r (r+n) (a+1) 0 (4^n) := by
  rw [← cap]
  refine shape_many (fun _ => 2^n) fun w => ?_
  have h := shape_chain (r := r) (p := fun i => select (r+i.val,a) (w i))
    (fun _ : Fin n => 0) (fun _ => select_shape ..)
  rw [sum_const_zero] at h
  exact h.scale _

theorem tail_shape (r n a : ℕ) :
    (tail r n a).Shape r (r+n) (a+1) ((n+1)/2) (4^n) := by
  rw [← cap]
  refine shape_many (fun _ => 2^n) fun w => ?_
  by_cases h : vote w = 1
  · simp only [h,ite_true];exact shape_zero
  rw [ite_eq_right h]
  have z : (errorTerm r a w).Shape r (r+n) (a+1) (negs w) (2^n) :=
    shape_chain _ (fun i => erase_shape _ _ (w i))
  exact (z.mono le_rfl le_rfl le_rfl (vote_low w h) le_rfl).scale _
end Majority
end
end Sharp

/-! # Evaluation of the majority expression with a common leading sign -/
namespace Sharp
open Finset
noncomputable section
namespace Majority
variable {R : Type} [Ring R] [Algebra ℚ R]
variable {a b r k n h : ℕ}
open Pack

def signed (k : ℕ → ℚ) (E : Letter → R) (z : Letter) := k z.2 • (1-E z)

theorem erase_total (z : Letter) (E : Letter → R) :
    (erase z true).val E + (erase z false).val E = 1 := by
  simp [erase]

theorem select_pos (k : ℕ → ℚ) (h : k a = 1) (b : Bool) (E : Letter → R) :
    (select (r,a) b).val (signed k E) = (erase (r,a) b).val E := by
  cases b <;> simp [select,erase,signed,h]
  module

theorem select_neg (k : ℕ → ℚ) (h : k a = -1) (b : Bool) (E : Letter → R) :
    (select (r,a) b).val (signed k E) = (erase (r,a) (!b)).val E := by
  cases b <;> simp [select,erase,signed,h]
  module
omit [Algebra ℚ R] in
theorem normalize (f : Fin n → Bool → R) (h : ∀ i, f i true + f i false = 1) :
    (∑ w : Signs n, (List.ofFn fun i => f i (w i)).prod) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (n:=n) (fun _ => Bool)).sum_comp,Fintype.sum_prod_type]
    simp only [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    have u := ih (fun i => f i.succ) (fun i => h i.succ)
    simp only [← mul_sum,u,mul_one,Fintype.sum_bool,h]

theorem error_total (r n a : ℕ) (E : Letter → R) :
    ∑ w : Signs n, (errorTerm r a w).val E = 1 := by
  simp only [errorTerm,val_chain]
  exact normalize (fun i b => (erase (r+i.val,a) b).val E) (fun _ => erase_total ..)

theorem tail_identity (r n a : ℕ) (E : Letter → R) :
    1 + (tail r n a).val E = ∑ w : Signs n, vote w • (errorTerm r a w).val E := by
  rw [← eq_sub_iff_add_eq',← error_total r n a E,← sum_sub_distrib,tail,val_many]
  apply sum_congr rfl
  intro w _
  by_cases h : vote w = 1
  · simp [h]
  simp [h,sub_smul]

theorem major_identity (r n a : ℕ) (k : ℕ → ℚ) (h : k a = 1 ∨ k a = -1) (E : Letter → R) :
    (major r n a).val (signed k E) = k a • (1 + (tail r n a).val E) := by
  rw [major,val_many,tail_identity]
  rcases h with h|h
  · rw [h,one_smul]
    apply sum_congr rfl
    intro w _
    simp only [val_scale,mainTerm,val_chain,select_pos k h,errorTerm]
  rw [h,← (rev n).sum_comp (fun w => vote w • (errorTerm r a w).val E),smul_sum]
  apply sum_congr rfl
  intro w _
  rw [val_scale,vote_rev,neg_one_smul,neg_smul,neg_neg]
  simp only [mainTerm,val_chain,select_neg k h,errorTerm,rev,Equiv.coe_fn_mk]

theorem major_empty (r a : ℕ) (E : Letter → R) : (major r 0 a).val E = 0 := by
  simp [major,vote,negs]
end Majority
end
end Sharp

/-! # A prefix decomposition by successive majority differences

The leading signs are evaluated at a fixed private frequency. Factors
from the successive intervals remain in their original matrix order. -/
namespace Sharp
open Finset
noncomputable section
namespace Majority
variable {R : Type} [Ring R] [Algebra ℚ R]
variable {a k h q : ℕ}
open Pack

def step (h a j : ℕ) : Pack :=
  (major (h-(j+1)) (j+1) a).minus (major (h-j) j a)

def stepTail (h a j : ℕ) : Pack :=
  (tail (h-(j+1)) (j+1) a).minus (tail (h-j) j a)

def good : ℕ → ℕ → Pack
  | _, 0 => one
  | h, q+1 => many fun j : Fin h => (good (h-(j.val+1)) q).times (step h q j.val)

def bad : ℕ → ℕ → Pack
  | _, 0 => zero
  | h, q+1 => (tail 0 h q).plus
      (many fun j : Fin h => (bad (h-(j.val+1)) q).times (stepTail h q j.val))

theorem step_val (h a j : ℕ) (k : ℕ → ℚ) (hk : k a = 1 ∨ k a = -1) (E : Letter → R) :
    (step h a j).val (signed k E) = k a • (stepTail h a j).val E := by
  rw [step,stepTail,val_minus,val_minus,major_identity _ _ _ k hk,major_identity _ _ _ k hk,
    ← smul_sub,add_sub_add_left_eq_sub]

theorem sum_step (h a : ℕ) (X : Letter → R) :
    ∑ j : Fin h, (step h a j.val).val X = (major 0 h a).val X := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (step h a j).val X)]
  simp only [step,val_minus]
  rw [sum_range_sub (fun j => (major (h-j) j a).val X) h,Nat.sub_self,major_empty,sub_zero]

theorem lift_one (p u : ℚ) (A B : R) :
    (p • (1+A)) * (u • B) = (p*u) • B + (p*u) • (A*B) := by
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,add_mul,one_mul,smul_add]

theorem identity (h q : ℕ) (k : ℕ → ℚ) (hk : ∀ a, k a = 1 ∨ k a = -1)
    (E : Letter → R) :
    (good h q).val (signed k E) = (∏ a ∈ range q, k a) • (1 + (bad h q).val E) := by
  induction q generalizing h with
  | zero => simp [good,bad]
  | succ q ih =>
    let p := ∏ a ∈ range q, k a
    have entry (j : Fin h) :
        ((good (h-(j.val+1)) q).times (step h q j.val)).val (signed k E) =
          p • (step h q j.val).val (signed k E) +
            (p*k q) • ((bad (h-(j.val+1)) q).times (stepTail h q j.val)).val E := by
      rw [val_times,ih,step_val _ _ _ k (hk q),lift_one,val_times,smul_smul]
    rw [good,val_many,bad,val_plus,val_many,prod_range_succ]
    simp_rw [entry]
    rw [sum_add_distrib,← smul_sum,← smul_sum,sum_step,major_identity _ _ _ k (hk q),
      smul_smul,← smul_add,add_assoc]
end Majority
end
end Sharp

/-! # Bounds for majority differences and surviving erasures -/
namespace Sharp
open Finset
noncomputable section
namespace Majority

variable {h q : ℕ}
open Pack

def count (h : ℕ) := 2*32^h

def cost (h j : ℕ) := count (h-(j+1)) * (4^(j+1) + 4^j)

theorem cost_step (h j : ℕ) : cost (h+1) (j+1) = 4*cost h j := by
  unfold cost
  rw [Nat.add_sub_add_right,pow_succ (4:ℕ) (j+1),pow_succ (4:ℕ) j]
  ring

theorem cost_sum (h : ℕ) :
    ∑ j : Fin h, cost h j.val ≤ 32^h := by
  rw [Fin.sum_univ_eq_sum_range (cost h)]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ']
    simp only [cost_step,← mul_sum]
    have base : cost (h+1) 0 = 10*32^h := by
      unfold cost count
      rw [Nat.add_sub_add_right,Nat.sub_zero]
      ring
    rw [base,pow_succ]
    omega

theorem step_shape (h q : ℕ) (j : Fin h) :
    (step h q j.val).Shape (h-(j.val+1)) h (q+1) 0 (4^(j.val+1)+4^j.val) := by
  exact ((major_shape (h-(j.val+1)) (j.val+1) q).mono le_rfl (by omega) le_rfl le_rfl le_rfl).minus
    ((major_shape (h-j.val) j.val q).mono (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem step_tail_shape (h q : ℕ) (j : Fin h) :
    (stepTail h q j.val).Shape (h-(j.val+1)) h (q+1) ((j.val+1)/2) (4^(j.val+1)+4^j.val) := by
  exact ((tail_shape (h-(j.val+1)) (j.val+1) q).mono le_rfl (by omega) le_rfl (by omega) le_rfl).minus
    ((tail_shape (h-j.val) j.val q).mono (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem good_shape (h q : ℕ) :
    (good h q).Shape 0 h q 0 (count h) := by
  induction q generalizing h with
  | zero =>
    rw [good]
    exact shape_one.mono le_rfl le_rfl le_rfl le_rfl
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  | succ q ih =>
    rw [good]
    have bound (j : Fin h) :
        ((good (h-(j.val+1)) q).times (step h q j.val)).Shape 0 h (q+1) 0 (cost h j.val) :=
      ((ih _).mono le_rfl le_rfl (Nat.le_succ _) le_rfl le_rfl).times
        (step_shape h q j) (by omega) (by omega)
    exact (shape_many _ bound).mono le_rfl le_rfl le_rfl le_rfl
      ((cost_sum h).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem bad_shape (h q : ℕ) :
    (bad h q).Shape 0 h q ((h+2-q)/2) (count h) := by
  induction q generalizing h with
  | zero => rw [bad]; exact shape_zero
  | succ q ih =>
    rw [bad]
    have bound (j : Fin h) :
        ((bad (h-(j.val+1)) q).times (stepTail h q j.val)).Shape 0 h (q+1)
          ((h+2-(q+1))/2) (cost h j.val) := by
      have smaller := ((ih (h-(j.val+1))).mono le_rfl le_rfl (Nat.le_succ _) le_rfl le_rfl).times
        (step_tail_shape h q j) (by omega) (by omega)
      exact smaller.mono le_rfl le_rfl le_rfl (by omega) le_rfl
    have first : (tail 0 h q).Shape 0 h (q+1) ((h+2-(q+1))/2) (32^h) :=
      (tail_shape 0 h q).mono le_rfl (by omega) le_rfl (by omega) (Nat.pow_le_pow_left (by decide) _)
    exact (first.plus (shape_many _ bound)).mono le_rfl le_rfl le_rfl le_rfl
      (by unfold count; have := cost_sum h; omega)

theorem many_erasures (q : ℕ) (i : (bad (2*q) q).Index) :
    q < 2*((bad (2*q) q).word i).length := by
  have p := ((bad_shape (2*q) q).valid i).2.2
  omega
end Majority
end
end Sharp

/-! # Assigning a word to distinct physical rows -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type} {n : ℕ}

namespace Majority
variable [DecidableEq I] {h q a n : ℕ}

structure Placement (I : Type) (h : ℕ) where
  row : ℕ → I
  inj : ∀ i j, i < h → j < h → row i = row j → i = j

def Placement.area (t : Placement I h) := (range h).image t.row

def Placement.sites (t : Placement I h) (w : Record) := (w.map fun z => t.row z.1).toFinset

def Placement.Fits (t : Placement I h) (w : Record) : Prop :=
  (w.map fun z => t.row z.1).Nodup ∧ ∀ z ∈ w, z.1 < h
omit [DecidableEq I] in
theorem Pack.Shape.fits {p : Pack} (hp : p.Shape 0 h q a n)
    (t : Placement I h) (i : p.Index) : t.Fits (p.word i) := by
  obtain ⟨u,b,_⟩ := hp.valid i
  refine ⟨?_,fun _ e => (b _ e).2.1⟩
  have hr : ∀ j ∈ (p.word i).map Prod.fst, j < h := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    exact (b _ hz).2.1
  have v := List.Nodup.map_on (f:=t.row) (fun _ e _ e' => t.inj _ _ (hr _ e) (hr _ e')) u
  simpa [Function.comp_def] using v

namespace Placement
variable {t : Placement I h} {w : Record}

theorem Fits.size (p : t.Fits w) : (t.sites w).card = w.length := by
  rw [sites,List.toFinset_card_of_nodup p.1,List.length_map]

theorem Fits.sub (p : t.Fits w) : t.sites w ⊆ t.area := by
  intro i hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact mem_image.mpr ⟨z.1,mem_range.mpr (p.2 z hz),rfl⟩

theorem size (t : Placement I h) : t.area.card = h := by
  rw [area,card_image_of_injOn (fun i hi j hj => t.inj i j (mem_range.mp hi) (mem_range.mp hj)),
    card_range]

theorem Fits.length (p : t.Fits w) : w.length ≤ h := by
  exact p.size.ge.trans ((card_le_card p.sub).trans t.size.le)

theorem Fits.columns (p : t.Fits w) :
    ∃ col : I → ℕ, ∀ z ∈ w, col (t.row z.1) = z.2 := by
  induction w with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons z w ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp p.1
    obtain ⟨col,hh⟩ := ih ⟨nd,fun i e => p.2 i (List.mem_cons_of_mem _ e)⟩
    refine ⟨Function.update col (t.row z.1) z.2,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    · have h' : t.row a.1 ≠ t.row z.1 := fun e => hne (List.mem_map.mpr ⟨a,h,e⟩)
      rw [Function.update_of_ne h',hh _ h]

theorem Fits.product [Fintype I] [Fintype X] [DecidableEq X] (p : t.Fits w)
    {col : I → ℕ} (hc : ∀ z ∈ w, col (t.row z.1) = z.2)
    (M : ℕ → Matrix X X ℚ) :
    read w (fun z => Sites.put (t.row z.1) (M z.2)) =
    tensor (fun i => if i ∈ t.sites w then M (col i) else 1) := by
  induction w with
  | nil => simp [read,sites,tensor_one]
  | cons z w ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp p.1
    have e := ih ⟨nd,fun i e => p.2 i (List.mem_cons_of_mem _ e)⟩
      (fun a h => hc a (List.mem_cons_of_mem _ h))
    unfold read at *
    rw [List.map_cons,List.prod_cons,e,← tensor_point,tensor_mul]
    apply congrArg tensor
    funext i
    by_cases hi : i = t.row z.1
    · subst i
      simp [sites,hne,hc z (by simp)]
    · simp only [sites,List.map_cons,List.toFinset_cons,mem_insert,hi,false_or,ite_false,one_mul]
      congr! 2
end Placement
end Majority
end
end Sharp

/-! # Expanding a product on the rows selected by one word -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {Y Z I : Type}

namespace Digit
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

abbrev Space (I Y Z : Type) := (I → Y) × (I → Z)
abbrev gather (I Y Z : Type) : (I → Y × Z) ≃ Space I Y Z :=
  Equiv.arrowProdEquivProdArrow I (fun _ => Y) (fun _ => Z)

def tray (M : I → Matrix (Y × Z) (Y × Z) ℚ) : Matrix (Space I Y Z) (Space I Y Z) ℚ :=
  Matrix.reindex (gather I Y Z) (gather I Y Z) (tensor M)

def slab (A : Finset I) (G : I → Y → Y → Matrix Z Z ℚ)
    (a b : Cut A Y) (i : I) : Matrix Z Z ℚ :=
  if hi : i ∈ A then G i (a ⟨i,hi⟩) (b ⟨i,hi⟩) else 1

def block (G : Y → Y → Matrix Z Z ℚ) : Matrix (Y × Z) (Y × Z) ℚ :=
  Matrix.of fun u v => G u.1 v.1 u.2 v.2
omit [Fintype Z] in
theorem expand (A : Finset I) (G : I → Y → Y → Matrix Z Z ℚ) :
    tray (fun i => if i ∈ A then block (G i) else 1) =
      ∑ a : Cut A Y, ∑ b : Cut A Y, part a b ⊗ₖ tensor (slab A G a b) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply,part_apply]
  rw [sum_eq_single (take A x)]
  · rw [sum_eq_single (take A y)]
    · simp only [tray,Matrix.reindex_apply,Matrix.submatrix_apply,gather,
        Equiv.arrowProdEquivProdArrow,tensor_apply,true_and]
      by_cases h : rest A x = rest A y
      · simp only [h,ite_true,one_mul]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ A
        · rw [ite_eq_left hi,slab,dite_eq_left hi]
          rfl
        · have eq : x i = y i := congrFun h ⟨i,hi⟩
          simp [hi,slab,Matrix.one_apply,eq]
      · simp only [h,ite_false,zero_mul]
        obtain ⟨⟨i,hi⟩,ne⟩ := Function.ne_iff.mp h
        change x i ≠ y i at ne
        apply prod_eq_zero (mem_univ i)
        simp [hi,ne]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp
variable {h : ℕ}
open Majority
def atRow (t : Placement I h) (M : ℕ → Matrix (Y × Z) (Y × Z) ℚ)
    (z : Letter) : Matrix (Space I Y Z) (Space I Y Z) ℚ :=
  Matrix.reindex (gather I Y Z) (gather I Y Z) (Sites.put (t.row z.1) (M z.2))

theorem atRow_read (t : Placement I h) (M : ℕ → Matrix (Y × Z) (Y × Z) ℚ)
    (w : Record) :
    read w (atRow t M) =
    Matrix.reindex (gather I Y Z) (gather I Y Z)
      (read w (fun z => Sites.put (t.row z.1) (M z.2))) := by
  induction w with
  | nil => simp only [Majority.read,List.map_nil,List.prod_nil,Matrix.reindex_apply,Matrix.submatrix_one_equiv]
  | cons z w ih =>
    unfold Majority.read at *
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih]
    simp only [atRow,Matrix.reindex_apply,Matrix.submatrix_mul_equiv]

theorem read_tray {t : Placement I h} {w : Record} (p : t.Fits w)
    {col : I → ℕ} (hc : ∀ z ∈ w, col (t.row z.1) = z.2)
    (M : ℕ → Matrix (Y × Z) (Y × Z) ℚ) :
    read w (atRow t M) = tray (fun i => if i ∈ t.sites w then M (col i) else 1) := by
  rw [atRow_read,p.product hc M]
  rfl
end Digit
end
end Sharp
