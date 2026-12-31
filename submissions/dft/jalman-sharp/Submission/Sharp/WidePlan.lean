import Submission.Sharp.CutHetero
import Submission.Sharp.CCircuit

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Parallel circuits with dependent axes -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I W : Type} {n p m : ℕ}
variable {ζ : ℂ} {T : I → Type} [DecidableEq I]

def bulk (A : ∀ i, Square (T i × W)) : Square ((Σ i, T i) × W) :=
  Matrix.of fun x y =>
    if h : x.1.1 = y.1.1 then A x.1.1 (x.1.2,x.2) (h.symm ▸ y.1.2,y.2) else 0

@[simp] theorem bulk_same (A : ∀ i, Square (T i × W)) (i : I) (x y : T i) (u v : W) :
    bulk A (⟨i,x⟩,u) (⟨i,y⟩,v) = A i (x,u) (y,v) := by simp [bulk]

@[simp] theorem bulk_other (A : ∀ i, Square (T i × W)) (i j : I) (x : T i) (y : T j)
    (u v : W) (e : i ≠ j) : bulk A (⟨i,x⟩,u) (⟨j,y⟩,v) = 0 := by simp [bulk,e]
variable [Fintype I] [∀ i, Fintype (T i)] [Fintype W]

theorem bulk_stack (A : ∀ i, Square (T i × W)) (B : ∀ i, Matrix (T i × W) (X × W) ℂ) :
    bulk A * stack B = stack fun i => A i * B i := by
  ext ⟨⟨i,x⟩,u⟩ y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ _)]
  · simp [stack,Matrix.mul_apply,Fintype.sum_prod_type]
  intro j _ ne
  simp [bulk_other _ _ _ _ _ _ _ ne.symm]

theorem bulk_gates (A : ∀ i, Square (T i × W)) (g : I → ℕ)
    (p : ∀ i, CCircuit ζ (A i) (g i) n) :
    CCircuit ζ (bulk A) (∑ i, g i) n := by
  intro V _ _ v
  let u := fun i (x : T i × W) => v (⟨i,x.1⟩,x.2)
  refine (CMake.all univ (fun i => Set.range (act (A i) (u i))) g
    (fun i _ => (p i V (u i)).input ?_)).output ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨⟨⟨i,x⟩,w⟩,rfl⟩
  refine ⟨i,mem_univ _,(x,w),?_⟩
  simp only [act,Fintype.sum_prod_type,Fintype.sum_sigma]
  symm
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [u]
  intro j _ ne
  simp [bulk_other _ _ _ _ _ _ _ ne.symm]

theorem bulk_cost (A : ∀ i, Square (T i × W))
    (p : ∀ i, CCircuit ζ (A i) (Fintype.card (T i × W)*m) n) :
    CCircuit ζ (bulk A) (Fintype.card ((Σ i, T i) × W)*m) n := by
  simpa only [Fintype.card_prod,Fintype.card_sigma,sum_mul] using bulk_gates A _ p
end
end Sharp.Abel.Wide

/-! # A sparse term and a sparse transfer through smaller registers -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I W : Type} {n p q k d m : ℕ}

structure Part (X W : Type) where
  light : Square (X × W)
  route : Link X W
  middle : Square (route.Core × W)

namespace Part
variable [Fintype W] {ζ : ℂ} {M : ℕ} {a : Part X W}

def size (a : Part X W) := a.route.size

def val (a : Part X W) := a.light + a.route.U * a.middle * a.route.V

structure Rated (ζ : ℂ) (M : ℕ) (a : Part X W) (n p k : ℕ) : Prop where
  direct : Cap ζ M a.light n p
  via : a.route.Good ζ n (M^p)
  compute : CCircuit ζ a.middle (Fintype.card (a.route.Core × W)*k) (M^p)

theorem Rated.grow (h : a.Rated ζ M n p k) (base : 3 ≤ M) (deg : n ≤ m) (hei : p ≤ q)
    (cost : k ≤ d) : a.Rated ζ M m q d :=
  ⟨h.direct.mono base deg hei,h.via.mono deg (cap_mono base hei),
    (h.compute.mono (Nat.mul_le_mul_left _ cost)).grow (cap_mono base hei)⟩
section
variable [Fintype I] [DecidableEq I]

def collect (A : I → Part X W) : Part X W where
  light := ∑ i, (A i).light
  route := Link.total fun i => (A i).route
  middle := bulk fun i => (A i).middle
omit [Fintype W] in
theorem size_collect (A : I → Part X W) :
    (collect A).size = ∑ i, (A i).size := Link.size_total _

theorem val_collect (A : I → Part X W) :
    (collect A).val = ∑ i, (A i).val := by
  let F := fun i => (A i).route.U
  let G := fun i => (A i).route.V
  let H := fun i => (A i).middle
  change (∑ i, (A i).light) + panel F * bulk H * stack G =
    ∑ i, ((A i).light + F i * H i * G i)
  simp only [sum_add_distrib,Matrix.mul_assoc,bulk_stack,panel_stack]

theorem Rated.collect {A : I → Part X W} {l : I → ℕ}
    (h : ∀ i, (A i).Rated ζ M (l i) p k)
    (base : 3 ≤ M) (num : Fintype.card I ≤ M) :
    (Part.collect A).Rated ζ M (∑ i, l i) (p+2) k :=
  ⟨⟨Thin.sum_le (fun i => (h i).direct.thin),
    cap_sum (fun i => (h i).direct.height) base num⟩,
    (Link.Good.total_le (fun i => (h i).via)).mono le_rfl (cap_mono base (by omega)),
    (bulk_cost (fun i => (A i).middle) (fun i => (h i).compute)).grow
      (cap_mono base (by omega))⟩
end
end Part
end
end Sharp.Abel.Wide

/-! # Carrying the unused axes between consecutive factors -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I W : Type} {n p : ℕ}
variable {ζ : ℂ}

def byLane (Y : Type) (X W : Type) : (X × Y) × W ≃ (X × W) × Y where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def lane (Y : Type) [DecidableEq Y] (A : Matrix (X × W) (I × W) ℂ) :
    Matrix ((X × Y) × W) ((I × Y) × W) ℂ :=
  (A ⊗ₖ (1 : Square Y)).submatrix (byLane Y X W) (byLane Y I W)

def head (X : Type) [DecidableEq X] (A : Matrix (Y × W) (I × W) ℂ) :
    Matrix ((X × Y) × W) ((X × I) × W) ℂ :=
  ((1 : Square X) ⊗ₖ A).submatrix (Equiv.prodAssoc X Y W) (Equiv.prodAssoc X I W)

theorem lane_apply [DecidableEq Y] (A : Matrix (X × W) (I × W) ℂ) (x y) :
    lane Y A x y = A (x.1.1,x.2) (y.1.1,y.2) * (1 : Square Y) x.1.2 y.1.2 := rfl

theorem head_apply [DecidableEq X] (A : Matrix (Y × W) (I × W) ℂ) (x y) :
    head X A x y = (1 : Square X) x.1.1 y.1.1 * A (x.1.2,x.2) (y.1.2,y.2) := rfl
section
variable [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype W]

omit [DecidableEq I] in
theorem head_mul (A : Matrix (X × W) (I × W) ℂ) (B : Matrix (I × W) (Z × W) ℂ) :
    head Y A * head Y B = head Y (A * B) := by
  rw [head,head,head,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.mul_one]
omit [Fintype Y] [DecidableEq Y] [Fintype I] [Fintype W] in
theorem head_as_lane [DecidableEq W] (T : Square Y) :
    head I (T ⊗ₖ (1 : Square W)) =
      ((1 : Square (I × W)) ⊗ₖ T).submatrix (byLane Y I W) (byLane Y I W) := by
  ext ⟨⟨i,x⟩,w⟩ ⟨⟨j,y⟩,v⟩
  simp [head_apply,byLane,Matrix.one_apply,mul_ite,ite_mul,←ite_and,and_comm]

theorem between [DecidableEq W] (A : Link X W) (T : Square Y) :
    lane Y A.U * head A.Core (T ⊗ₖ (1 : Square W)) * lane Y A.V =
      (A.val ⊗ₖ T).submatrix (byLane Y X W) (byLane Y X W) := by
  rw [head_as_lane,lane,lane,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rfl
end

theorem head_add (I : Type) [DecidableEq I] (A B : Matrix (X × W) (Y × W) ℂ) :
    head I (A + B) = head I A + head I B := by
  ext
  simp [head_apply,mul_add]

theorem byLane_sum [Fintype I] [DecidableEq W]
    (F : I → Link X W) [Fintype W] (T : Square Y)
    {A : Square X} (val : ∑ i, (F i).val = A ⊗ₖ (1 : Square W)) :
    ∑ i, ((F i).val ⊗ₖ T).submatrix (byLane Y X W) (byLane Y X W) =
      (A ⊗ₖ T) ⊗ₖ (1 : Square W) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,←sum_mul]
  have u := congrArg (fun C : Square (X × W) => C (byLane Y X W x).1 (byLane Y X W y).1) val
  simp only [Matrix.sum_apply] at u
  rw [u]
  exact mul_right_comm _ _ _
variable {A : Matrix (X × W) (Y × W) ℂ}

theorem lane_thin (I : Type) [DecidableEq I] (u : Thin A n) :
    Thin (lane I A) n := by
  rw [← mul_one n]
  refine Thin.of_supported (u.left.prod (Cover.eq I))
    ((u.right.prod (Cover.eq I)).sub (fun i j h => ⟨h.1,h.2.symm⟩)) ?_
  intro x y w v h
  rw [lane_apply] at h
  exact ⟨⟨w,v,left_ne_zero_of_mul h⟩,
    of_not_not (fun ne => right_ne_zero_of_mul h (Matrix.one_apply_ne ne))⟩

theorem head_thin (I : Type) [DecidableEq I] (u : Thin A n) :
    Thin (head I A) n := by
  rw [← one_mul n]
  refine Thin.of_supported ((Cover.eq I).prod u.left)
    (((Cover.eq I).prod u.right).sub (fun i j h => ⟨h.1.symm,h.2⟩)) ?_
  intro x y w v h
  rw [head_apply] at h
  exact ⟨of_not_not (fun ne => left_ne_zero_of_mul h (Matrix.one_apply_ne ne)),
    w,v,right_ne_zero_of_mul h⟩

theorem lane_bound (I : Type) [DecidableEq I] (u : CBound ζ A n) :
    CBound ζ (lane I A) n := (u.kron (CBound.one (t:=0))).submatrix _ _

theorem head_bound (I : Type) [DecidableEq I] (u : CBound ζ A n) :
    CBound ζ (head I A) n := by
  rw [← zero_add n]
  exact (CBound.one.kron u).submatrix _ _

theorem head_cost (I : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype W]
    {T : Square (X × W)} (u : CCircuit ζ T (Fintype.card (X × W)*n) p) :
    CCircuit ζ (head I T) (Fintype.card ((I × X) × W)*n) p := by
  let e := (Equiv.prodAssoc I X W).symm
  have h : CCircuit ζ (head I T) (Fintype.card I * (Fintype.card (X × W)*n)) p :=
    (u.copies I).reindex e e
  apply h.mono
  simp only [Fintype.card_prod,mul_assoc,le_refl]
end
end Sharp.Abel.Wide

/-! # Nesting one external axis around a second computation -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I W U : Type} {n p k m : ℕ}

namespace Part
variable {ζ : ℂ} {M : ℕ}

section
variable (I : Type) [Fintype I] [DecidableEq I]

def copies (a : Part X W) : Part (I × X) W where
  light := head I a.light
  route := {
    Core := I × a.route.Core
    U := head I a.route.U
    V := head I a.route.V
  }
  middle := head I a.middle

theorem size_copies (a : Part X W) :
    (a.copies I).size = Fintype.card I * a.size := Fintype.card_prod I a.route.Core

theorem val_copies [Fintype W] (a : Part X W) :
    (a.copies I).val = head I a.val := by
  refine Eq.trans ?_ (head_add I a.light _).symm
  apply congrArg (head I a.light + ·)
  exact ((congrArg (· * head I a.route.V) (head_mul a.route.U a.middle)).trans
    (head_mul (a.route.U * a.middle) a.route.V))

theorem Rated.copies [Fintype W] {a : Part X W} (h : a.Rated ζ M n p k) :
    (a.copies I).Rated ζ M n p k :=
  ⟨⟨head_thin I h.direct.thin,head_bound I h.direct.height⟩,
    ⟨head_thin I h.via.first,head_thin I h.via.second,head_bound I h.via.upper,
      head_bound I h.via.lower⟩,head_cost I h.compute⟩
end

section
variable [Fintype Y] [Fintype W]
  {R : Matrix (X × W) (Y × W) ℂ} {S : Matrix (Y × W) (X × W) ℂ}
  {a : Part Y W}

def surround (a : Part Y W) (R : Matrix (X × W) (Y × W) ℂ)
    (S : Matrix (Y × W) (X × W) ℂ) : Part X W where
  light := R * a.light * S
  route := {
    Core := a.route.Core
    U := R * a.route.U
    V := a.route.V * S
  }
  middle := a.middle

theorem val_surround : (a.surround R S).val = R * a.val * S := by
  change R*a.light*S + R*a.route.U*a.middle*(a.route.V*S) = R*(a.light+_)*S
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

theorem Rated.surround (h : a.Rated ζ M n p k) (u : Cap ζ M R m p)
    (v : Cap ζ M S m p) (base : 3 ≤ M) (vol : Fintype.card (Y × W) ≤ M) (pos : 1 ≤ m) :
    (a.surround R S).Rated ζ M (m*n*m) (p+4) k := by
  have bound := (cap_mono base (show max p p + 2 ≤ p+4 by omega))
  refine ⟨((u.mul h.direct base vol).mul v base vol).mono base le_rfl (by omega),
    ⟨(u.thin.mul h.via.first).mono (Nat.le_mul_of_pos_right _ pos),
      (h.via.second.mul v.thin).mono (by rw [mul_comm n]; exact Nat.le_mul_of_pos_right _ pos),
      (cap_mul u.height h.via.upper base vol).grow bound,
      (cap_mul h.via.lower v.height base vol).grow bound⟩,
    h.compute.grow (cap_mono base (by omega))⟩
end

section
variable [Fintype W] [Fintype Y] [DecidableEq Y] {a : Part Y W} {f : Link X W}

def branch (f : Link X W) (a : Part Y W) :=
  (a.copies f.Core).surround (lane Y f.U) (lane Y f.V)

theorem size_branch : (branch f a).size = f.size * a.size :=
  size_copies f.Core a

theorem val_branch [DecidableEq W] {T : Square Y}
    (h : a.val = T ⊗ₖ (1 : Square W)) :
    (branch f a).val = (f.val ⊗ₖ T).submatrix (byLane Y X W) (byLane Y X W) := by
  rw [branch,val_surround,val_copies,h,between]

theorem Rated.branch (h : a.Rated ζ M n p k) (u : f.Good ζ m (M^p))
    (base : 3 ≤ M) (vol : Fintype.card ((f.Core × Y) × W) ≤ M) (pos : 1 ≤ m) :
    (Part.branch f a).Rated ζ M (m*n*m) (p+4) k :=
  (h.copies f.Core).surround ⟨lane_thin Y u.first,lane_bound Y u.upper⟩
    ⟨lane_thin Y u.second,lane_bound Y u.lower⟩ base vol pos
end
end Part
end
end Sharp.Abel.Wide

/-! # Terminal cases of the nested product -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y W U : Type} {n p k : ℕ}

theorem thin_zero : Thin (0 : Matrix (X × W) (Y × W) ℂ) n := by
  constructor
  · exact fun x => ⟨∅,by simp,by simp [Uses]⟩
  · exact fun x => ⟨∅,by simp,by simp [Uses]⟩

theorem work_copies (W : Type) [DecidableEq W] [Fintype X] [Fintype Y]
    {A : Matrix X Y ℂ} (h : Sparse A n) :
    Thin (A ⊗ₖ (1 : Square W)) n := by
  refine Thin.of_supported (Cover.from_width h.1) (Cover.from_width h.2) ?_
  intro x y u v e
  exact left_ne_zero_of_mul e

namespace Part
variable {ζ : ℂ} {M : ℕ} (W : Type) [DecidableEq W]

def leaf (T : Square X) : Part X W where
  light := T ⊗ₖ 1
  route := { Core := Empty, U := 0, V := 0 }
  middle := 0

@[simp] theorem size_leaf (T : Square X) : (leaf W T).size = 0 := by
  change Fintype.card Empty = 0
  simp

@[simp] theorem val_leaf [Fintype W] (T : Square X) :
    (leaf W T).val = T ⊗ₖ (1 : Square W) := by
  simp +instances [leaf,val]

theorem rated_leaf [Fintype W] [Fintype X] {T : Square X}
    (h : Sparse T n) (u : CBound ζ T (M^p)) :
    (leaf W T).Rated ζ M n p k :=
  ⟨⟨work_copies W h,u.kron (CBound.one (t:=0))⟩,
    ⟨thin_zero,thin_zero,CBound.zero,CBound.zero⟩,
    (CCircuit.zero.mono (Nat.zero_le _)).grow (Nat.zero_le _)⟩
variable [Fintype X] [DecidableEq X]

def stop (T : Square X) : Part X W where
  light := 0
  route := { Core := X, U := 1, V := 1 }
  middle := T ⊗ₖ 1

@[simp] theorem size_stop (T : Square X) : (stop W T).size = Fintype.card X := rfl

@[simp] theorem val_stop [Fintype W] (T : Square X) :
    (stop W T).val = T ⊗ₖ (1 : Square W) := by
  simp +instances [stop,val]

theorem rated_stop [Fintype W] {T : Square X}
    (u : CCircuit ζ T (Fintype.card X*k) (M^p)) :
    (stop W T).Rated ζ M 1 p k := by
  refine ⟨⟨thin_zero,CBound.zero⟩,⟨Thin.one,Thin.one,CBound.one,CBound.one⟩,
    (u.copyRight W).mono ?_⟩
  change Fintype.card W * (Fintype.card X*k) ≤ Fintype.card (X × W)*k
  rw [Fintype.card_prod,mul_comm (Fintype.card X) (Fintype.card W),mul_assoc]
end Part

namespace Part
variable {ζ : ℂ} {M : ℕ}

def pull (a : Part X W) (e : Y ≃ X) : Part Y W where
  light := a.light.submatrix (Prod.map e id) (Prod.map e id)
  route := a.route.pull e
  middle := a.middle

theorem size_pull (a : Part X W) (e : Y ≃ X) : (a.pull e).size = a.size := rfl

theorem val_pull [Fintype W] (a : Part X W) (e : Y ≃ X) :
    (a.pull e).val = a.val.submatrix (Prod.map e id) (Prod.map e id) := by
  ext
  rfl

theorem val_pull_work [Fintype W] [DecidableEq W] {a : Part X W} (e : Y ≃ X) {T : Square X}
    (h : a.val = T ⊗ₖ (1 : Square W)) :
    (a.pull e).val = T.submatrix e e ⊗ₖ (1 : Square W) := by
  rw [val_pull,h]
  rfl

theorem Rated.pull [Fintype W] [Fintype Y] {a : Part X W}
    (h : a.Rated ζ M n p k) (e : Y ≃ X) : (a.pull e).Rated ζ M n p k :=
  ⟨⟨h.direct.thin.submatrix e e e.injective e.injective,h.direct.height.submatrix _ _⟩,
    h.via.pull e.injective,h.compute⟩
end Part
end
end Sharp.Abel.Wide

/-! # Degree and volume estimates for all cut positions -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {n b m : ℕ}
variable {f : Fin n → ℕ} {l t : ℕ}

theorem geometric (cap : ∀ i, f i * 2^i.val ≤ m) :
    ∑ i, f i ≤ 2*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have low : f 0 ≤ m := by simpa using cap 0
    rw [Fin.sum_univ_succ]
    have hi : ∑ i : Fin n, 2*f i.succ ≤ 2*m := by
      apply ih
      intro i
      rw [mul_comm 2,mul_assoc,← pow_succ']
      exact cap i.succ
    rw [← mul_sum] at hi
    omega

theorem geometric_half (cap : ∀ i, f i * 2^(i.val+1) ≤ m) :
    ∑ i, f i ≤ m := by
  have h : ∑ i, (2*f i) ≤ 2*m := geometric (f:=fun i => 2*f i) fun i => by
    rw [mul_comm 2,mul_assoc,← pow_succ']
    exact cap i
  rw [← mul_sum] at h
  omega

def allowance (b l t : ℕ) := 2^(3*strength*(b.sqrt+1)*(t+l+levels b+1))
def residue (b l t h : ℕ) := if h ≤ t then allowance b l (t-h) else 1
def portion (b l t h : ℕ) := degree b h * residue b l t h * degree b h

theorem portion_bound {h : ℕ} (hh : h ≤ levels b) :
    portion b l t h * 2^(h+1) ≤ allowance b (l+1) t := by
  have pos : 1 ≤ strength*(b.sqrt+1) :=
    Nat.mul_pos (by unfold strength; decide) (Nat.succ_pos _)
  have small : 2* (strength*(b.sqrt+1)*(h+1)) + (h+1) ≤ 3*strength*(b.sqrt+1)*(h+1) := by
    nlinarith only [Nat.le_mul_of_pos_left (h+1) pos]
  unfold portion residue degree allowance
  split
  next ht =>
    rw [← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have e : t+(l+1)+levels b+1 = (t-h+l+levels b+1)+(h+1) := by omega
    rw [e,mul_add (3*strength*(b.sqrt+1)) (t-h+l+levels b+1) (h+1)]
    omega
  next =>
    rw [mul_one,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact (by omega : _ ≤ 3*strength*(b.sqrt+1)*(h+1)).trans
      (Nat.mul_le_mul_left _ (by omega))

theorem portions_bound (b l t : ℕ) :
    ∑ i : Height b, portion b l t i.val ≤ allowance b (l+1) t :=
  geometric_half fun i => portion_bound (Nat.le_of_lt_succ i.isLt)

theorem volume_step {h x y u v : ℕ} (a : u*2^(8*h) ≤ 2^10*x)
    (c : v*2^(3*(t-h)) ≤ 2^(11*l)*y) :
    (u*v*2^(3*t))*2^h ≤ (2^10*x)*(2^(11*l)*y) := by
  rw [mul_assoc,← pow_add]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show 3*t+h ≤ 8*h + 3*(t-h) by omega))).trans
  rw [pow_add,mul_mul_mul_comm u v]
  exact Nat.mul_le_mul a c

theorem volume_sum {x y : ℕ} {u v : Height b → ℕ} (a : ∀ i, u i*2^(8*i.val) ≤ 2^10*x)
    (c : ∀ i, v i*2^(3*(t-i.val)) ≤ 2^(11*l)*y) :
    (∑ i, u i*v i)*2^(3*t) ≤ 2^(11*(l+1))*(x*y) := by
  rw [sum_mul]
  apply (geometric (fun i => volume_step (a i) (c i))).trans
  rw [show 11*(l+1) = 11*l+11 by omega,pow_add]
  exact (by ring : 2*(2^10*x*(2^(11*l)*y)) = 2^(11*l)*2^11*(x*y)).le
end
end Sharp.Abel.Wide

/-! # Disjoint factors and their direct circuits -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z L : Type} {n p b k d m : ℕ}
variable {ζ : ℂ} {M l t : ℕ}

inductive Chain (ζ : ℂ) (b M : ℕ) :
    {X : Type} → [Fintype X] → [DecidableEq X] → Square X → ℕ → Prop where
  | last {X : Type} [Fintype X] [DecidableEq X] {T : Square X}
      (s : Sparse T 1) (h : CBound ζ T M) : Chain ζ b M T 0
  | step {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Nonempty Y] [Fintype Z] [DecidableEq Z] {A : Square Y} {T : Square Z}
      {l : ℕ} (e : X ≃ Y × Z) (f : Expansion ζ b M A)
      (d : CCircuit ζ A (Fintype.card Y * 2^b) M) (u : Chain ζ b M T l) :
      Chain ζ b M ((A ⊗ₖ T).submatrix e e) (l+1)

def exponent (l : ℕ) := 11 + 6*l
def fare (b l : ℕ) := l * 2^b

theorem step_cost [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Square X} {T : Square Y} {u v : ℕ}
    (a : CCircuit ζ A (Fintype.card X * k) u)
    (c : CCircuit ζ T (Fintype.card Y * n) v) :
    CCircuit ζ (A ⊗ₖ T) (Fintype.card (X × Y) * (k+n)) (u+v) := by
  apply ((a.copyRight Y).mul (c.copies X)).mono (m:=Fintype.card (X × Y)*(k+n)) ?_ |>.of_eq
  · rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  · rw [Fintype.card_prod]
    exact (by ring : _ = _).le

theorem next_height (base : 3 ≤ M) : M+M^(exponent l) ≤ M^(exponent (l+1)) := by
  have m : M ≤ M^(exponent l) :=
    (pow_one M).ge.trans (cap_mono base (by unfold exponent; omega))
  apply (show M+M^(exponent l) ≤ 1*(M^(exponent l)+M^(exponent l)+1) by omega).trans
  exact (cap_height base (by omega : 1 ≤ M) _).trans (cap_mono base (by unfold exponent; omega))

theorem Chain.direct [Fintype X] [DecidableEq X] {T : Square X}
    (u : Chain ζ b M T l) (base : 3 ≤ M) :
    CCircuit ζ T (Fintype.card X * fare b l) (M^exponent l) := by
  induction u with
  | last s h =>
    exact ((s.hcheap h).mono (Nat.zero_le _)).grow
      ((pow_one M).ge.trans (cap_mono base (by unfold exponent; omega)))
  | step e f d u ih =>
    let p := (step_cost d ih).submatrix e e e.injective
    apply (p.grow (next_height base)).mono
    rw [Fintype.card_congr e,fare,fare,add_mul,one_mul,add_comm]

theorem Chain.axis [Fintype X] [Nonempty X] {T : Square X}
    (h : CBound ζ T M) (size : Fintype.card X ≤ 2^b) (L : Type)
    [Fintype L] [DecidableEq L] :
    CCircuit ζ ((1 : Square L) ⊗ₖ T) (Fintype.card (L × X)*2^b) M := by
  apply ((CCircuit.dense h).copies L).mono
  rw [Fintype.card_prod,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
end
end Sharp.Abel.Wide

/-! # Truncate nested products at their first excess height -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z : Type} {n b d : ℕ}
variable {ζ : ℂ} {M l t : ℕ}

def Enough (M b x : ℕ) := 2^10 * x * 2^b ≤ M

structure Supply (b M : ℕ) : Prop where
  room : Room b M
  count : Fintype.card (Height b) ≤ M

def Plan (ζ : ℂ) (b M : ℕ) [Fintype X] (T : Square X) (l t n : ℕ) :=
  ∃ a : Part X (Cube b), a.val = T ⊗ₖ (1 : Square (Cube b)) ∧
    a.size * 2^(3*t) ≤ 2^(11*l) * Fintype.card X ∧
    a.Rated ζ M n (exponent l) (fare b l)
section
variable [Fintype X] [Fintype Y] {T : Square X} {A : Square Y}

theorem Plan.base (s : Sparse T 1) (h : CBound ζ T M) (base : 3 ≤ M) :
    Plan ζ b M T 0 t (allowance b 0 t) := by
  refine ⟨Part.leaf _ T,Part.val_leaf _ _,by simp,
    Part.rated_leaf _ (s.mono (Nat.one_le_pow _ _ (by decide)))
      (h.grow ((pow_one M).ge.trans (cap_mono base (by unfold exponent; omega))))⟩

theorem Plan.pull (e : Y ≃ X) (h : Plan ζ b M T l t n) :
    Plan ζ b M (T.submatrix e e) l t n := by
  obtain ⟨a,val,sz,r⟩ := h
  exact ⟨a.pull e,Part.val_pull_work e val,
    by rw [Part.size_pull,Fintype.card_congr e]; exact sz,r.pull e⟩

theorem Plan.stop [DecidableEq X] (h : CCircuit ζ T (Fintype.card X * fare b l) (M^exponent l)) :
    Plan ζ b M T l 0 1 :=
  ⟨Part.stop _ T,Part.val_stop _ _,by
    rw [Part.size_stop,mul_zero,pow_zero,mul_one]
    exact Nat.le_mul_of_pos_left _ (by positivity),Part.rated_stop _ h⟩

theorem enough_core (w : Enough M b (Fintype.card (Y × X)))
    {f : Link Y (Cube b)} {i : ℕ}
    (s : f.size*2^(8*i) ≤ 2^10*Fintype.card Y) :
    Fintype.card ((f.Core × X) × Cube b) ≤ M := by
  unfold Enough at w
  rw [Fintype.card_prod,← mul_assoc] at w
  rw [Fintype.card_prod,Fintype.card_prod,Binary.card]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_right f.size (by positivity)).trans s))).trans w

theorem build_plan [DecidableEq X] (s : Supply b M) (f : Expansion ζ b M A)
    (w : Enough M b (Fintype.card (Y × X)))
    (c : ∀ i : Height b, Plan ζ b M T l (t-i.val) (residue b l t i.val)) :
    Plan ζ b M (A ⊗ₖ T) (l+1) t (allowance b (l+1) t) := by
  choose a val sz r using c
  let g := fun i => Part.branch (f.part i) (a i)
  refine ⟨Part.collect g,?_,?_,?_⟩
  · rw [Part.val_collect]
    exact (sum_congr rfl (fun i _ => Part.val_branch (f:=f.part i) (val i))).trans
      (byLane_sum f.part T f.exactSum)
  · rw [Part.size_collect,Fintype.card_prod]
    simp only [g,Part.size_branch]
    exact volume_sum (u:=fun i => (f.part i).size) (v:=fun i => (a i).size) f.small sz

  · have base := s.room.base
    have bnd (i : Height b) :
        (g i).Rated ζ M (portion b l t i.val) (exponent l+4) (fare b l) :=
      (r i).branch ((f.good i).mono le_rfl
        (cap_mono base (by unfold exponent;omega : 11 ≤ exponent l))) base
        (enough_core w (f.small i)) (Nat.one_le_pow _ _ (by decide))
    exact (Part.Rated.collect bnd base s.count).grow base (portions_bound _ _ _)
      (by unfold exponent; omega) (Nat.mul_le_mul_right _ (Nat.le_succ _))
end

theorem enough_tail [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z]
    (e : X ≃ Y × Z) (w : Enough M b (Fintype.card X)) :
    Enough M b (Fintype.card Z) := by
  unfold Enough at *
  rw [Fintype.card_congr e,Fintype.card_prod] at w
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Y))))).trans w

theorem Chain.plan [Fintype X] [DecidableEq X] {T : Square X}
    (u : Chain ζ b M T l) (s : Supply b M) (w : Enough M b (Fintype.card X)) (t : ℕ) :
    Plan ζ b M T l t (allowance b l t) := by
  induction u generalizing t with
  | last a c => exact Plan.base a c s.room.base
  | step e f d u ih =>
    apply Plan.pull e
    refine build_plan s f (by rw [← Fintype.card_congr e]; exact w) ?_
    intro i
    unfold residue
    split
    next => exact ih (enough_tail e w) _
    next hi =>
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
      exact Plan.stop (u.direct s.room.base)
end
end Sharp.Abel.Wide
