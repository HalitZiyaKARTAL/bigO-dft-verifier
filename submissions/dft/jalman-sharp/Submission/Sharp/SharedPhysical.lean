import Submission.Sharp.Paid

set_option autoImplicit false

set_option maxRecDepth 7000

/-! # Spectral requests for simultaneously applied chirps -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {X Y I J : Type} {l : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

def Characters (S : Spectrum X) (x : X → ℕ → Cube b) : Prop :=
  ∀ a z, S.Phase fun ξ => H (Fin b) (x ξ a) z

structure Request (J : Type) (S : Spectrum X) (C : Type) [Fintype C] (b : ℕ) (Z₀ : X → Sq C) where
  P : J → Sq C
  sparse : ∀ j, Sparse (P j) 1
  comm : ∀ j ξ, Commute (P j) (Z₀ ξ)
  x : J → X → ℕ → Cube b
  y : J → X → ℕ → Cube b
  px : ∀ j, Characters S (x j)
  py : ∀ j, Characters S (y j)

namespace Request
variable (r : Request J S C b Z₀)

def sign (q : ℕ) (j : J) (ξ : X) := chirp q (r.x j ξ) (r.y j ξ)
def K (q : ℕ) (j : J) := S.scalar (r.sign q j)
def aggregate (q : ℕ) (ξ : X) := ∑ j, r.sign q j ξ • r.P j
def target (q : ℕ) := ∑ j, r.P j ⊗ₖ r.K q j
omit [DecidableEq C] in
theorem realize (q : ℕ) : S.lift (r.aggregate q) = r.target q := by
  unfold aggregate target K
  rw [S.lift_sum (fun j ξ => r.sign q j ξ • r.P j)]
  simp_rw [Spectrum.lift_scaled]
end Request

structure Term (S : Spectrum X) (Z₀ : X → Sq C) (I Y : Type)
    [Fintype I] [Fintype Y] [DecidableEq I] (b : ℕ) where
  P : Sq C
  d : Sq (I → Y)
  A : Finset I
  k : I → Kind Y
  col : I → ℕ
  x : X → ℕ → Cube b
  y : X → ℕ → Cube b
  p_sparse : Sparse P 1
  d_sparse : Sparse d 1
  comm : ∀ ξ, Commute P (Z₀ ξ)
  clear : ∀ i, i ∉ A → k i = (none,none)
  px : Characters S x
  py : Characters S y

def Term.run (e : Term S Z₀ I Y b) (ξ : X) : Sq (Store C I Y b) :=
  atom e.P (rise e.A) e.d (moves e.k e.col (e.x ξ) (e.y ξ))
omit [DecidableEq C] in
theorem scale_sparse {P : Sq C} (h : Sparse P 1) (k : ℚ) : Sparse (k • P) 1 := by
  constructor
  · apply width.of_single
    intro i j l a b
    simp only [Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff] at a b
    exact h.rows.single _ _ _ a.2 b.2
  · apply width.of_single
    intro i j l a b
    change (k • P) j i ≠ 0 at a
    change (k • P) l i ≠ 0 at b
    simp only [Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff] at a b
    exact h.cols.single _ _ _ a.2 b.2
end Shared
end
end Sharp

/-! # Counting terms and selecting columns -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {Y I J : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q : ℕ}

structure Roster (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) where
  family : Family I (2*q)
  p : Pack
  cap : p.size ≤ Majority.count (2*q)
  fits : ∀ i j, (family.pick i).Fits (p.word j)

namespace Roster
def positive (f : Family I (2*q)) : Roster I q :=
  ⟨f,good (2*q) q,(good_shape (2*q) q).cap,fun _ _ => (good_shape (2*q) q).fits _ _⟩

def negative (f : Family I (2*q)) : Roster I q :=
  ⟨f,bad (2*q) q,(bad_shape (2*q) q).cap,fun _ _ => (bad_shape (2*q) q).fits _ _⟩
variable (r : Roster I q)

abbrev Job (J : Type) := J × r.family.Id × r.p.Index
def rows (u : r.Job J) := r.family.pick u.2.1
def sites (u : r.Job J) := (r.rows u).sites (r.p.word u.2.2)
def area (u : r.Job J) := (r.rows u).area
def weight (u : r.Job J) := r.p.weight u.2.2
def cols (u : r.Job J) := (r.fits u.2.1 u.2.2).columns.choose
omit [Fintype J] in
theorem locate (u : r.Job J) : ∀ z ∈ r.p.word u.2.2, r.cols u ((r.rows u).row z.1) = z.2 :=
  (r.fits u.2.1 u.2.2).columns.choose_spec
omit [Fintype J] in
theorem small (u : r.Job J) : (r.sites u).card ≤ 2*q :=
  ((r.fits u.2.1 u.2.2).size.le).trans (r.fits u.2.1 u.2.2).length
omit [Fintype J] in
theorem sub (u : r.Job J) : r.sites u ⊆ r.area u := (r.fits u.2.1 u.2.2).sub

theorem count (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q) :
    Fintype.card (r.Job J) ≤ 2^(14*q) := by
  unfold Job
  rw [Fintype.card_prod,Fintype.card_prod]
  apply (Nat.mul_le_mul few (Nat.mul_le_mul r.family.count r.cap)).trans
  unfold Majority.count
  rw [show (32:ℕ)=2^5 from rfl,←pow_mul,←pow_succ',←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

abbrev Main (J Y : Type) := Σ u : r.Job J, Cut (r.sites u) Y × Cut (r.sites u) Y
abbrev Arm (J Y : Type) := Σ u : r.Job J, Cut (r.sites u) Y
omit [DecidableEq Y] [Fintype J] in
theorem cut_card (size : Fintype.card Y = 2^32) (u : r.Job J) :
    Fintype.card (Cut (r.sites u) Y) ≤ 2^(64*q) := by
  unfold Cut
  rw [Fintype.card_fun,Fintype.card_coe,size,←pow_mul]
  have := r.small u
  exact Nat.pow_le_pow_right (by decide) (by omega)
omit [DecidableEq Y] in
theorem main_card (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q) (size : Fintype.card Y = 2^32) :
    Fintype.card (r.Main J Y) ≤ 2^(142*q) := by
  unfold Main
  rw [Fintype.card_sigma]
  have each (u : r.Job J) : Fintype.card (Cut (r.sites u) Y × Cut (r.sites u) Y) ≤
      2^(64*q)*2^(64*q) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (r.cut_card size u) (r.cut_card size u)
  apply (sum_le_sum fun j _ => each j).trans
  rw [sum_const,card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (r.count pq few)).trans
  rw [←pow_add,←pow_add,show 14*q+(64*q+64*q)=142*q by omega]
omit [DecidableEq Y] in
theorem arm_card (pq : 1 ≤ q) (few : Fintype.card J ≤ 2^q) (size : Fintype.card Y = 2^32) :
    Fintype.card (r.Arm J Y) ≤ 2^(142*q) := by
  unfold Arm
  rw [Fintype.card_sigma]
  apply (sum_le_sum fun u _ => r.cut_card size u).trans
  rw [sum_const,card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (r.count pq few)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pack (f : Family I (2*q)) (pq : 1 ≤ q) (room : q ≤ Fintype.card I)
    (few : Fintype.card J ≤ 2^q) (size : Fintype.card Y = 2^32) :
    Nonempty (Packing ((negative f).sites (J:=J)) Y) := by
  apply Packing.exists_pack Y size room ((negative f).count pq few)
  intro u
  rw [sites,rows,((negative f).fits u.2.1 u.2.2).size]
  exact many_erasures q u.2.2
end Roster
end Shared
end
end Sharp

/-! # The three groups of allowed terms -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 200000

variable {X Y I J : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

def total {L : Type} [Fintype L] (e : L → Term S Z₀ I Y b) (ξ : X) :=
  ∑ i, (e i).run ξ

namespace Roster
variable (r : Roster I q) (a : Request J S C b Z₀)

def direct (z : r.Main J Y) : Term S Z₀ I Y b where
  P := gain z.2.1 z.2.2 • (r.weight z.1 • a.P z.1.1)
  d := part z.2.1 z.2.2
  A := r.area z.1
  k := plan z.2.1 z.2.2
  col := r.cols z.1
  x := a.x z.1.1
  y := a.y z.1.1
  p_sparse := scale_sparse (scale_sparse (a.sparse _) _) _
  d_sparse := part_sparse _ _
  comm ξ := ((a.comm _ ξ).smul_left _).smul_left _
  clear _ h := dite_eq_right (fun hi => h (r.sub z.1 hi))
  px := a.px _
  py := a.py _
variable (p : Packing (r.sites (J:=J)) Y)

def spread (z : r.Arm J Y) : Term S Z₀ I Y b where
  P := 1
  d := send p z.1 z.2
  A := r.area z.1
  k := single z.2
  col := r.cols z.1
  x := a.x z.1.1
  y := a.y z.1.1
  p_sparse := Sparse.one
  d_sparse := send_sparse _ _ _
  comm _ := Commute.one_left _
  clear _ h := dite_eq_right (fun hi => h (r.sub z.1 hi))
  px := a.px _
  py := a.py _

def collect (z : r.Arm J Y) : Term S Z₀ I Y b :=
  { r.spread a p z with
    d := back p z.1 z.2
    d_sparse := back_sparse _ _ _ }

def mul (ξ : X) (u : r.Job J) := r.weight u • (a.sign q u.1 ξ • a.P u.1)

def fx (ξ : X) (u : r.Job J) (d : Cut (r.sites u) Y) :=
  moves (single d) (r.cols u) (a.x u.1 ξ) (a.y u.1 ξ)

def center (ξ : X) := middle p r.area (r.mul a ξ) (Mem I Y b)

theorem packed (ξ : X) :
    total (r.collect a p) ξ * r.center a p ξ * total (r.spread a p) ξ =
    correction r.area (r.mul a ξ) (r.fx (Y:=Y) a ξ) := by
  unfold total
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact sandwich p r.area (r.mul a ξ) (r.fx a ξ)
end Roster
end Shared
end
end Sharp

/-! # Row groups commute because a repeated marker kills either product -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {Y I : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [Fintype I]
    [DecidableEq I]

def restrict (A : Finset I) (M : I → Sq Y) (i : I) : Sq Y :=
  if i ∈ A then M i else 1

theorem tensor_restrict (A B : Finset I) (M : I → Sq Y) (d : Disjoint A B) :
    tensor (restrict A M) * tensor (restrict B M) = tensor (restrict (A ∪ B) M) := by
  rw [tensor_mul]
  apply congrArg tensor
  funext i
  by_cases a : i ∈ A
  · simp [restrict,a,disjoint_left.mp d a]
  · simp [restrict,a]

theorem restrict_comm {A B : Finset I} (d : Disjoint A B) (M N : I → Sq Y) :
    Commute (tensor (restrict A M)) (tensor (restrict B N)) := by
  change _*_=_*_
  rw [tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  by_cases a : i ∈ A
  · simp [restrict,a,disjoint_left.mp d a]
  · simp [restrict,a]

theorem rise_kill {A B : Finset I} (d : ¬ Disjoint A B) : rise A * rise B = 0 := by
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp d
  rw [rise,rise,tensor_mul]
  ext x y
  apply prod_eq_zero (mem_univ i)
  simp [hi,hj,Esq]

def action (C D : Type) [DecidableEq C] [DecidableEq D] (A : Finset I) (M : I → Sq Y) :=
  atom (1 : Sq C) (rise A) (1 : Sq D) (tensor (restrict A M))

theorem action_mul [Fintype D] [DecidableEq D] (A B : Finset I) (M : I → Sq Y)
    (d : Disjoint A B) :
    action C D A M * action C D B M = action C D (A ∪ B) M := by
  have eq : rise A * rise B = rise (A ∪ B) := tensor_restrict A B (fun _ => E) d
  rw [action,action,action,atom_mul,one_mul,one_mul,eq,tensor_restrict A B M d]

theorem action_comm [Fintype D] [DecidableEq D] (A B : Finset I) (M N : I → Sq Y) :
    Commute (action C D A M) (action C D B N) := by
  by_cases d : Disjoint A B
  · exact atom_comm (Commute.refl _) (restrict_comm d (fun _ => E) (fun _ => E))
      (Commute.refl _) (restrict_comm d M N)
  · change _*_=_*_
    have d' : ¬ Disjoint B A := fun u => d u.symm
    rw [action,action,atom_mul,atom_mul,rise_kill d,rise_kill d']
    simp [atom]
end Shared
end
end Sharp

/-! # Splitting the row product by cell pair -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

namespace Term
variable (e g : Term S Z₀ I Y b)

def selected (s : Finset (Kind Y)) := e.A.filter fun i => e.k i ∈ s

def mat (ξ : X) := movement e.k e.col (e.x ξ) (e.y ξ)

def group (s : Finset (Kind Y)) (ξ : X) : Sq (Store C I Y b) :=
  action C (I → Y) (e.selected s) (e.mat ξ)

def head : Sq (Store C I Y b) :=
  atom e.P (1 : Sq (Bits I)) e.d (1 : Sq (Mem I Y b))

theorem groups_comm (s t : Finset (Kind Y)) (ξ : X) :
    Commute (e.group s ξ) (g.group t ξ) :=
  action_comm _ _ (e.mat ξ) (g.mat ξ)

theorem head_comm (s : Finset (Kind Y)) (ξ : X) :
    Commute e.head (g.group s ξ) :=
  atom_comm (.one_right _) (.one_left _) (.one_right _) (.one_left _)

theorem group_empty (ξ : X) : e.group ∅ ξ = 1 := by
  unfold group selected action Shared.restrict rise
  simp [tensor_one,atom_one]

theorem product (ξ : X) : e.head * e.group univ ξ = e.run ξ := by
  have all : e.selected univ = e.A := by simp [selected]
  have eq : restrict e.A (e.mat ξ) = e.mat ξ := by
    funext i
    by_cases a : i ∈ e.A
    · simp [restrict,a]
    · simp [restrict,mat,movement,e.clear i a,a,tick]
  rw [head,group,action,all,eq,atom_mul,one_mul,mul_one,mul_one,one_mul]
  rfl

theorem group_insert {s : Finset (Kind Y)} {k : Kind Y} (ne : k ∉ s) (ξ : X) :
    e.group (insert k s) ξ = e.group {k} ξ * e.group s ξ := by
  have eq : e.selected (insert k s) = e.selected {k} ∪ e.selected s := by
    ext i
    simp [selected,and_or_left]
  have d : Disjoint (e.selected {k}) (e.selected s) := by
    apply disjoint_left.mpr
    intro i a b
    have x := mem_singleton.mp (mem_filter.mp a).2
    exact ne (x ▸ (mem_filter.mp b).2)
  rw [group,group,group,eq,action_mul _ _ _ d]
end Term
end Shared
end
end Sharp

/-! # Common diagonalization of every term using the same cell pair -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {q h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

def base (C I : Type) [DecidableEq C] [Fintype I] [DecidableEq I] (b : ℕ)
    (k : Kind Y) : Sq (Store C I Y b) :=
  atom (1 : Sq C) (1 : Sq (Bits I)) (1 : Sq (I → Y)) (common k.1 k.2 b I)

def factor (I : Type) [Fintype I] (b : ℕ) : ℚ := 2^(Fintype.card I * b)

theorem base_square (k : Kind Y) :
    base C I b k * base C I b k = factor I b • (1 : Sq (Store C I Y b)) := by
  rw [base,atom_mul,one_mul,one_mul,one_mul,common_square]
  simp only [factor,atom,Matrix.kronecker_smul,Matrix.one_kronecker_one]
omit [Fintype Y] in
theorem diag_pattern (d : X → Y → ℚ) (h : ∀ y, S.Phase fun ξ => d ξ y) :
    S.Pattern (fun ξ => Matrix.diagonal (d ξ)) := by
  constructor
  · intro y z
    by_cases e : y=z
    · subst z; simp only [Matrix.diagonal_apply_eq];exact h y
    · simp only [Matrix.diagonal_apply_ne _ e]; exact .const _ _
  · intro y z u i j p q
    simp [Matrix.diagonal_apply] at p q
    exact p.1.symm.trans q.1
  · intro y z u i j p q
    simp [Matrix.diagonal_apply] at p q
    exact p.1.trans q.1.symm

theorem restrict_pattern (A : Finset I) (M : X → I → Sq Y)
    (h : ∀ i, S.Pattern (fun ξ => M ξ i)) :
    S.Pattern (fun ξ => tensor (restrict A (M ξ))) := by
  apply Spectrum.Pattern.tensor (M:=fun i ξ => restrict A (M ξ) i)
  intro i
  by_cases a : i ∈ A
  · simp only [restrict,a,ite_true]
    exact h i
  · simp only [restrict,ite_eq_right a]
    exact .const _ _ Sparse.one

namespace Term
variable (e : Term S Z₀ I Y b)

def diag (k : Kind Y) (ξ : X) (i : I) : Sq (Bank Y b) :=
  Matrix.diagonal (hue k.1 k.2 (e.x ξ (e.col i)) (e.y ξ (e.col i)))

def dye (k : Kind Y) (ξ : X) : Sq (Store C I Y b) :=
  action C (I → Y) (e.selected {k}) (e.diag k ξ)

theorem dye_pattern (k : Kind Y) : S.Pattern (e.dye k) := by
  apply Spectrum.Pattern.kron (.const _ _ Sparse.one)
  apply Spectrum.Pattern.kron (.const _ _ (rise_sparse _))
  apply Spectrum.Pattern.kron (.const _ _ Sparse.one)
  apply restrict_pattern (e.selected {k}) (e.diag k)
  intro i
  exact diag_pattern _ (Cell.phase (e.px _) (e.py _) k.1 k.2)

theorem change (k : Kind Y) (ξ : X) :
    e.group {k} ξ * base C I b k = base C I b k * e.dye k ξ := by
  unfold group base dye action
  simp only [atom_mul,mul_one,one_mul]
  apply congrArg (atom _ _ _)
  rw [common,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  by_cases a : i ∈ e.selected {k}
  · have eq : e.k i = k := mem_singleton.mp (mem_filter.mp a).2
    simp only [restrict,a,ite_true,mat,movement,eq,diag,Cell.diagonalize]
  · simp [restrict,a]
end Term
end Shared
end
end Sharp

/-! # The ordered sum of a bounded number of groups -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X : Type} {m : ℕ}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker
variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L] [Fintype X] [DecidableEq X]

structure Groups (L D X : Type) [Fintype X] [DecidableEq D] where
  head : L → Sq X
  pieces : Finset D → L → Sq X
  left : ∀ i j s, Commute (head i) (pieces s j)
  separate : ∀ i j k s, Commute (pieces {k} i) (pieces s j)
  product : ∀ i k s, k ∉ s → pieces (insert k s) i = pieces {k} i * pieces s i

namespace Groups
variable (g : Groups L D X)

def run (i : L) := g.head i * g.pieces univ i
variable {g}

theorem step (m : ℕ) : 4*(3+20^m)+3 ≤ 20^(m+1) := by
  rw [pow_succ]
  have : 0 < (20:ℕ)^m := Nat.pow_pos (by decide)
  omega
end Groups
end Shared
end
end Sharp

/-! # Priced leaves in the original coordinate system -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {h b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {L : Type} [Fintype L]

abbrev Room (C I Y : Type) (b : ℕ) (X : Type) := Store C I Y b × X

def control (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (b : ℕ) (R : Sq C) : Sq (Store C I Y b) :=
  atom R (1 : Sq (Bits I)) (1 : Sq (I → Y)) (1 : Sq (Mem I Y b))

def refOp (S : Spectrum X) (Z₀ : X → Sq C) (I Y : Type) [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] (b : ℕ) :=
  S.lift (fun ξ => control I Y b (Z₀ ξ))

def changeOp (S : Spectrum X) (C I : Type) [DecidableEq C] [Fintype I] [DecidableEq I]
    (b : ℕ) (k : Kind Y) : Sq (Room C I Y b X) :=
  S.lift (fun _ => base C I b k)

theorem changeSq (k : Kind Y) :
    changeOp S C I b k * changeOp S C I b k = factor I b • 1 := by
  rw [changeOp, Spectrum.lift_const,←Matrix.mul_kronecker_mul,base_square,one_mul,
    Matrix.smul_kronecker,Matrix.one_kronecker_one]

namespace Term
variable (e : Term S Z₀ I Y b)

omit [DecidableEq C] in
theorem head_sp : Sparse (S.lift (fun _ => e.head)) 1 := by
  rw [Spectrum.lift_const]
  exact (e.p_sparse.kron (Sparse.one.kron (e.d_sparse.kron Sparse.one))).kron Sparse.one
omit [DecidableEq C] in
theorem head_ref : Commute (S.lift (fun _ => e.head)) (refOp S Z₀ I Y b) := by
  apply Spectrum.lift_comm
  intro ξ
  exact atom_comm (e.comm ξ) (.refl _) (.one_right _) (.refl _)

theorem dye_ref (k : Kind Y) : Commute (S.lift (e.dye k)) (refOp S Z₀ I Y b) := by
  apply Spectrum.lift_comm
  intro ξ
  exact atom_comm (.one_left _) (.one_right _) (.refl _) (.one_right _)

theorem conjugate (k : Kind Y) :
    S.lift (e.group {k}) * changeOp S C I b k =
    changeOp S C I b k * S.lift (e.dye k) := by
  unfold changeOp
  rw [←Spectrum.lift_mul,←Spectrum.lift_mul]
  exact congrArg S.lift (funext fun ξ => e.change k ξ)
end Term

def assemble (E : L → Term S Z₀ I Y b) : Groups L (Kind Y) (Room C I Y b X) where
  head j := S.lift (fun _ => (E j).head)
  pieces s j := S.lift ((E j).group s)
  left i j s := S.lift_comm _ _ fun ξ => (E i).head_comm (E j) s ξ
  separate i j k s := S.lift_comm _ _ fun ξ => (E i).groups_comm (E j) {k} s ξ
  product i k s h := by
    rw [←Spectrum.lift_mul]
    exact congrArg S.lift (funext fun ξ => (E i).group_insert h ξ)

theorem assembled (E : L → Term S Z₀ I Y b) :
    (∑ i, (assemble E).run i) = S.lift (total E) := by
  unfold total
  rw [S.lift_sum (fun i => (E i).run)]
  apply sum_congr rfl
  intro i _
  simp only [Groups.run,assemble,←Spectrum.lift_mul]
  exact congrArg S.lift (funext fun ξ => (E i).product ξ)
end Shared
end
end Sharp
