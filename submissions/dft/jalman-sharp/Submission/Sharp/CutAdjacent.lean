import Submission.Sharp.CBound
import Submission.Sharp.CutEngine

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # External degree with one shared register -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J W U : Type} {K : Type} {n p m : ℕ}

def Cover (r : X → Y → Prop) (n : ℕ) : Prop :=
  ∀ x, ∃ s : Finset Y, s.card ≤ n ∧ ∀ y, r x y → y ∈ s

namespace Cover
variable {r : X → Y → Prop} {s : X → Y → Prop} {t : Y → Z → Prop}

theorem le (h : Cover r n) (u : n ≤ p) : Cover r p := by
  intro x
  obtain ⟨F,e,a⟩ := h x
  exact ⟨F,e.trans u,a⟩

theorem sub (h : Cover r n) (u : ∀ x y, s x y → r x y) : Cover s n := by
  intro x
  obtain ⟨F,e,a⟩ := h x
  exact ⟨F,e,fun y w => a y (u x y w)⟩

theorem eq (X : Type) : Cover (@Eq X) 1 :=
  fun x => ⟨{x},by simp,fun _ e => mem_singleton.mpr e.symm⟩

theorem from_width [Fintype Y] [∀ x, DecidablePred (r x)]
    (h : ∀ x, (univ.filter (r x)).card ≤ n) : Cover r n :=
  fun x => ⟨_,h x,fun _ p => mem_filter.mpr ⟨mem_univ _,p⟩⟩

theorem to_width [Fintype Y] [∀ x, DecidablePred (r x)] (h : Cover r n)
    (x : X) : (univ.filter (r x)).card ≤ n := by
  obtain ⟨F,e,a⟩ := h x
  exact (card_le_card (fun y w => a y (mem_filter.mp w).2)).trans e

theorem mul (h : Cover r n) (u : Cover t p) :
    Cover (fun x z => ∃ y, r x y ∧ t y z) (n*p) := by
  classical
  intro x
  obtain ⟨F,e,a⟩ := h x
  choose G f c using u
  refine ⟨F.biUnion G,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun y (_ : y ∈ F) => f y)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ e
  · rintro z ⟨y,l,g⟩
    exact mem_biUnion.mpr ⟨y,a y l,c y z g⟩

theorem any [Fintype I] {R : I → X → Y → Prop} (h : ∀ i, Cover (R i) n) :
    Cover (fun x y => ∃ i, R i x y) (Fintype.card I*n) := by
  classical
  intro x
  choose G f c using fun i => h i x
  refine ⟨univ.biUnion G,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun i (_ : i ∈ univ) => f i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
  · rintro y ⟨i,e⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,c i y e⟩

theorem prod {u : I → J → Prop} (h : Cover r n) (g : Cover u p) :
    Cover (fun x y => r x.1 y.1 ∧ u x.2 y.2 : X × I → Y × J → Prop) (n*p) := by
  intro x
  obtain ⟨F,e,a⟩ := h x.1
  obtain ⟨G,f,c⟩ := g x.2
  exact ⟨F ×ˢ G,by rw [card_product]; exact Nat.mul_le_mul e f,
    fun y w => mem_product.mpr ⟨a _ w.1,c _ w.2⟩⟩

theorem pull [Fintype J] (h : Cover r n) (a : I → X) (c : J → Y)
    (inj : Function.Injective c) :
    Cover (fun i j => r (a i) (c j)) n := by
  intro i
  obtain ⟨F,e,t⟩ := h (a i)
  let G := univ.filter fun j => c j ∈ F
  have sub : G.image c ⊆ F := by
    intro y hy
    obtain ⟨j,w,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp w).2
  have cap := card_le_card sub
  rw [card_image_of_injective _ inj] at cap
  exact ⟨G,cap.trans e,fun _ p => mem_filter.mpr ⟨mem_univ _,t _ p⟩⟩

theorem full (X Y : Type) [Fintype Y] : Cover (fun _ : X => fun _ : Y => True) (Fintype.card Y) :=
  fun _ => ⟨univ,by rw [card_univ],fun _ _ => mem_univ _⟩
end Cover

/-- External support, forgetting both values of the common register. -/
def Uses [Zero K] (A : Matrix (X × W) (Y × W) K) (x : X) (y : Y) :=
  ∃ u v, A (x,u) (y,v) ≠ 0

structure Thin [Zero K] (A : Matrix (X × W) (Y × W) K) (n : ℕ) : Prop where
  left : Cover (Uses A) n
  right : Cover (fun y x => Uses A x y) n

namespace Thin
section
variable [Zero K] {A : Matrix (X × W) (Y × W) K}

theorem mono (u : Thin A n) (p : n ≤ m) : Thin A m :=
  ⟨u.left.le p,u.right.le p⟩

theorem of_supported {R : X → Y → Prop} (a : Cover R n)
    (c : Cover (fun y x => R x y) n)
    (u : ∀ x y w v, A (x,w) (y,v) ≠ 0 → R x y) :
    Thin A n := by
  have e (x y) : Uses A x y → R x y := by rintro ⟨w,v,h⟩; exact u x y w v h
  exact ⟨a.sub e,c.sub (fun y x => e x y)⟩

theorem subset {T : Type} [Zero T] {B : Matrix (X × U) (Y × U) T}
    (a : Thin A n) (u : ∀ x y, Uses B x y → Uses A x y) :
    Thin B n := ⟨a.left.sub u,a.right.sub (fun y x => u x y)⟩

theorem localMap {B : Matrix (X × W) (X × W) K}
    (u : ∀ x y w v, B (x,w) (y,v) ≠ 0 → x=y) : Thin B 1 :=
  of_supported (Cover.eq X) ((Cover.eq X).sub (fun _ _ e => e.symm)) u

theorem submatrix [Fintype I] [Fintype J] (h : Thin A n) (a : I → X) (c : J → Y)
    (ia : Function.Injective a) (ic : Function.Injective c) :
    Thin (A.submatrix (Prod.map a id) (Prod.map c id)) n :=
  ⟨h.left.pull a c ic,h.right.pull c a ia⟩
end

section
variable [Semiring K] {A : Matrix (X × W) (Y × W) K}
  {B : Matrix (Y × W) (Z × W) K}

theorem one [DecidableEq X] [DecidableEq W] : Thin (1 : Matrix (X × W) (X × W) K) 1 := by
  apply localMap
  intro x y w v h
  exact congrArg Prod.fst (of_not_not fun e => h (Matrix.one_apply_ne e))

theorem mul [Fintype Y] [Fintype W] (a : Thin A n) (c : Thin B p) :
    Thin (A*B) (n*p) := by
  refine of_supported (a.left.mul c.left) ((c.right.mul a.right).sub
    (by rintro z x ⟨y,l,r⟩; exact ⟨y,r,l⟩) |>.le (Nat.mul_comm _ _).le) ?_
  intro x z w v h
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨y,j⟩,_,u⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y,⟨w,j,left_ne_zero_of_mul u⟩,⟨j,v,right_ne_zero_of_mul u⟩⟩

theorem sum [Fintype I] {F : I → Matrix (X × W) (Y × W) K}
    (h : ∀ i, Thin (F i) n) : Thin (∑ i, F i) (Fintype.card I*n) := by
  refine of_supported (Cover.any (fun i => (h i).left)) (Cover.any (fun i => (h i).right)) ?_
  intro x y w v a
  rw [Matrix.sum_apply] at a
  obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero a
  exact ⟨i,w,v,e⟩
end

theorem sparse [Fintype X] [Fintype Y] [Fintype W] {A : Matrix (X × W) (Y × W) ℂ}
    (a : Thin A n) : Sparse A (n*Fintype.card W) := by
  constructor
  · exact ((a.left.prod (Cover.full W W)).sub
      (s:=fun i j => A i j ≠ 0) (fun i j h => ⟨⟨i.2,j.2,h⟩,trivial⟩)).to_width
  · exact ((a.right.prod (Cover.full W W)).sub
      (s:=fun j i => A i j ≠ 0) (fun j i h => ⟨⟨i.2,j.2,h⟩,trivial⟩)).to_width
end Thin
end
end Sharp.Abel.Cut

/-! # Controlled addition as a word of binary involutions -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {b k : ℕ}
open Sharp.Clock (Mat)
open Sharp.Schedule (Sign)

abbrev Pair (k : ℕ) := Cube k × Cube k

def shift (f : Cube k → Cube k) : Mat (Pair k) :=
  Matrix.of fun i j => if i = (j.1 + f j.2,j.2) then 1 else 0

theorem shift_mul (f g : Cube k → Cube k) :
    shift f * shift g = shift (fun w => f w + g w) := by
  ext i j
  simp only [Matrix.mul_apply,shift,Matrix.of_apply,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,ite_true]
  rw [add_assoc,add_comm (g j.2)]

@[simp] theorem shift_zero : shift (fun _ : Cube k => 0) = 1 := by
  ext i j
  simp [shift,Matrix.one_apply]

def changeBit (i : Fin k) (w : Cube k) : Cube k := Pi.single i (w i)
def flipBit (i : Fin k) := shift (changeBit i)

theorem flip_square (i : Fin k) : flipBit i * flipBit i = 1 := by
  rw [flipBit,shift_mul]
  simp [Binary.cancel]

theorem flip_comm (i j : Fin k) : flipBit i * flipBit j = flipBit j * flipBit i := by
  rw [flipBit,flipBit,shift_mul,shift_mul]
  simp only [add_comm]

theorem word_shift (w : List (Fin k)) :
    Clock.word flipBit w = shift (fun u => (w.map fun i => changeBit i u).sum) := by
  induction w with
  | nil => simp [Clock.word]
  | cons i w ih =>
    change flipBit i * Clock.word flipBit w = _
    rw [ih,flipBit,shift_mul]
    simp only [List.map_cons,List.sum_cons]

theorem shift_id (k : ℕ) : Clock.word flipBit (List.finRange k) = shift id := by
  rw [word_shift]
  congr 1
  funext u
  have e : (List.finRange k).toFinset = univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange _),e]
  funext j
  simp [Finset.sum_apply,changeBit,Pi.single_apply]

theorem word_sign (w : List (Fin k)) (i j : Pair k) : Sign (Clock.word flipBit w i j) := by
  rw [word_shift,shift,Matrix.of_apply]
  split <;> simp [Sign]

theorem flip_thin (i : Fin k) : Thin (flipBit i) 2 := by
  let r (x y : Cube k) := ∃ a : ZMod 2, x = y + Pi.single i a
  have trans (x y : Cube k) (u : r x y) : r y x := by
    obtain ⟨a,rfl⟩ := u
    exact ⟨a,(Binary.cancel_right _ _).symm⟩
  have cap : Cover r 2 := by
    intro x
    refine ⟨univ.image (fun a : ZMod 2 => x + Pi.single i a),
      card_image_le.trans (by rw [card_univ,ZMod.card]),?_⟩
    intro y h
    obtain ⟨a,e⟩ := trans x y h
    exact mem_image.mpr ⟨a,mem_univ _,e.symm⟩
  refine Thin.of_supported cap (cap.sub (fun x y h => trans y x h)) ?_
  intro x y u v h
  have e : (x,u) = (y + changeBit i v,v) := by simpa [flipBit,shift] using h
  exact ⟨v i,congrArg Prod.fst e⟩

theorem word_thin (w : List (Fin k)) : Thin (Clock.word flipBit w) (2^w.length) := by
  induction w with
  | nil => simp only [Clock.word,List.map_nil,List.prod_nil,List.length_nil,pow_zero]; exact Thin.one
  | cons i w ih =>
    rw [List.length_cons,pow_succ']
    exact (flip_thin i).mul ih

theorem shift_engine (le : k ≤ b) : Nonempty (Engine (@flipBit k) b) :=
  engine le flip_square flip_comm
end
end Sharp.Abel.Cut

/-! # Reading a short path expansion over the complex numbers -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {I J L : Type} {n p k m : ℕ}

open Sharp.Schedule (Paths Formula Sign Signed)

abbrev Plane (L : Type) (k : ℕ) := (L × Cube k) × Cube k

def transfer (A : Matrix (L × Pair k) (I × Pair k) ℚ) :
    Matrix (Plane L k) (Plane I k) ℂ :=
  Matrix.of fun x y => (A (x.1.1,(x.1.2,x.2)) (y.1.1,(y.1.2,y.2)) : ℂ)

theorem transfer_sub (A B : Matrix (L × Pair k) (I × Pair k) ℚ) :
    transfer (A-B) = transfer A - transfer B := by
  ext x y
  simp [transfer]

theorem transfer_sum [Fintype J] (A : J → Matrix (L × Pair k) (I × Pair k) ℚ) :
    transfer (∑ j, A j) = ∑ j, transfer (A j) := by
  ext x y
  simp [transfer,Matrix.sum_apply]

theorem transfer_mul [Fintype I] (A : Matrix (L × Pair k) (I × Pair k) ℚ)
    (B : Matrix (I × Pair k) (J × Pair k) ℚ) :
    transfer (A*B) = transfer A * transfer B := by
  ext x y
  simp [transfer,Matrix.mul_apply,Fintype.sum_prod_type,Pair]
variable {ζ : ℂ}

theorem sign_height {x : ℚ} (u : Sign x) : CWeak ζ 0 (x:ℂ) := by
  rcases u with rfl|rfl|rfl
  · simpa using (CWeak.zero (ζ:=ζ) (t:=0))
  · simpa using (CWeak.one (ζ:=ζ) (t:=0))
  · simpa using (CWeak.one (ζ:=ζ) (t:=0)).neg
section
variable [Fintype L] [Fintype I] {A : Matrix (L × Pair k) (I × Pair k) ℚ}
  {P : Matrix L I ℚ}

theorem term_thin (h : Signed P) (w : List (Fin k)) :
    Thin (transfer (P ⊗ₖ Clock.word flipBit w)) (2^w.length) := by
  have a : Cover (fun i j => P i j ≠ 0) 1 := fun i =>
    ⟨_,h.thin.1 i,fun j e => mem_filter.mpr ⟨mem_univ j,e⟩⟩
  have c : Cover (fun j i => P i j ≠ 0) 1 := fun j =>
    ⟨_,h.thin.2 j,fun i e => mem_filter.mpr ⟨mem_univ i,e⟩⟩
  have e := word_thin w
  rw [← one_mul (2^w.length)]
  refine Thin.of_supported (a.prod e.left) (c.prod e.right) ?_
  intro x y u v ne
  have nz : P x.1 y.1 * Clock.word flipBit w (x.2,u) (y.2,v) ≠ 0 :=
    fun z => ne (by change ((P x.1 y.1 * Clock.word flipBit w (x.2,u) (y.2,v):ℚ):ℂ) = 0; rw [z]; simp)
  exact ⟨left_ne_zero_of_mul nz,u,v,right_ne_zero_of_mul nz⟩

theorem term_height (h : Signed P) (w : List (Fin k)) :
    CBound ζ (transfer (P ⊗ₖ Clock.word flipBit w)) 0 :=
  fun _ _ => sign_height ((h.val _ _).mul (word_sign w _ _))

theorem transfer_formula (h : Formula flipBit A n p) (ζ : ℂ) :
    Thin (transfer A) (n * 2^p) ∧ CBound ζ (transfer A) n := by
  obtain ⟨m,P,w,l,s,u,e⟩ := h
  rw [e,transfer_sum]
  constructor
  · apply (Thin.sum (n:=2^p) (fun i =>
      (term_thin (s i) (w i)).mono (Nat.pow_le_pow_right (by decide) (u i)))).mono
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ l
  · apply (CBound.all (ζ:=ζ) (fun i => term_height (s i) (w i))).grow
    simpa using l
end

variable [Fintype L]

def direct (a : Paths L k) := transfer (a.eval flipBit)

theorem direct_small (a : Paths L k) (p : ℕ) (le : a.Bound p) (mass : a.mass ≤ 1) (ζ : ℂ) :
    Thin (direct a) (2^(2*p)) ∧ CBound ζ (direct a) (2^p) := by
  rw [two_mul,pow_add]
  exact transfer_formula (Paths.formula flipBit le mass) ζ
end
end Sharp.Abel.Cut

/-! # Collecting factorizations across the cut -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I W U : Type} {K : Type} {n p b k m : ℕ}
variable {Y : I → Type}

def stack (A : ∀ i, Matrix (Y i × W) (X × W) K) :
    Matrix ((Σ i, Y i) × W) (X × W) K :=
  Matrix.of fun x y => A x.1.1 (x.1.2,x.2) y

def panel (A : ∀ i, Matrix (X × W) (Y i × W) K) :
    Matrix (X × W) ((Σ i, Y i) × W) K :=
  Matrix.of fun x y => A y.1.1 x (y.1.2,y.2)

theorem panel_stack [Semiring K] [Fintype I] [∀ i, Fintype (Y i)] [Fintype W]
    (A : ∀ i, Matrix (X × W) (Y i × W) K) (B : ∀ i, Matrix (Y i × W) (Z × W) K) :
    panel A * stack B = ∑ i, A i * B i := by
  ext x y
  simp [panel,stack,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sigma,Matrix.sum_apply]

theorem Cover.spread [Fintype I] {R : ∀ i, X → Y i → Prop}
    (h : ∀ i, Cover (R i) n) :
    Cover (fun x (y : Σ i, Y i) => R y.1 x y.2) (Fintype.card I*n) := by
  intro x
  choose S b c using fun i => h i x
  refine ⟨univ.sigma S,?_,fun y w => mem_sigma.mpr ⟨mem_univ _,c _ _ w⟩⟩
  rw [card_sigma]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => b i)).trans
  rw [sum_const,card_univ,smul_eq_mul]

theorem Cover.collect [Fintype I] {R : ∀ i, Y i → X → Prop}
    (h : ∀ i, Cover (R i) n) :
    Cover (fun (y : Σ i, Y i) x => R y.1 y.2 x) (Fintype.card I*n) := by
  intro y
  have p : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨y.1⟩
  exact ((h y.1).le (Nat.le_mul_of_pos_left n p)) y.2

theorem Thin.stack [Zero K] [Fintype I] {A : ∀ i, Matrix (Y i × W) (X × W) K}
    (h : ∀ i, Thin (A i) n) : Thin (Cut.stack A) (Fintype.card I*n) :=
  ⟨Cover.collect (fun i => (h i).left),Cover.spread (fun i => (h i).right)⟩

theorem Thin.panel [Zero K] [Fintype I] {A : ∀ i, Matrix (X × W) (Y i × W) K}
    (h : ∀ i, Thin (A i) n) : Thin (Cut.panel A) (Fintype.card I*n) :=
  ⟨Cover.spread (fun i => (h i).left),Cover.collect (fun i => (h i).right)⟩

abbrev Square (X : Type) := Matrix X X ℂ

/-- The intermediate space after one cut. The work register stays
available in its entirety. -/
structure Link (X W : Type) where
  Core : Type
  [ft : Fintype Core]
  [de : DecidableEq Core]
  U : Matrix (X × W) (Core × W) ℂ
  V : Matrix (Core × W) (X × W) ℂ

attribute [instance] Link.ft Link.de

namespace Link
variable {ζ : ℂ} {a : Link X W}

def size (a : Link X W) := Fintype.card a.Core
def val [Fintype W] (a : Link X W) : Square (X × W) := a.U * a.V

structure Good (ζ : ℂ) (a : Link X W) (n p : ℕ) : Prop where
  first : Thin a.U n
  second : Thin a.V n
  upper : CBound ζ a.U p
  lower : CBound ζ a.V p

theorem Good.mono (h : Good ζ a n p) (l : n ≤ b) (k : p ≤ m) : Good ζ a b m :=
  ⟨h.first.mono l,h.second.mono l,h.upper.grow k,h.lower.grow k⟩

def total [Fintype I] (A : I → Link X W) : Link X W where
  Core := Σ i, (A i).Core
  U := panel fun i => (A i).U
  V := stack fun i => (A i).V

theorem size_total [Fintype I] (A : I → Link X W) : (total A).size = ∑ i, (A i).size :=
  Fintype.card_sigma

theorem val_total [Fintype I] [Fintype W] (A : I → Link X W) :
    (total A).val = ∑ i, (A i).val := panel_stack (fun i => (A i).U) (fun i => (A i).V)

theorem Good.total [Fintype I] {A : I → Link X W} (h : ∀ i, Good ζ (A i) n p) :
    Good ζ (Link.total A) (Fintype.card I*n) p :=
  ⟨Thin.panel (fun i => (h i).first),Thin.stack (fun i => (h i).second),
    fun x y => (h y.1.1).upper x (y.1.2,y.2),
    fun x y => (h x.1.1).lower (x.1.2,x.2) y⟩
end Link
end
end Sharp.Abel.Cut

/-! # Operations on cut factorizations -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y W U : Type} {n p b : ℕ}

namespace Link
variable {ζ : ℂ} {a c : Link X W}

def join (a c : Link X W) : Link X W := total fun t : Bool => if t then a else c

theorem size_join (a c : Link X W) : (a.join c).size = a.size+c.size := by
  rw [join,size_total]
  simp

theorem val_join [Fintype W] (a c : Link X W) : (a.join c).val = a.val+c.val := by
  rw [join,val_total]
  simp

theorem Good.join (ha : Good ζ a n p) (hc : Good ζ c n p) :
    Good ζ (a.join c) (2*n) p := by
  rw [←Fintype.card_bool]
  exact Good.total (by rintro (_|_) <;> first | exact ha | exact hc)
section
variable [Fintype X] [Fintype W]

def sandwich (a : Link X W) (R S : Square (X × W)) : Link X W where
  Core := a.Core
  U := R * a.U
  V := a.V * S

theorem val_sandwich (a : Link X W) (R S : Square (X × W)) :
    (a.sandwich R S).val = R * a.val * S := by
  change R * a.U * (a.V * S) = R * (a.U * a.V) * S
  simp only [Matrix.mul_assoc]
end

section
variable [Fintype X] [DecidableEq X] [DecidableEq W]

def single (A : Square (X × W)) : Link X W where
  Core := X
  U := A
  V := 1

theorem size_single (A : Square (X × W)) : (single A).size = Fintype.card X := rfl

theorem val_single [Fintype W] (A : Square (X × W)) : (single A).val = A := Matrix.mul_one A

theorem Good.single {A : Square (X × W)} (h : Thin A n) (b : CBound ζ A p) (l : 1 ≤ n) :
    Good ζ (Link.single A) n p :=
  ⟨h,Thin.one.mono l,b,CBound.one⟩
end

def pull (a : Link X W) (f : Y → X) : Link Y W where
  Core := a.Core
  U := a.U.submatrix (Prod.map f id) id
  V := a.V.submatrix id (Prod.map f id)

theorem val_pull [Fintype W] (a : Link X W) (f : Y → X) :
    (a.pull f).val = a.val.submatrix (Prod.map f id) (Prod.map f id) := by
  ext
  rfl

theorem Good.pull [Fintype Y] (h : Good ζ a n p) {f : Y → X} (inj : Function.Injective f) :
    Good ζ (a.pull f) n p :=
  ⟨h.first.submatrix f id inj Function.injective_id,
    h.second.submatrix id f Function.injective_id inj,
    h.upper.submatrix _ _,h.lower.submatrix _ _⟩
end Link
end
end Sharp.Abel.Cut

/-! # Passing across consecutive levels -/
namespace Sharp.Abel.Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {L U : Type} {n p b k d m : ℕ}
open Sharp.Schedule (Net Paths cols rows cols_rows cut select_signed)
variable [Fintype L] [DecidableEq L] {ζ : ℂ}

def passage (s : Finset L) (post pre : Paths L k) : Link (L × Cube k) (Cube k) where
  Core := s × Cube k
  U := transfer (post.eval flipBit * cols (Pair k) s)
  V := transfer (rows (Pair k) s * pre.eval flipBit)

theorem size_passage (s : Finset L) (post pre : Paths L k) :
    (passage s post pre).size = s.card * Fintype.card (Cube k) := by
  change Fintype.card (s × Cube k) = _
  rw [Fintype.card_prod,Fintype.card_coe]

theorem val_passage (s : Finset L) (post pre : Paths L k) :
    (passage s post pre).val = transfer (post.eval flipBit * cut (Pair k) s * pre.eval flipBit) := by
  refine (transfer_mul (post.eval flipBit * cols (Pair k) s)
    (rows (Pair k) s * pre.eval flipBit)).symm.trans ?_
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (post.eval flipBit),cols_rows]

theorem good_passage {s : Finset L} {post pre : Paths L k}
    (upper : post.Bound p) (lower : pre.Bound p)
    (u : post.mass ≤ 1) (l : pre.mass ≤ 1) :
    Link.Good ζ (passage s post pre) (2^(2*p)) (2^p) := by
  rw [two_mul,pow_add]
  obtain ⟨a,c⟩ := transfer_formula
    ((Paths.formula flipBit upper u).right (select_signed s).transpose) ζ
  obtain ⟨e,f⟩ := transfer_formula
    ((Paths.formula flipBit lower l).left (select_signed s)) ζ
  exact ⟨a,e,c,f⟩

theorem bridge_bound {P Q : Net L k}
    (h : Bridge flipBit P Q) (a : P.Radius p) (c : Q.Radius p)
    (num : P.n ≤ n)
    (vol : (∑ i, (P.port i).live.card)*2^(10*d) ≤ Fintype.card L) (ζ : ℂ) :
    ∃ A : Link (L × Cube k) (Cube k), A.val = direct Q.direct - direct P.direct ∧
      A.size*2^(10*d) ≤ Fintype.card (L × Cube k) ∧
      A.Good ζ (n*2^(2*p)) (2^p) := by
  obtain ⟨s,u,sub,post,e⟩ := h
  let A := fun i => passage (s i) (u i) (P.pre i)
  refine ⟨Link.total A,?_,?_,?_⟩
  · rw [Link.val_total,direct,direct,← transfer_sub,e,transfer_sum]
    exact sum_congr rfl (fun i _ => val_passage _ _ _)
  · rw [Link.size_total,Fintype.card_prod]
    simp only [A,size_passage]
    rw [← sum_mul,mul_right_comm]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (sum_le_sum fun i _ => card_le_card (sub i))).trans vol
  · refine (Link.Good.total (n:=2^(2*p)) (p:=2^p) (A:=A) ?_).mono ?_ le_rfl
    · intro i
      obtain ⟨j,hj⟩ := post i
      dsimp only [A]
      rw [hj]
      exact good_passage (c.post j) (a.pre i) (Q.postMass j) (P.preMass i)
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul_right _ num

theorem radius_mono (b : ℕ) (h : d ≤ m) : radius b d ≤ radius b m :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

namespace Engine
variable (F : Engine (@flipBit k) b)

def layer (d : ℕ) := direct (F.net d).direct

theorem small (d : ℕ) (ζ : ℂ) :
    Thin (F.layer d) (2^(2*radius b d)) ∧ CBound ζ (F.layer d) (2^radius b d) :=
  direct_small _ _ (F.rad d).direct (F.net d).mass ζ

theorem adjacent (d : ℕ) (ζ : ℂ) :
    ∃ A : Link (Extra b × Cube k) (Cube k), A.val = F.layer (d+1) - F.layer d ∧
      A.size*2^(10*d) ≤ Fintype.card (Extra b × Cube k) ∧
      A.Good ζ (ports b*2^(2*radius b (d+1))) (2^radius b (d+1)) :=
  bridge_bound (F.step d) ((F.rad d).mono (by exact_mod_cast radius_mono b (Nat.le_succ d)))
    (F.rad (d+1)) (F.num d) (F.vol d) ζ
end Engine
end
end Sharp.Abel.Cut
