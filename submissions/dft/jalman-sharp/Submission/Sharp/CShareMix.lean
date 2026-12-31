import Submission.Sharp.CSharePin
import Submission.Sharp.CPaidExtra
import Submission.Sharp.CCellEntries

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Marker rises enforce commutation on every overlapping row -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y I : Type} {d : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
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

def action (C D : Type) [DecidableEq C] [DecidableEq D] (A : Finset I) (M : I → Sq Y) :=
  atom (1 : Sq C) (rise A) (1 : Sq D) (tensor (restrict A M))

theorem action_mul [Fintype D] [DecidableEq D] (A B : Finset I) (M : I → Sq Y)
    (d : Disjoint A B) :
    action C D A M * action C D B M = action C D (A ∪ B) M := by
  have eq : rise A * rise B = rise (A ∪ B) := rise_product d
  rw [action,action,action,atom_mul,one_mul,one_mul,eq,tensor_restrict A B M d]

theorem action_comm [Fintype D] [DecidableEq D] (A B : Finset I) (M N : I → Sq Y) :
    Commute (action C D A M) (action C D B N) := by
  by_cases d : Disjoint A B
  · exact atom_comm (Commute.refl _) (rise_comm _ _)
      (Commute.refl _) (restrict_comm d M N)
  · change _*_=_*_
    have d' : ¬ Disjoint B A := fun u => d u.symm
    rw [action,action,atom_mul,atom_mul,rise_kill d,rise_kill d']
    simp [atom]
end
end Sharp.Abel.Shared

/-! # Grouping marked rows by their selected cell directions -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I W : Type} {b k d : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X}
    {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ : ℕ}

abbrev Room (I W Y D : Type) := Bits I × W × Grid I Y D
abbrev Store (C I W Y D : Type) := Room I W Y D × C

structure Term (S : Spectrum X) (Z₀ : X → Sq C) (I W Y : Type)
    [Fintype W] [DecidableEq I] (G : Tone D) where
  P : Sq C
  d : Sq W
  A : Finset I
  k : I → Kind Y
  a : I → Pair S G
  p_sparse : Sparse P 1
  d_sparse : Sparse d 1
  comm : ∀ ξ, Commute P (Z₀ ξ)
  clear : ∀ i, i ∉ A → k i = (none,none)

namespace Term
variable (e g : Term S Z₀ I W Y G)

def run (V : Digit.Device Y R) (ξ : X) : Sq (Store C I W Y D) :=
  atom e.P (rise e.A) e.d (moves V e.k e.a ξ)

def Cheap (ζ : ℂ) (τ : ℕ) := CBound ζ e.P τ ∧ CBound ζ e.d τ
def selected (s : Finset (Kind Y)) := e.A.filter fun i => e.k i ∈ s
variable (V : Digit.Device Y R)

def mat (ξ : X) (i : I) := move V G (e.k i).1 (e.k i).2 ((e.a i).x ξ) ((e.a i).y ξ)

def group (s : Finset (Kind Y)) (ξ : X) : Sq (Store C I W Y D) :=
  action C W (e.selected s) (e.mat V ξ)

def head : Sq (Store C I W Y D) :=
  atom e.P (1 : Sq (Bits I)) e.d (1 : Sq (Grid I Y D))

theorem groups_comm (s t : Finset (Kind Y)) (ξ : X) :
    Commute (e.group V s ξ) (g.group V t ξ) :=
  action_comm _ _ (e.mat V ξ) (g.mat V ξ)

theorem head_comm (s : Finset (Kind Y)) (ξ : X) :
    Commute e.head (g.group V s ξ) :=
  atom_comm (.one_right _) (.one_left _) (.one_right _) (.one_left _)

theorem group_empty (ξ : X) : e.group V ∅ ξ = 1 := by
  unfold group selected action Shared.restrict
  simp [tensor_one,atom_one,rise_empty]

theorem product (ξ : X) : e.head * e.group V univ ξ = e.run V ξ := by
  have all : e.selected univ = e.A := by simp [selected]
  have eq : restrict e.A (e.mat V ξ) = e.mat V ξ := by
    funext i
    by_cases a : i ∈ e.A
    · simp [restrict,a]
    · simp [restrict,mat,e.clear i a,a]
  rw [head,group,action,all,eq,atom_mul,one_mul,mul_one,mul_one,one_mul]
  rfl

theorem group_insert {s : Finset (Kind Y)} {k : Kind Y} (ne : k ∉ s) (ξ : X) :
    e.group V (insert k s) ξ = e.group V {k} ξ * e.group V s ξ := by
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
end
end Sharp.Abel.Shared

/-! # Physical layout for signed sums -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W : Type} {k : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ : ℕ}

theorem move_zero (V : Digit.Device Y R) (G : Tone D) (k : Kind Y) :
    move V G k.1 k.2 0 0 = 1 := by
  ext x y
  simp [move_apply,G.zero,step,Matrix.one_apply]

namespace Term
variable (e : Term S Z₀ I W Y G) (V : Digit.Device Y R)

def mask (k : Kind Y) (i : I) := if i ∈ e.selected {k} then e.a i else Pair.blank S G

theorem group_mask (k : Kind Y) (ξ : X) :
    e.group V {k} ξ = atom (1:Sq C) (rise (e.selected {k})) (1:Sq W)
      (moves V (fun _ => k) (e.mask k) ξ) := by
  unfold group action moves
  apply congrArg (atom _ _ _)
  apply congrArg tensor
  funext i
  by_cases h : i ∈ e.selected {k}
  · have ev : e.k i = k := mem_singleton.mp (mem_filter.mp h).2
    simp only [restrict,mat,mask,ite_eq_left h,ev]
  · simp only [restrict,mask,ite_eq_right h,Pair.blank,move_zero]
omit [DecidableEq C] [DecidableEq Y] [DecidableEq W] in
theorem cheap_head (h : e.Cheap ζ τ) : CBound ζ e.head (τ+τ) := by
  have g := h.1
  simpa only [zero_add,add_zero,head,atom] using
    ((CBound.one (X:=Bits I) (t:=0)).kron (h.2.kron (CBound.one (X:=Grid I Y D) (t:=0)))).kron g
omit [DecidableEq C] [DecidableEq W] in
theorem sparse_head : Sparse e.head 1 :=
  (Sparse.one.kron (e.d_sparse.kron Sparse.one)).kron e.p_sparse
omit [DecidableEq C] in
theorem head_cross (ξ : X) : Commute e.head (tag (Room I W Y D) (Z₀ ξ)) :=
  kron_comm (.one_right _) (e.comm ξ)
end Term

def layout (V : Digit.Device Y R) (a : J → Term S Z₀ I W Y G) :
    Groups J (Kind Y) (Store C I W Y D × X) where
  head i := S.lift fun _ => (a i).head
  pieces s i := S.lift ((a i).group V s)
  left i j s := S.lift_comm _ _ ((a i).head_comm (a j) V s)
  separate i j k s := S.lift_comm _ _ ((a i).groups_comm (a j) V {k} s)
  product i k s ne := by
    rw [← Spectrum.lift_mul,show (a i).group V (insert k s) =
      fun ξ => (a i).group V {k} ξ * (a i).group V s ξ from funext ((a i).group_insert V ne)]

theorem layout_run (V : Digit.Device Y R) (a : J → Term S Z₀ I W Y G) :
    (∑ i, (layout V a).run i) = S.lift (fun ξ => ∑ i, (a i).run V ξ) := by
  rw [Spectrum.lift_sum (A:=fun i ξ => (a i).run V ξ)]
  apply sum_congr rfl
  intro i _
  simp only [Groups.run,layout,←Spectrum.lift_mul,Term.product]
end
end Sharp.Abel.Shared

/-! # Sparse calls in a data spectrum with commuting controls -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W : Type} {n p m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {ζ : ℂ} {τ σ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}

abbrev Frame (N C I W Y D X : Type) := N × (Store C I W Y D × X)

def anchor (N I W Y D : Type) [DecidableEq N] [Fintype I] [DecidableEq I]
    [DecidableEq W] [Fintype Y] [DecidableEq Y] [DecidableEq D]
    (S : Spectrum X) (Z₀ : X → Sq C) : Sq (Frame N C I W Y D X) :=
  tag N (S.lift fun ξ => tag (Room I W Y D) (Z₀ ξ))

def leafCap (x r m τ n h : ℕ) := n * (x*(τ+(r*(m+m)+h+h)+τ+1)+1)

abbrev Check (ζ : ℂ) (f : Flag T) (S : Spectrum X) (Z₀ : X → Sq C)
    (p σ : ℕ) (M : Sq (Frame N C I W Y D X)) :=
  CPaid ζ f (anchor N I W Y D S Z₀) M p σ

structure Permit (ζ : ℂ) (f : Flag T) (N I W Y : Type)
    [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (S : Spectrum X) (Z₀ : X → Sq C) (G : Tone D) (m τ n h p σ : ℕ) : Prop where

  u : CBound ζ S.U τ
  v : CBound ζ S.V τ
  bounded : ∀ x y, CWeak ζ m (G.χ x y)
  cells : CRate ζ f (tensor fun _ : I => G.matrix) p σ
  sparse : ∀ M : Sq (Frame N C I W Y D X), Sparse M n →
    CBound ζ M (leafCap (Fintype.card X) (Fintype.card I) m τ n h) →
    Commute M (anchor N I W Y D S Z₀) → Check ζ f S Z₀ p σ M

namespace Permit
omit [DecidableEq C] in
theorem accept (l : Permit ζ f N I W Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J ≤ n) (B : J → Sq N) (A : J → X → Sq (Store C I W Y D))
    (sp : ∀ i, Sparse (B i) 1) (t : ∀ i, CBound ζ (B i) 0)
    (pat : ∀ i, S.Pattern (A i)) (bound : ∀ i ξ,
      CBound ζ (A i ξ) (Fintype.card I*(m+m)+h+h))
    (com : ∀ i ξ, Commute (A i ξ) (tag (Room I W Y D) (Z₀ ξ))) :
    Check ζ f S Z₀ p σ (join B (fun i => S.lift (A i))) := by
  apply l.sparse
  · apply Sparse.mono (Sparse.sum _ 1 (fun i => (sp i).kron (pat i).sparse))
    simpa using small

  · apply (CBound.all (fun i => (t i).kron (S.lift_bound (A i) (bound i) l.u l.v))).grow
    rw [zero_add]
    exact Nat.mul_le_mul_right _ small
  · change _*_=_*_
    rw [join,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ =>
      (kron_comm (Commute.one_right _) (S.lift_comm _ _ (com i))).eq
end Permit
end
end Sharp.Abel.Shared

/-! # Charging both changes to the supplied cell transform -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W U : Type} {p b k d : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {σ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N] {f : Flag T}

def wall (S : Spectrum X) (C I W : Type) [DecidableEq C] [Fintype I] [DecidableEq I]
    [DecidableEq W] (k : Kind Y) (H : Sq D) : Sq (Store C I W Y D × X) :=
  S.lift fun _ => atom (1:Sq C) (1:Sq (Bits I)) (1:Sq W) (many (fun _ => k) H)

theorem check_wall {H : Sq D} (s : CRate ζ f (tensor (fun _ : I => H)) p σ)
    (k : Kind Y) :
    Check ζ f S Z₀ p σ (tag N (wall S C I W k H)) := by
  let e := (Equiv.prodAssoc (Room I W Y D) C X).symm
  have b := (((many_rate (fun _ => k) s).copies W).copies (Bits I))
  have a := ((CPaid.aux b (S.lift Z₀)).reindex e).copies N
  refine a.of_eq ?_ ?_
  · rw [anchor,tag]
    congr 1
    exact (S.lift_kron _ _).symm
  · rw [wall,S.lift_const,tag]
    congr 1
    ext ⟨⟨i,c⟩,x⟩ ⟨⟨j,d⟩,y⟩
    by_cases a : x=y <;> simp [Matrix.reindex_apply,e,atom,Matrix.one_apply,a]

theorem wall_reverse (k : Kind Y) (G : Tone D) :
    wall S C I W k G.reverse * wall S C I W k G.matrix =
      (Fintype.card D : ℂ)^Fintype.card I • (1:Sq (Store C I W Y D × X)) := by
  rw [wall,wall,←S.lift_mul]
  simp only [atom_mul,one_mul,many_reverse]
  simp only [atom,Matrix.kronecker_smul,
    Matrix.smul_kronecker,Matrix.one_kronecker_one]
  rw [S.lift_smul,S.lift_one]

theorem wall_change (V : Digit.Device Y R) (k : Kind Y) (a : I → Pair S G)
    (P : Sq C) (E : Sq (Bits I)) (d : Sq W) :
    wall S C I W k G.matrix * S.lift (fun ξ => atom P E d (moves V (fun _ => k) a ξ)) =
    S.lift (fun ξ => atom P E d (shades V (fun _ => k) a ξ)) * wall S C I W k G.matrix := by
  rw [wall,←S.lift_mul,←S.lift_mul]
  simp only [atom_mul,one_mul,mul_one,many_moves]
section
variable {r : ℂ}

theorem restore_join (A B : Sq X) (ab : A*B = r • 1)
    (U V : J → Sq X) (T : J → Sq Y) (e : ∀ j, B * U j = V j * B) :
    tag Y A * join T V * tag Y B = r • join T U := by
  simp only [join,tag,mul_sum,sum_mul,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,one_mul,mul_one,
    Matrix.mul_assoc,←e,←Matrix.mul_assoc,ab,Matrix.smul_mul,one_mul,Matrix.kronecker_smul]
end
end
end Sharp.Abel.Shared

/-! # One conjugation for a signed sum with fixed direction -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W : Type} {n p b k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}

def overhead (I D : Type) [Fintype I] [Fintype D] :=
  Fintype.card I * Fintype.card D + 1

structure Channel (ζ : ℂ) (S : Spectrum X) (Z₀ : X → Sq C) (G : Tone D)
    (I W : Type) [Fintype I] [Fintype W] [DecidableEq I] (h : ℕ) where
  P : Sq C
  E : Sq (Bits I)
  d : Sq W
  a : I → Pair S G
  ps : Sparse P 1
  es : Sparse E 1
  ds : Sparse d 1
  pb : CBound ζ P h
  eb : CBound ζ E 0
  db : CBound ζ d h
  comm : ∀ ξ, Commute P (Z₀ ξ)

namespace Channel
variable (e : Channel ζ S Z₀ G I W h) (V : Digit.Device Y R) (k : Kind Y)

def go (ξ : X) :=
  atom e.P e.E e.d (moves V (fun _ => k) e.a ξ)

def dye (ξ : X) :=
  atom e.P e.E e.d (shades V (fun _ => k) e.a ξ)
omit [DecidableEq C] [DecidableEq W] in
theorem pattern : S.Pattern (e.dye V k) :=
  ((Spectrum.Pattern.const S _ e.es).kron
    ((Spectrum.Pattern.const S _ e.ds).kron (shades_pattern V _ _))).kron
      (Spectrum.Pattern.const S _ e.ps)
omit [DecidableEq C] in
theorem cross (ξ : X) :
    Commute (e.dye V k ξ) (tag (Room I W Y D) (Z₀ ξ)) :=
  kron_comm (.one_right _) (e.comm ξ)
omit [DecidableEq C] [DecidableEq W] in
theorem bound (ξ : X) (r : ∀ x y, CWeak ζ m (G.χ x y)) :
    CBound ζ (e.dye V k ξ) (Fintype.card I*(m+m)+h+h) := by
  have a := (e.eb.kron (e.db.kron (shades_bound V r (fun _ => k) e.a ξ))).kron e.pb
  exact a.grow (by omega)

theorem change :
    wall S C I W k G.matrix * S.lift (e.go V k) =
    S.lift (e.dye V k) * wall S C I W k G.matrix :=
  wall_change V k e.a e.P e.E e.d
end Channel

theorem channel (l : Permit ζ f N I W Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J ≤ n) (B : J → Sq N) (A : J → Channel ζ S Z₀ G I W h)
    (sp : ∀ i, Sparse (B i) 1) (t : ∀ i, CBound ζ (B i) 0)
    (V : Digit.Device Y R) (k : Kind Y) :
    CFormula ζ (Check ζ f S Z₀ p σ) (join B (fun i => S.lift ((A i).go V k)))
      3 (3*overhead I D) := by
  have r := l.accept small B (fun i => (A i).dye V k) sp t
    (fun i => (A i).pattern V k) (fun i ξ => (A i).bound V k ξ l.bounded)
    (fun i => (A i).cross V k)

  have a := check_wall (S:=S) (Z₀:=Z₀) (W:=W) (N:=N) (reverse_rate l.cells) k
  have b := check_wall (S:=S) (Z₀:=Z₀) (W:=W) (N:=N) l.cells k
  have e := restore_join _ _ (wall_reverse (S:=S) (C:=C) (W:=W) (I:=I) k G)
    (fun i => S.lift ((A i).go V k)) (fun i => S.lift ((A i).dye V k))
    B (fun i => (A i).change V k)
  have inv : CWeak ζ (Fintype.card I * Fintype.card D)
      (((Fintype.card D:ℂ)^Fintype.card I)⁻¹) := by
    rw [←inv_pow]
    exact (CWeak.inv_nat Nat.lt_two_pow_self.le).pow _
  have pos : (Fintype.card D:ℂ)^Fintype.card I ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have w := ((CFormula.leaf (ζ:=ζ) a).mul (CFormula.leaf r)).mul (CFormula.leaf b)
  apply ((w.scale inv).grow (by unfold overhead;omega)).of_eq
  rw [e,smul_smul,inv_mul_cancel₀ pos,one_smul]
end
end Sharp.Abel.Shared

/-! # The first calculation for arbitrary sums of marked cell products -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J W : Type} {n p k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}

def Term.lane (e : Term S Z₀ I W Y G) (ζ : ℂ) (h : ℕ) (k : Kind Y) :
    Channel ζ S Z₀ G I W h where
  P := 1
  E := rise (e.selected {k})
  d := 1
  a := e.mask k
  ps := .one
  es := rise_sparse _
  ds := .one
  pb := .one
  eb := rise_height _
  db := .one
  comm := fun _ => .one_left _

theorem leaves (l : Permit ζ f N I W Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J ≤ n) (a : J → Term S Z₀ I W Y G)
    (cheap : ∀ j, (a j).Cheap ζ h) (V : Digit.Device Y R) :
    (layout V a).CLeaves (Y:=N) ζ (Check ζ f S Z₀ p σ) (overhead I D) := by
  constructor
  · intro B sp t
    have e := l.accept small B (fun j _ => (a j).head) sp t
      (fun j => .const S _ (a j).sparse_head)
      (fun j _ => ((a j).cheap_head (cheap j)).grow (by omega))
      (fun j => (a j).head_cross)
    exact ((CFormula.leaf e).mono (by decide)).grow (Nat.zero_le _)

  · intro B sp t
    have r : (layout V a).pieces ∅ = fun _ => S.lift (fun _ => (1:Sq (Store C I W Y D))) := by
      funext j
      exact congrArg S.lift (funext (Term.group_empty (a j) V))
    rw [r]
    have e := l.accept small B (fun _ _ => 1) sp t
      (fun _ => .const S _ Sparse.one)
      (fun _ _ => .one) (fun _ _ => .one_left _)
    exact (CFormula.leaf e).grow (Nat.zero_le _)
  · intro k B sp t
    have r : (layout V a).pieces {k} = fun j =>
        S.lift (((a j).lane ζ h k).go V k) := by
      funext j
      exact congrArg S.lift (funext ((a j).group_mask V k))
    rw [r]
    exact channel l small B (fun j => (a j).lane ζ h k) sp t V k

def repeats (Y : Type) [Fintype Y] := 20^(Fintype.card (Kind Y)+1)

theorem first_sum (l : Permit ζ f (Stack (Kind Y) n) I W Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J ≤ n) (a : J → Term S Z₀ I W Y G)
    (cheap : ∀ j, (a j).Cheap ζ h) (V : Digit.Device Y R) :
    CFormula ζ (Check ζ f S Z₀ p σ)
      (tag (Stack (Kind Y) n) (S.lift (fun ξ => ∑ j, (a j).run V ξ)))
      (repeats Y) (repeats Y * overhead I D) := by
  rw [←layout_run]
  exact Groups.hcombine (leaves l small a cheap V) (Nat.le_add_left _ _) small
end
end Sharp.Abel.Shared

/-! # First calculation applied to routed digit blocks -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J W U : Type} {n p q b k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T} {h : ℕ}

def work (ζ : ℂ) (f : Flag T) (S : Spectrum X) (Z₀ : X → Sq C) (n p σ : ℕ)
    (A : X → Sq (Store C I W Y D)) (cost : ℕ) :=
  CFormula ζ (Check ζ f S Z₀ p σ)
    (tag (Stack (Kind Y) n) (S.lift A)) cost (cost * overhead I D)

theorem routes (l : Permit ζ f (Stack (Kind Y) n) I W Y S Z₀ G m τ n h p σ)
    (small : Fintype.card J ≤ n) (r : q * Block.price R ≤ h) (V : Digit.Device Y R)
    (P : J → Sq C) (sp : ∀ j, Sparse (P j) 1) (pb : ∀ j, CBound ζ (P j) h)
    (comm : ∀ j ξ, Commute (P j) (Z₀ ξ))
    (t : J → Seat I q) (a : J → Line S G q) (x y : J → W)
    (H : J → Fin q → Z → U → Block Y)
    (z : J → Fin q → Z) (w : J → Fin q → U)
    (ok : ∀ j i, CWeak ζ (Block.price R) (H j i (z j i) (w j i)).weight) :
    work ζ f S Z₀ n p σ (fun ξ =>
      ∑ j, atom (P j) (rise (area (t j))) (pin (x j) (y j))
        (route (t j) V (a j) ξ (H j) (z j) (w j))) (repeats Y) := by

  let v (j : J) := ∏ i, (H j i (z j i) (w j i)).weight
  let e (j : J) : Term S Z₀ I W Y G := {
    P := P j
    d := v j • pin (x j) (y j)
    A := area (t j)
    k := scatter (t j) (fun i => (H j i (z j i) (w j i)).route) (fun _ => (none,none))
    a := scatter (t j) (a j) (fun _ => Pair.blank S G)
    p_sparse := sp j
    d_sparse := pin_sparse _ _ _
    comm := comm j
    clear := fun _ hi => scatter_out _ _ _ hi }
  have u (j : J) : (e j).Cheap ζ h := by
    refine ⟨pb j,?_⟩
    have b : CWeak ζ h (v j) := by
      refine (CWeak.prod _ (fun i _ => ok j i)).mono ?_
      simpa only [card_univ,Fintype.card_fin] using r
    exact ((pin_bound (n:=0) (x j) (y j)).smul b).grow (by omega)
  apply (first_sum l small e u V).of_eq
  apply congrArg (tag _)
  apply congrArg S.lift
  funext ξ
  apply sum_congr rfl
  intro j _
  rw [route,batch_move,←atom_weight]
  rfl
end
end Sharp.Abel.Shared

/-! # Composing local formulas while preserving the reference -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I W : Type} {n p k d : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [AddCommGroup D]
    [Fintype D] [DecidableEq D] {S : Spectrum X} {Z₀ : X → Sq C} {ζ : ℂ} {σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T}

namespace work
variable {A B : X → Sq (Store C I W Y D)} {d : ℕ}

omit [DecidableEq C] [AddCommGroup D] in
theorem of_eq (u : work ζ f S Z₀ n p σ A k) (e : ∀ ξ, A ξ = B ξ) :
    work ζ f S Z₀ n p σ B k := (funext e) ▸ u
omit [DecidableEq C] in
omit [AddCommGroup D] in
theorem mul (u : work ζ f S Z₀ n p σ A k) (v : work ζ f S Z₀ n p σ B d) :
    work ζ f S Z₀ n p σ (fun ξ => A ξ * B ξ) (k+d) := by
  unfold work tag at *
  rw [S.lift_mul,add_mul]
  apply (u.mul v).of_eq
  rw [←Matrix.mul_kronecker_mul,one_mul]
omit [DecidableEq C] [AddCommGroup D] in
theorem paid (u : work ζ f S Z₀ n p σ A k) (hp : 1 ≤ p) :
    CPaid ζ f (anchor (Stack (Kind Y) n) I W Y D S Z₀)
      (tag (Stack (Kind Y) n) (S.lift A))
      (k*p) (k*σ + k*overhead I D) := by
  exact CFormula.paid u hp (fun _ a => a)
end work
end
end Sharp.Abel.Shared

/-! # A matching anticommutator with an inherited coefficient -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z J : Type}
variable [Fintype X] [Fintype J]

def mix (A B : Sq X) := (1/2:ℂ) • (A * B + B * A)

theorem mix_sum (A : J → Sq X) (B : Sq X) :
    mix (∑ i, A i) B = ∑ i, mix (A i) B := by
  rw [mix,sum_mul,mul_sum,←sum_add_distrib,smul_sum]
  rfl

theorem sum_mix (A : Sq X) (B : J → Sq X) :
    mix A (∑ i, B i) = ∑ i, mix A (B i) := by
  rw [mix,sum_mul,mul_sum,←sum_add_distrib,smul_sum]
  rfl

theorem mix_left (r : ℂ) (A B : Sq X) :
    mix (r • A) B = r • mix A B := by
  rw [mix,mix,Matrix.smul_mul,Matrix.mul_smul,←smul_add,smul_comm]

theorem mix_right (r : ℂ) (A B : Sq X) :
    mix A (r • B) = r • mix A B := by
  rw [mix,mix,Matrix.smul_mul,Matrix.mul_smul,←smul_add,smul_comm]

theorem tag_mix [Fintype Y] [DecidableEq Y] (A B : Sq X) :
    mix (tag Y A) (tag Y B) = tag Y (mix A B) := by
  simp only [mix,tag,←Matrix.mul_kronecker_mul,one_mul,Matrix.kronecker_smul,
    Matrix.kronecker_add]
variable [Fintype Y]

theorem mix_kron {A B : Sq X} {C D : Sq Y} (h : Commute C D) :
    mix (A ⊗ₖ C) (B ⊗ₖ D) = (mix A B) ⊗ₖ (C * D) := by
  rw [mix,mix,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    Matrix.smul_kronecker,Matrix.add_kronecker,h.eq]

theorem mix_tag [DecidableEq X] (A : Sq X) (B C : Sq Y) :
    mix (A ⊗ₖ B) (tag X C) = A ⊗ₖ mix B C := by
  rw [mix,mix,tag,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    Matrix.kronecker_smul,Matrix.kronecker_add,one_mul,mul_one]
variable [DecidableEq X] {G : J → Sq X}

omit [Fintype J] in
theorem Tags.pick (h : Tags G) (i j : J) (D : Sq X) (cross : Commute D (G j)) :
    mix (G i * D) (G j) = if j=i then D else 0 := by
  rw [mix,mul_assoc,cross.eq,←mul_assoc,←mul_assoc (G j)]
  by_cases e : j=i
  · subst j
    rw [ite_eq_left rfl,h.sq,one_mul,←two_smul ℂ,smul_smul]
    norm_num
  · rw [ite_eq_right e,h.anti _ _ (Ne.symm e),neg_mul,add_neg_cancel,smul_zero]

def sumOf (P : J → Sq Y) (u : J → Z → ℂ) (ξ : Z) := ∑ j, u j ξ • P j
variable [DecidableEq Y]

theorem Tags.dispatch (h : Tags G) (i : J) (D : Sq X) (P : Sq Y)
    (cross : ∀ j, Commute D (G j)) (u : J → Z → ℂ) (ξ : Z) :
    mix ((G i * D) ⊗ₖ P) (sumOf (fun j => G j ⊗ₖ (1:Sq Y)) u ξ) =
      u i ξ • (D ⊗ₖ P) := by
  classical
  rw [sumOf,sum_mix,sum_eq_single_of_mem i (mem_univ _)]
  · rw [mix_right,mix_kron (Commute.one_right _),mul_one,h.pick _ _ _ (cross i),
      ite_eq_left rfl]
  · intro j _ ne
    rw [mix_right,mix_kron (Commute.one_right _),mul_one,h.pick _ _ _ (cross j),
      ite_eq_right ne]
    simp

theorem Tags.single (h : Tags G) (i : J) (P : Sq Y) (u : J → Z → ℂ) (ξ : Z) :
    mix (G i ⊗ₖ P) (sumOf (fun j => G j ⊗ₖ (1:Sq Y)) u ξ) =
      u i ξ • ((1:Sq X) ⊗ₖ P) := by
  simpa only [mul_one] using h.dispatch i 1 P (fun _ => .one_left _) u ξ
end
end Sharp.Abel.Shared
