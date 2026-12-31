import Submission.Sharp.CShareSecond
import Submission.Sharp.CPaidTags

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Summing a family of digit blocks -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y I J : Type} {q : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] [Fintype J]
    (t : Seat I q) (P : Sq C) (A B : Digits Y q → Digits Y q → Sq (Grid I Y D))

theorem panel_mix (Q : Sq C) :
    mix (panel t P A) (tag (Room I (Digits Y q) Y D) Q) = panel t (mix P Q) A := by
  simp only [panel,mix_sum,atom,mix_tag]
omit [Fintype C] [Fintype D] [DecidableEq D] in
theorem panel_transfer (r : ℂ) :
    panel t (r • P) A = panel t P (fun u v => r • A u v) := by
  simp only [panel,atom_transfer]
omit [Fintype C] [Fintype D] [DecidableEq D] in
theorem panel_sum (M : J → Digits Y q → Digits Y q → Sq (Grid I Y D)) (s : J → ℂ) :
    (∑ j, panel t (s j • P) (M j)) =
      panel t P (fun u v => ∑ j, s j • M j u v) := by
  simp only [panel,atom_sum,atom_transfer]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
omit [Fintype C] [Fintype D] [DecidableEq D] in
theorem panel_add : panel t P (fun u v => A u v + B u v) = panel t P A + panel t P B := by
  simp only [panel,atom,Matrix.kronecker_add,Matrix.add_kronecker,sum_add_distrib]
omit [Fintype C] [Fintype D] in
theorem panel_eye (r : ℂ) :
    panel t P (fun u v => r • if u=v then (1:Sq (Grid I Y D)) else 0) =
      atom (r • P) (rise (area t)) (1:Sq (Digits Y q)) (1:Sq (Grid I Y D)) := by
  rw [←panel_transfer,panel,sum_pin]
end
end Sharp.Abel.Shared

/-! # The two child sums remove both signed label registers -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J L : Type} {q b : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X}
    {V : Digit.Device Y R} {ζ : ℂ}

variable {h : ℕ}

variable [Fintype Z] [Fintype L] [DecidableEq L] {goal : J → X → ℂ} {child : Z → X → ℂ}
    {g g' : Z → Sq L}

namespace Program
variable (a : Program q ζ S G goal child) (V : Digit.Device Y R)
    (t : Seat I q) (P : Sq C) (j : J) (ξ : X)
attribute [local irreducible] tower
omit [Fintype C] [DecidableEq C] [Fintype J] [Fintype Z] in
theorem evaluate :
    (∑ b, panel t ((a.alpha b * (child (a.first j b) ξ * child (a.second j b) ξ)) • P)
      (packet t V (a.line j) ξ ∅ (a.keep b))) +
    (∑ e, panel t ((a.beta e * Line.value (a.phases j e) ξ) • P)
      (packet t V (a.line j) ξ e.val (a.extra e))) =
      atom (goal j ξ • P) (rise (area t)) (1:Sq (Digits Y q)) (1:Sq (Grid I Y D)) := by
  rw [panel_sum,panel_sum,←panel_add,←panel_eye]
  exact congrArg (panel t P) (funext fun u => funext fun v => packets t V ξ a j u v)

def lowP (g g' : Z → Sq L) (b : Low q) :=
  a.alpha b • ((g (a.first j b) * g' (a.second j b)) ⊗ₖ P)

def highP (L : Type) [DecidableEq L] (e : High q) :=
  a.beta e • tag L P

def lowAt (g g' : Z → Sq L) :=
  ∑ b, panel t (a.lowP P j g g' b) (packet t V (a.line j) ξ ∅ (a.keep b))

def highAt (L : Type) [DecidableEq L] :=
  ∑ e, panel t (Line.value (a.phases j e) ξ • a.highP P L e)
      (packet t V (a.line j) ξ e.val (a.extra e))

def counterpart (C I Y D : Type) [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [DecidableEq D]
    (g : Z → Sq L) (child : Z → X → ℂ) (q : ℕ) (ξ : X) :=
  tag (Room I (Digits Y q) Y D) (sumOf (fun j => g j ⊗ₖ (1:Sq C)) child ξ)
omit [Fintype J] in
theorem clause (h : Tags g) (h' : Tags g') (e : ∀ i j, Commute (g' i) (g j)) (b : Low q) :
    mix (mix (a.lowP P j g g' b) (sumOf (fun i => g i ⊗ₖ (1:Sq C)) child ξ))
      (sumOf (fun i => g' i ⊗ₖ (1:Sq C)) child ξ) =
      (a.alpha b * (child (a.first j b) ξ * child (a.second j b) ξ)) • tag L P := by
  rw [lowP,mix_left,h.dispatch _ _ _ (e _),mix_left,mix_left,h'.single,
    smul_smul,smul_smul,tag,mul_assoc]
omit [Fintype J] in
theorem solved (h : Tags g) (h' : Tags g') (e : ∀ i j, Commute (g' i) (g j)) :
    mix (mix (a.lowAt V t P j ξ g g')
        (counterpart C I Y D g child q ξ))
        (counterpart C I Y D g' child q ξ) +
        a.highAt V t P j ξ L =
      atom (goal j ξ • tag L P) (rise (area t)) (1:Sq (Digits Y q)) (1:Sq (Grid I Y D)) := by
  simp only [lowAt,highAt,counterpart,mix_sum,panel_mix,a.clause _ _ _ h h' e]
  simp only [highP,smul_smul,mul_comm (Line.value _ ξ)]
  exact a.evaluate V t (tag L P) j ξ
end Program
end
end Sharp.Abel.Shared

/-! # Reassembling all rows and all label products -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J L : Type} {K : Type} {q : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X}
    {V : Digit.Device Y R} {ζ : ℂ}

variable {h : ℕ}

variable [Fintype Z] [Fintype L] [DecidableEq L] [Fintype K]
  {goal : J → X → ℂ} {child : Z → X → ℂ}
  {g g' : Z → Sq L}

namespace Program
variable (a : Program q ζ S G goal child) (V : Digit.Device Y R)
    (t : K → Seat I q) (P : J → Sq C)
attribute [local irreducible] tower

def lowSum (g g' : Z → Sq L) (ξ : X) :=
  ∑ i, ∑ j, a.lowAt V (t i) (P j) j ξ g g'

def highSum (L : Type) [DecidableEq L] (ξ : X) :=
  ∑ i, ∑ j, a.highAt V (t i) (P j) j ξ L

theorem aggregate (h : Tags g) (h' : Tags g') (e : ∀ i j, Commute (g' i) (g j)) (ξ : X) :
    mix (mix (a.lowSum V t P g g' ξ) (counterpart C I Y D g child q ξ))
        (counterpart C I Y D g' child q ξ) + a.highSum V t P L ξ =
      atom (tag L (sumOf P goal ξ)) (∑ i, rise (area (t i)))
        (1:Sq (Digits Y q)) (1:Sq (Grid I Y D)) := by
  simp only [lowSum,highSum,mix_sum,←sum_add_distrib,a.solved _ _ _ _ ξ h h' e]
  ext
  simp [sumOf,atom,tag,Matrix.sum_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Program
end
end Sharp.Abel.Shared

/-! # Low and high coefficients retain sparsity and commutation -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Z J L : Type} {n q b k : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype J]
    [Fintype R] [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D}
    {S : Spectrum X} {Z₀ : X → Sq C} {ζ : ℂ}

variable {h : ℕ}

attribute [local irreducible] tower

structure Controls (ζ : ℂ) (P : J → Sq C) (Z₀ : X → Sq C) : Prop where
  sparse : ∀ j, Sparse (P j) 1
  bound : ∀ j, CBound ζ (P j) 1
  comm : ∀ j ξ, Commute (P j) (Z₀ ξ)
variable [Fintype Z] [Fintype L] [DecidableEq L] {g g' : Z → Sq L}
  {goal : J → X → ℂ} {child : Z → X → ℂ}
  {P : J → Sq C}

structure Labels (ζ : ℂ) (g g' : Z → Sq L) : Prop where
  left : Tags g
  right : Tags g'
  bound : ∀ i, CBound ζ (g i) 0
  bound' : ∀ i, CBound ζ (g' i) 0
  cross : ∀ i j, Commute (g' i) (g j)

theorem labels (ζ : ℂ) (small : Fintype.card Z ≤ n) :
    ∃ g g' : Z → Sq (Stack Unit n), Labels ζ g g' := by
  obtain ⟨ι⟩ : Nonempty (Z ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using small)
  exact ⟨signs ι none,signs ι (some ()),signs_ok ι _,signs_ok ι _,
    signs_height ι _,signs_height ι _,separate ι (by simp)⟩
omit [DecidableEq C] in
theorem sparse_smul {A : Sq C} (s : Sparse A 1) (c : ℂ) : Sparse (c • A) 1 := by
  constructor
  · apply width.of_single
    intro i j k a b
    simp only [Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff] at a b
    exact s.rows.single _ _ _ a.2 b.2
  · apply width.of_single
    intro i j k a b
    simp only [Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff] at a b
    exact s.cols.single _ _ _ a.2 b.2

def tagged (L : Type) [DecidableEq L] (Z₀ : X → Sq C) := fun ξ => tag L (Z₀ ξ)

def labelsOn (C : Type) [DecidableEq C] (g : Z → Sq L) := fun j => g j ⊗ₖ (1:Sq C)
omit [Fintype X] [DecidableEq X] [Fintype Z] in
theorem controls_labels (h : Tags g) (r : ∀ j, CBound ζ (g j) 0) (Z₀ : X → Sq C) :
    Controls ζ (labelsOn C g) (tagged L Z₀) :=
  ⟨fun j => (h.sparse j).kron Sparse.one,
   fun j => (r j).kron (CBound.one (t:=1)),
   fun _ _ => kron_comm (.one_right _) (.one_left _)⟩

def weightCap (q : ℕ) (R : Type) [Fintype R] :=
  tower 36 (q+2) + 1 + q * Block.price R
omit [DecidableEq R] in
theorem cap_price : q * Block.price R ≤ weightCap q R := Nat.le_add_left _ _
omit [DecidableEq R] in
theorem cap_labels : tower 36 (q+2) + 1 ≤ weightCap q R := Nat.le_add_right _ _

namespace Program
variable (a : Program q ζ S G goal child) (u : Controls ζ P Z₀)

omit [Fintype J] [Fintype Z] in
theorem low_properties (w : Labels ζ g g') (u : Controls ζ P Z₀) (j : J) (b : Low q) :
    Sparse (a.lowP (P j) j g g' b) 1 ∧
    CBound ζ (a.lowP (P j) j g g' b) (tower 36 (q+2)+1) ∧
    ∀ ξ, Commute (a.lowP (P j) j g g' b) (tag L (Z₀ ξ)) := by
  exact ⟨sparse_smul (((w.left.sparse _).mul (w.right.sparse _)).kron (u.sparse _)) _,
    (((w.bound _).mul1 (w.bound' _) (w.left.sparse _)).kron (u.bound j)).smul (a.wa b),
    fun ξ => (kron_comm (.one_right _) (u.comm j ξ)).smul_left _⟩
omit [Fintype J] [Fintype Z] in
theorem high_properties (L : Type) [Fintype L] [DecidableEq L]
    (u : Controls ζ P Z₀) (j : J) (e : High q) :
    Sparse (a.highP (P j) L e) 1 ∧
    CBound ζ (a.highP (P j) L e) (tower 36 (q+2)+1) ∧
    ∀ ξ, Commute (a.highP (P j) L e) (tag L (Z₀ ξ)) := by
  exact ⟨sparse_smul (Sparse.one.kron (u.sparse _)) _,
    ((CBound.one (t:=0)).kron (u.bound j)).smul (a.wb e),
    fun ξ => (kron_comm (.refl _) (u.comm j ξ)).smul_left _⟩
end Program
end
end Sharp.Abel.Shared

/-! # Commuting computations with an explicit auxiliary index -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I J : Type} {K : Type} {n b m : ℕ}
variable {ζ : ℂ} {τ σ : ℕ} {C : Type}
  [Fintype I] [DecidableEq I] {f : Flag I}
  [Fintype X] [DecidableEq X] [Fintype C]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {S : Spectrum X} {R A B : X → Sq C}

def Lifted (ζ : ℂ) (f : Flag I) (K : Type) [Fintype K] [DecidableEq K]
    (S : Spectrum X) (R A : X → Sq C) (n τ : ℕ) :=
  CPaid ζ f (tag K (S.lift R)) (tag K (S.lift A)) n τ

namespace Lifted

theorem mono (h : Lifted ζ f K S R A n τ) (cost : n ≤ m) (le : τ ≤ σ) :
    Lifted ζ f K S R A m σ := (CPaid.mono h cost).grow le

theorem of_eq (h : Lifted ζ f K S R A n τ) (e : ∀ ξ, A ξ = B ξ) :
    Lifted ζ f K S R B n τ := (funext e) ▸ h

theorem add (a : Lifted ζ f K S R A n τ) (b : Lifted ζ f K S R B m σ) :
    Lifted ζ f K S R (fun ξ => A ξ + B ξ) (n+m+1) (τ+σ) := by
  apply (CPaid.add a b).of_eq rfl
  simp only [S.lift_add,tag,Matrix.kronecker_add]

theorem average (a : Lifted ζ f K S R A n τ) (b : Lifted ζ f K S R B m σ) :
    Lifted ζ f K S R (fun ξ => mix (A ξ) (B ξ)) (2*(n+m)+1) (2*(τ+σ)+1) := by
  apply (CPaid.mix a b).of_eq rfl
  rw [tag_mix]
  simp only [mix,S.lift_smul,S.lift_add,S.lift_mul]

theorem copies (h : Lifted ζ f K S R A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    Lifted ζ f (J × K) S R A n τ := (CPaid.copies h J).pair

theorem right (h : Lifted ζ f K S R A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    Lifted ζ f (K × J) S R A n τ := (CPaid.untie h J).pair
omit [Fintype X] [DecidableEq X] [Fintype C] in
theorem expand (J : Type) [DecidableEq J] (A : X → Sq C) :
    tagged J A = fun ξ => (1:Sq J) ⊗ₖ A ξ := rfl

theorem pad (h : Lifted ζ f K S R A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    Lifted ζ f K S (tagged J R) (tagged J A) n τ := by
  let e := (Equiv.refl K).prodCongr (Equiv.prodAssoc J C X).symm
  refine ((CPaid.untie h J).reindex e).of_eq ?_ ?_
  · simp only [expand,tag,S.lift_kron]
    rfl
  · simp only [expand,tag,S.lift_kron]
    rfl

theorem opened {H : Sq J}
    (h : Lifted ζ f K S (tagged J R) (fun ξ => H ⊗ₖ A ξ) n τ) :
    CPaid ζ f (tag K (tag J (S.lift R))) (tag K (H ⊗ₖ S.lift A)) n τ := by
  let e := (Equiv.refl K).prodCongr (Equiv.prodAssoc J C X)
  refine (CPaid.reindex h e).of_eq ?_ ?_
  · simp only [expand,tag,S.lift_kron]
    rfl
  · simp only [tag,S.lift_kron]
    rfl

theorem flatten (h : Lifted ζ f K S (tagged J R) (tagged J A) n τ) :
    Lifted ζ f (K × J) S R A n τ := (opened (H:=1) h).pair

theorem recover [Fintype Y] [DecidableEq Y] {H : Sq J}
    (h : Lifted ζ f K S (tagged J R) (fun ξ => H ⊗ₖ A ξ) n τ)
    (r c : Y → J) (hc : Function.Injective c)
    (eye : H.submatrix r c = (1:Sq Y))
    (sz : Fintype.card J ≤ m * Fintype.card Y) :
    Lifted ζ f (Y × K) S R A (m*n) τ :=
  (((h.opened).swap H).restrict r c hc eye sz).pair
end Lifted
end
end Sharp.Abel.Shared

/-! # The number of labels before and after expanding digits -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y J : Type} {K : Type} {q b : ℕ}
open Branch Sharp.Abel.Cell
attribute [local irreducible] tags digit
variable [Fintype Y] [Fintype K] [Fintype J]

def dense := tags + 2
def load (Y : Type) [Fintype Y] := tags + 3 + 2 * Fintype.card Y
def budget (Y : Type) [Fintype Y] (q : ℕ) := 2^(load Y*q)
abbrev Names (Y : Type) [Fintype Y] (q : ℕ) := Stack Unit (budget Y q)
abbrev Scratch (Y : Type) [Fintype Y] (q : ℕ) := Stack (Kind Y) (budget Y q)

theorem digits_size : Fintype.card (Digits Y q) ≤ 2^(Fintype.card Y*q) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem budget_labels : 2^(tags*q) ≤ budget Y q :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right q (show tags ≤ load Y from by rw [load];omega))

theorem budget_digits : Fintype.card (Digits Y q) ≤ budget Y q :=
  digits_size.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right q (show Fintype.card Y ≤ load Y from by rw [load];omega)))

theorem budget_square :
    Fintype.card (Digits Y q) * Fintype.card (Digits Y q) ≤ budget Y q := by
  apply (Nat.mul_le_mul digits_size digits_size).trans
  rw [←pow_add,←Nat.add_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right q (by rw [load];omega))

theorem budget_normal (b : Fintype.card K ≤ 2^q) (j : Fintype.card J ≤ 2^(tags*q)) :
    Fintype.card (K × J × Low q) * (Fintype.card (Digits Y q) * Fintype.card (Digits Y q)) ≤
      budget Y q := by
  rw [Fintype.card_prod,Fintype.card_prod,low_size,budget,load]
  apply (Nat.mul_le_mul (Nat.mul_le_mul b (Nat.mul_le_mul j (le_refl _)))
    (Nat.mul_le_mul digits_size digits_size)).trans
  simp only [←pow_add]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))

theorem budget_high (b : Fintype.card K ≤ 2^q) (j : Fintype.card J ≤ 2^(tags*q)) :
    Fintype.card (K × J × High q) ≤ 2^(dense*q) := by
  rw [Fintype.card_prod,Fintype.card_prod,dense]
  apply (Nat.mul_le_mul b (Nat.mul_le_mul j (high_size _))).trans
  simp only [←pow_add]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))
end
end Sharp.Abel.Shared

/-! # Both local programs on one common set of registers -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J L : Type} {K : Type} {p q b d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {V : Digit.Device Y R} {ζ : ℂ} {τ σ : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T] {f : Flag T}

variable [Fintype Z] [Fintype L] [DecidableEq L] [Fintype K]
  {goal : J → X → ℂ} {child : Z → X → ℂ}
  {g g' : Z → Sq L}
open Branch
attribute [local irreducible] budget load digit tags dense

namespace Program
variable (a : Program q ζ S G goal child) (V : Digit.Device Y R)
    (t : K → Seat I q) (P : J → Sq C)
attribute [local irreducible] tower
omit [Fintype Z] in
theorem low_ready
    (l : Permit ζ f (Scratch Y q) I (Digits Y q) Y S (tagged L Z₀) G m τ
      (budget Y q) (weightCap q R) p σ)
    (u : Controls ζ P Z₀) (w : Labels ζ g g')
    (b : Fintype.card K ≤ 2^q) (j : Fintype.card J ≤ 2^(tags*q)) :
    work ζ f S (tagged L Z₀) (budget Y q) p σ
      (a.lowSum V t P g g') (repeats Y) := by
  let Q (i : K × J × Low q) := a.lowP (P i.2.1) i.2.1 g g' i.2.2
  have v := normal_work l (budget_normal b j) cap_price V Q
    (fun _ => (a.low_properties w u _ _).1)
    (fun _ => (a.low_properties w u _ _).2.1.grow cap_labels)
    (fun _ => (a.low_properties w u _ _).2.2)
    (fun i => t i.1) (fun i => a.line i.2.1) (fun i => a.keep i.2.2)
  exact v.of_eq fun ξ => by simp only [Fintype.sum_prod_type,lowSum,lowAt,Q]
omit [Fintype Z] in
theorem high_ready
    (l : Permit ζ f (Scratch Y q) I (Digits Y q) Y S (tagged L Z₀) G m τ
      (budget Y q) (weightCap q R) p σ)
    (u : Controls ζ P Z₀)
    (b : Fintype.card K ≤ 2^q) (j : Fintype.card J ≤ 2^(tags*q))
    (small : 2^(dense * digit) * Fintype.card R ≤ Fintype.card Y) :
    work ζ f S (tagged L Z₀) (budget Y q) p σ
      (a.highSum V t P L) (secondCost Y) := by
  let Q (i : K × J × High q) := a.highP (P i.2.1) L i.2.2
  obtain ⟨d⟩ := packed (e:=fun i : K × J × High q => i.2.2.val) (budget_high b j)
    (fun i => high_many i.2.2) small
  have v := second_work l budget_digits budget_square cap_price V Q
    (fun _ => (a.high_properties L u _ _).1)
    (fun _ => (a.high_properties L u _ _).2.1.grow cap_labels)
    (fun _ => (a.high_properties L u _ _).2.2)
    (fun i => t i.1) (fun i => a.line i.2.1)
    (fun i => a.phases i.2.1 i.2.2) (fun i => i.2.2.val) (fun i => a.extra i.2.2) d
  exact v.of_eq fun ξ => by simp only [Fintype.sum_prod_type,highSum,highAt,Q]
end Program
end
end Sharp.Abel.Shared

/-! # Assembling a sharing level with six recursive calls -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J L : Type} {K : Type} {n p q b k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {V : Digit.Device Y R} {ζ : ℂ} {τ σ ρ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N] {f : Flag T}

variable [Fintype Z] [Fintype L] [DecidableEq L] [Fintype K]
  {goal : J → X → ℂ} {child : Z → X → ℂ}
  {g g' : Z → Sq L}
open Branch
attribute [local irreducible] budget load digit tags dense
variable (a : Program q ζ S G goal child) (V : Digit.Device Y R)
    (t : K → Seat I q) (P : J → Sq C)
attribute [local irreducible] tower

def coeff (Y : Type) [Fintype Y] := 4 * repeats Y + secondCost Y

def joined (Y : Type) [Fintype Y] (p n : ℕ) := coeff Y * p + 6*n + 4

abbrev Space (I Y D : Type) (q : ℕ) := Room I (Digits Y q) Y D
include a V in
theorem Program.merge
    (l : Permit ζ f (Scratch Y q) I (Digits Y q) Y S (tagged L Z₀) G m τ
      (budget Y q) (weightCap q R) p σ)
    (u : Controls ζ P Z₀) (w : Labels ζ g g')
    (b : Fintype.card K ≤ 2^q) (j : Fintype.card J ≤ 2^(tags*q))
    (small : 2^(dense * digit) * Fintype.card R ≤ Fintype.card Y)
    (hp : 1 ≤ p)
    (left : Lifted ζ f N S (tagged L Z₀) (sumOf (labelsOn C g) child) d ρ)
    (right : Lifted ζ f N S (tagged L Z₀) (sumOf (labelsOn C g') child) d ρ) :
    Lifted ζ f (N × Scratch Y q) S (tagged (Space I Y D q) (tagged L Z₀))
      (fun ξ => atom (tag L (sumOf P goal ξ)) (∑ i, rise (area (t i)))
        (1:Sq (Digits Y q)) (1:Sq (Grid I Y D)))
      (joined Y p d) (joined Y (σ + overhead I D) ρ) := by

  have k := (a.low_ready V t P l u w b j).paid hp
  have r := (a.high_ready V t P l u b j small).paid hp
  let R₀ := tagged (Space I Y D q) (tagged L Z₀)
  have y : Lifted ζ f (Scratch Y q) S R₀ (a.lowSum V t P g g')
      (repeats Y*p) (repeats Y*σ + repeats Y*overhead I D) := k
  have z : Lifted ζ f (Scratch Y q) S R₀ (a.highSum V t P L)
      (secondCost Y*p) (secondCost Y*σ + secondCost Y*overhead I D) := r
  have y₁ := (left.pad (Space I Y D q)).right (Scratch Y q)
  have y₂ := (right.pad (Space I Y D q)).right (Scratch Y q)
  have finish := ((((y.copies N).average y₁).average y₂).add (z.copies N))
  apply (finish.of_eq (a.aggregate V t P w.left w.right w.cross)).mono
  · unfold joined coeff
    exact le_of_eq (by ring)
  · unfold joined coeff
    simp only [add_mul,mul_add,mul_assoc]
    omega
end
end Sharp.Abel.Shared
