import Submission.Sharp.CMarker
import Submission.Sharp.CShareMerge

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Isolating the marker factor over complex scalars -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {I : Type} {p q : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable [Fintype I] [DecidableEq I]

def seat (t : Majority.Placement I q) : Seat I q :=
  ⟨fun i => t.row i,fun i j e => Fin.ext (t.inj _ _ i.isLt j.isLt e)⟩
omit [Fintype I] in
theorem area_seat (t : Majority.Placement I q) : area (seat t) = t.area := by
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j,mem_range.mpr j.isLt,rfl⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
variable (B : Marker.Family I q)

def seats (i : B.Id) := seat (B.pick i)
def reaches := ∑ i, rise (area (seats B i))

theorem isolate : (reaches B).submatrix B.dst B.src = (1:Sq B.Source) := by
  have h := congrArg cx B.isolate
  rw [cx_one] at h
  refine Eq.trans ?_ h
  ext i j
  simp [reaches,seats,area_seat,rise,Matrix.sum_apply]

theorem isolate_more (A : Type) [DecidableEq A] :
    (reaches B ⊗ₖ (1:Sq A)).submatrix (Prod.map B.dst id) (Prod.map B.src id) =
    (1:Sq (B.Source × A)) := by
  have h : (reaches B ⊗ₖ (1:Sq A)).submatrix (Prod.map B.dst id) (Prod.map B.src id) =
      (reaches B).submatrix B.dst B.src ⊗ₖ (1:Sq A) := rfl
  rw [h,isolate,Matrix.one_kronecker_one]

theorem source_size : 0 < Fintype.card B.Source ∧ Fintype.card B.Source ≤ Fintype.card (Bits I) := by
  have h := B.bound
  have p : 0 < Fintype.card (Bits I) := Fintype.card_pos
  exact ⟨by omega,Fintype.card_le_of_embedding B.src⟩
end
end Sharp.Abel.Shared

/-! # Charging the marker restriction and restoring every auxiliary register -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J : Type} {n p q d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X} {Z₀ : X → Sq C}
    {V : Digit.Device Y R} {ζ : ℂ} {τ σ ρ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}

abbrev Cells (Y I D : Type) (q : ℕ) := Digits Y q × Grid I Y D

abbrev Layer (B : Marker.Family I q) (Y : Type) [Fintype Y] (D N : Type) :=
  Fin 256 × (((B.Source × Cells Y I D q) × (N × Scratch Y q)) × Names Y q)
variable (B : Marker.Family I q)

omit [DecidableEq C] [AddCommGroup D] in
theorem restore {A : X → Sq C} (sz : Fintype.card (Bits I) ≤ 256 * Fintype.card B.Source)
    (h : Lifted ζ f (N × Scratch Y q) S (tagged (Space I Y D q) (tagged (Names Y q) Z₀))
      (fun ξ => atom (tag (Names Y q) (A ξ)) (reaches B)
        (1:Sq (Digits Y q)) (1:Sq (Grid I Y D))) n τ) :
    Lifted ζ f (Layer B Y D N) S Z₀ A (256*n) τ := by
  have a : Fintype.card (Space I Y D q) ≤ 256*Fintype.card (B.Source × Cells Y I D q) := by
    rw [Fintype.card_prod]
    conv_rhs => rw [Fintype.card_prod,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ sz
  simp only [atom,Matrix.one_kronecker_one] at h
  have v := h.recover (Prod.map B.dst id) (Prod.map B.src id)
    (B.src.injective.prodMap Function.injective_id) (isolate_more B _) a
  exact v.flatten.copies (Fin 256)

def increment (Y : Type) [Fintype Y] (p d : ℕ) := 256 * joined Y p d

attribute [local irreducible] budget load Branch.tags digit dense
variable [Fintype Z] {goal : J → X → ℂ} {child : Z → X → ℂ}

theorem Program.finish (a : Program q ζ S G goal child) (V : Digit.Device Y R)
    (small : 2^(dense * digit) * Fintype.card R ≤ Fintype.card Y)
    (sz : Fintype.card (Bits I) ≤ 256*Fintype.card B.Source)
    (l : Permit ζ f (Scratch Y q) I (Digits Y q) Y S (tagged (Names Y q) Z₀) G m τ
      (budget Y q) (weightCap q R) p σ)
    {P : J → Sq C} (u : Controls ζ P Z₀)
    (j : Fintype.card J ≤ 2^(Branch.tags*q))
    (z : Fintype.card Z ≤ 2^(Branch.tags*q))
    (hp : 1 ≤ p)
    (next : ∀ g : Z → Sq (Names Y q), Tags g → (∀ i, CBound ζ (g i) 0) →
      Lifted ζ f N S (tagged (Names Y q) Z₀) (sumOf (labelsOn C g) child) d ρ) :
    Lifted ζ f (Layer B Y D N) S Z₀ (sumOf P goal)
      (increment Y p d) (increment Y (σ + overhead I D) ρ) := by
  obtain ⟨g,g',w⟩ := labels ζ (z.trans (budget_labels (Y:=Y)))
  have s := a.merge (V:=V) (seats B) P l u w B.count j small hp
    (next g w.left w.bound) (next g' w.right w.bound')
  exact (restore B sz s).mono le_rfl (Nat.le_mul_of_pos_left _ (by decide : 0 < (256:ℕ)))
end
end Sharp.Abel.Shared

/-! # Auxiliary cardinalities for the local and recursive calls -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y : Type} {n q : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {D N : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Fintype N]
    [DecidableEq N]

attribute [local irreducible] budget load Branch.tags digit dense tower
variable (B : Marker.Family (Rows q) q)

def volume (B : Marker.Family (Rows q) q) (Y D : Type)
    [Fintype Y] [DecidableEq Y] [Fintype D] :=
  Fintype.card (Layer B Y D Unit)

def stock (B : Marker.Family (Rows q) q) (Y D : Type)
    [Fintype Y] [DecidableEq Y] [Fintype D] : ℕ → ℕ
  | 0 => volume B Y (Fin q → D)
  | n+1 => volume B Y (Fin (digit^(n+1)) → D) * stock B Y D n
omit [DecidableEq D] [DecidableEq N] in
theorem layer_card : Fintype.card (Layer B Y D N) = volume B Y D * Fintype.card N := by
  simp only [Layer,volume,Fintype.card_prod,Fintype.card_unit]
  ring
omit [DecidableEq D] in
theorem stock_zero : stock B Y D 0 = Fintype.card (Layer B Y (Fin q → D) Unit) := rfl
omit [DecidableEq D] in
theorem stock_succ (n : ℕ) :
    stock B Y D (n+1) =
      Fintype.card (Layer B Y (Fin (digit^(n+1)) → D) (Fin (stock B Y D n))) := by
  rw [stock,layer_card,Fintype.card_fin]
omit [DecidableEq D] in
theorem volume_pos [Nonempty Y] [Nonempty D] : 0 < volume B Y D := by
  let _ := Fintype.card_pos_iff.mp (source_size B).1
  exact Fintype.card_pos
omit [DecidableEq D] in
theorem stock_pos [Nonempty Y] [Nonempty D] (n : ℕ) : 0 < stock B Y D n := by
  induction n with
  | zero => exact volume_pos _
  | succ n ih => exact Nat.mul_pos (volume_pos _) ih
omit [DecidableEq D] [DecidableEq N] in
theorem room_le (sz : Fintype.card (Bits (Rows q)) ≤ 256 * Fintype.card B.Source) :
    Fintype.card (Space (Rows q) Y D q) * Fintype.card (Scratch Y q) *
      Fintype.card (Names Y q) * Fintype.card N ≤ Fintype.card (Layer B Y D N) := by
  let r := Fintype.card (Cells Y (Rows q) D q) *
    (Fintype.card (Scratch Y q) * Fintype.card (Names Y q) * Fintype.card N)
  calc
    _ = Fintype.card (Bits (Rows q)) * r := by
      rw [Fintype.card_prod]
      dsimp only [r,Cells]
      ring
    _ ≤ 256*Fintype.card B.Source * r := Nat.mul_le_mul_right _ sz
    _ = _ := by
      simp only [Layer,r,Cells,Fintype.card_prod,Fintype.card_fin]
      ring
omit [DecidableEq D] [DecidableEq N] in
theorem frame_le {C : Type} [Fintype C] [Fintype X]
    (sz : Fintype.card (Bits (Rows q)) ≤ 256 * Fintype.card B.Source)
    (pn : 0 < Fintype.card N) :
    Fintype.card (Frame (Scratch Y q) (Names Y q × C) (Rows q) (Digits Y q) Y D X) ≤
      Fintype.card (Layer B Y D N) * (Fintype.card C * Fintype.card X) := by
  have h := (Nat.le_mul_of_pos_right _ pn).trans
    (room_le (Y:=Y) (D:=D) (N:=N) B sz)
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  simp only [Frame,Space,Store,Room,Fintype.card_prod]
  exact le_of_eq (by ring)
omit [DecidableEq D] [DecidableEq N] in
theorem child_le {C : Type} [Fintype C] [Fintype X] [Nonempty Y] [Nonempty D]
    (sz : Fintype.card (Bits (Rows q)) ≤ 256 * Fintype.card B.Source) :
    Fintype.card N * (Fintype.card (Names Y q × C) * Fintype.card X) ≤
      Fintype.card (Layer B Y D N) * (Fintype.card C * Fintype.card X) := by
  have h : Fintype.card (Names Y q) * Fintype.card N ≤ Fintype.card (Layer B Y D N) := by
    apply le_trans _ (room_le B sz)
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [Fintype.card_prod]
  exact le_of_eq (by ring)
end
end Sharp.Abel.Shared

/-! # Obtaining the local sparse and Fourier calls -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y I L W : Type} {n p q k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C D R : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] [AddCommGroup D] [Fintype D] [DecidableEq D] {G : Tone D} {S : Spectrum X}
    {Z₀ : X → Sq C} {ζ : ℂ} {τ σ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}
variable {c size A : ℕ}

def Outlet (ζ : ℂ) (f : Flag T) (Z₀ : X → Sq C) (c q size A τ : ℕ) :=
  2^(c*q) ≤ A ∨ ((∀ ξ, Z₀ ξ = 0) ∧ Supply ζ f c q size A τ)

namespace Outlet
omit [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] in
theorem down (u : Outlet ζ f Z₀ c q size A τ) (L : Type) [DecidableEq L]
    (le : n ≤ size) : Outlet ζ f (tagged L Z₀) c q n A τ := by
  rcases u with h | ⟨z,r⟩
  · exact Or.inl h
  · refine Or.inr ⟨fun ξ => ?_,fun W _ _ M sz => r W M (sz.trans le)⟩
    simp [tagged,tag,z]
omit [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] in
theorem take (u : Outlet ζ f Z₀ c q size A τ) {M R : Sq W}
    (sz : Fintype.card W ≤ size) (z : (∀ ξ, Z₀ ξ = 0) → R = 0)
    (sp : Sparse M (2^(c*q))) (m : CBound ζ M σ) (r : Commute M R) :
    CPaid ζ f R M A ((τ+1)*(σ+1)) := by
  rcases u with h | ⟨g,k⟩
  · exact ((CPaid.exact f (sp.happlies m) r).mono h).grow
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · rw [z g]
    exact CPaid.of_rate (k _ _ sz sp _ m)
end Outlet

def depth (Y R : Type) [Fintype Y] [Fintype R] (q m τ x : ℕ) :=
  (τ+1)*(leafCap x (q*q) m τ (budget Y q) (weightCap q R) + 1)
omit [DecidableEq Y] in
theorem budget_le (g : load Y ≤ c) : budget Y q ≤ 2^(c*q) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ g)
omit [Fintype C] [DecidableEq C] in
theorem anchor_zero (N I W Y D : Type) [DecidableEq N] [Fintype I] [DecidableEq I]
    [DecidableEq W] [Fintype Y] [DecidableEq Y] [DecidableEq D]
    (S : Spectrum X) (z : ∀ ξ, Z₀ ξ = 0) :
    anchor N I W Y D S Z₀ = 0 := by
  simp [anchor,tag,z,Spectrum.lift_const]
omit [DecidableEq R] in
omit [DecidableEq N] in
theorem local_permit (u : Outlet ζ f Z₀ c q size A τ)
    (B : Marker.Family (Rows q) q)
    (sz : Fintype.card (Bits (Rows q)) ≤ 256 * Fintype.card B.Source)
    (room : Fintype.card (Layer B Y D N) * (Fintype.card C * Fintype.card X) ≤ size)
    (pn : 0 < Fintype.card N)
    (g : load Y ≤ c)
    (su : CBound ζ S.U τ) (sv : CBound ζ S.V τ)
    (h : ∀ x y, CWeak ζ m (G.χ x y))
    (cell : CRate ζ f (tensor fun _ : Rows q => G.matrix) p τ) :
    Permit ζ f (Scratch Y q) (Rows q) (Digits Y q) Y S (tagged (Names Y q) Z₀) G m τ
      (budget Y q) (weightCap q R) (p+A+1) (depth Y R q m τ (Fintype.card X)) := by

  refine ⟨su,sv,h,?_,?_⟩
  · exact (cell.mono (by omega)).grow
      ((Nat.le_succ τ).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · intro M sp w k
    have eq : Fintype.card (Rows q) = q*q := by simp [Rows]
    rw [eq] at w
    have le := (frame_le (Y:=Y) (D:=D) (N:=N) (C:=C) (X:=X) B sz pn).trans room
    refine (u.take le ?_ (sp.mono (budget_le g)) w k).mono (by omega)
    intro z
    apply anchor_zero
    intro ξ
    simp [tagged,tag,z]
end
end Sharp.Abel.Shared

/-! # Trivial recursive calls in the last level -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X L : Type} {K : Type} {n b k : ℕ}
open Sharp.Walsh Sharp.Abel.Cell
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] {S : Spectrum X}
    {Z₀ : X → Sq C} {ζ : ℂ} {τ : ℕ}

variable {N T : Type} [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    {f : Flag T} {h : ℕ}
variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [DecidableEq C] in
theorem Lifted.cast {M : X → Sq C} (u : Lifted ζ f N S Z₀ M n τ) (e : N ≃ K) :
    Lifted ζ f K S Z₀ M n τ := by
  let b := e.prodCongr (Equiv.refl (C × X))
  refine (CPaid.reindex u b).of_eq ?_ ?_ <;>
    ext ⟨i,x⟩ ⟨j,y⟩ <;>
    simp [Matrix.reindex_apply,b,tag,Matrix.one_apply]
omit [DecidableEq C] in
theorem Lifted.to_fin {M : X → Sq C} (u : Lifted ζ f N S Z₀ M n τ)
    (e : k = Fintype.card N) :
    Lifted ζ f (Fin k) S Z₀ M n τ := u.cast (Fintype.equivFinOfCardEq e.symm)

theorem blank_labels (f : Flag T) (S : Spectrum X) (Z₀ : X → Sq C)
    (g : Unit → Sq L) (h : Tags g) (w : ∀ i, CBound ζ (g i) 0) :
    Lifted ζ f Unit S (tagged L Z₀)
      (sumOf (labelsOn C g) (fun _ _ => 1)) 0 0 := by
  have e : sumOf (labelsOn C g) (fun (_ : Unit) (_ : X) => 1) =
      fun _ => g () ⊗ₖ (1:Sq C) := by funext; simp [sumOf,labelsOn]
  rw [e]
  apply CPaid.exact
  · rw [S.lift_const,Nat.mul_zero]
    exact (Sparse.one.kron (((h.sparse ()).kron Sparse.one).kron Sparse.one)).hcheap
      ((CBound.one (t:=0)).kron (((w ()).kron (CBound.one (t:=0))).kron (CBound.one (t:=0))))
  · exact kron_comm (.refl _) (S.lift_comm _ _ fun _ =>
      kron_comm (.one_right _) (.one_left _))
end
end Sharp.Abel.Shared

/-! # A level's calls indexed by its remaining recursion depth -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y L : Type} {n q b k d m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D R T : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [AddCommGroup D]
    [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
    {G : Tone D} {S : Spectrum X} {f : Flag T} {ζ : ℂ} {c A L₀ τ i : ℕ}
    {B : Marker.Family (Rows q) q}

attribute [local irreducible] digit dense load tags budget tower count rounds

def reps (q : ℕ) : ℕ → ℕ
  | 0 => q
  | n+1 => digit^(n+1)

def widthAt (q b k : ℕ) := q*q*(k*b)

def fare (q b L A k : ℕ) := L*((widthAt q b k).sqrt+1)+A+1

def liftDepth (Y R : Type) [Fintype Y] [Fintype R] (q d m τ x k : ℕ) :=
  depth Y R q (k*m) τ x + (q*q*d^k+1)

def bill (Y : Type) [Fintype Y] (q : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => increment Y (f q) 0
  | n+1 => increment Y (f (digit^(n+1))) (bill Y q f n)

theorem count_at (e : i+n = rounds q) : count q i = reps q n := by
  rw [count_rule,←e]
  cases n <;> simp [reps]

theorem count_top (q : ℕ) : count q 0 = digit^(rounds q) := by
  have h : 0 < rounds q := by unfold rounds;omega
  rw [count_rule,ite_eq_left h,Nat.sub_zero]

structure Plan (Y R : Type) [Fintype Y] [Fintype R]
    (B : Marker.Family (Rows q) q) (ζ : ℂ) (f : Flag T) (S : Spectrum X) (G : Tone D)
    (c b L A m τ : ℕ) : Prop where
  big : 128 ≤ q
  budget : load Y ≤ c
  exponent : 2 ≤ m
  small : m ≤ 2^(q/4)
  bounds : G.Valid ζ m
  mark : Fintype.card (Bits (Rows q)) ≤ 256*Fintype.card B.Source
  packing : 2^(dense*digit) * Fintype.card R ≤ Fintype.card Y
  u : CBound ζ S.U τ
  v : CBound ζ S.V τ
  calls : Calls ζ f G q b L τ

theorem use_call (a : Calls ζ f G q b L₀ τ) (hi : i ≤ rounds q) (e : count q i = k) :
    CRate ζ f (tensor fun _ : Rows q => (G.power (Fin k)).matrix)
      (L₀*((widthAt q b k).sqrt+1)) τ := by
  subst k
  exact a i hi
omit [AddCommGroup D] [DecidableEq D] in
theorem cell_depth :
    overhead (Rows q) (Fin k → D) = q*q*(Fintype.card D)^k+1 := by
  rw [overhead,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
end
end Sharp.Abel.Shared

/-! # Square-root scaling of the cell transforms -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {n p q b k : ℕ}
open Branch
attribute [local irreducible] digit rounds count

theorem rounds_two (h : 1 ≤ q) : q ≤ 2^(rounds q) := by
  apply le_of_lt
  exact (Nat.log2_lt (by omega : q ≠ 0)).mp (by unfold rounds;omega)

theorem rounds_square (h : 1 ≤ q) : 2^(rounds q) ≤ (q+1)^2 := by
  have t : 2^q.log2 ≤ q := (Nat.le_log2 (by omega : q≠0)).mp le_rfl
  rw [rounds,pow_succ]
  exact (Nat.mul_le_mul_right 2 t).trans (by nlinarith)

theorem grid_square (n : ℕ) : digit^n = (65536^n)^2 := by
  have p : digit = 65536^2 := by unfold digit; decide
  rw [p,←pow_mul,Nat.mul_comm, pow_mul]

def unitRoot (q b : ℕ) := (q*q*b).sqrt + 1

theorem width_powers (q b n : ℕ) :
    widthAt q b (digit^n) = q*q*b * (65536^n)^2 := by
  rw [←grid_square,widthAt]
  ring

theorem root_width (q b n : ℕ) :
    (widthAt q b (digit^n)).sqrt + 1 ≤ unitRoot q b * 65536^n := by
  rw [width_powers,unitRoot]
  apply Nat.sqrt_lt'.mpr
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_sqrt' _) (by positivity)

theorem last_width (h : 1 ≤ q) :
    (widthAt q b q).sqrt + 1 ≤ unitRoot q b * q := by
  apply Nat.sqrt_lt'.mpr
  have t : widthAt q b q = q*q*b * q := by rw [widthAt]; ring
  rw [t,unitRoot,mul_pow]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_sqrt' _) h)
    (Nat.mul_le_mul_left _ (by rw [pow_two];exact Nat.le_mul_of_pos_left _ h))

theorem width_back (h : 1 ≤ q) (v : 1 ≤ b) (n : ℕ) :
    unitRoot q b * 65536^n ≤ 2*((widthAt q b (digit^n)).sqrt + 1) := by
  rw [width_powers,unitRoot]
  have t : 0 < (q*q*b).sqrt := Nat.sqrt_pos.mpr (by positivity)
  have y : (q*q*b).sqrt * 65536^n ≤ (q*q*b * (65536^n)^2).sqrt := by
    rw [Nat.le_sqrt',mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
  have k := Nat.le_mul_of_pos_left (65536^n) t
  rw [add_mul,one_mul]
  omega
end
end Sharp.Abel.Shared

/-! # Counting local marker, digit, sign, and cell registers -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {n q b k d : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D : Type} [Fintype Y] [DecidableEq Y] [Fintype D]
attribute [local irreducible] digit rounds count tower budget load

def symbols (Y : Type) [Fintype Y] := Fintype.card (Option (Kind Y))

def fixed (Y : Type) [Fintype Y] (q : ℕ) :=
  8 + q*q + Fintype.card Y*q + (symbols Y+2)*budget Y q

def slope (Y : Type) [Fintype Y] (q b : ℕ) :=
  (Fintype.card Y+1)*(q*q*b)

theorem stack_card (Y : Type) [Fintype Y] [DecidableEq Y] :
    Fintype.card (Stack Y n) = 2^(Fintype.card (Option Y)*n) := by
  unfold Stack Sharp.Shared.Stack Sharp.Cube
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,←pow_mul,mul_comm n]

theorem grid_le (hd : Fintype.card D ≤ 2^b) :
    Fintype.card (Grid (Rows q) Y (Fin k → D)) ≤ 2^(slope Y q b*k) := by
  simp only [Grid,Rows,Bank,Fintype.card_fun,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin,←pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans
  rw [←pow_mul,slope]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))

theorem sources_le (B : Marker.Family (Rows q) q) :
    Fintype.card B.Source ≤ 2^(q*q) := by
  apply (source_size B).2.trans
  simp [Bits,Rows,ZMod.card]

theorem volume_le (B : Marker.Family (Rows q) q) (hd : Fintype.card D ≤ 2^b) :
    volume B Y (Fin k → D) ≤ 2^(fixed Y q + slope Y q b*k) := by
  have s : Fintype.card (Scratch Y q) = 2^(symbols Y * budget Y q) :=
    stack_card _
  have n : Fintype.card (Names Y q) = 2^(2 * budget Y q) := by
    change Fintype.card (Stack Unit (budget Y q)) = _
    rw [stack_card,Fintype.card_option,Fintype.card_unit]
  simp only [volume,Layer,Cells,Fintype.card_prod,Fintype.card_unit,one_mul,
    Fintype.card_fin,s,n]
  have t := Nat.mul_le_mul (sources_le B)
    (Nat.mul_le_mul (digits_size (Y:=Y) (q:=q)) (grid_le (Y:=Y) (q:=q) (k:=k) hd))
  apply (Nat.mul_le_mul_left 256
    (Nat.mul_le_mul (Nat.mul_le_mul t le_rfl) le_rfl)).trans
  rw [show (256:ℕ) = 2^8 from rfl]
  simp only [←pow_add,fixed]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))

theorem stock_le (B : Marker.Family (Rows q) q) (hd : Fintype.card D ≤ 2^b) (n : ℕ) :
    stock B Y D n ≤ 2^((n+1)*fixed Y q + slope Y q b*(q+2*digit^n)) := by
  induction n with
  | zero =>
    rw [stock]
    apply (volume_le B hd).trans
    apply Nat.pow_le_pow_right (by decide)
    simp only [zero_add,one_mul]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))
  | succ n ih =>
    rw [stock]
    apply (Nat.mul_le_mul (volume_le B hd) ih).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have d : 2 ≤ digit := by unfold digit;decide
    have h : 2*digit^n ≤ digit^(n+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ d
    calc
      _ = (n+1+1)*fixed Y q + slope Y q b*(digit^(n+1)+(q+2*digit^n)) := by ring
      _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))
end
end Sharp.Abel.Shared

/-! # The full auxiliary reserve, summing cell widths geometrically -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {q b k : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D : Type} [Fintype Y] [DecidableEq Y] [Fintype D]
attribute [local irreducible] digit rounds count tower budget load
variable {c : ℕ}

theorem square_exp (q : ℕ) : q*q ≤ 2^(2*q) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
omit [DecidableEq Y] in
theorem fixed_size (hq : 8 ≤ q) (v : Fintype.card Y ≤ q) (s : symbols Y + 5 ≤ q) :
    fixed Y q ≤ q*budget Y q := by
  have t : 2 ≤ load Y := by unfold load;omega
  have a : q*q ≤ budget Y q := by
    rw [budget]
    exact (square_exp q).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ t))
  have b := (Nat.mul_le_mul_right q v).trans a
  have k : 8 ≤ budget Y q := hq.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans a)
  have z := Nat.mul_le_mul_right (budget Y q) s
  unfold fixed
  rw [Nat.add_mul] at z
  rw [Nat.add_mul (symbols Y)]
  omega
omit [DecidableEq Y] in
theorem labels_size (hq : 8 ≤ q) (v : Fintype.card Y ≤ q)
    (s : symbols Y + 5 ≤ q) (e : load Y + 2 ≤ c) :
    (rounds q + 1)*fixed Y q ≤ 2^(c*q) := by
  calc
    _ ≤ q*(q*budget Y q) := Nat.mul_le_mul (rounds_bound (by omega)) (fixed_size hq v s)
    _ ≤ 2^(2*q)*budget Y q := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (square_exp _)
    _ ≤ _ := by
      rw [budget,←pow_add,←Nat.add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : 2+load Y ≤ c))
omit [DecidableEq Y] in
theorem field_size (h : 1 ≤ q) (t : 3*(Fintype.card Y+1) ≤ c) :
    slope Y q b * (q+2*digit^(rounds q)) ≤ c * width q b 0 := by
  have z : q ≤ digit^(rounds q) := (rounds_two h).trans
    (Nat.pow_le_pow_left (by unfold digit;decide) _)
  rw [width,count_top]
  calc
    _ ≤ slope Y q b * (3*digit^(rounds q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3*(Fintype.card Y+1) * (q*q*(digit^(rounds q)*b)) := by rw [slope];ring
    _ ≤ _ := Nat.mul_le_mul_right _ t

theorem stock_size (B : Marker.Family (Rows q) q) (hd : Fintype.card D ≤ 2^b)
    (hq : 8 ≤ q) (l : c ≤ q) (k : 3*(Fintype.card Y+1) ≤ c)
    (s : symbols Y + 5 ≤ c) (e : load Y + 2 ≤ c) :
    stock B Y D (rounds q) ≤ reserve c q b := by
  apply (stock_le B hd _).trans
  rw [reserve,add_comm (c*_)]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (labels_size hq (by omega) (s.trans l) e) (field_size (by omega) k))
end
end Sharp.Abel.Shared
