import Submission.Sharp.SharedPhysical

set_option autoImplicit false

set_option maxRecDepth 7000

/-! # Restricting independent copies and changing auxiliary coordinates -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {X I J : Type}

set_option synthInstance.maxSize 1024
open Marker
variable [Fintype I] [DecidableEq I] [Fintype X] {R : Sq X} [Fintype J] [DecidableEq J] {a : ℕ}

namespace Paid

theorem commute_three (M : Sq (I × J × X)) (R : Sq X) :
    Commute M ((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R)) ↔
    ∀ (i j : I) (a b : J) (x y : X),
      (∑ z, M (i,a,x) (j,b,z)*R z y) = ∑ z, R x z * M (i,a,z) (j,b,y) := by
  have eq (i j : I) (a b : J) (x y : X) :
      (M * ((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R))) (i,a,x) (j,b,y) =
      ∑ z, M (i,a,x) (j,b,z)*R z y := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]
  have rev (i j : I) (a b : J) (x y : X) :
      (((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R)) * M) (i,a,x) (j,b,y) =
      ∑ z, R x z * M (i,a,z) (j,b,y) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]
  constructor
  · intro h i j a b x y
    rw [←eq,←rev,h.eq]
  · intro h
    change _*_=_*_
    ext ⟨i,a,x⟩ ⟨j,b,y⟩
    rw [eq,rev,h]
end Paid
end
end Sharp

/-! # Cancellation summed over all placements and all private chirps -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 230000
open scoped Kronecker
variable {X Y Z I J : Type} {l : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

namespace Roster
variable (r : Roster I q) (a : Request J S C b Z₀)

theorem direct_eval (Y : Type) [Fintype Y] [DecidableEq Y] (ξ : X) :
    total (r.direct a (Y:=Y)) ξ =
    ∑ u : r.Job J, raise (r.weight u • a.P u.1) (r.area u)
      (Majority.read (r.p.word u.2.2) (main (r.rows u) Y (a.x u.1 ξ) (a.y u.1 ξ))) := by
  unfold total
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro u _
  have wf : (r.rows u).Fits (r.p.word u.2.2) := r.fits _ _
  rw [main_read wf (r.locate u),raise_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [raise_sum]
  apply sum_congr rfl
  intro d _
  rw [Matrix.kronecker_smul,raise_smul]
  rfl

theorem direct_eq (Y : Type) [Fintype Y] [DecidableEq Y] (ξ : X) :
    total (r.direct a (Y:=Y)) ξ =
    ∑ j, ∑ i, raise (a.P j) (r.family.pick i).area
      (r.p.val (main (r.family.pick i) Y (a.x j ξ) (a.y j ξ))) := by
  rw [direct_eval,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Pack.val,raise_sum,raise_smul]
  rfl
omit [DecidableEq C] in
theorem correction_eq (Y : Type) [Fintype Y] [DecidableEq Y] (ξ : X) :
    correction r.area (r.mul a ξ) (r.fx (Y:=Y) a ξ) =
    ∑ j, ∑ i, raise (a.sign q j ξ • a.P j) (r.family.pick i).area
      (r.p.val (erase (r.family.pick i) Y (a.x j ξ) (a.y j ξ))) := by
  rw [correction,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Pack.val,raise_sum]
  apply sum_congr rfl
  intro l _
  rw [raise_smul,erase_read (r.fits i l) (r.locate (j,i,l)),raise_sum]
  apply sum_congr rfl
  intro z _
  rw [raise_sum]
  rfl

def frame (B : Sq W) (M : Sq D) (Z : Type) [DecidableEq Z] :=
  B ⊗ₖ (M ⊗ₖ (1 : Sq Z))

def signal (f : Family I (2*q)) := ∑ i, rise (f.pick i).area

theorem cancel (f : Family I (2*q)) (p : Packing ((negative f).sites (J:=J)) Y) (ξ : X) :
    total ((positive f).direct a (Y:=Y)) ξ -
      total ((negative f).collect a p) ξ * (negative f).center a p ξ *
        total ((negative f).spread a p) ξ =
    frame (a.aggregate q ξ) (signal f) (Digit.Pool I Y b) := by
  classical
  rw [packed,correction_eq,direct_eq,←sum_sub_distrib,frame,Request.aggregate,sum_kron]
  apply sum_congr rfl
  intro j _
  change (∑ i : f.Id, raise (a.P j) (f.pick i).area
    ((good (2*q) q).val (main (f.pick i) Y (a.x j ξ) (a.y j ξ)))) -
    (∑ i : f.Id, raise (a.sign q j ξ • a.P j) (f.pick i).area
    ((bad (2*q) q).val (Digit.erase (f.pick i) Y (a.x j ξ) (a.y j ξ)))) = _
  rw [←sum_sub_distrib,signal,sum_kron,kron_sum]
  apply sum_congr rfl
  intro i _
  exact cancel_chirp (f.pick i) (a.P j) q Y (a.x j ξ) (a.y j ξ)
end Roster
end Shared
end
end Sharp

/-! # A uniform constant number of sparse leaves and cell changes -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {Y : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

variable {T : Type} [Fintype T] [DecidableEq T]

abbrev Tag (Y : Type) (n : ℕ) := Stack (Kind Y) n

def tag (T : Type) [DecidableEq T] (A : Sq W) := (1:Sq T) ⊗ₖ A

def charge (Y : Type) [Fintype Y] := 20^(Fintype.card (Kind Y)+1)
end Shared
end
end Sharp

/-! # One formula for the entire shared operation -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I J : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype W] [DecidableEq W] in
theorem lift_sub (S : Spectrum X) (A B : X → Sq W) :
    S.lift (fun ξ => A ξ - B ξ) = S.lift A - S.lift B := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [Spectrum.lift_apply,Matrix.sub_apply,Spectrum.scalar_apply,mul_sub,sub_mul,
    sum_sub_distrib]
omit [Fintype W] [DecidableEq W] in
theorem tag_sub (T : Type) [DecidableEq T] (A B : Sq W) :
    tag T (A-B) = tag T A - tag T B := kron_sub _ _ _
omit [DecidableEq W] in
theorem tag_mul (T : Type) [Fintype T] [DecidableEq T] (A B : Sq W) :
    tag T (A*B) = tag T A * tag T B := by
  rw [tag,tag,tag,←Matrix.mul_kronecker_mul,one_mul]

def length (q : ℕ) := 2^(142*q)
def parts (Y : Type) [Fintype Y] := charge Y + (charge Y + 1 + charge Y) + 1

abbrev Aux (I Y : Type) (q b : ℕ) := Tag Y (length q) × Bits I × Digit.Pool I Y b
abbrev Full (C I Y : Type) (q b : ℕ) (X : Type) := Tag Y (length q) × Room C I Y b X
open Roster

def goal (a : Request J S C b Z₀) (f : Family I (2*q)) (Y : Type) [Fintype Y]
    [DecidableEq Y] : Sq (Full C I Y q b X) :=
  tag (Tag Y (length q)) (S.lift fun ξ => frame (a.aggregate q ξ) (signal f) (Digit.Pool I Y b))

def middleOp (a : Request J S C b Z₀) (f : Family I (2*q))
    (p : Packing ((negative f).sites (J:=J)) Y) : Sq (Full C I Y q b X) :=
  tag (Tag Y (length q)) (S.lift ((negative f).center a p))
end Shared
end
end Sharp

/-! # Restoring the independent-copy coordinates -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {X Y I J : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}
variable {T : Type} [Fintype T] [DecidableEq T]
open Roster

def shuffle (T C W X : Type) :
    (T × (C × W) × X) ≃ (T × W) × (C × X) where
  toFun z := ((z.1,z.2.1.2),z.2.1.1,z.2.2)
  invFun a := (a.1.1,(a.2.1,a.1.2),a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] in
theorem restore (T : Type) [DecidableEq T] (A : X → Sq C) (B : Sq W) :
    Matrix.reindex (shuffle T C W X) (shuffle T C W X)
      (tag T (S.lift (fun ξ => A ξ ⊗ₖ B))) =
    tag T B ⊗ₖ S.lift A := by
  ext ⟨⟨a,u⟩,i,x⟩ ⟨⟨c,v⟩,j,y⟩
  change (1 : Sq T) a c * S.scalar (fun ξ => A ξ i j * B u v) x y =
    ((1 : Sq T) a c * B u v) * S.scalar (fun ξ => A ξ i j) x y
  simp only [mul_comm _ (B u v),Spectrum.scalar_smul,Matrix.smul_apply,smul_eq_mul]
  ring

abbrev arrange (C I Y : Type) (q b : ℕ) (X : Type) :
    Full C I Y q b X ≃ Aux I Y q b × (C × X) :=
  shuffle (Tag Y (length q)) C (Bits I × Digit.Pool I Y b) X

def reference (q b : ℕ) (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (S : Spectrum X) (Z₀ : X → Sq C) :=
  tag (Tag Y (length q)) (refOp S Z₀ I Y b)

def mark (f : Family I (2*q)) (Y : Type) [Fintype Y] [DecidableEq Y] (b : ℕ) :=
  tag (Tag Y (length q)) (signal f ⊗ₖ (1 : Sq (Digit.Pool I Y b)))

def basis (I : Type) [Fintype I] [DecidableEq I] (q b : ℕ) (k : Kind Y) :=
  tag (Tag Y (length q))
    (tag (Bits I) (tag (I → Y) (common k.1 k.2 b I)))
omit [DecidableEq C] in
theorem restore_goal (a : Request J S C b Z₀) (f : Family I (2*q)) :
    Matrix.reindex (arrange C I Y q b X) (arrange C I Y q b X) (goal a f Y) =
    mark f Y b ⊗ₖ a.target q := by
  unfold goal frame mark arrange
  rw [restore,a.realize]
omit [Fintype C] [DecidableEq C] in
theorem restore_ref :
    Matrix.reindex (arrange C I Y q b X) (arrange C I Y q b X) (reference q b I Y S Z₀) =
    (1 : Sq (Aux I Y q b)) ⊗ₖ S.lift Z₀ := by
  unfold reference refOp control atom arrange
  rw [restore]
  simp [tag]
omit [Fintype C] in
theorem restore_change (k : Kind Y) :
    Matrix.reindex (arrange C I Y q b X) (arrange C I Y q b X)
      (tag (Tag Y (length q)) (changeOp S C I b k)) =
    basis I q b k ⊗ₖ (1 : Sq (C × X)) := by
  unfold changeOp base atom arrange
  rw [restore,S.lift_one]
  rfl
end Shared
end
end Sharp

/-! # The copy block exposed by the markers -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y I : Type}

set_option synthInstance.maxSize 1024
namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {q b : ℕ}

abbrev Sample (f : Family I (2*q)) (Y : Type) (b : ℕ) :=
  Tag Y (length q) × f.Source × Digit.Pool I Y b

def port (f : Family I (2*q)) (Y : Type) (b : ℕ) (w : f.Source ↪ Bits I) :
    Sample f Y b ↪ Aux I Y q b where
  toFun a := (a.1, w a.2.1, a.2.2)
  inj' a c e := by
    obtain ⟨e,u⟩ := Prod.mk.inj e
    obtain ⟨v,t⟩ := Prod.mk.inj u
    exact Prod.ext e (Prod.ext (w.injective v) t)

theorem sample_le (f : Family I (2*q)) :
    Fintype.card (Sample f Y b) ≤ Fintype.card (Aux I Y q b) :=
  Fintype.card_le_of_injective _ (port f Y b f.src).injective

theorem sample_cover (f : Family I (2*q)) :
    Fintype.card (Aux I Y q b) ≤ 10000 * Fintype.card (Sample f Y b) := by
  simp only [Sample,Aux,Fintype.card_prod]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f.bound)).trans (le_of_eq (by ring))

theorem sample_pos [Nonempty Y] (f : Family I (2*q)) :
    0 < Fintype.card (Sample f Y b) := by
  have q₀ : 0 < Fintype.card (Aux I Y q b) := Fintype.card_pos
  have z := sample_cover (Y:=Y) (b:=b) f
  omega

theorem mark_eq (f : Family I (2*q)) :
    (mark f Y b).submatrix (port f Y b f.dst) (port f Y b f.src) =
    (1 : Sq (Sample f Y b)) := by
  ext ⟨t,u,z⟩ ⟨s,v,w⟩
  have e := congrArg (fun A : Sq f.Source => A u v) f.isolate
  change Roster.signal f (f.dst u) (f.src v) = (1 : Sq f.Source) u v at e
  change (1:Sq (Tag Y (length q))) t s * (Roster.signal f (f.dst u) (f.src v) *
    (1:Sq (Digit.Pool I Y b)) z w) = _
  rw [e]
  simp [Matrix.one_apply,mul_ite]
  split_ifs <;> grind
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem reindex_back (e : X ≃ Y) (M : Sq X) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
  ext
  simp [Matrix.reindex_apply]
end Shared
end
end Sharp
