import Submission.Sharp.SharedLabels

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Independent execution on disjoint images in a digit tuple -/
namespace Sharp
open Finset
noncomputable section

variable {Y I J : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {W : Type} [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype W] [DecidableEq W] {h b : ℕ}

variable {U : J → Finset I} (p : Packing U Y)

omit [Fintype J] in
theorem slice_diag (j : J) (d : I → Y) :
    slice p j d d ≠ 0 → ∃ z, d = p.slice j z := by
  classical
  rw [Marker.slice,wire.pair]
  simp
omit [Fintype J] in
theorem slice_off (j : J) (d c : I → Y) (ne : d ≠ c) : slice p j d c = 0 := by
  rw [Marker.slice,wire.pair]
  exact ite_eq_right (by rintro ⟨z,h,e⟩; exact ne (h.trans e.symm))
omit [Fintype J] in
theorem unique_slice {d : I → Y} {i j : J} (a : slice p i d d ≠ 0) (b : slice p j d d ≠ 0) :
    i=j := by
  obtain ⟨u,hu⟩ := slice_diag p i d a
  obtain ⟨v,hv⟩ := slice_diag p j d b
  exact Classical.byContradiction fun ne => p.distinct ne u v (hu.symm.trans hv)

def circuitAt (M : J → Sq W) (d : I → Y) := ∑ j, (slice p j d d) • M j
end Shared
end
end Sharp

/-! # Price and commutation of the middle operation -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {m l : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] [Fintype W] [DecidableEq W]
    {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

open Roster
variable {M : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]

def repack (C M D W X : Type) :
    ((C × M × D × W) × X) ≃ D × ((C × M × W) × X) where
  toFun t := (t.1.2.2.1, (t.1.1,t.1.2.1,t.1.2.2.2), t.2)
  invFun t := ((t.2.1.1, t.2.1.2.1, t.1, t.2.1.2.2), t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
omit [Fintype C]
    [DecidableEq C]
    [Fintype W]
    [DecidableEq W]
    [Fintype M]
    [DecidableEq M]
    [Fintype D]
    [DecidableEq D] in
theorem repack_eq (P : Sq C) (R : Sq M) (d : Sq D) (B : Sq W) (v : X → ℚ) :
    Matrix.reindex (repack C M D W X) (repack C M D W X)
      (S.lift (fun ξ => atom (v ξ • P) R d B)) =
    d ⊗ₖ ((P ⊗ₖ (R ⊗ₖ B)) ⊗ₖ (S.scalar v)) := by
  have eq : (fun ξ => atom (v ξ • P) R d B) = (fun ξ => v ξ • atom P R d B) :=
    funext fun _ => atom_scale ..
  rw [eq,S.lift_scaled]
  ext ⟨i,⟨c,m,w⟩,x⟩ ⟨j,⟨e,l,z⟩,y⟩
  simp [Matrix.reindex_apply,atom,repack]
  ring

namespace Roster
variable (r : Roster I q) (a : Request J S C b Z₀)
    (p : Packing (r.sites (J:=J)) Y)

def bank (u : r.Job J) (Y : Type) [Fintype Y] [DecidableEq Y] :=
  ((r.weight u • a.P u.1) ⊗ₖ (flip (r.area u) ⊗ₖ (1:Sq (Mem I Y b)))) ⊗ₖ a.K q u.1
omit [DecidableEq C] in
theorem bank_eq :
    let e := repack C (Bits I) (I → Y) (Mem I Y b) X
    Matrix.reindex e e (S.lift (r.center a p)) =
      ∑ u, slice p u ⊗ₖ r.bank a u Y := by
  dsimp only
  let M := fun (u : r.Job J) (ξ : X) =>
    atom (r.mul a ξ u) (flip (r.area u)) (slice p u) (1:Sq (Mem I Y b))
  have g : r.center a p = fun ξ => ∑ u, M u ξ := rfl
  rw [g,S.lift_sum M]
  have add (B : r.Job J → Sq (Room C I Y b X)) :
      let e := repack C (Bits I) (I → Y) (Mem I Y b) X
      Matrix.reindex e e (∑ u, B u) = ∑ u, Matrix.reindex e e (B u) := by
    ext; simp [Matrix.reindex_apply,Matrix.sum_apply]
  rw [add]
  apply sum_congr rfl
  intro u _
  have meq : M u = fun ξ => atom (a.sign q u.1 ξ • (r.weight u • a.P u.1))
      (flip (r.area u)) (slice p u) (1:Sq (Mem I Y b)) := by
    funext ξ
    rw [smul_comm]
    rfl
  rw [meq,repack_eq]
  rfl

theorem center_comm :
    Commute (S.lift (r.center a p)) (refOp S Z₀ I Y b) := by
  apply Spectrum.lift_comm
  intro ξ
  apply Commute.sum_left
  intro u _
  exact atom_comm (((a.comm u.1 ξ).smul_left _).smul_left _)
    (.one_right _) (.one_right _) (.one_right _)
end Roster
end Shared
end
end Sharp

/-! # Pricing the spectral construction before extracting the exposed block -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype J] {q b : ℕ}

variable {S : Spectrum X} {Z₀ : X → Sq C}

open Roster
variable (a : Request J S C b Z₀) (f : Family I (2*q))
    (p : Packing ((negative f).sites (J:=J)) Y)

theorem middle_comm : Commute (middleOp a f p) (reference q b I Y S Z₀) := by
  classical
  exact kron_comm (.refl _) ((negative f).center_comm a p)
end Shared
end
end Sharp

/-! # Explicit size bound for all the registers -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type} {n : ℕ}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype I] [DecidableEq I] {q b : ℕ}

def width (q b : ℕ) := 4*q^2*b
def reserve (c q b : ℕ) := 2^(c * width q b + 2^(c*q))

theorem tag_card (Y : Type) [Fintype Y] [DecidableEq Y] (n : ℕ) :
    Fintype.card (Tag Y n) = 2^(Fintype.card (Option (Kind Y)) * n) := by
  unfold Tag Stack Cube
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,←pow_mul,mul_comm n]

theorem mem_card (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] (b : ℕ) :
    Fintype.card (Mem I Y b) = 2^((Fintype.card Y+1)*Fintype.card I*b) := by
  unfold Mem Bank Row Cube
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_option,←pow_mul]
  congr 1
  ring

theorem aux_card (q b : ℕ) (size : Fintype.card Y = 2^32) :
    Fintype.card (Aux I Y q b) =
      2^(Fintype.card (Option (Kind Y))*length q + Fintype.card I +
         32*Fintype.card I + (Fintype.card Y+1)*Fintype.card I*b) := by
  have dc : Fintype.card (I → Y) = 2^(32 * Fintype.card I) := by
    rw [Fintype.card_fun,size,←pow_mul]
  unfold Aux Digit.Pool Digit.Space
  change Fintype.card (Tag Y (length q) × Bits I × (I → Y) × Mem I Y b) = _
  simp only [Fintype.card_prod,tag_card,Walsh.card,dc,mem_card,←pow_add,add_assoc]

theorem grid_card (q : ℕ) :
    Fintype.card (Cluster.Slot (2*q)) = 4*q^2 := by
  simp only [Cluster.Slot,Fintype.card_prod,Fintype.card_fin]
  ring

theorem cost_bound {u c q : ℕ} (pu : u+142 ≤ c) (pq : 1 ≤ q) :
    u * length q ≤ 2^(c*q) := by
  have b : u ≤ 2^(u*q) := (Nat.le_mul_of_pos_right _ pq).trans
    (Nat.lt_two_pow_self).le
  apply (Nat.mul_le_mul_right (length q) b).trans
  rw [length,←pow_add,←add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ pu)

theorem fits {c : ℕ} (size : Fintype.card Y = 2^32)
    (k : Fintype.card (Option (Kind Y))+142 ≤ c)
    (d : Fintype.card Y+34 ≤ c) (pq : 1 ≤ q) (pb : 1 ≤ b) :
    Fintype.card (Aux (Cluster.Slot (2*q)) Y q b) ≤ reserve c q b := by
  rw [aux_card q b size,grid_card,reserve,width]
  apply Nat.pow_le_pow_right (by decide)
  have z := cost_bound k pq
  have u := Nat.le_mul_of_pos_right (4*q^2) pb
  have v := Nat.mul_le_mul_right (4*q^2*b) d
  nlinarith only [z,u,v]
omit [DecidableEq C] [DecidableEq X] in
theorem full_fits {c : ℕ} (bound : Fintype.card (Aux I Y q b) ≤ reserve c q b) :
    Fintype.card (Full C I Y q b X) ≤ reserve c q b * (Fintype.card C * Fintype.card X) := by
  rw [Fintype.card_congr (arrange C I Y q b X),Fintype.card_prod,
    Fintype.card_prod (α:=C)]
  exact Nat.mul_le_mul_right _ bound
end Shared
end
end Sharp

/-! # Supply interface for the three uses of shared chirps -/
namespace Sharp
open Finset
noncomputable section

variable {Y I : Type}

namespace Shared
open Marker Digit Cell Majority Walsh Binary
variable [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] {q h b : ℕ}

variable {c r : ℕ}

structure Enough (Y : Type) [Fintype Y] (c : ℕ) : Prop where
  tag : Fintype.card (Option (Kind Y)) + 142 ≤ c
  cells : Fintype.card Y + 34 ≤ c
  calls : 10000*parts Y ≤ c
omit [DecidableEq Y] in
theorem Enough.terms (h : Enough Y c) (q : ℕ) : length q ≤ 2^(c*q) := by
  have := h.tag
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
omit [DecidableEq Y] in
theorem Enough.budget (h : Enough Y c) (p : ℕ) :
    10000 * (parts Y*p) ≤ c*p := by
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ h.calls

theorem Enough.volume (h : Enough Y c) (pr : 1 ≤ r) (f : Family I (2*q))
    (bound : Fintype.card (Aux I Y q b) ≤ reserve c q b) :
    r^(parts Y) * Fintype.card (Sample f Y b) ≤ reserve c q b * r^c := by
  rw [mul_comm]
  have := h.calls
  exact Nat.mul_le_mul ((sample_le f).trans bound) (Nat.pow_le_pow_right pr (by omega))
end Shared
end
end Sharp
