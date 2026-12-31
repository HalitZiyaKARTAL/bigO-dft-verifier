import Submission.Sharp.PDeck

set_option autoImplicit false

set_option maxHeartbeats 360000
set_option maxRecDepth 7800

/-! # Bounds on the control space, word encodings, and intermediate paths -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section

namespace Panel
open Sharp.Uniform.Panel (groups)
open Sharp.Uniform.Zed.Team
variable {B r m : ℕ}

theorem menu_bound {d : ℕ} (p : 1 ≤ d) :
    menuSize d (menuSize d 1) ≤ 2^(4*d*d) := by
  have e : menuSize d 1 = 2^(2*d) := by
    rw [menuSize,two_mul,pow_add]
  have a : menuSize d 1+1 ≤ 2^(2*d+1) := by
    rw [e,pow_succ]
    have := Nat.two_pow_pos (2*d)
    omega
  apply (Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left a d)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem pad_bound {A : Tile (r*r)} (v : A.Valid B) (fit : r*r ≤ m) :
    A.size^groups r m ≤ 2^(2*B*m) := by
  apply (Nat.pow_le_pow_left v.size _).trans
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  have a := Nat.div_mul_le_self m (r*r)
  have g : groups r m*(r*r) ≤ 2*m := by
    unfold groups
    rw [Nat.succ_mul]
    omega
  exact (show B*r*r*groups r m = B*(groups r m*(r*r)) by ring).le.trans
    ((Nat.mul_le_mul_left _ g).trans_eq (by ring))

theorem path_bound {A : Tile (r*r)} (v : A.Valid B) (b : 1 ≤ B)
    (hr : 0 < r) (fit : r*r ≤ m) {w : ℕ} (rw' : r ≤ w) :
    (A.size^groups r m)^(B*r+1) ≤ (2^(w*m))^(4*B*B) := by
  apply (Nat.pow_le_pow_left (pad_bound v fit) _).trans
  rw [← pow_mul,← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  have a : B*r+1 ≤ 2*(B*w) := by
    have := Nat.mul_pos b hr
    have := Nat.mul_le_mul_left B rw'
    omega
  exact (Nat.mul_le_mul_left _ a).trans_eq (by ring)

theorem sq_fit (_b : 1 ≤ B) (r : ℕ) {m : ℕ}
    (fit : stages B r * stages B r * (r*r) ≤ m.sqrt) :
    r*r ≤ m :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos stages_pos stages_pos)).trans
    (fit.trans (Nat.sqrt_le_self _))
end Panel
end
end Sharp.Uniform.Zed

/-! # The setup bound for two successive rounds -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Uniform.Zed.Team

open Sharp.Uniform.Panel (groups)
set_option synthInstance.maxSize 2400
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m : ι → ℕ} {J : ι → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {j : Space b J} {a : Bands.Frame b m}

open Sharp.Uniform.Recipe
variable {h : ι → ℕ}

variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Panel
open Sharp.Uniform.Zed.Team

theorem make (hm : b.PolyWord m) (M : Small b.size (fun i => 2^(R i*m i)))
    (big : 1 ≤ B) (low : ∀ i, 2 ≤ R i)
    (length : ∀ i, stages B (R i)*stages B (R i)*(R i*R i) ≤ (m i).sqrt)
    (width : b.PolyWord R) (known : Tile.Known b A)
    (valid : ∀ i, (A i).Valid B) (ink : ∀ i j, ((A i).stage j).Inked) :
    Deck b A m B := by
  have hr (i) : 0 < R i := Nat.lt_of_succ_lt (low i)
  have le (i) := sq_fit big (R i) (length i)
  have small : Small b.size fun i => 2^m i :=
    M.mono fun i => Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (hr i))
  have cap : Small b.size fun i => (A i).size ^ groups (R i) (m i) := by
    refine (small.pow (2*B)).mono fun i => ?_
    apply (pad_bound (valid i) (le i)).trans
    rw [← pow_mul,Nat.mul_comm (m i)]
  have frame : Bands.Frame b (fun i => groups (R i) (m i)) :=
    ⟨(hm.div (width.mul width)).add (.wc 1), small.mono fun i =>
      Nat.pow_le_pow_right (by decide) (groups_le (low i)
        ((Nat.mul_pos (hr i) (hr i)).trans_le (le i)))⟩
  let a : Round b A (fun i => groups (R i) (m i)) B :=
    ⟨frame,width,cap,known,valid,ink⟩
  refine ⟨big,low,⟨hm,small⟩,a,length,?_,?_,?_⟩
  · refine (small.pow (2*B)).mono fun i => ?_
    rw [show 4=2^2 by decide,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h := ((Nat.le_mul_of_pos_left _ (hr i)).trans (le i))
      rw [Nat.mul_comm (m i),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  · refine (small.pow (4*B*B)).mono fun i => ?_
    apply (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (B*R i))).trans
    apply (menu_bound (Nat.mul_pos big (hr i))).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((show 4*(B*R i)*(B*R i) = R i*R i*(4*B*B) by ring).le.trans
        (Nat.mul_le_mul_right _ (le i)))
  · exact (M.pow (4*B*B)).mono fun i => path_bound (valid i) big (hr i) (le i) (Nat.le_refl (R i))
end Panel
end
end Sharp.Uniform.Zed
