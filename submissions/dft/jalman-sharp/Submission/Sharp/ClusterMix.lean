import Submission.Sharp.ClusterCoarseExtract
import Submission.Sharp.SharedBound

set_option autoImplicit false

set_option maxRecDepth 5000

/-! # Splitting the character of a private pair into equal blocks of positions -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {X : Type}

namespace Cross
open Walsh
variable {q b : ℕ}

def chunk (q b : ℕ) (x : Cube (q*b)) (a : ℕ) : Cube b :=
  if h : a<q then fun i => x (finProdFinEquiv (⟨a,h⟩,i)) else 0

def pad (a : Fin q) (z : Cube b) : Cube (q*b) :=
  fun i => if (finProdFinEquiv.symm i).1 = a then z (finProdFinEquiv.symm i).2 else 0

theorem chunk_at (x : Cube (q*b)) (a : Fin q) (i : Fin b) :
    chunk q b x a.val i = x (finProdFinEquiv (a,i)) := by
  rw [chunk,dite_eq_left a.isLt]

theorem pad_at (a j : Fin q) (z : Cube b) :
    chunk q b (pad a z) j.val = if j=a then z else 0 := by
  funext l
  rw [chunk_at,pad,Equiv.symm_apply_apply]
  split <;> rfl

theorem chunks (q b : ℕ) (x y : Cube (q*b)) :
    Digit.chirp q (chunk q b x) (chunk q b y) = H (Fin (q*b)) x y := by
  rw [Digit.chirp,← Fin.prod_univ_eq_prod_range,H_apply,← finProdFinEquiv.prod_comp,
    Fintype.prod_prod_type]
  simp only [Digit.sign,H_apply,chunk_at]

theorem padded (x : Cube (q*b)) (a : Fin q) (z : Cube b) :
    H (Fin b) (chunk q b x a.val) z = H (Fin (q*b)) x (pad a z) := by
  rw [← chunks,Digit.chirp,← Fin.prod_univ_eq_prod_range]
  symm
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · simp [Digit.sign,pad_at]
  · intro j _ ne
    simp [Digit.sign,pad_at,ne]
variable [Fintype X] [DecidableEq X]

theorem chunk_chars (x : X → Cube (q*b)) (S : Spectrum X)
    (h : ∀ z, S.Phase (fun ξ => H (Fin (q*b)) (x ξ) z)) :
    Sharp.Shared.Characters S (fun ξ => chunk q b (x ξ)) := by
  intro a z
  by_cases e : a<q
  · have g := h (pad (⟨a,e⟩ : Fin q) z)
    simp only [← padded] at g
    exact g
  · simp only [chunk,dite_eq_right e,zero_left]
    exact Spectrum.Phase.const S _
end Cross
end Cluster
end
end Sharp

/-! # Chirp conjugation diagonalizes translations on one private pair -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Cross
open Walsh Lift
variable {p : ℕ}

def B (p : ℕ) : Matrix (Pair p) (Pair p) ℚ :=
  Matrix.of fun u v => H (Fin p) u.1 v.2 * H (Fin p) u.2 v.1

def phase (u : Pair p) := H (Fin p) u.1 u.2

def D (p : ℕ) : Matrix (Pair p) (Pair p) ℚ := Matrix.diagonal phase

def volume (p : ℕ) : ℚ := ((2:ℚ)^p)*((2:ℚ)^p)

theorem B_square (p : ℕ) : B p * B p =
    volume p • (1 : Matrix (Pair p) (Pair p) ℚ) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  trans (∑ a, H (Fin p) y a * H (Fin p) a v) * (∑ b, H (Fin p) x b * H (Fin p) b u)
  · rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [B,Matrix.of_apply]
    ring
  · simp only [orthogonal,Fintype.card_fin,Prod.mk.injEq,volume]
    split_ifs <;> simp_all

theorem B_add (x y z : Pair p) : B p x (y+z) = B p x y * B p x z := by
  simp only [B,Matrix.of_apply,Prod.fst_add,Prod.snd_add,add_right]
  ring

theorem by_chirp (p : ℕ) : D p * chirp p * D p = B p := by
  ext x y
  have e : chirp p x y = H (Fin p) (x.1+y.1) (x.2+y.2) := (mask_eq _ _).symm
  rw [D,Matrix.mul_diagonal,Matrix.diagonal_mul,e,Walsh.add,add_right,add_right,
    Walsh.symm y.1 x.2]
  unfold phase
  simp only [B,Matrix.of_apply]
  have aa := same x.1 x.2
  have bb := same y.1 y.2
  trans (H (Fin p) x.1 x.2 * H (Fin p) x.1 x.2) *
      (H (Fin p) y.1 y.2 * H (Fin p) y.1 y.2) * (H (Fin p) x.1 y.2 * H (Fin p) x.2 y.1)
  · ring
  · rw [aa,bb,one_mul,one_mul]

theorem D_diagonal (v : Pair p → ℚ) :
    D p * Matrix.diagonal v * D p = Matrix.diagonal v := by
  ext x y
  rw [D,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : x=y
  · subst y
    rw [mul_comm,← mul_assoc]
    simp [phase]
  · simp [h]

theorem diagonalize (v : Pair p → ℚ) :
    D p * chirp p * Matrix.diagonal v * chirp p * D p =
      B p * Matrix.diagonal v * B p := by
  conv_lhs => rw [← D_diagonal v]
  rw [← by_chirp]
  simp only [Matrix.mul_assoc]

def character (z x : Pair p) := B p x z / volume p

theorem right_shift (z : Pair p) :
    Matrix.diagonal (character z) * B p = (volume p)⁻¹ • (B p * perm (Equiv.addRight z)) := by
  ext x y
  rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,mul_perm,Equiv.coe_addRight,B_add,character]
  ring

theorem translation (z : Pair p) :
    B p * Matrix.diagonal (character z) * B p = perm (Equiv.addRight z) := by
  rw [Matrix.mul_assoc,right_shift,Matrix.mul_smul,← Matrix.mul_assoc,B_square,Matrix.smul_mul,
    Matrix.one_mul,smul_smul,inv_mul_cancel₀ (show volume p ≠ 0 by unfold volume; positivity),one_smul]
variable {I : Type} [Fintype I]

def spectrum (δ : I → Pair p) (c : I → ℚ) (v : Pair p) :=
  ∑ i, c i * character (δ i) v

theorem synthesize (δ : I → Pair p) (c : I → ℚ) :
    D p * chirp p * Matrix.diagonal (spectrum δ c) * chirp p * D p =
      ∑ i, c i • perm (Equiv.addRight (δ i)) := by
  rw [diagonalize]
  have e : Matrix.diagonal (spectrum δ c) =
      ∑ i, c i • Matrix.diagonal (character (δ i)) := by
    ext x y
    by_cases h : x=y <;> simp [Matrix.sum_apply,h,spectrum]
  rw [e,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,translation]
end Cross
end Cluster
end
end Sharp

/-! # The private crossed Walsh spectrum and its quadratic phase -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

namespace Cross
open Walsh Lift
variable {p : ℕ}

theorem volume_ne (p : ℕ) : volume p ≠ 0 := by unfold volume; positivity

def basis (p : ℕ) : Spectrum (Pair p) where
  U := B p
  V := (volume p)⁻¹ • B p
  uv := by rw [Matrix.mul_smul,B_square,smul_smul,inv_mul_cancel₀ (volume_ne _),one_smul]
  vu := by rw [Matrix.smul_mul,B_square,smul_smul,inv_mul_cancel₀ (volume_ne _),one_smul]

theorem sparse_char (z : Pair p) : (basis p).Phase (fun x => B p x z) := by
  have h : Matrix.diagonal (character z) =
      (volume p)⁻¹ • Matrix.diagonal (fun x => B p x z) := by
    ext x y
    by_cases e : x=y <;> simp [e,character,div_eq_mul_inv,mul_comm]
  have e := translation z
  rw [h,Matrix.mul_smul,Matrix.smul_mul] at e
  unfold Spectrum.Phase Spectrum.scalar
  simp only [basis,Matrix.smul_mul,e]
  exact Ordered.signed_sparse (Equiv.addRight z) (fun _ => 1)

theorem phase_kernel (p : ℕ) :
    B p * Matrix.diagonal phase * B p = (2:ℚ)^p • chirp p := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  trans ∑ a, H (Fin p) (x.2+y.2) a *
      (∑ b, H (Fin p) a b * H (Fin p) b (x.1+y.1))
  · refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal,add,add_right,Walsh.symm y.2 a,Walsh.symm b x.1]
    simp only [B,Matrix.of_apply,phase]
    ring
  · simp_rw [orthogonal,Fintype.card_fin,mul_ite,mul_zero]
    rw [sum_ite_eq' univ,ite_eq_left (mem_univ _),mul_comm,Walsh.symm]
    exact congrArg ((2:ℚ)^p * ·) (mask_eq _ _)

theorem phase_value (p : ℕ) :
    (basis p).scalar phase = ((2:ℚ)^p)⁻¹ • chirp p := by
  simp only [Spectrum.scalar,basis,Matrix.smul_mul,phase_kernel,smul_smul,volume]
  have h : (2:ℚ)^p ≠ 0 := by positivity
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ h,mul_one]
end Cross
end Cluster
end
end Sharp

/-! # Tensoring spectra and applying a single private frequency -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {X : Type} {R : ℕ}

namespace Cross
open Walsh Lift
variable {p : ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def family (I : Type) [Fintype I] [DecidableEq I] (S : Spectrum X) : Spectrum (I → X) where
  U := tensor fun _ => S.U
  V := tensor fun _ => S.V
  uv := by simp only [tensor_mul,S.uv,tensor_one]
  vu := by simp only [tensor_mul,S.vu,tensor_one]
omit [Fintype X] in
theorem one_diagonal (f : X → ℚ) (i : I) :
    Matrix.diagonal (fun x : I → X => f (x i)) = Sites.put i (Matrix.diagonal f) := by
  ext x y
  by_cases e : x i = y i
  · simp [Sites.put_apply,← e,Matrix.diagonal_apply]
  · have g : x≠y := fun h => e (congrFun h i)
    simp [Sites.put_apply,e,g]

theorem one_frequency (S : Spectrum X) (f : X → ℚ) (i : I) :
    (family I S).scalar (fun x => f (x i)) = Sites.put i (S.scalar f) := by
  simp only [Spectrum.scalar,one_diagonal,← tensor_point,family,tensor_mul]
  congr 1
  funext j
  by_cases e : j=i <;> simp [e,S.vu]

theorem one_phase (S : Spectrum X) {f : X → ℚ} (h : S.Phase f) (i : I) :
    (family I S).Phase (fun x => f (x i)) := by
  rw [Spectrum.Phase,one_frequency]
  exact Sparse.put h _

def frequencies (R p : ℕ) := family (Fin R) (basis p)

theorem private_phase (i : Fin R) (p : ℕ) :
    (frequencies R p).scalar (fun x => phase (x i)) =
      ((2:ℚ)^p)⁻¹ • onRegister i (chirp p) := by
  rw [frequencies,one_frequency _ phase,phase_value,Private.put_eq]
  ext x y
  by_cases h : ∀ j, j≠i → x j = y j <;> simp [onRegister,h]

theorem private_left (i : Fin R) (z : Cube p) :
    (frequencies R p).Phase (fun x => H (Fin p) (x i).1 z) := by
  have e := one_phase _ (sparse_char ((0,z) : Pair p)) i
  simpa only [frequencies,B,Matrix.of_apply,zero_right,mul_one] using e

theorem private_right (i : Fin R) (z : Cube p) :
    (frequencies R p).Phase (fun x => H (Fin p) (x i).2 z) := by
  have e := one_phase _ (sparse_char ((z,0) : Pair p)) i
  simpa only [frequencies,B,Matrix.of_apply,zero_right,one_mul] using e
end Cross
end Cluster
end
end Sharp

/-! # Cluster chirp sums as one spectral request -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 150000
namespace Cluster

variable {R : ℕ}

namespace Cross
open Walsh Lift
variable {p : ℕ}
variable {C : Type} [Fintype C] [DecidableEq C] {q b : ℕ}

def request (q b : ℕ) (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ) :
    Sharp.Shared.Request (Fin R) (frequencies R (q*b)) C b (fun _ => 0) where
  P i := signed (P i) (w i)
  sparse i := Ordered.signed_sparse (P i) (w i)
  comm _ _ := Commute.zero_right _
  x i ξ := chunk q b (ξ i).1
  y i ξ := chunk q b (ξ i).2
  px i := chunk_chars (q:=q) (b:=b) (fun ξ : Registers R (q*b) => (ξ i).1)
    (frequencies R (q*b)) (private_left (p:=q*b) i)
  py i := chunk_chars (q:=q) (b:=b) (fun ξ : Registers R (q*b) => (ξ i).2)
    (frequencies R (q*b)) (private_right (p:=q*b) i)

theorem request_sign (q b : ℕ) (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ)
    (i : Fin R) (ξ : Registers R (q*b)) :
    (request q b P w).sign q i ξ = phase (ξ i) := chunks q b (ξ i).1 (ξ i).2

theorem request_chirp (q b : ℕ) (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ)
    (i : Fin R) :
    (request q b P w).K q i =
      ((2:ℚ)^(q*b))⁻¹ • onRegister i (chirp (q*b)) := by
  rw [Sharp.Shared.Request.K,funext (request_sign q b P w i)]
  exact private_phase _ _

theorem request_target (q b : ℕ) (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ) :
    (request q b P w).target q = ((2:ℚ)^(q*b))⁻¹ • mix (q*b) P w := by
  unfold Sharp.Shared.Request.target mix
  simp_rw [request_chirp,Matrix.kronecker_smul,← Finset.smul_sum]
  rfl
end Cross
end Cluster
end
end Sharp

/-! # Resource comparison for the private cluster calls -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
namespace Cluster

variable {R : ℕ}

namespace Mix
attribute [local irreducible] Sharp.tower
variable {c q b r t s a : ℕ}

def labels (c q b r : ℕ) := tower (c+40) (q+b+r+2)

theorem full_size (hq : R ≤ 2^q) :
    Sharp.Shared.reserve c q b * (r * Fintype.card (Registers R (q*b))) ≤ labels c q b r := by
  let x := q+b+r+2
  have y := tower.const c x
  have a := tower.const 2 x
  have i : q ≤ tower 0 x := by rw [tower_zero]; omega
  have j : b ≤ tower 0 x := by rw [tower_zero]; omega
  have k : r ≤ tower 0 x := by rw [tower_zero]; omega
  have e := tower.pow' a (tower.mul i j)
  have reg := tower.pow' (tower.mul e e) (hq.trans (tower.pow' a i))
  have wide := tower.mul' (tower.mul' (tower.const 4 _) (tower.pow' i a)) j
  have space := tower.pow' a (tower.add' (tower.mul' y wide)
    (tower.pow' a (tower.mul' y i)))
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Binary.card]
  exact (tower.mul' space (tower.mul' k reg)).trans (tower.depth _ (by omega))

theorem reserve_size (hr : 1≤r) : Sharp.Shared.reserve c q b ≤ labels c q b r := by
  have h := full_size (c:=c) (r:=r) (q:=q) (b:=b) (R:=0) (Nat.zero_le _)
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hr Fintype.card_pos)).trans h

theorem cell_small (hc : 1≤c) : Sharp.Shared.width q b ≤ 8*c*q^2*b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem private_small (q b : ℕ) : q*b ≤ Sharp.Shared.width q b := by
  apply Nat.mul_le_mul_right
  have h := Nat.le_self_pow (show 2≠0 by decide) q
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem sqrt_bound (hq : 1≤q) (hb : 1≤b) : (Sharp.Shared.width q b).sqrt ≤ 4*q*b.sqrt := by
  have e : b < (2*b.sqrt)^2 := by
    have h := Nat.sqrt_pos.mpr hb
    have u := Nat.lt_succ_sqrt b
    rw [← pow_two] at u
    exact lt_of_lt_of_le u (Nat.pow_le_pow_left (by omega) 2)
  have p : 0<4*q^2 := by positivity
  have s : (Sharp.Shared.width q b).sqrt < 4*q*b.sqrt := by
    rw [Nat.sqrt_lt',Sharp.Shared.width]
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left e p) (by ring)
  exact s.le

def cost (q b t s : ℕ) := 8*q*b.sqrt*t+s

theorem rate (hq : 1≤q) (hb : 1≤b) :
    (Sharp.Shared.width q b).sqrt*t + (Sharp.Shared.width q b).sqrt*t ≤ cost q b t s := by
  have e := Nat.mul_le_mul_right t (sqrt_bound hq hb)
  exact (Nat.add_le_add e e).trans
    ((le_of_eq (by ring : 4*q*b.sqrt*t+4*q*b.sqrt*t=8*q*b.sqrt*t)).trans (Nat.le_add_right _ _))

theorem price (c q b t s : ℕ) : c*cost q b t s ≤ 8*c*q*b.sqrt*t+8*c*s := by
  rw [cost,mul_add]
  exact Nat.add_le_add (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (by omega))
end Mix
end Cluster
end
end Sharp
