import Submission.Sharp.PanelReduce
import Submission.Sharp.Dyadic

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Filling a panel and absorbing the number of schedule stages -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {H t q b e C D v r g : ℕ}
open RowBatch
namespace Panel

def chunk (r b : ℕ) := 2*(r*r)*b

theorem chunk_pos (hr : 1 ≤ r) (hb : 1 ≤ b) : 0 < chunk r b := by
  unfold chunk; positivity

theorem stage_small (C : ℕ) {f : ℕ → ℕ} (pf : Poly id f) :
    ∀ᶠ r in atTop, stages C r ^ 2 * f r ≤ 2^r := by
  have q : Poly Nat.log2 (fun r => C*(r.log2+1)^2*2*2) :=
    ((((Poly.const _ C).mul (((Poly.self Nat.log2).add (Poly.const _ 1)).pow 2)).mul
        (Poly.const _ 2)).mul (Poly.const _ 2))
  filter_upwards [q.small,(pf.pow 2).exp_le] with r v w
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,pow_two (2^r)]
  unfold stages
  rw [←pow_mul,←pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by rwa [←mul_assoc])) w

def make (C m r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (cnt : m / chunk r b ≤ 2^(2*r))
    (cap : stages C r ≤ (m / chunk r b).sqrt) : Panel C m where
  r := r
  b := b
  g := m / chunk r b
  hr := hr
  hb := hb
  hg := by
    have t : 1 ≤ stages C r := Nat.one_le_pow _ _ (by decide)
    exact Nat.sqrt_pos.mp (t.trans cap)
  count := cnt
  fast := cap
  volume := by
    exact le_trans (le_of_eq (by unfold chunk;ring)) (Nat.mul_div_le m (chunk r b))
  rem := by
    have e : 2*(m/chunk r b)*(r*r)*b = chunk r b * (m/chunk r b) := by
      unfold chunk;ring
    rw [e]
    change _ ≤ chunk r b
    have h := Nat.lt_mul_div_succ m (chunk_pos hr hb)
    rw [mul_add,mul_one] at h
    omega

theorem stage_fits (hr : 1 ≤ r) (hb : 1 ≤ b)
    (h : stages C r ^ 2 * chunk r b ≤ m) :
    stages C r ≤ (m/chunk r b).sqrt :=
  Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (chunk_pos hr hb)).mpr (by rwa [←pow_two]))

theorem stage_long (hr : 1 ≤ r) (hb : 1 ≤ b)
    (h : stages C r ^ 2 * ((D*H)^2 * chunk r b) ≤ m) :
    D * (stages C r * H) ≤ (m/chunk r b).sqrt := by
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (chunk_pos hr hb)).mpr
  exact le_trans (le_of_eq (by ring)) h
end Panel
end
end Sharp

/-! # Ordinary composition with a single supplied Walsh width -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable {C : ℕ}

variable {B c : ℕ}
open RowBatch

namespace Panel
variable {R : Panel C m}

def rawCost (R : Panel C m) (B c n : ℕ) := R.cost B (c*n+1) 0 + n
end Panel
end
end Sharp

/-! # Logarithmic rows with inexpensive sparse subcalls -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

open Filter
variable {p z t b C P u s c r g : ℕ}
open RowBatch
namespace Panel

namespace Narrow

def side (C c P r : ℕ) := ((c*((C+2)*r)+1)^P)^2
def width (C c P m : ℕ) := Shared.width ((C+2)*m.log2) (side C c P m.log2)
def rep (C c P m : ℕ) := m / chunk m.log2 (side C c P m.log2)
def sparse (C c m : ℕ) := 2^(c*((C+2)*m.log2))
def extra (C c P m : ℕ) :=
  let r := m.log2
  let g := rep C c P m
  let b := side C c P r
  let w := width C c P m
  let s := sparse C c m
  let t := c*w + s
  let h := C*r*r
  (s + (t + g*(1+h+2*(r*r)*b)) + 2)^P + w + (t + (g + h*g))

theorem side_pos (C c P r : ℕ) : 1 ≤ side C c P r := by
  unfold side
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem side_poly (C c P : ℕ) : Poly id (side C c P) :=
  ((((Poly.const _ c).mul ((Poly.const _ (C+2)).mul (Poly.self id))).add
    (Poly.const _ 1)).pow P).pow 2

theorem chunk_poly (C c P : ℕ) : Poly id (fun r => chunk r (side C c P r)) :=
  ((Poly.const _ 2).mul ((Poly.self id).mul (Poly.self id))).mul (side_poly C c P)

theorem width_poly (C c P : ℕ) : Poly Nat.log2 (width C c P) := by
  have h := (side_poly C c P).pull logTop
  exact ((Poly.const _ 4).mul (((Poly.const _ (C+2)).mul (Poly.self _)).pow 2)).mul h

theorem sparse_poly (C c : ℕ) : Poly id (sparse C c) := by
  apply (Poly.pow_log.pow (c*(C+2))).mono
  exact Eventually.of_forall fun n => by
    unfold sparse
    rw [←pow_mul,←mul_assoc,mul_comm]

theorem extra_poly (C c P : ℕ) : Poly id (extra C c P) := by
  have r := (Poly.self id).log
  have g : Poly id (rep C c P) :=
    (Poly.self id).mono (Eventually.of_forall fun _ => Nat.div_le_self ..)
  have b := ((side_poly C c P).pull logTop).from_log
  have w := (width_poly C c P).from_log
  have s := sparse_poly C c
  have t := ((Poly.const id c).mul w).add s
  have h := ((Poly.const id C).mul r).mul r
  have z := ((Poly.const id 1).add h).add (((Poly.const id 2).mul (r.mul r)).mul b)
  exact ((((s.add (t.add (g.mul z))).add (Poly.const id 2)).pow P).add w).add
    (t.add (g.add (h.mul g)))

theorem build (C c P : ℕ) : ∀ᶠ m : ℕ in atTop,
    ∃ R : Panel C m, R.r = m.log2 ∧ R.b = side C c P R.r ∧ R.g = rep C c P m := by
  filter_upwards [logTop.eventually (stage_small C (chunk_poly C c P)),
    logTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with m h r p
  have u : m / chunk m.log2 (side C c P m.log2) ≤ 2^(2*m.log2) :=
    (Nat.div_le_self ..).trans (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide)
      (by change 1 ≤ m.log2 at r;omega)))
  exact ⟨make C m m.log2 _ r (side_pos C c P m.log2) u
    (stage_fits r (side_pos ..) (h.trans (Nat.log2_self_le (by omega)))),rfl,rfl,rfl⟩
end Narrow
end Panel
end
end Sharp

/-! # Uniform constants in the ordinary and corrected reductions -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable {p t b C u v : ℕ}

variable {B c g : ℕ}
open RowBatch

namespace Panel
variable {R : Panel C m}

def factor (C : ℕ) := 2*(C+2)^2

def fee (C B c : ℕ) := 4*C*B*B*(c+1)+2*B*(B*(c+1)+(2*c+3)+1)+1

def loss (C B c : ℕ) := fee C B c * (factor C*7)

theorem hfactor (C : ℕ) : 1 ≤ factor C := by
  unfold factor
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem hloss (C B c : ℕ) : 1 ≤ loss C B c := by
  have := hfactor C
  unfold loss fee
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem hg' (R : Panel C m) : 1 ≤ R.g.sqrt := Nat.sqrt_pos.mpr R.hg
theorem hw' (R : Panel C m) : 1 ≤ R.w.sqrt := Nat.sqrt_pos.mpr R.pos_w
theorem hm (R : Panel C m) : 1 ≤ m := by
  have := R.hg
  have := R.hr
  have := R.hb
  exact le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) R.volume

theorem volume_sqrt (R : Panel C m) : R.g.sqrt * R.w.sqrt ≤ factor C * m.sqrt := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  have h : R.g.sqrt ^ 2 * R.w.sqrt ^ 2 ≤ factor C*m :=
    le_trans (Nat.mul_le_mul (Nat.sqrt_le' _) (Nat.sqrt_le' _)) R.bounded
  have b : 4 ≤ factor C := by unfold factor; linarith only [Nat.zero_le C, Nat.zero_le (C^2)]
  apply h.trans
  have g : m ≤ 4*m.sqrt^2 := by
    have j : 1 ≤ m.sqrt := Nat.sqrt_pos.mpr R.hm
    exact (Nat.lt_succ_sqrt' m).le.trans (by change (m.sqrt+1)^2 ≤ _;nlinarith)
  rw [mul_pow]
  apply (Nat.mul_le_mul_left (factor C) g).trans
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [pow_two]; gcongr)

theorem charge (R : Panel C m) (hn : 1 ≤ n) (hp : p ≤ (c+1)*n)
    (hu : stages C R.r * u ≤ (2*c+3)*(R.g.sqrt*n)) (hx : t ≤ R.g.sqrt*n) :
    R.cost B p u + t ≤ fee C B c * (R.g.sqrt*n) := by
  have lg := R.hg'
  have le := R.fast
  have va : C*(R.g.sqrt+1)*alpha B p ≤ 4*C*B*B*(c+1)*(R.g.sqrt*n) := by
    unfold alpha
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left C (show R.g.sqrt+1 ≤ 2*R.g.sqrt by omega))
      (Nat.mul_le_mul_left (2*B*B) hp)).trans
    exact le_of_eq (by ring)
  have vb : stages C R.r * beta B p u ≤ 2*B*(B*(c+1)+(2*c+3)+1)*(R.g.sqrt*n) := by
    have v := Nat.mul_le_mul le hp
    have w := le.trans (Nat.le_mul_of_pos_right R.g.sqrt hn)
    unfold beta
    rw [mul_left_comm, mul_assoc (2*B)]
    apply Nat.mul_le_mul_left
    linarith only [Nat.mul_le_mul_left B v,hu,w]
  unfold cost priceAt fee
  linarith only [va,vb,hx]
end Panel
end
end Sharp

/-! # Normalized square-root cost for a single ordinary step -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable {t C D : ℕ}

variable {B c : ℕ}
open RowBatch

namespace Panel
variable {R : Panel C m}

theorem total (R : Panel C m) (hn : n ≤ 7*(R.w.sqrt*(t+1))) :
    fee C B c * (R.g.sqrt*n) ≤ m.sqrt * (loss C B c * (t+1)) := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)).trans
  calc
    _ = fee C B c * ((R.g.sqrt*R.w.sqrt) * (7*(t+1))) := by ring
    _ ≤ fee C B c * ((factor C*m.sqrt) * (7*(t+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R.volume_sqrt)
    _ = _ := by unfold loss;ring

theorem narrow (R : Panel C m) (h : D^2 ≤ 2*R.q) :
    D * R.edge.sqrt ≤ R.w.sqrt := by
  apply Nat.le_sqrt.mpr
  rw [←pow_two,mul_pow,←R.edge_eq]
  exact Nat.mul_le_mul h (Nat.sqrt_le' _)
end Panel
end
end Sharp

/-! # A one-step logarithmic compression of the recursive width -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {C : ℕ}
open Panel

namespace Panel
theorem width_large (R : Panel C m) : R.r ≤ R.w := by
  have w : R.r ≤ R.q := by rw [q_eq];omega
  exact (w.trans (Nat.le_mul_of_pos_left _ (by decide : (0:ℕ)<2))).trans
    ((Nat.le_mul_of_pos_right _ R.hb).trans R.edge_le)

theorem width_bits (R : Panel C m) : R.b ≤ R.w :=
  (Nat.le_mul_of_pos_left _ (show 0 < 2*R.q from by have := R.hq;omega)).trans R.edge_le
end Panel
end
end Sharp

/-! # The correction saves a prescribed factor on the recursive Walsh calls -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
open Marker
variable {H C D : ℕ}

variable {B c : ℕ}
open RowBatch

namespace Panel
variable {R : Panel C m}

theorem correction_cost (R : Panel C m) (B c : ℕ) (hd : 1 ≤ D)
    (hf : D * (stages C R.r * H) ≤ R.g.sqrt) (hl : 1 ≤ H)
    (hu : H ≤ n) :
    R.cost B (c*n+H) (H*(c*n+c*(D*n)+3)) + D*n ≤ fee C B c * (R.g.sqrt*n) := by
  have hs : 1 ≤ stages C R.r := Nat.one_le_pow _ _ (by decide)
  have dg : D ≤ R.g.sqrt :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs hl)) hf
  have dn : 1 ≤ D*n := Nat.mul_pos hd (hl.trans hu)
  have nn : n ≤ D*n := Nat.le_mul_of_pos_left _ hd
  apply R.charge (hl.trans hu) (by rw [add_mul,one_mul];omega) _ (Nat.mul_le_mul_right _ dg)
  have small : c*n+c*(D*n)+3 ≤ (2*c+3)*(D*n) := by
    linarith only [Nat.mul_le_mul_left c nn,dn]
  calc
    _ ≤ stages C R.r * (H * ((2*c+3)*(D*n))) := by gcongr
    _ = (2*c+3) * (D * (stages C R.r * H)*n) := by ring
    _ ≤ _ := by gcongr
end Panel
end
end Sharp

/-! # Power-width panels and their allocation of stages -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {p e C D P u v r : ℕ}
open RowBatch
namespace Panel
open Sharp.Dyadic
namespace Long
variable {M : ℕ}

def side (M m : ℕ) := (scale M m)^(M-1)
def height (M P r : ℕ) := big P ((r+1)*M)

theorem height_poly (M P : ℕ) : Poly id (height M P) :=
  (((Poly.self id).add (Poly.const _ 1)).mul (Poly.const _ M)).bigOf P

theorem scale_eq (h : 1 ≤ M) (m : ℕ) : scale M m * side M m = (scale M m)^M := by
  unfold side
  rw [←pow_succ',Nat.sub_add_cancel h]

theorem side_pos (M m : ℕ) : 1 ≤ side M m := Nat.one_le_pow _ _ (hscale ..)

theorem many (h : 1 ≤ M) (hr : M ≤ index M m) :
    m / chunk (index M m) (side M m) ≤ 2^(2*index M m) := by
  let r := index M m
  have pr := h.trans hr
  have hc : side M m ≤ chunk r (side M m) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.mul_pos pr pr))
  apply Nat.le_of_mul_le_mul_left _ (chunk_pos pr (side_pos M m))
  apply (Nat.mul_div_le ..).trans
  apply (high h m).trans
  rw [roof,mul_pow,←scale_eq h]
  calc
    _ ≤ scale M m * (scale M m * chunk r (side M m)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.mul_le_mul_left _ hc)
    _ = _ := by unfold scale r;rw [two_mul,pow_add];ring

theorem capacity (C M P D : ℕ) (hm : 1 ≤ M) :
    ∀ᶠ m : ℕ in atTop,
      D * (stages C (index M m) * height M P (index M m)) ≤
        (m / chunk (index M m) (side M m)).sqrt := by
  have e := (((Poly.const id D).mul (height_poly M P)).pow 2).mul
    ((Poly.const id 2).mul ((Poly.self id).mul (Poly.self id)))
  filter_upwards [(index_top hm).eventually (stage_small C e),
    (index_top hm).eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with m u v p
  apply stage_long v (side_pos ..)
  apply le_trans _ (low p M)
  rw [←scale_eq hm]
  unfold chunk
  rw [←mul_assoc,←mul_assoc,mul_assoc (stages _ _ ^ 2)]
  exact Nat.mul_le_mul_right _ u

theorem build (C P : ℕ) (hm : 1 ≤ M) (hd : 1 ≤ D) :
    ∀ᶠ m : ℕ in atTop,
      ∃ R : Panel C m, R.r = index M m ∧ R.b = side M m ∧
        D * (stages C R.r * height M P R.r) ≤ R.g.sqrt := by
  filter_upwards [capacity C M P D hm,(index_top hm).eventually (eventually_ge_atTop M)]
    with m cap hr
  have fast : stages C (index M m) ≤ (m / chunk (index M m) (side M m)).sqrt :=
    le_trans ((Nat.le_mul_of_pos_right _ (big_pos ..)).trans
      (Nat.le_mul_of_pos_left _ hd)) cap
  exact ⟨make C m _ _ (hm.trans hr) (side_pos M m) (many hm hr) fast,rfl,rfl,cap⟩
end Long
end Panel
end
end Sharp

/-! # Capacity estimates for the smaller power-width call -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

open Filter
variable {p q e C P v B c r : ℕ}
open RowBatch
namespace Panel
open Sharp.Dyadic
namespace Long
variable {M : ℕ}

def degree (C c : ℕ) := 2*(c*(C+2))+4

theorem degree_ge (C c : ℕ) : 4 ≤ degree C c := by unfold degree;omega
theorem degree_pos (C c : ℕ) : 1 ≤ degree C c := by have := degree_ge C c;omega

def price (C r : ℕ) := 4*((C+2)*r)^2
def allowance (C c r : ℕ) := (c*price C r+1+(1+C*r*r))+price C r

theorem allowance_poly (C c : ℕ) : Poly id (allowance C c) := by
  have A : Poly id (price C) :=
    (Poly.const _ 4).mul (((Poly.const _ (C+2)).mul (Poly.self _)).pow 2)
  have B := ((Poly.const id C).mul (Poly.self id)).mul (Poly.self id)
  exact ((((Poly.const id c).mul A).add (Poly.const id 1)).add ((Poly.const id 1).add B)).add A

theorem exp_small (m C c : ℕ) :
    (2^(c*((C+2)*index (degree C c) m)))^2 ≤ side (degree C c) m := by
  unfold side scale
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have d : 2*(c*(C+2)) ≤ degree C c - 1 := by unfold degree;omega
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ d)

theorem chosen {R : Panel C m} (e : R.r = index (degree C c) m)
    (d : R.b = side (degree C c) m) :
    2^(c*R.q) ≤ R.w.sqrt := by
  rw [Nat.le_sqrt,←pow_two,q,e]
  apply (exp_small ..).trans
  rw [←d]
  exact R.width_bits

theorem room {R : Panel C m} (e : R.r = index (degree C c) m)
    (d : R.b = side (degree C c) m) :
    R.bits c + R.w ≤ allowance C c R.r * side (degree C c) m := by
  have gc : R.g ≤ R.b := by
    apply R.count.trans
    rw [e,d,side,scale,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := degree_ge C c
    rw [mul_comm]
    gcongr
    omega
  have sc : 2^(c*R.q) ≤ R.b := by
    rw [q,e,d]
    exact (Nat.le_self_pow (n:=2) (by decide) _).trans (exp_small ..)
  have w : R.w = price C R.r * R.b := rfl
  have v : overhead C R.r R.g ≤ (1+C*R.r*R.r)*R.b := by
    rw [overhead,add_mul,one_mul]
    exact Nat.add_le_add gc (Nat.mul_le_mul_left _ gc)
  rw [←d,bits,w,allowance]
  linarith only [sc,v]

theorem large {R : Panel C m} (e : R.r = index M m) (d : R.b = side M m)
    (hM : 4 ≤ M) (p : (height M P R.r)^2 ≤ 2^R.r) :
    height M P R.r ≤ R.w.sqrt := by
  rw [Nat.le_sqrt,←pow_two]
  apply p.trans
  apply le_trans _ R.width_bits
  rw [e,d,side]
  exact Nat.le_self_pow (by omega) _
end Long
end Panel
end
end Sharp

/-! # A power-width panel for ordinary calls and Taylor correction -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {t a e C D P u v c : ℕ}
open RowBatch
namespace Panel
open Sharp.Dyadic
namespace Long
variable {M : ℕ}

def depth (C c : ℕ) := 2*degree C c

theorem depth_pos (C c : ℕ) : 1 ≤ depth C c :=
  Nat.mul_pos (by decide) (degree_pos ..)

structure Fit (R : Panel C m) (c P D : ℕ) : Prop where
  smaller : R.w < m
  size : (R.bits c + R.w) ^ depth C c ≤ m^(depth C c-1)
  sparse : 2^(c*R.q) ≤ R.w.sqrt
  stages : D * (RowBatch.stages C R.r * big P R.w.log2) ≤ R.g.sqrt
  height : big P R.w.log2 ≤ R.w.sqrt
  privateSize : D^2 ≤ 2*R.q

theorem fits (C c P : ℕ) (hd : 1 ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∃ R : Panel C m, Fit R c P D := by
  let M := degree C c
  have pm : 1 ≤ M := degree_pos ..
  have pd : 1 ≤ depth C c := depth_pos ..
  have it := index_top pm
  filter_upwards [build C P pm hd,
    it.eventually (((allowance_poly C c).pow (2*M)).exp_le),
    it.eventually (((height_poly M P).pow 2).exp_le),
    it.eventually (eventually_ge_atTop (D^2)),eventually_ge_atTop 1] with m R cap h v pos
  obtain ⟨R,e,d,u⟩ := R
  have sz : (R.bits c + R.w) ^ depth C c ≤ m^(depth C c-1) := by
    apply droot pm pos (room e d)
    rw [e]
    exact cap
  have bound : R.bits c + R.w ≤ m := by
    apply (Nat.pow_le_pow_iff_left (show depth C c ≠ 0 from by omega)).mp
    exact sz.trans (Nat.pow_le_pow_right pos (Nat.sub_le ..))
  have a : 0 < R.bits c := by unfold bits;positivity
  have t : R.w < m := by omega
  have le : big P R.w.log2 ≤ height M P R.r := by
    rw [e]
    exact big_mono le_rfl ((log_mono t.le).trans (log_lt pm m).le)
  refine ⟨R,t,sz,chosen e d,?_,le.trans (large e d (degree_ge ..) ?_),?_⟩
  · apply le_trans _ u
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  · rw [e]
    exact h
  · rw [q_eq,e]
    change D^2 ≤ index M m at v
    omega
end Long
end Panel
end
end Sharp
