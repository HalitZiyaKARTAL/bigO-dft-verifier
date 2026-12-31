import Submission.Sharp.CyclicProfColumn

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2600

/-! # Dividing multiplicities into groups at geometrically decreasing scales -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {k : ℕ}

open Abel.Shared (count)
open Sharp.Abel.Product.Plan (count_eq)
variable {q s m d a : ℕ}

def rounds (s : ℕ) := s-s/8+1
def level (s k : ℕ) := 4^(s-k)
def chunk (q s k : ℕ) := 2*level s k*count q 0

theorem level_pos (s k : ℕ) : 0 < level s k := pow_pos (by decide) _

theorem count_live (q : ℕ) : 0 < count q 0 := by
  rw [count_eq]
  exact pow_pos (by unfold Shared.digit; positivity) _

theorem chunk_pos (q s k : ℕ) : 0 < chunk q s k :=
  Nat.mul_pos (Nat.mul_pos (by decide) (level_pos ..)) (count_live _)

theorem chunk_div (q s k : ℕ) : chunk q s (k+1) ∣ chunk q s k :=
  mul_dvd_mul (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by omega : s-(k+1) ≤ s-k))) dvd_rfl

theorem chunk_adj (q s k : ℕ) : chunk q s k ≤ 4*chunk q s (k+1) := by
  have h : level s k ≤ 4*level s (k+1) := by
    unfold level
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold chunk
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans_eq (by ring)

def rest (q s : ℕ) (w : Product.Profile m) : ℕ → Product.Profile m
  | 0 => w
  | k+1 => fun i => w i % chunk q s k

theorem step_mod (q s : ℕ) (w : Product.Profile m) (k : ℕ) :
    (fun i => rest q s w k i % chunk q s k) = rest q s w (k+1) := by
  cases k with
  | zero => rfl
  | succ k => exact funext fun _ => Nat.mod_mod_of_dvd _ (chunk_div q s k)

def groups (q s : ℕ) (w : Product.Profile m) : Stream w where
  rem := rest q s w
  start := rfl
  dec k := by rw [←step_mod];exact fun _ => Nat.mod_le ..

def unitBlock (q s : ℕ) (w : Product.Profile m) (k : ℕ) : Product.Profile m :=
  fun i => rest q s w k i / chunk q s k

theorem pieces (q s : ℕ) (w : Product.Profile m) (k : ℕ) :
    (groups q s w).active k = chunk q s k • unitBlock q s w k := by
  have h := Product.reduce_mod (rest q s w k) (chunk q s k)
  rw [step_mod] at h
  ext i
  have y := congrFun h i
  change rest q s w k i - rest q s w (k+1) i = _
  exact (congrArg (· - rest q s w (k+1) i) y).trans (Nat.add_sub_cancel ..)

theorem within (q s : ℕ) (w : Product.Profile m) (k : ℕ) : unitBlock q s w k ≤ w :=
  fun i => (Nat.div_le_self ..).trans ((groups q s w).small k i)

theorem block_cost (q s : ℕ) (w : Product.Profile m) (k : ℕ) :
    chunk q s k * Product.bits (unitBlock q s w k) ≤ Product.bits (rest q s w k) := by
  have h := congrArg Product.bits (Product.reduce_mod (rest q s w k) (chunk q s k))
  rw [Product.bits_add,Product.bits_scale] at h
  exact (Nat.le_add_right ..).trans h.ge

theorem rest_cost (q s : ℕ) (w : Product.Profile m) (k : ℕ) :
    Product.bits (rest q s w (k+1)) ≤ m*(chunk q s k*(2*m)) :=
  Product.bits_upper _ fun _ => (Nat.mod_lt _ (chunk_pos ..)).le

theorem block_bits {w : Product.Profile m} (h : 2*Product.bits w ≤ d)
    (p : d ≤ 4^s*count q 0*a) (x : 16*m^2 ≤ a) (k : ℕ) :
    2*Product.bits (unitBlock q s w k) ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ (chunk_pos q s k)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (block_cost q s w k)).trans
  cases k with
  | zero =>
    apply (h.trans p).trans
    unfold chunk level
    rw [Nat.sub_zero]
    linarith only [Nat.zero_le (4^s*count q 0*a)]
  | succ k =>
    apply (Nat.mul_le_mul_left _ (rest_cost q s w k)).trans
    apply le_trans _ (Nat.mul_le_mul_left _ x)
    linarith only [Nat.mul_le_mul_left (4*m*m) (chunk_adj q s k)]

theorem remains (q s : ℕ) (w : Product.Profile m) :
    Product.bits ((groups q s w).rem (rounds s)) ≤ m*(2*4^(s/8)*count q 0*(2*m)) := by
  have t := rest_cost q s w (s-s/8)
  unfold chunk level at t
  rw [show s-(s-s/8) = s/8 by omega] at t
  exact t
end
end Sharp.Uniform.Zed.Profile

/-! # Size hypotheses for the homogeneous Fourier panels -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι : Type} {M : ι → ℕ} {u : ∀ i, Product.Profile (M i)} {C k : ℕ}

open Abel.Shared (count)
open Product.Plan (width_ge width_le)
open Pro9.B10.Q64 (Y)
variable {s m d : ℕ} {coarse : Bool}

def coeff (C : ℕ) := 8*(C+1)
def grid (C s : ℕ) := coeff C*s
def root (s : ℕ) := s.sqrt+1
def load (C s : ℕ) := 4^s * count (grid C s) 0
def base (C s d : ℕ) := d/load C s+1
def window (C s d : ℕ) := Abel.Shared.width (grid C s) (base C s d) 0
def expense (C s d : ℕ) := panelBits C (4^s) (grid C s) (base C s d)
def remCost (C s m : ℕ) :=
  directRate m (m*(2*4^(s/8)*count (grid C s) 0*(2*m)))

structure Fit (coarse : Bool) (C d s : ℕ) : Prop where
  pos : 1 ≤ s
  lg : (2*d.log2.log2)^2 ≤ s
  room : load C s ≤ d
  baseCap : 16*d.log2.log2^2 ≤ base C s d
  windowCap : window C s d ≤ d
  tail : (2^(C*(Y (root s))^2))^2*(root s)^4 ≤ 2^(s/8)
  residual : remCost C s d.log2.log2 ≤ d.sqrt
  price : if coarse then (grid C s)^C ≤ base C s d ∧ base C s d ≤ 2^(grid C s)
    else 2^(C*(grid C s)) ≤ base C s d

theorem coeff_pos (C : ℕ) : 1 ≤ coeff C := by unfold coeff;omega

theorem grid_ge (C s : ℕ) : s ≤ grid C s := Nat.le_mul_of_pos_left _ (coeff_pos C)

theorem load_pos (C s : ℕ) : 1 ≤ load C s :=
  Nat.mul_pos (pow_pos (by decide) _) (count_live _)

theorem load_le (C s : ℕ) : 4^s ≤ load C s := Nat.le_mul_of_pos_right _ (count_live _)

theorem base_pos (C s d : ℕ) : 1 ≤ base C s d := Nat.succ_pos _

theorem covers (C s d : ℕ) : d ≤ load C s * base C s d :=
  (Nat.lt_mul_div_succ _ (load_pos C s)).le

theorem level_eq (s k : ℕ) : level s k = 2^(2*(s-k)) := by
  rw [pow_mul];rfl

theorem level_sq (s k : ℕ) : level s k = (2^(s-k))^2 := by
  rw [level_eq,←pow_mul,mul_comm]

theorem level_sqrt (s k : ℕ) : (level s k).sqrt = 2^(s-k) := by
  rw [level_sq]
  exact Nat.sqrt_eq' _

theorem level_le (s k : ℕ) : level s k ≤ 4^s :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem root_sq (s : ℕ) : s ≤ root s * root s := (Nat.lt_succ_sqrt s).le

theorem root_ge (p : 1 ≤ s) : 2 ≤ root s :=
  Nat.succ_le_succ (Nat.le_sqrt.mpr p)

theorem root_cap (p : 1 ≤ s) : root s * root s ≤ 4*s := by
  have h : root s ≤ 2*s.sqrt := by unfold root;have := root_ge p;unfold root at this;omega
  exact (Nat.mul_le_mul h h).trans (by
    rw [show 2*s.sqrt*(2*s.sqrt) = 4*(s.sqrt*s.sqrt) by ring]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le s))

theorem spent (h : load C s ≤ d) : load C s * base C s d ≤ 2*d := by
  unfold base
  rw [mul_add,mul_one,two_mul]
  exact Nat.add_le_add (Nat.mul_div_le ..) h

theorem width_cost (h : load C s ≤ d) :
    4^s * window C s d ≤ 2*(grid C s)^2*d := by
  apply le_trans _ (le_of_eq (show (grid C s)^2*(2*d) = _ by ring))
  apply le_trans _ (Nat.mul_le_mul_left _ (spent h))
  unfold window Abel.Shared.width load
  exact le_of_eq (by ring)

namespace Fit
variable (h : Fit coarse C d s)

include h

theorem lg_le : d.log2.log2 ≤ s := by nlinarith only [h.lg]

theorem qpos : 1 ≤ grid C s := h.pos.trans (grid_ge ..)

theorem qlarge : d.log2.log2 ≤ grid C s := h.lg_le.trans (grid_ge ..)

theorem lower (i : ℕ) : d.log2.log2 ≤ Abel.Shared.width (grid C s) (base C s d) i :=
  h.qlarge.trans (width_ge h.qpos (base_pos ..) i)

theorem upper (i : ℕ) : Abel.Shared.width (grid C s) (base C s d) i ≤ d :=
  (width_le _ _ le_rfl).trans h.windowCap

theorem cyclic (u : m ≤ d.log2.log2) : Product.order m ≤ 2^(grid C s/4) := by
  apply (Nat.factorial_le_pow (2*m)).trans
  apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
  rw [←pow_mul,←pow_two]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ u) 2)
  apply h.lg.trans
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  unfold grid coeff
  nlinarith only [Nat.zero_le (C*s)]

theorem enough (k : ℕ) : C*(Y (level s k) + root s * root s) ≤ grid C s := by
  unfold Y Pro9.B10.Q64.logK
  rw [level_eq,Nat.log2_two_pow]
  apply le_trans (Nat.mul_le_mul_left C (Nat.add_le_add_left (root_cap h.pos) _))
  unfold grid coeff
  nlinarith only [Nat.zero_le s,Nat.mul_le_mul_left C (Nat.sub_le s k),
    Nat.mul_le_mul_left C h.pos]

theorem loss {k : ℕ} (hk : k < rounds s) :
    (2^(C*(Y (root s))^2))^2*(root s)^4 ≤ (level s k).sqrt := by
  rw [level_sqrt]
  exact h.tail.trans (Nat.pow_le_pow_right (by decide) (by unfold rounds at hk;omega))

theorem block {w : Product.Profile m} (p : 2*Product.bits w ≤ d)
    (x : m ≤ d.log2.log2) (k : ℕ) :
    2*Product.bits (unitBlock (grid C s) s w k) ≤ base C s d :=
  block_bits p (covers C s d)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x 2)).trans h.baseCap) k

theorem leftover {w : Product.Profile m} (x : m ≤ d.log2.log2) :
    directRate m (Product.bits ((groups (grid C s) s w).rem (rounds s))) ≤ d.sqrt :=
  (Nat.mul_le_mul (Nat.mul_le_mul x
    ((remains _ _ w).trans (Nat.mul_le_mul x (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ x))))) (Nat.mul_le_mul_left _ x)).trans h.residual
end Fit
end
end Sharp.Uniform.Zed.Profile

/-! # Executable schedule, group sizes and residual multiplicities -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {M n : ι → ℕ}
    {v u : ∀ i, Product.Profile (M i)} {j C k : ℕ}

open Abel.Shared (count digit)
open Product.Plan (count_eq)
variable {s l : ι → ℕ} {coarse : Bool}

def Computable (S : ℕ → ℕ) : Prop := ∀ {ι : Type} {b : Bench false ι} {n : ι → ℕ},
  b.PolyWord n → b.PolyWord (fun i => S (n i))

structure Timing (b : Bench false ι) (n s : ι → ℕ) (coarse : Bool) (C : ℕ) : Prop where
  width : b.PolyWord n
  index : b.PolyWord s
  fit : ∀ i, Fit coarse C (n i) (s i)

namespace Timing
variable (a : Timing b n s coarse C)

include a

theorem via (e : c.PolyReads b f) : Timing c (n ∘ f) (s ∘ f) coarse C :=
  ⟨draw e a.width,draw e a.index,fun _ => a.fit _⟩

theorem q : b.PolyWord (fun i => grid C (s i)) := (WordIn.wc (coeff C)).mul a.index

theorem r : b.PolyWord (fun i => root (s i)) := (Pro8.SpinBlock.sqrt a.index).add (.wc 1)

theorem many : b.PolyWord (fun i => rounds (s i)) :=
  (a.index.sub (a.index.div (.wc 8))).add (.wc 1)

theorem exponent : b.PolyWord (fun i => Abel.Shared.rounds (grid C (s i))) :=
  (a.q.logarithm a.q.small).add (.wc 1)

theorem countCap : Small b.size (fun i => count (grid C (s i)) 0) :=
  a.width.small.mono fun i => (Nat.le_mul_of_pos_left _ (show 0 < 4^(s i) from
    pow_pos (by decide) _)).trans (a.fit i).room

theorem countCode (w : b.PolyWord l) :
    b.PolyWord (fun i => count (grid C (s i)) (l i)) := by
  have p := powerPoly (.wc digit) (a.exponent.sub w) (a.countCap.mono fun i => by
    rw [count_eq]
    exact Nat.pow_le_pow_right (by unfold digit;positivity) (Nat.sub_le ..))
  refine (iteN (Decides.lt w a.exponent) p a.q).congr ?_
  intro i
  simp only [Abel.Shared.count,Abel.Shared.rounds,add_comm 1]
  split <;> simp_all

theorem copies (w : b.PolyWord l) :
    b.PolyWord (fun i => grid C (s i)*grid C (s i)*count (grid C (s i)) (l i)) :=
  (a.q.mul a.q).mul (a.countCode w)

theorem levelCode (w : b.PolyWord l) : b.PolyWord (fun i => level (s i) (l i)) :=
  powerPoly (.wc 4) (a.index.sub w) (a.width.small.mono fun i =>
    (level_le (s i) (l i)).trans ((load_le C _).trans (a.fit i).room))

theorem chunkCode (w : b.PolyWord l) : b.PolyWord (fun i => chunk (grid C (s i)) (s i) (l i)) :=
  ((WordIn.wc 2).mul (a.levelCode w)).mul (a.countCode (.wc 0))

theorem bCode : b.PolyWord (fun i => base C (s i) (n i)) := by
  have q : b.PolyWord (fun i => 4^s i) := powerPoly (.wc 4) a.index
    (a.width.small.mono fun i => (load_le C _).trans (a.fit i).room)
  exact (a.width.div (q.mul (a.countCode (.wc 0)))).add (.wc 1)

theorem childCode (w : b.PolyWord l) :
    b.PolyWord (fun i => Abel.Shared.width (grid C (s i)) (base C (s i) (n i)) (l i)) :=
  (a.q.mul a.q).mul ((a.countCode w).mul a.bCode)

theorem remInfo (g : Info b v) (w : b.PolyWord l) :
    Info b (M:=M) (fun i => rest (grid C (s i)) (s i) (v i) (l i)) := by
  refine ⟨g.bound,?_,g.below (fun i => (groups _ _ _).small _)⟩
  intro κ c f e k u
  have h := g.get e k u
  have p := draw e w
  have t := draw e (a.chunkCode (w.sub (.wc 1)))
  refine (iteN (Decides.eq p (.wc 0)) h (h.residue t)).congr ?_
  intro j
  cases l (f j) <;> simp [rest]

theorem blockInfo (g : Info b v) (w : b.PolyWord l) :
    Info b (M:=M) (fun i => unitBlock (grid C (s i)) (s i) (v i) (l i)) :=
  (a.remInfo g w).div (a.chunkCode w)
end Timing
end
end Sharp.Uniform.Zed.Profile

/-! # Recursive calls on powers of a homogeneous block -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι} {M n : ι → ℕ}
    {v u : ∀ i, Product.Profile (M i)} {j N₀ C A : ℕ} {Z : ℕ → ℕ}

open Abel.Shared (count)
open Product.Plan (logsle logsm width_le)
variable {s l : ι → ℕ} {coarse : Bool}

def Scheme (Z : ℕ → ℕ) (A j N₀ : ℕ) : Prop :=
  ∀ {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {v : ∀ i, Product.Profile (M i)}
      {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
      (g : Regime b v n j N₀) (t : Space b T),
      (∀ i, 2^(Z (n i)) ≤ t.n i) →
      Solves g.toInfo t (fun i => A*((n i).sqrt+1))

theorem Achieves.unpack (a : Achieves Z) : ∃ A j N₀, 1 ≤ A ∧ Scheme Z A j N₀ := a
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {t : Space b T} {W : ι → ℕ}

theorem Solves.cast {g : Info b v} (x : Info b u) (e : ∀ i, v i = u i)
    (h : Solves g t W) : Solves x t W := by
  cases funext e
  exact h

theorem Info.ofFourier (g : Info b v) (x : Info b u)
    (e : ∀ i, n i • v i = u i)
    (h : Fourier g.space (fun i => Product.tone (v i)) t n W) : Solves x t W := by
  obtain ⟨p,cap,y⟩ := h
  exact Solves.cast x e ((g.power p cap).mp ⟨p,cap,y⟩)

theorem Regime.bound_log (g : Regime b v n (j+2) N₀) (i : ι) :
    M i ≤ (n i).log2.log2 := (g.high i).trans (logsle j _)

def mult (C s l : ℕ) := grid C s * grid C s * count (grid C s) l
def child (C s d l : ℕ) := Abel.Shared.width (grid C s) (base C s d) l

theorem mult_base (C s d l : ℕ) : mult C s l * base C s d = child C s d l := mul_assoc ..

theorem child_bits {m C d s l : ℕ} {w : Product.Profile m}
    (h : 2*Product.bits w ≤ base C s d) :
    2*Product.bits (mult C s l • w) ≤ child C s d l := by
  rw [Product.bits_scale,mul_left_comm,←mult_base]
  exact Nat.mul_le_mul_left _ h
variable [∀ i, Nonempty (T i)]

theorem Scheme.power (a : Scheme Z A j N₀) (z : Monotone Z)
    (g : Regime b v n (j+2) 0) (p : Timing b n s coarse C)
    (large : ∀ i, N₀ ≤ (n i).log2.log2)
    (h : Info b u) (valid : ∀ i, Good (u i))
    (small : ∀ i, 2*Product.bits (u i) ≤ base C (s i) (n i))
    (cap : ∀ i, 2^(Z (window C (s i) (n i))) ≤ t.n i)
    (w : b.PolyWord l) :
    Fourier h.space (fun i => Product.tone (u i)) t
      (fun i => mult C (s i) (l i)) (fun i => A*((child C (s i) (n i) (l i)).sqrt+1)) := by
  have room : Small b.size (fun i => 2^(child C (s i) (n i) (l i))) :=
    g.room.mono fun i => Nat.pow_le_pow_right (by decide) ((p.fit i).upper _)
  have y : Small b.size (fun i => h.space.n i ^ mult C (s i) (l i)) := by
    apply room.mono
    intro i
    rw [←h.space.card,←mult_base,mul_comm (mult _ _ _),pow_mul]
    exact Nat.pow_le_pow_left ((Product.size_upper _).trans
      (Nat.pow_le_pow_right (by decide) (small i))) _
  have q := p.copies w
  apply (h.power q y).mpr
  have r : Regime b (fun i => mult C (s i) (l i) • u i)
      (fun i => child C (s i) (n i) (l i)) j N₀ :=
    ⟨h.mul q y,p.childCode w,room,g.order,g.knot,g.low,fun i => (valid i).mul _,
      fun i => (g.high i).trans (logsm j ((p.fit i).lower _)),
      fun i => (large i).trans ((p.fit i).lower _),fun i => child_bits (small i)⟩
  exact a r t fun i => (Nat.pow_le_pow_right (by decide) (z (width_le _ _ le_rfl))).trans (cap i)

theorem Scheme.children (a : Scheme Z A j N₀) (z : Monotone Z)
    (g : Regime b v n (j+2) 0) (p : Timing b n s coarse C)
    (large : ∀ i, N₀ ≤ (n i).log2.log2)
    (h : Info b u) (valid : ∀ i, Good (u i))
    (small : ∀ i, 2*Product.bits (u i) ≤ base C (s i) (n i))
    (cap : ∀ i, 2^(Z (window C (s i) (n i))) ≤ t.n i) :
    Child h.space (fun i => Product.tone (u i)) t
      (fun i => grid C (s i)) (fun i => base C (s i) (n i)) A := by
  intro κ c f e l w _
  exact a.power (t:=t.via e) z (g.via e) (p.via e) (fun i => large (f i)) (h.via e)
    (fun i => valid (f i)) (fun i => small (f i)) (fun i => cap (f i)) w
end
end Sharp.Uniform.Zed.Profile

/-! # Geometric summation of the panel costs -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {C A k : ℕ}

open Abel.Shared (count)
variable {s d a : ℕ} {coarse : Bool}

def side (C s d : ℕ) := (count (grid C s) 0*base C s d).sqrt+1

def rate (C A s d k : ℕ) :=
  panelRate C A (level s k) (grid C s) (root s) (base C s d)

def factor (C A : ℕ) := C*A*(2*coeff C+1)

theorem geometric (s t : ℕ) (h : t ≤ s+1) :
    ∑ k ∈ range t, 2^(s-k) ≤ 2*2^s := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    cases s with
    | zero =>
      have : t = 0 := by omega
      simp [this]
    | succ s =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ']
      have := ih s (by omega)
      omega

theorem sqrt_double (d : ℕ) : (2*d).sqrt+1 ≤ 2*(d.sqrt+1) := by
  apply Nat.sqrt_lt.mpr
  rw [←pow_two,mul_pow]
  have : d < (d.sqrt+1)^2 := Nat.lt_succ_sqrt' d
  omega

theorem side_cost (h : load C s ≤ d) : 2^s * side C s d ≤ 8*(d.sqrt+1) := by
  have a := spent h
  unfold load at a
  rw [mul_assoc] at a
  have p := Product.Plan.volume (show 1 ≤ 4^s from Nat.one_le_pow _ _ (by decide))
    (Nat.mul_pos (count_live _) (base_pos ..)) a
  have t : (4^s).sqrt = 2^s := by
    have := level_sqrt s 0
    simpa only [level,Nat.sub_zero] using this
  rw [t] at p
  exact (Nat.mul_le_mul_right (side C s d) (Nat.le_succ _)).trans (p.trans
    ((Nat.mul_le_mul_left _ (sqrt_double _)).trans_eq (by ring)))

namespace Fit
variable (h : Fit coarse C d s)

include h

theorem side_upper : (window C s d).sqrt+1 ≤ grid C s * side C s d := by
  unfold side window Abel.Shared.width
  apply Nat.sqrt_lt.mpr
  rw [←pow_two (grid C s * _),mul_pow,pow_two (grid C s)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _) (Nat.mul_pos h.qpos h.qpos)

theorem one_rate (A k : ℕ) :
    rate C A s d k ≤ factor C A*(2^(s-k)*side C s d) := by
  unfold rate factor panelRate
  rw [level_sqrt,mul_assoc (C*A)]
  apply Nat.mul_le_mul_left
  rw [add_mul (2*coeff C),one_mul]
  apply Nat.add_le_add _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < root s*root s from
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  apply (Nat.mul_div_le ..).trans
  have p : 2^(s-k)+1 ≤ 2*2^(s-k) := by have := Nat.two_pow_pos (s-k);omega
  apply (Nat.mul_le_mul p h.side_upper).trans
  unfold grid
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (root_sq s)))).trans
  exact le_of_eq (by ring)

theorem all_rates (A : ℕ) :
    d.sqrt + ∑ k : Fin (rounds s), rate C A s d k ≤
      (16*factor C A+1)*(d.sqrt+1) := by
  have small : ∑ k : Fin (rounds s), 2^(s-k.val) ≤ 2*2^s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2^(s-i))]
    exact geometric _ _ (by unfold rounds;omega)
  have z := Finset.sum_le_sum (s:=univ) (fun (k : Fin (rounds s)) _ => h.one_rate A k.val)
  rw [←mul_sum,←sum_mul] at z
  apply (Nat.add_le_add_left z d.sqrt).trans
  have t : (∑ k : Fin (rounds s), 2^(s-k.val))*side C s d ≤ 2*(8*(d.sqrt+1)) := (Nat.mul_le_mul_right (side C s d) small).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (side_cost h.room))
  linarith only [Nat.mul_le_mul_left (factor C A) t]
end Fit
end
end Sharp.Uniform.Zed.Profile

/-! # Applying one homogeneous reduction at every selected multiplicity -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {v u : ∀ i, Product.Profile (M i)}
    {j N₀ C A k : ℕ} {Z : ℕ → ℕ}

variable {s l : ι → ℕ} {coarse : Bool}
variable {T D : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (T i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {t : Space b T} {y : Space b D}

theorem Timing.price (p : Timing b n s coarse C) :
    ((∀ i, 2^(C*grid C (s i)) ≤ base C (s i) (n i)) ∨
    (∀ i, grid C (s i)^C ≤ base C (s i) (n i) ∧ base C (s i) (n i) ≤ 2^grid C (s i))) := by
  cases coarse
  · exact Or.inl fun i => (p.fit i).price
  · exact Or.inr fun i => (p.fit i).price

theorem room_le (C s d k : ℕ) :
    panelBits C (level s k) (grid C s) (base C s d) ≤ expense C s d :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (level_le ..) _)) _

theorem Timing.block_cap (p : Timing b n s coarse C) (g : Info b v) (w : b.PolyWord l) :
    Small b.size (fun i => (p.blockInfo g w).space.n i ^ chunk (grid C (s i)) (s i) (l i)) := by
  have h := (p.remInfo g w).sub (p.remInfo g (w.add (.wc 1)))
  apply h.cap.mono
  intro i
  rw [← (p.blockInfo g w).space.card]
  change _ ≤ Fintype.card (Product.Space ((groups (grid C (s i)) (s i) (v i)).active (l i)))
  rw [pieces,Fintype.card_congr (expand _ _),Fintype.card_fun,Fintype.card_fin]

theorem Scheme.group (a : Scheme Z A j N₀) (pa : 1 ≤ A) (z : Monotone Z)
    (panel : Panel C) (g : Regime b v n (j+2) 0) (p : Timing b n s coarse C)
    (large : ∀ i, N₀ ≤ (n i).log2.log2)
    (cap : ∀ i, 2^(Z (window C (s i) (n i))) ≤ t.n i)
    (room : ∀ i, t.n i * 2^(expense C (s i) (n i)) ≤ y.n i)
    (w : b.PolyWord l) (live : ∀ i, l i < rounds (s i)) :
    Solves ((p.remInfo g.toInfo w).sub (p.remInfo g.toInfo (w.add (.wc 1)))) y
      (fun i => rate C A (s i) (n i) (l i)) := by
  let u := fun i => unitBlock (grid C (s i)) (s i) (v i) (l i)
  have h := p.blockInfo g.toInfo w
  have small : ∀ i, 2*Product.bits (u i) ≤ base C (s i) (n i) :=
    fun i => (p.fit i).block (g.size i) (g.bound_log i) _
  have valid : ∀ i, Good (u i) := fun i => (g.valid i).sub (within _ _ _ _)
  apply h.ofFourier (n:=fun i => chunk (grid C (s i)) (s i) (l i)) _
    (fun i => (pieces ..).symm)
  refine panel (t:=t) (y:=y) pa (h.basis g.order g.knot)
    (p.levelCode w) p.q p.r p.bCode g.order
    (fun i => root_ge (p.fit i).pos)
    (fun i => (p.fit i).enough _)
    (fun i => (p.fit i).loss (live i))
    (fun i => (Product.size_upper _).trans (Nat.pow_le_pow_right (by decide) (small i)))
    (fun i => le_trans ?_ (Nat.self_le_factorial _))
    (fun i => (p.fit i).cyclic (g.bound_log i))
    (fun i => Product.rooted _)
    p.price (fun i => (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (room_le ..))).trans (room i))
    (a.children (t:=t) z g p large h valid small cap) (p.block_cap g.toInfo w)
  have := g.low i
  omega

theorem Scheme.loop (a : Scheme Z A j N₀) (pa : 1 ≤ A) (z : Monotone Z)
    (panel : Panel C) (g : Regime b v n (j+2) 0) (p : Timing b n s coarse C)
    (large : ∀ i, N₀ ≤ (n i).log2.log2)
    (cap : ∀ i, 2^(Z (window C (s i) (n i))) ≤ t.n i)
    (room : ∀ i, t.n i * 2^(expense C (s i) (n i)) ≤ y.n i) :
    Solves g.toInfo y (fun i => (16*factor C A+1)*((n i).sqrt+1)) := by
  let x := Space.fin p.many
  have loops := a.group (t:=t.via x.base) (y:=y.via x.base) pa z panel
    (g.via x.base) (p.via x.base) (fun i => large i.1) (fun i => cap i.1)
    (fun i => room i.1) x.token (fun i => i.2.isLt)
  have last := p.remInfo g.toInfo p.many
  have res := (slow y last g.order g.knot).mono (V:=fun i => (n i).sqrt)
    (fun i => (p.fit i).leftover (w:=v i) (g.bound_log i))
  let h i := groups (grid C (s i)) (s i) (v i)
  let r (i : ι) (k : Fin (rounds (s i))) := rate C A (s i) (n i) k
  have pre := (p.via x.base).remInfo (g.toInfo.via x.base) x.token
  have post := (p.via x.base).remInfo (g.toInfo.via x.base) (x.token.add (.wc 1))
  exact (sequence g.toInfo h p.many r pre post last loops res).mono fun i =>
    (p.fit i).all_rates A
end
end Sharp.Uniform.Zed.Profile

/-! # One step decreasing the required copy allowance -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
variable {ι : Type} {b : Bench false ι} {M n : ι → ℕ} {v : ∀ i, Product.Profile (M i)}
    {j N₀ C A k : ℕ} {Z U : ℕ → ℕ}

variable {S : ℕ → ℕ} {coarse : Bool}

def Pays (coarse : Bool) (C : ℕ) (Z U S : ℕ → ℕ) : Prop :=
  ∀ᶠ d in atTop, Fit coarse C d (S d) ∧ 2*expense C (S d) d ≤ U d ∧
    2*Z (window C (S d) d) ≤ U d

theorem sqrt_room {d h m : ℕ} (cap : 2^d ≤ h) (p : 2*m ≤ d) : 2^m ≤ h.sqrt := by
  apply Nat.le_sqrt.mpr
  rw [←pow_add,←two_mul]
  exact (Nat.pow_le_pow_right (by decide) p).trans cap

theorem Achieves.step (a : Achieves Z) (z : Monotone Z)
    (panel : Panel C) (word : Computable S) (pays : Pays coarse C Z U S) : Achieves U := by
  obtain ⟨A,j,N₀,pa,cost⟩ := a.unpack
  have k := (logTop.comp logTop).eventually (eventually_ge_atTop N₀)
  obtain ⟨K,w⟩ := eventually_atTop.mp (pays.and k)
  refine ⟨16*factor C A+1,j+2,K,Nat.succ_pos _,?_⟩
  intro ι b M n v D _ _ _ g y cap
  have h := fun i => w _ (g.large i)
  have p : Timing b n (fun i => S (n i)) coarse C :=
    ⟨g.width,word g.width,fun i => (h i).1.1⟩
  let t := Space.fin (Pro8.SpinBlock.sqrt y.size)
  have zt : ∀ i, 2^(Z (window C (S (n i)) (n i))) ≤ t.n i :=
    fun i => sqrt_room (cap i) (h i).1.2.2
  let _ : ∀ i, Nonempty (Fin ((y.n i).sqrt)) := fun i =>
    ⟨⟨0,(Nat.two_pow_pos _).trans_le (zt i)⟩⟩
  have room : ∀ i, t.n i * 2^(expense C (S (n i)) (n i)) ≤ y.n i :=
    fun i => (Nat.mul_le_mul_left _ (sqrt_room (cap i) (h i).1.2.1)).trans (Nat.sqrt_le _)
  exact cost.loop (t:=t) pa z panel (g.restrict g.high fun _ => Nat.zero_le _) p
    (fun i => (h i).2) zt room
end
end Sharp.Uniform.Zed.Profile
