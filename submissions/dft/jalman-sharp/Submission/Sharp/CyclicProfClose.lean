import Submission.Sharp.CyclicProfStep
import Submission.Sharp.CClosureLadder

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-! # Absorbing the slowly growing costs and the remaining factors -/
namespace Sharp.Uniform.Zed.Profile
open Sharp.Abel Sharp.Dyadic
open Finset Filter
open Abel.Shared (count)
open Pro9.B10.Q64 (Y)
noncomputable section
variable {C D s d k m : ℕ} {coarse : Bool}
open Product.Plan (pcount log_below)

theorem pgrid (C : ℕ) : Poly id (grid C) :=
  (Poly.const id (coeff C)).mul (Poly.self id)

theorem pwindow (C : ℕ) : ∀ᶠ s in atTop, 2*(grid C s)^2 ≤ 2^s :=
  ((Poly.const id 2).mul ((pgrid C).pow 2)).exp_le

theorem proot : Poly id root :=
  ((Poly.self id).mono (w:=Nat.sqrt) (Eventually.of_forall fun _ => Nat.sqrt_le_self _)).add
    (Poly.const id 1)

theorem tail (C : ℕ) : ∀ᶠ s in atTop,
    (2^(C*(Y (root s))^2))^2*(root s)^4 ≤ 2^(s/8) := by
  have h := proot.log_of_pow.add (Poly.const Nat.log2 1)
  have k := Poly.const Nat.log2
  have a := (((k C).mul (h.pow 2)).mul (k 2)).add (h.mul (k 4))
  filter_upwards [(a.mul (k 8)).small] with s p
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le 4)).trans
  rw [←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr p)

def remFactor (C s : ℕ) := directRate s (s*(2*count (grid C s) 0*(2*s)))

theorem prem (C : ℕ) : Poly id (remFactor C) := by
  have w := Poly.self id
  have two := Poly.const id 2
  exact (w.mul (w.mul ((two.mul (pcount (pgrid C))).mul (two.mul w)))).mul (two.mul w)

theorem remFactor_bound (h : m ≤ s) :
    remCost C s m ≤ 4^(s/8)*remFactor C s := by
  apply le_trans (show remCost C s m ≤ remCost C s s from
    Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ h)))) (Nat.mul_le_mul_left _ h))
  unfold remCost remFactor directRate
  exact le_of_eq (by ring)

theorem residual (C : ℕ) : ∀ᶠ s in atTop, ∀ m d, m ≤ s → 2^s ≤ d → remCost C s m ≤ d.sqrt := by
  filter_upwards [((prem C).pow 4).exp_le] with s p
  intro m d l a
  apply (remFactor_bound l).trans
  apply Nat.le_sqrt.mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_two,←pow_mul,mul_pow]
  apply (Nat.mul_le_mul_left _ p).trans
  apply le_trans _ (Nat.pow_le_pow_left a 2)
  rw [show 4 = (2:ℕ)^2 from rfl,←pow_mul,←pow_mul,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem window_shrink (h : 2*(grid C s)^2 ≤ 2^s) (r : load C s ≤ d) :
    window C s d ≤ d/2^s := by
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  apply le_trans _ ((Nat.mul_le_mul_right d h).trans_eq (by ring))
  have v : (2^s)^2 = (4:ℕ)^s := by rw [←pow_mul,mul_comm,pow_mul];rfl
  rw [mul_comm (window _ _ _),←mul_assoc,←pow_two,v]
  exact width_cost r

theorem standard (C D : ℕ) (p : 1 ≤ D) :
    ∀ᶠ d in atTop, ∀ s, index D d ≤ s → s ≤ d.log2 → load C s ≤ d →
      (∀ coarse : Bool, 16*d.log2.log2^2 ≤ base C s d →
        (if coarse then (grid C s)^C ≤ base C s d ∧ base C s d ≤ 2^(grid C s)
        else 2^(C*grid C s) ≤ base C s d) → Fit coarse C d s) ∧ window C s d ≤ d/2^s := by
  have a := (eventually_ge_atTop 1).and ((tail C).and ((residual C).and (pwindow C)))
  obtain ⟨K,w⟩ := eventually_atTop.mp a
  filter_upwards [(index_top p).eventually (eventually_ge_atTop K),log_below D p,
    eventually_ge_atTop 1] with d l b pd
  intro s lo hi h
  obtain ⟨ps,t,r,e⟩ := w s (l.trans lo)
  have lg := b.trans lo
  have small := window_shrink e h
  refine ⟨fun _ cap price => ⟨ps,lg,h,cap,small.trans (Nat.div_le_self ..),t,?_,price⟩,small⟩
  exact r _ _ (by nlinarith only [lg]) ((Nat.pow_le_pow_right (by decide) hi).trans
    (Nat.log2_self_le (by omega)))
end
end Sharp.Uniform.Zed.Profile

/-! # Power-scale panels that decrease the copy exponent -/
namespace Sharp.Uniform.Zed.Profile
open Sharp.Abel Sharp.Dyadic
open Finset Filter
open Abel.Shared (count)

noncomputable section
variable {C D s d : ℕ}
open Product.Plan (pcount log_below lower_tile)

def degree (C : ℕ) := C*coeff C + 4

theorem degree_ge (C : ℕ) : 2 ≤ degree C := by unfold degree;omega

theorem degree_pos (C : ℕ) : 1 ≤ degree C := by unfold degree;omega

theorem level_max (s : ℕ) : 4^s = (2^s)^2 := by rw [←pow_mul,mul_comm,pow_mul];rfl

theorem exp_grid (C s : ℕ) : 2^(C*grid C s) = (2^s)^(C*coeff C) := by
  unfold grid
  rw [←mul_assoc,mul_comm _ s,pow_mul]

theorem fast_lower (h : 1 ≤ d) (e : s = index (degree C) d)
    (p : count (grid C s) 0 ≤ 2^s) :
    load C s ≤ d ∧ (2^s)^(C*coeff C+1) ≤ base C s d := by
  have u : load C s ≤ (2^s)^3 := by
    rw [load,level_max,pow_succ _ 2]
    exact Nat.mul_le_mul_left _ p
  have x : (2^s)^(degree C) ≤ d := by rw [e]; exact Dyadic.low h _
  have l := u.trans ((Nat.pow_le_pow_right (Nat.two_pow_pos s)
    (show 3 ≤ degree C by unfold degree;omega)).trans x)
  refine ⟨l, le_trans ?_ (Nat.le_succ _)⟩
  apply (Nat.le_div_iff_mul_le (load_pos C s)).mpr
  apply (Nat.mul_le_mul_left _ u).trans
  rw [←pow_add]
  exact x

theorem fast_fit (C : ℕ) :
    ∀ᶠ d in atTop, Fit false C d (index (degree C) d) ∧
      window C (index (degree C) d) d ≤ d/scale (degree C) d := by
  have a := (index_top (degree_pos C)).eventually
    (((pcount (pgrid C)).exp_le).and (((Poly.const id 16).mul ((Poly.self id).pow 2)).exp_le))
  filter_upwards [a,eventually_ge_atTop 1,standard C (degree C) (degree_pos C),
    log_below (degree C) (degree_pos C)] with d v live b lg
  let s := index (degree C) d
  obtain ⟨room,y⟩ := fast_lower live (s:=s) rfl v.1
  obtain ⟨p,w⟩ := b s le_rfl (Nat.div_le_self ..) room
  have z : d.log2.log2 ≤ s := by unfold s;nlinarith only [lg]
  refine ⟨p false ?_ ?_,w⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z 2)).trans
      (v.2.trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans y))
  · rw [ite_eq_right (by decide),exp_grid]
    exact (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _)).trans y

theorem fast_cost (h : 1 ≤ d) (w : window C (index (degree C) d) d ≤ d/scale (degree C) d) :
    expense C (index (degree C) d) d ≤ (2*C+1)*(d/scale (degree C) d) := by
  let D := degree C
  have p := lower_tile h (degree_ge C)
  have a : 4^(index D d) ≤ d/scale D d := by
    rw [level_max]
    exact (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by unfold degree;omega)).trans p
  have b : 2^(C*grid C (index D d)) ≤ d/scale D d := by
    rw [exp_grid]
    exact (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by unfold degree;omega)).trans p
  change C*(4^(index D d)+window C (index D d) d) + 2^(C*grid C (index D d)) ≤ _
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add a w)) b).trans
  change _ ≤ (2*C+1)*(d/scale D d)
  exact le_of_eq (by ring)
end
end Sharp.Uniform.Zed.Profile

/-! # Starting the recursion at the finite-search bound -/
namespace Sharp.Uniform.Zed.Profile
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Sharp.Abel
open Finset Filter

noncomputable section
set_option synthInstance.maxSize 2600
variable {ι κ : Type} {b : Bench false ι} {f : κ → ι} {M n : ι → ℕ}
    {v : ∀ i, Product.Profile (M i)} {j N₀ A k : ℕ}

open Sharp.Abel.Product.Plan (logsle logsm towers)
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}

theorem of_word (g : Regime b v n j N₀) (t : Space b T)
    (h : Does (Space.fin g.info.total) (Space.fin g.info.total) (fun _ => 0)
      (fun i => (g.shape i).matrix.mulVec)
      (fun i => (g.shape i).N * ((g.shape i).N.log2.sqrt + 1) * A)) :
    Solves g.toInfo t (fun i => (A+1)*((n i).sqrt+1)) := by
  let s := Space.fin g.info.total
  have x : Zed.Per s (fun _ => 0) (fun i => (g.shape i).matrix)
      (fun i => (A+1)*((n i).sqrt+1)) := by
    apply h.mono
    intro i
    have e := log_mono (g.N_le i)
    rw [Nat.log2_two_pow] at e
    change _ ≤ (A+1)*((n i).sqrt+1) * (g.shape i).N
    rw [mul_comm _ (g.shape i).N,mul_comm (A+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt e) 1) (Nat.le_succ A))
  have a : Func g.space s (fun i => g.space.id i) := ⟨fun _ _ w => w⟩
  have p := x.perm (r:=g.space.id) (s:=g.space.id) a a
  have q : Zed.Per g.space (fun _ => 0) (fun i => F (v i))
      (fun i => (A+1)*((n i).sqrt+1)) := p.congr fun i => Matrix.ext (g.shape_entry i)
  exact q.copy t
omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem search_budget (g : Regime b v n j N₀)
    (cap : ∀ i, 2^(towers (1+k) 1 (n i)) ≤ t.n i) :
    Small b.size fun i => tower k ((g.shape i).N + M i + 2) := by
  apply t.size.small.mono
  intro i
  apply le_trans _ (Nat.lt_two_pow_self.le.trans (cap i))
  rw [towers,big,pow_one,←tower.comp]
  apply tower.mono
  have p := g.N_le i
  have q : M i ≤ 2^n i := (g.high i).trans ((logsle ..).trans Nat.lt_two_pow_self.le)
  change _ ≤ 2^(n i+2)
  rw [pow_add]
  have := Nat.two_pow_pos (n i)
  omega

theorem small_bound : ∀ᶠ n : ℕ in atTop, directRate n.log2 n.log2 ≤ n.sqrt := by
  have l := Poly.self Nat.log2
  have p := (l.mul l).mul ((Poly.const Nat.log2 2).mul l)
  filter_upwards [(p.mul p).small] with n h
  exact Nat.le_sqrt.mpr h

theorem search_start (a : Cyclic.Search j N₀) :
    ∃ k, Achieves (towers k 1) := by
  obtain ⟨k,A,h⟩ := a
  obtain ⟨K,sm⟩ := eventually_atTop.mp small_bound
  refine ⟨1+k,A+1,j+1,N₀+K,Nat.succ_pos _,?_⟩
  intro ι b M n v T _ _ _ g t cap
  let P i := n i ≤ (g.shape i).N
  have d : b.Decides P := Decides.le g.width g.info.total
  apply Zed.Per.cases d
  · let e := restricted b P
    have x := g.via e
    have p := h x.info (M ∘ Subtype.val) x.bound x.order x.knot x.low
      (x.order_bound x.valid) (fun i => (Nat.le_add_right ..).trans ((x.large i).trans i.property))
      (fun i => (x.high i).trans (logsm j (log_mono i.property)))
      (search_budget (t:=t.via e) x (fun i => cap i.val))
    exact of_word x (t.via e) p
  · let e := restricted b (fun i => ¬P i)
    have x := g.via e
    refine (slow (t.via e) x.toInfo x.order x.knot).mono ?_
    intro i
    have f : (g.shape i.val).N < n i.val := Nat.lt_of_not_ge i.property
    have b : Product.bits (v i.val) ≤ (n i.val).log2 :=
      (Nat.le_log2 (Nat.ne_of_gt (Nat.zero_lt_of_lt f))).mpr
        ((Product.size_lower _).trans ((g.toInfo.card _).le.trans f.le))
    have m : M i.val ≤ (n i.val).log2 := (g.high _).trans (logsle j (n i.val).log2)
    have v := (Nat.le_add_left K N₀).trans (g.large i.val)
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
    exact (Nat.mul_le_mul (Nat.mul_le_mul m b) (Nat.mul_le_mul_left 2 m)).trans
      ((sm _ v).trans (Nat.le_succ _))
end
end Sharp.Uniform.Zed.Profile

/-! # Choosing a large panel with a polylogarithmic child width -/
namespace Sharp.Uniform.Zed.Profile
open Sharp.Abel Sharp.Dyadic
open Finset Filter
open Abel.Shared (count)

noncomputable section
variable {C D s d k P : ℕ}
open Product.Plan (pcount logarithm pLog count_eq)

def slowIndex (P d : ℕ) := index 2 (d/logarithm P d)

theorem grid_mono (C : ℕ) : Monotone (grid C) := fun _ _ e => Nat.mul_le_mul_left _ e

theorem count_mono (h : s ≤ d) : count s 0 ≤ count d 0 := by
  rw [count_eq,count_eq]
  exact Nat.pow_le_pow_right (by unfold Abel.Shared.digit; positivity)
    (Nat.add_le_add_right (log_mono h) 1)

theorem slow_low (h : 1 ≤ d) (p : 1 ≤ k) (a : k*k ≤ d) :
    index 4 d ≤ index 2 (d/k) := by
  have v := (Nat.le_div_iff_mul_le p).mpr a
  have y := Nat.lt_log2_self (n:=d/k)
  have u : d < (2^((d/k).log2+1))^2 := by
    rw [pow_two]
    exact (Nat.lt_div_mul_add p).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul y (v.trans y.le))
  rw [←pow_mul] at u
  have := (Nat.log2_lt (Nat.ne_of_gt h)).mpr u
  unfold index
  omega

theorem slow_range (P d : ℕ) : slowIndex P d ≤ d.log2 :=
  (Nat.div_le_self ..).trans (log_mono (Nat.div_le_self ..))

theorem floor4 (h : 1 ≤ d) : 4^(index 2 d) ≤ d := by
  have v : 4^(index 2 d) = (2^(index 2 d))^2 := by rw [←pow_mul,mul_comm,pow_mul];rfl
  exact v.le.trans (Dyadic.low h 2)

theorem ceiling4 (d : ℕ) : d+1 ≤ 4*4^(index 2 d) := by
  have p : d < 2^(2*(index 2 d+1)) := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold index;omega))
  rw [pow_mul,pow_succ'] at p
  exact p

theorem base_upper (C d s k : ℕ) (p : 1 ≤ k) (h : s = index 2 (d/k)) :
    base C s d ≤ 4*k+1 := by
  subst s
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ (load_pos C (index 2 (d/k)))
  apply (Nat.mul_div_le ..).trans
  apply le_trans _ (Nat.mul_le_mul_right (4*k) (load_le C (index 2 (d/k))))
  apply (Nat.lt_mul_div_succ d p).le.trans
  apply (Nat.mul_le_mul_left _ (ceiling4 _)).trans
  exact le_of_eq (by ring)

theorem slow_lower (C d s k : ℕ) (_p : 1 ≤ k) (l : 4^s ≤ d/k)
    (h : count (grid C s) 0 * ((grid C s)^C + 16*d.log2.log2^2 + 1) ≤ k) :
    load C s ≤ d ∧ 16*d.log2.log2^2 ≤ base C s d ∧ (grid C s)^C ≤ base C s d := by
  have b : (grid C s)^C + 16*d.log2.log2^2 + 1 ≤ d/load C s := by
    apply (Nat.le_div_iff_mul_le (load_pos ..)).mpr
    rw [mul_comm, load,mul_assoc]
    exact (Nat.mul_le_mul l h).trans (Nat.div_mul_le_self ..)
  have a := (Nat.le_div_iff_mul_le (load_pos C s)).mp
    (show 1 ≤ d/load C s by omega)
  unfold base
  omega

def reservation (C s : ℕ) := count (grid C s) 0 * ((grid C s)^C + 16*s^2 + 1)

theorem preserve (C : ℕ) : Poly id (reservation C) :=
  (pcount (pgrid C)).mul ((((pgrid C).pow C).add
    ((Poly.const id 16).mul ((Poly.self id).pow 2))).add (Poly.const id 1))

theorem safe (P : ℕ) : ∀ᶠ d in atTop, ∀ s, index 4 d ≤ s → 4*logarithm P d+1 ≤ 2^s := by
  have t := Poly.const id
  have a := (((Poly.self id).add (t 1)).mul (t 4)).bigOf P
  obtain ⟨D,b⟩ := eventually_atTop.mp (((t 4).mul a).add (t 1)).exp_le
  filter_upwards [(index_top (by decide : 1 ≤ 4)).eventually (eventually_ge_atTop D)] with d e
  intro s lo
  apply le_trans _ (b _ (e.trans lo))
  have y := (log_lt (by decide : 1 ≤ 4) d).le.trans (Nat.mul_le_mul_right 4
    (Nat.add_le_add_right lo 1))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (big_mono le_rfl y)) _

theorem slow_fit (C : ℕ) : ∃ P, ∀ᶠ d in atTop,
    Fit true C d (slowIndex P d) ∧ base C (slowIndex P d) d ≤ 4*logarithm P d + 1 := by
  obtain ⟨P,b⟩ := preserve C
  refine ⟨P,?_⟩
  filter_upwards [standard C 4 (by decide),logTop.eventually b,
    ((pLog P).mul (pLog P)).small,safe P,eventually_ge_atTop 1] with d h e a y u
  let s := slowIndex P d
  have p := big_pos P d.log2
  have hi := slow_range P d
  have lo : index 4 d ≤ s := slow_low u p a
  have live := (Nat.le_div_iff_mul_le p).mpr (show 1*logarithm P d ≤ d by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ p).trans a)
  obtain ⟨room,cap,price⟩ := slow_lower C d s _ p (floor4 live)
    ((Nat.mul_le_mul (count_mono (grid_mono C hi))
      (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left (grid_mono C hi) _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_le_self _) _))) _)).trans e)
  have ub := base_upper C d s _ p rfl
  exact ⟨(h s lo hi room).1 true cap ⟨price,
    ub.trans ((y s lo).trans (Nat.pow_le_pow_right (by decide) (grid_ge ..)))⟩,ub⟩
end
end Sharp.Uniform.Zed.Profile

/-! # Iterations of the coarse reduction remove the finite search towers -/
namespace Sharp.Uniform.Zed.Profile
open Sharp.Abel Sharp.Dyadic
open Finset Filter

noncomputable section
variable {C D s d k m A P : ℕ} {Z : ℕ → ℕ}
open Product.Plan (pcount logarithm pLog push mpush towers mtowers push_twice)
open OAI.PowerSaving RAM Ty Bench

theorem index_code (D : ℕ) : Computable (index D) := by
  intro ι b n h
  exact (h.logarithm h.small).div (.wc D)

theorem slow_code (P : ℕ) : Computable (slowIndex P) := by
  intro ι b n h
  have u := (h.logarithm h.small).add (.wc 2)
  exact index_code 2 (h.div (powerPoly u (.wc P) (u.small.pow P)))

def slowBits (C d : ℕ) := 2*(C*(d+d)+d^(C*coeff C))+2

theorem pslowBits (C : ℕ) : Poly id (slowBits C) := by
  have a := Poly.self id
  have k := Poly.const id
  exact ((k 2).mul (((k C).mul (a.add a)).add (a.pow (C*coeff C)))).add (k 2)

theorem cost_slow (x : 1 ≤ d) (h : Fit true C d s) (l : s ≤ d.log2) :
    2*expense C s d + 2 ≤ slowBits C d := by
  have a : 2^(C*grid C s) ≤ d^(C*coeff C) := by
    unfold grid
    rw [←mul_assoc,mul_comm _ s,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) l).trans
      (Nat.log2_self_le (by omega))) _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add ((load_le ..).trans h.room) h.windowCap)) a)) _

def Slow (C A P k : ℕ) := ∀ Z, Monotone Z → Pays true C Z (push A P Z) (slowIndex k)

theorem coarse_ready (C : ℕ) : ∃ A P k, Slow C A P k := by
  obtain ⟨k,v⟩ := slow_fit C
  have q := (pgrid C).pull logTop
  have b := ((Poly.const Nat.log2 4).mul (pLog k)).add (Poly.const Nat.log2 1)
  obtain ⟨P,a⟩ := (q.mul q).mul ((pcount q).mul b)
  obtain ⟨A,h⟩ := pslowBits C
  refine ⟨A,P,k,?_⟩
  intro Z z
  filter_upwards [v,a,h,eventually_ge_atTop 1] with d f t g l
  have s := f.1
  have y := grid_mono C (slow_range k d)
  have w : window C (slowIndex k d) d ≤ logarithm P d :=
    (Nat.mul_le_mul (Nat.mul_le_mul y y) (Nat.mul_le_mul (count_mono y) f.2)).trans t
  have e := (cost_slow l s (slow_range k d)).trans g
  refine ⟨s,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans (e.trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · exact Nat.mul_le_mul ((Nat.le_add_left ..).trans e) ((z w).trans (Nat.le_succ _))

theorem Achieves.peel (a : Achieves (towers (d+1) k)) (s : Panel C) (c : Slow C A P m) :
    ∃ D, Achieves (towers d D) := by
  have u := mtowers (d+1) k
  have b := a.step u s (slow_code m) (c _ u)
  have y := mpush A P u
  have h := b.step y s (slow_code m) (c _ y)
  obtain ⟨D,p⟩ := push_twice d k A P
  exact ⟨D,h.mono p⟩

theorem Achieves.peelAll (a : Achieves (towers d k)) (s : Panel C) (c : Slow C A P m) :
    ∃ D, Achieves (big D) := by
  induction d generalizing k with
  | zero => exact ⟨k,a⟩
  | succ d ih =>
    obtain ⟨u,b⟩ := a.peel s c
    exact ih b

theorem polynomial {j N₀ : ℕ} (s : Panel C) (a : Cyclic.Search j N₀) :
    ∃ D, Achieves (big D) := by
  obtain ⟨A,P,m,c⟩ := coarse_ready C
  obtain ⟨d,x⟩ := search_start a
  exact x.peelAll s c
end
end Sharp.Uniform.Zed.Profile

/-! # From finite search to a linear exponent for the copy allowance -/
namespace Sharp.Uniform.Zed.Profile
open Sharp.Abel Sharp.Dyadic
open Finset Filter

noncomputable section
variable {C D s d k : ℕ}
open Product.Plan (slack mslack slack_high next_slack denPower window_large window_small power_window ratio_pos)

theorem fast_pays (C k : ℕ) (h : 4*degree C ≤ k) :
    Pays false C (slack (4*degree C) k) (slack (4*degree C) (k-1))
      (index (degree C)) := by
  let D := degree C
  let J := 4*D
  let L := 2*(2*C+1)
  have p := degree_pos C
  have q : 2 ≤ J := by unfold J D;omega
  filter_upwards [fast_fit C,window_small C p,power_window C p,
    eventually_ge_atTop (L^J*(2^J)^k),eventually_ge_atTop 1] with d f small pow a live
  let w := Product.Plan.window C D d
  have lower : 1 ≤ w := (hscale ..).trans (window_large live (degree_ge C) C)
  have b : d/scale D d ≤ w := Nat.le_mul_of_pos_left _
    (Nat.pow_pos (ratio_pos C))
  have step : L*slack J k w ≤ slack J (k-1) d :=
    next_slack q h lower small (denPower p pow) a
  refine ⟨f.1,?_,?_⟩
  · apply le_trans _ step
    apply (Nat.mul_le_mul_left _ (fast_cost live f.2)).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_left _ (b.trans (slack_high (by omega : 1 ≤ J) h w))
  · exact (Nat.mul_le_mul (by unfold L;omega : 2 ≤ L)
      (mslack J k (f.2.trans b))).trans step

theorem Achieves.descend (s : Panel C)
    (a : Achieves (slack (4*degree C) (4*degree C + k))) :
    Achieves (slack (4*degree C) (4*degree C-1)) := by
  induction k with
  | zero => exact a.step (mslack ..) s (index_code _) (fast_pays _ _ le_rfl)
  | succ k ih =>
    exact ih (a.step (mslack ..) s (index_code _) (fast_pays _ _ (Nat.le_add_right ..)))

theorem finish {j N₀ : ℕ} (s : Panel C) (a : Cyclic.Search j N₀) : Achieves id := by
  obtain ⟨k,x⟩ := polynomial s a
  let J := 4*degree C
  have p : 1 ≤ J := by have := degree_pos C;unfold J;omega
  have e : Achieves (slack J (J+J*(2*k))) := by
    apply x.mono
    filter_upwards [eventually_ge_atTop 2] with n hn
    have l : n+2 ≤ (roof J n)^(J*2) := by
      rw [pow_mul]
      exact le_trans (show n+2 ≤ n^2 by nlinarith) (Nat.pow_le_pow_left (Dyadic.high p n) 2)
    apply (Nat.pow_le_pow_left l k).trans
    rw [←pow_mul,mul_assoc J]
    exact Nat.pow_le_pow_right (hroof ..) (Nat.le_add_left ..)
  apply (e.descend s).mono
  filter_upwards [squeeze p 1] with n h
  rw [one_mul] at h
  exact h
end
end Sharp.Uniform.Zed.Profile
