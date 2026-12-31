import Submission.Sharp.UniformTrim
import Submission.Sharp.CRowArray
import Submission.Sharp.UniformAlphabet
import Submission.Sharp.UniformZCostCopy

set_option autoImplicit false

set_option maxHeartbeats 360000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 1200

/-! # Moving data between Boolean initial intervals -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Schedule.Sweep (Low)
open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (Vec cut)

open scoped Matrix

namespace Bands
variable {n a h k : ℕ} {X : Type} [Fintype X] [DecidableEq X] {V : Fin n → Abel.Sq X}

theorem conn_eval (v : Vec n k X) : act (conn n h k X) v = cut h v := by
  funext p
  by_cases e : p.1.val.card ≤ k
  · rw [cut,dite_eq_left e,act,sum_eq_single_of_mem (⟨p.1.val,e⟩,p.2) (mem_univ _)]
    · simp [conn]
    intro j _ ne
    have no : ¬ (p.1.val = j.1.val ∧ p.2 = j.2) :=
      fun w => ne (Prod.ext (Subtype.ext w.1.symm) w.2.symm)
    rw [conn,Matrix.of_apply,ite_eq_right no,zero_mul]
  rw [cut,dite_eq_right e,act]
  refine sum_eq_zero fun j _ => ?_
  have no : ¬ (p.1.val = j.1.val ∧ p.2 = j.2) := fun w => e (w.1.symm ▸ j.1.property)
  rw [conn,Matrix.of_apply,ite_eq_right no,zero_mul]

theorem expand_eval (V : Fin n → Abel.Sq X) (B : Abel.Sq (Low n k)) (v : Vec n h X) :
    act (twist V (expand h B)) v = cut h (act (twist V B) (cut k v)) := by
  rw [twist_expand,act_mul,act_mul,Function.comp_apply,Function.comp_apply,conn_eval,conn_eval]
omit [DecidableEq X] in
theorem add_eval (A B : Abel.Sq X) (v : X → ℂ) : act (A+B) v = act A v + act B v := by
  funext x; simp [act,add_mul,sum_add_distrib]

theorem twist_scale (V : Fin n → Abel.Sq X) (r : ℂ) (A : Abel.Sq (Low n h)) :
    twist V (r • A) = r • twist V A := by
  ext a b; simp [twist,mul_assoc]
end Bands
end
end Sharp.Uniform.Zed

/-! # A factorial series with bounded single-step coefficients

Only the reciprocal of a register index occurs in the generated code.
The factorial description is used solely in the correctness proof.
-/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Schedule.Sweep (Low)
open Abel.Schedule.Sweep

open Abel.Schedule (poly)

open scoped Matrix

namespace Bands
variable {n a h k : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def terms (z : ℂ) (a i : ℕ) := z^i * a.factorial * ((a+i).factorial:ℂ)⁻¹
def factor (z : ℂ) (a : ℕ) := z * ((a+1:ℕ):ℂ)⁻¹

@[simp] theorem terms_zero (z : ℂ) (a : ℕ) : terms z a 0 = 1 := by
  simp [terms,Nat.factorial_ne_zero]

theorem terms_shift (z : ℂ) (a i : ℕ) :
    terms z a (1+i) = factor z a * terms z (a+1) i := by
  unfold terms factor
  rw [← Nat.add_assoc a 1 i,Nat.factorial_succ a,Nat.cast_mul,pow_add,pow_one]
  have e : ((a+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp

theorem poly_tail (z : ℂ) (a h : ℕ) (B : Abel.Sq X) :
    poly B h (fun j => terms z a (1+j)) = factor z a • poly B h (terms z (a+1)) := by
  unfold poly
  rw [smul_sum]
  simp_rw [terms_shift,smul_smul]

theorem expand_scale (z : ℂ) (h : ℕ) (B : Abel.Sq (Low n k)) :
    expand h (z • B) = z • expand h B := by
  ext p q; simp only [expand,Matrix.of_apply,Matrix.smul_apply]
  split_ifs <;> simp

def base (n h : ℕ) (b : Bool) (z : ℂ) (a : ℕ) :=
  poly (direction b n h) h (terms z a)

@[simp] theorem base_zero (n : ℕ) (b : Bool) (z : ℂ) (a : ℕ) : base n 0 b z a = 1 := by
  simp [base,poly]

theorem base_step (n h : ℕ) (b : Bool) (z : ℂ) (a : ℕ) :
    base n (h+1) b z a =
      1 + chain b (factor z a • direction b n (h+1))
        (expand (h+1) (base n h b z (a+1))) := by
  unfold base
  rw [blocked (w:=1) (by decide) (Nat.succ_pos _),pow_one,poly_tail,expand_scale]
  have r (B : Abel.Sq (Low n (h+1))) : poly B (1-1) (terms z a) = 1 := by simp [poly]
  rw [r]
  cases b <;> simp [chain]

theorem base_up (n h : ℕ) : base n h true 1 0 = below n h := by
  rw [below_series]
  simp [base,poly,terms,direction]

theorem base_inv (n h : ℕ) : base n h true (-1) 0 = inverseBelow n h := by
  rw [inverse_series]
  simp [base,poly,terms,direction]

theorem base_down (n h : ℕ) : base n h false 1 0 = (below n h)ᵀ := by
  rw [below_series,← transpose_poly]
  simp [base,poly,terms,direction]
end Bands
end
end Sharp.Uniform.Zed

/-! # A two-lane forward or reverse sweep -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section

open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (State Vec cut cut_cut cut_add)

open scoped Matrix

namespace Bands
variable {n a h k H : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {V : Fin n → Abel.Sq X}
variable (sq : ∀ i, V i * V i = 1) (comm : ∀ i j, V i * V j = V j * V i)

def action (V : Fin n → Abel.Sq X) (h : ℕ) (b : Bool) (z : ℂ) (a : ℕ) :
    Transfer (State n h X) (State n h X) :=
  act (factor z a • twist V (direction b n h))

def response (V : Fin n → Abel.Sq X) (h : ℕ) (b : Bool) (z : ℂ) (a : ℕ) :
    Transfer (State n h X) (State n h X) :=
  act (twist V (base n h b z a))

@[simp] theorem action_zero (V : Fin n → Abel.Sq X) (h : ℕ) (b : Bool) (z : ℂ) (a : ℕ) :
    action V h b z a 0 = 0 := by
  funext p
  simp [action,act]
include sq comm in
@[simp] theorem response_zero (b : Bool) (z : ℂ) (a : ℕ) :
    response V 0 b z a = id := by
  rw [response,base_zero,twist_one sq comm,act_one]
include sq comm in
theorem response_up (z : ℂ) (a : ℕ) (v : Vec n (h+1) X) :
    response V (h+1) true z a v =
      v + action V (h+1) true z a
        (cut (h+1) (response V h true z (a+1) (cut h v))) := by
  rw [response,base_step,chain,ite_eq_left rfl,twist_add,twist_one sq comm,twist_mul sq comm,
    add_eval,act_one,act_mul,Function.comp_apply,twist_scale,expand_eval]
  rfl
include sq comm in
theorem response_down (z : ℂ) (a : ℕ) (v : Vec n (h+1) X) :
    response V (h+1) false z a v =
      v + cut (h+1) (response V h false z (a+1)
        (cut h (action V (h+1) false z a v))) := by
  rw [response,base_step,chain,ite_eq_right (by decide),twist_add,twist_one sq comm,twist_mul sq comm,
    add_eval,act_one,act_mul,Function.comp_apply,twist_scale,expand_eval]
  rfl

abbrev Pair (n h : ℕ) (X : Type) := Bool × State n h X

def rise (V : Fin n → Abel.Sq X) (H : ℕ) (z : ℂ) (k : ℕ) :
    Transfer (Pair n H X) (Pair n H X) :=
  fun v => lanes (left v) (cut H (cut k (left v) +
    action V k true z (H-k) (cut k (right v))))

def fall (V : Fin n → Abel.Sq X) (H : ℕ) (z : ℂ) (k : ℕ) :
    Transfer (Pair n H X) (Pair n H X) :=
  fun v => lanes (left v + cut H (cut k (right v)))
    (cut H (action V k false z (H-k) (cut k (right v))))
include sq comm in
theorem rises (z : ℂ) (v : Vec n H X) (e : k ≤ H) :
    Flow.up (rise V H z) (k+1) (lanes v 0) =
      lanes v (cut H (response V k true z (H-k) (cut k v))) := by
  induction k with
  | zero => simp [Flow.up,rise,response_zero sq comm]
  | succ k ih =>
    rw [Flow.up,Function.comp_apply,ih (by omega),response_up sq comm]
    change lanes v (cut H (cut (k+1) v +
      action V (k+1) true z (H-(k+1))
        (cut (k+1) (cut H (response V k true z (H-k) (cut k v)))))) = _
    rw [cut_cut _ (.inl e),cut_cut _ (.inl (Nat.le_succ k)),show H-(k+1)+1 = H-k by omega]
include sq comm in
theorem falls (z : ℂ) (e : k ≤ H) (o v : Vec n H X) :
    left (Flow.down (fall V H z) (k+1) (lanes o v)) =
      o + cut H (response V k false z (H-k) (cut k v)) := by
  induction k generalizing o v with
  | zero => simp [Flow.down,fall,response_zero sq comm]
  | succ k ih =>
    rw [Flow.down,Function.comp_apply,fall,ih (by omega),response_down sq comm]
    simp only [left_lanes,right_lanes]
    rw [cut_add,add_assoc,cut_cut _ (.inl (show k ≤ H by omega)),
      cut_cut _ (.inr (Nat.le_succ k)),show H-(k+1)+1 = H-k by omega]
end Bands
end
end Sharp.Uniform.Zed

/-! # Compiling one sweep iteration on the current low interval -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Schedule.Sweep (Low)
open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (State cut Frame)

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n H k : ι → ℕ} {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
variable {a : Frame b n} {V : ∀ i, Fin (n i) → Abel.Sq (X i)}
    {d W : ι → ℕ} {z : ℚ}

structure Keys (a : Frame b n) (x : Space b X)
    (V : ∀ i, Fin (n i) → Abel.Sq (X i)) (d W : ι → ℕ) : Prop where
  run : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ {j : κ → ℕ}, ∀ p : c.PolyWord j, ∀ l : Bool,
      Per ((a.via e).room (x.via e) p) (d ∘ f)
        (fun i => twist (V (f i)) (direction l (n (f i)) (j i))) (W ∘ f)

def cost (n size W k : ℕ) := (W+2)*(Fintype.card (Low n k)*size)

namespace Keys
variable (g : Keys a x V d W)

include g in
theorem via (e : c.PolyReads b f) : Keys (a.via e) (x.via e)
    (fun i => V (f i)) (d ∘ f) (W ∘ f) :=
  ⟨fun j _ p l => g.run (j.next e) p l⟩
variable (h : b.PolyWord H) (p : b.PolyWord k) (le : ∀ i, k i ≤ H i)
    (s : Weight b (fun _ => z))

include g s h in
theorem act (l : Bool) :
    Does (a.room x p) (a.room x p) d
      (fun i => action (V i) (k i) l z (H i - k i))
      (fun i => (W i+1)*(a.room x p).n i) := by
  have r := g.run (PolyReads.along b id) p l
  have w : Weight b (fun i => z * ((H i - k i + 1 : ℕ):ℚ)⁻¹) :=
    s.mul ((Weight.pair (.wc 1) (.wc 0) ((h.sub p).add (.wc 1))
      (fun _ => Nat.succ_pos _)).congr fun _ => by simp)
  have t : b.Computes sc (fun i => factor z (H i - k i)) := by
    simpa only [factor,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast] using w.scalar
  exact (r.smul t).work
include g p le s in
theorem rise :
    Does (a.room x h).lanes (a.room x h).lanes d
      (fun i => Bands.rise (V i) (H i) z (k i))
      (fun i => cost (n i) (x.n i) (W i) (k i)) := by
  have take := a.restrict (d:=d) x h p le
  have back := a.insert (d:=d) x h p le
  have l := Does.left (d:=d) (a.room x h)
  have r := Does.right (d:=d) (a.room x h)
  have u := (l.seq take).add ((r.seq take).seq (g.act h p s true))
  refine (l.lanes (u.seq back)).mono fun i => ?_
  unfold cost
  rw [(a.low p).card]
  change 0 + (0 + 0 + (0 + 0 + ((W i + 1) * ((a.low p).n i*x.n i))) +
      (a.low p).n i*x.n i + 0) ≤ _
  exact le_of_eq (by ring)

theorem update {n H : ℕ} {X : Type} (v : Bool × State n H X → ℂ) (k : ℕ) (p : State n H X) :
    (if p.1.val.card ≤ k then cut H (cut k (left v) + cut k (right v)) p else left v p) =
      (left v + cut H (cut k (right v))) p := by
  have := p.1.property
  simp only [cut,Pi.add_apply]
  split_ifs <;> first | rfl | omega | simp
include g p le s in
theorem fall :
    Does (a.room x h).lanes (a.room x h).lanes d
      (fun i => Bands.fall (V i) (H i) z (k i))
      (fun i => cost (n i) (x.n i) (W i) (k i)) := by
  have take := a.restrict (d:=d) x h p le
  have back := a.insert (d:=d) x h p le
  have l := Does.left (d:=d) (a.room x h)
  have r := Does.right (d:=d) (a.room x h)
  have pair := (l.seq take).add (r.seq take)
  have move := ((r.seq take).seq (g.act h p s false)).seq back
  have next := Does.merge (a.present x h p) (pair.seq back) l
  refine ((next.lanes move).mono ?_).congr ?_
  · intro i
    unfold cost
    rw [(a.low p).card]
    change (0 + 0 + (0+0) + (a.low p).n i*x.n i + 0 + 0) +
      (0 + 0 + ((W i + 1) * ((a.low p).n i*x.n i)) + 0) ≤ _
    exact le_of_eq (by ring)
  · intro i
    funext v
    exact congrArg (fun t => lanes t _) (funext (update v (k i)))
end Keys
end Bands
end
end Sharp.Uniform.Zed

/-! # Executing all the Boolean layers and charging each register only while live -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Schedule.Sweep (top width_pos volume volume_end volume_step volume_bound layers)
open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (cut_same Frame)

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {n H k : ι → ℕ}
    {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

variable {a : Frame b n} {V : ∀ i, Fin (n i) → Abel.Sq (X i)}
    {d W : ι → ℕ} {z : ℚ}

theorem bill (n H w u : ℕ) :
    ∑ j ∈ range (H+1), cost n w u j = (u+2)*(volume n 1 H*w) := by
  induction H with
  | zero => simp [volume_end (by decide : 0 < 1),cost]
  | succ H ih =>
    rw [sum_range_succ,ih,volume_step (by decide : 0 < 1) (Nat.succ_pos H)]
    simp [cost,Nat.add_mul,Nat.mul_add,add_comm]

theorem volume_charge (n : ℕ) : volume n 1 (top n) ≤ Schedule.Sweep.width n * (4*2^n) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (volume_bound n))
  unfold volume
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  unfold layers
  split
  · let t := top n - u.card
    have a := Nat.div_add_mod t (Schedule.Sweep.width n)
    have c := Nat.mod_lt t (width_pos n)
    dsimp [t] at a c
    rw [Nat.div_one,Nat.mul_add,Nat.mul_one]
    omega
  · simp

namespace Keys
variable (g : Keys a x V d W)
    (sq : ∀ i j, V i j * V i j = 1)
    (comm : ∀ i j l, V i j * V i l = V i l * V i j)
    (h : b.PolyWord H) (s : Weight b (fun _ => z))

include g sq comm s in
theorem forward :
    Work (a.room x h) (a.room x h) d
      (fun i => twist (V i) (base (n i) (H i) true z 0))
      (fun i => (W i+2)*(volume (n i) 1 (H i)*x.n i)) := by
  let r := a.room x h
  have len := h.add (.wc 1)
  let y := Space.fin len
  have step := (g.via y.base).rise (draw y.base h) (k:=fun j => j.2.val) y.token
    (fun j => Nat.le_of_lt_succ j.2.isLt) (s.via y.base)
  have go := Does.up (x:=r.lanes) (d:=d)
    (A:=fun i => Bands.rise (V i) (H i) z)
    (cost:=fun i => cost (n i) (x.n i) (W i)) len step
  have start := (Does.id (d:=d) (W:=fun _ => 0) r).lanes
    (Does.zero (W:=fun _ => 0) r r)
  refine (((start.seq go).seq (Does.right _)).mono ?_).congr ?_
  · intro i; rw [bill];simp
  · intro i
    funext v
    change right (Flow.up (Bands.rise (V i) (H i) z) _ (lanes v 0)) = _
    rw [rises (sq i) (comm i) z v le_rfl,right_lanes,cut_same,cut_same,Nat.sub_self]
    rfl
include g sq comm s in
theorem backward :
    Work (a.room x h) (a.room x h) d
      (fun i => twist (V i) (base (n i) (H i) false z 0))
      (fun i => (W i+2)*(volume (n i) 1 (H i)*x.n i)) := by
  let r := a.room x h
  have len := h.add (.wc 1)
  let y := Space.fin len
  have step := (g.via y.base).fall (draw y.base h) (k:=fun j => j.2.val) y.token
    (fun j => Nat.le_of_lt_succ j.2.isLt) (s.via y.base)
  have go := Does.down (x:=r.lanes) (d:=d)
    (A:=fun i => Bands.fall (V i) (H i) z)
    (cost:=fun i => cost (n i) (x.n i) (W i)) len step
  have start := (Does.zero (d:=d) (W:=fun _ => 0) r r).lanes
    (Does.id (W:=fun _ => 0) r)
  refine (((start.seq go).seq (Does.left _)).mono ?_).congr ?_
  · intro i; rw [bill];simp
  · intro i
    funext v
    change left (Flow.down (Bands.fall (V i) (H i) z) _ (lanes 0 v)) = _
    rw [falls (sq i) (comm i) z le_rfl 0 v,cut_same,cut_same,Nat.sub_self,zero_add]
    rfl
end Keys
end Bands
end
end Sharp.Uniform.Zed

/-! # Three sweeps give the time-ordered product on the central cube -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Sharp.Schedule.Sweep (top width_pos low_card central_bound)
open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (Frame)

namespace Bands
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {n H : ι → ℕ} {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

variable {a : Frame b n} {V : ∀ i, Fin (n i) → Abel.Sq (X i)}
    {d W : ι → ℕ} {z : ℚ}

theorem bitsDiag (x : Space b X) (u : ∀ i, X i → ℕ)
    (m : x.scan.PolyWord fun i => u i.1 i.2) :
    Per x d (fun i => Matrix.diagonal (fun v => (-1:ℂ)^(u i v))) (fun _ => 1) :=
  Per.diag (x:=x) (d:=d) (v:=fun i v => (-1:ℂ)^(u i v)) (by
    simpa only [Rat.cast_pow,Rat.cast_neg,Rat.cast_one] using (Weight.minusOnePow m).scalar)

theorem lowSigns (a : Frame b n) (x : Space b X) (h : b.PolyWord H) :
    Per (a.room x h) d
      (fun _ => Matrix.diagonal (fun v => (-1:ℂ)^v.1.val.card)) (fun _ => 1) := by
  let y := a.room x h
  have l := (Func.fst (a.low h) x).get y.base Sigma.snd y.token
  have m := (a.via y.base).read (draw y.base h) (u:=fun j => j.2.1) l
  exact bitsDiag y (fun _ v => v.1.val.card) m.card

def full {m : ℕ} {Y : Type} (V : Fin m → Abel.Sq Y) [Fintype Y] [DecidableEq Y] := Abel.word V (List.finRange m)

def rate (n W : ℕ) := 32 * Schedule.Sweep.width n * (W+2)

namespace Keys
variable (g : Keys a x V d W)
    (sq : ∀ i j, V i j * V i j = 1)
    (comm : ∀ i j l, V i j * V i l = V i l * V i j)

include g sq comm in
theorem sweep :
    Work (a.room x a.height) (a.room x a.height) d
      (fun i => Abel.Schedule.Sweep.sweep (V i) (top (n i)))
      (fun i => 16 * Schedule.Sweep.width (n i) * (W i+2)*(2^(n i)*x.n i)) := by
  have l := g.forward sq comm a.height (z:=1) Weight.one
  have r := g.backward sq comm a.height (z:=1) Weight.one
  have m := g.forward sq comm a.height (z:=-1) Weight.one.neg
  have z := (lowSigns (d:=d) a x a.height).work
  refine ((((l.mul z).mul r).mul m).mono ?_).congr ?_
  · intro i
    have e : (a.room x a.height).n i ≤ 2^(n i)*x.n i := by
      change (a.low a.height).n i*x.n i ≤ _
      rw [← (a.low a.height).card]
      exact Nat.mul_le_mul_right _ (low_card _ _)
    have big := Nat.mul_le_mul_left (W i+2) (Nat.mul_le_mul_right (x.n i) (volume_charge (n i)))
    have pad := Nat.le_mul_of_pos_left (2^(n i)*x.n i)
      (Nat.mul_pos (width_pos (n i)) (show 0 < W i + 2 by omega))
    linarith only [e,big,pad]
  · intro i
    simp only [Rat.cast_neg,Rat.cast_one]
    rw [Abel.Schedule.Sweep.sweep,sign_eq (sq i) (comm i),base_up,base_inv,base_down]
include g sq comm in
theorem product : Copies x a.core d (fun i => full (V i))
    (fun i => rate (n i) (W i)) := by
  have h := (g.sweep sq comm).extract (a.coreOut.prod (Func.id x)) (a.coreIn.prod (Func.id x))
    (fun _ => coreIn_inj)
  refine (h.mono ?_).congr fun i => central_product (sq i) (comm i)
  intro i
  have e := central_bound (n i)
  rw [a.core.card] at e
  change _ ≤ rate (n i) (W i)*(a.core.n i*x.n i)
  unfold rate
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (x.n i) e)).trans_eq (by ring)
end Keys
end Bands
end
end Sharp.Uniform.Zed

/-! # Additional independent copies through a sweep -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
open Sharp.Schedule.Sweep (Low central_bound central)
open Abel.Schedule.Sweep
open Sharp.Uniform.Bands (Frame)

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n : ι → ℕ} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

variable {a : Frame b n} {V : ∀ i, Fin (n i) → Abel.Sq (X i)} {d W : ι → ℕ}

section
variable {n h : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {V : Fin n → Abel.Sq X}

def copy (Y : Type) [DecidableEq Y] (V : Fin n → Abel.Sq X) :=
  fun i => (1 : Abel.Sq Y) ⊗ₖ V i

theorem copy_word (Y : Type) [Fintype Y] [DecidableEq Y] (w : List (Fin n)) :
    Abel.word (copy Y V) w = (1 : Abel.Sq Y) ⊗ₖ Abel.word V w := by
  induction w with
  | nil => simp [Abel.word]
  | cons i w ih =>
    rw [Abel.word,List.map_cons,List.prod_cons,← Abel.word,ih,
      show Abel.word V (i::w) = V i * Abel.word V w from rfl,copy,← Matrix.mul_kronecker_mul,one_mul]

theorem copy_square (Y : Type) [Fintype Y] [DecidableEq Y] (sq : ∀ i, V i * V i = 1)
    (i : Fin n) : copy Y V i * copy Y V i = 1 := by
  rw [copy,← Matrix.mul_kronecker_mul,one_mul,sq]
  simp
omit [DecidableEq X] in
theorem copy_comm (Y : Type) [Fintype Y] [DecidableEq Y]
    (comm : ∀ i j, V i * V j = V j * V i) (i j : Fin n) :
    copy Y V i * copy Y V j = copy Y V j * copy Y V i := by
  unfold copy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,comm]

theorem copy_twist (Y : Type) [Fintype Y] [DecidableEq Y] (A : Abel.Sq (Low n h)) :
    let e := interchange (Low n h) Y X
    ((1 : Abel.Sq Y) ⊗ₖ twist V A).submatrix e e = twist (copy Y V) A := by
  ext ⟨p,a,x⟩ ⟨q,b,y⟩
  change (1 : Abel.Sq Y) a b * twist V A (p,x) (q,y) = _
  rw [twist,twist,Matrix.of_apply,Matrix.of_apply,tag,tag,tag,tag,copy_word,copy_word,
    ←Matrix.mul_kronecker_mul,one_mul,Matrix.kronecker_apply]
  exact mul_left_comm _ _ _
end

variable {G Y : ι → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {g : Space b G}

structure Powered (a : Frame b n) (x : Space b X) (g : Space b G)
    (V : ∀ i, Fin (n i) → Abel.Sq (X i)) (d W : ι → ℕ) : Prop where
  run : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ {j : κ → ℕ}, ∀ p : c.PolyWord j, ∀ l : Bool,
      Copies ((a.via e).room (x.via e) p) (g.via e) (d ∘ f)
        (fun i => twist (V (f i)) (direction l (n (f i)) (j i))) (W ∘ f)

theorem Powered.keys (h : Powered a x g V d W) :
    Keys a (g.prod x) (fun i => copy (G i) (V i)) d W := by
  constructor
  intro κ c f e j p l
  have r := Func.interchange ((a.via e).low p) (g.via e) (x.via e)
  exact ((h.run e p l).run.perm r r).congr fun i =>
    copy_twist (V:=V (f i)) _ (direction l (n (f i)) (j i))

theorem Powered.product (h : Powered a x g V d W)
    (sq : ∀ i j, V i j * V i j = 1) (comm : ∀ i j l, V i j * V i l = V i l * V i j) :
    Copies x (a.core.prod g) d (fun i => full (V i))
      (fun i => rate (n i) (W i)) := by
  have w := h.keys.product (fun i => copy_square _ (sq i)) (fun i => copy_comm _ (comm i))
  have r := Func.assoc a.core g x
  refine (w.run.perm r r).congr fun i => ?_
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp only [full,copy_word,Matrix.submatrix_apply,Equiv.prodAssoc_apply,Matrix.kronecker_apply]
  by_cases u : a=d <;> by_cases v : b=e <;> simp [u,v,Matrix.one_apply]

theorem Powered.enough (h : Powered a x g V d W)
    (sq : ∀ i j, V i j * V i j = 1) (comm : ∀ i j l, V i j * V i l = V i l * V i j)
    (y : Space b Y) (live : ∀ i, 0 < g.n i) (room : ∀ i, 2^n i * g.n i ≤ y.n i) :
    Copies x y d (fun i => full (V i)) (fun i => 2*rate (n i) (W i)) := by
  apply (h.product sq comm).cover y
  · intro i
    apply Nat.mul_pos _ (live i)
    have u := central_bound (n i)
    have v := Nat.two_pow_pos (n i)
    rw [a.core.card] at u
    omega
  · intro i
    have u : a.core.n i ≤ 2^n i := by
      rw [← a.core.card]
      exact (Fintype.card_subtype_le (central (n:=n i))).trans_eq (by simp [Fintype.card_finset])
    exact (Nat.mul_le_mul_right _ u).trans (room i)
end Bands
end
end Sharp.Uniform.Zed
