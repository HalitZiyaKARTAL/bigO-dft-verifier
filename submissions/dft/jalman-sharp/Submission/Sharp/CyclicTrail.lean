import Submission.Sharp.CyclicTurn
import Submission.Sharp.Growth

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Width of the small orders and the auxiliary root -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter

def ceiling (j n : ℕ) := 8 + shrink (j+1) (drop n)
def quota (j n : ℕ) := 2 * ceiling j n + drop (drop n)
def extra (j n : ℕ) := 16 * (quota j n).factorial
def scale (j n : ℕ) := axisBudget n + extra j n + 2
def level (j n : ℕ) := (axisBudget n).log2 + (quota j n)^2 + 8

theorem ceiling_lo (j n : ℕ) : 8 ≤ ceiling j n := Nat.le_add_right ..
theorem extra_pos (j n : ℕ) : 0 < extra j n := Nat.mul_pos (by decide) (Nat.factorial_pos _)
theorem factorial_le (j n : ℕ) : (2*ceiling j n).factorial ≤ extra j n :=
  (Nat.factorial_le (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem scale_le (j n : ℕ) : scale j n + 2 ≤ 2^level j n := by
  have e : (quota j n).factorial ≤ 2^((quota j n)^2) := by
    rw [sq,pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  let k := (axisBudget n).log2 + (quota j n)^2
  have t : 1 ≤ 2^k := Nat.two_pow_pos _
  have f : (quota j n).factorial ≤ 2^k :=
    le_trans e (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have g : axisBudget n < 2^(k+1) := lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.le_add_right ..) _))
  change axisBudget n+16*(quota j n).factorial+2+2 ≤ 2^(k+8)
  rw [pow_succ] at g
  rw [pow_add]
  norm_num
  omega

theorem logs_step (j n : ℕ) : logs (j+1) n = (logs j n).log2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih n.log2

theorem shrink_step (j n : ℕ) : shrink (j+1) n = drop (shrink j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (drop n)

theorem poly_budget {x y : ℕ → ℕ} (p : Poly x y) :
    Poly (fun n => (x n).log2) (fun n => axisBudget (y n)) :=
  (((Poly.const _ 2).mul p).log_of_pow).add (.const _ _)

theorem poly_drop {x y : ℕ → ℕ} (p : Poly x y) :
    Poly (fun n => (x n).log2) (fun n => drop (y n)) :=
  (Poly.const _ _).mul (((poly_budget p).add (.const _ _)).pow 2)

theorem poly_iter (j : ℕ) :
    Poly (fun n : ℕ => logs j (n.log2/2)) (fun n => shrink j (drop n)) := by
  induction j with
  | zero =>
    have a : Poly (fun n : ℕ => n.log2/2) Nat.log2 := by
      apply (((Poly.self _).add (Poly.const _ 1)).mul (.const _ 2)).mono
      exact Eventually.of_forall fun _ => by omega
    exact a.chain (poly_drop (Poly.self id))
  | succ j ih =>
    simp_rw [shrink_step,logs_step]
    exact poly_drop ih

theorem half_tends : Tendsto (fun n : ℕ => n.log2/2) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [logTop.eventually (eventually_ge_atTop (2*a))] with n h
  omega

theorem iter_tends (j : ℕ) : Tendsto (fun n : ℕ => logs j (n.log2/2)) atTop atTop := by
  induction j with
  | zero => exact half_tends
  | succ j ih =>
    simp_rw [logs_step]
    exact logTop.comp ih

theorem poly_reduces {x y : ℕ → ℕ} (p : Poly (fun n => (x n).log2) y)
    (t : Tendsto x atTop atTop) : ∀ᶠ n in atTop, y n ≤ x n := by
  obtain ⟨k,q⟩ := p
  exact (q.and (t.eventually (under_log k))).mono fun _ h => h.1.trans h.2

theorem ceiling_fit (j : ℕ) : ∀ᶠ n in atTop, ceiling j n ≤ logs j (n.log2/2) := by
  have p := poly_iter (j+1)
  simp_rw [logs_step] at p
  exact poly_reduces ((Poly.const _ 8).add p) (iter_tends j)

theorem iter_bound (j : ℕ) :
    Poly (fun n : ℕ => n.log2.log2) (fun n => shrink (j+1) (drop n)) := by
  induction j with
  | zero => exact poly_drop (poly_drop (Poly.self id))
  | succ j ih =>
    simp_rw [shrink_step (j+1)]
    exact ((Poly.self _).log).chain (poly_drop ih)

theorem level_bound (j : ℕ) : Poly (fun n : ℕ => n.log2.log2) (level j) := by
  have c := (Poly.const _ 8).add (iter_bound j)
  have k := ((Poly.const _ 2).mul c).add (poly_drop (poly_drop (Poly.self id)))
  exact (((poly_budget (Poly.self id)).log_of_pow).add (k.pow 2)).add (.const _ 8)

theorem scale_fit (j d : ℕ) : ∀ᶠ n in atTop, (scale j n + 2)^d ≤ 2^(n.log2/2) := by
  have p := (((level_bound j).mul (.const _ d)).mul (.const _ 2))
  filter_upwards [poly_reduces p logTop] with n u
  refine (Nat.pow_le_pow_left (scale_le j n) d).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure Admissible (j N₀ n : ℕ) : Prop where
  positive : 0 < n
  fit : ceiling j n ≤ logs j (n.log2/2)
  room : extra j n ≤ 2^(n.log2/2)
  large : N₀ ≤ 2^(n.log2/2)

theorem ready (j N₀ : ℕ) : ∀ᶠ n in atTop, Admissible j N₀ n := by
  filter_upwards [eventually_ge_atTop 1,ceiling_fit j,scale_fit j 1,
    half_tends.eventually (eventually_ge_atTop N₀)] with n a c d z
  rw [pow_one,scale] at d
  exact ⟨a,c,by omega,le_trans z Nat.lt_two_pow_self.le⟩

theorem Admissible.extra_le {j N₀ n : ℕ} (t : Admissible j N₀ n) : extra j n ≤ n :=
  t.room.trans ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans
    (Nat.log2_self_le t.positive.ne'))
end
end Sharp.Cyclic

/-! # Contiguous chunks of the global CRT decomposition -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter

theorem smooth_spec {n : ℕ} (p : 0 < n) : CoprimeAxes (radix n) (depth n) :=
  smooth_crt p

theorem volume_bounds {n : ℕ} (p : 0 < n) : 2*n ≤ orders n ∧ orders n < 4*n :=
  smooth_bounds p

theorem volume_pos {n : ℕ} (p : 0 < n) : 0 < orders n :=
  (smooth_spec p).good.extent_pos

def chunk {n : ℕ} (p : 0 < n) (u l : ℕ) (t : u + l ≤ depth n) : Shape where
  l := l
  r := shiftedAxes (radix n) u
  good i hi := (smooth_spec p).good (u+i) (by omega)

theorem chunk_dvd {n u l : ℕ} (p : 0 < n) (t : u + l ≤ depth n) :
    (chunk p u l t).N ∣ orders n := by
  have g := Shape.divides t (radix n)
  rw [extent_append] at g
  exact dvd_trans (dvd_mul_left _ _) g

def shifts (n a : ℕ) := (orders n / radix n a) % radix n a
def angle (n a : ℕ) := axisRoot (knot (orders n)) (orders n) (radix n a)

theorem angle_eq {n a : ℕ} (p : 0 < n) (ha : a < depth n) :
    angle n a = knot (radix n a) ^ shifts n a := by
  have q := (split_axis (smooth_spec p) a ha).1
  have r : knot (orders n) ^ (orders n / radix n a) = knot (radix n a) :=
    root_factor (volume_pos p) q
  rw [angle,axisRoot,pow_mul,r,shifts,knot_mod (lt_of_lt_of_le (by decide)
    ((smooth_spec p).good a ha))]

def roomExp (j : ℕ) := (j+3)*2

structure Job (j N₀ : ℕ) where
  n : ℕ
  ready : Admissible j N₀ n
  start : ℕ
  len : ℕ
  fit : start + len ≤ depth n
  small : (chunk ready.positive start len fit).N ^ roomExp j ≤ n
  y : Line

namespace Job
variable {j N₀ : ℕ} (a : Job j N₀)

abbrev s := chunk a.ready.positive a.start a.len a.fit
abbrev q := orders a.n
abbrev D := a.s.N
abbrev copies := a.s.work (j+1)
abbrev E := a.copies*a.D
abbrev R := a.q/a.D
abbrev S := axisBudget a.n
abbrev M := ceiling j a.n
abbrev K := quota j a.n
abbrev B := scale j a.n * a.D
abbrev z : Line := fun i => angle a.n (a.start+i)
abbrev W := a.S + 1 - a.E.log2

theorem valid {i : ℕ} (hi : i < a.s.l) : a.start + i < depth a.n :=
  lt_of_lt_of_le (Nat.add_lt_add_left hi a.start) a.fit

theorem cap {i : ℕ} (hi : i < a.s.l) : a.s.r i ≤ drop a.n :=
  smooth_order a.ready.positive ⟨_,a.valid hi⟩

theorem D_pos : 0 < a.D := a.s.good.extent_pos
theorem E_pos : 0 < a.E := Nat.mul_pos (a.s.work_pos _) a.D_pos

theorem eq : a.R*a.D = a.q := Nat.div_mul_cancel (chunk_dvd a.ready.positive a.fit)

theorem area : a.E^2 ≤ a.n := by
  have v : a.E ≤ a.D^(j+3) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (a.s.work_cap _)
  exact (Nat.pow_le_pow_left v 2).trans ((pow_mul ..).ge.trans a.small)

theorem D_le : a.D ≤ a.n :=
  (Nat.le_mul_of_pos_left _ (a.s.work_pos (j+1))).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) a.E).trans a.area)

theorem low : a.n.log2/2 ≤ a.W := by
  have v : a.E.log2*2 ≤ a.n.log2 := by
    apply (Nat.le_log2 a.ready.positive.ne').mpr
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.log2_self_le a.E_pos.ne') 2).trans a.area
  have q : a.n.log2 ≤ (2*a.n).log2 := log_mono (by omega)
  change _ ≤ (2*a.n).log2+1+1-a.E.log2
  omega

theorem cover : a.R ≤ 2^a.W * a.copies := by
  apply Nat.le_of_mul_le_mul_right _ a.D_pos
  rw [a.eq,Nat.mul_assoc]
  have v : a.q < 2^(a.S+1) := by
    rw [pow_succ]
    have t : 2*a.n < 2^a.S := axisBudget_above _
    have r : a.q < 4*a.n := (volume_bounds a.ready.positive).2
    omega
  apply le_trans v.le
  apply le_trans (b:=2^(a.W+a.E.log2))
  · exact Nat.pow_le_pow_right (by decide) (by unfold W; omega)
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le a.E_pos.ne')

theorem bound : 2^a.W*a.E ≤ 16*a.n := by
  have u : a.E ≤ 2^(a.E.log2+1) := Nat.lt_log2_self.le
  have k : a.E.log2 ≤ a.S+1 := by
    have v : a.E ≤ a.n := (Nat.le_self_pow (by decide : 2 ≠ 0) a.E).trans a.area
    exact le_trans (log_mono (le_trans v (show a.n ≤ 2*a.n by omega))) (by change _ ≤ (2*a.n).log2 + 1 + 1; omega)
  refine (Nat.mul_le_mul_left _ u).trans ?_
  rw [← pow_add,← Nat.add_assoc,show a.W+a.E.log2 = a.S+1 from Nat.sub_add_cancel k,
    pow_succ,pow_succ]
  have v : 2^a.S ≤ 4*a.n := axisBudget_pow a.n a.ready.positive
  omega

theorem width_le : a.W ≤ a.S+1 := Nat.sub_le ..
theorem S_le : a.S ≤ 4*a.n := axisBudget_le _ a.ready.positive

theorem small_B : a.B ≤ (a.n+2)^4 := by
  have e := a.ready.extra_le
  have v := a.S_le
  unfold B scale
  apply (Nat.mul_le_mul (show axisBudget a.n+extra j a.n+2 ≤ 6*(a.n+2) by
    change axisBudget a.n ≤ _ at v; omega) a.D_le).trans
  rw [show 4 = 2+2 by rfl,pow_add]
  have h := a.ready.positive
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (a.n + 2)
      (Nat.le_add_right a.n 2))).trans <| by
    rw [← pow_two]; exact Nat.mul_le_mul_right _ (by nlinarith)

theorem scale_le : scale j a.n ≤ a.B := Nat.le_mul_of_pos_right _ a.D_pos
theorem S_small : a.S ≤ a.B := le_trans (by unfold scale S; omega) a.scale_le
theorem extra_small : extra j a.n ≤ a.B := le_trans (by unfold scale; omega) a.scale_le
theorem D_small : a.D ≤ a.B := Nat.le_mul_of_pos_left _ (by unfold scale; omega)
end Job
end
end Sharp.Cyclic

/-! # A private planning workspace for each transform group -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter

theorem word_factorial {ι : Type} {mode : Bool} {b : Bench mode ι} {S n : ι → ℕ}
    (v : b.WordIn S n) (len : Small S n)
    (fit : Small b.size fun i => (n i).factorial) :
    b.WordIn S fun i => (n i).factorial := by
  let y (_ : ι) (j : ℕ) := j.factorial
  refine ⟨loopPoly (t:=w) v len y (Can.wc 1) ?_,fit⟩
  have cur : (b.climbs n w y).WordIn (fun z => S z.i) (fun z => y z.i z.j) :=
    ⟨Can.second.snd,(fit.reindex During.i).mono fun z => Nat.factorial_le z.hj.le⟩
  exact (((climbIndex v (t:=w) y).add (.wc 1)).mul cur).dry

abbrev axisTy := p w (p w sc)
def axisCell (n i : ℕ) : Cell axisTy :=
  (radix n i,shifts n i,knot (2*radix n i))

abbrev crateTy := p w (p w (p w (p sc (a axisTy))))
def crate (j n : ℕ) : Cell crateTy :=
  (axisBudget n,ceiling j n,extra j n,knot (extra j n),Tape.tab (depth n) (axisCell n))

abbrev tinyTray := p w (p w crateTy)
abbrev bigTray (cl : Paint) := p w (p tinyTray (a (c cl)))

namespace Job

def tiny (j N₀ : ℕ) : Bench false (Job j N₀) :=
  ⟨B,tinyTray,fun a => (a.start,a.len,crate j a.n)⟩

def big (j N₀ : ℕ) (cl : Paint) : Bench false (Job j N₀) :=
  ⟨n,bigTray cl,fun a => (a.q,(tiny j N₀).env a,Tape.tab a.q a.y)⟩
variable {j N₀ : ℕ}
local notation "X" => Job j N₀
local notation "desk" => tiny j N₀

theorem crate_in : (desk).Now crateTy (fun a => crate j a.n) := Can.second.snd

theorem S_word : (desk).PolyWord S :=
  ⟨crate_in.fst.toPoly _,(Small.self _).mono S_small⟩

theorem extra_word : (desk).PolyWord (fun a => extra j a.n) :=
  ⟨crate_in.snd.snd.fst.toPoly _,(Small.self _).mono extra_small⟩

theorem M_word : (desk).PolyWord M := by
  refine ⟨crate_in.snd.fst.toPoly _,extra_word.small.mono fun a =>
    le_trans ?_ (factorial_le _ _)⟩
  exact (show a.M ≤ 2*a.M by omega).trans (Nat.self_le_factorial _)

theorem give : Supply desk K :=
  ⟨extra_word,crate_in.snd.snd.snd.fst.toPoly _⟩

theorem span (a : X) : a.start + a.len ≤ a.S :=
  a.fit.trans (largeAxes_logSpec _ a.ready.positive).count

theorem base_word : (desk).PolyWord start :=
  ⟨Can.first,S_word.small.mono fun a => le_trans (Nat.le_add_right ..) a.span⟩

theorem length_word : (desk).PolyWord len :=
  ⟨Can.second.fst,S_word.small.mono fun a => le_trans (Nat.le_add_left ..) a.span⟩

theorem lim : Small (desk).size (fun a => drop a.n) :=
  (Small.const _ 32768).mul ((S_word.small.add (Small.const _ 2)).pow 2)

theorem read_axis {κ : Type} {b : Bench false κ} {f : κ → X} (e : b.PolyReads desk f)
    (a : ∀ i, Fin (f i).s.l) (w : b.PolyWord (fun i => (a i).val)) :
    b.Computes axisTy (fun i => axisCell (f i).n ((f i).start+a i)) :=
  Can.pick (t:=axisTy) (fun i => axisCell (f i).n)
    (pull e (crate_in.snd.snd.snd.snd.toPoly _)) ((draw e base_word).add w).dry
    (fun i => (f i).valid (a i).isLt)

theorem info : Shape.Info desk s := by
  refine ⟨length_word,?_,(Small.self _).mono D_small⟩
  intro κ b f e a w
  exact ⟨(read_axis e a w).fst,((lim.reindex f).trans e.size).mono fun i => (f i).cap (a i).isLt⟩

theorem schedule : TurnPlan (info (j:=j) (N₀:=N₀)) (j+1) M K z := by
  refine ⟨fun _ => ceiling_lo ..,fun a _ w => (shrink_mono _ (a.cap w)).trans
    (Nat.le_add_left ..),fun a _ w => (drop_mono (a.cap w)).trans (Nat.le_add_left ..),
    give,?_,?_⟩
  · exact (read_axis info.axes.base (fun x => x.2) info.axes.token).snd.snd
  refine ⟨fun a i => shifts a.n (a.start+i),⟨(read_axis info.axes.base (fun x => x.2)
    info.axes.token).snd.fst,info.order.small.mono ?_⟩,fun a _ w =>
      angle_eq a.ready.positive (a.valid w)⟩
  exact fun x => (Nat.mod_lt _ (x.1.s.pos x.2)).le

theorem width : (desk).PolyWord W := by
  have l := ((info (j:=j) (N₀:=N₀)).count (j+1)).mul info.total
  exact (S_word.add (.wc 1)).sub (l.logarithm l.small)

theorem engine (h : Runs j N₀) : SmallEngine j N₀ desk W M := by
  refine ⟨h,width,M_word,?_,fun _ => le_trans (by decide) (ceiling_lo ..),
    fun a => a.ready.fit.trans (logs_mono _ a.low),fun a =>
      a.ready.large.trans (Nat.pow_le_pow_right (by decide) a.low),
    fun a => (factorial_le _ _).trans (a.ready.room.trans (Nat.pow_le_pow_right
      (by decide) a.low))⟩
  have q := (WordIn.wc 2).mul (M_word (j:=j) (N₀:=N₀))
  exact give.root (word_factorial q q.small (extra_word.small.mono fun a => factorial_le ..))
    fun a => dvd_trans (Nat.factorial_dvd_factorial (Nat.le_add_right ..)) (dvd_mul_left ..)
end Job
end
end Sharp.Cyclic

/-! # Universal evaluator with one fixed polynomial setup charge -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
namespace Job
variable {j N₀ : ℕ} {cl : Paint}
local notation "X" => Job j N₀
local notation "desk" => tiny j N₀
local notation "board" => big j N₀ cl

def price (a : X) := fare (16*a.n)
def result (cl : Paint) (a : X) : Cell (Ty.a (Ty.c cl)) :=
  Tape.tab a.q (turn a.s.r a.len a.R a.z a.y)

theorem link : (board).FreeReads desk id :=
  ⟨Can.second.fst,4,small_B⟩

theorem volume : (board).FreeWord q :=
  ⟨Can.first,((Small.const _ 4).mul (Small.self _)).mono fun a =>
    (volume_bounds a.ready.positive).2.le⟩

theorem data : (board).Now (a (c cl)) (fun i => Tape.tab (i.R*i.D) i.y) :=
  Can.second.snd.congr fun i => by rw [i.eq]; rfl

theorem pushes {b : Bench false X} (e : b.FreeReads board id) :
    Small b.size fun i => 2^i.W :=
  ((Small.const _ 16).mul e.covers).mono fun a =>
    (Nat.le_mul_of_pos_right _ a.E_pos).trans a.bound

theorem pressure {b : Bench false X} (e : b.FreeReads board id) :
    Cost b B price w fun i => 2^i.W := by
  refine Cost.word (e.next link) width ?_
  intro c f l
  refine Cost.ofMoves (l.toMoves.anyCost.wTwo l.small (pushes (f.next e)) (Dom.of_le ?_))
  intro a
  refine le_trans ?_ (fare_ge _)
  have g := a.width_le
  have t := a.S_le
  have p := a.ready.positive
  omega

theorem whole (alg : Runs j N₀) : Cost board B price (a (c cl)) (result cl) := by
  refine Cost.word link info.total ?_
  intro b e d
  refine (pressure e).hold ?_
  intro b' k t
  let m := k.next e
  have r := (volume.transfer m).div (d.transfer k)
  have p : b'.FreeWord (fun i => 2^i.W) := ⟨t.toPoly _,pushes m⟩
  refine ((schedule.cost (engine alg) (m.next link) p r cover
    (y:=y) (data.transfer m)).mono fun i => fare_mono i.bound).congr ?_
  intro i
  change Tape.tab (i.R*i.D) _ = _
  rw [i.eq]
  rfl

def CostAt (j N₀ : ℕ) (cl : Paint) (C : ℕ) : Prop :=
  (big j N₀ cl).Moves (fun i => i.price + (i.B+2)^C) (a (c cl)) (result cl)

theorem one (alg : Runs j N₀) (cl : Paint) :
    ∃ d, ∀ C, d ≤ C → CostAt j N₀ cl C := by
  obtain ⟨_,⟨d,g⟩,h⟩ := whole (cl:=cl) alg
  exact ⟨d,fun _ v => h.mono fun i => Nat.add_le_add_left
    (le_trans (g i) (Small.pow_mono_degree _ v)) _⟩

theorem uniform (alg : Runs j N₀) : ∃ C, ∀ cl, CostAt j N₀ cl C := by
  obtain ⟨a,u⟩ := one alg .scalar
  obtain ⟨b,v⟩ := one alg .left
  obtain ⟨c,w⟩ := one alg .right
  obtain ⟨d,x⟩ := one alg .both
  refine ⟨a+b+c+d,fun cl => ?_⟩
  cases cl
  · exact u _ (by omega)
  · exact v _ (by omega)
  · exact w _ (by omega)
  · exact x _ (by omega)
end Job
end
end Sharp.Cyclic

/-! # A constant partition absorbing all per-group setup -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter

def stride (T n : ℕ) := depth n / T + 1

theorem drop_cap {n : ℕ} (h : 131072 ≤ axisBudget n) :
    drop n ≤ (axisBudget n)^3 := by
  refine (Nat.mul_le_mul_left 32768 (Nat.pow_le_pow_left
    (show axisBudget n+2 ≤ 2*axisBudget n by omega) 2)).trans ?_
  rw [mul_pow,← Nat.mul_assoc,show 32768*2^2 = 131072 by rfl,
    show 3 = 2+1 by rfl,pow_succ _ 2,Nat.mul_comm ((axisBudget n)^2)]
  exact Nat.mul_le_mul_right _ h

theorem stride_mul (T n : ℕ) : T * stride T n ≤ depth n + T := by
  rw [stride,Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le ..) _

theorem chunk_cap {d n u l : ℕ} (p : 0 < n) (t : u+l ≤ depth n)
    (r : l ≤ stride (6*d) n) (h : 131072 ≤ axisBudget n)
    (g : 2*(axisBudget n)^(1+6*d) ≤ n) : (chunk p u l t).N^d ≤ n := by
  let s := chunk p u l t
  have q : s.N ≤ (axisBudget n ^ 3)^l := by
    rw [Shape.N,Shape.extent_prod,← Fintype.card_fin l,← Finset.card_univ,← prod_const]
    exact prod_le_prod fun a _ =>
      le_trans (smooth_order p ⟨u+a,by have v : a.val < l := a.isLt; change u+a < depth n; omega⟩) (drop_cap h)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left q (d*2)).trans ?_
  rw [← pow_mul,← pow_mul,show 3*(l*(d*2)) = 6*d*l by ring]
  refine (Nat.pow_le_pow_right (show 0 < axisBudget n by omega)
    (le_trans (Nat.mul_le_mul_left _ r) (stride_mul (6*d) n))).trans ?_
  rw [show depth n = od n + 1 by rfl,Nat.add_assoc,pow_add]
  refine (Nat.mul_le_mul_right _ (largeAxes_logSpec _ p).seats).trans ?_
  rw [Nat.mul_comm 2 n,Nat.mul_assoc,pow_two]
  exact Nat.mul_le_mul_left _ g

theorem across (d : ℕ) : ∀ᶠ n in atTop, ∀ (p : 0 < n) (u l : ℕ) (t : u+l ≤ depth n),
    l ≤ stride (6*d) n → (chunk p u l t).N^d ≤ n := by
  have v : Poly Nat.log2 axisBudget := poly_budget (Poly.self id)
  filter_upwards [logTop.eventually (eventually_ge_atTop 131072),
    ((Poly.const _ 2).mul (v.pow (1+6*d))).small] with n z k p u l t r
  have b : n.log2 ≤ (2*n).log2 := log_mono (by omega)
  exact chunk_cap p t r (le_trans z (le_trans b (Nat.le_succ _))) k

structure Light (j N₀ T C n : ℕ) : Prop where
  good : Admissible j N₀ n
  size : ∀ u l (t : u+l ≤ depth n), l ≤ stride T n →
    (chunk good.positive u l t).N ^ roomExp j ≤ n ∧
      (scale j n * (chunk good.positive u l t).N + 2)^C ≤ n

theorem prepare (j N₀ C : ℕ) (d := roomExp j + C*2)
    (e : d = roomExp j + C*2 := by rfl) : ∀ᶠ n in atTop, Light j N₀ (6*d) C n := by
  filter_upwards [ready j N₀,across d,scale_fit j (C*2)] with n p f g
  refine ⟨p,?_⟩
  intro u l t r
  let D := (chunk p.positive u l t).N
  have h : 0 < D := (chunk p.positive u l t).good.extent_pos
  have a := f p.positive u l t r
  refine ⟨(Nat.pow_le_pow_right h (by omega : roomExp j ≤ d)).trans a,?_⟩
  have b : D^(C*2) ≤ n := le_trans (Nat.pow_le_pow_right h (by omega : C*2 ≤ d)) a
  have q : (scale j n+2)^(C*2) ≤ n :=
    g.trans ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans
      (Nat.log2_self_le p.positive.ne'))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,pow_two]
  refine (Nat.pow_le_pow_left (show scale j n * D + 2 ≤ (scale j n+2)*D by
    rw [Nat.add_mul];omega) _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul q b

structure Partition (j N₀ : ℕ) where
  T : ℕ
  C : ℕ
  cutoff : ℕ
  positive : 0 < T
  program : ∀ cl, Job.CostAt j N₀ cl C
  fit : ∀ n, cutoff ≤ n → Light j N₀ T C n

theorem partition {j N₀ : ℕ} (alg : Runs j N₀) : Nonempty (Partition j N₀) := by
  obtain ⟨C,k⟩ := Job.uniform alg
  obtain ⟨cutoff,v⟩ := eventually_atTop.1 (prepare j N₀ C)
  exact ⟨⟨_,_,cutoff,by unfold roomExp;omega,k,v⟩⟩
end
end Sharp.Cyclic

/-! # Lifting the universal evaluator onto a prepared CRT board -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter

def method : FourierMethod where
  volume := orders
  order _ := 0
  axisCost n := fare (16*n)
  volume_bounds _ p := volume_bounds p

theorem orders_budget {n : ℕ} (g : 0 < n) : orders n ≤ method.budget n :=
  le_trans (show orders n ≤ 16*n from (volume_bounds g).2.le.trans (by omega))
    ((fare_ge _).trans (Nat.le_add_left ..))

structure Board {j N₀ : ℕ} (P : Partition j N₀) {ι : Type} (b : Bench false ι)
    (n : ι → ℕ) : Prop where
  active : ∀ i, P.cutoff ≤ n i
  input : b.FreeWord n
  high : b.FreeWord (fun i => depth (n i))
  length : b.FreeWord (fun i => orders (n i))
  loaded : b.Now crateTy (fun i => crate j (n i))
variable {j N₀ : ℕ} {P : Partition j N₀} {ι κ : Type} {b : Bench false ι}
  {n u l : ι → ℕ} {x : ι → Line} {cl : Paint}

def slice (n u l : ℕ) (x : Line) :=
  turn (shiftedAxes (radix n) u) l (orders n / extent (shiftedAxes (radix n) u) l)
    (fun j => angle n (u+j)) x

def trail (n a : ℕ) (x : Line) :=
  turn (radix n) a (orders n / extent (radix n) a) (angle n) x

theorem trail_zero {n : ℕ} (x : Line) :
    Tape.tab (orders n) (trail n 0 x) = Tape.tab (orders n) x := by
  refine Tape.ext_look rfl 0 ?_
  intro i hi
  change i < orders n at hi
  rw [Tape.look_tab,Tape.look_tab,ite_eq_left hi,ite_eq_left hi]
  simp [trail,turn,idxApply,extent,axisKron,RAM.range_sum,Nat.mod_eq_of_lt hi]

theorem trail_step {n a d : ℕ} (p : 0 < n) (h : a+d ≤ depth n) (x : Line) :
    trail n a (slice n a d x) = trail n (a+d) x := by
  let A := extent (radix n) a
  let B := (chunk p a d h).N
  let H := orders n / (A*B)
  have pa : 0 < A := by
    have g : Splits (radix n) a := fun i hi => (smooth_spec p).good i (by omega)
    exact g.extent_pos
  have pb : 0 < B := (chunk p a d h).good.extent_pos
  have q : A*B ∣ orders n := by
    have v := Shape.divides h (radix n)
    rw [extent_append] at v
    exact v
  have ph : 0 < H := Nat.div_pos (Nat.le_of_dvd (volume_pos p) q) (Nat.mul_pos pa pb)
  have T : orders n = H*(A*B) := (Nat.div_mul_cancel q).symm
  have g : orders n / A = B*H :=
    Nat.div_eq_of_eq_mul_left pa (by rw [T];ring)
  have k : orders n / B = H*A :=
    Nat.div_eq_of_eq_mul_left pb (by rw [T];ring)
  unfold trail slice
  rw [extent_append]
  change turn _ _ (orders n / A) _ (turn _ _ (orders n / B) _ _) = turn _ _ H _ _
  rw [g,k]
  exact Parcel.turnFuse (radix n) a d H ph pb (angle n) x

namespace Board
variable (h : Board P b n)

include h

theorem transfer {q : Bench false κ} {f : κ → ι} (e : q.FreeReads b f) :
    Board P q (fun i => n (f i)) :=
  ⟨fun _ => h.active _,h.input.transfer e,h.high.transfer e,h.length.transfer e,h.loaded.transfer e⟩

theorem fit (i : ι) : Light j N₀ P.T P.C (n i) := P.fit _ (h.active i)
theorem positive (i : ι) : 0 < n i := (h.fit i).good.positive

theorem axis : b.AxisCtx (fun i => depth (n i)) (fun i => radix (n i)) := by
  refine ⟨h.high,fun i => (smooth_spec (h.positive i)).good,h.length.small,?_,
    (h.length.small.reindex During.i).mono ?_⟩
  · exact (scanNow (t:=axisTy) (x:=fun i => axisCell (n i)) h.loaded.snd.snd.snd.snd).fst.toPoly _
  intro a
  exact Nat.le_of_dvd (volume_pos (h.positive a.i))
    (split_axis (smooth_spec (h.positive a.i)) a.j a.hj).1

theorem call (a : b.FreeWord u) (d : b.FreeWord l)
    (t : ∀ i, u i + l i ≤ depth (n i)) (r : ∀ i, l i ≤ stride P.T (n i))
    (y : b.Now (Ty.a (c cl)) fun i => Tape.tab (orders (n i)) (x i)) :
    b.MethodMoves method n (Ty.a (c cl)) fun i =>
      Tape.tab (orders (n i)) (slice (n i) (u i) (l i) (x i)) := by
  let f (i : ι) : Job j N₀ :=
    ⟨n i,(h.fit i).good,u i,l i,t i,((h.fit i).size _ _ (t i) (r i)).1,x i⟩
  have e : b.FreeReads (Job.big j N₀ cl) f :=
    ⟨h.length.toMoves.pair ((a.toMoves.pair (d.toMoves.pair h.loaded)).pair y),h.input.small⟩
  refine (Moves.transfer (P.program cl) e).mono ?_
  intro i
  have g : ((f i).B+2)^P.C ≤ n i := ((h.fit i).size _ _ (t i) (r i)).2
  change fare (16*n i) + ((f i).B+2)^P.C ≤ n i + fare (16*n i)
  omega
end Board
end
end Sharp.Cyclic

/-! # Composition of contiguous groups into the full tensor product -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus Filter
open Pro9.B10.Sparse (hold)
variable {j N₀ : ℕ} {P : Partition j N₀} {ι : Type} {b : Bench false ι} {n u l : ι → ℕ}
    {x : ι → Line} {cl : Paint}

def cut (T k n : ℕ) := min (depth n) (k*stride T n)

theorem cut_eq {T : ℕ} (p : 0 < T) (n : ℕ) : cut T T n = depth n := by
  rw [cut,stride,Nat.mul_succ]
  apply min_eq_left
  have q := Nat.mod_lt (depth n) p
  have e := Nat.mod_add_div (depth n) T
  omega

theorem cut_step (T k n : ℕ) :
    cut T k n ≤ cut T (k+1) n ∧ cut T (k+1) n ≤ cut T k n + stride T n := by
  rw [cut,cut,Nat.succ_mul]
  omega

def assembled (n : ℕ) :=
  axisKron (radix n) (fun j => powMat (angle n j)) (depth n)

theorem completed {n : ℕ} (p : 0 < n) (x : Line) :
    trail n (depth n) x = idxApply (orders n) (assembled n) x := by
  have q : orders n/orders n = 1 := Nat.div_self (volume_pos p)
  funext i
  unfold trail turn
  change idxApply (orders n) (assembled n)
    (fun j => x (i%(orders n/orders n)*orders n+j)) (i/(orders n/orders n)) = _
  simp [q,Nat.mod_one]

namespace Board
variable (h : Board P b n)

include h

theorem limit : b.FreeWord (fun i => stride P.T (n i)) :=
  (h.high.div (.wc P.T)).add (.wc 1)

theorem stage (k : ℕ) : b.FreeWord (fun i => cut P.T k (n i)) :=
  h.high.minimum ((WordIn.wc k).mul h.limit)

theorem run (k : ℕ) (y : b.Now (Ty.a (c cl)) fun i => Tape.tab (orders (n i)) (x i)) :
    b.MethodMoves method n (Ty.a (c cl)) fun i =>
      Tape.tab (orders (n i)) (trail (n i) (cut P.T k (n i)) (x i)) := by
  induction k generalizing b x with
  | zero =>
    exact y.anyCost.congr fun i => by rw [show cut P.T 0 (n i) = 0 by simp [cut],trail_zero]
  | succ k ih =>
    let a i := cut P.T k (n i)
    let d i := cut P.T (k+1) (n i) - a i
    have len (i : ι) : a i + d i = cut P.T (k+1) (n i) :=
      Nat.add_sub_of_le (cut_step P.T k _).1
    have valid (i : ι) : a i + d i ≤ depth (n i) := (len i).le.trans (min_le_left ..)
    have r (i : ι) : d i ≤ stride P.T (n i) := by
      have q := (cut_step P.T k (n i)).2
      unfold d a
      omega
    let z i := slice (n i) (a i) (d i) (x i)
    refine hold (h.call (u:=a) (l:=d) (h.stage k) ((h.stage (k+1)).sub (h.stage k))
      valid r y) ?_
    intro c e v
    refine (ih (x:=z) (h.transfer e) v).congr ?_
    intro i
    exact congrArg (Tape.tab (orders (n i))) ((trail_step (h.positive i) (valid i) _).trans
      (congrArg (fun m => trail (n i) m (x i)) (len i)))

theorem charge : Dom (fun i => method.budget (n i)) (fun i => orders (n i)) :=
  Dom.of_le fun i => orders_budget (h.positive i)

theorem tensor (y : (b.scan (fun i => orders (n i))).Now (c cl) fun a => x a.i a.j) :
    b.MethodMoves method n (Ty.a (c cl)) fun i =>
      Tape.tab (orders (n i)) (idxApply (orders (n i)) (assembled (n i)) (x i)) := by
  refine hold ((arrayNow (t:=c cl) h.length x y).weaken h.charge) ?_
  intro c e v
  exact ((h.transfer e).run (x:=x) P.T v).congr fun i => by
    rw [cut_eq P.positive,completed (h.positive _)]
    rfl
end Board
end
end Sharp.Cyclic
