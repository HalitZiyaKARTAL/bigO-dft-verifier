import Submission.Sharp.CyclicSpectators
import Submission.Sharp.CyclicStreams

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Chinese remainder permutations for a short transform -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Shape

def crtRead (r : Axes) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => crtJoin (extent r l) (r l) (crtRead r d l) (d l)

theorem crtRead_lt {r : Axes} {l : ℕ} (p : Splits r l) (d : ℕ → ℕ) :
    crtRead r d l < extent r l := by
  cases l with
  | zero => exact Nat.zero_lt_one
  | succ l => exact Nat.mod_lt _ p.extent_pos

theorem crtRead_eq {r : Axes} {l : ℕ} (p : Splits r l) (x : ℕ)
    (d : ℕ → ℕ) (q : ∀ a < l, d a = digitAt r l a x) :
    crtRead r d l = crtIndex r l x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [crtRead,crtIndex,q _ (Nat.lt_succ_self _),digitAt_last p]
    rw [ih (p.cut (Nat.le_succ l)) (x / r l) (fun a ha =>
      (q a (Nat.lt_succ_of_lt ha)).trans (digitAt_step ha _ _))]
variable (s : Shape) (h : CoprimeAxes s.r s.l)

def crtPos (x : s.Coord) := crtIndex s.r s.l (s.decode.symm x)

def crt (h : CoprimeAxes s.r s.l) : s.Coord ≃ Fin s.N :=
  Equiv.ofBijective (fun x => ⟨s.crtPos x,(crtIndex_reloc h).bd _ (s.decode.symm x).isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y e =>
      s.decode.symm.injective (Fin.ext ((crtIndex_reloc h).inj _ (s.decode.symm x).isLt
        _ (s.decode.symm y).isLt (congrArg Fin.val e))),by rw [s.card,Fintype.card_fin]⟩)

def twist (u : s.Coord) : s.Coord :=
  fun a => ⟨(s.N/s.r a * (u a).val)%s.r a,Nat.mod_lt _ (s.pos a)⟩

theorem twist_axis {z : ℂ} {q : ℕ} (d : q ∣ s.N) (p : 0 < q) (x y : ℕ)
    (e : z = axisRoot (knot s.N) s.N q) :
    knot q ^ (((s.N/q*x)%q)*y) = z^(x*y) := by
  rw [pow_mul,knot_mod p,← pow_mul,e,axisRoot]
  have u : knot s.N ^ (s.N/q) = knot q := root_factor s.good.extent_pos d
  rw [← u,← pow_mul,← pow_mul]
  congr 1
  ring

theorem crt_eval (x y : s.Coord) :
    s.fourier (s.twist x) y = knot s.N ^ ((s.crt h x).val*(s.crt h y).val) := by
  let z := knot s.N
  let A i := powMat (axisRoot z s.N (s.r i))
  have eq := axisKron_powMat (knot_full s.good.extent_pos) s.l 1 (Nat.one_mul _).symm
    (fun a ha => s.pos ⟨a,ha⟩) (s.decode.symm x) (s.decode.symm y)
  simp only [one_mul] at eq
  have t : axisKron s.r A s.l (s.decode.symm x) (s.decode.symm y) =
      knot s.N ^ ((s.crt h x).val*(s.crt h y).val) := eq
  rw [← t,kron_eq s.good]
  refine prod_congr rfl ?_
  intro a _
  have g (u : s.Coord) : digitAt s.r s.l a (s.decode.symm u) = (u a).val :=
    congrArg (fun v : s.Coord => (v a).val) (s.decode.apply_symm_apply u)
  rw [g,g]
  exact s.twist_axis (split_axis h a a.isLt).1 (s.pos a) _ _ rfl

theorem crt_mulVec (z : Fin s.N → ℂ) (x : s.Coord) :
    dft s.N z (s.crt h x) =
      (Matrix.of s.fourier).mulVec (z ∘ s.crt h) (s.twist x) := by
  unfold dft Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (s.crt h)]
  exact sum_congr rfl fun y _ => congrArg (· * z (s.crt h y)) (s.crt_eval h x y).symm
end Shape
end
end Sharp.Cyclic

/-! # Polynomial setup of the CRT gather and output permutation -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

namespace Shape.Info
variable {s : ι → Shape} (g : Info b s) {M : ι → ℕ} {n : ℕ}

theorem twist : Func g.space g.space (fun i => (s i).twist) := by
  constructor
  intro κ c f e u v
  refine (g.via e).build (v:=fun j => (s (f j)).twist (u j)) ?_
  intro μ d z t a w
  have k := g.get (t.next e) a w
  have r := (g.via (t.next e)).read (v:=fun i => u (z i)) (a:=a) (draw t v) w
  exact (((draw (t.next e) g.total).div k).mul r).residue k

theorem crtPos (x : ∀ i, (s i).Coord)
    (v : b.PolyWord fun i => g.space.rank i (x i)) : b.PolyWord fun i => (s i).crtPos (x i) := by
  let l i := (s i).l
  let digit (i : ι) (a : ℕ) := if t : a < l i then (x i ⟨a,t⟩).val else 0
  let state i := crtRead (s i).r (digit i)
  have eq (i : ι) : state i (l i) = (s i).crtPos (x i) := by
    refine crtRead_eq (s i).good _ _ ?_
    intro a ha
    have t := congrArg (fun w : (s i).Coord => (w ⟨a,ha⟩).val)
      ((s i).decode.apply_symm_apply (x i))
    rw [show digit i a = _ from dite_eq_left ha]
    exact t.symm
  have small (i : ι) (j : ℕ) (t : j ≤ l i) : state i j ≤ (s i).N :=
    le_trans (crtRead_lt ((s i).good.cut t) _).le ((s i).good.extent_le t)
  refine (WordIn.congr (x:=fun i => state i (l i)) ?_ eq)
  refine ⟨loop (t:=w) g.len state (Can.wc 0) ?_,g.cap.mono fun i => small i _ le_rfl⟩
  let d := b.climbs l w state
  have u : d.PolyWord (fun j => state j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b l b.size state,(g.cap.reindex During.i).mono fun j =>
      small _ _ j.hj.le⟩
  have t : d.PolyReads (b.scan l) id := ⟨Can.first.pair Can.second.fst,Small.self _⟩
  have e := t.next (PolyReads.scan b l)
  let a (j : During l) : Fin (s j.i).l := ⟨j.j,j.hj⟩
  have w := draw t (scanIndex g.len)
  have r := g.get e a w
  have q := (g.via e).upto w (fun j => j.hj.le)
  have z : d.PolyWord (fun j => digit j.i j.j) :=
    ((g.via e).read (v:=fun j => x j.i) (a:=a) (draw e v) w).congr fun j => by
      unfold digit; rw [dite_eq_left j.hj]
  exact (((u.mul r).add (z.mul q)).residue (q.mul r)).dry

theorem crt (q : ∀ i, CoprimeAxes (s i).r (s i).l) :
    Func g.space (Space.fin g.total) (fun i => (s i).crt (q i)) :=
  ⟨fun e u v => (g.via e).crtPos u v⟩

theorem solve (h : ℕ) (p : ∀ i, 1 ≤ M i) (q : ∀ i, CoprimeAxes (s i).r (s i).l)
    (k : Slices (Space.fin (J_word h g.order (fun j => (s j.1).pos j.2))) (Space.fin g.order)
      (fun j => M j.1) n (fun j => dft ((s j.1).r j.2))) :
    Slices (Space.fin (g.count h)) (Space.fin g.total) M (n+1)
      (fun i => dft (s i).N) := by
  have t := (Slices.ofActs (Acts.read g.twist) _).comp (g.family h p k)
  exact t.reindex (E:=fun i => (s i).crt (q i)) (g.crt q) p fun i z u =>
    (s i).crt_mulVec (q i) z u
end Shape.Info
end
end Sharp.Cyclic

/-! # Short smooth lengths from the existing prime list construction -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus

def drop (r : ℕ) := 32768 * (axisBudget r + 2)^2

def shrink : ℕ → ℕ → ℕ
  | 0,r => r
  | h+1,r => shrink h (drop r)

theorem drop_mono : Monotone drop := by
  intro a b hab
  simp only [drop,axisBudget,Nat.log2_eq_log_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hab)) _) _) _)

theorem shrink_mono (h : ℕ) : Monotone (shrink h) := by
  induction h with
  | zero => exact monotone_id
  | succ h ih => exact ih.comp drop_mono

def smooth {n : ℕ} (p : 0 < n) : Shape :=
  ⟨(largeModulusAxes n).l,(largeModulusAxes n).q,(largeAxes_logSpec n p).square.isles.good⟩

theorem smooth_crt {n : ℕ} (p : 0 < n) : CoprimeAxes (smooth p).r (smooth p).l :=
  (largeAxes_logSpec n p).square.isles

theorem smooth_bounds {n : ℕ} (p : 0 < n) : 2*n ≤ (smooth p).N ∧ (smooth p).N < 4*n := by
  have t := largeAxes_logSpec n p
  change 2*n ≤ extent _ _ ∧ extent _ _ < 4*n
  rw [show extent (smooth p).r (smooth p).l = _ from t.square.agrees.symm]
  exact ⟨t.lower,t.upper⟩

theorem smooth_order {n : ℕ} (p : 0 < n) (a : Fin (smooth p).l) :
    (smooth p).r a ≤ drop n :=
  le_trans ((largeAxes_logSpec n p).sizes _ a.isLt)
    (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ 2))
      (batchOrder_bound n))

theorem coprime_divides {r : Axes} {l k : ℕ} (h : CoprimeAxes r l)
    (g : ∀ a < l, r a ≤ k) : extent r l ∣ k.factorial := by
  induction l with
  | zero => exact one_dvd _
  | succ l ih =>
    have t : Nat.Coprime (extent r l) (r l) := (h.apart _ (Nat.lt_succ_self _)).symm
    exact t.mul_dvd_of_dvd_of_dvd (ih (h.cut (Nat.le_succ l))
      (fun _ a => g _ (Nat.lt_succ_of_lt a)))
      (Nat.dvd_factorial (lt_of_lt_of_le (by decide) (h.good _ (Nat.lt_succ_self _)))
        (g _ (Nat.lt_succ_self _)))

def short {r : ℕ} (p : 8 ≤ r) := smooth (show 0 < r / 8 from by omega)

theorem short_crt {r : ℕ} (p : 8 ≤ r) : CoprimeAxes (short p).r (short p).l :=
  smooth_crt _

theorem short_bounds {r : ℕ} (p : 8 ≤ r) :
    (short p).N ≤ r ∧ r ≤ 8*(short p).N := by
  unfold short
  have := smooth_bounds (show 0 < r / 8 from by omega)
  omega

theorem short_order {r : ℕ} (p : 8 ≤ r) (a : Fin (short p).l) :
    (short p).r a ≤ drop r ∧ (short p).r a ≤ r := by
  refine ⟨le_trans (smooth_order (show 0 < r/8 by omega) a) (drop_mono (Nat.div_le_self ..)),?_⟩
  exact le_trans (Nat.le_of_dvd (short p).good.extent_pos
    (split_axis (short_crt p) _ a.isLt).1) (short_bounds p).1

theorem short_divides {r k : ℕ} (p : 8 ≤ r) (u : drop r ≤ k) :
    (short p).N ∣ k.factorial :=
  coprime_divides (short_crt p) fun j hj => le_trans (short_order p ⟨j,hj⟩).1 u
end
end Sharp.Cyclic

/-! # Generating the short prime list on a polynomial setup bench -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open Modulus
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {n : ι → ℕ}

theorem budget_word (h : b.PolyWord n) :
    b.PolyWord fun i => axisBudget (n i) := by
  have k := (WordIn.wc 2).mul h
  exact (k.logarithm k.small).add (.wc 1)

theorem drop_word (h : b.PolyWord n) : b.PolyWord fun i => drop (n i) := by
  have k := (budget_word h).add (.wc 2)
  exact ((WordIn.wc 32768).mul (k.mul k)).congr fun _ => by rw [drop,sq]

theorem smooth_data (h : b.PolyWord n) (p : ∀ i, 0 < n i) :
    b.Computes primeListTy fun i => primeListT (largeModulusAxes (n i)) := by
  let a i := axisBudget (n i)
  let u := (b.extend w n).extend w a
  have k := budget_word h
  have g : u.LenCtx a n :=
    ⟨⟨Can.first.snd,h.small⟩,⟨Can.second,k.small⟩,fun _ => rfl,p⟩
  have v : b.PolyReads u id :=
    ⟨(Can.id.pair h.dry).pair k.dry,Small.self _⟩
  exact pull v (PolyCan.weaken g.largeModulusAxes_in.tape (Small.self _) k.small)

theorem smooth_info (h : b.PolyWord n) (p : ∀ i, 0 < n i) :
    Shape.Info b (fun i => smooth (p i)) := by
  have q := smooth_data h p
  refine ⟨⟨q.fst.fst,(budget_word h).small.mono fun i => (largeAxes_logSpec _ (p i)).count⟩,
    ?_,((Small.const _ 4).mul h.small).mono fun i => (smooth_bounds (p i)).2.le⟩
  intro κ c f e a v
  exact ⟨Can.pick (t:=w) (fun i => (largeModulusAxes (n (f i))).q) (pull e q.snd) v.dry
      (fun i => (a i).isLt),
    (draw e (drop_word h)).small.mono fun i => smooth_order (p (f i)) (a i)⟩

theorem short_info (h : b.PolyWord n) (p : ∀ i, 8 ≤ n i) :
    Shape.Info b (fun i => short (p i)) :=
  smooth_info (h.div (.wc 8)) (fun i => by have := p i; omega)
end
end Sharp.Cyclic

/-! # Iterating the cyclic replacement at constant depth -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {K r M : ι → ℕ} {h n : ℕ}

structure Supply (b : Bench mode ι) (K : ι → ℕ) : Prop where
  word : b.PolyWord fun i => 16*(K i).factorial
  phase : b.Computes sc fun i => knot (16*(K i).factorial)

namespace Supply

theorem via (u : Supply b K) (e : c.PolyReads b f) : Supply c (K ∘ f) :=
  ⟨draw e u.word,pull e u.phase⟩

theorem root (u : Supply b K) (w : b.PolyWord r)
    (d : ∀ i, r i ∣ 16*(K i).factorial) : b.Computes sc fun i => knot (r i) :=
  phaseScalar u.phase u.word (fun _ => Nat.mul_pos (by decide) (Nat.factorial_pos _)) w d

theorem even (u : Supply b K) (w : b.PolyWord r)
    (p : ∀ i, 0 < r i) (t : ∀ i, r i ≤ K i) :
    b.Computes sc fun i => knot (2*r i) :=
  u.root ((WordIn.wc 2).mul w) fun i => mul_dvd_mul (by decide) (Nat.dvd_factorial (p i) (t i))
end Supply

def Local (h n : ℕ) : Prop :=
  ∀ {ι : Type} {mode : Bool} {b : Bench mode ι} {K M r : ι → ℕ},
  (g : b.PolyWord r) → (p : ∀ i, 2 ≤ r i) → (∀ i, 8 ≤ M i) →
  (∀ i, shrink h (r i) ≤ M i) → (∀ i, drop (r i) ≤ K i) →
  Supply b K → (b.Computes sc fun i => knot (2*r i)) →
    Slices (Space.fin (J_word h g (fun i => lt_of_lt_of_le (by decide) (p i))))
      (Space.fin g) M n (fun i => dft (r i))

theorem local_base : Local 0 1 := by
  intro ι mode b K M r g p _ u _ _ _
  exact Slices.ofActs (single_acts g (fun i => lt_of_lt_of_le (by decide) (p i)) u) _

def nextCount (n : ℕ) := 3*(16*(4*(n+1)+218))+6

theorem Local.large (a : Local h n) {g : b.PolyWord r} (p : ∀ i, 8 ≤ r i)
    (m : ∀ i, 8 ≤ M i) (v : ∀ i, shrink (h+1) (r i) ≤ M i)
    (u : ∀ i, drop (r i) ≤ K i) (q : Supply b K)
    (t : b.Computes sc fun i => knot (2*r i)) :
    Slices (Space.fin (J_word (h+1) g (fun i => lt_of_lt_of_le (by decide) (p i))))
      (Space.fin g) M (nextCount n) (fun i => dft (r i)) := by
  let y := short_info g p
  have pm i := (short (p i)).good.extent_pos
  have pr i : 0 < r i := lt_of_lt_of_le (by decide) (p i)
  have pk i : 1 ≤ M i := le_trans (by decide) (m i)
  have j := q.via y.axes.base
  have l := a y.order (fun z => (short (p z.1)).two z.2)
    (fun z => m z.1)
    (fun z => le_trans (shrink_mono h (short_order (p z.1) z.2).1) (v z.1))
    (fun z => le_trans (drop_mono (short_order (p z.1) z.2).2) (u z.1))
    j (j.even y.order (fun z => (short (p z.1)).pos z.2)
      (fun z => le_trans (short_order (p z.1) z.2).1 (u z.1)))
  have sol := y.solve h pk (fun i => short_crt (p i)) l
  have w := q.root ((WordIn.wc 16).mul y.total)
    (fun i => mul_dvd_mul dvd_rfl (short_divides (p i) (u i)))
  have inh (i) : Nonempty (Fin ((short (p i)).work h)) := ⟨⟨0,(short (p i)).work_pos h⟩⟩
  have v' := Slices.lift_shear (hr:=g) pr pm t w sol (fun i => le_trans (by decide) (m i)) inh
    (fun i => (short_bounds (p i)).1) (fun i => (short_bounds (p i)).2)
  have pair := (v'.duo pr pk inh).paired pk
  exact pair.multiple pk (fun i => (short (p i)).doubled_dvd h
    (le_trans (by decide) (p i)) (short_bounds (p i)).1)

theorem Local.step (a : Local h n) : Local (h+1) (nextCount n) := by
  intro ι mode b K M r g p m v u q t
  refine Slices.cases (Decides.lt g (.wc 8)) ?_ ?_
  · let e := restricted b (fun i => r i < 8)
    have z := single_acts (M:=M ∘ Subtype.val) (draw e g)
      (fun i => lt_of_lt_of_le (by decide) (p i.val))
      (fun i => le_trans i.property.le (m i.val))
    exact Slices.ofActs (z.pad (by unfold nextCount; omega)) _
  let e := restricted b (fun i => ¬ r i < 8)
  exact a.large (g:=draw e g) (fun i => Nat.le_of_not_lt i.property)
    (fun i => m i.val) (fun i => v i.val) (fun i => u i.val) (q.via e) (pull e t)

theorem recursive (h : ℕ) : ∃ n, Local h n := by
  induction h with
  | zero => exact ⟨_,local_base⟩
  | succ h ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,t.step⟩
end
end Sharp.Cyclic

/-! # Schedules for one contiguous group of axes -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Shape
variable (s : Shape)

def row (z : Line) : Matrix s.Coord s.Coord ℂ :=
  Matrix.of fun u v => ∏ a : Fin s.l, z a ^ ((u a).val * (v a).val)

def twistBy (d : ℕ → ℕ) (u : s.Coord) : s.Coord :=
  fun a => ⟨(d a * (u a).val)%s.r a,Nat.mod_lt _ (s.pos a)⟩

theorem row_eq {z : Line} {d : ℕ → ℕ} (p : ∀ a : Fin s.l, z a = knot (s.r a) ^ d a)
    (v : s.Coord → ℂ) (u : s.Coord) :
    (Matrix.of s.fourier).mulVec v (s.twistBy d u) = (s.row z).mulVec v u := by
  simp only [row,fourier,Matrix.mulVec,dotProduct,Matrix.of_apply]
  refine sum_congr rfl ?_
  intro t _
  congr 1
  refine prod_congr rfl ?_
  intro a _
  change knot (s.r a) ^ ((d a*(u a).val)%s.r a * (t a).val) = z a ^ _
  rw [pow_mul,knot_mod (s.pos a),p a,pow_mul _ (u a).val,pow_mul _ (d a)]

theorem row_read (z : Line) (a b : Fin s.N) :
    s.row z (s.decode a) (s.decode b) =
      axisKron s.r (fun i => powMat (z i)) s.l a b := by
  rw [kron_eq s.good]
  rfl

theorem row_mul (z : Line) (v : Line) (a : Fin s.N) :
    (s.row z).mulVec (fun u => v (s.decode.symm u)) (s.decode a) =
      idxApply s.N (axisKron s.r (fun i => powMat (z i)) s.l) v a := by
  unfold Matrix.mulVec dotProduct idxApply
  rw [← Equiv.sum_comp s.decode,RAM.range_sum,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun b _ => by dsimp only; rw [row_read,Equiv.symm_apply_apply]
end Shape

variable {ι κ : Type} {c : Bench false ι} {q : Bench false κ} {f : κ → ι} {j : ℕ} {M : ι → ℕ}
    {s : ι → Shape}

variable {K : ι → ℕ} {z : ι → Line} {h n : ℕ}

structure TurnPlan (g : Shape.Info c s) (h : ℕ) (M K : ι → ℕ) (z : ι → Line) : Prop where
  lo : ∀ i, 8 ≤ M i
  shrunk : ∀ i a, a < (s i).l → shrink h ((s i).r a) ≤ M i
  cap : ∀ i a, a < (s i).l → drop ((s i).r a) ≤ K i
  supply : Supply c K
  phases : g.axes.scan.Computes sc fun u => knot (2*(s u.1).r u.2)
  shifts : ∃ d : ι → ℕ → ℕ, (g.axes.scan.PolyWord fun u => d u.1 u.2) ∧
    ∀ i a, a < (s i).l → z i a = knot ((s i).r a) ^ d i a

namespace TurnPlan
variable {g : Shape.Info c s} (t : TurnPlan g h M K z)

theorem twist {d : ι → ℕ → ℕ} (k : g.axes.scan.PolyWord fun u => d u.1 u.2) :
    Func g.space g.space (fun i => (s i).twistBy (d i)) := by
  constructor
  intro κ q f e u v
  refine (g.via e).build (v:=fun j => (s (f j)).twistBy (d (f j)) (u j)) ?_
  intro μ r y p a w
  have l := (g.via (p.next e)).read (a:=a) (v:=fun i => u (y i)) (draw p v) w
  have d' := draw (g.axes.select (p.next e) a w) k
  exact (d'.mul l).residue (g.get (p.next e) a w)
include t in
theorem schedule (alg : Local h n) :
    Slices (Space.fin (g.count h)) g.space M (n+1) (fun i => ((s i).row (z i)).mulVec) := by
  have p : ∀ i, 1 ≤ M i := fun i => le_trans (by decide) (t.lo i)
  have a := alg g.order (fun i => (s i.1).two i.2) (fun i => t.lo i.1)
    (fun i => t.shrunk i.1 _ i.2.isLt) (fun i => t.cap i.1 _ i.2.isLt)
    (t.supply.via g.axes.base) t.phases
  obtain ⟨d,w,eq⟩ := t.shifts
  have q := Slices.ofActs (Acts.read (M:=M) (twist (g:=g) (d:=d) w)) (Space.fin (g.count h))
  exact (q.comp (g.family h p a)).congr fun i v u =>
    (s i).row_eq (z:=z i) (d:=d i) (fun a => eq i _ a.isLt) v u
end TurnPlan
end
end Sharp.Cyclic

/-! # Executing a turn on a contiguous group of cyclic factors -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
open DigitArith

namespace Shape
variable (s : Shape) (h : ℕ) {R i : ℕ}

theorem row_lt (t : i < R*s.N) : i/R < s.N := by
  have p : 0 < R := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt t)
  exact (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm]; exact t)

def target (t : i < R*s.N) : Fin (s.work h) × s.Coord :=
  (⟨(i%R)%s.work h,Nat.mod_lt _ (s.work_pos h)⟩,s.decode ⟨i/R,s.row_lt t⟩)

theorem answer (z y : Line) (t : i < R*s.N) :
    (s.row z).mulVec (fun v =>
      padded (R*s.N) y (i%R/s.work h*(s.work h*s.N) +
        ((s.decode.symm v).val+s.N*(s.target h t).1.val))) (s.target h t).2 =
      turn s.r s.l R z y i := by
  let k := i%R
  let J := s.work h
  have pk : k < R := Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt t))
  have e (v : s.Coord) :
      padded (R*s.N) y (i%R/s.work h*(s.work h*s.N) +
        ((s.decode.symm v).val+s.N*(s.target h t).1.val)) =
      y (k*s.N+(s.decode.symm v).val) := by
    have u : k/J*(J*s.N)+((s.decode.symm v).val+s.N*(k%J)) = k*s.N+(s.decode.symm v).val := by
      calc
        _ = (k/J*J+k%J)*s.N+(s.decode.symm v).val := by ring
        _ = _ := by rw [Nat.div_add_mod']
    unfold padded
    dsimp only [target]
    rw [u,Tape.look_tab,ite_eq_left (lt_join pk (s.decode.symm v).isLt)]
  rw [funext e]
  exact s.row_mul z (fun j => y (k*s.N+j)) ⟨i/R,s.row_lt t⟩
end Shape

variable {ι κ : Type} {b c : Bench false ι} {q : Bench false κ} {f : κ → ι}
  {j N₀ : ℕ} {W M : ι → ℕ} {s : ι → Shape} {cl : Paint}
variable {K : ι → ℕ} {z : ι → Line} {h n : ℕ}
variable {g : Shape.Info c s} {R : ι → ℕ} {y : ι → Line}

namespace Shape.Info
variable (g : Shape.Info c s) (h : ℕ)

abbrev wide := (Space.fin (g.count h)).prod g.space

def rows (z : ι → Line) (R : ι → ℕ) (y : ι → Line) (i : ι)
    (u : Fin ((s i).work h) × (s i).Coord) (p : ℕ) :=
  ((s i).row (z i)).mulVec (fun v =>
    batch (g.wide h) (fun i => R i*(s i).N) y i (u.1,v) p) u.2

theorem release (r : b.FreeWord R) (d : b.FreeWord fun i => (s i).N)
    (j : b.FreeWord fun i => (s i).work h) (p : ∀ i, R i ≤ 2^W i*(s i).work h)
    (a : b.Now (Ty.a (Ty.a (Ty.c cl))) (stream (g.wide h) W (g.rows h z R y))) :
    b.Moves (fun i => R i*(s i).N) (Ty.a (Ty.c cl)) fun i =>
      Tape.tab (R i*(s i).N) (turn (s i).r (s i).l (R i) (z i) (y i)) := by
  let N i := R i*(s i).N
  let e := FreeReads.scan b N
  have u := scanIndex (r.mul d)
  have m := u.residue (r.transfer e)
  refine extract (W:=W) (x:=g.wide h) (v:=g.rows h z R y) (r.mul d) a
    (fun a => (s a.i).target h a.hj) ?_ (fun a => (a.j%R a.i)/(s a.i).work h)
    (m.div (j.transfer e)) ?_ ?_
  · have w := (u.div (r.transfer e)).add
      ((d.transfer e).mul (m.residue (j.transfer e)))
    refine w.congr ?_
    intro a
    change a.j/R a.i + _ = ((s a.i).decode.symm ((s a.i).decode
      ⟨a.j/R a.i,(s a.i).row_lt a.hj⟩)).val + _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro a
    have pr : 0 < R a.i := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt a.hj)
    exact (Nat.div_lt_iff_lt_mul ((s a.i).work_pos h)).mpr ((Nat.mod_lt _ pr).trans_le (p a.i))
  · intro a
    exact (s a.i).answer h (z a.i) (y a.i) a.hj
end Shape.Info

theorem TurnPlan.cost (t : TurnPlan g h M K z) (leaf : SmallEngine j N₀ c W M)
    (e : b.FreeReads c id) (l : b.FreeWord fun i => 2^W i) (r : b.FreeWord R)
    (p : ∀ i, R i ≤ 2^W i*(s i).work h)
    (a : b.Now (Ty.a (Ty.c cl)) fun i => Tape.tab (R i*(s i).N) (y i)) :
    Cost b c.size (fun i => fare (2^W i*((s i).work h*(s i).N))) (Ty.a (Ty.c cl))
      fun i => Tape.tab (R i*(s i).N) (turn (s i).r (s i).l (R i) (z i) (y i)) := by
  obtain ⟨n,alg⟩ := recursive h
  refine (pack (x:=g.wide h) e l a).hold ?_
  intro b' u i
  let v := batch (g.wide h) (fun i => R i*(s i).N) y
  refine ((t.schedule alg).acts.cost (v:=v) leaf (u.next e) (l.transfer u) i).hold ?_
  intro d w out
  let f := w.next u
  refine Cost.word (f.next e) g.total ?_
  intro d' q width
  refine Cost.word (q.next (f.next e)) (g.count h) ?_
  intro d'' q' count
  have z' := g.release h (y:=y) (z:=z) (r.transfer (q'.next (q.next f))) (width.transfer q')
    count p (out.transfer (q'.next q))
  refine (Cost.ofMoves z').mono ?_
  intro i
  refine le_trans ?_ (fare_ge _)
  change _ ≤ 2^W i*((s i).work h*(s i).N)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (p i)
end
end Sharp.Cyclic
