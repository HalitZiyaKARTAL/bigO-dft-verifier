import Submission.Sharp.UniformCyclicChart
import Submission.Sharp.Growth

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Batched requests for cyclic product transforms -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy)
open Sharp.Ram (Grid rows)
open Sharp.Uniform
noncomputable section
variable {j N₀ d M k P : ℕ} {cl : Paint}

abbrev keyTy := p w (p w (p (a w) sc))
abbrev tray (cl : Paint) := p keyTy (p w (tableTy cl))

/-- Public data consumed by the chart generator. -/
structure Key (j N₀ : ℕ) where
  s : Shape
  M : ℕ
  lo : 2 ≤ M
  rad : ∀ i < s.l, s.r i ≤ M
  large : N₀ ≤ s.N
  hi : M ≤ logs j s.N.log2
  room : (2*M).factorial ≤ s.N

namespace Key
variable (u : Key j N₀)

def key : Cell keyTy :=
  (u.s.l,u.M,Tape.tab u.s.l u.s.r,knot (2*u.M).factorial)

def N := u.s.N

theorem pos : 0 < u.N := u.s.good.extent_pos

theorem m_le : u.M ≤ u.N :=
  le_trans (show u.M ≤ 2*u.M by omega) ((Nat.self_le_factorial _).trans u.room)

theorem live : 2 ≤ u.N := u.lo.trans u.m_le

theorem len_le : u.s.l ≤ u.N := u.s.good.axes_le.le

def volume := u.N * (u.N.log2.sqrt+1)

theorem area : u.N ≤ u.volume := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem volume_pos : 0 < u.volume := u.pos.trans_le u.area

def machine (j N₀ : ℕ) : Bench false (Key j N₀) := ⟨N,keyTy,key⟩
end Key

def transform (s : Shape) (X : Grid) : Grid := fun i p =>
  tensor s.r s.l (fun x => X x p) i

/-- The squared copy count gives half-integer exponents in the recursion. -/
structure Task (d j N₀ : ℕ) where
  u : Key j N₀
  P : ℕ
  pos : 0 < P
  X : Grid
  fits : u.N^d ≤ P^2

namespace Task
variable (z : Task d j N₀)

def W := z.u.volume * (z.P+1)

def input (z : Task d j N₀) (cl : Paint) : Cell (tray cl) :=
  (z.u.key,z.P,rows z.u.N z.P z.X)

def output := rows z.u.N z.P (transform z.u.s z.X)

def env (d j N₀ : ℕ) (cl : Paint) : Bench false (Task d j N₀) :=
  ⟨W,tray cl,fun z => z.input cl⟩

theorem shape_le : z.u.N ≤ z.W :=
  z.u.area.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem columns_le : z.P ≤ z.W :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ z.u.volume_pos)

theorem space_le : z.u.N * (z.P+1) ≤ z.W := Nat.mul_le_mul_right _ z.u.area

theorem keyNow (cl : Paint) : (env d j N₀ cl).Now keyTy (fun z => z.u.key) := Can.first

theorem dataNow (cl : Paint) : (env d j N₀ cl).Now (tableTy cl) (fun z => rows z.u.N z.P z.X) :=
  Can.second.snd

theorem countWord (cl : Paint) : (env d j N₀ cl).FreeWord Task.P :=
  ⟨Can.second.fst,(Small.self _).mono columns_le⟩

theorem sizeWord (cl : Paint) : (env d j N₀ cl).FreeWord (fun z => z.u.N) := by
  have p : Small (env d j N₀ cl).size (fun z => z.u.N) := (Small.self _).mono shape_le
  exact ⟨((dataNow cl).len p).toPoly _,p⟩

theorem lenWord (cl : Paint) : (env d j N₀ cl).FreeWord (fun z => z.u.s.l) :=
  ⟨Can.first.fst,(sizeWord cl).small.mono fun z => z.u.len_le⟩
end Task

def Handles (d j N₀ : ℕ) : Prop :=
  ∀ cl, (Task.env d j N₀ cl).Moves Task.W (tableTy cl) Task.output

def Level (d : ℕ) : Prop := ∃ j N₀, Handles d j N₀
end
end Sharp.Cyclic.Pass

/-! # Compilation on the active transform size alone -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Uniform
noncomputable section
variable {j N₀ d L n k P : ℕ}

abbrev configTy := p w codeTy

structure Script (u : Key j N₀) (L : ℕ) where
  J : ℕ
  pos : 0 < J
  q : Plan (Fin (u.N*J)) (Fin (u.N*J))
  result : q.eval = columns u.s J
  within : q.Within 0
  price : q.price ≤ u.volume * L * J

def Script.code {u : Key j N₀} (x : Script u L) : Cell configTy := (x.J,x.q.code)

structure Ready (T : ∀ u : Key j N₀, Script u L) (d : ℕ) : Prop where
  copies : ∀ u, (T u).J ≤ u.N^d
  charge : ∀ u, (T u).q.price ≤ u.N^d
  issue : (Key.machine j N₀).Moves (fun u => u.N^d) configTy (fun u => (T u).code)

namespace Key

theorem smallN : Small (machine j N₀).size (fun u => u.N) := Small.self _

theorem orderWord : (machine j N₀).PolyWord Key.M := ⟨Can.second.fst,smallN.mono m_le⟩

theorem factWord : (machine j N₀).PolyWord (fun u => (2*u.M).factorial) := by
  let y (_ : Key j N₀) (k : ℕ) := k.factorial
  let n (u : Key j N₀) := 2*u.M
  have v : (machine j N₀).PolyWord n := (WordIn.wc 2).mul orderWord
  have fit : Small (machine j N₀).size (fun u => (n u).factorial) := smallN.mono room
  refine ⟨loop (t:=w) v y (Can.wc 1) ?_,fit⟩
  have cur : ((machine j N₀).climbs n w y).PolyWord (fun z => y z.i z.j) :=
    ⟨Can.second.snd,(fit.reindex During.i).mono fun z => Nat.factorial_le z.hj.le⟩
  exact (((climbIndex v (t:=w) y).add (.wc 1)).mul cur).dry

theorem info : Shape.Info (machine j N₀) (fun u => u.s) := by
  refine ⟨⟨Can.first,smallN.mono len_le⟩,?_,smallN⟩
  intro κ c f e a v
  have orders : (machine j N₀).Computes (Ty.a w) (fun u => Tape.tab u.s.l u.s.r) :=
    Can.second.snd.fst
  exact ⟨Can.pick (t:=w) (n:=fun i => (f i).s.l) (fun i => (f i).s.r)
    (pull e orders) v.dry (fun i => (a i).isLt),
    (draw e orderWord).small.mono fun i => (f i).rad _ (a i).isLt⟩

theorem smallVolume : Small (machine j N₀).size (volume (j:=j) (N₀:=N₀)) :=
  smallN.mul ((smallN.mono (fun _ => (Nat.sqrt_le_self _).trans
    (Nat.log2_le_self _))).add (.const _ 1))

theorem bound (u : Key j N₀) {k d : ℕ} (h : k ≤ d) : (u.N+2)^k ≤ u.N^(2*d) := by
  have p := u.live
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (show u.N+2 ≤ u.N^2 by nlinarith) k).trans
    (Nat.pow_le_pow_right (pow_pos u.pos _) h)
end Key

theorem prepare (a : Chart j N₀) :
    ∃ L d, ∃ T : ∀ u : Key j N₀, Script u L, Ready T d := by
  let b := Key.machine j N₀
  obtain ⟨l,h⟩ := a
  have t : b.Computes sc (fun u => knot (2*u.M).factorial) := Can.second.snd.snd
  obtain ⟨J,hJ,pJ,g⟩ := h (Key.info (j:=j) (N₀:=N₀)) Key.M Key.orderWord Key.factWord t
    Key.lo Key.rad Key.large Key.hi
  obtain ⟨q,gen,prop⟩ := g
  let T (u : Key j N₀) : Script u l := ⟨J u,pJ u,q u,(prop u).1,(prop u).2.1,(prop u).2.2⟩
  have v := Key.info.total.mul hJ
  have built : b.Computes configTy (fun u => (T u).code) := hJ.dry.pair (gen.code v v)
  have price : Small b.size (fun u => (T u).q.price) :=
    ((Key.smallVolume.mul (Small.const _ l)).mul hJ.small).mono fun u => (T u).price
  obtain ⟨i,x⟩ := hJ.small
  obtain ⟨k,y⟩ := price
  obtain ⟨r,z⟩ := built
  refine ⟨l,2*(i+k+r),T,fun u => (x u).trans (u.bound (by omega)),
    fun u => (y u).trans (u.bound (by omega)),?_⟩
  exact Can.mono z fun u => u.bound (by omega)
end
end Sharp.Cyclic.Pass

/-! # Charging and interpreting a Fourier chart on sufficiently many columns -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Ram (Grid rows)
open Sharp.Uniform
noncomputable section
variable {j N₀ d L n k P : ℕ}

theorem shape_eval (s : Shape) (v : ℕ → ℂ) (i : Fin s.N) :
    s.matrix.mulVec (fun t => v t) i = tensor s.r s.l v i := by
  unfold tensor idxApply
  rw [RAM.range_sum,← Fin.sum_univ_eq_sum_range]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Shape.kron_eq s.good]
  rfl

theorem columns_eval (s : Shape) (J : ℕ) (v : ℕ → ℂ) (i : Fin s.N) (t : Fin J) :
    columns s J (fun r => v r) (finProdFinEquiv (i,t)) =
      tensor s.r s.l (fun k => v (t+J*k)) i := by
  unfold Cyclic.columns
  rw [Equiv.symm_apply_apply]
  exact shape_eval s (fun k => v (t+J*k)) i

namespace Script
variable {u : Key j N₀} (x : Script u L)

theorem value (v : ℕ → ℂ) (i t : ℕ) (hi : i < u.N) (ht : t < x.J) :
    x.q.eval (fun r => v r) ⟨t+x.J*i,joint ht hi⟩ =
      tensor u.s.r u.s.l (fun k => v (t+x.J*k)) i := by
  change x.q.eval (fun r => v r)
      (finProdFinEquiv (⟨i,hi⟩,⟨t,ht⟩)) = _
  rw [x.result]
  exact columns_eval u.s x.J v ⟨i,hi⟩ ⟨t,ht⟩

theorem restored (P : ℕ) (X : Grid) :
    rows u.N P (separate x.J (rows (u.N*x.J) (P/x.J+1)
      (x.q.output (regroup x.J (rows u.N P X))))) = rows u.N P (transform u.s X) := by
  apply rows_ext
  intro i hi k hk
  have ht := Nat.mod_lt k x.pos
  have ix := joint ht hi
  have kx : k/x.J < P/x.J+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hk.le)
  rw [separate,sample_rows _ ix kx,Plan.output,dite_eq_left ix]
  rw [x.value (fun r => regroup x.J (rows u.N P X) r (k/x.J)) _ _ hi ht]
  unfold transform tensor idxApply
  refine Venue.S_congr ?_
  intro l hl
  simp only [regroup,Nat.add_mul_div_left _ _ x.pos,Nat.div_eq_of_lt ht,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.mod_add_div]
  rw [sample_rows _ (show l < u.N from hl) hk]
end Script

namespace Ready
variable {T : ∀ u : Key j N₀, Script u L} (r : Ready T d) (z : Task (4*d) j N₀)

include r
omit r in
theorem cap : z.u.N^d * z.u.N^d ≤ z.P := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_add,←pow_mul,show (d+d)*2 = 4*d by omega]
  exact z.fits
omit r in
theorem le : z.u.N^d ≤ z.P :=
  (Nat.le_mul_of_pos_right _ (pow_pos z.u.pos _)).trans (cap z)

theorem lanes : (T z.u).J ≤ z.P := (r.copies z.u).trans (le z)

theorem enough : (T z.u).q.price ≤ z.P / (T z.u).J + 1 :=
  ((Nat.le_div_iff_mul_le (T z.u).pos).mpr
    ((Nat.mul_le_mul (r.charge z.u) (r.copies z.u)).trans (cap z))).trans (Nat.le_succ _)

theorem area : (T z.u).J * (z.P/(T z.u).J+1+1) ≤ 3*(z.P+1) := by
  rw [Nat.mul_succ,Nat.mul_succ]
  have := r.lanes z
  have := Nat.mul_div_le z.P (T z.u).J
  omega

theorem board : z.u.N * (T z.u).J * (z.P/(T z.u).J+1+1) ≤ 3*z.W := by
  unfold Task.W
  rw [mul_assoc,mul_left_comm 3]
  exact Nat.mul_le_mul z.u.area (r.area z)

def trial : Trial (fun k _ => k < 1) where
  n := z.u.N*(T z.u).J
  l := z.u.N*(T z.u).J
  q := (T z.u).q
  P := z.P/(T z.u).J+1
  X := regroup (T z.u).J (rows z.u.N z.P z.X)
  paid := r.enough z
  can := by
    intro t ht
    have e := (T z.u).within t ht
    cases h : ((T z.u).q.box t).head with
    | walsh k =>
      rw [h] at e
      exact ⟨Nat.succ_pos _,Nat.lt_succ_of_le e⟩
    | _ => trivial

theorem invoice : (r.trial z).work ≤ (3*L+6)*z.W := by
  let q := T z.u
  let p := z.P/q.J+1
  have main : q.q.price*(p+1) ≤ 3*L*z.W := by
    apply (Nat.mul_le_mul_right _ q.price).trans
    rw [mul_assoc (z.u.volume*L)]
    apply (Nat.mul_le_mul_left _ (r.area z)).trans
    unfold Task.W
    exact le_of_eq (by ring)
  have g : 1 ≤ z.u.N*q.J := Nat.mul_pos z.u.pos q.pos
  have b : z.u.N*q.J*(p+1) ≤ 3*z.W := r.board z
  have e : p+1 ≤ 3*z.W := (Nat.le_mul_of_pos_left _ g).trans b
  change (q.q.price+z.u.N*q.J+1)*(p+1) ≤ _
  linarith only [main,b,e]
end Ready
end
end Sharp.Cyclic.Pass

/-! # Sufficiently many independent columns pay for generating and applying the chart -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy)

open Sharp.Uniform
noncomputable section
variable {j N₀ d L n k : ℕ} {cl : Paint}

theorem Ready.handles {T : ∀ u : Key j N₀, Script u L} (r : Ready T d) :
    Handles (4*d) j N₀ := by
  intro cl
  let I := Task (4*d) j N₀
  let W : I → ℕ := Task.W
  let b := Task.env (4*d) j N₀ cl
  let J (z : I) := (T z.u).J
  let U (z : I) := r.trial z
  let R (z : I) := z.P/J z+1
  let n (z : I) := z.u.N*J z
  let set (z : I) := (T z.u).code
  have generate : b.Moves W configTy set := by
    have k : b.Moves W keyTy (fun z => z.u.key) := Can.first
    exact k.then_do (((Can.reindex r.issue Task.u).ambient (Task.sizeWord cl).small).mono
      fun z => (Ready.le z).trans z.columns_le)
  let a := b.extend configTy set
  let e := FreeReads.extend b (t:=configTy) set
  have j : a.FreeWord J :=
    ⟨Can.second.fst,(Small.self _).mono fun z => (r.lanes z).trans z.columns_le⟩
  have p : a.FreeWord Task.P := (Task.countWord cl).transfer e
  have count : a.FreeWord R := (p.div j).add (.wc 1)
  have grid := (Task.dataNow cl).transfer e
  have width := (Task.sizeWord cl).transfer e
  have height : a.FreeWord n := width.mul j
  have move := (merge height j count grid).weaken (W':=W) ⟨3,fun z => by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (r.board z) (by decide)⟩
  have arg : a.Moves W (Uniform.inputTy cl) (fun z => (U z).input) :=
    count.toMoves.anyCost.pair (Can.second.snd.pair move)
  have charge : Dom W (fun z => (U z).work) := by
    refine ⟨3*L+6,fun z => ?_⟩
    rw [Nat.mul_succ]
    exact Nat.add_le_add (r.invoice z) (by omega)
  have room : Small W (fun z => (U z).work) :=
    ((Small.const _ (3*L+6)).mul (Small.self _)).mono fun z => r.invoice z
  have solve : a.Moves W (tableTy cl) (fun z => (U z).output) :=
    arg.then_do (((Can.reindex (Trial.run (Uniform.small 1 false cl)) U).ambient room).weaken charge)
  let y z := (U z).output
  let t := a.extend (tableTy cl) y
  let f := FreeReads.extend a (t:=tableTy cl) y
  have out := splitBack (width.transfer f) (j.transfer f) (p.transfer f)
    (newestMoves (t:=tableTy cl) a y)
  have done := generate.bind (solve.bind (out.mono fun z => z.space_le))
  exact done.congr fun z => (T z.u).restored z.P z.X

theorem funded (a : Chart j N₀) : ∃ d, Level d := by
  obtain ⟨L,d,T,r⟩ := prepare a
  exact ⟨4*d,j,N₀,r.handles⟩
end
end Sharp.Cyclic.Pass
