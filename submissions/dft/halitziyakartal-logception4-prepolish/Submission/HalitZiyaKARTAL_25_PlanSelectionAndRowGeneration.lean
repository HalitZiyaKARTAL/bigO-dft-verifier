prelude
import Submission.HalitZiyaKARTAL_23_RowInterpreterAndCopying




section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock.Instance.Copies



abbrev widthTy := p w (p w w)
variable [F : Venue] {ι : Type} {mode : Bool}

def headerAt (u : Nat) : widthTy.Cell := (u,Rate.lg u,heightIndex u)

omit F in
theorem ceilBits (n : Nat) :
    (n-1).log2 + (if 1<n then 1 else 0) = Rate.lg n := by
  unfold Rate.lg
  by_cases h : n ≤ 1
  · rw [ite_eq_right (Nat.not_lt.mpr h),ite_eq_left h,Nat.sub_eq_zero_of_le h]
    rfl
  rw [ite_eq_left (Nat.lt_of_not_ge h),ite_eq_right h]

omit F in
theorem ceilAtMost (n : Nat) : Rate.lg n ≤ n := by
  rw [← ceilBits]
  have := Nat.log2_le_self (n-1)
  split
  · omega
  · omega

variable {B W g : ι → Nat} {s : Ty} {x : ι → s.Cell}



theorem recoverHeader (read : Can mode B s w x g W) (sg : Small B g)
    (cost : ∀ i, g i ≤ W i) :
    Can mode B s widthTy x (fun i=>headerAt (g i).log2) W := by
  let u (i : ι) := (g i).log2
  let a (i : ι) := Rate.lg (u i)
  have hu : Can mode B s w x u W := read.log2C sg (Dom.of_le cost)
  have su : Small B u := sg.mono fun _ => Nat.log2_le_self _
  have sa : Small B a := su.mono fun _ => ceilAtMost _
  have hd : Can mode B s w x (fun i=>u i-1) W :=
    hu.wsub (.wc 1) (su.mono fun _ => Nat.sub_le _ _)
  have hlog := hd.log2C (su.mono fun _=>Nat.sub_le _ _) (Dom.of_le fun i =>
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.log2_le_self _) (cost i)))
  have ha : Can mode B s w x a W := by
    refine (hlog.wadd ((Can.wc 1).wlt hu) ?_).congr (fun _=>ceilBits _)
    exact sa.mono fun _=>Nat.le_of_eq (ceilBits _)
  have ht := ha.log2C sa (Dom.of_le fun i =>
    Nat.le_trans (ceilAtMost _) (Nat.le_trans (Nat.log2_le_self _) (cost i)))
  exact hu.pair (ha.pair (ht.wdiv (.wc 8) (sa.mono fun _ =>
    Nat.le_trans (Nat.div_le_self _ _) (Nat.log2_le_self _))))


theorem widthCode (job : ι → Job) :
    Can mode (fun i=>2^(job i).k) keyTy widthTy (fun i=>key (job i))
      (fun i=>headerAt (job i).g.log2) (fun i=>(job i).g) := by
  apply recoverHeader Can.second _ (fun _=>Nat.le_refl _)
  refine (Small.self _).mono fun i=> ?_
  change (job i).g ≤ 2^(job i).k
  have h := (job i).space
  have t := Nat.lt_two_pow_self (n:=(job i).k)
  omega

theorem dyadicHeader (job : Job) (j : Nat) (h : job.g = 2^j) :
    headerAt job.g.log2 = (headerAt j : widthTy.Cell) := by
  rw [h,Nat.log2_two_pow]

#print axioms recoverHeader
#print axioms widthCode
#print axioms dyadicHeader
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000




def bits (n : Nat) := n.log2 + (if 0<n then 1 else 0)
def count (top start fuel : Nat) := min fuel (bits ((top-1)/start)) + 1

theorem bitsStep (n : Nat) (pos : 0<n) : bits n = bits (n/2)+1 := by
  by_cases h : 2≤n
  · unfold bits
    rw [Nat.log2_def n,ite_eq_left h,ite_eq_left pos,ite_eq_left (Nat.div_pos h (by decide))]
  · rw [show n = 1 by omega]
    rfl

theorem countWindows (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (start : Nat) (ha : 4096*b ≤ start) (fuel : Nat) :
    (windows b top hp ht start ha fuel).length = count top start fuel := by
  induction fuel generalizing start with
  | zero => simp [windows,count]
  | succ n ih =>
    rw [windows]
    split
    · next h =>
      rw [count,Nat.div_eq_of_lt (by omega : top-1<start)]
      simp [bits]
    · next h =>
      have pos : 0 < (top-1)/start := Nat.div_pos (by omega) (by omega)
      rw [List.length_cons,ih,count,count,←Nat.div_div_eq_div_mul,bitsStep _ pos]
      omega

theorem entryWindows (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (start : Nat) (ha : 4096*b ≤ start) (fuel j : Nat)
    (hj : j < (windows b top hp ht start ha fuel).length) :
    let q := (windows b top hp ht start ha fuel)[j]
    q.b = b ∧ q.D = min top (start*2^j) := by
  induction fuel generalizing start j with
  | zero =>
    have h : j=0 := by simpa [windows] using hj
    subst j
    simp [windows]
  | succ n ih =>
    by_cases h : top ≤ start
    · have hj0 : j=0 := by simpa [windows,h] using hj
      subst j
      simp [windows,h,Nat.min_eq_left h]
    · simp only [windows,ite_eq_right h] at hj ⊢
      cases j with
      | zero => simp [Nat.min_eq_right (Nat.le_of_not_ge h)]
      | succ j =>
        rw [List.getElem_cons_succ,Nat.pow_succ',←Nat.mul_assoc]
        exact ih _ _ _ _

def cap (m i : Nat) := 2^(8*m)/2^(7*i)
def top (m b i : Nat) := 2^(2*b)*2^(16*m) + 2^(2*b)*(2^(56*m)*cap m i)
def start (m b i : Nat) := 8*(2^b*2^(32*m-3*i))
def amount (m b i : Nat) := count (top m b i) (start m b i) (Meter.lastIndex m b)
def limit (m b i j : Nat) := min (top m b i) (start m b i*2^j)

theorem cap_value (m : Nat) (low : Nat → Bool) :
    cap m (lastLow low m) = capacity low m := by
  rw [cap,←lastPrice low m,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem top_value (m b : Nat) (low : Nat → Bool) :
    top m b (lastLow low m) = ceilingD m b low := by
  rw [top,cap_value]
  rfl

theorem amount_value (m b : Nat) (low : Nat → Bool) (hm : 10≤m) (hb : 0<b) :
    amount m b (lastLow low m) = (Forest.plans m b low hm hb).length := by
  rw [amount,top_value,Forest.plans,countWindows]
  rfl

theorem limit_value (m b : Nat) (low : Nat → Bool) (hm : 10≤m) (hb : 0<b)
    (j : Nat) (hj : j<(Forest.plans m b low hm hb).length) :
    let q := (Forest.plans m b low hm hb)[j]
    q.b = b ∧ q.D = limit m b (lastLow low m) j := by
  rw [limit,top_value]
  exact entryWindows b _ hb (enough m b low hm).1 _ (enough m b low hm).2 _ j hj

#print axioms amount_value
#print axioms limit_value
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u z : ι → Nat}



structure Axis (c : Bench mode ι) (u : ι → Nat) : Prop where
  exponent : c.PolyWord u
  b : c.PolyWord fun t => Rate.lg (u t)
  m : c.PolyWord fun t => heightIndex (u t)
  fit : ∀ t, 2^u t ≤ c.size t

theorem axisCode (hg : c.PolyWord z) :
    (∀ t, z t ≤ c.size t) → (∀ t, 0<z t) → Axis c (fun t=>(z t).log2) := by
  intro bd pos
  have a := hg.logarithm hg.small
  have d := a.sub (.wc 1)
  have b := ((d.logarithm d.small).add ((WordIn.wc 1).cmp a)).congr (fun _=>ceilBits _)
  exact ⟨a,b,(b.logarithm b.small).div (.wc 8),
    fun t=>Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (pos t))) (bd t)⟩

namespace Axis
variable (a : Axis c u)
include a

theorem scan (n : ι → Nat) :
    Axis (c.scan n) (fun d=>u d.i) :=
  ⟨a.exponent.transfer (.scan c n),a.b.transfer (.scan c n),a.m.transfer (.scan c n),
    fun d=>a.fit d.i⟩

theorem power (hz : c.PolyWord z) (hz' : ∀ t, z t ≤ 10000*(u t+1)) :
    c.PolyWord (fun t=>2^z t) := by
  apply hz.pow2
  refine ((((Small.self c.size).mono a.fit).mul (Small.const c.size 2)).pow 10000).mono ?_
  intro t
  generalize 10000 = degree at *
  rw [←Nat.pow_succ,←Nat.pow_mul,Nat.mul_comm (u t+1)]
  exact Nat.pow_le_pow_right (by decide) (hz' t)


omit F a in
theorem sizeM (v : Nat) : heightIndex v ≤ v :=
  Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.log2_le_self _) (ceilAtMost v))

theorem height : c.PolyWord (fun t=>Meter.height (u t) (heightIndex (u t)) (Rate.lg (u t))) :=
  a.exponent.sub ((((WordIn.wc 2).mul a.b).add ((WordIn.wc 64).mul a.m)).add (a.b.mul (.wc 10000)))

theorem homes : c.PolyWord (fun t=>Meter.homes (u t) (heightIndex (u t)) (Rate.lg (u t))) :=
  a.power a.height fun t => by unfold Meter.height; omega

theorem r : c.PolyWord (fun t=>Meter.r (Rate.lg (u t)) 10000) :=
  a.power (a.b.mul (.wc 10000)) fun t => by have := ceilAtMost (u t); omega

theorem firstBits : c.PolyWord (fun t=>2^Rate.lg (u t)) :=
  a.power a.b fun t => by have := ceilAtMost (u t); omega

theorem pages : c.PolyWord (fun t=>2^(2*Rate.lg (u t))) :=
  a.power ((WordIn.wc 2).mul a.b) fun t => by have := ceilAtMost (u t); omega

theorem guard : c.PolyWord (fun t=>2^(56*heightIndex (u t))) :=
  a.power ((WordIn.wc 56).mul a.m) fun t => by have := sizeM (u t); omega

theorem leaves : c.PolyWord (fun t=>2^(8*heightIndex (u t))) :=
  a.power ((WordIn.wc 8).mul a.m) fun t => by have := sizeM (u t); omega

theorem last : c.PolyWord (fun t=>Meter.lastIndex (heightIndex (u t)) (Rate.lg (u t))) :=
  (((WordIn.wc 2).mul a.b).add ((WordIn.wc 64).mul a.m)).add (.wc 1)

end Axis
#print axioms axisCode
#print axioms Axis.power
#print axioms Axis.homes
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

structure Band (c : Bench mode ι) (u i : ι → Nat) : Prop extends Axis c u where
  index : c.PolyWord i
  bound : ∀ t, i t ≤ heightIndex (u t)

namespace Band
variable (a : Band c u i)
include a

theorem scan (n : ι → Nat) :
    Band (c.scan n) (fun d=>u d.i) (fun d=>i d.i) :=
  ⟨a.toAxis.scan n,a.index.transfer (.scan c n),fun d=>a.bound d.i⟩

theorem capacity : c.PolyWord (fun t=>cap (heightIndex (u t)) (i t)) :=
  a.leaves.div (a.power ((WordIn.wc 7).mul a.index) fun t => by
    have := a.bound t; have := Axis.sizeM (u t); omega)

theorem ceiling : c.PolyWord (fun t=>top (heightIndex (u t)) (Rate.lg (u t)) (i t)) :=
  (a.pages.mul (a.power ((WordIn.wc 16).mul a.m) fun t => by
    have := Axis.sizeM (u t); omega)).add (a.pages.mul (a.guard.mul a.capacity))

theorem first : c.PolyWord (fun t=>start (heightIndex (u t)) (Rate.lg (u t)) (i t)) :=
  (WordIn.wc 8).mul (a.firstBits.mul (a.power
    (((WordIn.wc 32).mul a.m).sub ((WordIn.wc 3).mul a.index)) fun t => by
      have := Axis.sizeM (u t); omega))

theorem length : c.PolyWord (fun t=>amount (heightIndex (u t)) (Rate.lg (u t)) (i t)) := by
  have ratio := (a.ceiling.sub (.wc 1)).div a.first
  have log := (ratio.logarithm ratio.small).add ((WordIn.wc 0).cmp ratio)
  exact (a.last.minimum log).add (.wc 1)

theorem heightCut (hj : c.PolyWord j) (bd : ∀ t, j t<amount (heightIndex (u t)) (Rate.lg (u t)) (i t)) :
    c.PolyWord (fun t=>2^(j t)) := by
  apply a.power hj
  intro t
  have h := bd t
  unfold amount count Meter.lastIndex at h
  have := Axis.sizeM (u t)
  have := ceilAtMost (u t)
  omega

theorem depth (hj : c.PolyWord j) (bd : ∀ t, j t<amount (heightIndex (u t)) (Rate.lg (u t)) (i t)) :
    c.PolyWord (fun t=>limit (heightIndex (u t)) (Rate.lg (u t)) (i t) (j t)) :=
  a.ceiling.minimum (a.first.mul (a.heightCut hj bd))

theorem density (hj : c.PolyWord j) (bd : ∀ t, j t<amount (heightIndex (u t)) (Rate.lg (u t)) (i t)) :
    c.PolyWord (fun t=>Series.density (j t)) := by
  have v := (hj.sub (.wc 1)).pow2 ((a.heightCut hj bd).small.mono fun t =>
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have x := v.mul v
  have y := x.mul (x.mul x)
  have z := (WordIn.wc (96^2)).mul y
  have zz : c.PolyWord (fun t=>96^2*(2^(j t-1))^6) :=
    z.congr fun _=>by simp only [show 6=2+(2+2) by decide,Nat.pow_add,Nat.pow_two]
  refine ⟨(PolyCan.branch hj.dry (Can.wc 1) zz.dry).congr ?_,
    ((Small.const c.size 1).add zz.small).mono ?_⟩
  · intro t; cases j t <;> rfl
  · intro t; cases j t <;> simp [Series.density]

end Band
#print axioms Band.length
#print axioms Band.depth
#print axioms Band.density
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

abbrev itemTy := p w (p w (p w (p w (p w w))))
abbrev bandTy := p (p w (p w (p w (p w w)))) (.a itemTy)
abbrev catalogTy := Ty.a bandTy


def item (b D q j : Nat) : itemTy.Cell :=
  (b,D,(256*D-1)/(64*b)+1,(D-1)/(64*b)+1,Series.density j,Meter.window q (Series.density j))

def band (m b q i : Nat) : bandTy.Cell :=
  let horizon := 256*top m b i
  let extra := ((horizon-1)/(64*b)+1)*(64*b)-horizon
  ((cap m i,start m b i,top m b i,horizon,extra),
    Tape.tab (amount m b i) fun j=>item b (limit m b i j) q j)

def catalog (v : Nat) : catalogTy.Cell :=
  let m := heightIndex v
  let b := Rate.lg v
  Tape.tab (m+1) (band m b (Meter.homes v m b))

theorem Band.makeItem (a : Band c u i) (hj : c.PolyWord j)
    (bd : ∀ t, j t<amount (heightIndex (u t)) (Rate.lg (u t)) (i t)) :
    c.Computes itemTy (fun t=>item (Rate.lg (u t))
      (limit (heightIndex (u t)) (Rate.lg (u t)) (i t) (j t))
      (Meter.homes (u t) (heightIndex (u t)) (Rate.lg (u t))) (j t)) := by
  have d := a.depth hj bd
  have blocks := (((((WordIn.wc 256).mul d).sub (.wc 1)).div
    ((WordIn.wc 64).mul a.b)).add (.wc 1))
  have cut := ((d.sub (.wc 1)).div ((WordIn.wc 64).mul a.b)).add (.wc 1)
  have rate := a.density hj bd
  have window := Pro8.SpinBlock.sqrt (a.homes.div rate)
  exact a.b.dry.pair (d.dry.pair (blocks.dry.pair (cut.dry.pair (rate.dry.pair window.dry))))

theorem Band.makeBand (a : Band c u i) :
    c.Computes bandTy (fun t=>band (heightIndex (u t)) (Rate.lg (u t))
      (Meter.homes (u t) (heightIndex (u t)) (Rate.lg (u t))) (i t)) := by
  have h := (WordIn.wc 256).mul a.ceiling
  have z := (WordIn.wc 64).mul a.b
  have e := ((((h.sub (.wc 1)).div z).add (.wc 1)).mul z).sub h
  refine Can.pair (a.capacity.dry.pair (a.first.dry.pair
    (a.ceiling.dry.pair (h.dry.pair e.dry)))) ?_
  apply Bench.tab a.length
  exact (a.scan _).makeItem (Bench.scanIndex a.length) (fun d=>d.hj)

theorem Axis.makeCatalog (a : Axis c u) :
    c.Computes catalogTy (fun t=>catalog (u t)) := by
  have n := a.m.add (.wc 1)
  apply Bench.tab n
  exact Band.makeBand ⟨a.scan _,Bench.scanIndex n,fun d=>Nat.le_of_lt_succ d.hj⟩

#print axioms Axis.makeCatalog

variable (v : Nat) (large : 2^80 ≤ Rate.lg v) (low : Nat → Bool)
local notation "M" => heightIndex v
local notation "B" => Rate.lg v
local notation "Q" => Meter.homes v (M) (B)
local notation "I" => lastLow low (M)
local notation "R" => Tape.look (catalog v) (I) (Ty.pad bandTy)
local notation "P" => Instance.Copies.plans v large low

theorem catalogBand : R = band (M) (B) (Q) (I) := by
  unfold catalog
  rw [Tape.look_tab,ite_eq_left (Nat.lt_succ_of_le (Forest.height _ _))]

theorem catalogMetadata :
    (R).1 = (capacity low (M),firstD (M) (B) low,ceilingD (M) (B) low,
      Wiring.horizon (M) (B) low,Wiring.extra (M) (B) low) := by
  rw [catalogBand]
  dsimp only [band]
  rw [cap_value,top_value]
  rfl

theorem catalogLength : (R).2.len = (P).length := by
  rw [catalogBand]
  exact amount_value _ _ _ _ _



theorem catalogPlan (k : Nat) (hk : k<(P).length) :
    let q := (P)[k]
    (R).2.look k itemTy.pad =
      (q.b,q.D,q.B,q.threshold,Series.density k,Meter.window (Q) (Series.density k)) := by
  have h : k<amount (M) (B) (I) := by
    rw [amount_value _ _ _ (dimensions v large).2.1 (dimensions v large).1]
    exact hk
  obtain ⟨b,d⟩ := limit_value (M) (B) low (dimensions v large).2.1 (dimensions v large).1 k hk
  rw [catalogBand]
  dsimp only [band]
  rw [Tape.look_tab,ite_eq_left h]
  change item _ _ _ _ = item (P)[k].b (P)[k].D (Q) k
  unfold Instance.Copies.plans
  rw [b,d]

#print axioms catalogMetadata
#print axioms catalogLength
#print axioms catalogPlan
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

abbrev groupTy := p w (p w (p w w))
abbrev geometryTy := p widthTy (p groupTy (p groupTy (p groupTy (.a (p w w)))))



def layer (v i : Nat) : (p w w).Cell :=
  let m := heightIndex v
  let b := Rate.lg v
  (Meter.width (Meter.g v) (Meter.r b 10000) i,
    Meter.homes v m b * (Meter.size m b / 256^i))

def geometry (v : Nat) : geometryTy.Cell :=
  let m := heightIndex v
  let b := Rate.lg v
  (headerAt v,(Meter.g v,Meter.r b 10000,Meter.height v m b,Meter.homes v m b),
    (2^(2*b),2^(56*m),2^(8*m),Meter.size m b),
    (Meter.field m b,Meter.lastIndex m b,2^b,2^(32*m)),
    Tape.tab (m+1) (layer v))

namespace Axis
variable (a : Axis c u)
include a

theorem scale : c.PolyWord (fun t=>2^(32*heightIndex (u t))) :=
  a.power ((WordIn.wc 32).mul a.m) fun t=>by have := sizeM (u t); omega

theorem size : c.PolyWord (fun t=>Meter.size (heightIndex (u t)) (Rate.lg (u t))) := by
  have h := a.firstBits.mul a.scale
  exact (h.mul h).congr fun t=>by rw [Meter.size,Nat.pow_two]

theorem field : c.PolyWord (fun t=>Meter.field (heightIndex (u t)) (Rate.lg (u t))) :=
  (WordIn.wc 14).add ((WordIn.wc 6).mul
    (((WordIn.wc 2).mul a.b).add ((WordIn.wc 64).mul a.m)))

theorem g : c.PolyWord (fun t=>Meter.g (u t)) :=
  a.exponent.pow2 ((Small.self _).mono a.fit)

theorem atLayer (h : c.PolyWord i) (fit : ∀ t, i t≤heightIndex (u t)) :
    c.Computes (p w w) (fun t=>layer (u t) (i t)) := by
  have rep : c.PolyWord (fun t=>256^i t) := by
    refine (a.power ((WordIn.wc 8).mul h) ?_).congr ?_
    · intro t; have := fit t; have := sizeM (u t); omega
    · intro t; rw [Nat.pow_mul]
  exact (a.g.div (((WordIn.wc 2).mul a.r).mul rep)).dry.pair (a.homes.mul (a.size.div rep)).dry

theorem layers : c.Computes (.a (p w w)) (fun t=>
    Tape.tab (heightIndex (u t)+1) (layer (u t))) := by
  have n := a.m.add (.wc 1)
  apply Bench.tab n
  exact (a.scan _).atLayer (Bench.scanIndex n) (fun d=>Nat.le_of_lt_succ d.hj)

theorem makeGeometry : c.Computes geometryTy (fun t=>geometry (u t)) :=
  (a.exponent.dry.pair (a.b.dry.pair a.m.dry)).pair
    ((a.g.dry.pair (a.r.dry.pair (a.height.dry.pair a.homes.dry))).pair
      ((a.pages.dry.pair (a.guard.dry.pair (a.leaves.dry.pair a.size.dry))).pair
        ((a.field.dry.pair (a.last.dry.pair (a.firstBits.dry.pair a.scale.dry))).pair a.layers)))

end Axis
#print axioms Axis.makeGeometry
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open Planner
variable [F : Venue] {ι : Type} {mode : Bool}

abbrev planTy := p geometryTy catalogTy

def planData (v : Nat) : planTy.Cell := (geometry v,catalog v)



theorem planPoly {c : Bench mode ι} {u : ι → Nat} (a : Axis c u) :
    c.Computes planTy (fun t=>planData (u t)) :=
  a.makeGeometry.pair a.makeCatalog

theorem compileAtWidth {t : Ty} (job : ι → Job) (out : Nat → t.Cell)
    (program : ∀ {c : Bench mode ι} {u : ι → Nat}, Axis c u →
      c.Computes t (fun i=>out (u i))) :
    Can mode (fun i=>2^(job i).k) keyTy t (fun i=>key (job i))
      (fun i=>out (job i).g.log2) (fun i=>2^(job i).g) := by
  let h : Bench mode ι := ⟨fun i=>(job i).g,keyTy,fun i=>key (job i)⟩
  have g : h.PolyWord (fun i=>(job i).g) := ⟨Can.second,Small.self _⟩
  have pos (i : ι) : 0 < (job i).g := by
    obtain ⟨j,e⟩ := (job i).dyadic
    rw [e]
    exact Nat.two_pow_pos _
  have p := program (axisCode g (fun i=>Nat.le_refl _) pos)
  refine (Pro8.SpinBlock.linear p).ambient ((Small.self _).mono fun i=>?_ )
  apply Nat.pow_le_pow_right (by decide)
  change (job i).g ≤ (job i).k
  have := (job i).space
  omega




theorem planCode (job : ι → Job) :
    Can mode (fun i=>2^(job i).k) keyTy planTy (fun i=>key (job i))
      (fun i=>planData (job i).g.log2) (fun i=>2^(job i).g) :=
  compileAtWidth job planData planPoly

#print axioms planPoly
#print axioms compileAtWidth
#print axioms planCode
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

open EntryClock.Instance.Copies.Serial


def flag (n k : Nat) := decide ((n / 3^k)%3 ≠ 1)
def lowAt (m n t : Nat) := if t=0 ∨ m<t then false else flag n (t-1)

theorem flagLower (n m k q : Nat) (h : k<m) :
    flag (n+3^m*q) k = flag n k := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flag
  rw [Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_mul_mod_self_left]

theorem lowNext (m n q : Nat) (hn : n<3^m) (hq : q<3) :
    lowAt (m+1) (n+3^m*q) = markAt (m+1) (decide (q≠1)) (lowAt m n) := by
  funext k
  by_cases eq : k=m+1
  · subst k
    simp only [lowAt,markAt,flag,ite_true,Nat.succ_ne_zero,
      Nat.lt_irrefl,or_self,ite_false,Nat.add_sub_cancel,
      Nat.add_mul_div_left n q (show 0<3^m from Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hn,Nat.zero_add,Nat.mod_eq_of_lt hq]
  rw [markAt,ite_eq_right eq]
  by_cases h : k=0 ∨ m<k
  · have h' : k=0 ∨ m+1<k := by omega
    rw [lowAt,lowAt,ite_eq_left h,ite_eq_left h']
  have h' : ¬(k=0 ∨ m+1<k) := by omega
  rw [lowAt,lowAt,ite_eq_right h,ite_eq_right h',flagLower _ _ _ _ (by omega)]

theorem wordsAt (m n : Nat) (hn : n<(words m).length) :
    (words m)[n] = lowAt m n := by
  induction m generalizing n with
  | zero =>
    have e : n=0 := by simpa [words] using hn
    subst n
    funext t
    have h : t=0 ∨ 0<t := by omega
    rw [lowAt,ite_eq_left h]
    rfl
  | succ m ih =>
    have h : n<3^m*3 := by simpa [wordCount,Nat.pow_succ] using hn
    have split : ∃ r q, r<3^m ∧ q<3 ∧ n=r+3^m*q :=
      ⟨n%3^m,n/3^m,Nat.mod_lt _ (Nat.pow_pos (by decide)),
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by rw [Nat.mul_comm 3];exact h),
        (Nat.mod_add_div _ _).symm⟩
    obtain ⟨r,q,hr,hq,rfl⟩ := split
    rw [lowNext m r q hr hq]
    simp only [words] at hn ⊢
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with e|e|e <;> subst q
    · rw [List.getElem_append_left (by simp [wordCount];omega),
        List.getElem_append_left (by simp [wordCount,hr]),List.getElem_map,ih]
      simp
    · rw [List.getElem_append_left (by simp [wordCount];omega),
        List.getElem_append_right (by simp [wordCount]),List.getElem_map,ih]
      simp [wordCount]
    · rw [List.getElem_append_right (by simp [wordCount];omega),List.getElem_map,ih]
      simp only [List.length_append,List.length_map,wordCount,show 3^m*2=3^m+3^m by omega,
        Nat.add_sub_cancel]
      rfl

#print axioms lowNext
#print axioms wordsAt
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

namespace Axis
variable (a : Axis c u)
include a

theorem climb {t : Ty} (n : ι → Nat) (y : ι → Nat → t.Cell) :
    Axis (c.climbs n t y) (fun d=>u d.i) :=
  ⟨a.exponent.transfer (.climbs c n y),a.b.transfer (.climbs c n y),
    a.m.transfer (.climbs c n y),fun d=>a.fit d.i⟩

theorem ternary (h : c.PolyWord i) (bd : ∀ t, i t≤heightIndex (u t)) :
    c.PolyWord (fun t=>3^i t) := by
  have sm : Small c.size (fun t=>3^i t) := by
    refine (a.leaves.small).mono fun t=>?_
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 3≤2^8) _)
      (Nat.pow_le_pow_right (by decide) (bd t))
  refine ⟨Bench.loop (t:=w) h (fun _ k=>3^k) (Can.wc 1) ?_,sm⟩
  refine (Can.wmul (Can.snd Can.second) (Can.wc 3) ?_).congr (fun d=>(Nat.pow_succ _ _).symm)
  refine (sm.reindex (During.i (n:=i))).mono fun d=>?_
  change 3^d.j*3 ≤ 3^i d.i
  rw [←Nat.pow_succ]
  exact Nat.pow_le_pow_right (show (0 : Nat)<3 by decide) d.hj

theorem digit (h : c.PolyWord i) (k : c.PolyWord j)
    (bd : ∀ t, j t≤heightIndex (u t)) :
    c.PolyWord (fun t=>(flag (i t) (j t)).toNat) := by
  have z := (h.div (a.ternary k bd)).residue (.wc 3)
  refine ((z.cmp (.wc 1)).add ((WordIn.wc 1).cmp z)).congr fun t=>?_
  unfold flag
  generalize i t / 3^j t % 3 = n
  rcases (show n<1 ∨ n=1 ∨ 1<n by omega) with h|h|h
  · rw [ite_eq_left h,ite_eq_right (by omega),decide_eq_true (by omega)]
    rfl
  · subst n
    rfl
  · rw [ite_eq_right (by omega),ite_eq_left h,decide_eq_true (by omega)]
    rfl

theorem mask (h : c.PolyWord i) :
    c.Computes (.a w) (fun t=>Tape.tab (heightIndex (u t))
      (fun k=>(flag (i t) k).toNat)) := by
  apply Bench.tab a.m
  exact ((a.scan _).digit (h.transfer (.scan c _)) (Bench.scanIndex a.m)
    (fun d=>Nat.le_of_lt d.hj)).dry

theorem latest (h : c.PolyWord i) :
    c.PolyWord (fun t=>lastLow (lowAt (heightIndex (u t)) (i t)) (heightIndex (u t))) := by
  let state (t : ι) (k : Nat) := lastLow (lowAt (heightIndex (u t)) (i t)) k
  refine ⟨Bench.loop (t:=w) a.m state (Can.wc 0) ?_,
    a.m.small.mono (fun t=>Forest.height _ _)⟩
  have digits := (a.climb (t:=w) _ state).digit
    (h.transfer (FreeReads.climbs (t:=w) c _ state)) (Bench.climbIndex (t:=w) a.m state)
    (fun d=>Nat.le_of_lt d.hj)
  have next := (Bench.climbIndex (t:=w) a.m state).add (.wc 1)
  have before := Bench.PolyMoves.token (t:=w) c (fun t=>heightIndex (u t)) c.size state
  refine (PolyCan.branch digits.dry before next.dry).congr ?_
  intro d
  have bd : ¬ (d.j+1=0 ∨ heightIndex (u d.i)<d.j+1) := by have := d.hj; omega
  change (if (flag (i d.i) d.j).toNat=0 then state d.i d.j else d.j+1) =
    lastLow (lowAt (heightIndex (u d.i)) (i d.i)) (d.j+1)
  rw [lastLow,lowAt,ite_eq_right bd,Nat.add_sub_cancel]
  cases flag (i d.i) d.j <;> rfl

#print axioms ternary
#print axioms mask
#print axioms latest
end Axis
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

open EntryClock.Instance.Copies.Serial
variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

abbrev visitTy := p w (.a w)
abbrev scheduleTy := Ty.a visitTy

def encodeLow (m : Nat) (low : Nat → Bool) : visitTy.Cell :=
  (lastLow low m,Tape.tab m (fun k=>(low (k+1)).toNat))



def schedule (m : Nat) : scheduleTy.Cell :=
  Tape.tab (3^m) (fun n=>encodeLow m (lowAt m n))

theorem scheduleLength (m : Nat) : (schedule m).len = (words m).length :=
  (wordCount m).symm

theorem scheduleAt (m n : Nat) (h : n<(words m).length) :
    (schedule m).look n visitTy.pad = encodeLow m (words m)[n] := by
  have h' := h
  rw [wordCount] at h'
  rw [schedule,Tape.look_tab,ite_eq_left h',wordsAt m n h]

theorem encodeAt (m n : Nat) :
    encodeLow m (lowAt m n) =
      (lastLow (lowAt m n) m,Tape.tab m (fun k=>(flag n k).toNat)) := by
  unfold encodeLow Tape.tab
  congr 2
  funext k
  have e : ¬ (k.val+1=0 ∨ m<k.val+1) := by have := k.isLt;omega
  dsimp only
  rw [lowAt,ite_eq_right e,Nat.add_sub_cancel]

theorem Axis.makeSchedule (a : Axis c u) :
    c.Computes scheduleTy (fun t=>schedule (heightIndex (u t))) := by
  have count := a.ternary a.m (fun _=>Nat.le_refl _)
  apply Bench.tab count
  have axis := a.scan (fun t=>3^heightIndex (u t))
  have n := Bench.scanIndex count
  exact ((axis.latest n).dry.pair (axis.mask n)).congr fun _=>(encodeAt _ _).symm

#print axioms scheduleAt
#print axioms Axis.makeSchedule
end HalitZiyaKARTALNative71.Planner

namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open Planner EntryClock.Instance.Copies
variable [F : Venue] {ι : Type} {mode : Bool}

abbrev itineraryTy := p planTy scheduleTy
def itinerary (v : Nat) : itineraryTy.Cell :=
  (planData v,schedule (heightIndex v))

theorem itineraryCode (job : ι → Job) :
    Can mode (fun i=>2^(job i).k) keyTy itineraryTy (fun i=>key (job i))
      (fun i=>itinerary (job i).g.log2) (fun i=>2^(job i).g) :=
  compileAtWidth job itinerary fun h=>(planPoly h).pair h.makeSchedule

#print axioms itineraryCode
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

open EntryClock.Instance.Copies.Serial EntryClock.EarlyWalsh

variable {X Y : Type} {q : Nat}

theorem sizeFlat (xs : List X) (f : X → List Y) (len : ∀ x, (f x).length=q) :
    (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem readFlatBy (xs : List X) (f : X → List Y) (len : ∀ x, (f x).length=q)
    (n r j : Nat) (hn : n<xs.length) (hr : r<q)
    (hj : j<(xs.flatMap f).length) (e : j=n*q+r) :
    (xs.flatMap f)[j] = (f xs[n])[r]'(by rw [len];exact hr) := by
  induction xs generalizing n j with
  | nil => simp at hn
  | cons x xs ih =>
    rw [List.flatMap_cons] at hj
    simp only [List.flatMap_cons]
    cases n with
    | zero =>
      have eq : j=r := by simpa using e
      clear e
      subst j
      rw [List.getElem_append_left (by rw [len]; exact hr)]
      rfl
    | succ n =>
      rw [Nat.succ_mul] at e
      rw [List.getElem_append_right (by rw [len]; omega),List.getElem_cons_succ]
      apply ih _ _ (by simpa using hn)
      rw [len]
      omega

theorem readFlat (xs : List X) (f : X → List Y) (len : ∀ x, (f x).length=q)
    (pos : 0<q) (j : Nat) (hj : j<(xs.flatMap f).length) :
    have hn : j/q < xs.length := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [←sizeFlat xs f len];exact hj)
    (xs.flatMap f)[j] = (f xs[j/q])[j%q]'(by rw [len];exact Nat.mod_lt _ pos) := by
  intro hn
  apply readFlatBy xs f len _ _ j hn (Nat.mod_lt _ pos) hj
  rw [Nat.mul_comm,Nat.div_add_mod]

def chronological (m n t : Nat) := lowAt m n (m+1-t)

theorem chronologicalNext (m n : Nat) :
    chronological (m+1) n = markAt (m+1) (flag n 0) (chronological m (n/3)) := by
  funext k
  by_cases h : k=m+1
  · subst k
    rw [markAt,ite_eq_left rfl,chronological,show m+1+1-(m+1)=1 by omega,
      lowAt,ite_eq_right (by omega)]
  rw [markAt,ite_eq_right h]
  by_cases b : k=0 ∨ m<k
  · unfold chronological lowAt
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  have p : ¬ (m+1+1-k=0 ∨ m+1<m+1+1-k) := by omega
  have r : ¬ (m+1-k=0 ∨ m<m+1-k) := by omega
  unfold chronological lowAt
  rw [ite_eq_right p,ite_eq_right r,flag,flag,Nat.div_div_eq_div_mul,
    show m+1+1-k-1=m+1-k-1+1 by omega,Nat.pow_succ']


def step (m : Nat) (l : Low) := [markAt m true l,markAt m false l,markAt m true l]
theorem stepPick (m n : Nat) (l : Low) (h : n%3 < (step m l).length) :
    (step m l)[n%3] = markAt m (flag n 0) l := by
  unfold flag
  simp only [Nat.pow_zero,Nat.div_one]
  have eq : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  generalize n%3 = k at *
  rcases eq with e|e|e <;> subst k <;> rfl

theorem liveStep (go : Nat → Low → Bool → X) (m : Nat) :
    live (spine go (m+1)) = (live (spine go m)).flatMap (step (m+1)) := by
  rw [spine]
  exact expandLive _ _ _ (fun _=>rfl)

theorem spineRead (go : Nat → Low → Bool → X) (m n : Nat)
    (h : n<(live (spine go m)).length) :
    (live (spine go m))[n] = chronological m n := by
  induction m generalizing n with
  | zero =>
    have hi : n < 3 := h
    have z : chronological 0 n = fun _=>false := by
      funext k
      unfold chronological lowAt
      rw [ite_eq_left (by omega)]
    rw [z]
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with e|e|e <;> subst n <;> rfl
  | succ m ih =>
    simp only [liveStep go m] at h ⊢
    rw [readFlat _ _ (q:=3) (fun _=>rfl) (by decide),stepPick,ih,chronologicalNext]

def order (m : Nat) : List Low :=
  (live (spine (fun _ _ _=>()) m)).flatMap (fun l=>List.replicate 27 l)

theorem orderSize (m : Nat) : (order m).length = 81*3^m := by
  rw [order,sizeFlat _ _ (q:=27) (fun _=>List.length_replicate),
    (spineLive _ m).length_eq,copiesCount,wordCount]
  omega

theorem orderRead (m j : Nat) (h : j<(order m).length) :
    (order m)[j] = chronological m (j/27) := by
  unfold order at h ⊢
  rw [readFlat _ _ (q:=27) (fun _=>List.length_replicate) (by decide),
    List.getElem_replicate,spineRead]

#print axioms readFlat
#print axioms chronologicalNext
#print axioms spineRead
#print axioms orderRead
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i j : ι → Nat}

omit F in
theorem reverseAt (m n k : Nat) (h : k<m) :
    chronological m n (k+1) = flag n (m-(k+1)) := by
  rw [chronological,lowAt,ite_eq_right (by omega),show m+1-(k+1)-1=m-(k+1) by omega]

theorem Axis.reverseDigit (a : Axis c u) (h : c.PolyWord i) (k : c.PolyWord j)
    (bd : ∀ t, j t<heightIndex (u t)) :
    c.PolyWord (fun t=>(chronological (heightIndex (u t)) (i t) (j t+1)).toNat) := by
  exact (a.digit h (a.m.sub (k.add (.wc 1))) (fun _=>Nat.sub_le _ _)).congr
    fun t=>by rw [reverseAt _ _ _ (bd t)]

theorem Axis.reverseMask (a : Axis c u) (h : c.PolyWord i) :
    c.Computes (.a w) (fun t=>Tape.tab (heightIndex (u t))
      (fun k=>(chronological (heightIndex (u t)) (i t) (k+1)).toNat)) := by
  apply Bench.tab a.m
  exact ((a.scan _).reverseDigit (h.transfer (.scan c _)) (Bench.scanIndex a.m)
    (fun d=>d.hj)).dry

theorem Axis.reverseLast (a : Axis c u) (h : c.PolyWord i) :
    c.PolyWord (fun t=>lastLow (chronological (heightIndex (u t)) (i t)) (heightIndex (u t))) := by
  let state (t : ι) (k : Nat) := lastLow (chronological (heightIndex (u t)) (i t)) k
  refine ⟨Bench.loop (t:=w) a.m state (Can.wc 0) ?_,
    a.m.small.mono (fun _=>Forest.height _ _)⟩
  have digits := (a.climb (t:=w) _ state).reverseDigit
    (h.transfer (FreeReads.climbs (t:=w) c _ state)) (Bench.climbIndex (t:=w) a.m state)
    (fun d=>d.hj)
  have next := (Bench.climbIndex (t:=w) a.m state).add (.wc 1)
  have before := Bench.PolyMoves.token (t:=w) c (fun t=>heightIndex (u t)) c.size state
  refine (PolyCan.branch digits.dry before next.dry).congr ?_
  intro d
  let z := chronological (heightIndex (u d.i)) (i d.i)
  change (if (z (d.j+1)).toNat=0 then state d.i d.j else d.j+1) = lastLow z (d.j+1)
  rw [lastLow]
  cases z (d.j+1) <;> rfl

def visits (m : Nat) : scheduleTy.Cell :=
  Tape.tab (81*3^m) (fun n=>encodeLow m (chronological m (n/27)))

theorem visitsAt (m n : Nat) (h : n<(order m).length) :
    (visits m).look n visitTy.pad = encodeLow m (order m)[n] := by
  have h' := h
  rw [orderSize] at h'
  rw [visits,Tape.look_tab,ite_eq_left h',orderRead m n h]

theorem Axis.makeVisits (a : Axis c u) :
    c.Computes scheduleTy (fun t=>visits (heightIndex (u t))) := by
  have count := (WordIn.wc 81).mul (a.ternary a.m (fun _=>Nat.le_refl _))
  apply Bench.tab count
  have axis := a.scan (fun t=>81*3^heightIndex (u t))
  have n := (Bench.scanIndex count).div (.wc 27)
  exact (axis.reverseLast n).dry.pair (axis.reverseMask n)

#print axioms visitsAt
#print axioms Axis.makeVisits
end HalitZiyaKARTALNative71.Planner
end


section
namespace HalitZiyaKARTALNative71.Planner
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Forest EntryClock.Instance.Copies
open Graph.Signed.Stationary.Grid.Wire PhaseClock
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

open EntryClock.EarlyWalsh EntryClock.Ascent PaperCompact

theorem eraseStages {X : Type} (go : Nat → Low → Bool → X) (m : Nat) :
    live (spine go m) = live (spine (fun _ _ _=>()) m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [liveStep,liveStep,ih]

variable {K : Type} [Lean.Grind.CommRing K] (inv : Division K) (v : Nat)
    (large : 2^80≤Rate.lg v)



theorem liveChronology :
    live (forestRun inv v large) = order (heightIndex v) := by
  rw [forestRun,expandLive _ _ _ (Track.guardSelectors inv v large),
    layerMatch inv v large _ (Nat.le_refl _),eraseStages]
  rfl

variable [F : Venue]
theorem forestVisit (n : Nat) (h : n<(live (forestRun inv v large)).length) :
    (visits (heightIndex v)).look n visitTy.pad =
      encodeLow (heightIndex v) (live (forestRun inv v large))[n] := by
  simp only [liveChronology inv v large] at h ⊢
  exact visitsAt _ _ h

#print axioms liveChronology
#print axioms forestVisit
end HalitZiyaKARTALNative71.Planner

namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open Planner EntryClock.Instance.Copies
variable [F : Venue] {ι : Type} {mode : Bool}

def livePlan (v : Nat) : itineraryTy.Cell := (planData v,visits (heightIndex v))

theorem livePlanCode (job : ι → Job) :
    Can mode (fun i=>2^(job i).k) keyTy itineraryTy (fun i=>key (job i))
      (fun i=>livePlan (job i).g.log2) (fun i=>2^(job i).g) :=
  compileAtWidth job livePlan fun h=>(planPoly h).pair h.makeVisits

#print axioms livePlanCode
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512


structure Tag where
  kind : Nat
  depth : Nat
  slot : Nat
  low : Low

abbrev tagTy := p w (p w (p w Planner.visitTy))
def encode [F : Venue] (m : Nat) (z : Tag) : tagTy.Cell :=
  (z.kind,z.depth,z.slot,Planner.encodeLow m z.low)

variable {K : Type} [Lean.Grind.CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u)

abbrev StageAt (K : Type) (u : Nat) :=
  Sum (Port.Box K (2*Meter.g u) (2^Meter.g u) (Meter.g u)) Low

def pick (xs : Listing K u) (j : Nat) : StageAt K u :=
  xs[j]?.getD (.inl Port.Box.skip)



def decode (z : Tag) : StageAt K u :=
  match z.kind with
  | 0 => pick u (lead inv u large) (2*z.slot)
  | 1 => pick u (nextLayer inv u large z.depth z.low)
      (match z.slot with | 0=>0 | 1=>1 | 2=>2 | _=>5)
  | 2 => pick u (Track.guardProgram inv u large z.low)
      (match z.slot with | 0=>0 | 1=>26 | 2=>27 | 3=>53 | 4=>54 | 5=>55 | _=>81)
  | 3 => pick u (Track.upperScript inv u large z.low) (8*z.slot)
  | 4 => pick u (Track.pageScript inv u large z.low) (2*z.slot)
  | _ => .inr z.low

def empty : Low := fun _=>false
def site (kind slot : Nat) (l : Low) : Tag := ⟨kind,0,slot,l⟩
def liveAt (l : Low) : Tag := site 5 0 l


def initial : List Tag :=
  [site 0 0 empty,liveAt empty,site 0 1 empty,liveAt empty,
    site 0 2 empty,liveAt empty,site 0 3 empty]

def branch (i : Nat) (l : Low) : List Tag :=
  let atI (j : Nat) : Tag := ⟨1,i,j,l⟩
  let left := liveAt (Serial.markAt (i+1) true l)
  let right := liveAt (Serial.markAt (i+1) false l)
  [atI 0,atI 1,atI 2,left,atI 2,atI 3,right,atI 1,left,atI 3,atI 0]

def wrap (k : Nat) (l : Low) (body : List Tag) :=
  [site k 0 l] ++ body ++ [site k 1 l] ++ body ++ [site k 2 l] ++ body ++ [site k 3 l]

def upper (l : Low) := wrap 3 l (wrap 4 l [liveAt l])

def guard (l : Low) : List Tag :=
  [site 2 0 l] ++ upper l ++ [site 2 1 l,site 2 2 l] ++ upper l ++
    [site 2 3 l,site 2 4 l,site 2 5 l] ++ upper l ++ [site 2 6 l]

def replace (f : Low → List Tag) (z : Tag) := if z.kind = 5 then f z.low else [z]

def rows : Nat → List Tag
  | 0 => initial
  | i+1 => (rows i).flatMap (replace (branch i))

def program (m : Nat) := (rows m).flatMap (replace guard)

#print axioms decode
#print axioms program
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
variable {α : Type} {t : Ty}

noncomputable def values (f : α → t.Cell) (xs : List α) (k : Nat) :=
  if h : k<xs.length then f xs[k] else t.pad

def bag (f : α → t.Cell) (xs : List α) : Tape t.Cell :=
  ⟨xs.length,fun k=> f xs[k.val]⟩

theorem asTab (f : α → t.Cell) (xs : List α) :
    bag f xs = Tape.tab xs.length (values f xs) := by
  unfold bag Tape.tab
  congr 1
  funext k
  simp only [values,dite_eq_left k.isLt]

theorem readBag (f : α → t.Cell) (xs : List α) (k : Nat) (h : k<xs.length) :
    (bag f xs).look k t.pad = f xs[k] := by
  rw [asTab,Tape.look_tab,ite_eq_left h,values,dite_eq_left h]

theorem joinValue (f : α → t.Cell) (xs ys : List α) (k : Nat)
    (hk : k<(xs++ys).length) :
    (if (if k<xs.length then 1 else 0) = 0
      then (bag f ys).look (k-xs.length) t.pad else (bag f xs).look k t.pad) =
      values f (xs++ys) k := by
  rw [values,dite_eq_left hk]
  by_cases h : k<xs.length
  · rw [ite_eq_left h,ite_eq_right (by decide),readBag f xs k h,List.getElem_append_left h]
  · have d : k-xs.length<ys.length := by rw [List.length_append] at hk; omega
    rw [ite_eq_right h,ite_eq_left rfl,readBag f ys _ d,List.getElem_append_right (by omega)]

variable {f : ι → α → t.Cell} {xs ys : ι → List α}

structure Pack (c : Bench mode ι) (f : ι → α → t.Cell) (xs : ι → List α) : Prop where
  code : c.Computes (.a t) (fun i=>bag (f i) (xs i))
  small : Small c.size (fun i=>(xs i).length)

namespace Pack
theorem length (a : Pack c f xs) : c.PolyWord (fun i=>(xs i).length) :=
  ⟨a.code.len a.small,a.small⟩

theorem read (a : Pack c f xs) (k : c.PolyWord i) (hk : ∀ z,i z<(xs z).length) :
    c.Computes t (fun z=>f z ((xs z)[i z]'(hk z))) :=
  (a.code.look k.dry).congr fun z=>readBag _ _ _ (hk z)

theorem one {v : ι → α} (h : c.Computes t (fun i=>f i (v i))) :
    Pack c f (fun i=>[v i]) := by
  refine ⟨?_,Small.const c.size 1⟩
  simp only [asTab]
  apply Bench.tab (WordIn.wc 1)
  refine (PolyMoves.transfer h (.scan c (fun _=>1))).congr ?_
  intro d
  have e : d.j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ d.hj)
  rw [e]
  rfl

theorem append (a : Pack c f xs) (b : Pack c f ys) :
    Pack c f (fun i=>xs i ++ ys i) := by
  have n := a.length.add b.length
  have count : c.PolyWord (fun i=>(xs i ++ ys i).length) :=
    n.congr fun i=>(List.length_append).symm
  refine ⟨?_,count.small⟩
  simp only [asTab]
  apply Bench.tab count
  let N := fun i=>(xs i ++ ys i).length
  have k := Bench.scanIndex count
  have l := a.length.transfer (.scan c N)
  have right := (b.code.transfer (.scan c N)).look (k.sub l).dry
  have left := (a.code.transfer (.scan c N)).look k.dry
  exact (PolyCan.branch (k.cmp l).dry right left).congr
    fun d=>joinValue _ _ _ _ d.hj

end Pack
#print axioms Pack.append
#print axioms Pack.one
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
variable {α β : Type} {t r : Ty}
    {f : ι → α → t.Cell} {g : ι → β → r.Cell} {xs : ι → List α}

namespace Pack
theorem transport (a : Pack c f xs) {κ : Type} {d : Bench mode κ} {k : κ → ι}
    (h : d.FreeReads c k) : Pack d (fun j=>f (k j)) (fun j=>xs (k j)) := by
  exact ⟨Can.pipe (h.prep.toPoly _) (PolyCan.weaken (a.code.reindex k) h.covers h.covers),
    (a.small.reindex k).trans h.covers⟩

omit F in
theorem partialLength (xs : List α) (v : α → List β) (j : Nat) :
    ((xs.take j).flatMap v).length ≤ (xs.flatMap v).length := by
  have h := congrArg (fun l : List α=>(l.flatMap v).length) (List.take_append_drop j xs)
  simp only [List.flatMap_append,List.length_append] at h
  omega

theorem flatten (a : Pack c f xs) (v : ι → α → List β)
    {deflt : ι → r.Cell} (seed : c.Computes r deflt)
    (sm : Small c.size (fun i=>((xs i).flatMap (v i)).length))
    (step : ∀ {κ : Type} {d : Bench mode κ} {k : κ→ι} {x : κ→α},
      d.FreeReads c k → d.Computes t (fun j=>f (k j) (x j)) →
      Pack d (fun j=>g (k j)) (fun j=>v (k j) (x j))) :
    Pack c g (fun i=>(xs i).flatMap (v i)) := by
  let n (i : ι) := (xs i).length
  let part (i : ι) (j : Nat) := ((xs i).take j).flatMap (v i)
  let state (i : ι) (j : Nat) := bag (g i) (part i j)
  have run : c.Computes (.a r) (fun i=>state i (n i)) := by
    refine Bench.loop (t:=.a r) a.length state ?_ ?_
    · have e : c.Computes (.a r) (fun i=>Tape.tab 0 (values (g i) [])) := by
        apply Bench.tab (WordIn.wc 0)
        exact (seed.transfer (.scan c (fun _=>0))).congr (fun d=>False.elim (Nat.not_lt_zero _ d.hj))
      exact e.congr (fun i=>(asTab (g i) []).symm)
    · let d := c.climbs n (.a r) state
      let J := During n
      have tr : d.FreeReads c During.i := FreeReads.climbs (t:=.a r) c _ state
      have left : Pack d (fun j:J=>g j.i) (fun j=>part j.i j.j) := by
        refine ⟨Can.second.snd,?_⟩
        exact ((sm.reindex During.i).trans tr.covers).mono fun j=>partialLength _ _ _
      let x (j:J) := (xs j.i)[j.j]'j.hj
      have right := step (x:=x) tr ((a.transport tr).read (Bench.climbIndex (t:=.a r) a.length state)
        (fun j=>j.hj))
      refine (left.append right).code.congr ?_
      intro j
      unfold state part
      rw [List.take_succ_eq_append_getElem j.hj,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
  exact ⟨run.congr (fun i=>by simp only [state,part,n,List.take_length]),sm⟩

#print axioms flatten
end Pack
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
variable {l : ι → Low}
abbrev Bits (c : Bench mode ι) (m : ι→Nat) (l : ι→Low) :=
  c.Computes (.a w) (fun z=>Tape.tab (m z) (fun k=>(l z (k+1)).toNat))
abbrev Visit (c : Bench mode ι) (m : ι→Nat) (l : ι→Low) :=
  c.Computes Planner.visitTy (fun z=>Planner.encodeLow (m z) (l z))

theorem bitRead (h : Bits c m l) (k : c.PolyWord i) (hi : ∀ y,i y<m y) :
    c.Computes w (fun y=>(l y (i y+1)).toNat) := by
  exact (Can.look h k.dry).congr fun y=>by
    simp only [Tape.look_tab,ite_eq_left (hi y)]

theorem readVisit (n : c.PolyWord m) (h : Bits c m l) : Visit c m l := by
  let state (z : ι) (j : Nat) := Forest.lastLow (l z) j
  refine Can.pair (Bench.loop (t:=w) n state (Can.wc 0) ?_) h
  let d := c.climbs m w state
  have ft : d.FreeReads c During.i := FreeReads.climbs (t:=w) c m state
  have b : Bits d (fun y=>m y.i) (fun y=>l y.i) := PolyMoves.transfer h ft
  have k := Bench.climbIndex (t:=w) n state
  have bit := bitRead b k (fun y=>y.hj)
  have old := Bench.PolyMoves.token (t:=w) c m c.size state
  refine (PolyCan.branch bit old (k.add (.wc 1)).dry).congr ?_
  intro y
  change (if (l y.i (y.j+1)).toNat=0 then state y.i y.j else y.j+1) =
    Forest.lastLow (l y.i) (y.j+1)
  rw [Forest.lastLow]
  cases l y.i (y.j+1) <;> rfl

theorem zeroVisit (n : c.PolyWord m) : Visit c m (fun _=>empty) := by
  apply readVisit n
  apply Bench.tab n
  exact Can.wc 0

theorem setVisit (n : c.PolyWord m) (h : Visit c m l) (p : c.PolyWord i) (val : Bool) :
    Visit c m (fun y=>Serial.markAt (i y+1) val (l y)) := by
  apply readVisit n
  apply Bench.tab n
  have k := Bench.scanIndex n
  have p' := p.transfer (.scan c m)
  have diff := (k.sub p').add (p'.sub k)
  have b : Bits (c.scan m) (fun y=>m y.i) (fun y=>l y.i) :=
    PolyMoves.transfer (Can.snd h) (.scan c m)
  have prev := bitRead b k (fun y=>y.hj)
  refine (PolyCan.branch diff.dry (Can.wc val.toNat) prev).congr ?_
  intro y
  change (if y.j-i y.i+(i y.i-y.j)=0 then val.toNat else (l y.i (y.j+1)).toNat) =
    (Serial.markAt (i y.i+1) val (l y.i) (y.j+1)).toNat
  unfold Serial.markAt
  split <;> split <;> first | rfl | omega

#print axioms readVisit
#print axioms zeroVisit
#print axioms setVisit
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
variable {l : ι→Low} {z : ι→Tag} {x y : ι→ List Tag}
abbrev Stream (c : Bench mode ι) (m : ι→Nat) (x : ι→List Tag) :=
  Pack c (fun j=>encode (m j)) x
abbrev One (c : Bench mode ι) (m : ι→Nat) (z : ι→Tag) :=
  c.Computes tagTy (fun j=>encode (m j) (z j))

theorem single (h : One c m z) : Stream c m (fun j=>[z j]) := Pack.one h

theorem cons (h : One c m z) (g : Stream c m x) :
    Stream c m (fun j=>z j::x j) := (single h).append g

theorem static (k s : Nat) (h : Visit c m l) : One c m (fun j=>site k s (l j)) :=
  (Can.wc k).pair ((Can.wc 0).pair ((Can.wc s).pair h))

theorem leading (n : c.PolyWord m) : Stream c m (fun _=>initial) := by
  have a := zeroVisit n
  have b : One c m (fun _=>liveAt empty) := static 5 0 a
  exact cons (static 0 0 a) (cons b (cons (static 0 1 a) (cons b
    (cons (static 0 2 a) (cons b (single (static 0 3 a)))))))

theorem branching (n : c.PolyWord m) (h : Visit c m l) (r : c.PolyWord i) :
    Stream c m (fun j=>branch (i j) (l j)) := by
  have lo := static 5 0 (setVisit n h r true)
  have hi := static 5 0 (setVisit n h r false)
  have atI (slot : Nat) : One c m (fun j=>⟨1,i j,slot,l j⟩) :=
    (Can.wc 1).pair (r.dry.pair ((Can.wc slot).pair h))
  exact cons (atI 0) (cons (atI 1) (cons (atI 2) (cons lo
    (cons (atI 2) (cons (atI 3) (cons hi (cons (atI 1) (cons lo
      (cons (atI 3) (single (atI 0)))))))))))

theorem wrapping (k : Nat) (h : Visit c m l) (base : Stream c m x) :
    Stream c m (fun j=>wrap k (l j) (x j)) :=
  (((((((single (static k 0 h)).append base).append
    (single (static k 1 h))).append base).append (single (static k 2 h))).append base).append
      (single (static k 3 h)))

theorem guarding (h : Visit c m l) : Stream c m (fun j=>guard (l j)) := by
  have top := wrapping 3 h (wrapping 4 h (single (static 5 0 h)))
  have s := static (c:=c) (m:=m) (l:=l) 2
  have a := single (s 0 h)
  have b := cons (s 1 h) (single (s 2 h))
  have d := cons (s 3 h) (cons (s 4 h) (single (s 5 h)))
  have e := single (s 6 h)
  exact (((((a.append top).append b).append top).append d).append top).append e

#print axioms leading
#print axioms branching
#print axioms guarding
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512


def weight (z : Tag) := if z.kind=5 then 1 else 0
def active (xs : List Tag) := (xs.map weight).sum

theorem replaced (xs : List Tag) (a b : Nat) (f : Low → List Tag)
    (assm : ∀ l, (f l).length = a+1 ∧ active (f l) = b) :
    (xs.flatMap (replace f)).length = xs.length+a*active xs ∧
      active (xs.flatMap (replace f)) = b*active xs := by
  induction xs with
  | nil => simp [active]
  | cons z xs ih =>
    have h := assm z.low
    rw [List.flatMap_cons,List.length_append,ih.1,List.length_cons]
    have add (x y : List Tag) : active (x++y) = active x + active y := by
      simp [active]
    rw [add,ih.2,show active (z::xs)=weight z + active xs by simp [active]]
    by_cases hz : z.kind=5
    · rw [replace,ite_eq_left hz,h.1,h.2,weight,ite_eq_left hz]
      simp only [Nat.mul_add,Nat.mul_one]
      exact ⟨by omega,trivial⟩
    · rw [replace,ite_eq_right hz,show active [z]=0 by simp [active,weight,hz],
        weight,ite_eq_right hz]
      simp; omega

theorem rowCounts (m : Nat) :
    (rows m).length+8=15*3^m ∧ active (rows m) = 3*3^m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [rows,Nat.pow_succ]
    have h := replaced (rows i) 10 3 (branch i) (fun _=>by simp [branch,active,weight,site,liveAt])
    omega

theorem programLength (m : Nat) : (program m).length+8=258*3^m := by
  unfold program
  have h := replaced (rows m) 81 27 guard (fun l=>by
    simp only [guard,upper,wrap,active,List.length_append,List.map_append,List.sum_append,
      List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      weight,site,liveAt]
    simp)
  have := rowCounts m
  omega

#print axioms programLength
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable {K : Type} [Lean.Grind.CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u)
local notation "D" => decode inv u large
local notation "M" => heightIndex u

theorem initialSound : initial.map (D) = lead inv u large := rfl

theorem branchSound (i : Nat) (h : i<M) (l : Low) :
    (branch i l).map (D) = nextLayer inv u large i l := by
  simp only [branch,liveAt,site,List.map_cons,List.map_nil,decode,nextLayer,dite_eq_left h]
  rfl

theorem upperSound (l : Low) :
    (upper l).map (D) = Track.upperScript inv u large l := by
  rfl

theorem guardSound (l : Low) :
    (guard l).map (D) = Track.guardProgram inv u large l := by
  simp only [guard,List.map_append,upperSound]
  rfl

def Accurate (z : Tag) : Prop :=
  if z.kind=5 then (D) z = .inr z.low else ∃ b, (D) z = .inl b

theorem initialValid : ∀ z ∈ initial, Accurate inv u large z := by
  intro z hz
  simp only [initial,List.mem_cons,List.not_mem_nil] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | contradiction | simp only [Accurate,liveAt,site,decode]
  all_goals first | trivial | exact ⟨_,rfl⟩

theorem branchValid (i : Nat) (h : i<M) (l : Low) :
    ∀ z ∈ branch i l, Accurate inv u large z := by
  intro z hz
  simp only [branch,List.mem_cons,List.not_mem_nil] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h0
  all_goals first | contradiction | simp only [Accurate,liveAt,site,decode,nextLayer,dite_eq_left h]
  all_goals first | trivial | exact ⟨_,rfl⟩

theorem pageValid (l : Low) :
    ∀ z ∈ wrap 4 l [liveAt l], Accurate inv u large z := by
  unfold wrap
  simp only [List.forall_mem_append,List.forall_mem_cons]
  repeat' first | apply And.intro | exact (fun _ h=>False.elim (List.not_mem_nil h))
  all_goals simp only [Accurate,site,liveAt,decode]
  all_goals first | trivial | exact ⟨_,rfl⟩

theorem upperValid (l : Low) :
    ∀ z ∈ upper l, Accurate inv u large z := by
  unfold upper
  rw [wrap]
  simp only [List.forall_mem_append,List.forall_mem_cons]
  repeat' first | apply And.intro | exact (fun _ h=>False.elim (List.not_mem_nil h)) | exact pageValid inv u large l
  all_goals simp only [Accurate,site,decode]
  all_goals exact ⟨_,rfl⟩

theorem guardValid (l : Low) :
    ∀ z ∈ guard l, Accurate inv u large z := by
  unfold guard
  simp only [List.forall_mem_append,List.forall_mem_cons]
  repeat' first | apply And.intro | exact (fun _ h=>False.elim (List.not_mem_nil h)) | exact upperValid inv u large l
  all_goals simp only [Accurate,site,decode]
  all_goals exact ⟨_,rfl⟩

#print axioms guardSound
#print axioms branchValid
#print axioms guardValid
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable {K : Type} [Lean.Grind.CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u)
local notation "D" => decode inv u large
local notation "M" => heightIndex u
local notation "OK" => Accurate inv u large

theorem replaceValid (xs : List Tag) (hx : ∀ z∈xs,(OK) z) (f : Low → List Tag)
    (hf : ∀ l, ∀ z∈f l,(OK) z) :
    ∀ z∈xs.flatMap (replace f), (OK) z := by
  intro z hz
  obtain ⟨x,mem,h⟩ := List.mem_flatMap.mp hz
  unfold replace at h
  split at h
  · exact hf _ _ h
  · obtain rfl := List.mem_singleton.mp h
    exact hx _ mem

theorem replaceSound (xs : List Tag) (hx : ∀ z∈xs,(OK) z) (f : Low → List Tag)
    (g : Low → Listing K u) (hf : ∀ l, (f l).map (D)=g l) :
    (xs.flatMap (replace f)).map (D) = expand (xs.map (D)) g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have h := hx z List.mem_cons_self
    rw [List.flatMap_cons,List.map_append,ih (fun y hy=>hx y (List.mem_cons_of_mem _ hy)),
      List.map_cons,EarlyWalsh.expand,EarlyWalsh.expand,List.flatMap_cons]
    unfold Accurate at h
    by_cases hz : z.kind=5
    · rw [ite_eq_left hz] at h
      rw [replace,ite_eq_left hz,h,hf]
      rfl
    · rw [ite_eq_right hz] at h
      obtain ⟨b,be⟩ := h
      rw [replace,ite_eq_right hz,List.map_cons,be]
      rfl

theorem layerProgram (i : Nat) (h : i ≤ M) :
    (∀ z∈rows i, (OK) z) ∧ (rows i).map (D) = layers inv u large i := by
  induction i with
  | zero => exact ⟨initialValid inv u large,initialSound inv u large⟩
  | succ i ih =>
    obtain ⟨valid,sound⟩ := ih (Nat.le_of_lt h)
    rw [rows,layers,←sound]
    exact ⟨replaceValid inv u large _ valid _ (branchValid inv u large i h),
      replaceSound inv u large _ valid _ _ (branchSound inv u large i h)⟩

theorem programValid : ∀ z∈program (M), (OK) z :=
  replaceValid inv u large _ (layerProgram inv u large _ (Nat.le_refl _)).1 _
    (guardValid inv u large)

theorem decodeProgram :
    (program (M)).map (D) = forestRun inv u large := by
  obtain ⟨valid,sound⟩ := layerProgram inv u large _ (Nat.le_refl _)
  rw [forestRun,←sound]
  exact replaceSound inv u large _ valid _ _ (guardSound inv u large)

#print axioms programValid
#print axioms decodeProgram
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
variable {l : ι→Low} {z : ι→Tag} {xs : ι→List Tag}

theorem keyVisit (h : One c m z) : Visit c m (fun i=>(z i).low) :=
  h.snd.snd.snd

theorem liftWord {κ : Type} {d : Bench mode κ} {k : κ→ι}
    (j : d.FreeReads c k) (n : c.PolyWord m) : d.PolyWord (fun y=>m (k y)) :=
  Bench.draw ⟨j.prep.toPoly _,j.covers⟩ n

theorem chooseStream (f : ι→Low→List Tag) (h : One c m z)
    (body : Stream c m (fun i=>f i (z i).low)) :
    Stream c m (fun i=>replace (f i) (z i)) := by
  have a := single h
  have x : c.Computes w (fun j=>(z j).kind) := h.fst
  have v := PolyCan.branch ((Can.wc 5).wlt x) body.code a.code
  refine ⟨(PolyCan.branch (x.wlt (Can.wc 5)) v a.code).congr ?_,
    (a.small.add body.small).mono ?_⟩
  · intro j
    unfold replace
    rcases (show (z j).kind<5 ∨ (z j).kind=5 ∨ 5<(z j).kind by omega) with lt|eq|gt
    · rw [ite_eq_left lt,ite_eq_right Nat.one_ne_zero,ite_eq_right (by omega)]
    · simp only [eq,Nat.lt_irrefl,ite_false,ite_true]
    · rw [ite_eq_right (by omega : ¬(z j).kind<5),ite_eq_left rfl,ite_eq_left gt,
        ite_eq_right Nat.one_ne_zero,ite_eq_right (by omega)]
  · intro j
    unfold replace
    split <;> omega

theorem expandStream (n : c.PolyWord m) (a : Stream c m xs)
    (f : ι→Low→List Tag)
    (sm : Small c.size (fun i=>((xs i).flatMap (replace (f i))).length))
    (step : ∀ {κ : Type} {d : Bench mode κ} {k : κ→ι} {l : κ→Low},
      d.FreeReads c k → Visit d (fun j=>m (k j)) l →
      Stream d (fun j=>m (k j)) (fun j=>f (k j) (l j))) :
    Stream c m (fun i=>(xs i).flatMap (replace (f i))) := by
  refine Pack.flatten a (fun i=>replace (f i)) (static 0 0 (zeroVisit n)) sm ?_
  intro κ d k x tr input
  exact chooseStream (fun j=>f (k j)) input (step tr (keyVisit input))

#print axioms expandStream
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Ascent EntryClock.EarlyWalsh EntryClock.Instance.Copies
open PaperCompact
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512

variable [F : Venue] {ι : Type} {mode : Bool} {c : Bench mode ι}
    {u i m : ι → Nat}
open Planner

def encoded (m : Nat) := bag (encode m) (program m)

theorem encodedAt (m j : Nat) (hj : j < (program m).length) :
    (encoded (F:=F) m).look j tagTy.pad = encode m (program m)[j] :=
  readBag _ _ _ hj

theorem encodedLength (m : Nat) :
    (encoded (F:=F) m).len = (program m).length := rfl

theorem rowsSmall (a : Axis c u) (j : ι→Nat)
    (h : ∀ t, j t≤heightIndex (u t)) :
    Small c.size (fun t=>(rows (j t)).length) := by
  have big := a.ternary a.m (fun _=>Nat.le_refl _)
  refine ((Small.const c.size 15).mul big.small).mono ?_
  intro t
  have le : 3^j t ≤ (3:Nat)^heightIndex (u t) := Nat.pow_le_pow_right (by decide) (h t)
  have := rowCounts (j t)
  omega

theorem programSmall (a : Axis c u) :
    Small c.size (fun t=>(program (heightIndex (u t))).length) := by
  have big := a.ternary a.m (fun _=>Nat.le_refl _)
  exact ((Small.const c.size 258).mul big.small).mono fun t=>by
    have := programLength (heightIndex (u t)); omega

theorem nativeRows (a : Axis c u) :
    Stream c (fun t=>heightIndex (u t)) (fun t=>rows (heightIndex (u t))) := by
  let m (t : ι) := heightIndex (u t)
  let state (t : ι) (j : Nat) := bag (encode (m t)) (rows j)
  refine ⟨Bench.loop (t:=.a tagTy) a.m state (leading a.m).code ?_,
    rowsSmall a _ (fun _=>Nat.le_refl _)⟩
  let J := During m
  let d := c.climbs m (.a tagTy) state
  have b := a.climb (t:=.a tagTy) m state
  have old : Stream d (fun y:J=>m y.i) (fun y=>rows y.j) :=
    ⟨Can.second.snd,rowsSmall b _ (fun y=>Nat.le_of_lt y.hj)⟩
  have index : d.PolyWord During.j := Bench.climbIndex (t:=.a tagTy) a.m state
  have sm := rowsSmall b (fun y=>y.j+1) (fun y=>y.hj)
  have step := expandStream b.m old (fun y=>branch y.j) sm
    (by
      intro κ q k l h g
      have liftM := liftWord (m:=fun j:J=>m j.i) h b.m
      exact branching liftM g (liftWord h index))
  exact step.code

theorem nativeProgram (a : Axis c u) :
    c.Computes (.a tagTy) (fun t=>encoded (heightIndex (u t))) := by
  exact (expandStream a.m (nativeRows a) (fun _=>guard) (programSmall a)
    (fun _ h=>guarding h)).code

theorem programCode (job : ι→Job) :
    Can mode (fun i=>2^(job i).k) keyTy (.a tagTy) (fun i=>key (job i))
      (fun i=>encoded (heightIndex (job i).g.log2)) (fun i=>2^(job i).g) :=
  compileAtWidth (t:=.a tagTy) job (fun v=>encoded (heightIndex v)) nativeProgram

#print axioms encodedAt
#print axioms nativeRows
#print axioms nativeProgram
#print axioms programCode
end HalitZiyaKARTALNative71.Stage
end


section
namespace HalitZiyaKARTALNative71.Stage
open EntryClock
set_option maxHeartbeats 900000

def Fits (m : Nat) (z : Tag) : Prop :=
  z.kind ≤ 5 ∧ z.slot ≤ 6 ∧ (z.kind = 1 → z.depth < m) ∧
    (z.kind ≠ 2 → z.slot ≤ 3)

theorem keep (m : Nat) (xs : List Tag) (hx : ∀ z∈xs,Fits m z) (f : (Nat → Bool) → List Tag)
    (hf : ∀ l, ∀ z∈f l,Fits m z) :
    ∀ z∈xs.flatMap (replace f), Fits m z := by
  intro z hz
  obtain ⟨x,mem,h⟩ := List.mem_flatMap.mp hz
  unfold replace at h
  split at h
  · exact hf _ _ h
  · obtain rfl := List.mem_singleton.mp h
    exact hx _ mem

theorem rowsFit (m i : Nat) (hi : i≤m) : ∀ z∈rows i, Fits m z := by
  induction i with
  | zero =>
    intro z hz
    simp only [rows,initial,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Fits,site,liveAt]
  | succ i ih =>
    refine keep m _ (ih (by omega)) _ ?_
    intro l z hz
    simp only [branch,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Fits,site,liveAt] <;> omega

theorem guardFit (m : Nat) (l : (Nat → Bool)) : ∀ z∈guard l, Fits m z := by
  have wrapFit (k : Nat) (hk : k=3 ∨ k=4) (xs : List Tag) (a : ∀ z∈xs,Fits m z) :
      ∀ z∈wrap k l xs, Fits m z := by
    intro z hz
    simp only [wrap,List.mem_append,List.mem_singleton] at hz
    rcases hz with (((((rfl|h)|rfl)|h)|rfl)|h)|rfl
    all_goals first | exact a _ h | (rcases hk with rfl|rfl <;> simp [Fits,site])
  have up : ∀ z∈upper l,Fits m z :=
    wrapFit 3 (Or.inl rfl) _ (wrapFit 4 (Or.inr rfl) _ (by simp [Fits,liveAt,site]))
  intro z hz
  simp only [guard,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (((((rfl|h)|(rfl|rfl))|h)|(rfl|rfl|rfl))|h)|rfl
  all_goals first | exact up _ h | simp [Fits,site]

theorem fits (m : Nat) : ∀ z∈program m, Fits m z :=
  keep m _ (rowsFit m m (Nat.le_refl _)) _ (guardFit m)
#print axioms fits
end HalitZiyaKARTALNative71.Stage
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
open EntryClock.Ascent
def factor := 1+2*(77952*379)
def cut (d : Nat) := Global.limit factor (d+1)
def tariff (d g : Nat) := (2^(Global.active g.log2)+2)^d

variable [Char0]
variable (b : Global.Builder (division (F:=F)))
def plan (w : Nat) := Meter.emit (b.program w)
def fund (w : Nat) := Global.generate w + Port.bill (Port.scans 1) (plan b w).rows
def Queries (mode : Bool) (d : Nat) :=
  Full mode (fun i:LargeJob (cut d)=>2^i.val.k) keyTy (fun i=>key i.val)
    (fun i=>plan b i.val.g) (fun i=>tariff d i.val.g)

omit F [Char0] in
theorem priceFit {d u n : Nat} (h : cut d ≤ 2^u)
    (compact : n ≤ 77952*379*2^(Meter.g u)*Meter.g u) :
    (1+2*n)*tariff d (2^u) ≤ Global.generate (2^u) := by
  have l := Global.thresholdLarge (Nat.le_trans (Global.after factor (d+1)) h)
  have wide := Global.wide (s:=u) (by omega)
  let U := 2^Global.active u+2
  let L := 2^Meter.g u
  have pos : 1 ≤ L*U := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  have nle : n ≤ 77952*379*(L*U) := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans compact (Nat.mul_le_mul_left _ (Nat.le_trans wide (Nat.le_add_right ..)))
  have c : 1+2*n≤factor*(L*U) := by
    unfold factor;rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2];omega
  apply Global.generateCost h
  rw [tariff,Nat.log2_two_pow]
  refine Nat.le_trans (Nat.mul_le_mul_right _ c) (Nat.le_of_eq ?_)
  change factor*(L*U)*U^d = L*(factor*U^(d+1))
  rw [Nat.pow_succ]
  ac_rfl
#print axioms priceFit
end Query
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
noncomputable section

theorem xorSquare (n : Nat) (f : Nat → Nat → Nat × F.K) :
    vec (vec Prod.fst) (Table.square n f) =
      Tape.tab n (fun i => Tape.tab n (fun j => (f i j).1)) := by
  change vec (vec Prod.fst) (Rows.tab n (fun i => Rows.tab n (f i))) = _
  rw [vecTab]
  simp only [vecTab]

theorem xorLen (j : Nat) : (table (F:=F) j).len = 2^j := by
  cases j <;> simp only [table,Table.make,xorSquare,Tape.tab,Nat.pow_zero]

variable {n : ι → Nat}
local notation "Ix" => During n
local notation "Iy" => During (fun d : During n => n (During.i d))
local notation "Src" => p (p s w) w

theorem xorTab (f : ι → Nat → Nat → Nat × F.K)
    (size : At mode B s w x n) (sm : Small B n)
    (inner : At mode (fun d : Iy => B d.i.i) (Src) w
      (fun d => ((x d.i.i,d.i.j),d.j)) (fun d => (f d.i.i d.i.j d.j).1)) :
    Can mode B s xorTy x (fun i => vec (vec Prod.fst) (Table.square (n i) (f i)))
      (fun i => n i + n i*n i) := by
  have len : At mode (fun d : Ix => B d.i) (p s w) w (fun d => (x d.i,d.j)) (fun d => n d.i) :=
    Can.first.then_do (size.reindex During.i)
  have a := Can.tab (t:=w) (uB:=fun _ _=>0)
    (v:=fun (d : Ix) j => (f d.i d.j j).1) len inner (sm.reindex During.i)
  have b := Can.tab (t:=.a w) (uB:=fun i _ => 0+n i+Bill.total (fun _=>0) (n i))
    (v:=fun i j => Tape.tab (n i) (fun k => (f i j k).1)) size a sm
  simp only [xorSquare]
  exact b.mono fun _ => by simp [Bill.constant]

#print axioms xorTab
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
noncomputable section


def xorCost (j : Nat) := 2^(j+1)+2^(j+1)*2^(j+1)

theorem xorStep {g : ι→Nat}
    (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (sm : Small B (fun i => 2^(g i))) :
    Can mode B s xorTy x (fun i => table (F:=F) (g i+1)) (fun i => xorCost (g i)) := by
  let n i := 2^(g i+1)
  have old : At mode B s w x (fun i => 2^(g i)) :=
    (T.len (by simpa only [xorLen] using sm)).congr fun _=>xorLen _
  have sn : Small B n := by
    simp only [n,Nat.pow_succ]
    exact sm.mul (Small.const B 2)
  have len : At mode B s w x n := by
    simp only [n,Nat.pow_succ]
    exact old.wmul (Can.wc 2) (sm.mul (Small.const B 2))
  change Can mode B s xorTy x (fun i => vec (vec Prod.fst) (Table.square (n i)
    (Table.update (Table.make (K:=F.K) (g i))))) (fun i => n i+n i*n i)
  refine xorTab _ len sn ?_
  let J := During (fun d : During n => n d.i)
  let view (a : J) := a.i.i
  let input (a:J) := ((x a.i.i,a.i.j),a.j)
  let L := (fun a:J=>B a.i.i)
  let source := p (p s w) w
  have tab : At mode L source xorTy input (fun a=>table (F:=F) (g (view a))) :=
    Can.first.fst.then_do (T.reindex view)
  have u : At mode L source w input (fun a=>a.i.j) := Can.first.snd
  have v : At mode L source w input (fun a=>a.j) := Can.second
  have hu : Small L (fun a=>a.i.j) := (sn.reindex view).mono (fun a=>Nat.le_of_lt a.i.hj)
  have hv : Small L (fun a=>a.j) := (sn.reindex view).mono (fun a=>Nat.le_of_lt a.hj)
  have z := readXor tab (u.wdiv (Can.wc 2) hu.div) (v.wdiv (Can.wc 2) hv.div)
  have hz : Small L (fun a => (Table.read (Table.make (K:=F.K) (g (view a)))
      (a.i.j / 2) (a.j / 2)).1) :=
    (sm.reindex view).mono (fun _=>Nat.le_of_lt (firstBound _ _ _))
  have h := (Small.const L 2).mul hz
  exact ((Can.wc 2).wmul z h).wadd
    ((u.wadd v (hu.add hv)).wmod (Can.wc 2) (hu.add hv).mod) (h.add (hu.add hv).mod)

#print axioms xorStep
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
noncomputable section



omit F in
theorem xorLedger (g : Nat) : 2+g+Bill.total xorCost g ≤ 3*Table.cells g := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [Bill.Prefix.step,Table.cells,xorCost]
    have p := Nat.two_pow_pos (g+1)
    have h := Nat.le_mul_of_pos_right (2^(g+1)) p
    omega

theorem xorBuild {g : ι→Nat} (width : At mode B s w x g)
    (sm : Small B (fun i => 2^(g i))) :
    Can mode B s xorTy x (fun i => table (F:=F) (g i)) (fun i => Table.cells (g i)) := by
  have base : Can mode B s xorTy x (fun _ => table (F:=F) 0) (fun _ => 2) :=
    xorTab (fun _ _ _ => (0,(1 : F.K))) (Can.wc 1) (Small.const B 1) (Can.wc 0)
  have step : Can mode (fun d : During g => B d.i) (p s (p w xorTy)) xorTy
      (fun d => (x d.i,d.j,table (F:=F) d.j)) (fun d => table (F:=F) (d.j+1))
      (fun d => xorCost d.j) :=
    xorStep (g:=fun d=>d.j) Can.second.snd
      ((sm.reindex During.i).mono (fun d => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt d.hj)))
  have loop := Can.loop (t:=xorTy) (v:=fun _ j => table (F:=F) j) (uB:=fun _ => xorCost)
    width base step (sm.mono (fun _=>Nat.le_of_lt Nat.lt_two_pow_self))
  exact loop.weaken ⟨3,fun i=>by dsimp only;have := xorLedger (g i);omega⟩

theorem xorJob (job : ι → Job) :
    Can mode (fun i=>2^(job i).k) keyTy xorTy (fun i=>key (job i))
      (fun i=>table (F:=F) (job i).g) (fun i=>Table.cells (job i).g) := by
  refine xorBuild Can.second ((Small.self _).mono fun i=> ?_)
  exact Nat.pow_le_pow_right (by decide) (by have := (job i).space;change (job i).g ≤ (job i).k;omega)

#print axioms xorJob
#print axioms xorLedger
#print axioms xorBuild
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


def passive (u : Job) (p : Rows.Recipe F.K) := 2^u.k / p.job u.g
def frameWork (u : Job) (p : Rows.Recipe F.K) :=
  2^u.k+(loopWork u.g (passive u p) p.rows+2^u.k)
def frameFee (a : Context (F:=F) cl) (p : Rows.Recipe F.K) :=
  loopFee a (passive a.job p) p.rows

structure Source (mode : Bool) (a : ι→Context (F:=F) cl) (s : Ty) (x : ι→s.Cell)
    (p : ι→Rows.Recipe F.K) : Prop where
  T : At mode (sizeOfFrame a) s xorTy x (fun i=>table (F:=F) (a i).job.g)
  P : At mode (sizeOfFrame a) s scriptTy x (fun i=>script (p i))

variable {a : ι→Context (F:=F) cl} {recp : ι→Rows.Recipe F.K} {c₀ : Nat} {half : F.K}
theorem Source.raise {u : Ty} (q : Source mode a s x recp) (y : ι→u.Cell) :
    Source mode a (p s u) (fun i=>(x i,y i)) recp :=
  ⟨Can.first.then_do q.T,Can.first.then_do q.P⟩

theorem Source.square (q : Source mode a s x recp) :
    At mode (sizeOfFrame a) s w x (fun i=>2^(a i).job.g) := by
  have sz : Small (sizeOfFrame a) (fun i=>(table (F:=F) (a i).job.g).len) := by
    simp only [xorLen];exact smallS a
  exact (q.T.len sz).congr (fun _=>xorLen _)

theorem Source.dim (q : Source mode a s x recp) :
    At mode (sizeOfFrame a) s w x (fun i=>2^(2*(a i).job.g)) :=
  (q.square.wmul q.square ((smallS a).mul (smallS a))).congr
    fun _=>by rw [Nat.two_mul,Nat.pow_add]

theorem Source.count (q : Source mode a s x recp)
    (N : At mode (sizeOfFrame a) s w x (sizeOfFrame a))
    (sj : Small (sizeOfFrame a) (fun i=>(recp i).B)) :
    At mode (sizeOfFrame a) s w x (fun i=>passive (a i).job (recp i)) :=
  N.wdiv (q.P.fst.fst.wmul q.dim (sj.mul (smallD a))) (Small.self _).div

theorem frameCount (u : Job) (p : Rows.Recipe F.K) (good : Rows.Correct half u.g p) :
    passive u p*2^(2*u.g)*p.B = 2^u.k :=
  Rows.partition good (Nat.pow_dvd_pow 2 u.space)

theorem Source.compute {v : ι→Rows.Saved F.K}
    (q : Source mode a s x recp)
    (H : At mode (sizeOfFrame a) s w x (fun i=>passive (a i).job (recp i)))
    (V : At mode (sizeOfFrame a) s (storeTy cl) x (fun i=>store (v i)))
    (first : ∀ i, (v i).size=1)
    (ok : ∀ i, Rows.Correct half (a i).job.g (recp i))
    (pay : ∀ i, Sized (a i).job (recp i) c₀) :
    Able mode (ctxBank a) s (storeTy cl) x
      (fun i=>store (memory (a i).job.g (passive (a i).job (recp i)) (v i) (recp i).rows))
      (fun i=>loopWork (a i).job.g (passive (a i).job (recp i)) (recp i).rows)
      (fun i=>frameFee (a i) (recp i)) := by
  have bound := (Small.const (sizeOfFrame a) c₀).mul (smallD a)
  exact executeCode V q.T q.square q.P.snd H (Small.self _).div q.dim
    ((Small.const (sizeOfFrame a) (c₀+1)).mul (smallD a))
    (bound.mono fun i=>Nat.le_trans (Rows.Raw.listSize _) (pay i)) first
    (fun i=>bounds _ _ _ (ok i) (pay i))
    (fun i=>allowedAt (a i) _ (ok i).fit.valid)
#print axioms Source.compute
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


variable {a : ι→Context (F:=F) cl} {recp : ι→Rows.Recipe F.K} {c₀ : Nat} {half : F.K}
    {z : ι→Line}

theorem runTape (q : Source mode a s x recp)
    (X : At mode (sizeOfFrame a) s (TapeTy cl) x
      (fun i=>Tape.tab (2^(a i).job.k) (z i)))
    (ok : ∀ i, Rows.Correct half (a i).job.g (recp i))
    (pay : ∀ i, Sized (a i).job (recp i) c₀) :
    Able mode (ctxBank a) s (TapeTy cl) x
      (fun i=>tape (Rows.eval (recp i) (a i).job.g reference
        (Rows.tab (2^(a i).job.k) (z i))))
      (fun i=>frameWork (a i).job (recp i))
      (fun i=>frameFee (a i) (recp i)) := by
  let n := sizeOfFrame a
  let h i := passive (a i).job (recp i)
  let d i := 2^(2*(a i).job.g)
  let j i := (recp i).B
  let init i := Rows.load (h i) (d i) (j i) (Rows.tab (n i) (z i))
  let endState i := memory (a i).job.g (h i) (init i) (recp i).rows
  have sj : Small n j := (smallD a).mono fun i=>Nat.le_of_dvd (Nat.two_pow_pos _) (ok i).divisor
  have sh : Small n h := (Small.self _).div
  have H := q.count (X.len (Small.self _)) sj
  have input : At mode n s (TapeTy cl) x (fun i=>tape (Rows.tab (n i) (z i))) :=
    X.congr fun i=>by rw [tape,vecTab];rfl
  have card : (fun i=>h i*d i*j i)=n := funext fun i=>frameCount _ _ (ok i)
  have L := loadCode H q.dim q.P.fst.fst sh (smallD a) sj
    (fun _=>Nat.two_pow_pos _) (fun i=>(ok i).positive) input

  have load : Able mode (ctxBank a) s (storeTy cl) x
      (fun i=>store (init i)) n (fun _=>0) :=
    Able.of_can (L.mono fun i=>Nat.le_of_eq (congrFun card i))
  let y i := store (init i)
  let s' := p s (storeTy cl)
  let x' i := (x i,y i)
  have first i : (init i).size=1 := rfl
  have step := (q.raise (u:=storeTy cl) y).compute (Can.first.then_do H)
    (v:=init) Can.second first ok pay
  have finish : Can mode n (p s' (storeTy cl)) (TapeTy cl)
      (fun i=>(x' i,store (endState i)))
      (fun i=>tape (Rows.drain (h i) (j i) (d i) (recp i).out (endState i))) n :=
    (drainCode (Can.first.fst.then_do H) (Can.first.fst.then_do q.dim)
      (Can.first.fst.then_do q.P.fst.fst) sh (smallD a) sj
      (Can.first.fst.then_do q.P.fst.snd) (v:=endState) Can.second).mono
      (fun i=>Nat.le_of_eq (congrFun card i))
  have run := load.save (step.save (Able.of_can finish))
  refine Able.mono (Able.cong run (fun _=>rfl) ?_) (fun _=>Nat.le_refl _) (fun _=>by simp)
  intro i
  simp only [Rows.eval,Rows.applyPlan,Rows.tab,Array.size_ofFn]
  rfl

#print axioms runTape
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


theorem nativeLedger (u : Job) (f : Nat→Rows.Recipe F.K) (prep : Nat→Nat) :
    prep u.g + Table.cells u.g + frameWork u (f u.g) + 1 ≤ 4*(ordinary f prep u+1) := by
  let n := (f u.g).rows.length
  have sq : n ≤ n*n := by
    by_cases h:n=0
    · simp [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold n at sq
  unfold frameWork loopWork passive ordinary Rows.localFee Rows.lanes
  rw [Nat.mul_add _ _ 2]
  omega

theorem result {f : Nat→Rows.Recipe F.K} (u : Job) {half : F.K}
    (ok : Rows.Correct half u.g (f u.g)) (z : Line) :
    tape (Rows.eval (f u.g) u.g reference (Rows.tab (2^u.k) z)) =
    Tape.tab (2^u.k) (raw f u.g u.k z) := by
  have sz : (Rows.eval (f u.g) u.g reference (Rows.tab (2^u.k) z)).size=2^u.k := by
    simp only [Rows.eval,Rows.applyPlan,Rows.drain,Rows.tab,Array.size_ofFn]
    rw [Nat.mul_right_comm]
    exact frameCount _ _ ok
  refine Tape.ext_look sz 0 fun i h=>?_
  rw [Tape.look_tab,ite_eq_left (show i<2^u.k by rwa [←sz])]
  exact vecLook id _ _ _

abbrev auxiliary := p scriptTy xorTy
def metadata (u : Job) (p : Rows.Recipe F.K) : auxiliary.Cell :=
  (script p,table (F:=F) u.g)

variable {G : Nat} {f : Nat→Rows.Recipe F.K} {prep : Nat→Nat} {c₀ : Nat}
theorem prepare (gen : Generated mode G f prep) (u : ι→LargeJob G) :
    Can mode (fun i=>2^(u i).val.k) keyTy auxiliary (fun i=>key (u i).val)
      (fun i=>metadata (u i).val (f (u i).val.g))
      (fun i=>prep (u i).val.g+Table.cells (u i).val.g) :=
  Can.fork (Can.reindex gen u) (xorJob (fun i=>(u i).val))

#print axioms nativeLedger
#print axioms result
#print axioms prepare
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


variable {G A : Nat} {f : Nat→Rows.Recipe F.K} {prep : Nat→Nat}
theorem generatedLarge {half : F.K}
    (gen : Generated mode G f prep)
    (valid : ∀ i:LargeJob G, Rows.Correct half i.val.g (f i.val.g))
    (bound : ∀ i:LargeJob G, Sized i.val (f i.val.g) A) :
    LargeCode mode cl G f prep := by
  let I := High (F:=F) cl G × Line
  let a (i:I) := i.1.val
  let u (i:I) : LargeJob G := ⟨i.1.val.job,i.1.property⟩
  let p₀ (i:I) := f (a i).job.g
  let z (i:I) := i.2
  let x (i:I) : (arg cl).Cell := (key (a i).job,Tape.tab (2^(a i).job.k) (z i))
  let y (i:I) := metadata (a i).job (p₀ i)
  let input (i:I) := (x i,y i)
  let src := p (arg cl) auxiliary
  let time (i:I) := prep (a i).job.g + Table.cells (a i).job.g
  have setup : Can mode (sizeOfFrame a) (arg cl) auxiliary x y time :=
    Can.first.then_do (prepare gen u)
  have base : Able mode (ctxBank a) (arg cl) auxiliary x y time (fun _=>0) := Able.of_can setup
  have source : Source mode a src input p₀ := ⟨Can.second.snd,Can.second.fst⟩
  have loop := runTape source (z:=z) Can.first.snd (fun i=>valid (u i)) (fun i=>bound (u i))
  have exec := base.save loop
  unfold LargeCode Pro8.MixedLifts.Carries
  refine Able.weaken (Able.cong exec (fun _=>rfl) ?_) ?_ ?_
  · intro i;exact result (f:=f) (a i).job (valid (u i)) (z i)
  · exact ⟨4,fun i=>nativeLedger (a i).job f prep⟩
  · intro i
    exact Nat.le_of_eq (Nat.zero_add (frameFee (a i) (p₀ i)))

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64

variable [Char0]
variable (G A : Nat) (bits generate : Nat → Nat)
    (program : ∀ w, Port.Box F.K (2*w) (2^(bits w)) w)
local notation "Half" => PaperCompact.Division.inv (division (F:=F)) 1
local notation "Make" => fun w => Meter.emit (program w)
local notation "Full" => fun w => generate w + Port.bill (Port.scans 1)
  (Rows.Recipe.rows (Meter.emit (program w)))
theorem compileLarge
    (large : ∀ j, G ≤ 2^j →
      Meter.Supply (Half) j (bits (2^j)) A (generate (2^j)) (program (2^j)))
    (gen : Generated mode G (Make) (Full)) :
    LargeCode mode cl G (Make) (Full) := by
  refine generatedLarge (half:=(Half)) (A:=2*(77952*A)) gen ?_ ?_
  · intro i
    obtain ⟨j,e⟩ := i.val.dyadic
    have h := i.property
    rw [e] at h ⊢
    exact (large j h).certify.1
  · intro i
    obtain ⟨j,e⟩ := i.val.dyadic
    have h := i.property
    unfold Sized
    rw [e] at h ⊢
    have pay := (large j h).certify.2.setup
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq ((program (2^j)).place_fee 0 0))
      (Nat.le_add_left _ _)) pay




theorem generatedDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (large : ∀ j, G ≤ 2^j →
      Meter.Supply (Half) j (bits (2^j)) A (generate (2^j)) (program (2^j)))
    (generator : ∀ mode, Generated mode G (Make) (Full)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  largeDFT G A bits generate program large
    (fun _ mode=>compileLarge G A bits generate program large (generator mode))

#print axioms generatedLarge
#print axioms compileLarge
#print axioms generatedDFT
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
open EntryClock.Ascent
variable [Char0] (b : Global.Builder (division (F:=F))) {d : Nat}
theorem invoice (i : LargeJob (cut d)) :
    Rows.Correct ((division (F:=F)).inv 1) i.val.g (plan b i.val.g) ∧
    amount (plan b i.val.g) (tariff d i.val.g) ≤ Global.generate i.val.g := by
  obtain ⟨u,e⟩ := i.val.dyadic
  have h := i.property
  rw [e] at h ⊢
  have receipt := Global.atLimit b factor (d+1) u h
  exact ⟨receipt.certify.1,priceFit h receipt.compact⟩

theorem compile (q : Queries b mode d) :
    Generated mode (cut d) (plan b) (fund b) := by
  let I := LargeJob (cut d)
  let N (i:I) := 2^i.val.k
  let M (i:I) := 77952*379*2^(2*i.val.g)
  have small : Small N (fun i:I=>2^(2*i.val.g)) := (Small.self _).mono fun i=>
    Nat.pow_le_pow_right (by decide) (by have := i.val.space;change 2*i.val.g≤i.val.k;omega)
  have size := (Small.const N (77952*379)).mul small
  have pos (i:I) : 0<tariff d i.val.g := Nat.pow_pos (Nat.succ_pos _)
  have cap (i:I) : Port.bill (Port.scans 1) (plan b i.val.g).rows ≤ M i := by
    have h := Nat.le_trans (Nat.le_mul_of_pos_right _ (pos i)) (invoice b i).2
    exact Nat.le_trans (show Port.bill (Port.scans 1) (plan b i.val.g).rows ≤
      1+2*Port.bill (Port.scans 1) (plan b i.val.g).rows by omega) h
  have run := build q pos ((Small.const N (77952*379+1)).mul small)
    (size.mono fun i=>Nat.le_trans (Rows.Raw.listSize _) (cap i))
    (fun i=>bounds i.val _ (77952*379) (invoice b i).1 (cap i))
  exact run.mono fun i=>Nat.le_trans (invoice b i).2 (Nat.le_add_right ..)

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
theorem dft [Quarter] [PhaseLaw] [Dual] [Reflect]
    (queries : ∀ mode, Queries b mode d) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  generatedDFT (cut d) 379 id Global.generate b.program (Global.atLimit b factor (d+1))
    (fun mode=>compile b (queries mode))

#print axioms invoice
#print axioms compile
#print axioms dft
end Query
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
open EntryClock.Ascent
variable [Char0] (b : Global.Builder (division (F:=F)))
abbrev Domain := LargeJob Global.cutoff
def activeSpan (i : Domain) := 2^(Global.active i.val.g.log2)
def recipe (i : Domain) := plan b i.val.g
abbrev I (b : Global.Builder (division (F:=F))) := Slot (recipe b)
abbrev J (b : Global.Builder (division (F:=F))) := Rank (select (recipe b))
abbrev L (b : Global.Builder (division (F:=F))) := Index (select (recipe b))
def N (i : Domain) := 2^i.val.k



structure Polynomial (mode : Bool) : Prop where
  headerCode : PolyCan mode N activeSpan keyTy headerTy (fun i=>key i.val)
    (fun i=>header (recipe b i))
  dimensions : PolyCan mode (fun j:I b=>N j.i) (fun j=>activeSpan j.i) (p keyTy w) infoTy
    (fun j=>(key j.i.val,j.j)) (fun j=>info (select (recipe b) j))
  length : PolyCan mode (fun j:J b=>N j.i.i) (fun j=>activeSpan j.i.i) (p (p keyTy w) w) w
    (fun j=>((key j.i.i.val,j.i.j),j.j)) (fun j=>(listAt (select (recipe b)) j).length)
  record : PolyCan mode (fun j:L b=>N j.i.i.i) (fun j=>activeSpan j.i.i.i)
    (p (p (p keyTy w) w) w) edgeTy
    (fun j=>(((key j.i.i.i.val,j.i.i.j),j.i.j),j.j))
    (fun j=>edge (item (listAt (select (recipe b))) j))


omit [Char0] in
theorem narrow {κ : Type} {v : ι→Rows.Recipe F.K} {Q : ι→Nat}
    (q : Full mode B s x v Q) (u : κ→ι) :
    Full mode (fun i=>B (u i)) s (fun i=>x (u i)) (fun i=>v (u i)) (fun i=>Q (u i)) := by
  let p₀ i := v (u i)
  let slots (j:Slot p₀) : Slot v := ⟨u j.i,j.j,j.hj⟩
  let ranks (j:Rank (select p₀)) : Rank (select v) := ⟨slots j.i,j.j,j.hj⟩
  let inds (j:Index (select p₀)) : Index (select v) := ⟨ranks j.i,j.j,j.hj⟩
  exact ⟨q.read.reindex u,⟨q.rows.dimensions.reindex slots,q.rows.length.reindex ranks,
    q.rows.record.reindex inds⟩⟩

theorem chooseDegree (q : Polynomial b mode) :
    ∃ d:Nat, ∀ e:Nat, d≤e → Queries b mode e := by
  obtain ⟨d₁,h₁⟩ := q.headerCode
  obtain ⟨d₂,h₂⟩ := q.dimensions
  obtain ⟨d₃,h₃⟩ := q.length
  obtain ⟨d₄,h₄⟩ := q.record
  refine ⟨d₁+d₂+d₃+d₄,fun e he=>?_⟩

  let u (i:LargeJob (cut e)) : Domain := ⟨i.val,Nat.le_trans (Global.after factor (e+1)) i.property⟩
  refine narrow (B:=N) (s:=keyTy) (v:=recipe b) (x:=fun i=>key i.val)
    (Q:=fun i=>(activeSpan i+2)^e) ?_ u
  exact ⟨(PolyCan.up (S:=activeSpan) (e:=e) h₁ (by omega)),
    ⟨(PolyCan.up (S:=fun j:I b=>activeSpan j.i) (e:=e) h₂ (by omega)),
      (PolyCan.up (S:=fun j:J b=>activeSpan j.i.i) (e:=e) h₃ (by omega)),
      (PolyCan.up (S:=fun j:L b=>activeSpan j.i.i.i) (e:=e) h₄ (by omega))⟩⟩

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
theorem polynomialDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (read : ∀ mode, Polynomial b mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  obtain ⟨i,h⟩ := chooseDegree b (read false)
  obtain ⟨j,k⟩ := chooseDegree b (read true)
  exact dft b (d:=i+j) (fun mode=>by cases mode;exact h _ (by omega);exact k _ (by omega))

#print axioms chooseDegree
#print axioms polynomialDFT
end Query
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section


def Scaled (mode : Bool) (B U S : ι → Nat) (s t : Ty)
    (x : ι → s.Cell) (y : ι → t.Cell) : Prop :=
  ∃ q, Small U q ∧ Can mode B s t x y (fun i => S i*q i)

namespace Scaled
theorem of_can {W q : ι→Nat} (a : Can mode B s t x y W)
    (p : Small U q) (h : ∀ i, W i ≤ S i*q i) :
    Scaled mode B U S s t x y := ⟨q,p,a.mono h⟩

theorem base (a : Can mode B s t x y S) : Scaled mode B U S s t x y :=
  of_can a (Small.const U 1) (fun _=>by simp)

theorem ofPoly (a : PolyCan mode B U s t x y) (pos : ∀ i, 0<S i) :
    Scaled mode B U S s t x y := by
  obtain ⟨d,h⟩ := a
  exact of_can h (Small.poly U d) (fun i=>Nat.le_mul_of_pos_left _ (pos i))

theorem degree (a : Scaled mode B U S s t x y) :
    ∃ d:Nat, Can mode B s t x y (fun i=>S i*(U i+2)^d) := by
  obtain ⟨q,⟨d,b⟩,h⟩ := a
  exact ⟨d,h.mono fun i=>Nat.mul_le_mul_left _ (b i)⟩

theorem congr {y' : ι → t.Cell} (a : Scaled mode B U S s t x y) (eq : ∀ i, y i = y' i) :
    Scaled mode B U S s t x y' := by
  rw [←funext eq];exact a

theorem reindex (a : Scaled mode B U S s t x y) (j : κ→ι) :
    Scaled mode (fun k=>B (j k)) (fun k=>U (j k)) (fun k=>S (j k)) s t
      (fun k=>x (j k)) (fun k=>y (j k)) := by
  obtain ⟨q,p,h⟩ := a
  exact ⟨_,p.reindex j,h.reindex j⟩

theorem save (a : Scaled mode B U S s t x y)
    (b : Scaled mode B U S (p s t) u (fun i=>(x i,y i)) z) :
    Scaled mode B U S s u x z := by
  obtain ⟨v,p,h⟩ := a
  obtain ⟨w,q,k⟩ := b
  exact of_can (h.save k) (p.add q) (fun i=>by simp only [Nat.mul_add,Nat.le_refl])

theorem pair (a : Scaled mode B U S s t x y)
    (b : Scaled mode B U S s u x z) :
    Scaled mode B U S s (p t u) x (fun i=>(y i,z i)) := by
  obtain ⟨v,p,h⟩ := a
  obtain ⟨w,q,k⟩ := b
  exact of_can (h.fork k) (p.add q) (fun i=>by simp only [Nat.mul_add,Nat.le_refl])

theorem pipe (a : Scaled mode B U S s t x y)
    (b : Scaled mode B U S t u y z) :
    Scaled mode B U S s u x z := by
  obtain ⟨v,p,h⟩ := a
  obtain ⟨w,q,k⟩ := b
  exact of_can (h.seq k) (p.add q) (fun i=>by simp only [Nat.mul_add,Nat.le_refl])

#print axioms degree
#print axioms save
#print axioms pipe
end Scaled
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

namespace Scaled

theorem enumerate {n : ι→Nat} (f : ι → Nat → t.Cell)
    (pos : ∀ i, 0<S i) (len : Scaled mode B U S s w x n)
    (sn : Small B n) (count : Small U n)
    (each : Scaled mode (fun j:During n=>B j.i) (fun j=>U j.i) (fun j=>S j.i)
      (p s w) t (fun j=>(x j.i,j.j)) (fun j=>f j.i j.j)) :
    Scaled mode B U S s (.a t) x (fun i=>Tape.tab (n i) (f i)) := by
  obtain ⟨r,small,h⟩ := len
  obtain ⟨d,code⟩ := degree each
  have tab := Can.tab (v:=f) (uB:=fun i _=>S i*(U i+2)^d) h code sn
  refine of_can tab ((small.add count).add (count.mul (Small.poly U d))) ?_
  intro i
  rw [Bill.constant,Nat.mul_add (S i),Nat.mul_add (S i),Nat.mul_left_comm (S i) (n i)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left _ (pos i))) (Nat.le_refl _)

theorem array {n : ι→Nat} (z : ι→Tape t.Cell)
    (pos : ∀ i, 0<S i) (len : Scaled mode B U S s w x n)
    (sn : Small B n) (count : Small U n)
    (eq : ∀ i,(z i).len=n i)
    (each : Scaled mode (fun j:During n=>B j.i) (fun j=>U j.i) (fun j=>S j.i)
      (p s w) t (fun j=>(x j.i,j.j)) (fun j=>(z j.i).look j.j t.pad)) :
    Scaled mode B U S s (.a t) x z := by
  refine (enumerate (t:=t) (fun i j=>(z i).look j t.pad) pos len sn count each).congr ?_
  intro i
  apply Tape.ext_look (eq i).symm t.pad
  intro j hj
  exact (Tape.look_tab ..).trans (ite_eq_left hj)

theorem chain {k m g : ι→Nat} (ps : ∀ i, List (Port.Box F.K (k i) (m i) (g i)))
    {q : ι→Nat} (pos : ∀ i,0<S i) (smallS : Small B S) (smallU : Small B U)
    (co : Small U q) (fee : ∀ i,(Port.Box.chain (ps i)).fee ≤ S i*q i)
    (count : Small U (fun i=>(ps i).length))
    (len : Scaled mode B U S s w x (fun i=>(ps i).length))
    (each : Scaled mode (fun j:During (fun i=>(ps i).length)=>B j.i) (fun j=>U j.i) (fun j=>S j.i)
      (p s w) (.a rowTy) (fun j=>(x j.i,j.j))
      (fun j=>sequence ((ps j.i)[j.j]'j.hj).rows)) :
    Scaled mode B U S s (.a rowTy) x (fun i=>sequence (Port.Box.chain (ps i)).rows) := by
  have sn := count.trans smallU
  have sf := (smallS.mul (co.trans smallU)).mono fee
  have a := array (t:=.a rowTy) (fun i=>Offset.parts (ps i)) pos len sn count
    (fun i=>vecLen _ _) (each.congr fun j=>(listPick (fun p=>sequence p.rows) (ps j.i) _ (a rowTy).pad j.hj).symm)
  refine a.save (of_can (Offset.chainCode (ps:=ps) Can.second sn sf)
     (count.mul (co.add (Small.const U 1))) ?_)
  intro i
  rw [Nat.mul_left_comm (S i),Nat.mul_add (S i), Nat.mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (fee i) (pos i))

#print axioms chain
end Scaled
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
open EntryClock.Ascent
noncomputable section
variable [F : Venue] [Char0]
local notation "Inv" => division (F:=F)

def localPlan : Global.Builder (Inv) := explicitBuilder (Inv)

def emitPlan (b : Global.Builder (Inv)) (w : Nat) := Meter.emit (b.program w)
def fundPlan (b : Global.Builder (Inv)) (w : Nat) :=
  Global.generate w + Port.bill (Port.scans 1) (emitPlan b w).rows



def NativeLarge (b : Global.Builder (Inv)) :=
  ∀ cl mode, LargeCode mode cl Global.cutoff (emitPlan b) (fundPlan b)

theorem fromBuilder [Quarter] [PhaseLaw] [Dual] [Reflect]
    (b : Global.Builder (Inv)) (implementation : NativeLarge b) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  largeDFT Global.cutoff 379 id Global.generate b.program b.large implementation

theorem fromLocal [Quarter] [PhaseLaw] [Dual] [Reflect]
    (implementation : NativeLarge (localPlan (F:=F))) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromBuilder localPlan implementation



theorem afterCutoff [Quarter] [PhaseLaw] [Dual] [Reflect]
    (b : Global.Builder (Inv)) (c d : Nat)
    (implementation : ∀ cl mode, LargeCode mode cl (Global.limit c d) (emitPlan b) (fundPlan b)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  largeDFT (Global.limit c d) 379 id Global.generate b.program (Global.atLimit b c d) implementation

#print axioms afterCutoff
#print axioms fromBuilder
#print axioms fromLocal
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
open EntryClock.Ascent
noncomputable section
variable [F : Venue] [Char0]
local notation "Inv" => division (F:=F)



def localGeneration (G : Nat) : Prop :=
  ∀ mode, Generated mode G (explicitRows (Inv)) (fundPlan (localPlan (F:=F)))

theorem checkedDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (generator : localGeneration (F:=F) Global.cutoff) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  generatedDFT Global.cutoff 379 id Global.generate (explicitBuilder (Inv)).program
    (explicitBuilder (Inv)).large generator

theorem checkedDFTAt [Quarter] [PhaseLaw] [Dual] [Reflect] (c d : Nat)
    (generator : localGeneration (F:=F) (Global.limit c d)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  generatedDFT (Global.limit c d) 379 id Global.generate (explicitBuilder (Inv)).program
    (Global.atLimit (explicitBuilder (Inv)) c d) generator

#print axioms localGeneration
#print axioms checkedDFT
#print axioms checkedDFTAt
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
open EntryClock.Ascent
noncomputable section
variable [F : Venue] [Char0]
local notation "Inv" => division (F:=F)




def localLookups (d : Nat) : Prop :=
  ∀ mode, Query.Queries (explicitBuilder (Inv)) mode d

theorem generateFromLookups {d : Nat} (q : localLookups (F:=F) d) :
    localGeneration (F:=F) (Query.cut d) :=
  fun mode => Query.compile (explicitBuilder (Inv)) (q mode)

theorem dftFromLookups [Quarter] [PhaseLaw] [Dual] [Reflect] {d : Nat}
    (q : localLookups (F:=F) d) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  Query.dft (explicitBuilder (Inv)) q

#print axioms localLookups
#print axioms generateFromLookups
#print axioms dftFromLookups
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Offset
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact

variable {k m g : Nat} {X I : Type}
theorem schedule (c : F.K) (J : Nat) (rate : Nat → Nat)
    (read : X → Port.Bank F.K) (act : I → X → X) (scan calls : I → Nat)
    (each : ∀ i, Serial.Checked k m g c J rate read (act i) (scan i) (calls i))
    (xs : List I) :
    (Serial.checkedSchedule c J rate read act scan calls each xs).val =
      Port.Box.chain (xs.map (fun i=>(each i).val)) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    exact congrArg (Port.Box.serial (each i).val) ih

variable (inv : Division F.K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "G" => Meter.g u
local notation "J" => Port.Box F.K (2*(G)) (2^(G)) (G)
local notation "Stage" => Sum (J) (Nat → Bool)

def selectStage (source : Serial.HomeSource inv u large) : (Stage) → (J) :=
  Sum.elim id (fun l=>(source l).val)

theorem scriptChain (source : Serial.HomeSource inv u large) (xs : List (Stage)) :
    (Serial.checkedScript inv u large source xs).val =
      Port.Box.chain (xs.map (selectStage inv u large source)) := by
  rw [Serial.checkedScript,schedule]
  apply congrArg Port.Box.chain
  apply List.map_congr_left
  intro z _
  cases z <;> rfl

def chunks :=
  (forestRun inv u large).map (selectStage inv u large
    (explicitHomes inv u large (rowSource inv u large)))

theorem asChain :
    (explicitBuilder inv).make u large = Port.Box.chain (chunks inv u large) := by
  unfold chunks
  rw [← scriptChain]
  simp only [explicitBuilder,buildForest,checkedForest,Serial.checkedSupply,Serial.checkedMount]
  generalize Serial.checkedScript inv u large (explicitHomes inv u large (rowSource inv u large)) (forestRun inv u large) = candidate
  rcases candidate with ⟨b,act,h1,h2⟩
  split
  rename_i _ _ _ _ eq
  split at eq
  rename_i _ _ _ _ eq2
  exact (congrArg Subtype.val eq).symm.trans (congrArg Subtype.val eq2).symm

theorem realScript (top : Global.cutoff ≤ 2^u) :
    script (explicitRows inv (2^u)) =
      let rows := flatten (chunks inv u (Global.thresholdLarge top)) 0
      ((2^Meter.g u,rows.length),vec id rows.toArray) := by
  rw [explicitRows,Global.Builder.programAt _ _ top,asChain,pack]

#print axioms asChain
#print axioms realScript
end Offset
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

def span (i : Domain) := 2^i.val.g
def level (i : Domain) := i.val.g.log2

omit F in
theorem dy (i : Domain) : Meter.g (level i) = i.val.g := by
  unfold level Meter.g
  obtain ⟨u,h⟩ := i.val.dyadic
  rw [h,Nat.log2_two_pow]

omit F in
theorem big (i : Domain) : Global.cutoff ≤ 2^(level i) := by
  change Global.cutoff ≤ Meter.g (level i)
  rw [dy]
  exact i.property

omit F in
theorem large (i : Domain) : 2^80 ≤ Rate.lg (level i) :=
  Global.thresholdLarge (big i)

omit F in
theorem smallSpan : Small N span :=
  (Small.self _).mono fun i=>Nat.pow_le_pow_right (by decide) (by have := i.val.space;omega)

omit F in
theorem smallActive : Small N activeSpan :=
  smallSpan.mono fun i=>by
    refine Nat.pow_le_pow_right (by decide) ?_
    exact Nat.le_trans (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.sub_le _ _)) (Nat.le_of_eq (dy i))

omit F in
theorem smallG : Small activeSpan (fun i=>i.val.g) :=
  (Small.self _).mono fun i=>by
    exact Nat.le_trans (Nat.le_of_eq (dy i).symm) (Global.wide (s:=level i) (by have := large i;omega))

theorem spanCode :
    PolyCan mode N activeSpan keyTy w (fun i=>key i.val) span := by
  obtain ⟨d,h⟩ := smallG
  exact ⟨d,Can.second.wTwo (smallG.trans smallActive) smallSpan
    ⟨1,fun i=>by rw [Nat.one_mul];exact Nat.succ_le_succ (h i)⟩⟩

#print axioms spanCode
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
local notation "Inv" => division (F:=F)
def body (i : Domain) := (explicitBuilder (Inv)).make (level i) (large i)
def rate (i : Domain) := 77952*379*i.val.g

omit F [Char0] in
theorem smallRate : Small activeSpan rate :=
  (Small.const _ _).mul smallG

theorem bill (i : Domain) : (body (F:=F) i).fee ≤ span i * rate i := by
  have h := Classical.choice ((explicitBuilder (Inv)).valid (level i) (large i))
  have limit := h.compact
  rw [Meter.emit] at limit
  dsimp only at limit
  rw [Port.Box.place_fee] at limit
  unfold span rate
  rw [←dy i]
  exact Nat.le_trans limit (Nat.le_of_eq (by ac_rfl))

theorem scriptBody (i : Domain) :
    script (explicitRows (Inv) i.val.g) =
      ((span i,(body (F:=F) i).rows.length),sequence (body (F:=F) i).rows) := by
  unfold span explicitRows
  rw [←dy i,Global.Builder.programAt _ _ (big i),Offset.plain]
  rfl

def RowsCode (mode : Bool) : Prop :=
  Scaled mode N activeSpan span keyTy (.a rowTy) (fun i=>key i.val)
    (fun i=>sequence (body (F:=F) i).rows)

theorem scriptCode (a : RowsCode (F:=F) mode) :
    Scaled mode N activeSpan span keyTy scriptTy (fun i=>key i.val)
      (fun i=>script (explicitRows (Inv) i.val.g)) := by
  have pos (i:Domain) : 0<span i := Nat.two_pow_pos _
  have sn : Small N (fun i=>(body (F:=F) i).rows.length) :=
    (smallSpan.mul (smallRate.trans smallActive)).mono fun i=>
      Nat.le_trans (Rows.Raw.listSize _) (bill i)
  have t := Scaled.ofPoly (spanCode (F:=F) (mode:=mode)) pos
  unfold RowsCode at a
  have n : Scaled mode N activeSpan span keyTy w (fun i=>key i.val)
      (fun i=>(body (F:=F) i).rows.length) := by
    obtain ⟨q,sq,k⟩ := a
    exact ⟨q,sq,(k.len (by simpa only [sequence,vecLen] using sn)).congr fun _=>vecLen _ _⟩
  exact ((t.pair n).pair a).congr fun i=>(scriptBody i).symm

theorem generate (a : RowsCode (F:=F) mode) :
    ∃ d:Nat, ∀ e:Nat, d≤e → Generated mode (Global.limit 1 e)
      (explicitRows (Inv)) (fundPlan (localPlan (F:=F))) := by
  obtain ⟨d,c⟩ := (scriptCode a).degree
  refine ⟨d,fun e h=>?_⟩
  let transfer (i:LargeJob (Global.limit 1 e)) : Domain :=
    ⟨i.val,Nat.le_trans (Global.after 1 e) i.property⟩
  refine (c.reindex transfer).mono fun i=>Nat.le_trans ?_ (Nat.le_add_right ..)
  have b := i.property
  change 2^i.val.g*(2^Global.active i.val.g.log2+2)^d ≤ Global.generate i.val.g
  obtain ⟨u,eq⟩ := i.val.dyadic
  rw [eq,Nat.log2_two_pow]
  rw [eq] at b
  exact Global.generateCost b (by rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64

theorem fromRows [Quarter] [PhaseLaw] [Dual] [Reflect]
    (a : ∀ mode, RowsCode (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  obtain ⟨i,h⟩ := generate (a false)
  obtain ⟨j,k⟩ := generate (a true)
  exact checkedDFTAt 1 (i+j) (fun mode=>by cases mode;exact h _ (by omega);exact k _ (by omega))

#print axioms scriptBody
#print axioms fromRows
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
local notation "Inv" => division (F:=F)
def chunk (j : Domain) (z : Stage.Tag) :=
  Offset.selectStage (Inv) (level j) (large j)
    (explicitHomes (Inv) (level j) (large j) (rowSource (Inv) (level j) (large j)))
      (Stage.decode (Inv) (level j) (large j) z)

def Step (mode : Bool) (j : ι→Domain) (z : ι→Stage.Tag) : Prop :=
  Scaled mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) (fun i=>span (j i))
    (p keyTy Stage.tagTy) (.a rowTy)
    (fun i=>(key (j i).val, Stage.encode (heightIndex (level (j i))) (z i)))
    (fun i=>sequence (chunk (F:=F) (j i) (z i)).rows)

def tags (j : Domain) := Stage.program (heightIndex (level j))

theorem bodyChain (j : Domain) : body (F:=F) j =
    Port.Box.chain ((tags j).map (chunk (F:=F) j)) := by
  unfold body tags chunk
  rw [Offset.asChain,Offset.chunks,←Stage.decodeProgram,List.map_map]
  rfl

#print axioms bodyChain
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

namespace Scaled
theorem casesEq {n : ι→Nat} (k : Nat) (test : At mode B s w x n)
    (yes : Scaled mode (fun i:{i//n i=k}=>B i.val) (fun i=>U i.val) (fun i=>S i.val)
      s t (fun i=>x i.val) (fun i=>y i.val))
    (no : Scaled mode (fun i:{i//n i≠k}=>B i.val) (fun i=>U i.val) (fun i=>S i.val)
      s t (fun i=>x i.val) (fun i=>y i.val)) :
    Scaled mode B U S s t x y := by
  let f i := if n i=k then 0 else 1
  have c : At mode B s w x f := by
    refine ((test.wlt (.wc k)).branch ((Can.wc k).wlt test) (.wc 1)).congr ?_
    intro i
    unfold f
    rcases Nat.lt_trichotomy (n i) k with l|e|r
    · simp [l,Nat.ne_of_lt l]
    · simp [e]
    · simp [Nat.not_lt_of_ge (Nat.le_of_lt r),r,Ne.symm (Nat.ne_of_lt r)]
  have ze (i:ι) : f i = 0 ↔ n i = k := by simp [f]
  obtain ⟨d,a⟩ := yes.degree
  obtain ⟨e,b⟩ := no.degree
  refine ⟨_,Small.poly U (d+e), Can.testz (n:=f) (c.mono fun _=>Nat.zero_le _) ?_ ?_⟩
  · exact (a.reindex fun i:{i//f i=0}=>⟨i.val,(ze _).mp i.property⟩).mono fun i=>
      Nat.mul_le_mul_left _ (Small.pow_mono_degree _ (Nat.le_add_right ..))
  · exact (b.reindex fun i:{i//f i≠0}=>⟨i.val,fun h=>i.property ((ze _).mpr h)⟩).mono fun i=>
      Nat.mul_le_mul_left _ (Small.pow_mono_degree _ (Nat.le_add_left ..))

theorem splitCode (d : Nat) (n : ι→Nat) (test : At mode B s w x n) (bound : ∀ i,n i < d+1)
    (each : ∀ k, k<d+1 → ∀ {κ : Type} (f : κ→ι), (∀ j,n (f j)=k) →
      Scaled mode (fun j=>B (f j)) (fun j=>U (f j)) (fun j=>S (f j))
        s t (fun j=>x (f j)) (fun j=>y (f j))) :
    Scaled mode B U S s t x y := by
  induction d generalizing ι with
  | zero => exact each 0 (Nat.zero_lt_succ _) id fun i=>Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bound i))
  | succ d ih =>
    refine casesEq (d+1) test (each (d+1) (Nat.lt_succ_self _) Subtype.val (fun i=>i.property)) ?_
    exact ih _ (test.reindex Subtype.val)
      (fun i=>Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bound i.val)) i.property)
      (fun k h _ f e=>each k (Nat.lt_succ_of_lt h) (fun j=>(f j).val) e)

#print axioms splitCode
end Scaled
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
local notation "Inv" => division (F:=F)

def Branch (mode : Bool) (k p : Nat) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (z : ι→Stage.Tag), (∀ i,z i∈tags (j i)) →
    (∀ i,(z i).kind=k) → (∀ i,(z i).slot=p) →
    (k=1 → ∀ i,(z i).depth<heightIndex (level (j i))) →
    Step (F:=F) mode j z

def Wraps (mode : Bool) : Prop :=
  ∀ k, k<5 → ∀ p, p<(if k=2 then 7 else 4) → Branch (F:=F) mode k p

def Live (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (z : ι→Stage.Tag), (∀ i,z i∈tags (j i)) →
    (∀ i,(z i).kind=5) → Step (F:=F) mode j z

theorem dispatch (ops : Wraps (F:=F) mode) (live : Live (F:=F) mode)
    (j : ι→Domain) (z : ι→Stage.Tag) (hz : ∀ i,z i∈tags (j i)) :
    Step (F:=F) mode j z := by
  have h i := Stage.fits (heightIndex (level (j i))) (z i) (hz i)
  unfold Step
  refine Scaled.splitCode 5 (fun i=>(z i).kind) Can.second.fst
    (fun i=>Nat.lt_succ_of_le (h i).1) ?_
  intro k hk κ f kind
  by_cases eq : k=5
  · exact live (j ∘ f) (z ∘ f) (fun i=>hz (f i)) fun i=>(kind i).trans eq
  have less : k<5 := by omega
  have pos : (if k=2 then 6 else 3)+1 = (if k=2 then 7 else 4) := by split <;> rfl
  refine Scaled.splitCode (if k=2 then 6 else 3) (fun i=>(z (f i)).slot)
    Can.second.snd.snd.fst ?_ ?_
  · intro i
    apply Nat.lt_succ_of_le
    split
    · exact (h (f i)).2.1
    · next hn=>exact (h (f i)).2.2.2 (by rw [kind];exact hn)
  intro p hp ν g slot
  rw [pos] at hp
  exact ops k less p hp (fun i=>j (f (g i))) (fun i=>z (f (g i)))
    (fun i=>hz (f (g i))) (fun i=>kind (g i)) slot
    (fun he i=>(h _).2.2.1 ((kind _).trans he))

#print axioms dispatch
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

omit F in
theorem smallB : Small activeSpan (fun i=>Rate.lg (level i)) := by
  refine smallG.mono fun i=>?_
  have l : Rate.lg (level i)≤level i :=
    (Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.le_trans l (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_eq (dy i)))

omit F in
theorem smallTags : Small activeSpan (fun i=>(tags i).length) := by
  refine ((Small.const _ 258).mul smallB).mono fun i=>?_
  have h := (dimensions (level i) (large i)).2.2.1
  rw [Nat.pow_mul] at h
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 258 (Nat.le_trans
    (Nat.pow_le_pow_left (by decide : 3≤2^8) _) h))
  exact Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_of_eq (Stage.programLength _))

variable [Char0]
local notation "Inv" => division (F:=F)
def blocks (j : Domain) := (tags j).map (chunk (F:=F) j)
abbrev Calls := During (fun i=>(blocks (F:=F) i).length)
def event (a : Calls (F:=F)) : Stage.Tag :=
  (tags a.i)[a.j]'(by simpa only [blocks,List.length_map] using a.hj)

theorem callCode :
    Scaled mode (fun a:Calls (F:=F)=>N a.i) (fun a=>activeSpan a.i) (fun a=>span a.i)
      (p keyTy w) (p keyTy Stage.tagTy) (fun a=>(key a.i.val,a.j))
      (fun a=>(key a.i.val,Stage.encode (heightIndex (level a.i)) (event a))) := by
  have h := Stage.programCode (mode:=mode) (F:=F) (fun a:Calls (F:=F)=>a.i.val)
  refine Scaled.base (Can.pair Can.first (((Can.first.then_do h).look Can.second).congr ?_))
  intro a
  exact Stage.encodedAt (heightIndex (level a.i)) a.j (by simpa only [blocks,List.length_map,tags] using a.hj)

theorem rows (ops : Wraps (F:=F) mode) (live : Live (F:=F) mode) :
    RowsCode (F:=F) mode := by
  have small : Small activeSpan (fun i=>(blocks (F:=F) i).length) := by
    simpa only [blocks,List.length_map] using smallTags
  have len : Scaled mode N activeSpan span keyTy w (fun i=>key i.val)
      (fun i=>(blocks (F:=F) i).length) := by
    have p := Stage.programCode (mode:=mode) (F:=F) (fun i:Domain=>i.val)
    have h : Small N (fun i=>(Stage.encoded (F:=F) (heightIndex (level i))).len) :=
      smallTags.trans smallActive
    exact Scaled.base ((p.len h).congr fun i=>by rw [blocks,List.length_map];rfl)
  unfold RowsCode
  refine Scaled.congr (Scaled.chain (blocks (F:=F)) (fun _=>Nat.two_pow_pos _)
    smallSpan smallActive smallRate ?_ small len ?_) ?_
  · intro i
    unfold blocks
    rw [←bodyChain]
    exact bill i
  · have run := dispatch ops live (fun a:Calls (F:=F)=>a.i) event
      (fun a=>List.getElem_mem _)
    refine (callCode.pipe run).congr ?_
    intro a
    simp only [blocks,List.getElem_map,event]
  · intro i
    rw [bodyChain]
    rfl

#print axioms rows
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

namespace Active
variable {n : ι→Nat}



theorem stream {α : Type} (f : α → t.Cell)
    (limit : Small B U) (v : ι → Nat → List α)
    (add : During n → List α)
    (size : Small U (fun i=>(v i (n i)).length))
    (count : Small U n)
    (steps : ∀ d:During n, v d.i (d.j+1) = v d.i d.j ++ add d)
    (N : PolyCan mode B U s w x n)
    (initial : PolyCan mode B U s (.a t) x (fun i=>vec f (v i 0).toArray))
    (each : PolyCan mode (fun d:During n=>B d.i) (fun d=>U d.i) (p s (p w w)) (.a t)
      (fun d=>(x d.i,d.j,(v d.i d.j).length)) (fun d=>vec f (add d).toArray)) :
    PolyCan mode B U s (.a t) x (fun i=>vec f (v i (n i)).toArray) := by
  have bound (i : ι) (a b : Nat) (ab : a≤b) (bn : b≤n i) :
      (v i a).length ≤ (v i b).length := by
    induction b with
    | zero => rw [Nat.eq_zero_of_le_zero ab]; exact Nat.le_refl _
    | succ b ih =>
      by_cases e : a=b+1
      · rw [e];exact Nat.le_refl _
      rw [steps ⟨i,b,bn⟩, List.length_append]
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right ..)
  let D := During n
  let A (d:D) := v d.i d.j
  have sa : Small (fun d:D=>U d.i) (fun d=> (A d).length) :=
    (size.reindex During.i).mono fun d=>bound _ _ _ (Nat.le_of_lt d.hj) (Nat.le_refl _)
  have sc : Small (fun d:D=>U d.i) (fun d=> (add d).length) := by
    refine (size.reindex During.i).mono fun d=>?_
    have h := bound d.i (d.j+1) (n d.i) d.hj (Nat.le_refl _)
    rw [steps d,List.length_append] at h
    exact Nat.le_trans (Nat.le_add_left ..) h
  refine PolyCan.loop (t:=.a t) (v:=fun i j=>vec f (v i j).toArray)
      N initial ?_ (count.trans limit) count
  let inp (d:D) := (x d.i,d.j,vec f (A d).toArray)
  have len : PolyCan mode (fun d:D=>B d.i) (fun d=>U d.i)
      (p s (p w (a t))) w inp (fun d=>(A d).length) := by
    have sz := sa.trans (limit.reindex During.i)
    exact (Can.second.snd.len (by simpa only [inp,vecLen] using sz)).congr fun _=>vecLen _ _
  have e := Can.pipe (Can.pair Can.first (Can.pair Can.second.fst len)) each
  refine (append f (limit.reindex During.i) Can.second.snd e sa sc).congr ?_
  intro d
  rw [steps d]

#print axioms stream
end Active
end
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance
open Lean.Grind
structure Passage (K : Type) [CommRing K] where
  seed : List (Port.Row K)
  step : Nat → Nat → List (Port.Row K)

def Passage.run {K : Type} [CommRing K] (p : Passage K) : Nat → List (Port.Row K)
  | 0=>p.seed
  | t+1=>
    let xs := p.run t
    xs ++ p.step t xs.length

open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
set_option maxRecDepth 3100
set_option exponentiation.threshold 4660
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
variable {ell : Nat} (size : 64*h ≤ q.D)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s

local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Climb" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Rise" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv

def falling (t : Nat) : Passage K :=
  ⟨v.flex q low h n 0 ((Radius) t) 0 1 w hel,fun i start=>
    let k := t-(i+1)
    let b := (Slide) k hc lg wide hel (k+1) start 1 start
    b ++ v.restore q low h n ((Radius) k) 0 (inv.inv k) w hel (start+b.length)⟩
def rising : Passage K := ⟨[],(Climb)⟩
local notation "Down" => v.falling q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Up" => v.rising q fit low h n cut d size room useRow z s hc lg wide hel inv

theorem downPrefix (t i : Nat) (hi : i≤t) :
    ((Down) t).run i = (Sink) (t-i) i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [Passage.run,ih (by omega),sink,←show t-(i+1)+1=t-i by omega]
    rfl
theorem downRows (t : Nat) :
    ((Down) t).run t = (Sink) 0 t := by
  rw [downPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _),Nat.sub_self]

theorem upRows (t : Nat) :
    (Up).run t = (Rise) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [Passage.run,ih,climbList];rfl
#print axioms downRows
#print axioms upRows
end EntryClock.Instance
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance

theorem passage (d : ι → Passage F.K) (n : ι→Nat) (limit : Small B U)
    (size : Small U (fun i=>((d i).run (n i)).length))
    (count : Small U n)
    (N : PolyCan mode B U s w x n)
    (seed : PolyCan mode B U s (.a rowTy) x (fun i=>sequence (d i).seed))
    (each : PolyCan mode (fun a:During n=>B a.i) (fun a=>U a.i)
      (p s (p w w)) (.a rowTy) (fun a=>(x a.i,a.j,((d a.i).run a.j).length))
      (fun a=>sequence ((d a.i).step a.j ((d a.i).run a.j).length))) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence ((d i).run (n i))) :=
  stream opcode limit (fun i=>(d i).run) (fun a=>(d a.i).step a.j ((d a.i).run a.j).length)
    size count (fun _=>rfl) N seed each

#print axioms passage
end Active
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance.Ribbon Graph.Signed
variable {n : ι→Nat}
theorem reverseBuild (f : ι→Nat→List (Port.Edge F.K))
    (limit : Small B U) (len : Small U n)
    (sz : ∀ i j, (f i j).length ≤ 1)
    (N : PolyCan mode B U s w x n)
    (init : PolyCan mode B U s edgesTy x (fun i=>edges (f i 0)))
    (items : PolyCan mode (fun a:During n=>B a.i) (fun a=>U a.i)
      (p s w) edgesTy (fun a=>(x a.i,a.j)) (fun a=>edges (f a.i (a.j+1))))
    (v : ι→Nat→List (Port.Edge F.K)) (zero : ∀ i, v i 0=f i 0)
    (step : ∀ i j,v i (j+1)=f i (j+1)++v i j) :
    PolyCan mode B U s edgesTy x (fun i=>edges (v i (n i))) := by
  have bound (i : ι) (k : Nat) : (v i k).length ≤ k+1 := by
    induction k with
    | zero=>rw [zero];exact sz i 0
    | succ k ih=>rw [step,List.length_append];have := sz i (k+1);omega
  refine PolyCan.loop (t:=edgesTy) (v:=fun i j=>edges (v i j)) N
    (init.congr (fun i=>congrArg edges (zero i).symm)) ?_ (len.trans limit) len
  let D := During n
  let input (a:D) := (x a.i,a.j,edges (v a.i a.j))
  let T := p s (p w edgesTy)
  have tail : PolyCan mode (fun a:D=>B a.i) (fun a=>U a.i) T edgesTy input
      (fun a=>edges (v a.i a.j)) := Can.second.snd
  have head : PolyCan mode (fun a:D=>B a.i) (fun a=>U a.i) T edgesTy input
      (fun a=>edges (f a.i (a.j+1))) :=
    Can.pipe (Can.pair Can.first Can.second.fst) items
  have h := append edge (ys:=fun a:D=>f a.i (a.j+1)) (zs:=fun a=>v a.i a.j)
    (limit.reindex During.i) head tail ((Small.const _ 1).mono fun _=>sz _ _)
    ((len.reindex During.i).mono fun a=>Nat.le_trans (bound _ _) a.hj)
  exact h.congr fun a=>congrArg edges (step _ _).symm

variable {X : ι→Type} (a : ∀ i,Codec (X i)) (table : ∀ i,Nat→Parcel (a i))
    (ptr : ι→Nat→Nat) (y : ∀ i,X i)
theorem gather (limit : Small B U) (len : Small U n)
    (N : PolyCan mode B U s w x n)
    (init : PolyCan mode B U s edgesTy x
      (fun i=>edges (gatherEdge (a i) (table i) (ptr i) 0 (y i))))
    (items : PolyCan mode (fun b:During n=>B b.i) (fun b=>U b.i)
      (p s w) edgesTy (fun b=>(x b.i,b.j))
      (fun b=>edges (gatherEdge (a b.i) (table b.i) (ptr b.i) (b.j+1) (y b.i)))) :
    PolyCan mode B U s edgesTy x
      (fun i=>edges (gathered (a i) (table i) (ptr i) (y i) (n i))) := by
  refine reverseBuild (fun i j=>gatherEdge (a i) (table i) (ptr i) j (y i))
    limit len ?_ N init items (fun i=>gathered (a i) (table i) (ptr i) (y i)) (fun _=>rfl) (fun _ _=>rfl)
  intro i j
  unfold gatherEdge
  split <;> simp

#print axioms gather
end Active
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
variable [F : Venue] {ι : Type} {mode : Bool}
set_option maxHeartbeats 900000
set_option maxRecDepth 3200
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "v" => fun i => level (j i)
local notation "m" => fun i => heightIndex (level (j i))
local notation "a" => fun i => Forest.lastLow (low i) ((m) i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
abbrev liveTy := p (p keyTy visitTy) w

def liveInput (i : ι) : liveTy.Cell :=
  ((key (j i).val,encodeLow ((m) i) (low i)),(idx i).val)

def liveBench (mode : Bool) : Bench mode ι :=
  ⟨(U),liveTy,liveInput j low idx⟩

local notation "Live" => liveBench (F:=F) j low idx mode

omit F in
theorem fitsActive (i : Domain) : i.val.g ≤ activeSpan i :=
  Nat.le_trans (Nat.le_of_eq (dy i).symm)
    (Global.wide (s:=level i) (by have := large i;omega))

theorem activeAxis : Axis (Live) (v) := by
  have g : (Live).PolyWord (fun i=>(j i).val.g) :=
    ⟨Can.first.fst.snd,smallG.reindex j⟩
  exact axisCode g (fun i=>fitsActive (j i)) (fun i=>by
    rw [←dy];exact Nat.two_pow_pos _)

theorem activeBand : Band (Live) (v) (a) := by
  have z := activeAxis (mode:=mode) (F:=F) j low idx
  have small (i : ι) := Forest.height ((m) i) (low i)
  exact ⟨z,⟨Can.first.snd.fst,z.m.small.mono small⟩,small⟩

theorem activeMeta :
    PolyCan mode (N0) (U) liveTy planTy (liveInput j low idx)
      (fun i=>planData ((v) i)) :=
  PolyCan.weaken (planPoly (activeAxis (mode:=mode) j low idx))
    (smallActive.reindex j) (Small.self _)

def current (i : ι) :=  (plans ((v) i) (large (j i)) (low i))[(idx i).val]'(idx i).isLt

theorem planItem : (Live).Computes itemTy
    (fun i=>((current j low idx i).b,(current j low idx i).D,(current j low idx i).B,(current j low idx i).threshold,
      Graph.Signed.Stationary.Grid.Wire.Series.density (idx i).val,
      Meter.window (Meter.homes ((v) i) ((m) i) (Rate.lg ((v) i)))
        (Graph.Signed.Stationary.Grid.Wire.Series.density (idx i).val))) := by
  have z := activeAxis (mode:=mode) (F:=F) j low idx
  have row : (Live).Computes bandTy
      (fun i=>(catalog ((v) i)).look ((a) i) bandTy.pad) :=
    Can.look z.makeCatalog Can.first.snd.fst
  exact (Can.look (Can.snd row) Can.second).congr (fun i=>catalogPlan _ _ _ _ (idx i).isLt)

omit F in
theorem indexFits (i : ι) :
    (idx i).val < amount ((m) i) (Rate.lg ((v) i)) ((a) i) := by
  have dim := dimensions ((v) i) (large (j i))
  rw [amount_value _ _ _ dim.2.1 dim.1]
  exact (idx i).isLt

theorem activeIndex : (Live).PolyWord (fun i=>(idx i).val) :=
  ⟨Can.second,(activeBand j low idx).length.small.mono
    (fun i=>Nat.le_of_lt (indexFits j low idx i))⟩

#print axioms activeAxis
#print axioms activeMeta
#print axioms planItem
#print axioms activeIndex

end
end Planner
end HalitZiyaKARTALNative71
end
