prelude
import Submission.WordBench
open Nat (add_le_add le_of_eq le_of_lt le_of_lt_succ le_refl le_succ le_trans lt_of_le_of_lt
  lt_of_lt_of_le lt_succ_of_lt lt_succ_self mul_le_mul mul_le_mul_left mul_le_mul_right
  pow_le_pow_right succ_mul succ_pos zero_le)
namespace OAI.PowerSaving.AxisTensor
open RAM
abbrev Axes := Nat → Nat

def extent (r : Axes) : Nat → Nat
  | 0 => 1
  | j+1 => extent r j*r j

theorem extent_mono_axes {r s : Axes} (l : Nat) (h : ∀ i<l,r i≤s i) :
    extent r l≤extent s l := by
  induction l with
  | zero => exact le_refl _
  | succ l ih => exact mul_le_mul (ih fun j hj => h j (lt_succ_of_lt hj)) (h l (lt_succ_self _))

theorem extent_lower_pow (r : Axes) (B l : Nat) (h : ∀ i<l,B≤r i) : B^l≤extent r l := by
  induction l with
  | zero => exact le_refl _
  | succ l ih => rw [Nat.pow_succ,extent]; exact mul_le_mul (ih fun j hj => h j (lt_succ_of_lt hj)) (h l (lt_succ_self _))

def Splits (r : Axes) (l : Nat) := ∀ t<l, 2≤r t

namespace Splits
variable {r : Axes} {l : Nat}

theorem cut (h : Splits r l) {j : Nat} (g : j ≤ l) :
    Splits r j := fun t ht => h t (lt_of_lt_of_le ht g)

theorem axes_le (h : Splits r l) : l < extent r l :=
  lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) (extent_lower_pow r 2 l h)

theorem extent_pos (h : Splits r l) : 0 < extent r l :=
  lt_of_le_of_lt (zero_le _) h.axes_le

theorem doubles (h : Splits r (l+1)) : 2*extent r l ≤ extent r (l+1) := by
  rw [Nat.mul_comm 2,extent]
  exact mul_le_mul_left _ (h _ (lt_succ_self _))

theorem extent_le {j : Nat} (h : Splits r l) (hj : j≤l) : extent r j ≤ extent r l := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero hj]; exact le_refl _
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le hj with g|e
    · exact le_trans (ih (h.cut (le_succ l)) (le_of_lt_succ g))
        (le_trans (Nat.le_mul_of_pos_left _ (by decide:0<2)) h.doubles)
    · rw [e];exact le_refl _

private theorem translate (W n : Nat) (f : Nat → Nat) :
    Bill.total (fun i=>W+f i) n = n*W+Bill.total f n := by
  induction n with
  | zero => simp [Bill.Prefix.start]
  | succ j ih => rw [Bill.Prefix.step,Bill.Prefix.step,ih,succ_mul,Nat.add_add_add_comm]

theorem tariff (h : Splits r l) (W c : Nat) (U : Nat → Nat → Nat)
    (cost : ∀ j<l,Bill.total (U j) (extent r (j+1)) ≤ c*extent r (j+1)) :
    l + Bill.total (fun j=>extent r (j+1) +
      Bill.total (fun t=>W+U j t) (extent r (j+1))) l + 1 ≤
      (3+2*c)*extent r l + 2*(extent r l*W) := by
  induction l with
  | zero => rw [Bill.Prefix.start,extent];rw [Nat.mul_one];omega
  | succ j ih =>
    have p := h.cut (le_succ j)
    have t := ih p (fun k hk => cost k (lt_succ_of_lt hk))
    have g := mul_le_mul_right W h.doubles
    rw [Nat.mul_assoc] at g
    have := h.doubles; have := p.extent_pos; have := cost j (lt_succ_self _)
    rw [Bill.Prefix.step,translate]
    have hc:=mul_le_mul_left c h.doubles
    rw [Nat.mul_left_comm] at hc
    simp only [Nat.add_mul,Nat.mul_assoc] at t ⊢
    omega
theorem div_lt (h : Splits r (l+1)) {i} (hi : i<extent r (l+1)) :
    i / r l < extent r l := (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by decide) (h l (lt_succ_self _)))).2 hi

theorem mod_lt (h : Splits r (l+1)) (i : Nat) :
    i%r l < r l := Nat.mod_lt _ (lt_of_lt_of_le (by decide) (h l (lt_succ_self _)))


end Splits
end OAI.PowerSaving.AxisTensor
namespace Pro8.Bare
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u
variable [Scalar] {mode : Bool} {ι : Type u}
theorem scanStep {t : Ty} (b : Bench mode ι) (n : ι → Nat) (g : ι → Nat → Cell t) :
    (b.climbs n t g).FreeReads (b.scan n) id :=
  ⟨Can.first.pair Can.second.fst,Small.self _⟩

end Pro8.Bare
namespace OAI.PowerSaving.Tape
universe U
variable {α : Type U}
theorem sow_look_unwritten {n k i : Nat} {z out : α} {f : Nat → Nat × α}
    (hi : i<n) (h : ∀ j<k,(f j).1≠i) :
    (sow n k z f).look i out=z := by
  rw [sow_stable (Nat.zero_le k) (fun j _ => h j)]
  exact (look_tab n (fun _ => z) i out).trans (ite_eq_left hi)
end OAI.PowerSaving.Tape
namespace OAI.PowerSaving.RAM
open Ty AxisTensor
section
universe U V
variable [Scalar]
abbrev blockCellTy := p (p w w) (p w (a w))
def blockCell (s : PowBlock) : Cell blockCellTy := ((s.start,s.seat),s.height,Tape.tab s.load s.row)
namespace Bench
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
/-- The scan position selects the active radix before any inner indexing. -/
private abbrev activeRadix {l : ι → Nat} (r : ι → Axes) (d : During l) : Nat :=
  r d.i d.j

structure AxisCtx (b : Bench m ι) (l : ι → Nat) (r : ι → Axes) : Prop where
  high : b.FreeWord l
  good : ∀ i, Splits (r i) (l i)
  span : Small b.size (fun i => extent (r i) (l i))
  part : (b.scan l).FreeWord (activeRadix r)

abbrev axisSteps (l : ι → Nat) (r : ι → Axes) (d : During l) : Nat :=
  extent (r d.i) d.j.succ

abbrev AxisStep (l : ι → Nat) (r : ι → Axes) := During (axisSteps l r)

namespace AxisStep
variable {l : ι → Nat} {r : ι → Axes}

def stepHigh (d : AxisStep l r) : Nat :=
  d.j / activeRadix r d.i

def stepLow (d : AxisStep l r) : Nat :=
  d.j % activeRadix r d.i

end AxisStep
namespace AxisCtx
open AxisStep
variable {l : ι→Nat} {r : ι→Axes} {s : Ty}
theorem scanInstant {l : κ→Nat} {f} (g : b.FreeReads q f) :
    (b.scan fun i => l (f i)).FreeReads (q.scan l) fun d => ⟨f d.i, d.j, d.hj⟩ := ((FreeReads.scan _ _).next g).select (Can.second)
theorem transfer {l : κ→Nat} {r : κ→Axes} (h : q.AxisCtx l r) {f} (g : b.FreeReads q f) :
    b.AxisCtx (fun i => l (f i)) (fun i => r (f i)) :=
  ⟨h.1.transfer g, fun i => h.2 (f i), (h.3.reindex f).trans g.2, h.4.transfer (scanInstant g)⟩
theorem extent_small (h : b.AxisCtx l r) :
    Small (fun d : During l => b.size d.i) fun d => extent (r d.i) d.j :=
  (h.3.reindex During.i).mono fun d => (h.2 d.i).extent_le (le_of_lt d.hj)
theorem smaller (h : b.AxisCtx l r) (d : AxisStep l r) : stepHigh d<extent (r d.i.i) d.i.j :=
  ((h.2 _).cut d.i.hj).div_lt d.hj
theorem lower (h : b.AxisCtx l r) (d : AxisStep l r) : stepLow d<r d.i.i d.i.j :=
  ((h.2 _).cut d.i.hj).mod_lt _
def stepBench (b : Bench m ι) (l : ι→Nat) (r : ι→Axes) (s : Ty) (S : ι → Nat → Nat → Cell s) :
    Bench m (AxisStep l r) :=
  (b.climbs l (a s) fun i k=>Tape.tab (extent (r i) k) (S i k)).scan (axisSteps l r)
theorem stepBench_reads (b : Bench m ι) (l : ι→Nat) (r : ι→Axes) (s : Ty) (S : ι → Nat → Nat → Cell s) :
    (stepBench b l r s S).FreeReads (b.scan l) During.i :=
  (FreeReads.scan ..).next (Pro8.Bare.scanStep ..)
theorem levelCount (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s) :
    (b.climbs l (a s) fun i k=>Tape.tab (extent (r i) k) (S i k)).FreeWord (axisSteps l r) :=
  WordIn.mul ⟨((tokenNow ..).len h.extent_small).toPoly _, h.extent_small⟩ (h.part.transfer (Pro8.Bare.scanStep ..))
theorem stepBench_words (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s) :
    let B := stepBench b l r s S
    B.FreeWord stepHigh ∧ B.FreeWord stepLow ∧ B.Now s (fun i => S i.i.i i.i.j (stepHigh i)) :=
  have j := scanIndex (h.levelCount S)
  have p := h.part.transfer (stepBench_reads b l r s S)
  ⟨j.div p,j.residue p,((tokenNow ..).transfer (FreeReads.scan ..)).pick _ (j.div p).toMoves h.smaller⟩
theorem climbPaid {W:ι→Nat} {U:ι→Nat→Nat→Nat} (c:Nat) (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s)
    (hS : b.Now s fun i => S i 0 0)
    (cost:∀i k,k<l i→Bill.total (U i k) (extent (r i) (k+1))≤c*extent (r i) (k+1))
    (hs : (stepBench b l r s S).Moves (fun d=>W d.i.i+U d.i.i d.i.j d.j) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)+extent (r i) (l i)*W i) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) := by
  let f : ι → Nat → Cell (a s) := fun i k => Tape.tab (extent (r i) k) (S i k)
  refine ((repeatM (u := fun i k => extent (r i) (k+1)+Bill.total (fun j=>W i+U i k j) (extent (r i) (k+1))) h.1 f ((arrayNow (WordIn.wc 1) (fun i j => S i 0 j) ((hS.transfer (FreeReads.scan _ _)).congr fun d => by
    rw [Nat.eq_zero_of_le_zero (le_of_lt_succ d.hj)])).weaken (Dom.const _ 1)) (arrayM (u:=fun d j=>W d.i+U d.i d.j j) (h.levelCount S) (fun d j => S d.i (d.j+1) j) hs)).weaken ⟨3+2*c, fun i => ?_⟩)
  have := (h.2 i).tariff (W i) c (U i) (cost i)
  dsimp only
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul (3:Nat) _ (_ * W i)]
  omega
theorem climbPriced {W:ι→Nat} (h : b.AxisCtx l r) (S : ι → Nat → Nat → Cell s)
    (hS : b.Now s fun i => S i 0 0)
    (hs : (stepBench b l r s S).Moves (fun d=>W d.i.i) s fun d => S d.i.i (d.i.j+1) d.j) :
    b.Moves (fun i => extent (r i) (l i)+extent (r i) (l i)*W i) (a s) fun i =>
      Tape.tab (extent (r i) (l i)) (S i (l i)) :=
  h.climbPaid 0 (U:=fun _ _ _=>0) S hS (fun _ _ _=>by rw [Bill.empty,Nat.zero_mul]; exact le_refl _) hs
abbrev climbAxes := climbPriced (b:=b) (l:=l) (r:=r) (s:=s) (W:=fun _=>0)
end AxisCtx
variable {e : ι→Nat}

theorem WordIn.pow2 (h : b.PolyWord e) : Small b.size (fun i => 2^e i) → b.PolyWord (fun i => 2^e i) := h.twoPow h.2

end Bench
end

class Repeated [d : Scalar] where
  power : d.A → Nat → d.A
  base : ∀ z,power z 0=d.one
  unit : ∀ z,power z 1=z
  parts : ∀ z n m,power z (n+m)=d.mul (power z n) (power z m)
attribute [reducible] Repeated.power
open Repeated


theorem Repeated.square [d : Scalar] [Repeated] (z : d.A) (n : Nat) :
    (if n%2=0 then d.mul (power z (n/2)) (power z (n/2)) else
      d.mul z (d.mul (power z (n/2)) (power z (n/2)))) = power z n := by
  rw [←parts]
  split
  · rw [show n/2+n/2=n by omega]
  · exact ((congrArg (fun a=>d.mul a _) (unit z).symm).trans (parts z 1 _).symm).trans
      (congrArg (power z) (by omega))

namespace Bench
open Ty
universe U
variable [d : Scalar] {ι : Type U} {m : Bool} {b c : Bench m ι} {k : ι→Nat} {t : Ty}
theorem doublingTable {f : ι → Nat → Nat → Cell t} (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) (h0 : b.Now t fun i => f i 0 0)
    (step : ∀ {κ : Type U} (q : Bench m κ) {v : κ → ι}, q.FreeReads b v → ∀ {j r},
      q.FreeWord j → q.FreeWord r → q.Now t (fun x=>f (v x) (j x) (r x/2)) →
      q.Now t fun x=>f (v x) (j x+1) (r x)) :
    b.Moves (fun i => 2^k i) (a t) fun i => Tape.tab (2^k i) (f i (k i)) := by
  let r (_:ι) (_:Nat):=2
  have ex (i:ι) (j:Nat) : AxisTensor.extent (r i) j=2^j := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [AxisTensor.extent,ih];rfl
  have ctx:b.AxisCtx k r:=⟨h,fun _ _ _=>le_refl _,g.mono fun i=>le_of_eq (ex i _),WordIn.wc 2⟩
  have E:=AxisCtx.stepBench_reads b k r t f
  have q:=ctx.climbAxes f h0 (step _ (E.next (FreeReads.scan b k)) ((scanIndex h).transfer E)
    (scanIndex (ctx.levelCount f)) (ctx.stepBench_words f).2.2)
  simpa only [ex,Nat.mul_zero,Nat.add_zero] using q
def tablePow [Repeated] (z : d.A) (k : Nat) : Cell (a sc) :=
  Tape.tab (2^k) fun i => power z i

theorem powTable_moves [Repeated] (h : b.FreeWord k)
    (g : Small b.size fun i => 2^k i) {z : ι→d.A} (hz : b.Now sc z) :
    b.Moves (fun i => 2^k i) (a sc) fun i => tablePow (z i) (k i) := by
  refine doublingTable (f:=fun i _ r=>power (z i) r) h g (Can.one.congr fun _=>(Repeated.base _).symm) ?_
  intro κ q v e j r _ u y
  have sq:=y.then_do (.mul .id .id)
  exact (Can.branch (u.residue (.wc 2)).toMoves sq ((hz.transfer e).mul sq)).congr fun i=>Repeated.square _ _
def LineComputes (c : Bench m ι) (F : ι→Nat→d.A) : Prop :=
  ∀ (μ : Type U) (c' : Bench m μ) (f : μ→ι) (j : μ→Nat), c'.PolyReads c f → c'.PolyWord j →
    c'.Computes sc fun k => F (f k) (j k)
namespace LineComputes
variable {F G : ι→Nat→d.A}
end LineComputes
end Bench
end OAI.PowerSaving.RAM
namespace ProResearch.PaidMetadata
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe U
variable [Scalar] {mode : Bool} {ι : Type U} {b : Bench mode ι}
omit [Scalar] in
theorem rootBeat {j l:Nat} (lo:j≤l) (hi:l≤j+2) :
    j.sqrt+1+(if (j.sqrt+1)*(j.sqrt+1)<l+1 then 1 else 0)=l.sqrt+1 := by
  have k {x y:Nat} (h:x*x<(y+1)*(y+1)) : x≤y :=
    le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp h)
  have z {m:Nat} (a:m*m≤l) (b:l<(m+1)*(m+1)):m=l.sqrt :=
    Nat.le_antisymm (k (lt_of_le_of_lt a (Native2Sqrt.lt_succ_sqrt _))) (k (lt_of_le_of_lt (Native2Sqrt.sqrt_le _) b))
  split <;> rename_i h
  · refine congrArg Nat.succ (z (le_of_lt_succ h) (lt_of_le_of_lt hi ?_))
    rw [Nat.succ_mul_succ]
    have z:j<(j.sqrt+1)*(j.sqrt+1):=Native2Sqrt.lt_succ_sqrt j
    omega
  rw [Nat.add_zero]
  exact congrArg Nat.succ (z (le_trans (Native2Sqrt.sqrt_le _) lo) (Nat.lt_of_succ_le (Nat.le_of_not_gt h)))

theorem integer_sqrt_moves {x : ι → Nat} (hx : b.FreeWord x) :
    b.Moves x w (fun i => Nat.sqrt (x i)) := by
  refine sweep (t:=w) hx (fun _ j=>j.sqrt) (Can.wc 0) ?_
  intro C _ _ r token
  have old:C.FreeWord (fun d=>d.j.sqrt):=⟨token.toPoly _,r.small.mono fun _=>
    le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)⟩
  have q:=old.add (.wc 1)
  exact (old.add ((q.mul q).cmp (r.add (.wc 2)))).toMoves.congr fun d=>
    Nat.succ.inj ((Nat.add_right_comm _ _ 1).trans (rootBeat (le_succ d.j) (le_succ _)))

end ProResearch.PaidMetadata

namespace OAI.PowerSaving.RAM.Bill
theorem congr_total {a b : Nat → Nat} {n : Nat} (p : ∀ i<n, a i=b i) : total a n=total b n := Ranges.congr p
theorem add_total (a b : Nat→Nat) (n : Nat) :
    total (fun i=>a i+b i) n=total a n+total b n := Ranges.merge a b n
theorem delta (t n : Nat) : total (fun j=>if j=t then 1 else 0) n=if t<n then 1 else 0 := Ranges.delta (fun _=>1) t n
end OAI.PowerSaving.RAM.Bill
namespace OAI.PowerSaving.AxisTensor.PowBlock
structure PowBlockCover (n l:Nat) (f:Nat→PowBlock) : Prop where
  volume : 2^l≤n
  total : RAM.Bill.total (fun i=>(f i).load) n=n
  leader : ∀i<n,(f i).start<n
  place : ∀i<n,(f i).seat<(f (f i).start).load
  tall : ∀i<n,(f i).height≤l
  size : ∀i<n,(f i).load≠0 → (f i).load=2^(f i).height
  read : ∀i<n,∀k<(f i).load,(f i).row k<n

theorem PowBlockCover.width {n l:Nat} {f:Nat→PowBlock} (h:PowBlockCover n l f) {i:Nat} (hi:i<n) :
    (f i).load≤n := by
  by_cases e:(f i).load=0
  · exact e.symm ▸ zero_le _
  rw [h.size i hi e]
  exact le_trans (pow_le_pow_right (by decide) (h.tall i hi)) h.volume
end OAI.PowerSaving.AxisTensor.PowBlock
namespace OAI.PowerSaving.RAM
open Ty AxisTensor PowBlock
namespace Bench
open AxisCtx AxisStep
universe U
variable [Scalar] {m : Bool} {ι : Type U} {b : Bench m ι} {l : ι→Nat} {r : ι→Axes}
theorem AxisCtx.low {s t:Ty} (h : b.AxisCtx l r) (S : ι→Nat→Nat→Cell s) {F:ι→Nat→Nat→Cell t}
    (data : (b.scan l).Now (a t) fun d=>Tape.tab (r d.i d.j) (F d.i d.j)) :
    (stepBench b l r s S).Now t fun d=>F d.i.i d.i.j (stepLow d) :=
  (data.transfer (stepBench_reads ..)).pick _ (h.stepBench_words S).2.1.toMoves h.lower
end Bench
namespace Bill
theorem total_le {a b : Nat→Nat} {n : Nat} (h : ∀i<n,a i ≤ b i) : total a n≤ total b n := by
  induction n with
  | zero => rw [Prefix.start,Prefix.start];exact le_refl _
  | succ n ih => rw [Prefix.step,Prefix.step]; exact add_le_add (ih (fun i hi=>h i (lt_succ_of_lt hi))) (h _ (lt_succ_self _))
theorem total_mul (f : Nat→Nat) (n a : Nat) : total (fun i=>f i * a) n=total f n * a := (Ranges.push (·*a) (Nat.zero_mul _) (fun x y=>Nat.add_mul x y a) f n).symm
end Bill

section
def blockFee (rate : Nat→Nat) (n : Nat) (f : Nat→PowBlock) :=
  Bill.total (fun i=>(f i).load * rate (f i).height) n
theorem blockFee_ge {rate : Nat→Nat} (hpos : ∀ k,0<rate k) {n l : Nat} {f : Nat→PowBlock}
    (h : PowBlockCover n l f) : n≤blockFee rate n f :=
  le_trans (le_of_eq h.total.symm)
    (Bill.total_le fun _ _=>Nat.le_mul_of_pos_right _ (hpos _))
theorem blockFee_le {rate : Nat→Nat} (mono : ∀ ⦃j k⦄, j≤k → rate j≤rate k) {n l : Nat} {f : Nat→PowBlock}
    (h : PowBlockCover n l f) : blockFee rate n f≤n*rate l := by
  refine le_trans (Bill.total_le (b:=fun i=>(f i).load*rate l) ?_) ?_
  · exact fun j hj=>mul_le_mul_left _ (mono (h.tall _ hj))
  · rw [Bill.total_mul,h.total];exact le_refl _
end
def port {α β : Type} (K : Nat→(Nat→α)→Nat→β) (f:Nat→PowBlock) (x:Nat→α) (a:Nat) :=
  K (f a).height (fun k=>x ((f a).row k))
def headRun {α β : Type} (K : Nat→(Nat→α)→Nat→β) (f:Nat→PowBlock) (x:Nat→α) (z:Tape β) (a:Nat) :=
  if (f a).load=0 then z else Tape.tab (f a).load (port K f x a)

namespace Bench
universe U
variable [Scalar] {m : Bool} {ι : Type U} {b : Bench m ι}
theorem padNow (b : Bench m ι) (t:Ty) : b.Now t (fun _=>t.pad) := by
  induction t with
  | w => exact Can.wc 0
  | c => exact Can.zero
  | p s t i j => exact i.pair j
  | a s h =>
    exact (arrayNow (t:=s) (.wc 0) (fun _ _=>s.pad) (h.transfer (.scan b _))).congr
      fun _=>Tape.ext_look rfl s.pad fun _ u=>False.elim (Nat.not_lt_zero _ u)

theorem seat_read {s t:Ty} {n l:Nat} {f:Nat→PowBlock} (K:Nat→(Nat→Cell s)→Nat→Cell t)
    (x:Nat→Cell s) (hf:PowBlockCover n l f) {j:Nat} (hj:j<n) :
    ((Tape.tab n (headRun K f x (a t).pad)).look (f j).start (a t).pad).look (f j).seat t.pad =
      port K f x (f j).start (f j).seat := by
  have p:=hf.place j hj
  simp only [Tape.look_tab,ite_eq_left (hf.leader j hj),headRun,ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt p)),ite_eq_left p]

theorem coverRows {s t:Ty} {rt:ι→Nat→Nat} {n l : ι→Nat} {f : ι→Nat→PowBlock}
    {x:ι→Nat→Cell s} (K:ι→Nat→(Nat→Cell s)→Nat→Cell t) (positive : ∀ i k,0<rt i k)
    (job : ∀ {κ : Type U} {q : Bench m κ} {u : κ→ι}, q.FreeReads b u →
      ∀ {k w:κ→Nat} {y : κ→Nat→Cell s}, (∀ i,w i=2^k i) → q.FreeWord w → q.FreeWord k →
      (q.scan w).Now s (fun d=>y d.i d.j) →
      q.Moves (fun i=>w i * rt (u i) (k i)) (a t) (fun i=>Tape.tab (w i) (K (u i) (k i) (y i))))
    (hn : b.FreeWord n) (hf : ∀ i, PowBlockCover (n i) (l i) (f i))
    (hc : (b.scan n).Now blockCellTy fun d=>blockCell (f d.i d.j))
    (read : (b.scan n).Now s fun d => x d.i d.j) :
    b.Moves (fun i=>blockFee (rt i) (n i) (f i)) (a (a t)) fun i=>
      Tape.tab (n i) (headRun (K i) (f i) (x i) (a t).pad) := by
  have S:=FreeReads.scan b n
  have cap:=(hn.transfer S).small
  let L (d:During n):=(f d.i d.j).load
  have len:(b.scan n).FreeWord L :=
    have sm:Small (b.scan n).size L:=cap.mono fun d=>(hf d.i).width d.hj
    ⟨(hc.snd.snd.len sm).toPoly _,sm⟩
  have dep:(b.scan n).FreeWord (fun d=>(f d.i d.j).height) :=
    ⟨hc.snd.fst.toPoly _,cap.mono fun d=>le_trans ((hf _).tall _ d.hj)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (hf _).volume)⟩
  refine (arrayM hn _ (u:=fun i j=>(f i j).load * rt i (f i j).height)
    (Can.testz (n:=L) len.toMoves.anyCost ?_ ?_)).weaken ⟨3,fun i=>?_⟩
  · exact (padNow ((b.scan n).along (Subtype.val (p:=fun d:During n=>L d=0))) (a t)).anyCost.congr
      fun d=>(ite_eq_left d.2).symm
  · let Z:=(b.scan n).along (Subtype.val (p:=fun d:During n=>L d≠0))
    have A:Z.FreeReads (b.scan n) Subtype.val:=FreeReads.along _ _
    let wd (d:{d:During n // L d≠0}) := L d.1
    have R:=FreeReads.scan Z wd
    have p (e:During wd):=(hf _).read _ e.i.1.hj _ e.hj
    let I (e:During wd):During n:=⟨_,_,p e⟩
    have row:=Moves.transfer hc.snd.snd A
    have Q:(Z.scan wd).FreeReads (b.scan n) I:=
      ((R.next A).next S).select (f:=I) (scanNow (t:=w) (n:=wd) (x:=fun e=>(f e.1.i e.1.j).row) row)
    exact (job (A.next S) (k:=fun d=>(f d.1.i d.1.j).height)
      (y:=fun d j=>x d.1.i ((f d.1.i d.1.j).row j))
      (fun d=>(hf _).size _ d.1.hj d.2) (len.transfer A) (dep.transfer A) (read.transfer Q)).congr
        fun d=>(ite_eq_right d.2).symm
  · change n i + blockFee (rt i) (n i) (f i) + 1 ≤
      3 * (blockFee (rt i) (n i) (f i) + 1)
    have hb := blockFee_ge (positive i) (hf i)
    omega

end Bench

abbrev Ranges.sum [d:Scalar]  := Ranges.fold d.zero d.add
abbrev Ranges.prod [d:Scalar]  := Ranges.fold d.one d.mul
end OAI.PowerSaving.RAM
namespace Pro8.Bare
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u
variable [d : Scalar] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n : ι → Nat}

theorem sumScalar {cl : Paint} (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → d.A)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) (c cl) fun d => f d.i d.j) :
    b.PolyMoves k (c cl) (fun i => Ranges.sum (f i) (n i)) :=
  loopPoly (t:=c cl) hn small (fun i j => Ranges.sum (f i) j)
    Can.zero
    ((PolyMoves.token b n k _).add (PolyMoves.transfer (f:=id) cell (scanStep ..)))

theorem prodScalar (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → d.A)
    (cell : (b.scan n).PolyMoves (fun d => k d.i) sc fun d => f d.i d.j) :
    b.PolyMoves k sc (fun i => Ranges.prod (f i) (n i)) :=
  loopPoly (t:=sc) hn small (fun i j => Ranges.prod (f i) j)
    Can.one
    ((PolyMoves.token b n k _).mul (PolyMoves.transfer (f:=id) cell (scanStep ..)))

theorem sumWord (hn : b.WordIn k n) (small : Small k n) (f : ι → Nat → Nat)
    (cell : (b.scan n).WordIn (fun d => k d.i) fun d => f d.i d.j) :
    b.WordIn k (fun i => Bill.total (f i) (n i)) := by
  let g (i : ι) (p : Nat) := Bill.total (f i) p
  obtain ⟨a,ha⟩ := cell.small
  have e (i : ι) (p : Nat) (hp : p≤n i) : g i p ≤ n i * (b.size i+2)^a := by
    refine le_trans (Bill.total_le (b:=fun _=>(b.size i+2)^a) ?_) ?_
    · exact fun r hr=>ha ⟨i,r,lt_of_lt_of_le hr hp⟩
    · rw [Bill.constant];exact mul_le_mul_right _ hp
  have w := hn.small.mul (Small.poly b.size a)
  refine ⟨loopPoly (t := Ty.w) hn small g ((Can.wc 0).congr fun _ => (Bill.Prefix.start _).symm) ?_,
    w.mono fun i => e i _ (le_refl _)⟩
  have old : (b.climbs n Ty.w g).WordIn (fun d => k d.i) (fun d => g d.i d.j) :=
    ⟨PolyMoves.token (t := Ty.w) b n k g,
      (w.reindex During.i).mono fun d => e _ _ (le_of_lt d.hj)⟩
  exact (old.add (cell.transfer (scanStep ..))).dry.congr fun _ => (Bill.Prefix.step ..).symm

end Pro8.Bare

namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
universe u v
def Wd (d : Nat) := 8 * 2^d

def lastIndex (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | j+1 => if P (j+1) then j+1 else lastIndex P j

theorem lastIndex_le {P : Nat → Prop} [DecidablePred P] (n : Nat) : lastIndex P n ≤ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => rw [lastIndex];split; exact le_refl _; exact Nat.le.step ih

theorem lastIndex_hit {P : Nat → Prop} [DecidablePred P] (n : Nat) :
    0<lastIndex P n ↔ ∃j,j<n ∧ P (j+1) := by
  induction n with
  | zero => simp [lastIndex]
  | succ n ih =>
    rw [lastIndex]
    split
    · rename_i h; exact ⟨fun _=>⟨n,lt_succ_self _,h⟩,fun _=>succ_pos _⟩
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨j,hj,t⟩;exact ⟨j,lt_succ_of_lt hj,t⟩
      · rintro ⟨j,hj,t⟩
        have : j≠n := fun e=>h (e ▸ t)
        exact ⟨j,(Nat.lt_or_eq_of_le (le_of_lt_succ hj)).resolve_right this,t⟩

variable [Scalar] {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι}
  {n : ι → Nat}
abbrev ix (d : During n) : Fin (n d.i) := ⟨d.j,d.hj⟩

theorem liftD {c : Bench mode κ} {f : ι → κ} {P : κ → Prop}
    (h : b.PolyReads c f) (t : c.Decides P) : b.Decides (fun i => P (f i)) := by
  obtain ⟨x,hx,hp⟩ := t
  exact ⟨_,draw h hx,fun i => hp (f i)⟩

theorem lastIndexP (hn : b.PolyWord n) (P : ι → Nat → Prop) [∀ i, DecidablePred (P i)]
    (test : (b.scan n).Decides (fun d => P d.i (d.j+1))) :
    b.PolyWord (fun i => lastIndex (P i) (n i)) := by
  let x (i : ι) (j : Nat) : Cell w := lastIndex (P i) j
  have saved : (b.climbs n w x).PolyWord (fun d => x d.i d.j) :=
    ⟨PolyMoves.token b n b.size x,hn.small.during.mono (fun _ => lastIndex_le _)⟩
  have yes := liftD (b:=b.climbs n w x) (f:=id) ⟨(Pro8.Bare.scanStep (t:=w) b n x).prep.toPoly _,Small.self _⟩ test
  have choose := iteN yes ((climbIndex hn x).add (.wc 1)) saved
  have step : (b.climbs n w x).PolyWord (fun d => x d.i (d.j+1)) :=
    choose.congr fun d => by simp only [id_eq,x,lastIndex]
  have zero : b.PolyWord (fun i => x i 0) := (WordIn.wc 0).congr fun _ => rfl
  exact ⟨loop hn x zero.dry step.dry,hn.small.mono fun _ => lastIndex_le _⟩

theorem anyP (hn : b.PolyWord n) (P : ∀ i, Fin (n i) → Prop)
    (test : (b.scan n).Decides (fun d => P d.i (ix d))) :
    b.Decides (fun i => ∃ j, P i j) := by
  classical
  let A i k := ∃ j:Fin (n i), k=j.val+1 ∧ P i j
  have q : (b.scan n).Decides (fun d => A d.i (d.j+1)) :=
    test.of_iff fun d => ⟨fun ⟨j,e,h⟩ =>
      have eq : j=ix d := Fin.eq_of_val_eq (Nat.succ.inj e.symm)
      eq ▸ h,fun h => ⟨ix d,rfl,h⟩⟩
  exact (Decides.lt (.wc 0) (lastIndexP hn A q)).of_iff fun _ =>
    Iff.trans ⟨fun ⟨j,h⟩=>⟨j.val,j.2,j,rfl,h⟩,fun ⟨_,_,j,_,h⟩=>⟨j,h⟩⟩ (lastIndex_hit _).symm

end Pro9.B10.Sparse
namespace OAI.PowerSaving.Modulus
def C : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | a+1,b+1 => C (a+1) b + C a (b+1)

theorem stepBin (a b : Nat) :
    (a+1)*C (a+1) b=(a+b+1)*C a b ∧
    (b+1)*C a (b+1)=(a+b+1)*C a b := by
  constructor
  · cases b with
    | zero => cases a <;> simp [C]
    | succ b => rw [C,Nat.mul_add,(stepBin a b).1,←(stepBin a b).2,←Nat.add_mul,←Nat.add_assoc (b+1) a 1,Nat.add_comm (b+1) a]
  cases a with
  | zero => simp [C]
  | succ a => rw [C,Nat.mul_add,(stepBin a b).2,←(stepBin a b).1,←Nat.add_mul,Nat.add_comm (b+1) (a+1),←Nat.add_assoc (a+1) b 1]
termination_by a+b
end OAI.PowerSaving.Modulus
