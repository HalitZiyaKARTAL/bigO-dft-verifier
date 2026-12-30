prelude
import Submission.HalitZiyaKARTAL_25_PlanSelectionAndRowGeneration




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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

omit F in
theorem currentValue (i : ι) :
    ((Q) i).b = Rate.lg ((v) i) ∧
    ((Q) i).D = limit ((m) i) (Rate.lg ((v) i)) ((a) i) (idx i).val := by
  have dim := dimensions ((v) i) (large (j i))
  exact limit_value _ _ _ dim.2.1 dim.1 _ (idx i).isLt

theorem currentB : (Live).PolyWord (fun i=>((Q) i).b) :=
  (activeAxis j low idx).b.congr (fun i=>(currentValue j low idx i).1.symm)

theorem currentD : (Live).PolyWord (fun i=>((Q) i).D) :=
  ((activeBand j low idx).depth (activeIndex j low idx) (indexFits j low idx)).congr
    (fun i=>(currentValue j low idx i).2.symm)

theorem currentTicks : (Live).PolyWord (fun i=>Shared.ticks ((Q) i)) :=
  (WordIn.wc 256).mul (currentD j low idx)

theorem currentBlocks : (Live).PolyWord (fun i=>((Q) i).B) :=
  (((currentTicks j low idx).sub (.wc 1)).div
    ((WordIn.wc 64).mul (currentB j low idx))).add (.wc 1)

theorem currentCount : (Live).PolyWord (fun i=>Shared.count ((Q) i)) :=
  (currentTicks j low idx).add (currentBlocks j low idx)

theorem currentLabel : (Live).PolyWord (fun i=>Rate.lg (Shared.count ((Q) i))) := by
  have n := currentCount (F:=F) (mode:=mode) j low idx
  have d := n.sub (.wc 1)
  exact ((d.logarithm d.small).add ((WordIn.wc 1).cmp n)).congr fun _=>ceilBits _

theorem currentPool : (Live).PolyWord (fun i=>Shared.pool ((Q) i)) := by
  have blk := (activeAxis (mode:=mode) (F:=F) j low idx).power
    ((WordIn.wc 1024).mul (currentB j low idx)) (fun i=>by
      rw [(currentValue j low idx i).1]
      change 1024*Rate.lg (level (j i)) ≤ 10000*(level (j i)+1)
      have := ceilAtMost (level (j i));omega)
  exact ((currentCount j low idx).add (.wc 1)).mul blk

theorem Axis.tree {c : Bench mode ι} {z : ι→Nat} (h : Axis c z) :
    c.PolyWord (fun i=>treeWord (heightIndex (z i))) :=
  (((WordIn.wc 256).mul h.leaves).sub (.wc 1)).div (.wc 255)

theorem Axis.privateBits {c : Bench mode ι} {z : ι→Nat} (h : Axis c z) :
    c.PolyWord (fun i=>privateWord (heightIndex (z i)) (Rate.lg (z i))) :=
  h.pages.mul ((WordIn.wc 1).add (h.guard.mul ((WordIn.wc 1).add h.tree)))

#print axioms currentPool
#print axioms currentLabel
#print axioms Axis.privateBits

end
end Planner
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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)
theorem currentRank : (Live).PolyWord (R) := by
  have z := activeAxis (F:=F) (mode:=mode) j low idx
  have base := currentLabel (F:=F) (mode:=mode) j low idx
  have d := ((WordIn.wc 256).mul (currentB (F:=F) (mode:=mode) j low idx)).mul
    (currentBlocks j low idx)
  have t := (((WordIn.wc 2).mul z.r).mul (.wc 17)).mul (currentTicks j low idx)
  have q := (currentPool (F:=F) (mode:=mode) j low idx).mul z.homes
  have all := base.add (d.add (t.add (q.add (z.homes.add (z.privateBits.mul z.homes)))))
  refine all.congr ?_
  intro i
  have pos := (dimensions ((v) i) (large (j i))).1
  have p : 0<(actualInstance (Inv) ((v) i) (large (j i)) (low i)).b := pos
  rw [innerBits,rankBits,Instance.exactNibble _ p,privateField]
  rfl

theorem currentSize : (Live).PolyWord (fun i=>2^((R) i)) :=
  (currentRank j low idx).pow2 ((Small.self _).mono fun i=>Nat.pow_le_pow_right
    (by decide) (innerFits (Inv) ((v) i) (large (j i)) (low i) (idx i)))

theorem innerSize :
    PolyCan mode (N0) (U) liveTy w (liveInput j low idx) (fun i=>2^((R) i)) :=
  PolyCan.weaken (currentSize (mode:=mode) j low idx).dry
    (smallActive.reindex j) (Small.self _)

#print axioms currentRank
#print axioms currentSize
#print axioms innerSize

end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section

theorem oneStep (n y z : Nat) :
    (Window.sign (n+1) y z : F.K) =
      Window.sign n y z *
        (if (y/2^n%2)*(z/2^n%2)=0 then 1 else -1) := by
  rw [splitSign,←truncSign n y z,Window.sign,Window.sign]
  have h : (y/2^n%2)*(z/2^n%2)=0 ↔ ¬(y/2^n%2=1 ∧ z/2^n%2=1) := by
    rw [Nat.mul_eq_zero];omega
  split <;> split <;> first | rfl | (exfalso;omega)

theorem signs (N : b.WordIn S n) (sn : Small S n)
    (h : Small b.size (fun i=>2^n i)) (Y : b.WordIn S y) (Z : b.WordIn S z) :
    b.PolyMoves S sc (fun i=>Window.sign (n i) (y i) (z i)) := by
  let v (i:ι) (j:Nat) : sc.Cell := Window.sign j (y i) (z i)
  refine loopPoly (t:=sc) N sn v Can.one ?_
  let c := b.climbs n sc v
  let read := FreeReads.climbs (t:=sc) b n v
  have m := (climbIndex (t:=sc) N v).twoPow sn.during
    ((h.reindex During.i).mono fun j=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt j.hj))
  have left := ((Y.transfer read).div m).residue (.wc 2)
  have right := ((Z.transfer read).div m).residue (.wc 2)
  have neg : c.PolyMoves (fun j=>S j.i) sc (fun _=>-1) := by
    have o : c.PolyMoves (fun j=>S j.i) sc (fun _=>1) := Can.one
    exact (Can.sub Can.zero o).congr fun _=>zero_sub _
  have sg := PolyCan.branch (left.mul right).dry Can.one neg
  refine (Can.mul (PolyMoves.token (t:=sc) b n S v) sg).congr ?_
  intro j
  exact (oneStep _ _ _).symm

theorem chirp (N : b.WordIn S n) (sn : Small S n)
    (h : Small b.size (fun i=>2^n i)) (Y : b.WordIn S y) :
    b.PolyMoves S sc (fun i=>Chirp.C (n i) (y i)) :=
  signs N sn h (Y.residue (N.twoPow sn h)) (Y.div (N.twoPow sn h))

theorem power {f : ι→F.K} (N : b.WordIn S n) (sn : Small S n)
    (H : b.PolyMoves S sc f) : b.PolyMoves S sc (fun i=>f i^n i) := by
  let v (i:ι) (j:Nat) : sc.Cell := f i^j
  refine loopPoly (t:=sc) N sn v ?_ ?_
  · simp only [v,pow_zero]
    exact Can.one
  · refine (Can.mul (PolyMoves.token (t:=sc) b n S v)
      (H.transfer (FreeReads.climbs (t:=sc) b n v))).congr ?_
    intro j
    exact (pow_succ _ _).symm

#print axioms signs
#print axioms chirp
#print axioms power
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
def Paid (b : Bench mode ι) (S g : ι→Nat) (rs : ι→List Row) : Prop :=
  ∃ d:Nat, b.Moves (fun i=>2^g i*(S i+2)^d) (a rowTy) (fun i=>sequence (rs i))

def singleton (g k : Nat) (fit : 4*k≤g) (rank : Nat→Nat) (gain : Nat→F.K) : Row :=
  ⟨k,2^g,fun i=>[⟨0,rank i,gain i,0⟩],Nat.two_pow_pos _,Nat.pow_dvd_pow 2 fit⟩

abbrev Lane (g : ι→Nat) := During (fun i=>2^g i)
def Rank (b : Bench mode ι) (S g : ι→Nat) (r : ι→Nat→Nat) :=
  (b.scan (fun i=>2^g i)).WordIn (fun d=>S d.i) (fun d=>r d.i d.j)
def Gain (b : Bench mode ι) (S g : ι→Nat) (r : ι→Nat→F.K) :=
  (b.scan (fun i=>2^g i)).PolyMoves (fun d=>S d.i) sc (fun d=>r d.i d.j)

structure Size (b : Bench mode ι) (S g : ι→Nat) : Prop where
  raw : b.WordIn S g
  fast : Small S g
  room : Small b.size (fun i=>2^g i)

theorem Size.capacity (lim : Size b S g) :
    b.WordIn S (fun i=>2^g i) := lim.raw.twoPow lim.fast lim.room

theorem Size.index (lim : Size b S g) :
    Rank b S g (fun _=>id) := scanIndex lim.capacity

theorem Size.lanes (lim : Size b S g) :
    Size (b.scan (fun i=>2^g i)) (fun d=>S d.i) (fun d=>g d.i) :=
  ⟨lim.raw.transfer (.scan b _),lim.fast.reindex During.i,lim.room.reindex During.i⟩

theorem widen {t : Ty} {x : ι→t.Cell} {d e : Nat}
    (X : b.Moves (fun i=>2^g i*(S i+2)^d) t x) (h : d≤e) :
    b.Moves (fun i=>2^g i*(S i+2)^e) t x :=
  X.mono fun _=>Nat.mul_le_mul_left _ (Small.pow_mono_degree _ h)

theorem promote {t : Ty} {x : ι→t.Cell} (g : ι→Nat)
    (X : b.PolyMoves S t x) :
    ∃ d:Nat, b.Moves (fun i=>2^g i*(S i+2)^d) t x := by
  obtain ⟨d,H⟩ := X
  exact ⟨d,Can.mono H fun i=>Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (g i))⟩

theorem unitPay (lim : Size b S g) (K : b.WordIn S k) (fit : ∀ i,4*k i≤g i)
    {rk : ι→Nat→Nat} {gn : ι→Nat→F.K} (R : Rank b S g rk) (C : Gain b S g gn) :
    Paid b S g (fun i=>[singleton (g i) (k i) (fit i) (rk i) (gn i)]) := by
  let r i := singleton (g i) (k i) (fit i) (rk i) (gn i)
  let e (j:Lane g) : Port.Edge F.K := ⟨0,rk j.i j.j,gn j.i j.j,0⟩
  let T := b.scan (fun i=>2^g i)
  have E : T.PolyMoves (fun j=>S j.i) edgeTy (fun j=>edge (e j)) :=
    ((Can.wc 0).pair R.dry).pair ((Can.wc 0).pair C)
  obtain ⟨d,get⟩ := E
  have edgeList := oneCell (t:=edgeTy) edge e get
  obtain ⟨a₀,cap⟩ := lim.capacity.dry
  have line := Can.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
    (uB:=fun i _=>(S i+2)^d) cap edgeList lim.room
  have frame : b.Moves (fun i=>2^g i*(S i+2)^(a₀+d)) edgeNet (fun i=>net (r i)) := by
    refine line.weaken ⟨3,fun i=>?_⟩
    dsimp only
    rw [Bill.constant]
    have h1 := Nat.le_trans (Small.pow_mono_degree (S i) (Nat.le_add_right a₀ d))
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (g i)))
    have h2 := Nat.le_mul_of_pos_right (2^g i) (Nat.pow_pos (show 0<S i+2 by omega) (n:=a₀+d))
    have h3 := Nat.mul_le_mul_left (2^g i) (Small.pow_mono_degree (S i) (Nat.le_add_left d a₀))
    omega
  have block := ((WordIn.wc 4).mul K).twoPow (lim.fast.mono fit)
    (lim.room.mono (fun i=>Nat.pow_le_pow_right (by decide) (fit i)))
  obtain ⟨u,header⟩ := promote g ((K.dry.pair block.dry).pair (lim.capacity.div block).dry)
  have H := widen (b:=b) header (Nat.le_add_right u (a₀+d))
  have G := widen (b:=b) frame (Nat.le_add_left (a₀+d) u)
  exact ⟨u+(a₀+d),oneCell (t:=rowTy) opcode r (H.fst.pair (H.snd.pair G))⟩

#print axioms unitPay
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}

theorem serialPay (lim : Size b S g)
    {u v : ∀ i,Port.Box F.K (k i) (2^g i) (g i)}
    (U : Paid b S g (fun i=>(u i).rows)) (V : Paid b S g (fun i=>(v i).rows))
    (price : ∀ i,((u i).serial (v i)).fee = 4*2^g i) :
    Paid b S g (fun i=>((u i).serial (v i)).rows) := by
  obtain ⟨d,left⟩ := U
  obtain ⟨e,right⟩ := V
  have cap := (Small.const b.size 4).mul lim.room
  have bound (i:ι) : (u i).fee+(v i).fee = 4*2^g i := by
    rw [←Port.Box.serial_fee,price]
  have code := Offset.serialCode (B:=b.size) (mode:=mode) (u:=u) (v:=v)
    (s:=p (a rowTy) (a rowTy))
    (x:=fun i=>(sequence (u i).rows,sequence (v i).rows)) Can.first Can.second
    (cap.mono (fun i=>Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (bound i))))
    (cap.mono (fun i=>Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq (bound i))))
  have full := Can.seq (Can.fork left right) code
  refine ⟨d+e,full.weaken ⟨6,fun i=>?_⟩⟩
  dsimp only
  rw [price]
  have a := Nat.mul_le_mul_left (2^g i) (Small.pow_mono_degree (S i) (Nat.le_add_right d e))
  have b₁ := Nat.mul_le_mul_left (2^g i) (Small.pow_mono_degree (S i) (Nat.le_add_left e d))
  have c := Nat.le_mul_of_pos_right (2^g i) (Nat.pow_pos (show 0<S i+2 by omega) (n:=d+e))
  omega

theorem Size.smaller (lim : Size b S g) (N : b.WordIn S n)
    (room : ∀ i,n i ≤ g i) : Size b S n :=
  ⟨N,lim.fast.mono room,lim.room.mono fun i=>Nat.pow_le_pow_right (by decide) (room i)⟩

theorem Size.transfer {κ : Type} {f : κ→ι} {c : Bench mode κ} (lim : Size b S g)
    (q : c.FreeReads b f) :
    Size c (fun i=>S (f i)) (fun i=>g (f i)) :=
  ⟨lim.raw.transfer q,lim.fast.reindex f,(lim.room.reindex f).trans q.covers⟩

theorem swap (lim : Size b S n) (Y : b.WordIn S y) :
    b.WordIn S (fun i=>swapWord (n i) (y i)) :=
  ((Y.residue lim.capacity).mul lim.capacity).add (Y.div lim.capacity)

theorem exchanged (lim : Size b S n) (Y : b.WordIn S y) :
    b.WordIn S (fun i=>pick (n i) (y i)) := by
  have m : b.WordIn S (fun i=>M (n i)) :=
    (lim.capacity.mul lim.capacity).congr fun i=>by rw [M,Nat.two_mul,Nat.pow_add]
  exact ((Y.div m).mul m).add (swap lim (Y.residue m))

theorem coefficient (lim : Size b S n) (Y : b.WordIn S y) :
    b.PolyMoves S sc (fun i=>Chirp.C (n i) (swapWord (n i) (y i % M (n i)))) := by
  have m : b.WordIn S (fun i=>M (n i)) :=
    (lim.capacity.mul lim.capacity).congr fun i=>by rw [M,Nat.two_mul,Nat.pow_add]
  exact chirp lim.raw lim.fast lim.room (swap lim (Y.residue m))

#print axioms serialPay
#print axioms coefficient
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}

structure Addressable (b : Bench mode ι) (S g : ι→Nat) (o : ∀ i,Order (g i)) : Prop where
  pack : Rank b S g (fun i=>(o i).pack)
  unpack : Rank b S g (fun i=>(o i).unpack)

theorem gainScale (lim : Size b S n) {scale : ι→F.K} (C : b.PolyMoves S sc scale) :
    b.PolyMoves S sc (fun i=>scale i*((1:F.K)+1)^n i) :=
  Can.mul C (power lim.raw lim.fast (Can.add Can.one Can.one))

theorem walshCode (lim : Size b S g) (N : b.WordIn S n)
    (ad : ∀ i,Admitted (g i) (n i)) {o : ∀ i,Order (g i)}
    (perm : Addressable b S g o)
    {scale : ι→F.K} (C : b.PolyMoves S sc scale) (k : ι→Nat) :
    Paid b S g (fun i=>(box (ad i) (o i) (k i) (scale i)).rows) := by
  let L := b.scan (fun i=>2^g i)
  have small := lim.smaller N (fun i=>Nat.le_of_lt (ad i).small)
  have h := small.transfer (FreeReads.scan b (fun i=>2^g i))
  have idx : L.WordIn (fun j=>S j.i) During.j := scanIndex lim.capacity
  have ch := chirp h.raw h.fast h.room idx
  have p : Paid b S g (fun i=>(pre (K:=F.K) (ad i) (o i) (k i)).rows) :=
    unitPay (gn:=fun i=>Chirp.C (n i)) lim N (fun i=>(ad i).room) perm.pack ch
  let r (i:ι) (j:Nat) := pick (n i) ((o i).unpack j)
  let z (i:ι) (j:Nat) := scale i*((1:F.K)+1)^n i*
    Chirp.C (n i) (swapWord (n i) ((o i).unpack j % M (n i)))
  have R : Rank b S g r := exchanged h perm.unpack
  have Z : Gain b S g z :=
    Can.mul ((gainScale small C).transfer (.scan b _)) (coefficient h perm.unpack)
  have q : Paid b S g (fun i=>(post (ad i) (o i) (k i) (scale i)).rows) :=
    unitPay lim (.wc 0) (fun _=>Nat.zero_le _) R Z
  exact serialPay lim p q (fun i=>(charges (ad i) (o i) (k i) (scale i) 1 id).1)

theorem forward [Char0] (lim : Size b S g) (N : b.WordIn S n)
    (ad : ∀ i,Admitted (g i) (n i)) {o : ∀ i,Order (g i)}
    (perm : Addressable b S g o) (k : ι→Nat) (back : Bool) :
    Paid b S g (fun i=>(box (ad i) (o i) (k i)
      (factor ((division (F:=F)).inv 1) back (2*n i))).rows) := by
  refine walshCode lim N ad perm ?_ k
  cases back with
  | false=>exact Can.one
  | true=>
    have H : b.PolyMoves S sc (fun _=>(division (F:=F)).inv 1) := by
      simp only [half]
      have two : b.PolyMoves S sc (fun _=>(2:F.K)) := by
        rw [ofNat_eq_natCast 2,show (2:Nat)=1+1 by rfl,natCast_succ,natCast_one]
        exact Can.add Can.one Can.one
      exact Can.inv two (fun _=>two_ne_zero)
    exact power ((WordIn.wc 2).mul N)
      (lim.fast.mono (fun i=>by have := (ad i).room;omega)) H
#print axioms walshCode
#print axioms forward
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}

open Merge Graph.Signed
section
omit F
def digits (n d : Nat) (f : Nat→Nat) := Port.total n fun j=>f j*2^(j*d)

theorem headDigit (n d : Nat) (f : Nat→Nat) :
    digits (n+1) d f = digits n d (fun j=>f (j+1))*2^d+f 0 := by
  induction n with
  | zero=>simp [digits,Port.total]
  | succ n ih=>
    have step : ∀ k (p : Nat→Nat), digits (k+1) d p = digits k d p+p k*2^(k*d) :=
      fun _ _=>rfl
    rw [step (n+1),ih,step n (fun j=>f (j+1)),Nat.add_mul _ _ (2^d),Nat.succ_mul n d,
      Nat.pow_add,Nat.mul_assoc]
    omega

theorem digitAt {n j d : Nat} {f : Nat→Nat} (lt : j<n)
    (fit : ∀ i,i<n → f i<2^d) :
    digits n d f/2^(j*d)%2^d=f j := by
  induction n generalizing j f with
  | zero=>omega
  | succ n ih=>
    rw [headDigit]
    cases j with
    | zero=>rw [Nat.zero_mul,Nat.pow_zero,Nat.div_one,Port.mod_at _ (fit _ (Nat.succ_pos n))]
    | succ j=>
      rw [Nat.succ_mul,Nat.add_comm (j*d),Nat.pow_add,←Nat.div_div_eq_div_mul,
        Port.div_at _ (fit _ (Nat.succ_pos n))]
      exact ih (Nat.lt_of_succ_lt_succ lt) (fun i hi=>fit (i+1) (Nat.succ_lt_succ hi))

theorem digitsBound {n d : Nat} {f : Nat→Nat} (fit : ∀ i,i<n → f i<2^d) :
    digits n d f<2^(n*d) := by
  induction n generalizing f with
  | zero=>simp [digits,Port.total]
  | succ n ih=>
    rw [headDigit,Nat.succ_mul,Nat.pow_add]
    exact Port.below (ih (fun i hi=>fit (i+1) (Nat.succ_lt_succ hi))) (fit _ (Nat.succ_pos n))

theorem vectorWord {X : Type} (q : Pack X) (n : Nat) (v : Fin n→X) (f : Nat→Nat)
    (e : ∀ j : Fin n, q.put (v j)=f j.val) :
    (q.vector n).put v = digits n q.bits f := by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    rw [headDigit]
    change (q.vector n).put (fun j=>v j.succ)*2^q.bits + q.put (v 0) = _
    rw [e 0,ih _ (fun j=>f (j+1)) (fun j=>e j.succ)]
    rfl

theorem bankWord {X : Type} (q : Codec X) (blank : X) (n d : Nat) (v : Nat→X)
    (e : q.size=2^d) :
    ((Codec.bank q blank n).rank v).val = digits n d (fun j=>(q.rank (v j)).val) := by
  induction n generalizing v with
  | zero=>rfl
  | succ n ih=>
    rw [headDigit]
    change ((Codec.bank q blank n).rank (Codec.tail v)).val*q.size+(q.rank (v 0)).val = _
    rw [ih,←e]
    rfl
end
#print axioms vectorWord
#print axioms digitAt
#print axioms bankWord
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
variable {d : ι→Nat} {f : ι→Nat→Nat}
abbrev Each (b : Bench mode ι) (S n : ι→Nat) (f : ι→Nat→Nat) :=
  (b.scan n).WordIn (fun j=>S j.i) (fun j=>f j.i j.j)

structure Layout (b : Bench mode ι) (S n d : ι→Nat) : Prop where
  count : b.WordIn S n
  fast : Small S n
  unit : Size b S d
  all : Small b.size (fun i=>2^(n i*d i))

theorem Layout.size (h : Layout b S n d) : Size b S (fun i=>n i*d i) :=
  ⟨h.count.mul h.unit.raw,h.fast.mul h.unit.fast,h.all⟩

theorem Layout.lift {κ : Type} {q : Bench mode κ} {u : κ→ι}
    (h : Layout b S n d) (p₀ : q.FreeReads b u) :
    Layout q (fun i=>S (u i)) (fun i=>n (u i)) (fun i=>d (u i)) :=
  ⟨h.count.transfer p₀,h.fast.reindex u,h.unit.transfer p₀,(h.all.reindex u).trans p₀.covers⟩

theorem Layout.base (h : Layout b S n d) :
    (b.scan n).WordIn (fun j=>S j.i) (fun j=>2^(j.j*d j.i)) := by
  have idx := scanIndex h.count
  have r := h.unit.raw.transfer (.scan b n)
  have z (i:During n) := Nat.mul_le_mul_right (d i.i) (Nat.le_of_lt i.hj)
  exact (idx.mul r).twoPow ((h.size.fast.reindex During.i).mono z)
    ((h.all.reindex During.i).mono fun i=>Nat.pow_le_pow_right (by decide) (z i))

theorem extract (h : Layout b S n d) (fit : ∀ i j,j<n i→f i j<2^d i)
    (X : b.WordIn S (fun i=>digits (n i) (d i) (f i))) : Each b S n f :=
  (((X.transfer (.scan b n)).div h.base).residue
    (h.unit.capacity.transfer (.scan b n))).congr fun j=>digitAt j.hj (fit j.i)

theorem sumCode (h : b.WordIn S n) (small : Small S n) (A : Each b S n f)
    (lim : Small b.size (fun i=>Port.total (n i) (f i))) :
    b.WordIn S (fun i=>Port.total (n i) (f i)) := by
  let v i j := Port.total j (f i)
  have r : (b.climbs n w v).FreeReads (b.scan n) id :=
    FreeReads.select (.climbs (t:=w) b n v) Can.second.fst
  refine ⟨loopPoly (t:=w) h small v (Can.wc 0) ?_,lim⟩
  have lb : Small (b.climbs n w v).size (fun j=>v j.i j.j) := by
    refine (lim.reindex During.i).mono ?_
    intro j
    have le := Nat.le_of_lt j.hj
    change Port.total _ _ ≤ Port.total _ _
    rw [←Nat.add_sub_of_le le,Port.total_append]
    exact Nat.le_add_right ..
  exact Can.wadd (PolyMoves.token (t:=w) b n S v) (A.transfer r).dry (lb.add (A.transfer r).small)

theorem packCode (h : Layout b S n d) (fit : ∀ i j,j<n i→f i j<2^d i)
    (X : Each b S n f) :
    b.WordIn S (fun i=>digits (n i) (d i) (f i)) :=
  sumCode h.count h.fast (f:=fun i j=>f i j*2^(j*d i)) (X.mul h.base)
    (h.all.mono fun i=>Nat.le_of_lt (digitsBound (fit i)))

#print axioms extract
#print axioms packCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}

open EntryClock EntryClock.Wiring.Parallel

section
omit F
variable {X : Type}
theorem byIndex (hs : List Nat) (h : hs.Nodup) (f : X → Bool × X) (x : Nat→X)
    (i : Nat) (m : i∈hs) : (together hs f x).2 i=(f (x i)).2 := by
  unfold together
  induction hs generalizing x with
  | nil=>contradiction
  | cons j hs ih=>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    rw [signedList]
    dsimp only
    rcases List.mem_cons.mp m with eq|mem
    · subst j
      rw [signedList_out _ _ _ _ no,put,ite_eq_left rfl]
    · rw [ih rest _ mem,put,ite_eq_right (by intro e;subst i;contradiction)]

theorem byCount (hs : List Nat) (h : hs.Nodup) (f : X → Bool × X) (x : Nat→X) :
    (together hs f x).1.toNat = (hs.map (fun i=>(f (x i)).1.toNat)).sum%2 := by
  unfold together
  induction hs generalizing x with
  | nil=>rfl
  | cons j hs ih=>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    rw [signedList,List.map_cons,List.sum_cons]
    dsimp only
    have w : ∀ u v : Bool, (u ^^ v).toNat=(u.toNat+v.toNat)%2 :=
      by intro u v;cases u<;>cases v<;>rfl
    rw [w,ih rest,Nat.add_mod_mod]
    have eq : hs.map (fun i=>(f (put x j (f (x j)).2 i)).1.toNat) =
        hs.map (fun i=>(f (x i)).1.toNat) := by
      refine List.map_congr_left ?_
      intro i hi
      rw [put,ite_eq_right (by intro e;subst i;contradiction)]
    rw [eq]

theorem sumMap (f : Nat→Nat) (n : Nat) :
    ((List.range' 0 n).map f).sum=Port.total n f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range'_1_concat,List.map_append,List.sum_append,ih,Port.total]
    simp

theorem fromBits (f : Nat→Bool) (n : Nat) :
    Port.total n (fun i=>(f i).toNat) ≤ n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [Port.total]
    cases f n <;> simp <;> omega

theorem revCount (n : Nat) (f : X → Bool × X) (x : Nat→X) :
    (together (List.range' 0 n).reverse f x).1.toNat =
      Port.total n (fun i=>(f (x i)).1.toNat)%2 := by
  rw [byCount _ (List.pairwise_reverse.mpr ((List.nodup_range' 1).imp (fun h=>Ne.symm h))),List.map_reverse,
    List.sum_reverse,sumMap]

theorem fwdCount (n : Nat) (f : X → Bool × X) (x : Nat→X) :
    (together (List.range' 0 n) f x).1.toNat =
      Port.total n (fun i=>(f (x i)).1.toNat)%2 := by
  rw [byCount _ (List.nodup_range' 1),sumMap]

theorem eachIndex (n : Nat) (f : X → Bool × X) (x : Nat→X)
    (i : Nat) (lt : i<n) :
    (together (List.range' 0 n).reverse f x).2 i=(f (x i)).2 :=
  byIndex _ (List.pairwise_reverse.mpr ((List.nodup_range' 1).imp (fun h=>Ne.symm h))) _ _ _
    (List.mem_reverse.mpr (List.mem_range'.mpr ⟨i,lt,by simp⟩))
end

theorem parityCode (N : b.WordIn S n) (h : Small S n)
    {f : ι→Nat→Bool} (test : Each b S n (fun i j=>(f i j).toNat)) :
    b.WordIn S (fun i=>Port.total (n i) (fun j=>(f i j).toNat)%2) :=
  (sumCode N h test (N.small.mono (fun i=>fromBits (f i) (n i)))).residue (.wc 2)

theorem signedGain {f : ι→Bool} (test : b.WordIn S (fun i=>(f i).toNat)) :
    b.PolyMoves S sc (fun i=>if f i then -1 else 1) := by
  have neg : b.PolyMoves S sc (fun _=>-1) :=
    (Can.sub (Can.zero (cl:=.scalar)) Can.one).congr fun _=>zero_sub _
  refine (PolyCan.branch test.dry Can.one neg).congr ?_
  intro i
  cases f i <;> rfl

#print axioms revCount
#print axioms parityCode
#print axioms signedGain
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
open EntryClock.Wiring.Parallel Merge
variable {X : ι→Type} {P : ∀ i,Pack (X i)} {f : ∀ i,Nat→X i}

abbrev BitIn (b : Bench mode ι) (S : ι→Nat) (f : ι→Bool) :=
  b.WordIn S (fun i=>(f i).toNat)
theorem bx {u v : ι→Bool} (U : BitIn b S u) (V : BitIn b S v) :
    BitIn b S (fun i=>u i ^^ v i) :=
  ((U.add V).residue (.wc 2)).congr fun i=>by dsimp only;cases u i <;> cases v i <;> rfl
theorem ba {u v : ι→Bool} (U : BitIn b S u) (V : BitIn b S v) :
    BitIn b S (fun i=>u i && v i) :=
  (U.mul V).congr fun i=>by dsimp only;cases u i <;> cases v i <;> rfl
theorem bn {u : ι→Bool} (U : BitIn b S u) :
    BitIn b S (fun i=> !(u i)) :=
  ((WordIn.wc 1).sub U).congr fun i=>by dsimp only;cases u i <;> rfl

def raw {Y : Type} (q : Pack Y) (m : Nat) (z : Nat→Y) :=
  (q.vector m).put (fun j=>z j.val)

theorem unpack (h : Layout b S n (fun i=>(P i).bits))
    (A : b.WordIn S (fun i=>raw (P i) (n i) (f i))) :
    Each b S n (fun i j=>(P i).put (f i j)) := by
  refine extract h (fun i _ _=>(P i).bound _) ?_
  exact A.congr fun i=>vectorWord _ _ _ _ (fun _=>rfl)

theorem repack (h : Layout b S n (fun i=>(P i).bits))
    (A : Each b S n (fun i j=>(P i).put (f i j))) :
    b.WordIn S (fun i=>raw (P i) (n i) (f i)) := by
  have fit : ∀ i j,j<n i→(P i).put (f i j)<2^(P i).bits := fun _ _ _=>Pack.bound _ _
  exact (packCode h fit A).congr fun i=>(vectorWord (P i) (n i) (fun j=>f i j.val) (fun j=>(P i).put (f i j)) (fun _=>rfl)).symm

theorem bitSplit {u : ι→Bool} {x : ∀ i,X i}
    (h : Size b S (fun i=>(P i).bits))
    (A : b.WordIn S (fun i=>(Pack.bit.pair (P i)).put (u i,x i))) :
    BitIn b S u ∧ b.WordIn S (fun i=>(P i).put (x i)) :=
  ⟨(A.div h.capacity).congr fun i=>Port.div_at _ ((P i).bound _),
    (A.residue h.capacity).congr fun i=>Port.mod_at _ ((P i).bound _)⟩

theorem bitSame {u : ι→Bool} {x : ∀ i,X i}
    (h : Size b S (fun i=>(P i).bits)) (H : BitIn b S u)
    (A : b.WordIn S (fun i=>(P i).put (x i))) :
    b.WordIn S (fun i=>(Pack.bit.pair (P i)).put (u i,x i)) :=
  (H.mul h.capacity).add A

theorem bitBatch {p : ι→Nat→Bool} {x : ∀ i,Nat→X i}
    (h : Layout b S n (fun i=>(Pack.bit.pair (P i)).bits))
    (A : b.WordIn S (fun i=>raw (Pack.bit.pair (P i)) (n i) (fun j=>(p i j,x i j)))) :
    Each b S n (fun i j=>(p i j).toNat) ∧ Each b S n (fun i j=>(P i).put (x i j)) := by
  have l := h.unit.smaller (h.unit.raw.sub (.wc 1) |>.congr
    (y:=fun i=>(P i).bits) (fun _=>Nat.add_sub_cancel_left _ _)) (fun _=>Nat.le_add_left ..)
  exact bitSplit (P:=fun j:During n=>P j.i) (u:=fun j:During n=>p j.i j.j) (x:=fun j:During n=>x j.i j.j)
    (l.transfer (.scan b n)) (unpack h A)

#print axioms repack
#print axioms bitBatch
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
open EntryClock EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open Graph.Signed
set_option synthInstance.maxSize 512

def page {v : Instance F.K} (q : Nat) (x : v.Strip) :=
  digits q 1 (fun j=>(x j).1.toNat)
def reg {v : Instance F.K} (q : Nat) (x : v.Strip) :=
  digits q v.bits (fun j=>(x j).2.val)

theorem pageLt {v : Instance F.K} (q : Nat) (x : v.Strip) : page q x < 2^q := by
  have h : ∀ i,i<q→(x i).1.toNat<2^1 := fun i _=>by cases (x i).1 <;> decide
  simpa only [Nat.mul_one,page] using digitsBound h

theorem regLt {v : Instance F.K} (q : Nat) (x : v.Strip) : reg q x < 2^(q*v.bits) :=
  digitsBound (fun i _=>(x i).2.isLt)

theorem slotEq (v : Instance F.K) (h i : Nat) (x : v.Strip) (hp : 0<v.b) :
    physicalSlot v h i x =
    (i*2^(2^h)+page (2^h) x)*2^((2^h)*v.bits)+reg (2^h) x := by
  have s : (Codec.regs (2^h) (Raw.width v.bits)).size = 2^((2^h)*v.bits) := by
    rw [Codec.regs,Codec.bank_size]
    change (2^(4*Raw.width v.bits))^(2^h)=_
    rw [v.exactNibble hp,←Nat.pow_mul,Nat.mul_comm]
  have pr : ((Codec.word (2^h)).rank (fun j=>(x j).1)).val = page (2^h) x := by
    rw [Codec.word,bankWord Codec.bit false _ 1 _ rfl]
    apply Port.total_congr
    intro j _
    dsimp only
    cases (x j).1 <;> rfl
  have rr : ((Codec.regs (2^h) (Raw.width v.bits)).rank
      (fun j=>(x j).2.val)).val = reg (2^h) x := by
    rw [Codec.regs,bankWord (d:=v.bits) (e:=by
      change 2^(4*Raw.width v.bits)=_;rw [v.exactNibble hp])]
    apply Port.total_congr
    intro j _
    change ((x j).2.val%2^(4*Raw.width v.bits))*_ = _
    rw [v.exactNibble hp,Nat.mod_eq_of_lt (x j).2.isLt]
  simp only [physicalSlot,trackSize _ _ hp,trackBits,Nat.mul_add,Nat.mul_one,Nat.pow_add]
  simp only [fixedChart,Codec.pair,unpackStrip,pr,rr,s]
  rw [←Nat.mul_assoc,Nat.add_mul]
  omega
theorem pageRead (v : Instance F.K) (h i : Nat) (hp : 0<v.b) :
    i/2^((2^h)*v.bits)%2^(2^h) = page (2^h) (read v h i) := by
  have s := unpad v h hp i
  rw [slotEq _ _ _ _ hp] at s
  exact (congrArg (fun j=>j/2^((2^h)*v.bits)%2^(2^h)) s.symm).trans
    (by rw [Port.div_at _ (regLt ..),Port.mod_at _ (pageLt ..)])

theorem regRead (v : Instance F.K) (h i : Nat) (hp : 0<v.b) :
    i%2^((2^h)*v.bits) = reg (2^h) (read v h i) := by
  have s := unpad v h hp i
  rw [slotEq _ _ _ _ hp] at s
  exact (congrArg (fun j=>j%2^((2^h)*v.bits)) s.symm).trans (Port.mod_at _ (regLt ..))

#print axioms pageRead
#print axioms regRead
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
open EntryClock EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open Graph.Signed
set_option synthInstance.maxSize 512
open EntryClock.Wiring.Parallel

structure StripSize (b : Bench mode ι) (S : ι→Nat) (v : ι→Instance F.K) (h : ι→Nat) : Prop where
  positive : ∀ i,0<(v i).b
  page : Layout b S (fun i=>2^h i) (fun _=>1)
  reg : Layout b S (fun i=>2^h i) (fun i=>(v i).bits)
variable {h : ι→Nat} {v : ι→Instance F.K} {f : ∀ i,Change (v i)}
def Works (b : Bench mode ι) (S : ι→Nat) (v : ι→Instance F.K) (f : ∀ i,Change (v i)) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_t : c.FreeReads b u) (x : ∀ j,Digit (v (u j))),
    BitIn c (fun j=>S (u j)) (fun j=>(x j).1) →
    c.WordIn (fun j=>S (u j)) (fun j=>(x j).2.val) →
    BitIn c (fun j=>S (u j)) (fun j=>(f (u j) (x j)).1) ∧
    BitIn c (fun j=>S (u j)) (fun j=>(f (u j) (x j)).2.1) ∧
    c.WordIn (fun j=>S (u j)) (fun j=>(f (u j) (x j)).2.2.val)

theorem StripSize.pow (s : StripSize b S v h) :
    b.WordIn S (fun i=>2^(2^h i)) :=
  s.page.size.capacity.congr fun i=>by rw [Nat.mul_one]

theorem StripSize.source (s : StripSize b S v h) (Y : b.WordIn S y) :
    Each b S (fun i=>2^h i) (fun i j=>((read (v i) (h i) (y i) j).1).toNat) ∧
    Each b S (fun i=>2^h i) (fun i j=>(read (v i) (h i) (y i) j).2.val) := by
  refine ⟨extract s.page ?_ ?_,extract s.reg (fun _ _ _=>Fin.isLt _) ?_⟩
  · intro i j _
    cases (read (v i) (h i) (y i) j).1 <;> decide
  · exact ((Y.div s.reg.size.capacity).residue s.pow).congr
      (fun i=>pageRead _ _ _ (s.positive i))
  · exact (Y.residue s.reg.size.capacity).congr (fun i=>regRead _ _ _ (s.positive i))

theorem StripSize.lift {κ : Type} {c : Bench mode κ} {u : κ→ι}
    (s : StripSize b S v h) (t : c.FreeReads b u) :
    StripSize c (fun j=>S (u j)) (fun j=>v (u j)) (fun j=>h (u j)) :=
  ⟨fun j=>s.positive (u j),s.page.lift t,s.reg.lift t⟩

theorem StripSize.target (s : StripSize b S v h) (Y : b.WordIn S y)
    (X : ∀ i,(v i).Strip)
    (P : Each b S (fun i=>2^h i) (fun i j=>(X i j).1.toNat))
    (R : Each b S (fun i=>2^h i) (fun i j=>(X i j).2.val)) :
    b.WordIn S (fun i=>physicalSlot (v i) (h i) (y i/(fixedChart (v i) (h i)).size) (X i)) := by
  have A := s.reg.size.capacity
  have pp := packCode s.page (f:=fun i j=>(X i j).1.toNat)
    (fun i j _=>by cases (X i j).1 <;> decide) P
  have rr := packCode s.reg (f:=fun i j=>(X i j).2.val) (fun _ _ _=>Fin.isLt _) R
  have total : b.WordIn S (fun i=>(fixedChart (v i) (h i)).size) :=
    (s.pow.mul A).congr fun i=>by
      rw [trackSize _ _ (s.positive i),trackBits,Nat.mul_add,Nat.mul_one,Nat.pow_add]
  exact (((((Y.div total).mul s.pow).add pp).mul A).add rr).congr fun i=>
    (slotEq _ _ _ _ (s.positive i)).symm

theorem walk (lim : Size b S g) (s : StripSize b S v h) (w : Works b S v f)
    (room : ∀ i,trackBits (v i) (h i) ≤ g i) :
    Paid b S g (fun i=>(Track.signBox (v i) (h i) (g i) (s.positive i) (room i) (f i)).rows) := by
  let n (j:Lane g) := 2^h j.i
  let c := b.scan (fun i=>2^g i)
  let L := FreeReads.scan b (fun i=>2^g i)
  let a (j:Lane g) := read (v j.i) (h j.i) j.j
  let t (j:Lane g) := Track.signs (v j.i) (h j.i) (f j.i) (a j)
  have sz := s.lift L
  obtain ⟨Y,Z⟩ := sz.source (scanIndex lim.capacity)
  obtain ⟨neg,p₁,r⟩ := w ((FreeReads.scan c n).next L) (fun d=>a d.i d.j) Y Z
  have e (d:During n) : (t d.i).2 d.j=(f d.i.i (a d.i d.j)).2 :=
    byIndex _ (List.nodup_range' 1) _ _ _ (List.mem_range'.mpr ⟨d.j,d.hj,by simp⟩)
  have root := sz.target (scanIndex lim.capacity) (fun j=>(t j).2)
    (p₁.congr (fun d=>congrArg (fun x=>x.1.toNat) (e d).symm))
    (r.congr (fun d=>congrArg (fun x=>x.2.val) (e d).symm))
  have coeff : BitIn c (fun j=>S j.i) (fun j=>(t j).1) :=
    (parityCode sz.page.count sz.page.fast
      (f:=fun j u=>(f j.i (a j u)).1) neg).congr (fun _=>(fwdCount ..).symm)
  exact unitPay (rk:=fun i=>slotFrom (v i) (h i) (fun z=>(Track.signs (v i) (h i) (f i) z).2))
    (gn:=fun i k=>if (Track.signs (v i) (h i) (f i) (read (v i) (h i) k)).1 then -1 else 1)
    lim (.wc 0) (fun _=>Nat.zero_le _) root (signedGain coeff)

#print axioms walk
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock.EarlyWalsh Window Chirp
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z : ι→Nat}
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
noncomputable section
variable {g k : ι→Nat}
open EntryClock EntryClock.Wiring EntryClock.Wiring.Parallel Merge

omit F in
theorem parityEq {X : Type} (u : Nat→Bool × X) (n : Nat) :
    (Column.parityBit (List.range' 0 n).reverse u).toNat =
      Port.total n (fun j=>(u j).1.toNat)%2 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have w : ∀ a b : Bool, (a ^^ b).toNat=(a.toNat+b.toNat)%2 :=
      by intro a b;cases a<;>cases b<;>rfl
    simp only [Column.parityBit,List.range'_1_concat,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,Nat.zero_add,
      List.foldr_cons,Port.total] at ih ⊢
    rw [w,ih,Nat.add_mod_mod,Nat.add_comm]

variable {m U G : ι→Nat} {r : ∀ i,Forest F.K (2^m i) (8*m i+8) 8}

theorem privateRead (l : Layout b S U (fun i=>
      (Pack.bit.pair ((Pack.bit.pair (r i).pack).vector (G i))).bits))
    (x : ∀ i, Addr (r i) (U i) (G i)) (X : b.WordIn S (fun i=>(x i).val)) :
    BitIn b S (fun i=>upperParity (r i) (U i)
      (unpackAt (r i) (U i) (G i) (x i))) := by
  let a i := unpackAt (r i) (U i) (G i) (x i)
  let q i := (Pack.bit.pair (r i).pack).vector (G i)
  have y : b.WordIn S (fun i=>raw (Pack.bit.pair (q i)) (U i)
      (fun j=>((a i j).1,fun k:Fin (G i)=>(a i j).2 k.val))) := by
    exact X.congr fun i=>(congrArg Fin.val (put_get _ _ _ (x i))).symm
  have bits := (bitBatch (P:=q) (p:=fun i j=>(a i j).1)
    (x:=fun i j (k:Fin (G i))=>(a i j).2 k.val) l y).1
  exact (parityCode l.count l.fast (f:=fun i j=>(a i j).1) bits).congr
    fun i=>(parityEq (a i) (U i)).symm

#print axioms parityEq
#print axioms privateRead
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section

open EntryClock.Wiring.Parallel
variable {v : ι→Instance F.K} {h : ι→Nat}
def four {X : Type} (k : Nat) (c : X→Bool) : Bool × X → Bool × Bool × X :=
  match k with
  | 0=>first c
  | 1=>back c
  | 2=>fore c
  | _=>last c

theorem fourCode {x u : ι→Bool} (k : Nat) (Y : BitIn b S x) (U : BitIn b S u) :
    BitIn b S (fun i=>(four k id (x i,u i)).1) ∧
    BitIn b S (fun i=>(four k id (x i,u i)).2.1) := by
  match k with
  | 0=>exact ⟨bx Y (ba Y U),Y⟩
  | 1=>exact ⟨bx U (bn Y),bn Y⟩
  | 2=>exact ⟨bx Y U,bn Y⟩
  | _+3=>exact ⟨ba Y U,bn Y⟩

theorem fourValues {X : ι→Type} (k : Nat) (c : ∀ i,X i→Bool) {x : ∀ i,Bool × X i}
    (Y : BitIn b S (fun i=>(x i).1)) (U : BitIn b S (fun i=>c i (x i).2)) :
    BitIn b S (fun i=>(four k (c i) (x i)).1) ∧
    BitIn b S (fun i=>(four k (c i) (x i)).2.1) ∧
    (∀ i,(four k (c i) (x i)).2.2=(x i).2) := by
  have a := fourCode k Y U
  match k with
  | 0 | 1 | 2 | _+3=>exact ⟨a.1,a.2,fun _=>rfl⟩

def UpperBits (v : Instance F.K) :=
  (Pack.bit.pair ((Pack.bit.pair v.forest.pack).vector v.G)).bits

theorem pageChange (k : Nat)
    (h : Layout b S (fun i=>(v i).U) (fun i=>UpperBits (v i))) :
    Works b S v (fun i=>four k (privateSign (v i))) := by
  intro κ c u t x P R
  have z := privateRead (m:=fun j=>(v (u j)).m) (r:=fun j=>(v (u j)).forest)
    (U:=fun j=>(v (u j)).U) (G:=fun j=>(v (u j)).G)
    (h.lift t) (fun j=>(x j).2) R
  obtain ⟨a,e,l⟩ := fourValues k (fun j=>privateSign (v (u j))) (x:=x) P z
  exact ⟨a,e,R.congr (fun j=>congrArg Fin.val (l j).symm)⟩

theorem pageBox (k : Nat) (lim : Size b S g)
    (s : StripSize b S v h) (l : Layout b S (fun i=>(v i).U) (fun i=>UpperBits (v i)))
    (room : ∀ i,trackBits (v i) (h i) ≤ g i) :
    Paid b S g (fun i=>(Track.signBox (v i) (h i) (g i) (s.positive i)
      (room i) (four k (privateSign (v i)))).rows) :=
  walk lim s (pageChange k l) room

#print axioms pageBox
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section

def bits (m : Nat) := (2^(8*m)*256-1)/255
theorem forestDigits {t : F.K} (e : t+t=1) (low : Low) (m : Nat) :
    (Forest.tree e low m).pack.bits*255+1=2^(8*m)*256 := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    have s := congrArg (fun a : Atom F.K=>a.pack.bits) (succ_eq e low m)
    have d : (Forest.tree e low (m+1)).pack.bits=1+256*(Forest.tree e low m).pack.bits := by
      change (image (Forest.tree e low (m+1))).pack.bits=_
      rw [s]
      simp only [image,eight,Forest.branch,Forest.double,Pack.pair,Pack.double,Pack.bit]
      omega
    rw [d,Nat.mul_succ 8 m,Nat.pow_add]
    rw [show 2^8=256 by rfl]
    omega

theorem countDigits {t : F.K} (e : t+t=1) (low : Low) (m : Nat) :
    (Forest.tree e low m).pack.bits=bits m := by
  unfold bits
  rw [←forestDigits e low m,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide)]

open Query Emit
abbrev tray := p keyTy Stage.tagTy
def base (mode : Bool) (j : ι→Domain) (tag : ι→Stage.Tag) : Bench mode ι :=
  ⟨fun i=>N (j i),tray,fun i=>(key (j i).val,Stage.encode (heightIndex (level (j i))) (tag i))⟩
def core (mode : Bool) (j : ι→Domain) (tag : ι→Stage.Tag) : Bench mode ι :=
  ⟨fun i=>activeSpan (j i),tray,(base mode j tag).env⟩

variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "T" => core mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "L" => fun i=>level (j i)

theorem keyAxis : Planner.Axis (T) (L) := by
  have fit (i:ι) : (j i).val.g ≤ activeSpan (j i) :=
    Nat.le_trans (Nat.le_of_eq (dy _).symm) (Global.wide (s:=level (j i)) (by have := large (j i);omega))
  have word : (T).PolyWord (fun i=>(j i).val.g) :=
    ⟨Can.first.snd,(Small.self _).mono fit⟩
  exact Planner.axisCode word fit (fun i=>by rw [←dy];exact Nat.two_pow_pos _)

theorem intoBase (v : (T).PolyWord n) : (B).WordIn (U) n :=
  let proj : (B).FreeReads (T) id := ⟨Can.id,smallActive.reindex j⟩
  v.transfer proj

theorem initialSize : Size (B) (U) (fun i=>Meter.g (level (j i))) := by
  refine ⟨intoBase j tag (keyAxis j tag).g,(smallG.reindex j).mono ?_,
    (smallSpan.reindex j).mono ?_⟩
  · exact fun i=>Nat.le_of_eq (dy (j i))
  · exact fun i=>by rw [dy];exact Nat.le_refl _

#print axioms countDigits
#print axioms initialSize
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section

variable {d : ι→Nat} {v : ι→Instance F.K} {h : ι→Nat}

theorem arrange (lim : Size b S g) (N : b.WordIn S n) (D : b.WordIn S d)
    (pn : ∀ i,0<n i) (pd : ∀ i,0<d i) (room : ∀ i,n i*d i≤g i) : Layout b S n d := by
  have cn (i:ι) := Nat.le_trans (Nat.le_mul_of_pos_right _ (pd i)) (room i)
  have cd (i:ι) := Nat.le_trans (Nat.le_mul_of_pos_left _ (pn i)) (room i)
  exact ⟨N,lim.fast.mono cn,lim.smaller D cd,(lim.smaller (N.mul D) room).room⟩

def GuardBits (v : Instance F.K) := (Pack.bit.pair v.forest.pack).bits

structure ShapeFacts (b : Bench mode ι) (S g h : ι→Nat) (v : ι→Instance F.K) : Prop where
  size : Size b S g
  room : ∀ i,trackBits (v i) (h i) ≤ g i
  strip : StripSize b S v h
  page : Layout b S (fun i=>(v i).U) (fun i=>UpperBits (v i))
  guard : Layout b S (fun i=>(v i).G) (fun i=>GuardBits (v i))

theorem buildShape (lim : Size b S g)
    (room : ∀ i,trackBits (v i) (h i) ≤ g i)
    (pos : ∀ i,0<(v i).b) (N : b.WordIn S (fun i=>2^h i))
    (U : b.WordIn S (fun i=>(v i).U)) (G : b.WordIn S (fun i=>(v i).G))
    (T : b.WordIn S (fun i=>(v i).forest.pack.bits)) :
    ShapeFacts b S g h v := by
  have A : b.WordIn S (fun i=>GuardBits (v i)) := (WordIn.wc 1).add T
  have D : b.WordIn S (fun i=>UpperBits (v i)) :=
    ((WordIn.wc 1).add (G.mul A)).congr fun _=>by simp only [UpperBits,Pack.pair,Pack.width];rfl
  have W (i:ι) : (v i).bits=(v i).U*UpperBits (v i) := Pack.width _ _
  have W' (i:ι) : UpperBits (v i)=1+(v i).G*GuardBits (v i) := by
    simp only [UpperBits,Pack.pair,Pack.width];rfl
  have T₀ := (U.mul D).congr (y:=fun i=>(v i).bits) fun i=>(W i).symm
  have R (i:ι) : 2^h i + 2^h i*(v i).bits ≤ g i := by
    have r := room i
    rw [trackBits,Nat.mul_add,Nat.mul_one] at r
    exact r
  have L (i:ι) : (v i).bits ≤ g i :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_trans (Nat.le_add_left ..) (R i))
  have L' (i:ι) : UpperBits (v i) ≤ g i := by
    have a := L i
    rw [W] at a
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) a
  have pd (i:ι) : 0<UpperBits (v i) := by rw [W'];exact Nat.add_pos_left Nat.zero_lt_one _
  refine ⟨lim,room,⟨pos,arrange lim N (.wc 1) (fun _=>Nat.two_pow_pos _) (fun _=>by decide) ?_,
      arrange lim N T₀ (fun _=>Nat.two_pow_pos _) ?_ (fun i=>Nat.le_trans (Nat.le_add_left ..) (R i))⟩,
    arrange lim U D (fun _=>Nat.two_pow_pos _) pd ?_,
    arrange lim G A (fun _=>Nat.two_pow_pos _) (fun _=>Nat.add_pos_left Nat.zero_lt_one _) ?_⟩
  · intro i; rw [Nat.mul_one];exact Nat.le_trans (Nat.le_add_right ..) (R i)
  · intro i;rw [W];exact Nat.mul_pos (Nat.two_pow_pos _) (pd i)
  · intro i;rw [←W];exact L i
  · intro i;have t := L' i;rw [W'] at t;exact Nat.le_trans (Nat.le_add_left ..) t

#print axioms buildShape
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

def word {a d : Nat} (r : Forest F.K a d k) (x : Nat) := r.w (r.pack.get x)
def bank {a d : Nat} (r : Forest F.K a d k) : (Ty.a w).Cell :=
  Tape.tab (2^r.pack.bits) (word r)

structure Ready (b : Bench mode ι) (r : ∀ i, Forest F.K (t i) (s i) k) : Prop where
  cap : b.PolyWord (fun i=>2^(r i).pack.bits)
  read : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {x : κ→Nat},
    c.PolyReads b u → c.PolyWord x → (∀ j, x j < 2^(r (u j)).pack.bits) →
    c.PolyWord (fun j=>word (r (u j)) (x j))

namespace Ready
variable {r : ∀ i,Forest F.K (t i) (s i) k}
theorem tab (a : Ready b r) : b.Computes (.a w) (fun i=>bank (r i)) :=
  Bench.tab (t:=w) a.cap (fun i=>word (r i))
    (a.read (.scan b _) (Bench.scanIndex a.cap) (fun j=>j.hj)).dry

theorem load (z : b.Computes (.a w) (fun i=>bank (r i)))
    (size : b.PolyWord (fun i=>2^(r i).pack.bits))
    (bound : Small b.size n) (lim : ∀ i,(r i).Below (n i)) : Ready b r := by
  refine ⟨size,?_⟩
  intro κ c u x link X hx
  exact ⟨(Can.look (pull link z) X.dry).congr fun j=>by
      rw [bank,Tape.look_tab,ite_eq_left (hx j)],
    ((bound.reindex u).trans link.size).mono fun j=>lim _ _⟩

theorem twice {z : ∀ i,Forest F.K (t i) (s i) (k+1)}
    (a : Ready b z) : Ready b (fun i=>(z i).double) := by
  refine ⟨(a.cap.mul a.cap).congr (fun i=>(Nat.pow_add ..).symm),?_⟩
  intro κ c u x link X hx
  have d := draw link a.cap
  have h (i:κ) : x i / 2^(z (u i)).pack.bits < 2^(z (u i)).pack.bits := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←Nat.pow_add];exact hx i
  exact (a.read link (X.residue d) (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _))).add
    (a.read link (X.div d) h)

theorem group {z : ∀ i,Forest F.K (t i) (s i) 8} (a : Ready b z) :
    Ready b (fun i=>eight (z i)) :=
  a.twice.twice.twice.twice.twice.twice.twice.twice

theorem seed : Ready b (fun _=>Forest.seed (K:=F.K)) := by
  refine ⟨.wc 2,?_⟩
  intro κ c u x link X hx
  refine X.congr ?_
  intro j
  have e : x j<2 := hx j
  have t : x j=0 ∨ x j=1 := by omega
  rcases t with v|v <;> rw [v] <;> rfl

#print axioms load
#print axioms group
end Ready

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

namespace Ready
variable {r : ∀ i,Forest F.K (t i) (s i) 0} {a : F.K}
theorem branch (e : a+a=1) {l : ι→Bool}
    (p : Ready b r) (h : b.PolyWord (fun i=>(l i).toNat)) (q : b.PolyWord t) :
    Ready b (fun i=>(r i).branch e (l i)) := by
  refine ⟨((WordIn.wc 2).mul p.cap).congr (fun i=>(Nat.pow_add 2 1 (r i).pack.bits).symm),?_⟩
  intro κ c u x link X hx
  have d := draw link p.cap
  have flag := X.div d
  have old := p.read link (X.residue d) (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _))
  have win := (WordIn.wc 2).mul (draw link q)
  have pay := PolyCan.branch flag.dry (Can.wc 0) win.dry
  have z := PolyCan.branch (draw link h).dry old.dry pay
  have same (j:κ) :
      (if (l (u j)).toNat=0 then word (r (u j)) (x j%2^(r (u j)).pack.bits)
        else if x j/2^(r (u j)).pack.bits=0 then 0 else 2*t (u j)) =
      word ((r (u j)).branch e (l (u j))) (x j) := by
    have g : x j / 2^(r (u j)).pack.bits < 2 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      exact Nat.lt_of_lt_of_eq (hx j) (Nat.pow_add 2 1 (r (u j)).pack.bits)
    have v : x j / 2^(r (u j)).pack.bits=0 ∨ x j / 2^(r (u j)).pack.bits=1 := by
      generalize x j / 2^(r (u j)).pack.bits=z at *;omega
    simp only [word,Forest.branch,Pack.pair,Pack.bit]
    rcases v with v|v <;> rw [v] <;> cases l (u j) <;> rfl
  refine ⟨z.congr same,(old.small.add win.small).mono ?_⟩
  intro j
  rw [←same]
  split <;> try split
  all_goals omega

theorem changeTree {t' s' : ι→Nat}
    {r : ∀ i,Forest F.K (t i) (s i) 8} {r' : ∀ i,Forest F.K (t' i) (s' i) 8}
    (p : Ready b r)
    (same : ∀ i,(r i).pack.bits = (r' i).pack.bits)
    (val : ∀ i x, word (r i) x = word (r' i) x) : Ready b r' := by
  refine ⟨p.cap.congr (fun i=>by rw [same]),?_⟩
  intro κ c u x f X hx
  exact (p.read f X (fun j=>by rw [same];exact hx j)).congr fun _=>val _ _

theorem transport {p q p' q' : Nat} {r : Forest F.K p q 8} {r' : Forest F.K p' q' 8}
    (ht : p=p') (hs : q=q') (h : HEq r' r) :
    r.pack.bits=r'.pack.bits ∧ ∀ x,word r x=word r' x := by
  subst p' q'
  rw [eq_of_heq h]
  exact ⟨rfl,fun _=>rfl⟩

theorem next (e : a+a=1) (l : Nat→Bool) (j : Nat) :
    let f := (eight (Forest.tree e l j)).branch e (l (j+1))
    let t := Forest.tree e l (j+1)
    f.pack.bits=t.pack.bits ∧ ∀ x,word f x=word t x := by
  intro f z
  unfold z
  rw [Forest.tree]
  refine transport (by rw [Nat.pow_succ,Nat.mul_comm]) (by omega) ?_
  exact HEq.trans (Forest.back _ _) (HEq.trans (Forest.back _ _) (Forest.back _ _))

theorem succ (e : a+a=1) {l : ι→Nat→Bool}
    (p : Ready b (fun i=>Forest.tree e (l i) (m i)))
    (h : b.PolyWord (fun i=>(l i (m i+1)).toNat)) (q : b.PolyWord (fun i=>2^m i)) :
    Ready b (fun i=>Forest.tree e (l i) (m i+1)) :=
  (p.group.branch e h q).changeTree (fun i=>(next e (l i) (m i)).1)
    (fun i=>(next e (l i) (m i)).2)
#print axioms succ
end Ready

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

variable {a : F.K} {l : ι→Nat→Bool}
theorem below (e : a+a=1) (l : Nat→Bool) (m : Nat) :
    (Forest.tree e l m).Below (2^(8*m)) := by
  intro x
  refine Nat.le_trans (Forest.ceiling e l m x) ?_
  rw [←Forest.lastPrice l m]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

omit F in
theorem treeMono {i j : Nat} (h : i≤j) : treeWord i ≤ treeWord j :=
  Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))) _)

theorem scoreTable (e : a+a=1)
    (M : b.PolyWord m)
    (wide : b.PolyWord (fun i=>2^(8*m i)))
    (sz : Small b.size (fun i=>2^treeWord (m i)))
    (V : b.Computes (.a w) (fun i=>Tape.tab (m i) (fun j=>(l i (j+1)).toNat))) :
    Ready b (fun i=>Forest.tree e (l i) (m i)) := by
  have d : b.PolyWord (fun i=>treeWord (m i)) :=
    (((WordIn.wc 256).mul wide).sub (.wc 1)).div (.wc 255)
  refine Ready.load (n:=fun i=>2^(8*m i)) ?_
    ((d.pow2 sz).congr (fun _=>by rw [treeBits])) wide.small
    (fun i=>below e (l i) (m i))
  let state i j := bank (Forest.tree e (l i) j)
  refine Bench.loop (t:=.a w) M state Ready.seed.tab ?_
  let T := b.climbs m (.a w) state
  have J : T.PolyWord (fun j=>j.j) := Bench.climbIndex (t:=.a w) M state
  have S := FreeReads.climbs (t:=.a w) b m state
  have bit : T.PolyWord (fun j=>(l j.i (j.j+1)).toNat) :=
    ⟨((PolyMoves.transfer V S).look J.dry).congr (fun j=>by
        rw [Tape.look_tab,ite_eq_left j.hj]),
      (Small.const _ 1).mono fun j=>by cases l j.i (j.j+1) <;> decide⟩
  have max8 : Small T.size (fun j=>2^(8*j.j)) :=
    (wide.small.reindex During.i).mono fun j=>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt j.hj))
  have p8 := ((WordIn.wc 8).mul J).pow2 max8
  have prev : T.PolyWord (fun i=>treeWord i.j) :=
    (((WordIn.wc 256).mul p8).sub (.wc 1)).div (.wc 255)
  have cap := prev.pow2 ((sz.reindex During.i).mono fun j=>
    Nat.pow_le_pow_right (by decide) (treeMono (Nat.le_of_lt j.hj)))
  have read : Ready T (fun j=>Forest.tree e (l j.i) j.j) :=
    Ready.load (n:=fun j=>2^(8*j.j))
      (PolyMoves.token (t:=.a w) b m b.size state)
      (cap.congr (fun _=>by rw [treeBits])) max8 (fun j=>below e (l j.i) j.j)
  have p := J.pow2 (max8.mono fun j=>Nat.pow_le_pow_right (by decide) (by omega))
  exact (read.succ e bit p).tab
#print axioms scoreTable

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Wrap EntryClock.Wiring

omit F in
theorem partialSum (f : Nat→Nat) (n y : Nat) (h : ∀ i,i<n → f i ≤ y) :
    Port.total n f ≤ n*y := by
  induction n with
  | zero=>simp [Port.total]
  | succ n ih=>
    rw [Port.total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self _))

omit F in
theorem total (f : Nat→Nat) (n : Nat) : Port.total n f = Wiring.total f n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Port.total,Wiring.total,ih]

theorem addAll {f : ι→Nat→Nat} (N : b.PolyWord n) (Y : Each b b.size n f) :
    b.PolyWord (fun i=>Port.total (n i) (f i)) := by
  obtain ⟨d,h⟩ := Y.small
  refine Wrap.sumCode N N.small Y ((N.small.mul (Small.poly b.size d)).mono ?_)
  intro i
  exact partialSum _ _ _ fun j hj=>h ⟨i,j,hj⟩

theorem addWire {f : ι→Nat→Nat} (N : b.PolyWord n) (Y : Each b b.size n f) :
    b.PolyWord (fun i=>Wiring.total (f i) (n i)) :=
  (addAll N Y).congr fun _=>total _ _

theorem Ready.pull {r : ∀ i,Forest F.K (t i) (s i) k} (a : Ready b r)
    (link : c.PolyReads b u) : Ready c (fun j=>r (u j)) :=
  ⟨draw link a.cap,fun q=>a.read (q.next link)⟩

theorem guardMass {r : ∀ i,Forest F.K (t i) (s i) k}
    (a : Ready b r)
    (guard : Layout b b.size n (fun i=>(Pack.bit.pair (r i).pack).bits))
    (f : ∀ i,Nat→Bool × (r i).X)
    (X : b.PolyWord (fun i=>Wrap.raw (Pack.bit.pair (r i).pack) (n i) (f i))) :
    b.PolyWord (fun i=>Wiring.total (fun j=>(r i).w (f i j).2) (n i)) := by
  have d := (bitBatch (P:=fun i=>(r i).pack) (p:=fun i j=>(f i j).1)
    (x:=fun i j=>(f i j).2) guard X).2
  have y := a.read (.scan b n) d (fun j=>(r j.i).pack.bound _)
  refine addWire guard.count (y.congr ?_)
  intro j
  rw [word,Pack.left]

#print axioms addWire
#print axioms guardMass

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Wrap EntryClock.Wiring
variable {v : ι→Instance F.K} {x : ι→Nat}

theorem measureCells
    (pages : Layout b b.size (fun i=>(v i).U) (fun i=>UpperBits (v i)))
    (guard : Layout b b.size (fun i=>(v i).G) (fun i=>GuardBits (v i)))
    (tree : Ready b (fun i=>(v i).forest))
    (stamp : b.PolyWord (fun i=>2^(16*(v i).m)))
    (key : ∀ i,Addr (v i).forest (v i).U (v i).G)
    (X : b.PolyWord (fun i=>(key i).val)) :
    b.PolyWord (fun i=>Wiring.value (v i).forest (v i).U (v i).G (key i)) := by
  let a i := unpackAt (v i).forest (v i).U (v i).G (key i)
  let q i := (Pack.bit.pair (v i).forest.pack).vector (v i).G
  let U i := (v i).U
  have y : b.PolyWord (fun i=>Wrap.raw (Pack.bit.pair (q i)) (U i)
      (fun j=>((a i j).1,fun k:Fin (v i).G=>(a i j).2 k.val))) :=
    X.congr fun i=>(congrArg Fin.val (put_get _ _ _ (key i))).symm
  have bits := bitBatch (P:=q) (p:=fun i j=>(a i j).1)
    (x:=fun i j (k:Fin (v i).G)=>(a i j).2 k.val) pages y
  have upper := addWire (f:=fun i j=>if (a i j).1 then 2^(16*(v i).m) else 0)
    pages.count ((bits.1.mul (stamp.transfer (.scan b U))).congr fun j=>by
      cases h : (a j.i j.j).1 <;> simp [h])
  have lower := guardMass (tree.pull (.scan b U)) (guard.lift (.scan b U))
    (fun j=>(a j.i j.j).2) bits.2
  exact upper.add (addWire (f:=fun i j=>Wiring.total
    (fun k=>(v i).forest.w ((a i j).2 k).2) (v i).G) pages.count lower)

theorem massAt
    (pages : Layout b b.size (fun i=>(v i).U) (fun i=>UpperBits (v i)))
    (guard : Layout b b.size (fun i=>(v i).G) (fun i=>GuardBits (v i)))
    (tree : Ready b (fun i=>(v i).forest))
    (stamp : b.PolyWord (fun i=>2^(16*(v i).m)))
    (X : b.PolyWord x) : b.PolyWord (fun i=>(v i).massAt (x i)) := by
  have cap : b.PolyWord (fun i=>2^(v i).bits) :=
    pages.size.capacity.congr fun i=>congrArg (fun j=>2^j) (Pack.width _ _).symm
  exact measureCells pages guard tree stamp (fun i=>Packet.low (v i).bits (x i)) (X.residue cap)

#print axioms measureCells
#print axioms massAt

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Wrap Graph.Signed Graph.Signed.Stationary
def lane (j maxD d score : Nat) (p : Bool) : Nat :=
  if j=0 then 2*p.toNat else
    if p then 1+(if maxD+d < 2*score then 1 else 0)
    else 1-(if 2*score+d < maxD then 1 else 0)

def phase (j maxD d score : Nat) (p : Bool) : Int :=
  if j=0 then (if p then 1 else -1)
  else Home.grade (fun _ : Unit=>score) maxD d p ()

omit F in
theorem lanePhase (j maxD d score : Nat) (p : Bool) :
    (lane j maxD d score p : Int) = phase j maxD d score p + 1 := by
  cases p <;> by_cases h : j=0 <;> simp [lane,phase,h,Home.grade] <;> split <;> rfl

omit F in
theorem sumCast (f : Nat→Nat) (t : Nat→Int) (e : ∀ i,(f i:Int) = t i+1) (n : Nat) :
    (Port.total n f : Int) = ((List.range' 0 n).map t).sum + (n:Int) := by
  induction n with
  | zero=>simp [Port.total]
  | succ n ih=>
    rw [Port.total,List.range'_1_concat,List.map_append,List.sum_append]
    simp only [Int.natCast_add,ih,e,Nat.zero_add,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]
    omega

variable (v : Instance F.K) (low : Nat→Bool) (h j : Nat)

def position (p : Nat→Bool) (r : Nat→Nat) :=
  Port.total (2^h) fun i=>lane j v.ceilingAt (v.lower low (j-1)) (v.massAt (r i)) (p i)

theorem positionEq (x : Control) :
    v.offset low h j x = position v low h j x.2.1 x.2.2 := by
  let f (i : Nat) := phase j v.ceilingAt (v.lower low (j-1)) (v.massAt (x.2.2 i)) (x.2.1 i)
  have a : (v.scale low j · x) = (fun p=>f (Raw.number p)) := by
    funext p
    cases j <;> rfl
  have e : v.measure low h j x = ((List.range' 0 (2^h)).map f).sum := by
    unfold Instance.measure
    rw [show ((fun p=>v.scale low j p x))=f ∘ Raw.number from a, ←List.map_map,traversal,Raw.number,Nat.zero_mul]
  have s : (position v low h j x.2.1 x.2.2 : Int) = v.measure low h j x + (2^h:Nat) := by
    rw [e]
    exact sumCast _ f (fun _=>lanePhase _ _ _ _ _) _
  rw [Instance.offset,←s,Int.toNat_natCast]

def marked (r : Nat) :=
  let y := read v h r
  let p := position v low h j (fun i=>(y i).1) (fun i=>(y i).2.val)
  let b := Instance.Family.radius h j
  decide (2^h-b≤p ∧ p≤2^h+b)

#print axioms positionEq

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Wrap
variable {v : ι→Instance F.K} {h j x : ι→Nat} {l : ι→Nat→Bool}

theorem laneCode {a d f : ι→Nat} {p : ι→Bool}
    (J : b.PolyWord j) (A : b.PolyWord a) (D : b.PolyWord d) (T : b.PolyWord f)
    (P : b.PolyWord (fun i=>(p i).toNat)) :
    b.PolyWord (fun i=>lane (j i) (a i) (d i) (f i) (p i)) := by
  have high := (WordIn.wc 1).add ((A.add D).cmp ((WordIn.wc 2).mul T))
  have rest := (WordIn.wc 1).sub ((((WordIn.wc 2).mul T).add D).cmp A)
  have base := (WordIn.wc 2).mul P
  refine ⟨(PolyCan.branch J.dry base.dry (PolyCan.branch P.dry rest.dry high.dry)).congr ?_,
    (Small.const _ 2).mono ?_⟩
  · intro i
    unfold lane
    cases p i <;> rfl
  · intro i
    cases p i <;> simp [lane] <;> repeat' first | split | omega

structure Inputs (b : Bench mode ι) (v : ι→Instance F.K) (l : ι→Nat→Bool)
    (h j : ι→Nat) : Prop where
  index : b.PolyWord j
  strip : StripSize b b.size v h
  pages : Layout b b.size (fun i=>(v i).U) (fun i=>UpperBits (v i))
  guard : Layout b b.size (fun i=>(v i).G) (fun i=>GuardBits (v i))
  tree : Ready b (fun i=>(v i).forest)
  stamp : b.PolyWord (fun i=>2^(16*(v i).m))
  lower : b.PolyWord (fun i=>(v i).lower (l i) (j i-1))
  radius : b.PolyWord (fun i=>Instance.Family.radius (h i) (j i))

namespace Inputs

theorem scan (a : Inputs b v l h j) (n : ι→Nat) :
    Inputs (b.scan n) (fun z=>v z.i) (fun z=>l z.i) (fun z=>h z.i) (fun z=>j z.i) :=
  ⟨a.index.transfer (.scan b n),a.strip.lift (.scan b n),a.pages.lift (.scan b n),
    a.guard.lift (.scan b n),a.tree.pull (.scan b n),a.stamp.transfer (.scan b n),
    a.lower.transfer (.scan b n),a.radius.transfer (.scan b n)⟩

theorem score (a : Inputs b v l h j) (X : b.PolyWord x) :
    b.PolyWord (fun i=>(v i).massAt (x i)) := massAt a.pages a.guard a.tree a.stamp X

theorem peak (a : Inputs b v l h j) :
    b.PolyWord (fun i=>(v i).ceilingAt) := by
  refine a.score (x:=fun i=>2^(4*Raw.width (v i).bits)-1) ?_
  exact (a.strip.reg.unit.capacity.sub (.wc 1)).congr (fun i=>by
    rw [Instance.exactNibble _ (a.strip.positive i)])

theorem offset (a : Inputs b v l h j) (X : b.PolyWord x) :
    b.PolyWord (fun i=>position (v i) (l i) (h i) (j i)
      (fun z=>(read (v i) (h i) (x i) z).1) (fun z=>(read (v i) (h i) (x i) z).2.val)) := by
  let N i := 2^h i
  have y := a.strip.source X
  let q := a.scan N
  exact addAll a.strip.page.count (laneCode q.index q.peak q.lower (q.score y.2) y.1)

theorem test (a : Inputs b v l h j) (X : b.PolyWord x) :
    b.PolyWord (fun i=>(marked (v i) (l i) (h i) (j i) (x i)).toNat) := by
  have off := a.offset X
  have d := a.strip.page.count
  have left := off.cmp (d.sub a.radius)
  have right := (d.add a.radius).cmp off
  refine ((WordIn.wc 1).sub (left.add right)).congr ?_
  intro i
  have rule (p a z : Nat) : 1-((if p<a then 1 else 0)+(if z<p then 1 else 0)) =
      (decide (a≤p ∧ p≤z)).toNat := by
    by_cases h : a≤p ∧ p≤z
    · rw [decide_eq_true h,Bool.toNat_true];split <;> split <;> omega
    · rw [decide_eq_false h,Bool.toNat_false];split <;> split <;> omega
  exact rule _ _ _

#print axioms offset
#print axioms test
end Inputs

end
end HalitZiyaKARTALNative71.Score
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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)

open Wrap EntryClock.Instance.Copies.Track
local notation "V" => fun i=>actualInstance (Inv) ((v) i) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height ((v) i) ((m) i) (Rate.lg ((v) i))
local notation "D" => fun i=>dimensions ((v) i) (large (j i))

theorem trackSmall (i : ι) : trackBits ((V) i) ((H) i) ≤ (R) i := by
  have hp : 0<((V) i).b := ((D) i).1
  dsimp only at hp ⊢
  rw [trackBits,innerBits,rankBits,Instance.exactNibble _ hp,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (Instance.bits _)]
  exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)))

theorem geometryFacts : ShapeFacts (Live) (U) (R) (H) (V) := by
  have A := activeAxis (F:=F) (mode:=mode) j low idx
  have Z := currentRank (F:=F) (mode:=mode) j low idx
  have T : (Live).PolyWord (fun i=>((V) i).forest.pack.bits) :=
    A.tree.congr fun i=>(treeBits (halfLaw (Inv)) (low i) ((m) i)).symm
  exact buildShape ⟨Z,Z.small,(currentSize j low idx).small⟩
    (trackSmall j low idx) (fun i=>((D) i).1) A.homes A.pages A.guard T

theorem readyTree : Score.Ready (Live) (fun i=>((V) i).forest) := by
  have A := activeAxis (F:=F) (mode:=mode) j low idx
  have G := (geometryFacts (mode:=mode) (F:=F) j low idx).guard.unit.room
  have small : Small (U) (fun i=>2^treeWord ((m) i)) := by
    refine G.mono ?_
    intro i
    apply Nat.pow_le_pow_right (by decide)
    rw [←treeBits (halfLaw (Inv)) (low i) ((m) i)]
    exact Nat.le_add_left _ 1
  exact Score.scoreTable (l:=low) (halfLaw (Inv)) A.m A.leaves small Can.first.snd.snd

#print axioms geometryFacts
#print axioms readyTree

end
end Planner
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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)

open Wrap EntryClock.Instance.Copies.Track
local notation "V" => fun i=>actualInstance (Inv) ((v) i) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height ((v) i) ((m) i) (Rate.lg ((v) i))
local notation "D" => fun i=>dimensions ((v) i) (large (j i))

theorem inputs : Score.Inputs (Live) (V) low (H) (fun i=>(idx i).val) := by
  have facts := geometryFacts (F:=F) (mode:=mode) j low idx
  have band := activeBand (F:=F) (mode:=mode) j low idx
  have J := activeIndex (F:=F) (mode:=mode) j low idx
  have power := (J.sub (.wc 1)).pow2 ((band.heightCut J (indexFits j low idx)).small.mono
    fun i=>Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have rate := band.density J (indexFits j low idx)
  refine ⟨J,facts.strip,facts.page,facts.guard,readyTree j low idx,?_,?_,?_⟩
  · exact band.power ((WordIn.wc 16).mul band.m)
      (fun i=>by
        change 16*heightIndex (level (j i)) ≤ 10000*(level (j i)+1)
        have := Axis.sizeM (level (j i));omega)
  · refine (power.mul band.first).congr ?_
    intro i
    rw [Instance.lower,Nat.mul_comm 8, Nat.mul_assoc]
    rfl
  · exact (Pro8.SpinBlock.sqrt ((((WordIn.wc 484).mul band.homes).sub (.wc 1)).div rate)).add (.wc 1)

#print axioms inputs

end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Wrap Graph.Signed Graph.Signed.Stationary PhaseClock Shared Instance
omit F in
theorem retainRead {X : Type} (q : Codec X) (f : X→Bool) (h : 0<(indices q f).length)
    (hf : ∀ x,f x=true) (i : Nat) :
    (retain q f h).size=q.size ∧ (retain q f h).read i = q.read (i%q.size) := by
  have e : indices q f = List.finRange q.size :=
    List.filter_eq_self.mpr fun _ _=>hf _
  simp only [retain,e,List.length_finRange,List.get_eq_getElem,List.getElem_finRange]
  exact ⟨trivial,rfl⟩

omit F in
theorem nestedRead {X Y Z W : Type} (b : Codec X) (c : Codec Y) (d : Codec Z) (p : Codec W)
    (i : Nat) :
    ((Codec.pair b (Codec.pair c (Codec.pair d p))).read i).2.2.2 = p.read (i%p.size) := by
  simp only [Codec.pair]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),←Nat.mul_assoc,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]

variable (v : Instance F.K) (q : Plan) (low : Nat→Bool) (h j : Nat)
    {ell : Nat} (e : 0<ell) (hp : 0<v.b)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "Z" => usedRadius h j (0-(ell-1))
local notation "Mask" => v.retained low h j (Z)

include hp in
theorem chartRead (hn : 0<Route.size (AL) (Mask)) (u i : Nat) :
    let y := ((v.outerChart q low h j (Z) hn u e).read i).2.2.2
    y.2=unpackStrip v (read v h i) := by
  intro y
  have all (x : Control) : (Mask) x=true := by
    have z : (Z)=0 := by unfold usedRadius;split <;> omega
    rw [z,Instance.retained,decide_eq_true (Nat.zero_le _)]
  let t := retain (AL) (Mask) hn
  have eq : y=t.read (i%t.size) := nestedRead _ _ _ _ i
  rw [eq,(retainRead (AL) (Mask) hn all _).2]
  have a : t.size=(AL).size := (retainRead (AL) (Mask) hn all i).1
  rw [a,Nat.mod_mod,decode v h hp i]
  change (fixedChart v h).read (i%(_*(fixedChart v h).size)%(fixedChart v h).size)=_
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]

include hp in
theorem centralRead (hn : 0<Route.size (AL) (Mask)) (u i : Nat) :
    v.centralFlag low h j ((v.outerChart q low h j (Z) hn u e).read i).2.2.2 =
    marked v low h j i := by
  rw [Instance.centralFlag,positionEq,chartRead v q low h j e hp hn u i]
  rfl
#print axioms centralRead

end
end HalitZiyaKARTALNative71.Score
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

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

def relocate (n : Nat) (e : Port.Edge F.K) :=
  {e with src:=Port.tau n 0 e.src}
def moveRow (n : Nat) (r : Row) :=
  {r with edges:=fun j=>(r.edges j).map (relocate n)}

theorem opcodeMove (r : Row) (n : Nat) (sh : Port.Shape) :
    opcode (r.copy n 0 1 sh Nat.zero_lt_one) = opcode (moveRow n r) := by
  have h : net (r.copy n 0 1 sh Nat.zero_lt_one) = net (moveRow n r) := by
    refine Tape.ext_look (by simp [net,moveRow,Port.Row.copy,Tape.tab]) edgesTy.pad ?_
    intro j hj
    have lt : j<r.size := by simpa [net,Tape.tab,Port.Row.copy] using hj
    simp only [net,moveRow,Port.Row.copy,Nat.one_mul,Tape.look_tab,ite_eq_left lt,
      Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_mul,Nat.zero_add,
      Port.Edge.copy]
    rfl
  rw [opcode,opcode,h]
  simp [moveRow,Port.Row.copy,Port.Row.block]

theorem moveStream (rs : List Row) (n j : Nat) (sh : Port.Shape) :
    (Port.splice n 0 1 Nat.zero_lt_one rs j sh).map opcode =
    (rs.map (moveRow n)).map opcode := by
  induction rs generalizing j sh with
  | nil=>rfl
  | cons r rs ih=>
    simp only [Port.splice,List.map_cons,opcodeMove,ih]

theorem tau {a : ι→Nat} (N : PolyCan mode B U s w x n)
    (Y : PolyCan mode B U s w x a) (sn : Small B n) (sy : Small B a) :
    PolyCan mode B U s w x (fun i=>Port.tau (n i) 0 (a i)) :=
  PolyCan.branch Y (Can.wc 0) (N.wadd Y (sn.add sy))

theorem moveEdges {es : ι→List (Port.Edge F.K)} {M : ι→Nat}
    (limit : Small B U) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : PolyCan mode B U s edgesTy x (fun i=>edges (es i)))
    (sM : Small U M) (size : ∀ i,(es i).length ≤ M i)
    (src : ∀ i e,e∈es i → e.src ≤ M i) :
    PolyCan mode B U s edgesTy x (fun i=>edges ((es i).map (relocate (n i)))) := by
  let l i := (es i).length
  have sl : Small U l := sM.mono size
  refine listing (t:=edgeTy) edge _ limit (length Y (sl.trans limit)) sl
    (fun i=>List.length_map _) ?_
  let e (j:During l) := (es j.i)[j.j]'j.hj
  have read : PolyCan mode (fun j:During l=>B j.i) (fun j=>U j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((lift Y l).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have z := tau (lift N l) read.fst.fst (sn.reindex During.i)
    (((sM.trans limit).reindex During.i).mono (fun j=>src j.i (e j) (List.getElem_mem j.hj)))
  refine ((z.pair read.fst.snd).pair read.snd).congr ?_
  intro j
  rw [List.getElem_map]
  rfl

theorem moveOne {r : ι→Row} {M : ι→Nat}
    (limit : Small B U) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : PolyCan mode B U s rowTy x (fun i=>opcode (r i)))
    (sM : Small U M) (size : ∀ i,single (r i) ≤ M i)
    (src : ∀ i j, j<(r i).size → ∀ e∈(r i).edges j,e.src ≤ M i) :
    PolyCan mode B U s rowTy x (fun i=>opcode (moveRow (n i) (r i))) := by
  let d i := (r i).size
  have sd : Small U d := sM.mono fun i=>Nat.le_trans (Nat.le_add_right ..) (size i)
  have E : PolyCan mode (fun j:During d=>B j.i) (fun j=>U j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges j.j)) := by
    refine ((lift Y.snd.snd d).look Can.second).congr ?_
    intro j
    change (net (r j.i)).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left j.hj]
  have out := moveEdges (limit.reindex During.i) (lift N d) (sn.reindex During.i) E
    (sM.reindex During.i)
    (fun j=>Nat.le_trans (entryBound (fun i=>((r j.i).edges i).length) j.hj)
      (Nat.le_trans (Nat.le_add_left ..) (size j.i)))
    (fun j=>src j.i _ j.hj)
  have D : PolyCan mode B U s w x d := Y.snd.snd.len (sd.trans limit)
  exact Y.fst.pair (Y.snd.fst.pair
    (PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((moveRow (n i) (r i)).edges j)) D out
      (sd.trans limit) sd))
#print axioms moveOne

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
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem place (limit : Small B U) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence ((A i).place (n i) 0)) := by
  let len i := (A i).rows.length
  have sl : Small U len := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  let r (j:During len) := (A j.i).rows[j.j]'j.hj
  have read : PolyCan mode (fun j:During len=>B j.i) (fun j=>U j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((lift Y len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : single (r j) ≤ (A j.i).fee := by
    have eq := chargeRead (A j.i).rows (Port.scans 1) j.hj
    have le := entryBound (chargeAt (A j.i).rows (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact le
  have z := moveOne (limit.reindex During.i) (lift N len) (sn.reindex During.i) read
    (sa.reindex During.i) mx (fun j d hd e he=>by
      have h := Offset.srcBound _ (A j.i).good _ (List.getElem_mem j.hj) d hd e he
      rw [Nat.zero_add] at h
      exact Nat.le_trans h (Rows.Raw.listSize _))
  have v : PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence ((A i).rows.map (moveRow (n i)))) := by
    refine listing (t:=rowTy) opcode _ limit L sl (fun _=>List.length_map _) (z.congr ?_)
    intro j
    rw [List.getElem_map]
  refine v.congr ?_
  intro i
  rw [sequence,sequence,expand (t:=rowTy) opcode,expand (t:=rowTy) opcode,Port.Box.place,moveStream]

open Port.Box
def oneFeed (m : Nat) : Feed F.K m := ⟨fun _=>1,id,fun _ h=>h⟩
def parts {d l v : Nat} (a b : Port.Box F.K d l v) : List (Term F.K d l v) :=
  [(oneFeed l,a),(oneFeed l,b)]

theorem stagePair (limit : Small B U)
    (left : Code mode B U s x A) (right : Code mode B U s x C)
    (sa : Small U (fun i=>(A i).fee)) (sc : Small U (fun i=>(C i).fee)) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence (stage (parts (A i) (C i)) 0)) := by
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have sr : Small U (fun i=>(C i).rows.length) := sc.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) left (sl.trans limit)
  have p := place limit (Can.wc 0) (Small.const _ 0) left sa
  have q := place limit L (sl.trans limit) right sc
  have a := append (t:=rowTy) opcode (ys:=fun i=>(A i).place 0 0)
    (zs:=fun i=>(C i).place (A i).rows.length 0) limit p q
    (by simpa only [place_length] using sl) (by simpa only [place_length] using sr)
  refine a.congr ?_
  intro i
  simp only [sequence,parts,Port.Box.stage,List.append_nil,place_length,Nat.zero_add]

#print axioms place
#print axioms stagePair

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
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

open Port.Box

theorem edgePair {a b : ι→Nat}
    (limit : Small B U) (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (J : PolyCan mode B U s w x n) :
    PolyCan mode B U s edgesTy x
      (fun i=>edges [⟨a i,n i,1,0⟩,⟨b i,n i,1,0⟩]) := by
  have code {z : ι→Nat} (Y : PolyCan mode B U s w x z) :
      PolyCan mode B U s edgesTy x (fun i=>edges [⟨z i,n i,1,0⟩]) :=
    singleton (t:=edgeTy) edge (fun i=>⟨z i,n i,1,0⟩)
      ((Y.pair J).pair ((Can.wc 0).pair Can.one))
  exact append (t:=edgeTy) edge (ys:=fun i=>[⟨a i,n i,1,0⟩]) (zs:=fun i=>[⟨b i,n i,1,0⟩])
    limit (code left) (code right) (Small.const _ 1) (Small.const _ 1)

theorem joinPair (limit : Small B U)
    (left : Code mode B U s x A) (right : Code mode B U s x C)
    (sa : Small U (fun i=>(A i).fee)) (sc : Small U (fun i=>(C i).fee))
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m) :
    PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence [Port.Box.join (parts (A i) (C i)) (pos i)]) := by
  let r i := Port.Box.join (parts (A i) (C i)) (pos i)
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have sr : Small U (fun i=>(C i).rows.length) := sc.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) left (sl.trans limit)
  have R := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(C i).rows) right (sr.trans limit)
  have l := tau (Can.wc 0) L (Small.const _ 0) (sl.trans limit)
  have h := tau L R (sl.trans limit) (sr.trans limit)
  have cells := edgePair (limit.reindex (During.i (n:=m))) (lift l m) (lift h m) Can.second
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
      M (cells.congr ?_) (sm.trans limit) sm
    intro j
    simp only [r,Port.Box.join,parts,feeders,oneFeed,place_length,Nat.zero_add,dest,id_eq]
  exact singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))
#print axioms edgePair
#print axioms joinPair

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
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem pair (limit : Small B U)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m)
    (left : Code mode B U s x A) (right : Code mode B U s x C)
    (sum : Small U (fun i=>(together (A i) (C i)).fee)) :
    Code mode B U s x (fun i=>together (A i) (C i)) := by
  have sa : Small U (fun i=>(A i).fee) := sum.mono fun i=>by
    rw [(togetherBill (pos i) _ _ 1 id).1];omega
  have sc : Small U (fun i=>(C i).fee) := sum.mono fun i=>by
    rw [(togetherBill (pos i) _ _ 1 id).1];omega
  have sm : Small U m := sum.mono fun i=>by rw [(togetherBill (pos i) _ _ 1 id).1];omega
  let first i := Port.Box.stage (parts (A i) (C i)) 0
  let last i := Port.Box.join (parts (A i) (C i)) (pos i)
  have sl : Small U (fun i=>(first i).length) := (sa.add sc).mono fun i=>by
    simp only [first,parts,Port.Box.stage_length,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add (Rows.Raw.listSize _) (Rows.Raw.listSize _)
  have z := append (t:=rowTy) opcode (ys:=first) (zs:=fun i=>[last i]) limit
    (stagePair limit left right sa sc) (joinPair limit left right sa sc pos M sm)
      sl (Small.const _ 1)
  refine z.congr ?_
  intro i
  change _ = sequence (together (A i) (C i)).rows
  rw [together,Port.Box.mix,dite_eq_left (pos i)]
  rfl

theorem assemble (d : ∀ i, Pieces F.K (k i) (m i) (g i)) (limit : Small B U)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m)
    (before : Code mode B U s x (fun i=>(d i).before))
    (after : Code mode B U s x (fun i=>(d i).after))
    (low : Code mode B U s x (fun i=>(d i).low))
    (high : Code mode B U s x (fun i=>(d i).high))
    (sink : Code mode B U s x (fun i=>(d i).sink))
    (rise : Code mode B U s x (fun i=>(d i).rise))
    (outer : Code mode B U s x (fun i=>(d i).outer))
    (sum : Small U (fun i=>(d i).box.fee)) :
    Code mode B U s x (fun i=>(d i).box) := by
  refine pair limit pos M (pair limit pos M
    (serial limit (serial limit before sink ?_) low ?_)
    (serial limit (serial limit (serial limit low rise ?_) after ?_) high ?_) ?_)
    outer sum
  all_goals
    refine sum.mono (fun i=>?_)
    simp only [Pieces.box,whole,(togetherBill (pos i) _ _ 1 id).1,Port.Box.serial_fee]
    omega

#print axioms pair
#print axioms assemble

end Active
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box
theorem preLabel {g k : ι→Nat} (label : ι→Nat→Nat)
    (N : b.PolyWord n) (positive : ∀ i,0<n i)
    (test : (b.scan n).PolyWord (fun j=>label j.i j.j)) :
    b.Computes (.a rowTy) (fun i=>sequence
      (Port.Box.preLabel (k:=k i) (m:=n i) (g:=g i) (label i) 1).rows) := by
  let r i : Row := Port.Box.join (K:=F.K) (k:=k i) (m:=n i) (g:=g i) [(selectAt (label i) 1,skip)] (positive i)
  have val : (b.scan n).Computes sc
      (fun j=>if label j.i j.j=1 then 1 else 0) := by
    have z := test.sub (.wc 1)
    have y := (WordIn.wc 1).sub test
    refine (PolyCan.branch (z.add y).dry Can.one Can.zero).congr ?_
    intro j
    split <;> split <;> first |rfl|omega
  have read : (b.scan n).Computes edgesTy
      (fun j=>edges ((r j.i).edges j.j)) :=
    Active.singleton (t:=edgeTy) edge (fun j:During n=>⟨0,j.j,
      if label j.i j.j=1 then 1 else 0,0⟩)
      (((Can.wc 0).pair Can.second).pair ((Can.wc 0).pair val))
  have mesh : b.Computes edgeNet (fun i=>net (r i)) :=
    Bench.tab (t:=edgesTy) N (fun i j=>edges ((r i).edges j)) read
  have row : b.Computes rowTy (fun i=>opcode (r i)) :=
    ((Can.wc 0).pair (Can.wc 1)).pair ((N.div (.wc 1)).dry.pair mesh)
  refine (Active.singleton (t:=rowTy) opcode r row).congr ?_
  intro i
  rw [Port.Box.preLabel,Port.Box.mix,dite_eq_left (positive i)]
  rfl
#print axioms preLabel

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary

def kept (f : Nat→Bool) (n : Nat) := (List.range n).filter f
def wordList (xs : List Nat) : (Ty.a w).Cell := vec id xs.toArray

theorem keepStep (f : Nat→Bool) (n : Nat) :
    (if (f n).toNat=0 then wordList (kept f n) else wordList (kept f n ++ [n])) =
    wordList (kept f (n+1)) := by
  rw [kept,kept,List.range_succ,List.filter_append]
  cases h : f n <;> simp [List.filter,h]

theorem keeps (N : b.PolyWord n) {f : ι→Nat→Bool}
    (Y : (b.scan n).PolyWord (fun j=>(f j.i j.j).toNat)) :
    b.Computes (.a w) (fun i=>wordList (kept (f i) (n i))) := by
  let v i j := wordList (kept (f i) j)
  refine Bench.loop (t:=.a w) N v ?_ ?_
  · refine (Bench.tab (t:=w) (b:=b) (.wc 0)
      (fun _ _=>0) (Can.wc 0)).congr ?_
    intro i
    exact Tape.ext_look rfl 0 (fun j hj=>False.elim (Nat.not_lt_zero j hj))
  let c := b.climbs n (.a w) v
  let ys (j:During n) := kept (f j.i) j.j
  let zs (j:During n) := [j.j]
  have R : c.FreeReads (b.scan n) id :=
    FreeReads.select (.climbs (t:=.a w) b n v) Can.second.fst
  have sl : Small c.size (fun j=>(ys j).length) := (N.small.reindex During.i).mono fun j=>by
    have e : (ys j).length ≤ (List.range j.j).length := List.length_filter_le ..
    rw [List.length_range] at e
    exact Nat.le_trans e (Nat.le_of_lt j.hj)
  have first : c.Computes (.a w) (fun j=>wordList (ys j)) :=
    PolyMoves.token (t:=.a w) b n b.size v
  have last : c.Computes (.a w) (fun j=>wordList (zs j)) :=
    Active.singleton (t:=w) id (fun j:During n=>j.j) Can.second.fst
  have next := Active.append (t:=w) id (ys:=ys) (zs:=zs) (Small.self _) first last sl
    (Small.const _ 1)
  exact (PolyCan.branch (Y.transfer R).dry first next).congr fun _=>keepStep _ _

omit F in
theorem mapFin (f : Nat→Bool) (n : Nat) :
    ((List.finRange n).filter fun i=>f i.val).map Fin.val = kept f n := by
  have e (xs : List (Fin n)) :
      (xs.filter fun i=>f i.val).map Fin.val = (xs.map Fin.val).filter f := by
    induction xs with
    | nil=>rfl
    | cons y ys ih=>by_cases h : f y.val <;> simp [List.filter,h,ih]
  rw [e,kept]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h g; simp

#print axioms keeps
#print axioms mapFin

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

def seek (xs : List Nat) (x j : Nat) :=
  let k := xs.length-j
  k + (xs.drop k).idxOf x
omit F in
theorem seekStep (xs : List Nat) (x j : Nat) (hj : j<xs.length) :
    let k := xs.length-(j+1)
    let y := xs[k]'(by omega)
    (if x-y+(y-x)=0 then k else seek xs x j) = seek xs x (j+1) := by
  intro k y
  have hk : k<xs.length := by unfold k;omega
  have eq : xs.length-j = k+1 := by unfold k;omega
  unfold seek
  rw [eq]
  change (if x-y+(y-x)=0 then k else k+1+(xs.drop (k+1)).idxOf x) = k+(xs.drop k).idxOf x
  rw [List.drop_eq_getElem_cons hk]
  by_cases h : y=x
  · rw [ite_eq_left (by omega)]
    simp [show xs[k]=x from h]
  rw [ite_eq_right (by omega)]
  simp [List.idxOf_cons, show xs[k]≠x from h,Nat.add_assoc,Nat.add_comm]
  ac_rfl

omit F in
theorem mapIdx {n : Nat} (xs : List (Fin n)) (j : Fin n) :
    (xs.map Fin.val).idxOf j.val = xs.idxOf j := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    by_cases e : i=j
    · subst i;simp
    have h : i.val≠j.val := fun t=>e (Fin.ext t)
    simp [List.idxOf_cons,h,e,ih]

theorem findIndex {ys : ι→List Nat} {x : ι→Nat}
    (Y : b.Computes (.a w) (fun i=>wordList (ys i)))
    (sl : Small b.size (fun i=>(ys i).length))
    (su : Small b.size n) (bound : ∀ i y,y∈ys i → y<n i)
    (X : b.PolyWord x) : b.PolyWord (fun i=>(ys i).idxOf (x i)) := by
  let l i := (ys i).length
  have L : b.PolyWord l := ⟨Active.length (t:=w) (f:=id) (ys:=ys) Y sl,sl⟩
  let state i j := seek (ys i) (x i) j
  have start : b.Computes w (fun i=>state i 0) :=
    L.dry.congr fun i=>by simp [state,seek,l]
  let c := b.climbs l w state
  have R : c.FreeReads b During.i := .climbs (t:=w) b l state
  have J := Bench.climbIndex (t:=w) L state
  let k (j:During l) := l j.i-(j.j+1)
  have K : c.PolyWord k := (L.transfer R).sub (J.add (.wc 1))
  have hk (j:During l) : k j < (ys j.i).length := by
    have h : j.j<(ys j.i).length := j.hj
    unfold k l;omega
  let y (j:During l) := (ys j.i)[k j]'(hk j)
  have read : c.PolyWord y :=
    ⟨((PolyMoves.transfer Y R).look K.dry).congr (fun j=>listPick _ _ _ _ (hk j)),
      (su.reindex During.i).mono fun j=>Nat.le_of_lt
        (bound j.i _ (List.getElem_mem (hk j)))⟩
  have cur := X.transfer R
  have flag := (cur.sub read).add (read.sub cur)
  have next := PolyCan.branch flag.dry K.dry (PolyMoves.token (t:=w) b l b.size state)
  have out := Bench.loop (t:=w) L state start
    (next.congr fun j=>seekStep (ys j.i) (x j.i) _ j.hj)
  exact ⟨out.congr (fun i=>by simp [state,seek,l]),
    sl.mono fun _=>List.idxOf_le_length⟩
#print axioms findIndex
#print axioms mapIdx

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 260000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}
def chart (v : Instance F.K) (h n : Nat) := Codec.all (2^h) n (2^h) (Raw.width v.bits)

theorem testAt (a : Inputs b v l h j) (d0 : b.PolyWord d) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((v i).retained (l i) (h i) (j i) (d i)
      ((chart (v i) (h i) (n i)).read (x i))).toNat) := by
  have y := a.offset X
  have r := a.strip.page.count
  have dist := (y.sub r).add (r.sub y)
  refine ((WordIn.wc 1).sub (dist.cmp d0)).congr ?_
  intro i
  have eq : ((chart (v i) (h i) (n i)).read (x i)).2 =
      unpackStrip (v i) (read (v i) (h i) (x i)) :=
    (decode (v i) (h i) (a.strip.positive i) (x i)).symm
  have rule (z p : Nat) : 1-(if p<z then 1 else 0) = (decide (z≤p)).toNat := by
    by_cases t : z≤p
    · rw [decide_eq_true t,ite_eq_right (by omega)];rfl
    · rw [decide_eq_false t,ite_eq_left (by omega)];rfl
  rw [Instance.retained,←Instance.absolute,positionEq,eq]
  exact rule _ _

def marks (q : Codec Control) (f : Control→Bool) : List Nat := (indices q f).map Fin.val
structure RouteCode (b : Bench mode ι) (q : ι→Codec Control) (f : ι→Control→Bool) : Prop where
  raw : b.PolyWord (fun i=>(q i).size)
  word : b.Computes (.a w) (fun i=>wordList (marks (q i) (f i)))

theorem routeCode (a : Inputs b v l h j) (D : b.PolyWord d)
    (N : b.PolyWord (fun i=>(chart (v i) (h i) (n i)).size)) :
    RouteCode b (fun i=>chart (v i) (h i) (n i))
      (fun i=>(v i).retained (l i) (h i) (j i) (d i)) := by
  let p i := (chart (v i) (h i) (n i)).size
  let f i r := (v i).retained (l i) (h i) (j i) (d i)
    ((chart (v i) (h i) (n i)).read r)
  have check := testAt (n:=fun y:During p=>n y.i) (a.scan p)
    (D.transfer (.scan b p)) (Bench.scanIndex N)
  exact ⟨N,(keeps N (f:=f) check).congr fun i=>congrArg wordList (mapFin (f i) (p i)).symm⟩

namespace RouteCode
variable {q : ι→Codec Control} {f : ι→Control→Bool} (a : RouteCode b q f)
include a

theorem size : b.PolyWord (fun i=>Route.size (q i) (f i)) := by
  have st : Small b.size (fun i=>Route.size (q i) (f i)) := by
    refine a.raw.small.mono ?_
    intro i
    unfold Route.size indices
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]
    exact Nat.le_refl _
  have sm : Small b.size (fun i=>(marks (q i) (f i)).length) :=
    st.mono fun i=>Nat.le_of_eq (List.length_map _)
  exact ⟨(Active.length (t:=w) (f:=id) (ys:=fun i=>marks (q i) (f i)) a.word sm).congr
    fun _=>List.length_map _,st⟩

theorem rank {z : ι→Control} (X : b.PolyWord (fun i=>((q i).rank (z i)).val)) :
    b.PolyWord (fun i=>Route.rank (q i) (f i) (z i)) := by
  have lim : Small b.size (fun i=>(marks (q i) (f i)).length) :=
    a.size.small.mono fun i=>Nat.le_of_eq (List.length_map _)
  refine (findIndex a.word lim a.raw.small ?_ X).congr ?_
  · intro i y hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
    exact p.isLt
  · intro i;exact mapIdx _ _
#print axioms rank
end RouteCode
#print axioms routeCode

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
namespace RouteCode
variable {q : ι→Codec Control} {f g : ι→Control→Bool} (a : RouteCode b q f)
include a

theorem scan (n : ι→Nat) : RouteCode (b.scan n) (fun i=>q i.i) (fun i=>f i.i) :=
  by
    have h : (b.scan n).FreeReads b During.i := .scan b n
    have p := PolyMoves.transfer a.word h
    exact ⟨a.raw.transfer h,p⟩

theorem readRaw (h : ∀ i,0<Route.size (q i) (f i)) (X : b.PolyWord n) :
    b.PolyWord (fun i=>((q i).rank ((retain (q i) (f i) (h i)).read (n i))).val) := by
  refine ⟨(a.word.look (X.residue a.size).dry).congr ?_,
    a.raw.small.mono fun i=>Nat.le_of_lt (Fin.isLt _)⟩
  intro i
  have hin : n i % Route.size (q i) (f i) < (marks (q i) (f i)).length := by
    rw [marks,List.length_map]
    exact Nat.mod_lt _ (h i)
  unfold marks at hin
  have t := listPick id ((indices (q i) (f i)).map Fin.val) _ 0 hin
  rw [List.getElem_map] at t
  exact t.trans ((q i).rank_read _ ((indices (q i) (f i))[n i % Route.size (q i) (f i)]'(Nat.mod_lt _ (h i))).isLt).symm

theorem between (c : RouteCode b q g) (h : ∀ i,0<Route.size (q i) (f i))
    (d : ∀ i,0<Route.size (q i) (g i)) (X : b.PolyWord n) :
    b.PolyWord (fun i=>((retain (q i) (f i) (h i)).rank
      ((retain (q i) (g i) (d i)).read (n i))).val) :=
  (a.rank (z:=fun i=>(retain (q i) (g i) (d i)).read (n i)) (c.readRaw d X)).residue a.size

#print axioms between
end RouteCode

end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
section Frame
variable {X Y Z U : Type} (x : Codec X) (y : Codec Y) (z : Codec Z) (c d : Codec U)
def frame := x.pair (y.pair (z.pair c))
def headRank (w : X×Y×Z×U) :=
  (((x.rank w.1).val*y.size+(y.rank w.2.1).val)*z.size+(z.rank w.2.2.1).val)

omit F in
theorem rankFrame (w : X×Y×Z×U) :
    ((frame x y z c).rank w).val =
      headRank x y z w*c.size+(c.rank w.2.2.2).val := by
  change (x.rank w.1).val*(y.size*(z.size*c.size)) +
    ((y.rank w.2.1).val*(z.size*c.size) +
      ((z.rank w.2.2.1).val*c.size+(c.rank w.2.2.2).val)) = _
  simp only [headRank,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

omit F in
theorem crossing (j : Nat) (hj : j<(frame x y z d).size) :
    let t := (frame x y z d).read j
    t.2.2.2 = d.read (j%d.size) ∧
      ((frame x y z c).rank t).val = j/d.size*c.size+(c.rank (d.read (j%d.size))).val := by
  intro t
  have eq : headRank x y z t*d.size+(d.rank t.2.2.2).val = j :=
    (rankFrame x y z d t).symm.trans ((frame x y z d).rank_read _ hj)
  have dp := Port.div_at (headRank x y z t) (d.rank t.2.2.2).isLt
  have rp := Port.mod_at (headRank x y z t) (d.rank t.2.2.2).isLt
  rw [eq] at dp rp
  have eh : t.2.2.2 = d.read (j%d.size) := by
    rw [rp]
    exact (d.read_rank _ ((frame x y z d).valid _ hj).2.2.2).symm
  exact ⟨eh,by rw [rankFrame,dp,←eh]⟩
end Frame

namespace RouteCode
variable {q : ι→Codec Control} {f g : ι→Control→Bool}
    (a : RouteCode b q f) (r : RouteCode b q g)
    {X Y Z : ι→Type} (x : ∀ i, Codec (X i)) (y : ∀ i, Codec (Y i)) (z : ∀ i, Codec (Z i))
    (h : ∀ i,0<Route.size (q i) (f i)) (d : ∀ i,0<Route.size (q i) (g i))
local notation "A" => fun i=>frame (x i) (y i) (z i) (retain (q i) (f i) (h i))
local notation "B" => fun i=>frame (x i) (y i) (z i) (retain (q i) (g i) (d i))
include a r in
theorem changeRank (N : b.PolyWord n) (ok : ∀ i,n i<((B) i).size) :
    b.PolyWord (fun i=>(((A) i).rank (((B) i).read (n i))).val) :=
  (((N.div r.size).mul a.size).add (a.between r h d (N.residue r.size))).congr fun i=>
    (crossing (x i) (y i) (z i) (retain (q i) (f i) (h i))
      (retain (q i) (g i) (d i)) (n i) (ok i)).2.symm
#print axioms changeRank
end RouteCode

end
end HalitZiyaKARTALNative71.Score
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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)

open Wrap EntryClock.Instance.Copies.Track
local notation "V" => fun i=>actualInstance (Inv) ((v) i) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height ((v) i) ((m) i) (Rate.lg ((v) i))
local notation "D" => fun i=>dimensions ((v) i) (large (j i))

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))

theorem rawCap : (Live).PolyWord (fun i=>((AA) i).size) := by
  have z := activeAxis (F:=F) (mode:=mode) j low idx
  have t := (currentPool (F:=F) (mode:=mode) j low idx).mul z.homes
  have r := t.add (z.homes.add (z.privateBits.mul z.homes))
  have y : (Live).PolyWord (fun i=>Shared.pool ((Q) i)*2^((H) i)+
      (2^((H) i)+4*Raw.width ((V) i).bits*2^((H) i))) := by
    refine r.congr ?_
    intro i
    have p : 0<((V) i).b := ((D) i).1
    rw [Instance.exactNibble _ p,privateField]
    rfl
  have h := currentSize (mode:=mode) (F:=F) j low idx
  refine (y.pow2 (h.small.mono ?_)).congr ?_
  · intro i
    apply Nat.pow_le_pow_right (by decide)
    unfold innerBits rankBits
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
  · intro i
    dsimp only
    rw [Score.chart,Codec.all_size]
    simp only [Nat.pow_add,Nat.pow_mul]

theorem outerScale : (Live).PolyWord (fun i=>labels ((Q) i)*
    ((Shared.shortChart ((Q) i)).size*((BL) i).size)) := by
  refine ((currentSize j low idx).div (rawCap j low idx)).congr ?_
  intro i
  have e := sizeExact ((V) i) ((Q) i) ((H) i) ((WW) i)
  rw [←Nat.mul_assoc _ ((Codec.bank _ _ _).size),←Nat.mul_assoc] at e
  exact (congrArg (·/((AA) i).size) e.symm).trans
    (Nat.mul_div_cancel _ ((AA) i).pos)

theorem route {rad : ι→Nat} (D0 : (Live).PolyWord rad) : Score.RouteCode (Live) (AA)
    (fun i=>((V) i).retained (low i) ((H) i) (idx i).val (rad i)) :=
  Score.routeCode (n:=fun i=>Shared.pool ((Q) i)) (inputs j low idx) D0 (rawCap j low idx)
#print axioms rawCap
#print axioms outerScale
#print axioms route

end
end Planner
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
variable {b : Bench mode ι} {n : ι→Nat}
open EntryClock EntryClock.Instance Graph.Signed Graph.Signed.Stationary

theorem nilVec (f : κ→t.Cell) (val : t.Cell)
    (v : b.Computes t (fun _=>val)) :
    b.Computes (.a t) (fun _=>vec f #[]) := by
  refine (Bench.tab (WordIn.wc (b:=b) 0) (fun _ _=>val)
    (v.transfer (.scan b _))).congr ?_
  intro i
  refine Tape.ext_look (by simp [vec];rfl) t.pad ?_
  intro j hj
  exact (Nat.not_lt_zero _ hj).elim

theorem blankEdges : b.Computes edgesTy (fun _=>edges (F:=F) []) :=
  nilVec edge ((0,0),0,0) (Can.pair (Can.pair (.wc 0) (.wc 0)) (Can.pair (.wc 0) .zero))

theorem blankRows : b.Computes (.a rowTy) (fun _=>sequence (F:=F) []) :=
  nilVec opcode ((0,0),0,vec (edges (F:=F)) #[]) (Can.pair (Can.pair (.wc 0) (.wc 0))
    (Can.pair (.wc 0) (nilVec edges (edges []) blankEdges)))

theorem unary {r : ι→Row} (size : b.PolyWord n)
    (desc : ∀ i, (r i).width=0 ∧ (r i).block=1 ∧ (r i).size=n i)
    (records : (b.scan n).Computes edgesTy (fun d=>edges ((r d.i).edges d.j))) :
    b.Computes rowTy (fun i=>opcode (r i)) := by
  have net0 : b.Computes edgeNet (fun i=>Tape.tab (n i) (fun j=>edges ((r i).edges j))) :=
    Bench.tab size _ records
  refine (Can.pair (Can.pair (Can.wc 0) (Can.wc 1)) (Can.pair (size.div (WordIn.wc 1)).dry net0)).congr ?_
  intro i
  rw [opcode,net,(desc i).1,(desc i).2.1,(desc i).2.2]

theorem single {src rank : ι→Nat} {weight : ι→F.K}
    (ptr : b.PolyWord src) (pos : b.PolyWord rank)
    (val : b.Computes sc weight) :
    b.Computes edgesTy (fun i=>edges [⟨src i,rank i,weight i,0⟩]) :=
  singleton edge (fun i=>⟨src i,rank i,weight i,0⟩)
    (Can.pair (Can.pair ptr.dry pos.dry) (Can.pair (.wc 0) val))
#print axioms blankRows
#print axioms unary
end Active
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

theorem gateAt (a : Inputs b v l h j) (D : b.PolyWord d)
    (z : ι→Control) (X : b.PolyWord
      (fun i=>((chart (v i) (h i) (n i)).rank (z i)).val))
    (ok : ∀ i,(chart (v i) (h i) (n i)).ok (z i)) :
    b.PolyWord (fun i=>((v i).retained (l i) (h i) (j i) (d i) (z i)).toNat) := by
  refine (testAt (n:=n) a D X).congr ?_
  intro i
  rw [Codec.read_rank _ _ (ok i)]

theorem gateRead (a : Inputs b v l h j) (D : b.PolyWord d)
    {g : ι→Control→Bool}
    (r : RouteCode b (fun i=>chart (v i) (h i) (n i)) g)
    (pos : ∀ i,0<Route.size (chart (v i) (h i) (n i)) (g i))
    (N : b.PolyWord x) :
    b.PolyWord (fun i=>((v i).retained (l i) (h i) (j i) (d i)
      ((retain (chart (v i) (h i) (n i)) (g i) (pos i)).read (x i))).toNat) := by
  refine gateAt (n:=n) a D _ (r.readRaw pos N) ?_
  intro i
  let q := chart (v i) (h i) (n i)
  exact q.valid _ ((indices q (g i)).get ⟨_,Nat.mod_lt (x i) (pos i)⟩).isLt

#print axioms gateRead
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

variable {X Y Z : ι→Type} (a : ∀ i, Codec (X i)) (y : ∀ i, Codec (Y i)) (z : ∀ i, Codec (Z i))
local notation "Q" => fun i=>chart (v i) (h i) (n i)
local notation "O" => fun i=>Instance.retained (v i) (l i) (h i) (j i) (d i)
variable {g : ι→Control→Bool} (r : RouteCode b (fun i=>chart (v i) (h i) (n i)) g)
    (pos : ∀ i,0<Route.size (chart (v i) (h i) (n i)) (g i))
local notation "B0" => fun i=>retain ((Q) i) (g i) (pos i)
local notation "Dst" => fun i=>frame (a i) (y i) (z i) ((B0) i)
include r pos in
theorem gateFrame (input : Inputs b v l h j) (D : b.PolyWord d)
    (N : b.PolyWord x) (ok : ∀ i,x i<((Dst) i).size) :
    b.PolyWord (fun i=>(((O) i) (((Dst) i).read (x i)).2.2.2).toNat) := by
  refine (gateRead input D r pos (N.residue r.size)).congr ?_
  intro i
  rw [(crossing (a i) (y i) (z i) ((B0) i) ((B0) i) (x i) (ok i)).1]
  rfl

theorem masked {u : ι→Bool} {weight : ι→F.K}
    (T : b.PolyWord (fun i=>(u i).toNat)) (W : b.Computes sc weight) :
    b.Computes sc (fun i=>if u i then weight i else 0) := by
  refine (T.dry.branch Can.zero W).congr ?_
  intro i
  cases u i <;> rfl

#print axioms gateFrame
#print axioms masked
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))
variable (src : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (a i)))
    (dst : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (r i)))
    (hi : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))
    (sz : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*((Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size*(Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))))))
    (P : b.PolyWord p) (W : b.Computes sc wt)
local notation "Flex" => fun i=>Instance.flexRow (v i) (q i) (l i) (h i) (j i) (r i) (a i) (hi i) (w0 i) (e i) (wt i) (p i)

include src dst sz P W in
theorem flexPositive (input : Inputs b v l h j) (D : b.PolyWord a) (hp : ∀ i,0<(L) a i) :
    b.Computes rowTy (fun i=>opcode ((Flex) i)) := by
  refine Active.unary (r:=(Flex)) sz ?_ ?_
  · intro i
    unfold Instance.flexRow
    erw [dite_eq_left (hp i)]
    exact ⟨rfl,rfl,rfl⟩
  have ok (i : During (Size)) := i.hj
  have f : (b.scan (Size)).FreeReads b During.i := .scan b _
  have w0' := PolyMoves.transfer W f
  have rank := RouteCode.changeRank (src.scan (Size)) (dst.scan (Size))
    (fun i=>(A) i.i) (fun i=>(Y) i.i) (fun i=>(Z) i.i)
    (fun i=>hp i.i) (fun i=>hi i.i) (Bench.scanIndex sz) ok
  have gate := gateFrame (fun i : During (Size)=>(A) i.i) (fun i=>(Y) i.i) (fun i=>(Z) i.i)
    (dst.scan (Size)) (fun i=>hi i.i) (input.scan (Size)) (D.transfer f)
    (Bench.scanIndex sz) ok
  refine (Active.single (b:=b.scan (Size)) (src:=fun i=>p i.i) (P.transfer f) rank (masked (b:=b.scan (Size)) (weight:=fun i=>wt i.i) gate w0')).congr ?_
  intro i
  unfold Instance.flexRow
  erw [dite_eq_left (hp i.i)]
  rfl

#print axioms flexPositive
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

theorem RouteCode.pull {q : ι→Codec Control} {f : ι→Control→Bool}
    (a : RouteCode b q f) (u : κ→ι) :
    RouteCode (b.along u) (fun i=>q (u i)) (fun i=>f (u i)) := by
  have f : (b.along u).FreeReads b u := .along b u
  have word := PolyMoves.transfer a.word f
  exact ⟨a.raw.transfer f,word⟩

theorem Inputs.slice (a : Inputs b v l h j) (u : κ→ι) :
    Inputs (b.along u) (fun i=>v (u i)) (fun i=>l (u i)) (fun i=>h (u i)) (fun i=>j (u i)) := by
  have f : (b.along u).FreeReads b u := .along b u
  exact ⟨a.index.transfer f,a.strip.lift f,a.pages.lift f,a.guard.lift f,a.tree.pull (.along b u),
    a.stamp.transfer f,a.lower.transfer f,a.radius.transfer f⟩

#print axioms Inputs.slice
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))
variable (src : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (a i)))
    (dst : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (r i)))
    (hi : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))
    (sz : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*((Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size*(Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))))))
    (P : b.PolyWord p) (W : b.Computes sc wt)
local notation "Flex" => fun i=>Instance.flexRow (v i) (q i) (l i) (h i) (j i) (r i) (a i) (hi i) (w0 i) (e i) (wt i) (p i)

include sz in
theorem flexDry (hp : ∀ i,(L) a i=0) :
    b.Computes rowTy (fun i=>opcode ((Flex) i)) := by
  refine Active.unary (r:=(Flex)) sz ?_ ?_
  · intro i
    unfold Instance.flexRow
    erw [dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq (hp i)))]
    exact ⟨rfl,rfl,rfl⟩
  refine (Active.blankEdges (b:=b.scan (Size))).congr ?_
  intro i
  unfold Instance.flexRow
  erw [dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq (hp i.i)))]


include src dst sz P W in
theorem flexEither (input : Inputs b v l h j) (D : b.PolyWord a) :
    b.Computes rowTy (fun i=>opcode ((Flex) i)) := by
  refine PolyCan.testz src.size.dry ?_ ?_
  · let u := Subtype.val (p:=fun i=>(L) a i=0)
    exact flexDry (b:=b.along u) (v:=fun i=>v (u i)) (q:=fun i=>q (u i))
      (l:=fun i=>l (u i)) (h:=fun i=>h (u i)) (j:=fun i=>j (u i)) (r:=fun i=>r (u i))
      (w0:=fun i=>w0 (u i)) (p:=fun i=>p (u i)) (wt:=fun i=>wt (u i)) (a:=fun i=>a (u i))
      (fun i=>e (u i)) (fun i=>hi (u i)) (sz.transfer (.along b u)) (fun i=>i.property)
  · let u := Subtype.val (p:=fun i=>(L) a i≠0)
    have f : (b.along u).FreeReads b u := .along b u
    have ww := PolyMoves.transfer W f
    exact flexPositive (b:=b.along u) (v:=fun i=>v (u i)) (q:=fun i=>q (u i))
      (l:=fun i=>l (u i)) (h:=fun i=>h (u i)) (j:=fun i=>j (u i)) (r:=fun i=>r (u i))
      (w0:=fun i=>w0 (u i)) (p:=fun i=>p (u i)) (wt:=fun i=>wt (u i)) (a:=fun i=>a (u i))
      (fun i=>e (u i)) (src.pull u) (dst.pull u) (fun i=>hi (u i))
      (sz.transfer f) (P.transfer f) ww (input.slice u) (D.transfer f) (fun i=>Nat.pos_of_ne_zero i.property)

#print axioms flexEither
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))
variable (src : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (a i)))
    (dst : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (r i)))
    (hi : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))
    (sz : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*((Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size*(Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))))))
    (P : b.PolyWord p) (W : b.Computes sc wt)
local notation "Flex" => fun i=>Instance.flexRow (v i) (q i) (l i) (h i) (j i) (r i) (a i) (hi i) (w0 i) (e i) (wt i) (p i)

include src dst sz P W in
theorem flexCode (input : Inputs b v l h j) (D : b.PolyWord a) :
    b.Computes (.a rowTy) (fun i=>sequence ((v i).flex (q i) (l i) (h i) (j i) (a i) (r i)
      (p i) (wt i) (w0 i) (e i))) := by
  refine PolyCan.testz dst.size.dry ?_ ?_
  · let u := Subtype.val (p:=fun i=>(L) r i=0)
    refine (Active.blankRows (b:=b.along u)).congr ?_
    intro i
    unfold Instance.flex
    erw [dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq i.property))]
  let u := Subtype.val (p:=fun i=>(L) r i≠0)
  have f : (b.along u).FreeReads b u := .along b u
  have ww := PolyMoves.transfer W f
  have hi1 (i) : 0<(L) r (u i) := Nat.pos_of_ne_zero i.property
  have row := flexEither (b:=b.along u) (v:=fun i=>v (u i)) (q:=fun i=>q (u i))
    (l:=fun i=>l (u i)) (h:=fun i=>h (u i)) (j:=fun i=>j (u i)) (r:=fun i=>r (u i))
    (w0:=fun i=>w0 (u i)) (p:=fun i=>p (u i)) (wt:=fun i=>wt (u i)) (a:=fun i=>a (u i))
    (fun i=>e (u i)) (src.pull u) (dst.pull u) hi1 (sz.transfer f) (P.transfer f) ww
    (input.slice u) (D.transfer f)
  refine (Active.singleton (t:=rowTy) opcode (fun i=>(v (u i)).flexRow (q (u i)) (l (u i))
      (h (u i)) (j (u i)) (r (u i)) (a (u i)) (hi1 i) (w0 (u i)) (e (u i)) (wt (u i)) (p (u i))) row).congr ?_
  intro i
  unfold Instance.flex
  erw [dite_eq_left (hi1 i)]
  rfl

#print axioms flexCode
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))
variable (src : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (a i)))
    (dst : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (r i)))
    (hi : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))
    (sz : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*((Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size*(Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))))))
    (P : b.PolyWord p) (W : b.Computes sc wt)
local notation "Flex" => fun i=>Instance.flexRow (v i) (q i) (l i) (h i) (j i) (r i) (a i) (hi i) (w0 i) (e i) (wt i) (p i)

variable (hp : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (a i)))
local notation "Old" => fun i=>Instance.outerChart (v i) (q i) (l i) (h i) (j i) (a i) (hp i) (w0 i) (e i)
local notation "New" => fun i=>Instance.outerChart (v i) (q i) (l i) (h i) (j i) (r i) (hi i) (w0 i) (e i)
local notation "Seed" => fun i=>Ribbon.plusSeed ((Old) i) ((New) i) (p i) (wt i) (x i)
include src dst sz P W in
theorem seedRow (X : b.PolyWord x) :
    b.Computes rowTy (fun i=>opcode ((Seed) i)) := by
  refine Active.unary (r:=(Seed)) sz (fun _=>⟨rfl,rfl,rfl⟩) ?_
  have ok (i : During (Size)) := i.hj
  have f : (b.scan (Size)).FreeReads b During.i := .scan b _
  have rank := RouteCode.changeRank (src.scan (Size)) (dst.scan (Size))
    (fun i=>(A) i.i) (fun i=>(Y) i.i) (fun i=>(Z) i.i)
    (fun i=>hp i.i) (fun i=>hi i.i) (Bench.scanIndex sz) ok
  have ww := PolyMoves.transfer W f
  have u := Active.single (b:=b.scan (Size)) (src:=fun i=>p i.i) (weight:=fun _=>1)
    (P.transfer f) rank Can.one
  have z := Active.single (b:=b.scan (Size)) (src:=fun i=>x i.i) (weight:=fun i=>wt i.i)
    (X.transfer f) (Bench.scanIndex sz) ww
  exact Active.append (t:=edgeTy) edge
    (ys:=fun i : During (Size)=>[⟨p i.i,(((Old) i.i).rank (((New) i.i).read i.j)).val,1,0⟩])
    (zs:=fun i=>[⟨x i.i,i.j,wt i.i,0⟩]) (Small.self _) u z (Small.const _ 1) (Small.const _ 1)

#print axioms seedRow
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))
variable (src : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) 0))
    (dst : RouteCode b (fun i=>chart (v i) (h i) (pool (q i)))
      (fun i=>(v i).retained (l i) (h i) (j i) (r i)))
    (hi : ∀ i,0<Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))
    (sz : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*((Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size*(Route.size (chart (v i) (h i) (pool (q i))) ((v i).retained (l i) (h i) (j i) (r i)))))))
    (P : b.PolyWord p) (W : b.Computes sc wt)
local notation "Flex" => fun i=>Instance.flexRow (v i) (q i) (l i) (h i) (j i) (r i) (a i) (hi i) (w0 i) (e i) (wt i) (p i)

include src dst sz P W in
theorem restoreCode (X : b.PolyWord x) :
    b.Computes (.a rowTy) (fun i=>sequence ((v i).restore (q i) (l i) (h i) (j i) (r i)
      (p i) (wt i) (w0 i) (e i) (x i))) := by
  refine PolyCan.testz dst.size.dry ?_ ?_
  · let u := Subtype.val (p:=fun i=>(L) r i=0)
    refine (Active.blankRows (b:=b.along u)).congr ?_
    intro i
    unfold Instance.restore
    erw [dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq i.property))]
  let u := Subtype.val (p:=fun i=>(L) r i≠0)
  have f : (b.along u).FreeReads b u := .along b u
  have ww := PolyMoves.transfer W f
  have hi1 (i) : 0<(L) r (u i) := Nat.pos_of_ne_zero i.property
  have hp (i) := (v (u i)).stillLive (q (u i)) (l (u i)) (h (u i)) (j (u i)) 0 (r (u i))
    (Nat.zero_le _) (hi1 i)
  have row := seedRow (b:=b.along u) (v:=fun i=>v (u i)) (q:=fun i=>q (u i))
    (l:=fun i=>l (u i)) (h:=fun i=>h (u i)) (j:=fun i=>j (u i)) (r:=fun i=>r (u i))
    (w0:=fun i=>w0 (u i)) (p:=fun i=>p (u i)) (wt:=fun i=>wt (u i)) (a:=fun _=>0) (x:=fun i=>x (u i))
    (fun i=>e (u i)) (src.pull u) (dst.pull u) hi1 (sz.transfer f) (P.transfer f) ww
    hp (X.transfer f)
  refine (Active.singleton (t:=rowTy) opcode (fun i=>Ribbon.plusSeed
      ((v (u i)).outerChart (q (u i)) (l (u i)) (h (u i)) (j (u i)) 0 (hp i) (w0 (u i)) (e (u i)))
      ((v (u i)).outerChart (q (u i)) (l (u i)) (h (u i)) (j (u i)) (r (u i)) (hi1 i) (w0 (u i)) (e (u i)))
      (p (u i)) (wt (u i)) (x (u i))) row).congr ?_
  intro i
  unfold Instance.restore
  erw [dite_eq_left (hi1 i)]
  rfl

#print axioms restoreCode
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))

structure Router (b : Bench mode ι) (v : ι→Instance F.K) (l : ι→Nat→Bool) (h j : ι→Nat)
    (q : ι→Plan) (w0 ell : ι→Nat) : Prop where
  input : Inputs b v l h j
  raw : b.PolyWord (fun i=>(chart (v i) (h i) (pool (q i))).size)
  scale : b.PolyWord (fun i=>ell i*((shortChart (q i)).size*
    (Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))).size))
  label : b.PolyWord ell
  pos : ∀ i,0<ell i

namespace Router
variable (data : Router b v l h j q w0 ell)
include data

theorem extend (f : c.FreeReads b u) (size : c.size=fun i=>b.size (u i)) :
    Router c (fun i=>v (u i)) (fun i=>l (u i)) (fun i=>h (u i)) (fun i=>j (u i))
      (fun i=>q (u i)) (fun i=>w0 (u i)) (fun i=>ell (u i)) := by
  have g : c.PolyReads b u := ⟨f.1.toPoly _,f.2⟩
  cases c
  dsimp only [Bench.size] at size
  subst_vars
  have a := data.input
  exact ⟨⟨a.index.transfer f,a.strip.lift f,a.pages.lift f,a.guard.lift f,a.tree.pull g,
      a.stamp.transfer f,a.lower.transfer f,a.radius.transfer f⟩,
    data.raw.transfer f,data.scale.transfer f,data.label.transfer f,fun i=>data.pos _⟩

theorem clock (X : b.PolyWord x) :
    b.PolyWord (fun i=>usedRadius (h i) (j i) (x i-(ell i-1))) := by
  have r0 := data.input.radius
  have k0 := X.sub (data.label.sub (WordIn.wc 1))
  have test := k0.cmp ((WordIn.wc 2).mul r0)
  refine ⟨(PolyCan.branch test.dry (k0.sub r0).dry (Can.wc 0)).congr ?_, X.small.mono ?_⟩
  · intro i
    unfold usedRadius
    split <;> rfl
  · intro i
    unfold usedRadius
    split <;> omega
theorem route (R : b.PolyWord r) : RouteCode b (C) ((M) r) :=
  routeCode (n:=fun i=>pool (q i)) data.input R data.raw
theorem size (R : b.PolyWord r) : b.PolyWord (Size) := by
  refine (data.scale.mul (data.route R).size).congr ?_
  intro i
  simp only [Nat.mul_assoc]

#print axioms extend
#print axioms clock
#print axioms size
end Router
end
end HalitZiyaKARTALNative71.Score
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

namespace Shift
open Active
open EntryClock.Instance.Ribbon
variable {U n base m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

def relocate (n seed : Nat) (e : Port.Edge F.K) :=
  {e with src:=Port.tau n seed e.src}
def moveRow (n seed : Nat) (r : Row) :=
  {r with edges:=fun j=>(r.edges j).map (relocate n seed)}

theorem opcodeMove (r : Row) (n seed : Nat) (sh : Port.Shape) :
    opcode (r.copy n seed 1 sh Nat.zero_lt_one) = opcode (moveRow n seed r) := by
  have h : net (r.copy n seed 1 sh Nat.zero_lt_one) = net (moveRow n seed r) := by
    refine Tape.ext_look (by simp [net,moveRow,Port.Row.copy,Tape.tab]) edgesTy.pad ?_
    intro j hj
    have lt : j<r.size := by simpa [net,Tape.tab,Port.Row.copy] using hj
    simp only [net,moveRow,Port.Row.copy,Nat.one_mul,Tape.look_tab,ite_eq_left lt,
      Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_mul,Nat.zero_add,
      Port.Edge.copy]
    rfl
  rw [opcode,opcode,h]
  simp [moveRow,Port.Row.copy,Port.Row.block]

theorem moveStream (rs : List Row) (n seed j : Nat) (sh : Port.Shape) :
    (Port.splice n seed 1 Nat.zero_lt_one rs j sh).map opcode =
    (rs.map (moveRow n seed)).map opcode := by
  induction rs generalizing j sh with
  | nil=>rfl
  | cons r rs ih=>
    simp only [Port.splice,List.map_cons,opcodeMove,ih]

theorem tau {a : ι→Nat} (P : PolyCan mode B U s w x base) (N : PolyCan mode B U s w x n)
    (Y : PolyCan mode B U s w x a) (sn : Small B n) (sy : Small B a) :
    PolyCan mode B U s w x (fun i=>Port.tau (n i) (base i) (a i)) :=
  PolyCan.branch Y P (N.wadd Y (sn.add sy))

theorem moveEdges {es : ι→List (Port.Edge F.K)} {M : ι→Nat}
    (limit : Small B U) (P : PolyCan mode B U s w x base) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : PolyCan mode B U s edgesTy x (fun i=>edges (es i)))
    (sM : Small U M) (size : ∀ i,(es i).length ≤ M i)
    (src : ∀ i e,e∈es i → e.src ≤ M i) :
    PolyCan mode B U s edgesTy x (fun i=>edges ((es i).map (relocate (n i) (base i)))) := by
  let l i := (es i).length
  have sl : Small U l := sM.mono size
  refine listing (t:=edgeTy) edge _ limit (length Y (sl.trans limit)) sl
    (fun i=>List.length_map _) ?_
  let e (j:During l) := (es j.i)[j.j]'j.hj
  have read : PolyCan mode (fun j:During l=>B j.i) (fun j=>U j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((lift Y l).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have z := tau (lift P l) (lift N l) read.fst.fst (sn.reindex During.i)
    (((sM.trans limit).reindex During.i).mono (fun j=>src j.i (e j) (List.getElem_mem j.hj)))
  refine ((z.pair read.fst.snd).pair read.snd).congr ?_
  intro j
  rw [List.getElem_map]
  rfl

theorem moveOne {r : ι→Row} {M : ι→Nat}
    (limit : Small B U) (P : PolyCan mode B U s w x base) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : PolyCan mode B U s rowTy x (fun i=>opcode (r i)))
    (sM : Small U M) (size : ∀ i,single (r i) ≤ M i)
    (src : ∀ i j, j<(r i).size → ∀ e∈(r i).edges j,e.src ≤ M i) :
    PolyCan mode B U s rowTy x (fun i=>opcode (moveRow (n i) (base i) (r i))) := by
  let d i := (r i).size
  have sd : Small U d := sM.mono fun i=>Nat.le_trans (Nat.le_add_right ..) (size i)
  have E : PolyCan mode (fun j:During d=>B j.i) (fun j=>U j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges j.j)) := by
    refine ((lift Y.snd.snd d).look Can.second).congr ?_
    intro j
    change (net (r j.i)).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left j.hj]
  have out := moveEdges (limit.reindex During.i) (lift P d) (lift N d) (sn.reindex During.i) E
    (sM.reindex During.i)
    (fun j=>Nat.le_trans (entryBound (fun i=>((r j.i).edges i).length) j.hj)
      (Nat.le_trans (Nat.le_add_left ..) (size j.i)))
    (fun j=>src j.i _ j.hj)
  have D : PolyCan mode B U s w x d := Y.snd.snd.len (sd.trans limit)
  exact Y.fst.pair (Y.snd.fst.pair
    (PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((moveRow (n i) (base i) (r i)).edges j)) D out
      (sd.trans limit) sd))
theorem place (limit : Small B U) (P : PolyCan mode B U s w x base) (N : PolyCan mode B U s w x n) (sn : Small B n)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence ((A i).place (n i) (base i))) := by
  let len i := (A i).rows.length
  have sl : Small U len := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  let r (j:During len) := (A j.i).rows[j.j]'j.hj
  have read : PolyCan mode (fun j:During len=>B j.i) (fun j=>U j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((lift Y len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : single (r j) ≤ (A j.i).fee := by
    have eq := chargeRead (A j.i).rows (Port.scans 1) j.hj
    have le := entryBound (chargeAt (A j.i).rows (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact le
  have z := moveOne (limit.reindex During.i) (lift P len) (lift N len) (sn.reindex During.i) read
    (sa.reindex During.i) mx (fun j d hd e he=>by
      have h := Offset.srcBound _ (A j.i).good _ (List.getElem_mem j.hj) d hd e he
      rw [Nat.zero_add] at h
      exact Nat.le_trans h (Rows.Raw.listSize _))
  have v : PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence ((A i).rows.map (moveRow (n i) (base i)))) := by
    refine listing (t:=rowTy) opcode _ limit L sl (fun _=>List.length_map _) (z.congr ?_)
    intro j
    rw [List.getElem_map]
  refine v.congr ?_
  intro i
  rw [sequence,sequence,expand (t:=rowTy) opcode,expand (t:=rowTy) opcode,Port.Box.place,moveStream]


#print axioms place
end Shift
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
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shift
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

def addRow {l : Nat} (pos : 0<l) (a b : Nat) : Row :=
  ⟨0,l,fun j=> [⟨a,j,1,0⟩,⟨b,j,1,0⟩],pos,Nat.one_dvd _⟩

theorem addOne {a b : ι→Nat} (limit : Small B U)
    (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence [addRow (pos i) (a i) (b i)]) := by
  let r i := addRow (pos i) (a i) (b i)
  have cells := edgePair (limit.reindex (During.i (n:=m))) (lift left m) (lift right m) Can.second
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
      M cells (sm.trans limit) sm
  exact singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))

theorem increase {a b : ι→Nat} (limit : Small B U)
    (N : PolyCan mode B U s w x n) (sn : Small B n)
    (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence (augment (A i) false (pos i) (n i) (a i) (b i))) := by
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  have endp := tau right N L sn (sl.trans limit)
  have start := place limit right N sn Y sa
  exact append (t:=rowTy) opcode (ys:=fun i=>(A i).place (n i) (b i))
    (zs:=fun i=>[addRow (pos i) (a i) ((A i).dest (n i) (b i))]) limit start
      (addOne limit left endp pos M sm) (by simpa only [place_length] using sl) (Small.const _ 1)

#print axioms addOne
#print axioms increase

end Shift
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
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shift
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem invert [Char0] (limit : Small B U) (N : PolyCan mode B U s w x n)
    (sn : Small U n) :
    PolyCan mode B U s sc x (fun i=>(division (F:=F)).inv (n i)) := by
  have value : PolyCan mode B U s sc x (fun i=>(Nat.cast (n i+1):F.K)) := by
    refine PolyCan.loop (t:=sc) (v:=fun _ y=>(Nat.cast (y+1):F.K)) N ?_ ?_ (sn.trans limit) sn
    · simpa only [Nat.zero_add,natCast_one] using
        (show PolyCan mode B U s sc x (fun _=>1) from Can.one)
    · simp only [natCast_succ]
      exact Can.add Can.second.snd Can.one
  exact Can.inv value (fun _=>Venue.cast_nz.mpr (Nat.succ_ne_zero _))

theorem weight {z : ι→F.K} (limit : Small B U)
    (Z : PolyCan mode B U s sc x z)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    Code mode B U s x (fun i=>weigh (z i) (A i)) := by
  let terms (i:ι) : List (Term F.K (k i) (m i) (g i)) := [(⟨fun _=>z i,id,fun _ h=>h⟩,A i)]
  let r i := Port.Box.join (terms i) (pos i)
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  have endp := Active.tau (Can.wc 0) L (Small.const _ 0) (sl.trans limit)
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) M ?_ (sm.trans limit) sm
    exact singleton (t:=edgeTy) edge (fun j : During m=>⟨(A j.i).dest 0 0,j.j,z j.i,0⟩)
      (((lift endp m).pair Can.second).pair ((Can.wc 0).pair (lift Z m)))
  have last := singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))
  have start := Active.place limit (Can.wc 0) (Small.const _ 0) Y sa
  have all := append (t:=rowTy) opcode (ys:=fun i=>(A i).place 0 0)
    (zs:=fun i=>[r i]) limit start last (by simpa only [place_length] using sl) (Small.const _ 1)
  refine all.congr ?_
  intro i
  dsimp only
  rw [EntryClock.Instance.Ribbon.weigh,Port.Box.mix,dite_eq_left (pos i)]
  simp only [r,terms,sequence,Port.Box.liveMix,Port.Box.stage,List.append_nil]

#print axioms invert
#print axioms weight
end Shift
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
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shift
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem empty (limit : Small B U) :
    PolyCan mode B U s (.a rowTy) x (fun _=>sequence []) := by
  refine listing (t:=rowTy) opcode (fun _=>[]) limit (Can.wc 0) (Small.const U 0) (fun _=>rfl) ?_
  exact ⟨0,.inert _ _,0,0,fun j=>absurd j.hj (Nat.not_lt_zero _)⟩

abbrev stateTy := p (.a rowTy) (p w (p w w))
def state (z : LoopRow F.K) : stateTy.Cell := (sequence z.rows,z.b,z.p,z.y)

theorem proceed [Char0] {r j : ι→Nat} {z : ι→LoopRow F.K} (limit : Small B U)
    (R : PolyCan mode B U s w x r) (sr : Small U r)
    (J : PolyCan mode B U s w x j) (sj : Small U j)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (left : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee))
    (right : Code mode B U s x C) (sc : Small U (fun i=>(C i).fee))
    (Z : PolyCan mode B U s stateTy x (fun i=>state (z i)))
    (sz : Small U (fun i=>(z i).rows.length)) :
    PolyCan mode B U s stateTy x (fun i=>state
      (EntryClock.Instance.Ribbon.advance division (pos i) (A i) (C i) (r i) (j i) 0 (z i))) := by
  let inv := division (F:=F)
  let c i := EntryClock.Instance.Ribbon.weigh (inv.inv (j i)) (C i)
  let e i := EntryClock.Instance.Ribbon.weigh (inv.inv (r i-(j i+1))) (A i)
  let v i := 0+(z i).rows.length
  let bs i := (c i).place (v i) (z i).b
  let ib i := (c i).dest (v i) (z i).b
  let zero i := Port.Box.skip (K:=F.K) (k:=k i) (m:=m i) (g:=g i)
  let t i := v i+(bs i).length
  let ps i := augment (zero i) false (pos i) (t i) (z i).p (ib i)
  let ip i := t i+(ps i).length
  let ys i := augment (e i) false (pos i) (ip i) (ip i) (z i).y
  have sc' : Small U (fun i=>(c i).fee) := (sc.add ((Small.const _ 2).mul sm)).mono
    fun i=>Nat.le_of_eq (weighBill (pos i) _ 0 id _).1
  have se' : Small U (fun i=>(e i).fee) := (sa.add ((Small.const _ 2).mul sm)).mono
    fun i=>Nat.le_of_eq (weighBill (pos i) _ 0 id _).1
  have codeC := weight limit (invert limit J sj) pos M sm right sc
  have nxt := J.wadd (Can.wc 1) (((sj.add (.const _ 1)).trans limit))
  have codeE := weight limit (invert limit (R.wsub nxt (sr.trans limit).sub) sr.sub) pos M sm left sa
  have V : PolyCan mode B U s w x v := by
    simp only [v,Nat.zero_add]
    exact length (t:=rowTy) (f:=opcode) (ys:=fun i=>(z i).rows) Z.fst (sz.trans limit)
  have sv : Small U v := by simpa only [v,Nat.zero_add] using sz
  have SB : Small U (fun i=>(c i).rows.length) := sc'.mono fun _=>Rows.Raw.listSize _
  have sb : Small U (fun i=>(bs i).length) := by simpa only [bs,place_length] using SB
  have start := place limit Z.snd.fst V (sv.trans limit) codeC sc'
  have lc := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(c i).rows) codeC (SB.trans limit)
  have ptr := tau Z.snd.fst V lc (sv.trans limit) (SB.trans limit)
  have st := sv.add sb
  have lb := length (t:=rowTy) (f:=opcode) (ys:=bs) start (sb.trans limit)
  have T := V.wadd lb (st.trans limit)
  have middle := increase (A:=zero) limit T (st.trans limit) Z.snd.snd.fst ptr pos M sm
    (empty limit) (Small.const _ 0)
  have sp : Small U (fun i=>(ps i).length) := Small.const _ 1
  have lp := length (t:=rowTy) (f:=opcode) (ys:=ps) middle (sp.trans limit)
  have sip := st.add sp
  have IP := T.wadd lp (sip.trans limit)
  have last := increase limit IP (sip.trans limit) IP Z.snd.snd.snd pos M sm codeE se'
  have sy : Small U (fun i=>(ys i).length) := by
    simp only [ys,augment,List.length_append,place_length,List.length_cons,List.length_nil]
    exact (se'.mono (fun _=>Rows.Raw.listSize _)).add (.const _ 1)
  have ly := length (t:=rowTy) (f:=opcode) (ys:=ys) last (sy.trans limit)
  have mid := append (t:=rowTy) opcode (ys:=ps) (zs:=ys) limit middle last sp sy
  have plus := append (t:=rowTy) opcode (ys:=bs) (zs:=fun i=>ps i++ys i) limit start mid sb
    (by simpa only [List.length_append] using sp.add sy)
  have stream := append (t:=rowTy) opcode (ys:=fun i=>(z i).rows) (zs:=fun i=>bs i++(ps i++ys i))
    limit Z.fst plus sz (by simpa only [List.length_append] using sb.add (sp.add sy))
  exact stream.pair (ptr.pair (IP.pair (IP.wadd ly ((sip.add sy).trans limit))))

#print axioms empty
#print axioms proceed
end Shift
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {B n m g k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300
set_option synthInstance.maxSize 512
noncomputable section
open Active
abbrev RowsCode (b : Bench mode ι) (B : ι→Nat) (rs : ι→List Row) :=
  PolyCan mode B b.size b.tray (.a rowTy) b.env (fun i=>sequence (rs i))
structure Enrolled (b : Bench mode ι) (B : ι→Nat) (rs : ι→List Row) : Prop where
  code : RowsCode b B rs
  short : Small b.size (fun i=>(rs i).length)

def ambient (b : Bench mode ι) (B : ι→Nat) : Bench mode ι := ⟨B,b.tray,b.env⟩
structure Routed (b : Bench mode ι) (B : ι→Nat) (y : ι→Nat→List Row) : Prop where
  emit : ∀ {κ : Type} (u : κ→ι) {t : κ→Nat}, (ambient (b.along u) (fun i=>B (u i))).WordIn (b.along u).size t →
    Enrolled (b.along u) (fun i=>B (u i)) (fun j=>y (u j) (t j))

def concat (a d : Nat→List Row) (t : Nat) := a t ++ d (t+(a t).length)
variable {r s : ι→Nat→List Row} {rs : ι→List Row}

theorem up {t : Ty} {x : ι→t.Cell} (lim : Small B b.size) (h : b.Computes t x) :
    PolyCan mode B b.size b.tray t b.env x :=
  PolyCan.weaken h lim (Small.self _)

theorem blank (lim : Small B b.size) : RowsCode b B (fun _=>[]) := Shift.empty lim

theorem select {P : ι→Prop} (lim : Small B b.size) (test : b.Decides P)
    (y : RowsCode (b.onlyWhere P) (fun i=>B i.val) (fun i=>rs i.val))
    (n : RowsCode (b.onlyWhere (fun i=>¬P i)) (fun i=>B i.val) (fun i=>rs i.val)) :
    RowsCode b B rs := by
  obtain ⟨z,h,e⟩ := test
  exact PolyCan.testz (up lim h.dry)
    (n.reindex (fun i:{i//z i=0}=>⟨i.val,fun a=>(e i.val).mp a i.property⟩))
    (y.reindex (fun i:{i//z i≠0}=>⟨i.val,(e i.val).mpr i.property⟩))

theorem byPos (lim : Small B b.size) (h : b.PolyWord n)
    (yes : RowsCode (b.onlyWhere (fun i=>0<n i)) (fun i=>B i.val) (fun i=>rs i.val))
    (no : ∀ i,¬0<n i → rs i=[]) : RowsCode b B rs := by
  refine select lim (Decides.lt (WordIn.wc 0) h) yes ?_
  exact (blank (b:=b.onlyWhere (fun i=>¬0<n i)) (lim.reindex Subtype.val)).congr
    fun i=>congrArg sequence (no i.val i.property).symm
theorem Enrolled.length (lim : Small B b.size) (h : Enrolled b B rs) :
    (ambient b B).WordIn b.size (fun i=>(rs i).length) :=
  ⟨Active.length (t:=rowTy) (f:=opcode) (ys:=rs) h.code (h.short.trans lim),h.short.trans lim⟩

theorem Routed.join (a : Routed b B r) (d : Routed b B s) (lim : Small B b.size) :
    Routed b B (fun i=>concat (r i) (s i)) := by
  constructor
  intro κ u t p₀
  have x := a.emit u p₀
  have z := d.emit u (p₀.add (x.length (lim.reindex u)))
  exact ⟨Active.append (t:=rowTy) opcode (ys:=fun i=>r (u i) (t i))
    (zs:=fun i=>s (u i) (t i+(r (u i) (t i)).length))
    (lim.reindex u) x.code z.code x.short z.short,
    (x.short.add z.short).mono (fun i=>Nat.le_of_eq (List.length_append ..))⟩

theorem Routed.start (a : Routed b B r) : RowsCode b B (fun i=>r i 0) :=
  (a.emit id (.wc 0)).code
theorem Routed.along (a : Routed b B r) (u : κ→ι) :
    Routed (b.along u) (fun i=>B (u i)) (fun i=>r (u i)) :=
  ⟨fun {_} f {_} p=>a.emit (fun i=>u (f i)) p⟩

variable {A : ∀ i,Port.Box F.K (k i) (m i) (g i)}
theorem relocate (lim : Small B b.size) (h : RowsCode b B (fun i=>(A i).rows))
    (sm : Small b.size (fun i=>(A i).fee)) (p₀ : (ambient b B).WordIn b.size n) :
    RowsCode b B (fun i=>(A i).place (n i) (n i)) := by
  have sa := sm.mono (fun i=>Rows.Raw.listSize (A i).rows)
  refine Can.pipe (Can.pair p₀.dry h) ?_
  refine (PolyCan.of_can (Offset.streamCode (rs:=fun i=>(A i).rows)
    (s:=p w (.a rowTy)) Can.first p₀.small (sm.trans lim) Can.second (fun _=>Nat.le_refl _)
    (fun i r hr j hj e he=>Nat.le_trans (Offset.srcBound _ (A i).good r hr j hj e he)
      (by rw [Nat.zero_add];exact Rows.Raw.listSize _))) (sa.add sm)).congr ?_
  intro i
  change vec id (Offset.stream (n i) (A i).rows).toArray = sequence ((A i).place (n i) (n i))
  rw [Offset.base,Port.Box.place,Offset.splice,Nat.zero_add]

theorem launchReady (lim : Small B b.size) (h : RowsCode b B (fun i=>(A i).rows))
    (sm : Small b.size (fun i=>(A i).fee)) (w₀ : b.PolyWord m) :
    Routed b B (fun i=>Ribbon.launch (A i)) := by
  constructor
  intro κ u t p₀
  have fee := sm.reindex u
  refine ⟨byPos (lim.reindex u) (draw (PolyReads.along b u) w₀) ?_ ?_,fee.mono ?_⟩
  · let c := (b.along u).onlyWhere (fun i=>0<m (u i))
    let f (i:{j//0<m (u j)}) := u i.val
    have a : (ambient c (fun i=>B (f i))).WordIn c.size (fun i=>t i.val) :=
      p₀.transfer (.along (ambient (b.along u) (fun i=>B (u i))) Subtype.val)
    refine (relocate (A:=fun i=>A (f i)) (b:=c) (lim.reindex f) (h.reindex f)
      (sm.reindex f) a).congr ?_
    intro i
    dsimp only
    rw [Ribbon.launch,ite_eq_left i.property]
  · intro i he;rw [Ribbon.launch,ite_eq_right he]
  · intro i;rw [Ribbon.launch];split
    · rw [Port.Box.place_length];exact Rows.Raw.listSize _
    · exact Nat.zero_le _
#print axioms Routed.join
#print axioms launchReady
end
end HalitZiyaKARTALNative71.Outer
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))

namespace Router
open Outer
variable (data : Router b v l h j q w0 ell)
include data
local notation "Rad" => fun (k : ι→Nat) (i : ι)=>usedRadius (h i) (j i) (k i-(ell i-1))
local notation "FL" => fun i=>Instance.flex (v i) (q i) (l i) (h i) (j i) (a i) (r i) (p i) (wt i) (w0 i) (Router.pos data i)
local notation "RS" => fun i=>Instance.restore (v i) (q i) (l i) (h i) (j i) (r i) (p i) (wt i) (w0 i) (Router.pos data i) (x i)
variable {B : ι→Nat} (lim : Small B b.size)
include lim
theorem forward (D : b.PolyWord a) (R : b.PolyWord r) (P : b.PolyWord p) (W : b.Computes sc wt) :
    Enrolled b B (FL) := by
  refine ⟨up lim (flexCode data.pos (data.route D) (data.route R) (data.size R) P W data.input D),?_⟩
  refine (Small.const _ 1).mono ?_
  intro i
  unfold Instance.flex
  split <;> simp

theorem reverse (R : b.PolyWord r) (P : b.PolyWord p) (W : b.Computes sc wt) (X : b.PolyWord x) :
    Enrolled b B (RS) := by
  refine ⟨up lim (restoreCode data.pos (data.route (WordIn.wc 0)) (data.route R) (data.size R) P W X),?_⟩
  refine (Small.const _ 1).mono ?_
  intro i
  unfold Instance.restore
  split <;> simp

#print axioms forward
#print axioms reverse
end Router
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))

namespace Router
open Outer
variable (data : Router b v l h j q w0 ell)
include data
local notation "Rad" => fun (k : ι→Nat) (i : ι)=>usedRadius (h i) (j i) (k i-(ell i-1))
local notation "FL" => fun i=>Instance.flex (v i) (q i) (l i) (h i) (j i) (a i) (r i) (p i) (wt i) (w0 i) (Router.pos data i)
local notation "RS" => fun i=>Instance.restore (v i) (q i) (l i) (h i) (j i) (r i) (p i) (wt i) (w0 i) (Router.pos data i) (x i)
variable {B : ι→Nat} (lim : Small B b.size)
include lim

open Ribbon
variable {k0 m0 g : ι→Nat} {box : ∀ i,Port.Box F.K (k0 i) (m0 i) (g i)}
local notation "Start" => fun i=>p i+List.length (launch (box i) (p i))
local notation "Prev" => fun i=>x i+1
local notation "Init" => fun i=>Instance.flex (v i) (q i) (l i) (h i) (j i) ((Rad) (Prev) i)
    ((Rad) x i) (p i) 1 (w0 i) (Router.pos data i)
local notation "Body" => fun i=>launch (box i) (p i+List.length ((Init) i))
local notation "Slide" => fun i=>((Init) i) ++ ((Body) i)
local notation "Inv" => division (F:=F)
variable [Char0]

theorem ascend (X : b.PolyWord x) (P : b.PolyWord p)
    (program : Routed b B (fun i=>launch (box i))) :
    RowsCode b B (fun i=>launch (box i) (p i) ++
      (v i).flex (q i) (l i) (h i) (j i) ((Rad) x i) ((Rad) (Prev) i) ((Start) i)
        ((Inv).inv (x i)) (w0 i) (data.pos i)) := by
  have wz := Shift.invert (Small.self b.size) X.dry X.small
  have start : (ambient b B).WordIn b.size p := ⟨up lim P.dry,P.small.trans lim⟩
  have launch0 : Enrolled b B (fun i=>launch (box i) (p i)) := program.emit id start
  let c0 := b.extend Ty.w (Start)
  have f : c0.FreeReads b id := .extend b _
  have e := data.extend f rfl
  have ws := PolyMoves.transfer wz f
  have pos : c0.PolyWord (Start) := ⟨Can.second,P.small.add launch0.short⟩
  have l0 := e.forward (B:=B) lim ((data.clock X).transfer f)
    ((data.clock (X.add (WordIn.wc 1))).transfer f) pos ws
  have next := start.add (launch0.length lim)
  have out := Can.pipe (Can.pair Can.id next.dry) l0.code
  exact Active.append (t:=rowTy) opcode (ys:=fun i=>launch (box i) (p i))
    (zs:=fun i=>(v i).flex (q i) (l i) (h i) (j i) ((Rad) x i) ((Rad) (Prev) i) ((Start) i)
        ((Inv).inv (x i)) (w0 i) (data.pos i)) lim launch0.code out launch0.short l0.short

#print axioms ascend
end Router
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Instance
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {q : ι→Plan} {w0 ell p a r : ι→Nat} {wt : ι→F.K}
    (e : ∀ i,0<ell i)
local notation "C" => fun i=>chart (v i) (h i) (pool (q i))
local notation "M" => fun (u : ι→Nat) (i : ι)=>Instance.retained (v i) (l i) (h i) (j i) (u i)
local notation "L" => fun (u : ι→Nat) (i : ι)=>Route.size ((C) i) ((M) u i)
local notation "A" => fun i=>labelCodec (e i)
local notation "Y" => fun i=>shortChart (q i)
local notation "Z" => fun i=>Codec.bank (Twin.digits (w0 i) 17) (fun _=>Twin.blank (w0 i)) (Shared.ticks (q i))
local notation "Size" => fun i=>ell i*(Codec.size ((Y) i)*(Codec.size ((Z) i)*((L) r i)))

namespace Router
open Outer
variable (data : Router b v l h j q w0 ell)
include data
local notation "Rad" => fun (k : ι→Nat) (i : ι)=>usedRadius (h i) (j i) (k i-(ell i-1))
local notation "FL" => fun i=>Instance.flex (v i) (q i) (l i) (h i) (j i) (a i) (r i) (p i) (wt i) (w0 i) (Router.pos data i)
local notation "RS" => fun i=>Instance.restore (v i) (q i) (l i) (h i) (j i) (r i) (p i) (wt i) (w0 i) (Router.pos data i) (x i)
variable {B : ι→Nat} (lim : Small B b.size)
include lim

open Ribbon
variable {k0 m0 g : ι→Nat} {box : ∀ i,Port.Box F.K (k0 i) (m0 i) (g i)}
local notation "Start" => fun i=>p i+List.length (launch (box i) (p i))
local notation "Prev" => fun i=>x i+1
local notation "Init" => fun i=>Instance.flex (v i) (q i) (l i) (h i) (j i) ((Rad) (Prev) i)
    ((Rad) x i) (p i) 1 (w0 i) (Router.pos data i)
local notation "Body" => fun i=>launch (box i) (p i+List.length ((Init) i))
local notation "Slide" => fun i=>((Init) i) ++ ((Body) i)
local notation "Inv" => division (F:=F)
variable [Char0]

theorem descend (X : b.PolyWord x) (P : b.PolyWord p)
    (program : Routed b B (fun i=>launch (box i))) :
    RowsCode b B (fun i=>(Slide) i ++
      (v i).restore (q i) (l i) (h i) (j i) ((Rad) x i) 0
        ((Inv).inv (x i)) (w0 i) (data.pos i) (p i+((Slide) i).length)) := by
  have wz := Shift.invert (Small.self b.size) X.dry X.small
  have start : (ambient b B).WordIn b.size p := ⟨up lim P.dry,P.small.trans lim⟩
  have h0 := data.forward (wt:=fun _=>1) lim (data.clock (X.add (WordIn.wc 1))) (data.clock X) P Can.one
  have launch0 : Enrolled b B (Body) := program.emit id (start.add (h0.length lim))
  have slide : Enrolled b B (Slide) :=
    ⟨Active.append (t:=rowTy) opcode (ys:=(Init)) (zs:=(Body))
      lim h0.code launch0.code h0.short launch0.short,
      (h0.short.add launch0.short).mono (fun i=>Nat.le_of_eq (List.length_append ..))⟩
  let extra i := p i+((Slide) i).length
  let c0 := b.extend Ty.w extra
  have f : c0.FreeReads b id := .extend b _
  have e := data.extend f rfl
  have ws := PolyMoves.transfer wz f
  have pos : c0.PolyWord extra := ⟨Can.second,P.small.add slide.short⟩
  have l0 := e.reverse (B:=B) lim ((data.clock X).transfer f) (WordIn.wc 0) ws pos
  have next := start.add (slide.length lim)
  have out := Can.pipe (Can.pair Can.id next.dry) l0.code
  exact Active.append (t:=rowTy) opcode (ys:=(Slide))
    (zs:=fun i=>(v i).restore (q i) (l i) (h i) (j i) ((Rad) x i) 0
        ((Inv).inv (x i)) (w0 i) (data.pos i) (extra i)) lim slide.code out slide.short l0.short

#print axioms descend
end Router
end
end HalitZiyaKARTALNative71.Score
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

def count (j : Domain) (low : Nat→Bool) := (plans (level j) (large j) low).length

omit F in
theorem smallCount (j : ι→Domain) (low : ι→Nat→Bool) :
    Small (fun i=>activeSpan (j i)) (fun i=>count (j i) (low i)) := by
  refine ((((Small.const _ 3).mul smallB).add (Small.const _ 2)).reindex j).mono ?_
  intro i
  have dim := dimensions _ (large (j i))
  have h := (Meter.geometry dim.2.1 dim.2.2.1 rfl).1
  refine Nat.le_trans (Serial.listBound _ (large (j i)) (low i)) ?_
  unfold Meter.lastIndex
  omega

abbrev selectTy := p keyTy Planner.visitTy
def selected (j : Domain) (low : Nat→Bool) : selectTy.Cell :=
  (key j.val,Planner.encodeLow (heightIndex (level j)) low)
theorem countCode (j : ι→Domain) (low : ι→Nat→Bool) :
    Scaled mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) (fun i=>span (j i))
      selectTy w (fun i=>selected (j i) (low i)) (fun i=>count (j i) (low i)) := by
  have data : Can mode (fun i=>N (j i)) selectTy planTy (fun i=>selected (j i) (low i))
      (fun i=>planData (level (j i))) (fun i=>span (j i)) :=
    Can.first.then_do (planCode (fun i=>(j i).val))
  have len (i : ι) := Planner.catalogLength (level (j i)) (large (j i)) (low i)
  have sn := (smallCount j low).trans (smallActive.reindex j)
  exact Scaled.base (((data.snd.look Can.second.fst).snd.len
      (sn.mono (fun i=>Nat.le_of_eq (len i)))).congr len)

theorem pieceFee {k m g : Nat} (p : Port.Box F.K k m g) (xs : List (Port.Box F.K k m g))
    (h : p ∈ xs) : p.fee ≤ (Port.Box.chain xs).fee := by
  induction xs with
  | nil=>cases h
  | cons x xs ih=>
    rw [Port.Box.chain,Port.Box.serial_fee]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)
#print axioms countCode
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
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Copy
open Offset

theorem scaledAcross {k m g L U S : ι→Nat}
    (v : ∀ i, Port.Box F.K (k i) (m i) (g i)) (pos : ∀ i, 0<L i) (pm : ∀ i, 0<m i)
    (eq : ∀ i, L i*m i=S i)
    (P : PolyCan mode B U s w x S)
    (H : PolyCan mode B U s w x m)
    (Y : PolyCan mode B U s (.a rowTy) x (fun i=>sequence (v i).rows))
    (ss : Small B S) (su : Small B U) (sf : Small U (fun i=>(v i).fee)) :
    Scaled mode B U S s (.a rowTy) x
      (fun i=>sequence ((v i).across (pos i)).rows) := by
  have ps (i : ι) : 0<S i := by rw [←eq]; exact Nat.mul_pos (pos _) (pm _)
  have sm : Small B m := ss.mono fun i=>by rw [←eq]; exact Nat.le_mul_of_pos_left _ (pos i)
  have small : ∀ i, L i ≤ S i := fun i=>by rw [←eq]; exact Nat.le_mul_of_pos_right _ (pm i)
  have a := (Scaled.ofPoly P ps).pair ((Scaled.ofPoly H ps).pair (Scaled.ofPoly Y ps))
  refine a.pipe (Scaled.of_can (acrossCode v pos Can.second.fst ?_ Can.second.snd
    sm (ss.mono small) (sf.trans su)) sf (fun i=>Nat.mul_le_mul_right _ (small i)))
  refine (Can.first.wdiv Can.second.fst ss.div).congr ?_
  intro i
  rw [←eq i,Nat.mul_div_cancel _ (pm i)]
#print axioms scaledAcross

end Copy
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

namespace Copy
open Offset

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
variable [Char0]
set_option exponentiation.threshold 4660
local notation "Inv" => division (F:=F)
variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "u" => level
local notation "Box" => fun i => innerBox (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Bits" => fun i => innerBits (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)

theorem feeSmall : Small (U) (fun i=>((Box) i).fee) := by
  have sg : Small (U) (fun i=>Meter.g (u (j i))) :=
    (smallG.reindex j).mono fun i=>Nat.le_of_eq (dy (j i))
  exact (((Small.const _ 192).mul sg).mul ((Small.self _).mul (sg.pow 4660))).mono
    (fun i=>innerFee (Inv) (u (j i)) (large (j i)) (low i) (idx i))

theorem jobRows
    (P : PolyCan mode (N0) (U) s w x (S))
    (H : PolyCan mode (N0) (U) s w x (fun i=>2^((Bits) i)))
    (Y : PolyCan mode (N0) (U) s (.a rowTy) x (fun i=>sequence ((Box) i).rows)) :
    Scaled mode (N0) (U) (S) s (.a rowTy) x
      (fun i=>sequence (explicitOne (Inv) (u (j i)) (large (j i)) (low i)
        (rowSource (Inv) (u (j i)) (large (j i)) (low i)) (idx i)).val.rows) := by
  have eq (i : ι) :
      2^(Meter.g (u (j i)) - (Bits) i) * 2^((Bits) i) = span (j i) := by
    rw [←Nat.pow_add,Nat.sub_add_cancel (innerRoom (Inv) _ _ _ (idx i)),dy]
    rfl
  refine (scaledAcross (Box) (fun _=>Nat.two_pow_pos _) (fun _=>Nat.two_pow_pos _)
    eq P H Y (smallSpan.reindex j) (smallActive.reindex j) (feeSmall j low idx)).congr ?_
  intro i
  rw [innerPadded]
#print axioms feeSmall
#print axioms jobRows

end Copy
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
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

theorem liveRows
    (Y : PolyCan mode (N0) (U) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence ((Box) i).rows)) :
    Scaled mode (N0) (U) (fun i=>span (j i)) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence (explicitOne (Inv) ((v) i) (large (j i)) (low i)
        (rowSource (Inv) ((v) i) (large (j i)) (low i)) (idx i)).val.rows) := by
  have keyRead : PolyCan mode (N0) (U) liveTy keyTy (liveInput j low idx)
      (fun i=>key (j i).val) := Can.first.fst
  exact Copy.jobRows j low idx
    (Can.pipe keyRead (Can.reindex spanCode j)) (innerSize j low idx) Y
#print axioms liveRows

end
end Planner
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
def Inner (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    PolyCan mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) Planner.liveTy (.a rowTy)
      (Planner.liveInput j low idx)
      (fun i=>sequence (innerBox (Inv) (level (j i)) (large (j i)) (low i) (idx i)).rows)


end Emit
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Emit
open EntryClock EntryClock.Instance EntryClock.Instance.Copies PaperCompact
open Lean.Grind Graph Graph.Signed PhaseClock PaperCompact.Cross
open Port Port.Box
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
noncomputable section
variable {K : Type} [CommRing K] (low : Nat → Bool)
variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
    (source : HeightSource inv u large low)
def boxes :=
  List.ofFn (fun i=>(explicitOne inv u large low source i).val)

theorem homeChain :
    (explicitHome inv u large low source).val =
      Port.Box.chain (boxes low inv u large source) := by
  refine Eq.trans (b:=(explicitAll inv u large low source).val) ?_ ?_
  · unfold explicitHome
    generalize explicitAll inv u large low source = candidate
    rcases candidate with ⟨p,h,a,b⟩
    rfl
  rfl

#print axioms homeChain
end
end HalitZiyaKARTALNative71.Emit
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

def windows (j : Domain) (low : Nat→Bool) :=
  boxes low (Inv) (level j) (large j) (rowSource (Inv) (level j) (large j) low)

theorem windowsLength (j : Domain) (low : Nat→Bool) :
    (windows (F:=F) j low).length = count j low := List.length_ofFn

theorem liveEquality (j : Domain) (z : Stage.Tag) (e : z.kind=5) :
    chunk (F:=F) j z = Port.Box.chain (windows (F:=F) j z.low) := by
  have h : Stage.decode (Inv) (level j) (large j) z = .inr z.low := by
    unfold Stage.decode
    rw [e]
    rfl
  rw [chunk,h]
  exact homeChain _ _ _ _ _

theorem emitWindows (active : Inner (F:=F) mode)
    (j : ι→Domain) (low : ι→Nat→Bool)
    (fee : ∀ i,(Port.Box.chain (windows (F:=F) (j i) (low i))).fee ≤ span (j i)*rate (j i)) :
    Scaled mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) (fun i=>span (j i))
      selectTy (.a rowTy) (fun i=>selected (j i) (low i))
      (fun i=>sequence (Port.Box.chain (windows (F:=F) (j i) (low i))).rows) := by
  let ps i := windows (F:=F) (j i) (low i)
  have sm : Small (fun i=>activeSpan (j i)) (fun i=>(ps i).length) :=
    (smallCount j low).mono fun _=>Nat.le_of_eq (windowsLength _ _)
  have len := (countCode (mode:=mode) (F:=F) j low).congr
    (y':=fun i=>(ps i).length) fun _=>(windowsLength _ _).symm
  refine Scaled.chain ps (fun _=>Nat.two_pow_pos _) (smallSpan.reindex j)
    (smallActive.reindex j) (smallRate.reindex j) fee sm len ?_
  let D := During (fun i=>(ps i).length)
  let idx (a:D) : Fin (count (j a.i) (low a.i)) :=
    ⟨a.j, Nat.lt_of_lt_of_eq a.hj (windowsLength _ _)⟩
  have step := Planner.liveRows (mode:=mode) (F:=F) (fun a:D=>j a.i) (fun a=>low a.i) idx
    (active _ _ _)
  refine step.congr ?_
  intro a
  simp only [ps,windows,boxes,List.getElem_ofFn,idx]
  rfl

theorem live (active : Inner (F:=F) mode) : Live (F:=F) mode := by
  intro ι j z mem e
  have fee (i : ι) : (Port.Box.chain (windows (F:=F) (j i) (z i).low)).fee ≤
      span (j i)*rate (j i) := by
    rw [←liveEquality (j i) (z i) (e i)]
    have bill := bill (F:=F) (j i)
    rw [bodyChain] at bill
    exact Nat.le_trans (pieceFee _ _ (List.mem_map_of_mem (mem i))) bill
  have code := emitWindows (F:=F) (mode:=mode) active j (fun i=>(z i).low) fee
  have extract : Can mode (fun i=>N (j i)) (p keyTy Stage.tagTy) selectTy
      (fun i=>(key (j i).val,Stage.encode (heightIndex (level (j i))) (z i)))
      (fun i=>selected (j i) (z i).low) (fun i=>span (j i)) :=
    Can.pair Can.first Can.second.snd.snd.snd
  exact ((Scaled.base extract).pipe code).congr fun i=>by rw [liveEquality _ _ (e i)]

#print axioms emitWindows
#print axioms live
end Emit
end
end HalitZiyaKARTALNative71
end
