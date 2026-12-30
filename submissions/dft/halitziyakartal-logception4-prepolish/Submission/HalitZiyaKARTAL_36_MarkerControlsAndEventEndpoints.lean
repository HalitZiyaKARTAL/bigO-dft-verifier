prelude
import Submission.HalitZiyaKARTAL_32_TickProgramsAndPivots
import Submission.HalitZiyaKARTAL_33_GateEvaluationAndGuardChecks
import Submission.HalitZiyaKARTAL_34_FrozenChildrenAndExteriorCosts




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open OccupiedCube
set_option quotPrecheck false

structure MarkState (b : Bench mode ι) (n m : ι→Nat) (x : ι→Nat→Bits.Word) : Prop where
  width : b.PolyWord m
  room : Small b.size (fun i=>(Codec.marks (n i) (m i)).size)
  rank : b.PolyWord (fun i=>((Codec.marks (n i) (m i)).rank (x i)).val)
  ok : ∀ i,(Codec.marks (n i) (m i)).ok (x i)

namespace MarkState
variable {x : ι→Nat→Bits.Word} {a : ι→Nat} (s : MarkState b n m x)
local notation "W" => fun i=>Codec.word (m i)
local notation "Q" => fun i=>Codec.marks (n i) (m i)

include s in
theorem shift (A : b.PolyWord a) (lt : ∀ i,a i<n i) :
    b.PolyWord (fun i=>((W) i).size^(a i)) := by
  have e (i : ι) : 2^(m i*a i)=((W) i).size^(a i) := by rw [Nat.pow_mul,Dense.word_size]
  refine ((s.width.mul A).pow2 (s.room.mono ?_)).congr e
  intro i
  rw [e,Codec.marks,Codec.bank_size]
  exact Nat.pow_le_pow_right ((W) i).pos (Nat.le_of_lt (lt i))

include s in
theorem wide (lt : ∀ i,a i<n i) : Small b.size (fun i=>2^m i) := by
  refine s.room.mono ?_
  intro i
  rw [Codec.marks,Codec.bank_size,Dense.word_size]
  exact Nat.le_self_pow (by have := lt i;omega) _

include s in
theorem word (A : b.PolyWord a) (lt : ∀ i,a i<n i) :
    b.PolyWord (fun i=>(((W) i).rank (x i (a i))).val) := by
  have l : b.PolyWord (fun i=>((W) i).size) :=
    (s.width.pow2 (s.wide lt)).congr fun _=>(Dense.word_size _).symm
  refine ((s.rank.div (s.shift A lt)).residue l).congr ?_
  intro i
  have y := congrFun (((Q) i).read_rank (x i) (s.ok i)) (a i)
  simp only [Codec.marks,Duet.readBankDigit _ _ _ _ _ (lt i)] at y
  rw [← y, Codec.rank_read _ _ (Nat.mod_lt _ ((W) i).pos)]
  rfl

include s in
theorem legal (lt : ∀ i,a i<n i) : ∀ i,((W) i).ok (x i (a i)) := by
  intro i
  exact ((Codec.bank_ok ..).mp (s.ok i)).1 _ (lt i)

include s in
theorem digit (A : b.PolyWord a) (lt : ∀ i,a i<n i)
    (K : b.PolyWord k) (hk : ∀ i,k i<m i) :
    b.PolyWord (fun i=>(x i (a i) (k i)).toNat) := by
  have d := K.pow2 ((s.wide lt).mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (hk i)))
  refine (((s.word A lt).div d).residue (.wc 2)).congr ?_
  intro i
  rw [← DenseCode.readBit _ _ _ (hk i),Codec.read_rank _ _ (s.legal lt i)]

omit F in
theorem shorten (m j y : Nat) (h : j≤m) :
    Bits.beforeBit ((Codec.word m).read y) j=Bits.beforeBit ((Codec.word j).read y) j := by
  suffices ∀ k,k≤j → Bits.beforeBit ((Codec.word m).read y) k=Bits.beforeBit ((Codec.word j).read y) k from
    this _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Bits.beforeBit,Bits.beforeBit,ih (by omega)]
    rw [Codec.word,Codec.word,Duet.readBankDigit _ _ _ _ _ (by omega),
      Duet.readBankDigit _ _ _ _ _ (by omega)]

include s in
theorem sign (A : b.PolyWord a) (lt : ∀ i,a i<n i)
    (K : b.PolyWord k) (hk : ∀ i,k i≤m i) :
    b.Computes sc (fun i=>twist (Bits.beforeBit (x i (a i)) (k i)) 1) := by
  have flag := Gate.bitParity K (s.word A lt)
    ((s.wide lt).mono fun i=>Nat.pow_le_pow_right (by decide) (hk i))
  refine (PolyCan.branch (t:=sc) flag.dry Can.one (PolyCan.neg Can.one)).congr ?_
  intro i
  rw [←shorten _ _ _ (hk i),Codec.read_rank _ _ (s.legal lt i)]
  cases Bits.beforeBit _ _ <;> rfl

include s in
theorem change (A : b.PolyWord a) (lt : ∀ i,a i<n i)
    {j : ∀ i,Fin (m i)} (J : b.PolyWord (fun i=>(j i).val)) :
    MarkState b n m (fun i=>Graph.Signed.mark (a i,j i) (x i)) := by
  refine ⟨s.width,s.room,?_,fun i=>Codec.mark_ok _ (lt i) (s.ok i)⟩
  have shift := s.shift A lt
  have y := s.word A lt
  have d := J.pow2 ((s.wide lt).mono fun i=>
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (j i).isLt))
  have z := s.digit A lt J (fun i=>(j i).isLt)
  have p := (y.add d).sub (d.mul ((WordIn.wc 2).mul z))
  refine ((s.rank.add (p.mul shift)).sub (y.mul shift)).congr ?_
  intro i
  have eq := Sheet.changeSlot (Codec.word (m i)) (fun _=>false) (x i)
    (Graph.Signed.mark (a i,j i) (x i)) (a i) (lt i)
    (fun t ht=>ite_eq_right ht)
  have u := DenseCode.rankBit (m i) (j i).val (x i (a i)) (j i).isLt
  rw [show Graph.Signed.mark (a i,j i) (x i) (a i) = Parity.toggle (x i (a i)) (j i).val
    from ite_eq_left rfl, Nat.eq_sub_of_add_eq u] at eq
  exact (Nat.eq_sub_of_add_eq eq).symm

#print axioms shift
#print axioms wide
#print axioms word
#print axioms legal
#print axioms digit
#print axioms shorten
#print axioms sign
#print axioms change
end MarkState
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open OccupiedCube
set_option quotPrecheck false

variable {d : ι→Shelf F.K} {h t : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)

theorem markState (g : Duet.Geometry d b h)
    (Z : b.PolyWord (fun i=>((AL i).rank (z i)).val)) (ok : ∀ i,(AL i).ok (z i)) :
    MarkState b (fun i=>2^h i) (fun i=>pool (d i).q) (fun i=>(z i).1) := by
  refine ⟨(Gate.ofGeometry d g).poolCode,(Duet.marksSize d g).small,
    (Z.div (Duet.sectionSize d g)).congr ?_,fun i=>(ok i).1⟩
  intro i
  exact Port.div_at _ (((Sub i).rank (z i).2).isLt)

theorem markWrite (g : Duet.Geometry d b h)
    (Z : b.PolyWord (fun i=>((AL i).rank (z i)).val))
    {x : ι→Nat→Bits.Word} (X : b.PolyWord (fun i=>((Mks i).rank (x i)).val)) :
    b.PolyWord (fun i=>((AL i).rank (x i,(z i).2)).val) := by
  have s := Duet.sectionSize d g
  refine ((X.mul s).add (Z.residue s)).congr ?_
  intro i
  change _ + (((Mks i).rank (z i).1).val*(Sub i).size + ((Sub i).rank (z i).2).val)%(Sub i).size =
    _ + ((Sub i).rank (z i).2).val
  rw [Port.mod_at _ (((Sub i).rank (z i).2).isLt)]
  rfl

theorem partner (w0 : ∀ i,Wire (m i)) (two : ∀ i,2≤m i)
    (J : b.PolyWord (fun i=>(w0 i).atHome.2.val)) :
    b.PolyWord (fun i=>((w0 i).partner (two i)).2.val) := by
  refine ⟨(PolyCan.branch J.dry (Can.wc 1) (Can.wc 0)).congr ?_,(Small.const _ 1).mono ?_⟩
  · intro i
    simp only [Wire.partner]
    split <;> rfl
  · intro i
    simp only [Wire.partner]
    split <;> simp

omit F in
theorem stampAddr (h j : Nat) (lt : j<(homeList h).length) :
    Stamp.addr (homeList h) j=j := by
  rw [Stamp.addr,dite_eq_left lt]
  simp only [homeList,traversal,Raw.number,Nat.zero_mul,List.getElem_range',Nat.one_mul,
    Nat.zero_add]
#print axioms markState
#print axioms markWrite
#print axioms partner
#print axioms stampAddr
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open OccupiedCube
set_option quotPrecheck false
open EntryClock.Contact
variable {d : ι→Shelf F.K} {h t : ι→Nat} {z : ι→Control}
abbrev gammaRoom (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (p : Fin (pool d.q)) :=
  Stamp.gammaRoom (d.v.retained d.low h d.n (d.rad h t)) (d.liveTick h t hm)
    (d.v.stillRetained h d.n d.low (d.rad h t)) (markerRoom d.q)
    (homeList h) (distinctHomes h) (insideHomes h) p
abbrev gamma (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (p : Fin (pool d.q)) :=
  Stamp.gammaBlock (K:=F.K) (d.v.retained d.low h d.n (d.rad h t)) (d.liveTick h t hm)
    (d.v.stillRetained h d.n d.low (d.rad h t)) (markerRoom d.q)
    (homeList h) (distinctHomes h) (insideHomes h) p (2*d.G) (Nat.le_of_eq (countHomes h))

variable (hm : ∀ i,0<(d i).span (h i) (t i)) (p : ∀ i,Fin (pool (d i).q))
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "U" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Nz" => fun i=>(d i).liveTick (h i) (t i) (hm i)
local notation "A" => fun i=>retain (AL i) (U i) (Nz i)
local notation "R" => fun i=>gammaRoom (d i) (h i) (t i) (hm i) (p i)
local notation "L" => fun i j=>((Stamp.lines (homeList (h i)) (p i) j) : Line F.K).c
local notation "G" => fun i=>gamma (d i) (h i) (t i) (hm i) (p i)
variable {j : ι→Nat}
local notation "Pin" => fun i=>Stamp.pinAt (homeList (h i)) (p i) (j i)

theorem gammaStep (a : Gate.SetUp b B d h) (clock : b.PolyWord t)
    (P0 : b.PolyWord (fun i=>(p i).val))
    (J : b.PolyWord j) (lt : ∀ i,j i<(homeList (h i)).length)
    (Z : b.PolyWord (fun i=>((A i).rank (z i)).val)) (ok : ∀ i,(A i).ok (z i)) :
    StepCode b B (fun i=>(R i).main) (fun i=>(R i).spare) (fun _ _ _=>0) (L) j z := by
  let r := a.geom.grid.route (a.geom.grid.clock clock)
  have y : b.PolyWord (fun i=>((AL i).rank (z i)).val) := by
    refine (r.readRaw (Nz) Z).congr ?_
    intro i
    exact congrArg (fun y=>((AL i).rank y).val) ((A i).read_rank _ (ok i))
  have s := markState (z:=z) a.geom y (fun i=>(ok i).1)
  have idx : b.PolyWord (fun i=>Stamp.addr (homeList (h i)) (j i)) :=
    J.congr fun i=>(stampAddr _ _ (lt i)).symm
  have bd (i : ι) : Stamp.addr (homeList (h i)) (j i)<2^h i :=
    Stamp.addrLt _ (insideHomes (h i)) _ (lt i)
  have enter (w : ∀ i,Fin (pool (d i).q)) (W : b.PolyWord (fun i=>(w i).val)) :
      b.PolyWord (fun i=>((A i).rank (Graph.Signed.mark
        (Stamp.addr (homeList (h i)) (j i),w i) (z i).1,(z i).2)).val) := by
    have q := s.change idx bd (j:=w) W
    have s0 := markWrite (z:=z) (x:=fun i=>Graph.Signed.mark
      (Stamp.addr (homeList (h i)) (j i),w i) (z i).1) a.geom y q.rank
    exact (r.rank (z:=fun i=>(Graph.Signed.mark (Stamp.addr (homeList (h i)) (j i),w i)
      (z i).1,(z i).2)) s0).residue r.size
  refine ⟨(s.digit idx bd P0 (fun i=>(p i).isLt)).congr ?_,(enter p P0).congr ?_,?_,
    s.sign idx bd P0 (fun i=>Nat.le_of_lt (p i).isLt), Can.wc 0⟩
  · intro i
    exact congrArg Bool.toNat (ite_eq_left (lt i)).symm
  · intro i
    exact congrArg (fun x=>((A i).rank x).val) (Stamp.pinMove _ _ _ _).symm
  · intro _
    let q i := ((Pin i).partner (markerRoom (d i).q)).2
    have Q : b.PolyWord (fun i=>(q i).val) := partner (Pin) (fun i=>markerRoom (d i).q) P0
    refine ⟨(s.digit idx bd Q (fun i=>(q i).isLt)).congr ?_,enter q Q⟩
    intro i
    exact congrArg Bool.toNat (ite_eq_left (lt i)).symm

#print axioms gammaRoom
#print axioms gamma
#print axioms gammaStep
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open OccupiedCube
set_option quotPrecheck false
open EntryClock.Contact
variable {d : ι→Shelf F.K} {h t : ι→Nat} {z : ι→Control}
variable (hm : ∀ i,0<(d i).span (h i) (t i)) (p : ∀ i,Fin (pool (d i).q))
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "U" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Nz" => fun i=>(d i).liveTick (h i) (t i) (hm i)
local notation "A" => fun i=>retain (AL i) (U i) (Nz i)
local notation "R" => fun i=>gammaRoom (d i) (h i) (t i) (hm i) (p i)
local notation "L" => fun i j=>((Stamp.lines (homeList (h i)) (p i) j) : Line F.K).c
local notation "G" => fun i=>gamma (d i) (h i) (t i) (hm i) (p i)
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "K" => fun i=>2*(d i).G
theorem doubleRoom (a : Gate.SetUp b B d h) : Small B (fun i=>2^(2*(d i).G)) :=
  (a.wide.mul a.wide).mono fun i=>by rw [Nat.two_mul,Nat.pow_add];exact Nat.le_refl _

theorem gammaReady (a : Gate.SetUp b B d h) (clock : b.PolyWord t)
    (P0 : b.PolyWord (fun i=>(p i).val)) {l : ι→Nat} (J : b.PolyWord l) (lt : ∀ i,l i<4) :
    Ready b B (S) (G) l := by
  have N : b.PolyWord (fun i=>(homeList (h i)).length) :=
    a.geom.grid.input.strip.page.count.congr (fun i=>(countHomes _).symm)
  have M : b.PolyWord (fun i=>(A i).size) :=
    (a.geom.grid.route (a.geom.grid.clock clock)).size
  have step : Steps b B (fun i=>(R i).main) (fun i=>(R i).spare) (fun _ _ _=>0) (L) := by
    intro κ c u link same j z A0 h0 Z ok
    exact gammaStep (z:=z) (fun i=>hm (u i)) (fun i=>p (u i)) (a.via link same)
      (draw link clock) (draw link P0) A0 h0 Z ok
  exact ⟨N,pivotTables a.lim ((WordIn.wc 2).mul a.G) (doubleRoom a)
    M N a.geom.half J lt step (fun _ _ _ _ _=>Nat.two_pow_pos _)⟩

theorem gammaRows (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (P0 : b.PolyWord (fun i=>(p i).val)) :
    RowsCode b B (fun i=>(Packet.emit [Phase.bake (S i) (G i)]).rows) := by
  refine blockRows (S) (fun i=>[G i]) rule a.lim ((WordIn.wc 2).mul a.G)
    (doubleRoom a) a.geom.half (a.geom.grid.route (a.geom.grid.clock clock)).size (Nz) (.wc 1) ?_
  intro κ c u link same j l _ bound J lt
  have e : j=(fun _=>0) := funext fun i=>Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bound i))
  subst j
  exact gammaReady (fun i=>hm (u i)) (fun i=>p (u i)) (a.via link same) (draw link clock)
    (draw link P0) J lt

#print axioms doubleRoom
#print axioms gammaReady
#print axioms gammaRows
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
variable {X : ι→Type} {a : ∀ i,Codec (X i)} {B g k0 w0 : ι→Nat}
local notation "D" => fun i=>Chirp.M (w0 i)
local notation "M" => fun i=>Twin.volume (a i) (w0 i)
local notation "Z" => fun i=>Twin.Source.plain (a i) (w0 i)

variable {f : ∀ i,Keys (w0 i)}
theorem KeyCode.band81 (Y : KeyCode b f) (W : b.PolyWord w0) (D0 : b.PolyWord (D)) (u r : Nat) :
    b.PolyWord (fun i=>EntryClock.Contact.band (f i) u r) := by
  have p := (WordIn.wc 2).mul W
  induction r with
  | zero => exact .wc 0
  | succ r ih =>
    exact Gate.xorCode p p.small D0.small ih (Y (u+r))
      (fun _=>EntryClock.Contact.bound _ _ _) (fun _=>Fin.isLt _)

theorem KeyCode.half81 (Y : KeyCode b f) (W : b.PolyWord w0) (D0 : b.PolyWord (D)) (u r : Nat) :
    b.PolyWord (fun i=>EntryClock.Contact.halfOpen (f i) u r) := by
  have p := (WordIn.wc 2).mul W
  exact Gate.xorCode p p.small D0.small (Y u) (Y.band81 W D0 (u+1) (r-u-1))
    (fun _=>Fin.isLt _) (fun _=>EntryClock.Contact.bound _ _ _)

def chartAt {X : Type} (a : Codec X) (w : Nat) (flag : Option Twin.Slot) : Twin.Source a w :=
  match flag with
  | none => Twin.Source.plain a w
  | some s => s.internal a w

set_option quotPrecheck false
variable (flag : Option Twin.Slot)
local notation "Z0" => fun i=>chartAt (a i) (w0 i) flag
local notation "A0" => fun i=>(Z0 i).chart.read (n i)

theorem chartRead (D0 : b.PolyWord (D)) (R : b.PolyWord n) (lt : ∀ i,n i<M i) :
    b.PolyWord (fun i=>((a i).rank (A0 i).1).val) ∧ KeyCode b (fun i=>(A0 i).2) := by
  cases flag with
  | none =>
    have d17 := digitSize D0 17
    refine ⟨(R.div d17).congr ?_,readKeys D0 (R.residue d17) 17⟩
    intro i
    have u : n i < (Twin.space (a i) (w0 i)).size :=
      Nat.lt_of_lt_of_eq (lt i) (Twin.size _ _).symm
    exact ((a i).rank_read _ ((Nat.div_lt_iff_lt_mul (Twin.digits (w0 i) 17).pos).mpr u)).symm
  | some r =>
    have width : b.PolyWord (fun i=>2^(4*w0 i)) := (D0.mul D0).congr fun i=>by
      rw [Chirp.M,←Nat.pow_add,show 2*w0 i+2*w0 i=4*w0 i by omega]
    have d15 := digitSize D0 15
    have hi := R.div width
    have lo := R.residue width
    have middle := readKeys D0 (hi.residue d15) 15
    have base := ((middle.start.start.turn 1 r.j).turn 0 r.i)
    refine ⟨(hi.div d15).congr ?_,(base.edit D0 r.j (lo.div D0)).edit D0 r.i (lo.residue D0)⟩
    intro i
    have u := Twin.Slot.high_bound _ _ (lt i)
    exact ((a i).rank_read _ ((Nat.div_lt_iff_lt_mul (Twin.digits (w0 i) 15).pos).mpr u)).symm

theorem chartRank (D0 : b.PolyWord (D)) (Y : KeyCode b f)
    {x : ∀ i,X i} (R : b.PolyWord (fun i=>((a i).rank (x i)).val)) :
    b.PolyWord (fun i=>((Z0 i).chart.rank (x i,f i)).val) := by
  cases flag with
  | none => exact (R.mul (digitSize D0 17)).add (keyRank D0 Y 17)
  | some r =>
    have width : b.PolyWord (fun i=>2^(4*w0 i)) := (D0.mul D0).congr fun i=>by
      rw [Chirp.M,←Nat.pow_add,show 2*w0 i+2*w0 i=4*w0 i by omega]
    have work := (Y.turn 0 r.i).turn 1 r.j
    have cut : KeyCode b (fun i=>(r.cut (w0 i) (x i,f i)).2) := fun j=>work (j+1+1)
    have hi := (R.mul (digitSize D0 15)).add (keyRank D0 cut 15)
    exact (hi.mul width).add (((Y r.j).mul D0).add (Y r.i))

#print axioms KeyCode.band81
#print axioms KeyCode.half81
#print axioms chartRead
#print axioms chartRank
end TwinRows
end
end HalitZiyaKARTALNative71.Duet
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




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

variable {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
  (link : c.PolyReads (liveBench (F:=F) j low idx mode) u)
  (same : c.size=(fun i=>activeSpan (j (u i))))
  (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(shelf (F:=F) j low idx (u i)).H)
  (H₀ : c.PolyWord h) (long : ∀ i,(shelf (F:=F) j low idx (u i)).Q≤(2^h i)^4)
local notation "Src" => fun i=>shelf (F:=F) j low idx (u i)
local notation "Big" => fun i=>N (j (u i))
local notation "Parts" => fun i=>Shelf.parts ((Src) i) (h i) (hp i) (hl i) (long i)
include link same H₀ hl


theorem gateAt : Gate.SetUp c (Big) (Src) h := by
  have ax := activeAxis (mode:=mode) (F:=F) j low idx
  have lim : Small (Big) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))

  have G : c.PolyWord (fun i=>((Src) i).G) :=
    draw link (ax.power ax.exponent (fun _=>by omega))
  have wide : Small (Big) (fun i=>2^((Src) i).G) :=
    (smallSpan.reindex (fun i=>j (u i))).mono (fun i=>Nat.le_of_eq
      (congrArg (fun x:Nat=>2^x) (dy (j (u i)))))
  have T0 : c.PolyWord (fun i=>2^(2*((Src) i).v.b+64*((Src) i).v.m)) := by
    refine (draw link (ax.pages.mul (ax.guard.mul ax.leaves))).congr ?_
    intro i
    rw [←Nat.pow_add,←Nat.add_mul,←Nat.pow_add]
    rfl

  exact ⟨lim,wide,G,draw link ax.r,T0,geometryAt (F:=F) j low idx link same H₀ hl,hl⟩
#print axioms gateAt
end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {x y n : ι→Nat} {P Q : ι→Prop}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

open Classical in
def truth (A : Prop) : Nat := if A then 1 else 0

omit F in
theorem truthLe (A : Prop) : truth A ≤ 1 := by
  unfold truth
  split <;> omega

def Tests (b : Bench mode ι) (P : ι→Prop) : Prop :=
  b.PolyWord (fun i=>truth (P i))

namespace Tests

theorem congr (h : Tests b P) (e : ∀i,P i ↔ Q i) : Tests b Q :=
  WordIn.congr h fun i=>congrArg truth (propext (e i))

theorem fromCode (h : b.Computes w (fun i=>truth (P i))) : Tests b P :=
  ⟨h,(Small.const _ 1).mono fun _=>truthLe _⟩

theorem lt (a : b.PolyWord x) (c : b.PolyWord y) : Tests b (fun i=>x i < y i) := by
  refine (a.cmp c).congr ?_
  intro i
  by_cases e : x i<y i <;> simp [truth,e]

theorem neg (h : Tests b P) : Tests b (fun i=>¬P i) := by
  refine ((WordIn.wc 1).sub h).congr ?_
  intro i
  by_cases e : P i <;> simp [truth,e]

theorem both (h : Tests b P) (k : Tests b Q) : Tests b (fun i=>P i ∧ Q i) := by
  refine (WordIn.mul h k).congr ?_
  intro i
  by_cases e : P i <;> by_cases f : Q i <;> simp [truth,e,f]

theorem either (h : Tests b P) (k : Tests b Q) : Tests b (fun i=>P i ∨ Q i) :=
  (h.neg.both k.neg).neg.congr fun _=>by grind

theorem le (a : b.PolyWord x) (c : b.PolyWord y) : Tests b (fun i=>x i ≤ y i) :=
  (lt c a).neg.congr fun _=>Nat.not_lt

theorem eq (a : b.PolyWord x) (c : b.PolyWord y) : Tests b (fun i=>x i = y i) :=
  ((le a c).both (le c a)).congr fun _=>by omega

theorem upto {W : ι→Nat→Prop} (N : b.PolyWord n)
    (h : Tests (b.scan n) (fun i=>W i.i i.j)) :
    Tests b (fun i=>∀k,k<n i → W i k) := by
  let state i m := truth (∀k,k<m → W i k)
  refine fromCode (Bench.loop (t:=w) N state ?_ ?_)
  · exact (Can.wc 1).congr fun i=>by simp [state,truth]
  let c := b.climbs n w state
  have p : c.PolyReads (b.scan n) id := .select (.climbs _ _ _) Can.second.fst
  have test : Tests c (fun i=>W i.i i.j) := draw p h
  have prev : Tests c (fun i=>∀k,k<i.j → W i.i k) := fromCode Can.second.snd
  have next : Tests c (fun i=>∀k,k<i.j+1 → W i.i k) := by
    refine (prev.both test).congr ?_
    intro i
    constructor
    · rintro ⟨a,d⟩ k hk
      by_cases e : k=i.j
      · exact e.symm ▸ d
      · exact a k (by omega)
    · exact fun t=>⟨fun k hk=>t k (by omega),t _ (Nat.lt_succ_self _)⟩
  exact WordIn.dry next

#print axioms congr
#print axioms fromCode
#print axioms lt
#print axioms neg
#print axioms both
#print axioms either
#print axioms le
#print axioms eq
#print axioms upto
end Tests

#print axioms truthLe
end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

def slotOK (b lim t y k : Nat) : Prop :=
  Reader.bit b y k ≠ true ∨
    (t+k<lim ∧ (Reader.stage b y (k+1)).value<2^(4*b))

theorem legalSlots (b lim t y : Nat) :
    legal b lim t (Reader.maskAt b y) (messageList b y) ↔
    ∀k,k<64*b → slotOK b lim t y k := by
  rw [messageList,legalIff]
  constructor
  · intro a k lt
    by_cases e : Reader.bit b y k=true
    · exact .inr (a k _ (by rw [Reader.fetchEq _ _ _ lt,ite_eq_left e]))
    · exact .inl e
  · intro a k v eq
    by_cases lt : k<64*b
    · rw [Reader.fetchEq _ _ _ lt] at eq
      split at eq
      · rename_i e
        exact (Option.some.inj eq) ▸ (a k lt).resolve_left (fun h=>h e)
      · contradiction
    · have le : (Reader.maskAt b y).length≤k := by
        rw [Reader.maskAt,Reader.lenLow]
        exact Nat.le_of_not_gt lt
      simp only [Reader.fetch,List.getElem?_eq_none le,reduceCtorEq,ite_false] at eq
#print axioms legalSlots
end EntryClock.Instance.Mid.Validation

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {t y k : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

theorem Meta.slotCode (a : Meta b q) (T : b.PolyWord t) (J : b.PolyWord y)
    (K : b.PolyWord k) (lt : ∀i,k i<64*(q i).b) :
    Tests b (fun i=>slotOK (q i).b (Shared.ticks (q i)) (t i) (y i) (k i)) := by
  have pick : Tests b (fun i=>Reader.bit (q i).b (y i) (k i) = true) := by
    refine (bitCode a J K lt).congr ?_
    intro i
    cases e : Reader.bit (q i).b (y i) (k i) <;> simp [truth,e]
  have read := stageCode a J (K.add (.wc 1)) lt
  have val : b.PolyWord (fun i=>(Reader.stage (q i).b (y i) (k i + 1)).value) :=
    ⟨read.snd.snd.snd,a.length.small.mono fun i=>Nat.le_of_lt (Reader.room _ _ _ (lt i)).2.2⟩
  have P := a.power ((WordIn.wc 4).mul a.value) (fun _=>by omega)
  exact pick.neg.either ((Tests.lt (T.add K) a.ticks).both (Tests.lt val P))

theorem Meta.legalCode (a : Meta b q) (T : b.PolyWord t) (J : b.PolyWord y) :
    Tests b (fun i=>legal (q i).b (Shared.ticks (q i)) (t i) (Reader.maskAt (q i).b (y i))
      (messageList (q i).b (y i))) := by
  let n i := 64*(q i).b
  have N : b.PolyWord n := (WordIn.wc 64).mul a.value
  have p : (b.scan n).PolyReads b During.i := .scan _ _
  have xs := (a.via p).slotCode (draw p T) (draw p J) (scanIndex N) During.hj
  exact (Tests.upto (W:=fun i k=>slotOK (q i).b (Shared.ticks (q i)) (t i) (y i) k) N xs).congr
    fun _=>(legalSlots ..).symm

#print axioms Meta.slotCode
#print axioms Meta.legalCode
end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid.Reader
open Patch Patch.Clock Patch.Clock.Record
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

def used (s : Reader) (bs : List Bool) : Nat :=
  if s.seen then (afterMark s.skip bs).sum else (gaps bs).sum

def delta (s : Reader) (d : Bool) : Nat := s.seen.toNat*d.toNat*s.skip

theorem usedStep (s : Reader) (d : Bool) (bs : List Bool) :
    s.used (d::bs)=s.delta d+(s.move d).used bs := by
  rcases s with ⟨_|_,k,r,v⟩ <;> cases d <;>
    simp [used,delta,move,afterMark,gaps]

theorem usedNil (s : Reader) : s.used []=0 := by
  simp [used,afterMark,gaps]

theorem usedAppend (s : Reader) (bs : List Bool) (d : Bool) :
    s.used (bs++[d])=s.used bs+(bs.foldl move s).delta d := by
  induction bs generalizing s with
  | nil=>rw [List.nil_append,usedStep,usedNil,usedNil,Nat.add_zero,Nat.zero_add];rfl
  | cons e bs ih=>rw [List.cons_append,usedStep,usedStep s e bs,ih,List.foldl_cons,Nat.add_assoc]

def gapPrefix (b y k : Nat) := (gaps ((maskAt b y).take k)).sum

theorem gapRoom (b y k : Nat) : gapPrefix b y k≤k := by
  have h := gap_bound ((maskAt b y).take k)
  unfold gapPrefix
  rw [List.length_take] at h
  omega

theorem gapStep (b y k : Nat) (lt : k<64*b) :
    gapPrefix b y (k+1)=gapPrefix b y k+(stage b y k).delta (bit b y k) := by
  have h : k<(maskAt b y).length := by rw [maskAt,lenLow];exact lt
  have a : (maskAt b y)[k] = bit b y k :=
    Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (lowNth _ _ _ lt))
  unfold gapPrefix
  rw [List.take_succ_eq_append_getElem h,a]
  exact usedAppend (start b y) _ _

theorem gapEnd (b y : Nat) : gapPrefix b y (64*b)=(gaps (maskAt b y)).sum := by
  unfold gapPrefix
  rw [List.take_of_length_le (by rw [maskAt,lenLow];exact Nat.le_refl _)]

#print axioms usedStep
#print axioms usedNil
#print axioms usedAppend
#print axioms gapRoom
#print axioms gapStep
#print axioms gapEnd
end EntryClock.Instance.Mid.Reader

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {y : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

theorem Meta.gapCode (a : Meta b q) (J : b.PolyWord y) :
    b.PolyWord (fun i=>(Patch.gaps (Reader.maskAt (q i).b (y i))).sum) := by
  let n i := 64*(q i).b
  have N : b.PolyWord n := (WordIn.wc 64).mul a.value
  let data i k := Reader.gapPrefix (q i).b (y i) k
  have out : b.PolyWord (fun i=>data i (n i)) := by
    refine ⟨Bench.loop (t:=w) N data (Can.wc 0) ?_,N.small.mono fun _=>Reader.gapRoom ..⟩
    let c := b.climbs n w data
    have p : c.PolyReads b During.i := .climbs _ _ _
    have z := a.via p
    have K : c.PolyWord During.j := climbIndex (t:=w) N data
    have bit := bitCode z (draw p J) K During.hj
    have st := stageCode z (draw p J) K (fun i=>Nat.le_of_lt i.hj)
    let s (i : During n) := Reader.stage (q i.i).b (y i.i) i.j
    have seen : c.PolyWord (fun i=>(s i).seen.toNat) := by
      refine ⟨st.fst,(Small.const _ 1).mono ?_⟩
      intro i
      cases (s i).seen <;> decide
    have skip : c.PolyWord (fun i=>(s i).skip) :=
      ⟨st.snd.fst,K.small.mono fun i=>(Reader.room _ _ _ (Nat.le_of_lt i.hj)).1⟩
    have acc : c.PolyWord (fun i=>data i.i i.j) :=
      ⟨Can.second.snd,K.small.mono fun _=>Reader.gapRoom ..⟩
    exact (acc.add ((seen.mul bit).mul skip)).dry.congr fun i=>(Reader.gapStep _ _ _ i.hj).symm
  exact out.congr fun _=>Reader.gapEnd ..
#print axioms Meta.gapCode
end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f c y t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

namespace Meta
variable (a : Meta b q)
include a

theorem marksCode (J : b.PolyWord y) :
    b.PolyWord (fun i=>Patch.marks (Reader.maskAt (q i).b (y i))) :=
  (countBits ((WordIn.wc 64).mul a.value) (J.residue a.length) a.length.small).congr
    (fun _=>(marks_eq _).symm)

theorem padCode (J : b.PolyWord y) :
    b.PolyWord (fun i=>Validation.pad (q i).b (y i)) := by
  have gaps := a.gapCode J
  have count := a.marksCode J
  have n := (WordIn.wc 64).mul a.value
  have g := (WordIn.wc 4).mul a.value
  have L : b.PolyWord (fun i=>Validation.padding (q i).b (y i)) :=
    ((WordIn.wc 244).mul a.value).sub
      ((((n.add a.value).add g).add gaps).add ((WordIn.wc 4).mul (n.sub count)))
  have S : b.PolyWord (fun i=>suffix (q i).b (y i)) := by
    have E := a.power gaps (fun i=>by
      have h := Patch.gap_bound (Reader.maskAt (q i).b (y i))
      have v : (Reader.maskAt (q i).b (y i)).length=64*(q i).b := Reader.lenLow ..
      omega)
    exact (((J.div a.length).div a.radix).div (a.power g (fun _=>by omega))).div E
  exact S.residue (a.power L (fun i=>by unfold Validation.padding fill;omega))

theorem digitCode (A : b.PolyWord f) (C : b.PolyWord c) (room : ∀i,c i≤(q i).B) :
    b.PolyWord (fun i=>Patch.digit (2^(q i).b) (f i) (c i)) := by
  have lim : Small b.size (fun i=>(2^(q i).b)^c i) := by
    refine a.cap.mono ?_
    intro i
    have h : 2^(q i).b≤R (q i) := Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by decide : 0<256))) (Nat.le_add_right ..)
    exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (hasRank _) (room i))
  have pow : b.PolyWord (fun i=>(2^(q i).b)^c i) :=
    ⟨Shell.power (.self _) a.radix.dry (fun _=>Nat.two_pow_pos _) C.dry C.small lim,lim⟩
  exact (A.div pow).residue a.radix

theorem activeCode (A : b.PolyWord f) (C : b.PolyWord c) (room : ∀i,c i≤(q i).B)
    (T : b.PolyWord t) (J : b.PolyWord y) :
    Tests b (fun i=>Validation.active (q i).b (Shared.ticks (q i)) (f i) (c i) (t i) (y i)) := by
  have enough := Tests.le ((WordIn.wc 29).mul a.value) (a.marksCode J)
  have tag := Tests.eq ((J.div a.length).residue a.radix) (a.digitCode A C room)
  have empty := Tests.eq (a.padCode J) (.wc 0)
  exact enough.both ((a.legalCode T J).both (tag.both empty))

theorem testCode (A : b.PolyWord f) (C : b.PolyWord c) (room : ∀i,c i≤(q i).B)
    (T : b.PolyWord t) (J : b.PolyWord j) (bound : ∀i,j i<R (q i)) :
    Tests b (fun i=>test (q i).b (Shared.ticks (q i)) (f i) (c i) (t i) (j i)) :=
  ((Tests.lt J a.y).either (a.activeCode A C room T (J.sub a.y))).congr
    fun i=>(testIff _ _ _ _ _ _ (q i).pos (bound i)).symm

#print axioms marksCode
#print axioms padCode
#print axioms digitCode
#print axioms activeCode
#print axioms testCode
end Meta
end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid
theorem nibble (n y t : Nat) (lt : t<n) :
    ((Patch.unpack (List.replicate n 4) y)[t]?).getD 0 = y/2^(4*t)%16 := by
  induction n generalizing y t with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,Patch.unpack]
    cases t with
    | zero=>rw [Nat.mul_zero,Nat.pow_zero,Nat.div_one];rfl
    | succ t=>
      change ((Patch.unpack (List.replicate n 4) (y/2^4))[t]?).getD 0 = _
      rw [ih _ _ (by omega),Nat.div_div_eq_div_mul,←Nat.pow_add,Nat.mul_succ,Nat.add_comm 4]
#print axioms nibble
end EntryClock.Instance.Mid
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f c y t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

variable {κ : Type} {r : ∀ i,Trailer (q i)}
theorem Tests.toDecide {P : ι→Prop} [∀ i, Decidable (P i)] (a : Tests b P) :
    b.PolyWord (fun i=>(decide (P i)).toNat) :=
  WordIn.congr a fun i=>by by_cases h : P i <;>simp [truth,h]

theorem Tests.toBool {V : ι→Bool} (a : Tests b (fun i=>V i=true)) :
    b.PolyWord (fun i=>(V i).toNat) :=
  WordIn.congr a fun i=>by cases h : V i <;>simp [truth,h]

theorem Tests.ofBool {V : ι→Bool} (a : b.PolyWord (fun i=>(V i).toNat)) :
    Tests b (fun i=>V i=true) :=
  a.congr fun i=>by cases h : V i <;>simp [truth,h]

structure TrailerData (b : Bench mode ι) (q : ι→Plan) (r : ∀ i,Trailer (q i)) : Prop where
  facts : Meta b q
  step : b.PolyWord (fun i=>(r i).1.val)
  left : b.PolyWord (fun i=>(r i).2.1.val)
  right : b.PolyWord (fun i=>(r i).2.2.val)

#print axioms Tests.ofBool
#print axioms Tests.toBool
#print axioms Tests.toDecide
namespace TrailerData
variable (u : TrailerData b q r)
include u

theorem via {a : Bench mode κ} {v : κ→ι} (link : a.PolyReads b v) :
    TrailerData a (fun i=>q (v i)) (fun i=>r (v i)) :=
  ⟨u.facts.via link,draw link u.step,draw link u.left,draw link u.right⟩

theorem stride : b.PolyWord (fun i=>pitch (q i)) := (WordIn.wc 64).mul u.facts.value

theorem first (T : b.PolyWord t) :
    b.PolyWord (fun i=>(readData (q i) (t i) (r i)).1.isSome.toNat) ∧
    b.PolyWord (fun i=>(readData (q i) (t i) (r i)).1.getD 0) :=
  msgCode u.facts u.right (T.residue u.stride)
    (fun i=>Nat.mod_lt _ (Nat.mul_pos (by decide) (q i).pos))

theorem source (T : b.PolyWord t) :
    b.PolyWord (fun i=>(readSrc (q i) (t i) (r i)).val) := by
  have lt (i : ι) : t i%pitch (q i) < 64*(q i).b :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) (q i).pos)
  have p := u.facts.power ((WordIn.wc 4).mul (T.residue u.stride)) (fun i=>by
    have := lt i;omega)
  refine (((u.left.div p).residue (.wc 16)).residue (.wc 16)).congr ?_
  intro i
  rw [readSrc,Mid.nibble _ _ _ (lt i)]
  rfl

theorem aligned (A : b.PolyWord f) :
    b.PolyWord (fun i=>(alignedDigit (q i).b (f i) (r i)).toNat) := by
  have d := u.facts.digitCode A (u.step.sub (.wc 1))
    (fun i=>Nat.le_trans (Nat.sub_le ..) (Nat.le_of_lt_succ (r i).1.isLt))
  have r₀ := ((u.right.sub u.facts.y).div u.facts.length).residue u.facts.radix
  have yes := (Tests.lt u.right u.facts.y).either (Tests.eq r₀ d)
  refine WordIn.congr yes ?_
  intro i
  rw [alignedDigit,fragmentWord]
  by_cases e : (r i).2.2.val<Y (q i)
  · rw [ite_eq_left e];simp [truth,e]
  · rw [ite_eq_right e]
    simp only [truth,e,false_or]
    split
    · next h=>simp [h,Y]
    · next h=>simp [h,Y]

#print axioms via
#print axioms stride
#print axioms first
#print axioms source
#print axioms aligned
end TrailerData
end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f c y t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

variable {κ : Type} {r : ∀ i,Trailer (q i)}
namespace TrailerData
variable (u : TrailerData b q r)
set_option quotPrecheck false
local notation "test" => fun i k=>Fin.ofNat 16 ((readData (q i) k (r i)).2.getD 0) = readSrc (q i) k (r i)
local notation "P" => fun i=>pitch (q i)

def Tail (b : Bench mode ι) (q : ι→Plan) (r : ∀ i,Trailer (q i)) :=
  ∀ {κ : Type} {c : Bench mode κ} {v : κ→ι}, c.PolyReads b v →
    ∀ {t : κ→Nat},c.PolyWord t →
    c.PolyWord (fun i=>(readData (q (v i)) (t i) (r (v i))).2.isSome.toNat) ∧
    c.PolyWord (fun i=>(readData (q (v i)) (t i) (r (v i))).2.getD 0)

variable (tail : Tail b q r)
include u tail

theorem scanTest :
    Tests (b.scan (P)) (fun j=>test j.i j.j) ∧
    Tests (b.scan (P)) (fun j=>(readData (q j.i) j.j (r j.i)).2=none) := by
  have p := PolyReads.scan b (P)
  have x := scanIndex u.stride
  have y := tail p x
  have z := (u.via p).source x
  refine ⟨(Tests.eq (y.2.residue (.wc 16)) z).congr ?_,(Tests.eq y.1 (.wc 0)).congr ?_⟩
  · intro i
    exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  · intro i
    cases (readData (q i.i) i.j (r i.i)).2 <;> simp

theorem pad :
    b.PolyWord (fun i=>(padTest (q i) (r i)).toNat) := by
  have base : b.PolyWord (fun i=>lastBase (q i)) :=
    u.stride.mul ((u.facts.ticks.sub (.wc 1)).div u.stride)
  let s := PolyReads.scan b (P)
  have early := Tests.lt ((draw s base).add (scanIndex u.stride)) (draw s u.facts.ticks)
  have a := early.either (u.scanTest tail).1
  have p := Tests.upto (W:=fun i k=>lastBase (q i)+k<Shared.ticks (q i) ∨ test i k) u.stride a
  have z : Tests b (fun i=>∀ l : Fin (pitch (q i)), Shared.ticks (q i) ≤ lastBase (q i)+l.val →
      test i l.val) := by
    refine p.congr ?_
    intro i
    constructor
    · intro v l h
      exact (v l.val l.isLt).resolve_left (Nat.not_lt_of_ge h)
    · intro v k hk
      exact (Nat.lt_or_ge _ _).imp_right (v ⟨k,hk⟩)
  exact z.toDecide

theorem pair :
    b.PolyWord (fun i=>(testPair (q i) (r i)).toNat) := by
  have a := u.scanTest tail
  have p := Tests.upto (W:=fun i k=>(readData (q i) k (r i)).2=none ∨ test i k)
    u.stride (a.2.either a.1)
  have z : Tests b (fun i=>∀ l : Fin (pitch (q i)), (readData (q i) l (r i)).2=none ∨
      test i l.val) := by
    refine p.congr ?_
    exact fun _=>⟨fun g j=>g j.val j.isLt,fun g k h=>g ⟨k,h⟩⟩
  exact z.toDecide

theorem allow (j : ∀ i,Fin (Shared.ticks (q i))) (J : b.PolyWord (fun i=>(j i).val)) :
    b.PolyWord (fun i=>(Instance.allowed (q i) (j i) (r i)).toNat) := by
  have z : Tests b (fun i=>j i=finalSlot (q i)) :=
    (Tests.eq J (u.facts.ticks.sub (.wc 1))).congr fun i=>
      ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have w := z.neg.either (Tests.ofBool (u.pad tail))
  refine Tests.toBool (w.congr ?_)
  intro i
  rw [Instance.allowed]
  split <;> simp_all only [not_true_eq_false, false_or, not_false_eq_true, true_or]

#print axioms scanTest
#print axioms pad
#print axioms pair
#print axioms allow
end TrailerData
end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f c y t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

variable {κ : Type} {r : ∀ i,Trailer (q i)}

structure TickData (b : Bench mode ι) (q : ι→Plan) (r : ∀ i,Trailer (q i))
    (t : ∀ i,Fin (Shared.ticks (q i))) (f : ι→Nat) : Prop where
  align : b.PolyWord (fun i=>(alignedDigit (q i).b (f i) (r i)).toNat)
  allow : b.PolyWord (fun i=>(Instance.allowed (q i) (t i) (r i)).toNat)
  pair : b.PolyWord (fun i=>(testPair (q i) (r i)).toNat)
  marked : b.PolyWord (fun i=>(readData (q i) (t i) (r i)).1.isSome.toNat)
  low : b.PolyWord (fun i=>(readData (q i) (t i) (r i)).1.getD 0)
  free : b.PolyWord (fun i=>(readData (q i) (t i) (r i)).2.isSome.toNat)
  dst : b.PolyWord (fun i=>(Fin.ofNat 16 ((readData (q i) (t i) (r i)).2.getD 0)).val)
  src : b.PolyWord (fun i=>(readSrc (q i) (t i) (r i)).val)

theorem TrailerData.atTick (u : TrailerData b q r) (tail : TrailerData.Tail b q r)
    (t : ∀ i,Fin (Shared.ticks (q i))) (T : b.PolyWord (fun i=>(t i).val)) (X : b.PolyWord f) :
    TickData b q r t f := by
  have y := tail (PolyReads.along b id) T
  exact ⟨u.aligned X,u.allow tail _ T,u.pair tail,(u.first T).1,(u.first T).2,
    y.1,y.2.residue (.wc 16),u.source T⟩
#print axioms TrailerData.atTick
end
end HalitZiyaKARTALNative71.Gate
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 730000
set_option maxRecDepth 3700

theorem takeLow (n y k : Nat) (le : k≤n) :
    (Record.low n y).take k=Record.low k y := by
  induction k generalizing n y with
  | zero=>rfl
  | succ k ih=>
    cases n with
    | zero=>omega
    | succ n=>rw [Record.low,List.take_succ_cons,Record.low,ih _ _ (by omega)]

theorem weaveFree (bs : List Bool) (vs ss : List Nat)
    (hv : marks bs≤vs.length) (hs : ss.length+marks bs=bs.length)
    (k : Nat) (hk : k<bs.length) :
    let j := k-marks (bs.take k)
    let r := (((weave bs vs ss)[k]?).getD (none,none)).2
    if bs[k]?=some true then r=none else j<ss.length ∧ r=ss[j]? := by
  induction bs generalizing vs ss k with
  | nil=>contradiction
  | cons a bs ih=>
    rw [List.length_cons] at hs hk
    cases a
    · rw [marks] at hv hs
      cases ss with
      | nil=>
        have := gap_bound bs
        rw [List.length_nil] at hs
        omega
      | cons s ss=>
        rw [List.length_cons] at hs
        cases k with
        | zero=>exact ⟨Nat.succ_pos _,rfl⟩
        | succ k=>
          have t := ih vs ss hv (by omega) k (by omega)
          have h := gap_bound (bs.take k)
          rw [List.length_take] at h
          have e : k+1-marks (bs.take k)=k-marks (bs.take k)+1 := by omega
          simp only [weave,List.getElem?_cons_succ,List.take_succ_cons,marks,e,List.length_cons,
            Nat.succ_lt_succ_iff]
          exact t
    · rw [marks] at hv hs
      cases vs with
      | nil=>simp at hv
      | cons v vs=>
        rw [List.length_cons] at hv
        cases k with
        | zero=>rfl
        | succ k=>
          simp only [weave,List.getElem?_cons_succ,List.take_succ_cons,marks,Nat.succ_sub_succ_eq_sub]
          exact ih vs ss (by omega) (by omega) k (by omega)

theorem nibbleSome (n y k : Nat) (lt : k<n) :
    (Patch.unpack (List.replicate n 4) y)[k]?=some (y/2^(4*k)%16) := by
  have e : k<(Patch.unpack (List.replicate n 4) y).length := by
    rw [Reader.lenFields,List.length_replicate];exact lt
  rw [←nibble n y k lt,List.getElem?_eq_getElem e]
  rfl

#print axioms takeLow
#print axioms weaveFree
#print axioms nibbleSome
end EntryClock.Instance.Mid.Validation
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 730000
set_option maxRecDepth 3700

def tailRaw (b y : Nat) := suffix b y / 2^Validation.padding b y
def freeIndex (b y k : Nat) := k - marks ((Reader.maskAt b y).take k)
def second (b x k : Nat) := (((expose b (Record.kept b x))[k]?).getD (none,none)).2

theorem weaveSecond (b y k : Nat) (lt : k<64*b) :
    (((weave (Reader.maskAt b y) (messageList b y) (tail b y))[k]?).getD (none,none)).2 =
      if Reader.bit b y k then none
      else some (tailRaw b y/2^(4*freeIndex b y k)%16) := by
  have h := weaveFree (Reader.maskAt b y) (messageList b y) (tail b y)
    (by rw [messageLen];omega) (tailLen b y) k (by rw [Reader.maskAt,Reader.lenLow];exact lt)
  dsimp only at h
  have e : (Reader.maskAt b y)[k]?=some (Reader.bit b y k) := Reader.lowNth _ _ _ lt
  rw [e] at h
  cases w : Reader.bit b y k
  · rw [w,ite_eq_right (by decide)] at h
    rw [h.2]
    have l : freeIndex b y k<64*b-marks (Reader.maskAt b y) := by
      have s := h.1
      rw [tail,Reader.lenFields,List.length_replicate] at s
      exact s
    exact nibbleSome _ (tailRaw b y) _ l
  · rw [w,ite_eq_left rfl] at h;exact h

theorem secondEq (b x k : Nat) (lt : k<64*b) :
    let y := x-Record.offset b
    second b x k =
      if x<Record.offset b then some (x/2^(4*k)%16)
      else if Reader.bit b y k then none
      else some (tailRaw b y/2^(4*freeIndex b y k)%16) := by
  intro y
  unfold second
  by_cases h : x<Record.offset b
  · rw [Record.kept,ite_eq_left h,ite_eq_left h,expose,List.getElem?_map,nibbleSome _ _ _ lt]
    rfl
  · rw [ite_eq_right h,keptHigh (Nat.le_of_not_gt h)]
    exact weaveSecond b y k lt

#print axioms weaveSecond
#print axioms secondEq
end EntryClock.Instance.Mid.Validation
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate.Meta
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {x y k t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 780000
set_option maxRecDepth 3500
noncomputable section
variable (a : Meta b q)
include a

theorem tailCode (J : b.PolyWord y) :
    b.PolyWord (fun i=>tailRaw (q i).b (y i)) := by
  have gaps := a.gapCode J
  have count := a.marksCode J
  have n := (WordIn.wc 64).mul a.value
  have g := (WordIn.wc 4).mul a.value
  have L : b.PolyWord (fun i=>Validation.padding (q i).b (y i)) :=
    ((WordIn.wc 244).mul a.value).sub
      ((((n.add a.value).add g).add gaps).add ((WordIn.wc 4).mul (n.sub count)))
  have S : b.PolyWord (fun i=>suffix (q i).b (y i)) := by
    have E := a.power gaps (fun i=>by
      have h := Patch.gap_bound (Reader.maskAt (q i).b (y i))
      have v : (Reader.maskAt (q i).b (y i)).length=64*(q i).b := Reader.lenLow ..
      omega)
    exact (((J.div a.length).div a.radix).div (a.power g (fun _=>by omega))).div E
  exact S.div (a.power L (fun i=>by unfold Validation.padding fill;omega))

theorem freeCode (J : b.PolyWord y) (K : b.PolyWord k) (lt : ∀i,k i<64*(q i).b) :
    b.PolyWord (fun i=>freeIndex (q i).b (y i) (k i)) := by
  have lim := a.length.small.mono
    (fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (lt i)))
  refine (K.sub (countBits K (J.residue a.length) lim)).congr ?_
  intro i
  rw [freeIndex,Reader.maskAt,takeLow _ _ _ (Nat.le_of_lt (lt i)),marks_eq]

theorem readSecond (X : b.PolyWord x) (T : b.PolyWord t) :
    let data i := ((expose (q i).b (Record.kept (q i).b (x i)))[t i % pitch (q i)]?).getD (none,none)
    b.PolyWord (fun i=>(data i).2.isSome.toNat) ∧ b.PolyWord (fun i=>(data i).2.getD 0) := by
  let k i := t i % pitch (q i)
  let y i := x i - Shared.Y (q i)
  change b.PolyWord (fun i=>(Validation.second (q i).b (x i) (k i)).isSome.toNat) ∧
    b.PolyWord (fun i=>(Validation.second (q i).b (x i) (k i)).getD 0)
  have K : b.PolyWord k := T.residue ((WordIn.wc 64).mul a.value)
  have J : b.PolyWord y := X.sub a.y
  have lt (i:ι) : k i < 64*(q i).b := Nat.mod_lt _ (Nat.mul_pos (by decide) (q i).pos)
  have fr := a.freeCode J K lt
  have p := a.power ((WordIn.wc 4).mul K) (fun i=>by have := lt i;omega)
  have r := a.power ((WordIn.wc 4).mul fr) (fun i=>by
    have := lt i
    unfold freeIndex
    omega)
  have lo := (X.div p).residue (.wc 16)
  have hi := ((a.tailCode J).div r).residue (.wc 16)
  have l := X.cmp a.y
  have h := ((WordIn.wc 1).sub l).mul ((WordIn.wc 1).sub (bitCode a J K lt))
  refine ⟨(l.add h).congr ?_,((l.mul lo).add (h.mul hi)).congr ?_⟩
  all_goals
    intro i
    rw [secondEq _ _ _ (lt i)]
    dsimp only [y,Shared.Y]
    by_cases hl : x i<Record.offset (q i).b <;>
      cases Reader.bit (q i).b (x i-Record.offset (q i).b) (k i) <;>
      simp [hl]

#print axioms tailCode
#print axioms freeCode
#print axioms readSecond
end
end HalitZiyaKARTALNative71.Gate.Meta
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f c y t : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section

variable {κ : Type} {r : ∀ i,Trailer (q i)}
theorem TrailerData.tick (u : TrailerData b q r) (t : ∀ i,Fin (Shared.ticks (q i)))
    (T : b.PolyWord (fun i=>(t i).val)) (X : b.PolyWord f) : TickData b q r t f := by
  refine u.atTick ?_ t T X
  intro κ c v link t0 read
  exact (u.facts.via link).readSecond (draw link u.right) read
#print axioms TrailerData.tick
end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false

theorem Source.via {e : ι→Engine F.K} {c : Bench mode κ} {u : κ→ι} (src : Source b B e)
    (link : c.PolyReads b u) (same : c.size=(fun i=>b.size (u i))) :
    Source c (fun i=>B (u i)) (fun i=>e (u i)) := by
  refine ⟨by rw [same];exact src.lim.reindex u,src.room.reindex u,
    draw link src.K,Bench.pull link src.half,draw link src.length,fun i=>src.pop (u i),?_⟩
  intro μ a f r eq
  exact src.wires (r.next link) (by rw [eq,same])

namespace Tile

variable (v : Tile (F:=F))
abbrev kept := retain v.e.q (v.e.mark v.p₀ v.d v.t) v.pos
abbrev main (y : v.e.Y) : Pivot v.kept v.n :=
  (v.e.deck.retained v.p₀ v.d v.t v.dep v.pos y).main
abbrev spare (y : v.e.Y) : Pivot (v.main y).rest v.n :=
  (v.e.deck.retained v.p₀ v.d v.t v.dep v.pos y).spare
abbrev data (y : v.e.Y) (j : Nat) (z : Control) :=
  v.e.deck.data (home v.paths j) y z.2.2
abbrev weight (y : v.e.Y) (j : Nat) (z : Control) :=
  (v.e.deck.entry (home v.paths j) y).c z
theorem safe (y : v.e.Y) (j : Nat) (_ : j<v.n) (z : Control) (_ : v.kept.ok z) :
    v.data y j z < 2^v.e.k := v.e.deck.safe _ _ _
theorem mainRead (y : v.e.Y) (j : Nat) (z : Control) (lt : j<v.n) :
    (v.main y).read z j = (v.e.deck.wire (home v.paths j) y).digit z := ite_eq_left lt
theorem spareRead (y : v.e.Y) (j : Nat) (z : Control) (lt : j<v.n) :
    (v.spare y).read z j = (v.e.deck.wire (home v.paths j) y).bit v.e.deck.two z :=
  ite_eq_left lt

variable (u : ι→Tile (F:=F)) {label : ι→Nat}
  (lt : ∀ i,label i < (u i).labels.length)
local notation "Y" => fun i=>(u i).labels[label i]'(lt i)

theorem steps (src : Source b B (fun i=>(u i).e))
    (P : b.PolyWord (fun i=>Raw.number (u i).p₀))
    (T : b.PolyWord (fun i=>(u i).t.toNat)) (N : b.PolyWord (fun i=>(u i).n))
    (mask : Mask b (fun i=>(u i).e.q) (fun i=>(u i).e.mark (u i).p₀ (u i).d (u i).t))
    (L : b.PolyWord label) :
    Steps b B (fun i=>(u i).main (Y i)) (fun i=>(u i).spare (Y i))
      (fun i=>(u i).data (Y i)) (fun i=>(u i).weight (Y i)) := by
  intro κ c f r same j z J bound rank ok
  let q i := u (f i)
  let y i := Y (f i)
  let load i := home (q i).paths (j i)
  have path := (((((WordIn.wc 2).mul (draw r P)).add (draw r T)).mul (draw r N)).add J).congr
    (y:=fun i=>Raw.number (load i)) (fun i=>((q i).pathNumber _ (bound i)).symm)
  have keep := mask.pull r
  have X := Mask.original (z:=z) keep (fun i=>(q i).pos) rank ok
  have wire := src.wires r same (p₀:=load) (z:=z) (draw r L) (fun i=>lt (f i))
    path (fun i=>(q i).fullPath _ (bound i)) X (fun i=>(ok i).1)
  refine ⟨wire.digit.congr (fun i=>congrArg Bool.toNat ((q i).mainRead (y i) _ _ (bound i)).symm),
    Mask.position (z:=fun i=>((q i).main (y i)).move (j i) (z i)) keep (fun i=>(q i).pos)
      wire.move,?_,wire.weight,wire.data⟩
  intro _
  exact ⟨wire.bit.congr (fun i=>congrArg Bool.toNat ((q i).spareRead (y i) _ _ (bound i)).symm),
    Mask.position (z:=fun i=>((q i).spare (y i)).move (j i) (z i)) keep
      (fun i=>(q i).pos) wire.swap⟩
#print axioms steps
#print axioms safe
#print axioms Source.via
end Tile
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false

namespace Tile
variable (u : ι→Tile (F:=F))
local notation "A" => fun i=>(u i).labels
local notation "X" => batches (A)
local notation "I" => During (X)
theorem plan (src : Source b B (fun i=>(u i).e))
    (P : b.PolyWord (fun i=>Raw.number (u i).p₀))
    (T : b.PolyWord (fun i=>(u i).t.toNat)) (N : b.PolyWord (fun i=>(u i).n))
    (mask : Mask b (fun i=>(u i).e.q) (fun i=>(u i).e.mark (u i).p₀ (u i).d (u i).t)) :
    Plan u b B := by
  let r := PolyReads.scan b (X)
  have L := scanIndex (src.length.mul (.wc 4))
  have lt (j:I) : j.j/4 < (u j.i).labels.length := by
    have h := j.hj
    unfold batches at h
    dsimp only at h
    omega
  have steps₀ := @steps F _ _ _ _ (fun j:I=>u j.i) _ lt (src.via r rfl) (draw r P)
    (draw r T) (draw r N) (mask.pull r) (L.div (.wc 4))
  exact pivotTables (src.lim.reindex During.i) (draw r src.K)
    (src.room.reindex During.i) (draw r mask.route.size)
    (draw r N) (Bench.pull r src.half) (L.residue (.wc 4)) (fun _=>Nat.mod_lt _ (by decide))
    steps₀ (fun j=>(u j.i).safe (chooseLabel (A) j))
#print axioms plan
end Tile

variable {v : ι→Engine F.K}

theorem noMark (e : Engine F.K) (p₀ : Path) (d : Nat) (t : Bool)
    (no : ¬0<Route.size e.q (e.mark p₀ d t)) :
    e.fast.code p₀ d t = [] := by
  change (Packet.emit (if h:p₀.length<e.height ∧ 0<Route.size e.q (e.mark p₀ d t) then
    e.deck.labels.map (fun y=>Single.make e.s (OccupiedCube.Dense.Shell.selector e.s e.k 22875)
      (Nat.le_refl 22875) (e.deck.single.col p₀ d t h.1 h.2 y)) else [])).rows = []
  rw [dite_eq_right (fun h=>no h.2)]
  unfold Packet.emit Port.Box.mix
  rw [dite_eq_right no]
  rfl

theorem authorized (src : Source b B v) (node : Node b B v) : Authorized b B v := by
  intro κ c f link same p₀ d t dep P _ _ L mask
  have s := src.via link same
  have M := mask.route.size
  refine byPos s.lim M ?_ (fun i h=>noMark _ _ _ _ h)
  let I := {i:κ//0<Route.size (v (f i)).q ((v (f i)).mark (p₀ i) (d i) t)}
  let u (i:I) : Tile (F:=F) :=
    ⟨v (f i.val),p₀ i.val,d i.val,t,dep i.val,i.property,s.pop i.val⟩
  let r := PolyReads.along c (fun i:I=>i.val)
  have N := (draw r L).congr (y:=fun i=>(u i).n) fun i=>(u i).depth.symm
  have Z : Tile.Build u _ (fun i=>B (f i.val)) := node (r.next link) (by change (fun i:I=>c.size i.val)=_;rw [same])
    (draw r M) N (fun i=>(u i).pos) (fun i=>(u i).divides)
  have sf := s.via r rfl
  exact Tile.program u sf.lim (draw r M) N sf.length sf.K sf.room Z
    (Tile.plan u sf (draw r P) (.wc t.toNat) N (mask.pull r))

#print axioms noMark
#print axioms authorized
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
section
variable {X Y₀ : Type} {d n : Nat} {q : PhaseClock.Plan}
omit F in
theorem flatAt (f : Y₀→List X) (size : ∀ y,(f y).length=d)
    (l : List Y₀) (i : Nat) (hi : i<l.length) (j : Nat) (hj : j<d) :
    (l.flatMap f)[i*d+j]? = (f (l[i]'hi))[j]? := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons y ys ih =>
    cases i with
    | zero =>
      rw [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,
        List.getElem?_append_left (by rw [size];exact hj)]
      rfl
    | succ i =>
      have he : i<ys.length := Nat.lt_of_succ_lt_succ hi
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm (i*d),Nat.add_assoc,
        List.getElem?_append_right (by rw [size];omega),size,Nat.add_sub_cancel_left]
      exact ih i he

omit F in
theorem spreadPick (f : Fin n→List X) (size : ∀ y,(f y).length=d)
    (i : Nat) (lt : i<(spread n f).length) :
    ∃ y : Fin n, y.val=i/d ∧ i%d<d ∧ (spread n f)[i]?=(f y)[i%d]? := by
  have a := lt
  rw [spreadLen _ _ size] at a
  have pos : 0<d := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) a)
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr a
  have hi' : i/d < (List.finRange n).length := by rw [List.length_finRange];exact hi
  have e := flatAt f size (List.finRange n) (i/d) hi' (i%d) (Nat.mod_lt _ pos)
  rw [Nat.mul_comm,Nat.div_add_mod,List.getElem_finRange] at e
  exact ⟨⟨_,hi⟩,rfl,Nat.mod_lt _ pos,e⟩

omit F in
theorem branchPick (f : Trailer q→List X) (size : ∀ y,(f y).length=d)
    (i : Nat) (lt : i<(branch f).length) :
    let j := i%(Y q*(R q*d))
    let k := j%(R q*d)
    ∃ y : Trailer q, y.1.val=i/(Y q*(R q*d)) ∧ y.2.1.val=j/(R q*d) ∧
      y.2.2.val=k/d ∧ k%d<d ∧ (branch f)[i]?=(f y)[k%d]? := by
  let row (a : Fin (q.B+1)) (b : Fin (Y q)) := spread (R q) (fun c=>f (a,b,c))
  have rs (a b) : (row a b).length=R q*d := spreadLen _ _ (fun _=>size _)
  let page (a : Fin (q.B+1)) := spread (Y q) (row a)
  have ps (a) : (page a).length=Y q*(R q*d) := spreadLen _ _ (rs a)
  obtain ⟨a,ha,la,ea⟩ := spreadPick page ps i lt
  obtain ⟨b,hb,lb,eb⟩ := spreadPick (row a) (rs a) _ (Nat.lt_of_lt_of_eq la (ps a).symm)
  obtain ⟨c,hc,lc,ec⟩ := spreadPick (n:=R q) (fun c=>f (a,b,c)) (d:=d) (fun _=>size _)
    _ (Nat.lt_of_lt_of_eq lb (rs a b).symm)
  exact ⟨(a,b,c),ha,hb,hc,lc,ea.trans (eb.trans ec)⟩

#print axioms flatAt
#print axioms spreadPick
#print axioms branchPick
end
variable {q : ι→PhaseClock.Plan} {X : ι→Type} {j d : ι→Nat}

theorem branchCode (a : Gate.Meta b q) (f : ∀ i, Trailer (q i)→List (X i)) (D : b.PolyWord d)
    (size : ∀ i y,(f i y).length=d i) (J : b.PolyWord j)
    (lt : ∀ i,j i<(branch (f i)).length) :
    ∃ y : ∀ i, Trailer (q i), ∃ k : ι→Nat,b.PolyWord (fun i=>(y i).1.val) ∧
      b.PolyWord (fun i=>(y i).2.1.val) ∧ b.PolyWord (fun i=>(y i).2.2.val) ∧
      b.PolyWord k ∧ (∀ i,k i<d i) ∧ (∀ i,(branch (f i))[j i]?=(f i (y i))[k i]?) := by
  have h := fun i=>branchPick (f i) (size i) (j i) (lt i)
  let y i := Classical.choose (h i)
  have e := fun i=>Classical.choose_spec (h i)
  have r := a.r.mul D
  have w := a.y.mul r
  have s := J.residue w
  have t := s.residue r
  exact ⟨y,_,(J.div w).congr (fun i=>(e i).1.symm),(s.div r).congr (fun i=>(e i).2.1.symm),
    (t.div D).congr (fun i=>(e i).2.2.1.symm),t.residue D,
    fun i=>(e i).2.2.2.1,fun i=>(e i).2.2.2.2⟩
#print axioms branchCode
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate.Meta
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
noncomputable section
variable (a : Meta b q)
include a

theorem cursorSize : b.PolyWord (fun i=>Shared.C (q i)) :=
  a.power ((WordIn.wc 128).mul a.value) (fun _=>by omega)

theorem markerSize : b.PolyWord (fun i=>Shared.P (q i)) := by
  have sq := a.y.mul a.y
  refine (sq.mul sq).congr ?_
  intro i
  unfold Shared.Y Patch.Clock.Record.offset Shared.P
  rw [←Nat.pow_add,←Nat.pow_add]
  exact congrArg (fun k:Nat=>2^k) (by omega)

theorem tagIndex (d : ∀ i,Capped (q i).D (4*(q i).b+1)) (x : ∀ i,Tag (q i))
    {t : ι→Nat} (T : b.PolyWord t) (A : b.PolyWord (fun i=>(x i).1.val))
    (B : b.PolyWord (fun i=>(x i).2.1.val)) (Y : b.PolyWord (fun i=>(x i).2.2.1.val))
    (R : b.PolyWord (fun i=>(x i).2.2.2.val)) :
    b.PolyWord (fun i=>(Shared.index (q i) (d i) (t i) (x i)).val) := by
  have p := (T.minimum (a.ticks.add a.blocks)).mul a.markerSize
  have lab := (((((R.mul a.y).add Y).mul (a.blocks.add (.wc 1))).add B).mul a.cursorSize).add A
  exact p.add lab

#print axioms cursorSize
#print axioms markerSize
#print axioms tagIndex
end
end HalitZiyaKARTALNative71.Gate.Meta
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
open Graph.Paths
attribute [local instance] EntryClock.Instance.dec
omit F in
theorem startsZero {V A : Type} [DecidableEq V] (z : V) (x : A)
    (e : Nat→List (Graph.Paths.Edge V A)) (d : Nat) :
    (register (EntryClock.markers [(z,x)] e d) 0 z).val = 0 := by
  have parts : ∃ l : List Nat,List.range (d+1)=0::l := by
    induction d with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨l,h⟩ := ih
      rw [List.range_succ,h]
      exact ⟨_,rfl⟩
  obtain ⟨l,h⟩ := parts
  simp [register,EntryClock.markers,h,Graph.Paths.layer]

theorem firstId (v : Instance F.K) (q : PhaseClock.Plan) (x : Nat)
    (cut : v.markers q x≤Shared.C q) :
    (v.shortId q x cut 0 (v.z q)).val=0 :=
  startsZero (v.z q) 1 ((v.clock q x).edges (v.z q)) _

variable {q : ι→PhaseClock.Plan} {j : ι→Nat}
theorem countCursors (a : Gate.Meta b q) (back : Bool) :
    b.PolyWord (fun i=>(Stamp.cursors (q i) back).length) := by
  cases back with
  | true=>exact .wc 1
  | false=>exact a.cursorSize.congr fun i=>List.length_finRange.symm

omit F in
theorem cursorId (q : PhaseClock.Plan) (back : Bool) (i : Nat)
    (lt : i<(Stamp.cursors q back).length) :
    ((Stamp.cursors q back)[i]'lt).val=i := by
  cases back with
  | true =>
    have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst i;rfl
  | false => simp [Stamp.cursors]

theorem endVertexCode (v : ι→Instance F.K) (a : Gate.Meta b q) (x : ι→Nat)
    (cut : ∀ i,(v i).markers (q i) (x i)≤Shared.C (q i))
    (cap : ∀ i,Capped (q i).D (4*(q i).b+1))
    (back stop : Bool) (J : b.PolyWord j)
    (lt : ∀ i,j i<((v i).endTags (q i) (x i) (cut i) back stop).length) :
    b.PolyWord (fun i=>(endVertex (q i) (cap i) stop
      (((v i).endTags (q i) (x i) (cut i) back stop)[j i]'(lt i))).val) := by
  cases stop with
  | false =>
    let id₀ i := if back then nul (q i) else (v i).shortId (q i) (x i) (cut i) 0 ((v i).z (q i))
    have name : b.PolyWord (fun i=>(id₀ i).val) := by
      refine (WordIn.wc 0).congr ?_
      intro i;unfold id₀;split
      · rfl
      · exact (firstId _ _ _ _).symm
    refine (a.tagIndex cap (fun i=>Shared.Deck.init (q i) (id₀ i)) (.wc 0)
      name (.wc 0) (.wc 0) (.wc 0)).congr ?_
    intro i
    have eq : j i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt i))
    simp only [endVertex,endTags,Bool.false_eq_true,ite_false,eq,List.getElem_cons_zero,id₀]
  | true =>
    let f i (y:Trailer (q i)) := (Stamp.cursors (q i) back).map (fun c=>(c,y))
    obtain ⟨y,u,A,Y₀,R₀,U,h,e⟩ := branchCode a f (countCursors a back)
      (fun _ _=>List.length_map _) J lt
    let curs i := (Stamp.cursors (q i) back)[u i]'(h i)
    have C0 := U.congr (y:=fun i=>(curs i).val) (fun i=>(cursorId _ _ _ _).symm)
    refine (a.tagIndex cap (fun i=>(curs i,y i)) (a.ticks.add a.blocks) C0 A Y₀ R₀).congr ?_
    intro i
    have z := e i
    change ((v i).endTags (q i) (x i) (cut i) back true)[j i]?=(f i (y i))[u i]? at z
    rw [List.getElem?_eq_getElem (lt i)] at z
    unfold f at z
    rw [List.getElem?_map,List.getElem?_eq_getElem (h i),Option.map_some] at z
    rw [Option.some.inj z]
    rfl
#print axioms startsZero
#print axioms firstId
#print axioms countCursors
#print axioms cursorId
#print axioms endVertexCode
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
structure RawState (d : ι→Shelf F.K) (b : Bench mode ι) (h : ι→Nat) (z : ι→Control) : Prop where
  geom : Duet.Geometry d b h
  rank : b.PolyWord (fun i=>((Score.chart (d i).v (h i) (pool (d i).q)).rank (z i)).val)
  ok : ∀ i,(Score.chart (d i).v (h i) (pool (d i).q)).ok (z i)

namespace RawState
variable (s : RawState d b h z)
include s
theorem mark : MarkState b (fun i=>2^h i) (W) (fun i=>(z i).1) :=
  markState s.geom s.rank s.ok

theorem width : b.PolyWord (fun i=>(Rg i).size) := by
  refine s.geom.grid.input.strip.reg.size.capacity.congr ?_
  intro i
  dsimp only
  rw [Codec.regs,Codec.bank_size]
  change _ = (2^(4*Raw.width (d i).v.bits))^(2^h i)
  rw [←Nat.pow_mul,Instance.exactNibble _ (s.geom.grid.input.strip.positive i),Nat.mul_comm]

theorem sectionRank : b.PolyWord (fun i=>((Sub i).rank (z i).2).val) :=
  (s.rank.residue (Duet.sectionSize d s.geom)).congr
    (fun i=>Port.mod_at _ (((Sub i).rank (z i).2).isLt))
theorem page : b.PolyWord (fun i=>((Pg i).rank (z i).2.1).val) :=
  (s.sectionRank.div s.width).congr (fun i=>Port.div_at _ (((Rg i).rank (z i).2.2).isLt))
theorem regs : b.PolyWord (fun i=>((Rg i).rank (z i).2.2).val) :=
  (s.sectionRank.residue s.width).congr (fun i=>Port.mod_at _ (((Rg i).rank (z i).2.2).isLt))

theorem assemble {x : ι→Nat→Bits.Word} {y : ι→Bits.Word} {r : ι→Reg}
    (X : b.PolyWord (fun i=>((Mks i).rank (x i)).val))
    (Y₀ : b.PolyWord (fun i=>((Pg i).rank (y i)).val))
    (R₀ : b.PolyWord (fun i=>((Rg i).rank (r i)).val)) :
    b.PolyWord (fun i=>((AL i).rank (x i,y i,r i)).val) :=
  (X.mul (Duet.sectionSize d s.geom)).add ((Y₀.mul s.width).add R₀)

theorem pos (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>2^j i) :=
  J.pow2 (s.geom.grid.input.strip.pow.small.mono fun i=>
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (lt i)))

theorem bit (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>((z i).2.1 (j i)).toNat) := by
  refine ((s.page.div (s.pos J lt)).residue (.wc 2)).congr ?_
  intro i
  rw [←DenseCode.readBit _ _ _ (lt i),Codec.read_rank _ _ (s.ok i).2.1]

theorem flip (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>((Pg i).rank (Bits.flip (z i).2.1 (j i))).val) := by
  let a := s.pos J lt
  exact ((s.page.add a).sub (a.mul ((WordIn.wc 2).mul (s.bit J lt)))).congr
    (fun i=>(Nat.eq_sub_of_add_eq (DenseCode.rankBit _ _ _ (lt i))).symm)

#print axioms mark
#print axioms width
#print axioms page
#print axioms regs
#print axioms assemble
#print axioms bit
#print axioms flip
end RawState
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
structure WireCode (d : ι→Shelf F.K) (b : Bench mode ι) (h : ι→Nat) (z : ι→Control)
    (v : ∀ i,Wire (pool (d i).q)) : Prop where
  digit : b.PolyWord (fun i=>((v i).digit (z i)).toNat)
  move : b.PolyWord (fun i=>((Score.chart (d i).v (h i) (pool (d i).q)).rank ((v i).move (z i))).val)
  bit : b.PolyWord (fun i=>((v i).bit (markerRoom (d i).q) (z i)).toNat)
  swap : b.PolyWord (fun i=>((Score.chart (d i).v (h i) (pool (d i).q)).rank
    ((v i).swap (markerRoom (d i).q) (z i))).val)
  head : b.Computes sc (fun i=>((v i).head : Graph.Signed.Line F.K).c (z i))

theorem RawState.wire (s : RawState d b h z) (v : ∀ i,Wire (W i))
    (A : b.PolyWord (fun i=>(v i).atHome.1)) (lt : ∀ i,(v i).atHome.1 < 2^h i)
    (D : b.PolyWord (fun i=>(v i).atHome.2.val))
    (move : b.PolyWord (fun i=>((AL i).rank ((v i).move (z i))).val))
    (head : b.Computes sc (fun i=>((v i).head : Graph.Signed.Line F.K).c (z i))) :
    WireCode d b h z v := by
  let u i := (v i).partner (markerRoom (d i).q)
  have j := partner v (fun i=>markerRoom (d i).q) D
  have m := s.mark.change A lt (j:=fun i=>(u i).2) j
  exact ⟨s.mark.digit A lt D (fun _=>Fin.isLt _),move,
    s.mark.digit A lt j (fun _=>Fin.isLt _),
    markWrite (z:=z) (x:=fun i=>Graph.Signed.mark (u i) (z i).1) s.geom s.rank m.rank,head⟩

variable {Y₀ : ι→Type}
theorem completeWire (e : ∀ i,Wire.Deck F.K (Y₀ i) (2^h i) (W i) (2^h i)
      (Raw.width (d i).v.bits) (2*(d i).G))
    (p₀ : ι→Path) (y : ∀ i,Y₀ i) (v : ∀ i,Wire (W i))
    (eq : ∀ i,(e i).wire (p₀ i) (y i) = v i)
    (code : WireCode d b h z v)
    (cost : b.Computes sc (fun i=>((e i).atom (p₀ i) (y i)).c (z i).2.2))
    (mask : PolyCan mode B b.size b.tray w b.env (fun i=>(e i).data (p₀ i) (y i) (z i).2.2)) :
    Local (fun i=>⟨Y₀ i,2^h i,W i,2^h i,Raw.width (d i).v.bits,2*(d i).G,
      e i,cubeConstants (d i).v (d i).inv⟩) y p₀ z b B := by
  refine ⟨code.digit.congr ?_,code.move.congr ?_,code.bit.congr ?_,code.swap.congr ?_,
    (Can.mul code.head cost).congr ?_,mask⟩
  · intro i;exact congrArg (fun r=> (Wire.digit r (z i)).toNat) (eq i).symm
  · intro i;exact congrArg (fun r=>((AL i).rank (Wire.move r (z i))).val) (eq i).symm
  · intro i;exact congrArg (fun r=> (Wire.bit r (e i).two (z i)).toNat) (eq i).symm
  · intro i;exact congrArg (fun r=>((AL i).rank (Wire.swap r (e i).two (z i))).val) (eq i).symm
  · intro i
    change _ = ((e i).entry (p₀ i) (y i)).c (z i)
    rw [Wire.Deck.entry,(Wire.line_src ..).2.1,eq]
#print axioms completeWire
#print axioms RawState.wire
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
def pin {m : Nat} (j : Nat) (y : Fin m) (back stop : Bool) : Wire m where
  atHome := (j,y)
  side := if stop then .finish (endMode back) else .start (endMode back)
  distinct _ eq := by split at eq <;>contradiction
  chip _ := 0

omit F in
theorem pinMove {m : Nat} (j : Nat) (y : Fin m) (back stop : Bool) (z : Control) :
    (pin j y back stop).move z =
      (Graph.Signed.mark (j,y) z.1,if stop && !back then Bits.flip z.2.1 j else z.2.1,z.2.2) := by
  have e : (pin j y back stop).shift z.2.2=z.2.2 := by
    funext i
    exact Nat.xor_zero _
  unfold Wire.move
  rw [e]
  cases stop <;> cases back <;> refine Prod.ext rfl (Prod.ext ?_ rfl)
    <;> funext i <;> simp only [Wire.page,Wire.localPage,pin,endMode,ite_true,
      Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
      ite_self,Bits.flip]

theorem pinHead (s : RawState d b h z) (y : ∀ i,Fin (W i)) (back stop : Bool)
    (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) (Y₀ : b.PolyWord (fun i=>(y i).val)) :
    b.Computes sc (fun i=>((pin (j i) (y i) back stop).head : Graph.Signed.Line F.K).c (z i)) := by
  have g := s.mark.sign J lt Y₀ (fun i=>Nat.le_of_lt (y i).isLt)
  have pg := s.bit J lt
  have a : b.Computes sc (fun i=>twist ((z i).2.1 (j i)) 1) :=
    (PolyCan.branch pg.dry Can.one (PolyCan.neg Can.one)).congr (fun i=>by
      cases (z i).2.1 (j i) <;>rfl)
  have r : b.Computes sc (fun i=>if (z i).2.1 (j i) then 1 else 0) :=
    (PolyCan.branch pg.dry Can.zero Can.one).congr (fun i=>by cases (z i).2.1 (j i) <;>rfl)
  cases stop <;>cases back
  · exact Can.mul g a
  · exact Can.mul g Can.one
  · exact Can.mul r g
  · exact Can.mul (s.mark.sign J lt s.mark.width (fun _=>Nat.le_refl _)) g

theorem pinCode (s : RawState d b h z) (y : ∀ i,Fin (W i)) (back stop : Bool)
    (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) (Y₀ : b.PolyWord (fun i=>(y i).val)) :
    WireCode d b h z (fun i=>pin (j i) (y i) back stop) := by
  refine s.wire _ J lt Y₀ ?_ (pinHead s y back stop J lt Y₀)
  have X := (s.mark.change J lt (j:=y) Y₀).rank
  have pg : b.PolyWord (fun i=>((Pg i).rank
      (if stop && !back then Bits.flip (z i).2.1 (j i) else (z i).2.1)).val) := by
    split
    · exact s.flip J lt
    · exact s.page
  exact (s.assemble (x:=fun i=>Graph.Signed.mark (j i,y i) (z i).1)
    (y:=fun i=>if stop && !back then Bits.flip (z i).2.1 (j i) else (z i).2.1)
    (r:=fun i=>(z i).2.2) X pg s.regs).congr (fun i=>congrArg
      (fun w=>((AL i).rank w).val) (pinMove _ _ _ _ _).symm)
#print axioms pinMove
#print axioms pinHead
#print axioms pinCode
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
section
variable (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (back stop : Bool)
local notation "End" => ending d h hl x back stop
local notation "Cut" => (d.capDuet h hl).1
local notation "Cap" => (d.capDuet h hl).2.1

theorem endLabelsEq : (End).deck.labels =
    d.v.endTags d.q (d.v.barrier d.low d.n) (Cut) back stop := by
  dsimp only [ending,edgeSelected]
  split
  · rfl
  · unfold edgeGraded;split <;>rfl

theorem endWires (p₀ : Path) (y : Shared.Tag d.q) :
    (End).deck.wire p₀ y = pin (Raw.number p₀) (endVertex d.q (Cap) stop y) back stop ∧
    (∀ r,((End).deck.atom p₀ y).c r=1) ∧ (∀ r,(End).deck.data p₀ y r=0) := by
  dsimp only [ending,edgeSelected]
  split
  · exact ⟨rfl,fun _=>rfl,fun _=>rfl⟩
  · unfold edgeGraded;split <;>exact ⟨rfl,fun _=>rfl,fun _=>rfl⟩
end

variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H) (back stop : Bool)
local notation "E" => fun i=>ending (d i) (h i) (bound i) (t i) back stop
local notation "X" => fun i=>(d i).v.barrier (d i).low (d i).n
local notation "Cut" => fun i=>((d i).capDuet (h i) (bound i)).1
local notation "Cap" => fun i=>((d i).capDuet (h i) (bound i)).2.1

omit F in
theorem pickEq {X₀ : Type} {l r : List X₀} (e : l=r) {k : Nat} (hl : k<l.length) (hr : k<r.length) :
    l[k]'hl=r[k]'hr := by subst r;rfl

theorem endPosition (g : Duet.Geometry d b h) (J : b.PolyWord j)
    (lt : ∀ i,j i<(E i).deck.labels.length) :
    b.PolyWord (fun i=>(endVertex (d i).q (Cap i) stop ((E i).deck.labels[j i]'(lt i))).val) := by
  have e := fun i=>endLabelsEq (d i) (h i) (bound i) (t i) back stop
  have lt₀ (i) : j i<((d i).v.endTags (d i).q (X i) (Cut i) back stop).length := by
    rw [←e i];exact lt i
  refine (endVertexCode (fun i=>(d i).v) (Gate.ofGeometry d g) (X) (Cut) (Cap)
    back stop J lt₀).congr ?_
  intro i
  exact congrArg (fun y=>(endVertex (d i).q (Cap i) stop y).val) (pickEq (e i) (lt i) (lt₀ i)).symm

theorem endLocal {p₀ : ι→Path} (s : RawState d b h z) (J : b.PolyWord j)
    (lt : ∀ i,j i<(E i).deck.labels.length) (P : b.PolyWord (fun i=>Raw.number (p₀ i)))
    (full : ∀ i,(p₀ i).length = h i) :
    Local (E) (fun i=>(E i).deck.labels[j i]'(lt i)) p₀ z b B := by
  let y i := (E i).deck.labels[j i]'(lt i)
  let r i := endVertex (d i).q (Cap i) stop (y i)
  have rank := endPosition (t:=t) d bound back stop s.geom J lt
  have pt (i : ι) : Raw.number (p₀ i)<2^h i := by rw [←full i];exact (Raw.named _).2
  have wire := pinCode s r back stop P pt rank
  have facts := fun i=>endWires (d i) (h i) (bound i) (t i) back stop (p₀ i) (y i)
  exact completeWire (Y₀:=fun i=>Shared.Tag (d i).q) (fun i=>(E i).deck) p₀ y _
    (fun i=>(facts i).1) wire
    (Can.one.congr fun i=>((facts i).2.1 _).symm)
    ((Can.wc 0).congr fun i=>((facts i).2.2 _).symm)

#print axioms endLabelsEq
#print axioms endWires
#print axioms endPosition
#print axioms endLocal
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense Wrap

open Price OccupiedCube.Lenses



theorem wireNode {v : ι→Edge.Engine F.K} (rule : RunShell (F:=F) mode)
    (s : Edge.Source b B v) : Edge.Node b B v := by
  intro κ c u read same m n M _ pos dvd
  have sz : Small c.size (fun i=>2^n i) :=
    M.small.mono fun i=>Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show n i≤2*n i by omega)) (Nat.le_of_dvd (pos i) (dvd i))
  have lm : Small (fun i=>B (u i)) c.size := by rw [same];exact s.lim.reindex u
  intro ρ r f j path eq lt J a0 code
  exact fromShell (fun i=>(v (u i)).s) rule lm (draw read s.K)
    (s.room.reindex u) (pull read s.half) sz path eq lt J a0 code
#print axioms wireNode
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q

theorem setupRoom (a : Gate.SetUp b B d h) : Small B (fun i=>2^(2*(d i).G)) :=
  (a.wide.mul a.wide).mono fun i=>by rw [Nat.two_mul,Nat.pow_add];exact Nat.le_refl _

theorem trailerCount (a : Gate.Meta b (fun i=>(d i).q)) :
    b.PolyWord (fun i=>tails (d i).q) :=
  (a.blocks.add (.wc 1)).mul (a.y.mul a.r)

variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H) (time : ι→Nat) (back stop : Bool)
local notation "E" => fun i=>ending (d i) (h i) (bound i) (time i) back stop

theorem endingSource (a : Gate.SetUp b B d h) : Source b B (E) := by
  have g := a.geom
  have m := Gate.ofGeometry d g
  refine ⟨a.lim,setupRoom a,(WordIn.wc 2).mul a.G,g.half,?_,
    fun i=>⟨Shared.Deck.init (d i).q (nul (d i).q)⟩,?_⟩
  · have C : b.PolyWord (fun i=>if back then 1 else Shared.C (d i).q) := by
      cases back
      · exact m.cursorSize
      · exact .wc 1
    have L : b.PolyWord (fun i=>if stop then tails (d i).q*(if back then 1 else Shared.C (d i).q) else 1) := by
      cases stop
      · exact .wc 1
      · exact (trailerCount (d:=d) m).mul C
    exact L.congr fun i=>(endCount _ _ _ _ _ _).symm
  intro κ c f r eq j p₀ z J lt P full Z ok
  exact endLocal (p₀:=p₀) (z:=z) (t:=fun i=>time (f i)) (fun i=>d (f i))
    (fun i=>bound (f i)) back stop ⟨g.via r eq,Z,ok⟩ J lt P
    (fun i=>(full i).trans (endHeight _ _ _ _ _ _))

theorem endpoint (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h) :
    Authorized b B (E) := by
  have src := endingSource d bound time back stop a
  intro κ c f r eq
  exact authorized src (DenseCode.wireNode rule src) r eq
#print axioms setupRoom
#print axioms trailerCount
#print axioms endingSource
#print axioms endpoint
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open Program
abbrev linkSet (d : Shelf F.K) (t : Fin (Shared.ticks d.q)) (active : Bool) :=
  if active then ((d.v.linksAt d.q (d.v.barrier d.low d.n) t).filter (fun e=>calls e.weight))
  else ((d.v.linksAt d.q (d.v.barrier d.low d.n) t).filter (fun e=> !calls e.weight))

def Cut (d : Shelf F.K) := d.v.markers d.q (d.v.barrier d.low d.n) ≤ Shared.C d.q
abbrev keyAt (d : Shelf F.K) (cut : Cut d) (t : Nat) (x : d.v.Vertex) :=
  (d.v.shortId d.q (d.v.barrier d.low d.n) cut t x).val

structure LinkEntry (b : Bench mode ι) (d : ι→Shelf F.K)
    (tick : ∀ i,Fin (Shared.ticks (d i).q)) (e : ∀ i,(d i).v.Incidence) : Prop where
  src : ∀ cut : ∀ i,Cut (d i), b.PolyWord (fun i=>keyAt (d i) (cut i) (tick i).val (e i).src)
  dst : ∀ cut : ∀ i,Cut (d i), b.PolyWord (fun i=>keyAt (d i) (cut i) ((tick i).val+1) (e i).dst)
  leaf : b.PolyWord (fun i=>(d i).v.leafAt (d i).q (e i))
  alpha : b.Computes sc (fun i=>EntryClock.Contact.alpha (d i).v.half (e i).weight)
  beta : b.Computes sc (fun i=>EntryClock.Contact.beta (d i).v.half (e i).weight)
  mask : b.PolyWord (fun i=>((e i).weight.inside (d i).v.half (d i).v.fetch).mask%2^(d i).v.bits)
  amount : ∀ u : ∀ i,Fin (2^(d i).v.bits), b.PolyWord (fun i=>(u i).val) →
    b.Computes sc (fun i=>((e i).weight.inside (d i).v.half (d i).v.fetch).weight (u i))

structure AtTime (b : Bench mode ι) (d : ι→Shelf F.K) (tick : ∀ i,Fin (Shared.ticks (d i).q))
    (active : Bool) : Prop where
  length : b.PolyWord (fun i=>(linkSet (d i) (tick i) active).length)
  entry : ∀ {j : ι→Nat},b.PolyWord j →
    ∀ lt : ∀ i,j i<(linkSet (d i) (tick i) active).length,
    LinkEntry b d tick (fun i=>(linkSet (d i) (tick i) active)[j i]'(lt i))

def Links (b : Bench mode ι) (d : ι→Shelf F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ tick : ∀ i,Fin (Shared.ticks (d (u i)).q), c.PolyWord (fun i=>(tick i).val) →
      ∀ active, AtTime c (fun i=>d (u i)) tick active

theorem Links.via {c : Bench mode κ} {u : κ→ι} (a : Links b d)
    (r : c.PolyReads b u) (eq : c.size=(fun i=>b.size (u i))) :
    Links c (fun i=>d (u i)) := by
  intro μ g f link same
  exact a (link.next r) (by rw [same,eq])
#print axioms Links.via
#print axioms LinkEntry
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

abbrev catalog (d : Shelf F.K) (t : Fin (Shared.ticks d.q)) (active : Bool) :=
  branch (q:=d.q) fun r=>(linkSet d t active).map (fun e=>(r,e))

structure Selected (b : Bench mode ι) (d : ι→Shelf F.K) (tick : ∀ i,Fin (Shared.ticks (d i).q))
    (x : ∀ i,Trailer (d i).q × (d i).v.Incidence) : Prop where
  block : b.PolyWord (fun i=>(x i).1.1.val)
  cursor : b.PolyWord (fun i=>(x i).1.2.1.val)
  rank : b.PolyWord (fun i=>(x i).1.2.2.val)
  link : LinkEntry b d tick (fun i=>(x i).2)

namespace AtTime
variable {active : Bool} (a : AtTime b d tick active)
include a
theorem count (planInfo : Gate.Meta b (Q)) :
    b.PolyWord (fun i=>(catalog (d i) (tick i) active).length) :=
  ((trailerCount (d:=d) planInfo).mul a.length).congr
    (fun i=>(branchLen (Q i) (fun r=>(linkSet (d i) (tick i) active).map (fun e=>(r,e)))
      _ (fun _=>List.length_map _)).symm)

theorem select (planInfo : Gate.Meta b (Q)) (J : b.PolyWord j)
    (lt : ∀ i,j i<(catalog (d i) (tick i) active).length) :
    Selected b d tick (fun i=>(catalog (d i) (tick i) active)[j i]'(lt i)) := by
  let xs i := linkSet (d i) (tick i) active
  let f i (y:Trailer (Q i)) := (xs i).map (fun e=>(y,e))
  obtain ⟨y,k,L,Y₀,R₀,K,lt₀,eq⟩ := branchCode planInfo f a.length (fun _ _=>List.length_map _) J lt
  have same : (fun i=>(catalog (d i) (tick i) active)[j i]'(lt i)) =
      (fun i=>(y i,(xs i)[k i]'(lt₀ i))) := by
    funext i
    have e := eq i
    rw [List.getElem?_eq_getElem (lt i)] at e
    unfold f at e
    rw [List.getElem?_map,List.getElem?_eq_getElem (lt₀ i),Option.map_some] at e
    exact Option.some.inj e
  rw [same]
  exact ⟨L,Y₀,R₀,a.entry K lt₀⟩
#print axioms AtTime.count
#print axioms AtTime.select
end AtTime
end
end HalitZiyaKARTALNative71.Edge
end
