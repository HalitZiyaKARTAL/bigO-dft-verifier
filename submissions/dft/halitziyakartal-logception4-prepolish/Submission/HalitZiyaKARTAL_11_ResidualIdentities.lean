import Submission.HalitZiyaKARTAL_10_EndpointCorrectionsAndClipping




section
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n a : Nat)
    (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "F1" => v.frontAll q a fit cut d (homeList h)
local notation "B1" => Concurrent.Arm.map (atSite 0) (v.rearAll q fit d (homeList h))
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
def bothArms (back : Bool) := if back then (B1) else (F1)
variable (back : Bool)
local notation "X" => v.bothArms q fit h a cut d back
theorem endBoth (last : Bool) :
    (if last then (X).last else (X).first) =
      v.endSum q (w:=w) a cut d back last h := by
  cases back <;>cases last <;>
    simp only [bothArms,Bool.false_eq_true,ite_false,ite_true,Concurrent.Arm.map,frontAll,rearAll,Concurrent.combined,siteSum] <;>
    apply Ghost.sameSum <;>intro i _ <;>
    simp only [frontShape,rearShape,endGraph,fixedBank,Bool.false_eq_true,ite_true,ite_false,sitePull]

theorem edgeBoth (i : Nat) (hi : i<count q) :
    (X).edge i=v.layerSum q a fit cut d h back i := by
  cases back
  · exact v.frontAllEdge q a fit cut d _ i hi
  · change atSite 0 ((v.rearAll q fit d (homeList h)).edge i)=_
    rw [rearAllEdge _ _ _ _ _ _ hi,siteSum]
    apply Ghost.sameSum
    intro t _
    change atSite 0 (v.returnArcs q fit d t i)=atSite t (v.returnArcs q fit d t i)
    simp only [← v.rearArc q fit d t i hi,rearShape,fixedBank,sitePull]
#print axioms edgeBoth
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n a : Nat)
    (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "F1" => v.frontAll q a fit cut d (homeList h)
local notation "B1" => Concurrent.Arm.map (atSite 0) (v.rearAll q fit d (homeList h))
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (back : Bool)
local notation "X" => v.bothArms q fit h a cut d back
variable (clock : Nat)
local notation "D" => v.allGrade q (w:=w) low h n
theorem paidSigned (j t : Nat) :
    v.signedArm q a fit cut d h n low back clock (Slices.pulse j 1) (count q+t) =
    ((X).map ((realCut h n clock).clips (D))).out (count q) j t := by
  have start : v.chargedEnd q (w:=w) a cut d h n low back clock false =
      (realCut h n clock).clips (D) (X).first := by
    rw [chargedEnd,←v.endBoth q fit h a cut d back false];rfl
  have stop : v.chargedEnd q (w:=w) a cut d h n low back clock true =
      (realCut h n clock).clips (D) (X).last := by
    rw [chargedEnd,←v.endBoth q fit h a cut d back true];rfl
  have e (l : Nat) (hl : l≤count q) :
      levels ((realCut h n clock).clips (D) (X).first) (v.chargedLink q a fit cut d h n low back clock) l =
      levels ((realCut h n clock).clips (D) (X).first) (fun i => (realCut h n clock).clips (D) ((X).edge i)) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [levels,levels,ih (by omega),v.edgeBoth q fit h a cut d back l hl]
      rfl
  simp only [signedArm,start,stop,Concurrent.Arm.out,Concurrent.Arm.map,Slices.entry,e _ (Nat.le_refl _)]
#print axioms paidSigned
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n a : Nat)
    (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "F1" => v.frontAll q a fit cut d (homeList h)
local notation "B1" => Concurrent.Arm.map (atSite 0) (v.rearAll q fit d (homeList h))
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (back : Bool)
local notation "X" => v.bothArms q fit h a cut d back
variable (clock : Nat)
local notation "D" => v.allGrade q (w:=w) low h n
theorem bandMask (m : Nat) (pos : 0< Family.radius h n) :
    (windowCut h n m clock).T (K:=K) (D) = (realCut h n (clock-m)).T (D) := by
  unfold CutAt.T
  apply congrArg (PaperCompact.Native.filter K)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [windowCut,realCut,Bool.or_eq_true,decide_eq_true_eq]
  erw [@decide_eq_true_eq (_ ∨ _) _, @decide_eq_true_eq (_ ∨ _) _]
  omega
#print axioms bandMask
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
def outerTerm := (CH).transfer (v.worldOp (v.throughFull q (X)))
def paidTerm (b : CutAt) := (CH).transfer (v.worldOp (v.throughFull q ((Y) b)))
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
include space size in
theorem bandDiag :
    v.outerTerm q fit low h n cut d p j j j = (p.channel j j).transfer (D0) := by
  rw [←v.directPage q low h n fit cut d space size j.val j.val,←v.globalLead _ _ _ _ _ _ _ _ (homeLimits h).1,
    aggregateSweep,siteAdd,siteMul,v.liftLive,outerTerm,bandMass,ite_eq_left rfl]
  rfl

include space size in
theorem bandStrict :
    Gap (fun i => (p.read i.2).1.val) Op.app 1 ((Xt)-diagBand p (D0) j t k) := by
  by_cases e : j=t ∧ t=k
  · obtain ⟨rfl,rfl⟩ := e
    rw [v.bandDiag q fit low h n cut d p j space size,diagBand,ite_eq_left rfl,ite_eq_left rfl,AddCommGroup.sub_self]
    exact fun _ _ _ _ _ => Op.zero_apply _ _
  have z : diagBand p (D0) j t k = 0 := by unfold diagBand;split <;>grind
  rw [z,show ∀ R : ProgramOp K S, R-0=R by intro;grind]
  by_cases u : j.val<k.val
  · exact p.widens j k _ u
  rw [outerTerm,v.bandEarly q fit h (A0) cut d _ _ _ (Nat.le_of_not_lt u)
    (fun r => e ⟨Fin.ext r.1,Fin.ext r.2⟩)]
  intro r x _ i _
  simp only [Portal.transfer,worldOp,throughFull,Op.mul_apply,Op.zero_apply]
#print axioms bandStrict
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
include ok space size
theorem bandPoint : BandFact p q low h n f b (Xt) (Yt) (diagBand p (D0) j t k) := by
  have r := v.bandFront q fit low h n (A0) cut d j.val t.val k.val
  constructor
  · exact v.bandStrict q fit low h n cut d p j t k space size
  · rw [outerTerm,←v.throughExternal]
    let score := fun i => v.offset low h n (Graph.Signed.index i)
    exact (CH).keeps score _ ((externalPort q).keeps score _ r.1.grade)
  · rw [outerTerm,←v.throughExternal]
    let score := fun i => occupancy (Stationary.leaves [] h) (Graph.Signed.index i)
    exact (CH).keeps score _ ((externalPort q).keeps score _ r.1.pages)
  · rw [outerTerm,←v.throughExternal]
    apply (CH).second q low h n f (F) ok
    apply (externalPort q).second q low h n (F) (v.slotNet q fit) (fun _ _ _ _ => rfl)
    exact Framed.second _ _ _ _ _ r.2
  · exact (CH).clip b v low h n _ _ (v.worldClip low h n b _ _ (v.throughCompared q b low h n
      (v.bandClip q fit low h n (A0) cut d j.val t.val k.val b)))

theorem bandEvidence :
    BandFact p q low h n f b (Xsum) (Ysum) (Dsum) := by
  rw [←diagonalBand p q low h n f (F) ok]
  exact bandTotal p q low h n f b _ _ _ (fun j t k =>
    v.bandPoint q fit low h n cut d p j t k space size f ok b)
#print axioms bandEvidence
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
def bandLayer (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
    (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) :
    Layer f q low h n :=
  let ev := v.bandEvidence q fit low h n cut d p space size f ok
  let ev0 := ev (windowCut h n (ell-1) 0)
  let sup : Supplier (Native.action K (Space S)) (f.list q low h n) (Xsum) ell :=
    { label i := (p.read i.2).1.val
      count i := occupancy (Stationary.leaves [] h) (Graph.Signed.index i.1)
      labels i := (p.read i.2).1.isLt
      counts _ := by rw [Family.list,List.length_map];exact List.length_filter_le ..
      diagonal := f.switches q low h n _ 0 (fun _ _ _ _ _ _ => Nat.le_refl _)
      strict := ev0.strict
      page := ev0.pages
      second := ev0.second }
  { H := (Xsum)
    ell := ell
    sup := sup
    rise := jointRise sup ev0.grade
    F z := fullBand fun j t k => v.paidTerm q fit low h n cut d p j t k (windowCut h n (ell-1) z)
    links := fun z => (ev (windowCut h n (ell-1) z)).links }
#print axioms bandLayer
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
    (low : Nat → Bool) (h : Nat) {w g : Nat} (fit : w≤g)
    (hp : 0<v.b)
local notation "M" => Wiring.horizon v.m v.b low
local notation "P" => Wiring.extra v.m v.b low
variable (ell : Nat)

def bandNet : Family v (Fin ell × Aux w (M) (P)) where
  ops p := Phases.paired v.half v.hh g w fit (v.address w p)
  stable p := Phases.stable v.half v.hh g w fit (v.address w p)
  direct _ := v.defect
  bank _ := ⟨fun _ _ => id,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  library := Phases.paired v.half v.hh g w fit id
  common p i := ⟨v.address w p i,rfl⟩

local notation "Net" => v.bandNet low fit ell
def bandChain (hp : 0<v.b) (big : 2^(8*v.m)≤v.b)
    (wide : 2*v.b+64*v.m≤4*v.b) (top : h≤2^v.b) :
    (qs : List PhaseClock.Plan) → (n : Nat) →
    (∀ q ∈ qs, q ∈ Forest.plans v.m v.b low v.large hp) →
    Family.Chain (Net) low h qs n
  | [],_,_ => .done
  | q::qs,n,mem =>
    let e := mem q (List.mem_cons_self ..)
    let caps := v.planRoom q low h n hp e big wide top
    let label := BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)
    let bank := label.pair (BankSlice.forPlan w e)
    .more (v.bandLayer q fit low h n caps.1 caps.2.1 bank caps.2.2.1 caps.2.2.2 (Net) (fun _ _ _ _ => rfl))
      (bandChain hp big wide top qs (n+1) (fun r hr => mem r (List.mem_cons_of_mem _ hr)))
#print axioms bandChain
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperCutoff Wiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {s T b m : Nat} (large : Large s T b m)
    {a : K} (e : a+a=1) (low : Nat → Bool) (ell : Nat)
local notation "g0" => 2^s
local notation "w0" => 2^(b*T)
local notation "height0" => s-(2*b+64*m+b*T)
local notation "poolN" => Wiring.horizon m b low
local notation "poolP" => Wiring.extra m b low
local notation "v0" => template e low (g0) (w0) b (Nat.le_of_lt large.narrow) large.mp large.small
local notation "plans0" => Forest.plans m b low large.mp large.bp
def labelChain := (v0).bandChain low (height0) (Nat.le_of_lt large.narrow) ell large.bp
  (dimensions large).1 large.four (dimensions large).2.1 (plans0) 0 (fun _ u=>u)

theorem bandForest (inv : Division K) (x : Space (Fin ell × Aux (w0) (poolN) (poolP)) → K)
    (i : Space (Fin ell × Aux (w0) (poolN) (poolP))) :
    let v := (v0)
    let f := v.bandNet low (Nat.le_of_lt large.narrow) ell
    let y := Graph.Signed.index i.1
    ((labelChain large e low ell).run inv 1).app x i =
      (pageProduct ((Stationary.leaves [] (height0)).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) := by
  intro v f y
  have e0 : v.Encoded low := Forest.encoded e low m b
  exact (labelChain large e low ell).output inv e0 (dimensions large).2.2 large.bp
    (Forest.ceiling e low m) x i
#print axioms bandForest
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
open PaperSupport Graph.Signed.Stationary.Grid.Wire
variable {ell : Nat} (p : BankSlice S (Fin ell × T))
variable (q : Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (b : CutAt)
local notation "D0" => pageSum (f.list q low h n)
def labelInput (x : Space S → K) (i : Space S) (j : Fin ell) (z : Space T) :=
  x (z.1,p.set i.2 (j,z.2))

theorem readChannel (u : Fin ell → ProgramOp K T) (x : Space S → K) (i : Space S) (j : Fin ell) :
    (Threshold.sum (List.finRange ell) fun k => (p.channel j k).transfer (u k)).app x i =
      (u (p.read i.2).1).app (labelInput p x i j) (i.1,(p.read i.2).2) := by
  rw [readBand]
  refine Eq.trans ?_ (onceSum (p.read i.2).1 (fun k =>
    (u k).app (labelInput p x i j) (i.1,(p.read i.2).2)))
  apply Ghost.sameSum
  intro k _
  by_cases e : k=(p.read i.2).1
  · rw [ite_eq_left e]
    have r : (p.channel j k).feed i.2 x = labelInput p x i j := by
      funext y; simp only [Portal.feed,BankSlice.channel,ite_eq_left e.symm,labelInput]
    simp only [Portal.transfer,r];rfl
  rw [ite_eq_right e]
  have z : (p.channel j k).feed i.2 x = fun _ => 0 := by
    funext y
    simp only [Portal.feed,BankSlice.channel,ite_eq_right (Ne.symm e)]
  simp only [Portal.transfer,z,Op.app_zero]

theorem bandRead (u : Fin ell → Fin ell → Fin ell → ProgramOp K T) (x : Space S → K) (i : Space S) :
    (fullBand fun j t k => (p.channel j k).transfer (u j t k)).app x i =
    Threshold.sum (List.finRange ell) fun j =>
    Threshold.sum (List.finRange ell) fun t =>
      (u j t (p.read i.2).1).app (labelInput p x i j) (i.1,(p.read i.2).2) := by
  rw [fullBand,readBand]
  apply Ghost.sameSum
  intro j _
  rw [readBand]
  apply Ghost.sameSum
  intro t _
  exact readChannel p (u j t) x i j
#print axioms bandRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
variable (clock : Nat)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
local notation "G" => v.allGrade q (w:=w) low h n
local notation "SP" => v.bandPaid q fit low h n (A0) cut d
theorem bandMatch (pos : 0< Family.radius h n) (m : Nat) (i j k : Nat) :
    (SP) i j k (windowCut h n m clock) = (SP) i j k (realCut h n (clock-m)) := by
  have e : (windowCut h n m clock).clips (K:=K) (G) = (realCut h n (clock-m)).clips (G) := by
    funext y;rw [CutAt.clips,CutAt.clips,v.bandMask q low h n clock m pos]
  rw [bandPaid,bandPaid,e]

theorem bandApply (pos : 0< Family.radius h n) (x : Space S → K) (i : Space S) :
    ((v.bandLayer q fit low h n cut d p space size f ok).F clock).app x i =
    Threshold.sum (List.finRange ell) fun j =>
    Threshold.sum (List.finRange ell) fun t =>
      (v.worldOp (v.throughFull q
        ((SP) j.val t.val (p.read i.2).1.val (realCut h n (clock-(ell-1)))))).app
        (labelInput p x i j) (i.1,(p.read i.2).2) := by
  let u := fun j t k : Fin ell => v.worldOp (v.throughFull q
      ((SP) j.val t.val k.val (windowCut h n (ell-1) clock)))
  have e := bandRead p u x i
  refine Eq.trans e ?_
  simp only [u,v.bandMatch q fit low h n cut d clock pos]
#print axioms bandApply
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Graph.Signed Port
variable {K X : Type} [CommRing K] {ell m g k : Nat}
structure Tags (ell : Nat) (X : Type) where
  place : Fin ell → X → X
  read : X → Fin ell × X
  ok : ∀ j x, read (place j x) = (j,x)
namespace Tags
variable (p : Tags ell X)
def select (j : Fin ell) : Op K X where
  app f x := f (p.place j x)
  linear _ _ _ := rfl
def combine (u : Fin ell → FamilyT K X) : FamilyT K X :=
  fun l x => u (p.read x).1 l (p.read x).2

theorem take (u : Fin ell → FamilyT K X) (j : Fin ell) (l : Nat) :
    (p.select j).app (p.combine u l) = u j l := by
  funext x;simp only [select,combine,p.ok]
end Tags
variable {c : K} {D : View K X m} {W : Run K}
def matrix (B : Fin ell → Fin ell → Fin ell → Op K X)
    (a : Fin ell → Op K X) (i : Fin ell) :=
  Threshold.sum (List.finRange ell) fun j =>
  Threshold.sum (List.finRange ell) fun t => B j t i * a j
def values (B : Fin ell → Fin ell → Fin ell → Op K X)
    (u : Fin ell → FamilyT K X) (i : Fin ell) (l : Nat) (x : X) :=
  Threshold.sum (List.finRange ell) fun j =>
  Threshold.sum (List.finRange ell) fun t => (B j t i).app (u j l) x

theorem expose (p : Tags ell X) (B : Fin ell → Fin ell → Fin ell → Op K X)
    (h : acts c D g k ell W (matrix B)) (r : Frame K) (src : Nat → Nat)
    (u : Fin ell → FamilyT K X) (ok : ∀ j : Fin ell, holds D r (src j.val) (u j)) :
    let z := W src r.p
    Good g (2^k) z.rows r.p r.s ∧ ∀ i : Fin ell,
      holds D (move c r z.rows) (z.ptr i.val) (values B u i) := by
  have hr : labels D r src (p.combine u) p.select := by
    intro j
    simp only [p.take];exact ok j
  have a := h r _ _ _ hr
  refine ⟨a.1, fun i => ?_⟩
  have eq : values B u i = fun l => (matrix B p.select i).app (p.combine u l) := by
    have es (l : List (Fin ell)) (f : Fin ell → Op K X) (y : X → K) (z : X) :
        (Threshold.sum l f).app y z = Threshold.sum l (fun j => (f j).app y z) := by
      induction l with
      | nil => simp only [Threshold.sum,Op.zero_apply]
      | cons j js ih => rw [Threshold.sum,Threshold.sum,Op.add_apply,ih]
    funext l x
    simp only [values,matrix,es,Op.mul_apply,p.take]
  rw [eq];exact a.2 i
#print axioms expose
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
def tagLine (pos : 0<ell) : Ribbon.Tags ell (W) where
  place j x := (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,j.val+ell*x.2.2.2.2.2)
  read x := (⟨x.2.2.2.2.2%ell,Nat.mod_lt _ pos⟩,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2/ell)
  ok j x := by
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt j.isLt,Nat.zero_add]
local notation "SP" => v.bandPaid q fit low h n (A0) cut d
local notation "WT" => Space (Aux w (256*q.D) (delay q))
def bandEntrance (x : Space S → K) (i : Space S) (j : Fin ell) :=
  let r := v.worldRead (i.1,(p.read i.2).2)
  (v.plainColumns q (w:=w)).app ((labelInput p x i j ∘ v.worldWrite i.1.2.2.1) ∘ v.sourceCell q r.1.2.2.2)
def exitCell (i : Space S) := v.currentCell q (v.worldRead (i.1,(p.read i.2).2))
variable (clock : Nat)
def bandMatrix (j t k : Fin ell) := (SP) j.val t.val k.val (realCut h n (clock-(ell-1)))
theorem bandValues (pos : 0< Family.radius h n) (x : Space S → K) (i : Space S) :
    ((v.bandLayer q fit low h n cut d p space size f ok).F clock).app x i =
    Ribbon.values (v.bandMatrix q fit low h n cut d clock)
      (fun j _ => v.bandEntrance q p x i j) (p.read i.2).1 0 (v.exitCell q p i) := by
  rw [v.bandApply q fit low h n cut d p space size f ok clock pos]
  rfl
#print axioms bandValues
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
local notation "Front" => v.bandRun q a fit cut d bH j room useRow z s low false clock ell
local notation "Rear" => v.bandRun q a fit cut d bH j room useRow z s low true clock ell
local notation "Side" => Mid.program (w:=w) v q bH j low (Rad) (homeList bH) g0
local notation "Oper" => Mid.go v q d (homeList bH) fit
local notation "Paid" => v.paidEnd q a fit cut d bH j low
variable (size : 64*bH ≤ q.D)
local notation "Pair" => v.duet q a fit cut d bH j room useRow z s low clock ell
theorem paidPipe (u t' k : Nat) :
    Ribbon.pipe ((Oper) false) ((Oper) true) ((Paid) false clock) ((Paid) true clock) u t' k =
      v.bandPaid q fit low bH j a cut d u t' k (realCut bH j clock) := by
  simp only [Ribbon.pipe,Mid.go,paidEnd,v.paidSigned,bothArms,Bool.false_eq_true,ite_false,ite_true,bandPaid]
include lg wide hc size in
theorem duetPaid (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (Pair)
      (fun A k' => Threshold.sum (List.finRange ell) (fun j' => Threshold.sum (List.finRange ell)
        (fun t => v.bandPaid q fit low bH j a cut d j'.val t.val k'.val (realCut bH j clock) * A j'))) := by
  have r := v.duetActs q a fit cut d bH j room useRow z s low hc clock lg wide ell size hel
  simp only [paidPipe] at r
  exact r
#print axioms duetPaid
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
theorem chartKeys (s : Aux w (256*q.D) (delay q)) :
    (All).ok (currentKeys q s) := by
  rw [Codec.bank_ok]
  constructor
  · intro i hi
    rw [Twin.digits,Codec.bank_ok]
    constructor
    · intro j _;exact True.intro
    · intro j hj
      simp only [currentKeys,Active.expand,dite_eq_left hi,dite_eq_right (Nat.not_lt.mpr hj)]
      rfl
  · intro i hi
    funext j
    simp only [currentKeys,Active.expand,dite_eq_right (Nat.not_lt.mpr hi)]
    rfl
def bandAddress (i : Space S) :=
  let y := (p.read i.2).2
  ((RR).rank (shortRank q (nowTape q y))).val*(Codec.size (All)*(Len))+
    (((All).rank (currentKeys q y)).val*(Len)+Route.rank (AL) (G0) (Graph.Signed.index i.1))
theorem readExit (i : Space S) (l : Nat) (u : Port.Bank K) (r : Nat → (W) → K)
    (all : (View0).rep u r)
    (valid : (AL).ok (Graph.Signed.index i.1))
    (kept : (G0) (Graph.Signed.index i.1)=true)
    (bound : i.1.2.2.2 < 2^(2*g0)) :
    u l i.1.2.2.2 (v.bandAddress q low h n p rad i)=r l (v.exitCell q p i) :=
  all (shortRank q (nowTape q (p.read i.2).2)) _ (chartKeys q (p.read i.2).2)
    _ valid kept l _ bound
#print axioms readExit
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
def sameOuter (i z : Space S) :=
  (∀ t, i.1.2.2.1 t/2^v.bits=z.1.2.2.1 t/2^v.bits) ∧
  (p.read i.2).2.2.1 = (p.read z.2).2.2.1 ∧
  z.2 = p.set i.2 (p.read z.2)

theorem sameEntrance (x : Space S → K) (i z : Space S) (u : v.sameOuter q p i z) (j : Fin ell) :
    v.bandEntrance q p x i j = v.bandEntrance q p x z j := by
  obtain ⟨val,key,aux⟩ := u
  have xs : labelInput p x i j = labelInput p x z j := by
    funext y
    unfold labelInput
    rw [aux,p.last]
  have ss : v.sourceCell q (p.read i.2).2 = v.sourceCell q (p.read z.2).2 := by
    funext y
    simp only [sourceCell,storedTail,key]
  have high : v.worldWrite (S:=Aux w (256*q.D) (delay q)) i.1.2.2.1 =
      v.worldWrite z.1.2.2.1 := by
    funext y;simp only [worldWrite,val]
  simp only [bandEntrance,xs,worldRead,ss,high]

variable (clock : Nat)
theorem outerRead (pos : 0< Family.radius h n) (x : Nat → Space S → K)
    (origin : Nat → Space S) (l : Nat) (i : Space S)
    (same : v.sameOuter q p (origin l) i) :
    Ribbon.values (v.bandMatrix q fit low h n cut d clock)
      (fun j r => v.bandEntrance q p (x r) (origin r) j) (p.read i.2).1 l (v.exitCell q p i) =
    ((v.bandLayer q fit low h n cut d p space size f ok).F clock).app (x l) i := by
  rw [v.bandValues q fit low h n cut d p space size f ok clock pos]
  simp only [Ribbon.values,v.sameEntrance q p (x l) _ _ same]
#print axioms outerRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
theorem physicalBand (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
    (x : Nat → Space S → K) (origin : Nat → Space S)
    (r : Ribbon.Frame K) (src : Nat → Nat)
    (input : ∀ j : Fin ell, Ribbon.holds (Obs) r (src j.val)
      (fun l => v.bandEntrance q p (x l) (origin l) j)) :
    let out := (Pair) src r.p
    let last := Ribbon.move s.c r out.rows
    Port.Good g0 (2^(2*g0)) out.rows r.p r.s ∧
      (∀ k : Fin ell, out.ptr k.val ≤ last.p ∧ last.s (out.ptr k.val)=v.resident q (w:=w) h n low (R0)) ∧
      ∀ (l : Nat) (i : Space S), v.sameOuter q p (origin l) i →
        (AL).ok (Graph.Signed.index i.1) →
        v.retained low h n (R0) (Graph.Signed.index i.1)=true →
        i.1.2.2.2 < 2^(2*g0) →
        last.data (out.ptr (p.read i.2).1.val) l i.1.2.2.2 (v.bandAddress q low h n p (R0) i) =
          ((v.bandLayer q fit low h n cut d p space size f ok).F clock).app (x l) i := by
  intro out last
  have e := v.duetPaid q (A0) fit cut d h n room useRow z s low hc (C0) lg wide ell size hel
  have act := Ribbon.expose (v.tagLine q hel) (v.bandMatrix q fit low h n cut d clock)
    e r src (fun j l => v.bandEntrance q p (x l) (origin l) j) input
  refine ⟨act.1,fun k => ⟨(act.2 k).1,(act.2 k).2.1⟩,?_⟩
  intro l i same valid keep bound
  have pos := (cutoffSize h n lg wide).1
  exact (v.readExit q low h n p (R0) i l _ _ (act.2 (p.read i.2).1).2.2 valid keep bound).trans
    (v.outerRead q fit low h n cut d p space size f ok clock (by omega) x origin l i same)
#print axioms physicalBand
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
def bandSource (i : Space S) (j : Fin ell) (z : W) : Space S :=
  let y := v.worldWrite i.1.2.2.1 (v.sourceCell q (p.read i.2).2 z)
  (y.1,p.set i.2 (j,y.2))

theorem sourceRead (x : Space S → K) (i : Space S) (j : Fin ell) (z : W) :
    v.bandEntrance q p x i j z =
      if plainDeck q (fromRank q z.2.2.2.1) then x (v.bandSource q p i j z) else 0 := by
  rw [bandEntrance,v.readPlain]
  rfl

theorem sourceGrade (i : Space S) (j : Fin ell) (z : W) :
    v.worldGrade low h n (v.bandSource q p i j z) = v.allGrade q low h n z :=
  v.gradeWrite low h n i.1.2.2.1 (v.sourceCell q (p.read i.2).2 z)

theorem sourceKept (i : Space S) (j : Fin ell) (z : W) :
    (G0) (Graph.Signed.index (v.bandSource q p i j z).1)=v.liveCell q h low n rad z := by
  have eq := v.sourceGrade q low h n p i j z
  have eq0 : v.allGrade q low h n z =
      v.offset low h n (z.2.1,z.2.2.1,fun i => (z.1 i).val) := by
    change v.offset low h n _ = _
    unfold offset measure
    congr 3
  rw [eq0,worldGrade] at eq
  unfold liveCell retained
  rw [←v.absolute,←v.absolute,eq]
#print axioms sourceKept
end EntryClock.Instance

namespace EntryClock.Shared
open Graph.Signed PhaseClock
variable (q : Plan)
theorem positiveOrd : 0 < Y q := Nat.pow_pos (by decide)
def shortDigits : Codec (Fin (R q)) where
  size := Y q
  pos := positiveOrd q
  ok i := i.val<Y q
  read i := ⟨i%Y q,Nat.lt_of_lt_of_le (Nat.mod_lt _ (positiveOrd q)) (Nat.le_add_right ..)⟩
  rank i := ⟨i.val%Y q,Nat.mod_lt _ (positiveOrd q)⟩
  valid _ _ := Nat.mod_lt _ (positiveOrd q)
  read_rank i h := Fin.ext (by simp only [Nat.mod_eq_of_lt h])
  rank_read i h := by simp only [Nat.mod_eq_of_lt h]
local notation "C0" => Codec.bank (shortDigits q) (Fin.mk 0 (hasRank q)) q.B
def shortChart : Codec (Ranks q) where
  size := (C0).size
  pos := (C0).pos
  ok r := ∀ t,(r t).val<Y q
  read i x := (C0).read i x.val
  rank r := (C0).rank (fillRank q r)
  valid i hi t := ((Codec.bank_ok ..).mp ((C0).valid i hi)).1 t.val t.isLt
  read_rank r hr := by
    have hf : (C0).ok (fillRank q r) := by
      rw [Codec.bank_ok]
      constructor
      · intro i hi;rw [fillRank,dite_eq_left hi];exact hr _
      · intro i hi;rw [fillRank,dite_eq_right (Nat.not_lt.mpr hi)]
    funext i
    rw [(C0).read_rank _ hf,fillRank,dite_eq_left i.isLt]
  rank_read i h := by
    have e : fillRank q (fun x => (C0).read i x.val) = (C0).read i := by
      funext j;unfold fillRank;split
      · rfl
      · next a => exact (((Codec.bank_ok ..).mp ((C0).valid i h)).2 j (Nat.le_of_not_lt a)).symm
    rw [e,(C0).rank_read _ h]
theorem shortSize : (shortChart q).size=(Y q)^q.B := by
  change (C0).size=_
  rw [Codec.bank_size];rfl
theorem shortPlain (r : Ranks q) :
    plainDeck q (fromRank q r)=true ↔ (shortChart q).ok r := by
  have h : r=(fromRank q r).chosen := funext fun i => (isRank q _ r).mpr rfl i i.isLt
  rw [plainDeck,decide_eq_true_eq,←h]
  rfl
theorem shortValid (f : Nat → Fin 16) : (shortChart q).ok (shortRank q f) :=
  fun t => (ordinary q f t.val).isLt
#print axioms shortPlain
end EntryClock.Shared

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
def numbered (m : Nat) (j : Fin ell) (r : Ranks q) (t : Nat) :=
  j.val*((A).size*m)+((A).rank r).val*m+t
def enter (m : Nat) (j : Fin ell) (h : 0<m) : Row K :=
  ⟨0,((B).size*m),fun i =>
    let r := (B).read (i/m)
    [⟨0,numbered q m j r (i%m),if plainDeck q (fromRank q r) then 1 else 0,0⟩],
    Nat.mul_pos (B).pos h,Nat.one_dvd _⟩
def output (m ell : Nat) (ptr : Nat → Nat) (h : 0<m) (e : 0<ell) : Row K :=
  ⟨0,ell*((A).size*m),fun i =>
    let r := (A).read ((i%((A).size*m))/m)
    [⟨ptr (i/((A).size*m)),((B).rank r).val*m+i%m,1,0⟩],
    Nat.mul_pos e (Nat.mul_pos (A).pos h),Nat.one_dvd _⟩
theorem numLt (j : Fin ell) (r : Ranks q) {t : Nat} (ht : t<m) :
    numbered q m j r t<ell*(E) := by
  rw [numbered,Nat.add_assoc]
  exact Port.below j.isLt (Port.below ((A).rank r).isLt ht)
theorem splitIndex (x y : Nat) (hy : y<m) :
    (x*m+y)/m=x ∧ (x*m+y)%m=y := by
  rw [Nat.mul_comm x,Nat.add_comm]
  simp [Nat.add_mul_div_left _ _ (by omega : 0<m),Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy]
theorem numberedParts (j : Fin ell) (r : Ranks q) {t : Nat} (ht : t<m) :
    numbered q m j r t/(E) = j.val ∧ numbered q m j r t%(E)/m=((A).rank r).val ∧
      numbered q m j r t%m = t := by
  have u := splitIndex j.val _ (Port.below ((A).rank r).isLt ht)
  rw [numbered,Nat.add_assoc,u.1,u.2,(splitIndex _ _ ht).1]
  rw [←Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul,(splitIndex _ _ ht).2]
  trivial
#print axioms numberedParts
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
def outerNumber (j : Fin ell) (r : Ranks q) (u : AllKeys w) (c : Control) :=
  Ribbon.numbered q (M0) j r (((All).rank u).val*(Len)+Route.rank (AL) (G0) c)

def ordinaryInput {g0 : Nat} :=
  ∀ (j : Fin ell) (r : Ranks q), (shortChart q).ok r →
  ∀ (u : AllKeys w), (All).ok u →
  ∀ c, (AL).ok c → (G0) c=true →
  ∀ l row, row<2^(2*g0) →
    src l row (v.outerNumber q low h n rad j r u c) =
      x l (v.bandSource q p (origin l) j (LocalStep.cell c r u row))

theorem ordinaryRead (input : v.ordinaryInput q (g0:=g0) low h n p rad src x origin)
    (j : Fin ell) (r : Ranks q) (hr : (shortChart q).ok r)
    (u : AllKeys w) (hu : (All).ok u)
    (c : Control) (hc : (AL).ok c) (keep : (G0) c=true)
    (l row : Nat) (bound : row<2^(2*g0)) :
    src l row (Ribbon.numbered q (M0) j r (((All).rank u).val*(Len)+Route.rank (AL) (G0) c)) =
      v.bandEntrance q p (x l) (origin l) j (LocalStep.cell c r u row) := by
  erw [v.sourceRead,ite_eq_left ((shortPlain q r).mpr hr)]
  exact input j r hr u hu c hc keep l row bound

def ordinaryOutput {g0 : Nat} :=
  ∀ (l : Nat) (i : Space S), v.sameOuter q p (origin l) i →
    (AL).ok (Graph.Signed.index i.1) →
    (G0) (Graph.Signed.index i.1)=true →
    i.1.2.2.2 < 2^(2*g0) →
    src l i.1.2.2.2
      (v.outerNumber q low h n rad (p.read i.2).1 (shortRank q (nowTape q (p.read i.2).2))
        (currentKeys q (p.read i.2).2) (Graph.Signed.index i.1)) = x l i
theorem ordinaryKept (j : Fin ell) (r : Ranks q) (u : AllKeys w) (c : Control)
    (keep : (G0) c=true) (l row : Nat) :
    (G0) (Graph.Signed.index (v.bandSource q p (origin l) j (LocalStep.cell c r u row)).1)=true := by
  rw [sourceKept,v.liveOnCell,keep]
#print axioms ordinaryRead
#print axioms ordinaryKept
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
variable (c : K) (fr : Frame K) (h : 0<m) (e : 0<ell)
variable (j : Fin ell) (ptr : Nat → Nat)
local notation "In" => enter (K:=K) q m j h
local notation "Out" => output (K:=K) q m ell ptr h e
theorem enterLegal (g k : Nat) (sz : fr.s 0=ell*(E)) :
    Good g (2^k) [(In)] fr.p fr.s := by
  refine ⟨⟨.inl rfl,?_⟩,trivial⟩
  intro i _ u hu
  obtain rfl := List.mem_singleton.mp hu
  exact ⟨Nat.zero_le _,Nat.lt_of_lt_of_eq (numLt q j _ (Nat.mod_lt _ h)) sz.symm,Nat.pow_pos (by decide)⟩
theorem outputLegal (g k : Nat)
    (sz : ∀ i : Fin ell, ptr i.val≤fr.p ∧ fr.s (ptr i.val)=(V)) :
    Good g (2^k) [(Out)] fr.p fr.s := by
  refine ⟨⟨.inl rfl,?_⟩,trivial⟩
  intro i hi u hu
  obtain rfl := List.mem_singleton.mp hu
  have a := sz ⟨i/(E),(Nat.div_lt_iff_lt_mul (Nat.mul_pos (A).pos h)).mpr hi⟩
  exact ⟨a.1,Nat.lt_of_lt_of_eq (Port.below ((B).rank _).isLt (Nat.mod_lt _ h)) a.2.symm,
     Nat.pow_pos (by decide)⟩
theorem enterCell (l n : Nat) (r : Ranks q) {t : Nat} (ht : t<m) :
    (move c fr [(In)]).data (fr.p+1) l n (((B).rank r).val*m+t) =
      if plainDeck q (fromRank q r) then fr.data 0 l n (numbered q m j r t) else 0 := by
  have a := splitIndex ((B).rank r).val _ ht
  simp only [move,Port.newest,enter,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,a.1,a.2,(B).read_rank _ (rankReady q r)]
  split <;> simp only [zero_mul,one_mul]
theorem outputCell (l n : Nat) (r : Ranks q) (hr : (A).ok r) {t : Nat} (ht : t<m) :
    (move c fr [(Out)]).data (fr.p+1) l n (numbered q m j r t) =
      fr.data (ptr j.val) l n (((B).rank r).val*m+t) := by
  have a := numberedParts q j r ht
  simp only [move,Port.newest,output,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,a.1,a.2.1,a.2.2,(A).read_rank _ hr,one_mul]
#print axioms outputCell
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
variable (c : K) (fr : Frame K) (h : 0<m) (e : 0<ell) (g k : Nat)
def entries (n : Nat) (h : 0<m) (e : 0<ell) :=
  (List.range n).map (fun i => enter (K:=K) q m ⟨i%ell,Nat.mod_lt _ e⟩ h)
def starts (p : Nat) (i : Nat) := p+i+1
local notation "Rows" => fun i => entries (K:=K) q i h e
theorem entriesRead (n : Nat) (sz : fr.s 0=ell*(E)) (hn : n≤ell) :
    let r := move c fr ((Rows) n)
    Good g (2^k) ((Rows) n) fr.p fr.s ∧
    ∀ j : Fin ell, j.val<n →
      starts fr.p j.val ≤ r.p ∧ r.s (starts fr.p j.val)=(V) ∧
      ∀ l d (b : Ranks q) t, t<m →
        r.data (starts fr.p j.val) l d (((B).rank b).val*m+t) =
        if plainDeck q (fromRank q b) then fr.data 0 l d (numbered q m j b t) else 0 := by
  induction n with
  | zero => exact ⟨trivial,fun j hj => by omega⟩
  | succ n ih =>
    have old := ih (by omega)
    let y := move c fr ((Rows) n)
    let i : Fin ell := ⟨n,hn⟩
    have new : y.s 0=ell*(E) := (Port.Box.earlier _ _ _ (Nat.zero_le _)).trans sz
    have a := enterLegal q y h i g k new
    have eq : (Rows) (n+1) = (Rows) n ++ [enter q m i h] := by
      have z : (⟨n%ell,Nat.mod_lt _ e⟩ : Fin ell)=i := Fin.ext (Nat.mod_eq_of_lt hn)
      simp only [entries,List.range_succ,List.map_append,List.map_singleton,z]
    simp only [eq,compose]
    refine ⟨append_good old.1 a,?_⟩
    intro j hj
    by_cases lt : j.val<n
    · have b := old.2 j lt
      refine ⟨Nat.le_trans b.1 (Nat.le_add_right ..),(Port.Box.earlier _ _ _ b.1).trans b.2.1,?_⟩
      intro l d r t ht
      exact (congrFun (congrFun (congrFun (Port.old _ _ _ _ _ b.1) l) d) _).trans (b.2.2 l d r t ht)
    have ij : j=i := Fin.ext (by change j.val=n;omega)
    subst j
    have pos : starts fr.p i.val = y.p+1 := by simp [starts,y,move,entries,i]
    rw [pos]
    refine ⟨Nat.le_refl _,?_,?_⟩
    · simp only [y,move,finalSize,Port.put,ite_true,enter]
    intro l d r t ht
    rw [enterCell q c y h i l d r ht]
    have e0 : y.data 0=fr.data 0 := Port.old _ _ _ _ _ (Nat.zero_le _)
    rw [e0]
#print axioms entriesRead
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
variable {g k : Nat} (c : K) (h : 0<m) (e : 0<ell) (W : Run K)
local notation "En" => entries (K:=K) q ell h e
local notation "Core" => W (starts 0) (List.length (En))
local notation "Out" => output (K:=K) q m ell (Batch.ptr (Core)) h e
def base (m : Nat) (x : Port.Bank K) : Frame K := ⟨0,fun _ => m,fun _ => x⟩
local notation "Ext" => ell*(E)
def shell := (En)++((Core).rows++[(Out)])
local notation "Init" => move c (base (Ext) (fun _ _ _ => (0:K))) (En)
local notation "Last" => move c (Init) (Batch.rows (Core))
def legalShell (g k : Nat) :=
  Good g (2^k) (Core).rows (En).length (Init).s ∧
    ∀ i : Fin ell, (Core).ptr i.val≤(Last).p ∧ (Last).s ((Core).ptr i.val)=(V)
variable {X : Type} {D : View K X ((rankChart q).size*m)}
variable {F : (Fin ell → Op K X) → Fin ell → Op K X}
theorem legalOfActs (aw : acts c D g k ell W F) (st : stable D) (z : zeros D) :
    legalShell q c h e W g k := by
  let b := base (Ext) (fun _ _ _ => (0:K))
  have a := (entriesRead q c b h e g k ell rfl (Nat.le_refl _)).2
  have init : labels (ell:=ell) D (Init) (starts 0) (fun _ _ => 0) (fun _ => 0) := by
    intro i
    refine ⟨(a i i.isLt).1,(a i i.isLt).2.1,?_⟩
    have equal : (fun (_ : Nat) => (0:Op K X).app (fun _ => 0))=(fun (_:Nat) (_:X) => (0:K)) := by
      funext l y;rw [Op.zero_apply]
    rw [equal]
    apply st z
    intro l d j hj
    have rank : j/m<(B).size := (Nat.div_lt_iff_lt_mul h).mpr hj
    have b0 := (a i i.isLt).2.2 l d ((B).read (j/m)) (j%m) (Nat.mod_lt _ h)
    rw [(B).rank_read _ rank,Nat.div_add_mod'] at b0
    simp only [b,base,ite_self] at b0
    exact b0.symm
  have u := aw _ _ _ _ init
  unfold legalShell
  simp only [move,base,Nat.zero_add] at u ⊢
  exact ⟨u.1,fun i => ⟨(u.2 i).1,(u.2 i).2.1⟩⟩
#print axioms legalOfActs
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
variable {g k : Nat} (c : K) (h : 0<m) (e : 0<ell) (W : Run K)
local notation "En" => entries (K:=K) q ell h e
local notation "Core" => W (starts 0) (List.length (En))
local notation "Out" => output (K:=K) q m ell (Batch.ptr (Core)) h e
local notation "Ext" => ell*(E)
local notation "Init" => move c (base (Ext) (fun _ _ _ => (0:K))) (En)
local notation "Last" => move c (Init) (Batch.rows (Core))
variable (ok : legalShell q c h e W g k)
include ok in
def boxOfShell : Port.Box K k (Ext) g where
  rows := shell q h e W
  good := by
    have y := (entriesRead q c (base (Ext) (fun _ _ _ => 0)) h e g k ell rfl (Nat.le_refl _)).1
    have out := outputLegal q (Last) h e (Core).ptr g k ok.2
    simp only [move,base,Nat.zero_add] at y out
    apply append_good y
    rw [Nat.zero_add]
    exact append_good ok.1 out
  square := by
    simp only [shell,List.length_append,List.length_singleton,append_size,finalSize,
      Port.put,Nat.zero_add,Nat.add_assoc,ite_true,output]
variable (src : Port.Bank K)
local notation "Seed" => move c (base (Ext) src) (En)
local notation "End" => move c (Seed) (Batch.rows (Core))
include ok in
theorem boxRead (l n : Nat) (r : Ranks q) (hr : (A).ok r) {t : Nat} (ht : t<m) (j : Fin ell) :
    (boxOfShell q c h e W ok).eval c src l n (numbered q m j r t) =
      (End).data ((Core).ptr j.val) l n (((B).rank r).val*m+t) := by
  have u := outputCell q c (End) h e j (Core).ptr l n r hr ht
  simp only [move,base,Nat.zero_add,Nat.add_assoc] at u
  simp only [Port.Box.eval,boxOfShell,shell,List.length_append,List.length_singleton,
      run_append,Nat.zero_add,move,base]
  exact u
#print axioms boxRead
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
include hc lg wide size in
theorem duetValid (live : 0<(M0)) : Ribbon.legalShell q s.c live hel (Pair) g0 (2*g0) :=
  Ribbon.legalOfActs q s.c live hel (Pair)
    (v.duetPaid q (A0) fit cut d h n room useRow z s low hc (C0) lg wide ell size hel)
    (v.readStable q (w:=w) (g0:=g0) h n low (C0)) (v.zeroView q h n low (C0))
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
def ordinaryBox (hc : s.c=v.half) (lg : 484 ≤ 2^h) (wide : Series.density n ^ 7 ≤ 2^h)
    (hel : 0<ell) (size : 64*h ≤ q.D) : Port.Box K (2*g0) (Ext) g0 :=
  if live : 0<(M0) then Ribbon.boxOfShell q s.c live hel (Pair)
    (v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel live)
  else Port.Box.skip
#print axioms duetValid
#print axioms ordinaryBox
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port Port.Box
variable {K : Type} [CommRing K] (q : Plan) {m ell : Nat}
local notation "A" => shortChart q
local notation "B" => rankChart q
local notation "E" => Codec.size (A)*m
local notation "V" => Codec.size (B)*m
variable {g k : Nat} (c : K) (h : 0<m) (e : 0<ell) (W : Run K)
local notation "En" => entries (K:=K) q ell h e
local notation "Core" => W (starts 0) (List.length (En))
local notation "Out" => output (K:=K) q m ell (Batch.ptr (Core)) h e
local notation "Ext" => ell*(E)
local notation "Init" => move c (base (Ext) (fun _ _ _ => (0:K))) (En)
local notation "Last" => move c (Init) (Batch.rows (Core))
variable (ok : legalShell q c h e W g k)
variable (J : Nat) (rate : Nat → Nat)
theorem enterFees (n : Nat) :
    bill (scans 1) (entries (K:=K) q n h e) = n*(2*(V)) ∧
    bill (price J rate) (entries (K:=K) q n h e) = 0 := by
  induction n with
  | zero => exact ⟨(Nat.zero_mul _).symm,rfl⟩
  | succ n ih =>
    unfold entries at *
    rw [List.range_succ,List.map_append,List.map_singleton,append_fee,append_fee,ih.1,ih.2,Nat.succ_mul n]
    simp only [bill,enter,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
      Nat.one_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one]
    constructor <;>first|trivial|omega
local notation "Box0" => boxOfShell q c h e W ok
theorem shellFees {s b : Nat} (p : spends J rate W s b) :
    (Box0).fee=s+ell*(2*(V))+ell*(2*(E)) ∧ (Box0).cost J rate=b := by
  have x := enterFees (K:=K) q h e J rate ell
  unfold Port.Box.fee Port.Box.cost boxOfShell shell
  simp only [append_fee,x.1,x.2,(p _ _).1,(p _ _).2]
  simp only [bill,output,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
    Nat.one_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one]
  rw [Nat.mul_left_comm ell 2 (E)]
  refine ⟨?_,trivial⟩
  omega
#print axioms shellFees
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
theorem slackFull (V E N L ell Ff Fr ef er : Nat) (hl : 0<L) (bound : ell≤2*L) :
    actual V N L ell Ff ef + actual V N L ell Fr er + ell*(7*V) + ell*(2*V) + ell*(2*E) ≤
    allowance V N L ell Ff ef + allowance V N L ell Fr er + ell*(3*V+4*E) := by
  have f := credits V N L ell Ff ef hl
  have r := credits V N L ell Fr er hl
  have b := Nat.mul_le_mul_right V bound
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_left_comm ell 7,Nat.mul_left_comm ell 2 V,Nat.mul_left_comm ell 2,Nat.mul_add ell,
    Nat.mul_left_comm ell 3,Nat.mul_left_comm ell 4]
  omega
#print axioms slackFull
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
variable (J : Nat) (rate : Nat → Nat)
local notation "Sc" => v.labelScans q (A0) fit cut d h n room useRow z s low
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
theorem ordinaryBill :
    (Ord).fee ≤
      (Sc) false (C0) ell + (Sc) true (C0) ell + ell*(7*(Vol))+
        ell*(2*(Vol))+ell*(2*(Outside)) ∧
    (Ord).cost J rate = (Bill) := by
  unfold ordinaryBox
  split
  · next live' =>
    have p := v.duetPrice q (A0) fit cut d h n room useRow z s low J rate (C0) ell hel
    have a := Ribbon.shellFees q s.c live' hel (Pair) ((Legal) live') J rate p
    exact ⟨Nat.le_of_eq a.1,a.2⟩
  next no =>
    refine ⟨Nat.zero_le _,?_⟩
    have e0 : (Vol)=0 := by rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero]
    rw [e0]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    rfl
#print axioms ordinaryBill
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
variable (live : 0 < Codec.size (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)) *
  Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) (v.retained low h n rad))
    (hel : 0<ell) (c : K)
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
local notation "Init" => Ribbon.move c (Ribbon.base (Ext) src) (Ribbon.entries q ell live hel)
theorem entryRead (input : v.ordinaryInput q (g0:=g0) low h n p rad src x origin) :
    ∀ j : Fin ell, Ribbon.holds (View0) (Init) (Ribbon.starts 0 j.val)
      (fun l => v.bandEntrance q p (x l) (origin l) j) := by
  intro j
  have a := (Ribbon.entriesRead q c (Ribbon.base (Ext) src) live hel g0 (2*g0) ell rfl
    (Nat.le_refl _)).2 j j.isLt
  refine ⟨a.1,a.2.1,?_⟩
  intro r u hu w hw keep l row bound
  have t := Port.below ((All).rank u).isLt (Route.below (AL) hw keep)
  refine (a.2.2 l row r _ t).trans ?_
  change _ = v.bandEntrance q p (x l) (origin l) j (LocalStep.cell w r u row)
  rw [v.sourceRead]
  change (if plainDeck q (fromRank q r) then _ else _) =
    (if plainDeck q (fromRank q r) then _ else _)
  split
  · next good => exact input j r ((shortPlain q r).mp good) u hu w hw keep l row bound
  · rfl
#print axioms entryRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
theorem ordinaryRun (input : v.ordinaryInput q (g0:=g0) low h n p (R0) src x origin) :
    v.ordinaryOutput q (g0:=g0) low h n p (R0) ((Ord).eval s.c src)
      (fun l => ((Layer).F clock).app (x l)) origin := by
  intro l i same valid keep bound
  let y := (p.read i.2).2
  have ht := Port.below ((All).rank (currentKeys q y)).isLt (Route.below (AL) valid keep)
  have live' : 0<(M0) := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  have init := v.entryRead q low h n p (R0) src x origin live' hel s.c input
  have run := (v.physicalBand q fit low h n cut d p space size f ok room useRow z s clock hc lg wide hel x origin
      _ (Ribbon.starts 0) init).2.2 l i same valid keep bound
  have endrow := Ribbon.boxRead q s.c live' hel (Pair) ((Legal) live') src l i.1.2.2.2 _
    (shortValid q (nowTape q y)) ht (p.read i.2).1
  unfold ordinaryBox
  erw [dite_eq_left live']
  refine endrow.trans ?_
  simp only [Ribbon.move,Ribbon.base,Nat.zero_add] at run ⊢
  exact run
#print axioms ordinaryRun
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
variable (J : Nat) (rate : Nat → Nat)
local notation "Sc" => v.labelScans q (A0) fit cut d h n room useRow z s low
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
local notation "Allowance" => v.labelAllowance q (A0) fit cut d h n room useRow z s low
theorem ordinaryEnvelope (hl : 0<Shared.count q) (bd : ell≤2*Shared.count q) :
    (Ord).fee ≤ (Allowance) false (C0) ell + (Allowance) true (C0) ell + ell*(3*(Vol)+4*(Outside)) ∧
    (Ord).cost J rate = (Bill) := by
  have a := v.ordinaryBill q fit low h n cut d size room useRow z s clock hc lg wide hel J rate
  refine ⟨Nat.le_trans a.1 ?_,a.2⟩
  rw [labelIdentity,labelIdentity]
  exact Ribbon.slackFull (Vol) (Outside) (N0) (Shared.count q) ell _ _ _ _ hl bd
#print axioms ordinaryRun
#print axioms ordinaryEnvelope
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
theorem exitSource (z i : Space S) (same : v.sameOuter q p z i) :
    v.bandSource q p z (p.read i.2).1 (v.exitCell q p i) = i := by
  obtain ⟨hi,rest,pair⟩ := same
  let y := v.worldRead (i.1,(p.read i.2).2)
  have t : v.sourceCell q (p.read z.2).2 (v.exitCell q p i) = y := by
    refine Eq.trans ?_ (v.sourceBack q y)
    simp only [sourceCell,y,exitCell,storedTail,worldRead,rest]
  have back : v.worldWrite z.1.2.2.1 y = (i.1,(p.read i.2).2) := by
    refine Eq.trans ?_ (v.worldReadBack (i.1,(p.read i.2).2))
    simp only [worldWrite,y,hi]
  simp only [bandSource,t,back]
  exact Prod.ext rfl pair.symm

theorem ordinaryBack (input : v.ordinaryInput q (g0:=g0) low h n p rad src x origin) :
    v.ordinaryOutput q (g0:=g0) low h n p rad src x origin := by
  intro l i same valid kept bound
  have a := input (p.read i.2).1 _ (shortValid q (nowTape q (p.read i.2).2))
    _ (chartKeys q (p.read i.2).2) _ valid kept l _ bound
  exact a.trans (congrArg (x l) (v.exitSource q p _ i same))
#print axioms ordinaryBack
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open Shared OccupiedCube.Price EntryClock.Contact.Phase
attribute [local instance] dec
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    (d : Capped q.D (4*q.b+1)) (h : Nat)
    (low : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (hh : h ≤ 2^q.b)

def scanExponent (q : Plan) := 148+690*q.b
def scanRate (q : Plan) := 2^scanExponent q
def cubePrice (h : Nat) := 4*(constant 22875*vol (2^h)+1)

include hh in
theorem cubeRate : Capped (cubePrice h) (139+42*q.b) := by
  have c := Stamp.columnRate q h hh
  apply Nat.le_trans _ c
  unfold Stamp.colRate cubePrice
  omega

include low space d in
theorem linkCap (t : Fin (Shared.ticks q)) (f : v.Incidence → Bool) :
    Capped (tails q * ((v.linksAt q a t).filter f).length) (617*q.b+11) := by
  have e : (v.linksAt q a t).length≤((v.clock q a).edges (v.z q) t).length := by
    unfold linksAt rawLinks clock
    apply Nat.le_trans (List.length_filter_le ..)
    rw [← (v.tags q a).literal q v.L (v.ρ q) (v.z q) t t.isLt,List.length_map]
    exact Nat.le_refl _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le ..) e))
  exact ((trailerCap q d).mul (v.maxLinks q a low space d t (Nat.le_of_lt t.isLt))).widen (by omega)

include hh in
theorem effortCap {n t m r : Nat} (sm : Capped n (617*q.b+11)) (tag : t ≤ 136)
    (copies : m ≤ 138) (over : r≤9) :
    Capped (r+effort (2^h) t (m*n)) (147+690*q.b) := by
  have c : Capped m 8 := Nat.le_trans copies (by decide)
  have z : Capped (r+(6*t+3)) 10 := by unfold Capped;omega
  have g := ((c.mul sm).mul (cubeRate q h hh)).add z
  unfold cubePrice at g
  rw [effort,←Nat.add_assoc,Nat.add_comm r,Nat.add_assoc]
  have := q.pos
  exact g.widen (by omega)

include hh in
theorem movingRate {n : Nat} (sm : Capped n (645*q.b+11)) (big : 4≤q.b) :
    Capped (2*(n*cubePrice h+1+7)) (147+690*q.b) := by
  have g := (show Capped 2 1 by decide).mul ((sm.mul (cubeRate q h hh)).add (show Capped (1+7) 3 by decide))
  rw [Nat.add_assoc]
  exact g.widen (by omega)

include d in
theorem lastCap (stop back : Bool) :
    Capped (if stop then tails q*(if back then 1 else C q) else 1) (645*q.b+11) := by
  split
  · split
    · rw [Nat.mul_one];exact (trailerCap q d).widen (by omega)
    · exact ((trailerCap q d).mul (Capped.self (128*q.b))).widen (by omega)
  exact Capped.one.widen (Nat.zero_le _)

#print axioms effortCap
#print axioms movingRate
#print axioms linkCap
#print axioms lastCap
end EntryClock.Instance

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind PaperCompact.Cross PaperCompact.LocalSum
open OccupiedCube.Substitute OccupiedCube.Price EntryClock.Instance
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (v : Deck K Y H m R w k) (s : Scalars K)

theorem dropDensity {x a b d : Nat} (pos : 0<C) (rad : 484*2^k ≤ C*b^2)
    (h : x*C^3*d^6 ≤ a*(484*2^k)^3) : x*d^6 ≤ a*b^6 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n:=3))
  calc
    _ = x*C^3*d^6 := by ac_rfl
    _ ≤ _ := h
    _ ≤ a*(C*b^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rad 3)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul];ac_rfl

local notation "AL" => Codec.all H m R w
theorem lateSlice (h : ∀ q : Path, q.length=v.height → v.Interval q C)
    (B d : Nat) (pos : 0<C) (wide : C^7 ≤ 2^v.height) (rad : 484*2^v.height ≤ C*B^2)
    (hb : 2 ≤ B) (hd : B ≤ d) :
    Route.size (AL) (v.homes.zone [] d)*d^6 ≤ (AL).size*B^6 ∧
    Port.bill (Port.scans 1) (v.charge s d)*d^6 ≤
      (v.labels.length*cubePrice v.height+1+7)*(AL).size*B^6 := by
  have r := Nat.le_trans (Series.fit pos wide rad) (Nat.pow_le_pow_left hd 3)
  have y := v.moment (Cell.all_ok H m R w) (v.laws h).1 (v.laws h).2
  have b := v.homes.moving.included _ _ y (Nat.le_trans hb hd) r
      (f:=v.homes.moving.tail [] d) (fun _ g => g)
  have c := v.economy h s 1 d (Nat.le_trans hb hd) r
  rw [Homes.ranks,List.length_finRange,Moving.budget] at b
  rw [Nat.one_mul,Moving.budget,←Nat.mul_assoc _ (full H m R w).size] at c
  refine ⟨dropDensity pos rad ?_,dropDensity pos rad ?_⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<600 by decide)) b
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<150 by decide)) c
#print axioms lateSlice
end Graph.Signed.Stationary.Grid.Wire.Deck

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact EntryClock.Contact.Phase
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open PaperCompact.Cross PaperCompact.LocalSum
set_option synthInstance.maxSize 512
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (q : Plan) (h B d : Nat)
def unitsIn (B d : Nat) := if d=0 then 1 else B^6
def unitsOut (d : Nat) := if d=0 then 1 else d^6
def halfRate (q : Plan) := 2^(147+690*q.b)
theorem twiceHalf : halfRate q+halfRate q=scanRate q := by
  unfold halfRate scanRate scanExponent
  rw [show 148+690*q.b = 147+690*q.b+1 by omega,Nat.pow_succ,Nat.mul_two]
structure Geometry (q : Plan) (h C B d : Nat) : Prop where
  high : h≤2^q.b
  big : 4≤q.b
  tall : 0<h
  positive : 0<C
  wide : C^7 ≤ 2^h
  enough : 484*2^h ≤ C*B^2
  two : 2≤B
  range : d=0 ∨ B≤d

variable (s : Scalars K) (u v : Wire.Deck K Y H m R w k)
local notation "AL" => Codec.all H m R w
local notation "U" => Route.size (AL) (v.homes.zone [] d)


theorem sliceCost (geo : Geometry q h C B d) (hu : u.height=h) (hv : v.height=h)
    (same : v.labels.length=u.labels.length)
    (small : Capped u.labels.length (645*q.b+11))
    (ok : ∀ x : PaperCompact.Cross.Path, x.length=h → v.Interval x C) :
    (U)*unitsOut d ≤ (AL).size*unitsIn B d ∧
    Port.bill (Port.scans 1) ((if d=0 then u.allPlus else v).charge s (launchRadius h d))*unitsOut d ≤
      halfRate q*((AL).size*unitsIn B d) := by
  have amount : 2*(u.labels.length*cubePrice h+1+7) ≤ halfRate q :=
    movingRate q h geo.high small geo.big
  rcases geo.range with e|e
  · subst d
    simp only [unitsOut,unitsIn,launchRadius,ite_true,Nat.mul_one]
    constructor
    · unfold Route.size indices
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
    have x := (u.fullInvoice s (by rw [hu];exact geo.tall) 1 (fun _ => 0)).2
    rw [hu,Nat.one_mul] at x
    refine Nat.le_trans x (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ amount))
    rw [←Nat.mul_assoc,Nat.mul_comm _ 2];rfl
  have late : d≠0 := by have := geo.two;omega
  simp only [unitsOut,unitsIn,launchRadius,ite_eq_right late]
  have z := v.lateSlice s (C:=C) (by rw [hv];exact ok) B d geo.positive
    (by rw [hv];exact geo.wide) (by rw [hv];exact geo.enough) geo.two e
  rw [hv,same,Nat.mul_assoc] at z
  refine ⟨z.1,Nat.le_trans z.2 (Nat.mul_le_mul_right _ ?_)⟩
  omega
#print axioms sliceCost
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad

variable (lo : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (en : v.Encoded low) (B : Nat)
    (geo : Geometry q bH (Wire.Series.density j) B rad)
local notation "Out" => unitsOut rad
local notation "In" => unitsIn B rad
local notation "Slice" => (Codec.size (AL)*(In))
local notation "FrontVolume" => Codec.size (All)*(Slice)

include lo space en geo in
theorem tickSlice :
    (N)*(Out) ≤ (Slice) ∧
    Port.bill (Port.scans 1) ((A0).charge s (R0))*(Out) ≤ halfRate q*(Slice) := by
  have mv : Capped (DD).labels.length (645*q.b+11) := by
    change Capped (v.movingList q a t).length _
    rw [v.moveCount]
    exact (v.linkCap q a d lo space t _).widen (by omega)
  have e := sliceCost q bH B rad s (DD) (GD) geo rfl
    (v.gradedHeight q a fit cut d t bH (2*g0) low j)
    (by cases j <;> rfl) mv (v.ratedEntry q a fit cut d t bH (2*g0) low j en)
  rw [v.gradedZone] at e
  exact e

theorem bundleCost {x X u a y z d : Nat}
    (hz : z*d≤X) (hy : y*d≤u*X) (cap : a≤u) (m : Nat)
    (h : x ≤ m*y + a*(m*z)) : x*d ≤ (u+u)*(m*X) := by
  refine Nat.le_trans (Nat.mul_le_mul_right d h) ?_
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc a,Nat.mul_assoc m z,Nat.add_mul u u,Nat.mul_left_comm u m]
  exact Nat.add_le_add (Nat.mul_le_mul_left m hy)
    (by rw [Nat.mul_left_comm m u];exact Nat.mul_le_mul cap (Nat.mul_le_mul_left m hz))

include lo space en geo in
theorem tickEnvelope :
    (FT).fee*(Out) ≤ scanRate q*(FrontVolume) ∧
    (BT).fee*(Out) ≤ scanRate q*(FrontVolume) := by
  have inv := v.tickSlice q a fit cut d t bH j s low rad lo space en B geo
  rw [←twiceHalf]
  constructor
  · have b := v.linkCap q a d lo space t (fun e => calls e.weight)
    exact bundleCost inv.1 inv.2 (effortCap q bH geo.high b (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (All).size (v.tickPrice q a fit cut d t bH j room useRow z s low rad 1 (fun _ => 0)).1
  · have b := v.tickBackPrice q d t bH j room useRow z s low rad 1 (fun _ => 0)
    have u := (trailerCap q d).widen (show 517*q.b+11 ≤ 617*q.b+11 by omega)
    exact bundleCost inv.1 (y:=0) (by rw [Nat.zero_mul];exact Nat.zero_le _)
      (effortCap q bH geo.high u (by decide : 16≤136) (by decide : 18≤138) (by decide : 8≤9))
      (All).size (by rw [Nat.mul_zero,Nat.zero_add];exact b.1)
#print axioms tickSlice
#print axioms tickEnvelope
end EntryClock.Instance

namespace EntryClock.Instance
open Graph.Signed PhaseClock
theorem sumScale {α : Type} (xs : List α) (d R : Nat) (f : α → Nat)
    (h : ∀ x, f x*d≤R) :
    (xs.map f).sum*d≤xs.length*R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)
theorem aboveScale {f d u R x : Nat} (a : f≤u*x) (b : x*d≤R) :
    f*d≤u*R := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
  rw [Nat.mul_assoc];exact Nat.mul_le_mul_left u b

theorem stretch {a u x d : Nat} (b : a*d≤u*x) (m : Nat) : m*a*d≤u*(m*x) := by
  rw [Nat.mul_assoc,Nat.mul_left_comm u]
  exact Nat.mul_le_mul_left _ b
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad

variable (lo : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (en : v.Encoded low) (B : Nat)
    (geo : Geometry q bH (Wire.Series.density j) B rad)
local notation "Out" => unitsOut rad
local notation "In" => unitsIn B rad
local notation "Slice" => (Codec.size (AL)*(In))
local notation "FrontVolume" => Codec.size (All)*(Slice)

variable (back : Bool)
local notation "FullV" => Codec.size (rankChart q)*(FrontVolume)
local notation "RV" => Codec.size (rankChart q)*(V0)

include en geo space lo fit cut d s in
theorem retainedScale :
    (RV)*(Out) ≤ (FullV) := by
  let t0 : Fin (Shared.ticks q) := ⟨0,by have := q.size;have := q.pos;unfold Shared.ticks;omega⟩
  have inv := (v.tickSlice q a fit cut d t0 bH j s low rad lo space en B geo).1
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ inv)

include en geo space lo in
theorem trackMax :
    v.trackFee q a fit cut d bH j room useRow z s low rad back*(Out) ≤
      Shared.count q * (scanRate q*(FullV)) := by
  have inv := v.retainedScale q a fit cut d bH j s low rad lo space en B geo
  unfold trackFee
  dsimp only
  rw [Nat.add_mul,Shared.count,Nat.add_mul,Nat.add_comm (Shared.ticks q*_) _]
  refine Nat.add_le_add ?_ ?_
  · refine Nat.le_trans (sumScale _ _ (scanRate q*(FullV)) _ ?_) ?_
    · intro p
      have y := Stamp.swiftFee (w:=w) (g0:=g0) v q bH j low rad s p d back 1 (fun _ => 0)
      exact aboveScale (Nat.le_trans y.1 (Nat.mul_le_mul_right _ (Stamp.fastBound q d bH back geo.high))) inv
    rw [List.length_finRange];exact Nat.le_refl _
  · refine Nat.le_trans (sumScale _ _ (scanRate q*(FullV)) _ ?_) ?_
    · intro p
      have y := v.tickEnvelope q a fit cut d p bH j room useRow z s low rad lo space en B geo
      split
      · exact stretch y.2 _
      · exact stretch y.1 _
    rw [List.length_finRange];exact Nat.le_refl _
#print axioms retainedScale
#print axioms trackMax
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
local notation "GDeck" => v.edgeGraded q a cut d back stop h k low j
local notation "VDeck" => v.edgeSelected q a cut d back stop h k low j rad
local notation "R0" => launchRadius h rad
local notation "End" => v.endSum q (w:=w) a cut d back stop h
variable (src : Port.Bank K)
variable (hb : 0<h) (hd : rad=0 ∨ 2≤rad)
local notation "N" => Route.size (AL) (U)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "AF" => fun l => v.admitted q h low j rad (f l)
local notation "TV" => v.edgeSelected q a cut d back stop h (2*g0) low j rad
local notation "EndBody" => v.endBody q (g0:=g0) a cut d back stop h low j rad s
local notation "EndBox" => v.endBox q (g0:=g0) (w:=w) a cut d back stop h low j rad s

variable (en : v.Encoded low) (B : Nat) (geo : Geometry q h (Series.density j) B rad)
local notation "Full" => Codec.size (rankChart q) * (Codec.size (All)*(Codec.size (AL)*unitsIn B rad))
include en geo in
theorem endLimit :
    (EndBox).fee*unitsOut rad ≤ halfRate q*(Full) := by
  let u := v.endDeck q a cut d back stop h (2*g0)
  let y := v.edgeGraded q a cut d back stop h (2*g0) low j
  have small : Capped u.labels.length (645*q.b+11) := by
    change Capped (T).length _
    rw [v.endLabels]
    exact lastCap q d stop back
  have z := sliceCost q h B rad s u y geo rfl (by cases j <;> rfl)
    (by cases j <;> rfl) small (v.endRated q a cut d back stop h (2*g0) low j en)
  rw [(v.endPrice (w:=w) (g0:=g0) q a cut d back stop h low j rad s 1 (fun _ => 0)).1,
    Nat.mul_assoc,Nat.mul_assoc]
  rw [Nat.mul_left_comm (halfRate q),Nat.mul_left_comm (halfRate q)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z.2)
#print axioms endLimit
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Ribbon

theorem scaled {V N L ell F e u T : Nat}
    (hv : 2*(V*u) ≤ T) (hf : F*u ≤ L*T) (he : e*u ≤ T) :
    2*(allowance V N L ell F e*u) ≤
      L*T+4*(N*(2*(L*T))+L*((2+3*N)*T))+2*((N+1)*(2*T))+ell*(3*T) := by
  have s (a b : Nat) : 2*(a*b*u) = a*(2*(b*u)) := by ac_rfl
  have r (a b : Nat) : 2*((a+b)*u) = 2*(a*u)+2*(b*u) := by rw [Nat.add_mul,Nat.mul_add]
  unfold allowance
  rw [r,r,r,s,s,r,s,s,s,s,s,s,s]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left L hv)
      (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hf))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)))))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 he))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))

theorem numeric (L N ell : Nat) (pos : 0<ell) (bound : N+1 ≤ 2*ell) :
    L+4*(N*(2*L)+L*(2+3*N))+2*((N+1)*2)+ell*3 ≤ 2*((32*L+11)*ell) := by
  have e := Nat.mul_le_mul_left L bound
  rw [Nat.mul_add L,Nat.mul_one,Nat.mul_left_comm L 2] at e
  have a := Nat.le_mul_of_pos_right L pos
  rw [Nat.mul_left_comm N 2,Nat.mul_comm N L,Nat.mul_add L,Nat.mul_left_comm L 3,Nat.add_mul (32*L),
    Nat.mul_assoc 32]
  omega

theorem armBound {V N L ell F e u T : Nat}
    (hv : 2*(V*u) ≤ T) (hf : F*u ≤ L*T) (he : e*u ≤ T)
    (pos : 0<ell) (bound : N+1 ≤ 2*ell) :
    allowance V N L ell F e*u ≤ (32*L+11)*ell*T := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  refine Nat.le_trans (scaled (N:=N) (ell:=ell) hv hf he) ?_
  have b := Nat.mul_le_mul_right T (numeric L N ell pos bound)
  simp only [Nat.add_mul,Nat.mul_assoc] at b ⊢
  exact b

#print axioms armBound
end EntryClock.Instance.Ribbon
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad

variable (lo : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (en : v.Encoded low) (B : Nat)

variable (clock ell : Nat) (back : Bool)
local notation "Rad" => usedRadius bH j clock
variable (geo : Geometry q bH (Wire.Series.density j) B (usedRadius bH j clock))
local notation "L0" => Shared.count q
local notation "Scale" => unitsOut (Rad)
local notation "N0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*unitsIn B (Rad)))
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "Allowance" => v.labelAllowance q a fit cut d bH j room useRow z s low

include en lo space geo in
theorem bandScale (hel : 0<ell) (len : Shared.count q ≤ ell) :
    (Allowance) back clock ell*(Scale) ≤ (32*(L0)+11)*ell*(scanRate q*(N0)) := by
  have r := v.retainedScale q a fit cut d bH j s low (Rad) lo space en B geo
  have h := v.trackMax q a fit cut d bH j room useRow z s low (Rad) lo space en B geo back
  have e (c : Bool) := v.endLimit (w:=w) (g0:=g0) q a cut d back c bH low j (Rad) s en B geo
  refine Ribbon.armBound ?_ h ?_ hel ?_
  · exact Nat.mul_le_mul (show 2 ≤ scanRate q from Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ scanExponent q by unfold scanExponent;omega)) r
  · rw [Nat.add_mul,←twiceHalf,Nat.add_mul]
    exact Nat.add_le_add (e false) (e true)
  · unfold Ribbon.depth;omega
#print axioms bandScale
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock PaperCompact PaperCompact.Cross PaperCutoff Graph.Signed.Stationary.Grid.Wire
variable (q : Plan) (h j t : Nat) (lg : 484≤2^h) (wide : Series.density j ^ 7 ≤ 2^h)
   (high : h≤2^q.b) (big : 4≤q.b)
include lg wide high big in
theorem geometryAt :
    Geometry q h (Series.density j) (Family.radius h j) (usedRadius h j t) := by
  have r := cutoffSize h j lg wide
  have tall : 0<h := by
    cases h with
    | zero => simp at lg
    | succ h => omega
  refine ⟨high,big,tall,Series.positive j,wide,r.2.2,r.1,?_⟩
  unfold usedRadius;split <;>omega
#print axioms geometryAt
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock
theorem jointInvoice {f a b X E Y V U d L ell : Nat}
    (fee : f≤a+b+ell*(3*X+4*E)) (ex : E≤X)
    (a0 : a*d≤(32*L+11)*ell*(U*Y)) (b0 : b*d≤(32*L+11)*ell*(U*Y))
    (xe : X*d≤Y) (one : 1≤U) (ratio : ell*Y≤2*V) :
    f*d≤256*(L+1)*U*V := by
  have xu : X*d ≤ U*Y := Nat.le_trans xe (Nat.le_mul_of_pos_left _ one)
  have eu : E*d ≤ U*Y := Nat.le_trans (Nat.mul_le_mul_right d ex) xu
  have x := Nat.add_le_add (Nat.mul_le_mul_left 3 xu) (Nat.mul_le_mul_left 4 eu)
  have r := Nat.mul_le_mul_left ell x
  rw [←Nat.add_mul 3 4] at r
  have core : f*d ≤ ((32*L+11)+(32*L+11)+7)*ell*(U*Y) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ fee) ?_
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc ell,Nat.add_mul (3*X),Nat.mul_assoc 3,Nat.mul_assoc 4]
    rw [Nat.add_mul _ 7,Nat.add_mul _ (7*ell),Nat.add_mul (32*L+11),Nat.add_mul _ ((32*L+11)*ell)]
    rw [Nat.mul_comm 7 ell,Nat.mul_assoc ell 7]
    exact Nat.add_le_add (Nat.add_le_add a0 b0) r
  rw [Nat.mul_assoc,Nat.mul_left_comm ell,Nat.mul_comm U] at core
  apply Nat.le_trans core
  calc
    _ ≤ ((32*L+11)+(32*L+11)+7)*(2*V*U) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ratio)
    _ = (((32*L+11)+(32*L+11)+7)*2)*U*V := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

open Shared
theorem levelsBound (q : Plan) (d : Capped q.D (4*q.b+1)) (large : 4≤q.b) :
    Capped (Shared.count q+1) (7*q.b) := by
  have e : q.B ≤ 256*q.D+1 := by
    unfold Plan.B;have := Nat.div_le_self (256*q.D-1) (64*q.b);omega
  have r := (Capped.clock d).add Capped.one
  refine Nat.le_trans ?_ ((r.add r).widen (by omega))
  unfold Shared.count Shared.ticks;omega

theorem jointCap (q : Plan) (d : Capped q.D (4*q.b+1)) (large : 4≤q.b) :
    Capped (256*(Shared.count q+1)*scanRate q) (160+697*q.b) := by
  exact (((show Capped 256 8 by decide).mul (levelsBound q d large)).mul
    (Capped.self (scanExponent q))).widen (by unfold scanExponent;omega)
#print axioms jointInvoice
#print axioms jointCap
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Graph.Signed
theorem stretchBound (y δ n : Nat) :
    (y+δ)^n*y ≤ y^n*y + n*δ*(y+δ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z := Nat.mul_le_mul_right (y+δ) ih
    have u := Nat.mul_le_mul_left δ (Nat.pow_le_pow_left (Nat.le_add_right y δ) (n+1))
    rw [Nat.mul_right_comm _ y, Nat.add_mul, Nat.mul_add (y^n*y), Nat.mul_assoc (n*δ),
      ← Nat.pow_succ, ← Nat.pow_succ, Nat.mul_comm (y^(n+1)) δ] at z
    rw [Nat.succ_mul n,Nat.add_mul, Nat.add_comm (n*δ*_), ←Nat.add_assoc]
    exact Nat.le_trans z (Nat.add_le_add_right (Nat.add_le_add_left u _) _)

theorem doubleStretch (y δ n : Nat) (pos : 0<y) (e : 2*(n*δ)≤y) :
    (y+δ)^n ≤ 2*y^n := by
  have eq := stretchBound y δ n
  have s := Nat.mul_le_mul_right ((y+δ)^n) e
  rw [Nat.mul_assoc,Nat.mul_comm y] at s
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc];omega

variable (q : Plan) (d : Capped q.D (4*q.b+1))
theorem noGain : (shortChart q).size ≤ (rankChart q).size := by
  rw [shortSize,rankVolume]
  exact Nat.pow_le_pow_left (Nat.le_add_right ..) _

include d in
theorem rankRatio (large : 4≤q.b) :
    (rankChart q).size ≤ 2*(shortChart q).size := by
  rw [shortSize,rankVolume]
  refine doubleStretch _ _ _ (positiveOrd q) ?_
  have h : Capped q.B (4*q.b+11) := by
    have e : q.B ≤ 256*q.D+1 := by unfold Plan.B;have := Nat.div_le_self (256*q.D-1) (64*q.b);omega
    exact Nat.le_trans e (((Capped.clock d).add Capped.one).widen (by omega))
  exact ((show Capped 2 1 by decide).mul (h.mul (Capped.self (244*q.b)))).widen
    (show 1+(4*q.b+11+244*q.b)≤256*q.b by omega)
#print axioms rankRatio
end EntryClock.Shared
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
variable (J : Nat) (rate : Nat → Nat)
local notation "Sc" => v.labelScans q (A0) fit cut d h n room useRow z s low
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
local notation "Allowance" => v.labelAllowance q (A0) fit cut d h n room useRow z s low

variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))


theorem shortFactor {E R S A D ell : Nat} (s0 : R ≤ 2*E) :
    ell*(R*(S*(A*D))) ≤ 2*(ell*(E*(S*A))*D) := by
  refine Nat.le_trans (Nat.mul_le_mul_left ell (Nat.mul_le_mul_right (S*(A*D)) s0)) (Nat.le_of_eq ?_)
  ac_rfl

include lo space en high big len bd in
theorem physicalScans :
    (Ord).fee*(Den) ≤ 2^(160+697*q.b)*((Ref)*(Num)) := by
  have geo := geometryAt q h n (C0) lg wide high big
  have sc (back : Bool) := v.bandScale q (A0) fit cut d h n room useRow z s low lo space en
    (Cutoff) (C0) ell back geo hel len
  have inv := v.retainedScale q (A0) fit cut d h n s low (R0) lo space en (Cutoff) geo
  have hl : 0<Shared.count q := by
    have := q.size;have := q.pos;unfold Shared.count Shared.ticks;omega
  have bill := (v.ordinaryEnvelope q fit low h n cut d size room useRow z s clock hc lg wide hel 1
    (fun _ => 0) hl bd).1
  have ratio : ell*(Y0) ≤ 2*((Ref)*(Num)) := shortFactor (rankRatio q d big)
  have small : (Outside) ≤ (Vol) := Nat.mul_le_mul_right _ (noGain q)
  exact Nat.le_trans (jointInvoice bill small (sc false) (sc true) inv (Nat.two_pow_pos _) ratio)
    (Nat.mul_le_mul_right _ (jointCap q d big))
#print axioms physicalScans
end EntryClock.Instance

namespace EntryClock.Instance
theorem cappedChildren {l N X T d W Y : Nat} (J r : Nat)
    (n : N ≤ 2*l) (vol : X*d ≤ Y) (ratio : l*Y≤2*W) :
    (4*(N*(T*272*(J*X*r)))+4*(N*(T*32*(J*X*r))))*d ≤
      16*T*304*(J*W*r) := by
  have y : N*(X*d) ≤ 2*(2*W) := by
    refine Nat.le_trans (Nat.mul_le_mul n vol) ?_
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ ratio
  rw [←Nat.mul_add,←Nat.mul_add,←Nat.add_mul,←Nat.mul_add T]
  change 4*(N*(T*304*(J*X*r)))*d ≤ _
  calc
    _ = 4*(T*304*(J*r))*(N*(X*d)) := by ac_rfl
    _ ≤ 4*(T*304*(J*r))*(2*(2*W)) := Nat.mul_le_mul_left _ y
    _ = _ := by rw [show 16=4*(2*2) by decide];ac_rfl

open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
variable (J : Nat) (rate : Nat → Nat)
local notation "Sc" => v.labelScans q (A0) fit cut d h n room useRow z s low
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
local notation "Allowance" => v.labelAllowance q (A0) fit cut d h n room useRow z s low

variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))

include lo en high big len bd space in
theorem physicalChildren :
    (Ord).cost J rate*(Den) ≤ 16*Shared.ticks q*304*(J*((Ref)*(Num))*rate w) := by
  have geo := geometryAt q h n (C0) lg wide high big
  have inv := v.retainedScale q (A0) fit cut d h n s low (R0) lo space en (Cutoff) geo
  have hl : 0<Shared.count q := by
    have := q.size;have := q.pos;unfold Shared.count Shared.ticks;omega
  rw [(v.ordinaryEnvelope q fit low h n cut d size room useRow z s clock hc lg wide hel J rate hl bd).2]
  have ratio : ell*(Y0) ≤ 2*((Ref)*(Num)) := shortFactor (rankRatio q d big)
  exact cappedChildren J _ (by unfold Ribbon.depth;omega) inv ratio
#print axioms physicalChildren
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
open PaperSupport Graph.Signed.Stationary.Grid.Wire
variable {ell : Nat} (p : BankSlice S (Fin ell × T))
variable (q : Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (b : CutAt)
local notation "D0" => pageSum (f.list q low h n)
def numberedLabel (i : Space S) := (p.read i.2).1.val
def pinBandSum (H : ProgramOp K S) :=
  Threshold.sum (List.finRange ell) fun j => Family.cut (numberedLabel p) j.val H
local notation "L" => numberedLabel p
theorem samePin (H : ProgramOp K S) (strict : Gap (L) Op.app 1 (H-(D0)))
    (x : Space S → K) (i : Space S) :
    H.app ((pin K (L) ((L) i)).app x) i = (D0).app x i := by
  let y := (pin K (L) ((L) i)).app x
  have w : High (L) ((L) i) y := by
    intro t ht
    simp only [y,pin,Native.read,decide_eq_true_eq,ite_eq_right (Nat.ne_of_lt ht)]
  have a := strict _ y w i (Nat.lt_succ_self _)
  rw [Op.sub_apply] at a
  have e : H.app y i = (D0).app y i := by grind (ematch := 0)
  rw [e]
  exact Portal.sameSlice q low h n f f (fun _ _ _ _ => rfl) y x i.2 i.2
    (fun z => by simp only [y,pin,Native.read,numberedLabel,decide_true,ite_true]) i.1

theorem pinExact (H : ProgramOp K S) (strict : Gap (L) Op.app 1 (H-(D0))) :
    pinBandSum p H = (D0) := by
  apply Op.point
  intro x i
  rw [pinBandSum,readBand]
  refine Eq.trans ?_ (onceSum (p.read i.2).1 (fun _ => (D0).app x i))
  apply Ghost.sameSum
  intro j _
  by_cases e : j=(p.read i.2).1
  · rw [ite_eq_left e,e,Family.cut,Op.mul_apply]
    simp only [pin,Native.read,numberedLabel,decide_true,ite_true,Op.mul_apply]
    exact samePin p q low h n f H strict x i
  rw [ite_eq_right e,Family.cut,Op.mul_apply]
  simp only [Op.mul_apply,pin,Native.read,numberedLabel]
  split
  · next y => exact False.elim (e (Fin.ext (_root_.of_decide_eq_true y).symm))
  · rfl
#print axioms pinExact
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
local notation "R" => v.bandLayer q fit low h n cut d p space size f ok
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
local notation "G" => v.allGrade q (w:=w) low h n
theorem freeBand (e : b.free=true) :
    v.bandPaid q fit low h n (A0) cut d j.val t.val k.val b = (X) := by
  have m : b.T (K:=K) (G)=1 := by
    apply Op.point;intros;simp only [CutAt.T,e,Bool.true_or,Native.read,Op.one_apply,ite_true]
  have r : b.clips (K:=K) (G) = id := by
    funext y;rw [CutAt.clips,m,one_mul,mul_one];rfl
  have u (z : Concurrent.Arm (Op K (W))) : z.map id=z := rfl
  rw [bandPaid,r,u,u,bandMass]

theorem zeroIsFull (pos : 0<radius h n) :
    (R).F 0 = (R).H := by
  let z := windowCut h n (ell-1) 0
  have ez : z.free=true := _root_.decide_eq_true (show 0<2*radius h n+(ell-1) by omega)
  change fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k z)=(Xsum)
  apply congrArg fullBand
  funext i l u
  rw [paidTerm,outerTerm,v.freeBand q fit low h n cut d i l u z ez]

theorem pageAtZero (pos : 0<radius h n) :
    pinBandSum p ((R).F 0) = (Dsum) := by
  rw [v.zeroIsFull q fit low h n cut d p space size f ok pos]
  exact pinExact p q low h n f _ (R).sup.strict
#print axioms pageAtZero
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCutoff
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {A B : Port.Box K k m g} {a b : Op K X}
variable (st : stable D) (wt : weightedRead D)
def weigh (u : K) (C : Port.Box K k m g) : Port.Box K k m g :=
  mix [(⟨fun _ => u,id,fun _ h => h⟩,C)]
include st wt in
theorem weight (u : K) (h : embeds c D A a) :
    embeds c D (weigh u A) (Op.scalar u*a) := by
  intro x y v
  simp only [Op.mul_apply]
  apply st (wt u (h _ _ v))
  intro l r i hi
  rw [weigh,mix_eval _ _ _ _ _ _ hi,weighted,weighted,add_zero];rfl

theorem pass : embeds c D (skip : Port.Box K k m g) (1:Op K X) := by
  intro x y v
  rw [show (fun h => (1:Op K X).app (x h))=x by funext h z;rw [Op.one_apply]]
  exact v

include st wt in
theorem negative (h : embeds c D A a) : embeds c D (weigh (-1) A) (-a) := by
  have e : Op.scalar (-1) * a = -a := by
    apply Op.point;intros;simp only [Op.mul_apply,Op.neg_apply,Op.scalar_apply,Ring.neg_mul,one_mul]
  rw [←e];exact weight st wt _ h

structure LoopRow (K : Type) where
  rows : List (Port.Row K)
  b : Nat
  p : Nat
  y : Nat

variable (inv : Division K) (pos : 0<m)
def advance (A B : Port.Box K k m g) (r j u : Nat) (z : LoopRow K) : LoopRow K :=
  let C := weigh (inv.inv j) B
  let E := weigh (inv.inv (r-(j+1))) A
  let v := u+z.rows.length
  let bs := C.place v z.b
  let ib := C.dest v z.b
  let ps := augment (skip : Port.Box K k m g) false pos (v+bs.length) z.p ib
  let ip := (v+bs.length)+ps.length
  let ys := augment E false pos ip ip z.y
  ⟨z.rows++(bs++(ps++ys)),ib,ip,ip+ys.length⟩

def march (A B : Port.Box K k m g) (r u seed : Nat) : Nat → LoopRow K
  | 0 => ⟨[],seed,seed,seed⟩
  | j+1 => advance inv pos A B r j u (march A B r u seed j)
#print axioms negative
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCutoff
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {A B : Port.Box K k m g} {a b : Op K X}
variable (st : stable D) (wt : weightedRead D)
variable (inv : Division K) (pos : 0<m)
variable (asound : embeds c D A a) (bsound : embeds c D B b)
include st wt asound bsound
theorem marching (r : Nat) (init : Frame K) (seed : Nat) (x : FamilyT K X) (j : Nat)
    (start : holds D init seed x) :
    let z := march inv pos A B r init.p seed j
    let out := move c init z.rows
    let s := loop (Native.liftDivision inv) a b 1 r j
    Good g (2^k) z.rows init.p init.s ∧
    holds D out z.b (fun l => s.b.app (x l)) ∧
    holds D out z.p (fun l => s.p.app (x l)) ∧
    holds D out z.y (fun l => s.y.app (x l)) := by
  induction j with
  | zero =>
    have e : (fun l => (1:Op K X).app (x l)) = x := by funext l y;rw [Op.one_apply]
    simp only [march,loop,e]
    exact ⟨trivial,start,start,start⟩
  | succ j ih =>
    let z := march inv pos A B r init.p seed j
    let C := weigh (inv.inv j) B
    let E := weigh (inv.inv (r-(j+1))) A
    let u := move c init z.rows
    let bs := C.place u.p z.b
    let ib := C.dest u.p z.b
    let t := move c u bs
    let ps := augment (skip : Port.Box K k m g) false pos t.p z.p ib
    let y := move c t ps
    let ys := augment E false pos y.p y.p z.y
    have eb := weight st wt (inv.inv j) bsound
    have ea := weight st wt (inv.inv (r-(j+1))) asound
    have ab := point c D C u _ st eb ih.2.1
    have pa := oldH c D u ih.2.2.1 bs
    have okp := augmentGood D (skip : Port.Box K k m g) false t pos pa ab.2
    have ap := augmentRead c D (skip : Port.Box K k m g) false t pos 1 pass pa ab.2
    have ya := oldH c D t (oldH c D u ih.2.2.2 bs) ps
    have oky := augmentGood D E false y pos ap ya
    have ay := augmentRead c D E false y pos _ ea ap ya
    have good : Good g (2^k) (z.rows++(bs++(ps++ys))) init.p init.s :=
      append_good ih.1 (append_good ab.1 (append_good okp oky))
    have e : move c init (z.rows++(bs++(ps++ys))) = move c y ys := by
      rw [compose,compose,compose]
    refine ⟨good,?_⟩
    change holds D (move c init (z.rows++(bs++(ps++ys)))) ib _ ∧
      holds D (move c init (z.rows++(bs++(ps++ys)))) y.p _ ∧
      holds D (move c init (z.rows++(bs++(ps++ys)))) (y.p+ys.length) _
    rw [e]
    have e1 (u v : FamilyT K X) : step false 1 u v = fun l z => u l z+v l z := by
      funext l z;simp only [step,Op.one_apply,Bool.false_eq_true,ite_false]
    rw [e1] at ap ay
    refine ⟨oldH c D y (oldH c D t ab.2 ps) ys,oldH c D y ap ys,ay⟩
#print axioms marching
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCutoff
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {A B : Port.Box K k m g} {a b : Op K X}
variable (st : stable D) (wt : weightedRead D)
variable (inv : Division K) (pos : 0<m)
variable (asound : embeds c D A a) (bsound : embeds c D B b)
variable (r : Nat)
local notation "M" => march inv pos A B r 0 0 r
theorem marchEnd : (M).y=(M).rows.length := by
  cases r with
  | zero => rfl
  | succ j => simp only [march.eq_2,advance,List.length_append,Nat.zero_add,Nat.add_assoc]
variable (empty : zeros D)
def startAt (m : Nat) (x : Port.Bank K) : Frame K := ⟨0,fun _ => m,fun _ => x⟩
include st wt asound bsound
theorem wholeTriangle (x : FamilyT K X) (y : Port.Bank K) (h : D.rep y x) :
    Good g (2^k) (M).rows 0 (fun _ => m) ∧
    finalSize (M).rows 0 (fun _ => m) (M).rows.length=m ∧
    D.rep (Port.run (Window.arithmetic c) (M).rows 0 (fun _ => y) (M).rows.length)
      (fun l => (applyTriangle (Native.liftDivision inv) a b 1 r).app (x l)) := by
  have q := marching st wt inv pos asound bsound r (startAt m y) 0 x r ⟨Nat.le_refl _,rfl,h⟩
  refine ⟨q.1,?_⟩
  rw [←marchEnd]
  exact q.2.2.2.2

def triangleBox (st : stable D) (wt : weightedRead D)
    (asound : embeds c D A a) (bsound : embeds c D B b) (empty : zeros D) :
    Port.Box K k m g :=
  let e := wholeTriangle st wt inv pos asound bsound r _ _ empty
  ⟨(M).rows,e.1,e.2.1⟩
include empty in
theorem triangleCalls :
    embeds c D (triangleBox inv pos r st wt asound bsound empty)
      (applyTriangle (Native.liftDivision inv) a b 1 r) :=
  fun x y h => (wholeTriangle st wt inv pos asound bsound r x y h).2.2
#print axioms triangleCalls
end EntryClock.Instance.Ribbon

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring EntryClock.Instance Graph
variable {K : Type} [CommRing K] {m k g ell : Nat}
variable (b : Box K k m g) (label : Nat → Nat)
def selectAt (i : Nat) : Feed K m :=
  ⟨fun t => if label t=i then 1 else 0,id,fun _ h => h⟩
def preLabel (i : Nat) : Box K k m g := mix [(selectAt label i,skip)]
theorem preLabelEval (j : Nat) (c : K) (x : Bank K) (h d t : Nat) (ht : t<m) :
    (preLabel (m:=m) (k:=k) (g:=g) label j).eval c x h d t =
    if label t=j then x h d t else 0 := by
  rw [preLabel,mix_eval _ _ _ _ _ _ ht,weighted,weighted,add_zero]
  change (if label t=j then (1:K) else 0)*x h d t=_
  split <;> simp only [one_mul,zero_mul]

def pinCalls (ell : Nat) :=
  mix ((List.finRange ell).map fun j => (selectAt label j.val,(preLabel label j.val).serial b))

theorem pinCallsEval (i : Fin ell) (c : K) (x : Bank K) (h d t : Nat)
    (ht : t<m) (eq : label t=i.val) :
    (b.pinCalls label ell).eval c x h d t = b.eval c ((preLabel (m:=m) (k:=k) (g:=g) label i.val).eval c x) h d t := by
  let f := fun j : Fin ell => b.eval c ((preLabel (m:=m) (k:=k) (g:=g) label j.val).eval c x) h d t
  rw [pinCalls,mix_eval _ _ _ _ _ _ ht]
  refine Eq.trans ?_ (onceSum i f)
  induction List.finRange ell with
  | nil => rw [List.map_nil,weighted,Threshold.sum]
  | cons j js ih =>
    rw [List.map_cons,weighted,Threshold.sum,ih]
    apply congrArg (fun a => a+_)
    change (if label t=j.val then (1:K) else 0)*((preLabel label j.val).serial b).eval c x h d t=_
    rw [serial_eval _ _ _ _ _ _ _ ht,eq]
    by_cases e : j=i
    · rw [e,ite_eq_left rfl,one_mul,ite_eq_left rfl]
    rw [ite_eq_right e,ite_eq_right (show i.val≠j.val from fun a => e (Fin.ext a.symm)),zero_mul]
#print axioms pinCallsEval
end Port.Box

namespace Port.Box
open Lean.Grind EntryClock.Instance
variable {K : Type} [CommRing K] {m k g : Nat}
variable (b : Box K k m g) (label : Nat → Nat) (ell : Nat) (hm : 0<m)
variable (J : Nat) (rate : Nat → Nat)
include hm in
theorem pinsBill : (b.pinCalls label ell).fee = ell*(2*m+b.fee)+m*(1+ell) ∧
    (b.pinCalls label ell).cost J rate = ell*b.cost J rate := by
  rw [pinCalls,mix_fee _ hm,mix_cost _ _ _ hm,List.length_map]
  have len : (List.finRange ell).length=ell := List.length_finRange
  generalize List.finRange ell = xs at *
  have a (i : Fin ell) : (preLabel (g:=g) (k:=k) (m:=m) (K:=K) label i).fee = 2*m := by
    rw [preLabel,mix_fee _ hm,expense,expense]
    simp only [fee,skip,bill,List.length_cons,List.length_nil];omega
  have f (i : Fin ell) : (preLabel (g:=g) (k:=k) (m:=m) (K:=K) label i).cost J rate = 0 := by
    rw [preLabel,mix_cost _ _ _ hm];rfl
  have r (ts : List (Fin ell)) :
      expense (ts.map (fun i => (selectAt label i.val,(preLabel label i.val).serial b))) = ts.length*(2*m+b.fee) ∧
      (ts.map (fun i => ((preLabel label i.val).serial b).cost J rate)).sum = ts.length*b.cost J rate := by
    induction ts with
    | nil => simp only [List.map_nil,expense,List.length_nil,Nat.zero_mul,List.sum_nil,and_self]
    | cons i is ih =>
      simp only [List.map_cons,expense,List.sum_cons,List.length_cons,ih.1,ih.2]
      simp only [serial_fee,serial_cost,a,f,
        Nat.zero_add,Nat.succ_mul];omega
  simp only [List.map_map,Function.comp_def,(r xs).1,(r xs).2,len,and_self]
#print axioms pinsBill
end Port.Box

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (inv : Division K) (pos : 0<m) (A B : Port.Box K k m g) (r J : Nat) (rate : Nat → Nat)
omit [CommRing K] in
include pos in
theorem weighBill (t : K) :
    (weigh t A).fee=A.fee+2*m ∧ (weigh t A).cost J rate=A.cost J rate := by
  rw [weigh,mix_fee _ pos,mix_cost _ _ _ pos,expense,expense]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact ⟨congrArg (A.fee+·) (Nat.mul_comm m 2),trivial⟩

theorem marchBill (u seed j : Nat) :
    let rows := (march inv pos A B r u seed j).rows
    bill (scans 1) rows = j*(A.fee+B.fee+10*m) ∧
    bill (price J rate) rows = j*(A.cost J rate+B.cost J rate) := by
  induction j with
  | zero => simp only [march,bill,Nat.zero_mul,and_self]
  | succ j ih =>
    let C := weigh (inv.inv j) B
    let E := weigh (inv.inv (r-(j+1))) A
    let I := Port.Box.skip (K:=K) (k:=k) (m:=m) (g:=g)
    have ci : I.fee=0 := by simp only [I,Port.Box.fee,Port.Box.skip,bill]
    have co : I.cost J rate=0 := by simp only [I,Port.Box.cost,Port.Box.skip,bill]
    have cb := weighBill pos B J rate (inv.inv j)
    have ca := weighBill pos A J rate (inv.inv (r-(j+1)))
    have ai := augmentCost I false pos J rate
    have ae := augmentCost E false pos J rate
    dsimp only at ih
    simp only [march.eq_2,advance,append_fee,ih.1,ih.2,place_fee,place_cost,Nat.succ_mul]
    rw [(ai _ _ _).1,(ae _ _ _).1,(ai _ _ _).2,(ae _ _ _).2,ci,co,cb.1,cb.2]
    unfold E
    rw [ca.1,ca.2]
    omega
#print axioms marchBill
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact
variable {K : Type} [CommRing K] {k m g : Nat}
variable (inv : Division K) (pos : 0<m) (H : Port.Box K k m g) (label : Nat→Nat)
    (ell J : Nat) (rate : Nat → Nat)
local notation "A" => weigh (-1) H
local notation "B" => Port.Box.pinCalls H label ell
local notation "R" => 2*(ell-1)
theorem triangleBudget (rev : Bool) :
    let rows := (if rev then march inv pos (B) (A) (R) 0 0 (R)
        else march inv pos (A) (B) (R) 0 0 (R)).rows
    bill (scans 1) rows = (R)*((ell+1)*H.fee+(3*ell+13)*m) ∧
    bill (price J rate) rows = (R)*((ell+1)*H.cost J rate) := by
  have a := weighBill pos H J rate (-1)
  have b := pinsBill H label ell pos J rate
  have op : (A).fee + (B).fee + 10*m = (ell+1)*H.fee+(3*ell+13)*m := by
    rw [a.1,b.1,Nat.mul_add, Nat.mul_add m,Nat.mul_left_comm ell 2 m,
      Nat.mul_comm m ell, Nat.add_mul, Nat.add_mul,Nat.mul_assoc]
    omega
  have pr : (A).cost J rate + (B).cost J rate = (ell+1)*H.cost J rate := by
    rw [a.2,b.2,Nat.succ_mul,Nat.add_comm]
  cases rev
  · rw [←op,←pr]
    exact marchBill inv pos (A) (B) (R) J rate 0 0 (R)
  · rw [←op,←pr,Nat.add_comm (A).fee,Nat.add_comm ((A).cost J rate)]
    exact marchBill inv pos (B) (A) (R) J rate 0 0 (R)
#print axioms triangleBudget
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
variable (i : Space S) (r : Ranks q) (u : AllKeys w)
theorem sourceRank (hr : (shortChart q).ok r) : shortRank q (nowTape q (layout (digitTape q (fromRank q r)) u (storedTail q (p.read i.2).2 r)))=r := by
  have e : (fromRank q r).chosen = r := funext fun t => ((isRank q _ r).mpr rfl t t.isLt).symm
  refine Eq.trans ?_ ((deckTape q _ ((shortPlain q _).mpr hr)).trans e)
  apply (tapeRank ..).mpr
  intro t ht
  by_cases h0 : t<256*q.D
  · simp only [nowTape,dite_eq_left h0,layout,Active.restrict]
  have b : t-256*q.D<delay q := by unfold delay;unfold pitch at ht;omega
  simp only [nowTape,dite_eq_right h0,dite_eq_left b,layout,storedTail,
    Nat.add_sub_of_le (Nat.le_of_not_lt h0)]

theorem sourceKeys (hu : (All).ok u) : currentKeys q (layout (digitTape q (fromRank q r)) u (storedTail q (p.read i.2).2 r)) = u := by
  rw [Codec.bank_ok] at hu
  funext t
  by_cases ht : t<Shared.ticks q
  · have e := hu.1 t ht
    rw [Twin.digits,Codec.bank_ok] at e
    funext j
    simp only [currentKeys,Active.expand,layout,Active.restrict,dite_eq_left ht]
    split
    · rfl
    · next hj => exact (e.2 j (Nat.le_of_not_lt hj)).symm
  · simp only [currentKeys,Active.expand,dite_eq_right ht]
    exact (hu.2 t (Nat.le_of_not_lt ht)).symm

theorem sourceOuter (z : W) : v.sameOuter q p i (v.bandSource q p i j z) := by
  constructor
  · intro t
    exact (Port.div_at _ (z.1 t).isLt).symm
  simp only [bandSource,p.update]
  exact ⟨rfl,trivial⟩
#print axioms sourceOuter
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
theorem exactNibble (hp : 0<v.b) : 4*Raw.width v.bits=v.bits := by
  have e : ∃ x, v.bits=4*x := by
    rw [bits,Wiring.width,U,show 2*v.b=2+(2*v.b-2) by omega,Nat.pow_add,Nat.mul_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := e
  rw [Raw.width,hx]
  omega
theorem exactCell (hp : 0<v.b) (c : Control) (hc : (AL).ok c) (i : Nat) : c.2.2 i < 2^v.bits := by
  have e := (Codec.bank_ok ..).mp hc.2.2
  by_cases hi : i<2^h
  · have a : c.2.2 i<2^(4*Raw.width v.bits) := e.1 i hi
    rw [v.exactNibble hp] at a;exact a
  rw [e.2 _ (Nat.le_of_not_lt hi)];exact Nat.pow_pos (by decide)

theorem replaceInput (hp : 0<v.b) (i : Space S) (zero : ∀ t, i.1.2.2.1 t<2^v.bits)
    (c : Control) (hc : (AL).ok c) (r : Ranks q) (u : AllKeys w) (row : Nat) :
    Graph.Signed.index (v.bandSource q p i j (LocalStep.cell c r u row)).1=c := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext t
  change i.1.2.2.1 t/2^v.bits*2^v.bits+(Packet.low v.bits (c.2.2 t)).val = c.2.2 t
  simp only [Nat.div_eq_of_lt (zero t),Nat.zero_mul,Nat.zero_add,Packet.low,Nat.mod_eq_of_lt (v.exactCell q h hp c hc t)]
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
theorem ordinarySame (hp : 0<v.b)
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (output : v.ordinaryOutput q (g0:=g0) low h n p rad src x origin) :
    v.ordinaryInput q (g0:=g0) low h n p rad src x origin := by
  intro j r hr u hu c hc kept l row bound
  let z := LocalStep.cell (b:=v.bits) c r u row
  let y := v.bandSource q p (origin l) j z
  have eq : Graph.Signed.index y.1=c := v.replaceInput q h p j hp (origin l) (zero l) c hc r u row
  have a := output l y (v.sourceOuter q p j (origin l) z) (by rw [eq];exact hc)
    (by rw [eq];exact kept) bound
  rw [eq] at a
  have b : (p.read y.2).1 = j := by simp only [y,bandSource,p.update]
  have hr0 : shortRank q (nowTape q (p.read y.2).2) = r := by
    simp only [y,bandSource,p.update]
    exact sourceRank q p (origin l) r u hr
  have hu0 : currentKeys q (p.read y.2).2 = u := by
    simp only [y,bandSource,p.update]
    exact sourceKeys q p (origin l) r u hu
  rw [b,hr0,hu0] at a
  exact a
#print axioms ordinarySame
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "E0" => Codec.size (shortChart q)*(M0)
local notation "L" => fun t : Nat => t/(E0)
local notation "O" => v.outerNumber q low h n rad
local notation "Num" => numberedLabel p
theorem outerIndex (r : Ranks q) (u : AllKeys w) (c : Control)
    (valid : (AL).ok c) (keep : (G0) c=true) :
    (O) j r u c<ell*(E0) ∧ (O) j r u c/(E0)=j.val := by
  have a := Port.below ((All).rank u).isLt (Route.below (AL) valid keep)
  exact ⟨Ribbon.numLt q j r a,(Ribbon.numberedParts q j r a).1⟩

theorem pinInput (half : K) (label : Nat)
    (input : v.ordinaryInput q (g0:=g0) low h n p rad src x origin) :
    v.ordinaryInput q (g0:=g0) low h n p rad
      ((Port.Box.preLabel (m:=ell*(E0)) (k:=2*g0) (g:=g0) (L) label).eval half src)
      (fun l => (Family.pin K (Num) label).app (x l)) origin := by
  intro j r hr u hu c valid keep l row bound
  have a := v.outerIndex q low h n j rad r u c valid keep
  rw [Port.Box.preLabelEval _ _ _ _ _ _ _ a.1,input j r hr u hu c valid keep l row bound]
  simp only [a.2,Family.pin,Native.read,numberedLabel,bandSource,p.update]
  by_cases e : j.val=label
  · rw [ite_eq_left e,ite_eq_left (_root_.decide_eq_true e)]
  · rw [ite_eq_right e,ite_eq_right (fun u => e (_root_.of_decide_eq_true u))]
#print axioms pinInput
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "E0" => Codec.size (shortChart q)*(M0)
local notation "L" => fun t : Nat => t/(E0)
local notation "O" => v.outerNumber q low h n rad
local notation "Num" => numberedLabel p
variable (half : K)
local notation "Box0" => Port.Box K (2*g0) (ell*(E0)) g0
def labelSound (g0 : Nat) (y : Port.Box K (2*g0) (ell*(E0)) g0) (op : ProgramOp K S) :=
  ∀ (src : Port.Bank K) (x : Nat → Space S → K),
    v.ordinaryInput q (g0:=g0) low h n p rad src x origin →
    v.ordinaryInput q (g0:=g0) low h n p rad (y.eval half src)
      (fun l => op.app (x l)) origin

theorem pinnedCall (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (y : Box0) (op : ProgramOp K S)
    (sound : v.labelSound q low h n p rad origin half g0 y op)
    (strict : Gap (Num) Op.app 1 (op-(Dsum))) :
    v.labelSound q low h n p rad origin half g0 (y.pinCalls (L) ell) (Dsum) := by
  intro src x input
  apply v.ordinarySame q low h n p rad _ _ origin hp zero
  intro l i same valid keep bound
  let u := (p.read i.2).1
  have a := v.outerIndex q low h n u rad (shortRank q (nowTape q (p.read i.2).2))
    (currentKeys q (p.read i.2).2) _ valid keep
  rw [Port.Box.pinCallsEval _ _ u _ _ _ _ _ a.1 a.2]
  have pin := v.pinInput q low h n p rad src x origin half u.val input
  have act := v.ordinaryBack q low h n p rad _ _ origin (sound _ _ pin)
  exact (act l i same valid keep bound).trans (samePin p q low h n f op strict (x l) i)
#print axioms pinnedCall
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
include hp zero in
theorem paidStep :
    v.labelSound q low h n p (R0) origin s.c g0 (Ord) ((Layer).F clock) :=
  fun src x input => v.ordinarySame q low h n p (R0) _ _ origin hp zero
    (v.ordinaryRun q fit low h n cut d p space size f ok room useRow z s clock hc lg wide hel src x origin input)

local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "ABox" => v.ordinaryBox q fit low h n cut d room useRow z s 0 hc lg wide hel size
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "Pitch" => Codec.size (shortChart q)*(Codec.size (All)*(Len0))
local notation "Pin" => Port.Box.pinCalls (ABox) (fun t => t/(Pitch)) ell
include hp zero in
theorem bothCalls :
    v.labelSound q low h n p (Zero0) origin s.c g0 (ABox) ((Layer).H) ∧
    v.labelSound q low h n p (Zero0) origin s.c g0 (Pin) (Dsum) := by
  have pos := (cutoffSize h n lg wide).1
  have a := v.paidStep q fit low h n cut d p space size f ok room useRow z s 0 hc lg wide hel origin hp zero
  rw [v.zeroIsFull q fit low h n cut d p space size f ok (by omega)] at a
  exact ⟨a,v.pinnedCall q low h n p f (Zero0) origin s.c hp zero _ _ a (Layer).sup.strict⟩
#print axioms bothCalls
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "E0" => Codec.size (shortChart q)*(M0)
local notation "L" => fun t : Nat => t/(E0)
local notation "O" => v.outerNumber q low h n rad
local notation "Num" => numberedLabel p
def labelView (g0 : Nat) : Ribbon.View K (Space S) (ell*(E0)) where
  rep u y := v.ordinaryInput q (g0:=g0) low h n p rad u y origin
  combine := by
    intro u y f z r sign a b eq j rank hr key hu c valid kept l row bound
    have e := v.outerIndex q low h n j rad rank key c valid kept
    rw [eq l row _ e.1,a j rank hr key hu c valid kept l row bound,
       b j rank hr key hu c valid kept l row bound]

local notation "LV" => v.labelView q low h n p rad origin g0
theorem labelStable : Ribbon.stable (LV) := by
  intro u y f a eq j r hr key hu c valid kept l row bound
  rw [←eq _ _ _ (v.outerIndex q low h n j rad r key c valid kept).1]
  exact a j r hr key hu c valid kept l row bound
theorem labelWeight : Ribbon.weightedRead (LV) := by
  intro u y k a j r hr key hu c valid kept l row bound
  exact congrArg (fun r => k*r) (a j r hr key hu c valid kept l row bound)
theorem labelZeros : Ribbon.zeros (LV) := by
  intro j r hr key hu c valid kept l row bound;rfl
#print axioms labelStable
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "ABox" => v.ordinaryBox q fit low h n cut d room useRow z s 0 hc lg wide hel size
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "Pitch" => Codec.size (shortChart q)*(Codec.size (All)*(Len0))
local notation "Pin" => Port.Box.pinCalls (ABox) (fun t => t/(Pitch)) ell
local notation "LV" => v.labelView q low h n p (Zero0) origin g0
local notation "FullSize" => ell*(Pitch)
variable (inv : Division K)
local notation "Count" => 2*(ell-1)
include hel in
theorem occupiedPositive : 0<(FullSize) := by
  have e : (Zero0)=0 := by simp only [usedRadius,Nat.zero_sub,ite_self]
  have u : v.retained low h n (Zero0) ((AL).read 0) = true := by
    rw [e];exact _root_.decide_eq_true (Nat.zero_le _)
  exact Nat.mul_pos hel (Nat.mul_pos (shortChart q).pos (Nat.mul_pos (All).pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ((AL).valid 0 (AL).pos) u))))

def corrections (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits) :
    {boxes : Port.Box K (2*g0) (FullSize) g0 × Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (LV) boxes.1
        (applyTriangle (Native.liftDivision inv) (-(Layer).H) (Dsum) 1 (Count)) ∧
      Ribbon.embeds s.c (LV) boxes.2
        (applyTriangle (Native.liftDivision inv) (Dsum) (-(Layer).H) 1 (Count))} := by
  have e := v.bothCalls q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin hp zero
  have st : Ribbon.stable (LV) := v.labelStable q low h n p (Zero0) origin (g0:=g0)
  have wt : Ribbon.weightedRead (LV) := v.labelWeight q low h n p (Zero0) origin (g0:=g0)
  have empty := v.labelZeros q low h n p (Zero0) origin (g0:=g0)
  have pos := v.occupiedPositive q (w:=w) low h n hel
  have ha : Ribbon.embeds s.c (LV) (ABox) (Layer).H := fun x src h => e.1 src x h
  have hb : Ribbon.embeds s.c (LV) (Pin) (Dsum) := fun x src h => e.2 src x h
  have neg := Ribbon.negative st wt ha
  exact ⟨(Ribbon.triangleBox inv pos (Count) st wt neg hb empty,
      Ribbon.triangleBox inv pos (Count) st wt hb neg empty),
    Ribbon.triangleCalls st wt inv pos neg hb (Count) empty,
    Ribbon.triangleCalls st wt inv pos hb neg (Count) empty⟩
#print axioms corrections
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell)
def labelCodec : Codec (Fin ell) where
  size := ell
  pos := e
  ok _ := True
  read i := ⟨i%ell,Nat.mod_lt _ e⟩
  rank i := i
  valid _ _ := trivial
  read_rank i _ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rank_read _ h := Nat.mod_eq_of_lt h
variable (rad : Nat)
local notation "Mask" => v.retained low h n rad
local notation "Count" => Route.size (AL) (Mask)
local notation "M" => Codec.size (All)*(Count)
variable (lv0 : 0 < Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) (v.retained low h n rad))
def outerChart (lv0 : 0 < (Count)) (w : Nat) (e : 0<ell) :=
  Codec.pair (labelCodec e) (Codec.pair (RR)
    (Codec.pair (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q))
      (retain (AL) (Mask) lv0)))
local notation "Grid" => v.outerChart q low h n rad lv0 w e
theorem outerChartSize : (v.outerChart q low h n rad lv0 w e).size=ell*((RR).size*(M)) := rfl
theorem exteriorNumber (j : Fin ell) (r : Ranks q) (u : AllKeys w) (x : Control)
    (ok : (AL).ok x) (kept : (Mask) x=true) :
    ((v.outerChart q low h n rad lv0 w e).rank (j,r,u,x)).val = Ribbon.numbered q (M) j r (((All).rank u).val*(Count)+Route.rank (AL) (Mask) x) := by
  unfold Ribbon.numbered
  rw [Nat.add_assoc]
  change _ + (_ + (_ + Route.rank (AL) (Mask) x % (Count))) = _
  rw [Nat.mod_eq_of_lt (Route.below (AL) ok kept)]
  rfl
#print axioms exteriorNumber
end EntryClock.Instance

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices LocalProduct Cross
variable {R : Type} [Ring R] {L A H U T : R}
theorem Rel.padLeft (p : Rel L A H U) (l : L*T=L) (a : T*A=A) : Rel L A H (T*U) := by
  refine ⟨p.low,p.high,?_,?_⟩
  · rw [←mul_assoc,l,p.down]
  rw [mul_assoc,p.up,←p.high,←mul_assoc,a,p.high]
variable {I K : Type} [Ring K] {z : Action R I K} {us : List R} {ell : Nat}
  {s : Supplier z us H ell} (w : Window s) (q : Division R) (mask F : Nat → R)
theorem padPlan (r : Plan w mask F) : Plan w mask (fun i => mask i*F i) :=
  ⟨r.down,r.up,fun i => (r.links i).padLeft (r.down i) (r.up i)⟩
theorem padRun (r : Plan w mask F) (x y : R) :
    OneTail.run w q mask (fun i => mask i*F i) x y = OneTail.run w q mask F x y :=
  (agrees w q (padPlan w mask F r) x y).trans (agrees w q r x y).symm
#print axioms padRun
end PaperCompact.OneTail

namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Port Port.Box
variable {K : Type} [CommRing K] {k m g : Nat} (B : Port.Box K k m g)
def launch (p : Nat) : List (Port.Row K) := if 0<m then B.place p p else []
variable (c : K) (fr : Frame K)
local notation "Rows" => launch B (Frame.p fr)
local notation "Done" => move c fr (Rows)
omit [CommRing K] in
theorem launchDest (p : Nat) : B.dest p p=p+(B.place p p).length := by
  rw [place_length,dest,tau];split <;>omega
theorem launchGood (sz : 0<m → fr.s fr.p=m) :
    Good g (2^k) (Rows) fr.p fr.s ∧ (0<m → (Done).s (Done).p=m) := by
  unfold launch;split
  · next h =>
    have a := B.place_ok (Nat.le_refl fr.p) (sz h)
    rw [launchDest] at a
    exact ⟨a.1,fun _ => a.2⟩
  · next no => exact ⟨trivial,fun h => False.elim (no h)⟩
theorem launchRead (l n i : Nat) (hi : i<m) :
    (Done).data (Done).p l n i = B.eval c (fr.data fr.p) l n i := by
  have a := B.place_eval c (Nat.le_refl fr.p) fr.data l n i hi
  rw [launchDest] at a
  rw [launch,ite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)]
  exact a
omit [CommRing K] in
theorem launchBill (p J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (launch B p)≤B.fee ∧ bill (price J rate) (launch B p)≤B.cost J rate := by
  unfold launch;split
  · rw [place_fee,place_cost];exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
#print axioms launchRead
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Port Port.Box
variable {K X : Type} [CommRing K] (a b : Codec X) (ptr : Nat)
def remap : Row K :=
  ⟨0,b.size,fun i => [⟨ptr,(a.rank (b.read i)).val,1,0⟩],b.pos,Nat.one_dvd _⟩
local notation "U" => remap (K:=K) a b ptr
variable (c : K) (r : Frame K)
theorem remapGood (g k : Nat) (ok : ptr≤r.p) (sz : r.s ptr=a.size) :
    Good g (2^k) [(U)] r.p r.s ∧ (move c r [(U)]).s (r.p+1)=b.size := by
  refine ⟨⟨⟨.inl rfl,?_⟩,trivial⟩,?_⟩
  · intro i _ e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨ok,Nat.lt_of_lt_of_eq (a.rank _).isLt sz.symm,Nat.pow_pos (by decide)⟩
  · simp only [move,finalSize,Port.put,ite_true,remap]
theorem remapRead (l d : Nat) (x : X) (ok : b.ok x) :
    (move c r [(U)]).data (r.p+1) l d (b.rank x).val = r.data ptr l d (a.rank x).val := by
  simp only [move,newest,remap,Row.eval,ite_true,sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,b.read_rank x ok,one_mul]
theorem remapBill (J : Nat) (rate : Nat → Nat) :
    bill (scans 1) [(U)]=2*b.size ∧ bill (price J rate) [(U)]=0 := by
  simp only [bill,remap,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
    Nat.one_mul,Nat.add_zero]
  exact ⟨by omega,trivial⟩
#print axioms remapRead
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
theorem usedMono (h n a b : Nat) (p : a≤b) : usedRadius h n a ≤ usedRadius h n b := by
  unfold usedRadius;split <;>split <;>omega
include inc in
theorem older (x : Control) (hx : (New) x=true) : (Old) x=true := by
  rw [retained,decide_eq_true_eq] at hx ⊢
  exact Nat.le_trans inc hx
include inc in
theorem stillLive (hn : 0<(After)) : 0<(Before) := by
  let a := retain (AL) (New) hn
  have ok : (AL).ok (a.read 0) ∧ (New) (a.read 0)=true := a.valid 0 hn
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok.1 (v.older low h n oldRad newRad inc _ ok.2))
def transfer (w : Nat) (e : 0<ell) (inc : oldRad≤newRad) (ptr : Nat) : List (Row K) :=
  if a : 0<(After) then
    [Ribbon.remap (v.outerChart q low h n oldRad (v.stillLive q low h n oldRad newRad inc a) w e)
      (v.outerChart q low h n newRad a w e) ptr]
  else []
local notation "Tr" => v.transfer q low h n oldRad newRad w e inc ptr
theorem transferPrice (J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (Tr)=2*(To) ∧ bill (price J rate) (Tr)=0 := by
  unfold transfer;split
  · exact Ribbon.remapBill _ _ _ J rate
  · next no => simp only [Nat.eq_zero_of_not_pos no,Nat.mul_zero,bill,and_self]
#print axioms transferPrice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
local notation "Tr" => v.transfer q low h n oldRad newRad w e inc (Ribbon.Frame.p fr)
local notation "Done" => Ribbon.move c fr (Tr)
theorem transferReady (g k : Nat) (sz : 0<(From) → fr.s fr.p=(From)) :
    Good g (2^k) (Tr) fr.p fr.s ∧ (0<(To) → (Done).s (Done).p=(To)) := by
  unfold transfer;split
  · next hn =>
    let a := v.outerChart q low h n oldRad (v.stillLive q low h n oldRad newRad inc hn) w e
    let b := v.outerChart q low h n newRad hn w e
    have p := Ribbon.remapGood a b fr.p c fr g k (Nat.le_refl _) (sz a.pos)
    exact ⟨p.1,fun _ => p.2⟩
  · next no =>
    refine ⟨trivial,fun u => ?_⟩
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at u
    exact False.elim (Nat.lt_irrefl _ u)
variable {S : Type} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (x : Nat → Space S → K)
    (origin : Nat → Space S) {g0 : Nat}
theorem transferInput (input : v.ordinaryInput q (g0:=g0) low h n p oldRad (fr.data fr.p) x origin) :
    v.ordinaryInput q (g0:=g0) low h n p newRad ((Done).data (Done).p) x origin := by
  intro j r hr u hu t ht keep l row bound
  have old := v.older low h n oldRad newRad inc t keep
  have after' : 0<(After) := Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ht keep)
  have before' := v.stillLive q low h n oldRad newRad inc after'
  let a := v.outerChart q low h n oldRad before' w e
  let b := v.outerChart q low h n newRad after' w e
  have y := Ribbon.remapRead a b fr.p c fr l row (j,r,u,t) ⟨trivial,hr,hu,ht,keep⟩
  unfold a b at y
  rw [v.exteriorNumber q low h n e newRad after' j r u t ht keep,
    v.exteriorNumber q low h n e oldRad before' j r u t ht old] at y
  unfold transfer
  erw [dite_eq_left after']
  exact y.trans (input j r hr u hu t ht old l row bound)
#print axioms transferInput
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
variable (weight : K)
def flexRow (oldRad : Nat)
    (lv0 : 0 < Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) (v.retained low h n newRad))
    (w : Nat) (e : 0<ell) (weight : K) (ptr : Nat) : Port.Row K :=
  let b := v.outerChart q low h n newRad lv0 w e
  if a : 0<Route.size (AL) (v.retained low h n oldRad) then
    let y := v.outerChart q low h n oldRad a w e
    ⟨0,b.size,fun i =>
      let x := b.read i
      [⟨ptr,(y.rank x).val,if v.retained low h n oldRad x.2.2.2 then weight else 0,0⟩],b.pos,Nat.one_dvd _⟩
  else ⟨0,b.size,fun _ => [],b.pos,Nat.one_dvd _⟩
def flex (w : Nat) (e : 0<ell) :=
  if b : 0<(After) then [v.flexRow q low h n newRad oldRad b w e weight ptr] else []
local notation "Tr" => v.flex q low h n oldRad newRad ptr weight w e
local notation "Done" => Ribbon.move c fr (Tr)
theorem flexGood (g k : Nat) (ok : 0<(From) → ptr≤fr.p ∧ fr.s ptr=(From)) :
    Good g (2^k) (Tr) fr.p fr.s ∧ (0<(To) → (Done).s (Done).p=(To)) := by
  unfold flex
  split
  · next hn =>
    unfold flexRow;dsimp only
    split
    · next a =>
      let d := v.outerChart q low h n oldRad a w e
      have y := ok d.pos
      refine ⟨⟨⟨.inl rfl,?_⟩,trivial⟩,?_⟩
      · intro i _ f hf
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨y.1,Nat.lt_of_lt_of_eq (d.rank _).isLt y.2.symm,Nat.pow_pos (by decide)⟩
      · intro _;simp only [Ribbon.move,List.length_singleton,Port.finalSize,Port.put,ite_true];rfl
    · refine ⟨⟨⟨.inl rfl,fun _ _ _ f => False.elim (List.not_mem_nil f)⟩,trivial⟩,?_⟩
      intro _;simp only [Ribbon.move,List.length_singleton,Port.finalSize,Port.put,ite_true];rfl
  next no =>
    refine ⟨trivial,fun u => ?_⟩
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at u
    exact False.elim (Nat.lt_irrefl _ u)
#print axioms flexGood
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
variable (weight : K)
local notation "Tr" => v.flex q low h n oldRad newRad ptr weight w e
local notation "Done" => Ribbon.move c fr (Tr)
theorem flexRead (l d : Nat) (j : Fin ell) (r : Ranks q) (hr : (RR).ok r)
    (u : AllKeys w) (hu : (All).ok u)
    (x : Control) (ok : (AL).ok x) (kept : (New) x=true) :
    (Done).data (Done).p l d (v.outerNumber q low h n newRad j r u x) =
      if (Old) x then weight*fr.data ptr l d (v.outerNumber q low h n oldRad j r u x) else 0 := by
  have hn : 0<(After) := Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok kept)
  let b := v.outerChart q low h n newRad hn w e
  have hb : b.ok (j,r,u,x) := ⟨trivial,hr,hu,ok,kept⟩
  have next := b.read_rank _ hb
  unfold outerNumber
  rw [←v.exteriorNumber q low h n e newRad hn j r u x ok kept]
  unfold flex;erw [dite_eq_left hn]
  unfold flexRow;dsimp only
  split
  · next ha =>
    unfold b at next
    simp only [Ribbon.move,List.length_singleton,Port.newest,Port.Row.eval,ite_true,Port.sumEdges,
      Window.arithmetic,Nat.xor_zero,add_zero,next]
    split
    · next hx => rw [v.exteriorNumber q low h n e oldRad ha j r u x ok hx]
    · rw [zero_mul]
  next na =>
    have z : ¬(Old) x=true := fun z =>
      na (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok z))
    simp only [ite_eq_right z,Ribbon.move,List.length_singleton,Port.newest,Port.Row.eval,
      ite_true,Port.sumEdges,Window.arithmetic]
#print axioms flexRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
variable (weight : K)
local notation "Tr" => v.flex q low h n oldRad newRad ptr weight w e
local notation "Done" => Ribbon.move c fr (Tr)
variable {S : Type} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (x : Nat → Space S → K)
    (origin : Nat → Space S) {g0 : Nat}
local notation "Out" => v.ordinaryOutput q (g0:=g0) low h n p oldRad (fr.data ptr) x origin
local notation "Vec" => fun l (i : Space S) => ite ((Old) (Graph.Signed.index (Prod.fst i))=true) (weight*x l i) 0
theorem flexOutput (src : Out) :
    v.ordinaryOutput q (g0:=g0) low h n p newRad ((Done).data (Done).p) (Vec) origin := by
  intro l i same valid keep bound
  have hr := v.flexRead q low h n e oldRad newRad ptr c fr weight l i.1.2.2.2 (p.read i.2).1 _
    (shortValid q (nowTape q (p.read i.2).2)) _ (chartKeys q (p.read i.2).2) _ valid keep
  refine hr.trans ?_
  dsimp only
  split
  · next ok => rw [src l i same valid ok bound]
  · rfl
theorem flexInput (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits) (src : Out) :
    v.ordinaryInput q (g0:=g0) low h n p newRad ((Done).data (Done).p) (Vec) origin :=
  v.ordinarySame q low h n p newRad _ _ _ hp zero (v.flexOutput q low h n e oldRad newRad ptr c fr weight p x origin src)
#print axioms flexInput
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (oldRad newRad : Nat) (inc : oldRad ≤ newRad)
local notation "Old" => v.retained low h n oldRad
local notation "New" => v.retained low h n newRad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
variable (weight : K)
local notation "Tr" => v.flex q low h n oldRad newRad ptr weight w e
local notation "Done" => Ribbon.move c fr (Tr)
theorem flexBill (J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (Tr)≤2*(To) ∧ bill (price J rate) (Tr)=0 := by
  unfold flex;split
  · next hn =>
    let b := v.outerChart q low h n newRad hn w e
    have sz : b.size = (To) := rfl
    unfold b at sz
    unfold flexRow;dsimp only
    split
    · simp only [bill,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
        Nat.one_mul,Nat.add_zero,sz]
      exact ⟨by omega,trivial⟩
    · simp only [bill,price,scans,Row.count,ite_true,List.length_nil,total_const,
        Nat.one_mul,Nat.add_zero,sz]
      exact ⟨by omega,trivial⟩
  · exact ⟨Nat.zero_le _,rfl⟩
#print axioms flexBill
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
variable (fr : Ribbon.Frame K)
local notation "Next" => Ribbon.move s.c fr (Ribbon.launch (Ord) (Ribbon.Frame.p fr))
theorem invoke (input : v.ordinaryInput q (g0:=g0) low h n p (R0) (fr.data fr.p) x origin) :
    v.ordinaryOutput q (g0:=g0) low h n p (R0) ((Next).data (Next).p)
      (fun l => ((Layer).F clock).app (x l)) origin := by
  intro l i same ok0 keep bound
  have a := v.ordinaryRun q fit low h n cut d p space size f ok room useRow z s clock hc lg wide hel
    (fr.data fr.p) x origin input l i same ok0 keep bound
  have t := Port.below ((All).rank (currentKeys q (p.read i.2).2)).isLt (Route.below (AL) ok0 keep)
  exact (Ribbon.launchRead (Ord) s.c fr l i.1.2.2.2 _ (Ribbon.numLt q (p.read i.2).1 _ t)).trans a
#print axioms invoke
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
local notation "B" => Family.radius h n
local notation "Window0" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
theorem numberMask (x : Control) (clock : Nat) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) :
    v.retained low h n (usedRadius h n (clock-(ell-1))) x =
      decide (clock<2*(B)+(ell-1) ∨ v.offset low h n x+clock≤2^h+(B)+(ell-1) ∨
         2^h-(B)+clock≤v.offset low h n x+(ell-1)) := by
  have b := cutoffSize h n lg wide
  apply Bool.eq_iff_iff.mpr
  rw [retained,decide_eq_true_eq,decide_eq_true_eq,←v.absolute]
  unfold usedRadius
  split <;>omega
include lg wide in
theorem tailRead (r : Space S → K) (i : Space S) :
    (OneTail.tailBank (Window0) (B) clock).app r i =
      if v.retained low h n (R0) (Graph.Signed.index i.1) then r i else 0 := by
  rw [v.numberMask low h n _ clock lg wide]
  rfl
#print axioms tailRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
local notation "B" => Family.radius h n
local notation "Window0" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
variable (prev ptr : Nat) (weight : K)
local notation "P0" => usedRadius h n (prev-(ell-1))
local notation "Tr" => v.flex q low h n (P0) (R0) ptr weight w hel
local notation "Old" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Route.size (AL) (v.retained low h n (P0))))
def slide (prev ptr : Nat) (weight : K) (start : Nat) :=
  let z0 := v.flex q low h n (usedRadius h n (prev-(ell-1))) (R0) ptr weight w hel
  z0 ++ Ribbon.launch (Ord) (start+z0.length)
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel prev ptr weight
variable (fr : Ribbon.Frame K)
local notation "New" => Ribbon.move s.c fr ((Slide) (Ribbon.Frame.p fr))
theorem slideGood (sz : 0<(Old) → ptr≤fr.p ∧ fr.s ptr=(Old)) :
    Port.Good g0 (2^(2*g0)) ((Slide) fr.p) fr.p fr.s ∧
      (0<(Ext) → (New).s (New).p=(Ext)) := by
  have a := v.flexGood q low h n hel (P0) (R0) ptr s.c fr weight g0 (2*g0) sz
  have b := Ribbon.launchGood (Ord) s.c _ a.2
  simp only [slide,Ribbon.compose]
  exact ⟨Port.Box.append_good a.1 b.1,b.2⟩
#print axioms slideGood
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Port Port.Box
variable {K X : Type} [CommRing K] (a b : Codec X) (ptr : Nat) (weight : K)
def plusSeed (p : Nat) : Row K :=
  ⟨0,b.size,fun i => [⟨ptr,(a.rank (b.read i)).val,1,0⟩,⟨p,i,weight,0⟩],b.pos,Nat.one_dvd _⟩
variable (c : K) (r : Frame K)
local notation "U" => plusSeed a b ptr weight (Frame.p r)
theorem seedGood (g k : Nat) (ok : ptr≤r.p) (sz : r.s ptr=a.size) (last : r.s r.p=b.size) :
    Good g (2^k) [(U)] r.p r.s ∧ (move c r [(U)]).s (r.p+1)=b.size := by
  refine ⟨⟨⟨.inl rfl,?_⟩,trivial⟩,?_⟩
  · intro i hi e he
    rcases List.mem_cons.mp he with rfl|u
    · exact ⟨ok,Nat.lt_of_lt_of_eq (a.rank _).isLt sz.symm,Nat.pow_pos (by decide)⟩
    obtain rfl := List.mem_singleton.mp u
    exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_eq hi last.symm,Nat.pow_pos (by decide)⟩
  · simp only [move,finalSize,Port.put,ite_true,plusSeed]
theorem seedRead (l d : Nat) (x : X) (ok : b.ok x) :
    (move c r [(U)]).data (r.p+1) l d (b.rank x).val =
      r.data ptr l d (a.rank x).val + weight*r.data r.p l d (b.rank x).val := by
  simp only [move,newest,plusSeed,Row.eval,ite_true,sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,b.read_rank x ok,one_mul]
theorem seedBill (p J : Nat) (rate : Nat → Nat) :
    bill (scans 1) [plusSeed a b ptr weight p]=3*b.size ∧ bill (price J rate) [plusSeed a b ptr weight p]=0 := by
  simp only [bill,plusSeed,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
    Nat.one_mul,Nat.add_zero]
  exact ⟨by omega,trivial⟩
#print axioms seedRead
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g0 : Nat} (fit : w ≤ g0) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "F" => v.network g0 w (N) (delay q) fit
local notation "D0" => pageSum (Family.list (F) q low h n)
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
local notation "X" => v.bandMass q fit h (A0) cut d j.val t.val k.val
local notation "Y" => v.bandPaid q fit low h n (A0) cut d j.val t.val k.val
local notation "CH" => p.channel j k
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xt" => v.outerTerm q fit low h n cut d p j t k
local notation "Yt" => v.paidTerm q fit low h n cut d p j t k b
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
local notation "Ysum" => fullBand (fun j t k => v.paidTerm q fit low h n cut d p j t k b)
local notation "Dsum" => pageSum (f.list q low h n)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "RR" => rankChart q
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
variable (rad : Nat)
local notation "G0" => v.retained low h n rad
local notation "Len" => Route.size (AL) (G0)
local notation "View0" => v.readView q h n (w:=w) low rad (2*g0)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (clock : Nat)
local notation "C0" => clock-(ell-1)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))
variable (hc : s.c=v.half) (lg : 484 ≤ 2^h)
    (wide : Series.density n ^ 7 ≤ 2^h) (hel : 0<ell)
local notation "Legal" => v.duetValid q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Ord" => v.ordinaryBox q fit low h n cut d room useRow z s clock hc lg wide hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
local notation "B" => Family.radius h n
local notation "Window0" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
variable (prev ptr : Nat) (weight : K)
local notation "P0" => usedRadius h n (prev-(ell-1))
local notation "Tr" => v.flex q low h n (P0) (R0) ptr weight w hel
local notation "Old" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Route.size (AL) (v.retained low h n (P0))))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel prev ptr weight
variable (fr : Ribbon.Frame K)
local notation "New" => Ribbon.move s.c fr (v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel prev ptr 1 (Ribbon.Frame.p fr))
variable (x : Nat → Space S → K) (origin : Nat → Space S)
theorem slideRead (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (src : v.ordinaryOutput q (g0:=g0) low h n p (P0) (fr.data ptr) x origin) :
    v.ordinaryOutput q (g0:=g0) low h n p (R0) ((New).data (New).p)
      (fun l => ((Layer).F clock).app ((OneTail.tailBank (Window0) (B) prev).app (x l))) origin := by
  have z0 := v.flexInput q low h n hel (P0) (R0) ptr s.c fr 1 p x origin hp zero src
  have mask (l : Nat) : (OneTail.tailBank (Window0) (B) prev).app (x l) =
      fun i => if v.retained low h n (P0) (Graph.Signed.index i.1) then 1*x l i else 0 := by
    funext i
    rw [v.tailRead q fit low h n cut d p space size f ok prev lg wide,one_mul]
  simp only [slide,Ribbon.compose,mask]
  exact v.invoke q fit low h n cut d p space size f ok room useRow z s clock hc lg wide hel _ origin
    (Ribbon.move s.c fr (v.flex q low h n (P0) (R0) ptr 1 w hel)) z0
#print axioms slideRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) {w ell g0 : Nat}
variable (low : Nat → Bool) (h n : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "RR" => shortChart q
variable (e : 0<ell) (rad : Nat)
local notation "Old" => v.retained low h n 0
local notation "New" => v.retained low h n rad
local notation "Before" => Route.size (AL) (Old)
local notation "After" => Route.size (AL) (New)
local notation "From" => ell*(Codec.size (RR)*(Codec.size (All)*(Before)))
local notation "To" => ell*(Codec.size (RR)*(Codec.size (All)*(After)))
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K) (weight : K)
variable (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (x : Nat → Space S → K)
    (origin : Nat → Space S)
def area (w ell : Nat) :=
  ell*(Codec.size (RR)*(Codec.size (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q))*(After)))
def saved (g0 : Nat) :=
  (0<(To) → ptr≤fr.p ∧ fr.s ptr=(To)) ∧
   v.ordinaryOutput q (g0:=g0) low h n p rad (fr.data ptr) x origin
theorem savedLater (posE : 0<ell) (a : v.saved q low h n rad ptr fr p x origin g0) (rows : List (Port.Row K))
    (cs : K) : v.saved q low h n rad ptr (Ribbon.move cs fr rows) p x origin g0 := by
  by_cases pos : 0<(To)
  · have i := a.1 pos
    refine ⟨fun _ => ⟨Nat.le_trans i.1 (Nat.le_add_right ..),(Port.Box.earlier _ _ _ i.1).trans i.2⟩,?_⟩
    simp only [Ribbon.move,Port.old _ _ _ _ _ i.1];exact a.2
  refine ⟨fun u => False.elim (pos u),?_⟩
  intro l i _ hc keep _
  exact False.elim (pos (Nat.mul_pos (by omega : 0<ell) (Nat.mul_pos (RR).pos
    (Nat.mul_pos (All).pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) hc keep))))))
#print axioms savedLater
end EntryClock.Instance
end
