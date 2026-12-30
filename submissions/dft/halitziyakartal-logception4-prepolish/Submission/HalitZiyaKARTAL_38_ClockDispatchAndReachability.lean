prelude
import Submission.HalitZiyaKARTAL_36_MarkerControlsAndEventEndpoints




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 880000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec

abbrev ledger (d : Shelf F.K) :=
  (d.v.clock d.q (d.v.barrier d.low d.n)).names (d.v.z d.q)
abbrev front (d : Shelf F.K) (t : Nat) :=
  Graph.Paths.layer [(d.v.z d.q,1)] ((d.v.clock d.q (d.v.barrier d.low d.n)).edges
    (d.v.z d.q)) t
abbrev fire (d : Shelf F.K) :=
  (d.v.tags d.q (d.v.barrier d.low d.n)).dispatch
abbrev issued (d : Shelf F.K) (x : d.v.Vertex) :=
  ∃ t,(t,x)∈ledger d

structure Format [F : Venue] where
  st : Ty
  ev : Ty
  state : ∀ d : Shelf F.K,d.v.Vertex→st.Cell
  event : ∀ d : Shelf F.K,Event d.v.cells.Ids→ev.Cell

abbrev Format.pair (f : Format (F:=F)) (d : Shelf F.K)
    (e : d.v.Vertex × Event d.v.cells.Ids) : (p f.st f.ev).Cell :=
  (f.state d e.1,f.event d e.2)

structure WeightCode (b : Bench mode ι) (d : ι→Shelf F.K)
    (e : ∀i,(d i).v.Incidence) : Prop where
  call : b.PolyWord (fun i=>(Instance.calls (e i).weight).toNat)
  leaf : b.PolyWord (fun i=>(d i).v.leafAt (d i).q (e i))
  alpha : b.Computes sc (fun i=>EntryClock.Contact.alpha (d i).v.half (e i).weight)
  beta : b.Computes sc (fun i=>EntryClock.Contact.beta (d i).v.half (e i).weight)
  mask : b.PolyWord (fun i=>((e i).weight.inside (d i).v.half (d i).v.fetch).mask%2^(d i).v.bits)
  amount : ∀ u : ∀ i,Fin (2^(d i).v.bits), b.PolyWord (fun i=>(u i).val) →
    b.Computes sc (fun i=>((e i).weight.inside (d i).v.half (d i).v.fetch).weight (u i))

structure ClockBook (f : Format (F:=F)) (b : Bench mode ι) (d : ι→Shelf F.K) : Prop where
  seed : b.Computes f.st (fun i=>f.state (d i) ((d i).v.z (d i).q))
  equal : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (x y : ∀i,(d (u i)).v.Vertex), (∀i,issued (d (u i)) (x i)) →
    (∀i,issued (d (u i)) (y i)) →
    c.Computes f.st (fun i=>f.state (d (u i)) (x i)) →
    c.Computes f.st (fun i=>f.state (d (u i)) (y i)) →
      Gate.Tests c (fun i=>x i=y i)
  dispatch : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (t : ∀i,Fin (Shared.ticks (d (u i)).q)),c.PolyWord (fun i=>(t i).val) →
    ∀ (x : ∀i,(d (u i)).v.Vertex), (∀i,x i∈front (d (u i)) (t i).val) →
    c.Computes f.st (fun i=>f.state (d (u i)) (x i)) →
      c.Computes (.a (p f.st f.ev)) (fun i=>Stage.bag (f.pair (d (u i))) (fire (d (u i)) (x i)))
  stop : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (x : ∀i,(d (u i)).v.Vertex), (∀i,issued (d (u i)) (x i)) →
    c.Computes f.st (fun i=>f.state (d (u i)) (x i)) →
    c.PolyWord (fun i=>let w:=d (u i)
      ((w.v.clock w.q (w.v.barrier w.low w.n)).stop (x i)).toNat)
  weight : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (t : ∀i,Fin (Shared.ticks (d (u i)).q)),c.PolyWord (fun i=>(t i).val) →
    ∀ (e : ∀i,(d (u i)).v.Incidence),
    (∀i,e i∈(d (u i)).v.rawLinks (d (u i)).q ((d (u i)).v.barrier (d (u i)).low (d (u i)).n) (t i)) →
    c.Computes f.ev (fun i=>f.event (d (u i)) (e i).weight) →
      WeightCode c (fun i=>d (u i)) e
#print axioms ClockBook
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

def TreeCoeff (b : Bench mode ι) (d : ι→Shelf F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {x y : κ→Nat}, c.PolyWord x → c.PolyWord y →
    (∀ i,x i < 2^(d (u i)).v.forest.pack.bits) →
    (∀ i,y i < 2^(d (u i)).v.forest.pack.bits) →
    c.Computes sc (fun i=>let r := (d (u i)).v.forest
      r.pack.entry r.a (x i) (r.pack.get (y i)))

def TreeTrace (b : Bench mode ι) (d : ι→Shelf F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {x y k : κ→Nat}, c.PolyWord x → c.PolyWord y → c.PolyWord k →
    (∀ i,x i < 2^(d (u i)).v.forest.pack.bits) →
    (∀ i,y i < 2^(d (u i)).v.forest.pack.bits) →
    let a i := (d (u i)).v.forest
    let xs i := (a i).trace (k i) ((a i).pack.get (x i)) ((a i).pack.get (y i))
    c.PolyWord (fun i=>(xs i).length) ∧
      ∀ {j : κ→Nat},c.PolyWord j → (∀ i,j i<(xs i).length) →
      c.PolyWord (fun i=>((xs i)[j i]?.getD none).isSome.toNat) ∧
      c.PolyWord (fun i=>((xs i)[j i]?.getD none).getD 0)

structure ForestFields (b : Bench mode ι) (d : ι→Shelf F.K) : Prop where
  coeff : TreeCoeff b d
  trace : TreeTrace b d

theorem ForestFields.via (a : ForestFields b d) {c : Bench mode κ} {u : κ→ι}
    (r : c.PolyReads b u) (eq : c.size=(fun i=>b.size (u i))) :
    ForestFields c (fun i=>d (u i)) := by
  constructor
  · intro μ g f link same
    exact a.coeff (link.next r) (by rw [same,eq])
  · intro μ g f link same
    exact a.trace (link.next r) (by rw [same,eq])

#print axioms TreeCoeff
#print axioms TreeTrace
#print axioms ForestFields.via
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev RoomPos (d : Shelf F.K) (y : Home.Position × Nat) :=
  y.1.1 ≤ d.v.U ∧ y.1.2 ≤ d.v.G ∧ y.2 ≤ d.q.D

def RoomId (d : Shelf F.K) : d.v.cells.Ids → Prop
  | .inl aa => aa < d.v.U
  | .inr ⟨(aa,g),e⟩ => aa < d.v.U ∧ g < d.v.G ∧
    e.val.1 < 2^d.v.forest.pack.bits ∧ e.val.2 < 2^d.v.forest.pack.bits

def Room (d : Shelf F.K) (t : Nat) (x : d.v.Vertex) : Prop :=
  (match x.1 with
  | none => True
  | some (y,none) => RoomPos d y
  | some (y,some (e,k)) => RoomPos d y ∧ RoomId d e ∧ k ≤ t) ∧
  -(t:Int) ≤ x.2.1 ∧ x.2.1 ≤ (t:Int) ∧ -(t:Int) ≤ x.2.2 ∧ x.2.2 ≤ (t:Int)

omit [Venue] in
theorem roomLine {K J : Type} [Lean.Grind.CommRing K] {m : Nat}
    {r : Forest K (2^m) (8*m+8) 8} {s : Slot r J} {e : s.Edge}
    {k n : Nat} (h : e ∈ s.line k n) : e.val.1=k ∧ e.val.2<n := by
  induction n with
  | zero => simp [Slot.line] at h
  | succ n ih =>
    rw [Slot.line] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|H
      · exact ⟨rfl,Nat.lt_succ_self _⟩
      · exact ⟨(ih H).1,Nat.lt_succ_of_lt (ih H).2⟩
    · exact ⟨(ih h).1,Nat.lt_succ_of_lt (ih h).2⟩

theorem roomChoice {d : Shelf F.K} {v : Home.Position} (up : v.1 ≤ d.v.U)
    {e : d.v.cells.Ids × Home.Position} (h : e ∈ d.v.home.choices v) :
    RoomId d e.1 ∧ e.2.1 ≤ d.v.U ∧ e.2.2 ≤ d.v.G := by
  obtain ⟨u,g⟩ := v
  unfold Home.choices at h
  rcases List.mem_append.mp h with hu|hg
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have h' : a < d.v.U := by
      obtain ⟨i,hi,ea⟩ := List.mem_range'.mp ha
      change i < d.v.U - u at hi
      omega
    exact ⟨h',h',Nat.zero_le _⟩
  cases u with
  | zero => exact False.elim (List.not_mem_nil hg)
  | succ u =>
    obtain ⟨z,hz,H⟩ := List.mem_flatMap.mp hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp H
    have l : z < d.v.G := by
      obtain ⟨i,hi,ez⟩ := List.mem_range'.mp hz
      change i < d.v.G - g at hi
      omega
    obtain ⟨e,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,hk,hh⟩ := List.mem_flatMap.mp ht
    obtain ⟨r,p⟩ := roomLine hh
    exact ⟨⟨up,l,r.symm ▸ List.mem_range.mp hk,p⟩,up,l⟩

abbrev job (d : Shelf F.K) := d.v.program d.q (d.v.barrier d.low d.n)
abbrev ticketsFor (d : Shelf F.K) := d.v.tags d.q (d.v.barrier d.low d.n)

theorem roomDecision {d : Shelf F.K} {v : Home.Position × Nat} (p : RoomPos d v)
    {e : d.v.Vertex × Event d.v.cells.Ids} (h : e ∈ Tickets.decideAt (job d) v)
    (t : Nat) : Room d t e.1 := by
  rcases List.mem_append.mp h with hu|hg
  · split at hu
    · obtain rfl := List.mem_singleton.mp hu
      simp [Room]
    · exact False.elim (List.not_mem_nil hu)
  obtain ⟨⟨i,x⟩,he,rfl⟩ := List.mem_map.mp hg
  obtain ⟨⟨j,y⟩,hy,h⟩ := List.mem_flatMap.mp he
  dsimp only at h
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    obtain ⟨a,c,f⟩ := roomChoice (d:=d) p.1 hy
    exact ⟨⟨⟨c,f,Nat.le_trans (Nat.sub_le _ _) p.2.2⟩,a,Nat.zero_le _⟩,by simp⟩
  · exact False.elim (List.not_mem_nil h)

#print axioms roomChoice
#print axioms roomDecision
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Graph.Paths

theorem roomNext {d : Shelf F.K} {x : d.v.Vertex} {t : Nat} (a : Room d t x)
    {e : d.v.Vertex × Event d.v.cells.Ids} (h : e ∈ fire d x) :
    Room d (t+1) e.1 := by
  obtain ⟨_|⟨v,_|⟨i,k⟩⟩,z,l⟩ := x
  · obtain rfl := List.mem_singleton.mp h
    simp [Room]; omega
  · exact roomDecision a.1 h _
  · unfold fire at h
    rw [Tickets.dispatch] at h
    obtain ⟨⟨p,r,s⟩,w⟩ := a
    dsimp only at h w
    cases g : ((d.v.tags d.q (d.v.barrier d.low d.n)).trace i).drop k <;> rw [g] at h
    case nil => exact roomDecision p h _
    case cons o tl =>
      cases o with
      | none =>
        obtain rfl := List.mem_singleton.mp h
        exact ⟨⟨p,r,Nat.succ_le_succ s⟩,by simp; omega⟩
      | some j =>
        rcases List.mem_append.mp h with h|h
        · rcases List.mem_cons.mp h with rfl|h
          · exact ⟨⟨p,r,Nat.le_succ_of_le s⟩,by dsimp only; omega⟩
          obtain rfl := List.mem_singleton.mp h
          exact ⟨⟨p,r,Nat.le_succ_of_le s⟩,by dsimp only; omega⟩
        split at h
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨⟨p,r,Nat.succ_le_succ s⟩,by simp; omega⟩
        · exact False.elim (List.not_mem_nil h)

theorem roomFront {d : Shelf F.K} {t : Nat} (ht : t≤ticks d.q)
    {x : d.v.Vertex} (h : x ∈ front d t) : Room d t x := by
  induction t generalizing x with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _⟩,by simp [Instance.z]⟩
  | succ t ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    rw [← d.v.literal d.q _ t ht] at hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    obtain ⟨x,hx,he⟩ := gatherMem _ _ _ he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact roomNext (ih (Nat.le_of_lt ht) hx) hz

theorem roomIssued {d : Shelf F.K} {x : d.v.Vertex} (h : issued d x) :
    ∃ t,t≤ticks d.q ∧ Room d t x := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨t,ht,w⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,e⟩ := List.mem_map.mp w
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have k := Nat.le_of_lt_succ (List.mem_range.mp ht)
  exact ⟨_,k,roomFront k hu⟩
#print axioms roomNext
#print axioms roomFront
#print axioms roomIssued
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev intKind := p w w
abbrev keyKind := p w (p w (p w (p w w)))
abbrev posKind := p (p w w) w
abbrev pcKind := p w (p posKind (p w (p keyKind w)))
abbrev stateKind := p pcKind (p intKind intKind)
abbrev eventKind := p w (p w (p sc (p sc (p w (.a sc)))))

def intCell (x : Int) : Nat × Nat := (x.toNat,(-x).toNat)
def keyCell (d : Shelf F.K) : d.v.cells.Ids → keyKind.Cell
  | .inl u => (0,u,0,0,0)
  | .inr ⟨(u,g),e⟩ => (1,u,g,e.val)
def pcCell (d : Shelf F.K) : Option (PC (Home.Position × Nat) d.v.cells.Ids) → pcKind.Cell
  | none => (0,((0,0),0),0,(0,0,0,0,0),0)
  | some (v,none) => (1,v,0,(0,0,0,0,0),0)
  | some (v,some (i,k)) => (1,v,1,keyCell d i,k)
def stateCell (d : Shelf F.K) (x : d.v.Vertex) : stateKind.Cell :=
  (pcCell d x.1,intCell x.2.1,intCell x.2.2)

def price (d : Shelf F.K) (e : Event d.v.cells.Ids) (k : Nat) : F.K :=
  (e.inside d.v.half d.v.fetch).weight (Packet.low d.v.bits k)

def eventCell (d : Shelf F.K) (e : Event d.v.cells.Ids) : eventKind.Cell :=
  ((Instance.calls e).toNat,(Packet.low (4*d.q.b) (requestId e)).val,
    EntryClock.Contact.alpha d.v.half e,EntryClock.Contact.beta d.v.half e,
    (e.inside d.v.half d.v.fetch).mask % 2^d.v.bits,
    Tape.tab (2^d.v.bits) (price d e))

def wireFormat [F : Venue] : Format (F:=F) :=
  ⟨stateKind,eventKind,stateCell,eventCell⟩

omit F in
theorem intInj {x y : Int} (h : intCell x = intCell y) : x = y := by
  have := Prod.mk.inj h
  unfold intCell at h
  omega

theorem keyInj (d : Shelf F.K) {x y : d.v.cells.Ids}
    (h : keyCell d x = keyCell d y) : x = y := by
  rcases x with u|⟨⟨u,g⟩,e⟩ <;> rcases y with v|⟨⟨v,z⟩,f⟩ <;>
    simp only [keyCell,Prod.mk.injEq,Nat.zero_ne_one,Nat.one_ne_zero,false_and,
      true_and,and_true] at h
  · exact congrArg Sum.inl h
  · obtain ⟨rfl,rfl,h⟩ := h
    rw [Subtype.ext h]

theorem pcInj (d : Shelf F.K) {x y : Option (PC (Home.Position × Nat) d.v.cells.Ids)}
    (h : pcCell d x = pcCell d y) : x=y := by
  obtain _|⟨v,_|⟨e,k⟩⟩ := x <;> obtain _|⟨v',_|⟨e',k'⟩⟩ := y <;>
    simp only [pcCell,Prod.mk.injEq,Nat.zero_ne_one,Nat.one_ne_zero,false_and,
      true_and,and_true,and_false] at h
  all_goals first | contradiction | rfl | rw [h] | (obtain ⟨rfl,h,rfl⟩ := h; rw [keyInj d h])

theorem stateInj (d : Shelf F.K) {x y : d.v.Vertex}
    (h : stateCell d x = stateCell d y) : x=y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨e,f,g⟩ := y
  simp only [stateCell,Prod.mk.injEq] at h
  rw [pcInj d h.1,intInj h.2.1,intInj h.2.2]

#print axioms stateInj
#print axioms wireFormat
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

def TestCell (b : Bench mode ι) (t : Ty) : Prop := ∀ ⦃x y : ι→t.Cell⦄,
  b.Computes t x → b.Computes t y → Gate.Tests b (fun i=>x i=y i)
theorem testWord (b : Bench mode ι) : TestCell b w := by
  intro x y X Y
  have test {x y : ι→Nat} (X : b.Computes w x) (Y : b.Computes w y) :
      Gate.Tests b (fun i=>x i<y i) := by
    refine Gate.Tests.fromCode (X.wlt Y |>.congr ?_)
    intro i
    by_cases h : x i<y i <;> simp [h,Gate.truth]
  have eq (u v : Nat) : (¬(u < v ∨ v < u)) ↔ u=v := by omega
  exact ((test X Y).either (test Y X)).neg.congr fun i=>eq (x i) (y i)

theorem TestCell.prod {t u : Ty} (A : TestCell b t) (C : TestCell b u) :
    TestCell b (p t u) := by
  intro x y X Y
  exact ((A X.fst Y.fst).both (C X.snd Y.snd)).congr fun _=>
    ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem testState {x y : ∀ i,(d i).v.Vertex}
    (X : b.Computes stateKind (fun i=>stateCell (d i) (x i)))
    (Y : b.Computes stateKind (fun i=>stateCell (d i) (y i))) :
    Gate.Tests b (fun i=>x i=y i) := by
  have W := testWord b
  have I := W.prod W
  have K := W.prod (W.prod (W.prod I))
  have P := W.prod ((I.prod W).prod (W.prod (K.prod W)))
  exact ((P.prod (I.prod I)) X Y).congr fun i=>⟨stateInj (d i),congrArg (stateCell (d i))⟩

theorem boundD (a : Gate.SetUp b B d h) : b.PolyWord (fun i=>(d i).q.D) :=
  ((Gate.ofGeometry d a.geom).ticks.div (.wc 256)).congr fun _=>
    Nat.mul_div_cancel_left _ (by decide)

theorem seedState (a : Gate.SetUp b B d h) :
    b.Computes stateKind (fun i=>stateCell (d i) ((d i).v.z (d i).q)) := by
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  have I := Z.pair Z
  have K := Z.pair (Z.pair (Z.pair I))
  have P := (Can.wc 1).pair ((I.pair (boundD a).dry).pair (Z.pair (K.pair Z)))
  exact P.pair (I.pair I)

theorem weightState (a : Gate.SetUp b B d h)
    (e : ∀ i,(d i).v.Incidence)
    (X : b.Computes eventKind (fun i=>eventCell (d i) (e i).weight)) :
    WeightCode b d e := by
  have H := Gate.ofGeometry d a.geom
  have M := H.power ((WordIn.wc 4).mul H.value) (fun _=>by omega)
  refine ⟨⟨X.fst,(Small.const _ 1).mono ?_⟩,
    ⟨X.snd.fst,M.small.mono (fun _=>Nat.le_of_lt (Packet.low _ _).isLt)⟩,
    X.snd.snd.fst,X.snd.snd.snd.fst,
    ⟨X.snd.snd.snd.snd.fst,a.geom.grid.input.strip.reg.unit.capacity.small.mono
      (fun _=>Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)))⟩,?_⟩
  · intro i
    cases Instance.calls (e i).weight <;> decide
  intro u U
  refine (X.snd.snd.snd.snd.snd.look U.dry).congr ?_
  intro i
  simp only [eventCell,Tape.look_tab,ite_eq_left (u i).isLt,price,Packet.low_val]

#print axioms testState
#print axioms seedState
#print axioms weightState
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev EventCan (b : Bench mode ι) (d : ι→Shelf F.K) (e : ∀ i,Event (d i).v.cells.Ids) :=
  b.Computes eventKind (fun i=>eventCell (d i) (e i))
structure EventFactory (b : Bench mode ι) (d : ι→Shelf F.K) : Prop where
  pass : EventCan b d (fun _=>.pass)
  blank : EventCan b d (fun _=>.blank)
  vote : ∀ {j : ι→Nat}, b.PolyWord j → ∀ z : Bool, EventCan b d (fun i=>.vote (j i) z)
  complete : ∀ {j : ι→Nat}, b.PolyWord j → ∀ {l : ι→Int},
    b.PolyWord (fun i=>(l i).toNat) → b.PolyWord (fun i=>(-(l i)).toNat) →
    EventCan b d (fun i=>.complete (j i) (l i))
  upper : ∀ {x : ι→Nat}, b.PolyWord x → (∀ i,x i < (d i).v.U) →
    EventCan b d (fun i=>.first (.inl (x i)))
  guard : ∀ {x y : ι→Nat}, b.PolyWord x → b.PolyWord y →
    (∀ i,x i < (d i).v.U) → (∀ i,y i < (d i).v.G) →
    ∀ (e : ∀ i,((d i).v.cells.slot (x i) (y i)).Edge),
    b.PolyWord (fun i=>(e i).val.1) → b.PolyWord (fun i=>(e i).val.2) →
    (∀ i,(e i).val.1<2^(d i).v.forest.pack.bits) →
    (∀ i,(e i).val.2<2^(d i).v.forest.pack.bits) →
    EventCan b d (fun i=>.first (.inr ⟨(x i,y i),e i⟩))

def EventLaw [F : Venue] (mode : Bool) : Prop :=
  ∀ {ι : Type} {b : Bench mode ι} {B h : ι→Nat} {d : ι→Shelf F.K},
  Gate.SetUp b B d h → TreeCoeff b d → EventFactory b d

#print axioms EventLaw
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {α β : ι→Type} {s t : Ty} {r : κ→ι}
  {f : ∀i,α i→s.Cell} {g : ∀i,β i→t.Cell} {xs ys : ∀i,List (α i)} {k : ι→Nat}
set_option maxHeartbeats 760000
set_option maxRecDepth 3800
noncomputable section
open Stage

structure ReachList (b : Bench mode ι) (f : ∀i,α i→s.Cell) (xs : ∀i,List (α i)) : Prop where
  code : b.Computes (.a s) (fun i=>bag (f i) (xs i))
  small : Small b.size (fun i=>(xs i).length)

namespace ReachList
theorem length (a : ReachList b f xs) : b.PolyWord (fun i=>(xs i).length) :=
  ⟨a.code.len a.small,a.small⟩

theorem read (a : ReachList b f xs) (K : b.PolyWord k) (h : ∀i,k i<(xs i).length) :
    b.Computes s (fun i=>f i ((xs i)[k i]'(h i))) :=
  (a.code.look K.dry).congr fun i=>readBag _ _ _ (h i)

theorem via (a : ReachList b f xs) (p : c.PolyReads b r) :
    ReachList c (fun i=>f (r i)) (fun i=>xs (r i)) :=
  ⟨Bench.pull p a.code,(a.small.reindex r).trans p.size⟩

theorem ofRead (N : b.PolyWord (fun i=>(xs i).length))
    (R : (b.scan (fun i=>(xs i).length)).Computes s
      (fun i=>f i.i ((xs i.i)[i.j]'i.hj))) : ReachList b f xs := by
  refine ⟨?_,N.small⟩
  simp only [asTab]
  apply Bench.tab N
  refine R.congr ?_
  intro i
  rw [values,dite_eq_left i.hj]

theorem empty : ReachList b f (fun _=>[]) := by
  apply ofRead (.wc 0)
  exact ⟨0,.inert _ _,0,0,fun i=>absurd i.hj (Nat.not_lt_zero _)⟩

theorem one {x : ∀i,α i} (X : b.Computes s (fun i=>f i (x i))) :
    ReachList b f (fun i=>[x i]) := by
  apply ofRead (.wc 1)
  refine (X.transfer (.scan b (fun _=>1))).congr ?_
  intro i
  have e : i.j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.hj)
  simp only [e,List.getElem_cons_zero]

theorem append (a : ReachList b f xs) (u : ReachList b f ys) :
    ReachList b f (fun i=>xs i ++ ys i) := by
  have N := (a.length.add u.length).congr (y:=fun i=>(xs i++ys i).length)
    (fun i=>List.length_append.symm)
  refine ⟨?_,N.small⟩
  simp only [asTab]
  apply Bench.tab N
  let n i := (xs i++ys i).length
  have k := Bench.scanIndex N
  have l := a.length.transfer (.scan b n)
  have right := (u.code.transfer (.scan b n)).look (k.sub l).dry
  have left := (a.code.transfer (.scan b n)).look k.dry
  exact (PolyCan.branch (k.cmp l).dry right left).congr
    fun i=>joinValue _ _ _ _ i.hj

theorem mapRows (a : ReachList b f xs) (v : ∀i,α i→β i)
    (R : (b.scan (fun i=>(xs i).length)).Computes t
      (fun i=>g i.i (v i.i ((xs i.i)[i.j]'i.hj)))) :
    ReachList b g (fun i=>(xs i).map (v i)) := by
  refine ⟨?_,a.small.mono fun i=>Nat.le_of_eq (List.length_map _)⟩
  simp only [asTab,List.length_map]
  apply Bench.tab a.length
  refine R.congr ?_
  intro i
  rw [values,dite_eq_left (by rw [List.length_map];exact i.hj),List.getElem_map]

#print axioms length
#print axioms read
#print axioms via
#print axioms ofRead
#print axioms empty
#print axioms one
#print axioms append
#print axioms mapRows
end ReachList
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {α β : ι→Type} {s t : Ty} {r : κ→ι}
  {f : ∀i,α i→s.Cell} {g : ∀i,β i→t.Cell} {xs ys : ∀i,List (α i)} {k : ι→Nat}
set_option maxHeartbeats 760000
set_option maxRecDepth 3800
noncomputable section
open Stage

namespace ReachList
theorem branch {P : ι→Prop} [∀i,Decidable (P i)] (test : Gate.Tests b P)
    (a : ReachList b f xs) (d : ReachList b f ys) :
    ReachList b f (fun i=>if P i then xs i else ys i) := by
  refine ⟨(PolyCan.branch (WordIn.dry test) d.code a.code).congr ?_,
    (a.small.add d.small).mono ?_⟩
  · intro i
    by_cases h : P i <;> simp [Gate.truth,h]
  · intro i
    split <;> omega

theorem accumulate (N : b.PolyWord k) (v : ∀i,Nat→List (α i)) (init : ∀i,v i 0=[])
    (cap : Small b.size (fun i=>(v i (k i)).length))
    (chunk : ∀i:During k,List (α i.i))
    (new : ReachList (b.scan k) (fun i=>f i.i) chunk)
    (before : Bool)
    (step : ∀i:During k,v i.i (i.j+1)=
      if before then chunk i++v i.i i.j else v i.i i.j++chunk i) :
    ReachList b f (fun i=>v i (k i)) := by
  let state i j := bag (f i) (v i j)
  refine ⟨Bench.loop (t:=.a s) N state ?_ ?_,cap⟩
  · exact (empty (b:=b) (f:=f)).code.congr fun i=>by simp only [state,init]
  let c := b.climbs k (.a s) state
  have p : c.PolyReads (b.scan k) id := .select (.climbs _ _ _) Can.second.fst
  have le (i:ι) (j z:Nat) (h:j≤z) (hz : z≤k i) : (v i j).length≤(v i z).length := by
    induction h with
    | refl=>exact Nat.le_refl _
    | step h ih=>
      rename_i z
      have u := step ⟨i,z,by omega⟩
      dsimp only at u
      specialize ih (by omega)
      rw [u]
      split <;> rw [List.length_append] <;> omega
  have acc : ReachList c (fun i=>f i.i) (fun i=>v i.i i.j) :=
    ⟨Can.second.snd,(cap.reindex During.i).mono fun i=>le _ _ _ (Nat.le_of_lt i.hj) (Nat.le_refl _)⟩
  have nxt := new.via p
  cases before
  · exact (acc.append nxt).code.congr fun i=>congrArg (bag (f i.i)) (step i).symm
  · exact (nxt.append acc).code.congr fun i=>congrArg (bag (f i.i)) (step i).symm

theorem filterRows (a : ReachList b f xs) (test : ∀i,α i→Bool)
    (Y : (b.scan (fun i=>(xs i).length)).PolyWord
      (fun i=>(test i.i ((xs i.i)[i.j]'i.hj)).toNat)) :
    ReachList b f (fun i=>(xs i).filter (test i)) := by
  let n i := (xs i).length
  let u (i : During n) := (xs i.i)[i.j]'i.hj
  have t : Gate.Tests (b.scan n) (fun i=>test i.i (u i)=true) := by
    refine Y.congr ?_
    intro i
    change (test i.i (u i)).toNat=Gate.truth (test i.i (u i)=true)
    cases test i.i (u i) <;>simp [Gate.truth]
  have d : ReachList (b.scan n) (fun i=>f i.i) (fun i=>[u i]) :=
    one ((a.via (.scan _ _)).read (scanIndex a.length) During.hj)
  let v i j := ((xs i).take j).filter (test i)
  have bound : Small b.size (fun i=>(v i (n i)).length) :=
    a.small.mono fun i=>by simp only [v,n,List.take_length];exact List.length_filter_le ..
  have r := accumulate a.length v (fun _=>rfl) bound _ (branch t d empty) false (by
    intro i
    simp only [v,List.take_succ_eq_append_getElem i.hj,List.filter_append,List.filter_cons,
      List.filter_nil,u,Bool.false_eq_true,ite_false])
  simpa only [v,n,List.take_length] using r

#print axioms branch
#print axioms accumulate
#print axioms filterRows
end ReachList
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {α : ι→Type} {s : Ty} {f : ∀i,α i→s.Cell} {xs ys : ∀i,List (α i)} {P : ι→Prop}

theorem byCode {x : ι→s.Cell} (test : Gate.Tests b P)
    (yes : (b.onlyWhere P).Computes s (fun i=>x i.val))
    (no : (b.onlyWhere (fun i=>¬P i)).Computes s (fun i=>x i.val)) : b.Computes s x := by
  apply PolyCan.testz (WordIn.dry test)
  · let u (i : {i // Gate.truth (P i)=0}) : {i // ¬P i} := ⟨i.val,by
      intro h; have g := i.property; simp [Gate.truth,h] at g⟩
    exact no.reindex u
  · let u (i : {i // Gate.truth (P i)≠0}) : {i // P i} := ⟨i.val,by
      apply Classical.byContradiction; intro h; have g := i.property; simp [Gate.truth,h] at g⟩
    exact yes.reindex u

namespace ReachList

theorem change (X : ReachList b f xs) (e : ∀i,xs i=ys i) : ReachList b f ys := by
  rw [← funext e]
  exact X

theorem cut (test : Gate.Tests b P)
    (yes : ReachList (b.onlyWhere P) (fun i=>f i.val) (fun i=>xs i.val))
    (no : ReachList (b.onlyWhere (fun i=>¬P i)) (fun i=>f i.val) (fun i=>xs i.val)) :
    ReachList b f xs := by
  refine ⟨byCode test yes.code no.code,?_⟩
  obtain ⟨u,U⟩ := yes.small
  obtain ⟨v,V0⟩ := no.small
  refine ⟨max u v,fun i=>?_⟩
  by_cases h : P i
  · exact Nat.le_trans (U ⟨i,h⟩) (Small.pow_mono_degree _ (Nat.le_max_left ..))
  · exact Nat.le_trans (V0 ⟨i,h⟩) (Small.pow_mono_degree _ (Nat.le_max_right ..))

theorem runs (N : b.PolyWord k) (v : ∀i,Nat→List (α i)) (init : ∀i,v i 0=[])
    (chunk : ∀i:During k,List (α i.i))
    (new : ReachList (b.scan k) (fun i=>f i.i) chunk)
    (before : Bool)
    (step : ∀i:During k,v i.i (i.j+1)=
      if before then chunk i++v i.i i.j else v i.i i.j++chunk i) :
    ReachList b f (fun i=>v i (k i)) := by
  apply accumulate N v init _ chunk new before step
  obtain ⟨z,hz⟩ := new.small
  refine (N.small.mul (Small.poly b.size z)).mono fun i=>?_
  suffices ∀ j,j≤k i → (v i j).length ≤ j * (b.size i+2)^z from this _ (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => simp [init]
  | succ j ih =>
    have p := step ⟨i,j,hj⟩
    have r : (chunk ⟨i,j,hj⟩).length ≤ (b.size i+2)^z := hz ⟨i,j,hj⟩
    dsimp only at p
    specialize ih (Nat.le_of_lt hj)
    rw [p,Nat.succ_mul]
    split <;> rw [List.length_append] <;> omega

theorem rangeFrom (N : b.PolyWord k) (start : ι→Nat) (v : ∀i,Nat→List (α i))
    (new : ReachList (b.scan k) (fun i=>f i.i) (fun i=>v i.i (start i.i+i.j))) :
    ReachList b f (fun i=>(List.range' (start i) (k i)).flatMap (v i)) := by
  refine runs N (fun i j=>(List.range' (start i) j).flatMap (v i)) (fun _=>rfl)
    _ new false ?_
  intro i
  rw [← List.range'_append,List.flatMap_append]
  simp

theorem rangeZero (N : b.PolyWord k) (v : ∀i,Nat→List (α i))
    (new : ReachList (b.scan k) (fun i=>f i.i) (fun i=>v i.i i.j)) :
    ReachList b f (fun i=>(List.range (k i)).flatMap (v i)) := by
  refine runs N (fun i j=>(List.range j).flatMap (v i)) (fun _=>rfl)
    _ new false ?_
  intro i
  rw [List.range_succ,List.flatMap_append]
  simp

#print axioms cut
#print axioms runs
#print axioms rangeFrom
#print axioms rangeZero
end ReachList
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

structure Work (b : Bench mode ι) (B : ι→Nat) (d : ι→Shelf F.K) (h : ι→Nat) : Prop where
  base : Gate.SetUp b B d h
  fields : ForestFields b d
  law : EventLaw (F:=F) mode

namespace Work
variable (a : Work b B d h)
include a

theorem via {c : Bench mode κ} {u : κ→ι} (r : c.PolyReads b u)
    (eq : c.size=(fun i=>b.size (u i))) :
    Work c (fun i=>B (u i)) (fun i=>d (u i)) (fun i=>h (u i)) :=
  ⟨a.base.via r eq,a.fields.via r eq,a.law⟩
theorem scan (n : ι→Nat) :
    Work (b.scan n) (fun i=>B i.i) (fun i=>d i.i) (fun i=>h i.i) :=
  a.via (.scan b n) rfl
theorem subset (P : ι→Prop) :
    Work (b.onlyWhere P) (fun i=>B i.val) (fun i=>d i.val) (fun i=>h i.val) :=
  a.via (.along b Subtype.val) rfl
theorem events : EventFactory b d := a.law a.base a.fields.coeff
theorem pages : b.PolyWord (fun i=>(d i).v.U) := a.base.geom.grid.input.pages.count
theorem guards : b.PolyWord (fun i=>(d i).v.G) := a.base.geom.grid.input.guard.count
theorem cap : b.PolyWord (fun i=>2^(d i).v.forest.pack.bits) := a.base.geom.grid.input.tree.cap
theorem stamp : b.PolyWord (fun i=>2^(16*(d i).v.m)) := a.base.geom.grid.input.stamp
theorem depth : b.PolyWord (fun i=>(d i).q.D) := boundD a.base
theorem tick : b.PolyWord (fun i=>ticks (d i).q) := (Gate.ofGeometry d a.base.geom).ticks
theorem mm : b.PolyWord (fun i=>(d i).v.m) := by
  refine ((a.guards.logarithm a.guards.small).div (.wc 56)).congr ?_
  intro i
  rw [Instance.G,Nat.log2_two_pow,Nat.mul_div_cancel_left _ (by decide)]
theorem mb : b.PolyWord (fun i=>2*(d i).v.b) := by
  exact (a.pages.logarithm a.pages.small).congr fun _=>Nat.log2_two_pow
theorem twoM : b.PolyWord (fun i=>2^(d i).v.m) :=
  a.mm.pow2 (a.stamp.small.mono fun _=>Nat.pow_le_pow_right (by decide) (by omega))
theorem delay : b.PolyWord (fun i=>56*(d i).v.m-9) :=
  ((WordIn.wc 56).mul a.mm).sub (.wc 9)
theorem goal : b.PolyWord (A0) := by
  have v := a.base.geom.grid.input
  have t := v.lower.add (.wc 1)
  refine ⟨(PolyCan.branch v.index.dry (Can.wc 0) t.dry).congr ?_,t.small.mono ?_⟩
  · intro i
    cases (d i).n <;> simp [Instance.barrier]
  · intro i
    cases (d i).n <;> simp [Instance.barrier]
theorem word (X : b.PolyWord k) (lt : ∀ i,k i < 2^(d i).v.forest.pack.bits) :
    b.PolyWord (fun i=>Score.word (d i).v.forest (k i)) :=
  a.base.geom.grid.input.tree.read (.along b id) X lt

#print axioms via
#print axioms events
#print axioms twoM
#print axioms goal
#print axioms word
end Work

abbrev BatchType (d : Shelf F.K) := d.v.Vertex × Event d.v.cells.Ids
abbrev Emits (b : Bench mode ι) (d : ι→Shelf F.K) (xs : ∀ i,List (BatchType (d i))) :=
  ReachList b (fun i=>wireFormat.pair (d i)) xs

abbrev Pos : Type := Home.Position × Nat
structure PosCode (b : Bench mode ι) (d : ι→Shelf F.K) (v : ι→Pos) : Prop where
  upper : b.PolyWord (fun i=>(v i).1.1)
  guard : b.PolyWord (fun i=>(v i).1.2)
  budget : b.PolyWord (fun i=>(v i).2)
  room : ∀ i,RoomPos (d i) (v i)

variable {v : ι→Pos}

theorem PosCode.via (p : PosCode b d v) {c : Bench mode κ} {u : κ→ι}
    (r : c.PolyReads b u) : PosCode c (fun i=>d (u i)) (fun i=>v (u i)) :=
  ⟨draw r p.upper,draw r p.guard,draw r p.budget,fun i=>p.room (u i)⟩

theorem PosCode.done (p : PosCode b d v) (a : Work b B d h) :
    Gate.Tests b (fun i=>(job (d i)).done (v i)=true) :=
  (Gate.Tests.le a.goal (a.depth.sub p.budget)).congr fun _=>⟨fun h=>decide_eq_true h,fun h=>_root_.of_decide_eq_true h⟩

#print axioms PosCode.via
#print axioms PosCode.done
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev ChoiceEntry (d : Shelf F.K) := d.v.cells.Ids × Home.Position
abbrev passRow (d : Shelf F.K) : BatchType d := ((none,0,0),.pass)
def selectRow (d : Shelf F.K) (v : Pos) (e : ChoiceEntry d) (deg : Nat) : BatchType d :=
  ((some ((e.2,v.2-deg),some (e.1,0)),0,0),.first e.1)
def propose (d : Shelf F.K) (v : Pos) (e : ChoiceEntry d) : List (BatchType d) :=
  let price0 := ((job d).entry e.1).word.degree
  if price0 ≤ v.2 then [selectRow d v e price0] else []
abbrev proposeUp (d : Shelf F.K) (v : Pos) (u : Nat) :=
  propose d v (.inl u,(u+1,0))
abbrev proposeGuard (d : Shelf F.K) (v : Pos) (u g : Nat)
    (e : (d.v.cells.slot u g).Edge) :=
  propose d v (.inr ⟨(u,g),e⟩,(u+1,g+1))
def proposeAll (d : Shelf F.K) (v : Pos) (u g : Nat) :=
  (d.v.cells.slot u g).edges.flatMap (proposeGuard d v u g)
def lowerMenu (d : Shelf F.K) (v : Pos) : List (BatchType d) :=
  if v.1.1=0 then [] else
    (List.range' v.1.2 (d.v.G-v.1.2)).flatMap (proposeAll d v (v.1.1-1))
def upperMenu (d : Shelf F.K) (v : Pos) :=
  (List.range' v.1.1 (d.v.U-v.1.1)).flatMap (proposeUp d v)
def doneMenu (d : Shelf F.K) (v : Pos) : List (BatchType d) :=
  if (job d).done v then [passRow d] else []

theorem optsEq (d : Shelf F.K) (v : Pos) :
    ((job d).opts v).map (fun e=>
      ((some (e.2,some (e.1,0)),0,0),Event.first e.1) : _ → BatchType d) =
      (d.v.home.choices v.1).flatMap (propose d v) := by
  unfold job Instance.program Home.program Program.budget
  dsimp only
  rw [List.map_flatMap]
  apply congrArg (fun f=>List.flatMap f (d.v.home.choices v.1))
  funext e
  unfold propose job Instance.program Home.program Program.budget
  dsimp only
  split <;> rfl

theorem menuEq (d : Shelf F.K) (v : Pos) : Tickets.decideAt (job d) v =
    doneMenu d v ++ (upperMenu d v ++ lowerMenu d v) := by
  rw [Tickets.decideAt,optsEq,Home.choices,List.flatMap_append,List.flatMap_map]
  obtain ⟨⟨_|u,g⟩,r⟩ := v
  · rfl
  · simp only [List.flatMap_assoc,lowerMenu,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    congr 2
    apply congrArg (fun f=>List.flatMap f (List.range' g (d.v.G-g)))
    funext y
    change (((d.v.cells.slot u y).edges.map fun e=>Sum.inr (α:=Nat)
      (Sigma.mk (u,y) e) : List d.v.cells.Ids).map _).flatMap _ = _
    rw [List.map_map,List.flatMap_map]
    rfl

#print axioms optsEq
#print axioms menuEq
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {v : ι→Pos}

theorem ticketRow {x : ∀ i,(d i).v.Vertex} {e : ∀i,Event (d i).v.cells.Ids}
    (X : b.Computes stateKind (fun i=>stateCell (d i) (x i)))
    (E : EventCan b d e) : Emits b d (fun i=>[(x i,e i)]) :=
  ReachList.one (X.pair E)

theorem idleRow (a : Work b B d h) : Emits b d (fun i=>[passRow (d i)]) := by
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  have I := Z.pair Z
  have K := Z.pair (Z.pair (Z.pair I))
  have P := Z.pair ((I.pair Z).pair (Z.pair (K.pair Z)))
  exact ticketRow (x:=fun _=>(none,0,0)) (P.pair (I.pair I)) a.events.pass

theorem doneRow (a : Work b B d h) (p : PosCode b d v) :
    Emits b d (fun i=>doneMenu (d i) (v i)) :=
  ReachList.branch (p.done a) (idleRow a) ReachList.empty

theorem buyRow (p : PosCode b d v) {e : ∀ i,ChoiceEntry (d i)}
    (X : b.PolyWord (fun i=>(e i).2.1)) (Y : b.PolyWord (fun i=>(e i).2.2))
    (I : b.Computes keyKind (fun i=>keyCell (d i) (e i).1))
    (D : b.PolyWord (fun i=>((job (d i)).entry (e i).1).word.degree))
    (E : EventCan b d (fun i=>.first (e i).1)) :
    Emits b d (fun i=>propose (d i) (v i) (e i)) := by
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  have A : b.Computes w (fun _=>1) := Can.wc 1
  have pi := (X.dry.pair Y.dry).pair (p.budget.sub D).dry
  have pc := A.pair (pi.pair (A.pair (I.pair Z)))
  have state := pc.pair ((Z.pair Z).pair (Z.pair Z))
  apply ReachList.branch (Gate.Tests.le D p.budget)
  · exact ReachList.one (state.pair E)
  · exact ReachList.empty

theorem buyUp (a : Work b B d h) (p : PosCode b d v)
    (X : b.PolyWord k) (lt : ∀ i,k i<(d i).v.U) :
    Emits b d (fun i=>proposeUp (d i) (v i) (k i)) := by
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  exact buyRow p (e:=fun i=>(.inl (k i),(k i+1,0)))
    (X.add (.wc 1)) (.wc 0) (Z.pair (X.dry.pair (Z.pair (Z.pair Z)))) a.stamp
    (a.events.upper X lt)

theorem buyAll (a : Work b B d h) (p : PosCode b d v) :
    Emits b d (fun i=>upperMenu (d i) (v i)) := by
  let n i := (d i).v.U - (v i).1.1
  have N := a.pages.sub p.upper
  refine ReachList.rangeFrom N (fun i=>(v i).1.1) (fun i=>proposeUp (d i) (v i)) ?_
  apply buyUp (a.scan n) (p.via (.scan b n))
    ((p.upper.transfer (.scan b n)).add (scanIndex N))
  intro i
  have u : i.j<(d i.i).v.U - (v i.i).1.1 := i.hj
  omega

#print axioms idleRow
#print axioms doneRow
#print axioms buyRow
#print axioms buyUp
#print axioms buyAll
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {P : ι→Prop}
theorem byWord (test : Gate.Tests b P)
    (yes : (b.onlyWhere P).PolyWord (fun i=>k i.val))
    (no : (b.onlyWhere (fun i=>¬P i)).PolyWord (fun i=>k i.val)) :
    b.PolyWord k := by
  refine ⟨byCode test yes.dry no.dry,?_⟩
  obtain ⟨u,U⟩ := yes.small
  obtain ⟨v,V0⟩ := no.small
  refine ⟨max u v,fun i=>?_⟩
  by_cases h : P i
  · exact Nat.le_trans (U ⟨i,h⟩) (Small.pow_mono_degree _ (Nat.le_max_left ..))
  · exact Nat.le_trans (V0 ⟨i,h⟩) (Small.pow_mono_degree _ (Nat.le_max_right ..))

abbrev Trace := List (Option Nat)
def peekAt (s : Trace) (k : Nat) := s[k]?.getD none
structure Head (b : Bench mode ι) (s : ι→Trace) (k : ι→Nat) : Prop where
  size : b.PolyWord (fun i=>(s i).length)
  mark : b.PolyWord (fun i=>(peekAt (s i) (k i)).isSome.toNat)
  index : b.PolyWord (fun i=>(peekAt (s i) (k i)).getD 0)

theorem Head.cut {s : ι→Trace} (test : Gate.Tests b P)
    (yes : Head (b.onlyWhere P) (fun i=>s i.val) (fun i=>k i.val))
    (no : Head (b.onlyWhere (fun i=>¬P i)) (fun i=>s i.val) (fun i=>k i.val)) :
    Head b s k :=
  ⟨byWord test yes.size no.size,byWord test yes.mark no.mark,byWord test yes.index no.index⟩

omit F in
theorem peekPad (m k : Nat) : peekAt (List.replicate m none) k = none := by
  by_cases h : k<m <;> simp [peekAt,h]

theorem Head.upper (N : b.PolyWord n) : Head b (fun i=>List.replicate (n i) none) k := by
  exact ⟨N.congr fun _=>List.length_replicate.symm,
    (WordIn.wc 0).congr fun _=>by rw [peekPad]; rfl,
    (WordIn.wc 0).congr fun _=>by rw [peekPad]; rfl⟩

theorem Head.before {s : ι→Trace} (h : ∀ i,k i<n i)
    (N : b.PolyWord n) (M : b.PolyWord (fun i=>(s i).length)) :
    Head b (fun i=>List.replicate (n i) none ++ s i) k := by
  have p (i:ι) : peekAt (List.replicate (n i) none ++ s i) (k i) = none := by
    rw [peekAt,List.getElem?_append_left (by simpa using h i)]
    exact peekPad ..
  exact ⟨(N.add M).congr fun _=>by simp,
    (WordIn.wc 0).congr fun _=>by rw [p]; rfl,
    (WordIn.wc 0).congr fun _=>by rw [p]; rfl⟩

theorem Head.after {s : ι→Trace} (h : ∀ i,n i≤k i)
    (N : b.PolyWord n) (tail : Head b s (fun i=>k i-n i)) :
    Head b (fun i=>List.replicate (n i) none ++ s i) k := by
  have p (i:ι) : peekAt (List.replicate (n i) none ++ s i) (k i) =
      peekAt (s i) (k i-n i) := by
    rw [peekAt,List.getElem?_append_right (by simpa using h i),List.length_replicate]
    rfl
  exact ⟨(N.add tail.size).congr fun _=>by simp,tail.mark.congr fun _=>by rw [p],
    tail.index.congr fun _=>by rw [p]⟩

theorem Head.beyond {s : ι→Trace} (lt : ∀ i,(s i).length≤k i)
    (M : b.PolyWord (fun i=>(s i).length)) : Head b s k := by
  have p (i:ι) : peekAt (s i) (k i) = none := by
    rw [peekAt,List.getElem?_eq_none (lt i)]
    rfl
  exact ⟨M,(WordIn.wc 0).congr fun _=>by rw [p]; rfl,
    (WordIn.wc 0).congr fun _=>by rw [p]; rfl⟩

#print axioms Head.cut
#print axioms Head.upper
#print axioms Head.before
#print axioms Head.after
#print axioms Head.beyond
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev track (d : Shelf F.K) (o x y : Nat) :=
  d.v.forest.trace o (d.v.forest.pack.get x) (d.v.forest.pack.get y)
structure TrackInputs (b : Bench mode ι) (d : ι→Shelf F.K) (o x y : ι→Nat) : Prop where
  ord : b.PolyWord o
  left : b.PolyWord x
  right : b.PolyWord y
  lt : ∀ i,x i < 2^(d i).v.forest.pack.bits
  rt : ∀ i,y i < 2^(d i).v.forest.pack.bits

namespace TrackInputs
variable {o x y : ι→Nat}
theorem via (p : TrackInputs b d o x y) {c : Bench mode κ} {u : κ→ι}
    (link : c.PolyReads b u) : TrackInputs c (fun i=>d (u i)) (fun i=>o (u i))
      (fun i=>x (u i)) (fun i=>y (u i)) :=
  ⟨draw link p.ord,draw link p.left,draw link p.right,fun i=>p.lt (u i),fun i=>p.rt (u i)⟩

theorem length (p : TrackInputs b d o x y) (a : Work b B d h) :
    b.PolyWord (fun i=>(track (d i) (o i) (x i) (y i)).length) :=
  (a.fields.trace (.along b id) rfl p.left p.right p.ord p.lt p.rt).1

theorem machine (p : TrackInputs b d o x y) (a : Work b B d h) (K : b.PolyWord k) :
    Head b (fun i=>track (d i) (o i) (x i) (y i)) k := by
  let s i := track (d i) (o i) (x i) (y i)
  let P i := k i < (s i).length
  have M := p.length a
  apply Head.cut (P:=P) (Gate.Tests.lt K M)
  · have z := p.via (.along b (Subtype.val (p:=P)))
    have w₀ := a.subset P
    have e := w₀.fields.trace (.along _ id) rfl z.left z.right z.ord z.lt z.rt
    have r := e.2 (draw (.along b Subtype.val) K) (fun i=>i.property)
    exact ⟨e.1,r.1,r.2⟩
  · exact Head.beyond (fun i=>Nat.le_of_not_gt i.property) (draw (.along b Subtype.val) M)

theorem padded (p : TrackInputs b d o x y) (a : Work b B d h) (K : b.PolyWord k) :
    Head b (fun i=>List.replicate (56*(d i).v.m-9) none ++ track (d i) (o i) (x i) (y i)) k := by
  let P i := k i < 56*(d i).v.m-9
  apply Head.cut (P:=P) (Gate.Tests.lt K a.delay)
  · exact Head.before (fun i=>i.property) (a.subset P).delay
      (draw (.along b Subtype.val) (p.length a))
  · let r := PolyReads.along b (Subtype.val (p:=fun i=>¬P i))
    exact Head.after (fun i=>Nat.le_of_not_gt i.property) (draw r a.delay)
      ((p.via r).machine (a.via r rfl) (draw r (K.sub a.delay)))

#print axioms length
#print axioms machine
#print axioms padded
end TrackInputs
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

structure Site (b : Bench mode ι) (d : ι→Shelf F.K) (x y : ι→Nat) : Prop where
  upper : b.PolyWord x
  guard : b.PolyWord y
  u : ∀ i,x i < (d i).v.U
  g : ∀ i,y i < (d i).v.G

structure TestPair (b : Bench mode ι) (d : ι→Shelf F.K) (x y k j : ι→Nat) : Prop
    extends Site b d x y where
  dst : b.PolyWord k
  src : b.PolyWord j
  kd : ∀ i,k i < 2^(d i).v.forest.pack.bits
  js : ∀ i,j i < 2^(d i).v.forest.pack.bits

variable {x y : ι→Nat} {v : ι→Pos}

theorem Site.via (p : Site b d x y) {c : Bench mode κ} {u : κ→ι} (r : c.PolyReads b u) :
    Site c (fun i=>d (u i)) (fun i=>x (u i)) (fun i=>y (u i)) :=
  ⟨draw r p.upper,draw r p.guard,fun i=>p.u (u i),fun i=>p.g (u i)⟩

theorem TestPair.via (p : TestPair b d x y k j) {c : Bench mode κ} {u : κ→ι}
    (r : c.PolyReads b u) :
    TestPair c (fun i=>d (u i)) (fun i=>x (u i)) (fun i=>y (u i))
      (fun i=>k (u i)) (fun i=>j (u i)) :=
  ⟨p.toSite.via r,draw r p.dst,draw r p.src,fun i=>p.kd (u i),fun i=>p.js (u i)⟩

theorem TestPair.diff (p : TestPair b d x y k j) (a : Work b B d h) :
    b.PolyWord (fun i=>Score.word (d i).v.forest (k i)-Score.word (d i).v.forest (j i)) :=
  (a.word p.dst p.kd).sub (a.word p.src p.js)

abbrev place (d : Shelf F.K) (x y : Nat) := d.v.cells.slot x y

theorem TestPair.fits (p : TestPair b d x y k j) (a : Work b B d h) :
    Gate.Tests b (fun i=>(place (d i) (x i) (y i)).fits (k i) (j i)=true) := by
  have tr : TrackInputs b d (fun i=>x i*(d i).v.G+y i) j k :=
    ⟨(p.upper.mul a.guards).add p.guard,p.src,p.dst,p.js,p.kd⟩
  have f := p.diff a
  have l := (a.delay.add (tr.length a)).add (.wc 1)
  have ok := (Gate.Tests.le a.twoM f).both (Gate.Tests.le l ((WordIn.wc 18).mul f))
  exact ok.congr fun _=>⟨fun h=>decide_eq_true h,fun h=>_root_.of_decide_eq_true h⟩

theorem TestPair.issue (p : TestPair b d x y k j) (a : Work b B d h)
    (vs : PosCode b d v) (ok : ∀ i,(place (d i) (x i) (y i)).fits (k i) (j i)=true) :
    Emits b d (fun i=>proposeGuard (d i) (v i) (x i) (y i) ⟨(k i,j i),ok i⟩) := by
  let e i : (place (d i) (x i) (y i)).Edge := ⟨(k i,j i),ok i⟩
  have E := a.events.guard p.upper p.guard p.u p.g e p.dst p.src p.kd p.js
  have ID := (Can.wc 1).pair (p.upper.dry.pair
    (p.guard.dry.pair (p.dst.dry.pair p.src.dry)))
  exact buyRow vs (e:=fun i=>(.inr ⟨(x i,y i),e i⟩,(x i+1,y i+1)))
    (p.upper.add (.wc 1)) (p.guard.add (.wc 1)) ID (p.diff a) E

def admission (d : Shelf F.K) (v : Pos) (x y k j : Nat) : List (BatchType d) :=
  if ok : (place d x y).fits k j then proposeGuard d v x y ⟨(k,j),ok⟩ else []

theorem TestPair.admitAt (p : TestPair b d x y k j) (a : Work b B d h)
    (vs : PosCode b d v) :
    Emits b d (fun i=>admission (d i) (v i) (x i) (y i) (k i) (j i)) := by
  let P i := (place (d i) (x i) (y i)).fits (k i) (j i)=true
  apply ReachList.cut (P:=P) (p.fits a)
  · let r := PolyReads.along b (Subtype.val (p:=P))
    exact ((p.via r).issue (a.subset P) (vs.via r) (fun i=>i.property)).change
      fun i=>by rw [admission,dite_eq_left i.property]
  · exact ReachList.empty.change fun i=>by rw [admission,dite_eq_right i.property]

#print axioms TestPair.fits
#print axioms TestPair.issue
#print axioms TestPair.admitAt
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {x y : ι→Nat} {v : ι→Pos}

def selections (d : Shelf F.K) (v : Pos) (x y k j : Nat) :=
  ((place d x y).line k j).flatMap (proposeGuard d v x y)

theorem selectionsNext (d : Shelf F.K) (v : Pos) (x y k j : Nat) :
    selections d v x y k (j+1) =
      admission d v x y k j ++ selections d v x y k j := by
  unfold selections admission
  rw [Slot.line]
  split <;> rfl

theorem Site.options (p : Site b d x y) (a : Work b B d h) (vs : PosCode b d v)
    (K : b.PolyWord k) (lt : ∀i,k i < 2^(d i).v.forest.pack.bits) :
    Emits b d (fun i=>selections (d i) (v i) (x i) (y i) (k i) (2^(d i).v.forest.pack.bits)) := by
  let n i := 2^(d i).v.forest.pack.bits
  let r := PolyReads.scan b n
  have u : TestPair (b.scan n) (fun i=>d i.i) (fun i=>x i.i) (fun i=>y i.i)
      (fun i=>k i.i) During.j :=
    ⟨p.via r,draw r K,scanIndex a.cap,fun i=>lt i.i,During.hj⟩
  exact ReachList.runs a.cap (fun i=>selections (d i) (v i) (x i) (y i) (k i))
    (fun _=>rfl) _ (u.admitAt (a.scan n) (vs.via r)) true (fun _=>selectionsNext ..)

theorem Site.proposals (p : Site b d x y) (a : Work b B d h) (vs : PosCode b d v) :
    Emits b d (fun i=>proposeAll (d i) (v i) (x i) (y i)) := by
  let n i := 2^(d i).v.forest.pack.bits
  let r := PolyReads.scan b n
  have new := (p.via r).options (a.scan n) (vs.via r) (scanIndex a.cap) During.hj
  exact (ReachList.rangeZero a.cap
    (fun i u=>selections (d i) (v i) (x i) (y i) u (n i)) new).change fun _=>by
      rw [proposeAll,Slot.edges,List.flatMap_assoc]; rfl

theorem lowerRows (a : Work b B d h) (p : PosCode b d v) (nonzero : ∀i,(v i).1.1≠0) :
    Emits b d (fun i=>lowerMenu (d i) (v i)) := by
  let n i := (d i).v.G-(v i).1.2
  let r := PolyReads.scan b n
  have N := a.guards.sub p.guard
  have t : Site (b.scan n) (fun i=>d i.i)
      (fun i=>(v i.i).1.1-1) (fun i=>(v i.i).1.2+i.j) := by
    refine ⟨draw r (p.upper.sub (.wc 1)),(draw r p.guard).add (scanIndex N),?_,?_⟩
    · intro i
      have m := (p.room i.i).1
      have q := nonzero i.i
      omega
    · intro i
      have m : i.j < (d i.i).v.G-(v i.i).1.2 := i.hj
      omega
  exact (ReachList.rangeFrom N (fun i=>(v i).1.2)
    (fun i=>proposeAll (d i) (v i) ((v i).1.1-1))
    (t.proposals (a.scan n) (p.via r))).change fun i=>by
      rw [lowerMenu,ite_eq_right (nonzero i)]

theorem choicesRows (a : Work b B d h) (p : PosCode b d v) :
    Emits b d (fun i=>lowerMenu (d i) (v i)) := by
  let P i := (v i).1.1=0
  apply ReachList.cut (P:=P) (Gate.Tests.eq p.upper (.wc 0))
  · exact ReachList.empty.change fun i=>by rw [lowerMenu,ite_eq_left i.property]
  · exact lowerRows (a.subset (fun i=>¬P i)) (p.via (.along b Subtype.val)) (fun i=>i.property)

theorem menuRows (a : Work b B d h) (p : PosCode b d v) :
    Emits b d (fun i=>Tickets.decideAt (job (d i)) (v i)) :=
  ((doneRow a p).append ((buyAll a p).append (choicesRows a p))).change fun _=>(menuEq _ _).symm

#print axioms selectionsNext
#print axioms Site.options
#print axioms Site.proposals
#print axioms lowerRows
#print axioms choicesRows
#print axioms menuRows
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

theorem fromUpper (d : Shelf F.K) (e : d.v.cells.Ids)
    (h : (keyCell d e).1=0) :
    (ticketsFor d).trace e = List.replicate (2*d.v.b) none := by
  rcases e with u|⟨⟨u,g⟩,e⟩
  · rfl
  · exact False.elim (Nat.one_ne_zero h)

theorem fromGuard (d : Shelf F.K) (e : d.v.cells.Ids)
    (room : RoomId d e) (h : (keyCell d e).1≠0) :
    let z := (keyCell d e).2
    z.1 < d.v.U ∧ z.2.1 < d.v.G ∧ z.2.2.1 < 2^d.v.forest.pack.bits ∧
    z.2.2.2 < 2^d.v.forest.pack.bits ∧
    (ticketsFor d).trace e = List.replicate (56*d.v.m-9) none ++
      track d (z.1*d.v.G+z.2.1) z.2.2.2 z.2.2.1 := by
  rcases e with u|⟨⟨u,g⟩,e⟩
  · exact False.elim (h rfl)
  · exact ⟨room.1,room.2.1,room.2.2.1,room.2.2.2,rfl⟩

theorem readKey (a : Work b B d h) {e : ∀i,(d i).v.cells.Ids}
    (E : b.Computes keyKind (fun i=>keyCell (d i) (e i)))
    (room : ∀ i,RoomId (d i) (e i)) (K : b.PolyWord k) :
    Head b (fun i=>(ticketsFor (d i)).trace (e i)) k := by
  let P i := (keyCell (d i) (e i)).1=0
  apply Head.cut (P:=P) (testWord b E.fst (Can.wc 0))
  · have eq := funext (fun i : {i // P i}=>fromUpper (d i.val) (e i.val) i.property)
    rw [eq]
    exact Head.upper (a.subset P).mb
  · let O := fun i=>¬P i
    let r := PolyReads.along b (Subtype.val (p:=O))
    have w₀ := a.subset O
    have X := pull r E.snd
    have H := fun i : {i//O i}=>fromGuard (d i.val) (e i.val) (room i.val) i.property
    have A : (b.onlyWhere O).PolyWord (fun i=>(keyCell (d i.val) (e i.val)).2.1) :=
      ⟨X.fst,w₀.pages.small.mono fun i=>Nat.le_of_lt (H i).1⟩
    have G : (b.onlyWhere O).PolyWord (fun i=>(keyCell (d i.val) (e i.val)).2.2.1) :=
      ⟨X.snd.fst,w₀.guards.small.mono fun i=>Nat.le_of_lt (H i).2.1⟩
    have L := fun i=>(H i).2.2.2.1
    have R := fun i=>(H i).2.2.1
    let z i := (keyCell (d i) (e i)).2.2.2
    have tr : TrackInputs (b.onlyWhere O) (fun i=>d i.val)
        (fun i=>(keyCell (d i.val) (e i.val)).2.1*(d i.val).v.G+
          (keyCell (d i.val) (e i.val)).2.2.1)
        (fun i=>(z i.val).2) (fun i=>(z i.val).1) :=
      ⟨(A.mul w₀.guards).add G,⟨X.snd.snd.snd,w₀.cap.small.mono fun i=>Nat.le_of_lt (L i)⟩,
        ⟨X.snd.snd.fst,w₀.cap.small.mono fun i=>Nat.le_of_lt (R i)⟩,L,R⟩
    rw [funext (fun i=>(H i).2.2.2.2)]
    exact tr.padded w₀ (draw r K)

#print axioms fromGuard
#print axioms readKey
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

abbrev halt (d : Shelf F.K) (x : d.v.Vertex) :=
  (d.v.clock d.q (d.v.barrier d.low d.n)).stop x

structure Response (b : Bench mode ι) (d : ι→Shelf F.K) (x : ∀i,(d i).v.Vertex) : Prop where
  stop : b.PolyWord (fun i=>(halt (d i) (x i)).toNat)
  list : Emits b d (fun i=>fire (d i) (x i))

theorem Response.cut {P : ι→Prop} {x : ∀i,(d i).v.Vertex} (test : Gate.Tests b P)
    (yes : Response (b.onlyWhere P) (fun i=>d i.val) (fun i=>x i.val))
    (no : Response (b.onlyWhere (fun i=>¬P i)) (fun i=>d i.val) (fun i=>x i.val)) :
    Response b d x :=
  ⟨byWord test yes.stop no.stop,ReachList.cut test yes.list no.list⟩

structure Prompt (b : Bench mode ι) (d : ι→Shelf F.K) (x : ∀i,(d i).v.Vertex) : Prop where
  state : b.Computes stateKind (fun i=>stateCell (d i) (x i))
  limit : ∀ i,∃ t,t≤ticks (d i).q ∧ Room (d i) t (x i)

theorem Prompt.via {x : ∀i,(d i).v.Vertex} (p : Prompt b d x) {c : Bench mode κ} {u : κ→ι}
    (r : c.PolyReads b u) : Prompt c (fun i=>d (u i)) (fun i=>x (u i)) :=
  ⟨pull r p.state,fun i=>p.limit (u i)⟩

structure AnswerLaw [F : Venue] (mode : Bool) : Prop where
  ready : ∀ {ι : Type} {b : Bench mode ι} {B h : ι→Nat} {d : ι→Shelf F.K},
    Work b B d h → ∀ (v : ι→Pos) (z l : ι→Int),
    Prompt b d (fun i=>(some (v i,none),z i,l i)) →
    Response b d (fun i=>(some (v i,none),z i,l i))
  active : ∀ {ι : Type} {b : Bench mode ι} {B h : ι→Nat} {d : ι→Shelf F.K},
    Work b B d h → ∀ (v : ι→Pos) (e : ∀i,(d i).v.cells.Ids) (k : ι→Nat) (z l : ι→Int),
    Prompt b d (fun i=>(some (v i,some (e i,k i)),z i,l i)) →
    Response b d (fun i=>(some (v i,some (e i,k i)),z i,l i))

#print axioms Response.cut
#print axioms Prompt.via
#print axioms AnswerLaw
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

structure SumCode (b : Bench mode ι) (z : ι→Int) : Prop where
  pos : b.PolyWord (fun i=>(z i).toNat)
  neg : b.PolyWord (fun i=>(-(z i)).toNat)

variable {v : ι→Pos} {e : ∀ i,(d i).v.cells.Ids} {z l : ι→Int}

omit F in
theorem valInc (z : Int) : (z.toNat + (if (-z).toNat<1 then 1 else 0),(-z).toNat-1) =
    intCell (z+1) := by
  unfold intCell; rw [Prod.mk.injEq]; split <;> omega

omit F in
theorem valDec (z : Int) : (z.toNat-1,(-z).toNat+(if z.toNat<1 then 1 else 0)) =
    intCell (z-1) := by
  unfold intCell; rw [Prod.mk.injEq]; split <;> omega

theorem SumCode.inc (Z : SumCode b z) : b.Computes intKind (fun i=>intCell (z i + 1)) := by
  have c := Z.pos.add (Z.neg.cmp (.wc 1))
  refine (c.dry.pair (Z.neg.sub (.wc 1)).dry).congr ?_
  exact fun i=>valInc (z i)

theorem SumCode.dec (Z : SumCode b z) : b.Computes intKind (fun i=>intCell (z i - 1)) := by
  have c := Z.neg.add (Z.pos.cmp (.wc 1))
  refine ((Z.pos.sub (.wc 1)).dry.pair c.dry).congr ?_
  exact fun i=>valDec (z i)

theorem SumCode.eqz (Z : SumCode b z) : Gate.Tests b (fun i=>z i=0) :=
  (Gate.Tests.eq Z.pos Z.neg).congr fun _=>by omega

abbrev atPC (d : Shelf F.K) (v : Pos) (e : d.v.cells.Ids) (k : Nat) :=
  some (v,some (e,k))

structure InFlight (b : Bench mode ι) (d : ι→Shelf F.K) (v : ι→Pos)
    (e : ∀ i,(d i).v.cells.Ids) (k : ι→Nat) (z l : ι→Int) : Prop where
  pos : PosCode b d v
  key : b.Computes keyKind (fun i=>keyCell (d i) (e i))
  fit : ∀ i,RoomId (d i) (e i)
  off : b.PolyWord k
  acc : SumCode b z
  last : SumCode b l

theorem InFlight.via (f : InFlight b d v e k z l) {c : Bench mode κ} {u : κ→ι}
    (r : c.PolyReads b u) :
    InFlight c (fun i=>d (u i)) (fun i=>v (u i)) (fun i=>e (u i))
      (fun i=>k (u i)) (fun i=>z (u i)) (fun i=>l (u i)) :=
  ⟨f.pos.via r,pull r f.key,fun i=>f.fit (u i),draw r f.off,
    ⟨draw r f.acc.pos,draw r f.acc.neg⟩,⟨draw r f.last.pos,draw r f.last.neg⟩⟩

theorem posInput (a : Work b B d h) (p : b.Computes posKind v)
    (r : ∀ i,RoomPos (d i) (v i)) : PosCode b d v :=
  ⟨⟨p.fst.fst,a.pages.small.mono fun i=>(r i).1⟩,
   ⟨p.fst.snd,a.guards.small.mono fun i=>(r i).2.1⟩,
   ⟨p.snd,a.depth.small.mono fun i=>(r i).2.2⟩,r⟩

theorem toFlight (a : Work b B d h)
    (p : Prompt b d (fun i=>(atPC (d i) (v i) (e i) (k i),z i,l i))) :
    InFlight b d v e k z l := by
  have r (i:ι) : RoomPos (d i) (v i) ∧ RoomId (d i) (e i) ∧
      k i ≤ ticks (d i).q ∧
      (z i).toNat ≤ ticks (d i).q ∧ (-(z i)).toNat ≤ ticks (d i).q ∧
      (l i).toNat ≤ ticks (d i).q ∧ (-(l i)).toNat ≤ ticks (d i).q := by
    obtain ⟨t,ht,H⟩ := p.limit i
    obtain ⟨⟨P,E,S⟩,M⟩ := H
    dsimp only at M
    exact ⟨P,E,Nat.le_trans S ht,by omega⟩
  have pc := p.state.fst.snd
  have W := p.state.snd
  have T := a.tick.small
  exact ⟨posInput a pc.fst (fun i=>(r i).1),pc.snd.snd.fst,
    fun i=>(r i).2.1,⟨pc.snd.snd.snd,T.mono (fun i=>(r i).2.2.1)⟩,
    ⟨⟨W.fst.fst,T.mono (fun i=>(r i).2.2.2.1)⟩,⟨W.fst.snd,T.mono (fun i=>(r i).2.2.2.2.1)⟩⟩,
    ⟨⟨W.snd.fst,T.mono (fun i=>(r i).2.2.2.2.2.1)⟩,⟨W.snd.snd,T.mono (fun i=>(r i).2.2.2.2.2.2)⟩⟩⟩

#print axioms SumCode.inc
#print axioms SumCode.dec
#print axioms SumCode.eqz
#print axioms InFlight.via
#print axioms toFlight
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

def voteRows (d : Shelf F.K) (v : Pos) (e : d.v.cells.Ids) (k : Nat) (z l : Int) (j : Nat) :
    List (BatchType d) :=
  [((atPC d v e k,z+1,1),.vote j true),((atPC d v e k,z-1,-1),.vote j false)] ++
    if z=0 then [((atPC d v e (k+1),0,0),.complete j l)] else []

def shiftRow (d : Shelf F.K) (v : Pos) (e : d.v.cells.Ids) (k : Nat) : BatchType d :=
  ((atPC d v e (k+1),0,0),.blank)

variable {v : ι→Pos} {e : ∀ i,(d i).v.cells.Ids} {z l : ι→Int}

namespace InFlight
theorem advance (f : InFlight b d v e k z l) {m : ι→Nat} (M : b.PolyWord m) :
    b.Computes pcKind (fun i=>pcCell (d i) (atPC (d i) (v i) (e i) (m i))) := by
  have one : b.Computes w (fun _=>1) := Can.wc 1
  have p := (f.pos.upper.dry.pair f.pos.guard.dry).pair f.pos.budget.dry
  exact one.pair (p.pair (one.pair (f.key.pair M.dry)))

theorem clear (f : InFlight b d v e k z l) :
    b.Computes stateKind
      (fun i=>stateCell (d i) (atPC (d i) (v i) (e i) (k i+1),0,0)) := by
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  exact (f.advance (f.off.add (.wc 1))).pair ((Z.pair Z).pair (Z.pair Z))

theorem blank (f : InFlight b d v e k z l) (a : Work b B d h) :
    Emits b d (fun i=>[shiftRow (d i) (v i) (e i) (k i)]) :=
  ticketRow f.clear a.events.blank

theorem votes (f : InFlight b d v e k z l) (a : Work b B d h) (J : b.PolyWord j) :
    Emits b d (fun i=>voteRows (d i) (v i) (e i) (k i) (z i) (l i) (j i)) := by
  have pc := f.advance f.off
  have pos : b.Computes intKind (fun _=>intCell 1) := (Can.wc 1).pair (Can.wc 0)
  have neg : b.Computes intKind (fun _=>intCell (-1)) := (Can.wc 0).pair (Can.wc 1)
  have left := ticketRow (x:=fun i=>(atPC (d i) (v i) (e i) (k i),z i+1,1))
    (pc.pair (f.acc.inc.pair pos)) (a.events.vote J true)
  have right := ticketRow (x:=fun i=>(atPC (d i) (v i) (e i) (k i),z i-1,-1))
    (pc.pair (f.acc.dec.pair neg)) (a.events.vote J false)
  have tail := ticketRow f.clear (a.events.complete J f.last.pos f.last.neg)
  exact (left.append right).append (ReachList.branch f.acc.eqz tail ReachList.empty)
end InFlight

theorem haltPC (d : Shelf F.K) (v : Pos) (e : d.v.cells.Ids) (k : Nat) (z l : Int) :
    halt d (atPC d v e k,z,l) =
      if k < ((ticketsFor d).trace e).length then false else (job d).done v := by
  change ((job d).compile d.q d.v.L).stop (atPC d v e k,z,l) = _
  simp only [Menu.stop,Program.compile,Program.node,(ticketsFor d).exact,
    emit,← List.map_drop]
  cases h : ((ticketsFor d).trace e).drop k with
  | nil =>
    rw [ite_eq_right (Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h))]
    rfl
  | cons o xs =>
    have lt : k < ((ticketsFor d).trace e).length := by
      have a := congrArg List.length h
      rw [List.length_drop,List.length_cons] at a
      omega
    rw [ite_eq_left lt]
    cases o <;> rfl

#print axioms InFlight.votes
#print axioms InFlight.blank
#print axioms haltPC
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

theorem firePC (d : Shelf F.K) (v : Pos) (e : d.v.cells.Ids) (k : Nat) (z l : Int) :
    let s := (ticketsFor d).trace e
    fire d (atPC d v e k,z,l) =
      if k < s.length then
        if (peekAt s k).isSome then voteRows d v e k z l ((peekAt s k).getD 0)
        else [shiftRow d v e k]
      else Tickets.decideAt (job d) v := by
  intro s
  change (ticketsFor d).dispatch (some (v,some (e,k)),z,l) = _
  rw [Tickets.dispatch]
  have g : peekAt s k = (s.drop k).head?.getD none := by
    rw [List.head?_drop]; rfl
  rw [g]
  unfold s
  cases h : ((ticketsFor d).trace e).drop k with
  | nil =>
    rw [ite_eq_right (Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h))]
  | cons o xs =>
    have lt : k < ((ticketsFor d).trace e).length := by
      have a := congrArg List.length h
      rw [List.length_drop,List.length_cons] at a
      omega
    rw [ite_eq_left lt]
    cases o <;> rfl

variable {v : ι→Pos} {e : ∀ i,(d i).v.cells.Ids} {z l : ι→Int}

theorem boolTest {u : ι→Bool} (h : b.PolyWord (fun i=>(u i).toNat)) :
    Gate.Tests b (fun i=>u i=true) := by
  refine h.congr ?_
  intro i
  change (u i).toNat = Gate.truth (u i=true)
  cases u i <;> simp [Gate.truth]

theorem testNat {u : ι→Bool} (h : Gate.Tests b (fun i=>u i=true)) :
    b.PolyWord (fun i=>(u i).toNat) := by
  refine WordIn.congr h ?_
  intro i
  change Gate.truth (u i=true) = (u i).toNat
  cases u i <;> simp [Gate.truth]

theorem InFlight.play (f : InFlight b d v e k z l) (a : Work b B d h) :
    Response b d (fun i=>(atPC (d i) (v i) (e i) (k i),z i,l i)) := by
  have s := readKey a f.key f.fit f.off
  have n := Gate.Tests.lt f.off s.size
  have vote := f.votes a s.index
  have mark := boolTest s.mark
  have run := ReachList.branch mark vote (f.blank a)
  have done := f.pos.done a
  constructor
  · apply testNat
    refine (n.neg.both done).congr ?_
    intro i
    rw [haltPC]
    split <;> simp_all only [Bool.false_eq_true,false_and,not_true_eq_false,not_false_eq_true,
      true_and]
  · exact (ReachList.branch n run (menuRows a f.pos)).change fun _=>(firePC ..).symm

theorem readyState (a : Work b B d h)
    (p : Prompt b d (fun i=>(some (v i,none),z i,l i))) :
    Response b d (fun i=>(some (v i,none),z i,l i)) := by
  have g : PosCode b d v := posInput a p.state.fst.snd.fst (by
    intro i
    obtain ⟨_,_,u⟩ := p.limit i
    exact u.1)
  exact ⟨testNat (g.done a),menuRows a g⟩

#print axioms firePC
#print axioms InFlight.play
#print axioms readyState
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

theorem answerLaw : AnswerLaw (F:=F) mode where
  ready a _ _ _ p := readyState a p
  active a _ _ _ _ _ p := (toFlight a p).play a

#print axioms answerLaw
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {α β : ι→Type} {s t : Ty} {r : κ→ι}
  {f : ∀i,α i→s.Cell} {g : ∀i,β i→t.Cell} {xs ys : ∀i,List (α i)} {k : ι→Nat}
set_option maxHeartbeats 760000
set_option maxRecDepth 3800
noncomputable section
open Stage

namespace ReachList
theorem noLater (a : ReachList b f xs) (K : b.PolyWord k)
    (lt : ∀i,k i<(xs i).length)
    (cmp : let n i := (xs i).length
      Gate.Tests (b.scan n)
        (fun i=>((xs i.i)[k i.i]'(lt i.i))=((xs i.i)[i.j]'i.hj))) :
    Gate.Tests b (fun i=>((xs i)[k i]'(lt i))∉(xs i).drop (k i+1)) := by
  let n i := (xs i).length
  let x i := (xs i)[k i]'(lt i)
  let P i j := k i<j → (xs i)[j]?≠some (x i)
  have d : Gate.Tests (b.scan n) (fun i=>P i.i i.j) := by
    have T : (b.scan n).PolyWord (fun i=>k i.i) := Bench.draw (.scan _ _) K
    refine ((Gate.Tests.lt T (scanIndex a.length)).both cmp).neg.congr ?_
    intro i
    unfold P x
    rw [List.getElem?_eq_getElem i.hj]
    grind
  refine (Gate.Tests.upto (W:=P) a.length d).congr ?_
  intro i
  change (∀j,j<n i → P i j) ↔ x i ∉ (xs i).drop (k i+1)
  constructor
  · intro h e
    obtain ⟨r,hr,eq⟩ := List.mem_iff_getElem.mp e
    rw [List.length_drop] at hr
    rw [List.getElem_drop] at eq
    have u : k i+1+r<(xs i).length := by omega
    exact h _ u (by omega) (by rw [List.getElem?_eq_getElem u,eq])
  · intro h j hj u eq
    have t : j-(k i+1)<((xs i).drop (k i+1)).length := by
      rw [List.length_drop];unfold n at hj;omega
    apply h
    exact List.mem_iff_getElem.mpr ⟨_,t,by
      simp only [List.getElem_drop,Nat.add_sub_of_le u]
      exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans eq)⟩

section
variable {A : Type} [BEq A] [LawfulBEq A]

def seek (xs : List A) (x : A) (j : Nat) :=
  let k := xs.length-j
  k + (xs.drop k).idxOf x

omit F in
theorem seekStep (xs : List A) (x : A) (j : Nat) (hj : j<xs.length) :
    let k := xs.length-(j+1)
    let y := xs[k]'(by omega)
    (if Gate.truth (y=x)=0 then seek xs x j else k) = seek xs x (j+1) := by
  intro k y
  have hk : k<xs.length := by unfold k;omega
  have eq : xs.length-j = k+1 := by unfold k;omega
  unfold seek
  rw [eq]
  change (if Gate.truth (y=x)=0 then k+1+(xs.drop (k+1)).idxOf x else k) = k+(xs.drop k).idxOf x
  rw [List.drop_eq_getElem_cons hk]
  by_cases h : y=x
  · simp [Gate.truth,h,show xs[k]=x from h]
  · simp [Gate.truth,h,List.idxOf_cons,show xs[k]≠x from h,Nat.add_assoc,Nat.add_comm]
    ac_rfl
end

theorem find [∀i,BEq (α i)] [∀i,LawfulBEq (α i)] (a : ReachList b f xs) (x : ∀i,α i)
    (cmp : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι},c.PolyReads b u →
      c.size=(fun i=>b.size (u i)) → ∀y:∀i,α (u i), (∀i,y i∈xs (u i)) →
      c.Computes s (fun i=>f (u i) (y i)) → Gate.Tests c (fun i=>y i=x (u i))) :
    b.PolyWord (fun i=>(xs i).idxOf (x i)) := by
  let n i := (xs i).length
  let st i j := seek (xs i) (x i) j
  have start : b.Computes w (fun i=>st i 0) :=
    a.length.dry.congr fun i=>by simp [st,seek]
  let c := b.climbs n w st
  have p : c.PolyReads b During.i := .climbs _ _ _
  have J := Bench.climbIndex (t:=w) a.length st
  let z (i : During n) := n i.i-(i.j+1)
  have K : c.PolyWord z := (draw p a.length).sub (J.add (.wc 1))
  have ht (i:During n) : z i < n i.i := by unfold z;have := i.hj;omega
  have read := (a.via p).read K ht
  have eq := cmp p rfl _ (fun i=>List.getElem_mem (ht i)) read
  have next := PolyCan.branch (WordIn.dry eq) (PolyMoves.token (t:=w) b n b.size st) K.dry
  have out := Bench.loop (t:=w) a.length st start
    (next.congr fun i=>seekStep _ _ _ i.hj)
  exact ⟨out.congr (fun i=>by simp [st,seek]),a.small.mono fun _=>List.idxOf_le_length⟩

#print axioms noLater
#print axioms seekStep
#print axioms find
end ReachList
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 880000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec

abbrev raw (d : Shelf F.K) (t : Nat) := d.v.rawLinks d.q (d.v.barrier d.low d.n) t
abbrev localEdges (d : Shelf F.K) (x : d.v.Vertex) : List d.v.Incidence :=
  (fire d x).map (fun e=>⟨x,e.1,e.2⟩)
abbrev positions (d : Shelf F.K) (t : Nat) := (front d t).map (Prod.mk t)
def record (d : Shelf F.K) (n : Nat) := (List.range n).flatMap (positions d)

theorem addRecord (d : Shelf F.K) (n : Nat) :
    record d (n+1)=record d n++positions d n := by
  rw [record,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem fullRecord (d : Shelf F.K) :
    record d (Shared.ticks d.q+1)=ledger d := rfl

theorem frontierBound (d : Shelf F.K) (t : Nat) (lt : t≤Shared.ticks d.q) :
    (front d t).length≤(ledger d).length := by
  suffices ∀k,t≤k → (front d t).length≤(record d (k+1)).length from this _ lt
  intro k h
  induction h with
  | refl=>rw [addRecord,List.length_append,positions,List.length_map];exact Nat.le_add_left ..
  | step h ih=>rw [addRecord,List.length_append];exact Nat.le_trans ih (Nat.le_add_right ..)

theorem frontierStep (d : Shelf F.K) (t : Nat) (lt : t<Shared.ticks d.q) :
    front d (t+1)=(raw d t).map Graph.Paths.Edge.dst := by
  have a := (d.v.tags d.q (d.v.barrier d.low d.n)).literal d.q d.v.L (d.v.ρ d.q) (d.v.z d.q) t lt
  rw [front,Graph.Paths.layer,Instance.clock,←a,List.map_map]
  rfl

theorem rawBound (d : Shelf F.K) (t : Nat) (lt : t<Shared.ticks d.q) :
    (raw d t).length≤(ledger d).length := by
  have h := frontierBound d (t+1) lt
  rw [frontierStep d t lt,List.length_map] at h
  exact h

theorem outBound (d : Shelf F.K) (t : Nat) (lt : t<Shared.ticks d.q)
    (x : d.v.Vertex) (live : x∈front d t) : (fire d x).length≤(ledger d).length := by
  have u := EntryClock.lookup Graph.Paths.Edge.src (localEdges d) (by
    intro y e h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    rfl) (front d t) x
  rw [ite_eq_left live] at u
  have le : (localEdges d x).length ≤ (raw d t).length := by
    rw [←u]
    exact List.length_filter_le ..
  rw [localEdges,List.length_map] at le
  exact Nat.le_trans le (rawBound d t lt)

theorem rawSeen (d : Shelf F.K) (t : Nat) (lt : t<Shared.ticks d.q)
    (e : d.v.Incidence) (h : e∈raw d t) :
    (t,e.src)∈ledger d ∧ (t+1,e.dst)∈ledger d :=
  (d.v.tags d.q (d.v.barrier d.low d.n)).numbered d.q d.v.L (d.v.ρ d.q) (d.v.z d.q) t lt e h

open Classical in
theorem laterFree (d : Shelf F.K) (t : Nat) (j : Nat) (hj : j<(front d t).length) :
    let x := (front d t)[j]
    let rest := (front d t).drop (j+1)
    let step := if x∉rest then localEdges d x else []
    EntryClock.gather (localEdges d) ((front d t).drop j)=
      step++EntryClock.gather (localEdges d) rest := by
  rw [List.drop_eq_getElem_cons hj,EntryClock.gather]
  split <;> simp_all

#print axioms addRecord
#print axioms fullRecord
#print axioms frontierBound
#print axioms frontierStep
#print axioms rawBound
#print axioms outBound
#print axioms rawSeen
#print axioms laterFree
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 880000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}

abbrev Format.edge (f : Format (F:=F)) (d : Shelf F.K)
    (e : d.v.Incidence) : (p f.st (p f.st f.ev)).Cell :=
  (f.state d e.src,f.state d e.dst,f.event d e.weight)

abbrev Format.point (f : Format (F:=F)) (d : Shelf F.K)
    (x : Nat × d.v.Vertex) : (p w f.st).Cell := (x.1,f.state d x.2)

theorem ClockBook.via (a : ClockBook f b d) (l : c.PolyReads b u)
    (e : c.size=(fun i=>b.size (u i))) : ClockBook f c (fun i=>d (u i)) := by
  refine ⟨Bench.pull l a.seed,?_,?_,?_,?_⟩
  · intro μ q r p eq;exact a.equal (p.next l) (by rw [eq,e])
  · intro μ q r p eq;exact a.dispatch (p.next l) (by rw [eq,e])
  · intro μ q r p eq;exact a.stop (p.next l) (by rw [eq,e])
  · intro μ q r p eq;exact a.weight (p.next l) (by rw [eq,e])

structure Reached (f : Format (F:=F)) (b : Bench mode ι) (d : ι→Shelf F.K) : Prop where
  book : ClockBook f b d
  info : Gate.Meta b (fun i=>(d i).q)
  size : Small b.size (fun i=>(ledger (d i)).length)

namespace Reached
variable (a : Reached f b d)
include a

theorem via (l : c.PolyReads b u) (e : c.size=(fun i=>b.size (u i))) :
    Reached f c (fun i=>d (u i)) :=
  ⟨a.book.via l e,a.info.via l,(a.size.reindex u).trans l.size⟩

theorem produce (J : b.PolyWord (fun i=>(j i).val)) (x : ∀i,(d i).v.Vertex)
    (live : ∀i,x i∈front (d i) (j i)) (X : b.Computes f.st (fun i=>f.state (d i) (x i))) :
    ReachList b (fun i=>f.edge (d i)) (fun i=>localEdges (d i) (x i)) := by
  let xs i := fire (d i) (x i)
  have q : ReachList b (fun i=>f.pair (d i)) xs :=
    ⟨a.book.dispatch (.along b id) rfl j J x live X,
     a.size.mono fun i=>outBound _ _ (j i).isLt _ (live i)⟩
  let n i := (xs i).length
  have p := PolyReads.scan b n
  exact q.mapRows (g:=fun i=>f.edge (d i)) (fun i e=>⟨x i,e.1,e.2⟩)
    ((Bench.pull p X).pair ((q.via p).read (scanIndex q.length) During.hj))

theorem uniqueAt (xs : ReachList b (fun i=>f.state (d i)) (fun i=>front (d i) (j i)))
    (T : b.PolyWord t) (lt : ∀i,t i<(front (d i) (j i)).length) :
    Gate.Tests b (fun i=>((front (d i) (j i))[t i]'(lt i))∉(front (d i) (j i)).drop (t i+1)) := by
  let n i := (front (d i) (j i)).length
  have p := PolyReads.scan b n
  let x (i:During n) := (front (d i.i) (j i.i))[t i.i]'(lt i.i)
  let y (i:During n) := (front (d i.i) (j i.i))[i.j]'i.hj
  refine xs.noLater T lt (a.book.equal p rfl x y ?_ ?_
    (Bench.pull p (xs.read T lt)) ((xs.via p).read (scanIndex xs.length) During.hj))
  · exact fun i=>⟨(j i.i).val,included (Nat.le_of_lt (j i.i).isLt) (List.getElem_mem (lt i.i))⟩
  · exact fun i=>⟨(j i.i).val,included (Nat.le_of_lt (j i.i).isLt) (List.getElem_mem i.hj)⟩

#print axioms via
#print axioms produce
#print axioms uniqueAt
end Reached
#print axioms ClockBook.via
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}

namespace Reached
variable (a : Reached f b d)
include a

theorem generated (J : b.PolyWord (fun i=>(j i).val))
    (xs : ReachList b (fun i=>f.state (d i)) (fun i=>front (d i) (j i))) :
    ReachList b (fun i=>f.edge (d i)) (fun i=>raw (d i) (j i)) := by
  classical
  let v i := front (d i) (j i)
  let n i := (v i).length
  let x (i:During n) := n i.i-(i.j+1)
  have p := PolyReads.scan b n
  have K : (b.scan n).PolyWord x := (draw p xs.length).sub ((scanIndex xs.length).add (.wc 1))
  have hx (i:During n) : x i<n i.i := by unfold x;have := i.hj;omega
  let state (i:During n) := (v i.i)[x i]'(hx i)
  have r := a.via p rfl
  have live (i:During n) : state i∈v i.i := List.getElem_mem _
  have e := r.produce (j:=fun i : During n=>j i.i) (draw p J) state live ((xs.via p).read K hx)
  have special := r.uniqueAt (j:=fun i : During n=>j i.i) (xs.via p) K hx
  have chunk := ReachList.branch special e ReachList.empty
  let walk i l := EntryClock.gather (localEdges (d i)) ((v i).drop (n i-l))
  have first (i) : walk i 0=[] := by simp only [walk,n,Nat.sub_zero,List.drop_length,EntryClock.gather]
  have finish (i) : walk i (n i)=raw (d i) (j i) := by
    unfold walk
    rw [Nat.sub_self,List.drop_zero]
    rfl
  have cap : Small b.size (fun i=>(walk i (n i)).length) :=
    a.size.mono fun i=>by rw [finish];exact rawBound _ _ (j i).isLt
  have g := ReachList.accumulate (k:=n) (f:=fun i=>f.edge (d i)) xs.length walk first cap _ chunk true (by
    intro i
    have u := laterFree (d i.i) (j i.i) (x i) (hx i)
    have eq : x i+1=n i.i-i.j := by unfold x;have := i.hj;omega
    dsimp only at u
    simp only [walk,ite_true]
    unfold x at u
    have e₀ : n i.i-i.j=n i.i-(i.j+1)+1 := eq.symm
    rw [e₀]
    exact u)
  exact Eq.mp (congrArg (fun y=>ReachList b (fun i=>f.edge (d i)) y) (funext finish)) g

theorem next (J : b.PolyWord (fun i=>(j i).val))
    (xs : ReachList b (fun i=>f.state (d i)) (fun i=>front (d i) (j i))) :
    ReachList b (fun i=>f.state (d i)) (fun i=>front (d i) ((j i).val+1)) := by
  have x := a.generated J xs
  have t := x.mapRows (g:=fun i=>f.state (d i)) (fun _ e=>e.dst)
    (((x.via (.scan b _)).read (scanIndex x.length) During.hj).snd.fst)
  have e : (fun i=>front (d i) ((j i).val+1))=
      (fun i=>(raw (d i) (j i)).map Graph.Paths.Edge.dst) :=
    funext fun i=>frontierStep _ _ (j i).isLt
  rw [e];exact t

#print axioms generated
#print axioms next
end Reached
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}

namespace Reached
variable (a : Reached f b d)
include a

theorem layerCode (T : b.PolyWord t) (lt : ∀i,t i≤Shared.ticks (d i).q) :
    ReachList b (fun i=>f.state (d i)) (fun i=>front (d i) (t i)) := by
  let state i k := bag (f.state (d i)) (front (d i) k)
  have first : ReachList b (fun i=>f.state (d i)) (fun i=>[(d i).v.z (d i).q]) :=
    ReachList.one a.book.seed
  refine ⟨Bench.loop (t:=.a f.st) T state first.code ?_,
    a.size.mono fun i=>frontierBound _ _ (lt i)⟩
  let c := b.climbs t (.a f.st) state
  have p : c.PolyReads b During.i := .climbs _ _ _
  have r := a.via p rfl
  have live (i:During t) : i.j<Shared.ticks (d i.i).q := Nat.lt_of_lt_of_le i.hj (lt i.i)
  have cur : ReachList c (fun i=>f.state (d i.i)) (fun i=>front (d i.i) i.j) :=
    ⟨Can.second.snd,r.size.mono fun i=>frontierBound _ _ (Nat.le_of_lt (live i))⟩
  exact (r.next (j:=fun i:During t=>⟨i.j,live i⟩)
    (climbIndex (t:=.a f.st) T state) cur).code

theorem positionCode (T : b.PolyWord t) (lt : ∀i,t i≤Shared.ticks (d i).q) :
    ReachList b (fun i=>f.point (d i)) (fun i=>positions (d i) (t i)) := by
  have q := a.layerCode T lt
  let n i := (front (d i) (t i)).length
  have p := PolyReads.scan b n
  exact q.mapRows (g:=fun i=>f.point (d i)) (fun i=>Prod.mk (t i))
    ((draw p T).dry.pair ((q.via p).read (scanIndex q.length) During.hj))

theorem namesCode : ReachList b (fun i=>f.point (d i)) (fun i=>ledger (d i)) := by
  let n i := Shared.ticks (d i).q+1
  have N : b.PolyWord n := a.info.ticks.add (.wc 1)
  have p := PolyReads.scan b n
  have chunks := (a.via p rfl).positionCode (scanIndex N)
    (fun i=>Nat.le_of_lt_succ i.hj)
  exact ReachList.accumulate (f:=fun i=>f.point (d i)) N (fun i=>record (d i))
    (fun _=>rfl) a.size _ chunks false (fun i=>addRecord _ _)

#print axioms layerCode
#print axioms positionCode
#print axioms namesCode
end Reached
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}


theorem inPeriod (d : Shelf F.K) (x : Nat × d.v.Vertex) (mem : x∈ledger d) :
    x.1 ≤ Shared.ticks d.q := by
  change x ∈ record d (Shared.ticks d.q+1) at mem
  obtain ⟨t,h,occ⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp occ
  exact Nat.le_of_lt_succ (List.mem_range.mp h)

theorem registerCode {v : ι→Type} [∀i,DecidableEq (v i)] {s : Ty}
    {codes : ∀i,Nat × v i→s.Cell} {xs : ∀i,List (Nat × v i)}
    (q : ReachList b codes xs) (x : ∀i,v i) (hx : ∀i,(t i,x i)∈xs i)
    (cmp : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι},c.PolyReads b u →
      c.size=(fun i=>b.size (u i)) → ∀y:∀i,Nat × v (u i), (∀i,y i∈xs (u i)) →
      c.Computes s (fun i=>codes (u i) (y i)) → Gate.Tests c (fun i=>y i=(t (u i),x (u i)))) :
    b.PolyWord (fun i=>(register (xs i) (t i) (x i)).val) := by
  refine (q.find (fun i=>(t i,x i)) cmp).congr ?_
  intro i
  have l := List.idxOf_lt_length_iff.mpr (hx i)
  simp only [register,ite_eq_left l]

#print axioms registerCode

namespace Reached
variable (a : Reached f b d)
include a

theorem keyCode (T : b.PolyWord t) (x : ∀i,(d i).v.Vertex)
    (hx : ∀i,(t i,x i)∈ledger (d i)) (X : b.Computes f.st (fun i=>f.state (d i) (x i)))
    (cut : ∀i,Cut (d i)) :
    b.PolyWord (fun i=>keyAt (d i) (cut i) (t i) (x i)) := by
    refine registerCode a.namesCode x hx ?_
    intro κ c u link eq y mem Y
    have K : c.PolyWord (fun i=>(y i).1) :=
      ⟨Y.fst,(draw link a.info.ticks).small.mono fun i=>inPeriod _ _ (mem i)⟩
    have m := a.book.equal link eq (fun i=>(y i).2) (fun i=>x (u i))
      (fun i=>⟨(y i).1,mem i⟩) (fun i=>⟨t (u i),hx _⟩) Y.snd (Bench.pull link X)
    exact ((Gate.Tests.eq K (draw link T)).both m).congr fun i=>
      ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

#print axioms keyCode
end Reached
#print axioms inPeriod
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}

namespace Reached
variable (a : Reached f b d)
include a

theorem trimmed (J : b.PolyWord (fun i=>(j i).val)) :
    ReachList b (fun i=>f.edge (d i)) (fun i=>(d i).v.linksAt (d i).q
      ((d i).v.barrier (d i).low (d i).n) (j i)) := by
  let n i := (raw (d i) (j i)).length
  let e (i:During n) := (raw (d i.i) (j i.i))[i.j]'i.hj
  have q := a.generated (j:=j) J (a.layerCode J (fun i=>Nat.le_of_lt (j i).isLt))
  have p := PolyReads.scan b n
  have s := a.book.stop p rfl (fun i=>(e i).dst)
    (fun i=>⟨_,(rawSeen _ _ (j i.i).isLt (e i) (List.getElem_mem i.hj)).2⟩)
    (((q.via p).read (scanIndex q.length) During.hj).snd.fst)
  have last := Gate.Tests.eq ((draw p J).add (.wc 1)) (draw p a.info.ticks)
  have z := PolyCan.branch (WordIn.dry last) (Can.wc 1) s.dry
  refine q.filterRows (fun i=>(d i).v.finishLink (d i).q
    ((d i).v.barrier (d i).low (d i).n) (j i)) ⟨z.congr ?_,(Small.const _ 1).mono ?_⟩
  · intro i
    by_cases y : (j i.i).val+1=256*(d i.i).q.D <;>
      simp [Gate.truth,Instance.finishLink,Shared.ticks,y,e]
  · intro i
    exact Bool.toNat_le _

theorem filtered (J : b.PolyWord (fun i=>(j i).val)) (active : Bool) :
    ReachList b (fun i=>f.edge (d i)) (fun i=>linkSet (d i) (j i) active) := by
  let xs i := (d i).v.linksAt (d i).q ((d i).v.barrier (d i).low (d i).n) (j i)
  let n i := (xs i).length
  let e (i:During n) := (xs i.i)[i.j]'i.hj
  have q := a.trimmed (j:=j) J
  have p := PolyReads.scan b n
  have code := a.book.weight p rfl (fun i=>j i.i) (draw p J) e
    (fun i=>Instance.rawMem _ _ _ (List.getElem_mem i.hj))
    (((q.via p).read (scanIndex q.length) During.hj).snd.snd)
  cases active with
  | true=>exact q.filterRows (fun _ x=>Instance.calls x.weight) code.call
  | false=>
    refine q.filterRows (fun _ x=> !Instance.calls x.weight) (((WordIn.wc 1).sub code.call).congr ?_)
    intro i
    change 1-(Instance.calls (e i).weight).toNat=(!Instance.calls (e i).weight).toNat
    cases Instance.calls (e i).weight <;> rfl

#print axioms trimmed
#print axioms filtered
end Reached
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Copies Program
open PhaseClock Shared Graph.Paths
namespace HalitZiyaKARTALNative71.Edge
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {d : ι→Shelf F.K}
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 512
noncomputable section
attribute [local instance] Instance.dec
open Stage
variable {c : Bench mode κ} {u : κ→ι} {f : Format (F:=F)} {t : ι→Nat}
    {j : ∀i,Fin (Shared.ticks (d i).q)}


theorem fromRaw (d : Shelf F.K) (t : Fin (Shared.ticks d.q)) (act : Bool)
    (e : d.v.Incidence) (h : e∈linkSet d t act) : e∈raw d t := by
  cases act <;> exact (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem Reached.atTime (a : Reached f b d) (j : ∀i,Fin (Shared.ticks (d i).q))
    (J : b.PolyWord (fun i=>(j i).val)) (active : Bool) : AtTime b d j active := by
  have q := a.filtered (j:=j) J active
  refine ⟨q.length,?_⟩
  intro k K lt
  let e i := (linkSet (d i) (j i) active)[k i]'(lt i)
  have h (i) : e i∈raw (d i) (j i) := fromRaw _ _ active _ (List.getElem_mem _)
  have live (i) := rawSeen _ _ (j i).isLt (e i) (h i)
  have read := q.read K lt
  have c := a.book.weight (.along b id) rfl j J e h read.snd.snd
  exact ⟨a.keyCode J (fun i=>(e i).src) (fun i=>(live i).1) read.fst,
    a.keyCode (J.add (.wc 1)) (fun i=>(e i).dst) (fun i=>(live i).2) read.snd.fst,
    c.leaf,c.alpha,c.beta,c.mask,c.amount⟩

theorem ClockBook.links (a : ClockBook f b d) (g : Gate.Meta b (fun i=>(d i).q))
    (cut : ∀i,Cut (d i)) : Links b d := by
  let r : Reached f b d := ⟨a,g,g.cursorSize.small.mono fun i=>
    Nat.le_trans (Nat.le_add_right _ 2) (cut i)⟩
  intro κ c u link eq j J active
  exact (r.via link eq).atTime j J active

#print axioms fromRaw
#print axioms Reached.atTime
#print axioms ClockBook.links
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Wrap Wiring Merge

theorem flagRead {X : ι→Type} (P : ∀ i,Pack (X i)) (f : ∀ i,Nat→Bool × X i)
    (a : Layout b b.size n (fun i=>(Pack.bit.pair (P i)).bits))
    (Y : b.PolyWord (fun i=>Wrap.raw (Pack.bit.pair (P i)) (n i) (f i)))
    (J : b.PolyWord j) (lt : ∀ i,j i<n i) :
    b.PolyWord (fun i=>(f i (j i)).1.toNat) ∧ b.PolyWord (fun i=>(P i).put (f i (j i)).2) := by
  have r := a.unit.smaller (a.unit.raw.sub (.wc 1) |>.congr
    (y:=fun i=>(P i).bits) (fun _=>Nat.add_sub_cancel_left _ _)) (fun _=>Nat.le_add_left ..)
  have z := (a.size.smaller (J.mul a.unit.raw) (fun i=>Nat.mul_le_mul_right _
    (Nat.le_of_lt (lt i)))).capacity
  refine bitSplit (P:=P) (u:=fun i=>(f i (j i)).1) (x:=fun i=>(f i (j i)).2) r
    (((Y.div z).residue a.unit.capacity).congr ?_)
  intro i
  have e := vectorWord (Pack.bit.pair (P i)) (n i) (fun k=>f i k.val)
    (fun k=>(Pack.bit.pair (P i)).put (f i k)) (fun _=>rfl)
  rw [Wrap.raw,e]
  exact digitAt (lt i) (fun _ _=>Pack.bound _ _)

abbrev actualCells (d : Shelf F.K) (z : Fin (2^d.v.bits)) :=
  Wiring.get d.v.forest d.v.U d.v.G z

variable {x y : ι→Nat} (a : Gate.SetUp b B d h) (z : ∀ i,Fin (2^(d i).v.bits))
    (Z : b.PolyWord (fun i=>(z i).val)) (X : b.PolyWord x) (hx : ∀ i,x i<(d i).v.U)
local notation "D" => fun i=>actualCells (d i) (z i)
local notation "P0" => fun i=>flag (d i).v.forest
include a Z X hx

theorem upperRead :
    b.PolyWord (fun i=>((D i).upper (x i)).toNat) ∧
    b.PolyWord (fun i=>Wrap.raw (P0 i) (V i).G ((D i).guard (x i))) := by
  let p i := (P0 i).vector (V i).G
  let f i k := ((D i).upper k,fun y:Fin (V i).G=>(D i).guard k y.val)
  have data : b.PolyWord (fun i=>Wrap.raw (Pack.bit.pair (p i)) (V i).U (f i)) :=
    Z.congr (fun i=>(congrArg Fin.val (put_get _ _ _ (z i))).symm)
  exact flagRead p f a.geom.grid.input.pages data X hx

theorem guardRead (Y : b.PolyWord y) (hy : ∀ i,y i<(d i).v.G) :
    b.PolyWord (fun i=>((D i).guard (x i) (y i)).1.toNat) ∧
    b.PolyWord (fun i=>(R0 i).pack.put ((D i).guard (x i) (y i)).2) :=
  flagRead (fun i=>(R0 i).pack) (fun i=>(D i).guard (x i))
    a.geom.grid.input.guard (upperRead a z Z X hx).2 Y hy

#print axioms flagRead
#print axioms upperRead
#print axioms guardRead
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Wrap Wiring Merge

variable {x y : ι→Nat} (a : Gate.SetUp b B d h)
    (X : b.PolyWord x) (hx : ∀ i,x i<(d i).v.U)
local notation "P0" => fun i=>flag (d i).v.forest
local notation "G0" => fun i=>group (d i).v.forest (d i).v.G

omit F in
theorem within {x y n m : Nat} (h : x<n) (k : y≤m) : x*m + y ≤ n*m := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right m h)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left k _

include a X hx
theorem powerUpper : b.PolyWord (fun i=>2^(upperOff (R0 i) (V i).G (x i))) := by
  let p := a.geom.grid.input.pages
  have w : b.PolyWord (fun i=>((P0 i).vector (V i).G).bits) :=
    (p.unit.raw.sub (.wc 1)).congr fun _=>Nat.add_sub_cancel_left _ _
  exact (p.size.smaller ((X.mul p.unit.raw).add w)
    (fun i=>within (hx i) (Nat.le_add_left ..))).capacity

theorem powerGuard (Y : b.PolyWord y) (hy : ∀ i,y i<(d i).v.G) :
    b.PolyWord (fun i=>2^(guardOff (R0 i) (V i).G (x i) (y i))) := by
  let p := a.geom.grid.input.pages
  let g := a.geom.grid.input.guard
  refine (p.size.smaller ((X.mul p.unit.raw).add (Y.mul g.unit.raw))
    (fun i=>within (hx i) ?_)).capacity
  change y i*(P0 i).bits ≤ 1+((P0 i).vector (V i).G).bits
  rw [Pack.width]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (hy i))) (Nat.le_add_left ..)

omit X hx in
theorem guardXor (A : b.PolyWord x) (Y : b.PolyWord y)
    (l : ∀ i,x i<2^(R0 i).pack.bits) (r : ∀ i,y i<2^(R0 i).pack.bits) :
    b.PolyWord (fun i=>(2^(R0 i).pack.bits+x i) ^^^ (R0 i).pack.put ((R0 i).pack.get (y i))) := by
  let u := a.geom.grid.input.guard.unit
  have t := a.geom.grid.input.tree.cap
  have left (i : ι) : 2^(R0 i).pack.bits + x i < 2^GuardBits (V i) := by
    change _ < 2^(1+(R0 i).pack.bits)
    rw [Nat.pow_add,Nat.pow_one,Nat.two_mul]
    exact Nat.add_lt_add_left (l i) _
  refine (Gate.xorCode u.raw u.fast u.room (t.add A) Y left
    (fun i=>Nat.lt_trans (r i) (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (left i)))).congr ?_
  intro i
  rw [(R0 i).pack.right _ (r i)]

#print axioms within
#print axioms powerUpper
#print axioms powerGuard
#print axioms guardXor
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Wrap Wiring Merge

variable (a : Gate.SetUp b B d h)
local notation "N" => fun i=>2^(d i).v.bits
include a in
theorem eventCode (e : ∀ i,Event (d i).v.cells.Ids)
    (call : b.PolyWord (fun i=>(Instance.calls (e i)).toNat))
    (req : b.PolyWord (fun i=>requestId (e i)))
    (α : b.Computes sc (fun i=>EntryClock.Contact.alpha (V i).half (e i)))
    (β : b.Computes sc (fun i=>EntryClock.Contact.beta (V i).half (e i)))
    (mask : b.PolyWord (fun i=>((e i).inside (V i).half (V i).fetch).mask))
    (cost : (b.scan (N)).Computes sc (fun z=>price (d z.i) (e z.i) z.j)) :
    EventCan b d e := by
  let m := Gate.ofGeometry d a.geom
  let n := a.geom.grid.input.strip.reg.unit.capacity
  have r := req.residue (m.power ((WordIn.wc 4).mul m.value) (fun _=>by omega))
  exact call.dry.pair (r.dry.pair (α.pair (β.pair ((mask.residue n).dry.pair
    (Bench.tab (t:=sc) n (fun i=>price (d i) (e i)) cost)))))

theorem eventNeg {f : ι→F.K} (z : b.Computes sc f) : b.Computes sc (fun i=>-f i) :=
  (Can.sub Can.zero z).congr (fun _=>zero_sub _)

theorem eventSign {l : ι→Int} (p : b.PolyWord (fun i=>(l i).toNat))
    (n : b.PolyWord (fun i=>(-(l i)).toNat)) :
    b.Computes sc (fun i=>PhaseClock.signed (l i) (1:F.K)) := by
  refine (PolyCan.branch p.dry (PolyCan.branch n.dry Can.zero (eventNeg Can.one)) Can.one).congr ?_
  intro i
  unfold PhaseClock.signed
  split <;> split <;> try rfl
  all_goals repeat' first | rfl | split | omega

include a in
theorem passCode : EventCan b d (fun _=>.pass) :=
  eventCode a (fun _=>.pass) (.wc 0) (.wc 0) Can.zero Can.zero (.wc 0) Can.one
include a in
theorem blankCode : EventCan b d (fun _=>.blank) :=
  eventCode a (fun _=>.blank) (.wc 0) (.wc 0) Can.zero Can.zero (.wc 0) Can.one

include a in
theorem voteCode (J : b.PolyWord j) (z : Bool) : EventCan b d (fun i=>.vote (j i) z) := by
  refine eventCode a (fun i=>.vote (j i) z) (.wc 1) J a.geom.half ?_ (.wc 0)
    (pull (.scan b (N)) a.geom.half)
  cases z
  · exact eventNeg a.geom.half
  · exact a.geom.half

include a in
theorem completeCode (J : b.PolyWord j) {l : ι→Int} (p : b.PolyWord (fun i=>(l i).toNat))
    (n : b.PolyWord (fun i=>(-(l i)).toNat)) : EventCan b d (fun i=>.complete (j i) (l i)) :=
  eventCode a (fun i=>.complete (j i) (l i)) (.wc 1) J (eventSign p n) Can.one
    (.wc 0) (pull (.scan b (N)) (eventSign p n))

#print axioms eventCode
#print axioms eventNeg
#print axioms eventSign
#print axioms passCode
#print axioms blankCode
#print axioms voteCode
#print axioms completeCode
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Wrap Wiring Merge

theorem upperPrice (d : Shelf F.K) (x : Nat) (hx : x<d.v.U) (z : Nat) :
    price d (.first (.inl x)) z =
    if (actualCells d (EntryClock.Packet.low d.v.bits z)).upper x then 1 else 0 := by
  change (if decide (x<d.v.U) && (actualCells d (EntryClock.Packet.low d.v.bits z)).upper x
    then (1:F.K) else 0) = _
  rw [decide_eq_true hx,Bool.true_and]

theorem guardPrice (d : Shelf F.K) (x y : Nat) (hx : x<d.v.U) (hy : y<d.v.G)
    (e : (d.v.cells.slot x y).Edge) (z : Nat) :
    price d (.first (.inr ⟨(x,y),e⟩)) z =
    let v := (actualCells d (EntryClock.Packet.low d.v.bits z)).guard x y
    if v.1 && decide (d.v.forest.pack.put v.2=e.val.1) then
      d.v.forest.pack.entry d.v.forest.a e.val.2 (d.v.forest.pack.get e.val.1) else 0 := by
  let v := (actualCells d (EntryClock.Packet.low d.v.bits z)).guard x y
  change (if (decide (x<d.v.U ∧ y<d.v.G) && v.1) &&
      decide (d.v.forest.pack.put v.2=e.val.1)
    then d.v.forest.pack.entry d.v.forest.a e.val.2 (d.v.forest.pack.get e.val.1) else 0) = _
  rw [decide_eq_true (And.intro hx hy),Bool.true_and]

theorem equalCode {x y : ι→Nat} (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.PolyWord (fun i=>(decide (x i=y i)).toNat) :=
  (iteN (Decides.eq X Y) (.wc 1) (.wc 0)).congr (fun i=>by
    by_cases h : x i = y i <;> simp [h])

theorem switchCode {f : ι→Bool} {u : ι→F.K}
    (t : b.PolyWord (fun i=>(f i).toNat)) (z : b.Computes sc u) :
    b.Computes sc (fun i=>if f i then u i else 0) :=
  (PolyCan.branch t.dry Can.zero z).congr (fun i=>by cases f i <;> rfl)

#print axioms upperPrice
#print axioms guardPrice
#print axioms equalCode
#print axioms switchCode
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
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

open Wrap Wiring Merge

variable {x y : ι→Nat} (a : Gate.SetUp b B d h)
local notation "N" => fun i=>2^(d i).v.bits
local notation "Z" => fun z:During (N)=>EntryClock.Packet.low (d z.i).v.bits z.j

include a in
theorem lowCode : (b.scan (N)).PolyWord (fun z=>(Z z).val) :=
  (scanIndex a.geom.grid.input.strip.reg.unit.capacity).congr
    (fun z=>(Nat.mod_eq_of_lt z.hj).symm)

include a in
theorem firstUpper (X : b.PolyWord x) (hx : ∀ i,x i<(d i).v.U) :
    EventCan b d (fun i=>.first (.inl (x i))) := by
  refine eventCode a (fun i=>.first (.inl (x i))) (.wc 0) (.wc 0) Can.zero Can.zero
    (powerUpper a X hx) ?_
  let p := PolyReads.scan b (N)
  have s := upperRead (a.via p rfl) (Z) (lowCode a) (draw p X) (fun z=>hx z.i)
  exact (switchCode s.1 Can.one).congr fun z=>(upperPrice _ _ (hx z.i) _).symm

include a in
theorem firstGuard (t : TreeCoeff b d) (X : b.PolyWord x) (Y : b.PolyWord y)
    (hx : ∀ i,x i<(d i).v.U) (hy : ∀ i,y i<(d i).v.G)
    (e : ∀ i,((d i).v.cells.slot (x i) (y i)).Edge)
    (A : b.PolyWord (fun i=>(e i).val.1)) (D : b.PolyWord (fun i=>(e i).val.2))
    (lt : ∀ i,(e i).val.1<2^(d i).v.forest.pack.bits)
    (rt : ∀ i,(e i).val.2<2^(d i).v.forest.pack.bits) :
    EventCan b d (fun i=>.first (.inr ⟨(x i,y i),e i⟩)) := by
  have mask := (guardXor a A D lt rt).mul (powerGuard a X hx Y hy)
  refine eventCode a (fun i=>.first (.inr ⟨(x i,y i),e i⟩)) (.wc 0) (.wc 0) Can.zero Can.zero mask ?_
  let p := PolyReads.scan b (N)
  have s := guardRead (a.via p rfl) (Z) (lowCode a) (draw p X) (fun z=>hx z.i)
    (draw p Y) (fun z=>hy z.i)
  have f := Wrap.ba s.1 (equalCode s.2 (draw p A))
  have q := t p rfl (draw p D) (draw p A) (fun z=>rt z.i) (fun z=>lt z.i)
  exact (switchCode f q).congr fun z=>(guardPrice _ _ _ (hx z.i) (hy z.i) (e z.i) _).symm

theorem eventLaw : EventLaw (F:=F) mode := by
  intro ι b B h d a t
  exact ⟨passCode a,blankCode a,voteCode a,completeCode a,firstUpper a,firstGuard a t⟩

#print axioms lowCode
#print axioms firstUpper
#print axioms firstGuard
#print axioms eventLaw
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage

def tr {a d : Nat} (r : Forest F.K a d k) (i x y : Nat) :=
  r.trace i (r.pack.get x) (r.pack.get y)

def shift (z : Nat) := Option.map (z+·)

structure Law {a d : Nat} (r : Forest F.K a d k) : Prop where
  count : ∀i x y, (tr r i x y).length ≤ 9*r.pack.bits
  move : ∀i j x y, tr r (i+j) x y =
    (tr r j x y).map (shift (i*2^(d-k)))

omit F in
theorem lengthPad (xs : List (Option Nat)) : (EntryClock.pad xs).length ≤ 9+xs.length := by
  unfold EntryClock.pad
  split <;> simp <;> omega

omit F in
theorem movePad (z : Nat) (xs : List (Option Nat)) :
    (EntryClock.pad xs).map (shift z) = EntryClock.pad (xs.map (shift z)) := by
  cases xs <;> simp [EntryClock.pad,shift]

namespace Law
variable {a d : Nat} {h : F.K}

theorem start : Law (Forest.seed (K:=F.K)) := by
  constructor
  · intro i x y
    change (if Pack.bit.get x = Pack.bit.get y then [] else EntryClock.pad [some i]).length ≤ 9*1
    split <;> simp [EntryClock.pad]
  · intro i j x y
    simp only [tr,Forest.seed]
    split
    · rfl
    rw [movePad]
    simp [shift]

theorem twice {r : Forest F.K a d (k+1)} (q : Law r) : Law r.double := by
  let lo z := z%2^r.pack.bits
  let hi z := z/2^r.pack.bits
  constructor
  · intro i x y
    change (tr r (2*i+0) (lo x) (lo y) ++ tr r (2*i+1) (hi x) (hi y)).length ≤
      9*(r.pack.bits+r.pack.bits)
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add (q.count ..) (q.count ..)
  · intro i j x y
    have l := r.level
    have m : i*2^(d-k)=2*i*2^(d-(k+1)) := by
      rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ]
      ac_rfl
    change tr r (2*(i+j)+0) (lo x) (lo y) ++ tr r (2*(i+j)+1) (hi x) (hi y) =
      (tr r (2*j+0) (lo x) (lo y) ++ tr r (2*j+1) (hi x) (hi y)).map _
    rw [List.map_append,m,←q.move,←q.move,Nat.mul_add,Nat.add_assoc,Nat.add_assoc]

theorem group {r : Forest F.K a d 8} (q : Law r) : Law (eight r) :=
  q.twice.twice.twice.twice.twice.twice.twice.twice

theorem fork {r : Forest F.K a d 0} (q : Law r) (e : h+h=1) (l : Bool) :
    Law (r.branch e l) := by
  let lo z := z%2^r.pack.bits
  constructor
  · intro i x y
    change (EntryClock.pad (tr r i (lo x) (lo y))).length ≤ 9*(1+r.pack.bits)
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.le_trans (lengthPad _) (Nat.add_le_add_left (q.count ..) _)
  · intro i j x y
    change EntryClock.pad (tr r (i+j) (lo x) (lo y)) =
      (EntryClock.pad (tr r j (lo x) (lo y))).map (shift (i*2^(d+8-8)))
    rw [q.move,movePad,Nat.add_sub_cancel,Nat.sub_zero]

#print axioms start
#print axioms twice
#print axioms group
#print axioms fork
end Law
#print axioms movePad
#print axioms lengthPad
end
end HalitZiyaKARTALNative71.Trail
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage
variable {h : F.K}

theorem transport {p q p' q' : Nat} {r : Forest F.K p q 8} {r' : Forest F.K p' q' 8}
    (ht : p=p') (hs : q=q') (h : HEq r' r) :
    r.pack.bits=r'.pack.bits ∧ (∀ i x y,tr r i x y=tr r' i x y) ∧ (Law r → Law r') := by
  subst p' q'
  rw [eq_of_heq h]
  exact ⟨rfl,fun _ _ _=>rfl,id⟩

theorem next (e : h+h=1) (l : Nat→Bool) (j : Nat) :
    let f := (eight (Forest.tree e l j)).branch e (l (j+1))
    let z := Forest.tree e l (j+1)
    f.pack.bits=z.pack.bits ∧ (∀ i x y,tr f i x y=tr z i x y) ∧ (Law f → Law z) := by
  intro f z
  unfold z
  rw [Forest.tree]
  refine transport (by rw [Nat.pow_succ,Nat.mul_comm]) (by omega) ?_
  exact HEq.trans (Forest.back _ _) (HEq.trans (Forest.back _ _) (Forest.back _ _))

theorem tree (e : h+h=1) (l : Nat→Bool) (j : Nat) : Law (Forest.tree e l j) := by
  induction j with
  | zero=>exact Law.start
  | succ j ih=>exact (next e l j).2.2 (ih.group.fork e _)

theorem getBound {a d : Nat} (r : Forest F.K a d k) (i x y j : Nat)
    (lt : j<(tr r i x y).length) :
    ((tr r i x y)[j]?.getD none).getD 0 ≤ (i+1)*2^(d-k) := by
  rw [List.getElem?_eq_getElem lt]
  have w := List.getElem_mem lt
  cases eq : (tr r i x y)[j] with
  | none=>exact Nat.zero_le _
  | some v=>
    rw [eq] at w
    have h : v∈(tr r i x y).filterMap id := List.mem_filterMap.mpr ⟨_,w,rfl⟩
    rw [tr,r.issued] at h
    have z := (Wiring.inChanges h).2
    rw [r.width,←Nat.succ_mul] at z
    exact Nat.le_of_lt z

#print axioms transport
#print axioms next
#print axioms tree
#print axioms getBound
end
end HalitZiyaKARTALNative71.Trail
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage

abbrev item (x : Option Nat) : (p w w).Cell := (x.isSome.toNat,x.getD 0)
abbrev Rows (b : Bench mode ι) (xs : ι→List (Option Nat)) :=
  ReachList b (fun _=>item) xs

namespace Rows
variable {xs ys : ι→List (Option Nat)} {z : ι→Nat}
theorem congr (a : Rows b xs) (h : ∀i,xs i=ys i) : Rows b ys :=
  Eq.mp (congrArg (Rows b) (funext h)) a

theorem blanks (n : Nat) : Rows b (fun _=>List.replicate n none) := by
  induction n with
  | zero=>exact ReachList.empty
  | succ n ih=>
    have first : Rows b (fun _=>[none]) := ReachList.one ((Can.wc 0).pair (.wc 0))
    refine Rows.congr (first.append ih) ?_
    intro i
    rw [List.replicate_succ];rfl

theorem pad (a : Rows b xs) : Rows b (fun i=>EntryClock.pad (xs i)) := by
  have h : Gate.Tests b (fun i=>xs i=[]) :=
    (Gate.Tests.eq a.length (.wc 0)).congr fun _=>List.length_eq_zero_iff
  exact ReachList.branch h ReachList.empty ((blanks 8).append a)

theorem slide (a : Rows b xs) (Z : b.PolyWord z)
    (low : Small b.size (fun i=>2^m i))
    (cap : ∀i j, j<(xs i).length → ((xs i)[j]?.getD none).getD 0≤2^m i) :
    Rows b (fun i=>(xs i).map (shift (z i))) := by
  let n i := (xs i).length
  have l := PolyReads.scan b n
  have r := (a.via l).read (scanIndex a.length) During.hj
  have q : (b.scan n).PolyWord (fun i=>((xs i.i)[i.j]'i.hj).getD 0) := by
    refine ⟨r.snd,(low.reindex During.i).mono ?_⟩
    intro i
    have h := cap i.i i.j i.hj
    rw [List.getElem?_eq_getElem i.hj] at h
    exact h
  refine a.mapRows (fun i=>shift (z i)) ?_
  have v := PolyCan.branch r.fst (Can.wc 0) ((draw l Z).add q).dry
  refine (r.fst.pair v).congr ?_
  intro i
  cases (xs i.i)[i.j]'i.hj <;> rfl

#print axioms congr
#print axioms blanks
#print axioms pad
#print axioms slide
end Rows
end
end HalitZiyaKARTALNative71.Trail
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage

structure Ready (b : Bench mode ι) (r : ∀i,Forest F.K (t i) (s i) k) : Prop where
  cap : b.PolyWord (fun i=>2^(r i).pack.bits)
  read : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    ∀ {z x y : κ→Nat}, c.PolyWord z → c.PolyWord x → c.PolyWord y →
      (∀i,x i < 2^(r (u i)).pack.bits) → (∀i,y i < 2^(r (u i)).pack.bits) →
      Rows c (fun i=>tr (r (u i)) (z i) (x i) (y i))

namespace Ready
variable {h : F.K}

theorem start : Ready b (fun _=>Forest.seed (K:=F.K)) := by
  refine ⟨.wc 2,?_⟩
  intro κ c u link z x y Z X Y hx hy
  have v : Gate.Tests c (fun i=>Pack.bit.get (x i)=Pack.bit.get (y i)) := by
    refine (Gate.Tests.eq X Y).congr fun i=>⟨congrArg Pack.bit.get,?_⟩
    intro e
    rw [←Pack.bit.right _ (hx i),←Pack.bit.right _ (hy i),e]
  have a : Rows c (fun i=>[some (z i)]) := ReachList.one ((Can.wc 1).pair Z.dry)
  exact ReachList.branch (P:=fun i=>Pack.bit.get (x i)=Pack.bit.get (y i)) v ReachList.empty (Rows.pad a)

theorem twice {r : ∀i,Forest F.K (t i) (s i) (k+1)} (q : Ready b r) :
    Ready b (fun i=>(r i).double) := by
  refine ⟨(q.cap.mul q.cap).congr (fun i=>(Nat.pow_add ..).symm),?_⟩
  intro κ c u link z x y Z X Y hx hy
  have d := draw link q.cap
  have I := (WordIn.wc 2).mul Z
  have up (i:κ) (n : Nat) (h : n<2^(r (u i)).double.pack.bits) :
      n/2^(r (u i)).pack.bits<2^(r (u i)).pack.bits := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←Nat.pow_add];exact h
  have a := q.read link (I.add (.wc 0)) (X.residue d) (Y.residue d)
    (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _))
  have d := q.read link (I.add (.wc 1)) (X.div d) (Y.div d)
    (fun i=>up i _ (hx i)) (fun i=>up i _ (hy i))
  exact a.append d

theorem group {r : ∀i,Forest F.K (t i) (s i) 8} (q : Ready b r) :
    Ready b (fun i=>eight (r i)) :=
  q.twice.twice.twice.twice.twice.twice.twice.twice

theorem fork {r : ∀i,Forest F.K (t i) (s i) 0} (q : Ready b r) (e : h+h=1) (l : ι→Bool) :
    Ready b (fun i=>(r i).branch e (l i)) := by
  refine ⟨((WordIn.wc 2).mul q.cap).congr (fun i=>(Nat.pow_add 2 1 (r i).pack.bits).symm),?_⟩
  intro κ c u link z x y Z X Y hx hy
  have d := draw link q.cap
  exact Rows.pad (q.read link Z (X.residue d) (Y.residue d)
    (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem change {t' s' : ι→Nat}
    {r : ∀ i,Forest F.K (t i) (s i) 8} {r' : ∀ i,Forest F.K (t' i) (s' i) 8}
    (q : Ready b r) (cap : ∀i,(r i).pack.bits=(r' i).pack.bits)
    (same : ∀i j x y,tr (r i) j x y=tr (r' i) j x y) : Ready b r' := by
  refine ⟨q.cap.congr (fun i=>by rw [cap]),?_⟩
  intro κ c u link z x y Z X Y hx hy
  exact Rows.congr (q.read link Z X Y (fun i=>by rw [cap];exact hx i)
    (fun i=>by rw [cap];exact hy i)) (fun i=>same _ _ _ _)

theorem succ (e : h+h=1) {l : ι→Nat→Bool}
    (q : Ready b (fun i=>Forest.tree e (l i) (m i))) :
    Ready b (fun i=>Forest.tree e (l i) (m i+1)) :=
  (q.group.fork e (fun i=>l i (m i+1))).change (fun i=>(next e (l i) (m i)).1)
    (fun i=>(next e (l i) (m i)).2.1)

#print axioms start
#print axioms twice
#print axioms group
#print axioms fork
#print axioms change
#print axioms succ
end Ready
end
end HalitZiyaKARTALNative71.Trail
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage

abbrev rowType := Ty.a (p w w)
abbrev traceType := Ty.a (.a rowType)

def row {a d : Nat} (r : Forest F.K a d k) (x y : Nat) : rowType.Cell :=
  bag item (tr r 0 x y)

def bank {a d : Nat} (r : Forest F.K a d k) : traceType.Cell :=
  Tape.tab (2^r.pack.bits) fun x=>
    Tape.tab (2^r.pack.bits) (row r x)

namespace Ready
variable {r : ∀i,Forest F.K (t i) (s i) k}

theorem tab (a : Ready b r) : b.Computes traceType (fun i=>bank (r i)) := by
  let n i := 2^(r i).pack.bits
  have p := PolyReads.scan b n
  have N := draw p a.cap
  have l := PolyReads.scan (b.scan n) (fun i=>n i.i)
  have u := a.read (l.next p) (.wc 0) (draw l (scanIndex a.cap)) (scanIndex N)
    (fun i=>i.i.hj) (fun i=>i.hj)
  exact Bench.tab (t:=.a rowType) a.cap (fun i x=>Tape.tab (n i) (row (r i) x))
    (Bench.tab (t:=rowType) N (fun i=>row (r i.i) i.j) u.code)

theorem load (z : b.Computes traceType (fun i=>bank (r i)))
    (size : b.PolyWord (fun i=>2^(r i).pack.bits))
    (wide : b.PolyWord (fun i=>2^(s i-k))) (law : ∀i,Law (r i)) :
    Ready b r := by
  refine ⟨size,?_⟩
  intro κ c u link j x y J X Y hx hy
  have t := ((pull link z).look X.dry).look Y.dry
  have base : Rows c (fun i=>tr (r (u i)) 0 (x i) (y i)) := by
    refine ⟨t.congr ?_,((Small.const _ 9).mul (draw link size).small).mono ?_⟩
    · intro i
      rw [bank,Tape.look_tab,ite_eq_left (hx i),Tape.look_tab,ite_eq_left (hy i)]
      rfl
    · intro i
      exact Nat.le_trans ((law (u i)).count ..)
        (Nat.mul_le_mul_left 9 (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have W := draw link wide
  have d := Rows.slide (m:=fun i=>s (u i)-k) base (J.mul W) W.small (by
    intro i v lt
    simpa only [Nat.zero_add,Nat.one_mul] using getBound _ _ _ _ _ lt)
  exact Rows.congr d (fun i=>((law (u i)).move (j i) 0 (x i) (y i)).symm)

#print axioms tab
#print axioms load
end Ready
end
end HalitZiyaKARTALNative71.Trail
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Trail
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Edge Stage
variable {a : F.K} {l : ι→Nat→Bool}

theorem build (e : a+a=1)
    (M : b.PolyWord m)
    (wide : b.PolyWord (fun i=>2^(8*m i)))
    (sz : Small b.size (fun i=>2^treeWord (m i))) :
    Ready b (fun i=>Forest.tree e (l i) (m i)) := by
  have d : b.PolyWord (fun i=>treeWord (m i)) :=
    (((WordIn.wc 256).mul wide).sub (.wc 1)).div (.wc 255)
  refine Ready.load ?_ ((d.pow2 sz).congr (fun _=>by rw [treeBits]))
    (wide.congr (fun _=>by rw [Nat.add_sub_cancel]))
    (fun i=>tree e (l i) (m i))
  let state i j := bank (Forest.tree e (l i) j)
  refine Bench.loop (t:=traceType) M state Ready.start.tab ?_
  let T := b.climbs m traceType state
  have J : T.PolyWord (fun j=>j.j) := Bench.climbIndex (t:=traceType) M state
  have max8 : Small T.size (fun j=>2^(8*j.j)) :=
    (wide.small.reindex During.i).mono fun j=>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt j.hj))
  have p8 := ((WordIn.wc 8).mul J).pow2 max8
  have prev : T.PolyWord (fun i=>treeWord i.j) :=
    (((WordIn.wc 256).mul p8).sub (.wc 1)).div (.wc 255)
  have cap := prev.pow2 ((sz.reindex During.i).mono fun j=>
    Nat.pow_le_pow_right (by decide) (Score.treeMono (Nat.le_of_lt j.hj)))
  have read : Ready T (fun j=>Forest.tree e (l j.i) j.j) :=
    Ready.load (PolyMoves.token (t:=traceType) b m b.size state)
      (cap.congr (fun _=>by rw [treeBits]))
      (p8.congr (fun _=>by rw [Nat.add_sub_cancel])) (fun i=>tree e (l i.i) i.j)
  exact (read.succ e).tab

theorem Ready.extract {r : ∀i,Forest F.K (t i) (s i) k}
    (z : Ready b r) (wide : b.PolyWord (fun i=>2^(s i-k)))
    (link : c.PolyReads b u)
    {x y p : κ→Nat} (X : c.PolyWord x) (Y : c.PolyWord y) (P : c.PolyWord p)
    (hx : ∀i,x i<2^(r (u i)).pack.bits) (hy : ∀i,y i<2^(r (u i)).pack.bits) :
    let xs i := tr (r (u i)) (p i) (x i) (y i)
    c.PolyWord (fun i=>(xs i).length) ∧
      ∀ {j : κ→Nat},c.PolyWord j → (∀ i,j i<(xs i).length) →
      c.PolyWord (fun i=>((xs i)[j i]?.getD none).isSome.toNat) ∧
      c.PolyWord (fun i=>((xs i)[j i]?.getD none).getD 0) := by
  intro xs
  have q := z.read link P X Y hx hy
  refine ⟨q.length,?_⟩
  intro j J lt
  have v := q.read J lt
  refine ⟨⟨v.fst.congr ?_,(Small.const _ 1).mono (fun _=>Bool.toNat_le _)⟩,
    ⟨v.snd.congr ?_,((P.add (.wc 1)).mul (draw link wide)).small.mono (fun i=>getBound _ _ _ _ _ (lt i))⟩⟩
  all_goals
    intro i
    rw [List.getElem?_eq_getElem (lt i)]
    rfl

#print axioms build
#print axioms Ready.extract
end
end HalitZiyaKARTALNative71.Trail
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Edge
open Planner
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

theorem treeTrace : TreeTrace (Live) (Planner.shelf (F:=F) j low idx) := by
  have A := activeAxis (F:=F) (mode:=mode) j low idx
  have G := (geometryFacts (mode:=mode) (F:=F) j low idx).guard.unit.room
  have small : Small (U) (fun i=>2^treeWord ((m) i)) := by
    refine G.mono ?_
    intro i
    apply Nat.pow_le_pow_right (by decide)
    rw [←treeBits (halfLaw (Inv)) (low i) ((m) i)]
    exact Nat.le_add_left _ 1
  have z := Trail.build (l:=low) (halfLaw (Inv)) A.m A.leaves small
  intro κ c u link same x y k X Y K hx hy
  exact z.extract (A.leaves.congr (fun _=>by rw [Nat.add_sub_cancel]))
    link X Y K hx hy

#print axioms treeTrace
end
end Edge
end HalitZiyaKARTALNative71
end
