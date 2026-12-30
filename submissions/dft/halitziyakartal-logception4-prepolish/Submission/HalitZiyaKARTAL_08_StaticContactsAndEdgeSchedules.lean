import Submission.HalitZiyaKARTAL_07_SweepsAndPairedSlots




section
namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
open Graph.Signed.Stationary Graph.Signed.Stationary.Route
variable {X K : Type} [CommRing K] {w k : Nat} {a : Codec X}
    (z : Twin.Source a w) (b : Codec Control) (T : Route.Set)

def readAt (F : Twin.Signal X K w) : Vec K :=
  fun h u =>
    let t := z.chart.read (rank b T (index u))
    F h t.1 (t.2,u.2.2.2)

omit [CommRing K] in
theorem via {x : Port.Bank K} {F : Twin.Signal X K w}
    (sizeEq : Route.size b T = Twin.volume a w) :
    Twin.Slot.Matches z k x F ↔ Holds b k T x (readAt z b T F) := by
  constructor
  · intro h y hy ht i d hd
    exact h i d _ hd (Nat.lt_of_lt_of_eq (below b hy ht) sizeEq)
  intro h i d r hd hr
  have e : r<Route.size b T := Nat.lt_of_lt_of_eq hr sizeEq.symm
  have pos : 0<Route.size b T := Nat.lt_of_le_of_lt (Nat.zero_le _) e
  let y := (retain b T pos).read r
  have ok : b.ok y ∧ T y = true := (retain b T pos).valid r e
  have u : rank b T y = r := by
    have q := (retain b T pos).rank_read r e
    change rank b T y % Route.size b T = r at q
    rwa [Nat.mod_eq_of_lt (below b ok.1 ok.2)] at q
  have v := h y ok.1 ok.2 i d hd
  unfold readAt at v
  change x i d (rank b T y) = F i (z.chart.read (rank b T y)).1
    ((z.chart.read (rank b T y)).2,d) at v
  rw [u] at v
  exact v

def changeSize {m n : Nat} (h : m=n) (u : Port.Box K k m) : Port.Box K k n := h ▸ u

theorem changeSize_eq {m n : Nat} (h : m=n) (u : Port.Box K k m) :
    (changeSize h u).fee = u.fee ∧
      ∀ (c : K) x, (changeSize h u).eval c x = u.eval c x := by
  subst n
  exact ⟨rfl,fun _ _ => rfl⟩


structure Group (a : Codec X) (K : Type) (k w : Nat) where
  base : Codec Control
  mask : Route.Set
  exactSize : Route.size base mask = Twin.volume a w
  jobs : List (Stationary.Packet K k (Route.size base mask))

namespace Group
variable (u : Group a K k w)

def moduleBox := changeSize u.exactSize (Stationary.Packet.emit u.jobs)

def Correct (c : K) (D : Op K (X × Place w)) :=
  (∀ t ∈ u.jobs, t.fan.Sound c ∧ t.Match u.base u.mask) ∧
  ∀ F y, u.base.ok y → u.mask y = true → ∀ h d, d<2^k →
    (run (u.jobs.flatMap Stationary.Packet.raw)).app (readAt z u.base u.mask F h) (bundle y d)
     = readAt z u.base u.mask (lift D F) h (bundle y d)

theorem body {D : Op K (X × Place w)} {c : K}
    (good : u.Correct z c D) {x : Port.Bank K} {F : Twin.Signal X K w}
    (input : Twin.Slot.Matches z k x F) :
    Twin.Slot.Matches z k (u.moduleBox.eval c x) (lift D F) := by
  rw [moduleBox,(changeSize_eq _ _).2,via z u.base u.mask u.exactSize]
  have q := Stationary.Packet.reads u.base u.mask u.jobs c good.1
    ((via z u.base u.mask u.exactSize).mp input)
  intro y hy ht h d hd
  exact (q y hy ht h d hd).trans (good.2 F y hy ht h d hd)

theorem charge (D B : Nat) (hl : u.jobs.length ≤ B)
    (hp : ∀ t ∈ u.jobs, t.fan.body.box.fee ≤ D*Route.size u.base u.mask ∧ t.coeff.length ≤ 4) :
    u.moduleBox.fee ≤ (B*(4*(D+1))+1)*Twin.volume a w := by
  rw [moduleBox,(changeSize_eq _ _).1,←u.exactSize]
  exact Stationary.Packet.cap u.jobs D B hl hp

#print axioms body
#print axioms charge
end Group
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {X K : Type} [CommRing K] {w g k : Nat} {a : Codec X}
    (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w)
    (c : K) (es : List (Arc K X)) (inner : Slot → Group a K k w)
    (extra : Group a K k w) (back : Bool)
def build := program p z (fun s => (inner s).moduleBox) extra.moduleBox back

theorem exactPhase (live : ∀ e ∈ es, on back e.slot = true)
    (all : ∀ e ∈ es, e.slot ∈ Slot.catalogue)
    (parts : ∀ s ∈ use back, (inner s).Correct ((read s).slot.internal a w) c (middle g w es s))
    (raw : extra.Correct z c (singles c g w es))
    {x : Port.Bank K} {F : Twin.Signal X K w} (input : Twin.Slot.Matches z k x F) :
    Twin.Slot.Matches z k ((build p z inner extra back).eval c x)
      (lift (total (Arc.done c g w) es) F) := by
  refine realized p z c F es _ _ back live input ?_ all (extra.body z raw input)
  intro s hs y r
  apply ((read s).slot.correspondence a w).mp
  exact (inner s).body _ (parts s hs) (((read s).slot.correspondence a w).mpr r)

#print axioms exactPhase
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
open Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open OccupiedCube OccupiedCube.Dense OccupiedCube.Substitute OccupiedCube.Price
variable {K X : Type} [CommRing K] {k w N : Nat} {a : Codec X}

structure Block (K : Type) [CommRing K] (k N : Nat) (b : Codec Control) (T : Route.Set) where
  n : Nat
  fits : n ≤ N
  lines : Nat → Line K
  pos : 0<Route.size b T
  column : Column b T pos k n lines

variable (s : Scalars K) {b : Codec Control} {T : Route.Set}

def bake (u : Block K k N b T) :=
  Single.make s (Shell.selector s k 22875) (Nat.le_refl _) u.column

theorem baking (u : Block K k N b T) :
    (bake s u).fan.Sound s.c ∧ (bake s u).Match b T ∧
    (bake s u).fan.body.box.fee ≤ constant 22875 * vol N * Route.size b T ∧
    (bake s u).coeff.length ≤ 4 := by
  have h := u.column.space.iso.cardinal
  unfold bake Single.make
  exact ⟨Program.checked _ h,Column.checked _ _ s.hc,Program.invoice _ h u.fits,Nat.le_refl _⟩

structure BlockList (a : Codec X) (K : Type) [CommRing K] (k w N : Nat) where
  base : Codec Control
  mask : Route.Set
  volume : Route.size base mask = Twin.volume a w
  blocks : List (Block K k N base mask)

namespace BlockList
variable (v : BlockList a K k w N)
def emit : Group a K k w := ⟨v.base,v.mask,v.volume,v.blocks.map (bake s)⟩

theorem price :
    (v.emit s).moduleBox.fee ≤ Single.runCost N v.blocks.length * Twin.volume a w := by
  apply Group.charge _ _ _ (Nat.le_of_eq (List.length_map _))
  intro u hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  exact (baking s x).2.2


def table : Table K := v.blocks.flatMap fun b => (List.range b.n).map b.lines

def Covers (z : Twin.Source a w) (D : Op K (X × Place w)) :=
  ∀ F y, v.base.ok y → v.mask y = true → ∀ h d, d<2^k →
    (run v.table).app (readAt z v.base v.mask F h) (bundle y d) =
    readAt z v.base v.mask (lift D F) h (bundle y d)

theorem faithful {z : Twin.Source a w} {D : Op K (X × Place w)}
    (h : v.Covers z D) : (v.emit s).Correct z s.c D := by
  constructor
  · intro t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨(baking s u).1,(baking s u).2.1⟩
  · simp only [emit,List.flatMap_map]
    exact h

#print axioms price
#print axioms faithful
end BlockList
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
open Graph.Signed.Stationary.Grid OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
variable {X K : Type} [CommRing K] {w g k N : Nat} {a : Codec X}
  (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w)
  (s : Scalars K) (es : List (Arc K X)) (inner : Slot → BlockList a K k w N)
  (extra : BlockList a K k w N) (back : Bool)

def produce := build p z (fun j => (inner j).emit s) (extra.emit s) back

theorem evaluation (live : ∀ e ∈ es, on back e.slot = true)
    (all : ∀ e ∈ es, e.slot ∈ Slot.catalogue)
    (parts : ∀ j ∈ use back, (inner j).Covers ((read j).slot.internal a w) (middle g w es j))
    (raw : extra.Covers z (singles s.c g w es))
    {x : Port.Bank K} {F : Twin.Signal X K w} (input : Twin.Slot.Matches z k x F) :
    Twin.Slot.Matches z k ((produce p z s inner extra back).eval s.c x)
      (lift (total (Arc.done s.c g w) es) F) :=
  exactPhase p z s.c es _ _ back live all
    (fun j hj => (inner j).faithful s (parts j hj)) (extra.faithful s raw) input

def population := extra.blocks.length + ((use back).map fun j => (inner j).blocks.length).sum
def effort (N t n : Nat) := n*(4*(constant 22875 * vol N+1))+(6*t+3)

theorem allPrices (ls : List Slot) :
    ((ls.map fun j => ((inner j).emit s).moduleBox.fee).sum) ≤
      (((ls.map fun j => (inner j).blocks.length).sum * (4*(constant 22875*vol N+1)))+
        ls.length)*Twin.volume a w := by
  induction ls with
  | nil => simp
  | cons j ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    have z1 := Nat.add_le_add ((inner j).price s) ih
    simp only [Single.runCost,Nat.add_mul,Nat.one_mul] at z1 ⊢
    omega

theorem paid (H : Nat) (rate : Nat → Nat) :
    let v := produce p z s inner extra back
    v.fee ≤ effort N (use back).length (population inner extra back)*Twin.volume a w ∧
    v.cost H rate = (if back then 32 else 272) * (H*Twin.volume a w*rate w) := by
  let b := fun j => ((inner j).emit s).moduleBox
  have t := tariff p z b (extra.emit s).moduleBox back H rate
  dsimp only [produce,build]
  constructor
  · rw [t.1]
    have add := Nat.add_le_add (extra.price s) (allPrices s inner (use back))
    refine Nat.le_trans (Nat.add_le_add_right add _) ?_
    simp only [effort,population,Single.runCost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  · rw [t.2]
    cases back
    · rw [sizes.1];rfl
    · rw [sizes.2];rfl
#print axioms evaluation
#print axioms paid
end EntryClock.Contact.Phase

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def atVisible (i : Nat) (t : Nat) (e : v.Call) (a : Fin 16) (z : Visible)
    (x : Fin (2^v.bits)) : Piece K w :=
  let zero := Piece.direct (0 : KeySpace.A K w) (.single (i:=0) .zero)
  match z with
  | (none,some b) => v.now q (fun _ => Fin.ofNat 16 b) (fun _ => a) fit i t e false x
  | (some l,none) =>
    if calls e && decide (l=(Packet.low (4*q.b) (requestId e)).val) then
      v.now q (fun _ => 0) (fun _ => a) fit i t e true x
    else zero
  | _ => zero

def frontKey (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
    (e : v.Incidence) (x : Fin (2^v.bits)) :=
  v.atVisible q fit i t e.weight (readSrc q t r) (readData q t r) x

theorem bareVisible (i t : Nat) (e : v.Call) (pick : Bool) :
    let flag := if pick && calls e then some (Packet.low (4*q.b) (requestId e)) else none
    (v.atVisible q fit i t e (src t) (view (flag,dst t)) u).f =
      (v.now q dst src fit i t e pick u).f := by
  have d : Fin.ofNat 16 (dst t).val=dst t := Fin.ext (Nat.mod_eq_of_lt (dst t).isLt)
  cases z : calls e <;>cases pick <;>simp only [z,atVisible,view,now,Bool.true_and,
    Bool.false_and,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq,d] <;> rfl
#print axioms bareVisible
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

theorem selectedAt (s t : Nat) (es : List v.Call) (e : v.Call) (he : es[t]?=some e)
    (l : Threshold.Mask) (hp : permit (v.spool q (fun _ => true) dst s es) l) :
    ((select (v.spool q (fun _ => true) dst s es) l).map view)[t]? =
      some (view ((if (l.drop t).headD false && calls e then
        some (Packet.low (4*q.b) (requestId e)) else none),dst (s+t))) := by
  induction es generalizing s t l with
  | nil => contradiction
  | cons f fs ih =>
    cases l with
    | nil => contradiction
    | cons b l =>
      cases t with
      | zero =>
        obtain rfl := Option.some.inj he
        cases b <;>cases c : calls f <;>simp [spool,select,c]
      | succ t =>
        have h : permit (v.spool q (fun _ => true) dst (s+1) fs) l := by
          rw [spool] at hp
          cases b <;>cases c : calls f <;>simp only [c,Bool.true_and,ite_true,Bool.false_eq_true,ite_false] at hp
          all_goals first | exact hp | contradiction
        rw [show s+(t+1)=s+1+t by omega]
        exact ih (s+1) t he l h
#print axioms selectedAt
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def frontTape (z : Book K q w) (t : Fin (Shared.ticks q)) :=
  v.frontKey q fit z.home t (z.vertex (Shared.tick q t)).2

theorem actualFront (t : Fin (Shared.ticks q)) (e : v.Incidence) (he : (v.word p)[t.val]?=some e.weight) :
    (v.frontTape q fit (F) t e u).f = (v.currentPiece q dst src fit i ms.flatten t e u).f := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have eq : (v.longWord q p)[t.val]?=some e.weight := by
    rw [longWord,List.getElem?_append_left
      (show t.val < (v.word p).length by rw [(v.tracked q a _ _ h).1];exact t.isLt)]
    exact he
  have sel := v.selectedAt q dst _ _ _ _ eq ms.flatten (hist.route m).1
  rw [Nat.zero_add] at sel
  rw [frontTape,frontKey,Book.beforeTick,rawInput q src _ _ rfl,readChosen hist m t _ rfl,
    record,sel,Option.getD_some]
  exact v.bareVisible q dst src fit u i t e.weight _
#print axioms actualFront
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

local notation "Addr" => Fin (2^v.bits)
theorem sameScore
    (x y : Fin (Shared.ticks q) → v.Incidence → Addr → Piece K w)
    (n : Nat) (p : v.Journey) (hp : p ∈ v.route q a n) (hn : n ≤ Shared.ticks q)
    (ok : ∀ (t : Fin (Shared.ticks q)) (e : v.Incidence), (v.word p)[t.val]?=some e.weight →
      ∀ u, (x t e u).f=(y t e u).f) :
    v.privateScore q x n p = v.privateScore q y n p := by
  induction n generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | succ n ih =>
    obtain ⟨p,h0,r⟩ := List.mem_flatMap.mp hp
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have l := (v.tracked q a n p h0).1
      have g : n < Shared.ticks q := hn
      have e1 : (v.word (.step p e))[n]?=some e.weight := by
        rw [word,←l,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
      have eq := ok ⟨n,g⟩ e e1
      rw [privateScore,privateScore,dite_eq_left g,dite_eq_left g,ih p h0 (Nat.le_of_lt g)]
      · simp only [eq]
      intro t z h
      apply ok
      rw [word,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h
    · contradiction

theorem actualScore :
    v.privateScore q (v.frontTape q fit (F)) (Shared.ticks q) p =
      v.privateScore q (v.currentPiece q dst src fit i ms.flatten) (Shared.ticks q) p := by
  apply v.sameScore q a _ _ _ _ h (Nat.le_refl _)
  intro t e he x
  exact v.actualFront q a dst src fit x cut hi size space p h ms m t e he
#print axioms actualScore
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def perBlock (i : Nat) (z : Book K q w) (s : Piece K w → KeySpace.A K w) :=
  product (fun t => bankAt t (s ((rebook q z (v.decoderJob q fit i)).piece t))) (Shared.ticks q)

theorem onePass (s : Piece K w → KeySpace.A K w)
    (ok : ∀ t : Fin (Shared.ticks q), s ((rebook q (D) (v.decoderJob q fit i)).piece t) = s ((D).piece t)) :
    v.perBlock q fit i (D) s = Piece.run s 0 (Y) := by
  let z := rebook q (D) (v.decoderJob q fit i)
  have eq (t : Nat) (ys : List (Piece K w)) (size : t+ys.length=Shared.ticks q)
      (h : ∀ k x, ys[k]?=some x → ∀ hk : t+k<Shared.ticks q, s (z.piece ⟨t+k,hk⟩)=s x) :
      v.perBlock q fit i (D) s = Piece.run s t ys *
        product (fun j => bankAt j (s (z.piece j))) t := by
    induction ys generalizing t with
    | nil =>
      have a : t=Shared.ticks q := size
      rw [a,Piece.run,one_mul];rfl
    | cons y ys ih =>
      rw [List.length_cons] at size
      have ht : t<Shared.ticks q := by omega
      have m : ∀ k x, ys[k]?=some x → ∀ a : t+1+k<Shared.ticks q, s (z.piece ⟨t+1+k,a⟩) = s x := by
        intro k x g a
        have e := h (k+1) x g (by omega)
        rw [←e];congr 3;omega
      have e1 : s (z.piece ⟨t,ht⟩)=s y := h 0 y rfl ht
      rw [ih (t+1) (by omega) m,product,dite_eq_left ht,e1,←mul_assoc,Piece.run]
  rw [eq 0 (Y) (by rw [Nat.zero_add];exact v.partLength q a dst src fit u _ h ms) _,product,mul_one]
  intro k x r hk
  rw [v.controls q a dst src fit u cut hi size space p h ms m dst ⟨k,by omega⟩] at r
  rw [←Option.some.inj r]
  refine Eq.trans (ok _) ?_
  congr 3;omega
#print axioms onePass
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {b n : Nat} {ys : Record.Tape b} {ms : List Threshold.Mask}
def pop : Keep → Nat
  | .inl _ => 0
  | .inr (l,_,_) => Threshold.marks l

theorem readMasks (len : ys.length=64*b*n) (ok : Threshold.matchAll (signals n ys) ms)
    (pass : Threshold.enough (29*b) ms=true) :
    ((blocks n (select ys ms.flatten)).map retain).map pop = ms.map Threshold.marks := by
  induction n generalizing ys ms with
  | zero =>
    cases ms with
    | nil => rfl
    | cons => contradiction
  | succ n ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [Nat.mul_succ] at len
      let t := ys.take (64*b)
      let r := ys.drop (64*b)
      have a : t.length = 64*b := by simp only [t,List.length_take];omega
      have d : r.length = 64*b*n := by simp only [r,List.length_drop];omega
      change permit t m ∧ Threshold.matchAll (signals n r) ms at ok
      rw [Threshold.enough,Bool.and_eq_true] at pass
      have h := (selected_blocks d ok.2 pass.2).1
      obtain ⟨_,f⟩ := permit_append ok.1 h
      have e : t ++ r = ys := List.take_append_drop _ _
      rw [e] at f
      obtain ⟨l,g⟩ := selection ok.1
      rw [a] at l
      have found : hits (select t m) = Threshold.marks m := by rw [hits,g,marks_eq]
      rw [List.flatten_cons,f,blocks,←l,List.take_left,List.drop_left]
      simp only [List.map_cons,ih d ok.2 pass.2]
      congr 1
      rw [retain,found]
      split
      · next eq => exact eq.symm
      · simp [pop,g]
#print axioms readMasks
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record Lean.Grind
variable {q : Plan} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
    (h : History q H i ys) (m : ms ∈ admitted q ys) (A : Type) [Ring A]

def invoice (t : Nat) : List Nat → A
  | [] => 1
  | n::ns => if n=0 then invoice t ns else Threshold.u A t n * invoice t ns

def Deck.scale (z : Deck q) : A :=
  let c := (z.tally q.B).val
  if c=0 then 1 else -(invoice A (29*q.b) ((z.data.map (kept q.b)).map pop) *
    Threshold.u A q.threshold c)

theorem paidMarks :
    (((issued h m).data.map (kept q.b)).map pop) = ms.map Threshold.marks := by
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨mem,e⟩ := List.mem_filter.mp m
  have ok := (Threshold.tuples_exact ..).mp mem
  obtain ⟨c,ok1,_⟩ := selected_blocks h.full ok (legalEnough e)
  have d := select_walk c a
  have l := (selection c).1.trans h.full
  have p := (replay i 0 (partition d l ok1).1).1
  simp only [issued,physical,padded,List.map_nil,List.append_nil,p,readMasks h.full ok (legalEnough e)]

theorem exactInvoice :
    (issued h m).scale A = Threshold.lambda A (29*q.b) q.threshold ms := by
  have eq (l : List Threshold.Mask) :
      invoice A (29*q.b) (l.map Threshold.marks)=Threshold.factor A (29*q.b) l := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons,invoice,Threshold.factor,ih]
  simp only [Deck.scale,prefixCount h m,paidMarks h m,eq,Threshold.lambda]
#print axioms exactInvoice
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

local notation "Addr" => Fin (2^v.bits)
def fromRecords (i : Nat) (f r : Book K q w) (p : v.Journey) :=
  Private.pull (id : Addr → Addr) (fun _ =>
    f.deck.scale (All K w) * (v.perBlock q fit i r Piece.r * v.perBlock q fit i r Piece.m)) *
  v.privateScore q (v.frontTape q fit f) (Shared.ticks q) p

theorem actualFees :
    v.fromRecords q fit i (F) (D) p = v.privateTransfers q dst src fit i p ms := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have charge : (F).deck.scale (All K w) = Threshold.lambda (All K w) (29*q.b) q.threshold ms :=
    exactInvoice hist m _
  have obs := v.actualRead q a dst src fit u cut hi size space p h ms m
  rw [fromRecords,charge,v.actualScore q a dst src fit u cut hi size space p h ms m,
    v.onePass q a dst src fit u cut hi size space p h ms m Piece.r (fun t => (obs t).2),
    v.onePass q a dst src fit u cut hi size space p h ms m Piece.m (fun t => (obs t).1)]
  have e := v.rearPrivate q dst src fit i u (Packet.low v.bits 0) (v.word p) 0
    (v.spool q (fun _ => true) dst 0 (v.word p)) ms.flatten
  dsimp only at e
  simp only [privateTransfers,fixedRear,parts,e.1,e.2]
#print axioms actualFees
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def recorded :=
  Threshold.sum (v.route q a (Shared.ticks q)).attach fun r =>
    Threshold.sum (admitted q (v.record q (fun _ => true) dst r.val)).attach fun f =>
      let z := v.packet q a dst src fit (Packet.low v.bits 0) cut hi size space r.val r.property f.val f.property
      v.fromRecords q fit i (z src) (z dst) r.val

theorem recordColumn (j k : Nat) :
    v.restored q dst src fit a cut hi size space d j k =
    Private.finish q i (shortRank q src) (shortRank q dst)
      (v.recorded q a dst src fit cut hi size space) := by
  rw [v.privateColumn,recorded]
  apply congrArg (Private.finish q i (shortRank q src) (shortRank q dst))
  refine Eq.trans (Shared.attached _ _).symm ?_
  apply Ghost.sameSum
  rintro ⟨p,h⟩ _
  dsimp only
  refine Eq.trans (Shared.attached _ _).symm ?_
  apply Ghost.sameSum
  rintro ⟨ms,m⟩ _
  exact (v.actualFees q a dst src fit (Packet.low v.bits 0) cut hi size space p h ms m).symm
#print axioms recordColumn
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {b n : Nat} {ys : Record.Tape b} {ms : List Threshold.Mask}
def pickMask (b : Nat) : Keep → Threshold.Mask
  | .inl _ => List.replicate (64*b) false
  | .inr (l,_,_) => l

theorem emptyMarks (l : Threshold.Mask) (h : Threshold.marks l=0) :
    List.replicate l.length false = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    · rw [List.length_cons,List.replicate_succ,ih h]
    · simp [Threshold.marks] at h

theorem readExact (len : ys.length=64*b*n) (ok : Threshold.matchAll (signals n ys) ms)
    (pass : Threshold.enough (29*b) ms=true) :
    ((blocks n (select ys ms.flatten)).map retain).map (pickMask b) = ms := by
  induction n generalizing ys ms with
  | zero =>
    cases ms with
    | nil => rfl
    | cons => contradiction
  | succ n ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [Nat.mul_succ] at len
      let t := ys.take (64*b)
      let r := ys.drop (64*b)
      have a : t.length = 64*b := by simp only [t,List.length_take];omega
      have d : r.length = 64*b*n := by simp only [r,List.length_drop];omega
      change permit t m ∧ Threshold.matchAll (signals n r) ms at ok
      rw [Threshold.enough,Bool.and_eq_true] at pass
      have h := (selected_blocks d ok.2 pass.2).1
      obtain ⟨_,f⟩ := permit_append ok.1 h
      have e : t ++ r = ys := List.take_append_drop _ _
      rw [e] at f
      obtain ⟨l,g⟩ := selection ok.1
      rw [a] at l
      have found : hits (select t m) = Threshold.marks m := by rw [hits,g,marks_eq]
      rw [List.flatten_cons,f,blocks,←l,List.take_left,List.drop_left]
      simp only [List.map_cons,ih d ok.2 pass.2]
      congr 1
      rw [retain,found]
      split
      · next eq =>
        have ml : m.length = 64*b := by rw [←g,mask,Record.ticks,List.length_map,List.length_map,l]
        rw [pickMask,←ml,emptyMarks m eq]
      · simp [pickMask,g]
#print axioms readExact
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}

def Deck.masks (d : Deck q) := (d.data.map (kept q.b)).map (pickMask q.b)

theorem inverse (h : History q H i ys) (m : ms ∈ admitted q ys) :
    (issued h m).masks = ms := by
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨mem,e⟩ := List.mem_filter.mp m
  have ok := (Threshold.tuples_exact ..).mp mem
  obtain ⟨c,ok1,_⟩ := selected_blocks h.full ok (legalEnough e)
  have d := select_walk c a
  have l := (selection c).1.trans h.full
  have p := (replay i 0 (partition d l ok1).1).1
  simp only [Deck.masks,issued,physical,padded,List.map_nil,List.append_nil,p,readExact h.full ok (legalEnough e)]

theorem sameDeck (h : History q H i ys) {ns : List Threshold.Mask}
    (m : ms ∈ admitted q ys) (n : ns ∈ admitted q ys) (eq : issued h m = issued h n) : ms=ns :=
  (inverse h m).symm.trans ((congrArg Deck.masks eq).trans (inverse h n))

def checkOne (b i : Nat) : Nat → List Nat → List Keep → Prop
  | _,[],[] => True
  | c,r::rs,k::ks => send b i c [k] = [r] ∧
    ((kept b r)=k) ∧ checkOne b i (c + (fragment b r).isSome.toNat) rs ks
  | _,_,_ => False

theorem mode (b r : Nat) :
    (fragment b r).isSome.toNat = match kept b r with | .inl _ => 0 | .inr _ => 1 := by
  simp only [fragment,kept]
  split <;>rfl

#print axioms inverse
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
theorem replayTest (b i c : Nat) (rs : List Nat) (ks : List Keep) :
    checkOne b i c rs ks ↔ send b i c ks=rs ∧ rs.map (kept b)=ks := by
  induction rs generalizing ks c with
  | nil =>
    cases ks with
    | nil => simp [checkOne,send]
    | cons k ks => cases k <;>simp [checkOne,send]
  | cons r rs ih =>
    cases ks with
    | nil => simp [checkOne,send]
    | cons k ks =>
      rw [checkOne,ih,mode]
      by_cases h : kept b r=k
      · rw [h];cases k <;>simp [send,h] <;>grind
      · simp [h]

def validDeck (i : Nat) (ys : Record.Tape q.b) (d : Deck q) : Prop :=
  Threshold.matchAll (signals q.B ys) d.masks ∧
  Threshold.keep (29*q.b) q.threshold d.masks = true ∧
  checkOne q.b i 0 d.data ((blocks q.B (select ys d.masks.flatten)).map retain)

theorem validDeck_iff (h : History q H i ys) (d : Deck q) :
    validDeck i ys d ↔ ∃ m : d.masks ∈ admitted q ys, issued h m = d := by
  rw [validDeck,replayTest]
  constructor
  · rintro ⟨ok,e,c,_⟩
    refine ⟨List.mem_filter.mpr ⟨(Threshold.tuples_exact ..).mpr ok,e⟩,?_⟩
    have g : (physical q.b q.B i (select ys d.masks.flatten) []) = d.data := by
      simpa only [physical,padded,List.map_nil,List.append_nil] using c
    cases d
    simp only [issued]
    congr
  · rintro ⟨m,eq⟩
    obtain ⟨t,e⟩ := List.mem_filter.mp m
    have ok := (Threshold.tuples_exact ..).mp t
    obtain ⟨x,k,a⟩ := h.walk
    obtain ⟨c,ok1,_⟩ := selected_blocks h.full ok (legalEnough e)
    have p := (replay i 0 (partition (select_walk c a) ((selection c).1.trans h.full) ok1).1).1
    have h0 := congrArg Deck.data eq
    simp only [issued,physical,padded,List.map_nil,List.append_nil] at h0
    exact ⟨ok,e,h0,by rw [← h0,p]⟩
#print axioms validDeck_iff
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)
def tuples (r : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range r).flatMap (fun i => (tuples r n).map (i::·))

theorem onceEach (r n : Nat) : (tuples r n).Nodup := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    exact Ghost.pool List.nodup_range (fun _ => tuples r n) (fun _ => ih)
      List.cons (fun _ _ _ _ h => List.cons.inj h)

theorem allTuples (r n : Nat) (xs : List Nat) :
    xs ∈ tuples r n ↔ xs.length=n ∧ ∀ x ∈ xs,x<r := by
  induction n generalizing xs with
  | zero => cases xs <;>simp [tuples]
  | succ n ih =>
    cases xs with
    | nil => simp [tuples]
    | cons x xs => simp [tuples,ih];grind

def make (x : {l // l ∈ tuples (R q) q.B}) : Deck q :=
  let h := (allTuples ..).mp x.property
  ⟨x.val,h.1,h.2⟩

def candidates := (tuples (R q) q.B).attach.map (make q)

theorem allCandidates (d : Deck q) : d ∈ candidates q :=
  List.mem_map.mpr ⟨⟨d.data,(allTuples ..).mpr ⟨d.size,d.room⟩⟩,List.mem_attach ..,rfl⟩

theorem distinctFrom {X Y : Type} (f : X → Y) (l : List X) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun h => e (List.mem_map.mpr ⟨x,h,rfl⟩),ih t⟩

theorem candidateOnce : (candidates q).Nodup := by
  apply Ghost.image _ _ (fun _ _ e => Subtype.ext (congrArg Deck.data e))
  apply distinctFrom Subtype.val
  rw [List.attach_map_subtype_val]
  exact onceEach ..
#print axioms candidateOnce
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
def maskOK : Threshold.Block Nat → Threshold.Mask → Bool
  | [], [] => true
  | _::xs,false::m => maskOK xs m
  | some _::xs,true::m => maskOK xs m
  | _,_ => false
def manyOK : List (Threshold.Block Nat) → List Threshold.Mask → Bool
  | [],[] => true
  | b::bs,m::ms => maskOK b m && manyOK bs ms
  | _,_ => false

theorem matchesSlot (l : Threshold.Block Nat) (m : Threshold.Mask) :
    maskOK l m = true ↔ Threshold.compatible l m := by
  induction l generalizing m with
  | nil => cases m <;>simp [maskOK,Threshold.compatible]
  | cons x l ih =>
    cases m with
    | nil => simp [maskOK,Threshold.compatible]
    | cons y m => cases x <;>cases y <;>simp [maskOK,Threshold.compatible,ih]

theorem matchesMany (l : List (Threshold.Block Nat)) (m : List Threshold.Mask) :
    manyOK l m = true ↔ Threshold.matchAll l m := by
  induction l generalizing m with
  | nil => cases m <;>simp [manyOK,Threshold.matchAll]
  | cons x l ih => cases m <;>simp [manyOK,Threshold.matchAll,matchesSlot,ih]

def verify (i : Nat) (ys : Record.Tape q.b) (d : Deck q) : Bool :=
  manyOK (signals q.B ys) d.masks && Threshold.keep (29*q.b) q.threshold d.masks &&
    decide (physical q.b q.B i (select ys d.masks.flatten) [] = d.data)

theorem verify_iff (h : History q H i ys) (d : Deck q) :
    verify i ys d = true ↔ validDeck i ys d := by
  rw [validDeck_iff h,verify,Bool.and_eq_true,Bool.and_eq_true,matchesMany,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ok,g⟩,e⟩
    refine ⟨List.mem_filter.mpr ⟨(Threshold.tuples_exact ..).mpr ok,g⟩,?_⟩
    cases d;simp only [issued];congr
  · rintro ⟨m,e⟩
    obtain ⟨k,f⟩ := List.mem_filter.mp m
    exact ⟨⟨(Threshold.tuples_exact ..).mp k,f⟩,congrArg Deck.data e⟩
#print axioms verify_iff
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record Lean.Grind
variable {q : Plan} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
def filtered (q : Plan) (i : Nat) (ys : Record.Tape q.b) :=
  (candidates q).filter (verify i ys)

theorem exactList (h : History q H i ys) :
    (filtered q i ys).Perm ((admitted q ys).attach.map (fun m => issued h m.property)) := by
  have hd : (filtered q i ys).Nodup := List.Pairwise.filter _ (candidateOnce q)
  have ha : (admitted q ys).attach.Nodup := by
    apply distinctFrom Subtype.val
    rw [List.attach_map_subtype_val]
    exact Ghost.admittedUnique ..
  apply (List.perm_ext_iff_of_nodup hd (Ghost.image ha _ (fun _ _ eq =>
    Subtype.ext (sameDeck h _ _ eq)))).mpr
  intro d
  rw [filtered,List.mem_filter,verify_iff h,validDeck_iff h]
  constructor
  · rintro ⟨_,m,e⟩
    exact List.mem_map.mpr ⟨⟨_,m⟩,List.mem_attach ..,e⟩
  · intro he
    obtain ⟨⟨ms,m⟩,_,rfl⟩ := List.mem_map.mp he
    exact ⟨allCandidates ..,by rw [inverse h m];exact ⟨m,rfl⟩⟩

theorem rankSum {A : Type} [Ring A] (h : History q H i ys) (f : Deck q → A) :
    Threshold.sum (filtered q i ys) f =
      Threshold.sum (admitted q ys).attach (fun m => f (issued h m.property)) := by
  rw [Ghost.permute f (exactList h),Threshold.mapped]
#print axioms rankSum
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

def bookOf (q : Plan) (i : Nat) (u : Deck q) (src : Nat → Fin 16) : Book K q w :=
  ⟨i,fun _ => Instance.nul q,u,src,fun _ => Piece.direct 1 (unitLocal ..)⟩

def erase (z : Book K q w) := bookOf q (w:=w) (K:=K) z.home z.deck z.source
theorem eraseAt (z : Book K q w) (k : Nat) :
    ((erase z).vertex k).2 = (z.vertex k).2 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Book.vertex,Book.vertex]
    unfold runAt
    dsimp only
    split <;>split <;>rfl
end EntryClock.Shared
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

theorem eraseAll (f r : Book K q w) (i : Nat) :
    v.fromRecords q fit i (erase f) (erase r) p =
      v.fromRecords q fit i f r p := by
  have ef : v.frontTape q fit (erase f)=v.frontTape q fit f := by
    funext t;rw [frontTape,frontTape,eraseAt];rfl
  have er (s : Piece K w → KeySpace.A K w) :
      v.perBlock q fit i (erase r) s=v.perBlock q fit i r s := by
    simp only [perBlock,rebook,eraseAt]
  rw [fromRecords,fromRecords,ef,er,er];rfl
#print axioms eraseAll
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def ledger (i : Nat) (d : Deck q) (p : v.Journey) :=
  v.fromRecords q fit i (bookOf q i d src) (bookOf q i d dst) p
def retainedRanks (i : Nat) (p : v.Journey) :=
  filtered q i (v.record q (fun _ => true) dst p)
def allRecords (i : Nat) :=
  Threshold.sum (v.route q a (Shared.ticks q)) fun p =>
    Threshold.sum (v.retainedRanks q dst i p) fun z =>
      v.ledger q dst src fit i z p

theorem physicalColumn (j k : Nat) :
    v.restored q dst src fit a cut hi size space d j k =
    Private.finish q i (shortRank q src) (shortRank q dst)
      (v.allRecords q a dst src fit i) := by
  rw [v.recordColumn,recorded,allRecords]
  apply congrArg (Private.finish q i (shortRank q src) (shortRank q dst))
  refine Eq.trans ?_ (Shared.attached _ _)
  apply Ghost.sameSum
  rintro ⟨p,h⟩ _
  dsimp only
  rw [retainedRanks,rankSum (v.history q a _ dst hi size space p h)]
  apply Ghost.sameSum
  rintro ⟨ms,m⟩ _
  let b := v.packet q a dst src fit (Packet.low v.bits 0) cut hi size space p h ms m
  exact (v.eraseAll q fit p (b src) (b dst) i).symm
#print axioms physicalColumn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
def backBill (i : Nat) (z : Deck q) :=
  let r : Book K q w := bookOf q i z dst
  Private.pull (id : Addr → Addr) (fun _ =>
    z.scale (All K w) * (v.perBlock q fit i r Piece.r * v.perBlock q fit i r Piece.m))

def columnRoute (i : Nat) (z : Deck q) :=
  (v.route q a (Shared.ticks q)).filter fun p => verify i (v.record q (fun _ => true) dst p) z

def byRecord (i : Nat) :=
  Threshold.sum (candidates q) fun z =>
    v.backBill q dst fit i z *
      Threshold.sum (v.columnRoute q a dst i z)
        (v.privateScore q (v.frontTape q fit (bookOf q i z src)) (Shared.ticks q))

theorem flipTest {X Y A : Type} [Ring A] (xs : List X) (ys : List Y)
    (g : X → Y → Bool) (f : Y → X → A) :
    (Threshold.sum xs fun x => Threshold.sum (ys.filter (g x)) fun y => f y x) =
    (Threshold.sum ys fun y => Threshold.sum (xs.filter (fun x => g x y)) (f y)) := by
  induction xs with
  | nil => exact (Threshold.zeroes _).symm
  | cons x xs ih =>
    rw [Threshold.sum,ih]
    clear ih
    induction ys with
    | nil => exact add_zero _
    | cons y ys ih =>
      cases h : g x y <;>simp only [List.filter_cons,h,ite_true,Bool.false_eq_true,ite_false,Threshold.sum] <;>grind
theorem routeColumn (j k : Nat) :
    v.restored q dst src fit a cut hi size space d j k =
    Private.finish q i (shortRank q src) (shortRank q dst)
      (v.byRecord q a dst src fit i) := by
  rw [v.physicalColumn,allRecords]
  apply congrArg (Private.finish q i (shortRank q src) (shortRank q dst))
  unfold retainedRanks filtered
  rw [flipTest]
  apply Ghost.sameSum
  intro z _
  rw [←Threshold.left]
  rfl
#print axioms routeColumn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

def moveRank (m : Endo K q w) : Op K (X) := pull id (fun _ => m)
def moveKeys (m : Op K (Addr × AllKeys w × Nat)) : Op K (X) where
  app f x := m.app (fun y => f (y.1,x.2.1,y.2)) (x.1,x.2.2)
  linear f g x := m.linear (fun y => f (y.1,x.2.1,y.2)) (fun y => g (y.1,x.2.1,y.2)) _

theorem across (x y : Endo K q w) : v.moveRank q (x*y) = v.moveRank q x * v.moveRank q y := rfl

theorem exchangeTrailer (x y : Ranks q) (k : Nat) (m : Op K (Addr × AllKeys w × Nat)) :
    v.moveKeys q m * v.moveRank q (product (rows x y) k) =
    v.moveRank q (product (rows x y) k) * v.moveKeys q m := by
  induction k with
  | zero => rw [product,show v.moveRank q (w:=w) 1 = 1 from rfl,mul_one,one_mul]
  | succ k ih =>
    rw [product]
    split
    · rw [across];apply Graph.Signed.prod _ ih
      apply Op.point
      rintro f ⟨u,b,z⟩
      simp only [Op.mul_apply,moveKeys,moveRank,pull,id_eq,rows,Shared.unit]
      split
      · rfl
      · apply m.app_zero
    · exact ih

def rankEdge (k : Nat) (e : Arc K q w k) : Edge (N) (A) :=
  ⟨(e.home,Shared.index q d k e.src),(e.home,Shared.index q d (k+1) e.dst),
    Contact.spectator (v.moveRank q e.op)⟩

def privateTick (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) : Edge (N) (A) :=
  ⟨(i,Shared.index q d (Shared.tick q t) ((S) t e.src,r)),
    (i,Shared.index q d ((Shared.tick q t).val+1) ((S) (t.val+1) e.dst,r)),
    Contact.spectator (v.moveKeys q (pull (v.backOne e.weight)
      (fun u => bankAt t (live t r e u).f)))⟩

def privateLinks (ps : (j : Fin q.B) → List (Arc K q w (patch q j))) (k : Nat) :=
  runAt q (fun j => (ps j).map (v.rankEdge q d (patch q j)))
    (fun t => branch fun r => (v.linksAt q a t).map (v.privateTick q a cut d i live t r)) [] k

def everyPatch (j : Fin q.B) := branch (fun r => layerBurst q (K:=K) (w:=w) i j r)
def pickPatch (j : Fin q.B) :=
  ((everyPatch q (K:=K) (w:=w) z.home j).filter (condition q z.plain true (patch q j))).filter
    (condition q z.bits false (patch q j))
def activeKey (t : Fin (Shared.ticks q)) := live t (z.vertex (Shared.tick q t)).2

def openPrivate (i : Nat) : N × A := ((i,Shared.index q d 0 (Deck.init q ((S) 0 (v.z q)))),1)
def privateEnd (x : PinAt q) : N × A := ((x.1,Shared.index q d (count q) x.2),1)

def atTip (k : Nat) (p : v.Journey) := (L) k ((S) (visits q k) (tip p))
def freight (k : Nat) (p : v.Journey) : A :=
  Contact.spectator (v.moveRank q (product (rows z.plain z.bits) (seen q k)) *
    v.moveKeys q (v.privateScore q (v.activeKey q z live) (visits q k) p))
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

open Crop
theorem onceSum {Y : Type} [Ring Y] {n : Nat} (c : Fin n) (b : Fin n → Y) :
    Threshold.sum (List.finRange n) (fun i => if i=c then b i else 0) = b c := by
  have x := once _ c b (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange _)] at x
  have h := congrArg (fun l => Threshold.sum l id) x
  rw [Threshold.bind_sum,Threshold.single] at h
  refine Eq.trans ?_ h
  apply Ghost.sameSum
  intro i _
  split <;>simp [Threshold.sum,add_zero]

theorem sameSource {T Y : Type} [Ring Y] (x : N) (f : T → Edge (N) Y) (g : N → Y)
    (ps : List T) (ok : T → Bool) (h : ∀ e ∈ ps, (f e).src=x → ok e) :
    one (ps.map f) g x = one ((ps.filter ok).map f) g x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have r := ih (fun e he => h _ (List.mem_cons_of_mem _ he))
    unfold one follow at r ⊢
    rw [List.filter_cons,List.map_cons,total,r]
    by_cases yes : ok p = true
    · rw [ite_eq_left yes,List.map_cons,total]
    · rw [ite_eq_right yes,ite_eq_right (mt (h p (List.mem_cons_self ..)) yes),add_comm,add_zero]

theorem patchOnly (j : Fin q.B) (f : N → A) (c : Fin (C q)) :
    let k := (patch q j).val
    one ((P) (pickPatch q z) k) f ((L) k c) =
    f ((L) (k+1) c) * Contact.spectator (v.moveRank q (z.transfer .forward j)) := by
  dsimp only
  rw [privateLinks,onPatch]
  have sel := v.conditioned q a cut z (fun t r e => live t r e (Packet.low v.bits 0))
    (patch q j) (patch q j).isLt
  rw [v.patchList] at sel
  simp only [guarded,allChoices,onPatch,Function.comp_apply,allAt,dite_true] at sel
  rw [sameSource q _ _ _ _ (byTail q _ (z.vertex (patch q j)).2) (by
    intro e _ he
    have eq := congrArg Prod.snd (Shared.recover (Prod.mk.inj he).2).2
    exact _root_.decide_eq_true eq)]
  unfold pickPatch everyPatch
  rw [sel,one,follow,List.map_map,toSum]
  change Threshold.sum (List.finRange (C q)) (fun u =>
    if (L) (patch q j) u = (L) (patch q j) c then
      f ((L) ((patch q j).val+1) u) * Contact.spectator (v.moveRank q (z.transfer .forward j))
    else 0) = _
  simp only [matchAt]
  exact onceSum c (fun u => f ((L) ((patch q j).val+1) u) * Contact.spectator
    (v.moveRank q (z.transfer .forward j)))

theorem followBranch {T Y : Type} [Ring Y] (src : T → N) (g : T → Y)
    (ps : Trailer q → List T) (k : Nat) (c : Fin (C q))
    (h : ∀ r, ∀ e ∈ ps r, src e=(L) k c → r=(z.vertex k).2) :
    follow src g (branch ps) ((L) k c) = follow src g (ps (z.vertex k).2) ((L) k c) := by
  have dist (xs : List T) : follow src g xs ((L) k c) =
      total g (xs.filter (fun x => decide (src x=(L) k c))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold follow at ih ⊢
      rw [total,ih,List.filter_cons]
      by_cases eq : src x=(L) k c <;>simp [eq,total,AddCommMonoid.zero_add]
  let test := fun x => decide (src x=(L) k c)
  have only (r : Trailer q) :
      (ps r).filter test = if r=(z.vertex k).2 then (ps r).filter test else [] := by
    split
    · rfl
    · next ne =>
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      have u := List.mem_filter.mp he
      exact ne (h r e u.1 (_root_.of_decide_eq_true u.2))
  rw [dist,dist]
  have E : (branch ps).filter test = branch (fun r => (ps r).filter test) := by
    simp only [branch,Shared.spread,List.filter_flatMap]
  rw [E,show (fun r => (ps r).filter test) = _ from funext only,exactTail]
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

open Crop
local notation "Z" => v.atTip q a cut d z
local notation "F" => v.freight q z live
local notation "G" => (P) (pickPatch q z)
local notation "R" => v.route q a

theorem patchAdvance (j : Fin q.B) (p : v.Journey) (f : N → A) :
    let k := (patch q j).val
    one ((G) k) f ((Z) k p) * (F) k p = f ((Z) (k+1) p) * (F) (k+1) p := by
  dsimp only [atTip]
  rw [v.patchOnly,freight,freight,←(patchTime q j).2.2,(patchTime q j).1,
    (patchTime q j).2.1,product,dite_eq_left j.isLt,across,mul_assoc]
  rfl

theorem tickAdvance (t : Fin (Shared.ticks q)) (p : v.Journey) (hp : p ∈ (R) t) (f : N → A) :
    let k := (Shared.tick q t).val
    one ((G) k) f ((Z) k p) * (F) k p =
      Threshold.sum ((v.linksAt q a t).flatMap (fun e => if e.src=tip p then [Path.step p e] else []))
        (fun r => f ((Z) (k+1) r) * (F) (k+1) r) := by
  dsimp only [atTip]
  rw [privateLinks,onTick,one,followBranch q d z _ _ _ _ _ (by
    intro r e he h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    have u := congrArg Prod.snd (Shared.recover (Prod.mk.inj h).2).2
    exact u),follow,toSum,←Threshold.right,Threshold.bind_sum]
  apply Ghost.sameSum
  intro e he
  have cmp : (v.privateTick q a cut d z.home live t (z.vertex (Shared.tick q t)).2 e).src =
      (L) (Shared.tick q t) ((S) (visits q (Shared.tick q t)) (tip p)) ↔ e.src=tip p := by
    rw [(tickTime q t).1]
    change (L) (Shared.tick q t) ((S) t e.src) = _ ↔ _
    rw [matchAt]
    have e0 := ((v.tags q a).numbered q v.L (v.ρ q) (v.z q) t t.isLt e (v.rawMem q a he)).1
    have p0 := v.current q a hp (Nat.le_of_lt t.isLt)
    exact ⟨fun g => (Prod.mk.inj (v.shortUnique q a cut e0 p0 g)).2,fun g => g ▸ rfl⟩
  by_cases h : e.src=tip p
  · rw [ite_eq_left (cmp.mpr h),ite_eq_left h,Threshold.single,mul_assoc]
    have dst : (v.privateTick q a cut d z.home live t (z.vertex (Shared.tick q t)).2 e).dst =
        (L) ((Shared.tick q t).val+1) ((S) (t.val+1) e.dst) := by
      unfold locus cellAt
      rw [z.maintain];rfl
    rw [dst,freight,freight,(tickTime q t).1,(tickTime q t).2.1,
      (tickTime q t).2.2,privateScore,dite_eq_left t.isLt]
    apply congrArg (fun y => f ((L) ((Shared.tick q t).val+1) ((S) (t.val+1) e.dst)) * y)
    let m := pull (v.backOne e.weight) (fun u => bankAt t (v.activeKey q z live t e u).f)
    let a := v.moveRank q (w:=w) (product (rows z.plain z.bits) (seen q ((Shared.tick q t).val+1)))
    let b := v.moveKeys q (v.privateScore q (v.activeKey q z live) t p)
    change Contact.spectator (v.moveKeys q m * (a*b)) =
      Contact.spectator (a*(v.moveKeys q m*b))
    rw [←mul_assoc,exchangeTrailer,mul_assoc]
  · rw [ite_eq_right (mt cmp.mp h),ite_eq_right h,zero_mul];rfl

theorem scanFront (k : Nat) (hk : k ≤ count q) (f : N → A) :
    sumAt [v.openPrivate q a cut d z.home] (G) k f =
    Threshold.sum ((R) (visits q k)) (fun p => f ((Z) k p) * (F) k p) := by
  induction k generalizing f with
  | zero =>
    change f _ * (1 : A) + 0 = f _ * (Contact.spectator (1 * 1)) + 0
    rw [one_mul]
    rfl
  | succ k ih =>
    rw [Crop.next,ih (by omega)]
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      subst k
      rw [←(patchTime q j).2.2]
      exact Ghost.sameSum _ _ _ (fun p _ => v.patchAdvance q a cut d z live j p f)
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      subst k
      rw [(tickTime q t).1,(tickTime q t).2.1]
      unfold Instance.route
      rw [paths,joins,Threshold.bind_sum]
      exact Ghost.sameSum _ _ _ (fun p hp => v.tickAdvance q a cut d z live t p hp f)
#print axioms scanFront
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

open Crop
local notation "Z" => v.atTip q a cut d z
local notation "F" => v.freight q z live
local notation "G" => (P) (pickPatch q z)
local notation "R" => v.route q a
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q z.home)
local notation "I" => [v.openPrivate q (w:=w) a cut d z.home]

def fanSum (i : Nat) (ps : (j : Fin q.B) → List (Arc K q w (patch q j))) :=
  total (Paths.result (Graph.Signed.b .forward)) (complete [v.openPrivate q a cut d i]
    (v.privateLinks q a cut d i live ps) (count q) ((allOut q i).map (v.privateEnd q d)))

theorem matchEnd (c : Fin (C q)) :
    follow Prod.fst (fun x => Graph.Signed.b .forward x.1 * x.2) (O) ((L) (count q) c) =
    Graph.Signed.b .forward (z.finish d) := by
  let f := fun x : N × A => Graph.Signed.b .forward x.1 * x.2
  change follow Prod.fst f _ _ = _
  have eq := followBranch q d z Prod.fst f (fun r =>
    (List.finRange (C q)).map (fun u => v.privateEnd q (w:=w) d (z.home,u,r))) (count q) c
  have dist : (O) = branch (fun r =>
    (List.finRange (C q)).map (fun u => v.privateEnd q (w:=w) d (z.home,u,r))) := by
    simp only [allOut,branch,Shared.spread,List.map_flatMap,List.map_map,Function.comp_def]
  rw [dist,eq (by
    intro r e he h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    have g := congrArg Prod.snd (Shared.recover (Prod.mk.inj h).2).2
    exact g),follow,toSum]
  change Threshold.sum (List.finRange (C q)) (fun u =>
    if (L) (count q) u = (L) (count q) c then Graph.Signed.b .forward ((L) (count q) u) * (1 : A) else 0) = _
  simp only [matchAt,mul_one]
  exact onceSum c (fun u => (Graph.Signed.b .forward ((L) (count q) u) : A))

theorem sumPrivate :
    v.fanSum q a cut d live z.home (pickPatch q z) =
      Threshold.sum ((R) (Shared.ticks q)) (fun p =>
        Graph.Signed.b .forward (z.finish d) * Contact.spectator
          (v.moveRank q (product (rows z.plain z.bits) q.B) *
           v.moveKeys q (v.privateScore q (v.activeKey q z live) (Shared.ticks q) p))) := by
  have eq : v.fanSum q a cut d live z.home (pickPatch q z) =
      sumAt (I) (G) (count q) (follow Prod.fst (fun x => Graph.Signed.b .forward x.1 * x.2) (O)) := by
    rw [fanSum,complete]
    apply Crop.endAt
    intros;exact (mul_assoc ..).symm
  rw [eq,v.scanFront q a cut d z live _ (Nat.le_refl _),(terminalTime q).2]
  apply Ghost.sameSum
  intro p _
  rw [atTip,v.matchEnd,freight,(terminalTime q).1,(terminalTime q).2]
#print axioms sumPrivate
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

open Crop
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q z.home)
local notation "I" => [v.openPrivate q (w:=w) a cut d z.home]
abbrev Patches (K : Type) [CommRing K] (q : Plan) (w : Nat) := (j : Fin q.B) → List (Arc K q w (patch q j))
def blind (x : Endo K q w) : A := Contact.spectator (v.moveRank q x)
theorem passPrivate (xs ys : Patches K q w) (B : Nat → Endo K q w)
    (st : ∀ k, ∃ (p : Ranks q → Prop) (r : DecidablePred p), B k = @shutter K _ w q p r)
    (h : ∀ j : Fin q.B, Through (v.blind q (B j.val)) (v.blind q (B (j.val+1)))
      ((xs j).map (v.rankEdge q d _)) ((ys j).map (v.rankEdge q d _))) :
    v.fanSum q a cut d live z.home ys * v.blind q (B 0) =
      v.blind q (B q.B) * v.fanSum q a cut d live z.home xs := by
  have step (k : Nat) (hk : k < count q) :
      Through (v.blind q (B (seen q k))) (v.blind q (B (seen q (k+1))))
        ((P) xs k) ((P) ys k) := by
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      subst k
      rw [privateLinks,privateLinks,onPatch,onPatch,(patchTime q j).1,(patchTime q j).2.1]
      exact h j
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      subst k
      rw [privateLinks,privateLinks,onTick,onTick,←(tickTime q t).2.2]
      obtain ⟨p,dp,r⟩ := st (seen q (Shared.tick q t))
      rw [r]
      let G := branch (fun r => (v.linksAt q a t).map (v.privateTick q a cut d z.home live t r))
      have equal : (G.filter (fun _ => true)).map id = G := by simp
      have hp := Crop.select G id (fun _ => true) (v.blind q (w:=w) (shutter p))
        (v.blind q (shutter p))
      rw [equal,List.map_id] at hp
      apply hp
      intro e he
      obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp he
      obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      apply Op.point
      rintro f ⟨m,y,u,b,z⟩
      simp only [id_eq,ite_true,Op.mul_apply,privateTick,Contact.spectator,moveKeys,pull,
        blind,moveRank,shutter]
      split
      · rfl
      · exact Op.app_zero ..
  have a0 (x : N × A) (h : x ∈ (I)) : x.2 * v.blind q (B (seen q 0)) = v.blind q (B (seen q 0)) * x.2 := by
    obtain rfl := List.mem_singleton.mp h
    simp [openPrivate,one_mul,mul_one]
  have c := Crop.sweep (I) (O) ((P) xs) ((P) ys) (fun k => v.blind q (B (seen q k)))
    (count q) (Graph.Signed.b .forward) a0 step
  rw [(terminalTime q).1] at c
  apply c
  intro x hx
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  simp only [privateEnd,mul_one]
  exact (Contact.rear ..).symm
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

open Crop
def frontPatch (j : Fin q.B) :=
  (everyPatch q (K:=K) (w:=w) z.home j).filter (condition q z.plain true (patch q j))

local notation "Raw" => everyPatch q (K:=K) (w:=w) z.home
local notation "Col" => frontPatch q z
local notation "F" => v.fanSum q a cut d live z.home
local notation "I" => v.blind q (w:=w) (tailPart z.plain 0)
local notation "D" => v.blind q (w:=w) (frontPart z.bits q.B)

theorem privateFan :
    (D) * ((F) (Raw) * (I)) =
      Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        Graph.Signed.b .forward (z.finish d) * Contact.spectator
          (v.moveRank q (product (rows z.plain z.bits) q.B) *
           v.moveKeys q (v.privateScore q (v.activeKey q z live) (Shared.ticks q) p))) := by
  let stub := fun (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) =>
    live t r e (Packet.low v.bits 0)
  have gate (j : Fin q.B) (e : Arc K q w (patch q j)) (he : e ∈ (Raw) j) :=
    v.firstRule q a cut z z.home stub (patch q j) e (by
      simp only [allChoices,onPatch,allAt,Function.comp_apply,dite_true];exact he)
  have unit : v.blind q (w:=w) 1 = 1 := rfl
  have src := v.passPrivate q a cut d z live (Col) (Raw) (tailPart z.plain)
    (fun k => ⟨_,_,rfl⟩)
  rw [(Shared.release z.plain).2,unit,one_mul] at src
  have s : (F) (Raw) * (I) = (F) (Col) := by
    apply src
    intro j
    apply Crop.restrict
    intro e he
    have g := (gate j e he).1
    rw [(patchTime q j).1,(patchTime q j).2.1] at g
    split <;>rename_i h
    · rw [ite_eq_left h] at g;exact congrArg (v.blind q) g
    · rw [ite_eq_right h] at g;exact congrArg (v.blind q) g
  rw [s,←v.sumPrivate q a cut d z live]
  have dst := v.passPrivate q a cut d z live (Col) (pickPatch q z) (frontPart z.bits)
    (fun k => ⟨_,_,rfl⟩)
  rw [(Shared.release z.bits).1,unit,mul_one] at dst
  symm
  apply dst
  intro j
  apply Crop.select
  intro e he
  have g := (gate j e (List.mem_filter.mp he).1).2
  rw [(patchTime q j).1,(patchTime q j).2.1] at g
  split <;>rename_i h
  · rw [ite_eq_left h] at g;exact congrArg (v.blind q) g
  · rw [ite_eq_right h] at g;exact congrArg (v.blind q) g
#print axioms privateFan
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "Y" => Addr × AllKeys w × Nat
local notation "I" => Graph.Signed.Index (Bank q w)

def shuffle (p : A) : Op K (Addr × I) where
  app f z := p.app (fun x => f (x.2.2.1,x.1,x.2.1,x.2.2.2)) (z.2.1,z.2.2.1,z.1,z.2.2.2)
  linear f g _ := p.linear (fun x => f (x.2.2.1,x.1,x.2.1,x.2.2.2))
    (fun x => g (x.2.2.1,x.1,x.2.1,x.2.2.2)) _
theorem shuffleSum {Z : Type} (l : List Z) (f : Z → A) :
    v.shuffle q (Threshold.sum l f) =
    Threshold.sum l (fun z => v.shuffle q (f z)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Threshold.sum,Threshold.sum,← ih];rfl
theorem shuffled (x y : Ranks q) (vtx : V (pool q)) (m : Op K (Y)) :
    v.shuffle q (Graph.Signed.b .forward vtx * Contact.spectator
      (v.moveRank q (product (rows x y) q.B) * v.moveKeys q m)) =
    Private.finish q vtx.1 x y m := by
  apply Op.point
  rintro f ⟨u,j,a,k,z⟩
  simp only [shuffle,Private.finish,Op.mul_apply,Shared.result,Graph.Signed.b,Contact.spectator,
    moveRank,moveKeys,Private.spread,pull,id_eq,Shared.matrix,widen,Op.one_apply]
#print axioms shuffled
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "Y" => Addr × AllKeys w × Nat
local notation "I" => Graph.Signed.Index (Bank q w)

def deployed :=
    v.blind q (w:=w) (frontPart z.bits q.B) *
      (v.fanSum q a cut d live z.home (everyPatch q (K:=K) (w:=w) z.home) *
        v.blind q (w:=w) (tailPart z.plain 0))
theorem launch :
    v.shuffle q (v.deployed q a cut d z live) =
    Private.finish q z.home z.plain z.bits
      (Threshold.sum (v.route q a (Shared.ticks q))
        (v.privateScore q (v.activeKey q z live) (Shared.ticks q))) := by
  rw [deployed,v.privateFan,v.shuffleSum,Private.finish_sum]
  apply Ghost.sameSum
  intro p _
  exact v.shuffled q z.plain z.bits (z.finish d) _
#print axioms launch
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

local notation "Raw" => everyPatch q (K:=K) (w:=w) i
local notation "G" => v.privateLinks q a cut d i live (Raw)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]

def realTick (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) :=
  pull (v.backOne e.weight) (fun u => bankAt t (live t r e u).f)
def realSwap := ∀ t u : Fin (Shared.ticks q), t≠u → ∀ r s, ∀ e ∈ v.linksAt q a t, ∀ f ∈ v.linksAt q a u,
    v.realTick q live t r e * v.realTick q live u s f =
    v.realTick q live u s f * v.realTick q live t r e

inductive Payload : Nat → Op K (X) → Prop where
  | rank (j : Fin q.B) (x y : Fin (R q)) :
      Payload (patch q j).val (v.moveRank q (Shared.unit j x y))
  | key (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) (h : e ∈ v.linksAt q a t) :
      Payload (Shared.tick q t).val (v.moveKeys q (v.realTick q live t r e))

theorem realUnit (j : Fin q.B) (x y : Fin (R q)) (m : Op K (Addr × AllKeys w × Nat)) :
    v.moveKeys q m * v.moveRank q (Shared.unit j x y) =
    v.moveRank q (Shared.unit j x y) * v.moveKeys q m := by
  apply Op.point
  rintro f ⟨u,b,z⟩
  simp only [Op.mul_apply,moveKeys,moveRank,pull,id_eq,Shared.unit]
  split
  · rfl
  · apply m.app_zero

theorem realPair (ok : v.realSwap q a live) {k l : Nat} {x y : Op K (X)}
    (p : v.Payload q a live k x) (r : v.Payload q a live l y) (ne : k ≠ l) :
    x*y=y*x := by
  cases p <;>cases r
  · rename_i j x y t c e
    exact congrArg (v.moveRank q) (units (i:=j) (j:=t) (by intro h;subst t;contradiction) x y c e)
  · exact (v.realUnit ..).symm
  · exact v.realUnit ..
  · rename_i t r e he u s f hf
    exact congrArg (v.moveKeys q) (ok t u (by intro h;subst u;contradiction) r s e he f hf)

theorem realShape (k : Nat) (hk : k<count q) (e : Edge (N) (A)) (he : e ∈ (G) k) :
    depth q e.src=k ∧ depth q e.dst=k+1 ∧ e.src.1=e.dst.1 ∧
    ∃ x, v.Payload q a live k x ∧ e.weight=Contact.spectator x := by
  rcases totalOrder q ⟨k,hk⟩ with ⟨j,b⟩|⟨t,b⟩
  · have x : (patch q j).val=k := congrArg Fin.val b
    subst k
    rw [privateLinks,onPatch] at he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨y,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨m,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨depth_eq d _ (Nat.le_of_lt hk) _ _,depth_eq d _ hk _ _,rfl,_,.rank j (embedRank q y) m,rfl⟩
  · have x : (Shared.tick q t).val=k := congrArg Fin.val b
    subst k
    rw [privateLinks,onTick] at he
    obtain ⟨r,_,hu⟩ := List.mem_flatMap.mp he
    obtain ⟨y,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨m,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    exact ⟨depth_eq d _ (Nat.le_of_lt hk) _ _,depth_eq d _ hk _ _,rfl,_,.key t (r,y,m) c hc,rfl⟩
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

local notation "Raw" => everyPatch q (K:=K) (w:=w) i
local notation "G" => v.privateLinks q a cut d i live (Raw)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
variable (ok : v.realSwap q a live)
include ok in
theorem privateOrdered : Ordered (depth q) .forward (I) (G) (O) (count q) := by
  have bare (p : Op K (X)) : Bare (pool q) .forward (Contact.spectator p) :=
    ⟨Contact.commutes p,Contact.front p _,Contact.rear p _⟩
  constructor
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨depth_eq d _ (Nat.zero_le _) _ _,bare 1⟩
  · intro k hk e he
    obtain ⟨l,r,c,x,hx,ex⟩ := v.realShape q a cut d i live k hk e he
    refine ⟨l,r,c,ex.symm ▸ bare x,?_,?_⟩
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      simp only [openPrivate,one_mul,mul_one]
    · intro j hj f hf
      obtain ⟨_,_,_,y,hy,ey⟩ := v.realShape q a cut d i live j (Nat.lt_trans hj hk) f hf
      rw [ey,ex]
      exact congrArg Contact.spectator (v.realPair q a live ok hy hx (Nat.ne_of_lt hj))
  · intro u hu
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨depth_eq d _ (Nat.le_refl _) _ _,bare 1,by intros;simp [privateEnd,one_mul,mul_one],
      by intros;simp [privateEnd,one_mul,mul_one]⟩

def privateRun (j : Nat) :=
  Slices.bracket (M g (Graph.Signed.a .forward) (I)) (Xk g (G)) (count q)
    (J g (Graph.Signed.b .forward) (O)) (Slices.pulse j 1)
include ok in
theorem privateLead (j : Nat) :
    (∀ t, t<j → v.privateRun q a cut d i live j (count q+t)=0) ∧
    normalize (Op.scalar v.half) (count q+1) (v.privateRun q a cut d i live j (count q+j)) =
    v.fanSum q a cut d live i (Raw) :=
  (v.privateOrdered q a cut d i live ok).retained v.half v.hh j
#print axioms privateLead
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "Y" => Addr × AllKeys w × Nat
local notation "I" => Graph.Signed.Index (Bank q w)

def nativeLaunch (j : Nat) :=
  v.shuffle q (v.blind q (w:=w) (frontPart z.bits q.B) *
    (normalize (Op.scalar v.half) (count q+1)
      (v.privateRun q a cut d z.home live j (count q+j)) *
      v.blind q (w:=w) (tailPart z.plain 0)))

theorem launched (ok : v.realSwap q a live) (j : Nat) :
    v.nativeLaunch q a cut d z live j =
    Private.finish q z.home z.plain z.bits
      (Threshold.sum (v.route q a (Shared.ticks q))
        (v.privateScore q (v.activeKey q z live) (Shared.ticks q))) := by
  rw [nativeLaunch,(v.privateLead q a cut d z.home live ok j).2]
  exact v.launch q a cut d z live
#print axioms launched
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def after (i k : Nat) (z : Deck q) :=
  let r : Book K q w := bookOf q i z dst
  Contact.spectator (widen (q:=q) (z.scale (All K w))) *
  (v.returnColumn q dst fit d i k z.chosen *
    (Graph.Signed.b .decoder (r.finish d) *
      Contact.spectator (widen (v.perBlock q fit i r Piece.m))))

theorem afterUnit (k : Nat) (x : All K w) :
    v.after q dst fit d i k z * Shared.result q i (shortRank q src) z.chosen x =
    Shared.result q i (shortRank q src) (shortRank q dst)
      (z.scale (All K w) * (v.perBlock q fit i (R) Piece.r * v.perBlock q fit i (R) Piece.m * x)) := by
  let r := rebook q (R) (v.decoderJob q fit i)
  have eq : v.returnColumn q dst fit d i k z.chosen = r.lead d .decoder v.half k :=
    decoderColumn q d (R) _ _ v.hh k
  have lift (n : Nat) : product (r.port .decoder) n =
      widen (product (fun t : Fin (Shared.ticks q) => bankAt t (r.piece t).r) n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [product,product,ih];split <;>rfl
  simp only [after,eq]
  rw [mul_assoc]
  rw [←Shared.billOn]
  apply congrArg (Contact.spectator (widen (q:=q) (z.scale (All K w))) * ·)
  rw [r.normalized d _ _ v.hh]
  change _ * (Graph.Signed.b .forward ((R).finish d) * Contact.spectator
    (product (rows (shortRank q src) z.chosen) q.B * widen x)) = _
  rw [Book.aside _ _ (show ((R).finish d).1 = (r.finish d).1 from rfl),r.completed,lift]
  exact congrArg (fun p => Graph.Signed.b .forward ((R).finish d) * Contact.spectator p)
    (Shared.both (shortRank q src) z.chosen (shortRank q dst) x
      (v.perBlock q fit i (R) Piece.m) (v.perBlock q fit i (R) Piece.r))
#print axioms afterUnit
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def backColumn (i k : Nat) (z : Deck q) :=
  Private.pull (id : Addr → Addr) (fun _ => v.after q dst fit d i k z)

theorem closeRank (k : Nat) (x : Op K (Addr × Key)) :
    v.backColumn q dst fit d i k z * Private.finish q i (shortRank q src) z.chosen x =
    Private.finish q i (shortRank q src) (shortRank q dst) (v.backBill q dst fit i z * x) := by
  have split (x y : Ranks q) (f : All K w) (u : Op K (Addr × Key)) :
      Private.finish q i x y (Private.pull id (fun _ => f) * u) =
        Private.pull id (fun _ => Shared.result q i x y f) * Private.spread q u := by
    rw [←Private.finish_pull,Private.finish,Private.finish,mul_assoc]
    rfl
  rw [backColumn,Private.finish,←mul_assoc,Private.comp]
  simp only [v.afterUnit q dst src fit d z _,mul_one]
  exact (split _ _ _ _).symm
#print axioms closeRank
end EntryClock.Instance

namespace EntryClock.Wiring
open PhaseClock Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
    (u g : Nat) (idx : Nat → Nat → Nat)
local notation "P" => physical r u g idx
local notation "E" => packet r u g idx

def groupId : (P).Ids → Nat ⊕ (Nat × Nat)
  | .inl a => .inl a
  | .inr ⟨p,_⟩ => .inr p
def previous (e : (P).Ids) (x : Addr r u g) :=
  Packet.low (codec r u g).bits (x.val ^^^ ((E) e).mask)

theorem nextWeight (e f : (P).Ids) (x : Addr r u g) (h : ((E) e).weight x ≠ 0) :
    ((E) f).weight (previous r u g idx e x) =
      if groupId r u g idx e = groupId r u g idx f then 0 else ((E) f).weight x := by
  rcases e with a | ⟨⟨a,b⟩,z⟩
  · have live : (P).hit a x := by
      by_cases l : (P).hit a x
      · exact l
      · exact False.elim (h (ite_eq_right l))
    have lt : a<u := by simp [physical,many] at live;exact live.1
    rw [previous,packet,upMove r u g idx ⟨a,lt⟩ x live,Packet.low_val]
    rcases f with i|⟨⟨i,j⟩,e⟩
    · by_cases p : i=a
      · subst i;have l := clear r u g idx x a
        simp only [physical,many] at l
        simp only [packet,groupId,physical,many,l];simp
      · have l : (P).hit i ((P).src a x) = (P).hit i x := by
          change (many r u g idx).hit i (get r u g ((P).src a x)) = _
          rw [clear];simp [physical,many,p]
        simp [packet,l,groupId,Ne.symm p]
    · have l := clear r u g idx x a
      simp only [groupId,reduceCtorEq,ite_false,packet,physical,many] at l ⊢
      simp only [l];rfl
  · let s := (P).slot a b
    have test : s.hit x && decide (r.pack.put (s.dst x)=z.val.1) := by
      by_cases l : s.hit x && decide (r.pack.put (s.dst x)=z.val.1)
      · exact l
      · exact False.elim (h (ite_eq_right l))
    obtain ⟨hit,k⟩ := Bool.and_eq_true _ _ |>.mp test
    have valid : a<u ∧ b<g := by simp [s,physical,many] at hit;exact hit.1
    have move := guardMove r u g idx ⟨a,valid.1⟩ ⟨b,valid.2⟩ x (r.pack.get z.val.2) hit
    change x.val ^^^ (((2^r.pack.bits+r.pack.put (s.dst x)) ^^^ _)*_) = _ at move
    rw [_root_.of_decide_eq_true k] at move
    rw [previous,packet,move,Packet.low_val]
    have l := replace r u g idx x a b hit (r.pack.get z.val.2)
    rcases f with i | ⟨⟨i,j⟩,e⟩
    · simp only [groupId,reduceCtorEq,ite_false,packet,physical,many] at l ⊢
      simp only [l];rfl
    · simp only [groupId,Sum.inr.injEq,Prod.mk.injEq,packet,physical,many] at l ⊢
      simp only [l]
      by_cases p : i=a ∧ j=b
      · obtain ⟨rfl,rfl⟩ := p
        simp
      · have n : ¬(a=i ∧ b=j) := by grind
        simp only [p,n,ite_false];rfl
#print axioms nextWeight
end EntryClock.Wiring

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Patch.Clock.Record
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

variable {g : Nat} (fit : w≤g)
local notation "Adr" => Fin (2^v.bits)
local notation "T" => Fin (Shared.ticks q)

theorem backSwap (e f : v.Call) (x : Adr) :
    v.backOne e (v.backOne f x) = v.backOne f (v.backOne e x) := by
  apply Fin.ext
  simp only [backOne,Packet.low,Nat.xor_mod_two_pow,Nat.mod_mod,Nat.xor_assoc]
  rw [Nat.xor_comm _ ((Event.inside v.half v.fetch e).mask % 2^v.bits)]

theorem deadFirst (t : Nat) (a : v.cells.Ids) (s : Fin 16) (z : Visible)
    (x : Adr) (dead : (v.fetch a).weight x = 0) :
    (v.atVisible q fit i t (.first a) s z x).f = 0 := by
  have zero : (Op.scalar (0:K) : KeySpace.A K w) = 0 := by
    apply Op.point;intros;simp only [Op.scalar_apply,zero_mul,Op.zero_apply]
  rcases z with ⟨_|l,_|b⟩
  · rfl
  · simp only [atVisible,now,calls,Bool.false_eq_true,ite_false,Ghost.merge,Line.stage,
      Piece.direct,Line.quiet,localLine,Event.inside,Contact.beta,dead,zero,mul_zero,add_zero,ite_self]
  · rfl
  · rfl

theorem stillFirst (t : Nat) (a : v.cells.Ids) (s : Fin 16) (z : Visible)
    (x y : Adr) (eq : (v.fetch a).weight x=(v.fetch a).weight y) :
    (v.atVisible q fit i t (.first a) s z x).f =
      (v.atVisible q fit i t (.first a) s z y).f := by
  rcases z with ⟨_|l,_|b⟩
  · rfl
  · simp only [atVisible,now,calls,Bool.false_eq_true,ite_false,Ghost.merge,Line.stage,
      Piece.direct,Line.quiet,localLine,Event.inside,eq];rfl
  · rfl
  · rfl

def packetField (e : v.Call) : Option (Nat ⊕ Nat × Nat) :=
  match e with
  | .first a => some (Wiring.groupId v.forest v.U v.G (Wiring.ordinal v.m) a)
  | _ => none

theorem hitAfter (e f : v.Call) (t k : Nat) (s h : Fin 16) (z y : Visible) (x : Adr) :
    let a := fun e t s z x => (v.atVisible q fit i t e s z x).f
    let ok := (v.packetField e).isSome && decide (v.packetField e=v.packetField f)
    bankAt t (a e t s z x) * bankAt k (a f k h y (v.backOne e x)) =
    if ok then 0 else bankAt t (a e t s z x) * bankAt k (a f k h y x) := by
  have no (X : KeySpace.A K w) (a : X=0) (t : Nat) : bankAt t X=0 := by
    rw [a];apply Op.point; intros; simp only [bankAt,Op.zero_apply]
  dsimp only
  cases e with
  | first a =>
    cases f with
    | first b =>
      by_cases live : (v.fetch a).weight x=0
      · rw [no _ (v.deadFirst q i fit t a s z x live),zero_mul,zero_mul,ite_self]
      have l := Wiring.nextWeight v.forest v.U v.G (Wiring.ordinal v.m) a b x live
      simp only [packetField,Option.isSome_some,Bool.true_and,decide_eq_true_eq,Option.some.injEq]
      split <;>rename_i c
      · rw [ite_eq_left c] at l
        rw [no _ (v.deadFirst q i fit k b h y (v.backOne (.first a) x) l),mul_zero]
      · rw [ite_eq_right c] at l
        rw [v.stillFirst q i fit k b h y (v.backOne (.first a) x) x l]
    | _ => rfl
  | _ => simp only [packetField,Option.isSome_none,Bool.false_and,Bool.false_eq_true,ite_false,
             backOne,Event.inside,constantPacket,Nat.xor_zero,Packet.low_val]

theorem frontSwap : v.realSwap q a (v.frontKey q fit i) := by
  intro t k ne r s e _ f _
  rw [realTick,realTick,Private.comp,Private.comp]
  have b : v.backOne f.weight ∘ v.backOne e.weight = v.backOne e.weight ∘ v.backOne f.weight :=
    funext (v.backSwap f.weight e.weight)
  rw [b]
  apply congrArg (pull _)
  funext x
  have eq : ((v.packetField e.weight).isSome && decide (v.packetField e.weight=v.packetField f.weight)) =
      ((v.packetField f.weight).isSome && decide (v.packetField f.weight=v.packetField e.weight)) := by
    by_cases h : v.packetField e.weight=v.packetField f.weight
    · rw [h]
    · simp [h,Ne.symm h]
  unfold frontKey
  rw [hitAfter,hitAfter,eq]
  split
  · rfl
  · exact bankSwap (fun h => ne (Fin.ext h)) (v.frontKey q fit i t r e x).lf
      (v.frontKey q fit i k s f x).lf
#print axioms frontSwap
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat} (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w) (i : Nat)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "S" => v.shortId q a cut
local notation "P" => v.privateLinks q a cut d z.home live
local notation "L" => locus q d z

variable {g : Nat} (fit : w≤g)
local notation "M" => v.frontKey q fit z.home
local notation "Run" => v.privateRun q a cut d z.home (M)
local notation "Src" => v.blind q (w:=w) (tailPart z.plain 0)
local notation "Dst" => v.blind q (w:=w) (frontPart z.bits q.B)

theorem forwardActual (j : Nat) :
    (∀ t, t<j → (Run) j (count q+t)=0) ∧
    (Dst) * (normalize (Op.scalar v.half) (count q+1) ((Run) j (count q+j)) * (Src)) =
      Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        Graph.Signed.b .forward (z.finish d) * Contact.spectator
          (v.moveRank q (product (rows z.plain z.bits) q.B) *
           v.moveKeys q (v.privateScore q (v.activeKey q z (M)) (Shared.ticks q) p))) := by
  have h := v.privateLead q a cut d z.home (M) (v.frontSwap q a z.home fit) j
  exact ⟨h.1,by rw [h.2,v.privateFan]⟩
#print axioms forwardActual
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring Shared
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat) (src dst : Nat → Fin 16) (z : Deck q)

theorem launchRank (j k : Nat) :
    v.backColumn q dst fit d i k z *
      v.nativeLaunch q a cut d (bookOf q i z src) (v.frontKey q fit i) j =
    Private.finish q i (shortRank q src) (shortRank q dst)
      (v.backBill q dst fit i z * Threshold.sum (v.route q a (Shared.ticks q))
        (v.privateScore q (v.frontTape q fit (bookOf q i z src)) (Shared.ticks q))) := by
  rw [v.launched q a cut d _ _ (v.frontSwap q a i fit)]
  exact v.closeRank q dst src fit d z k _
#print axioms launchRank
end EntryClock.Instance

namespace EntryClock.Shared
open Lean.Grind PhaseClock KeySpace.Contact Graph Lean.Grind.Semiring
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
def fromRank (r : Ranks q) : Deck q where
  data := (List.finRange q.B).map (fun j => (r j).val)
  size := by simp
  room := by
    intro x h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact (r j).isLt

theorem fromChosen (d : Deck q) : fromRank q d.chosen = d := by
  cases d with
  | mk data size room =>
    apply Deck.mk.injEq .. |>.mpr
    apply List.ext_getElem
    · simp [size]
    · intro j hj hk
      simp [Deck.chosen]

theorem isRank (d : Deck q) (r : Ranks q) :
    (∀ i : Fin q.B, i.val<q.B → r i=d.chosen i) ↔ d = fromRank q r := by
  constructor
  · intro h
    rw [show r = d.chosen from funext (fun i => h i i.isLt),fromChosen]
  · rintro rfl i _
    simp [Deck.chosen,fromRank]

theorem onceDeck {A : Type} [Ring A] (r : Deck q) (f : A) :
    Threshold.sum (candidates q) (fun x => if x.data=r.data then f else 0) = f := by
  have go (l : List (Deck q)) (nd : l.Nodup) :
      Threshold.sum l (fun x => if x.data=r.data then f else 0) =
        if r.data ∈ l.map Deck.data then f else 0 := by
    induction l with
    | nil => simp [Threshold.sum]
    | cons y ys ih =>
      obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
      rw [Threshold.sum,ih nd,List.map_cons]
      by_cases eq : y.data=r.data
      · have no : r.data ∉ ys.map Deck.data := by
          intro e
          obtain ⟨z,hz,p⟩ := List.mem_map.mp e
          have x : y=z := by cases y;cases z;simp_all
          exact h (x ▸ hz)
        simp [eq,no,add_zero]
      · simp [eq,Ne.symm eq,AddCommMonoid.zero_add]
  rw [go _ (candidateOnce q),ite_eq_left (List.mem_map.mpr ⟨r,allCandidates q r,rfl⟩)]

theorem partition : Threshold.sum (candidates q) (fun z => (frontPart z.chosen q.B : Endo K q w)) = 1 := by
  apply Op.point
  rintro f ⟨r,y⟩
  rw [Private.sumApp, Op.one_apply,←onceDeck q (fromRank q r) (f (r,y))]
  apply Ghost.sameSum
  intro d _
  simp only [frontPart,shutter]
  split <;>split
  · rfl
  · next h e => exact False.elim (e (congrArg Deck.data ((isRank q d r).mp h)))
  · next h e => exact False.elim (h ((isRank q d r).mpr (by cases d; generalize fromRank q r = t at *;cases t;simp_all)))
  · rfl
#print axioms partition
end EntryClock.Shared
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring Shared
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i j : Nat) (src : Nat → Fin 16)

theorem allLaunch :
    Threshold.sum (candidates q) (fun z => v.nativeLaunch q a cut d (bookOf q i z src)
      (v.frontKey q fit i) j) =
    v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (count q+1)
      (v.privateRun q a cut d i (v.frontKey q fit i) j (count q+j)) *
      v.blind q (w:=w) (tailPart (shortRank q src) 0)) := by
  have ad (xs : List (Deck q)) :
      Threshold.sum xs (fun z => v.blind q (w:=w) (frontPart z.chosen q.B)) =
      v.blind q (Threshold.sum xs (fun z => (frontPart z.chosen q.B : Endo K q w))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [Threshold.sum,Threshold.sum,ih];rfl
  have eq (z : Deck q) : (bookOf q (K:=K) (w:=w) i z src).plain=shortRank q src := rfl
  simp only [nativeLaunch,eq]
  simp only [Book.bits,bookOf]
  rw [←v.shuffleSum,Threshold.right,ad,Shared.partition,show v.blind q (w:=w) 1=1 from rfl,one_mul]
#print axioms allLaunch
end EntryClock.Instance
namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace Chirp
open Graph.Signed.Stationary
variable {K X : Type} [CommRing K] {w k N : Nat} {a : Codec X}

abbrev Ticket (K X : Type) (w : Nat) := K × (X × Keys w) × Nat

def ticket (g : Nat) (x : X × Keys w) (e : Arc K X) : Ticket K X w :=
  let q := fun i j => place g (e.base x.1) w (halfOpen x.2 i j)
  (e.coeff x.1,(e.src x.1,x.2),match e.slot with
    | .idle => 0
    | .middle => q 0 1
    | .ordinary i j => q i j
    | .marked j => q 0 j)

variable (v : BlockList a K k w N) (z : Twin.Source a w)

def address (y : Control) := z.chart.read (Route.rank v.base v.mask y)
def imprint (y : Control) (p : Line K) : Ticket K X w :=
  (p.c y,address v z (p.src y),p.mask y)

def value (F : Twin.Signal X K w) (h d : Nat) (t : Ticket K X w) :=
  t.1 * F h t.2.1.1 (t.2.1.2,d ^^^ t.2.2)

theorem decodeRaw (F : Twin.Signal X K w) (h d g : Nat) (x : X × Keys w) (es : List (Arc K X)) :
    total (value F h d) (es.map (ticket g x)) =
      lift (total (Arc.raw g w) es) F h x.1 (x.2,d) := by
  induction es with
  | nil => simp only [List.map_nil,total,lift,Op.zero_apply]
  | cons e es ih =>
    rw [List.map_cons,total,ih,total]
    cases hs : e.slot <;>
      simp only [value,ticket,hs,lift,Op.add_apply,Arc.raw,along,Arc.job,Job.raw,
        Op.scalar_apply,shifted,row,id_eq,flat,Nat.xor_zero]

theorem decodeLine (F : Twin.Signal X K w) (h d : Nat) (y : Control) (t : Table K) :
    total (value F h d) (t.map (imprint v z y)) =
    (run t).app (readAt z v.base v.mask F h) (bundle y d) := by
  induction t with
  | nil => simp only [List.map_nil,total,run,Op.zero_apply]
  | cons p t ih => rw [List.map_cons,total,ih,cons];rfl

noncomputable def active (t : Ticket K X w) : Bool := by
  classical
  exact decide (t.1 ≠ 0)

theorem cleaned (F : Twin.Signal X K w) (h d : Nat) (ts : List (Ticket K X w)) :
    total (value F h d) (ts.filter active) = total (value F h d) ts := by
  classical
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons,total]
    by_cases hc : t.1=0
    · simp [active,hc,ih,value,zero_mul];grind
    · simp only [active,hc,ne_eq,not_false_eq_true,decide_true,ite_true,total] at *
      rw [ih]

#print axioms decodeRaw
#print axioms decodeLine
#print axioms cleaned
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {K X : Type} [CommRing K] {w k N : Nat} {a : Codec X}

theorem keepMultiplicity (F : Twin.Signal X K w) (h d : Nat) (ts us : List (Ticket K X w))
    (ok : (ts.filter active).Perm (us.filter active)) :
    total (value F h d) ts = total (value F h d) us := by
  rw [← cleaned,← cleaned F h d us]
  generalize ts.filter active = x at *
  generalize us.filter active = y at *
  induction ok with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; grind
  | trans _ _ h k => exact h.trans k

variable (v : BlockList a K k w N) (z : Twin.Source a w) (g : Nat)
def Occurs (es : List (Arc K X)) : Prop :=
  ∀ y, v.base.ok y → v.mask y = true →
    ((v.table.map (imprint v z y)).filter active).Perm
      ((es.map (ticket g (address v z y))).filter active)

theorem coversBy {es : List (Arc K X)} (m : Occurs v z g es) :
    v.Covers z (total (Arc.raw g w) es) := by
  intro F y hy ht h d _
  rw [← decodeLine]
  exact (keepMultiplicity F h d _ _ (m y hy ht)).trans (decodeRaw F h d g (address v z y) es)

def select (es : List (Arc K X)) (s : Slot) := es.filter fun e => decide (e.slot=s)
def bareList (es : List (Arc K X)) := select es .idle ++ select es .middle

theorem bareTotal (es : List (Arc K X)) (c : K) (w : Nat) :
    singles c g w es = total (Arc.raw g w) (bareList es) := by
  have iden : spreadAt (1 : KeySpace.A K w) = (1 : Op K (X × Place w)) := by
    apply Op.point; intros; rfl
  simp only [singles,assembled,Slot.batch,Slot.leave,Slot.enter,Slot.prep,Slot.finish,
    iden,one_mul,mul_one,bareList,select,total_append]

#print axioms coversBy
#print axioms bareTotal
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
open Graph.Signed.Stationary
variable {K X : Type} [CommRing K] {w k N : Nat} {a : Codec X}
  (v : BlockList a K k w N) (z : Twin.Source a w) (g : Nat)

def ord (t : X × Keys w) : Control :=
  let ok : 0 < Route.size v.base v.mask := v.volume.symm ▸ (Twin.size a w ▸ (Twin.space a w).pos)
  (retain v.base v.mask ok).read (z.chart.rank t).val

theorem readOrd (t : X × Keys w) (ht : z.chart.ok t) :
    address v z (ord v z t) = t := by
  let j := (z.chart.rank t).val
  have hj : j<Route.size v.base v.mask := Nat.lt_of_lt_of_eq (z.chart.rank t).isLt
    (z.size.trans v.volume.symm)
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have m := (retain v.base v.mask pos).rank_read j hj
  obtain ⟨hs,hm⟩ := (retain v.base v.mask pos).valid j hj
  change Route.rank v.base v.mask (ord v z t) % Route.size v.base v.mask = j at m
  rw [Nat.mod_eq_of_lt (Route.below v.base (y:=ord v z t) hs hm)] at m
  rw [address,m]
  exact z.chart.read_rank t ht

def stamp (e : Arc K X) : Line K :=
  let t := fun y => ticket g (address v z y) e
  ⟨fun y => ord v z (t y).2.1,fun y => (t y).1,fun y => (t y).2.2⟩

def Closed (a : Codec X) (e : Arc K X) :=
  ∀ x, a.ok x → e.coeff x ≠ 0 → a.ok (e.src x)

theorem stamping (y : Control) (hy : v.base.ok y) (hm : v.mask y = true)
    (es : List (Arc K X)) (he : ∀ e ∈ es, Closed a e) :
    (((es.map (stamp v z g)).map (imprint v z y)).filter active) =
    ((es.map (ticket g (address v z y))).filter active) := by
  have hj := Route.below v.base hy hm
  have valid := (z.fits _).mp (z.chart.valid _ (Nat.lt_of_lt_of_eq hj (v.volume.trans z.size.symm)))
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.filter_cons,List.filter_cons,
      ih (fun f hf => he f (List.mem_cons_of_mem _ hf))]
    by_cases hc : e.coeff (address v z y).1=0
    · simp [imprint,stamp,ticket,active,hc]
    have ok : z.chart.ok (e.src (address v z y).1,(address v z y).2) :=
      (z.fits _).mpr ⟨he e List.mem_cons_self _ valid.1 hc,valid.2⟩
    simp only [imprint,stamp,ticket,readOrd v z _ ok]; rfl

theorem matched {es : List (Arc K X)} (he : ∀ e ∈ es, Closed a e)
    (eq : v.table.Perm (es.map (stamp v z g))) : Occurs v z g es := by
  intro y hy hm
  exact (eq.map _).filter active |>.trans (List.Perm.of_eq (stamping v z g y hy hm es he))

#print axioms readOrd
#print axioms matched
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid KeySpace
variable {Y X : Type} {b : Codec Y} {a : Codec X} {n : Nat}

structure Focus (b : Codec Y) (a : Codec X) where
  view : Y → X
  set : Y → X → Y
  see : ∀ y, b.ok y → a.ok (view y)
  put : ∀ y, b.ok y → ∀ x, a.ok x → b.ok (set y x)
  read : ∀ y, b.ok y → ∀ x, a.ok x → view (set y x) = x
  same : ∀ y, b.ok y → set y (view y) = y
  last : ∀ y, b.ok y → ∀ x, a.ok x → ∀ z, a.ok z → set (set y x) z = set y z

namespace Focus
variable (f : Focus b a) (p : Pivot a n)

def up : Pivot b n where
  move i y := f.set y (p.move i (f.view y))
  read y := p.read (f.view y)
  keep i hi y hy := f.put y hy _ (p.keep i hi _ (f.see y hy))
  bit i hi y hy := by
    rw [f.read y hy _ (p.keep i hi _ (f.see y hy)),p.bit i hi _ (f.see y hy)]
  bounded y hy := p.bounded _ (f.see y hy)
  twice i hi y hy := by
    have s := f.see y hy
    have t := p.keep i hi _ s
    rw [f.read y hy _ t,p.twice i hi _ s,f.last y hy _ t _ s,f.same y hy]
  comm i hi j hj y hy := by
    have s := f.see y hy
    have t := p.keep i hi _ s
    have u := p.keep j hj _ s
    rw [f.read y hy _ t,f.read y hy _ u,f.last y hy _ t _ (p.keep j hj _ t),
      f.last y hy _ u _ (p.keep i hi _ u),p.comm i hi j hj _ s]

def residual : Focus (f.up p).rest p.rest where
  view := f.view
  set := f.set
  see y hy := ⟨f.see y hy.1,hy.2⟩
  put y hy x hx := ⟨f.put y hy.1 _ hx.1,by
    change p.quiet (f.view (f.set y x)) = true
    rw [f.read y hy.1 x hx.1];exact hx.2⟩
  read y hy x hx := f.read y hy.1 _ hx.1
  same y hy := f.same y hy.1
  last y hy x hx z hz := f.last y hy.1 x hx.1 z hz.1

def spare (q : Pivot p.rest n) := (f.residual p).up q
#print axioms up
#print axioms spare
end Focus
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid KeySpace
variable {K X : Type} [CommRing K] {w k N : Nat} {a : Codec X}
  (v : BlockList a K k w N) (z : Twin.Source a w)

theorem volumePos : 0<Route.size v.base v.mask :=
  Nat.lt_of_lt_of_eq (Twin.space a w).pos ((Twin.size a w).trans v.volume.symm)
def liveBank := retain v.base v.mask (volumePos v)

theorem validAddr {y : Control} (hy : (liveBank v).ok y) :
    (Twin.space a w).ok (address v z y) :=
  (z.fits _).mp (z.chart.valid _ (Nat.lt_of_lt_of_eq (Route.below v.base hy.1 hy.2)
    (v.volume.trans z.size.symm)))

theorem ordLive (t : X × Keys w) : (liveBank v).ok (ord v z t) :=
  (liveBank v).valid _ (Nat.lt_of_lt_of_eq (z.chart.rank t).isLt
    (z.size.trans v.volume.symm))

theorem ordAddr {y : Control} (hy : (liveBank v).ok y) :
    ord v z (address v z y) = y := by
  have e := Route.below v.base hy.1 hy.2
  rw [ord,address,z.chart.rank_read _ (Nat.lt_of_lt_of_eq e (v.volume.trans z.size.symm))]
  exact Route.back v.base hy.1 hy.2 _

def focus : Focus (liveBank v) a where
  view y := (address v z y).1
  set y x := ord v z (x,(address v z y).2)
  see _ h := (validAddr v z h).1
  put _ _ _ _ := ordLive v z _
  read y hy x hx := by
    rw [readOrd v z (x,(address v z y).2) ((z.fits _).mpr ⟨hx,(validAddr v z hy).2⟩)]
  same _ h := ordAddr v z h
  last y hy x hx _ _ := by
    rw [readOrd v z (x,(address v z y).2) ((z.fits _).mpr ⟨hx,(validAddr v z hy).2⟩)]

theorem moved {n i : Nat} (p : Pivot a n) (hi : i<n) {y : Control}
    (hy : (liveBank v).ok y) :
    address v z (((focus v z).up p).move i y) =
      (p.move i (address v z y).1,(address v z y).2) :=
  readOrd v z _ ((z.fits _).mpr ⟨p.keep i hi _ (validAddr v z hy).1,(validAddr v z hy).2⟩)
#print axioms focus
#print axioms moved
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid KeySpace
variable {K X : Type} [CommRing K] {w g N : Nat} {a : Codec X}

structure Cluster (a : Codec X) (K : Type) [CommRing K] (g w N : Nat) where
  n : Nat
  cap : n ≤ N
  e : Nat → Arc K X
  p : Pivot a n
  q : Pivot p.rest n
  move : ∀ i, i<n → ∀ x, a.ok x → (e i).coeff x ≠ 0 → p.move i x = (e i).src x
  room : ∀ i, i<n → ∀ x, a.ok x → (e i).base x+w ≤ g
  fixed : ∀ i, i<n → ∀ x, a.ok x → ∀ j, j<n → (e j).base (p.move i x) = (e j).base x
  other : ∀ i, i<n → ∀ x, a.ok x → ∀ j, j<n → j≠i →
    (e j).coeff x = (e j).coeff (p.move i x)

namespace Cluster
variable (u : Cluster a K g w N) (v : BlockList a K (2*g) w N) (z : Twin.Source a w)
def δ (i : Nat) (y : Control) := (ticket g (address v z y) (u.e i)).2.2

theorem safe (i : Nat) (hi : i<u.n) (y : Control) (hy : (liveBank v).ok y) :
    u.δ v z i y < 2^(2*g) := by
  have fit := u.room i hi _ (validAddr v z hy).1
  unfold δ ticket
  cases (u.e i).slot
  · exact Nat.pow_pos (by decide)
  all_goals exact AuxProof.placed fit (Contact.size ..)

theorem stable (i : Nat) (hi : i<u.n) (y : Control) (hy : (liveBank v).ok y)
    (j : Nat) (hj : j<u.n) :
    u.δ v z j (((focus v z).up u.p).move i y) = u.δ v z j y := by
  simp only [δ,moved _ _ u.p hi hy,ticket,u.fixed i hi _ (validAddr v z hy).1 j hj]

def build : Block K (2*g) N v.base v.mask where
  n := u.n
  fits := u.cap
  lines i := stamp v z g (u.e i)
  pos := volumePos v
  column := Pivot.build ((focus v z).up u.p) ((focus v z).spare u.p u.q)
    (u.δ v z) (u.safe v z) (u.stable v z) (by
      intro i hi y hy
      have ok := (validAddr v z hy).1
      constructor
      · intro j hj jne
        simp only [stamp,ticket,moved _ _ u.p hi hy,u.other i hi _ ok j hj jne]
      intro hc
      change (u.e i).coeff (address v z y).1 ≠ 0 at hc
      refine ⟨?_,rfl⟩
      change ord v z (u.p.move i (address v z y).1, (address v z y).2) =
        ord v z ((u.e i).src (address v z y).1,(address v z y).2)
      rw [u.move i hi _ ok hc])

#print axioms build
end Cluster
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Graph Graph.Paths Lean.Grind Graph.Signed Graph.Signed.Stationary KeySpace
variable {K X : Type} [CommRing K] {w g k N : Nat} {a : Codec X}

def dummy (i : Nat) : Control := (fun _ _ => false,fun _ => false,fun _ => i)

def serial (M : Nat) (pos : 0<M) : Codec Control where
  size := M
  pos := pos
  ok y := y.2.2 0 < M ∧ dummy (y.2.2 0) = y
  read i := dummy i
  rank y := ⟨y.2.2 0 % M,Nat.mod_lt _ pos⟩
  valid _ hi := ⟨hi,rfl⟩
  read_rank _ hy := (congrArg dummy (Nat.mod_eq_of_lt hy.1)).trans hy.2
  rank_read _ hi := Nat.mod_eq_of_lt hi

def empty (a : Codec X) (K : Type) [CommRing K] (k w N : Nat) : BlockList a K k w N where
  base := serial (Twin.volume a w) (Nat.lt_of_lt_of_eq (Twin.space a w).pos (Twin.size a w))
  mask := fun _ => true
  volume := by unfold Route.size indices;rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange];rfl
  blocks := []

namespace Cluster
def issues (u : Cluster a K g w N) := (List.range u.n).map u.e

theorem closed (u : Cluster a K g w N) {e : Arc K X} (h : e ∈ u.issues) : Closed a e := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  intro x hx hc
  rw [← u.move i (List.mem_range.mp hi) _ hx hc]
  exact u.p.keep i (List.mem_range.mp hi) _ hx

variable (z : Twin.Source a w) (cs : List (Cluster a K g w N))
def gatherJobs :=
  let t := empty a K (2*g) w N
  {t with blocks := cs.map fun (u : Cluster a K g w N) => u.build t z}

theorem counted : (gatherJobs z cs).blocks.length = cs.length := List.length_map _

theorem grouped : (gatherJobs z cs).table =
    (cs.flatMap issues).map (stamp (gatherJobs z cs) z g) := by
  change (gatherJobs z cs).table =
    (cs.flatMap issues).map (stamp (empty a K (2*g) w N) z g)
  simp only [BlockList.table,gatherJobs,List.flatMap_map,List.map_flatMap,issues,List.map_map]
  rfl

theorem supplied {es : List (Arc K X)} (h : (cs.flatMap issues).Perm es) :
    (gatherJobs z cs).Covers z (total (Arc.raw g w) es) := by
  apply coversBy _ _ _ (matched _ _ _ _ _)
  · intro e he
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp (h.mem_iff.mpr he)
    exact u.closed hu
  · rw [grouped];exact h.map _

#print axioms supplied
end Cluster
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Graph Graph.Paths Lean.Grind Graph.Signed Graph.Signed.Stationary KeySpace
open OccupiedCube OccupiedCube.Substitute Cluster
variable {K X : Type} [CommRing K] {w g N : Nat} {a : Codec X}

structure Plan (a : Codec X) (K : Type) [CommRing K] (g w N : Nat)
    (es : List (Arc K X)) (back : Bool) where
  parts : Slot → List (Cluster a K g w N)
  raw : List (Cluster a K g w N)
  ok : ∀ j ∈ use back, ((parts j).flatMap issues).Perm (select es j)
  rest : (raw.flatMap issues).Perm (bareList es)

namespace Plan
variable {es : List (Arc K X)} {back : Bool} (u : Plan a K g w N es back)
  (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w) (s : Scalars K)
def family (j : Slot) := gatherJobs ((read j).slot.internal a w) (u.parts j)
def stage := produce p z s u.family (gatherJobs z u.raw) back
def count := u.raw.length + ((use back).map fun j => (u.parts j).length).sum

theorem correct (live : ∀ e ∈ es, on back e.slot = true)
    (all : ∀ e ∈ es, e.slot ∈ Slot.catalogue)
    {x : Port.Bank K} {F : Twin.Signal X K w} (input : Twin.Slot.Matches z (2*g) x F) :
    Twin.Slot.Matches z (2*g) ((u.stage p z s).eval s.c x)
      (lift (total (Arc.done s.c g w) es) F) := by
  apply evaluation _ _ _ _ _ _ _ live all _ _ input
  · exact fun j hj => supplied _ _ (u.ok j hj)
  · rw [bareTotal]
    exact supplied _ _ u.rest

theorem costs (H : Nat) (rate : Nat → Nat) :
    (u.stage p z s).fee ≤ effort N (use back).length u.count * Twin.volume a w ∧
    (u.stage p z s).cost H rate = (if back then 32 else 272) * (H*Twin.volume a w*rate w) := by
  have t := paid p z s u.family (gatherJobs z u.raw) back H rate
  simpa only [stage,count,population,family,counted] using t
#print axioms correct
#print axioms costs
end Plan
end EntryClock.Contact.Phase

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem validSelect (h : validDeck i ys d) (full : ys.length=pitch q*q.B) :
    permit ys d.masks.flatten :=
  (selected_blocks full h.1 (legalEnough h.2.1)).1

theorem validShift (h : validDeck i ys d) (full : ys.length=pitch q*q.B)
    (len : zs.length=ys.length)
    (same : ∀ t, ∀ ht : t<ys.length, ∀ kt : t<zs.length, ys[t].2 = zs[t].2 ∧
      (d.masks.flatten[t]?=some true → ys[t].1=zs[t].1)) :
    validDeck i zs d := by
  have transport {b : Nat} (x y : Record.Tape b) (m : Threshold.Mask) (eq : y.length=x.length)
      (e : ∀ t, ∀ ht : t<x.length, ∀ kt : t<y.length, x[t].2=y[t].2 ∧
        (m[t]?=some true → x[t].1=y[t].1)) (p : permit x m) :
      permit y m ∧ select x m=select y m := by
    induction x generalizing y m with
    | nil =>
      obtain rfl := List.eq_nil_of_length_eq_zero eq
      exact ⟨p,rfl⟩
    | cons u us ih =>
      cases y with
      | nil => contradiction
      | cons v vs =>
        cases m with
        | nil => contradiction
        | cons c cs =>
          have ef := e 0 (Nat.succ_pos _) (Nat.succ_pos _)
          have g := ih vs cs (Nat.succ.inj eq)
            (fun t hx hy => e (t+1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
          rcases u with ⟨_|u,f⟩ <;> rcases v with ⟨_|v,b⟩ <;> cases c <;>
            simp [permit,Record.ticks,Threshold.compatible,select] at p ef g ⊢ <;>grind
  obtain ⟨p,e⟩ := transport ys zs d.masks.flatten len same (validSelect h full)
  refine ⟨Ghost.matchBy h.1 len p,h.2.1,?_⟩
  rw [←e];exact h.2.2
#print axioms validShift
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem atMarked {b : Nat} {x : Record.Tape b} {m : Threshold.Mask}
    (p : permit x m) {t : Nat} (ht : t<x.length) (sel : m[t]?=some true) :
    ∃ u, x[t].1=some u ∧ ((select x m).map view)[t]?=some (some u.val,none) := by
  induction x generalizing m t with
  | nil => contradiction
  | cons y ys ih =>
    cases m with
    | nil => contradiction
    | cons a m =>
      cases t with
      | zero =>
        obtain rfl := Option.some.inj sel
        rcases y with ⟨_|u,s⟩
        · contradiction
        · exact ⟨u,rfl,rfl⟩
      | succ t =>
        have l : permit ys m := by
          rcases y with ⟨_|u,s⟩ <;> cases a <;> first | exact p | contradiction
        exact ih l (Nat.lt_of_succ_lt_succ ht) sel

def Deck.inspect (d : Deck q) (t : Fin (Shared.ticks q)) : Visible :=
  ((expose q.b (kept q.b (d.chosen ⟨t.val/pitch q,q.blockFits t.isLt⟩).val))[t.val%pitch q]?).getD
    (none,none)

theorem marked (h : validDeck i ys d) (full : ys.length=pitch q*q.B)
    (t : Fin (Shared.ticks q)) (ht : t.val<ys.length) (m : d.masks.flatten[t.val]? = some true) :
    ∃ u, ys[t.val].1=some u ∧ d.inspect t=(some u.val,none) := by
  have h0 := validSelect h full
  obtain ⟨u,l,g⟩ := atMarked h0 ht m
  have e := ((replayTest ..).mp h.2.2).2
  have a := splitVisible _ ((selection h0).1.trans full) _ _ (q.blockFits t.isLt)
    (Nat.mod_lt t.val (show 0<pitch q by unfold pitch;have := q.pos;omega))
  have lx : t.val/pitch q < d.data.length := by rw [d.size];exact q.blockFits t.isLt
  rw [←e,List.getElem?_map,List.getElem?_eq_getElem lx,Option.map_some,Option.bind_some,
    show 64*q.b*(t.val/pitch q)+t.val%pitch q=t.val from Nat.div_add_mod ..,g] at a
  refine ⟨u,l,?_⟩
  change Option.getD _ _=_
  exact congrArg (fun o => o.getD (none,none)) a
#print axioms marked
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def message (d : Deck q) (t : Nat) :=
  if lt : t<Shared.ticks q then (d.inspect ⟨t,lt⟩).1.map (Packet.low (4*q.b)) else none
def witness (d : Deck q) (dst : Nat → Fin 16) : Record.Tape q.b :=
  (List.range (pitch q*q.B)).map fun t => (message d t,dst t)
theorem outAt (d : Deck q) (dst : Nat → Fin 16) (t : Nat)
    (h : t<(witness d dst).length) :
    (witness d dst)[t]=(message d t,dst t) := by simp [witness]
theorem verifyWitness (h : validDeck i ys d)
    (full : ys.length=pitch q*q.B)
    (dst : Nat → Fin 16)
    (ok : ∀ t, ∀ ht : t<ys.length, ys[t].2=dst t ∧
      (Shared.ticks q≤t → ys[t].1=none)) :
    validDeck i (witness d dst) d := by
  apply validShift h full (by simp [witness,full])
  intro t ht kt
  rw [outAt]
  refine ⟨(ok t ht).1,?_⟩
  intro m
  by_cases lt : t<Shared.ticks q
  · obtain ⟨u,f,g⟩ := marked h full ⟨t,lt⟩ ht m
    rw [message,dite_eq_left lt,g,Option.map_some,f]
    exact congrArg some (Fin.ext (Nat.mod_eq_of_lt u.isLt).symm)
  · rw [message,dite_eq_right lt]
    exact (ok t ht).2 (by omega)
#print axioms verifyWitness
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def strictDeck (i : Nat) (ys : Record.Tape q.b) (d : Deck q) : Bool :=
  verify i ys d && decide (d.data.map (kept q.b) =
    (blocks q.B (select ys d.masks.flatten)).map retain)
def guardWord (i : Nat) (dst : Nat → Fin 16) (d : Deck q) :=
  strictDeck i (witness d dst) d

theorem strictDeck_iff :
    strictDeck i ys d=true ↔ validDeck i ys d := by
  simp only [strictDeck,verify,validDeck,matchesMany,physical,padded,List.map_nil,List.append_nil,
    Bool.and_eq_true,decide_eq_true_eq,replayTest]
  grind

theorem safe {dst : Nat → Fin 16} (h : guardWord i dst d=true) (t : Fin (Shared.ticks q))
    (ht : t.val<pitch q*q.B)
    (m : d.masks.flatten[t.val]? = some true) :
    ∃ u, message d t.val=some u ∧ d.inspect t=(some u.val,none) := by
  have e : (witness d dst).length=pitch q*q.B := by simp [witness]
  obtain ⟨u,c,g⟩ := marked (strictDeck_iff.mp h) e t (by omega) m
  rw [outAt] at c
  exact ⟨u,c,g⟩
#print axioms safe
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

def labelOf (e : v.Call) :=
  if calls e then some (Packet.low (4*q.b) (requestId e)) else none

theorem recordAt (es : List v.Call) (s t : Nat) (ht : t<(v.spool q (fun _ => true) dst s es).length) :
    (v.spool q (fun _ => true) dst s es)[t].1 =
      v.labelOf q (v.eventAt es t) := by
  induction es generalizing s t with
  | nil => contradiction
  | cons e es ih =>
    cases t with
    | zero => simp [eventAt,spool,labelOf]
    | succ t => exact ih (s+1) t (Nat.lt_of_succ_lt_succ ht)

theorem markedZero (t : Fin (Shared.ticks q)) (e : v.Incidence)
    (k : Fin (2^(4*q.b))) (m : z.inspect t=(some k.val,none))
    (bad : v.labelOf q e.weight≠some k) :
    Private.pull (v.backOne e.weight) (fun x => bankAt t ((F) t e x).f) = 0 := by
  have no : (calls e.weight && decide (k.val=(Packet.low (4*q.b) (requestId e.weight)).val))=false := by
    unfold labelOf at bad
    split at bad
    · next h =>
      have ne : k.val≠(Packet.low (4*q.b) (requestId e.weight)).val :=
        fun eq => bad (congrArg some (Fin.ext eq.symm))
      simp [ne]
    · next h => simp [h]
  have obs : readData q t ((B).vertex (Shared.tick q t)).2 = (some k.val,none) := by
    rw [Book.beforeTick]
    exact m
  apply Op.point
  intro f y
  simp only [Private.pull,frontTape,obs,frontKey,atVisible,no,Bool.false_eq_true,ite_false,
    Piece.direct,bankAt,Op.zero_apply]
#print axioms markedZero
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

theorem mustAgree (n : Nat) (p : v.Journey) (hp : p ∈ v.route q a n)
    (hn : n≤Shared.ticks q) (alive : v.privateScore q (F) n p ≠ 0)
    (t : Fin (Shared.ticks q)) (ht : t.val<n) (k : Fin (2^(4*q.b))) (m : z.inspect t=(some k.val,none)) :
    v.labelOf q (v.eventAt (v.word p) t.val) = some k := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,h0,r⟩ := List.mem_flatMap.mp hp
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have l := (v.tracked q a n p h0).1
      have g : n < Shared.ticks q := hn
      rw [privateScore,dite_eq_left g] at alive
      rw [word,eventAt]
      by_cases eq : t.val=n
      · rw [List.getElem?_append_right (by omega),show t.val-(v.word p).length=0 by omega]
        apply Classical.byContradiction
        intro bad
        have em : z.inspect ⟨n,g⟩=(some k.val,none) := by rw [← show t=⟨n,g⟩ from Fin.ext eq];exact m
        have x := v.markedZero q src fit (i:=i) z ⟨n,g⟩ e k em bad
        exact alive (by rw [x,zero_mul])
      · rw [List.getElem?_append_left (by omega)]
        exact ih p h0 (Nat.le_of_lt g) (fun x => alive (by rw [x,mul_zero])) (by omega)
    · contradiction
#print axioms mustAgree
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

include h in
theorem paddingAt (t : Nat) (ht : t<(T).length) :
    (T)[t].2=dst t ∧ (Shared.ticks q≤t → (T)[t].1=none) := by
  have e := v.realDest q (fun _ => true) dst t 0 (v.longWord q p) ht
  rw [Nat.zero_add] at e
  refine ⟨e,?_⟩
  intro lo
  have k := v.recordAt q dst (v.longWord q p) 0 t ht
  have l : (v.word p).length = Shared.ticks q := (v.tracked q a _ _ h).1
  have j : t < (v.longWord q p).length := by
    rw [record,len] at ht
    exact ht
  rw [longWord,List.length_append,List.length_replicate] at j
  conv at k => rhs;rw [eventAt,longWord,List.getElem?_append_right (by omega),List.getElem?_replicate]
  rw [ite_eq_left (by omega)] at k
  exact k

include h hi size space in
theorem compatibleRank (alive : v.privateScore q (F) (Shared.ticks q) p ≠ 0) :
    verify i (T) z=true ↔ guardWord i dst z=true := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have g : (T).length=pitch q*q.B := hist.full
  rw [verify_iff hist,guardWord,strictDeck_iff]
  refine ⟨fun s => verifyWitness s g dst (v.paddingAt q a dst p h),?_⟩
  intro good
  have len : (witness z dst).length=pitch q*q.B := by simp [witness]
  apply validShift good len (g.trans len.symm)
  intro t ht kt
  rw [outAt]
  refine ⟨(v.paddingAt q a dst p h t kt).1.symm,?_⟩
  intro m
  by_cases lt : t<Shared.ticks q
  · obtain ⟨k,x,r⟩ := Shared.safe (strictDeck_iff.mpr good) ⟨t,lt⟩ (show t<pitch q*q.B by omega) m
    have y := v.mustAgree q a src fit z _ p h (Nat.le_refl _) alive ⟨t,lt⟩ lt k r
    have eq := v.recordAt q dst (v.longWord q p) 0 t kt
    have l : t<(v.word p).length := by rw [(v.tracked q a _ _ h).1];exact lt
    conv at eq => rhs;rw [eventAt,longWord,List.getElem?_append_left l]
    exact x.trans (eq.trans y).symm
  · rw [message,dite_eq_right lt]
    exact (v.paddingAt q a dst p h t kt).2 (by omega) |>.symm
#print axioms compatibleRank
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

theorem detach {X A : Type} [Ring A] (l : List X) (test : X → Bool) (flag : Bool) (f : X → A)
    (h : ∀ x ∈ l, f x≠0 → (test x=true ↔ flag=true)) :
    Threshold.sum (l.filter test) f = if flag then Threshold.sum l f else 0 := by
  induction l with
  | nil => simp [Threshold.sum]
  | cons x l ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have r := h x (List.mem_cons_self ..)
    rw [List.filter_cons,Threshold.sum]
    cases a : test x <;>cases b : flag <;>simp only [a,b,Bool.false_eq_true,ite_true,
      ite_false,Threshold.sum,t] at * <;>grind

include hi size space in
theorem deployBill (a : Nat) :
    Threshold.sum (v.columnRoute q a dst i z) (v.privateScore q (F) (Shared.ticks q)) =
      if guardWord i dst z then Threshold.sum (v.route q a (Shared.ticks q))
        (v.privateScore q (F) (Shared.ticks q)) else 0 := by
  apply detach
  intro p h alive
  exact v.compatibleRank q a dst src fit hi size space p h z alive
#print axioms deployBill
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

def transferred (i j k : Nat) := Threshold.sum (candidates q) fun r =>
  if guardWord i dst r then
    v.backColumn q dst fit d i k r *
      v.nativeLaunch q a cut d (bookOf q i r src) (v.frontKey q fit i) j
  else 0

theorem fullBridge (j k : Nat) :
    v.transferred q a dst src fit cut d i j k = v.restored q dst src fit a cut hi size space d j k := by
  rw [routeColumn,byRecord,Private.finish_sum,transferred]
  apply Ghost.sameSum
  intro r _
  rw [v.deployBill q dst src fit hi size space r a]
  split
  · exact v.launchRank q a fit cut d i src dst r j k
  · rw [mul_zero,Private.finish,show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]
#print axioms fullBridge
end EntryClock.Instance

namespace EntryClock.Shared
open Lean.Grind Lean.Grind.Semiring PhaseClock
variable {A : Type} [Ring A] (x : A)
theorem central (t n : Nat) : x * Threshold.u A t n = Threshold.u A t n * x := by
  induction n generalizing t with
  | zero => cases t <;>simp only [Threshold.u,mul_one,one_mul,zero_mul,mul_zero]
  | succ n ih =>
    cases t with
    | zero => simp only [Threshold.u,mul_zero,zero_mul]
    | succ t =>
      rw [Threshold.u,Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.neg_mul,Ring.mul_neg,ih,ih]

theorem internal (t : Nat) (ns : List Nat) :
    x * invoice A t ns = invoice A t ns * x := by
  induction ns with
  | nil => simp only [invoice,mul_one,one_mul]
  | cons n ns ih =>
    rw [invoice]
    split
    · exact ih
    · rw [←mul_assoc,central,mul_assoc,ih,mul_assoc]
theorem acrossScale {q : Plan} (z : Deck q) : x * z.scale A = z.scale A * x := by
  simp only [Deck.scale]
  split
  · rw [mul_one,one_mul]
  · rw [Ring.neg_mul,Ring.mul_neg,←mul_assoc,internal,mul_assoc,central,mul_assoc]
#print axioms acrossScale
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def atMiddle (i : Nat) (z : Deck q) :=
  let r : Book K q w := bookOf q i z dst
  Graph.Signed.b .decoder (r.finish d) *
    Contact.spectator (widen (q:=q)
      (z.scale (All K w) * v.perBlock q fit i r Piece.m))

def passRank (i k : Nat) (z : Deck q) :=
  v.returnColumn q dst fit d i k z.chosen * v.atMiddle q dst fit d i z
theorem passUnit (k : Nat) (x : All K w) :
    v.passRank q dst fit d i k z * Shared.result q i (shortRank q src) z.chosen x =
    Shared.result q i (shortRank q src) (shortRank q dst)
      (z.scale (All K w) * (v.perBlock q fit i (R) Piece.r * v.perBlock q fit i (R) Piece.m * x)) := by
  let r := rebook q (R) (v.decoderJob q fit i)
  have eq : v.returnColumn q dst fit d i k z.chosen = r.lead d .decoder v.half k :=
    decoderColumn q d (R) _ _ v.hh k
  have lift (n : Nat) : product (r.port .decoder) n =
      widen (product (fun t : Fin (Shared.ticks q) => bankAt t (r.piece t).r) n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [product,product,ih];split <;>rfl
  simp only [passRank,atMiddle,eq]
  conv => rhs;rw [←mul_assoc _ _ x,←mul_assoc,←acrossScale, mul_assoc _ (z.scale (All K w))]
  rw [r.normalized d _ _ v.hh]
  change _ * (Graph.Signed.b .forward ((R).finish d) * Contact.spectator
    (product (rows (shortRank q src) z.chosen) q.B * widen x)) = _
  rw [Book.aside _ _ (show ((R).finish d).1 = (r.finish d).1 from rfl),r.completed,lift]
  exact congrArg (fun p => Graph.Signed.b .forward ((R).finish d) * Contact.spectator p)
    (Shared.both (shortRank q src) z.chosen (shortRank q dst) x
      (z.scale (All K w) * v.perBlock q fit i (R) Piece.m) (v.perBlock q fit i (R) Piece.r))
#print axioms passUnit
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

def postRank (i k : Nat) (z : Deck q) :=
  Private.pull (id : Addr → Addr) (fun _ => v.passRank q dst fit d i k z)
theorem centralRank (k : Nat) (x : Op K (Addr × Key)) :
    v.postRank q dst fit d i k z * Private.finish q i (shortRank q src) z.chosen x =
      v.backColumn q dst fit d i k z * Private.finish q i (shortRank q src) z.chosen x := by
  rw [Private.finish,postRank,backColumn,←mul_assoc,←mul_assoc,Private.comp,Private.comp]
  simp only [v.passUnit q dst src fit d z _,v.afterUnit q dst src fit d z _]

def serialTransfer (i j k : Nat) := Threshold.sum (candidates q) fun r =>
  if guardWord i dst r then
    v.postRank q dst fit d i k r *
      v.nativeLaunch q a cut d (bookOf q i r src) (v.frontKey q fit i) j
  else 0

theorem serialSame (j k : Nat) :
    v.serialTransfer q a dst src fit cut d i j k = v.restored q dst src fit a cut hi size space d j k := by
  rw [←v.fullBridge,serialTransfer,transferred]
  apply Ghost.sameSum
  intro r _
  split
  · rw [v.launched q a cut d _ _ (v.frontSwap q a i fit)]
    exact v.centralRank q dst src fit d r k _
  · rfl
#print axioms serialSame
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

def selector (z : Deck q) :=
  Private.pull (id : Addr → Addr) (fun _ => Contact.spectator (frontPart z.chosen q.B : Endo K q w))

def openRun (i j : Nat) :=
    v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
      (v.privateRun q a cut d i (v.frontKey q fit i) j (Shared.count q+j)) *
      v.blind q (w:=w) (tailPart (shortRank q src) 0))

theorem extractCenterRank (j : Nat) :
    v.nativeLaunch q a cut d (bookOf q i z src) (v.frontKey q fit i) j =
      v.selector q (w:=w) z * v.openRun q a src fit cut d i j := by
  rw [nativeLaunch,←mul_assoc];rfl

def returnRun (i k : Nat) :=
  Private.pull (id : Addr → Addr) (fun _ =>
    Contact.spectator (frontPart (shortRank q dst) q.B) *
      decoderAll q d i (v.decoderJob q fit i) v.half k)

def actionAtRank (i : Nat) (z : Deck q) :=
  Private.pull (id : Addr → Addr) (fun _ => v.atMiddle q dst fit d i z)

theorem splitReturn (k : Nat) :
    v.postRank q dst fit d i k z =
      v.returnRun q dst fit d i k * v.selector q (w:=w) z * v.actionAtRank q dst fit d i z := by
  have f : tailPart z.chosen 0 = (frontPart z.chosen q.B : Endo K q w) := by
    apply Op.point
    intro f y
    simp only [tailPart,frontPart,shutter]
    split <;>split
    · rfl
    · next h g => exact False.elim (g (fun j _ => h j (Nat.zero_le _)))
    · next h g => exact False.elim (h (fun j _ => g j j.isLt))
    · rfl
  simp only [postRank,passRank,returnColumn,f,←mul_assoc]
  rfl
#print axioms splitReturn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

theorem oneRank (f : Addr × Full → K) (x : Addr × Full) :
    (v.selector q z).app f x =
      if z.data=(fromRank q x.2.2.2.1).data then f x else 0 := by
  simp only [selector,Private.pull,Contact.spectator,frontPart,shutter,id_eq]
  split <;>split
  · rfl
  · next h e => exact False.elim (e (congrArg Deck.data ((isRank q z _).mp h)))
  · next h e => exact False.elim (h ((isRank q z _).mpr
      (by cases z;generalize fromRank q _ = t at *;cases t;simp_all)))
  · rfl

theorem doubleSelect :
    v.selector q (w:=w) z * v.selector q z = v.selector q z := by
  apply Op.point
  intro f y
  simp only [Op.mul_apply,v.oneRank]
  split <;>rfl

theorem moveSelect :
    v.actionAtRank q dst fit d i z * v.selector q z =
      v.selector q z * v.actionAtRank q dst fit d i z := by
  have comm (x : Endo K q w) (u : All K w) (r : Graph.Signed.V (pool q))
      (h : x * widen u = widen u * x) :
      Graph.Signed.b .decoder r * Contact.spectator (widen (q:=q) u) * Contact.spectator x =
        Contact.spectator x * (Graph.Signed.b .decoder r * Contact.spectator (widen u)) := by
    rw [←mul_assoc (Contact.spectator x),Contact.rear,mul_assoc,mul_assoc]
    exact congrArg (Graph.Signed.b .decoder r * ·) (congrArg Contact.spectator h.symm)
  simp only [actionAtRank,selector,atMiddle,Private.comp]
  congr 1
  funext u
  apply comm;exact still ..
#print axioms moveSelect
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

def center (i : Nat) := Threshold.sum (candidates q) fun r =>
  if guardWord i dst r then v.selector q r * v.actionAtRank q dst fit d i r else 0

theorem singleRun (j k : Nat) :
    v.returnRun q dst fit d i k * v.center q dst fit d i * v.openRun q a src fit cut d i j =
      v.restored q dst src fit a cut hi size space d j k := by
  rw [←v.serialSame q a dst src fit cut hi size space d,serialTransfer,center,
    ←Threshold.left,←Threshold.right]
  apply Ghost.sameSum
  intro r _
  split
  · rw [v.splitReturn,v.extractCenterRank]
    simp only [←mul_assoc]
    rw [mul_assoc _ (v.actionAtRank q dst fit d i r) (v.selector q r),v.moveSelect,←mul_assoc,
      mul_assoc _ (v.selector q r) (v.selector q r),v.doubleSelect]
  · rw [mul_zero,zero_mul]
#print axioms singleRun
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

theorem centerPoint (f : Addr × Full → K) (x : Addr × Full) :
    let r := fromRank q x.2.2.2.1
    (v.center q dst fit d i).app f x =
      if guardWord i dst r then (v.actionAtRank q dst fit d i r).app f x else 0 := by
  intro r
  rw [center,Private.sumApp,←onceDeck q r (if guardWord i dst r then
    (v.actionAtRank q dst fit d i r).app f x else 0)]
  apply Ghost.sameSum
  intro z _
  by_cases e : z.data=r.data
  · have ext (z r : Deck q) (e : z.data=r.data) : z=r := by cases z;cases r;simp_all
    have eq := ext z r e
    rw [ite_eq_left e,eq]
    split
    · rw [Op.mul_apply,v.oneRank,ite_eq_left (show r.data=r.data from rfl)]
    · exact Op.zero_apply ..
  · rw [ite_eq_right e]
    split
    · rw [Op.mul_apply,v.oneRank,ite_eq_right e]
    · exact Op.zero_apply ..

include hi size space in
theorem fullColumn (j k : Nat) (f : Addr × Full → K) (x : Addr × Full) :
    ((v.returnRun q dst fit d i k * v.center q dst fit d i * v.openRun q a src fit cut d i j).app f x) =
      Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        (Shared.result q i (shortRank q src) (shortRank q dst)
          (v.actionAt q dst src fit x.1 i p 1)).app (fun y => f (v.before x.1 (v.word p),y)) x.2) := by
  rw [v.singleRun q a dst src fit cut hi size space d]
  exact v.restored_read q dst src fit a cut hi size space d j k f _ _
#print axioms fullColumn
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem sameView {b : Nat} {x y : Record.Tape b} (h : x.map view=y.map view) :
    Record.ticks x=Record.ticks y ∧ free x=free y ∧ (hits x=0 → shorts x=shorts y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases y with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨e,g⟩ := List.cons.inj h
      obtain ⟨u,r,s⟩ := ih g
      rcases x with ⟨_|x,a⟩ <;>rcases y with ⟨_|y,c⟩ <;>
        simp [view] at e
      · refine ⟨congrArg (List.cons _) u,?_,?_⟩
        · simp [free,e,r]
        · intro p;rw [shorts,shorts,List.map_cons,List.map_cons]
          exact congr (congrArg List.cons e) (s p)
      · refine ⟨?_,r,?_⟩
        · simp [Record.ticks] at u ⊢;exact ⟨e,u⟩
        · intro p;exact False.elim (Nat.succ_ne_zero (hits xs) p)

theorem viewRetain {b : Nat} {x y : Record.Tape b} (h : x.map view=y.map view) :
    retain x=retain y := by
  have g := sameView h
  have m : hits y=hits x := by rw [hits,hits,g.1]
  rw [retain,retain,m]
  split
  · next a => rw [g.2.2 a]
  · rw [g.1,g.2.1]

theorem blockViews {b : Nat} (n : Nat) {x y : Record.Tape b} (h : x.map view=y.map view) :
    (blocks n x).map retain=(blocks n y).map retain := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [blocks,blocks,List.map_cons,List.map_cons,
      viewRetain (y:=y.take (64*b)) (by simp only [List.map_take,h]),
      ih (y:=y.drop (64*b)) (by simp only [List.map_drop,h])]
#print axioms blockViews
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def exposed (d : Deck q) (t : Nat) :=
  if h : t / pitch q < q.B then
    ((expose q.b (kept q.b (d.chosen ⟨_,h⟩).val))[t%pitch q]?).getD (none,none)
  else (none,none)
def visibleDest (d : Deck q) (t : Nat) := Fin.ofNat 16 ((exposed d t).2.getD 0)
def fitsDest (d : Deck q) (dst : Nat → Fin 16) : Prop :=
  ∀ t,pitch q*q.B>t → (exposed d t).2=none ∨ visibleDest d t=dst t

theorem exposedRead (h : validDeck i ys d) (full : ys.length=pitch q*q.B)
    (t : Nat) (ht : t<pitch q*q.B) :
    ((select ys d.masks.flatten).map view)[t]?=some (exposed d t) := by
  have h0 := validSelect h full
  have e := ((replayTest ..).mp h.2.2).2
  have pos : 0<pitch q := by unfold pitch;have := q.pos;omega
  have l : t/pitch q<q.B := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm];exact ht)
  have a := splitVisible _ ((selection h0).1.trans full) _ _ l (Nat.mod_lt t pos)
  have lx : t/pitch q < d.data.length := by rw [d.size];exact l
  rw [←e,List.getElem?_map,List.getElem?_eq_getElem lx,Option.map_some,Option.bind_some,
    show 64*q.b*(t/pitch q)+t%pitch q=t from Nat.div_add_mod ..] at a
  rw [exposed,dite_eq_left l]
  have g : t < ((select ys d.masks.flatten).map view).length := by rw [List.length_map,(selection h0).1,full];exact ht
  rw [List.getElem?_eq_getElem g] at a ⊢
  exact congrArg some (congrArg (fun o => o.getD (none,none)) a.symm)
#print axioms exposedRead
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem slotSelect {b : Nat} {xs : Record.Tape b} {m : Threshold.Mask}
    (p : permit xs m) (t : Nat) (ht : t<xs.length) :
    ((select xs m).map view)[t]? =
      some (view ((if (m[t]?).getD false then xs[t].1 else none),xs[t].2)) := by
  induction xs generalizing t m with
  | nil => contradiction
  | cons x xs ih =>
    cases m with
    | nil => contradiction
    | cons a m =>
      cases t with
      | zero => rfl
      | succ t =>
        have l : permit xs m := by
          rcases x with ⟨_|u,s⟩ <;> cases a <;>first | exact p | contradiction
        exact ih l t (Nat.lt_of_succ_lt_succ ht)

variable {dst src : Nat → Fin 16}
theorem destAt (h : validDeck i (witness d dst) d)
    (t : Nat) (ht : t<pitch q*q.B) :
    exposed d t = view ((if (d.masks.flatten[t]?).getD false then message d t else none),dst t) := by
  have full : (witness d dst).length=pitch q*q.B := by simp [witness]
  have g := exposedRead h full t ht
  rw [slotSelect (validSelect h full) t (by omega),outAt] at g
  exact (Option.some.inj g).symm

theorem freeMatch (h : validDeck i (witness d dst) d) : fitsDest d dst := by
  intro t ht
  rw [visibleDest,destAt h t ht]
  generalize (if (d.masks.flatten[t]?).getD false then message d t else none)=x
  cases x with
  | none => exact .inr (Fin.ext (Nat.mod_eq_of_lt (dst t).isLt))
  | some => exact .inl rfl
#print axioms freeMatch
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

variable {dst src : Nat → Fin 16}
theorem sameSignals {b : Nat} (n : Nat) {x y : Record.Tape b} (h : Record.ticks x=Record.ticks y) :
    signals n x=signals n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have l : Record.ticks (x.take (64*b))=Record.ticks (y.take (64*b)) := by
      unfold Record.ticks at *
      rw [List.map_take,List.map_take,h]
    have k : Record.ticks (x.drop (64*b))=Record.ticks (y.drop (64*b)) := by
      unfold Record.ticks at *
      rw [List.map_drop,List.map_drop,h]
    rw [signals,signals,blocks,blocks,List.map_cons,List.map_cons,l]
    exact congrArg (List.cons _) (ih k)

theorem moveGate (h : validDeck i (witness d dst) d) (g : fitsDest d src) :
    validDeck i (witness d src) d := by
  have u : Record.ticks (witness d dst)=Record.ticks (witness d src) := by
    simp only [Record.ticks,witness,List.map_map,Function.comp_def]
  have a := sameSignals q.B u
  have len (f : Nat → Fin 16) : (witness d f).length=pitch q*q.B := by simp [witness]
  have p := validSelect h (len _)
  have t : permit (witness d src) d.masks.flatten := by rw [permit,←u];exact p
  have v : (select (witness d dst) d.masks.flatten).map view =
      (select (witness d src) d.masks.flatten).map view := by
    apply List.ext_getElem?
    intro j
    by_cases e : j<pitch q*q.B
    · rw [exposedRead h (len _) j e,slotSelect t j (by rw [len];exact e),outAt]
      have k := g j e
      rw [visibleDest,destAt h j e] at k
      rw [destAt h j e]
      dsimp only
      generalize (if (d.masks.flatten[j]?).getD false then message d j else none)=x at *
      cases x
      · rcases k with k|k
        · contradiction
        · have eq : dst j=src j := (Fin.ext (Nat.mod_eq_of_lt (dst j).isLt)).symm.trans k
          rw [eq]
      · rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map,(selection p).1,len];omega),
        List.getElem?_eq_none (by rw [List.length_map,(selection t).1,len];omega)]
  rw [validDeck,←a,←blockViews q.B v]
  exact h

theorem gateIff :
    guardWord i dst d=true ↔ guardWord i (visibleDest d) d=true ∧ fitsDest d dst := by
  simp only [guardWord,strictDeck_iff]
  exact ⟨fun h => ⟨moveGate h (fun _ _ => .inr rfl),freeMatch h⟩,fun ⟨h,g⟩ => moveGate h g⟩
#print axioms gateIff
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def testPair (q : Plan) (s : Trailer q) :=
  decide (∀ r : Fin (pitch q), (readData q r s).2=none ∨
    Fin.ofNat 16 ((readData q r s).2.getD 0)=readSrc q r s)

variable {dst : Nat → Fin 16}
def pairAt (d : Deck q) (dst : Nat → Fin 16) (j : Fin q.B) : Trailer q :=
  (d.tally (j.val+1),ordinary q dst j.val,d.chosen j)

theorem pairExact (j : Fin q.B) (r : Fin (pitch q)) :
    let t := pitch q*j.val+r.val
    (readData q r (pairAt d dst j) = exposed d t) ∧
    (readSrc q r (pairAt d dst j)=dst t) := by
  intro t
  have h : t / pitch q=j.val := by rw [show t=j.val*pitch q+r.val by rw [Nat.mul_comm],
    Port.div_at _ r.isLt]
  have m : t % pitch q=r.val := by rw [show t=j.val*pitch q+r.val by rw [Nat.mul_comm],
    Port.mod_at _ r.isLt]
  have l : t / pitch q<q.B := h.symm ▸ j.isLt
  constructor
  · have e : (⟨_,l⟩ : Fin q.B)=j := Fin.ext h
    rw [exposed,dite_eq_left l,e,m,readData,Nat.mod_eq_of_lt r.isLt];rfl
  · have e := rawInput q dst t (pairAt d dst j) (by rw [h];rfl)
    rw [readSrc,m] at e
    rw [readSrc,Nat.mod_eq_of_lt r.isLt];exact e

theorem pairLaw :
    fitsDest d dst ↔ ∀ j : Fin q.B, testPair q (pairAt d dst j)=true := by
  constructor
  · intro h j
    apply _root_.decide_eq_true
    intro r
    have e := pairExact (d:=d) (dst:=dst) j r
    rw [e.1,e.2]
    exact h _ (by have := Nat.mul_le_mul_left (pitch q) j.isLt;rw [Nat.mul_succ] at this;omega)
  · intro h t ht
    have l : 0 < pitch q := by unfold pitch;have := q.pos;omega
    let j : Fin q.B := ⟨t/pitch q,(Nat.div_lt_iff_lt_mul l).mpr (by rw [Nat.mul_comm];exact ht)⟩
    let r : Fin (pitch q) := ⟨_,Nat.mod_lt t l⟩
    have e := pairExact (d:=d) (dst:=dst) j r
    have f := _root_.of_decide_eq_true (h j) r
    rw [e.1,e.2,show pitch q*j.val+r.val=t from Nat.div_add_mod ..] at f
    exact f
#print axioms pairLaw
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

local notation "R" => bookOf q (K:=K) (w:=w) i z dst
def screened (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) :=
  if testPair q r then v.decoderJob q fit i t r
  else (⟨0,0,0,.single (i:=0) .zero,.single (i:=0) .zero,.single (i:=0) .zero⟩ : Piece K w)

theorem gateTime : fitsDest z dst ↔
    ∀ t : Fin (Shared.ticks q), testPair q (((R).vertex (Shared.tick q t)).2)=true := by
  rw [pairLaw]
  constructor
  · intro f t
    rw [Book.beforeTick]
    exact f ⟨_,q.blockFits t.isLt⟩
  · intro f j
    let t : Fin (Shared.ticks q) := ⟨_,blockStarts q j⟩
    have eq := f t
    rw [Book.beforeTick] at eq
    change testPair q (pairAt z dst ⟨t.val/pitch q,q.blockFits t.isLt⟩)=true at eq
    have a : (⟨_,q.blockFits t.isLt⟩ : Fin q.B)=j :=
      Fin.ext (Nat.mul_div_cancel _ (show 0<pitch q by unfold pitch;have := q.pos;omega))
    rwa [a] at eq

theorem hitZero {A : Type} [Ring A] {n : Nat} (f : Fin n → A) (t : Fin n) (h : f t=0)
    (m : Nat) (lt : t.val<m) :
    product f m=0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [product]
    by_cases e : t.val=m
    · subst m;rw [dite_eq_left t.isLt,h,zero_mul]
    · have u := ih (by omega)
      split <;>simp only [u,mul_zero]
#print axioms gateTime
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def reverseRun (i k : Nat) :=
  Private.pull (id : Addr → Addr) (fun _ =>
    Contact.spectator (frontPart (shortRank q dst) q.B) *
      decoderAll q d i (v.screened q fit i) v.half k)
theorem passReturn (k : Nat) :
    letI := Classical.propDecidable
    v.reverseRun q dst fit d i k * v.selector q z =
      if fitsDest z dst then v.returnRun q dst fit d i k * v.selector q z else 0 := by
  have f : frontPart z.chosen q.B = (tailPart z.chosen 0 : Endo K q w) := by
    apply Op.point
    intro f y
    simp only [tailPart,frontPart,shutter]
    split <;>split
    · rfl
    · next h g => exact False.elim (g (fun j _ => h j j.isLt))
    · next h g => exact False.elim (h (fun j _ => g j (Nat.zero_le _)))
    · rfl
  simp only [reverseRun,returnRun,selector,f,Private.comp,mul_assoc]
  have eq (u : Fin (Shared.ticks q) → Trailer q → Piece K w) :
      Contact.spectator (frontPart (shortRank q dst) q.B) *
        (decoderAll q d i u v.half k * Contact.spectator (tailPart z.chosen 0)) =
      (rebook q (R) u).lead d .decoder v.half k :=
    decoderColumn q d (R) _ _ v.hh k
  simp only [eq]
  split
  · next p =>
    have good := (gateTime (K:=K) (w:=w) q dst (i:=i) z).mp p
    have eq' : rebook q (R) (v.screened q fit i) = rebook q (R) (v.decoderJob q fit i) := by
      unfold rebook;congr 1
      funext t;rw [screened,ite_eq_left (good t)]
    rw [eq']
  · next p =>
    have bad := mt (gateTime (K:=K) (w:=w) q dst (i:=i) z).mpr p
    obtain ⟨t,h⟩ := Classical.not_forall.mp bad
    let r := rebook q (R) (v.screened q fit i)
    have stop : r.port .decoder t=0 := by
      simp only [Book.port,r,rebook,screened,ite_eq_right h]
      apply Op.point;intros;simp only [widen,bankAt,Op.zero_apply]
    have g := hitZero _ t stop _ t.isLt
    rw [r.normalized d _ _ v.hh,r.completed,g,mul_zero]
    have zero : Contact.spectator (0 : Endo K q w) = 0 := rfl
    rw [zero,mul_zero]
    rfl
#print axioms passReturn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

theorem dropDest :
    v.actionAtRank q dst fit d i z = v.actionAtRank q src fit d i z := by
  let b (u : Nat → Fin 16) := rebook q (bookOf q i z u) (v.decoderJob q fit i)
  have slot (t : Fin (Shared.ticks q)) : ((b dst).piece t).m=((b src).piece t).m := by
    simp only [b,rebook,Book.beforeTick,decoderJob,backRead,rearValue,Tick.m,
      Deck.atTime,Deck.atBlock,bookOf,readData]
  have eq : v.perBlock q fit i (R) Piece.m = v.perBlock q fit i (B) Piece.m := by
    unfold perBlock
    apply congrArg (fun f => product f (Shared.ticks q))
    funext t
    exact congrArg (bankAt t) (slot t)
  simp only [actionAtRank,atMiddle,eq]
  rfl

def canonical (i : Nat) := Threshold.sum (candidates q) fun r =>
  if guardWord i (visibleDest r) r then
    v.selector q r * v.actionAtRank q (fun _ => 0) fit d i r else 0

theorem decouple (k : Nat) :
    v.reverseRun q dst fit d i k * v.canonical q fit d i =
      v.returnRun q dst fit d i k * v.center q dst fit d i := by
  rw [canonical,center,←Threshold.left,←Threshold.left]
  apply Ghost.sameSum
  intro r _
  rw [v.dropDest q dst (fun _ => 0) fit d r]
  by_cases e : guardWord i (visibleDest r) r=true
  · rw [ite_eq_left e,←mul_assoc,v.passReturn q dst fit d r]
    split
    · next h => rw [ite_eq_left (gateIff.mpr ⟨e,h⟩),mul_assoc]
    · next h => rw [ite_eq_right (fun a => h (gateIff.mp a).2),mul_zero,zero_mul]
  · rw [ite_eq_right e,ite_eq_right (fun a => e (gateIff.mp a).1)]
    rw [mul_zero,mul_zero]
#print axioms decouple
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def sendAll (i j : Nat) :=
  v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
    (v.privateRun q a cut d i (v.frontKey q fit i) j (Shared.count q+j)))

def getAll (i k : Nat) := Private.pull (id : Addr → Addr) (fun _ =>
  decoderAll q d i (v.screened q fit i) v.half k)

def column (f : Nat → Fin 16) :=
  Private.pull (id : Addr → Addr) (fun _ => Contact.spectator
    (frontPart (shortRank q f) q.B : Endo K q w))

theorem sameCut (x : Ranks q) :
    frontPart x q.B = (tailPart x 0 : Endo K q w) := by
  apply Op.point;intro f y
  simp only [tailPart,frontPart,shutter]
  split <;>split
  · rfl
  · next h g => exact False.elim (g (fun j _ => h j j.isLt))
  · next h g => exact False.elim (h (fun j _ => g j (Nat.zero_le _)))
  · rfl

theorem rightEdge (j : Nat) :
    v.sendAll q a fit cut d i j * v.column q src = v.openRun q a src fit cut d i j := by
  rw [column,sameCut]
  rfl

theorem leftEdge (k : Nat) :
    v.column q dst * v.getAll q fit d i k = v.reverseRun q dst fit d i k := rfl

def sweepPair (i j k : Nat) :=
  v.getAll q fit d i k * v.canonical q fit d i * v.sendAll q a fit cut d i j

theorem everyColumn (j k : Nat) :
    v.column q dst * v.sweepPair q a fit cut d i j k * v.column q src =
      v.restored q dst src fit a cut hi size space d j k := by
  rw [sweepPair,←mul_assoc,←mul_assoc,leftEdge,decouple,mul_assoc,rightEdge]
  exact v.singleRun q a dst src fit cut hi size space d j k
#print axioms everyColumn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

theorem canonicalRead (f : Addr × Full → K) (x : Addr × Full) :
    let r := fromRank q x.2.2.2.1
    (v.canonical q fit d i).app f x =
      if guardWord i (visibleDest r) r then (v.actionAtRank q (fun _ => 0) fit d i r).app f x else 0 := by
  intro r
  rw [canonical,Private.sumApp,←onceDeck q r (if guardWord i (visibleDest r) r then
    (v.actionAtRank q (fun _ => 0) fit d i r).app f x else 0)]
  apply Ghost.sameSum
  intro z _
  by_cases e : z.data=r.data
  · have ext (z r : Deck q) (e : z.data=r.data) : z=r := by cases z;cases r;simp_all
    have eq := ext z r e
    rw [ite_eq_left e,eq]
    split
    · rw [Op.mul_apply,v.oneRank,ite_eq_left (show r.data=r.data from rfl)]
    · exact Op.zero_apply ..
  · rw [ite_eq_right e]
    split
    · rw [Op.mul_apply,v.oneRank,ite_eq_right e]
    · exact Op.zero_apply ..

include hi size space in
theorem commonOperator (j k : Nat) (f : Addr × Full → K) (x : Addr × Full) :
    (v.column q dst * v.sweepPair q a fit cut d i j k * v.column q src).app f x =
      Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        (Shared.result q i (shortRank q src) (shortRank q dst)
          (v.actionAt q dst src fit x.1 i p 1)).app (fun y => f (v.before x.1 (v.word p),y)) x.2) := by
  rw [v.everyColumn q a dst src fit cut hi size space d]
  exact v.restored_read q dst src fit a cut hi size space d j k f _ _
#print axioms commonOperator
#print axioms canonicalRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "value" => Wiring.value v.forest v.U v.G

structure MarkLine where
  grade : Bits.Word → Addr → Nat
  mono : ∀ p r x y, (∀ n, p n=true → r n=true) → value x ≤ value y → grade p x ≤ grade r y

variable (c : v.MarkLine)
def MarkLine.marked (x : Index (X)) := c.grade x.2.1 x.2.2.1
def MarkLine.safe (x : A) := Gap (c.marked v q) Op.app 0 x
namespace MarkLine
variable {v q c}
local notation "ok" => safe v q (w:=w) c

theorem mul {x y : A} (h : ok x) (k : ok y) : ok (x*y) := fun a f b => h a _ (k a f b)

theorem collect {J : Type} (f : J → A) (l : List J)
    (h : ∀ j ∈ l, ok (f j)) : ok (total f l) := by
  induction l with
  | nil => exact fun _ _ _ _ _ => Op.zero_apply _ _
  | cons j l ih =>
    intro a x hx p hp
    rw [total,Op.add_apply,h j (by simp) a x hx p hp,ih (fun i hi => h i (by simp [hi])) a x hx p hp,add_zero]

theorem stamp (j : N) : ok (Graph.Signed.g j) := by
  intro n x hx z hz
  change twist _ (x (mark j z.1,z.2)) = 0
  rw [hx (mark j z.1,z.2) hz];unfold twist;split <;> grind

theorem entry (j : N) : ok (Graph.Signed.a .forward j) := by
  intro n x hx z hz
  change twist _ (x z) = 0
  rw [hx _ hz];unfold twist;split <;> grind

theorem exit (j : N) : ok (Graph.Signed.b .forward j) := by
  intro n x hx z hz
  simp only [Graph.Signed.b]
  split
  · rename_i hit
    apply hx
    apply Nat.lt_of_le_of_lt _ hz
    apply c.mono _ _ _ _ _ (Nat.le_refl _)
    intro m h
    by_cases e : m=j.1
    · exact e.symm ▸ hit
    · simpa [Bits.flip,e] using h
  · rfl

theorem flat (x : Endo K q w) : ok (Contact.spectator (v.moveRank q x)) := by
  intro n f hf z hz
  simp only [Contact.spectator,moveRank,Private.pull,id_eq]
  exact (congrArg (fun y => x.app y z.2.2.2) (funext (fun y => hf (z.1,z.2.1,z.2.2.1,y) hz))).trans (x.app_zero _)

theorem active (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) :
    ok (Contact.spectator (v.moveKeys q (v.realTick q (v.frontKey q fit i) t r e))) := by
  intro n f hf z hz
  let x := z.2.2.1
  have h : value (v.backOne e.weight x) ≤ value x ∨ (v.frontKey q fit i t r e x).f=0 := by
    unfold frontKey
    cases e.weight with
    | first b =>
      by_cases h : (v.fetch b).weight x=0
      · exact .inr (v.deadFirst q i fit _ b _ _ _ h)
      · exact .inl (Wiring.climbs v.forest v.U v.G (Wiring.ordinal v.m) b x h)
    | _ => left;simp [backOne,Event.inside,constantPacket,Packet.low_val]
  simp only [Contact.spectator,moveKeys,realTick,Private.pull]
  rcases h with h|h
  · have a := c.mono z.2.1 z.2.1 _ _ (fun _ h => h) h
    let b := bankAt t (v.frontKey q fit i t r e x).f
    exact (congrArg (fun y => b.app y z.2.2.2.2)
      (funext (fun y => hf (z.1,z.2.1,v.backOne e.weight x,z.2.2.2.1,y) (Nat.lt_of_le_of_lt a hz)))).trans (b.app_zero _)
  · unfold x at h
    simp only [h,bankAt,Op.zero_apply]

end MarkLine
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph PaperCompact PaperCompact.OneTail PaperSupport
structure CutAt where
  low : Nat
  high : Nat
  margin : Nat
  k : Nat
  free : Bool

namespace CutAt
variable {I K : Type} [CommRing K] (d : CutAt) (f : I → Nat)
def L := Native.filter K (fun i => decide (f i + d.k ≤ d.high + d.margin))
def A := Native.filter K (fun i => decide (d.low+d.k ≤ f i + d.margin))
def T := Native.filter K (fun i => d.free || decide (f i+d.k ≤ d.high+d.margin ∨ d.low+d.k ≤ f i+d.margin))
def clips (X : Op K I) := d.T f * X * d.T f
abbrev agrees (X Y : Op K I) := Rel (d.L f) (d.A f) X Y

theorem agreesSelf (X : Op K I) (h : Gap f Op.app 0 X) : d.agrees f X X := by
  refine ⟨?_,?_,rfl,rfl⟩
  · apply Op.point
    intro x i
    simp only [Op.mul_apply,L,Native.read,decide_eq_true_eq]
    split
    · rename_i hi
      have e : High f (f i+1) ((d.L f-1).app x) := by
        intro j hj
        simp only [L,Op.sub_apply,Op.one_apply,Native.read,decide_eq_true_eq,
          ite_eq_left (show f j+d.k ≤ d.high+d.margin by omega),AddCommGroup.sub_self]
      have y := h _ _ e i (by omega)
      change (X * (d.L f - 1)).app x i = 0 at y
      rw [Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,mul_one,Op.add_apply,Op.neg_apply,Op.mul_apply] at y
      unfold L at y
      grind
    · rfl
  · apply Op.point
    intro x i
    simp only [Op.mul_apply,A,Native.read,decide_eq_true_eq]
    split
    · rfl
    · rename_i hi
      have e : High f (f i+1) ((d.A f).app x) := by
        intro j hj
        simp only [A,Native.read,decide_eq_true_eq];rw [ite_eq_right (by omega)]
      exact (h _ _ e i (by omega)).symm

theorem clipped (X : Op K I) (h : Gap f Op.app 0 X) : d.agrees f X (d.clips f X) := by
  have r := d.agreesSelf f X h
  refine OneTail.leaf ?_ ?_ r.low r.high
  all_goals
    apply Op.point
    intro x i
    simp only [Op.mul_apply,L,A,T,Native.read,Bool.or_eq_true,decide_eq_true_eq]
    grind

variable {d f}
theorem scale (c : K) {x y : Op K I} (r : d.agrees f x y) (n : Nat) :
    d.agrees f (Paths.normalize (Op.scalar c) n x) (Paths.normalize (Op.scalar c) n y) := by
  have h := d.agreesSelf f (Op.scalar c) (by
    intro m a ha i hi; rw [Op.scalar_apply,ha _ hi,mul_zero])
  induction n generalizing x y with
  | zero => exact r
  | succ n ih => exact ih (h.mul r)
end CutAt
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
local notation "Raw" => everyPatch q (K:=K) (w:=w) i
local notation "G" => v.privateLinks q a cut d i (v.frontKey q fit i) (Raw)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "F" => c.marked v q (w:=w)
local notation "C0" => b.clips (F)

def maskedRun (j : Nat) :=
  Slices.bracket ((C0) (M Graph.Signed.g (Graph.Signed.a .forward) (I))) (fun k => (C0) (Xk Graph.Signed.g (G) k)) (count q)
    ((C0) (J Graph.Signed.g (Graph.Signed.b .forward) (O))) (Slices.pulse j 1)

open MarkLine
theorem runClipped (j n : Nat) :
    b.agrees (F) (v.privateRun q a cut d i (v.frontKey q fit i) j n)
      (v.maskedRun q a fit cut d i c b j n) := by
  apply PaperCompact.OneTail.Rel.arms
  · apply b.clipped
    apply collect
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact mul (mul (MarkLine.stamp _) (entry _)) (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply]; exact h z hz)
  · apply b.clipped
    apply collect
    intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact mul (mul (exit _) (MarkLine.stamp _)) (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply]; exact h z hz)
  · intro k hk
    apply b.clipped
    apply collect
    intro e he
    obtain ⟨_,_,_,x,hx,eq⟩ := v.realShape q a cut d i (v.frontKey q fit i) k hk e he
    unfold linkOp
    rw [eq]
    apply mul (mul (MarkLine.stamp _) (MarkLine.stamp _))
    cases hx with
    | rank => exact flat _
    | key => exact active fit i _ _ _
  · intro k
    apply b.agreesSelf
    unfold Slices.pulse
    split
    · exact by intro n x h z hz; rw [Op.one_apply]; exact h z hz
    · exact fun _ _ _ _ _ => Op.zero_apply _ _
#print axioms runClipped
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
local notation "Y" => Addr × Index (Bank q w)
def MarkLine.target (x : Y) := c.grade x.2.2.1 x.1
local notation "D" => c.target v q (w:=w)
local notation "F" => c.marked v q (w:=w)
theorem privateTracked {x y : A} (h : b.agrees (F) x y) :
    b.agrees (D) (v.shuffle q x) (v.shuffle q y) :=
  ⟨congrArg (v.shuffle q) h.low,congrArg (v.shuffle q) h.high,
   congrArg (v.shuffle q) h.down,congrArg (v.shuffle q) h.up⟩

variable (dst : Nat → Fin 16)
theorem passStill (k : Nat) (r : Deck q) :
    Gap (D) Op.app 0 (v.postRank q dst fit d i k r) := by
  let s := rebook q (bookOf q (K:=K) (w:=w) i r dst) (v.decoderJob q fit i)
  have eq : v.returnColumn q dst fit d i k r.chosen = s.lead d .decoder v.half k :=
    decoderColumn q d (bookOf q i r dst) _ _ v.hh k
  unfold postRank passRank atMiddle
  rw [eq,s.normalized d _ _ v.hh]
  let E (r : Op K (Index (Bank q w))) :=
    Private.pull (id : Addr → Addr) (fun _ => r)
  have dec (j : N) : Gap (D) Op.app 0 (E (Graph.Signed.b .decoder j)) := by
    intro m z hz p hp
    simp only [E,Private.pull,id_eq,Graph.Signed.b,hz p hp]
    unfold twist;split <;> grind
  have ext (x : Endo K q w) : Gap (D) Op.app 0 (E (Contact.spectator x)) := by
    intro m z hz p hp
    exact (congrArg (fun y => x.app y p.2.2.2) (funext (fun u => hz (p.1,p.2.1,p.2.2.1,u) hp))).trans
      (x.app_zero _)
  have prod {p r : Op K (Index (Bank q w))} (x : Gap (D) Op.app 0 (E p)) (y : Gap (D) Op.app 0 (E r)) :
      Gap (D) Op.app 0 (E (p*r)) := fun m z h => x m _ (y m z h)
  exact prod (prod (dec _) (ext _)) (prod (dec _) (ext _))

#print axioms passStill

theorem rearStill (k : Nat) :
    b.agrees (D) (v.returnRun q dst fit d i k * v.center q dst fit d i)
      (v.returnRun q dst fit d i k * v.center q dst fit d i) := by
  unfold center
  rw [←Threshold.left]
  induction candidates q with
  | nil => exact .zero
  | cons r rs ih =>
    rw [Threshold.sum]
    refine PaperCompact.OneTail.Rel.add ?_ ih
    split
    · rw [←mul_assoc,←v.splitReturn]
      exact b.agreesSelf (D) _ (v.passStill q fit d i c dst k r)
    · rw [mul_zero];exact .zero
#print axioms rearStill
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
local notation "Y" => Addr × Index (Bank q w)
local notation "D" => c.target v q (w:=w)
variable (dst src : Nat → Fin 16)
def transferClip (j k : Nat) :=
  v.returnRun q dst fit d i k * v.center q dst fit d i *
    v.shuffle q (normalize (Op.scalar v.half) (count q+1)
      (v.maskedRun q a fit cut d i c b j (count q+j)) *
      v.blind q (w:=w) (tailPart (shortRank q src) 0))

theorem signedClip (j k : Nat) {H : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) :
    b.agrees (D) (v.restored q dst src fit a cut hi size space d j k)
      (v.transferClip q a fit cut d i c b dst src j k) := by
  rw [← v.singleRun q a dst src fit cut hi size space d j k]
  exact (v.rearStill q fit d i c b dst k).mul (v.privateTracked q c b
    ((CutAt.scale v.half (v.runClipped q a fit cut d i c b j (count q+j)) (count q+1)).mul
      (b.agreesSelf (c.marked v q (w:=w)) _ (MarkLine.flat _))))

def slotReg (r : Nat → Nat) (u : Addr) (n : Nat) :=
  if n=i then r n / 2^v.bits*2^v.bits + u.val else r n

variable (r : Nat → Nat) (low : Nat → Bool) (h j : Nat)
open Graph.Signed.Stationary.Grid.Wire
def slotGrade (p : Bits.Word) (u : Addr) :=
  v.offset low h j (fun _ _ => false,p,v.slotReg i r u)

theorem slotMono (p s : Bits.Word) (x y : Addr) (hp : ∀ n, p n=true → s n=true)
    (hx : Wiring.value v.forest v.U v.G x ≤ Wiring.value v.forest v.U v.G y) :
    v.slotGrade i r low h j p x ≤ v.slotGrade i r low h j s y := by
  have key (n : Nat) : v.massAt (v.slotReg i r x n) ≤ v.massAt (v.slotReg i r y n) := by
    unfold slotReg
    split
    · have lowKey (u : Addr) : Packet.low v.bits (r n / 2^v.bits*2^v.bits + u.val) = u :=
        Fin.ext (Port.mod_at _ u.isLt)
      simp only [massAt,lowKey,hx]
    · exact Nat.le_refl _
  unfold slotGrade offset measure
  apply Int.toNat_le_toNat
  apply Int.add_le_add_right
  induction Stationary.leaves [] h with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Int.add_le_add _ ih
    have k := key (Raw.number a)
    have t := hp (Raw.number a)
    cases j <;> simp only [scale,Home.grade] <;> split <;> split <;> first | grind | omega

def slotLine : v.MarkLine :=
  ⟨v.slotGrade i r low h j,v.slotMono i r low h j⟩
#print axioms slotLine
#print axioms signedClip
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "Y" => Addr × Index (Bank q w)
local notation "W" => Index Graph.Signed.Data × Ranks q × AllKeys w
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
def outerSlot (x : W) := v.offset low h j (Graph.Signed.index x.1)
local notation "D" => v.outerSlot q (w:=w) low h j
def innerSlot (r : Reg) := (v.slotLine i r low h j).target v q (w:=w)
local notation "F" => v.innerSlot q (w:=w) i low h j

def sit (r : Reg) (y : Y) : W :=
  ((y.2.1,y.2.2.1,v.slotReg i r y.1,y.2.2.2.2.2),y.2.2.2.1,y.2.2.2.2.1)
def focus (x : W) : Y :=
  (Packet.low v.bits (x.1.2.2.1 i),x.1.1,x.1.2.1,x.2.1,x.2.2,x.1.2.2.2)

theorem sitFocus (x : W) : v.sit q i x.1.2.2.1 (v.focus q i x)=x := by
  have e : v.slotReg i x.1.2.2.1 (Packet.low v.bits (x.1.2.2.1 i))=x.1.2.2.1 := by
    funext n
    unfold slotReg
    split
    · next z => subst n;exact Nat.div_add_mod' ..
    · rfl
  simp only [sit,focus,e]

def placeSlot (X : Reg → Op K (Y)) : Op K (W) where
  app f x := (X x.1.2.2.1).app (f ∘ v.sit q i x.1.2.2.1) (v.focus q i x)
  linear f g x := (X x.1.2.2.1).linear (f ∘ v.sit q i x.1.2.2.1) (g ∘ v.sit q i x.1.2.2.1) _

theorem slotWeight (r : Reg) (y : Y) : (D) (v.sit q i r y) = (F) r y := rfl

theorem focusWeight (x : W) : (D) x = (F) x.1.2.2.1 (v.focus q i x) := by
  exact (congrArg (D) (v.sitFocus q i x)).symm

theorem placeAgrees (x y : Reg → Op K (Y)) (u : ∀ r, b.agrees ((F) r) (x r) (y r)) :
    b.agrees (D) (v.placeSlot q i x) (v.placeSlot q i y) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    have ht := u z.1.2.2.1
    have lo := congrArg (fun p : Op K (Y) => p.app (f ∘ v.sit q i z.1.2.2.1) (v.focus q i z)) ht.low
    have hi := congrArg (fun p : Op K (Y) => p.app (f ∘ v.sit q i z.1.2.2.1) (v.focus q i z)) ht.high
    have dn := congrArg (fun p : Op K (Y) => p.app (f ∘ v.sit q i z.1.2.2.1) (v.focus q i z)) ht.down
    have up := congrArg (fun p : Op K (Y) => p.app (f ∘ v.sit q i z.1.2.2.1) (v.focus q i z)) ht.up
    simp only [Op.mul_apply,CutAt.L,CutAt.A,Native.read,placeSlot,v.focusWeight q i low h j z] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms placeAgrees

theorem physicalClip (dst src : Nat → Fin 16) (t k : Nat) (hi : i<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) :
    b.agrees (D)
      (v.placeSlot q i (fun _ => v.restored q dst src fit a cut hi size space d t k))
      (v.placeSlot q i (fun r =>
        v.transferClip q a fit cut d i (v.slotLine i r low h j) b dst src t k)) :=
  v.placeAgrees q i b low h j _ _ (fun r =>
    v.signedClip q a fit cut d i (v.slotLine i r low h j) b dst src t k hi size space)
#print axioms physicalClip
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
variable (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Raw" => everyPatch q (K:=K) (w:=w) i
local notation "G" => v.privateLinks q a cut d i live (Raw)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "F" => c.marked v q (w:=w)
local notation "C0" => b.clips (F)

def maskedAny (j : Nat) :=
  Slices.bracket ((C0) (M Graph.Signed.g (Graph.Signed.a .forward) (I))) (fun k => (C0) (Xk Graph.Signed.g (G) k)) (count q)
    ((C0) (J Graph.Signed.g (Graph.Signed.b .forward) (O))) (Slices.pulse j 1)

open MarkLine
theorem anyClipped
    (yes : ∀ t r e, c.safe v q (Contact.spectator (v.moveKeys q (v.realTick q live t r e))))
    (j n : Nat) :
    b.agrees (F) (v.privateRun q a cut d i live j n)
      (v.maskedAny q a cut d i c b live j n) := by
  apply PaperCompact.OneTail.Rel.arms
  · apply b.clipped
    apply collect
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact mul (mul (MarkLine.stamp _) (entry _)) (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply]; exact h z hz)
  · apply b.clipped
    apply collect
    intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact mul (mul (exit _) (MarkLine.stamp _)) (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply]; exact h z hz)
  · intro k hk
    apply b.clipped
    apply collect
    intro e he
    obtain ⟨_,_,_,x,hx,eq⟩ := v.realShape q a cut d i live k hk e he
    unfold linkOp
    rw [eq]
    apply mul (mul (MarkLine.stamp _) (MarkLine.stamp _))
    cases hx with
    | rank => exact flat _
    | key => exact yes _ _ _
  · intro k
    apply b.agreesSelf
    unfold Slices.pulse
    split
    · exact by intro n x h z hz; rw [Op.one_apply]; exact h z hz
    · exact fun _ _ _ _ _ => Op.zero_apply _ _
#print axioms anyClipped
end EntryClock.Instance

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
variable {K : Type} [CommRing K] {H m w g : Nat}

abbrev Marks := Nat → Bits.Word
def put (x : Marks) : Control := (x,fun _ => false,fun _ => 0)
def chart (H m : Nat) : Codec Control where
  size := (Codec.marks H m).size
  pos := (Codec.marks H m).pos
  ok x := (Codec.marks H m).ok x.1 ∧ put x.1=x
  read i := put ((Codec.marks H m).read i)
  rank y := (Codec.marks H m).rank y.1
  valid i hi := ⟨(Codec.marks H m).valid i hi,rfl⟩
  read_rank _ hx := (congrArg put ((Codec.marks H m).read_rank _ hx.1)).trans hx.2
  rank_read _ hi := (Codec.marks H m).rank_read _ hi

def StationaryArm : Side m → Prop
  | .start .decoder | .step _ | .finish .decoder => True
  | _ => False

structure Point (m : Nat) where
  pin : V m
  arm : Side m
  distinct : ∀ j, arm = .step j → j ≠ pin.2
  allowed : StationaryArm arm

namespace Point
variable (s : Point m)
def wire : Wire m := ⟨s.pin,s.arm,s.distinct,fun _ => 0⟩

theorem pages (x : Bits.Word) : s.wire.page x = x := by
  have t := s.allowed
  funext j
  have eq : s.wire.localPage (x j) = x j := by
    simp only [Wire.localPage,wire]
    cases he : s.arm with
    | step => rfl
    | start _ => rfl
    | finish u => cases u <;> simp [he,StationaryArm] at t <;> rfl
  rw [Wire.page,eq,ite_self]

theorem closed (hi : s.pin.1<H) (x : Control) (h : (chart H m).ok x) :
    (chart H m).ok (s.wire.move x) := by
  have t : (Codec.marks H m).ok (s.wire.ink x.1) := by
    have e := congrArg Prod.fst (s.wire.head_src (K:=Int) x)
    rw [← show _ = s.wire.ink x.1 from e]
    simp only [Wire.head,wire]
    cases s.arm with
    | step j => exact Codec.mark_ok (s.pin.1,j) hi (Codec.mark_ok _ hi h.1)
    | start u => exact Codec.mark_ok _ hi h.1
    | finish u => cases u <;> exact Codec.mark_ok _ hi h.1
  refine ⟨t,?_⟩
  have h₂ : (put x.1).2=x.2 := congrArg Prod.snd h.2
  simp only [Wire.move,s.pages]
  have e : s.wire.shift x.2.2 = x.2.2 := by funext i;simp [Wire.shift,wire]
  rw [e]
  exact Prod.ext rfl h₂

#print axioms closed
end Point
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
variable {K : Type} [CommRing K] {H m w g N : Nat}

structure Edge (K : Type) (m : Nat) where
  atPt : Point m
  job : Job K
  start : Nat

namespace Edge
def arc (e : Edge K m) : Arc K Control :=
  ⟨e.atPt.wire.move,e.job.slot,fun x => (e.atPt.wire.head : Line K).c x * e.job.scalar,
    fun _ => e.start⟩

def home (e : Edge K m) := e.atPt.pin.1

def filler (hm : 2≤m) : Edge K m :=
  ⟨⟨(0,⟨0,by omega⟩),.start .decoder,by simp,True.intro⟩,⟨.idle,0⟩,0⟩
end Edge

structure Tile (K : Type) (H m g w N : Nat) where
  list : List (Edge K m)
  cap : list.length ≤ N
  fits : ∀ e ∈ list, e.home < H ∧ e.start + w ≤ g
  distinct : (list.map Edge.home).Nodup

namespace Tile
variable (t : Tile K H m g w N) (hm : 2≤m)
def get (i : Nat) := if h : i<t.list.length then t.list[i] else Edge.filler hm
theorem exactIdx {i : Nat} (h : i<t.list.length) : t.get hm i = t.list[i] := dite_eq_left h

theorem present {i : Nat} (h : i<t.list.length) : t.get hm i ∈ t.list := by
  rw [t.exactIdx hm h]
  exact List.getElem_mem h

def wiring (i : Nat) := (t.get hm i).atPt.wire

theorem apart {i j : Nat} (hi : i<t.list.length) (hj : j<t.list.length) (ne : i≠j) :
    (t.wiring hm i).atHome.1 ≠ (t.wiring hm j).atHome.1 := by
  have distinct := List.pairwise_iff_getElem.mp t.distinct
  have d (i j : Nat) (hi : i<t.list.length) (hj : j<t.list.length) (lt : i<j) :
      t.list[i].home ≠ t.list[j].home := by
    have v := distinct i j (by simp [hi]) (by simp [hj]) lt
    rw [List.getElem_map,List.getElem_map] at v; exact v
  change (t.get hm i).home ≠ (t.get hm j).home
  rw [t.exactIdx hm hi,t.exactIdx hm hj]
  by_cases h : i<j
  · exact d _ _ hi hj h
  exact Ne.symm (d _ _ hj hi (by omega))

theorem room : Wire.Room (chart H m) t.list.length (t.wiring hm) where
  two := hm
  separate _ hi _ hj h := t.apart hm hi hj h
  keep i hi _ h := (t.get hm i).atPt.closed (t.fits _ (t.present hm hi)).1 _ h
  free i hi x h := ⟨Codec.mark_ok ((t.wiring hm i).partner hm) (t.fits _ (t.present hm hi)).1 h.1,
    Prod.ext rfl (show (put x.1).2 = x.2 from congrArg Prod.snd h.2)⟩

def cluster : Cluster (chart H m) K g w N where
  n := t.list.length
  cap := t.cap
  e i := (t.get hm i).arc
  p := (t.room hm).main
  q := (t.room hm).spare
  move _ _ _ _ _ := rfl
  room _ hi _ _ := (t.fits _ (t.present hm hi)).2
  fixed _ _ _ _ _ _ := rfl
  other i hi x _ j hj h := by
    have s := t.apart hm hj hi h
    exact congrArg (· * _) ((t.wiring hm j).head_weight (K:=K) x ((t.wiring hm i).move x)
      (by simp [Wire.move,Wire.ink,s]) (by simp [Wire.move,Wire.page,s]))

theorem arcs : (t.cluster hm).issues = t.list.map Edge.arc := by
  change (List.range t.list.length).map (fun i => (t.get hm i).arc) = _
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  have u := List.length_map _ ▸ hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range,t.exactIdx hm u]

#print axioms cluster
#print axioms arcs
end Tile
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
variable {K : Type} [CommRing K] {H m w g N : Nat}

namespace Tile
variable (t : Tile K H m g w N)
def take (s : Slot) : Tile K H m g w N where
  list := t.list.filter fun e => decide (e.job.slot=s)
  cap := Nat.le_trans (List.length_filter_le _ _) t.cap
  fits _ h := t.fits _ (List.mem_filter.mp h).1
  distinct := t.distinct.sublist ((List.filter_sublist (l:=t.list)).map Edge.home)

theorem portion (s : Slot) :
    (t.take s).list.map Edge.arc = select (t.list.map Edge.arc) s := by
  simp only [take,select,List.filter_map,Function.comp_def,Edge.arc];rfl

end Tile

variable (hm : 2≤m) (ts : List (Tile K H m g w N))
def entries := ts.flatMap (fun t => t.list.map Edge.arc)
def slices (s : Slot) := ts.map (fun t => (t.take s).cluster hm)
theorem records (s : Slot) :
    (slices hm ts s).flatMap Cluster.issues = select (entries ts) s := by
  unfold slices entries select
  rw [List.flatMap_map,List.filter_flatMap]
  simp only [Tile.arcs,Tile.portion,select]

def cover (back : Bool) : Plan (chart H m) K g w N (entries ts) back where
  parts := slices hm ts
  raw := slices hm ts .idle ++ slices hm ts .middle
  ok j _ := List.Perm.of_eq (records hm ts j)
  rest := List.Perm.of_eq (by rw [List.flatMap_append,records,records,bareList])

theorem population (back : Bool) :
    (cover hm ts back).count = ((use back).length + 2) * ts.length := by
  have rep (ls : List Slot) :
      (ls.map (fun j => (slices hm ts j).length)).sum = ls.length*ts.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp only [slices,List.length_map]
  unfold Plan.count
  simp only [cover,List.length_append,rep,Nat.add_mul,Nat.two_mul]
  simp only [slices,List.length_map,Nat.add_comm]
#print axioms cover
#print axioms population
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
variable {K : Type} [CommRing K] {H m w g N : Nat}

def scale (t : Job K) (b : K) : Job K := ⟨t.slot,b*t.scalar⟩
theorem raw_scale (t : Job K) (b : K) (g k w : Nat) :
    (scale t b).raw g k w = Op.scalar b * t.raw g k w := by
  apply Op.point;intro f x
  cases h : t.slot <;>
    simp only [scale,Job.raw,h,Op.mul_apply,Op.scalar_apply,shifted,row,mul_assoc]

theorem flankScale {i w : Nat} {p : KeySpace.A K w} (hp : Built i p)
    (j : Nat) (b : K) :
    Sk w i j * p * Op.scalar b = Op.scalar b * (Sk w i j * p) := by
  have e : (Sk w i j : KeySpace.A K w) * Op.scalar b = Op.scalar b * Sk w i j := by
    apply Op.point;rintro x ⟨u,d⟩
    simp only [Op.mul_apply,applyS,Op.scalar_apply]
  rw [mul_assoc,pass hp,← mul_assoc,e,mul_assoc]

theorem box_scale (t : Job K) (b c : K) (g k w : Nat) :
    (scale t b).box g k w c = Op.scalar b * t.box g k w c := by
  unfold Job.box
  dsimp only
  rw [raw_scale]
  have e : (scale t b).slot=t.slot := rfl
  rw [e]
  cases t.slot with
  | idle => rfl
  | middle => rfl
  | ordinary i j =>
    simp only [sandwich]
    rw [← mul_assoc _ (Op.scalar b),flankScale (Built.key ..)]
    simp only [mul_assoc]
  | marked j =>
    simp only [sandwich]
    rw [← mul_assoc _ (Op.scalar b),flankScale (builtQ ..)]
    simp only [mul_assoc]

namespace Edge
variable (e : Edge K m)
theorem weight (x : Control) :
    (e.atPt.wire.head : Line K).c x = (e.atPt.wire.head : Line K).c (put x.1) := by
  have h := e.atPt.allowed
  simp only [Wire.head,Point.wire]
  cases hs : e.atPt.arm with
  | step => rfl
  | start u => cases u <;> simp [hs,StationaryArm] at h <;> rfl
  | finish u => cases u <;> simp [hs,StationaryArm] at h <;> rfl

theorem exactWire (x : Control) :
    e.atPt.wire.move x = (((e.atPt.wire.head : Line K).src x).1,x.2) := by
  rw [Wire.head_src]
  simp only [Wire.move,e.atPt.pages]
  have z : e.atPt.wire.shift x.2.2 = x.2.2 := by
    funext i;simp [Wire.shift,Point.wire]
  rw [z]

theorem entry (c : K) (g w : Nat) (f : Control × Place w → K) (x : Control) (u : Place w) :
    (e.arc.done c g w).app f (x,u) =
      (e.atPt.wire.head : Line K).c x *
      (e.job.box g e.start w c).app (fun t => f ((e.atPt.wire.head : Line K).src x,t)) u := by
  change ((scale e.job ((e.atPt.wire.head : Line K).c x)).box g e.start w c).app
    (fun t => f (e.atPt.wire.move x,t)) u = _
  rw [box_scale,Op.mul_apply,Op.scalar_apply,e.exactWire,Wire.head_src,e.atPt.pages]

#print axioms entry
end Edge
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
open OccupiedCube OccupiedCube.Substitute
variable {K : Type} [CommRing K] {H m w g N : Nat}
  (hm : 2≤m) (ts : List (Tile K H m g w N))
  (p : Twin.Use g w (Twin.outer (chart H m) w).size)
  (z : Twin.Source (chart H m) w) (s : Scalars K) (back : Bool)
theorem live (h : ∀ t ∈ ts, ∀ e ∈ t.list, on back e.job.slot = true ∧ e.job.slot ∈ Slot.catalogue)
    (a : Arc K Control) (ha : a ∈ entries ts) :
    on back a.slot = true ∧ a.slot ∈ Slot.catalogue := by
  obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp u
  exact h _ ht _ he
def emit := (cover hm ts back).stage p z s
theorem action (h : ∀ t ∈ ts, ∀ e ∈ t.list, on back e.job.slot = true ∧ e.job.slot ∈ Slot.catalogue)
    {x : Port.Bank K} {F : Twin.Signal Control K w} (input : Twin.Slot.Matches z (2*g) x F) :
    Twin.Slot.Matches z (2*g) ((emit hm ts p z s back).eval s.c x)
      (lift (total (Arc.done s.c g w) (entries ts)) F) :=
  (cover hm ts back).correct p z s (fun a ha => (live ts back h a ha).1)
    (fun a ha => (live ts back h a ha).2) input

theorem paid (J : Nat) (rate : Nat → Nat) :
    let t := if back then 16 else 136
    let V := Twin.volume (chart H m) w
    let b := emit hm ts p z s back
    b.fee ≤ effort N t ((t+2) * ts.length) * V ∧
    b.cost J rate = (if back then 32 else 272) * (J*V*rate w) := by
  have r := (cover hm ts back).costs p z s J rate
  rw [population] at r
  have a : (use back).length = if back then 16 else 136 := by
    cases back
    · exact sizes.1
    · exact sizes.2
  rw [a] at r
  exact r
theorem volume :
    Twin.volume (chart H m) w = (2^m)^H * (Chirp.M w)^17 := by
  rw [← Twin.size]
  change (Codec.marks H m).size * (Twin.digits w 17).size = _
  simp only [Codec.marks,Twin.digits,Codec.bank_size,Codec.word]
  rfl
#print axioms action
#print axioms paid
#print axioms volume
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
variable {K : Type} {H m w g N : Nat}
abbrev Family (K : Type) (m : Nat) := Nat → List (Edge K m)
def front (ids : List Nat) (f : Family K m) := ids.filterMap fun i => (f i).head?
def dropOne (f : Family K m) : Family K m := fun i => (f i).tail

theorem unzip (ids : List Nat) (f : Family K m) :
    (front ids f ++ ids.flatMap (dropOne f)).Perm (ids.flatMap f) := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    cases h : f i with
    | nil => simpa [front,dropOne,h] using ih
    | cons e l =>
      simp only [dropOne,h,List.tail_cons,List.cons_append,front,List.filterMap_cons,List.head?_cons] at *
      apply List.Perm.cons
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans (by
        rw [List.append_assoc];exact ih.append_left l)

structure GridRows (K : Type) (m H g w N : Nat) where
  ids : List Nat
  f : Family K m
  diff : ids.Nodup
  cap : ids.length ≤ N
  legal : ∀ i ∈ ids, ∀ e ∈ f i, e.home=i ∧ i<H ∧ e.start+w ≤ g

namespace GridRows
variable (r : GridRows K m H g w N)
theorem subset : List.Sublist ((front r.ids r.f).map Edge.home) r.ids := by
  suffices ∀ ys : List Nat, (∀ i ∈ ys, i ∈ r.ids) → List.Sublist ((front ys r.f).map Edge.home) ys from
    this _ fun _ h => h
  intro ys
  induction ys with
  | nil => intros;exact .slnil
  | cons i ys ih =>
    intro h
    have u := ih (fun _ z => h _ (List.mem_cons_of_mem _ z))
    cases v : r.f i with
    | nil => simpa [front,v] using u.cons i
    | cons e es =>
      have a := (r.legal i (h i List.mem_cons_self) e (by rw [v];exact List.mem_cons_self)).1
      simpa [front,v,a] using u.cons_cons i

def tile : Tile K H m g w N where
  list := front r.ids r.f
  cap := Nat.le_trans (List.length_filterMap_le ..) r.cap
  distinct := r.diff.sublist r.subset
  fits e h := by
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp h
    have p : e ∈ r.f i := by
      cases eq : r.f i <;> simp [eq] at he
      simp [← he]
    obtain ⟨a,b,c⟩ := r.legal _ hi _ p
    exact ⟨a.symm ▸ b,c⟩

def next : GridRows K m H g w N :=
  { r with f := dropOne r.f
           legal := fun _ hi _ he => r.legal _ hi _ (List.mem_of_mem_tail he) }

#print axioms tile
end GridRows
end EntryClock.Contact.Phase.Static

namespace EntryClock.Contact.Phase.Static.GridRows
open Lean.Grind Graph Graph.Paths Graph.Signed KeySpace
variable {K : Type} {H m w g N : Nat}
  (r : GridRows K m H g w N)

def split : GridRows K m H g w N → Nat → List (Tile K H m g w N)
  | _,0 => []
  | u,n+1 => u.tile :: split u.next n

theorem length (n : Nat) : (split r n).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [split,List.length_cons,ih]

def Legal (n : Nat) := ∀ i ∈ r.ids, (r.f i).length ≤ n

theorem permute {n : Nat} (h : r.Legal n) :
    ((split r n).flatMap Tile.list).Perm (r.ids.flatMap r.f) := by
  induction n generalizing r with
  | zero =>
    have e : r.ids.flatMap r.f = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
      exact Nat.not_lt_of_ge (h i hi) (List.length_pos_of_mem hx)
    rw [e];exact .nil
  | succ n ih =>
    rw [split,List.flatMap_cons]
    have t : r.next.Legal n := by
      intro i hi
      have v := h i hi
      change (r.f i).tail.length ≤ n
      rw [List.length_tail];omega
    exact ((ih r.next t).append_left _).trans (unzip _ _)

variable [CommRing K]
def arcs := (r.ids.flatMap r.f).map Edge.arc

theorem matchArcs {n : Nat} (h : r.Legal n) :
    (entries (split r n)).Perm r.arcs := by
  simpa only [entries,arcs,List.map_flatMap] using (r.permute h).map Edge.arc
#print axioms matchArcs
end EntryClock.Contact.Phase.Static.GridRows

namespace EntryClock.Contact.Phase.Static.GridRows
open Lean.Grind Graph Graph.Paths Graph.Signed KeySpace OccupiedCube OccupiedCube.Substitute
variable {K : Type} [CommRing K] {H m w g N : Nat}
  (r : GridRows K m H g w N) (hm : 2≤m)
  (p : Twin.Use g w (Twin.outer (chart H m) w).size)
  (z : Twin.Source (chart H m) w) (s : Scalars K) (back : Bool)

theorem sumPerm {X : Type} (D : X → Op K (Control × Place w)) {xs ys : List X}
    (h : xs.Perm ys) : total D xs = total D ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; grind
  | trans _ _ i j => exact i.trans j

def built (n : Nat) := emit hm (split r n) p z s back

theorem exactRead {n : Nat} (h : r.Legal n)
    (ok : ∀ i ∈ r.ids, ∀ e ∈ r.f i, on back e.job.slot = true ∧ e.job.slot ∈ Slot.catalogue)
    {x : Port.Bank K} {F : Twin.Signal Control K w} (input : Twin.Slot.Matches z (2*g) x F) :
    Twin.Slot.Matches z (2*g) ((r.built hm p z s back n).eval s.c x)
      (lift (total (Arc.done s.c g w) r.arcs) F) := by
  rw [← sumPerm _ (r.matchArcs h)]
  apply action _ _ _ _ _ _ _ input
  intro t ht e he
  have e1 := (r.permute h).mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,he⟩)
  obtain ⟨i,hi,he'⟩ := List.mem_flatMap.mp e1
  exact ok i hi e he'

theorem price (n J : Nat) (rate : Nat → Nat) :
    let t := if back then 16 else 136
    let V := (2^m)^H * (Chirp.M w)^17
    let b := r.built hm p z s back n
    b.fee ≤ effort N t ((t+2) * n) * V ∧
    b.cost J rate = (if back then 32 else 272) * (J*V*rate w) := by
  simpa only [length,volume,built] using paid hm (split r n) p z s back J rate

#print axioms exactRead
#print axioms price
end EntryClock.Contact.Phase.Static.GridRows

namespace EntryClock.Contact.Phase.Static
open Lean.Grind Graph Graph.Paths Graph.Signed Graph.Signed.Stationary.Grid KeySpace
open KeySpace.Contact
variable {K : Type} [CommRing K] {H m w g N : Nat}
theorem roomAt {i j B : Nat} (small : i<H)
    (cap : w * (H*2^(2*B+64*m)) ≤ g) (h : j<2^(2*B+64*m)) :
    Instance.origin m B w i j+w ≤ g := by
  unfold Instance.origin
  rw [←Nat.mul_succ]
  apply Nat.le_trans _ cap
  apply Nat.mul_le_mul_left
  have b := Nat.mul_le_mul_right (2^(2*B+64*m)) small
  rw [Nat.succ_mul] at b
  omega

def boundedAt (m B w i j : Nat) := Instance.origin m B w i (j % 2^(2*B+64*m))
theorem allocation {i B : Nat} (small : i<H) (cap : w*(H*2^(2*B+64*m))≤g) (j : Nat) :
    boundedAt m B w i j + w ≤ g :=
  roomAt small cap (Nat.mod_lt _ (Nat.pow_pos (by decide)))

def marker (i : Nat) (src dst : Fin m) (h : src.val < dst.val) : Point m :=
  ⟨(i,dst),.step src,by intro x hx;cases hx;exact fun u => Nat.ne_of_lt h (congrArg Fin.val u),
    True.intro⟩
def stableJob (x : Tick K) (enabled : Bool) : Job K :=
  if enabled then Job.last x else ⟨.idle,0⟩
theorem allowed (x : Tick K) (enabled : Bool) :
    on true (stableJob x enabled).slot = true ∧ (stableJob x enabled).slot ∈ Slot.catalogue := by
  cases enabled
  · exact ⟨rfl,List.mem_cons_self⟩
  · exact ⟨(tick x).2,Slot.endJob x⟩

theorem response (x : Tick K) (enabled : Bool) (c : K) (fit : w≤g) :
    (stableJob x enabled).box g x.leaf w c = if enabled then x.r g w c else 0 := by
  cases enabled
  · apply Op.point;intro f z
    simp only [stableJob,Job.box,Job.raw,Op.scalar_apply,Bool.false_eq_true,ite_false,
      Op.zero_apply,Semiring.zero_mul]
  · exact Job.back x c fit

#print axioms allocation
#print axioms response
end EntryClock.Contact.Phase.Static

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def alignedDigit (b i : Nat) (r : Trailer q) : Bool :=
  match fragment b r.2.2.val with
  | none => true
  | some u => decide (u=Patch.digit (2^b) i (r.1.val-1))

def owns (i : Nat) (d : Deck q) :=
  decide (∀ j : Fin q.B, alignedDigit q.b i (pairAt d (fun _ => 0) j)=true)

theorem passIff (b i c : Nat) (l : Patch.Blocks) :
    Patch.Pass (2^b) i c l (c+Patch.flags l) ↔
    ∀ j, ∀ hj : j<l.length, ∀ x, l[j]=some x →
      x=Patch.digit (2^b) i (c+Patch.flags (l.take j)) := by
  induction l generalizing c with
  | nil =>
    exact ⟨fun _ => by simp,fun _ => .done _⟩
  | cons u l ih =>
    cases u with
    | none =>
      constructor
      · intro p j hj x e
        cases p with
        | ordinary h =>
          cases j with
          | zero => contradiction
          | succ j => exact (ih c).mp h j (Nat.lt_of_succ_lt_succ hj) x e
      · intro h
        exact .ordinary ((ih c).mpr (fun j hj => h (j+1) (Nat.succ_lt_succ hj)))
    | some v =>
      have eq : c+Patch.flags (some v::l)=c+1+Patch.flags l := by rw [Patch.flags];omega
      rw [eq]
      constructor
      · intro p j hj x e
        generalize hg : c+1+Patch.flags l = n at p
        cases p with
        | marked h =>
          rw [←hg] at h
          cases j with
          | zero => exact (Option.some.inj e).symm
          | succ j =>
            rw [List.take_succ_cons,Patch.flags,show c+(Patch.flags (l.take j)+1)=c+1+Patch.flags (l.take j) by omega]
            exact (ih _).mp h j (Nat.lt_of_succ_lt_succ hj) x e
      · intro h
        have a : v=Patch.digit (2^b) i c := h 0 (Nat.succ_pos _) v rfl
        subst v
        apply Patch.Pass.marked
        apply (ih _).mpr
        intro j hj x e
        have k := h (j+1) (Nat.succ_lt_succ hj) x e
        rw [List.take_succ_cons,Patch.flags,show c+(Patch.flags (l.take j)+1)=c+1+Patch.flags (l.take j) by omega] at k
        exact k
#print axioms passIff
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

def Deck.frags (d : Deck q) := d.data.map (fragment q.b)
theorem perDigit (j : Fin q.B) (src : Nat → Fin 16) :
    alignedDigit q.b i (pairAt d src j)=true ↔
      ∀ x, fragment q.b (d.chosen j).val=some x →
        x=Patch.digit (2^q.b) i (Patch.flags (d.frags.take j.val)) := by
  simp only [alignedDigit,pairAt,d.recount,Deck.frags,←List.map_take]
  cases h : fragment q.b (d.chosen j).val with
  | none => simp
  | some x =>
    simp only [Option.isSome_some,Bool.toNat_true,Nat.add_sub_cancel,Option.some.injEq]
    change decide (_=_)=true ↔ _
    simp [Deck.tally]

theorem authentic :
    owns i d=true ↔ Patch.Pass (2^q.b) i 0 d.frags (Patch.flags d.frags) := by
  have l : d.frags.length=q.B := by simp [Deck.frags,d.size]
  have a := passIff q.b i 0 d.frags
  simp only [Nat.zero_add] at a
  rw [a,owns]
  constructor
  · intro p j hj x e
    let u : Fin q.B := ⟨j,by omega⟩
    apply (perDigit ..).mp (_root_.of_decide_eq_true p u) x
    simp only [Deck.frags,List.getElem_map] at e;exact e
  · intro p
    apply _root_.decide_eq_true
    intro j
    apply (perDigit ..).mpr
    intro x e
    apply p j.val (by omega)
    simp only [Deck.frags,List.getElem_map]
    exact e

theorem oneHome {j H : Nat} (a : owns i d=true) (b : owns j d=true)
    (hi : i<2^H) (hj : j<2^H) (size : 64*H≤q.D)
    (many : q.threshold ≤ Patch.flags d.frags) : i=j :=
  (Patch.clock_matching (authentic.mp a) (authentic.mp b)
    hi hj (Nat.le_refl _) size q.pos (by rw [cap_eq];exact many)).2.1
#print axioms oneHome
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem acceptedOwner {H : Nat} (h : History q H i ys) (e : verify i ys d=true) :
    owns i d=true ∧ (Patch.flags d.frags=0 ∨ q.threshold≤Patch.flags d.frags) := by
  obtain ⟨m,g⟩ := (validDeck_iff h d).mp ((verify_iff h d).mp e)
  have count : Patch.flags d.frags = Threshold.flags d.masks := by
    have t := (h.route m).2.2.1
    have r := congrArg Deck.data g
    unfold Deck.frags
    rw [←r];exact t
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨mem,keep⟩ := List.mem_filter.mp m
  obtain ⟨c,ok,_⟩ := selected_blocks h.full ((Threshold.tuples_exact ..).mp mem) (legalEnough keep)
  have l : (select ys d.masks.flatten).length + ([] : List (Fin 16)).length = 64*q.b*q.B :=
    (selection c).1.trans h.full
  have j := (Record.full i (select_walk c a) l (by simpa [padded] using ok)).1
  refine ⟨authentic.mpr ?_,?_⟩
  · unfold Deck.frags
    rw [←congrArg Deck.data g];exact j
  · rw [count]
    simp only [Threshold.keep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
    exact keep.imp_right And.left

theorem perTime (dst : Nat → Fin 16) :
    owns i d=true ↔ ∀ t : Fin (Shared.ticks q), alignedDigit q.b i
      (pairAt d dst ⟨t.val/pitch q,q.blockFits t.isLt⟩)=true := by
  constructor
  · intro e t
    exact _root_.of_decide_eq_true e ⟨t.val/pitch q,q.blockFits t.isLt⟩
  · intro f
    apply _root_.decide_eq_true
    intro j
    let t : Fin (Shared.ticks q) := ⟨_,blockStarts q j⟩
    have a : (⟨_,q.blockFits t.isLt⟩ : Fin q.B)=j :=
      Fin.ext (Nat.mul_div_cancel _ (show 0<pitch q by unfold pitch;have := q.pos;omega))
    have h := f t
    rw [a] at h;exact h
#print axioms acceptedOwner
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def nullPiece (K : Type) [CommRing K] (w : Nat) : Piece K w :=
  ⟨0,0,0,.single (i:=0) .zero,.single (i:=0) .zero,.single (i:=0) .zero⟩
def inputGate (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
    (x : Addr) : Piece K w :=
  if alignedDigit q.b i r then v.frontKey q fit i t r e x else nullPiece K w

theorem deadGate (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
    (h : alignedDigit q.b i r ≠ true) :
    v.realTick q (v.inputGate q fit i) t r e=0 := by
  apply Op.point
  intro f a
  simp only [realTick,Private.pull,inputGate,ite_eq_right h,nullPiece,bankAt,Op.zero_apply]

theorem inputSwap (a i : Nat) :
    v.realSwap q a (v.inputGate q fit i) := by
  intro t u ne r s e he f hf
  by_cases g : alignedDigit q.b i r=true
  · by_cases k : alignedDigit q.b i s=true
    · have h := v.frontSwap q a i fit t u ne r s e he f hf
      simp only [realTick,inputGate,g,k,ite_true];exact h
    · rw [v.deadGate q fit i u s f k,zero_mul,mul_zero]
  · rw [v.deadGate q fit i t r e g,zero_mul,mul_zero]

theorem ownerAt :
    owns i z=true ↔ ∀ t : Fin (Shared.ticks q), alignedDigit q.b i
      (((B).vertex (Shared.tick q t)).2)=true := by
  simp only [Book.beforeTick]
  exact perTime src
#print axioms inputSwap
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

local notation "In" => v.activeKey q (B) (v.inputGate q fit i)
theorem vanished (t : Fin (Shared.ticks q))
    (bad : alignedDigit q.b i (((B).vertex (Shared.tick q t)).2) ≠ true)
    (n : Nat) (p : v.Journey) (a : Nat) (h : p ∈ v.route q a n)
    (hn : n ≤ Shared.ticks q) (lt : t.val<n) :
    v.privateScore q (In) n p=0 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,h0,r⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have g : n < Shared.ticks q := hn
      rw [privateScore,dite_eq_left g]
      by_cases x : t.val=n
      · subst n
        change v.realTick q (v.inputGate q fit i) t (((B).vertex (Shared.tick q t)).2) e * _ = _
        rw [v.deadGate q fit i _ _ _ bad,zero_mul]
      · rw [ih _ h0 (Nat.le_of_lt g) (by omega),mul_zero]
    · contradiction
include h in
theorem routeScore :
    v.privateScore q (In) (Shared.ticks q) p =
      if owns i z then v.privateScore q (F) (Shared.ticks q) p else 0 := by
  split
  · next e =>
    have g := (ownerAt (K:=K) (w:=w) q src (i:=i) z).mp e
    have eq : (In)=(F) := by
      funext t e x
      rw [activeKey,inputGate,ite_eq_left (g t)]
      rfl
    rw [eq]
  · next e =>
    obtain ⟨t,k⟩ := Classical.not_forall.mp (mt (ownerAt (K:=K) (w:=w) q src (i:=i) z).mpr e)
    exact v.vanished q src fit z _ k _ p a h (Nat.le_refl _) t.isLt
#print axioms routeScore
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def emitFrom (i j : Nat) :=
  v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
    (v.privateRun q a cut d i (v.inputGate q fit i) j (Shared.count q+j)))
theorem isolate (j : Nat) :
    v.selector q z * (v.emitFrom q a fit cut d i j * v.column q src) =
    if owns i z then v.selector q z * (v.sendAll q a fit cut d i j * v.column q src) else 0 := by
  have first : v.selector q z * (v.emitFrom q a fit cut d i j * v.column q src) =
      v.nativeLaunch q a cut d (B) (v.inputGate q fit i) j := by
    rw [column,sameCut,nativeLaunch,←mul_assoc];rfl
  rw [first,rightEdge,←v.extractCenterRank q a src fit cut d z,
    v.launched q a cut d _ _ (v.inputSwap q fit a i),
    v.launched q a cut d _ _ (v.frontSwap q a i fit)]
  have eq := Ghost.sameSum (v.route q a (Shared.ticks q)) _ _
    (fun p h => v.routeScore q a src fit (i:=i) p h z)
  rw [eq]
  split
  · next h => rfl
  · next h =>
    simp only [Threshold.zeroes]
    rw [Private.finish,show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]
#print axioms isolate
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "R" => bookOf q (K:=K) (w:=w) i z dst

def outputGate (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) :=
  if alignedDigit q.b i r then v.screened q fit i t r else nullPiece K w
def receiveAt (i k : Nat) :=
  Private.pull (id : Addr → Addr) (fun _ =>
    decoderAll q d i (v.outputGate q fit i) v.half k)
theorem routeReturn (k : Nat) :
    letI := Classical.propDecidable
    v.column q dst * v.receiveAt q fit d i k * v.selector q z =
      if owns i z then v.reverseRun q dst fit d i k * v.selector q z else 0 := by
  have f : frontPart z.chosen q.B = (tailPart z.chosen 0 : Endo K q w) := by
    apply Op.point
    intro f y
    simp only [tailPart,frontPart,shutter]
    split <;>split
    · rfl
    · next h g => exact False.elim (g (fun j _ => h j j.isLt))
    · next h g => exact False.elim (h (fun j _ => g j (Nat.zero_le _)))
    · rfl
  simp only [reverseRun,receiveAt,column,selector,Private.comp,mul_assoc]
  simp only [f]

  have eq (u : Fin (Shared.ticks q) → Trailer q → Piece K w) :
      Contact.spectator (frontPart (shortRank q dst) q.B) *
        (decoderAll q d i u v.half k * Contact.spectator (tailPart z.chosen 0)) =
      (rebook q (R) u).lead d .decoder v.half k :=
    decoderColumn q d (R) _ _ v.hh k
  simp only [eq]
  split
  · next p =>
    have good := (ownerAt (K:=K) (w:=w) q dst (i:=i) z).mp p
    have eq' : rebook q (R) (v.outputGate q fit i) = rebook q (R) (v.screened q fit i) := by
      unfold rebook;congr 1
      funext t;rw [outputGate,ite_eq_left (good t)]
    rw [eq'];rfl
  · next p =>
    have bad := mt (ownerAt (K:=K) (w:=w) q dst (i:=i) z).mpr p
    obtain ⟨t,h⟩ := Classical.not_forall.mp bad
    let r := rebook q (R) (v.outputGate q fit i)
    have stop : r.port .decoder t=0 := by
      simp only [Book.port,r,rebook,outputGate,ite_eq_right h,nullPiece]
      apply Op.point;intros;simp only [widen,bankAt,Op.zero_apply]
    have g := hitZero _ t stop _ t.isLt
    rw [r.normalized d _ _ v.hh,r.completed,g,mul_zero]
    have zero : Contact.spectator (0 : Endo K q w) = 0 := rfl
    rw [zero,mul_zero]
    rfl
#print axioms routeReturn
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable {q : Plan} {i : Nat} {ys zs : Record.Tape q.b} {d : Deck q}

theorem blank (l : List (Threshold.Block Nat)) :
    ∃ ms, Threshold.matchAll l ms ∧ Threshold.flags ms=0 := by
  have zero (f : Threshold.Block Nat) : ∃ m, Threshold.compatible f m ∧ Threshold.marks m=0 := by
    induction f with
    | nil => exact ⟨[],trivial,rfl⟩
    | cons x xs ih =>
      obtain ⟨m,h,c⟩ := ih
      exact ⟨false::m,h,c⟩
  induction l with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons b bs ih =>
    obtain ⟨m,h,c⟩ := zero b
    obtain ⟨ms,e,z⟩ := ih
    exact ⟨m::ms,⟨h,e⟩,by rw [Threshold.flags,ite_eq_left c,z]⟩

theorem present (ys : Record.Tape q.b) :
    ∃ ms ∈ admitted q ys, Threshold.flags ms=0 := by
  obtain ⟨ms,e,z⟩ := blank (signals q.B ys)
  exact ⟨ms,List.mem_filter.mpr ⟨(Threshold.tuples_exact ..).mpr e,by simp [Threshold.keep,z]⟩,z⟩

theorem ordinaryFlags (dst : Nat → Fin 16) (f : d.chosen=shortRank q dst) :
    Patch.flags d.frags=0 := by
  have e : ∀ x ∈ d.frags,x=none := by
    intro x h
    obtain ⟨n,r,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,l,eq⟩ := List.mem_iff_getElem.mp r
    have j0 : j<q.B := by rw [←d.size];exact l
    have p := congrArg Fin.val (congrFun f ⟨j,j0⟩)
    have b : n<offset q.b := by
      rw [←eq];exact Nat.lt_of_le_of_lt (Nat.le_of_eq p) (ordinary q dst j).isLt
    rw [fragment,ite_eq_left b]
  generalize d.frags=x at *
  induction x with
  | nil => rfl
  | cons p ps ih =>
    rw [e p List.mem_cons_self,Patch.flags]
    exact ih (fun z h => e z (List.mem_cons_of_mem _ h))
#print axioms ordinaryFlags
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

include hi size space h cut in
theorem ordinaryTest (none : Patch.flags z.frags=0) :
    verify i (T) z=true ↔ z.chosen=shortRank q dst := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  rw [verify_iff hist,validDeck_iff hist]
  constructor
  · rintro ⟨m,e⟩
    have p0 := (hist.route m).2.2.1
    have g : Threshold.flags z.masks=0 := by
      rw [←p0]
      unfold Deck.frags at none;rw [←congrArg Deck.data e] at none
      exact none
    rw [←e]
    exact v.unflagged q a dst dst (w:=1) (g:=1) (Nat.le_refl _) (Packet.low v.bits 0)
      cut hi size space p h _ m g
  · intro eq
    obtain ⟨ms,m,h0⟩ := present (q:=q) (T)
    have e : (issued hist m).chosen=shortRank q dst :=
      v.unflagged q a dst dst (w:=1) (g:=1) (Nat.le_refl _) (Packet.low v.bits 0)
        cut hi size space p h _ m h0
    have e0 : z=issued hist m := by
      rw [←fromChosen q z,eq,← e,fromChosen]
    subst z
    rw [inverse hist m]
    exact ⟨m,rfl⟩
#print axioms ordinaryTest
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

include hi size space h cut in
theorem idlePrice (eq : z.chosen=shortRank q dst) : v.backBill q dst fit i z=1 := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  obtain ⟨ms,m,g0⟩ := present (q:=q) (T)
  have e : (issued hist m).chosen=shortRank q dst :=
    v.unflagged q a dst dst fit (Packet.low v.bits 0) cut hi size space p h _ m g0
  have e0 : z=issued hist m := by
    rw [←fromChosen q z,eq,← e,fromChosen]
  subst z
  let o := Packet.low v.bits 0
  let b := v.packet q a dst dst fit o cut hi size space p h ms m dst
  have obs := v.actualRead q a dst dst fit o cut hi size space p h ms m
  have idle : Piece.run Piece.r 0 (v.parts q dst dst fit o i p ms)=1 ∧
      Piece.run Piece.m 0 (v.parts q dst dst fit o i p ms)=1 :=
    Ghost.noReturn _ _ _ _ (Line.noPick g0)
  have er (s : Piece K w → KeySpace.A K w) :
      v.perBlock q fit i (erase b) s=v.perBlock q fit i b s := by
    simp only [perBlock,rebook,eraseAt]
  change Private.pull id (fun _ => (issued hist m).scale (All K w) *
    (v.perBlock q fit i (erase b) Piece.r * v.perBlock q fit i (erase b) Piece.m))=_
  rw [exactInvoice hist m,Threshold.lambda,ite_eq_left g0,er,er]
  unfold b
  rw [v.onePass q a dst dst fit o cut hi size space p h ms m Piece.r (fun t => (obs t).2),
    v.onePass q a dst dst fit o cut hi size space p h ms m Piece.m (fun t => (obs t).1),
    idle.1,idle.2,one_mul,one_mul]
  rfl
#print axioms idlePrice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p

local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
def contribution (i : Nat) (z : Deck q) (j k : Nat) :=
  if guardWord i dst z then
    v.postRank q dst fit d i k z *
      v.nativeLaunch q a cut d (bookOf q i z src) (v.frontKey q fit i) j
  else 0

include hi size space in
theorem collected (j k : Nat) :
    v.contribution q a dst src fit cut d i z j k =
    Private.finish q i (shortRank q src) (shortRank q dst)
      (v.backBill q dst fit i z * Threshold.sum (v.columnRoute q a dst i z) (KScore)) := by
  rw [v.deployBill q dst src fit hi size space z a,contribution]
  split
  · rw [v.launched q a cut d _ _ (v.frontSwap q a i fit)]
    exact (v.centralRank q dst src fit d z k _).trans (v.closeRank q dst src fit d z k _)
  · rw [mul_zero,Private.finish,show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]

include hi size space in
theorem used (j k : Nat) (e : v.contribution q a dst src fit cut d i z j k ≠ 0) :
    owns i z=true ∧ (Patch.flags z.frags=0 ∨ q.threshold≤Patch.flags z.frags) := by
  have l : v.columnRoute q a dst i z ≠ [] := by
    intro t
    apply e
    rw [v.collected q a dst src fit cut hi size space d z,t,Threshold.sum,mul_zero,
      Private.finish,show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ l
  obtain ⟨h,g⟩ := List.mem_filter.mp hp
  exact acceptedOwner (v.history q a _ dst hi size space p h) g
#print axioms used
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

theorem noSigns (n : Patch.flags z.frags=0) : owns i z=true := by
  apply authentic.mpr
  generalize z.frags=u at *
  induction u with
  | nil => exact .done 0
  | cons x u ih =>
    cases x with
    | none => exact .ordinary (ih n)
    | some => contradiction

open Classical in
theorem sameRank :
    v.column q dst * v.selector q (w:=w) z =
      if z.chosen=shortRank q dst then v.selector q z else 0 := by
  split
  · next h =>
    have e : v.column q dst = v.selector q (w:=w) z := by rw [column,selector,h]
    rw [e,doubleSelect]
  · next h =>
    apply Op.point
    rintro f ⟨u,j,p,r,l⟩
    simp only [Op.mul_apply,column,selector,Private.pull,Contact.spectator,frontPart,shutter,
      Op.zero_apply,id_eq]
    split
    · next a =>
      rw [ite_eq_right (fun b => h (funext (fun k =>
        (b k k.isLt).symm.trans (a k k.isLt))))]
    · rfl
#print axioms sameRank
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

include hi size space in
theorem skipDecode (j k : Nat) (e : Patch.flags z.frags=0) :
    v.column q dst * v.selector q z *
      (v.emitFrom q a fit cut d i j * v.column q src) = (TV) j k := by
  have auth : owns i z=true := noSigns q z e
  rw [mul_assoc,v.isolate q a src fit cut d z,ite_eq_left auth,rightEdge,
    ←v.extractCenterRank q a src fit cut d z,
    v.launched q a cut d _ _ (v.frontSwap q a i fit)]
  have expanded :
      v.column q dst * Private.finish q i (shortRank q src) z.chosen
        (Threshold.sum (v.route q a (Shared.ticks q)) (KScore)) =
      v.column q dst * v.selector q z * v.openRun q a src fit cut d i j := by
    rw [mul_assoc,←v.extractCenterRank q a src fit cut d z,
      v.launched q a cut d _ _ (v.frontSwap q a i fit)];rfl
  change v.column q dst * Private.finish q i (shortRank q src) z.chosen
        (Threshold.sum (v.route q a (Shared.ticks q)) (KScore)) = _
  rw [expanded,v.sameRank q dst z,v.collected q a dst src fit cut hi size space d z]
  split
  · next eq =>
    rw [←v.extractCenterRank q a src fit cut d z,v.launched q a cut d _ _ (v.frontSwap q a i fit)]
    change Private.finish q i (shortRank q src) z.chosen (Threshold.sum _ (KScore))=_
    rw [eq]
    apply congrArg (Private.finish q i _ _)
    rw [←Threshold.left]
    have t : v.columnRoute q a dst i z = v.route q a (Shared.ticks q) :=
      List.filter_eq_self.mpr (fun p h => (v.ordinaryTest q a dst cut hi size space p h z e).mpr eq)
    rw [t]
    apply Ghost.sameSum
    intro p h
    rw [v.idlePrice q a dst fit cut hi size space p h z eq,one_mul]
  · next ne =>
    have t : v.columnRoute q a dst i z=[] :=
      List.filter_eq_nil_iff.mpr (fun p h => by
        simpa only [Bool.not_eq_true] using mt (v.ordinaryTest q a dst cut hi size space p h z e).mp ne)
    rw [t,Threshold.sum,mul_zero,zero_mul,Private.finish,
      show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]
#print axioms skipDecode
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

def ownerBlock (i : Nat) (z : Deck q) :=
  if guardWord i (visibleDest z) z then
    v.selector q z * v.actionAtRank q (fun _ => 0) fit d i z
  else 0

theorem oneBranch (j k : Nat) :
    v.reverseRun q dst fit d i k * v.ownerBlock q fit d i z *
      (v.sendAll q a fit cut d i j * v.column q src) = (TV) j k := by
  have c : v.reverseRun q dst fit d i k * v.ownerBlock q fit d i z =
      if guardWord i dst z then v.postRank q dst fit d i k z else 0 := by
    rw [ownerBlock,v.splitReturn,v.dropDest q dst (fun _ => 0) fit d z]
    split
    · next h =>
      rw [←mul_assoc,v.passReturn q dst fit d z]
      split
      · next g => rw [ite_eq_left (gateIff.mpr ⟨h,g⟩)]
      · next g => rw [ite_eq_right (fun e => g (gateIff.mp e).2),zero_mul]
    · next h => rw [ite_eq_right (fun e => h (gateIff.mp e).1),mul_zero]
  rw [c,contribution,rightEdge]
  split
  · rw [v.splitReturn]
    rw [v.extractCenterRank q a src fit cut d z]
    simp only [←mul_assoc]
    rw [mul_assoc _ (v.actionAtRank q dst fit d i z) (v.selector q z),v.moveSelect,←mul_assoc,
      mul_assoc _ (v.selector q z) (v.selector q z),v.doubleSelect]
  · rw [zero_mul]
#print axioms oneBranch
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

theorem supportOwner :
    v.selector q z * (OI) = (OI) ∧ (OI) * v.selector q z = (OI) := by
  unfold ownerBlock
  split
  · rw [mul_assoc _ _ (v.selector q z),v.moveSelect,←mul_assoc,v.doubleSelect];exact ⟨rfl,rfl⟩
  · rw [mul_zero,zero_mul];exact ⟨rfl,rfl⟩

theorem onlyHere {R : Type} [Ring R] (f : Nat → R)
    (ho : hs.Nodup) (hm : i ∈ hs)
    (h : ∀ x ∈ hs, x ≠ i → f x = 0) : Threshold.sum hs f = f i := by
  induction hs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp ho
    rw [Threshold.sum]
    rcases List.mem_cons.mp hm with rfl|h'
    · have eq := Ghost.sameSum xs f (fun _ => (0:R)) (fun y hy =>
        h y (by simp [hy]) (by intro j;subst y;exact e hy))
      rw [eq,Threshold.zeroes,add_zero]
    · rw [h x (by simp) (by intro j;subst x;exact e h'),Lean.Grind.AddCommMonoid.zero_add]
      exact ih g h' (fun y hy => h y (by simp [hy]))

def replies (k : Nat) := Threshold.sum hs fun x => v.receiveAt q fit d x k
def grouped (z : Deck q) := Threshold.sum hs fun x =>
  if owns x z then v.ownerBlock q fit d x z else 0

include size once small mem in
theorem owned (h : owns i z=true) (g : q.threshold≤Patch.flags z.frags) (k : Nat) :
    v.grouped q fit d hs z = (OI) ∧
    v.column q dst * v.replies q fit d hs k * v.selector q z =
    v.reverseRun q dst fit d i k * v.selector q z := by
  have miss (x : Nat) (hx : x ∈ hs) (e : x ≠ i) : ¬owns x z=true :=
    fun px => e (oneHome px h (small x hx) (small i mem) size g)
  constructor
  · unfold grouped
    rw [onlyHere hs (fun x => if owns x z then v.ownerBlock q fit d x z else 0) once mem (fun x hx e => ite_eq_right (miss x hx e)),ite_eq_left h]
  · rw [replies,←Threshold.left,←Threshold.right]
    simp only [v.routeReturn]
    apply Eq.trans (onlyHere hs _ once mem ?_)
    · exact ite_eq_left h
    · exact fun x hx e => ite_eq_right (miss x hx e)
#print axioms owned
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

theorem absorbs :
    v.grouped q fit d hs z * v.selector q z = v.grouped q fit d hs z := by
  rw [grouped,←Threshold.right]
  apply Ghost.sameSum
  intro x _
  split
  · exact (v.supportOwner q fit d (i:=x) z).2
  · rw [zero_mul]

def middleFor (z : Deck q) :=
  if Patch.flags z.frags=0 then 0 else
    if q.threshold≤Patch.flags z.frags then v.grouped q fit d hs z else 0

def bypassFor (z : Deck q) :=
  if Patch.flags z.frags=0 then v.selector (w:=w) q z else 0

include size space once small mem in
theorem oneFlow (j k : Nat) :
  v.column q dst * (v.bypassFor q z + v.replies q fit d hs k * v.middleFor q fit d hs z) *
    ((EI) j * v.column q src) = (TV) j k := by
  have h := small i mem
  rw [bypassFor,middleFor]
  split
  · next e =>
    rw [mul_zero,add_zero,v.skipDecode q a dst src fit cut h size space d z j k e]
  · next e =>
    rw [Lean.Grind.AddCommMonoid.zero_add]
    split
    · next g =>
      by_cases auth : owns i z=true
      · obtain ⟨l,r⟩ := v.owned q dst fit size d z hs once small mem auth g k
        obtain ⟨x,y⟩ := v.supportOwner q fit d (i:=i) z
        rw [l,←mul_assoc _ _ (OI),←x,←mul_assoc _ (v.selector q z) (OI),r,mul_assoc _ (v.selector q z) (OI),x,
          ←y,←mul_assoc _ (OI) (v.selector q z),mul_assoc,
          v.isolate q a src fit cut d z,ite_eq_left auth,←mul_assoc,
          mul_assoc _ (OI) (v.selector q z),y,v.oneBranch]
      · have o : (TV) j k=0 := Classical.byContradiction fun n =>
          auth (v.used q a dst src fit cut h size space d z j k n).1
        rw [o,←v.absorbs q fit d z hs,mul_assoc,mul_assoc,mul_assoc,
          v.isolate q a src fit cut d z,ite_eq_right auth,mul_zero,mul_zero,mul_zero]
    · next g =>
      have o : (TV) j k=0 := Classical.byContradiction fun n =>
        g ((v.used q a dst src fit cut h size space d z j k n).2.resolve_left e)
      rw [o,mul_zero,mul_zero,zero_mul]
#print axioms oneFlow
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

def finale (k : Nat) := Threshold.sum (candidates q) (v.bypassFor (w:=w) q) +
    v.replies q fit d hs k * Threshold.sum (candidates q) (v.middleFor q fit d hs)

include size space once small mem in
theorem combined (j k : Nat) :
    v.column q dst * v.finale q fit d hs k * ((EI) j * v.column q src) =
    v.restored q dst src fit a cut (small i mem) size space d j k := by
  rw [finale,←Threshold.left,Threshold.add,←Threshold.left,←Threshold.right,
    ←v.serialSame q a dst src fit cut (small i mem) size space d j k]
  apply Ghost.sameSum
  exact fun x _ => v.oneFlow q a dst src fit cut size space d x hs once small mem j k
#print axioms combined
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)
def finalSlot : Fin (ticks q) :=
  ⟨ticks q-1,by unfold ticks;have := q.pos;have := q.size;omega⟩
def lastBase := pitch q * ((finalSlot q).val/pitch q)
def agreesPad (src dst : Nat → Fin 16) := ∀ r : Fin (pitch q),
  ticks q ≤ lastBase q+r.val → dst (lastBase q+r.val)=src (lastBase q+r.val)
def padTest (s : Trailer q) := decide (∀ r : Fin (pitch q),
  ticks q ≤ lastBase q+r.val →
    Fin.ofNat 16 ((readData q r s).2.getD 0)=readSrc q r s)
theorem padSpan (src dst : Nat → Fin 16) :
    agreesPad q src dst ↔ ∀ t, ticks q≤t → t<pitch q*q.B → dst t=src t := by
  have base : lastBase q+pitch q=pitch q*q.B := (Nat.mul_succ ..).symm
  have bd : lastBase q ≤ ticks q := by
    rw [lastBase,Nat.mul_comm]
    exact Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  constructor
  · intro f t u l
    have h := f ⟨t-lastBase q,by omega⟩
    simp only [Nat.add_sub_of_le (show lastBase q≤t by omega)] at h
    exact h u
  · intro f r u
    exact f _ u (by omega)
variable {K : Type} [Lean.Grind.CommRing K] {w : Nat} {i : Nat}
theorem padExact (src dst : Nat → Fin 16) (z : Deck q)
    (ok : guardWord i dst z=true) :
    padTest q (((bookOf q (K:=K) (w:=w) i z src).vertex (tick q (finalSlot q))).2)=true ↔
      agreesPad q src dst := by
  rw [Book.beforeTick,padTest,decide_eq_true_eq]
  let j : Fin q.B := ⟨_,q.blockFits (finalSlot q).isLt⟩
  have base : lastBase q+pitch q=pitch q*q.B := (Nat.mul_succ ..).symm
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro h
  have e := pairExact (d:=z) (dst:=src) j r
  change Fin.ofNat 16 ((readData q r (pairAt z src j)).2.getD 0)=readSrc q r (pairAt z src j) ↔ _
  rw [e.1,e.2,show pitch q*j.val=lastBase q from rfl,destAt (strictDeck_iff.mp ok) _ (show lastBase q+r.val<pitch q*q.B by omega)]
  have eq : message z (lastBase q+r.val)=none := by rw [message,dite_eq_right (by omega)]
  simp only [eq,ite_self]
  have x (a : Fin 16) : Fin.ofNat 16 a.val=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  change (Fin.ofNat 16 (dst (lastBase q+r.val)).val = _ ↔ _)
  rw [x]
#print axioms padExact
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

def allowed (t : Fin (Shared.ticks q)) (r : Trailer q) : Bool :=
  if t=finalSlot q then padTest q r else true
def paddedGate (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
    (e : v.Incidence) (x : Addr) :=
  if allowed q t r then v.inputGate q fit i t r e x else nullPiece K w
theorem padDead (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
    (h : allowed q t r ≠ true) :
    v.realTick q (v.paddedGate q fit i) t r e=0 := by
  apply Op.point
  intro f a
  simp only [realTick,Private.pull,paddedGate,ite_eq_right h,nullPiece,bankAt,Op.zero_apply]

theorem padSwap (a i : Nat) :
    v.realSwap q a (v.paddedGate q fit i) := by
  intro t u ne r s e he f hf
  by_cases g : allowed q t r=true
  · by_cases k : allowed q u s=true
    · have h := v.inputSwap q fit a i t u ne r s e he f hf
      simp only [realTick,paddedGate,g,k,ite_true];exact h
    · rw [v.padDead q fit i u s f k,zero_mul,mul_zero]
  · rw [v.padDead q fit i t r e g,zero_mul,mul_zero]

local notation "In" => v.activeKey q (B) (v.paddedGate q fit i)
theorem noPad (t : Fin (Shared.ticks q))
    (bad : allowed q t (((B).vertex (Shared.tick q t)).2) ≠ true)
    (n : Nat) (p : v.Journey) (a : Nat) (h : p ∈ v.route q a n)
    (hn : n ≤ Shared.ticks q) (lt : t.val<n) :
    v.privateScore q (In) n p=0 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,h0,r⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have g : n < Shared.ticks q := hn
      rw [privateScore,dite_eq_left g]
      by_cases x : t.val=n
      · subst n
        change v.realTick q (v.paddedGate q fit i) t (((B).vertex (Shared.tick q t)).2) e * _ = _
        rw [v.padDead q fit i _ _ _ bad,zero_mul]
      · rw [ih _ h0 (Nat.le_of_lt g) (by omega),mul_zero]
    · contradiction
def carries :=
  padTest q (((B).vertex (Shared.tick q (finalSlot q))).2)
include h in
theorem paddedScore :
    v.privateScore q (In) (Shared.ticks q) p =
      if carries q src (w:=w) (K:=K) (i:=i) z then
        v.privateScore q (v.activeKey q (B) (v.inputGate q fit i)) (Shared.ticks q) p else 0 := by
  split
  · next e =>
    have eq : (In)=v.activeKey q (B) (v.inputGate q fit i) := by
      funext t j x
      have f : allowed q t (((B).vertex (Shared.tick q t)).2)=true := by
        rw [allowed];split
        · next s => subst t;exact e
        · rfl
      rw [activeKey,paddedGate,ite_eq_left f]
      rfl
    rw [eq]
  · next e =>
    apply v.noPad q src fit z (finalSlot q) _ _ p a h (Nat.le_refl _) (finalSlot q).isLt
    rw [allowed,ite_eq_left rfl];exact e
#print axioms paddedScore
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
def padEmit (i j : Nat) :=
  v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
    (v.privateRun q a cut d i (v.paddedGate q fit i) j (Shared.count q+j)))
theorem padIsolate (j : Nat) :
    v.selector q z * (v.padEmit q a fit cut d i j * v.column q src) =
    if (Cap) then v.selector q z * ((EI) j * v.column q src) else 0 := by
  have first : v.selector q z * (v.padEmit q a fit cut d i j * v.column q src) =
      v.nativeLaunch q a cut d (B) (v.paddedGate q fit i) j := by
    rw [column,sameCut,nativeLaunch,←mul_assoc];rfl
  rw [first,show v.selector q z * ((EI) j * v.column q src) = v.nativeLaunch q a cut d (B) (v.inputGate q fit i) j by rw [column,sameCut,nativeLaunch,←mul_assoc];rfl,
    v.launched q a cut d _ _ (v.padSwap q fit a i),
    v.launched q a cut d _ _ (v.inputSwap q fit a i)]
  have eq := Ghost.sameSum (v.route q a (Shared.ticks q)) _ _
    (fun p h => v.paddedScore q a src fit (i:=i) p h z)
  rw [eq]
  split
  · next h => rfl
  · next h =>
    simp only [Threshold.zeroes]
    rw [Private.finish,show Private.spread q (0 : Op K (Addr × Key))=0 from rfl,mul_zero]
#print axioms padIsolate
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "PI" => v.padEmit q a fit cut d i
local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
variable (j k : Nat)
local notation "AU" => v.bypassFor (w:=w) q z + v.replies q fit d hs k * v.middleFor q fit d hs z

theorem catchAll : (AU) * v.selector q z = (AU) := by
  rw [right_distrib,mul_assoc,bypassFor,middleFor]
  split
  · rw [v.doubleSelect,zero_mul]
  · rw [zero_mul]
    split
    · rw [v.absorbs]
    · rw [zero_mul]

include size space once small mem in
theorem padFlow :
    letI := Classical.propDecidable
    v.column q dst * (AU) * ((PI) j * v.column q src) =
      if agreesPad q src dst then (TV) j k else 0 := by
  classical
  have g := v.catchAll q fit d z hs k
  rw [←g,←mul_assoc _ (AU),mul_assoc _ (v.selector q z),v.padIsolate q a src fit cut d z]
  have h := v.oneFlow q a dst src fit cut size space d z hs once small mem j k
  have o : v.column q dst * (AU) * v.selector q z *
      ((EI) j * v.column q src)=(TV) j k := by rw [mul_assoc _ (AU),g,h]
  split
  · next p =>
    rw [←mul_assoc _ (v.selector q z),o]
    split
    · rfl
    · next u =>
      rw [contribution,ite_eq_right (fun t => u ((padExact q (K:=K) (w:=w) src dst z t).mp p))]
  · next p =>
    rw [mul_zero]
    split
    · next u =>
      rw [contribution,ite_eq_right (fun t => p ((padExact q (K:=K) (w:=w) src dst z t).mpr u))]
    · rfl
#print axioms padFlow
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "PI" => v.padEmit q a fit cut d i
local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
variable (j k : Nat)
local notation "AU" => v.bypassFor (w:=w) q z + v.replies q fit d hs k * v.middleFor q fit d hs z

include size space once small mem in
theorem padAll :
    letI := Classical.propDecidable
    v.column q dst * v.finale q fit d hs k * ((PI) j * v.column q src) =
    if agreesPad q src dst then
      v.restored q dst src fit a cut (small i mem) size space d j k else 0 := by
  classical
  rw [finale,←Threshold.left,Threshold.add,←Threshold.left,←Threshold.right,
    ←v.serialSame q a dst src fit cut (small i mem) size space d j k]
  have g := Ghost.sameSum (candidates q) _ _
    (fun x _ => v.padFlow q a dst src fit cut size space d x hs once small mem j k)
  rw [g]
  split
  · rfl
  · simp only [Threshold.zeroes]
#print axioms padAll
end EntryClock.Instance

namespace EntryClock.Private
open Graph Lean.Grind Lean.Grind.Semiring
variable {K U X : Type} [CommRing K] (i : Nat) (a b : Op K (U × X))
def edit (u : Nat → U) (x : U) (j : Nat) := if j=i then x else u j
def atSite : Op K ((Nat → U) × X) where
  app f z := a.app (fun t => f (edit i z.1 t.1,t.2)) (z.1 i,z.2)
  linear f g z := a.linear (fun t => f (edit i z.1 t.1,t.2)) (fun t => g (edit i z.1 t.1,t.2)) _

theorem siteMul : atSite i (a*b) = atSite i a * atSite i b := by
  apply Op.point
  intro f z
  have e (x y : U) : edit i (edit i z.1 x) y = edit i z.1 y := by
    funext j; simp only [edit];split <;> rfl
  have r (x : U) : edit i z.1 x i=x := ite_eq_left rfl
  simp only [atSite,Op.mul_apply,e,r]

theorem siteAdd : atSite i (a+b) = atSite i a + atSite i b := rfl
theorem siteNull : atSite i (0 : Op K (U × X)) = 0 := by apply Op.point;intros;simp only [atSite,Op.zero_apply]

theorem sitePull (A : Op K X) :
    atSite i (pull (id : U → U) (fun _ => A)) =
    pull (id : (Nat → U) → Nat → U) (fun _ => A) := by
  apply Op.point
  intro f z
  have e : edit i z.1 (z.1 i)=z.1 := by
    funext j; simp only [edit];split
    · next h => rw [h]
    · rfl
  simp only [atSite,pull,id_eq,e]

theorem siteSum {Z : Type} (zs : List Z) (u : Z → Op K (U × X)) :
    atSite i (Threshold.sum zs u)= Threshold.sum zs (fun z => atSite i (u z)) := by
  induction zs with
  | nil => exact siteNull _
  | cons y ys ih => rw [Threshold.sum,Threshold.sum,siteAdd,ih]
#print axioms siteMul
end EntryClock.Private

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "PI" => v.padEmit q a fit cut d i
local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
variable (j k : Nat)
local notation "AU" => v.bypassFor (w:=w) q z + v.replies q fit d hs k * v.middleFor q fit d hs z

theorem siteCond {X : Type} (P : Prop) [Decidable P] (u r : Op K (Addr × X)) :
   atSite i (if P then u else r) = if P then atSite i u else atSite i r := by split <;> rfl
theorem siteLast :
    atSite i (v.finale q fit d hs k)=atSite 0 (v.finale q fit d hs k) := by
  simp only [finale,bypassFor,replies,receiveAt,middleFor,grouped,ownerBlock,
    siteCond,siteAdd,siteMul,siteSum,siteNull,selector,actionAtRank,sitePull]

theorem siteCol :
    atSite i (v.column (w:=w) q dst)=atSite 0 (v.column (w:=w) q dst) := by
  simp only [column,sitePull]
#print axioms siteLast
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "PI" => v.padEmit q a fit cut d i
local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
variable (j k : Nat)
local notation "AU" => v.bypassFor (w:=w) q z + v.replies q fit d hs k * v.middleFor q fit d hs z

def homeSweep := atSite 0 (v.finale q fit d hs k) *
  Threshold.sum hs (fun x => atSite x (v.padEmit q a fit cut d x j))

local notation "SW" => v.homeSweep q a fit cut d hs j k
local notation "PC" => atSite 0 (v.column (w:=w) q dst)
local notation "SC" => atSite 0 (v.column (w:=w) q src)
local notation "Writes" => (Nat → Addr) × Full

theorem decomposeHome :
    (PC) * (SW) * (SC) = Threshold.sum hs fun x =>
      atSite x (v.column q dst * v.finale q fit d hs k *
        (v.padEmit q a fit cut d x j * v.column q src)) := by
  rw [homeSweep,←mul_assoc,←Threshold.left,←Threshold.right]
  apply Ghost.sameSum
  intro x _
  simp only [siteMul,v.siteLast q fit (i:=x) d hs k,v.siteCol q dst (i:=x),
    v.siteCol q src (i:=x),mul_assoc]

include size space once small in
theorem homesRun (f : (Writes) → K) (u : Nat → Addr) (y : Full) :
    letI := Classical.propDecidable
    ((PC) * (SW) * (SC)).app f (u,y) =
    if agreesPad q src dst then
      Threshold.sum hs (fun x => Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        (Shared.result q x (shortRank q src) (shortRank q dst)
          (v.actionAt q dst src fit (u x) x p 1)).app
            (fun z => f (edit x u (v.before (u x) (v.word p)),z)) y))
    else 0 := by
  classical
  rw [v.decomposeHome,sumApp]
  split
  · next e =>
    apply Ghost.sameSum
    intro x hx
    rw [v.padAll q a dst src fit cut size space d hs once small hx j k,ite_eq_left e]
    exact v.restored_read q dst src fit a cut (small x hx) size space d j k
      (fun t => f (edit x u t.1,t.2)) (u x) y
  · next e =>
    rw [←Threshold.zeroes hs]
    apply Ghost.sameSum
    intro x hx
    rw [v.padAll q a dst src fit cut size space d hs once small hx j k,ite_eq_right e,
      siteNull,Op.zero_apply]
#print axioms homesRun
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
local notation "L" => v.inputGate q fit i
theorem gateClipped (j n : Nat) :
    b.agrees (c.marked v q) (v.privateRun q a cut d i (L) j n)
      (v.maskedAny q a cut d i c b (L) j n) := by
  apply v.anyClipped
  intro t r e
  by_cases s : alignedDigit q.b i r=true
  · simp only [realTick,inputGate,s,ite_true]
    exact MarkLine.active fit i t r e
  · rw [v.deadGate q fit i t r e s]
    exact fun _ _ _ _ _ => Op.zero_apply _ _
#print axioms gateClipped
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)
local notation "L" => v.paddedGate q fit i
theorem padClipped (j n : Nat) :
    b.agrees (c.marked v q) (v.privateRun q a cut d i (L) j n)
      (v.maskedAny q a cut d i c b (L) j n) := by
  apply v.anyClipped
  intro t r e
  by_cases s : allowed q t r=true
  · have eq : v.realTick q (L) t r e = v.realTick q (v.inputGate q fit i) t r e := by
      simp only [realTick,paddedGate,s,ite_true]
    rw [eq]
    by_cases h : alignedDigit q.b i r=true
    · simp only [realTick,inputGate,h,ite_true];exact MarkLine.active fit i t r e
    · rw [v.deadGate q fit i t r e h]
      exact fun _ _ _ _ _ => Op.zero_apply _ _
  · rw [v.padDead q fit i t r e s]
    exact fun _ _ _ _ _ => Op.zero_apply _ _
#print axioms padClipped
def maskedPad (j : Nat) :=
  v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
    (v.maskedAny q a cut d i c b (v.paddedGate q fit i) j (Shared.count q+j)))

theorem padEmitClipped (j : Nat) :
    b.agrees (c.target v q) (v.padEmit q a fit cut d i j)
      (v.maskedPad q a fit cut d i c b j) :=
  v.privateTracked q c b
    (CutAt.scale v.half (v.padClipped q a fit cut d i c b j (count q+j)) (count q+1))
#print axioms padEmitClipped
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

theorem incPatch (j : Fin q.B) :
    v.shuffle q (Xk g (G) (patch q j)) =
      Private.pull (id : Addr → Addr) (fun _ =>
        Threshold.sum (pairs q (K:=K) (w:=w) d i j) (fun p =>
          Threshold.sum p.1 id * Threshold.sum p.2 id)) := by
  rw [←v.emitPatch q a cut d i (fun _ _ _ => nullPiece K w) j]
  simp only [Xk,privateLinks,onPatch,everyPatch,allChoices,Function.comp_apply,allAt,dite_true,
    toSum,shuffleSum]
  apply Op.point
  intro f z
  rw [Private.sumApp]
  simp only [Private.pull,Private.sumApp]
  apply Ghost.sameSum
  intro e _
  rfl
#print axioms incPatch
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

structure LocalStep (K : Type) [CommRing K] (q : Plan) (b w : Nat) where
  src : Fin (pool q)
  dst : Fin (pool q)
  mask : Nat
  core : Fin (2^b) → KeySpace.A K w

variable (t : Fin (Shared.ticks q))
def LocalStep.op {b : Nat} (e : LocalStep K q b w) :=
  Private.pull (fun u : Fin (2^b) => Packet.low b (u.val ^^^ e.mask))
    (fun u => g (i,e.dst) * g (i,e.src) * Contact.spectator
      (widen (q:=q) (bankAt t (e.core u))))

def outgoing (r : Trailer q) (e : v.Incidence) : LocalStep K q v.bits w :=
  ⟨Shared.index q d (Shared.tick q t) ((S) t e.src,r),
   Shared.index q d ((Shared.tick q t).val+1) ((S) (t.val+1) e.dst,r),
   (e.weight.inside v.half v.fetch).mask,
   fun u => (v.paddedGate q fit i t r e u).f⟩

def returning (r : Trailer q) : LocalStep K q v.bits w :=
  ⟨Shared.index q d (Shared.tick q t) (nul q,r),
   Shared.index q d ((Shared.tick q t).val+1) (nul q,r),
   0,fun _ => (v.outputGate q fit i t r).r⟩

def outgoingList := branch fun r => (v.linksAt q a t).map (v.outgoing q a fit cut d i t r)
def returningList := branch fun r => [v.returning q fit d i t r]

theorem outgoingAct (r : Trailer q) (e : v.Incidence) :
  v.shuffle q (linkOp g (v.privateTick q a cut d i (v.paddedGate q fit i) t r e)) =
    LocalStep.op q i t (v.outgoing q a fit cut d i t r e) := by
  apply Op.point;intros;rfl

theorem returningAct (r : Trailer q) :
  Private.pull (id : Addr → Addr) (fun _ =>
      linkOp g (arc d _ (rearKey q i (v.outputGate q fit i) t r))) =
    LocalStep.op q i t (v.returning q fit d i t r) := by
  have eq : (fun u : Addr => Packet.low v.bits (u.val ^^^ 0))=id := by
    funext u;apply Fin.ext;simp only [Packet.low,Nat.xor_zero,Nat.mod_eq_of_lt u.isLt,id_eq]
  rw [LocalStep.op,returning];dsimp only
  rw [eq]
  rfl
#print axioms outgoingAct
#print axioms returningAct
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

variable (t : Fin (Shared.ticks q))
theorem outCount :
    (v.outgoingList q a fit cut d i t).length=tails q*(v.linksAt q a t).length := by
  apply branchLen;intro r;rw [List.length_map]
theorem returnCount :
    (v.returningList q fit d i t).length=tails q := by
  rw [←Nat.mul_one (tails q)]
  apply branchLen;intro r;rfl

theorem outSum :
  v.shuffle q (Xk g (G) (Shared.tick q t)) =
    Threshold.sum (v.outgoingList q a fit cut d i t) (LocalStep.op q i t) := by
  rw [Xk,privateLinks,onTick]
  have eq {Z B : Type} [Ring B] (f : Z → B) (l : List Z) :
      total f l= Threshold.sum l f := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [total,Threshold.sum,ih]
  rw [eq,shuffleSum]
  simp only [outgoingList,branch,Shared.spread,Threshold.bind_sum,Threshold.mapped,outgoingAct]

theorem backSum :
  Private.pull (id : Addr → Addr) (fun _ => Xk g (RG) (Shared.tick q t)) =
    Threshold.sum (v.returningList q fit d i t) (LocalStep.op q i t) := by
  rw [Xk,toSum]
  have lift {Z : Type} (l : List Z) (f : Z → Y0) :
      Private.pull (id : Addr → Addr) (fun _ => Threshold.sum l f) =
      Threshold.sum l (fun z => Private.pull (id : Addr → Addr) (fun _ => f z)) := by
    apply Op.point;intro x u;rw [Private.sumApp]
    simp only [Private.pull,Private.sumApp]
  rw [lift]
  simp only [allBack,onTick,Function.comp_apply,retAt,dite_true,returningList,branch,
    Shared.spread,Threshold.bind_sum,Threshold.single,returningAct]
#print axioms outSum
#print axioms backSum
end EntryClock.Instance

namespace EntryClock.Private
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths
variable {U V : Type} [Ring U] [Ring V]
theorem carryLevel (f : U → V) (z : f 0=0) (m : ∀ x y, f (x*y)=f x*f y)
    (a : ∀ x y, f (x+y)=f x+f y) (s : ∀ x y, f (x-y)=f x-f y)
    (M J u : U) (L : Nat → U) (R : Nat → V) (D j : Nat)
    (h : ∀ k, k<D → f (L k)=R k) :
    f (normalize u (D+1) (Slices.bracket M L D J (Slices.pulse j 1) (D+j))) =
    normalize (f u) (D+1) (Slices.bracket (f M) R D (f J) (Slices.pulse j 1) (D+j)) := by
  have n (k : Nat) (x : U) : f (normalize u k x)=normalize (f u) k (f x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [normalize,normalize,ih,m]
  have b (k t : Nat) (le : k≤D) : f (levels M L k t)=levels (f M) R k t := by
    induction k generalizing t with
    | zero => simp only [levels];split <;>first | rfl | exact z
    | succ k ih =>
      simp only [levels]
      induction t with
      | zero => exact ih _ (by omega)
      | succ t r => rw [sweep,sweep,s,a,m,m,r,ih _ (by omega),ih _ (by omega),h k le]
  rw [n,Slices.entry,Slices.entry,ite_eq_right (by omega),ite_eq_right (by omega),mul_one,
    mul_one,ad,ad,s,m,m,b _ _ (Nat.le_refl _)]
#print axioms carryLevel
end EntryClock.Private

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

def forwardArcs := runAt q (fun j =>
    Private.pull (id : Addr → Addr) (fun _ =>
      Threshold.sum (pairs q (K:=K) (w:=w) d i j) (fun p =>
        Threshold.sum p.1 id * Threshold.sum p.2 id)))
    (fun t => Threshold.sum (v.outgoingList q a fit cut d i t) (LocalStep.op q i t)) 0

def returnArcs := runAt q (fun j =>
    Private.pull (id : Addr → Addr) (fun _ => rearScans q (K:=K) (w:=w) d i j))
    (fun t => Threshold.sum (v.returningList q fit d i t) (LocalStep.op q i t)) 0

theorem frontArcEq (k : Nat) (hk : k<count q) :
    v.shuffle q (Xk g (G) k)=v.forwardArcs q a fit cut d i k := by
  rcases totalOrder q ⟨k,hk⟩ with ⟨j,b⟩|⟨t,b⟩
  · have e : (patch q j).val=k := congrArg Fin.val b
    subst k;rw [forwardArcs,onPatch,v.incPatch]
  · have e : (Shared.tick q t).val=k := congrArg Fin.val b
    subst k;rw [forwardArcs,onTick,v.outSum]

theorem rearArcEq (k : Nat) (hk : k<count q) :
    Private.pull (id : Addr → Addr) (fun _ => Xk g (RG) k)=v.returnArcs q fit d i k := by
  rcases totalOrder q ⟨k,hk⟩ with ⟨j,b⟩|⟨t,b⟩
  · have e : (patch q j).val=k := congrArg Fin.val b
    subst k;rw [returnArcs,onPatch,splitBack]
  · have e : (Shared.tick q t).val=k := congrArg Fin.val b
    subst k;rw [returnArcs,onTick,v.backSum]
#print axioms frontArcEq
#print axioms rearArcEq
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

local notation "Norm" => (count q+1)
local notation "POut" => v.forwardArcs q a fit cut d i
local notation "PBack" => v.returnArcs q fit d i
local notation "Ib" => [(i,Deck.init q (nul q))]
local notation "Mout" => M g (Graph.Signed.a Mode.forward) (I)
local notation "Jout" => J g (Graph.Signed.b Mode.forward) (O)
local notation "Min" => M g (Graph.Signed.a Mode.decoder) (List.map (pin d 0) (Ib))
local notation "Jin" => J g (Graph.Signed.b Mode.decoder) (List.map (pin d (count q)) (rearOut q i))

def fixedBank (x : Y0) := Private.pull (id : Addr → Addr) (fun _ => x)
def forwardListRun (j : Nat) :=
  normalize (Op.scalar v.half) (Norm) (Slices.bracket (v.shuffle q (Mout)) (POut) (count q)
    (v.shuffle q (Jout)) (Slices.pulse j 1) (count q+j))
def backListRun (k : Nat) :=
  normalize (Op.scalar v.half) (Norm) (Slices.bracket (v.fixedBank q (Min)) (PBack) (count q)
    (v.fixedBank q (Jin)) (Slices.pulse k 1) (count q+k))

theorem forwardCompiled (j : Nat) :
    v.padEmit q a fit cut d i j = v.forwardListRun q a fit cut d i j := by
  exact carryLevel (v.shuffle q) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (Mout) (Jout) (Op.scalar v.half) (Xk g (G)) (POut) (count q) j
    (v.frontArcEq q a fit cut d i)

theorem backCompiled (k : Nat) :
    v.receiveAt q fit d i k = v.backListRun q fit d i k := by
  exact carryLevel (v.fixedBank q) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (Min) (Jin) (Op.scalar v.half) (Xk g (RG)) (PBack) (count q) k
    (v.rearArcEq q fit d i)
#print axioms forwardCompiled
#print axioms backCompiled
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))

open Private
local notation "Addr" => Fin (2^v.bits)
local notation "Key" => AllKeys w × Nat
local notation "Full" => Graph.Signed.Index (Bank q w)
variable (z : Deck q)


local notation "B" => bookOf q (K:=K) (w:=w) i z src
local notation "F" => v.frontTape q fit (B)
local notation "T" => v.record q (fun _ => true) dst p
local notation "KScore" => v.privateScore q (F) (Shared.ticks q)
local notation "TV" => v.contribution q a dst src fit cut d i z

variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
local notation "EI" => v.emitFrom q a fit cut d i
local notation "OI" => v.ownerBlock q fit d i z

local notation "PI" => v.padEmit q a fit cut d i
local notation "Cap" => carries q src (w:=w) (K:=K) (i:=i) z
variable (j k : Nat)
local notation "AU" => v.bypassFor (w:=w) q z + v.replies q fit d hs k * v.middleFor q fit d hs z

def jointSweep := atSite 0 (
    Threshold.sum (candidates q) (v.bypassFor (w:=w) q) +
      Threshold.sum hs (fun x => v.backListRun q fit d x k) *
        Threshold.sum (candidates q) (v.middleFor q fit d hs)) *
    Threshold.sum hs (fun x => atSite x (v.forwardListRun q a fit cut d x j))
theorem jointEq :
    v.jointSweep q a fit cut d hs j k = v.homeSweep q a fit cut d hs j k := by
  simp only [homeSweep,finale,replies,v.forwardCompiled,v.backCompiled,jointSweep]
local notation "SW" => v.jointSweep q a fit cut d hs j k
local notation "PC" => atSite 0 (v.column (w:=w) q dst)
local notation "SC" => atSite 0 (v.column (w:=w) q src)
local notation "Writes" => (Nat → Addr) × Full

include size space once small in
theorem jointAction (f : (Writes) → K) (u : Nat → Addr) (y : Full) :
    letI := Classical.propDecidable
    ((PC) * (SW) * (SC)).app f (u,y) =
    if agreesPad q src dst then
      Threshold.sum hs (fun x => Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        (Shared.result q x (shortRank q src) (shortRank q dst)
          (v.actionAt q dst src fit (u x) x p 1)).app
            (fun z => f (edit x u (v.before (u x) (v.word p)),z)) y))
    else 0 := by
  rw [v.jointEq]
  exact v.homesRun q a dst src fit cut size space d hs once small j k f u y
#print axioms jointAction
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

variable (t : Fin (Shared.ticks q))
theorem ahead (x y : Tag q) :
    (Shared.index q d (Shared.tick q t) x).val <
     (Shared.index q d ((Shared.tick q t).val+1) y).val := by
  have l := depth_eq d _ (Nat.le_of_lt (Shared.tick q t).isLt) 0 x
  have r := depth_eq d _ (Shared.tick q t).isLt 0 y
  apply Classical.byContradiction;intro e
  have h := Nat.div_le_div_right (c:=P q) (Nat.le_of_not_gt e)
  exact (Nat.not_succ_le_self (Shared.tick q t).val) (Nat.le_trans (Nat.le_of_eq r.symm) (Nat.le_trans h (Nat.le_of_eq l)))

theorem goUp (e : LocalStep K q v.bits w) (he : e ∈ v.outgoingList q a fit cut d i t) :
    e.src.val < e.dst.val := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact ahead q d t _ _
theorem backUp (e : LocalStep K q v.bits w) (he : e ∈ v.returningList q fit d i t) :
    e.src.val < e.dst.val := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain rfl := List.mem_singleton.mp h
  exact ahead q d t _ _
#print axioms goUp
#print axioms backUp
end EntryClock.Instance

namespace EntryClock.Instance.LocalStep
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Graph.Signed.Stationary.Grid
variable {K : Type} [CommRing K] {q : Plan} {w b : Nat} (e : LocalStep K q b w)
variable (i : Nat) (h : e.src.val<e.dst.val)
local notation "U" => Fin (2^b)
local notation "X" => (Nat → U) × Graph.Signed.Index (Bank q w)


def wire (h : e.src.val<e.dst.val) : Wire (pool q) :=
  ⟨(i,e.dst),.step e.src,by
    intro x g;cases g;exact fun u => Nat.ne_of_lt h (congrArg Fin.val u),
    fun j => if j=i then e.mask%2^b else 0⟩

local notation "W" => e.wire i h
def decode (b : Nat) (r : Reg) := fun x => Packet.low b (r x)

theorem shiftEq (r : Reg) :
  decode b ((W).shift r) =
  edit i (decode b r) (Packet.low b (((decode b r) i).val ^^^ e.mask)) := by
  funext j
  apply Fin.ext
  by_cases x : j=i
  · subst j;simp only [decode,Wire.shift,wire,edit,ite_true,Packet.low,Nat.xor_mod_two_pow,Nat.mod_mod]
  · simp only [decode,Wire.shift,wire,edit,ite_eq_right x,Nat.xor_zero]
theorem markEq (x : Nat → Bits.Word) :
    (W).ink x = mark (i,e.src) (mark (i,e.dst) x) := by
  funext j;change (if j=i then Bits.flip (Bits.flip (x j) e.dst.val) e.src.val else x j)=_
  simp only [Graph.Signed.mark];split <;>rfl
theorem pageEq (p : Bits.Word) : (W).page p=p := by
  funext j;change (if j=i then p j else p j)=p j;split <;>rfl
#print axioms shiftEq
#print axioms markEq
end EntryClock.Instance.LocalStep

namespace EntryClock.Instance.LocalStep
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Graph.Signed.Stationary.Grid
variable {K : Type} [CommRing K] {q : Plan} {w b : Nat} (e : LocalStep K q b w)
variable (i : Nat) (h : e.src.val<e.dst.val)
local notation "U" => Fin (2^b)
local notation "X" => (Nat → U) × Graph.Signed.Index (Bank q w)
local notation "W" => e.wire i h

def cell (x : Control) (r : Ranks q) (p : AllKeys w) (n : Nat) : X :=
  (decode b x.2.2,x.1,x.2.1,r,p,n)
theorem step (t : Fin (Shared.ticks q)) (f : (X) → K) (x : Control)
    (r : Ranks q) (p : AllKeys w) (n : Nat) :
    (atSite i (LocalStep.op q i t e)).app f (cell x r p n) =
      ((W).head : Line K).c x *
        (e.core (decode b x.2.2 i)).app (fun z =>
          f (cell ((W).move x) r (KeySpace.Contact.replace p t z.1) z.2)) (p t,n) := by
  simp only [cell,Wire.move,e.pageEq i h,e.markEq i h,e.shiftEq i h]
  simp only [Wire.head,wire,Graph.Signed.after,Graph.Signed.G]
  rw [mul_assoc,sign_one,sign_one]
  rfl
#print axioms step
end EntryClock.Instance.LocalStep

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

variable (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g0)
local notation "leaves" => 2^(2*v.b+64*v.m)
include room in
theorem leafRoom {r : Nat} (h : r<(leaves)) :
    origin v.m v.b w i r + w ≤ g0 := by
  rw [origin,←Nat.mul_succ]
  apply Nat.le_trans _ room
  rw [Nat.succ_mul i]
  exact Nat.mul_le_mul_left w (Nat.add_le_add_left h _)
include room in
theorem oldRoom (t : Fin (Shared.ticks q)) (e : v.Incidence) (he : e ∈ v.linksAt q a t) :
    origin v.m v.b w i (requestId e.weight) + w ≤ g0 := by
  apply v.leafRoom i room
  by_cases b : calls e.weight=true
  · exact v.fits q a _ _ he b
  · have z : requestId e.weight=0 := by generalize e.weight=x at *;cases x <;> first | rfl | exact False.elim (b rfl)
    rw [z];exact Nat.pow_pos (by decide)
include room in
theorem newRoom (r : Nat) :
    origin v.m v.b w i (r%(leaves)) + w ≤ g0 :=
  v.leafRoom i room (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem LocalStep.high {b : Nat} (e : LocalStep K q b w) (h : e.src.val<e.dst.val)
    (x : Reg) (j : Nat) :
    (e.wire i h).shift x j / 2^b = x j / 2^b := by
  have l : (e.wire i h).chip j < 2^b := by
    simp only [LocalStep.wire];split
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact Nat.pow_pos (by decide)
  unfold Graph.Signed.Stationary.Grid.Wire.shift
  rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt l,Nat.xor_zero]
#print axioms oldRoom
#print axioms newRoom
#print axioms LocalStep.high
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

variable (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
def LocalStep.still {n : Nat} (s : LocalStep K q n w) :=
  s.mask=0 ∧ ∀ u x, s.core u=s.core x
def LocalStep.scalarOnly {n : Nat} (s : LocalStep K q n w) :=
  ∀ u, ∃ c : K, s.core u=Op.scalar c

theorem stillOut (z : calls e.weight=true) :
    (v.outgoing q a fit cut d i t r e).still := by
  have zero : (e.weight.inside v.half v.fetch).mask=0 := by
    generalize e.weight=x at *;cases x <;>first | rfl | contradiction
  have fixed (u x : Addr) : (e.weight.inside v.half v.fetch).weight u =
      (e.weight.inside v.half v.fetch).weight x := by
    generalize e.weight=y at *;cases y <;>first | rfl | contradiction
  refine ⟨zero,fun u x => ?_⟩
  have l (src : Nat → Fin 16) : v.localLine src fit i e.weight u=v.localLine src fit i e.weight x := by
    simp only [localLine,fixed u x]
  simp only [outgoing,paddedGate,inputGate,frontKey,atVisible,now,l]

theorem stillBack : (v.returning q fit d i t r).still := ⟨rfl,fun _ _ => rfl⟩
#print axioms stillOut
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

variable (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)

theorem activeScalar (z : calls e.weight=false) :
    (v.outgoing q a fit cut d i t r e).scalarOnly := by
  intro u
  have b : Contact.beta v.half e.weight=0 := by
    generalize e.weight=x at *;cases x <;>first | rfl | contradiction
  have o : (Op.scalar 0 : KeySpace.A K w)=0 := by
    apply Op.point;intros;rw [Op.scalar_apply,zero_mul,Op.zero_apply]
  have l : ∃ c : K, (0 : KeySpace.A K w)=Op.scalar c := ⟨0,o.symm⟩
  simp only [outgoing,paddedGate,inputGate]
  split
  · split
    · simp only [frontKey,atVisible]
      split
      · simp only [now,z,Bool.false_eq_true,ite_false,Ghost.merge,KeySpace.Contact.Line.stage,
          Piece.direct,KeySpace.Contact.Line.quiet,localLine,b,o,mul_zero,add_zero]
        split
        · exact ⟨_,rfl⟩
        · exact l
      · simp only [z,Bool.false_and,Bool.false_eq_true,ite_false];exact l
      · exact l
    · exact l
  · exact l

theorem actualKind (y : LocalStep K q v.bits w) (hy : y ∈ v.outgoingList q a fit cut d i t) :
    y.still ∨ y.scalarOnly := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  cases z : calls e.weight with
  | true => exact .inl (v.stillOut q a fit cut d i t _ e z)
  | false => exact .inr (v.activeScalar q a fit cut d i t _ e z)
#print axioms actualKind
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Lean.Grind.Semiring PaperSupport
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
variable (c : v.MarkLine) (b : CutAt)

def maskedFrom (j : Nat) :=
  v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (Shared.count q+1)
    (v.maskedAny q a cut d i c b (v.inputGate q fit i) j (Shared.count q+j)))

theorem emitClipped (j : Nat) :
    b.agrees (c.target v q) (v.emitFrom q a fit cut d i j)
      (v.maskedFrom q a fit cut d i c b j) :=
  v.privateTracked q c b
    (CutAt.scale v.half (v.gateClipped q a fit cut d i c b j (count q+j)) (count q+1))
#print axioms emitClipped
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Signed Shared Private
open PaperCompact.Cross
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "Y" => Addr × Index (Bank q w)
local notation "W" => Index Graph.Signed.Data × Ranks q × AllKeys w
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
local notation "Z" => Addr × AllKeys w × Nat
local notation "Rk" => Ranks q
variable (p : Path)
def slotReplace (y : Control) (z : Addr) : Control :=
  let m := Raw.number p
  (y.1,fun t => if t=m then false else y.2.1 t,
    Graph.Signed.put y.2.2 m ((y.2.2 m / 2^v.bits)*2^v.bits+z.val))

def slotInlet (f : W → K) (y : Control) (z : Addr × Rk × AllKeys w) (d : Nat) :=
  f (bundle (v.slotReplace p y z.1) d,z.2)

theorem sitInlet (x : W) (hit : x.1.2.1 (Raw.number p)=true)
    (u : Z) (r : Rk) :
    v.sit q (Raw.number p) x.1.2.2.1
      (u.1,x.1.1,Bits.flip x.1.2.1 (Raw.number p),r,u.2) =
      (bundle (v.slotReplace p (Graph.Signed.index x.1) u.1) u.2.2,r,u.2.1) := by
  have e : Bits.flip x.1.2.1 (Raw.number p) =
      (fun n => if n=Raw.number p then false else x.1.2.1 n) := by
    funext n;unfold Bits.flip;split
    · next h => rw [h,hit];rfl
    · rfl
  rw [e]
  simp only [sit,bundle,slotReplace,Graph.Signed.index]
  congr 4
  funext n
  unfold slotReg Graph.Signed.put
  split
  · next h => rw [h]
  · rfl

theorem applySlot (x : W) (f : W → K) (src dst : Rk) (X : Op K (Z)) :
    (v.placeSlot q (Raw.number p)
      (fun _ => Private.finish q (Raw.number p) src dst X)).app f x =
    if x.1.2.1 (Raw.number p) then
      if ∀ n, x.2.1 n=dst n then
        X.app (fun y => v.slotInlet q p f (Graph.Signed.index x.1) (y.1,src,y.2.1) y.2.2)
          (v.project p (Graph.Signed.index x.1),x.2.2,x.1.2.2.2)
      else 0
    else 0 := by
  simp only [placeSlot,focus,Private.finish,Shared.result,Op.mul_apply,Private.pull,
    id_eq,Graph.Signed.b,Contact.spectator,Shared.matrix,widen,Op.one_apply,Private.spread,
    Function.comp_apply]
  split
  · next e => simp only [v.sitInlet q p x e]; rfl
  · rfl
#print axioms applySlot
variable (dst src : Nat → Fin 16) (hi : Raw.number p<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b)
local notation "J" => Raw.number p
def outlet :=
  v.placeSlot q (J) (fun _ => Private.finish q (J) (shortRank q src) (shortRank q dst)
    (v.localPaths q dst src fit a (J)))

include hi size space in
theorem outletClipped (t k : Nat) :
    b.agrees (v.outerSlot q low h j) (v.outlet q a fit p dst src)
      (v.placeSlot q (J) (fun r =>
        v.transferClip q a fit cut d (J) (v.slotLine (J) r low h j) b dst src t k)) := by
  have e := v.physicalClip q a fit cut d (J) b low h j dst src t k hi size space
  rw [v.restored_paths q dst src fit a cut hi size space d] at e
  exact e

theorem outletValue (x : W) (f : W → K) :
    (v.outlet q a fit p dst src).app f x =
    if x.1.2.1 (J) then
      if ∀ n, x.2.1 n=shortRank q dst n then
        (v.localPaths q dst src fit a (J)).app
          (fun y => v.slotInlet q p f (Graph.Signed.index x.1) (y.1,shortRank q src,y.2.1) y.2.2)
          (v.project p (Graph.Signed.index x.1),x.2.2,x.1.2.2.2)
      else 0
    else 0 := v.applySlot q p x f _ _ _
#print axioms outletClipped
#print axioms outletValue
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Signed Shared Private
open PaperCompact.Cross
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "Y" => Addr × Index (Bank q w)
local notation "W" => Index Graph.Signed.Data × Ranks q × AllKeys w
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
variable (c : v.MarkLine) (dst src : Nat → Fin 16)
def commonClip (t k : Nat) :=
  v.getAll q fit d i k * v.canonical q fit d i *
    v.shuffle q (Graph.Paths.normalize (Op.scalar v.half) (count q+1)
      (v.maskedRun q a fit cut d i c b t (count q+t)))

theorem commonSlice (t k : Nat) :
    v.column q dst * v.commonClip q a fit cut d i b c t k * v.column q src =
      v.transferClip q a fit cut d i c b dst src t k := by
  rw [commonClip,←mul_assoc,←mul_assoc,leftEdge,decouple,mul_assoc,column,sameCut]
  rfl

def rankMask (s : Nat → Fin 16) : Op K (W) :=
  Native.filter K (fun x => decide (∀ n, x.2.1 n=shortRank q s n))

theorem pullColumns (x : Reg → Op K (Y)) :
    rankMask q dst * v.placeSlot q i x * rankMask q src =
      v.placeSlot q i (fun r => v.column q dst * x r * v.column q src) := by
  apply Op.point
  intro f y
  simp only [Op.mul_apply,rankMask,Native.read,decide_eq_true_eq,placeSlot,
    column,Private.pull,id_eq,Contact.spectator,frontPart,shutter,focus]
  have e (r : Ranks q) (s : Nat → Fin 16) :
      (∀ n : Fin q.B, n.val<q.B → r n = shortRank q s n) ↔ ∀ n, r n=shortRank q s n :=
    ⟨fun h n => h n n.isLt,fun h n _ => h n⟩
  simp only [e,Function.comp_def,sit,Native.read,decide_eq_true_eq]
variable (p : Path) (hi : Raw.number p<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b)
def onePair (t k : Nat) :=
  v.placeSlot q i (fun r =>
    v.commonClip q a fit cut d i b (v.slotLine i r low h j) t k)

include hi size space in
theorem everyMasked (t k : Nat) :
    b.agrees (v.outerSlot q low h j) (v.outlet q a fit p dst src)
      (rankMask q dst * v.onePair q a fit cut d (Raw.number p) b low h j t k * rankMask q src) := by
  rw [onePair,pullColumns]
  simp only [v.commonSlice]
  exact v.outletClipped q a fit cut d b low h j p dst src hi size space t k
#print axioms everyMasked
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

theorem nibble (n x t : Nat) (h : t<n) :
    (Patch.unpack (List.replicate n 4) x)[t]?.getD 0 = x/16^t%16 := by
  induction n generalizing x t with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,Patch.unpack]
    cases t with
    | zero => simp
    | succ t => rw [List.getElem?_cons_succ,ih _ _ (by omega),Nat.div_div_eq_div_mul,show 2^4=16 by rfl,Nat.pow_succ']

theorem allNibbles (n x y : Nat) (a : x<16^n) (b : y<16^n)
    (h : ∀ t, t<n → x/16^t%16=y/16^t%16) : x=y := by
  induction n generalizing x y with
  | zero => simp only [Nat.pow_zero] at *;omega
  | succ n ih =>
    rw [Nat.pow_succ] at a b
    have e := ih (x/16) (y/16) ((Nat.div_lt_iff_lt_mul (by decide)).mpr a)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr b) (by
        intro t ht;rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←Nat.pow_succ']
        exact h _ (by omega))
    have r := h 0 (Nat.succ_pos _)
    simp only [Nat.pow_zero,Nat.div_one] at r
    omega

def digitTape (d : Deck q) (t : Nat) : Fin 16 :=
  Fin.ofNat 16 ((d.data[t/pitch q]?.getD 0)/16^(t%pitch q))

def plainDeck (d : Deck q) := decide (∀ j, (d.chosen j).val<Y q)

theorem deckTape (d : Deck q) (h : plainDeck q d) :
    shortRank q (digitTape q d) = d.chosen := by
  have hh := _root_.of_decide_eq_true h
  have e : Y q=16^(pitch q) := by
    change 2^(256*q.b)=(2^4)^(64*q.b)
    rw [←Nat.pow_mul,show 4*(64*q.b)=256*q.b by omega]
  funext j
  apply Fin.ext
  apply allNibbles (pitch q) _ _ (e ▸ (ordinary q (digitTape q d) j).isLt) (e ▸ hh j)
  intro t ht
  rw [shortRank,←nibble _ _ _ ht,lookup]
  simp only [List.getElem?_map,List.getElem?_range ht,Option.map_some,Option.getD_some,digitTape]
  rw [show 64*q.b*j.val+t=j.val*pitch q+t by rw [Nat.mul_comm],
    Port.mod_at _ ht,Port.div_at _ ht]
  simp [Deck.chosen,List.getElem?_eq_getElem (show j.val<d.data.length by rw [d.size];exact j.isLt)]
#print axioms deckTape
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Signed Shared Private
open PaperCompact.Cross
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "W" => Index Graph.Signed.Data × Ranks q × AllKeys w
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
def shortMask : Op K (W) :=
  Native.filter K (fun x => decide (∀ n, (x.2.1 n).val<Y q))
def gates (d : Deck q) : Op K (W) :=
  if plainDeck q d then rankMask q (digitTape q d) else 0

theorem allShort :
    Threshold.sum (candidates q) (gates q (K:=K) (w:=w)) = shortMask q := by
  apply Op.point
  intro f x
  let r := fromRank q x.2.1
  rw [sumApp,←onceDeck q r ((shortMask q).app f x)]
  apply Ghost.sameSum
  intro z _
  have eq : (∀ n, x.2.1 n=z.chosen n) ↔ z.data=r.data := by
    have dec : z=r ↔ z.data=r.data := by cases z;unfold r;cases fromRank q x.2.1;simp
    rw [←dec]
    exact ⟨fun h => (isRank q z _).mp (fun n _ => h n),fun h n => (isRank q z _).mpr h n n.isLt⟩
  unfold gates
  split
  · next h =>
    simp only [rankMask,Native.read,decide_eq_true_eq,deckTape q z h,eq]
    split
    · next e =>
      simp only [shortMask,Native.read,decide_eq_true_eq]
      exact (ite_eq_left (fun n => by rw [(eq.mpr e) n];exact _root_.of_decide_eq_true h n)).symm
    · rfl
  · next h =>
    simp only [Op.zero_apply,shortMask,Native.read,decide_eq_true_eq]
    split
    · next e =>
      exact (ite_eq_right (fun a => h (_root_.decide_eq_true
        (fun n => by rw [← (eq.mpr e) n];exact a n)))).symm
    · rfl

theorem combineRel {F X : Type} [Ring F] {L A : F} (xs : List X) (f g : X → F)
    (h : ∀ i, OneTail.Rel L A (f i) (g i)) :
    OneTail.Rel L A (Threshold.sum xs f) (Threshold.sum xs g) := by
  induction xs with
  | nil => exact .zero
  | cons i xs ih => exact (h i).add ih

variable (p : Path) (hi : Raw.number p<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b)
def allOutlet := Threshold.sum (candidates q) fun y => Threshold.sum (candidates q) fun x =>
  if plainDeck q y && plainDeck q x then v.outlet q a fit p (digitTape q y) (digitTape q x) else 0

include hi size space in
theorem allMasked (t k : Nat) :
    b.agrees (v.outerSlot q low h j) (v.allOutlet q a fit p)
      (shortMask q * v.onePair q a fit cut d (Raw.number p) b low h j t k * shortMask q) := by
  rw [←allShort,←Threshold.right,←Threshold.right]
  apply combineRel
  intro y
  rw [←Threshold.left]
  apply combineRel
  intro x
  unfold gates
  cases a1 : plainDeck q y <;>cases a2 : plainDeck q x <;>
    simp only [Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,zero_mul,mul_zero]
  all_goals first | exact .zero | exact v.everyMasked q a fit cut d b low h j _ _ p hi size space t k
#print axioms allMasked
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Signed Shared Private
open PaperCompact.Cross
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
local notation "W" => Index Graph.Signed.Data × Ranks q × AllKeys w
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
namespace CutAt

def full : CutAt := ⟨0,0,0,0,true⟩
theorem upper {I : Type} (f : I → Nat) : full.A f (K:=K) = 1 := by
  apply Op.point;intro x z
  simp [A,full,Native.read,Op.one_apply]

theorem plain {I : Type} (f : I → Nat) (x : Op K I) : full.clips f x = x := by
  have one : full.T f (K:=K) = 1 := by
    apply Op.point;intro y z
    simp only [T,full,Native.read,Bool.true_or,ite_true,Op.one_apply]
  rw [clips,one,one_mul,mul_one]

end CutAt
variable (p : Path) (hi : Raw.number p<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b)

theorem ordinaryPair (t k : Nat) :
    v.onePair q a fit cut d i CutAt.full low h j t k =
    v.placeSlot q i (fun _ => v.sweepPair q a fit cut d i t k) := by
  simp only [onePair,commonClip,sweepPair,sendAll,maskedRun,privateRun,CutAt.plain]

include hi size space in
theorem uncutPair (t k : Nat) :
    v.allOutlet q a fit p =
    shortMask q * v.placeSlot q (Raw.number p)
      (fun _ => v.sweepPair q a fit cut d (Raw.number p) t k) * shortMask q := by
  have e := (v.allMasked q a fit cut d CutAt.full (fun _ => false) h 0 p hi size space t k).up
  rw [CutAt.upper,mul_one,mul_one,v.ordinaryPair] at e
  exact e.symm
#print axioms uncutPair
end EntryClock.Instance

namespace EntryClock.Instance
set_option synthInstance.maxSize 512
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Signed Shared Private
open PaperCompact.Cross
open Lean.Grind.Semiring PaperSupport PaperCompact
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q)
variable (d : Capped q.D (4*q.b+1)) (i : Nat)
variable (b : CutAt) (low : Nat → Bool) (h j : Nat)
variable {us : List (Op K (Index Graph.Signed.Data × Ranks q × AllKeys w))} {H : Op K (Index Graph.Signed.Data × Ranks q × AllKeys w)} {ell : Nat}
    {s : Supplier (Native.action K (Index Graph.Signed.Data × Ranks q × AllKeys w)) us H ell} (win : PaperCompact.Window s) (B n : Nat)
def tailCut : CutAt := ⟨win.low,win.high,ell-1,n,decide (n<2*B+(ell-1))⟩

theorem tailCut_eq (same : win.grade = v.outerSlot q low h j) :
    let d : CutAt := tailCut q win B n
    d.L (v.outerSlot q low h j) = win.L n ∧ d.A (v.outerSlot q low h j) = win.A n ∧
    d.T (K:=K) (v.outerSlot q low h j) = OneTail.tailBank win B n := by
  rw [←same]
  have u := win.down n
  have r := win.up n
  simp only [Native.action] at u r
  constructor
  · apply Op.point;intros;simp only [CutAt.L,tailCut,Native.read,u];grind
  constructor
  · apply Op.point;intros;simp only [CutAt.A,tailCut,Native.read,r];grind
  · apply Op.point;intros;simp only [CutAt.T,tailCut,Native.read,OneTail.tailBank,OneTail.keep,
      Bool.or_eq_true];grind

variable (p : Path) (hi : Raw.number p<2^h) (size : 64*h ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b)

include hi size space in
theorem windowPair (same : win.grade = v.outerSlot q low h j) (t k : Nat) :
    OneTail.Rel (win.L n) (win.A n) (v.allOutlet q a fit p)
      (shortMask q * v.onePair q a fit cut d (Raw.number p) (tailCut q win B n) low h j t k *
        shortMask q) := by
  have e := v.tailCut_eq q low h j win B n same
  rw [←e.1,←e.2.1]
  exact v.allMasked q a fit cut d _ low h j p hi size space t k
#print axioms windowPair
end EntryClock.Instance

namespace EntryClock.AuxStage
open Lean.Grind Lean.Grind.Semiring Graph KeySpace KeySpace.Contact PhaseClock
variable {K J : Type} [CommRing K] {n w pad : Nat}
abbrev Rest (w n pad : Nat) := Reserves w n × (Fin pad → Fin 16)
abbrev Shorts := Nat → Fin 16

def layout (s : Shorts) (k : AllKeys w) (r : Rest w n pad) : Aux w n pad :=
  (Active.restrict (fun i => (s i,k i)),r)

def Early (t : Nat) (k : AllKeys w) := ∀ i, i<t → ∀ m, 17≤m → (k i m).val=0
def Done (dst s : Shorts) (t : Nat) := ∀ i, i<t → s i=dst i
def Waiting (src s : Shorts) (n t : Nat) := ∀ i : Fin n, t≤i.val → s i=src i
instance (src s : Shorts) (n t : Nat) : Decidable (Waiting src s n t) := by
  unfold Waiting;infer_instance

variable (dst src : Shorts) (r : Rest w n pad) (u : J)
def Matches (t : Nat) (x : Data (J × Aux w n pad) K) (y : AllKeys w × Nat → K) :=
  ∀ s k, Done dst s t → Early t k → ∀ d,
    x (u,layout s k r) d = if Waiting src s n t then y (k,d) else 0

def put (s : Shorts) (t : Nat) (b : Fin 16) : Shorts :=
  fun j => if j=t then b else s j

variable {dst src r u}
theorem waiting (s : Shorts) (t : Fin n) (b : Fin 16) :
    Waiting src (put s t b) n t ↔ b=src t ∧ Waiting src s n (t+1) := by
  constructor
  · intro h
    exact ⟨by simpa [put] using h t (Nat.le_refl _),
      fun j hj => by simpa [put,show j.val≠t.val by omega] using h j (by omega)⟩
  · rintro ⟨h,e⟩ j hj
    unfold put
    split
    · next a => rw [a,h]
    · exact e _ (by omega)

theorem previous (s : Shorts) (k : AllKeys w) (t : Fin n) (b : Fin 16) (a : Keys w) :
    Active.restrict (n:=n) (Contact.put (Active.expand (layout s k r).1) t (b,a)) =
      (layout (put s t b) (replace k t a) r).1 := by
  rw [Active.update]
  funext j
  by_cases e : j=t
  · subst j;simp [layout,Active.restrict,put,replace]
  · have h : j.val≠t.val := fun h => e (Fin.ext h)
    simp [layout,Active.restrict,put,replace,h,e]

theorem now (s : Shorts) (k : AllKeys w) (t : Fin n) (h : Early (t+1) k) :
    Active.expand (layout s k r).1 t = (s t,k t) := by
  simp only [Active.expand,t.isLt,dite_true,layout,Active.restrict]
  apply Prod.ext (by rfl)
  funext j
  dsimp only
  split
  · rfl
  · exact Fin.ext (h t (by omega) j (by omega)).symm

variable {x : Data (J × Aux w n pad) K} {y : AllKeys w × Nat → K} {t : Fin n}
theorem branch (e : Matches dst src r u t x y) (s : Shorts) (k : AllKeys w)
    (a : Done dst s (t+1)) (b : Early (t+1) k) (l : Fin 16) :
    focus (fun z => x (u,Active.restrict z,r)) (Active.expand (layout s k r).1) t l =
    if l=src t ∧ Waiting src s n (t+1) then (fun z => y (replace k t z.1,z.2)) else fun _ => 0 := by
  funext z
  simp only [focus]
  rw [previous]
  have h : Done dst (put s t l) t := by
    intro i hi
    simp [put,show i≠t.val by omega,a i (by omega)]
  have m : Early t (replace k t z.1) := by
    intro i hi j hj
    simp only [replace,ite_eq_right (show i≠t.val by omega)]
    exact b i (by omega) j hj
  change x (u,layout (put s t l) (replace k t z.1) r) z.2 = _
  rw [e _ _ h m]
  simp only [waiting]
  split <;> rfl

theorem Matches.scan (e : Matches dst src r u t x y) (s : Shorts) (k : AllKeys w)
    (a : Done dst s (t+1)) (b : Early (t+1) k) (M : Contact.Matrix K w) (d : Nat) :
    Contact.scan t M x u (layout s k r) d =
    if Waiting src s n (t+1) then (bankAt t (M (dst t) (src t))).app y (k,d) else 0 := by
  have part (ls : List (Fin 16)) (nd : ls.Nodup) :
      atTick t M ls (fun z => x (u,Active.restrict z,r)) (Active.expand (layout s k r).1) d =
      if src t ∈ ls ∧ Waiting src s n (t+1) then
        (bankAt t (M (dst t) (src t))).app y (k,d) else 0 := by
    induction ls with
    | nil => simp [atTick]
    | cons l ls ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
      simp only [atTick,ih nd,branch e s k a b l,now s k t b]
      simp only [a t (Nat.lt_succ_self _),List.mem_cons]
      by_cases h : l=src t
      · subst l
        simp only [no,true_or,true_and,false_and,ite_false,add_zero]
        split
        · rfl
        · exact Op.app_zero ..
      · simp only [h,Ne.symm h,false_or,false_and,ite_false,Op.app_zero,AddCommMonoid.zero_add]
  simpa only [Contact.scan,layout,List.mem_finRange,true_and] using part _ (List.nodup_finRange 16)
#print axioms Matches.scan
end EntryClock.AuxStage

namespace EntryClock.AuxStage
open Lean.Grind Lean.Grind.Semiring Graph KeySpace KeySpace.Contact PhaseClock
variable {K J : Type} [CommRing K] {n w pad g : Nat} {h : K}
abbrev Space (K J : Type) (w n pad : Nat) := List Nat → Data (J × Aux w n pad) K
abbrev Row (K : Type) (w : Nat) := AllKeys w × Nat → K
variable (dst src : Shorts) (r : Rest w n pad) (u : J) (f : Row K w)
def Coherent (t : Nat) (x : Space K J w n pad) (a : Ghost.Series K w) :=
  ∀ l, Matches dst src r u t (x l) ((a l).app f)

variable {dst src r u f} {x : Space K J w n pad} {a : Ghost.Series K w} {t : Fin n}
theorem Coherent.diff (e : Coherent dst src r u f t x a) (l : List Nat) :
    Matches dst src r u t (x (t.val::l) + -(x l)) ((a (t.val::l) + -(a l)).app f) := by
  intro s k p q d
  change x (t.val::l) _ d + - x l _ d = _
  rw [e _ s k p q,e _ s k p q,Op.add_apply,Op.neg_apply];split <;>grind

theorem Coherent.hit (q : Plan) (L : Line K w g h) (e : Coherent dst src r u f t x a)
    (b : Nat) (i : Fin (2^(4*b))) (hs : L.src t=src t) :
    ∀ l s k, Done dst s (t+1) → Early (t+1) k → ∀ d,
      Contact.duplex t h (L.α t) (L.β t) g (L.base i) q.shift x l u (layout s k r) d =
      if Waiting src s n (t+1) then
        ((Ghost.read L t (some i,dst t) a l).app f (k,d)) else 0 := by
  intro l s k p h1 d
  unfold Contact.duplex
  rw [(e l).scan s k p h1]
  have eq : Contact.parent q.shift t x l = x (t.val::l) := rfl
  rw [eq,(e.diff l).scan s k p h1,Ghost.read]
  simp only [hs,Op.add_apply,Op.mul_apply]
  split
  · rfl
  · exact add_zero _

theorem Coherent.still (L : Line K w g h) (e : Coherent dst src r u f t x a)
    (hs : L.src t=src t) (hz : L.β t=0) :
    ∀ l s k, Done dst s (t+1) → Early (t+1) k → ∀ d,
      L.α t * x l (u,layout s k r) d =
      if Waiting src s n (t+1) then
        ((Ghost.read L t (b:=0) (none,dst t) a l).app f (k,d)) else 0 := by
  intro l s k p h1 d
  have z : (Op.scalar (0:K) : KeySpace.A K w) = 0 := by
    apply Op.point;intros;simp only [Op.scalar_apply,zero_mul,Op.zero_apply]
  have wait : Waiting src s n t ↔ src t=dst t ∧ Waiting src s n (t+1) := by
    constructor
    · intro h
      exact ⟨(h t (Nat.le_refl _)).symm.trans (p t (Nat.lt_succ_self _)),fun i hi => h i (by omega)⟩
    · rintro ⟨a,b⟩ i hi
      by_cases ht : i=t
      · subst i; exact (p _ (by omega)).trans a.symm
      · exact b i (by omega)
  have same : replace k t (k t) = k := by funext i;unfold replace;split <;>grind
  rw [e _ s k (fun i hi => p i (by omega)) (fun i hi => h1 i (by omega))]
  simp only [Ghost.read,Line.quiet,hz,z,mul_zero,add_zero,hs,wait,Op.mul_apply,bankAt]
  split <;>split <;>(try split) <;>(try simp only [Op.scalar_apply,Op.zero_apply,same,mul_zero]) <;> grind
#print axioms Coherent.hit
#print axioms Coherent.still
end EntryClock.AuxStage

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph KeySpace KeySpace.Contact PhaseClock Program Patch.Clock AuxStage
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {n w pad g : Nat}
    (fit : w≤g) (i : Nat) (dst src : Shorts) (r : Rest w n pad)
local notation "Adr" => Fin (2^v.bits)

def actualTick (g : Nat) (t : Fin n) (e : v.Call) (x : v.ContactSpace q w n pad) : v.ContactSpace q w n pad :=
  fun l y => v.eventAction q (origin v.m v.b w i) g t e x l y.1 y.2

theorem singleStep (u : Adr) (t : Fin n) (e : v.Call) (L : Line K w g v.half)
    (p : L.src t=src t) (f : AuxStage.Row K w) (z : Ghost.Series K w)
    (x : v.ContactSpace q w n pad)
    (y : Coherent dst src r (v.before u [e]) f t x z)
    (cost : L.α t=(e.inside v.half v.fetch).weight u)
    (real : L.β t=Contact.beta v.half e)
    (base : L.base=origin v.m v.b w i)
    (bounded : calls e → requestId e<2^(4*q.b)) :
    Coherent dst src r u f (t+1) (v.actualTick q i g t e x)
      (Ghost.read L t (if calls e then some (Packet.low (4*q.b) (requestId e)) else none,dst t) z) := by
  intro l s k a b d
  simp only [actualTick,eventAction]
  split
  · next h =>
    have idu : v.before u [e]=u := by
      cases e <;> first | contradiction | simp [before,Event.inside,constantPacket,Packet.low_val]
    rw [idu] at y
    have coeff : L.α t=Contact.alpha v.half e := by
      rw [cost];cases e <;>first | contradiction | rfl
    have ht : L.base (Packet.low (4*q.b) (requestId e)) = origin v.m v.b w i (requestId e) := by
      simp only [base,Packet.low,Nat.mod_eq_of_lt (bounded h)]
    rw [←ht,←real,←coeff]
    exact y.hit q L _ _ p l s k a b d
  · next h =>
    have beta : L.β t=0 := by rw [real];cases e <;> first | contradiction | rfl
    have m := y.still L p beta l s k a b d
    rw [cost] at m
    exact m
#print axioms singleStep
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph KeySpace KeySpace.Contact PhaseClock Program Patch.Clock AuxStage
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {n w pad g : Nat}
    (fit : w≤g) (i : Nat) (dst src : Shorts) (r : Rest w n pad)
local notation "Adr" => Fin (2^v.bits)
def actualTrace (g : Nat) : Nat → List v.Call → v.ContactSpace q w n pad → v.ContactSpace q w n pad
  | _, [], x => x
  | t, e::es, x =>
    if h : t<n then actualTrace g (t+1) es (v.actualTick q i g ⟨t,h⟩ e x) else x

theorem tracedWord (u : Adr) (all : List v.Call) (t : Nat) (es : List v.Call)
    (tail : all.drop t=es) (len : t+es.length=n)
    (space : ∀ e ∈ es, calls e → requestId e<2^(4*q.b))
    (x : v.ContactSpace q w n pad) (z : Ghost.Series K w) (f : AuxStage.Row K w)
    (ok : Coherent dst src r (v.before u es) f t x z) :
    Coherent dst src r u f n (v.actualTrace q i g t es x)
      (Ghost.execute (v.traceLine dst src fit u all i) t (v.spool q (fun _ => true) dst t es) z) := by
  induction es generalizing t x z with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst t;exact ok
  | cons e es ih =>
    have nxt : all.drop (t+1)=es := by rw [← List.drop_drop,tail];rfl
    have event : v.eventAt all t=e := by
      have v1 := congrArg (fun l => l[0]?) tail
      simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at v1
      rw [eventAt,v1];rfl
    have h : t<all.length := by
      have v1 := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at v1;omega
    rw [actualTrace,dite_eq_left (by simp only [List.length_cons] at len;omega),spool,Ghost.execute]
    simp only [Bool.true_and]
    apply ih _ nxt (by simp only [List.length_cons] at len;omega)
      (fun y hy => space y (List.mem_cons_of_mem _ hy))
    refine v.singleStep q i dst src r (v.before u es) ⟨t,by simp only [List.length_cons] at len;omega⟩ e
      (v.traceLine dst src fit u all i) ?_ f z x ok ?_ ?_ rfl (space _ (List.mem_cons_self ..))
    all_goals simp only [traceLine,event,nxt,h,ite_true]

def oneInput (f : Data (Adr × Aux w n pad) K) : Data (Adr × Aux w n pad) K := fun y d =>
  if ∀ t, (y.2.1 t).1 = src t then f y d else 0

def viewInput (f : Data (Adr × Aux w n pad) K) (u : Adr) : AuxStage.Row K w :=
  fun k => f (u,layout src k.1 r) k.2

theorem starter (u : Adr) (f : Data (Adr × Aux w n pad) K) :
    Coherent dst src r u (v.viewInput src r f u) 0 (q.seed (v.oneInput src f)) (Ghost.seed q 1) := by
  intro l s k _ _ d
  have h : Waiting src s n 0 ↔ ∀ t : Fin n, s t=src t :=
    ⟨fun a i => a i (Nat.zero_le _),fun a i _ => a i⟩
  have p : (∀ t : Fin n, s t=src t) → layout s k r=layout src k r := by
    intro e;unfold layout Active.restrict;simp only [e]
  simp only [Plan.seed,Ghost.seed,h]
  split
  · unfold oneInput
    change (if ∀ t : Fin n, s t=src t then f _ d else 0) = _
    rw [Op.one_apply];split
    · next e => rw [p e];rfl
    · rfl
  · split
    · exact (Op.zero_apply ..).symm
    · rfl
#print axioms tracedWord
#print axioms starter
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph KeySpace KeySpace.Contact PhaseClock Program Patch.Clock AuxStage
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {n w pad g : Nat}
    (fit : w≤g) (i : Nat) (dst src : Shorts) (r : Rest w n pad)
local notation "Adr" => Fin (2^v.bits)
variable (a : Nat) (space : 2*v.b+64*v.m ≤ 4*q.b)
local notation "N" => 256*q.D
include space in
theorem actualColumnAction
    (tail : Reserves w (N) × (Fin pad → Fin 16)) (p : v.Journey)
    (mem : p ∈ v.route q a (N))
    (f : Data (Adr × Aux w (N) pad) K) (u : Adr) (k : AllKeys w) (e : Early (N) k) (d : Nat) :
    v.actualTrace q i g 0 (v.word p) (q.seed (v.oneInput src f))
      q.start (u,layout dst k tail) d =
    (v.actionAt q dst src fit u i p 1).app
      (v.viewInput src tail f (v.before u (v.word p))) (k,d) := by
  have h := v.tracked q a _ p mem
  have cost : ∀ y ∈ v.word p, calls y → requestId y < 2^(4*q.b) :=
    fun y hy cy => Nat.lt_of_lt_of_le (h.2.2 y hy cy) (Nat.pow_le_pow_right (by decide) space)
  have m := v.tracedWord q fit i dst src tail u (v.word p) 0 (v.word p) rfl
    ((Nat.zero_add _).trans h.1) cost _ _ _ (v.starter q dst src tail _ f)
  have z := m q.start dst k (fun _ _ => rfl) e d
  rw [ite_eq_left (show Waiting src dst (N) (N) from fun j hj => False.elim (Nat.not_le_of_gt j.isLt hj))] at z
  exact z

theorem traceAppend (t : Nat) (es : List v.Call) (y : v.Call) (x : v.ContactSpace q w n pad)
    (b : t+es.length<n) :
    v.actualTrace q i g t (es++[y]) x =
    v.actualTick q i g ⟨t+es.length,b⟩ y (v.actualTrace q i g t es x) := by
  induction es generalizing x t with
  | nil =>
    simp only [List.nil_append,actualTrace,dite_eq_left (show t<n from b)];rfl
  | cons z es ih =>
    rw [List.length_cons] at b
    have h : t<n := by omega
    simp only [List.cons_append,actualTrace,dite_eq_left h]
    rw [ih _ _ (by omega)]
    congr 2
    rw [List.length_cons];omega
#print axioms actualColumnAction
#print axioms traceAppend
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) (i : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
local notation "M" => v.bankClock q a (R)
local notation "X" => v.ContactSpace q w (N) pad
local notation "T" => v.tags q a

theorem sameStop (S : Type) (G : Defect (Adr × S) K) (y : v.Vertex) :
    (v.bankClock q a G).stop y=(v.clock q a).stop y := by
  unfold bankClock clock
  obtain ⟨_|⟨t,_|⟨e,k⟩⟩,u,l⟩ := y
  · rfl
  · rfl
  · simp only [Tickets.clock,Menu.machine,Menu.stop,compile,node]
    have tr : (v.full q a G).trace e=(v.tags q a).trace e := rfl
    erw [(v.tags q a).exact e,(v.full q a G).exact e,tr]
    simp only [emit,←List.map_drop]
    cases ((v.tags q a).trace e).drop k with
    | nil => rfl
    | cons y _ => cases y <;> rfl

theorem dispatched (n : Nat) (hn : n<(N)) (p : v.Journey) (hp : p ∈ v.route q a n) :
    atSource Edge.src (tip p) (v.rawLinks q a n) =
      ((T).dispatch (tip p)).map (fun e => ⟨tip p,e.1,e.2⟩) := by
  have seen : tip p ∈ layer [(v.z q,1)] ((Tickets.clock q v.L (v.ρ q) (v.program q a)).edges (v.z q)) n := by
    cases n with
    | zero =>
      obtain rfl := List.mem_singleton.mp hp
      exact List.mem_singleton.mpr rfl
    | succ n =>
      obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hp
      obtain ⟨e,he2,h⟩ := List.mem_flatMap.mp he
      split at h
      · obtain rfl := List.mem_singleton.mp h
        rw [layer,←(T).literal q v.L (v.ρ q) (v.z q) n (by omega)]
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨e,v.rawMem q a he2,rfl⟩,rfl⟩
      · contradiction
  unfold rawLinks Tickets.labels
  rw [lookup,ite_eq_left seen]
  intro u x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rfl

variable (hp : ∀ j, v.ops.T j = Pair.part v.half g (origin v.m v.b w i j) w)
include hp fit in
theorem realStep (t : Fin (N)) (p : v.Journey) (h : p ∈ v.route q a t) (x : X) :
    Cursor.sum (fun e : v.Incidence => (M).rem (t+1) e.dst (v.actualTick q i g t e.weight x))
      (atSource Edge.src (tip p) (v.linksAt q a t)) = (M).rem t (tip p) x := by
  let f := fun e : v.Incidence => (M).rem (t+1) e.dst (v.actualTick q i g t e.weight x)
  have drop (l : List v.Incidence) :
      Cursor.sum f (atSource Edge.src (tip p) (l.filter (v.finishLink q a t))) =
      Cursor.sum f (atSource Edge.src (tip p) l) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases z : v.finishLink q a t e=true
      · unfold atSource at *
        simp only [List.filter_cons,z,ite_true];split <;>simp only [Cursor.sum,ih]
      · have none : f e=0 := by
          unfold finishLink at z
          split at z
          · next a =>
            unfold f
            erw [a,Machine.deadline,v.sameStop,ite_eq_right z]
          · contradiction
        unfold atSource at *
        simp only [List.filter_cons,ite_eq_right z,ih]
        split
        · rw [Cursor.sum,none,(bankLaws (I:=q.Count) (v.auxHalf (Y)).toLaws).leftZero]
        · rfl
  unfold linksAt
  rw [drop,v.dispatched q a _ t.isLt p h,v.sameSteps q a (R)]
  have e := (M).step _ t.isLt (tip p) x
  change Cursor.sum _ (((v.extra q a (R)).compile q _).next _ _ _ _) = _ at e
  rw [←(v.full q a (R)).next _ _ _ _ t.isLt] at e
  erw [←e,Menu.mapSum,Menu.mapSum]
  apply Chart.replace
  intro u _
  apply congrArg ((M).rem (t+1) u.1)
  funext l y d
  exact (v.delivered q a _ fit hp t t.isLt u.2 x l y.1 y.2 d).symm
#print axioms realStep
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) (i : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
local notation "M" => v.bankClock q a (R)
local notation "X" => v.ContactSpace q w (N) pad
local notation "T" => v.tags q a
variable (hp : ∀ j, v.ops.T j = Pair.part v.half g (origin v.m v.b w i j) w)

def remain (x : X) (t : Nat) (p : v.Journey) :=
  (M).rem t (tip p) (v.actualTrace q i g 0 (v.word p) x)

include hp fit in
theorem clockSum (x : X) (t : Nat) (ht : t≤(N)) :
    Cursor.sum (v.remain q a (g:=g) i x t) (v.route q a t) =
    (M).rem 0 (v.z q) x := by
  induction t with
  | zero =>
    change (M).rem 0 (v.z q) x + 0 = _
    exact (bankLaws (v.auxHalf (Y)).toLaws).rightZero _
  | succ t ih =>
    let law := bankLaws (I:=q.Count) (v.auxHalf (Y)).toLaws
    rw [← ih (by omega),route,paths.eq_2,fold law]
    apply Chart.replace
    intro p h
    refine Eq.trans ?_ (v.realStep q a fit i hp ⟨t,ht⟩ p h (v.actualTrace q i g 0 (v.word p) x))
    apply Chart.replace
    intro e _
    have l := (v.tracked q a t p h).1
    have r : 0+(v.word p).length<(N) := by rw [l,Nat.zero_add];exact ht
    have idt : (⟨_,r⟩ : Fin (N))=⟨t,ht⟩ := Fin.ext (by simp [l])
    rw [remain,word,v.traceAppend q i _ _ _ _ r,idt]
    rfl

def stops (p : v.Journey) := (v.clock q a).stop (tip p)
#print axioms clockSum
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) (i : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
local notation "M" => v.bankClock q a (R)
local notation "X" => v.ContactSpace q w (N) pad
local notation "T" => v.tags q a
variable (hp : ∀ j, v.ops.T j = Pair.part v.half g (origin v.m v.b w i j) w)
open AuxStage KeySpace.Contact
theorem liveExit (p : v.Journey) (h : p ∈ v.route q a (N)) : v.stops q a p=true := by
  have pos : 0<(N) := by have := q.size; have := q.pos; omega
  generalize e : (N)=m at h pos
  cases m with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp l
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have hit := (List.mem_filter.mp hx).2
      rw [finishLink,ite_eq_left e.symm] at hit
      exact hit
    · contradiction

def finished (x : X) (p : v.Journey) := v.actualTrace q i g 0 (v.word p) x

include hp fit in
theorem acceptedSum (x : Data (Adr × Y) K) :
    (v.enriched (R)).accepted q (v.auxHalf (Y)) (v.auxOp q (Y)) (fun d => decide (a≤d)) x =
      Cursor.sum (v.finished q (g:=g) i (q.seed x)) (v.route q a (N)) q.start := by
  have h := v.clockSum q a fit i hp (q.seed x) (N) (Nat.le_refl _)
  change (v.auxOp q (Y)).act ((M).traceSum (v.z q) (bankLaws (v.auxHalf (Y)).toLaws))
    (q.seed x) q.start = _
  erw [Machine.evaluation,←h]
  apply congrArg (fun f : X => f q.start)
  apply Chart.replace
  intro p mem
  erw [remain,Machine.deadline,v.sameStop,ite_eq_left (v.liveExit q a p mem),finished]

variable (space : 2*v.b+64*v.m ≤ 4*q.b)
include hp fit space in
theorem acceptedColumn (dst src : Shorts) (tail : Rest w (N) pad)
    (f : Data (Adr × Y) K) (u : Adr) (k : AllKeys w) (e : Early (N) k) (d : Nat) :
    (v.enriched (R)).accepted q (v.auxHalf (Y)) (v.auxOp q (Y)) (fun z => decide (a≤z))
      (v.oneInput src f) (u,layout dst k tail) d =
    Threshold.sum (v.route q a (N)) (fun p =>

        (v.actionAt q dst src fit u i p 1).app (v.viewInput src tail f (v.before u (v.word p))) (k,d)) := by
  rw [v.acceptedSum q a fit i hp]
  let F := v.finished q (g:=g) i (q.seed (v.oneInput src f))
  have read (l : List v.Journey) :
      Cursor.sum F l q.start (u,layout dst k tail) d =
      Threshold.sum l (fun p => F p q.start (u,layout dst k tail) d) := by
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rw [Cursor.sum,Threshold.sum,←ih]
      rfl
  rw [read]
  apply Ghost.sameSum
  intro p hm
  exact v.actualColumnAction q fit i dst src a space tail p hm f u k e d
#print axioms acceptedColumn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program Shared
open AuxStage KeySpace.Contact
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) {H i : Nat}
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
variable (hp : ∀ j, v.ops.T j = Pair.part v.half g (origin v.m v.b w i j) w)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (cut : v.markers q a ≤ C q)
    (hi : i<2^H) (size : 64*H ≤ q.D) (cap : Capped q.D (4*q.b+1))

include hp space cut hi size cap in
theorem localAccepted (dst src : Shorts) (tail : Rest w (N) pad)
    (f : Data (Adr × Y) K) (u : Adr) (k : AllKeys w) (e : Early (N) k) (d : Nat) :
    (v.enriched (R)).accepted q (v.auxHalf (Y)) (v.auxOp q (Y)) (fun z => decide (a≤z))
      (v.oneInput src f) (u,layout dst k tail) d =
      (v.localPaths q dst src fit a i).app (fun z => v.viewInput src tail f z.1 z.2) (u,k,d) := by
  rw [v.acceptedColumn q a fit i hp space dst src tail f u k e d]
  have h := v.restored_read q dst src fit a cut hi size space cap 0 0
    (fun z => v.viewInput src tail f z.1 z.2.2.2.2) u
    (fun _ _ => false,fun _ => true,shortRank q dst,k,d)
  rw [v.restored_paths] at h
  simp only [Private.finish,Shared.result,Op.mul_apply,Private.pull,id_eq,Graph.Signed.b,
    Contact.spectator,Shared.matrix,widen,Op.one_apply,Private.spread,ite_true,implies_true] at h
  exact h.symm
#print axioms localAccepted
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
   {w g0 H N : Nat} (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)

def atReturn (w : Nat) : Tick K :=
  let z := readData q t r
  ⟨t,boundedAt v.m v.b w i (z.1.getD 0),0,readSrc q t r,z.1.isSome,0,0⟩

def enabledAt : Bool := alignedDigit q.b i r && testPair q r

def returnEdge (w : Nat) : Static.Edge K (pool q) :=
  let z := v.atReturn q i t r w
  ⟨marker i _ _ (ahead q d t (nul q,r) (nul q,r)), stableJob z (enabledAt q i r),z.leaf⟩

def returnDeck (w : Nat) := branch fun r => [v.returnEdge q d i t r w]

theorem returnLen (w : Nat) : (v.returnDeck q d i t w).length = tails q := by
  rw [←Nat.mul_one (tails q)]
  apply branchLen
  intro r
  rfl

theorem listed (e : Static.Edge K (pool q)) (he : e ∈ v.returnDeck q d i t w) :
    ∃ r, e = v.returnEdge q d i t r w := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  exact ⟨_,List.mem_singleton.mp h⟩
variable (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
  (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)
def returnRows : GridRows K (pool q) H g0 w N where
  ids := hs
  f j := v.returnDeck q d j t w
  diff := unique
  cap := cap
  legal j hj e he := by
    obtain ⟨r,rfl⟩ := v.listed q d j t e he
    exact ⟨rfl,small j hj,allocation (small j hj) room _⟩

local notation "U" => v.returnRows q d t hs unique small cap room
theorem deckBound : (U).Legal (tails q) := by
  intro j _
  exact Nat.le_of_eq (v.returnLen q d j t w)

theorem deckTags : ∀ j ∈ (U).ids, ∀ e ∈ (U).f j,
    on true e.job.slot = true ∧ e.job.slot ∈ Slot.catalogue := by
  intro j _ e he
  obtain ⟨r,rfl⟩ := v.listed q d j t e he
  exact Static.allowed (v.atReturn q j t r w) (enabledAt q j r)

#print axioms returnRows
#print axioms deckBound
#print axioms deckTags
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
   {w g0 H N : Nat} (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q))
   (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
   (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)
variable (hm : 2 ≤ pool q)
   (p : Twin.Use g0 w (Twin.outer (EntryClock.Contact.Phase.Static.chart H (pool q)) w).size)
   (z : Twin.Source (EntryClock.Contact.Phase.Static.chart H (pool q)) w) (s : Scalars K)

def returnStage := (v.returnRows q d t hs unique small cap room).built hm p z s true (tails q)

theorem returnAction {x : Port.Bank K} {F : Twin.Signal Control K w}
    (input : Twin.Slot.Matches z (2*g0) x F) :
    Twin.Slot.Matches z (2*g0)
      ((v.returnStage q d t hs unique small cap room hm p z s).eval s.c x)
      (EntryClock.Contact.Phase.lift (total (EntryClock.Contact.Arc.done s.c g0 w) (v.returnRows q d t hs unique small cap room).arcs) F) :=
  (v.returnRows q d t hs unique small cap room).exactRead hm p z s true (v.deckBound q d t hs unique small cap room)
    (v.deckTags q d t hs unique small cap room) input

theorem returnCharge (J : Nat) (rate : Nat → Nat) :
    let V := (2^pool q)^H * (Chirp.M w)^17
    let b := v.returnStage q d t hs unique small cap room hm p z s
    b.fee ≤ effort N 16 (18 * tails q) * V ∧
    b.cost J rate = 32 * (J*V*rate w) :=
  (v.returnRows q d t hs unique small cap room).price hm p z s true (tails q) J rate

#print axioms returnAction
#print axioms returnCharge
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
   {w g0 H N : Nat} (fit : w ≤ g0) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
variable (f : ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K) (x : Control) (b : Ranks q) (p : AllKeys w) (n : Nat)
def restrictAt (y : Control × Place w) :=
  f (LocalStep.cell (y.1.1,x.2) b (KeySpace.Contact.replace p t y.2.1) y.2.2)

local notation "R" => v.returnEdge q d i t r w
local notation "E" => v.returning q fit d i t r
theorem rightWire : (R).atPt.wire = (E).wire i (ahead q d t (nul q,r) (nul q,r)) := by
  simp only [returnEdge,marker,Static.Point.wire,returning,LocalStep.wire,Nat.zero_mod,ite_self]

theorem modelStep (ok : (R).job.box g0 (R).start w v.half = (v.outputGate q fit i t r).r) :
    ((R).arc.done v.half g0 w).app (v.restrictAt q t f x b p) (Static.put x.1,p t,n) =
    (atSite i (LocalStep.op q i t (E))).app f (LocalStep.cell x b p n) := by
  rw [Static.Edge.entry,LocalStep.step _ i (ahead q d t (nul q,r) (nul q,r)),ok,
    ←Static.Edge.weight _ x,←v.rightWire q fit d i t r]
  simp only [restrictAt,Stationary.Grid.Wire.head_src,Stationary.Grid.Wire.move]
  have zz : (R).atPt.wire.shift x.2.2 = x.2.2 := by
    funext k;simp [Static.Point.wire,Stationary.Grid.Wire.shift]
  rw [zz,(R).atPt.pages]
  rfl
theorem realReply :
    (R).job.box g0 (R).start w v.half = (v.outputGate q fit i t r).r := by
  change (stableJob (v.atReturn q i t r w) (enabledAt q i r)).box
    g0 (v.atReturn q i t r w).leaf w v.half = _
  rw [Static.response _ _ _ fit]
  cases ea : alignedDigit q.b i r <;> cases et : testPair q r <;>
    simp only [enabledAt,ea,et,outputGate,screened,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,ite_false,ite_true,nullPiece] <;> rfl

theorem rightStep :
    ((R).arc.done v.half g0 w).app (v.restrictAt q t f x b p) (Static.put x.1,p t,n) =
    (atSite i (LocalStep.op q i t (E))).app f (LocalStep.cell x b p n) :=
  v.modelStep q fit d i t r f x b p n (v.realReply q fit d i t r)

#print axioms rightStep
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
   {w g0 H N : Nat} (fit : w ≤ g0) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q))
variable (f : ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w) (n : Nat)
def fullReturn (hs : List Nat) :=
  Threshold.sum hs fun i => atSite i
    (Threshold.sum (v.returningList q fit d i t) (LocalStep.op q i t))

theorem combinedStep (hs : List Nat)
    (he : ∀ i r, ((v.returnEdge q d i t r w).job.box g0 (v.returnEdge q d i t r w).start w v.half)
      = (v.outputGate q fit i t r).r) :
    (total (EntryClock.Contact.Arc.done v.half g0 w)
      ((hs.flatMap (fun i => v.returnDeck q d i t w)).map Static.Edge.arc)).app
      (v.restrictAt q t f x b p) (Static.put x.1,p t,n) =
    (v.fullReturn q fit d t hs).app f (LocalStep.cell x b p n) := by
  rw [toSum,fullReturn,Private.sumApp,Threshold.bind_sum,Private.sumApp]
  apply Ghost.sameSum
  intro i _
  simp only [returnDeck,returningList,branch,Shared.spread,Threshold.bind_sum,Threshold.single,
    atSite,Private.sumApp]
  apply Ghost.sameSum;intro j _
  apply Ghost.sameSum;intro k _
  apply Ghost.sameSum;intro l _
  exact v.modelStep q fit d i t (j,k,l) f x b p n (he _ _)

#print axioms combinedStep
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
   {w g0 H N : Nat} (fit : w ≤ g0) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q))
   (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
   (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)
variable (hm : 2 ≤ pool q)
   (useRow : Twin.Use g0 w (Twin.outer (Static.chart H (pool q)) w).size)
   (z : Twin.Source (Static.chart H (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
theorem nativeReturn (row : Port.Bank K)
    (input : Twin.Slot.Matches z (2*g0) row (fun h y u => v.restrictAt q t (f h) x b p (y,u)))
    (h n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : z.chart.ok (Static.put x.1,p t)) :
    (v.returnStage q d t hs unique small cap room hm useRow z s).eval s.c row
      h n (z.chart.rank (Static.put x.1,p t)).val =
      (v.fullReturn q fit d t hs).app (f h) (LocalStep.cell x b p n) := by
  have e := v.returnAction q d t hs unique small cap room hm useRow z s input h n
    (z.chart.rank (Static.put x.1,p t)).val hn (Nat.lt_of_lt_of_eq (z.chart.rank _).isLt z.size)
  simp only [z.chart.read_rank _ ok,EntryClock.Contact.Phase.lift] at e
  rw [e]
  rw [hc]
  exact v.combinedStep q fit d t (f h) x b p n hs (fun i r => v.realReply q fit d i t r)
#print axioms nativeReturn
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)
theorem tapeRank (s t : Nat → Fin 16) :
    shortRank q s = shortRank q t ↔ ∀ j, j<pitch q*q.B → s j=t j := by
  have read (u : Nat → Fin 16) (j : Fin q.B) (r : Nat) (hr : r<pitch q) :
      (shortRank q u j).val / 16^r % 16 = (u (pitch q*j.val+r)).val := by
    rw [shortRank,←nibble _ _ _ hr,lookup]
    simp only [List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.getD_some]
  constructor
  · intro e a ha
    have pos : 0<pitch q := Nat.mul_pos (by decide) q.pos
    let j : Fin q.B := ⟨a/pitch q,(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])⟩
    have h := (read s j _ (Nat.mod_lt a pos)).symm.trans
      ((congrArg (fun f : Ranks q => (f j).val / 16^(a%pitch q) % 16) e).trans
        (read t j _ (Nat.mod_lt a pos)))
    exact Fin.ext (by simpa only [j,Nat.div_add_mod] using h)
  · intro h
    have dim : Y q=16^(pitch q) := by
      change 2^(256*q.b)=(2^4)^(64*q.b)
      rw [←Nat.pow_mul,show 4*(64*q.b)=256*q.b by omega]
    funext j
    apply Fin.ext
    apply allNibbles (pitch q) _ _ (dim ▸ (ordinary q s j).isLt) (dim ▸ (ordinary q t j).isLt)
    intro r hr
    rw [read _ _ _ hr,read _ _ _ hr,h _ (by
      have := Nat.mul_le_mul_left (pitch q) j.isLt
      rw [Nat.mul_succ] at this
      omega)]

def matchDeck (dst : Nat → Fin 16) (z : Deck q) :=
  plainDeck q z=true ∧ agreesPad q (digitTape q z) dst

def combineTape (dst : Nat → Fin 16) (s : Fin (ticks q) → Fin 16) (j : Nat) :=
  if h : j<ticks q then s ⟨j,h⟩ else dst j

theorem onlySource (dst : Nat → Fin 16) (s : Fin (ticks q) → Fin 16) (z : Deck q) :
    (matchDeck q dst z ∧ ∀ t, s t=digitTape q z t) ↔
      z.data=(fromRank q (shortRank q (combineTape q dst s))).data := by
  let r := shortRank q (combineTape q dst s)
  have dec : z=fromRank q r ↔ z.data=(fromRank q r).data := by
    generalize fromRank q r=d
    cases z;cases d;simp
  rw [←dec,←isRank]
  constructor
  · rintro ⟨⟨plain,pad⟩,hit⟩ j _
    rw [←deckTape q z plain]
    apply congrFun
    apply (tapeRank ..).mpr
    intro a ha
    unfold combineTape;split
    · exact hit ⟨_,by assumption⟩
    · exact (padSpan ..).mp pad _ (by omega) ha
  · intro h
    have eq : r=z.chosen := funext (fun j => h j j.isLt)
    have plain : plainDeck q z=true := _root_.decide_eq_true (fun j => by
      rw [←eq];exact (ordinary q _ j).isLt)
    rw [←deckTape q z plain] at eq
    have atPos := (tapeRank ..).mp eq
    refine ⟨⟨plain,(padSpan ..).mpr ?_⟩,?_⟩
    · intro j hj ha
      simpa only [combineTape,dite_eq_right (Nat.not_lt.mpr hj)] using atPos j ha
    · intro j
      have pos : 0<pitch q := Nat.mul_pos (by decide) q.pos
      have len : j.val<pitch q*q.B := by
        rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul pos).mp (q.blockFits j.isLt)
      simpa only [combineTape,dite_eq_left j.isLt] using atPos j len
#print axioms onlySource
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program Shared
open AuxStage KeySpace.Contact
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) {H i : Nat}
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
local notation "W" => q.Count × (Adr × Y) × Nat

theorem allInputs (dst : Shorts) (f : Data (Adr × Y) K) (z : W) :
    letI := Classical.propDecidable
    Threshold.sum (candidates q) (fun x =>
      if matchDeck q dst x then q.seed (v.oneInput (digitTape q x) f) z.1 z.2.1 z.2.2 else 0) =
      q.seed f z.1 z.2.1 z.2.2 := by
  classical
  let s : Fin (N) → Fin 16 := fun i => (z.2.1.2.1 i).1
  rw [←onceDeck q (fromRank q (shortRank q (combineTape q dst s))) (q.seed f z.1 z.2.1 z.2.2)]
  apply Ghost.sameSum
  intro x _
  simp only [←onlySource]
  by_cases h : matchDeck q dst x
  · simp only [h,ite_true,true_and,Plan.seed]
    split
    · rfl
    · split <;>rfl
  · simp [h]

theorem opPartition {X Z : Type} (A : Op K X) (l : List Z) (p : Z → Prop)
    (F : Z → X → K) (f : X → K) (x : X) :
    letI := Classical.propDecidable
    (∀ y, Threshold.sum l (fun z => if p z then F z y else 0) = f y) →
    A.app f x = Threshold.sum l (fun z => if p z then A.app (F z) x else 0) := by
  classical
  intro h
  rw [←funext h]
  clear h
  induction l with
  | nil => exact A.app_zero x
  | cons z zs ih =>
    rw [Threshold.sum]
    by_cases e : p z
    · simp only [Threshold.sum,e,ite_true]
      rw [A.linear]
      exact congrArg (_+·) ih
    · simp only [Threshold.sum,ite_eq_right e,AddCommMonoid.zero_add]
      exact ih

variable (hp : ∀ j, v.ops.T j = Pair.part v.half g (origin v.m v.b w i j) w)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (cut : v.markers q a ≤ C q)
    (hi : i<2^H) (size : 64*H ≤ q.D) (cap : Capped q.D (4*q.b+1))
include hp space cut hi size cap in
theorem allAccepted (dst : Shorts) (tail : Rest w (N) pad)
    (f : Data (Adr × Y) K) (u : Adr) (k : AllKeys w) (e : Early (N) k) (d : Nat) :
    (v.enriched (R)).accepted q (v.auxHalf (Y)) (v.auxOp q (Y)) (fun z => decide (a≤z))
      f (u,layout dst k tail) d =
      letI := Classical.propDecidable
      Threshold.sum (candidates q) (fun x =>
        if matchDeck q dst x then
          (v.localPaths q dst (digitTape q x) fit a i).app
            (fun z => v.viewInput (digitTape q x) tail f z.1 z.2) (u,k,d)
        else 0) := by
  classical
  simp only [←v.localAccepted q a fit hp space cut hi size cap dst _ tail f u k e d]
  simp only [Home.accepted,auxOp,tapeRep]
  exact opPartition _ (candidates q) (matchDeck q dst)
    (fun x (z : W) => q.seed (v.oneInput (digitTape q x) f) z.1 z.2.1 z.2.2)
    (fun z => q.seed f z.1 z.2.1 z.2.2) (q.start,(u,layout dst k tail),d)
    (v.allInputs q dst f)
#print axioms allAccepted
end EntryClock.Instance

namespace EntryClock.Instance.LocalStep
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
open Graph.Signed.Stationary.Grid
variable {K : Type} [CommRing K] {q : Plan} {w b : Nat} (e : LocalStep K q b w)
variable (i : Nat) (h : e.src.val<e.dst.val)
local notation "U" => Fin (2^b)
local notation "X" => (Nat → U) × Graph.Signed.Index (Bank q w)
local notation "W" => e.wire i h

def amount (u : U) := (e.core u).app (fun _ => 1) ((fun _ => ⟨0,Nat.pow_pos (by decide)⟩),0)

theorem amountOk (h : e.scalarOnly) (u : U) :
    e.core u=Op.scalar (e.amount u) := by
  obtain ⟨c,k⟩ := h u
  rw [amount,k,Op.scalar_apply,mul_one]
theorem moveOnly (z : e.scalarOnly) (t : Fin (Shared.ticks q)) (f : (X) → K) (x : Control)
    (r : Ranks q) (p : AllKeys w) (n : Nat) :
    (atSite i (LocalStep.op q i t e)).app f (cell x r p n) =
      (((W).head : Line K).c x * e.amount (decode b x.2.2 i)) *
        f (cell ((W).move x) r p n) := by
  have k : KeySpace.Contact.replace p t (p t)=p := by
    funext u;change (if u=t.val then p t else p u)=p u
    split
    · next h => rw [h]
    · rfl
  rw [e.step i h,e.amountOk z,Op.scalar_apply,mul_assoc];dsimp only;rw [k]
#print axioms moveOnly
end EntryClock.Instance.LocalStep

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence

def movingStep (i : Nat) (t : Fin (Shared.ticks q)) (e : Lab) :=
  v.outgoing q a fit cut d i t e.1 e.2
def movingList := branch (q:=q) fun r =>
  ((v.linksAt q a t).filter (fun e => !calls e.weight)).map (fun e => (r,e))

theorem markerRoom : 2 ≤ pool q := by
  have l : 2 ≤ P q := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤1024*q.b by have := q.pos;omega)
  rw [pool,Nat.succ_mul (count q)]
  exact Nat.le_trans l (Nat.le_add_left ..)

local notation "ST" => v.movingStep q a fit cut d
def patternAt : Wire.Pattern K (Lab) (2^h) (pool q) (2^h) (Raw.width v.bits) k where
  height := h
  ids := Raw.number
  inject p q a c ne := by
    intro eq
    apply ne
    rw [← (Raw.named p).1,← (Raw.named q).1,a,c,eq]
  fits p a := a ▸ (Raw.named p).2
  two := markerRoom q
  owner j := some (Raw.owner h j)
  labels := v.movingList q a t
  recv p e := ((ST) (Raw.number p) t e).dst
  side p e := .step ((ST) (Raw.number p) t e).src
  distinct p e j eq := by
    cases eq
    exact fun l => Nat.ne_of_lt (ahead q d t _ _) (congrArg Fin.val l)
  xorAt p e j := if j.val=Raw.number p then
    ⟨((ST) (Raw.number p) t e).mask%2^v.bits,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Raw.bits _))⟩
    else ⟨0,Nat.pow_pos (by decide)⟩
  cost p e x _ := ((ST) (Raw.number p) t e).amount (Packet.low v.bits (x (Raw.number p)))
  offset _ _ _ := ⟨0,Nat.pow_pos (by decide)⟩
  grade _ _ f _ := if f then 1 else -1
  unit _ _ _ _ := by split <;> exact Nat.le_refl 1
#print axioms patternAt
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence
local notation "ST" => v.movingStep q a fit cut d
local notation "PAT" => v.patternAt q a fit cut d t h k

variable (p : PaperCompact.Cross.Path) (hp : p.length=h) (e : Trailer q × v.Incidence)
local notation "S0" => (ST) (Raw.number p) t e

theorem movingUp : (S0).src.val < (S0).dst.val := ahead q d t _ _
local notation "SW" => LocalStep.wire (S0) (Raw.number p) (v.movingUp q a fit cut d t p e)

include hp in
theorem sameWire : (PAT).wire p e=(SW) := by
  have ho : Raw.owner h (Raw.number p)=p := hp ▸ (Raw.named p).1
  have hx : Raw.number p<2^h := hp ▸ (Raw.named p).2
  unfold Wire.Pattern.wire LocalStep.wire
  congr 1
  funext j
  by_cases e0 : j=Raw.number p
  · subst j;simp only [patternAt,ho,dite_eq_left hx,ite_true]
  · simp only [patternAt,ite_eq_right e0]
    split <;>first | rfl | split <;> rfl

include hp in
theorem sameAmount (x : Reg) :
    ((PAT).atom p e).c x = (S0).amount (Packet.low v.bits (x (Raw.number p))) := by
  have ho : Raw.owner h (Raw.number p)=p := hp ▸ (Raw.named p).1
  simp only [Wire.Pattern.atom,Wire.Pattern.projection,patternAt,ho,ite_true]

theorem movingScalar (he : e ∈ v.movingList q a t) : (S0).scalarOnly := by
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp g
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp g
  obtain ⟨_,oe,rfl⟩ := List.mem_map.mp g
  exact v.activeScalar q a fit cut d _ t _ _ (by simpa using (List.mem_filter.mp oe).2)
#print axioms sameWire
#print axioms sameAmount
#print axioms movingScalar
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence
local notation "ST" => v.movingStep q a fit cut d
local notation "PAT" => v.patternAt q a fit cut d t h k

variable (p : PaperCompact.Cross.Path) (hp : p.length=h) (e : Trailer q × v.Incidence)
local notation "S0" => (ST) (Raw.number p) t e
local notation "SW" => LocalStep.wire (S0) (Raw.number p) (v.movingUp q a fit cut d t p e)

local notation "XL" => (Nat → Addr) × Graph.Signed.Index (Bank q w)
def unfoldView (f : (XL) → K) (r : Ranks q) (b : AllKeys w) (x : Index Graph.Signed.Data) :=
  f (LocalStep.cell (Graph.Signed.index x) r b x.2.2.2)

include hp in
theorem movingLine (he : e ∈ v.movingList q a t)
    (f : (XL) → K) (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) :
    (atSite (Raw.number p) (LocalStep.op q (Raw.number p) t (S0))).app f (LocalStep.cell x r b n) =
    (execute ((PAT).deck.entry p e)).app (v.unfoldView q f r b) (bundle x n) := by
  rw [LocalStep.moveOnly _ _ (v.movingUp q a fit cut d t p e)
      (v.movingScalar q a fit cut d t p e he)]
  let a0 := (PAT).atom p e
  have m0 : a0.mask x.2.2=0 := rfl
  have g := ((PAT).wire p e).line_src a0 x
  have w0 := v.sameWire q a fit cut d t h k p hp e
  have src : ((PAT).deck.entry p e).src x=(SW).move x := by
    rw [←w0]
    exact g.1
  have c : ((PAT).deck.entry p e).c x=
      ((SW).head : Graph.Signed.Line K).c x *
        (S0).amount (Packet.low v.bits (x.2.2 (Raw.number p))) := by
    rw [←w0,←v.sameAmount q a fit cut d t h k p hp e x.2.2]
    exact g.2.1
  have mask : ((PAT).deck.entry p e).mask x=0:=g.2.2.trans m0
  simp only [Graph.Signed.execute,Graph.Signed.index,bundle,src,c,mask,Nat.xor_zero]
  rfl
#print axioms movingLine
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence
local notation "ST" => v.movingStep q a fit cut d
local notation "PAT" => v.patternAt q a fit cut d t h k

variable (p : PaperCompact.Cross.Path) (hp : p.length=h) (e : Trailer q × v.Incidence)
local notation "S0" => (ST) (Raw.number p) t e
local notation "SW" => LocalStep.wire (S0) (Raw.number p) (v.movingUp q a fit cut d t p e)

open Graph.Signed.Stationary
local notation "XL" => (Nat → Addr) × Graph.Signed.Index (Bank q w)
local notation "Hs" => List.map Raw.number (leaves [] h)

def movingMass (hs : List Nat) :=
  Threshold.sum hs fun j => atSite j (Threshold.sum (v.movingList q a t)
    (fun z => LocalStep.op q j t ((ST) j t z)))

theorem entireMove (f : (XL) → K) (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) :
    (v.movingMass q a fit cut d t (Hs)).app f (LocalStep.cell x r b n) =
    (Graph.Signed.run (PAT).deck.graph).app (v.unfoldView q f r b) (bundle x n) := by
  have eq (l : Graph.Signed.Table K) :
      Graph.Signed.run l = Threshold.sum l Graph.Signed.execute := by
    induction l with
    | nil => rfl
    | cons y ys ih => rw [Graph.Signed.cons,ih,Threshold.sum]
  rw [movingMass,Threshold.mapped,eq,Wire.Deck.graph,Threshold.bind_sum,Private.sumApp,Private.sumApp]
  apply Ghost.sameSum
  intro y hy
  have l : y.length=h := by simpa using (Single.depth [] h).2 y hy
  rw [siteSum,Threshold.bind_sum,Private.sumApp,Private.sumApp]
  apply Ghost.sameSum
  intro z hz
  rw [Wire.singleton,Threshold.single]
  exact v.movingLine q a fit cut d t h k y l z hz f x r b n
#print axioms entireMove
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence
local notation "ST" => v.movingStep q a fit cut d
local notation "PAT" => v.patternAt q a fit cut d t h k

variable (p : PaperCompact.Cross.Path) (hp : p.length=h) (e : Trailer q × v.Incidence)
local notation "S0" => (ST) (Raw.number p) t e
local notation "SW" => LocalStep.wire (S0) (Raw.number p) (v.movingUp q a fit cut d t p e)

open Graph.Signed.Stationary
local notation "XL" => (Nat → Addr) × Graph.Signed.Index (Bank q w)
local notation "Hs" => List.map Raw.number (leaves [] h)

def staticList := branch (q:=q) fun r =>
  ((v.linksAt q a t).filter (fun e => calls e.weight)).map (fun e => (r,e))
def staticMass (hs : List Nat) :=
  Threshold.sum hs fun j => atSite j (Threshold.sum (v.staticList q a t)
    (fun z => LocalStep.op q j t ((ST) j t z)))

theorem staticMember (he : e ∈ v.staticList q a t) :
    ((ST) i t e).still := by
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp g
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp g
  obtain ⟨_,oe,rfl⟩ := List.mem_map.mp g
  exact v.stillOut q a fit cut d i t _ _ (List.mem_filter.mp oe).2

theorem twoLists {Y Z : Type} [Ring Z] (f : Y → Bool) (us : List Y) (g : Y → Z) :
    Threshold.sum us g =
    Threshold.sum (us.filter fun x => !f x) g + Threshold.sum (us.filter f) g := by
  induction us with
  | nil => rw [Threshold.sum,List.filter_nil,List.filter_nil,Threshold.sum,add_zero]
  | cons x xs ih =>
    cases h : f x <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
        ite_false,Threshold.sum,ih] <;> grind

theorem separate (hs : List Nat) :
    Threshold.sum hs (fun j => atSite j (v.forwardArcs q a fit cut d j (Shared.tick q t))) =
    v.movingMass q a fit cut d t hs + v.staticMass q a fit cut d t hs := by
  rw [movingMass,staticMass,Threshold.add]
  apply Ghost.sameSum
  intro j _
  rw [forwardArcs,onTick,←siteAdd]
  apply congrArg
  simp only [outgoingList,movingList,staticList,branch,Shared.spread,Threshold.bind_sum,
    Threshold.mapped,Threshold.add]
  apply Ghost.sameSum;intro _ _
  apply Ghost.sameSum;intro _ _
  apply Ghost.sameSum;intro _ _
  exact twoLists (fun x : v.Incidence => calls x.weight) _ _
#print axioms separate
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut

open Graph.Signed.Stationary.Grid
variable (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Lab" => Trailer q × v.Incidence
local notation "ST" => v.movingStep q a fit cut d
local notation "PAT" => v.patternAt q a fit cut d t h k

variable (p : PaperCompact.Cross.Path) (hp : p.length=h) (e : Trailer q × v.Incidence)
local notation "S0" => (ST) (Raw.number p) t e
local notation "SW" => LocalStep.wire (S0) (Raw.number p) (v.movingUp q a fit cut d t p e)

open Graph.Signed.Stationary
local notation "XL" => (Nat → Addr) × Graph.Signed.Index (Bank q w)
local notation "Hs" => List.map Raw.number (leaves [] h)

open Graph.Signed.Stationary.Route OccupiedCube.Substitute OccupiedCube.Price PaperCompact
variable [DecidableEq K] (s : Scalars K) (r : Ranks q) (b : AllKeys w) (j : Nat)
local notation "SF" => Wire.Pattern.deck (PAT)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)

omit [DecidableEq K] in
theorem movingRead (hd : 2 ≤ j) {x : Port.Bank K} (f : Nat → (XL) → K)
    (r0 : Holds (AL) k (Wire.Deck.homes (SF) |>.zone [] j) x (fun l => v.unfoldView q (f l) r b))
    (support : ∀ l y, (SF).homes.zone [] j (Graph.Signed.index y) ≠ true →
      v.unfoldView q (f l) r b y=0) :
    Holds (AL) k ((SF).homes.zone [] j) ((SF).read s j x)
      (fun l y => (v.movingMass q a fit cut d t (Hs)).app (f l)
        (LocalStep.cell (Graph.Signed.index y) r b y.2.2.2)) := by
  have old := (SF).result s j hd r0
  intro z ok live l n hn
  have e := old z ok live l n hn
  have eq :
      (LocalSum.cut K (fun z => Graph.Signed.index z) ((SF).homes.moving.tail [] j)).app
        (v.unfoldView q (f l) r b) = v.unfoldView q (f l) r b := by
    funext y;rw [LocalSum.test]
    split
    · rfl
    · next u => exact (support _ _ u).symm
  dsimp only at e
  rw [eq] at e
  exact e.trans (v.entireMove q a fit cut d t h k (f l) z r b n).symm
#print axioms movingRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open OccupiedCube.Substitute OccupiedCube.Price PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
    (q : PhaseClock.Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
    (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
    (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Hs" => List.map Raw.number (leaves [] h)
local notation "SF" => Wire.Pattern.deck (v.patternAt q a fit cut d t h k)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "XL" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
theorem distinctHomes : (Hs).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (Wire.noRepeat [] h))
  intro p p' hp hp' ne eq
  apply ne
  rw [←(Raw.named p).1,←(Raw.named p').1,(Single.depth [] h).2 p hp,
    (Single.depth [] h).2 p' hp',eq]

theorem insideHomes : ∀ i ∈ (Hs), i < 2^h := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  have e := (Raw.named p).2
  simpa [(Single.depth [] h).2 p hp] using e

theorem countHomes : (Hs).length = 2^h := by
  rw [List.length_map,(Single.depth [] h).1]

theorem moveCount : (v.movingList q a t).length =
    tails q * ((v.linksAt q a t).filter (fun e => !calls e.weight)).length := by
  apply branchLen
  intro r
  rw [List.length_map]

variable (s : Scalars K) (j : Nat)
theorem movingCharge (hd : 2≤j) (rate : Nat → Nat) (B : Nat) :
    Port.bill (Port.price B rate) ((SF).charge s j) = 0 ∧
    Port.bill (Port.scans B) ((SF).charge s j) ≤
      B*(tails q * ((v.linksAt q a t).filter (fun e => !calls e.weight)).length *
        (4*(constant 22875*vol (2^h)+1))+1+7)*
        ((SF).homes.moving.cost (Homes.ranks (AL))
          (Homes.readAt (AL) id) [] h j).1 := by
  rw [←v.moveCount q a t]
  exact (SF).invoice s j hd rate B
#print axioms distinctHomes
#print axioms insideHomes
#print axioms movingCharge

theorem movingZone {x y : Control} (ep : x.2.1 = y.2.1) :
    (SF).homes.zone [] j x = (SF).homes.zone [] j y := by
  have eq : ∀ p, (SF).score p x = (SF).score p y := by
    intro p
    unfold Wire.Deck.score
    rw [ep]
    rfl
  change decide (j ≤ ((leaves [] h).map (fun p => (SF).score p x)).sum.natAbs) =
    decide (j ≤ ((leaves [] h).map (fun p => (SF).score p y)).sum.natAbs)
  rw [funext eq]
theorem moveInPlace (e : Graph.Signed.Line K) (he : e ∈ (SF).graph) (x : Control) :
    (SF).homes.zone [] j (e.src x) = (SF).homes.zone [] j x := by
  obtain ⟨p,_,he⟩ := List.mem_flatMap.mp he
  obtain ⟨z,_,he⟩ := List.mem_flatMap.mp he
  rw [Wire.singleton] at he
  obtain rfl := List.mem_singleton.mp he
  apply v.movingZone q a fit cut d t h k j
  rw [((SF).wire p z).line_src ((SF).atom p z) x |>.1]
  funext i
  change ((SF).wire p z).page x.2.1 i = x.2.1 i
  rw [Wire.page]
  split <;> rfl

theorem moveCut :
    let proj := Native.filter K
      (fun z : Index Graph.Signed.Data => (SF).homes.zone [] j (Graph.Signed.index z))
    proj * Graph.Signed.run (SF).graph = Graph.Signed.run (SF).graph * proj :=
  Homes.commute _ _ (fun e he x _ => v.moveInPlace q a fit cut d t h k j e he x)

theorem movingExact (r : Ranks q) (b : AllKeys w) (hd : 2 ≤ j) {x : Port.Bank K}
    (f : Nat → (XL) → K)
    (r0 : Route.Holds (AL) k ((SF).homes.zone [] j) x (fun l => v.unfoldView q (f l) r b)) :
    Route.Holds (AL) k ((SF).homes.zone [] j) ((SF).read s j x)
      (fun l y => (v.movingMass q a fit cut d t (Hs)).app (f l)
        (LocalStep.cell (Graph.Signed.index y) r b y.2.2.2)) := by
  intro z ok live l n hn
  have e := (SF).result s j hd r0 z ok live l n hn
  dsimp only at e
  rw [e]
  change (Graph.Signed.run (SF).graph *
    Native.filter K (fun y : Index Graph.Signed.Data => (SF).homes.zone [] j (Graph.Signed.index y))).app
      (v.unfoldView q (f l) r b) (bundle z n) = _
  rw [←v.moveCut q a fit cut d t h k j,Op.mul_apply,Native.read,
    ite_eq_left (show (SF).homes.zone [] j (Graph.Signed.index (bundle z n))=true from live)]
  exact (v.entireMove q a fit cut d t h k (f l) z r b n).symm
#print axioms movingExact

end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
   (e : v.Incidence) (call : calls e.weight=true)
def leafAt := (Packet.low (4*q.b) (requestId e.weight)).val
def callAllowed (z : Visible) := match z with
  | (none,some _) => true
  | (some l,none) => decide (l=v.leafAt q e)
  | _ => false
def preparedAt (s : Fin 16) (z : Visible) (w : Nat) : Tick K :=
  ⟨t,origin v.m v.b w i (v.leafAt q e),s,Fin.ofNat 16 (z.2.getD 0),z.1.isSome,
    EntryClock.Contact.alpha v.half e.weight,EntryClock.Contact.beta v.half e.weight⟩

include call in
theorem bodyAt (s : Fin 16) (z : Visible) (u : Fin (2^v.bits)) :
    (v.atVisible q fit i t e.weight s z u).f =
      if v.callAllowed q e z then (v.preparedAt q i t e s z w).f g0 w v.half else 0 := by
  have eq : (e.weight.inside v.half v.fetch).weight u=EntryClock.Contact.alpha v.half e.weight := by
    generalize e.weight=y at *;cases y <;>first | rfl | contradiction
  rcases z with ⟨_|l,_|n⟩
  · rfl
  · simp only [atVisible,callAllowed,now,call,ite_true,Ghost.merge,
      localLine,eq,preparedAt,leafAt]
    rfl
  · simp only [atVisible,callAllowed,leafAt,call,Bool.true_and]
    by_cases yes : decide (l=(Packet.low (4*q.b) (requestId e.weight)).val)=true
    · simp only [ite_eq_left yes,now,call,ite_true,Ghost.merge,KeySpace.Contact.Line.stage,KeySpace.Contact.Line.hit,
        localLine,eq,preparedAt,leafAt]
      exact (ite_eq_left yes).symm
    · simp only [ite_eq_right yes];exact (ite_eq_right yes).symm
  · rfl
#print axioms bodyAt
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
   (e : v.Incidence) (call : calls e.weight=true)
def forwardPermit := allowed q t r && alignedDigit q.b i r && v.callAllowed q e (readData q t r)
def activeTick (w : Nat) := v.preparedAt q i t e (readSrc q t r) (readData q t r) w
def sendJob (w : Nat) := if v.forwardPermit q i t r e then
    Job.first (v.activeTick q i t r e w) else (⟨.idle,0⟩ : Job K)
def sendEdge (w : Nat) : Static.Edge K (pool q) :=
  ⟨marker i _ _ (ahead q d t (v.shortId q a cut t e.src,r) (v.shortId q a cut (t.val+1) e.dst,r)),
    v.sendJob q i t r e w,(v.activeTick q i t r e w).leaf⟩

local notation "SE" => v.sendEdge q a cut d i t r e w
local notation "ST" => v.outgoing q a fit cut d i t r e

include call in
theorem acts (u : Fin (2^v.bits)) :
    (SE).job.box g0 (SE).start w v.half = (ST).core u := by
  have z : (⟨.idle,0⟩ : Job K).box g0 (SE).start w v.half = 0 := by
    apply Op.point;intro f y
    simp only [Job.box,Job.raw,Op.scalar_apply,Op.zero_apply,Semiring.zero_mul]
  change (v.sendJob q i t r e w).box g0 (v.activeTick q i t r e w).leaf w v.half =
    (v.paddedGate q fit i t r e u).f
  rw [sendJob]
  split
  · next h =>
    obtain ⟨g,c⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨l,m⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [Job.forward _ _ fit,paddedGate,ite_eq_left l,inputGate,ite_eq_left m,frontKey,
      v.bodyAt q fit i t e call,ite_eq_left c]
    rfl
  · next h =>
    rw [show (⟨.idle,0⟩ : Job K).box g0 (v.activeTick q i t r e w).leaf w v.half=0 from z,paddedGate]
    split
    · next l =>
      rw [inputGate];split
      · next m =>
        rw [frontKey,v.bodyAt q fit i t e call]
        exact (ite_eq_right (fun c => h (by simp [forwardPermit,l,m,c]))).symm
      · rfl
    · rfl
#print axioms acts
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
   (e : v.Incidence) (call : calls e.weight=true)
def frontDeck (w : Nat) :=
  (v.staticList q a t).map fun l => v.sendEdge q a cut d i t l.1 l.2 w

theorem staticSpec (x : Trailer q × v.Incidence) (he : x ∈ v.staticList q a t) :
    x.2 ∈ v.linksAt q a t ∧ calls x.2.weight=true := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp h
  exact List.mem_filter.mp hl

variable (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
  (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)

def forwardRows : GridRows K (pool q) H g0 w N where
  ids := hs
  f j := v.frontDeck q a cut d j t w
  diff := unique
  cap := cap
  legal j hj e he := by
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp he
    obtain ⟨m,n⟩ := v.staticSpec q a t _ l
    exact ⟨rfl,small j hj,roomAt (small j hj) room
      (Nat.lt_of_le_of_lt (Nat.mod_le _ (2^(4*q.b))) (v.fits q a t _ m n))⟩
local notation "U" => v.forwardRows q a cut d t hs unique small cap room
local notation "Ls" => v.staticList q a t
theorem rowsBound : (U).Legal (Ls).length := by
  intro j _;simp only [forwardRows,frontDeck,List.length_map,Nat.le_refl]
theorem rowsTags : ∀ j ∈ (U).ids, ∀ e ∈ (U).f j,
    on false e.job.slot = true ∧ e.job.slot ∈ Slot.catalogue := by
  intro j _ e he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  simp only [sendEdge,sendJob];split
  · exact ⟨(Phase.tick _).1,Slot.start _⟩
  · exact ⟨rfl,List.mem_cons_self⟩

#print axioms forwardRows
#print axioms rowsBound
#print axioms rowsTags
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
   (e : v.Incidence) (call : calls e.weight=true)
variable (f : ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K) (x : Control) (b : Ranks q) (p : AllKeys w) (n : Nat)
local notation "SE" => v.sendEdge q a cut d i t r e w
local notation "ST" => v.outgoing q a fit cut d i t r e
include call in
theorem leftWire : (SE).atPt.wire = (ST).wire i (ahead q d t (v.shortId q a cut t e.src,r) (v.shortId q a cut (t.val+1) e.dst,r)) := by
  have eq := (v.stillOut q a fit cut d i t r e call).1
  change ((SE).atPt.wire : Stationary.Grid.Wire (pool q))=_
  simp only [LocalStep.wire,eq,Nat.zero_mod,ite_self]
  rfl

include call in
theorem leftStep :
    ((SE).arc.done v.half g0 w).app (v.restrictAt q t f x b p) (Static.put x.1,p t,n) =
    (atSite i (LocalStep.op q i t (ST))).app f (LocalStep.cell x b p n) := by
  rw [Static.Edge.entry,LocalStep.step _ i (ahead q d t _ _),
    v.acts q a fit cut d i t r e call (LocalStep.decode v.bits x.2.2 i),
    ←Static.Edge.weight _ x,←v.leftWire q a fit cut d i t r e call]
  simp only [restrictAt,Stationary.Grid.Wire.head_src,Stationary.Grid.Wire.move]
  have zz : (SE).atPt.wire.shift x.2.2 = x.2.2 := by
    funext k;simp [Static.Point.wire,Stationary.Grid.Wire.shift]
  rw [zz,(SE).atPt.pages]
  rfl
#print axioms leftStep
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q)
   (e : v.Incidence) (call : calls e.weight=true)
variable (f : ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K) (x : Control) (b : Ranks q) (p : AllKeys w) (n : Nat)
theorem combinedForward (hs : List Nat) :
    (total (EntryClock.Contact.Arc.done v.half g0 w)
      ((hs.flatMap (fun j => v.frontDeck q a cut d j t w)).map Static.Edge.arc)).app
      (v.restrictAt q t f x b p) (Static.put x.1,p t,n) =
    (v.staticMass q a fit cut d t hs).app f (LocalStep.cell x b p n) := by
  rw [toSum,staticMass,Private.sumApp,Threshold.bind_sum,Private.sumApp]
  apply Ghost.sameSum
  intro j _
  rw [frontDeck,Threshold.mapped,siteSum,Private.sumApp]
  apply Ghost.sameSum
  intro l hl
  exact v.leftStep q a fit cut d j t l.1 l.2 (v.staticSpec q a t _ hl).2 f x b p n
#print axioms combinedForward
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q))
   (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
   (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)
variable (hm : 2 ≤ pool q)
   (p : Twin.Use g0 w (Twin.outer (EntryClock.Contact.Phase.Static.chart H (pool q)) w).size)
   (z : Twin.Source (EntryClock.Contact.Phase.Static.chart H (pool q)) w) (s : Scalars K)

def forwardStage := (v.forwardRows q a cut d t hs unique small cap room).built hm p z s false (v.staticList q a t).length

theorem forwardAction {x : Port.Bank K} {F : Twin.Signal Control K w}
    (input : Twin.Slot.Matches z (2*g0) x F) :
    Twin.Slot.Matches z (2*g0)
      ((v.forwardStage q a cut d t hs unique small cap room hm p z s).eval s.c x)
      (EntryClock.Contact.Phase.lift (total (EntryClock.Contact.Arc.done s.c g0 w) (v.forwardRows q a cut d t hs unique small cap room).arcs) F) :=
  (v.forwardRows q a cut d t hs unique small cap room).exactRead hm p z s false (v.rowsBound q a cut d t hs unique small cap room)
    (v.rowsTags q a cut d t hs unique small cap room) input

theorem forwardCharge (J : Nat) (rate : Nat → Nat) :
    let V := (2^pool q)^H * (Chirp.M w)^17
    let b := v.forwardStage q a cut d t hs unique small cap room hm p z s
    b.fee ≤ effort N 136 (138 * (v.staticList q a t).length) * V ∧
    b.cost J rate = 272 * (J*V*rate w) :=
  (v.forwardRows q a cut d t hs unique small cap room).price hm p z s false (v.staticList q a t).length J rate

#print axioms forwardAction
#print axioms forwardCharge
end EntryClock.Instance
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 H N : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q))
   (hs : List Nat) (unique : hs.Nodup) (small : ∀ j ∈ hs, j<H)
   (cap : hs.length ≤ N) (room : w*(H*2^(2*v.b+64*v.m)) ≤ g0)
variable (hm : 2 ≤ pool q)
   (useRow : Twin.Use g0 w (Twin.outer (Static.chart H (pool q)) w).size)
   (z : Twin.Source (Static.chart H (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
theorem nativeForward (row : Port.Bank K)
    (input : Twin.Slot.Matches z (2*g0) row (fun h y u => v.restrictAt q t (f h) x b p (y,u)))
    (h n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : z.chart.ok (Static.put x.1,p t)) :
    (v.forwardStage q a cut d t hs unique small cap room hm useRow z s).eval s.c row
      h n (z.chart.rank (Static.put x.1,p t)).val =
      (v.staticMass q a fit cut d t hs).app (f h) (LocalStep.cell x b p n) := by
  have e := v.forwardAction q a cut d t hs unique small cap room hm useRow z s input h n
    (z.chart.rank (Static.put x.1,p t)).val hn (Nat.lt_of_lt_of_eq (z.chart.rank _).isLt z.size)
  simp only [z.chart.read_rank _ ok,EntryClock.Contact.Phase.lift] at e
  rw [e]
  rw [hc]
  exact v.combinedForward q a fit cut d t (f h) x b p n hs
#print axioms nativeForward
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
def stationaryAt :=
  v.forwardStage q a cut d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s

theorem staticCount : (v.staticList q a t).length =
    tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length := by
  apply branchLen;intro r;rw [List.length_map]

theorem staticInvoice (J : Nat) (rate : Nat → Nat) :
    let V := (2^pool q)^(2^bH) * (Chirp.M w)^17
    let l := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
    let body := v.stationaryAt q a cut d t bH room useRow z s
    body.fee ≤ effort (2^bH) 136 (138*l)*V ∧ body.cost J rate = 272*(J*V*rate w) := by
  rw [←v.staticCount q a t]
  exact v.forwardCharge q a cut d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s J rate
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j

theorem nativeTogether
    (row active : Port.Bank K)
    (input : Twin.Slot.Matches z (2*g0) row (fun h y u => v.restrictAt q t (f h) x b p (y,u)))
    (hd : 2≤j) (win : Holds (AL) (2*g0) (Gate) active (fun l => v.unfoldView q (f l) b p))
    (h n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : z.chart.ok (Static.put x.1,p t)) (ad : (AL).ok x) (live : (Gate) x=true) :
    (DD).read s j active h n (Route.rank (AL) (Gate) x) +
    (v.stationaryAt q a cut d t bH room useRow z s).eval s.c row
      h n (z.chart.rank (Static.put x.1,p t)).val =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      (f h) (LocalStep.cell x b p n) := by
  rw [stationaryAt,v.nativeForward q a fit cut d t (hs) (distinctHomes bH) (insideHomes bH) (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s f x b p
      row input h n hn hc ok,v.separate,Op.add_apply]
  have g := v.movingExact q a fit cut d t bH (2*g0) s j b p hd f win x ad live h n hn
  exact congrArg (fun y => y + (v.staticMass q a fit cut d t (hs)).app (f h) (LocalStep.cell x b p n)) g
#print axioms staticInvoice
#print axioms nativeTogether
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open OccupiedCube.Substitute OccupiedCube.Price PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
    (q : PhaseClock.Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
    (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
    (t : Fin (Shared.ticks q)) (h k : Nat)
local notation "Hs" => List.map Raw.number (leaves [] h)
local notation "SF" => Wire.Pattern.deck (v.patternAt q a fit cut d t h k)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "XL" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)

open Graph.Signed.Stationary.Grid.Wire
variable (low : Nat → Bool) (j : Nat)
def gradedRow : Wire.Deck K (Trailer q × v.Incidence) (2^h) (pool q) (2^h) (Raw.width v.bits) k :=
  match j with
  | 0 => (SF)
  | i+1 => {(SF) with
    grade := fun p _ page r => Home.grade v.massAt v.ceilingAt (v.lower low i) page (r (Raw.number p))
    unit := by intros;unfold Home.grade;split <;> split <;> decide}
local notation "GD" => v.gradedRow q a fit cut d t h k low j

theorem gradeEntry (p : PaperCompact.Cross.Path) (hp : p.length=h) (x : Control) :
    (GD).score p x = v.scale low j p x := by
  cases j with
  | zero =>
    rw [Deck.score,ite_eq_left (show p.length =
      (v.gradedRow q a fit cut d t h k low 0).height from hp)]
    rfl
  | succ n =>
    exact v.clipped_eq q low h k (.link t) n p hp x

theorem ratedEntry (en : v.Encoded low) (p : PaperCompact.Cross.Path) (hp : p.length=h) :
    (GD).Interval p (Series.density j) := by
  cases j with
  | zero =>
    apply Deck.Interval.initial
    intro x
    rw [v.gradeEntry q a fit cut d t h k low 0 p hp]
    rfl
  | succ n =>
    obtain ⟨ks,sep,cap,sq,read,ceil⟩ := v.field low en h (pool q) p hp
    obtain ⟨pos,fits,upper⟩ := Forest.calibrated low v.b v.large
    rw [← sq] at fits upper
    refine .difference ks _ _ n sep cap pos fits upper ?_
    funext x
    rw [v.gradeEntry q a fit cut d t h k low (n+1) p hp,Deck.threshold,read,ceil]
    rfl
theorem gradedHeight : (GD).height = h := by cases j <;> rfl

theorem gradedGraph : (GD).graph = (SF).graph := by cases j <;> rfl

theorem gradedZone (rad : Nat) :
    (GD).homes.zone [] rad = v.retained low h j rad := by
  funext x
  change decide (rad ≤ ((leaves [] ((GD).height - 0)).map (fun p => (GD).score p x)).sum.natAbs) = _
  rw [v.gradedHeight,Nat.sub_zero]
  exact congrArg (fun xs : List Int => decide (rad ≤ xs.sum.natAbs)) (List.map_congr_left fun p hp =>
    v.gradeEntry q a fit cut d t h k low j p (by simpa using (Single.depth [] h).2 p hp) x)

variable (s : Scalars K)
theorem gradedPrice (en : v.Encoded low) (A B n : Nat) (rate : Nat → Nat)
    (wide : (Series.density j)^7 ≤ 2^h) (rad : 484*2^h ≤ Series.density j*B^2)
    (hb : 2≤B) :
    Port.bill (Port.price A rate) ((GD).accounting s B n) = 0 ∧
    750*Port.bill (Port.scans A) ((GD).accounting s B n) ≤ (GD).allowance A*(5+B) := by
  refine ⟨(GD).no_child s B n A rate hb, (GD).stream s (C:=Series.density j) ?_ A B n ?_ ?_ ?_ hb⟩
  · rw [v.gradedHeight]
    exact v.ratedEntry q a fit cut d t h k low j en
  · cases j
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  · rwa [v.gradedHeight]
  · rwa [v.gradedHeight]

#print axioms gradedPrice
#print axioms gradedZone
variable (rad : Nat)
def liveCell (y : XL) :=
  v.retained low h j rad (y.2.1,y.2.2.1,fun i => (y.1 i).val)
def admitted (f : XL → K) (y : XL) := if v.liveCell q h low j rad y then f y else 0

theorem liveOnCell (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) :
    v.liveCell q h low j rad (LocalStep.cell x r b n) = v.retained low h j rad x := by
  have e : ∀ p, v.scale low j p
        (x.1,x.2.1,fun i => (Packet.low v.bits (x.2.2 i)).val) = v.scale low j p x := by
    intro p
    cases j with
    | zero => rfl
    | succ j => simp only [scale,Home.grade,massAt,Packet.low_val]; rfl
  unfold liveCell retained measure LocalStep.cell LocalStep.decode
  dsimp only
  rw [funext e]

theorem movingWeighted (r : Ranks q) (b : AllKeys w) (hd : 2 ≤ rad) {x : Port.Bank K}
    (f : Nat → (XL) → K)
    (r0 : Route.Holds (AL) k (v.retained low h j rad) x (fun l => v.unfoldView q (f l) r b)) :
    Route.Holds (AL) k (v.retained low h j rad) ((GD).read s rad x)
      (fun l y => (v.movingMass q a fit cut d t (Hs)).app (v.admitted q h low j rad (f l))
        (LocalStep.cell (Graph.Signed.index y) r b y.2.2.2)) := by
  have zone := v.gradedZone q a fit cut d t h k low j rad
  rw [←zone] at r0
  have m := (GD).result s rad hd r0
  rw [zone,v.gradedGraph] at m
  intro z ok live l n hn
  rw [m z ok live l n hn]
  refine Eq.trans ?_ (v.entireMove q a fit cut d t h k (v.admitted q h low j rad (f l)) z r b n).symm
  apply congrFun
  apply congrArg
  funext y
  rw [LocalSum.test]
  simp only [unfoldView,admitted,v.liveOnCell]
  rw [← zone]
  rfl
#print axioms movingWeighted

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

variable (low : Nat → Bool) (iv : Nat)
local notation "DD" => v.gradedRow q a fit cut d t bH (2*g0) low iv
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "Gate" => v.retained low bH iv j

theorem restrictLive (live : (Gate) x = true) (h : Nat) :
    v.restrictAt q t (v.admitted q bH low iv j (f h)) x b p =
    v.restrictAt q t (f h) x b p := by
  funext y
  rw [restrictAt,restrictAt,admitted,v.liveOnCell]
  have seen : (Gate) (y.1.1,x.2) = true := by
    unfold retained measure
    have e : ∀ a, v.scale low iv a (y.1.1,x.2) = v.scale low iv a x := by
      intro a
      cases iv <;> rfl
    rw [funext e]
    exact live
  rw [ite_eq_left seen]
theorem bothWeighted
    (row active : Port.Bank K)
    (input : Twin.Slot.Matches z (2*g0) row (fun h y u => v.restrictAt q t (f h) x b p (y,u)))
    (hd : 2≤j) (win : Holds (AL) (2*g0) (Gate) active (fun l => v.unfoldView q (f l) b p))
    (h n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : z.chart.ok (Static.put x.1,p t)) (ad : (AL).ok x) (live : (Gate) x=true) :
    (DD).read s j active h n (Route.rank (AL) (Gate) x) +
    (v.stationaryAt q a cut d t bH room useRow z s).eval s.c row
      h n (z.chart.rank (Static.put x.1,p t)).val =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      (v.admitted q bH low iv j (f h)) (LocalStep.cell x b p n) := by

  let F := fun l => v.admitted q bH low iv j (f l)
  have pass : Twin.Slot.Matches z (2*g0) row (fun h y u => v.restrictAt q t (F h) x b p (y,u)) := by
    simp only [F,v.restrictLive q t bH j f x b p low iv live]
    exact input
  rw [stationaryAt,v.nativeForward q a fit cut d t (hs) (distinctHomes bH) (insideHomes bH)
      (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s F x b p
      row pass h n hn hc ok,v.separate,Op.add_apply]
  have g := v.movingWeighted q a fit cut d t bH (2*g0) low iv s j b p hd f win x ad live h n hn
  exact congrArg (fun y => y + (v.staticMass q a fit cut d t (hs)).app (F h) (LocalStep.cell x b p n)) g

#print axioms bothWeighted
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program Shared
open AuxStage KeySpace.Contact
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) (i : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
def tuned := v.rebase (Phases.paired v.half v.hh g w fit (origin v.m v.b w i))
    (Phases.stable v.half v.hh g w fit (origin v.m v.b w i)) v.defect
local notation "B" => v.tuned fit i
theorem sameTun (n : Nat) (hn : n≤(N)) : (B).rawLinks q a n = v.rawLinks q a n := by
  have rel : (v.tags q a).Same ((B).tags q a) := v.related q a (Phases.paired v.half v.hh g w fit (origin v.m v.b w i)) (Phases.stable v.half v.hh g w fit (origin v.m v.b w i)) v.defect
  exact (rel.sameEvents q v.L (v.ρ q) (v.z q) n hn).symm
theorem stopTun : ((B).clock q a).stop = (v.clock q a).stop := by
  have rel : (v.tags q a).Same ((B).tags q a) := v.related q a (Phases.paired v.half v.hh g w fit (origin v.m v.b w i)) (Phases.stable v.half v.hh g w fit (origin v.m v.b w i)) v.defect
  exact (rel.accepting q v.L).symm
theorem linksTun (n : Nat) (hn : n≤(N)) : (B).linksAt q a n = v.linksAt q a n := by
  have e := v.sameTun q a fit i n hn
  unfold linksAt
  rw [e]
  apply congrArg (fun p => List.filter p (v.rawLinks q a n))
  funext x
  exact congrArg (fun f : v.Vertex → Bool => if n+1=(N) then f x.dst else true) (v.stopTun q a fit i)
theorem pathsEq {V A : Type} [DecidableEq V] (us : List (V × A))
    (es fs : Nat → List (Edge V A)) (n : Nat) (h : ∀ j, j<n → es j=fs j) :
    paths us es n = paths us fs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paths.eq_2,paths.eq_2,ih (fun j hj => h j (by omega)),h n (Nat.lt_succ_self _)]
theorem tuneRoute (n : Nat) (hn : n≤(N)) : (B).route q a n=v.route q a n :=
  pathsEq [(v.z q,(.pass : v.Call))] ((B).linksAt q a) (v.linksAt q a) n
    (fun j hj => v.linksTun q a fit i j (Nat.le_trans (Nat.le_of_lt hj) hn))
theorem tuneWord (p : v.Journey) : (B).word p=v.word p := by
  induction p with
  | start => rfl
  | step p j ih => erw [word,word,ih];rfl
theorem tuneSpool (dst : Shorts) (l : List v.Call) (t : Nat) :
    (B).spool q (fun _ => true) dst t l = v.spool q (fun _ => true) dst t l := by
  induction l generalizing t with
  | nil => rfl
  | cons e es ih => erw [spool,spool,ih];rfl
theorem tuneLocal (dst src : Shorts) (t : Nat) (l : List v.Call) (m : Threshold.Mask) :
    (B).localWord q dst src fit i Piece.fused t l m =
    v.localWord q dst src fit i Piece.fused t l m := by
  induction l generalizing t m with
  | nil => rfl
  | cons e es ih => erw [localWord,localWord,ih];rfl
theorem tunePaths (dst src : Shorts) :
    (B).localPaths q dst src fit a i = v.localPaths q dst src fit a i := by
  unfold localPaths
  rw [v.tuneRoute q a fit i _ (Nat.le_refl _)]
  apply Ghost.sameSum
  intro p _
  unfold record longWord
  erw [v.tuneWord fit i p,v.tuneSpool q fit i]
  apply Ghost.sameSum
  intro m _
  erw [v.tuneLocal q fit i]
  rfl
#print axioms tunePaths
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths PhaseClock Program Shared
open AuxStage KeySpace.Contact
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) {H i : Nat}
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
local notation "R" => Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i)
local notation "B" => v.tuned fit i

def chosenAction (i : Nat) :=
  ((v.tuned fit i).enriched (Defect.concrete (Adr) w (N) pad v.half g (origin v.m v.b w i))).accepted q
    (v.auxHalf (Y)) (v.auxOp q (Y)) (fun z => decide (a≤z))

variable (space : 2*v.b+64*v.m ≤ 4*q.b) (cut : v.markers q a ≤ C q)
    (hi : i<2^H) (size : 64*H ≤ q.D) (cap : Capped q.D (4*q.b+1))
include space cut hi size cap in
theorem tunedAccepted (dst : Shorts) (tail : Rest w (N) pad)
    (f : Data (Adr × Y) K) (u : Adr) (k : AllKeys w) (e : Early (N) k) (d : Nat) :
    v.chosenAction q a fit i f (u,layout dst k tail) d =
      letI := Classical.propDecidable
      Threshold.sum (candidates q) (fun x =>
        if matchDeck q dst x then
          (v.localPaths q dst (digitTape q x) fit a i).app
            (fun z => v.viewInput (digitTape q x) tail f z.1 z.2) (u,k,d)
        else 0) := by
  have r : (v.tags q a).Same ((B).tags q a) := v.related q a (Phases.paired v.half v.hh g w fit (origin v.m v.b w i)) (Phases.stable v.half v.hh g w fit (origin v.m v.b w i)) v.defect
  have c : (B).markers q a ≤ C q := by
    have n : ((B).clock q a).names ((B).z q) = (v.clock q a).names (v.z q) :=
      (r.names q v.L (v.ρ q) (v.z q)).symm
    rw [markers,n]
    exact cut
  refine Eq.trans ((B).allAccepted q a fit (fun _ => rfl) space c hi size cap dst tail f u k e d) ?_
  apply Ghost.sameSum
  intro x _
  erw [v.tunePaths q a fit i]
  rfl
#print axioms tunedAccepted
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open AuxStage KeySpace.Contact
set_option synthInstance.maxSize 512
attribute [local instance] dec decB
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w pad g : Nat} (fit : w≤g) {H i : Nat}
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) pad
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (cut : v.markers q a ≤ C q)
    (size : 64*H ≤ q.D) (cap : Capped q.D (4*q.b+1))
variable (hs : List Nat) (once : hs.Nodup) (small : ∀ x ∈ hs, x < 2^H) (mem : i ∈ hs)
variable (j l : Nat) (dst : Shorts) (tail : Rest w (256*q.D) pad)
    (f : EntryClock.Data ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Aux w (256*q.D) pad)) K) (u : Nat → Fin (2^v.bits)) (marks : Nat → Bits.Word) (pages : Bits.Word)
    (k : AllKeys w) (early : Early (256*q.D) k) (d : Nat)
def incoming (i : Nat) : EntryClock.Data (Adr × Y) K :=
  fun z => f (edit i u z.1,marks,Bits.flip pages i,z.2)
def liftInput (x : (Nat → Adr) × Graph.Signed.Index (Bank q w)) : K :=
  f (x.1,x.2.1,x.2.2.1,layout (digitTape q (fromRank q x.2.2.2.1)) x.2.2.2.2.1 tail) x.2.2.2.2.2
local notation "PC" => v.column (w:=w) q dst
local notation "F" => v.finale q fit cap hs l
local notation "P" => v.padEmit q a fit cut cap i j
local notation "O" => (u,marks,pages,shortRank q dst,k,d)
include space size once small mem in
theorem homeSource (x : Deck q) (h : plainDeck q x=true) :
    (atSite i ((PC) * (F) * ((P) * v.column q (digitTape q x)))).app
      (v.liftInput q tail f) (O) =
    letI := Classical.propDecidable
    if matchDeck q dst x then
      if pages i then
        (v.localPaths q dst (digitTape q x) fit a i).app
          (fun z => v.viewInput (digitTape q x) tail (v.incoming q f u marks pages i) z.1 z.2)
          (u i,k,d)
      else 0
    else 0 := by
  classical
  rw [v.padAll q a dst (digitTape q x) fit cut size space cap hs once small mem j l]
  simp only [matchDeck,h,true_and]
  split
  · rw [v.restored_paths]
    simp only [Private.finish,Shared.result,Op.mul_apply,Private.pull,id_eq,Graph.Signed.b,
      Contact.spectator,Shared.matrix,widen,Op.one_apply,Private.spread,ite_true,implies_true,
      atSite,liftInput,deckTape q x h,fromChosen]
    by_cases p : pages i=true
    · simp only [p,ite_true];rfl
    · simp only [ite_eq_right p]
  · rw [siteNull,Op.zero_apply]
def plainColumns := Threshold.sum (candidates q) fun x =>
  if plainDeck q x then atSite 0 (v.column (w:=w) q (digitTape q x)) else 0

def onHome (i : Nat) : K :=
  if pages i then v.chosenAction q a fit i (v.incoming q f u marks pages i)
      (u i,layout dst k tail) d
  else 0

include space size once small mem early in
theorem oneChosen :
    (atSite i ((PC) * (F) * (P)) * v.plainColumns q).app (v.liftInput q tail f) (O) =
    v.onHome q a fit dst tail f u marks pages k d i := by
  classical
  rw [plainColumns,←Threshold.left,sumApp,onHome]
  by_cases page : pages i=true
  · rw [ite_eq_left page,v.tunedAccepted q a fit space cut (small i mem) size cap dst tail _ (u i) k early]
    apply Ghost.sameSum
    intro x _
    by_cases ok : plainDeck q x=true
    · rw [ite_eq_left ok,←v.siteCol q (digitTape q x) (i:=i),←siteMul,mul_assoc]
      rw [v.homeSource q a fit space cut size cap hs once small mem j l dst tail f u marks pages k d x ok]
      simp only [page,ite_true]
    · simp only [Bool.false_eq_true,mul_zero,Op.zero_apply,matchDeck,ok,false_and,ite_false]
  · rw [ite_eq_right page,←Threshold.zeroes (R:=K) (candidates q)]
    apply Ghost.sameSum
    intro x _
    by_cases ok : plainDeck q x=true
    · rw [ite_eq_left ok,←v.siteCol q (digitTape q x) (i:=i),←siteMul,mul_assoc]
      rw [v.homeSource q a fit space cut size cap hs once small mem j l dst tail f u marks pages k d x ok]
      simp only [ite_eq_right page,ite_self]
    · simp only [ite_eq_right ok,mul_zero,Op.zero_apply]
include space size once small early in
theorem sweepAccepted :
    (atSite 0 (PC) * v.jointSweep q a fit cut cap hs j l * v.plainColumns q).app
      (v.liftInput q tail f) (O) =
    Threshold.sum hs (v.onHome q a fit dst tail f u marks pages k d) := by
  rw [v.jointEq,homeSweep,←mul_assoc,←Threshold.left,←Threshold.right,sumApp]
  apply Ghost.sameSum
  intro r mem
  rw [←v.oneChosen q a fit space cut size cap hs once small mem j l dst tail f u marks pages k early d]
  simp only [siteMul,v.siteLast q fit (i:=r) cap hs l,v.siteCol q dst (i:=r)]
#print axioms sweepAccepted
end EntryClock.Instance
end
