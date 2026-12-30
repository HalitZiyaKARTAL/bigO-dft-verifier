prelude
import Submission.HalitZiyaKARTAL_23_RowInterpreterAndCopying




section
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
    (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => fun (a : Nat) (b : Nat → Nat) => 16*Shared.ticks q*304*(a*(Ref)*b w)

theorem andElim {P Q : Prop} {mot : P ∧ Q → Sort _}
    (k : ∀ p q, mot ⟨p,q⟩) (h : P ∧ Q) :
    And.rec (motive:=mot) k h = k h.1 h.2 := by cases h; rfl

theorem andElim2 {P Q : Prop} {mot : P ∧ Q → Sort _}
    (k : ∀ p q, mot ⟨p,q⟩) (h : P ∧ Q) :
    And.casesOn (motive:=mot) h k = k h.1 h.2 := by cases h; rfl

set_option maxHeartbeats 470000
set_option maxRecDepth 4000
set_option exponentiation.threshold 4660
include fit cut d space size ok hp zero hc lg wide hel room useRow z inv in
def layerPieces (ext : Port.Box K (2*g0) (FullSize) g0) :
    Ribbon.Pieces K (2*g0) (FullSize) g0 :=
  let pair := v.corrections q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin inv hp zero
  let mid := v.buildCenter q fit low h n cut d p space size f ok s hel origin hp zero
  let streams := v.buildStreams q fit low h n cut d p space size f ok
    room useRow z s hc lg wide hel origin hp zero inv
  ⟨pair.val.1,pair.val.2,mid.val.1,mid.val.2,streams.val.1,streams.val.2,ext⟩

include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem layerAssembly (ext : Port.Box K (2*g0) (FullSize) g0)
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    (v.buildPricedLayer q fit low h n cut d p space size f ok room useRow z s hc
      lg wide hel origin hp zero inv lo en high big len bd ext other).val =
    (v.layerPieces q fit low h n cut d p space size f ok room useRow z s hc
      lg wide hel origin hp zero inv ext).box := by
  unfold buildPricedLayer layerPieces
  generalize v.buildStreams q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin hp zero inv = streams
  obtain ⟨⟨pre,post⟩,l,r,pf,qf,costs⟩ := streams
  dsimp only
  unfold buildPaidLayer
  generalize v.buildCenter q fit low h n cut d p space size f ok s hel origin hp zero = mid
  obtain ⟨⟨lo0,hi0⟩,hl,hh,lof,hif,bills⟩ := mid
  simp only [andElim,Ribbon.Pieces.box]

#print axioms layerPieces
#print axioms layerAssembly
end EntryClock.Instance
end


section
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
    (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => fun (a : Nat) (b : Nat → Nat) => 16*Shared.ticks q*304*(a*(Ref)*b w)
variable (J : Nat) (rate : Nat → Nat) (Q : Nat)
local notation "R" => Meter.window Q (Series.density n)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Grid0" => v.physicalMesh q h p origin g0 s.c J rate hp zero hel
local notation "Xs" => v.poolChart q h
local notation "Bank0" => f.external q low h n



set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option exponentiation.threshold 4660
include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
def longPieces (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  have _ := lo
  have _ := high
  have _ := big
  have _ := len
  have _ := bd
  have _ := there
  let mesh := (Grid0)
  let send : mesh.Sender := fun u a t => v.buildSend q h p origin g0 u a t hel s.c hp zero J rate
  have layout : mesh.width = v.maskedWidth q h w ell := rfl
  have view : HEq (mesh.grid (fun _ => true)) (LV) := v.maskFull q h p origin g0 low n
  let copies := chartCopies q w ell
  have eq : mesh.width (fun _ => true) = (FullSize) := by
    rw [layout]
    exact v.poolRootSize q low h n w ell
  have width (u) : mesh.width u ≤ copies*((Xs).filter u).length := by
    rw [layout]
    exact Nat.le_of_eq (v.poolMaskSize q h w ell u)
  have cap : copies*(Xs).length ≤ (Ref) := Nat.le_of_eq (v.poolChartSize q h w ell)
  have pos := Series.positive n
  have bound := (Meter.radius pos wide top far).2
  have lower := Nat.le_trans (cutoffSize h n lg wide).2.2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (B)) 2))
  have e := mesh.buildRoot (Bank0) send (Xs) copies width cap (f.sound q low h n) smaller
    (f.poolGrades q low h n cut d en) (Series.fit pos wide lower) pos lower
  obtain ⟨root,small⟩ := e
  obtain ⟨ext,other,fees,calls⟩ := Ribbon.Builder.castView eq view root
  exact v.layerPieces q fit low h n cut d p space size f ok room useRow z s hc
    lg wide hel origin hp zero inv ext

include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem longAssembly (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    (v.explicitLong q fit low h n cut d p space size f ok room useRow z s hc
      lg wide hel origin hp zero inv lo en high big len bd J rate Q top far there smaller).val =
    (v.longPieces q fit low h n cut d p space size f ok room useRow z s hc
      lg wide hel origin hp zero inv lo en high big len bd J rate Q top far there smaller).box := by
  simp only [explicitLong,longPieces,andElim2]
  apply layerAssembly

#print axioms longPieces
#print axioms longAssembly
end EntryClock.Instance
end


section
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
    (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => fun (a : Nat) (b : Nat → Nat) => 16*Shared.ticks q*304*(a*(Ref)*b w)
variable (J : Nat) (rate : Nat → Nat) (u : Nat)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Grid0" => v.physicalMesh q h p origin g0 s.c J rate hp zero hel
local notation "Xs" => v.poolChart q h
local notation "Bank0" => f.external q low h n




set_option maxHeartbeats 540000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
include fit cut d space size ok hp zero hc hel room useRow z lo en high big len bd inv in
def dispatchPieces (widthEq : v.b = Rate.lg u) (_hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  have b1 : ell ≤ 2*Shared.count (Forest.plans v.m v.b low v.large hp)[n] := by
    rw [←actual]
    exact bd
  obtain ⟨_,top,cap,there,far,branch⟩ := Meter.branchAt low v.large lo widthEq hp n index ell b1 h level
  have reached := branch.resolve_left (fun s => Nat.not_lt.mpr long s.1)
  exact v.longPieces q fit low h n cut d p space size f ok room useRow z s hc
    reached.2.1 reached.2.2 hel origin hp zero inv lo en high big len bd J rate (Q0) top far there (smaller reached.1)

include fit cut d space size ok hp zero hc hel room useRow z lo en high big len bd inv in
theorem dispatchAssembly (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :
    (v.explicitDispatch q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller).val =
    (v.dispatchPieces q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long).box := by
  simp only [dispatchPieces,explicitDispatch,andElim2,dite_eq_right (Nat.not_lt.mpr long)]
  apply longAssembly

#print axioms dispatchPieces
#print axioms dispatchAssembly
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n u : Nat) (hp : 0<v.b)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) (level : h≤Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (ell : Nat) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
variable {w g0 : Nat} (hw : w = Meter.r v.b 10000) (hg0 : g0 = Meter.g u)
local notation "Fit0" => And.left (Meter.homeWidth v.large lo eq level hw hg0)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "F0" => v.bandNet low (Fit0) ell
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "FullSize" => ell*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (hc : s.c=v.half) (origin : Nat → Space (Fin ell × Aux w (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (inv : Division K) (en : v.Encoded low) (J : Nat) (rate : Nat → Nat)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

set_option maxHeartbeats 580000
set_option maxRecDepth 3700
set_option exponentiation.threshold 4660
include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
def productPieces (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    let mesh := v.physicalMesh q h p origin g0 s.c J rate hp zero hel
    ((Q0) ≤ (2^h)^4 → mesh.PlansData ((F0).external q low h n) (Series.density n)
      (192*(R)*(X0)) (192*(R)*(Y0)) h) →
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  intro mem p mesh smaller
  have upper : h≤2^v.b := Nat.le_trans level
    (Nat.le_trans (Nat.sub_le ..) ((Rate.above u v.b).mp (Nat.le_of_eq eq.symm)))
  have extra := (Meter.geometry v.large lo eq).1
  have cap := v.planRoom q low h n hp mem lo (by omega) upper
  have b0 : q.b=v.b := actual ▸ (Meter.planLengths v.m v.b low v.large hp n index ell
    (by rw [←actual];exact bd)).1
  have four : 4≤q.b := by have := v.large;omega
  exact v.dispatchPieces q (Fit0) low h n cap.1 cap.2.1 p cap.2.2.1 cap.2.2.2
    (F0) (fun _ _ _ _ => rfl) (Meter.homeWidth v.large lo eq level hw hg0).2 useRow z s hc hel
    origin hp zero inv lo en (by rw [b0];exact upper) four len bd J rate u eq hg level index actual smaller long
theorem productAssembly (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    let mesh := v.physicalMesh q h p origin g0 s.c J rate hp zero hel
    ∀ smaller : ((Q0) ≤ (2^h)^4 → mesh.PlansData ((F0).external q low h n) (Series.density n)
      (192*(R)*(X0)) (192*(R)*(Y0)) h) ,
    (v.explicitProduct q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel smaller).val =
    (v.productPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel long smaller).box := by
  intro mem p mesh smaller
  unfold explicitProduct productPieces
  apply dispatchAssembly

#print axioms productPieces
#print axioms productAssembly
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n u : Nat) (hp : 0<v.b)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) (level : h≤Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (ell : Nat) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
variable {w g0 : Nat} (hw : w = Meter.r v.b 10000) (hg0 : g0 = Meter.g u)
local notation "Fit0" => And.left (Meter.homeWidth v.large lo eq level hw hg0)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "F0" => v.bandNet low (Fit0) ell
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "FullSize" => ell*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)
    (hc : s.c=v.half) (origin : Nat → Space (Fin ell × Aux w (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (inv : Division K) (en : v.Encoded low) (J : Nat) (rate : Nat → Nat)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

set_option maxHeartbeats 580000
set_option maxRecDepth 3700
set_option exponentiation.threshold 4660
include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
def childPieces (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ((Q0) ≤ (2^h)^4 → Copies.ProductData v q low n p origin g0 s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (Series.density n) h) →
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  intro mem p smaller
  exact v.productPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow
    z s hc origin zero inv en J rate hg hel long (fun longer =>
      Copies.buildPositive v q low n hel p origin g0 hp zero s.c J rate (F0)
        (192*(R)*(X0)) (192*(R)*(Y0)) (smaller longer))
theorem childAssembly (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ∀ smaller : ((Q0) ≤ (2^h)^4 → Copies.ProductData v q low n p origin g0 s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (Series.density n) h) ,
    (v.explicitChildren q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel smaller).val =
    (v.childPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel long smaller).box := by
  intro mem p smaller
  unfold explicitChildren childPieces
  apply productAssembly

#print axioms childPieces
#print axioms childAssembly
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n u : Nat) (hp : 0<v.b)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) (level : h≤Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (ell : Nat) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
variable {w g0 : Nat} (hw : w = Meter.r v.b 10000) (hg0 : g0 = Meter.g u)
local notation "Fit0" => And.left (Meter.homeWidth v.large lo eq level hw hg0)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "F0" => v.bandNet low (Fit0) ell
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "FullSize" => ell*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
variable (useRow : ∀ k, 0<k → k≤h → Twin.Use g0 w (Twin.outer (Static.chart (2^k) (pool q)) w).size)
    (z : ∀ k, 0<k → k≤h → Twin.Source (Static.chart (2^k) (pool q)) w) (s : Scalars K)
    (hc : s.c=v.half) (origin : Nat → Space (Fin ell × Aux w (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (inv : Division K) (en : v.Encoded low) (J : Nat) (rate : Nat → Nat)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

set_option maxHeartbeats 630000
set_option maxRecDepth 3700
set_option exponentiation.threshold 4660
include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
def acrossPieces (hg : 0<h) (hel : 0<ell)
    (step : ∀ k, k≤h → (Q0) ≤ (2^k)^4 → Copies.LocalPages v q low n (F0) w g0 k) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let _p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  intro mem p
  have table (N : Nat) (bound : N≤h) :
      ∀ k, 0<k → k≤N → Copies.BuiltProduct v q low n p origin s.c J rate (F0) (R) g0 k := by
    induction N with
    | zero => intro k pos le;omega
    | succ N ih =>
      let previous := ih (by omega)
      let current := v.explicitChildren q low (N+1) n u hp lo eq (Nat.le_trans bound level)
        index actual ell len bd hw hg0 (useRow (N+1) (Nat.succ_pos _) bound)
        (z (N+1) (Nat.succ_pos _) bound) s hc origin zero inv en J rate (Nat.succ_pos _) hel
        (fun long => Copies.smallerData v q low n p origin s.c J rate (F0) (R)
          (step (N+1) bound long) (fun j hj lt => previous j hj (by omega)))
      intro k pos le
      if last : k=N+1 then
        subst k
        exact current
      else exact previous k pos (by omega)
  exact v.childPieces q low h n u hp lo eq level index actual ell len bd hw hg0
    (useRow h hg (Nat.le_refl _)) (z h hg (Nat.le_refl _)) s hc origin zero inv en J rate hg hel long
    (fun atHeight => Copies.smallerData v q low n p origin s.c J rate (F0) (R)
      (step h (Nat.le_refl _) atHeight) (fun j hj lt => table (h-1) (by omega) j hj (by omega)))

theorem acrossAssembly (hg : 0<h) (hel : 0<ell)
    (step : ∀ k, k≤h → (Q0) ≤ (2^k)^4 → Copies.LocalPages v q low n (F0) w g0 k) (long : (Q0)≤(2^h)^4) :
    (v.explicitAcross q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel step).val =
    (v.acrossPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel step long).box := by
  cases h with
  | zero=>omega
  | succ h=>
    unfold explicitAcross acrossPieces
    refine Eq.trans ?_ (v.childAssembly q low (h+1) n u hp lo eq level index actual ell len bd hw hg0
      (useRow _ hg (Nat.le_refl _)) (z _ hg (Nat.le_refl _)) s hc origin zero inv en J rate hg hel long _)
    dsimp only [Nat.succ_sub_one,Nat.recAux,Nat.rec]
    erw [dite_eq_left (Eq.refl (h+1))]
    <;> rfl

#print axioms acrossPieces
#print axioms acrossAssembly
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n u : Nat) (hp : 0<v.b)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) (level : h≤Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (ell : Nat) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
variable {w g0 : Nat} (hw : w = Meter.r v.b 10000) (hg0 : g0 = Meter.g u)
local notation "Fit0" => And.left (Meter.homeWidth v.large lo eq level hw hg0)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "F0" => v.bandNet low (Fit0) ell
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "FullSize" => ell*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
variable (useRow : ∀ k, 0<k → k≤h → Twin.Use g0 w (Twin.outer (Static.chart (2^k) (pool q)) w).size)
    (z : ∀ k, 0<k → k≤h → Twin.Source (Static.chart (2^k) (pool q)) w) (s : Scalars K)
    (hc : s.c=v.half) (origin : Nat → Space (Fin ell × Aux w (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (inv : Division K) (en : v.Encoded low) (J : Nat) (rate : Nat → Nat)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

set_option maxHeartbeats 490000
set_option maxRecDepth 3700
set_option exponentiation.threshold 4660
include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
def pagePieces (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    Ribbon.Pieces K (2*g0) (FullSize) g0 := by
  refine v.acrossPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z
    s hc origin zero inv en J rate hg hel ?_ long
  intro k bound _
  have enough := (Meter.homeWidth v.large lo eq (Nat.le_trans bound level) hw hg0).2
  exact Copies.localPages v q low n k (Fit0) ell enough

theorem pageAssembly (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    (v.explicitPages q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel).val =
    (v.pagePieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel long).box := by
  unfold explicitPages pagePieces
  apply acrossAssembly

#print axioms pagePieces
#print axioms pageAssembly
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (n u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b)
    (eq : v.b=Rate.lg u)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (inv : Division K)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R" => Meter.window (Meter.homes u v.m v.b) (Series.density n)


set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
local notation "AL" => Codec.all (2^(H)) (pool q) (2^(H)) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits (W) 17) (fun _ => Twin.blank (W)) (Shared.ticks q)
local notation "Zero0" => usedRadius (H) n (0-(labels q-1))
local notation "Len0" => Route.size (AL) (v.retained low (H) n (Zero0))
local notation "FullSize" => labels q*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))

def heightPieces (en : v.Encoded low) :
    Ribbon.Pieces K (2*(G)) (FullSize) (G) := by
  have pos : 0<(H) := by
    have h := (Meter.geometry v.large lo eq).2.2.2.2.1
    unfold Meter.field at h
    omega
  exact v.pagePieces q low (H) n u hp lo eq (Nat.le_refl _) index actual (labels q)
    (labelBounds q).1 (labelBounds q).2 rfl rfl
    (fun k _ _ => rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^k) (pool q)))
    (fun k _ _ => Twin.Source.plain (Static.chart (2^k) (pool q)) (W))
    (cubeConstants v inv) rfl origin zero inv en 1 (Meter.cost 10000) pos (Nat.two_pow_pos _)
    (Nat.le_self_pow (by decide) _)

theorem heightAssembly (en : v.Encoded low) :
    (explicitHeight v q low n u hp lo eq index actual inv origin zero en).val =
    (heightPieces v q low n u hp lo eq index actual inv origin zero en).box := by
  unfold explicitHeight heightPieces
  apply pageAssembly

#print axioms heightPieces
#print axioms heightAssembly
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (n u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b)
    (eq : v.b=Rate.lg u)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (inv : Division K)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R" => Meter.window (Meter.homes u v.m v.b) (Series.density n)


set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
local notation "AL" => Codec.all (2^(H)) (pool q) (2^(H)) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits (W) 17) (fun _ => Twin.blank (W)) (Shared.ticks q)
local notation "Zero0" => usedRadius (H) n (0-(labels q-1))
local notation "Len0" => Route.size (AL) (v.retained low (H) n (Zero0))
local notation "FullSize" => labels q*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))

def heightOrdinary : Port.Box K (2*(G)) (FullSize) (G) := by
  have pos : 0<(H) := by
    have h := (Meter.geometry v.large lo eq).2.2.2.2.1
    unfold Meter.field at h
    omega
  have upper : (H)≤2^v.b :=
    Nat.le_trans (Nat.sub_le ..) ((Rate.above u v.b).mp (Nat.le_of_eq eq.symm))
  have extra := (Meter.geometry v.large lo eq).1
  have mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual];exact List.getElem_mem index
  have cap := v.planRoom q low (H) n hp mem lo (by omega) upper
  have enough := Meter.homeWidth v.large lo eq (Nat.le_refl (H)) (w:=(W)) (g0:=(G)) rfl rfl
  have bound : labels q≤2*Shared.count (Forest.plans v.m v.b low v.large hp)[n] := by
    rw [←actual];exact (labelBounds q).2
  have long : Meter.homes u v.m v.b ≤ (2^(H))^4 := Nat.le_self_pow (by decide) _
  have branch := (Meter.branchAt low v.large lo eq hp n index (labels q) bound
    (H) (Nat.le_refl _)).2.2.2.2.2
  have reached := branch.resolve_left (fun a=>Nat.not_lt.mpr long a.1)
  exact v.ordinaryBox q enough.1 low (H) n cap.1 cap.2.1 enough.2
    (rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^(H)) (pool q)))
    (Twin.Source.plain (Static.chart (2^(H)) (pool q)) (W))
    (cubeConstants v inv) 0 rfl reached.2.1 reached.2.2
    (show 0<labels q from Nat.two_pow_pos _) cap.2.2.2

#print axioms heightOrdinary
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Port Port.Box PaperCompact
variable {K : Type} {k m g : Nat}

def requests (p : Profile) := p.filter (fun e=>decide (e.1 ≠ 0))
def invoice (J : Nat) (rate : Nat→Nat) (p : Profile) :=
  ((requests p).map (fun e=>J*e.2*rate e.1)).sum

theorem priceProfile (J : Nat) (rate : Nat→Nat) (rs : List (Row K)) :
    invoice J rate (profile rs) = bill (price J rate) rs := by
  unfold invoice requests profile
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [bill,exact_price,List.map_cons,List.filter_cons]
    by_cases h : r.width=0
    · simpa only [h,ite_true,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,Nat.zero_add]
    · simp only [h,ite_false,ne_eq,not_false_eq_true,decide_true,ite_true,List.map_cons,List.sum_cons,ih]

variable [CommRing K]

theorem pinShape (label : Nat→Nat) (j : Nat) (pos : 0<m) :
    shapeOf (preLabel (K:=K) (k:=k) (g:=g) (m:=m) label j) = [(0,m)] := by
  rw [preLabel,oneShape _ _ pos]
  rfl

theorem hornerShape (inv : Division K) (A : Box K k m g) (pos : 0<m) (j n : Nat) :
    shapeOf (shortHorner inv A j n) =
      (List.replicate n (shapeOf A ++ [(0,m),(0,m)])).flatten := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [shortHorner,pairShape _ _ pos,weigh,oneShape _ _ pos,serialShape,ih,
      show shapeOf (skip : Box K k m g) = [] by rfl,List.nil_append,
      List.replicate_succ', List.flatten_append]
    simp [List.append_assoc]

theorem Pieces.charged (a : Pieces K k m g) (pos : 0<m) (J : Nat) (rate : Nat→Nat) :
    invoice J rate a.plan = a.box.cost J rate := by
  rw [←a.schedule pos,priceProfile]
  rfl

#print axioms priceProfile
#print axioms hornerShape
#print axioms Pieces.charged
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Inner" => buildWindow (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun _=>anchor (baseHome u low (Q))) (rowSource inv u large low i)

local notation "Bits" => innerBits inv u large low i

def changeSize {m n k g : Nat} (h : m=n) (a : Ribbon.Pieces K k m g) :
    Ribbon.Pieces K k n g := h ▸ a

theorem changeRows {m n k g : Nat} (h : m=n) (a : Ribbon.Pieces K k m g) :
    (changeSize h a).box.rows = a.box.rows := by subst n; rfl

def innerPieces : Ribbon.Pieces K (2*(G)) (2^(Bits)) (G) :=
  changeSize (areaExact (V) (Q) low i.val (H) (W))
    (heightPieces (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv
      (fun _=>anchor (baseHome u low (Q))) (fun _ _=>Nat.two_pow_pos _)
      (actualEncoded inv u large low))

local notation "Box" => innerBox inv u large low i
local notation "Pieces" => innerPieces inv u large low i

theorem innerAssembly : (Box).rows = (Pieces).box.rows := by
  erw [innerSource,innerPieces,changeRows]
  unfold rowSource
  dsimp only
  erw [heightAssembly]
  rfl

theorem innerProfile : Ribbon.profile (Box).rows = (Pieces).plan := by
  rw [innerAssembly]
  exact (Pieces).schedule (Nat.two_pow_pos _)

theorem innerLength : (Box).rows.length = (Pieces).plan.length := by
  rw [←innerProfile,Ribbon.profileLength]

theorem innerCalls (J : Nat) (rate : Nat → Nat) :
    Ribbon.invoice J rate (Pieces).plan = (Box).cost J rate := by
  rw [←innerProfile,Ribbon.priceProfile]
  rfl

#print axioms innerPieces
#print axioms innerAssembly
#print axioms innerProfile
#print axioms innerLength
#print axioms innerCalls
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Port PaperCompact
variable {K : Type} [CommRing K] {k m g : Nat}
def Motion (inv : Division K) (n : Nat) (pos : 0<m) (a : Port.Box K k m g)
    (p : Pieces K k m g) : Prop :=
  let neg := weigh (-1) a
  let b := a.pinCalls (fun t=>t/(m/n)) n
  let r := 2*(n-1)
  p.before.rows = (march inv pos neg b r 0 0 r).rows ∧
  p.after.rows = (march inv pos b neg r 0 0 r).rows

def changeBox {l : Nat} (h : m=l) (a : Port.Box K k m g) : Port.Box K k l g := h ▸ a

theorem changeMotion {l : Nat} (h : m=l) (inv : Division K) (n : Nat) (pos : 0<m)
    (a : Port.Box K k m g) (p : Pieces K k m g) (endPos : 0<l) (ok : Motion inv n pos a p) :
    Motion inv n endPos (changeBox h a) (Copies.changeSize h p) := by
  subst l
  exact ok

#print axioms Motion
#print axioms changeMotion
end EntryClock.Instance.Ribbon
end


section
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
    (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => fun (a : Nat) (b : Nat → Nat) => 16*Shared.ticks q*304*(a*(Ref)*b w)
variable (J : Nat) (rate : Nat → Nat) (u : Nat)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Grid0" => v.physicalMesh q h p origin g0 s.c J rate hp zero hel
local notation "Xs" => v.poolChart q h
local notation "Bank0" => f.external q low h n




set_option maxHeartbeats 540000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem dispatchMotion (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :

    let a := (v.dispatchPieces q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long)

    Ribbon.Motion inv ell (v.occupiedPositive q (w:=w) low h n hel) (ABox) a := by
  simp only [dispatchPieces,andElim2,longPieces,layerPieces,corrections,Ribbon.Motion,
    Nat.mul_div_cancel_left _ hel]
  <;> exact ⟨rfl,rfl⟩

#print axioms dispatchMotion
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (n u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b)
    (eq : v.b=Rate.lg u)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (inv : Division K)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R" => Meter.window (Meter.homes u v.m v.b) (Series.density n)


set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
local notation "AL" => Codec.all (2^(H)) (pool q) (2^(H)) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits (W) 17) (fun _ => Twin.blank (W)) (Shared.ticks q)
local notation "Zero0" => usedRadius (H) n (0-(labels q-1))
local notation "Len0" => Route.size (AL) (v.retained low (H) n (Zero0))
local notation "FullSize" => labels q*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
theorem heightMotion (en : v.Encoded low) :
    Ribbon.Motion inv (labels q) (v.occupiedPositive q (w:=(W)) low (H) n
      (show 0<labels q from Nat.two_pow_pos _))
      (heightOrdinary v q low n u hp lo eq index actual inv)
      (heightPieces v q low n u hp lo eq index actual inv origin zero en) := by
  unfold heightOrdinary heightPieces pagePieces acrossPieces childPieces productPieces
  apply dispatchMotion

#print axioms heightMotion
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Bits" => innerBits inv u large low i
local notation "Pieces" => innerPieces inv u large low i

def ordinary : Port.Box K (2*(G)) (2^(Bits)) (G) :=
  Ribbon.changeBox (areaExact (V) (Q) low i.val (H) (W))
    (heightOrdinary (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv)

theorem actualMotion :
    Ribbon.Motion inv (labels (Q)) (Nat.two_pow_pos _)
      (ordinary inv u large low i) (Pieces) :=
  Ribbon.changeMotion (areaExact (V) (Q) low i.val (H) (W)) inv (labels (Q)) _ _ _
    (Nat.two_pow_pos _) (heightMotion (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv
      (fun _=>anchor (baseHome u low (Q))) (fun _ _=>Nat.two_pow_pos _) (actualEncoded inv u large low))

#print axioms ordinary
#print axioms actualMotion
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Bits" => innerBits inv u large low i
local notation "Pieces" => innerPieces inv u large low i
local notation "Rad" => usedRadius (H) i.val (0-(labels (Q)-1))
local notation "Al" => Codec.all (2^(H)) (pool (Q)) (2^(H)) (Raw.width (Instance.bits (V)))
local notation "SZ" => Route.size (Al) (Instance.retained (V) low (H) i.val (Rad))

theorem currentPos : 0<(SZ) := by
  have sz := (V).occupiedPositive (Q) (w:=(W)) low (H) i.val
    (show 0<labels (Q) from Nat.two_pow_pos _)
  exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left sz))

def currentTest (outside : Bool) (a : Nat) :=
  let c := ((V).outerChart (Q) low (H) i.val (Rad) (currentPos inv u large low i)
    (W) (show 0<labels (Q) from Nat.two_pow_pos _)).read a
  let flag := (V).centralFlag low (H) i.val c.2.2.2
  if (if outside then !flag else flag) then 1 else 0

def currentFilter (outside : Bool) : Port.Box K (2*(G)) (2^(Bits)) (G) :=
  Port.Box.preLabel (currentTest inv u large low i outside) 1

theorem filterCast {m n k g : Nat} (h : m=n) (a : Ribbon.Pieces K k m g) (l r : Nat→Nat)
    (a0 : a.low = Port.Box.preLabel l 1) (a1 : a.high = Port.Box.preLabel r 1) :
    (changeSize h a).low = Port.Box.preLabel l 1 ∧
    (changeSize h a).high = Port.Box.preLabel r 1 := by
  subst n
  exact ⟨a0,a1⟩


#print axioms currentTest
#print axioms currentFilter
#print axioms filterCast
end EntryClock.Instance.Copies
end


section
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
    (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => fun (a : Nat) (b : Nat → Nat) => 16*Shared.ticks q*304*(a*(Ref)*b w)
variable (J : Nat) (rate : Nat → Nat) (u : Nat)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Grid0" => v.physicalMesh q h p origin g0 s.c J rate hp zero hel
local notation "Xs" => v.poolChart q h
local notation "Bank0" => f.external q low h n




set_option maxHeartbeats 540000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
include fit cut d space size ok hp zero hc hel room useRow z lo en high big len bd inv in
theorem dispatchCenter (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :

    let a := (v.dispatchPieces q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long)
    let test := v.centralFlag low h n
    let hn := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (v.occupiedPositive q (w:=w) low h n hel)))
    let run := v.residentTest q low h n (Zero0) hel hn (w:=w) g0
    a.low = run test ∧ a.high = run (fun c=>!(test c)) := by
  simp only [dispatchPieces,andElim2,longPieces,layerPieces,buildCenter]
  <;> exact ⟨rfl,rfl⟩

#print axioms dispatchCenter
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (n u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b)
    (eq : v.b=Rate.lg u)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (inv : Division K)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R" => Meter.window (Meter.homes u v.m v.b) (Series.density n)


set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
local notation "AL" => Codec.all (2^(H)) (pool q) (2^(H)) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits (W) 17) (fun _ => Twin.blank (W)) (Shared.ticks q)
local notation "Zero0" => usedRadius (H) n (0-(labels q-1))
local notation "Len0" => Route.size (AL) (v.retained low (H) n (Zero0))
local notation "FullSize" => labels q*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))

theorem heightCenter (en : v.Encoded low) :
    let a := heightPieces v q low n u hp lo eq index actual inv origin zero en
    let test := v.centralFlag low (H) n
    let hel := show 0<labels q from Nat.two_pow_pos _
    let hn := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (v.occupiedPositive q (w:=(W)) low (H) n hel)))
    let run := v.residentTest q low (H) n (Zero0) hel hn (w:=(W)) (G)
    a.low = run test ∧ a.high = run (fun c=>!(test c)) := by
  unfold heightPieces pagePieces acrossPieces childPieces productPieces
  apply dispatchCenter

#print axioms heightCenter
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Bits" => innerBits inv u large low i
local notation "Pieces" => innerPieces inv u large low i
set_option maxHeartbeats 1200000
theorem centerLine :
    (Pieces).low = currentFilter inv u large low i false ∧
    (Pieces).high = currentFilter inv u large low i true := by
  have z := heightCenter (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv
    (fun _=>anchor (baseHome u low (Q))) (fun _ _=>Nat.two_pow_pos _) (actualEncoded inv u large low)
  exact filterCast (areaExact (V) (Q) low i.val (H) (W)) _
    (currentTest inv u large low i false) (currentTest inv u large low i true) z.1 z.2

#print axioms currentTest
#print axioms centerLine
end EntryClock.Instance.Copies
end
