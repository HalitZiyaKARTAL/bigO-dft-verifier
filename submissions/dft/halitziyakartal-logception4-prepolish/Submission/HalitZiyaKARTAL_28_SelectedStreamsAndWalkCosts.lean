prelude
import Submission.HalitZiyaKARTAL_27_PinnedRowsAndCorrectionLayers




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

def heightSink : List (Port.Row K) := by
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
  exact (v.sinkBox q enough.1 low (H) n cap.1 cap.2.1 cap.2.2.2 enough.2
    (rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^(H)) (pool q)))
    (Twin.Source.plain (Static.chart (2^(H)) (pool q)) (W))
    (cubeConstants v inv) rfl reached.2.1 reached.2.2
    (show 0<labels q from Nat.two_pow_pos _) inv (2^(H))).rows

def heightRise : List (Port.Row K) := by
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
  exact (v.riseBox q enough.1 low (H) n cap.1 cap.2.1 cap.2.2.2 enough.2
    (rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^(H)) (pool q)))
    (Twin.Source.plain (Static.chart (2^(H)) (pool q)) (W))
    (cubeConstants v inv) rfl reached.2.1 reached.2.2
    (show 0<labels q from Nat.two_pow_pos _) inv (2^(H))).rows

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

theorem getStream :
    let b := v.buildStreams q fit low h n cut d p space size f ok
      room useRow z s hc lg wide hel origin hp zero inv
    b.val.1.rows=(Sink).rows ∧ b.val.2.rows=(Rise).rows := by
  unfold buildStreams
  dsimp only
  generalize buildStreams._proof_1 v q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin inv = eqn
  revert eqn
  rw [nameZero]
  intro eqn
  exact ⟨rfl,rfl⟩
#print axioms getStream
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
include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem dispatchStreams (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :

    let a := (v.dispatchPieces q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long)

    a.sink.rows=(Sink).rows ∧ a.rise.rows=(Rise).rows := by
  simp only [dispatchPieces,andElim2,longPieces,layerPieces]
  exact getStream v q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin hp zero inv

#print axioms dispatchStreams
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
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (2^h)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (2^h)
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
theorem dispatchAtSpan (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) (long : (Q0) ≤ (2^h)^4) :

    let a := (v.dispatchPieces q fit low h n cut d p space size f ok room useRow z s hc
      hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long)

    a.sink.rows=(Sink).rows ∧ a.rise.rows=(Rise).rows := by
  have eq : (Span) = 2^h := by
    unfold Family.list
    rw [List.length_map]
    exact (Graph.Signed.Stationary.Grid.Single.depth [] h).1
  have h0 := dispatchStreams v q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin hp zero inv lo en high big len bd J rate u widthEq hg level index actual smaller long
  dsimp only at h0
  rw [eq] at h0
  exact h0

#print axioms dispatchAtSpan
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


theorem heightStreams (en : v.Encoded low) :
    let a := heightPieces v q low n u hp lo eq index actual inv origin zero en
    a.sink.rows=heightSink v q low n u hp lo eq index actual inv ∧
    a.rise.rows=heightRise v q low n u hp lo eq index actual inv := by
  unfold heightSink heightRise heightPieces pagePieces acrossPieces childPieces productPieces
  apply dispatchAtSpan

#print axioms heightStreams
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


omit [CommRing K] in
theorem changeStreams {m n k g : Nat} (h : m=n) (a : Ribbon.Pieces K k m g) :
    let b := changeSize h a
    b.sink.rows=a.sink.rows ∧ b.rise.rows=a.rise.rows := by subst n;exact ⟨rfl,rfl⟩

theorem selectedStreams :
    (Pieces).sink.rows=heightSink (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv ∧
    (Pieces).rise.rows=heightRise (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv := by
  have hs := heightStreams (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv
    (fun _=>anchor (baseHome u low (Q))) (fun _ _=>Nat.two_pow_pos _) (actualEncoded inv u large low)
  have hc := changeStreams (areaExact (V) (Q) low i.val (H) (W))
    (heightPieces (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv
    (fun _=>anchor (baseHome u low (Q))) (fun _ _=>Nat.two_pow_pos _) (actualEncoded inv u large low))
  exact ⟨hc.1.trans hs.1,hc.2.trans hs.2⟩

#print axioms selectedStreams
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance
open Lean.Grind PhaseClock PaperCompact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat→Bool)
    (h n w : Nat) {ell : Nat} (e : 0<ell) (inv : Division K)
    {g k : Nat} {m : Nat→Nat} (a : ∀ t, Port.Box K k (m t) g)

local notation "Rad" => fun t=>usedRadius h n (t-(ell-1))
def downWalk (t : Nat) : Passage K :=
  ⟨v.flex q low h n 0 ((Rad) t) 0 1 w e,fun i p=>
    let d := t-(i+1)
    let start := v.flex q low h n ((Rad) (d+1)) ((Rad) d) p 1 w e
    let slide := start ++ Ribbon.launch (a d) (p+start.length)
    slide ++ v.restore q low h n ((Rad) d) 0 (inv.inv d) w e (p+slide.length)⟩
def upWalk : Passage K :=
  ⟨[],fun t p=>
    let start := Ribbon.launch (a t) p
    start ++ v.flex q low h n ((Rad) t) ((Rad) (t+1)) (p+start.length) (inv.inv t) w e⟩
def endWalk (ptr : Nat→Nat) (t : Nat) : Port.Row K :=
  Ribbon.gatherRow (v.allOuter q low h n w e)
    (fun j=>v.depot q low h n ((Rad) j) w e) ptr t

theorem Passage.mono (p : Passage K) {x y : Nat} (hxy : x≤y) :
    (p.run x).length≤(p.run y).length := by
  induction y with
  | zero=>rw [Nat.eq_zero_of_le_zero hxy];exact Nat.le_refl _
  | succ y ih=>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    rw [run,List.length_append]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
#print axioms downWalk
#print axioms upWalk
#print axioms endWalk
end EntryClock.Instance
end


section
namespace EntryClock.Instance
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


local notation "Up" => v.rising q fit low h n cut d size room useRow z s hc lg wide hel inv
theorem riseLayer (t : Nat) :
    (v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv t).rows =
    (Up).run t ++ [v.endWalk q low h n w hel (fun j=>((Up).run j).length) t] := by
  have h0 : Passage.run (Up) = (Rise) := by
    funext i
    apply upRows
  rw [h0]
  rfl
#print axioms riseLayer
end EntryClock.Instance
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


omit [CommRing K] in

local notation "Arr" => bandAt inv u large low i
local notation "Down" => Instance.downWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _) inv (Arr)
local notation "Up" => Instance.upWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _) inv (Arr)
local notation "Out" => Instance.endWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400
theorem selectedDown :
    (Pieces).sink.rows=((Down) (2^(H))).run (2^(H)) := by
  refine (selectedStreams inv u large low i).1.trans ?_
  unfold heightSink bandAt ordinaryAt
  symm
  apply downRows

theorem selectedUp :
    (Pieces).rise.rows=(Up).run (2^(H)) ++ [(Out)
      (fun t=>((Up).run t).length) (2^(H))] := by
  refine (selectedStreams inv u large low i).2.trans ?_
  unfold heightRise bandAt ordinaryAt
  apply riseLayer

#print axioms selectedDown
#print axioms selectedUp
end EntryClock.Instance.Copies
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
variable [Char0] {k0 g : ι→Nat} {m0 : ι→Nat→Nat} (a0 : ∀ i t,Port.Box F.K (k0 i) (m0 i t) (g i))
local notation "Inv" => division (F:=F)
local notation "Down" => fun i=>Instance.downWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) (Inv) (a0 i) (t i)
local notation "Up" => fun i=>Instance.upWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) (Inv) (a0 i)
local notation "Cap" => fun i=>2^(h i)
def StepBench (b : Bench mode ι) (s0 : ι→Passage F.K) (t : ι→Nat) : Bench mode (During t) :=
  ⟨fun d=>b.size d.i,Ty.p b.tray (Ty.p Ty.w Ty.w),
    fun d=>(b.env d.i,d.j,((s0 d.i).run d.j).length)⟩

omit data lim [Char0] in
theorem stepAccess (s0 : ι→Passage F.K) (T : b.PolyWord t)
    (len : Small b.size (fun i=>((s0 i).run (t i)).length)) :
    (StepBench b s0 t).FreeReads b During.i ∧ (StepBench b s0 t).PolyWord During.j ∧
    (StepBench b s0 t).PolyWord (fun d=>((s0 d.i).run d.j).length) :=
  ⟨⟨Can.first,Small.self _⟩,⟨Can.second.fst,T.small.during⟩,
    ⟨Can.second.snd,(len.reindex During.i).mono fun d=>Passage.mono _ (Nat.le_of_lt d.hj)⟩⟩

#print axioms stepAccess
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
variable [Char0] {k0 g : ι→Nat} {m0 : ι→Nat→Nat} (a0 : ∀ i t,Port.Box F.K (k0 i) (m0 i t) (g i))
local notation "Inv" => division (F:=F)
local notation "Down" => fun i=>Instance.downWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) (Inv) (a0 i) (t i)
local notation "Up" => fun i=>Instance.upWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) (Inv) (a0 i)
local notation "Cap" => fun i=>2^(h i)

abbrev Ready (b : Bench mode ι) (B : ι→Nat) (n : ι→Nat)
    {k0 g : ι→Nat} {m0 : ι→Nat→Nat} (box : ∀ i t,Port.Box F.K (k0 i) (m0 i t) (g i)) :=
  ∀ {κ : Type} (c : Bench mode κ) (u : κ→ι), c.FreeReads b u → c.size=(fun i=>b.size (u i)) →
    ∀ (x : κ→Nat), c.PolyWord x → (∀ i,x i<n (u i)) →
      Routed c (fun i=>B (u i)) (fun i=>launch (box (u i) (x i)))

theorem downCode (T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Down) i).run (t i)).length)) :
    RowsCode b B (fun i=>((Down) i).run (t i)) := by
  have seed := data.forward (wt:=fun _=>1) lim (WordIn.wc 0) (data.clock T) (WordIn.wc 0) Can.one
  refine Active.passage (Down) t lim len T.small (up lim T.dry) seed.code ?_
  let c0 := StepBench b (Down) t
  have z := stepAccess (Down) T len
  have f : c0.FreeReads b During.i := z.1
  have a1 := data.extend f rfl
  let clock (i : During t) := t i.i-(i.j+1)
  have step : c0.PolyWord clock := (T.transfer f).sub (z.2.1.add (WordIn.wc 1))
  have code := y0 c0 During.i f rfl clock step (by intro i;unfold clock;have := i.hj;omega)
  exact a1.descend (box:=fun i=>a0 i.i (clock i)) (lim.reindex During.i) step z.2.2 code

theorem upCode (T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Up) i).run (t i)).length)) :
    RowsCode b B (fun i=>((Up) i).run (t i)) := by
  refine Active.passage (Up) t lim len T.small (up lim T.dry) (blank lim) ?_
  let c0 := StepBench b (Up) t
  have z := stepAccess (Up) T len
  have f : c0.FreeReads b During.i := z.1
  have a1 := data.extend f rfl
  have code := y0 c0 During.i f rfl During.j z.2.1 (fun i=>i.hj)
  exact a1.ascend (box:=fun i=>a0 i.i i.j) (lim.reindex During.i) z.2.1 z.2.2 code

#print axioms downCode
#print axioms upCode
end Router
end
end HalitZiyaKARTALNative71.Score
end


section
namespace EntryClock.Instance
open Lean.Grind PhaseClock PaperCompact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat→Bool)
    (h n w : Nat) {ell : Nat} (e : 0<ell) (inv : Division K)
    {g k : Nat} {m : Nat→Nat} (a : ∀ t, Port.Box K k (m t) g)

local notation "Rad" => fun t=>usedRadius h n (t-(ell-1))

local notation "D" => v.downWalk q low h n w e inv a
theorem downCost (t d : Nat) (hd : d<t) :
    Port.bill (Port.scans 1) (Ribbon.launch (a d) 0) ≤
      Port.bill (Port.scans 1) (((D) t).run t) := by
  have bound (i : Nat) (_hi : i<t) :
      Port.bill (Port.scans 1) (Ribbon.launch (a (t-(i+1))) 0) ≤
        Port.bill (Port.scans 1) (((D) t).run (i+1)) := by
    rw [Passage.run,Port.Box.append_fee]
    refine Nat.le_trans ?_ (Nat.le_add_left ..)
    dsimp only [downWalk]
    rw [Port.Box.append_fee,Port.Box.append_fee]
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    unfold Ribbon.launch
    split
    · rw [Port.Box.place_fee,Port.Box.place_fee];exact Nat.le_refl _
    · exact Nat.le_refl _
  have mono (i z : Nat) (hz : i≤z) :
      Port.bill (Port.scans 1) (((D) t).run i) ≤ Port.bill (Port.scans 1) (((D) t).run z) := by
    induction z with
    | zero=>rw [Nat.eq_zero_of_le_zero hz];exact Nat.le_refl _
    | succ z ih=>
      by_cases eq : i=z+1
      · rw [eq];exact Nat.le_refl _
      rw [Passage.run,Port.Box.append_fee]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
  have h0 := Nat.le_trans (bound (t-(d+1)) (by omega)) (mono _ t (by omega))
  rw [show t-(t-(d+1)+1)=d by omega] at h0
  exact h0

theorem streamCharge {m : Nat} (p : Ribbon.Pieces K k m g) (pos : 0<m) :
    p.sink.fee ≤ p.box.fee ∧ p.rise.fee ≤ p.box.fee := by
  simp only [Ribbon.Pieces.box,Ribbon.whole,(Ribbon.togetherBill pos _ _ 1 id).1,Port.Box.serial_fee]
  omega

#print axioms downCost
#print axioms streamCharge
end EntryClock.Instance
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


omit [CommRing K] in

local notation "Arr" => bandAt inv u large low i
local notation "Down" => Instance.downWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _) inv (Arr)
local notation "Up" => Instance.upWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _) inv (Arr)
local notation "Out" => Instance.endWalk (V) (Q) low (H) i.val (W) (ell:=labels (Q)) (Nat.two_pow_pos _)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5400

theorem bandBill (t : Nat) (ht : t<2^(H)) : ((Arr) t).fee ≤ (Pieces).box.fee := by
  have price := downCost (V) (Q) low (H) i.val (W) (ell:=labels (Q))
    (Nat.two_pow_pos _) inv (Arr) (2^(H)) t ht
  rw [←selectedDown] at price
  have end0 := (streamCharge (Pieces) (Nat.two_pow_pos _)).1
  by_cases he : 0<widthAt inv u large low i t
  · have pos := Nat.mul_pos (show 0<labels (Q) from Nat.two_pow_pos _)
      (Nat.mul_pos (shortChart (Q)).pos he)
    unfold Ribbon.launch at price
    erw [ite_eq_left pos,Port.Box.place_fee] at price
    exact Nat.le_trans price end0
  · unfold Port.Box.fee
    rw [bandRows,dite_eq_right he]
    exact Nat.zero_le _

#print axioms bandBill
end EntryClock.Instance.Copies
end
