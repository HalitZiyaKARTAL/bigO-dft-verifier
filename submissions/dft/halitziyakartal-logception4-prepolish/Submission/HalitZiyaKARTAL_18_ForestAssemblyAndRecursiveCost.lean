import Submission.HalitZiyaKARTAL_16_WindowConstructionAndBudget
import Submission.HalitZiyaKARTAL_17_SignedSweepsAndForestAscent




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


include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
def explicitLong (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate))} := by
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
  obtain ⟨prog,ok0,bill⟩ := v.buildPricedLayer q fit low h n cut d p space size f ok room useRow z s hc
    lg wide hel origin hp zero inv lo en high big len bd ext other
  let num := mesh.volume (Bank0) [] ((B)+1) h
  have x : (LocalFee)+16*(Ref)=(X0)*(Ref) := by rw [Nat.add_mul]
  have y : ((Calls) J rate)=(Y0)*(Ref) := by dsimp only; ac_rfl
  have a : priced ext J rate (192*(R)*((X0)*num)+32*((LocalFee)+16*(Ref))) (192*(R)*((Y0)*num)) := by
    rw [←Nat.mul_assoc (192*(R)) (X0),←Nat.mul_assoc (192*(R)) (Y0)]
    exact ⟨Nat.le_trans fees (Nat.add_le_add_left (Nat.mul_le_mul_left 32
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<16)) (Nat.le_add_left ..))) _),calls⟩
  refine ⟨prog,ok0,fullCap prog ext J rate (Nat.lt_of_lt_of_le (by decide : 0<22) far)
    (bill (R) bound there J rate) a ?_ ?_⟩
  · rw [x,Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ small
  · rw [y,Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ small
#print axioms explicitLong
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



include fit cut d space size ok hp zero hc hel room useRow z lo en high big len bd inv in
set_option maxHeartbeats 650000 in


def explicitDispatch (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PlansData (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate))} := by
  have b1 : ell ≤ 2*Shared.count (Forest.plans v.m v.b low v.large hp)[n] := by
    rw [←actual]
    exact bd
  obtain ⟨_,top,cap,there,far,branch⟩ := Meter.branchAt low v.large lo widthEq hp n index ell b1 h level
  if small : (2^h)^4 < (Q0) then
    have res := v.explicitUncut q fit low h n cut d p space size f ok room useRow z s
      hc hg hel origin hp zero inv J rate lo high big len bd (Q0) cap (Nat.le_of_lt small)
    have er : (Zero0) = usedRadius h n 0 := congrArg (usedRadius h n) (Nat.zero_sub (ell-1))
    rw [←er] at res
    obtain ⟨prog,good,fees,calls⟩ := res
    have w0 : (R) ≤ 192*(R) := Nat.le_mul_of_pos_left _ (by decide)
    exact ⟨prog,good,Nat.le_trans fees (Nat.mul_le_mul w0
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 9≤16 by decide)) _)),
      Nat.le_trans calls (Nat.mul_le_mul_right _ w0)⟩
  else
    have reached := branch.resolve_left (fun s => small s.1)
    exact v.explicitLong q fit low h n cut d p space size f ok room useRow z s hc
      reached.2.1 reached.2.2 hel origin hp zero inv lo en high big len bd J rate (Q0) top far there (smaller reached.1)
#print axioms explicitDispatch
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

include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
set_option maxHeartbeats 740000 in


def explicitProduct (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    let mesh := v.physicalMesh q h p origin g0 s.c J rate hp zero hel
    ((Q0) ≤ (2^h)^4 → mesh.PlansData ((F0).external q low h n) (Series.density n)
      (192*(R)*(X0)) (192*(R)*(Y0)) h) →
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls))} := by
  intro mem p mesh smaller
  have upper : h≤2^v.b := Nat.le_trans level
    (Nat.le_trans (Nat.sub_le ..) ((Rate.above u v.b).mp (Nat.le_of_eq eq.symm)))
  have extra := (Meter.geometry v.large lo eq).1
  have cap := v.planRoom q low h n hp mem lo (by omega) upper
  have b0 : q.b=v.b := actual ▸ (Meter.planLengths v.m v.b low v.large hp n index ell
    (by rw [←actual];exact bd)).1
  have four : 4≤q.b := by have := v.large;omega
  exact v.explicitDispatch q (Fit0) low h n cap.1 cap.2.1 p cap.2.2.1 cap.2.2.2
    (F0) (fun _ _ _ _ => rfl) (Meter.homeWidth v.large lo eq level hw hg0).2 useRow z s hc hel
    origin hp zero inv lo en (by rw [b0];exact upper) four len bd J rate u eq hg level index actual smaller
#print axioms explicitProduct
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

include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
set_option maxHeartbeats 740000 in


def explicitChildren (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ((Q0) ≤ (2^h)^4 → Copies.ProductData v q low n p origin g0 s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (Series.density n) h) →
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls))} := by
  intro mem p smaller
  exact v.explicitProduct q low h n u hp lo eq level index actual ell len bd hw hg0 useRow
    z s hc origin zero inv en J rate hg hel (fun long =>
      Copies.buildPositive v q low n hel p origin g0 hp zero s.c J rate (F0)
        (192*(R)*(X0)) (192*(R)*(Y0)) (smaller long))
#print axioms explicitChildren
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

include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
set_option maxHeartbeats 740000 in


def explicitAcross (hg : 0<h) (hel : 0<ell)
    (step : ∀ k, k≤h → (Q0) ≤ (2^k)^4 → Copies.LocalPages v q low n (F0) w g0 k) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls))} := by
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
  exact table h (Nat.le_refl _) h hg (Nat.le_refl _)
#print axioms explicitAcross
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

include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
set_option maxHeartbeats 740000 in


def explicitPages (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls))} := by
  apply v.explicitAcross q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z
    s hc origin zero inv en J rate hg hel
  intro k bound _
  have enough := (Meter.homeWidth v.large lo eq (Nat.le_trans bound level) hw hg0).2
  exact Copies.localPages v q low n k (Fit0) ell enough
#print axioms explicitPages
end EntryClock.Instance
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

include inv large in
theorem fitsSeed : (Start.leaves K (M)).width (U) (N) (Q) ≤ G := by
  have e := fitStage (Z) inv u large 0 (Nat.zero_le _)
  rw [startStage] at e
  exact e

include large in
theorem wholeLength : (G) = (Q)*((U)*((N)*2^(8*(M))))*(W) := by
  have e := (Meter.geometry (Base) (Fit) (eq:=rfl)).2.2.2.2.2
  have a : Meter.size (M) (B) = (U)*((N)*2^(8*(M))) := by
    unfold Meter.size
    simp only [←Nat.pow_add,←Nat.pow_mul]
    congr 1
    omega
  rw [a] at e
  exact e.symm

local notation "Sg" => (fun f => Atom.signBox (A) (U) (N) (Q) f (fitsSeed inv u large) (2*(G)))
local notation "Row" => (fun f => Atom.action (A) (U) (N) (Q) (twist f))

def lead : (Script) :=
  [.inl ((Sg) (F).f),.inr (Z),.inl ((Sg) (F).g),.inr (Z),.inl ((Sg) (F).h),.inr (Z),.inl ((Sg) (F).j)]

theorem leadSign (f : Start.Edit (A).X) :
    (Check) (A) [.inl ((Sg) f)] ((Row) f) := by
  intro x
  exact (A).signSame (U) (N) (Q) f (fitsSeed inv u large) (2*(G)) (inv.inv 1) x

theorem leadPaid :
    bill Port.Box.fee (lead inv u large) = 8*(Bank) ∧ bill (Pay) (lead inv u large) = 0 := by
  have e (f : Start.Edit (A).X) :=
    (A).signPrice (U) (N) (Q) f (fitsSeed inv u large) (2*(G)) 1 (Cost)
  simp only [lead,bill,List.filterMap_cons,List.filterMap_nil,Sum.getLeft?,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,fun f => (e f).1,fun f => (e f).2]
  omega

#print axioms leadPaid
#print axioms leadSign
#print axioms wholeLength
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Merge EarlyWalsh Site Wiring.Parallel Instance.Copies PaperCompact
set_option synthInstance.maxSize 512
set_option maxHeartbeats 250000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Low) (i : Nat)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "H" => Meter.height u (M) (B)
local notation "g0" => Meter.g u
local notation "U" => 2^(2*(B))
local notation "G" => 2^(56*(M))
local notation "N" => 2^(H)
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "D" => dimensions u large
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "Q" => packedHomePhases (V) (Room)
local notation "P" => fun x : Port.Box K (2*(g0)) (2^(g0)) (g0) => Port.Box.cost x 1 (Meter.cost 10000)
local notation "Bank" => 2^(g0)
local notation "Band0" => parentBand (halfLaw inv) low i (M)
local notation "L" => Serial.markAt (i+1) true low
local notation "R" => Serial.markAt (i+1) false low
variable (lt : i < heightIndex u)
local notation "Bound" => fitBranch low inv u large i lt
local notation "Ad" => And.left (EarlyWalsh.actual u large (i+1) lt)

def fork (xs ys : Listing K u) : Listing K u :=
  (Band0).join inv u (U) (G) (N) (Bound) (Ad) xs ys

local notation "F" => Ascent.fork inv u large low i lt

theorem forkLive (xs ys : Listing K u) :
    EarlyWalsh.live ((F) xs ys) = EarlyWalsh.live xs ++ EarlyWalsh.live ys ++ EarlyWalsh.live xs :=
  (Band0).joinLive inv u (U) (G) (N) (Bound) (Ad) xs ys

theorem forkPaid (xs ys : Listing K u) :
    bill Port.Box.fee ((F) xs ys) =
      24*(Bank) + bill Port.Box.fee xs + bill Port.Box.fee ys + bill Port.Box.fee xs ∧
    bill (P) ((F) xs ys) = 4*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (i+1))) +
      bill (P) xs + bill (P) ys + bill (P) xs :=
  (Band0).joinPaid inv u (U) (G) (N) (Bound) (Ad) xs ys

theorem forkExpand (bottom : Low → Listing K u) :
    EarlyWalsh.expand ((F) [.inr (L)] [.inr (R)]) bottom = (F) (bottom (L)) (bottom (R)) := by
  simp only [Ascent.fork,Band.join,splice,Band.select,EarlyWalsh.expand,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,Sum.elim,List.append_nil]

local notation "Ok" => performs inv u large (U) (G) (M) (N) (Q)

theorem commonPhases : ∀ k j, ∃ a, ((Q) k).T j =
    (Phases.paired (V).half (V).hh (g0) (Meter.r (B) 10000) (Room) id).T a :=
  fun k j => ⟨Meter.r (B) 10000*(k*2^(2*(B)+64*(M))+j),rfl⟩

theorem forkAct {xs ys : Listing K u}
    (hx : (Ok) (stage (halfLaw inv) (L) (i+1) (M)) xs)
    (hy : (Ok) (stage (halfLaw inv) (R) (i+1) (M)) ys) :
    (Ok) (stage (halfLaw inv) low i (M)) ((F) xs ys) := by
  rw [← branch_goal _ _ _ _ lt]
  rw [← selected (halfLaw inv) low i (M) true] at hx
  rw [← selected (halfLaw inv) low i (M) false] at hy
  exact (Band0).joins inv u large (U) (G) (M) (N) (Q) (Bound) (Ad)
    (Focus.actualCount inv u large low (i+1) lt) (commonPhases inv u large) hx hy

#print axioms forkLive
#print axioms forkPaid
#print axioms forkExpand
#print axioms forkAct
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

def computed (xs : (Script)) :=
  ∀ src l d k, d<2^(2*(G)) → k<(Bank) → xs.foldl (Run) src l d k =
    Window.kernel (inv.inv 1) (G) (fun j => src l j k) d

local notation "Full" => Start.initialProduct (A) (inv.inv 1) (Half) (G) (W) (Room) (M) (B) (H) (F)

theorem finishLead (bottom : Low → (Script))
    (ok : (Plays) (stage (Half) (Z) 0 (M)) (bottom (Z))) :
    computed inv u large (EarlyWalsh.expand (lead inv u large) bottom) := by
  rw [startStage] at ok
  have t : (Check) (A) (bottom (Z)) ((A).all (U) (N) (M) (Qp) (Hs)) := ok
  have a {xs ys f g} (s : (Check) (A) xs f) (r : (Check) (A) ys g) :=
    combine inv u large (U) (N) (Q) (A) s r
  have e := leadSign inv u large
  have d := a (a (a (a (a (a (e (F).j) t) (e (F).h)) t) (e (F).g)) t) (e (F).f)
  have action : (Check) (A) (EarlyWalsh.expand (lead inv u large) bottom) (Full) := by
    simp only [lead,EarlyWalsh.expand,List.flatMap_cons,List.flatMap_nil,Sum.elim,
      List.append_nil,List.cons_append,List.nil_append] at d ⊢
    exact d
  intro x l d k hd hk
  have g := action ((A).extendBank (U) (N) (Q) x)
  rw [Atom.displayExtend] at g
  have eq := Start.initialBank (A) (inv.inv 1) (Half) (G) (W) (Room) (M) (B) (H)
    (wholeLength u large) (F) x
  exact (g l d k hd hk).trans (congrFun (congrFun (congrFun eq l) d) k)

#print axioms finishLead
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

theorem nested {X : Type} (xs : List (EarlyWalsh.Step X))
    (b c : Low → List (EarlyWalsh.Step X)) :
    EarlyWalsh.expand (EarlyWalsh.expand xs b) c =
    EarlyWalsh.expand xs (fun l => EarlyWalsh.expand (b l) c) := by
  unfold EarlyWalsh.expand
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f xs)
  funext s
  cases s <;> rfl

def nextLayer (i : Nat) (l : Low) : (Script) :=
  if t : i<M then Ascent.fork inv u large l i t
    [.inr (Serial.markAt (i+1) true l)] [.inr (Serial.markAt (i+1) false l)]
  else []

def layers : Nat → (Script)
  | 0 => lead inv u large
  | i+1 => EarlyWalsh.expand (layers i) (nextLayer inv u large i)

def forestRun : (Script) :=
  EarlyWalsh.expand (layers inv u large (M)) (guardProgram inv u large)

theorem nextTags (i : Nat) (lt : i<M) (l : Low) :
    EarlyWalsh.live (nextLayer inv u large i l) =
    [Serial.markAt (i+1) true l,Serial.markAt (i+1) false l,Serial.markAt (i+1) true l] := by
  rw [nextLayer,dite_eq_left lt,forkLive]
  rfl

theorem nextPrice (i : Nat) (lt : i<M) (l : Low) :
    bill Port.Box.fee (nextLayer inv u large i l) = 24*(Bank) ∧
    bill (Pay) (nextLayer inv u large i l) = 4*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (i+1))) := by
  rw [nextLayer,dite_eq_left lt]
  exact forkPaid inv u large l i lt _ _

theorem nextActs (i : Nat) (lt : i<M) (bottom : Low → (Script))
    (ok : ∀ l, (Plays) (stage (Half) l (i+1) (M)) (bottom l)) (l : Low) :
    (Plays) (stage (Half) l i (M)) (EarlyWalsh.expand (nextLayer inv u large i l) bottom) := by
  rw [nextLayer,dite_eq_left lt,forkExpand]
  exact forkAct inv u large l i lt (ok _) (ok _)

#print axioms nested
#print axioms nextTags
#print axioms nextPrice
#print axioms nextActs
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

theorem foldActs (i : Nat) (le : i≤M) (bottom : Low → (Script))
    (ok : ∀ l, (Plays) (stage (Half) l i (M)) (bottom l)) :
    computed inv u large (EarlyWalsh.expand (layers inv u large i) bottom) := by
  induction i generalizing bottom with
  | zero => exact finishLead inv u large bottom (ok (Z))
  | succ i ih =>
    rw [layers,nested]
    exact ih (Nat.le_of_lt le) _ (nextActs inv u large i le bottom ok)

theorem forestKernel : computed inv u large (forestRun inv u large) :=
  foldActs inv u large (M) (Nat.le_refl _) _ (guardLeaf inv u large)

#print axioms foldActs
#print axioms forestKernel
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

open Graph.Signed.Stationary.Grid.Wire
local notation "Go" => EarlyWalsh.merged inv u large (Focus.actualOrder inv u large)
local notation "X" => layers inv u large
local notation "Prog" => forestRun inv u large
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Charge" => (fun i => (Bank)*Meter.cost 10000 (EarlyWalsh.width u i))

theorem layerMatch (p : Nat) (le : p≤M) :
    live ((X) p) = live (spine (Go) p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [layers,expandLive _ _ _ (nextTags inv u large p le), ih (Nat.le_of_lt le),
      spine,expandLive _ _ (fun l => [Serial.markAt (p+1) true l, Serial.markAt (p+1) false l,
        Serial.markAt (p+1) true l]) (fun _ => rfl)]

theorem layerCount (p : Nat) (le : p≤M) : (live ((X) p)).length = 3*3^p := by
  rw [layerMatch inv u large p le,(spineLive (Go) p).length_eq,copiesCount,Serial.wordCount]

theorem layerOrdinary (p : Nat) (le : p≤M) :
    bill Port.Box.fee ((X) p) + 28*(Bank) = 36*3^p*(Bank) := by
  induction p with
  | zero =>
    rw [layers,(leadPaid inv u large).1,Nat.pow_zero,Nat.mul_one]
    omega
  | succ p ih =>
    rw [layers,expandBill _ _ _ _ (fun l => (nextPrice inv u large p le l).1),
      layerCount inv u large p (Nat.le_of_lt le),Nat.pow_succ]
    have h := ih (Nat.le_of_lt le)
    grind

theorem layerEarly (p : Nat) (le : p≤M) :
    bill (Pay) ((X) p) = 4 * Series.span (fun i => 3^i*((Bank)*Meter.cost 10000 (EarlyWalsh.width u i))) 1 p := by
  induction p with
  | zero => exact (leadPaid inv u large).2
  | succ p ih =>
    rw [layers,expandBill _ _ _ _ (fun l => (nextPrice inv u large p le l).2),
      layerCount inv u large p (Nat.le_of_lt le),ih (Nat.le_of_lt le),
      Serial.addLast,Nat.add_comm 1 p,Nat.mul_add,Nat.pow_succ]
    apply congrArg (Nat.add _)
    ac_rfl

#print axioms layerMatch
#print axioms layerOrdinary
#print axioms layerEarly
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

open Graph.Signed.Stationary.Grid.Wire
local notation "Go" => EarlyWalsh.merged inv u large (Focus.actualOrder inv u large)
local notation "X" => layers inv u large
local notation "Prog" => forestRun inv u large
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Charge" => (fun i => (Bank)*Meter.cost 10000 (EarlyWalsh.width u i))

theorem forestTags : (live (Prog)).Perm (EarlyWalsh.copies 81 (Serial.words (M))) := by
  rw [forestRun,expandLive _ _ _ (guardSelectors inv u large),layerMatch inv u large (M) (Nat.le_refl _)]
  have h := (List.Perm.flatMap_right (fun l => [l,l,l]) (spineLive (Go) (M))).trans (EarlyWalsh.clone _ _)
  have q := (List.Perm.flatMap_right (fun l => [l,l,l,l,l,l,l,l,l]) h).trans (clone9 _ _)
  rw [List.flatMap_assoc] at q
  exact q


theorem forestFees : bill Port.Box.fee (Prog) + 28*(Bank) = 378*3^(M)*(Bank) := by
  rw [forestRun,expandBill _ _ _ (114*(Bank)) (fun l => (guardPrice inv u large l).1),
    layerCount inv u large (M) (Nat.le_refl _)]
  have z := layerOrdinary inv u large (M) (Nat.le_refl _)
  grind

theorem forestBound : bill Port.Box.fee (Prog) ≤ 378*Serial.scanFee u 0 := by
  refine Nat.le_trans (Nat.le_add_right _ (28*(Bank))) ?_
  rw [forestFees,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (overheadRoom u large)

theorem forestEarly : bill (Pay) (Prog) = (Early) := by
  rw [forestRun,expandBill _ _ _ _ (fun l => (guardPrice inv u large l).2),
    layerCount inv u large (M) (Nat.le_refl _),layerEarly inv u large (M) (Nat.le_refl _),Meter.early]
  have s : (fun i => 3^i*((Bank)*Meter.cost 10000 (EarlyWalsh.width u i))) =
      (fun i => (Bank)*Meter.term 10000 56 (G) (W) i) := by
    funext i
    rw [Nat.mul_left_comm]
    rfl
  rw [s,Serial.factor]
  change 4*((Bank)*_) + (3*3^(M))*(2*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (M)))) =
    (Bank)*(4*_ + 6*(3^(M)*Meter.cost 10000 (EarlyWalsh.width u (M))))
  rw [Nat.mul_add (Bank),show 6=3*2 by decide]
  ac_rfl


#print axioms forestTags
#print axioms forestFees
#print axioms forestBound
#print axioms forestEarly
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind PaperCompact Instance.Copies
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (inv : Division K)



def RowSource :=
  ∀ (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool), HeightSource inv u large low

variable (source : RowSource inv)

def checkedForest (u : Nat) (large : 2^80 ≤ Rate.lg u) :
    {b : Global.Plan K (Meter.g u) //
      Nonempty (Meter.Supply (inv.inv 1) u (Meter.g u) 379 (Global.generate (Meter.g u)) b)} :=
  Serial.checkedSupply inv u large (explicitHomes inv u large (source u large))
    (forestRun inv u large) 378 (Global.generate (Meter.g u)) (forestTags inv u large)
    (forestBound inv u large) (Nat.le_of_eq (forestEarly inv u large))
    (forestKernel inv u large) (Nat.le_refl _)



def buildForest : Global.Builder inv where
  make u large := (checkedForest inv source u large).val
  valid u large := (checkedForest inv source u large).property

def sourceProgram (w : Nat) := (buildForest inv source).program w

theorem sourceBranch (u : Nat) (large : Global.cutoff ≤ 2^u) :
    sourceProgram inv source (2^u) =
      (checkedForest inv source u (Global.thresholdLarge large)).val :=
  (buildForest inv source).programAt u large

def sourceRows (w : Nat) := Meter.emit (sourceProgram inv source w)

theorem sourceCorrect (u : Nat) (large : Global.cutoff ≤ 2^u) :
    Rows.Correct (inv.inv 1) (2^u) (sourceRows inv source (2^u)) :=
  ((buildForest inv source).large u large).certify.1

#print axioms checkedForest
#print axioms buildForest
#print axioms sourceProgram
#print axioms sourceBranch
#print axioms sourceCorrect
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind PaperCompact Instance.Copies
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (inv : Division K)




theorem available : Global.Pointwise inv := by
  intro u large
  exact Serial.supplyFromScript inv u large (forestRun inv u large) 378
    (Global.generate (Meter.g u)) (forestTags inv u large)
    (forestBound inv u large) (Nat.le_of_eq (forestEarly inv u large))
    (forestKernel inv u large) (Nat.le_refl _)

noncomputable def recipes := Global.chosen inv (available inv)
noncomputable def preparation := Global.setup inv (available inv)

theorem paidRecipes (w : Nat) (dy : Rows.dyadic w) :
    Rows.Correct (inv.inv 1) w (Global.chosen inv (available inv) w) ∧
    Rows.Budget w (2*(77952*379)+5*(Global.cutoff+1)) (Global.setup inv (available inv) w) (Meter.cost 10000) (Global.chosen inv (available inv) w) :=
  Global.family inv (available inv) w dy



theorem pairedComplete (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer (inv.inv 1) w x (Rows.descend (Global.chosen inv (available inv)) fuel w x) ∧
    Rows.expense (Global.chosen inv (available inv)) (Global.setup inv (available inv)) fuel w x.size ≤
      4*Rows.overhead (2*(77952*379)+5*(Global.cutoff+1))*(x.size*(w.sqrt*2^(56*Rate.star w))) :=
  Global.paired inv (available inv) w fuel dy room x pos mul

#print axioms available
#print axioms paidRecipes
#print axioms pairedComplete
end EntryClock.Ascent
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


set_option maxHeartbeats 650000 in


def explicitHeight (en : v.Encoded low) :
    HeightData v q low n u hp lo eq index actual origin := by
  have pos : 0<(H) := by
    have h := (Meter.geometry v.large lo eq).2.2.2.2.1
    unfold Meter.field at h
    omega
  exact v.explicitPages q low (H) n u hp lo eq (Nat.le_refl _) index actual (labels q)
    (labelBounds q).1 (labelBounds q).2 rfl rfl
    (fun k _ _ => rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^k) (pool q)))
    (fun k _ _ => Twin.Source.plain (Static.chart (2^k) (pool q)) (W))
    (cubeConstants v inv) rfl origin zero inv en 1 (Meter.cost 10000) pos (Nat.two_pow_pos _)

#print axioms explicitHeight
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Ascent
open Lean.Grind PaperCompact Instance.Copies
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (inv : Division K)



def rowSource : RowSource inv := by
  intro u large low i
  let v := actualInstance inv u large low
  let q := (plans u large low)[i.val]
  have dim := dimensions u large
  exact explicitHeight v q low i.val u dim.1 dim.2.2.1 rfl i.isLt rfl inv
    (fun _ => anchor (baseHome u low q)) (fun _ _ => Nat.two_pow_pos _)
    (actualEncoded inv u large low)

def explicitBuilder : Global.Builder inv := buildForest inv (rowSource inv)

def explicitRows (w : Nat) := Meter.emit ((explicitBuilder inv).program w)

theorem explicitCorrect (u : Nat) (large : Global.cutoff ≤ 2^u) :
    Rows.Correct (inv.inv 1) (2^u) (explicitRows inv (2^u)) :=
  sourceCorrect inv (rowSource inv) u large

#print axioms rowSource
#print axioms explicitBuilder
#print axioms explicitRows
#print axioms explicitCorrect
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind PaperCompact
variable {K : Type} [CommRing K] (inv : Division K)



def explicitChosen := Rows.Raw.choose (inv.inv 1) Global.cutoff (explicitRows inv)
def explicitSetup := Rows.Raw.setup Global.cutoff (explicitRows inv) Global.generate

theorem explicitPaidRecipes (w : Nat) (dy : Rows.dyadic w) :
    Rows.Correct (inv.inv 1) w (explicitChosen inv w) ∧
    Rows.Budget w (2*(77952*379)+5*(Global.cutoff+1))
      (explicitSetup inv w) (Meter.cost 10000) (explicitChosen inv w) :=
  Meter.supplyFamily (inv.inv 1) Global.cutoff 379 id Global.generate
    (explicitBuilder inv).program (explicitBuilder inv).large w dy

theorem explicitPairedComplete (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer (inv.inv 1) w x (Rows.descend (explicitChosen inv) fuel w x) ∧
    Rows.expense (explicitChosen inv) (explicitSetup inv) fuel w x.size ≤
      4*Rows.overhead (2*(77952*379)+5*(Global.cutoff+1))*(x.size*(w.sqrt*2^(56*Rate.star w))) :=
  Meter.paidOfSupply (inv.inv 1) Global.cutoff 379 id Global.generate
    (explicitBuilder inv).program (explicitBuilder inv).large w fuel dy room x pos mul

#print axioms explicitChosen
#print axioms explicitSetup
#print axioms explicitPaidRecipes
#print axioms explicitPairedComplete
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind PaperCompact

def selectedWidth (w : Nat) := decide (2^80 ≤ w.log2.log2)

theorem logarithmic {a : Nat} (pos : 0<a) (w : Nat) :
    a ≤ w.log2.log2 ↔ Global.threshold a ≤ w := by
  by_cases z : w=0
  · subst w
    exact iff_of_false (Nat.not_le.mpr pos) (Nat.not_le.mpr (Nat.two_pow_pos _))
  rw [Global.threshold,←Nat.le_log2 z]
  by_cases t : w.log2=0
  · rw [t]
    exact iff_of_false (Nat.not_le.mpr pos) (Nat.not_le.mpr (Nat.two_pow_pos _))
  exact Nat.le_log2 t

theorem selectedWidth_iff (w : Nat) : selectedWidth w = true ↔ Global.cutoff ≤ w := by
  rw [selectedWidth,decide_eq_true_eq]
  exact logarithmic (a:=2^80) (Nat.two_pow_pos _) w

variable {K : Type} [CommRing K] (inv : Division K)



def runRecipe (w : Nat) : Rows.Recipe K :=
  if h : selectedWidth w then
    if e : 2^w.log2 = w then
      Meter.emit (Global.Builder.relocate e
        ((explicitBuilder inv).make w.log2
          (Global.thresholdLarge (e.symm ▸ (selectedWidth_iff w).mp h))))
    else Meter.emit (Port.Box.chain (K:=K) (k:=2*w) (m:=2^w) (g:=w) [])
  else Pair.plan (inv.inv 1) w

theorem runRecipeEq : runRecipe inv = explicitChosen inv := by
  funext w
  rw [runRecipe,explicitChosen,Rows.Raw.choose,explicitRows,Global.Builder.program]
  by_cases h : selectedWidth w
  · have t := (selectedWidth_iff w).mp h
    rw [dite_eq_left h,ite_eq_right (Nat.not_lt.mpr t)]
    by_cases e : 2^w.log2 = w
    · rw [dite_eq_left e,dite_eq_left ⟨t,e⟩]
    · rw [dite_eq_right e,dite_eq_right (fun a => e a.2)]
  · have t : w < Global.cutoff := Nat.lt_of_not_ge (fun e => h ((selectedWidth_iff w).mpr e))
    rw [dite_eq_right h,ite_eq_left t]

theorem runPaid (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer (inv.inv 1) w x (Rows.descend (runRecipe inv) fuel w x) ∧
    Rows.expense (runRecipe inv) (explicitSetup inv) fuel w x.size ≤
      4*Rows.overhead (2*(77952*379)+5*(Global.cutoff+1))*(x.size*(w.sqrt*2^(56*Rate.star w))) := by
  rw [runRecipeEq]
  exact explicitPairedComplete inv w fuel dy room x pos mul

#print axioms runPaid
#print axioms selectedWidth_iff
#print axioms runRecipeEq
end EntryClock.Ascent
end
