import Submission.HalitZiyaKARTAL_13_WindowProductsAndDispatch




section
namespace Meter

theorem homeRoom {u m b h : Nat} (l : 10≤m) (lo : 2^(8*m)≤b)
    (eq : b=Rate.lg u) (level : h≤height u m b) :
    r b 10000 ≤ g u ∧ r b 10000*(2^h*2^(2*b+64*m)) ≤ g u := by
  have eq0 := (geometry l lo eq).2.2.2.2.2
  have e : size m b = 2^(2*b+64*m) := by
    unfold size
    rw [←Nat.pow_add,←Nat.pow_mul,show (b+32*m)*2=2*b+64*m by omega]
  rw [e,Nat.mul_comm] at eq0
  have bound := Nat.le_trans (Nat.mul_le_mul_left (r b 10000)
    (Nat.mul_le_mul_right (2^(2*b+64*m)) (Nat.pow_le_pow_right (by decide : 0<2) level)))
    (Nat.le_of_eq eq0)
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) bound,bound⟩
#print axioms homeRoom
theorem homeWidth {u m b h w g0 : Nat} (l : 10≤m) (lo : 2^(8*m)≤b)
    (eq : b=Rate.lg u) (level : h≤height u m b) (hw : w = r b 10000) (hg : g0 = g u) :
    w ≤ g0 ∧ w*(2^h*2^(2*b+64*m)) ≤ g0 := by
  subst w g0
  exact homeRoom l lo eq level
end Meter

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


theorem generatedProduct (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    let mesh := v.physicalMesh q h p origin g0 s.c J rate hp zero hel
    ((Q0) ≤ (2^h)^4 → mesh.PositivePlans ((F0).external q low h n) (Series.density n)
      (192*(R)*(X0)) (192*(R)*(Y0)) h) →
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls)) := by
  intro mem p mesh smaller
  have upper : h≤2^v.b := Nat.le_trans level
    (Nat.le_trans (Nat.sub_le ..) ((Rate.above u v.b).mp (Nat.le_of_eq eq.symm)))
  have extra := (Meter.geometry v.large lo eq).1
  have cap := v.planRoom q low h n hp mem lo (by omega) upper
  have b0 : q.b=v.b := actual ▸ (Meter.planLengths v.m v.b low v.large hp n index ell
    (by rw [←actual];exact bd)).1
  have four : 4≤q.b := by have := v.large;omega
  exact v.planProduct q (Fit0) low h n cap.1 cap.2.1 p cap.2.2.1 cap.2.2.2
    (F0) (fun _ _ _ _ => rfl) (Meter.homeWidth v.large lo eq level hw hg0).2 useRow z s hc hel
    origin hp zero inv lo en (by rw [b0];exact upper) four len bd J rate u eq hg level index actual smaller
#print axioms generatedProduct
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PaperCompact.Cross


structure Block (H N : Nat) where
  start : Nat
  fits : start + N ≤ H

variable {H N : Nat} (a : Block H N)
namespace Block
variable {X : Type} (z : X) (x y : Nat → X)

def take (a : Block H N) (z : X) (x : Nat → X) (i : Nat) :=
  if i<N then x (a.start+i) else z
def paste (a : Block H N) (x y : Nat → X) (i : Nat) :=
  if a.start≤i ∧ i<a.start+N then y (i-a.start) else x i

theorem pasteTake : a.paste x (a.take z x) = x := by
  funext i
  unfold paste
  split
  · next h => rw [take, ite_eq_left (by omega), Nat.add_sub_of_le h.1]
  · rfl

theorem takePaste (hy : ∀ i, N≤i → y i=z) :
    a.take z (a.paste x y) = y := by
  funext i
  unfold take
  split
  · next h => rw [paste, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · exact (hy i (by omega)).symm

theorem pasteTwice (u : Nat → X) :
    a.paste (a.paste x y) u = a.paste x u := by
  funext i
  unfold paste
  split <;> rfl

theorem takeOk {q : Codec X} {z : X} {x : Nat → X} (hx : (Codec.bank q z H).ok x) :
    (Codec.bank q z N).ok (a.take z x) := by
  have h := a.fits
  rw [Codec.bank_ok] at *
  exact ⟨fun i hi => by rw [take, ite_eq_left hi]; exact hx.1 _ (by omega),
    fun i hi => by rw [take, ite_eq_right (by omega)]⟩

theorem pasteOk {q : Codec X} {z : X} {x y : Nat → X}
    (hx : (Codec.bank q z H).ok x) (hy : (Codec.bank q z N).ok y) :
    (Codec.bank q z H).ok (a.paste x y) := by
  have h := a.fits
  rw [Codec.bank_ok] at hx hy ⊢
  constructor
  · intro i hi
    unfold paste
    split
    · exact hy.1 _ (by omega)
    · exact hx.1 i hi
  · intro i hi
    rw [paste, ite_eq_right (by omega), hx.2 i hi]

def select (x : Control) : Control :=
  (a.take (fun _ => false) x.1, a.take false x.2.1, a.take 0 x.2.2)
def fill (x y : Control) : Control :=
  (a.paste x.1 y.1, a.paste x.2.1 y.2.1, a.paste x.2.2 y.2.2)
def blank : Control := (fun _ _ => false, fun _ => false, fun _ => 0)
def clear (x : Control) := a.fill x blank
variable {m w : Nat} {b c : Control}
local notation "Outer" => Codec.all H m H w
local notation "Child" => Codec.all N m N w

theorem blankOk : (Child).ok blank := by
  refine ⟨?_,?_,?_⟩
  · exact (Codec.bank_ok ..).mpr
      ⟨fun _ _ => (Codec.word_ok ..).mpr (fun _ _ => rfl), fun _ _ => rfl⟩
  · exact (Codec.word_ok ..).mpr (fun _ _ => rfl)
  · exact (Codec.bank_ok ..).mpr ⟨fun _ _ => Nat.two_pow_pos _,fun _ _ => rfl⟩

theorem selectOk (hx : (Outer).ok b) : (Child).ok (a.select b) :=
  ⟨a.takeOk hx.1, a.takeOk hx.2.1, a.takeOk hx.2.2⟩
theorem fillOk (hx : (Outer).ok b) (hy : (Child).ok c) : (Outer).ok (a.fill b c) :=
  ⟨a.pasteOk hx.1 hy.1, a.pasteOk hx.2.1 hy.2.1, a.pasteOk hx.2.2 hy.2.2⟩
theorem clearOk (hx : (Outer).ok b) : (Outer).ok (a.clear b) := a.fillOk hx blankOk
theorem fillSelect (x : Control) : a.fill x (a.select x) = x :=
  Prod.ext (a.pasteTake ..) (Prod.ext (a.pasteTake ..) (a.pasteTake ..))
theorem fillTwice (x y t : Control) : a.fill (a.fill x y) t = a.fill x t :=
  Prod.ext (a.pasteTwice ..) (Prod.ext (a.pasteTwice ..) (a.pasteTwice ..))
theorem selectFill (x : Control) (hy : (Child).ok c) : a.select (a.fill x c) = c :=
  Prod.ext (a.takePaste _ _ _ ((Codec.bank_ok ..).mp hy.1).2)
    (Prod.ext (a.takePaste _ _ _ ((Codec.word_ok ..).mp hy.2.1))
      (a.takePaste _ _ _ ((Codec.bank_ok ..).mp hy.2.2).2))


def Independent (U : Control → Bool) : Prop := ∀ x y, U (a.fill x y) = U x
end Block

def subtree {h j : Nat} (p : Path) (depth : p.length+j=h) : Block (2^h) (2^j) where
  start := Raw.number p * 2^j
  fits := by
    rw [←depth,Nat.pow_add, ←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Raw.named p).2

theorem leafInterval {p t : Path} {j : Nat} (ht : t ∈ leaves p j) :
    Raw.number p * 2^j ≤ Raw.number t ∧ Raw.number t < Raw.number p * 2^j + 2^j := by
  induction j generalizing p with
  | zero =>
    simp only [leaves,List.mem_singleton] at ht
    subst t
    simp
  | succ j ih =>
    rw [leaves,List.mem_append] at ht
    rw [Nat.pow_succ,←Nat.mul_assoc]
    rcases ht with h|h <;> have a := ih h <;>
      simp only [Raw.number,Bool.toNat_false,Bool.toNat_true,Nat.add_mul,Nat.one_mul,
        Nat.zero_mul, Nat.mul_assoc 2] at a <;> omega


def opposite {h j : Nat} (p : Path) (b : Bool) (dep : p.length+(j+1)=h) : Block (2^h) (2^j) :=
  subtree ((!b)::p) (by rw [List.length_cons]; omega)

variable {K : Type} [CommRing K] (v : Instance K) (low : Nat → Bool) (n : Nat)
    {h j : Nat} (p : Path) (b : Bool) (dep : p.length+(j+1)=h)
theorem oppositeIndependent (d : Nat) :
    (opposite p b dep).Independent (PaperCompact.LocalProduct.gate (v.load low h n (b::p)) d) := by
  intro x y
  unfold PaperCompact.LocalProduct.gate load sub
  have hj : h-(b::p).length = j := by rw [List.length_cons]; omega
  rw [hj]
  have e (t : Path) (ht : t ∈ leaves (b::p) j) :
      v.scale low n t ((opposite p b dep).fill x y) = v.scale low n t x := by
    have u := leafInterval ht
    have outside : ¬((opposite p b dep).start ≤ Raw.number t ∧
        Raw.number t < (opposite p b dep).start + 2^j) := by
      cases b <;> simp only [opposite,subtree,Raw.number,Bool.not_false,Bool.not_true,
        Bool.toNat_true,Bool.toNat_false,Nat.add_mul,Nat.one_mul,Nat.zero_mul] at * <;> omega
    simp only [scale, Block.fill, Block.paste, ite_eq_right outside]
  rw [List.map_congr_left e]
#print axioms oppositeIndependent
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open PhaseClock Shared KeySpace.Contact EntryClock.Contact KeySpace

namespace Block
variable {H N : Nat} (a : Block H N) (m w : Nat) (U : Control → Bool)
local notation "Outer" => Codec.all H m H w
local notation "Child" => Codec.all N m N w


def accepts (x : Control) :=
  U x && decide ((Outer).rank (a.clear x) = (Outer).rank x)

theorem acceptsIff {x : Control} (hx : (Outer).ok x) :
    a.accepts m w U x = true ↔ U x=true ∧ a.clear x=x := by
  rw [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    have t := congrArg (fun i => (Outer).read i.val) e
    rw [(Outer).read_rank _ (a.clearOk hx), (Outer).read_rank _ hx] at t
    exact ⟨h,t⟩
  · rintro ⟨h,e⟩
    exact ⟨h,by rw [e]⟩

variable (free : a.Independent U) (live : 0<Route.size (Codec.all H m H w) U)
include free live in
theorem hasCopies : 0<Route.size (Outer) (a.accepts m w U) := by
  obtain ⟨hx,hu⟩ := (retain (Outer) U live).valid 0 live
  have ok := a.clearOk hx
  refine Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (Outer) ok ?_)
  exact (a.acceptsIff m w U ok).mpr ⟨(free _ blank).trans hu, a.fillTwice ..⟩

def outside (free : a.Independent U) (live : 0<Route.size (Outer) U) :=
  retain (Outer) (a.accepts m w U) (a.hasCopies m w U free live)

theorem allLive : 0<Route.size (Child) (fun _ => true) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ ((Child).valid 0 (Child).pos) rfl)

def reorder (free : a.Independent U) (live : 0<Route.size (Outer) U) :
    Recode (retain (Outer) U live) ((a.outside m w U free live).pair
      (retain (Child) (fun _ => true) (allLive m w))) where
  put x := (a.clear x,a.select x)
  get y := a.fill y.1 y.2
  forward x hx := by
    have ok := a.clearOk hx.1
    exact ⟨⟨ok,(a.acceptsIff m w U ok).mpr
      ⟨(free _ blank).trans hx.2, a.fillTwice ..⟩⟩,a.selectOk hx.1,rfl⟩
  backward y hy := ⟨a.fillOk hy.1.1 hy.2.1,
    (free _ _).trans (((a.acceptsIff m w U hy.1.1).mp hy.1.2).1)⟩
  left x _ := (a.fillTwice ..).trans (a.fillSelect x)
  right y hy := Prod.ext ((a.fillTwice ..).trans
    (((a.acceptsIff m w U hy.1.1).mp hy.1.2).2)) (a.selectFill _ hy.2.1)

include free live in
theorem retainedSize :
    Route.size (Outer) U = (a.outside m w U free live).size *
      Route.size (Child) (fun _ => true) := (a.reorder m w U free live).equal

end Block


def keep {A B X Y : Type} {a : Codec A} {b : Codec B} {x : Codec X} {y : Codec Y}
    (e : Recode x (a.pair y)) :
    Recode (b.pair x) (a.pair (b.pair y)) where
  put t := ((e.put t.2).1,t.1,(e.put t.2).2)
  get t := (t.2.1,e.get (t.1,t.2.2))
  forward _ h := ⟨(e.forward _ h.2).1,h.1,(e.forward _ h.2).2⟩
  backward _ h := ⟨h.2.1,e.backward _ ⟨h.1,h.2.2⟩⟩
  left _ h := Prod.ext rfl (e.left _ h.2)
  right t h := by
    dsimp only
    rw [e.right _ ⟨h.1,h.2.2⟩]

variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {h j : Nat}
    (a : Block (2^h) (2^j)) (U : Control → Bool) (free : a.Independent U)
    {ell : Nat} (w : Nat) (he : 0<ell)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "AJ" => Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
local notation "One" => fun _ : Control => true
variable (live : 0<Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) U)
local notation "L" => a.outside (pool q) (Raw.width v.bits) U free live
local notation "All" => Block.allLive (N:=2^j) (pool q) (Raw.width v.bits)
local notation "Inner" => v.maskChart q j (One) w he (All)
local notation "Parent" => v.maskChart q h U w he live

def full :
    Recode (Parent) ((L).pair (Inner)) :=
  keep (keep (keep (a.reorder (pool q) (Raw.width v.bits) U free live)))

local notation "E" => full v q a U free w he live

include he live free in
theorem width :
    v.maskedWidth q h w ell U = (L).size * v.maskedWidth q j w ell (One) := (E).equal

include he live free in
theorem packedRank (i : Fin (L).size) (k : Fin ell) (r : Ranks q) (hr : (shortChart q).ok r)
    (z : AllKeys w) (hz : (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)).ok z)
    (c : Control) (hc : (AJ).ok c) :
    (E).src (i.val*(Inner).size + v.maskNum q j (One) k r z c) =
      v.maskNum q h U k r z (a.fill ((L).read i.val) c) := by
  let y := ((L).read i.val,k,r,z,c)
  have ok : ((L).pair (Inner)).ok y := ⟨(L).valid _ i.isLt,trivial,hr,hz,hc,rfl⟩
  have rank : (((L).pair (Inner)).rank y).val =
      i.val*(Inner).size + v.maskNum q j (One) k r z c := by
    change ((L).rank ((L).read i.val)).val*(Inner).size + ((Inner).rank (k,r,z,c)).val = _
    rw [(L).rank_read _ i.isLt,v.maskPosition q j (One) he (All) k r z c hc rfl]
  rw [← rank, Recode.src, ((L).pair (Inner)).read_rank _ ok]
  have hy := ((E).backward _ ok).2.2.2
  exact v.maskPosition q h U he live k r z _ hy.1 hy.2

#print axioms full
#print axioms width
#print axioms packedRank
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid
open PhaseClock Shared KeySpace.Contact EntryClock.Contact KeySpace

variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {h j : Nat}
    (a : Block (2^h) (2^j)) (U : Control → Bool) (free : a.Independent U)
    {ell : Nat} (w : Nat) (he : 0<ell)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "AJ" => Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
local notation "One" => fun _ : Control => true
variable (live : 0<Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) U)
local notation "L" => a.outside (pool q) (Raw.width v.bits) U free live
local notation "All" => Block.allLive (N:=2^j) (pool q) (Raw.width v.bits)
local notation "Inner" => v.maskChart q j (One) w he (All)
local notation "Parent" => v.maskChart q h U w he live

local notation "E" => full v q a U free w he live
variable {S : Type} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (g : Nat)
    (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

def point {H N : Nat} (block : Block H N) (x : Control) (i : Space S) : Space S :=
  (bundle (block.fill x (Graph.Signed.index i.1)) i.1.2.2.2,i.2)

include hp zero in
theorem source (x c : Control) (good : (AL).ok (a.fill x c)) (hc : (AJ).ok c)
    (k : Fin ell) (r : Ranks q) (z : AllKeys w) (l row : Nat) :
    v.bandSource q p (origin l) k (LocalStep.cell (a.fill x c) r z row) =
    point a x (v.bandSource q p (origin l) k (LocalStep.cell c r z row)) := by
  have u := v.replaceInput q h p k hp (origin l) (zero l) _ good r z row
  have t := v.replaceInput q j p k hp (origin l) (zero l) _ hc r z row
  unfold point
  rw [t]
  exact congrArg (fun m => (bundle m row,(v.bandSource q p (origin l) k (LocalStep.cell c r z row)).2)) u

theorem inside (i : Fin (L).size) (x : Space S) :
    U (Graph.Signed.index (point a ((L).read i.val) x).1) = true := by
  have k := (L).valid _ i.isLt
  exact (free _ _).trans (((a.acceptsIff _ _ U k.1).mp k.2).1)

local notation "In" => v.maskView q h p origin g U
local notation "Out" => v.maskView q j p origin g (One)
set_option maxHeartbeats 800000 in
include he hp zero in
theorem split (src : Port.Bank K) (f : Nat → Space S → K) :
    (In).rep src f ↔ ∀ i : Fin (L).size,
      (Out).rep (Ribbon.pick (E) (Inner).size i.val src)
        (fun l y => f l (point a ((L).read i.val) y)) := by
  have row (i : Fin (L).size) (k : Fin ell) (r : Ranks q) (hr : (shortChart q).ok r)
      (z : AllKeys w) (hz : (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)).ok z)
      (c : Control) (hc : (AJ).ok c) (l d : Nat) :
      Ribbon.pick (E) (Inner).size i.val src l d (v.maskNum q j (One) k r z c) =
        src l d (v.maskNum q h U k r z (a.fill ((L).read i.val) c)) := by
    unfold Ribbon.pick
    rw [packedRank v q a U free w he live i k r hr z hz c hc]
  constructor
  · intro h0 i k r hr z hz c hc _ l d hd
    have out := (L).valid _ i.isLt
    have good := a.fillOk out.1 hc
    have pass : U (a.fill ((L).read i.val) c) = true :=
      (free _ _).trans (((a.acceptsIff _ _ U out.1).mp out.2).1)
    rw [row i k r hr z hz c hc, h0 k r hr z hz _ good pass l d hd,
      source v q a w p origin hp zero _ c good hc]
  · intro h0 k r hr z hz x hx px l d hd
    have legal : (L).ok (a.clear x) := ((a.reorder _ _ U free live).forward x ⟨hx,px⟩).1
    let i := (L).rank (a.clear x)
    have hc := a.selectOk hx
    have good := a.fillOk ((L).valid _ i.isLt).1 hc
    have t := h0 i k r hr z hz _ hc rfl l d hd
    dsimp only at t
    rw [row i k r hr z hz _ hc, ← source v q a w p origin hp zero _ _ good hc] at t
    have back : a.fill ((L).read i.val) (a.select x) = x := by
      rw [(L).read_rank _ legal]
      exact (a.fillTwice ..).trans (a.fillSelect x)
    rw [back] at t
    exact t
#print axioms split
#print axioms inside
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire
open PhaseClock PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512

theorem nodes (r p : Path) (j : Nat) :
    leaves (r++p) j = (leaves r j).map (fun t => t++p) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [leaves,leaves,List.map_append,←ih,←ih]
    rfl

theorem location (r p : Path) :
    Raw.number (r++p) = Raw.number p * 2^r.length + Raw.number r := by
  induction r with
  | nil => simp [Raw.number]
  | cons b r ih =>
    rw [List.cons_append,Raw.number,ih,List.length_cons,Nat.pow_succ,
        Raw.number,←Nat.mul_assoc (Raw.number p)]
    omega

variable {H N : Nat} (a : Block H N) {u t : Path}
    (hit : Raw.number u = a.start + Raw.number t) (small : Raw.number t < N)

include hit small in
theorem atHome {A : Type} (x y : Nat → A) : a.paste x y (Raw.number u) = y (Raw.number t) := by
  rw [Block.paste,hit,ite_eq_left (by omega),Nat.add_sub_cancel_left]

include hit small in
theorem putAt {A : Type} (x y : Nat → A) (z : A) :
    (fun i => if i=Raw.number u then z else a.paste x y i) =
      a.paste x (fun i => if i=Raw.number t then z else y i) := by
  funext i
  unfold Block.paste
  dsimp only
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool) (n : Nat)
    (z : Control)
include hit small in
theorem replaced (y : Control) (val : Fin (2^v.bits)) :
    v.replaceAt u (a.fill z y) val = a.fill z (v.replaceAt t y val) := by
  unfold replaceAt Block.fill
  simp only [atHome a hit small]
  exact Prod.ext rfl (Prod.ext (putAt a hit small ..) (putAt a hit small ..))

include hit small in
theorem directedAt (R : Defect (Fin (2^v.bits) × S) K) (x : Space S → K) (i : Space S) :
    (v.directed q low n R u).app x (point a z i) =
      (v.directed q low n R t).app (fun y => x (point a z y)) i := by
  let b := Graph.Signed.index i.1
  have inletEq : v.inlet u x (a.fill z b) = v.inlet t (fun y => x (point a z y)) b := by
    funext arg d
    unfold inlet
    rw [replaced a hit small]
    rfl
  have first : (a.fill z b).2.1 (Raw.number u)=b.2.1 (Raw.number t) := atHome a hit small _ _
  have second : v.project u (a.fill z b) = v.project t b :=
    congrArg (Packet.low v.bits) (atHome a hit small _ _)
  change (if (a.fill z b).2.1 (Raw.number u) then
    v.via q low n R (v.inlet u x (a.fill z b)) (v.project u (a.fill z b), i.2) i.1.2.2.2 else 0) = _
  rw [inletEq,first,second]
  rfl

variable {v} (f : Family v S) (p : Path) {h j : Nat} (dep : p.length+j=h)

def localFamily : Family v S where
  ops t := f.ops (t++p)
  stable t := f.stable (t++p)
  direct t := f.direct (t++p)
  bank t := f.bank (t++p)
  library := f.library
  common t := f.common (t++p)

theorem unitAction (r : Path) (hit : Raw.number (r++p)=(subtree p dep).start+Raw.number r)
    (small : Raw.number r < 2^j) (x : Space S → K) (i : Space S) :
    (f.unit q low n (r++p)).app x (point (subtree p dep) z i) =
    ((localFamily f p).unit q low n r).app (fun y => x (point (subtree p dep) z y)) i :=
  directedAt (subtree p dep) hit small (f.atHome (r++p)) q low n z (f.bank (r++p)) x i

theorem blockAction (x : Space S → K) (i : Space S) :
    ((f.external q low h n).call p).app x (point (subtree p dep) z i) =
      (pageProduct ((localFamily f p).list q low j n)).app
          (fun y => x (point (subtree p dep) z y)) i := by
  have len : h-p.length=j := by omega
  have leaf (t : Path) (ht : t ∈ leaves [] j) :
      Raw.number (t++p) = (subtree p dep).start + Raw.number t ∧ Raw.number t < 2^j := by
    have hlen : t.length=j := by simpa using (leaf_len ht)
    rw [location,hlen]
    exact ⟨rfl,hlen ▸ (Raw.named t).2⟩
  change (pageProduct ((leaves p (h-p.length)).map (f.unit q low n))).app _ _ = _
  have lt : leaves p j = (leaves [] j).map (fun t => t++p) := nodes [] p j
  rw [len,lt,List.map_map,Family.list]
  clear lt
  generalize leaves [] j = ts at *
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    have addr := leaf t List.mem_cons_self
    have sub (y : Space S) := ih y (fun r hr => leaf r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons,pageProduct,Op.mul_apply,Op.add_apply,Op.one_apply,Function.comp_apply]
    rw [sub i,unitAction q low n z f p dep t addr.1 addr.2,funext sub]
#print axioms directedAt
#print axioms blockAction
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512

variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
    (n : Nat) {h j : Nat} (path : Path) (dep : path.length+j=h)
    (U : Control → Bool) (free : (subtree path dep).Independent U)
    {ell w : Nat} (he : 0<ell) (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (g : Nat)
    (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (c : K) (J : Nat) (rate : Nat → Nat)
    (f : Family v S) (scan child : Nat)

local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "One" => fun _ : Control => true
local notation "Inner" => v.maskView q j p origin g (One)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate
local notation "W" => v.maskedWidth q j w ell (One)
local notation "Idx" => fun i : Space S => Graph.Signed.index (Prod.fst i)
local notation "Act" => pageProduct (Family.list (localFamily f path) q low j n)

theorem alive (h : Nat) (live : 0<v.maskedWidth q h w ell U) :
    0<Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) U := by
  apply Nat.pos_of_ne_zero
  intro hz
  unfold maskedWidth at live
  rw [hz,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at live
  exact Nat.lt_irrefl _ live

include he hp zero free in
theorem witness (live : 0<v.maskedWidth q h w ell U)
    (program : Ribbon.Fits (Pay) (Inner) (Act) (scan*(W)) (child*(W))) :
    Nonempty (Ribbon.Frozen (Pay) (Idx) U (v.maskView q h p origin g U)
      ((f.external q low h n).call path) scan child) := by
  obtain ⟨box,action,fees,calls⟩ := program
  let a := subtree path dep
  have pos := alive v q U h live
  let outside := a.outside (pool q) (Raw.width v.bits) U free pos
  let parent := v.maskChart q h U w he pos
  let small := v.maskChart q j (One) w he (Block.allLive (pool q) (Raw.width v.bits))
  exact ⟨{
    U := Fin ell × Ranks q × AllKeys w × Control
    V := Control × Fin ell × Ranks q × AllKeys w × Control
    Y := Space S
    outer := parent
    packed := outside.pair small
    reorder := full v q a U free w he pos
    width := rfl
    L := outside.size
    m := (W)
    count := rfl
    pos := outside.pos
    point := fun i _ => point a (outside.read i.val)
    inside := fun i _ => inside v q a U free pos i
    view := fun _ => (Inner)
    fixed := fun _ => v.maskStable q j p origin g (One)
    split := split v q a U free w he pos p origin g hp zero
    inner := fun _ => (Act)
    restrict := fun i _ => blockAction q low n (outside.read i.val) f path dep
    body := box
    action := fun _ => action
    fee := fees
    costs := calls }⟩



def Products (R depth : Nat) :=
  ∀ (r : Path) (k : Nat), 0<r.length → r.length+k=depth → 7≤k → 32*R≤2^k → 242≤R*2^k →
    let m := v.maskedWidth q k w ell (One)
    Ribbon.Fits (Pay) (v.maskView q k p origin g (One))
      (pageProduct ((localFamily f r).list q low k n)) (scan*m) (child*m)

theorem positive {R depth : Nat}
    (programs : Products v q low n p origin g c J rate f scan child R depth) :
    (v.physicalMesh q depth p origin g c J rate hp zero he).PositivePlans
      (f.external q low depth n) R scan child depth := by
  intro r k eq high rich many b d _ _ _ _ z _ _ live
  have len : ((!b)::r).length+k=depth := by rw [List.length_cons]; omega
  have pr := programs ((!b)::r) k (Nat.succ_pos _) len high rich many
  exact witness v q low n ((!b)::r) len _
    (oppositeIndependent v low n r b eq z) he p origin g hp zero c J rate f scan child live pr

#print axioms witness
#print axioms positive
end EntryClock.Instance.Copies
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


theorem generatedFromChildren (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ((Q0) ≤ (2^h)^4 → Copies.Products v q low n p origin g0 s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (Series.density n) h) →
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls)) := by
  intro mem p smaller
  exact v.generatedProduct q low h n u hp lo eq level index actual ell len bd hw hg0 useRow
    z s hc origin zero inv en J rate hg hel (fun long =>
      Copies.positive v q low n hel p origin g0 hp zero s.c J rate (F0)
        (192*(R)*(X0)) (192*(R)*(Y0)) (smaller long))
#print axioms generatedFromChildren
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire
open PhaseClock Shared KeySpace.Contact KeySpace PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (g off : Nat)
def rowAt (g off b : Nat) (i : Space S) : Space S :=
  ((i.1.1,i.1.2.1,i.1.2.2.1,b ^^^ Port.Translate.slide g off i.1.2.2.2),i.2)
def Transport (A B : Op K (Space S)) : Prop :=
  ∀ b x i, A.app (fun y => x (rowAt g off b y)) i = B.app x (rowAt g off b i)

theorem transportProduct (xs : List Path) (F G : Path → Op K (Space S))
    (step : ∀ t ∈ xs, Transport g off (F t) (G t)) :
    Transport g off (pageProduct (xs.map F)) (pageProduct (xs.map G)) := by
  induction xs with
  | nil => intro _ _ _; rfl
  | cons t xs ih =>
    intro b x i
    have sub := ih (fun r hr => step r (List.mem_cons_of_mem _ hr)) b x
    simp only [List.map_cons,pageProduct,Op.mul_apply,Op.add_apply,Op.one_apply]
    rw [funext sub,step t List.mem_cons_self b]

variable (v : Instance K) (q : Plan) (h : Nat) {w ell : Nat}
    (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (origin : Nat → Space S)
    (c : K) (J : Nat) (rate : Nat → Nat) (U : Control → Bool)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate
local notation "View" => v.maskView q h p origin g U



theorem transportFits {A B : Op K (Space S)} {fee cost : Nat}
    (step : Transport g off A B) (body : Ribbon.Fits (Pay) (View) A fee cost) :
    Ribbon.Fits (Pay) (View) B fee cost := by
  obtain ⟨box,action,fees,calls⟩ := body
  have equal := Port.Translate.billSame off box J rate
  refine ⟨Port.Translate.placeBox off box,?_,equal.1 ▸ fees,equal.2 ▸ calls⟩
  intro f src rep k r hr z hz t ht keep l b bound
  let src0 : Port.Bank K := fun lane d i => src lane (b ^^^ Port.Translate.slide g off d) i
  let f0 := fun lane y => f lane (rowAt g off b y)
  have rep0 : (View).rep src0 f0 := by
    intro k' r' hr' z' hz' t' ht' keep' lane d _
    have small := Nat.xor_lt_two_pow bound (Port.Translate.inside g off d)
    exact rep k' r' hr' z' hz' t' ht' keep' lane _ small
  have at0 := action f0 src0 rep0 k r hr z hz t ht keep l 0 (Nat.two_pow_pos _)
  have mv := step b (f l) (v.bandSource q p (origin l) k (LocalStep.cell t r z 0))
  have eq : rowAt g off b (v.bandSource q p (origin l) k (LocalStep.cell t r z 0)) =
      v.bandSource q p (origin l) k (LocalStep.cell t r z b) := by
    have row : b ^^^ Port.Translate.slide g off 0 = b := by
      simp only [Port.Translate.slide,Nat.zero_mul,Nat.zero_mod,Nat.xor_zero]
    exact congrArg (fun d => v.bandSource q p (origin l) k (LocalStep.cell t r z d)) row
  rw [eq] at mv
  exact (Port.Translate.atZero off box c src b l _).trans (at0.trans mv)

def displacement (v : Instance K) (w : Nat) (path : Path) (j : Nat) :=
  w*((Raw.number path*2^j)*2^(2*v.b+64*v.m))

theorem phaseAt (low : Nat → Bool) (fit : w≤g) (ell : Nat)
    (path : Path) {j : Nat} (dep : path.length+j=h)
    (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g)
    (t : Path) (ht : t ∈ leaves [] j) (u : Nat) (hu : u<2^(2*v.b+64*v.m))
    (x : Nat → K) (b d : Nat) :
    let shift := displacement v w path j
    ((v.bandNet low fit ell).ops t).T u (fun i => x (b ^^^ Port.Translate.slide g shift i)) d =
      ((localFamily (v.bandNet low fit ell) path).ops t).T u x (b ^^^ Port.Translate.slide g shift d) := by
  have len : t.length=j := by simpa using leaf_len ht
  have lt : Raw.number t < 2^j := len ▸ (Raw.named t).2
  have bound : w*((Raw.number path*2^j+Raw.number t+1)*2^(2*v.b+64*v.m)) ≤ g := by
    have lim : Raw.number path*2^j + 2^j ≤ 2^h := (subtree path dep).fits
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega : _ ≤ 2^h))) room
  have pos : v.address w (t++path) u =
      EntryClock.Instance.origin v.m v.b w (Raw.number path*2^j+Raw.number t) u := by
    rw [address,location,len];rfl
  intro shift
  change _ = Pair.part v.half g (v.address w (t++path) u) w x _
  rw [pos]
  exact Port.Translate.region g bound hu v.half x b d

#print axioms transportFits
#print axioms phaseAt
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool) (n : Nat)
    {ell w g : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (c : K) (J : Nat) (rate : Nat → Nat)
    (f : Family v S) (R : Nat)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate

def Complete (g j : Nat) :=
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  let start := usedRadius j n (0-(ell-1))
  ∃ prog : Port.Box K (2*g) (v.area q low j n start w ell) g,
    Ribbon.embeds c (v.labelView q low j n p start origin g) prog
      (pageProduct (f.list q low j n)) ∧
    priced prog J rate (192*R*(2^(160+697*q.b)*ref+16*ref))
      (192*R*(16*Shared.ticks q*304*(J*ref*rate w)))

def LocalPages (w g h : Nat) :=
  ∀ (path : Path) (j : Nat), 0<path.length → path.length+j=h → 7≤j →
    ∀ t ∈ leaves [] j, Transport g (displacement v w path j)
      (f.unit q low n t) ((localFamily f path).unit q low n t)

theorem smallerProducts {h : Nat} (steps : LocalPages v q low n f w g h)
    (smaller : ∀ j, 0<j → j<h → Complete v q low n p origin c J rate f R g j) :
    Products v q low n p origin g c J rate f (192*R*(X0)) (192*R*(Y0)) (Series.density n) h := by
  intro path j nonempty dep high _ _ m
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  have width : m=ref := by
    unfold m
    rw [v.poolMaskSize,List.filter_eq_self.mpr (by intro i _; rfl)]
    exact v.poolChartSize q j w ell
  have head : Ribbon.Fits (Pay)
      (v.labelView q low j n p (usedRadius j n (0-(ell-1))) origin g)
      (pageProduct (f.list q low j n)) (192*R*(X0)*m) (192*R*(Y0)*m) := by
    have a : 192*R*(X0)*m=192*R*(2^(160+697*q.b)*ref+16*ref) := by
      rw [width,Nat.mul_assoc, Nat.add_mul]
    have b : 192*R*(Y0)*m=192*R*(16*Shared.ticks q*304*(J*ref*rate w)) := by
      rw [width];ac_rfl
    rw [a,b]
    exact smaller j (by omega) (by omega)
  have full := Ribbon.Fits.castView (v.poolRootSize q low j n w ell).symm
    (v.maskFull q j p origin g low n).symm head
  exact transportFits g (displacement v w path j) v q j p origin c J rate (fun _ => true)
    (transportProduct _ _ _ _ _ (steps path j nonempty dep high)) full

#print axioms smallerProducts
end EntryClock.Instance.Copies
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


theorem generatedAcross (hg : 0<h) (hel : 0<ell)
    (step : ∀ k, k≤h → (Q0) ≤ (2^k)^4 → Copies.LocalPages v q low n (F0) w g0 k) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls)) := by
  intro mem p
  have allHeights (k : Nat) (pos : 0<k) (le : k≤h) :
      Copies.Complete v q low n p origin s.c J rate (F0) (R) g0 k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      exact v.generatedFromChildren q low k n u hp lo eq (Nat.le_trans le level) index actual
        ell len bd hw hg0 (useRow k pos le) (z k pos le) s hc origin zero inv en J rate pos hel
        (fun long => Copies.smallerProducts v q low n p origin s.c J rate (F0) (R)
          (step k le long) (fun j hj lt => ih j lt hj (by omega)))
  exact allHeights h hg (Nat.le_refl _)
#print axioms generatedAcross
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock

variable {K J I : Type} [CommRing K] (φ : Nat → Nat)


def pull (φ : Nat → Nat) (x : Data J K) : Data J K := fun j d => x j (φ d)

def Agrees (u v : Word (Data J K)) :=
  u.degree = v.degree ∧ ∀ x, u.effect (pull φ x) = pull φ (v.effect x)

theorem compose {u v s t : Word (Data J K)} (a : Agrees φ u v) (b : Agrees φ s t) :
    Agrees φ (u.thenDo s) (v.thenDo t) := by
  constructor
  · change u.degree+s.degree=v.degree+t.degree
    rw [a.1,b.1]
  · intro x
    change s.effect (u.effect (pull φ x)) = pull φ (t.effect (v.effect x))
    rw [a.2,b.2]



inductive Aligned : List (List (Word (Data J K))) → List (List (Word (Data J K))) → Prop
  | nil : Aligned [] []
  | cons {a b as bs} : Agrees φ (Word.sequence a) (Word.sequence b) →
      Aligned as bs → Aligned (a::as) (b::bs)

namespace Aligned
variable {φ} {xs ys us vs : List (List (Word (Data J K)))}

theorem join (a : Aligned φ xs ys) (b : Aligned φ us vs) :
    Aligned φ (xs++us) (ys++vs) := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e ih

theorem prepend (a : Aligned φ xs ys) {u v : Word (Data J K)} (ok : Agrees φ u v) :
    Aligned φ (xs.map (u::·)) (ys.map (v::·)) := by
  induction a with
  | nil => exact .nil
  | cons e _ ih => exact .cons (compose φ ok e) ih

theorem branches {A : Type} (es : List A) (f g : A → List (List (Word (Data J K))))
    (ok : ∀ e ∈ es, Aligned φ (f e) (g e)) :
    Aligned φ (es.flatMap f) (es.flatMap g) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (ok e List.mem_cons_self).join (ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)))

theorem worth (a : Aligned φ xs ys) (accept : Nat → Bool) (x : Data J K) :
    Cursor.sum (fun t => (Word.sequence t).effect (pull φ x))
        (xs.filter (fun t => accept (Word.sequence t).degree)) =
      pull φ (Cursor.sum (fun t => (Word.sequence t).effect x)
        (ys.filter (fun t => accept (Word.sequence t).degree))) := by
  induction a with
  | nil => rfl
  | @cons u v us vs e _ ih =>
    simp only [List.filter_cons,e.1]
    split
    · rw [Cursor.sum,Cursor.sum,e.2,ih]
      rfl
    · exact ih
end Aligned

variable (A B : Home I (Data J K))
    (same : ∀ t, A.choices t = B.choices t)
    (entry : ∀ i, Agrees φ (A.entry i).word (B.entry i).word)

include same entry in
theorem paths (s : Home.Position) : Aligned φ (A.uncut s) (B.uncut s) := by
  rw [A.uncut_eq,B.uncut_eq,←same]
  refine .cons ⟨rfl,fun _ => rfl⟩ (Aligned.branches _ _ _ ?_)
  intro e he
  exact (paths e.2).prepend (entry e.1)
termination_by A.height s
decreasing_by exact A.lower s e he

include same entry in
theorem accepted [DecidableEq I] {D : Type} [Ring D] (q : Plan)
    (L : Halving (Data J K)) (ρ : Rep D (q.Count → Data J K))
    (cut : Nat → Bool) (x : Data J K) :
    A.accepted q L ρ cut (pull φ x) = pull φ (B.accepted q L ρ cut x) := by
  unfold Home.accepted
  rw [A.readCut q L ρ cut, B.readCut q L ρ cut]
  exact (paths φ A B same entry (0,0)).worth (fun d => decide (d≤q.D) && cut d) x

#print axioms paths
#print axioms accepted
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock
set_option synthInstance.maxSize 512

variable {K J S : Type} [CommRing K] (φ : Nat → Nat) (N : Nat)
    (p r : Phases K)
    (part : ∀ i, i<N → ∀ x d, p.T i (fun j => x (φ j)) d = r.T i x (φ d))

include part in
theorem runAgreement (xs : List Nat) (bounded : ∀ i ∈ xs, i<N) (x : Nat → K) :
    p.run xs (fun d => x (φ d)) = fun d => r.run xs x (φ d) := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih =>
    rw [Phases.run,Phases.run,funext (part i (bounded i List.mem_cons_self) x)]
    exact ih (fun j hj => bounded j (List.mem_cons_of_mem _ hj)) _

variable {m : Nat} {F : Forest K (2^m) (8*m+8) 8}
    (hp : p.Stable) (hr : r.Stable) (R T : Defect J K)

include part in
theorem buildAgreement (s : Slot F J) (e : s.Edge)
    (bounds : ∀ t, s.hit t = true → ∀ x y i, some i ∈ F.trace s.i x y → i<N) :
    Agrees φ (s.build p hp R e).word (s.build r hr T e).word := by
  refine ⟨rfl,?_⟩
  intro x
  funext a
  let js := (F.trace s.i (F.pack.get e.val.2) (F.pack.get e.val.1)).filterMap id
  change p.run js (s.payload e.val.1 e.val.2 (pull φ x) a) =
    fun d => r.run js (s.payload e.val.1 e.val.2 x a) (φ d)
  unfold Slot.payload
  split
  · next h =>
    have bound (i : Nat) (hi : i ∈ js) : i<N := by
      obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hi
      change u=some i at he
      subst u
      exact bounds a (Bool.and_eq_true_iff.mp h).1 _ _ i hu
    exact runAgreement φ N p r part js bound (fun d => F.pack.entry F.a e.val.2 (F.pack.get e.val.1) * x (s.src a (F.pack.get e.val.2)) d)
  · rw [Slot.runZero,Slot.runZero]

variable (v : Instance K)



theorem slotBounds (u a : Nat)
    (t : Fin (2^v.bits) × S) (hit : ((v.cells.withBank S).slot u a).hit t = true)
    (x y : v.forest.X) (i : Nat)
    (request : some i ∈ v.forest.trace ((v.cells.withBank S).slot u a).i x y) :
    i < 2^(2*v.b+64*v.m) := by
  have limits : u < 2^(2*v.b) ∧ a < 2^(56*v.m) := by
    exact of_decide_eq_true ((Bool.and_eq_true_iff.mp hit).1)
  exact (Wiring.requested (b:=v.b) v.forest ⟨u,limits.1⟩ ⟨a,limits.2⟩ x y request).2.2

variable (P Q : Defect (Fin (2^v.bits) × S) K)
local notation "A" => Wiring.home (Wiring.withBank v.cells S) p hp P v.large v.b v.small
local notation "B" => Wiring.home (Wiring.withBank v.cells S) r hr Q v.large v.b v.small

theorem entryAgreement
    (act : ∀ i, i<2^(2*v.b+64*v.m) → ∀ x d,
      p.T i (fun j => x (φ j)) d = r.T i x (φ d))
    (key : (v.cells.withBank S).Ids) :
    Agrees φ ((A).entry key).word ((B).entry key).word := by
  rcases key with u | ⟨⟨u,a⟩,e⟩
  · refine ⟨rfl,?_⟩
    intro x
    funext t d
    simp only [Wiring.home,Action.upper,Word.openUpper,Wiring.opening,pull]
    split <;> rfl
  · exact buildAgreement φ _ p r act hp hr P Q _ e (slotBounds v u a)

#print axioms slotBounds
#print axioms entryAgreement
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock Graph Graph.Signed PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f g : Family v S)
    (q : Plan) (low : Nat → Bool) (n : Nat) (t : Path) (φ : Nat → Nat)
    (act : ∀ i, i<2^(2*v.b+64*v.m) → ∀ x d,
      (f.ops t).T i (fun j => x (φ j)) d = (g.ops t).T i x (φ d))

local notation "A" => Instance.enriched (Family.atHome f t) (Family.bank (v:=v) f t)
local notation "B" => Instance.enriched (Family.atHome g t) (Family.bank (v:=v) g t)
attribute [local instance] decB
include act in
theorem viaAgreement (x : EntryClock.Data (Fin (2^v.bits) × S) K) :
    (f.atHome t).via q low n (f.bank t) (pull φ x) =
    pull φ ((g.atHome t).via q low n (g.bank t) x) := by
  have same : ∀ s, (A).choices s=(B).choices s := fun _ => rfl
  exact accepted φ (A) (B) same (entryAgreement φ (f.ops t) (g.ops t)
    (f.stable t) (g.stable t) v (f.bank t) (g.bank t) act)
    q (v.auxHalf S) (v.auxOp q S) (fun d => decide (v.barrier low n ≤ d)) x

include act in
theorem unitPull (x : Space S → K) (i : Space S) :
    (f.unit q low n t).app
      (fun y => x ((y.1.1,y.1.2.1,y.1.2.2.1,φ y.1.2.2.2),y.2)) i =
    (g.unit q low n t).app x ((i.1.1,i.1.2.1,i.1.2.2.1,φ i.1.2.2.2),i.2) := by
  let u := Graph.Signed.index i.1
  by_cases h : u.2.1 (Raw.number t) = true
  · have e := viaAgreement f g q low n t φ act (v.inlet t x u)
    simp only [Family.unit,Instance.directed,show Graph.Signed.index i.1=u from rfl]
    change (if u.2.1 (Raw.number t) then _ else _) =
      (if u.2.1 (Raw.number t) then _ else _)
    rw [ite_eq_left h,ite_eq_left h]
    exact congrFun (congrFun e (v.project t u,i.2)) i.1.2.2.2
  · simp only [Family.unit,Instance.directed]
    change (if u.2.1 (Raw.number t) then _ else _) =
      (if u.2.1 (Raw.number t) then _ else _)
    rw [ite_eq_right h,ite_eq_right h]

#print axioms viaAgreement
#print axioms unitPull
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed PhaseClock
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
    (n h : Nat) {w g : Nat} (fit : w≤g) (ell : Nat)



theorem localPages (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g) :
    LocalPages v q low n (v.bandNet low fit ell) w g h := by
  intro path j _ dep _ t ht b x i
  let φ := fun d => b ^^^ Port.Translate.slide g (displacement v w path j) d
  exact unitPull (v.bandNet low fit ell) (localFamily (v.bandNet low fit ell) path)
    q low n t φ (fun u hu y d => phaseAt g v h low fit ell path dep room t ht u hu y b d) x i

#print axioms localPages
end EntryClock.Instance.Copies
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


theorem generatedPages (hg : 0<h) (hel : 0<ell) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (v.labelView q low h n p (Zero0) origin g0) prog
        (pageProduct ((F0).list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*(Calls)) := by
  apply v.generatedAcross q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z
    s hc origin zero inv en J rate hg hel
  intro k bound _
  have enough := (Meter.homeWidth v.large lo eq (Nat.le_trans bound level) hw hg0).2
  exact Copies.localPages v q low n k (Fit0) ell enough
#print axioms generatedPages
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring PhaseClock KeySpace PaperCompact
open OccupiedCube.Substitute OccupiedCube.Triangle
variable {K : Type} [CommRing K] (v : Instance K) (inv : Division K)
attribute [local instance] Lean.Grind.Ring.intCast

private def order := (2^35 * factorial 35).toNat
private theorem orderCast : (2^35 * factorial 35) = OfNat.ofNat (α:=Int) (order-1+1) := by
  decide


def cubeConstants : Scalars K where
  c := v.half
  u := inv.inv (order-1)
  v := inv.inv 127
  hc := v.hh
  hu := by
    rw [orderCast,Ring.intCast_ofNat,ofNat_eq_natCast (α:=K),mul_comm]
    exact inv.ok (order-1)
  hv := by
    rw [ofNat_eq_natCast (α:=K),mul_comm]
    exact inv.ok 127

theorem labelsPositive (q : Plan) : 0<Shared.count q := by
  have := q.pos
  have := q.size
  unfold Shared.count Shared.ticks
  omega

theorem smallerWidth {u m b h g w : Nat} (l : 10≤m) (lo : 2^(8*m)≤b)
    (eq : b=Rate.lg u) (level : h≤Meter.height u m b) (hw : w = Meter.r b 10000)
    (hg : g=Meter.g u) (pos : 0<h) : w < g := by
  have a := (Meter.homeWidth l lo eq level hw hg).2
  have b0 : 2≤2^h := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) pos
  have b1 : 2 ≤ 2^h*2^(2*b+64*m) := Nat.le_trans b0
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have p : 0<w := hw.symm ▸ Nat.two_pow_pos _
  exact Nat.lt_of_lt_of_le (by omega : w<w*2) (Nat.le_trans (Nat.mul_le_mul_left w b1) a)

theorem rowUse {u m b h g w : Nat} (l : 10≤m) (lo : 2^(8*m)≤b)
    (eq : b=Rate.lg u) (level : h≤Meter.height u m b) (hw : w = Meter.r b 10000)
    (hg : g=Meter.g u) (pos : 0<h) {X : Type} (a : Graph.Signed.Codec X) :
    Twin.Use g w (Twin.outer a w).size :=
  ⟨(Twin.outer a w).pos, smallerWidth l lo eq level hw hg pos, ⟨b*10000,hw⟩⟩

#print axioms cubeConstants
#print axioms rowUse
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph.Signed Graph.Signed.Stationary PaperCompact.Cross PhaseClock Shared KeySpace



theorem traversal (path : Path) (j : Nat) :
    (leaves path j).map Raw.number = List.range' (Raw.number path*2^j) (2^j) := by
  induction j generalizing path with
  | zero => simp [leaves]
  | succ j ih =>
    rw [leaves,List.map_append,ih,ih]
    simp only [Raw.number,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc 2]
    rw [List.range'_append_1, Nat.pow_succ, ←Nat.mul_assoc (Raw.number path), Nat.mul_comm (Raw.number path * 2^j),
      Nat.mul_two (2^j)]


def labels (q : Plan) := 2^Rate.lg (Shared.count q)
theorem labelBounds (q : Plan) : Shared.count q ≤ labels q ∧ labels q ≤ 2*Shared.count q := by
  refine ⟨(Rate.above _ _).mp (Nat.le_refl _),?_⟩
  unfold labels
  cases h : Rate.lg (Shared.count q) with
  | zero => have := labelsPositive q;omega
  | succ k =>
    have u : 2^k < Shared.count q := Rate.lower _ (k+1) h.symm (Nat.succ_pos _)
    rw [Nat.pow_succ]
    omega

variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
    (n h w : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)


def rankBits :=
  Rate.lg (Shared.count q) + ((256*q.b)*q.B + ((2*w*17)*Shared.ticks q +
    (pool q*2^h + (2^h+4*Raw.width v.bits*2^h))))

theorem sizeExact :
    labels q*((shortChart q).size*((All).size*(AL).size)) = 2^rankBits v q h w := by
  rw [shortSize,Codec.bank_size,Codec.all_size]
  have dz : (Twin.digits w 17).size = (2^(2*w))^17 := by
    rw [Twin.digits,Codec.bank_size];rfl
  rw [dz]
  change 2^Rate.lg (Shared.count q)*((2^(256*q.b))^q.B*_) = _
  simp only [rankBits,Nat.pow_add,Nat.pow_mul]

theorem areaExact :
    v.area q low h n (usedRadius h n (0-(labels q-1))) w (labels q) = 2^rankBits v q h w := by
  rw [←v.poolRootSize, v.poolMaskSize,List.filter_eq_self.mpr (by intro i _; rfl),
    v.poolChartSize]
  exact sizeExact v q h w

#print axioms traversal
#print axioms labelBounds
#print axioms areaExact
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
    (inv : Division K) (J : Nat) (rate : Nat → Nat)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R" => Meter.window (Meter.homes u v.m v.b) (Series.density n)

include zero inv in
set_option maxHeartbeats 650000 in


theorem atHeight (en : v.Encoded low) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan (W) mem)
    Complete v q low n p origin v.half J rate (F) (R) (G) (H) := by
  intro mem p
  have pos : 0<(H) := by
    have h := (Meter.geometry v.large lo eq).2.2.2.2.1
    unfold Meter.field at h
    omega
  exact v.generatedPages q low (H) n u hp lo eq (Nat.le_refl _) index actual (labels q)
    (labelBounds q).1 (labelBounds q).2 rfl rfl
    (fun k _ _ => rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^k) (pool q)))
    (fun k _ _ => Twin.Source.plain (Static.chart (2^k) (pool q)) (W))
    (cubeConstants v inv) rfl origin zero inv en J rate pos (Nat.two_pow_pos _)

#print axioms atHeight
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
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
local notation "B" => 2^rankBits v q (H) (W)



def Window (mem : q ∈ Forest.plans v.m v.b low v.large hp) :=
  let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan (W) mem)
  let view := v.labelView q low (H) n p (usedRadius (H) n (0-(labels q-1))) origin (G)
  let op := pageProduct ((F).list q low (H) n)
  ∃ prog : Port.Box K (2*(G)) (B) (G),
    (∀ x src, view.rep src x → view.rep (prog.eval v.half src) (fun l => op.app (x l))) ∧
    prog.fee ≤ 192*(R)*((B)*(2^v.b)^4660) ∧
    prog.cost 1 (Meter.cost 10000) ≤ 192*(R)*Meter.one (B) q.D 304 (Meter.cost 10000 (W))

include inv zero in
set_option maxHeartbeats 720000 in
theorem windowBox (en : v.Encoded low) :
    Window v q low n u hp lo eq origin (by rw [actual]; exact List.getElem_mem index) := by
  obtain ⟨prog,act,fee,cost⟩ := atHeight v q low n u hp lo eq index actual inv 1
    (Meter.cost 10000) origin zero en
  have eq0 := areaExact v q low n (H) (W)
  let prog0 := Sheet.resize prog eq0
  refine ⟨prog0,?_,?_⟩
  · intro x src h
    unfold prog0
    rw [Sheet.resized]
    exact act x src h
  · have size := sizeExact v q (H) (W)
    have charges := Sheet.sameFee prog eq0 1 (Meter.cost 10000)
    have qb : q.b=v.b := by
      rw [actual]
      exact (Meter.planLengths v.m v.b low v.large hp n index (labels (Forest.plans v.m v.b low v.large hp)[n])
        (labelBounds _).2).1
    have e := Meter.bandBounds q («H»:=1) (J:=1) («R»:=(R)) («B»:=(B)) (a:=1) (slots:=304)
      (Nat.le_of_eq qb) (Nat.le_refl q.D) (Nat.le_refl _) (Nat.le_refl (Meter.cost 10000 (W)))
      (Nat.le_of_eq (congrArg (1*·) size))
      (Nat.le_of_eq ((Nat.one_mul _).trans size)) ⟨fee,cost⟩
    simp only [Nat.one_mul] at e
    exact ⟨Nat.le_trans (Nat.le_of_eq charges.1) e.1,Nat.le_trans (Nat.le_of_eq charges.2) e.2⟩

#print axioms windowBox
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff Graph.Signed
set_option synthInstance.maxSize 512

def heightIndex (u : Nat) := (Rate.lg u).log2/8

theorem dimensions (u : Nat) (large : 2^80 ≤ Rate.lg u) :
    0<Rate.lg u ∧ 10≤heightIndex u ∧ 2^(8*heightIndex u) ≤ Rate.lg u ∧
      Rate.lg u < 2^(8*heightIndex u+8) := by
  have pos : 0<Rate.lg u := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have h := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr large
  unfold heightIndex
  exact ⟨pos,by omega, (Nat.le_log2 (Nat.ne_of_gt pos)).mp (by omega),
    (Nat.log2_lt (Nat.ne_of_gt pos)).mp (by omega)⟩

variable {K : Type} [CommRing K] (inv : Division K)

theorem halfLaw : inv.inv 1 + inv.inv 1 = 1 := by
  have e := inv.ok 1
  rw [scale_succ,scale_succ 0,zeroScale,Lean.Grind.AddCommMonoid.zero_add] at e
  exact e

variable (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "Small" => And.right (And.right (And.right (D)))
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (Meter.height u (M) (B))))

def plans := Forest.plans (M) (B) low (Base) (Pos)
def actualInstance := template (halfLaw inv) low (G) (W) (B) (Room) (Base) (Small)

theorem actualEncoded : (actualInstance inv u large low).Encoded low :=
  dftEncoded (halfLaw inv) low (G) (W) 0 (B) (Room) (Base) (Small)
    ⟨fun _ _ => id,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

abbrev HomeBank (u : Nat) (low : Nat → Bool) (q : Plan) :=
  Fin (labels q) × Aux (Meter.r (Rate.lg u) 10000)
    (Wiring.horizon (heightIndex u) (Rate.lg u) low) (Wiring.extra (heightIndex u) (Rate.lg u) low)

def anchor {S : Type} (y : S) : Space S :=
  ((fun _ _ => false,fun _ => false,fun _ => 0,0),y)

set_option maxHeartbeats 720000 in


theorem actualWindow (n : Fin (plans u large low).length)
    (start : Nat → HomeBank u low ((plans u large low)[n.val])) :
    let q := (plans u large low)[n.val]
    let v := actualInstance inv u large low
    Window v q low n.val u (Pos) (Fit) rfl (fun l => anchor (start l)) (List.getElem_mem n.isLt) := by
  intro q v
  exact windowBox v q low n.val u (Pos) (Fit) rfl n.isLt rfl inv (fun l => anchor (start l))
    (fun _ _ => Nat.two_pow_pos _) (actualEncoded inv u large low)

#print axioms actualWindow
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock Shared
variable {K : Type} [CommRing K] (v : Instance K)

theorem gridExponent (m b : Nat) : Meter.size m b = 2^(2*b+64*m) := by
  unfold Meter.size
  rw [←Nat.pow_add,←Nat.pow_mul,show (b+32*m)*2=2*b+64*m by omega]

theorem privateBits :
    1+4*Raw.width v.bits ≤ 6*Meter.size v.m v.b := by
  have u := Wiring.tapeBound v.forest v.b (by have := v.large; omega)
  rw [Wiring.tapeWidth] at u
  have c : 0<2^(2*v.b+64*v.m) := Nat.two_pow_pos _
  rw [gridExponent]
  unfold Raw.width bits U G
  rw [Wiring.width]
  omega

theorem reserved {b m : Nat} (lo : 64*m ≤ b) (hb : 20≤b) (q : Plan)
    (qb : q.b=b) (size : Shared.count q ≤ 2048*Meter.size m b) :
    8*pool q ≤ Meter.r b 10000 := by
  have c : 0<Meter.size m b := by rw [gridExponent];exact Nat.two_pow_pos _
  have a : Shared.count q + 1 ≤ 2^12 * Meter.size m b := by omega
  unfold pool Shared.P
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)) ?_
  rw [gridExponent,qb,show 8 = 2^3 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fitParts {k Z w G b A B D E F : Nat}
    (pos : 0<Z) (rows : 2^20≤k) (wide : 2^20*b ≤ w) (w64 : 64≤w)
    (labels : A≤2048*Z) (short : B≤2048*Z) (keys : D≤512*Z)
    (markers : 8*E ≤ w) (raw : F ≤ 6*Z) (geom : k*Z*w=G) :
    A + (256*b*B + (2*w*17*D + (E*k + (k+(F-1)*k)))) ≤ G := by
  have l := Nat.le_trans labels (Nat.mul_le_mul_left 2048 (Nat.le_mul_of_pos_right Z (by omega : 0<w)))
  have a := Nat.mul_le_mul_left (256*b) short
  have s : 256*b*(2048*Z) ≤ Z*w := by
    rw [Nat.mul_comm 2048,←Nat.mul_assoc,Nat.mul_comm _ Z,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have b0 := Nat.mul_le_mul_left (2*w*17) keys
  have g0 : 2*w*17*(512*Z)=17408*(Z*w) := by
    rw [show 17408=2*17*512 by decide];ac_rfl
  rw [g0] at b0
  have g1 := Nat.mul_le_mul_right (Z*w) rows
  rw [←Nat.mul_assoc k,geom] at g1
  have c0 := Nat.mul_le_mul_right k markers
  rw [Nat.mul_assoc] at c0
  have c1 : w*k ≤ G := by
    rw [←geom,Nat.mul_comm w k]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right k pos)
  have d0 := Nat.mul_le_mul_right k raw
  rw [Nat.mul_assoc,Nat.mul_comm Z k] at d0
  have d1 := Nat.mul_le_mul_left (k*Z) w64
  rw [geom] at d1
  have d2 := Nat.le_mul_of_pos_right k pos
  have d3 := Nat.mul_le_mul_right k (Nat.sub_le F 1)
  omega

theorem rankRoom {u : Nat} (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u)
    (q : Plan) (qb : q.b=v.b) (clock : q.D≤2*Meter.size v.m v.b) :
    rankBits v q (Meter.height u v.m v.b) (Meter.r v.b 10000) ≤ Meter.g u := by
  obtain ⟨fit,_,_,_,high,geom⟩ := Meter.geometry v.large lo eq
  have big := v.large
  have hb : 20≤v.b := by omega
  have h : 20≤Meter.height u v.m v.b := by unfold Meter.field at high; omega
  have z : 0<Meter.size v.m v.b := by rw [gridExponent];exact Nat.two_pow_pos _
  have w : 2^20*v.b ≤ Meter.r v.b 10000 := by
    have step := Nat.mul_le_mul_left (2^20) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=v.b)))
    rw [←Nat.pow_add] at step
    exact Nat.le_trans step (Nat.pow_le_pow_right (by decide) (by omega))
  have count : Shared.count q ≤ 2048 * Meter.size v.m v.b := by
    have := Nat.div_le_self (256*q.D-1) (64*q.b)
    unfold Shared.count Shared.ticks Plan.B; omega
  have len : Rate.lg (Shared.count q) ≤ Shared.count q :=
    (Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  unfold rankBits
  rw [qb]
  have raw := privateBits v
  have parts := fitParts z (Nat.pow_le_pow_right (n:=2) (by decide) h) w (by omega)
    (Nat.le_trans len count)
    (Nat.le_trans (Nat.le_add_left q.B (Shared.ticks q)) count)
    (by unfold Shared.ticks; omega : Shared.ticks q ≤ 512*Meter.size v.m v.b)
    (reserved fit hb q qb count) raw geom
  rw [Nat.add_sub_cancel_left] at parts
  exact parts
#print axioms rankRoom
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]
def slice (m i : Nat) (src : Port.Bank K) : Port.Bank K :=
  fun l d j => src l d (i*m+j)

theorem multiply {g bits m b R D w : Nat} (c : K) (op : Op K X)
    (view : Ribbon.View K X m) (stable : Ribbon.stable view)
    (size : m = 2^bits) (room : bits≤g)
    (prog : Port.Box K (2*g) (2^bits) g)
    (act : ∀ x src, view.rep src x → view.rep (prog.eval c src) (fun l => op.app (x l)))
    (fee : prog.fee ≤ 192*R*(2^bits*(2^b)^4660))
    (cost : prog.cost 1 (Meter.cost 10000) ≤ 192*R*Meter.one (2^bits) D 304 (Meter.cost 10000 w)) :
    ∃ full : Port.Box K (2*g) (2^g) g,
      (∀ i, i<2^(g-bits) → ∀ x src, view.rep (slice (2^bits) i src) x →
        view.rep (slice (2^bits) i (full.eval c src)) (fun l => op.app (x l))) ∧
      full.fee ≤ 192*R*(2^g*(2^b)^4660) ∧
      full.cost 1 (Meter.cost 10000) ≤ 192*R*Meter.one (2^g) D 304 (Meter.cost 10000 w) := by
  subst m
  have h : 2^(g-bits)*2^bits = 2^g := by rw [←Nat.pow_add,Nat.sub_add_cancel room]
  have pos := Nat.two_pow_pos (g-bits)
  have same := Sheet.sameFee (prog.across pos) h 1 (Meter.cost 10000)
  have bill := prog.acrossFee pos 1 (Meter.cost 10000)
  refine ⟨Sheet.resize (prog.across pos) h,?_,?_,?_⟩
  · intro i hi x src good
    rw [Sheet.resized]
    exact stable (act x _ good) (fun l d j hj =>
      (prog.acrossEval pos c (slice _ i src) src i hi (fun _ _ _ _ => rfl) l d j hj).symm)
  · rw [same.1,bill.1]
    refine Nat.le_trans (Nat.mul_le_mul_left _ fee) (Nat.le_of_eq ?_)
    rw [Nat.mul_left_comm _ (192*R),←Nat.mul_assoc (2^(g-bits)),h]
  · rw [same.2,bill.2]
    refine Nat.le_trans (Nat.mul_le_mul_left _ cost) (Nat.le_of_eq ?_)
    rw [Nat.mul_left_comm _ (192*R)]
    apply congrArg (fun z => 192*R*z)
    unfold Meter.one
    rw [←Nat.mul_assoc (2^(g-bits)),←Nat.mul_assoc (2^(g-bits)),←Nat.mul_assoc (2^(g-bits)),h]

variable (v : Instance K) (q : Plan) (low : Nat → Bool) (n u : Nat)
    (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (mem : q ∈ Forest.plans v.m v.b low v.large hp)
local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R0" => Meter.window (Meter.homes u v.m v.b) (Series.density n)
local notation "Bits" => rankBits v q (H) (W)

def Padded :=
  let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan (W) mem)
  let view := v.labelView q low (H) n p (usedRadius (H) n (0-(labels q-1))) origin (G)
  let op := pageProduct ((F).list q low (H) n)
  (Bits) ≤ (G) ∧ ∃ full : Port.Box K (2*(G)) (2^(G)) (G),
    (∀ i, i<2^((G)-(Bits)) → ∀ x src, view.rep (slice (2^(Bits)) i src) x →
      view.rep (slice (2^(Bits)) i (full.eval v.half src)) (fun l => op.app (x l))) ∧
    full.fee ≤ 192*(R0)*(2^(G)*(2^v.b)^4660) ∧
    full.cost 1 (Meter.cost 10000) ≤ 192*(R0)*Meter.one (2^(G)) q.D 304 (Meter.cost 10000 (W))

theorem padded (qb : q.b = v.b) (clock : q.D ≤ 2*Meter.size v.m v.b)
    (actual : Window v q low n u hp lo eq origin mem) :
    Padded v q low n u hp lo eq origin mem := by
  obtain ⟨prog,act,fee,cost⟩ := actual
  have space := rankRoom v lo eq q qb clock
  refine ⟨space,?_⟩
  exact multiply (b:=v.b) (D:=q.D) (w:=(W)) (g:=(G)) (R:=(R0)) (bits:=(Bits)) v.half
    (pageProduct ((F).list q low (H) n)) _ (v.labelStable q low (H) n _ _ origin)
    (areaExact v q low n (H) (W)) space prog act fee cost

#print axioms multiply
#print axioms padded
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact
variable {K : Type} [CommRing K] (inv : Division K)
    (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))




theorem paddedWindow (n : Fin (plans u large low).length)
    (start : Nat → HomeBank u low ((plans u large low)[n.val])) :
    let q := (plans u large low)[n.val]
    let v := actualInstance inv u large low
    Padded v q low n.val u (Pos) (Fit) rfl (fun l => anchor (start l)) (List.getElem_mem n.isLt) := by
  intro q v
  have len := Meter.planLengths (M) (B) low (Base) (Pos) n.val n.isLt (labels q) (labelBounds q).2
  exact padded v q low n.val u (Pos) (Fit) rfl _ _ len.1 len.2.1
    (actualWindow inv u large low n start)

#print axioms paddedWindow
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace KeySpace.Contact PaperCompact.Cross
set_option synthInstance.maxSize 512
theorem freeRoute (a : Codec Control) (c : Control) :
    Route.size a (fun _ => true) = a.size ∧
    Route.rank a (fun _ => true) c = (a.rank c).val := by
  unfold Route.size Route.rank indices
  rw [List.filter_eq_self.mpr (by intro i _; rfl),List.length_finRange]
  refine ⟨rfl,?_⟩
  have hi := List.idxOf_lt_length_iff.mpr (List.mem_finRange (a.rank c))
  have e := congrArg Fin.val (List.getElem_idxOf hi)
  rw [List.getElem_finRange] at e
  exact e
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
  (h n w : Nat)
def fixedChart := Codec.pair (Codec.word (2^h)) (Codec.regs (2^h) (Raw.width v.bits))
local notation "A" => fixedChart v h
local notation "B" => Codec.marks (2^h) (pool q)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "R" => usedRadius h n (0-(labels q-1))
local notation "P" => 2^rankBits v q h w
def highCount := labels q*((shortChart q).size*((All).size*(B).size))
theorem activeSize : (P) = highCount q h w * (A).size := by
  rw [← sizeExact v q h w]
  simp only [highCount,Codec.all,Codec.pair,Nat.mul_assoc]
  rfl
def highRank (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) (mark : Nat → Bits.Word) :=
  Ribbon.numbered q ((All).size*(B).size) j r (((All).rank u).val*(B).size+((B).rank mark).val)
theorem splitOuter (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) (c : Control) :
    v.outerNumber q low h n (R) j r u c =
    highRank q h w j r u c.1 * (A).size + ((A).rank c.2).val := by
  have he : v.retained low h n 0 = (fun _ => true) :=
    funext fun _ => decide_eq_true (Nat.zero_le _)
  unfold outerNumber
  rw [nameZero,he,(freeRoute (AL) c).1,(freeRoute (AL) c).2]
  change Ribbon.numbered q ((All).size*((B).size*(A).size)) j r
    (((All).rank u).val*((B).size*(A).size)+(((B).rank c.1).val*(A).size+((A).rank c.2).val)) = _
  simp only [highRank,Ribbon.numbered,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem commonAddress (i : Nat) (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) (c : Control) :
    i*(P) + v.outerNumber q low h n (R) j r u c =
    (i*highCount q h w + highRank q h w j r u c.1) * (A).size + ((A).rank c.2).val := by
  rw [activeSize,splitOuter,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem commonDigits (i : Nat) (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) (c : Control) :
    let k := i*(P) + v.outerNumber q low h n (R) j r u c
    k / (A).size = i*highCount q h w + highRank q h w j r u c.1 ∧
    k % (A).size = ((A).rank c.2).val := by
  intro k
  unfold k
  rw [commonAddress]
  exact Ribbon.splitIndex _ _ ((A).rank c.2).isLt

#print axioms freeRoute
#print axioms activeSize
#print axioms commonAddress
#print axioms commonDigits
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
set_option synthInstance.maxSize 512

def baseAux (w n pad : Nat) : Aux w n pad :=
  (fun _ => (0,fun _ => ⟨0,Nat.two_pow_pos _⟩),fun _ _ => ⟨0,Nat.two_pow_pos _⟩, fun _ => 0)

def baseHome (u : Nat) (low : Nat → Bool) (q : Plan) : HomeBank u low q :=
  (⟨0,Nat.two_pow_pos _⟩,baseAux _ _ _)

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
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Net" => network (V) (G) (W) 0 0 (Room)
local notation "Homes" => leaves [] (H)

theorem fixedOutput (x : Space (Aux (W) 0 0) → K) (y : Control) (d : Nat) :
    ((Net).applyAll low (Homes) (plans u large low) 0).app x (bundle y d,baseAux (W) 0 0) =
      (pageProduct ((Homes).map (Net).ideal)).app ((V).sliceAt y x)
        ((V).extract y,baseAux (W) 0 0,d) :=
  (Net).output low (Pos) (Forest.ceiling (halfLaw inv) low (M)) (H) x
    (bundle y d,baseAux (W) 0 0)



def homeStep (v : Instance K) {g w : Nat} (fit : w ≤ g) (k : Nat)
    (x : EntryClock.Data v.Strip K) : EntryClock.Data v.Strip K := fun z d =>
  x z d + if (z k).1 then
    Wiring.idealCell v.forest v.U v.G
      (Phases.paired v.half v.hh g w fit (fun i => w*(k*2^(2*v.b+64*v.m)+i)))
      (fun a => x (Wiring.Column.lower z k a)) (z k).2 d
    else 0

theorem homeProduct (v : Instance K) {g w n pad : Nat} (fit : w ≤ g)
    (ps : List Path) (x : v.Plane (Aux w n pad) → K) (s : Aux w n pad) :
    (fun z d => (pageProduct (ps.map (v.network g w n pad fit).ideal)).app x (z,s,d)) =
      (ps.map Raw.number).foldr (homeStep v fit) (fun z d => x (z,s,d)) := by
  induction ps with
  | nil =>
    funext z d
    exact Op.one_apply _ _
  | cons p ps ih =>
    simp only [List.map_cons,List.foldr_cons,pageProduct,Op.mul_apply,Op.add_apply,Op.one_apply]
    rw [← ih]
    rfl



theorem fixedFold (x : Space (Aux (W) 0 0) → K) (y : Control) (d : Nat) :
    ((Net).applyAll low (Homes) (plans u large low) 0).app x (bundle y d,baseAux (W) 0 0) =
      ((List.range' 0 (2^(H))).foldr (homeStep (V) (Room))
        (fun z i => x (bundle ((V).embed y z) i,baseAux (W) 0 0))) ((V).extract y) d := by
  rw [fixedOutput]
  have e := homeProduct (V) (Room) (Homes) ((V).sliceAt y x) (baseAux (W) 0 0)
  rw [traversal,show Raw.number [] = 0 from rfl,Nat.zero_mul] at e
  exact congrFun (congrFun e ((V).extract y)) d

#print axioms baseAux
#print axioms baseHome
#print axioms fixedOutput
#print axioms homeProduct
#print axioms fixedFold
end EntryClock.Instance.Copies
end


section
namespace Merge.Block
open Lean.Grind Lean.Grind.Semiring Graph
variable {A : Type} [Ring A]

theorem reversePair (C G : A) (cc : C*C=1) (law : G*C*(G*C)=1) :
    G*(C*G*C)=1 ∧ (C*G*C)*G=1 := by
  constructor
  · simpa only [mul_assoc] using law
  · calc
      _ = C*(G*C*(G*C))*C := by simp only [mul_assoc,cc,mul_one]
      _ = 1 := by rw [law,mul_one,cc]

theorem conjugateLower (C T : A) (cc : C*C=1) :
    both C * lower T * both C = lower (C*T*C) := by
  simp only [both,lower,mul,zero_mul,mul_zero,mul_one,cc,add_zero,
    AddCommMonoid.zero_add]

theorem stripEnds (C T : A) (cc : C*C=1) : W C * center C T * W C = both T := by
  simp only [W,center,both,mul,zero_mul,mul_zero,one_mul,mul_one,add_zero,
    AddCommMonoid.zero_add,mul_assoc,cc]
  rw [← mul_assoc,cc,one_mul]

def direction (C : A) := J * X * both C
def directionInv (C : A) := both C * X * J

theorem direction_eq (C G : A) (cc : C*C=1) :
    direction C * lower G * directionInv C = upper (-(C*G*C)) := by
  calc
    _ = J * X * (both C * lower G * both C) * X * J := by
      simp only [direction,directionInv,mul_assoc]
    _ = _ := by
      rw [conjugateLower C G cc]
      simp only [lower,J,X,upper,mul,zero_mul,mul_zero,one_mul,mul_one,add_zero,
        AddCommMonoid.zero_add,Ring.mul_neg]
      congr 1 <;> grind

theorem middleLower (G H : A) (lh : G*H=1) (rh : H*G=1) :
    X * lower G * upper (-H) * lower G * J = mat G 0 0 H := by
  simp only [X,lower,upper,J,mul,zero_mul,mul_zero,one_mul,mul_one,add_zero,
    AddCommMonoid.zero_add,Ring.neg_mul,Ring.mul_neg,lh,rh]
  congr 1 <;> grind



theorem executeLower (G C : A) (cc : C*C=1) (law : G*C*(G*C)=1) :
    W C * X * lower G * direction C * lower G * directionInv C *
      lower G * J * W C = both G := by
  have h := reversePair C G cc law
  have z : X * lower G * (direction C * lower G * directionInv C) * lower G * J =
      center C G := by
    rw [direction_eq _ _ cc,middleLower _ _ h.1 h.2];rfl
  rw [← stripEnds C G cc, ← z]
  simp only [mul_assoc]

def guardDir (C : A) := J * U * W (-(1+1)) * both C
def guardInv (C h : A) := both C * W (-h) * D h * J

theorem guardWeight (M h : A) (hh : h+h=1) :
    W (-(1+1)) * lower M * W (-h) = lower (-(M+M)) := by
  have a : (1+1)*h=1 := by rw [right_distrib,one_mul,hh]
  simp only [W,lower,mul,zero_mul,mul_zero,one_mul,mul_one,add_zero,
    AddCommMonoid.zero_add,Ring.neg_mul,Ring.mul_neg,a,right_distrib]
  congr 1 <;> grind

theorem guardBasis (M h : A) (hh : h+h=1) :
    J * U * lower (-(M+M)) * D h * J = mat (1-M) M (-M) (1+M) := by
  have a : M*h+M*h=M := by rw [← left_distrib,hh,mul_one]
  simp only [J,U,D,lower,mul,zero_mul,mul_zero,one_mul,mul_one,add_zero,
    AddCommMonoid.zero_add,Ring.neg_mul,Ring.mul_neg,right_distrib,a]
  congr 1 <;> grind

theorem guardDir_eq (C G h : A) (cc : C*C=1) (hh : h+h=1) :
    guardDir C * lower (G-1) * guardInv C h =
      mat (1-(C*G*C-1)) (C*G*C-1) (-(C*G*C-1)) (C*G*C) := by
  calc
    _ = J * U * (W (-(1+1)) * (both C * lower (G-1) * both C) * W (-h)) * D h * J :=
      by simp only [guardDir,guardInv,mul_assoc]
    _ = _ := by
      have a : C*(G-1)*C = C*G*C-1 := by
        simp only [Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.mul_neg,
          Ring.neg_mul,mul_one,cc]
      rw [conjugateLower C _ cc,a,guardWeight _ h hh,guardBasis _ h hh]
      congr 1 <;> grind

theorem middleGuard (G H : A) (lh : G*H=1) (rh : H*G=1) :
    X * lower (G-1) * X * mat (1-(H-1)) (H-1) (-(H-1)) H * J * lower (G-1) * J =
      mat G 0 0 H := by
  simp only [X,lower,J,mul,Ring.sub_eq_add_neg,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,AddCommMonoid.zero_add,Ring.neg_mul,Ring.mul_neg,left_distrib,
    right_distrib,lh,rh]
  congr 1 <;> grind


theorem executeGuard (G C h : A) (cc : C*C=1) (law : G*C*(G*C)=1) (hh : h+h=1) :
    W C * X * lower (G-1) * X * guardDir C * lower (G-1) * guardInv C h *
      J * lower (G-1) * J * W C = both G := by
  have e := reversePair C G cc law
  have z : X * lower (G-1) * X * (guardDir C * lower (G-1) * guardInv C h) *
      J * lower (G-1) * J = center C G := by
    rw [guardDir_eq _ _ _ cc hh,middleGuard _ _ e.1 e.2];rfl
  rw [← stripEnds C G cc, ← z]
  simp only [mul_assoc]

#print axioms executeLower
#print axioms executeGuard
end Merge.Block
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K} {h : Nat}

def pageCodec (v : Instance K) (h : Nat) :=
  (Codec.word (2^h)).pair (Codec.regs (2^h) (Raw.width v.bits))



theorem replaceValid (v : Instance K) (hp : 0<v.b) {p : Path}
    (lt : Raw.number p < 2^h) (y : Control) (ok : (pageCodec v h).ok y.2)
    (u : Fin (2^v.bits)) :
    (pageCodec v h).ok (v.replaceAt p y u).2 := by
  obtain ⟨pages,regs⟩ := ok
  refine ⟨?_,?_⟩
  · apply (Codec.word_ok ..).mpr
    intro i hi
    change (if i=Raw.number p then false else y.2.1 i) = false
    rw [ite_eq_right (by omega), (Codec.word_ok ..).mp pages i hi]
  · have hr := (Codec.bank_ok ..).mp regs
    apply (Codec.bank_ok ..).mpr
    constructor
    · intro i hi
      change (if i=Raw.number p then y.2.2 (Raw.number p)/2^v.bits*2^v.bits + u.val
              else y.2.2 i) < 2^(4*Raw.width v.bits)
      split
      · have b : y.2.2 (Raw.number p)<2^(4*Raw.width v.bits) := hr.1 _ lt
        rw [v.exactNibble hp] at b ⊢
        rw [Nat.div_eq_of_lt b,Nat.zero_mul,Nat.zero_add]
        exact u.isLt
      · exact hr.1 _ hi
    · intro i hi
      simp only [replaceAt,Graph.Signed.put,ite_eq_right (by omega : i ≠ Raw.number p)]
      exact hr.2 i hi

def sectionAgrees (v : Instance K) (h : Nat) (a b : Nat → Bits.Word) (s : S) (t : T)
    (x : Space S → K) (y : Space T → K) :=
  ∀ z, (pageCodec v h).ok z → ∀ d,
    x (bundle (a,z) d,s) = y (bundle (b,z) d,t)

variable (q : Plan) (low : Nat → Bool) (n : Nat) (f : Family v S) (f' : Family v T)
    {a b : Nat → Bits.Word} {s : S} {t : T} {x : Space S → K} {y : Space T → K}

def sameMenu :=
  ∀ (p : Path) (z : EntryClock.Data (Fin (2^v.bits)) K),
    (f.atHome p).evaluation q low n z = (f'.atHome p).evaluation q low n z

theorem unitLocal (hp : 0<v.b) (same : sameMenu q low n f f') {p : Path}
    (lt : Raw.number p < 2^h) (agree : sectionAgrees v h a b s t x y) :
    sectionAgrees v h a b s t ((f.unit q low n p).app x)
      ((f'.unit q low n p).app y) := by
  intro z ok d
  refine ((f.atHome p).localAt q low n (f.bank p) p x (a,z) s d).trans
    (Eq.trans ?_ ((f'.atHome p).localAt q low n (f'.bank p) p y (b,z) t d).symm)
  change (if z.1 (Raw.number p) then (f.atHome p).evaluation q low n
    (fun u i => x (bundle (v.replaceAt p (a,z) u) i,s)) (v.project p (a,z)) d else 0) =
    (if z.1 (Raw.number p) then (f'.atHome p).evaluation q low n
    (fun u i => y (bundle (v.replaceAt p (b,z) u) i,t)) (v.project p (a,z)) d else 0)
  have e : (fun u i => x (bundle (v.replaceAt p (a,z) u) i,s)) =
           (fun u i => y (bundle (v.replaceAt p (b,z) u) i,t)) := by
    funext u i
    exact agree _ (replaceValid v hp lt (a,z) ok u) i
  erw [e,same p]
  rfl



theorem pageLocal (hp : 0<v.b) (same : sameMenu q low n f f')
    (agree : sectionAgrees v h a b s t x y) :
    sectionAgrees v h a b s t ((pageProduct (f.list q low h n)).app x)
      ((pageProduct (f'.list q low h n)).app y) := by
  have lt (p : Path) (hp : p ∈ leaves [] h) : Raw.number p < 2^h := by
    simpa [Raw.number] using (leafInterval hp).2
  unfold Family.list
  generalize leaves [] h = ps at *
  induction ps with
  | nil =>
    intro z ok d
    simp only [List.map_nil,pageProduct,Op.one_apply]; exact agree z ok d
  | cons p ps ih =>
    have sub := ih (fun r hr => lt r (List.mem_cons_of_mem _ hr))
    have term := unitLocal q low n f f' hp same (lt p List.mem_cons_self) sub
    intro z ok d
    simp only [List.map_cons,pageProduct,Op.mul_apply,Op.add_apply,Op.one_apply]
    rw [sub z ok d,term z ok d]

theorem bandMenu (v : Instance K) (q : Plan) (low : Nat → Bool) (n : Nat)
    {g w : Nat} (fit : w ≤ g) (ell m pad : Nat) :
    sameMenu q low n (v.bandNet low fit ell) (v.network g w m pad fit) :=
  fun _ _ => rfl

#print axioms bandMenu
#print axioms replaceValid
#print axioms unitLocal
#print axioms pageLocal
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open PaperCompact.Cross PaperCompact AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (low : Nat → Bool) (h n rad : Nat)
local notation "N" => 256*q.D
local notation "A" => Aux w (N) (delay q)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)



theorem exactWidth (pos : 0 < v.b) : 4 * Raw.width v.bits = v.bits := by
  have d : 4 ∣ v.bits := by
    unfold bits U
    rw [Wiring.width]
    exact Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (show 2 ≤ 2*v.b by omega)) _
  unfold Raw.width
  omega

theorem recoverRegisters (pos : 0 < v.b) (c : Control) (hc : (AL).ok c) (base : Reg) :
    (fun i => (base i / 2^v.bits * 2^v.bits + (Packet.low v.bits (c.2.2 i)).val) % 2^v.bits) =
    c.2.2 := by
  have bound := (Codec.bank_ok ..).mp hc.2.2
  funext i
  have small : c.2.2 i < 2^v.bits := by
    by_cases hi : i < 2^h
    · rw [←exactWidth v pos]
      exact bound.1 i hi
    · rw [bound.2 i (Nat.le_of_not_lt hi)]
      exact Nat.two_pow_pos _
  rw [Port.mod_at _ (Packet.low v.bits (c.2.2 i)).isLt]
  exact Nat.mod_eq_of_lt small


theorem recoverShort (s : A) (r : Ranks q) (hr : (shortChart q).ok r) (u : AllKeys w) :
    shortRank q (nowTape q (layout (digitTape q (fromRank q r)) u (storedTail q s r))) = r := by
  have e : (fromRank q r).chosen = r := funext fun i =>
    ((isRank q _ r).mpr rfl i i.isLt).symm
  refine Eq.trans ?_ ((deckTape q _ ((shortPlain q r).mpr hr)).trans e)
  apply (tapeRank ..).mpr
  intro j hj
  by_cases ht : j < (N)
  · simp only [nowTape,dite_eq_left ht,layout,Active.restrict]
  · have pad : j-(N)<delay q := by unfold delay; unfold pitch at hj; omega
    simp only [nowTape,dite_eq_right ht,dite_eq_left pad,layout,storedTail,
      Nat.add_sub_of_le (Nat.le_of_not_lt ht)]



theorem recoverKeys (t : Shorts) (u : AllKeys w) (hu : (All).ok u)
    (s : Rest w (N) (delay q)) : currentKeys q (layout t u s) = u := by
  have valid := (Codec.bank_ok ..).mp hu
  funext i j
  by_cases hi : i<(N)
  · have tick := (Codec.bank_ok ..).mp (valid.1 i hi)
    by_cases hj : j<17
    · simp only [currentKeys,layout,Active.expand,dite_eq_left hi,dite_eq_left hj,Active.restrict]
    · simp only [currentKeys,layout,Active.expand,dite_eq_left hi,dite_eq_right hj]
      exact (tick.2 j (Nat.le_of_not_lt hj)).symm
  · simp only [currentKeys,layout,Active.expand,dite_eq_right hi]
    exact (congrFun (valid.2 i (Nat.le_of_not_lt hi)) j).symm


def unpackPoint (i : Space S) : Fin ell × Ranks q × AllKeys w × Control × Nat :=
  let y := p.read i.2
  (y.1, shortRank q (nowTape q y.2), currentKeys q y.2,
    (i.1.1,i.1.2.1,fun k => i.1.2.2.1 k % 2^v.bits), i.1.2.2.2)


theorem unpackSource (pos : 0 < v.b) (i : Space S) (j : Fin ell)
    (r : Ranks q) (hr : (shortChart q).ok r) (u : AllKeys w) (hu : (All).ok u)
    (c : Control) (hc : (AL).ok c) (d : Nat) :
    unpackPoint v q p (v.bandSource q p i j (LocalStep.cell c r u d)) = (j,r,u,c,d) := by
  simp only [unpackPoint,bandSource,p.update,worldWrite,sourceCell,LocalStep.cell,LocalStep.decode,
    recoverShort q _ r hr,recoverKeys q _ u hu,recoverRegisters v q h pos c hc]



def sectionRead (src : Port.Bank K) (l : Nat) (i : Space S) : K :=
  let z := unpackPoint v q p i
  src l z.2.2.2.2 (v.outerNumber q low h n rad z.1 z.2.1 z.2.2.1 z.2.2.2.1)

theorem sectionRep (pos : 0 < v.b) (g0 : Nat) (src : Port.Bank K) (origin : Nat → Space S) :
    v.ordinaryInput q (g0:=g0) low h n p rad src (sectionRead v q p low h n rad src) origin := by
  intro j r hr u hu c hc _ l row _
  simp only [sectionRead,unpackSource v q p h pos _ j r hr u hu c hc]

#print axioms exactWidth
#print axioms unpackSource
#print axioms sectionRep
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies.Serial
open Lean.Grind Graph Graph.Signed PhaseClock PaperCompact PaperCompact.Cross
open Port Port.Box
set_option synthInstance.maxSize 512
variable {K X I : Type} [CommRing K] {k m g : Nat}
    (c : K) (J : Nat) (rate : Nat → Nat)

omit [CommRing K] in

theorem invoices (xs : List (Box K k m g)) :
    (Port.Box.chain xs).fee = (xs.map Port.Box.fee).sum ∧
    (Port.Box.chain xs).cost J rate = (xs.map (fun b => b.cost J rate)).sum := by
  refine ⟨chain_fee xs,?_⟩
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [Port.Box.chain,serial_cost,ih,List.map_cons,List.sum_cons]



def Implements (k m g : Nat) (c : K) (J : Nat) (rate : Nat → Nat)
    (read : X → Bank K) (run : X → X) (scan calls : Nat) :=
  ∃ b : Box K k m g,
    (∀ x, Same k m (b.eval c (read x)) (read (run x))) ∧
    b.fee ≤ scan ∧ b.cost J rate ≤ calls

variable (read : X → Bank K) (act : I → X → X) (scan calls : I → Nat)
local notation "Does" => Implements k m g c J rate read


theorem schedule (xs : List I)
    (each : ∀ i ∈ xs, (Does) (act i) (scan i) (calls i)) :
    (Does) (fun x => xs.foldl (fun y i => act i y) x)
      (xs.map scan).sum (xs.map calls).sum := by
  induction xs with
  | nil => exact ⟨skip,fun _ _ _ _ _ _ => rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons i xs ih =>
    obtain ⟨a,ha,fa,ca⟩ := each i List.mem_cons_self
    obtain ⟨b,hb,fb,cb⟩ := ih (fun j hj => each j (List.mem_cons_of_mem i hj))
    refine ⟨a.serial b,fun x => serial_with a b c (ha x) (hb (act i x)),?_,?_⟩
    · rw [serial_fee,List.map_cons,List.sum_cons]
      exact Nat.add_le_add fa fb
    · rw [serial_cost,List.map_cons,List.sum_cons]
      exact Nat.add_le_add ca cb

section Pages
variable {Y : Type} (proj : (Nat → Y → K) → Bank K) (f : I → Op K Y)
local notation "Realizes" => Implements k m g c J rate proj


theorem pages (xs : List I)
    (each : ∀ i ∈ xs, (Realizes) (fun x l => ((1:Op K Y) + f i).app (x l)) (scan i) (calls i)) :
    (Realizes) (fun x l => (pageProduct (xs.map f)).app (x l))
      (xs.map scan).sum (xs.map calls).sum := by
  induction xs with
  | nil =>
    refine ⟨skip,?_,Nat.le_refl _,Nat.le_refl _⟩
    intro x
    have e : (fun l => (pageProduct (([] : List I).map f)).app (x l)) = x := by
      funext l t
      simp only [List.map_nil,pageProduct,Op.one_apply]
    dsimp only
    rw [e]
    exact fun _ _ _ _ _ => rfl
  | cons i xs ih =>
    obtain ⟨a,ha,fa,ca⟩ := each i List.mem_cons_self
    obtain ⟨b,hb,fb,cb⟩ := ih (fun j hj => each j (List.mem_cons_of_mem i hj))
    refine ⟨b.serial a,fun x => serial_with b a c (hb x) (ha _),?_,?_⟩
    · rw [serial_fee,List.map_cons,List.sum_cons,Nat.add_comm b.fee]
      exact Nat.add_le_add fa fb
    · rw [serial_cost,List.map_cons,List.sum_cons,Nat.add_comm (b.cost J rate)]
      exact Nat.add_le_add ca cb
end Pages

def indexed : List Plan → Nat → List (Nat × Plan)
  | [], _ => []
  | q::qs, j => (j,q) :: indexed qs (j+1)

section Plans
variable {S : Type} {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)
    (project : (Nat → Space S → K) → Bank K) (scans children : Nat × Plan → Nat)
local notation "Realizes" => Implements k m g c J rate project


theorem allPlans (qs : List Plan) (j : Nat)
    (each : ∀ t ∈ indexed qs j,
      (Realizes) (fun x l => (pageProduct (f.list t.2 low h t.1)).app (x l))
        (scans t) (children t)) :
    (Realizes) (fun x l => (f.applyAll low (Stationary.leaves [] h) qs j).app (x l))
      ((indexed qs j).map scans).sum ((indexed qs j).map children).sum := by
  induction qs generalizing j with
  | nil =>
    refine ⟨skip,?_,Nat.le_refl _,Nat.le_refl _⟩
    intro x
    have e : (fun l => (f.applyAll low (Stationary.leaves [] h) [] j).app (x l)) = x := by
      funext l t
      simp only [Family.applyAll,Op.one_apply]
    dsimp only
    rw [e]
    exact fun _ _ _ _ _ => rfl
  | cons q qs ih =>
    rw [indexed] at each ⊢
    obtain ⟨a,ha,fa,ca⟩ := each _ List.mem_cons_self
    obtain ⟨b,hb,fb,cb⟩ := ih (j+1) (fun i hi => each i (List.mem_cons_of_mem _ hi))
    refine ⟨a.serial b,fun x => serial_with a b c (ha x) (hb _),?_,?_⟩
    · rw [serial_fee,List.map_cons,List.sum_cons]
      exact Nat.add_le_add fa fb
    · rw [serial_cost,List.map_cons,List.sum_cons]
      exact Nat.add_le_add ca cb
end Plans

#print axioms invoices
#print axioms schedule
#print axioms pages
#print axioms allPlans
end EntryClock.Instance.Copies.Serial

namespace EntryClock.Instance.Copies.Serial
open Lean.Grind Graph Graph.Signed PhaseClock PaperCompact PaperCompact.Cross

theorem location (qs : List Plan) (j : Nat) (t : Nat × Plan) (mem : t ∈ indexed qs j) :
    ∃ i : Fin qs.length, t = (j+i.val,qs[i.val]) := by
  induction qs generalizing j with
  | nil => simp only [indexed,List.not_mem_nil] at mem
  | cons q qs ih =>
    rw [indexed,List.mem_cons] at mem
    rcases mem with rfl|tail
    · exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
    · obtain ⟨i,rfl⟩ := ih (j+1) tail
      refine ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,?_⟩
      simp only [List.getElem_cons_succ,show j+1+i.val=j+(i.val+1) by omega]

variable {K S : Type} [CommRing K] {k m g : Nat}
    (c : K) (J : Nat) (rate : Nat → Nat)
    {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)
    (project : (Nat → Space S → K) → Port.Bank K) (scans children : Nat × Plan → Nat)
local notation "Realizes" => Implements k m g c J rate project


theorem fromIndices (qs : List Plan)
    (each : ∀ i : Fin qs.length,
      (Realizes) (fun x l => (pageProduct (f.list qs[i.val] low h i.val)).app (x l))
        (scans (i.val,qs[i.val])) (children (i.val,qs[i.val]))) :
    (Realizes) (fun x l => (f.applyAll low (Stationary.leaves [] h) qs 0).app (x l))
      ((indexed qs 0).map scans).sum ((indexed qs 0).map children).sum := by
  refine allPlans c J rate f low h project scans children qs 0 ?_
  intro t ht
  obtain ⟨i,rfl⟩ := location qs 0 t ht
  rw [Nat.zero_add]
  exact each i

#print axioms fromIndices
end EntryClock.Instance.Copies.Serial
end


section
namespace Merge.Bit
open Lean.Grind Lean.Grind.Semiring Graph Block
variable {K I : Type} [Ring K] (G C : Op K I) (h : K)

def switch : Row K I := pair 0 1 1 0
def control := pair 1 0 0 C
def duplicate := pair G 0 0 G
def walsh : Row K I := pair 1 1 1 (-1)
def invWalsh : Row K I :=
  pair (Op.scalar h) (Op.scalar h) (Op.scalar h) (-Op.scalar h)
def direct := sign Prod.fst * switch * duplicate C
def directInv := duplicate C * switch * sign Prod.fst
def guardForward := sign Prod.fst * walsh * control (-(1+1)) * duplicate C
def guardBack := duplicate C * control (-(Op.scalar h)) * invWalsh h * sign Prod.fst

theorem switchActs : Acts X (switch : Row K I) := block _ _ _ _
theorem controlActs : Acts (W C) (control C) := block _ _ _ _
theorem duplicateActs : Acts (Block.both G) (duplicate G) := block _ _ _ _
theorem walshActs : Acts U (walsh : Row K I) := block _ _ _ _
theorem invWalshActs : Acts (D (Op.scalar h)) (invWalsh h : Row K I) := block _ _ _ _
theorem directActs : Acts (direction C) (direct C) :=
  (bottom.mul switchActs).mul (duplicateActs C)
theorem directInvActs : Acts (directionInv C) (directInv C) :=
  ((duplicateActs C).mul switchActs).mul bottom
theorem guardForwardActs : Acts (guardDir C) (guardForward C) :=
  ((bottom.mul walshActs).mul (controlActs _)).mul (duplicateActs C)
theorem guardBackActs : Acts (guardInv C (Op.scalar h)) (guardBack C h) :=
  (((duplicateActs C).mul (controlActs _)).mul (invWalshActs h)).mul bottom

def lowerList (B : Row K I) :=
  control C * switch * B * direct C * B * directInv C * B * sign Prod.fst * control C

def guardList (B : Row K I) :=
  control C * switch * B * switch * guardForward C * B * guardBack C h *
    sign Prod.fst * B * sign Prod.fst * control C

def mergeList (L R : Row K I) :=
  control C * walsh * L * invWalsh h * R * walsh * switch * L * switch *
    invWalsh h * control C

theorem lowerEval (cc : C*C=1) (law : G*C*(G*C)=1) :
    lowerList C (1+down G) = duplicate G := by
  have a := ((((((((controlActs C).mul switchActs).mul (low G)).mul
    (directActs C)).mul (low G)).mul (directInvActs C)).mul (low G)).mul bottom).mul
    (controlActs C)
  rw [executeLower G C cc law] at a
  exact a.unique (duplicateActs G)

theorem guardEval (cc : C*C=1) (law : G*C*(G*C)=1) (hh : h+h=1) :
    guardList C h (1+down (G-1)) = duplicate G := by
  have a := ((((((((((controlActs C).mul switchActs).mul (low (G-1))).mul switchActs).mul
    (guardForwardActs C)).mul (low (G-1))).mul (guardBackActs C h)).mul bottom).mul
    (low (G-1))).mul bottom).mul (controlActs C)
  rw [executeGuard G C (Op.scalar h) cc law (Op.half hh)] at a
  exact a.unique (duplicateActs G)

theorem mergeEval (M T : Op K I) (cc : C*C=1) (odd : C*M*C = -M) (hh : h+h=1) :
    mergeList C h (1+down M) (1+plus M T C h) = duplicate (1+M+T) := by
  have a := ((((((((((controlActs C).mul walshActs).mul (low M)).mul
    (invWalshActs h)).mul (Acts.one.add (high M T C h))).mul walshActs).mul
    switchActs).mul (low M)).mul switchActs).mul (invWalshActs h)).mul (controlActs C)
  have e := execute (Op.scalar h) M C T (Op.half hh) cc odd
  dsimp only [live] at e
  rw [e] at a
  exact a.unique (duplicateActs _)

#print axioms lowerEval
#print axioms guardEval
#print axioms mergeEval
end Merge.Bit

namespace EntryClock.Forest
open Lean.Grind Lean.Grind.Semiring Graph Merge Merge.Bit
variable {K : Type} [Ring K] {h : K} {t s : Nat} (r : Forest K t s 0) (hh : h+h=1)



theorem branchEval :
    mergeList (sign r.p) h (1+(show Row K r.X from (r.branch hh true).a)) (1+(show Row K r.X from (r.branch hh false).a))
      = duplicate (1+r.a) := by
  let l := r.meter.read r.w (fun x => (r.bits x).count true) t r.pos
  let z := l.parts t r.a
  have odd := l.odd t r.p r.valid.1 r.valid.2.2
  have eq : 1+z.lo+z.hi = 1+r.a := by simp only [z,Read.parts];grind
  rw [← eq]
  exact mergeEval (sign r.p) h z.lo z.hi (sign_sq _) odd hh

#print axioms branchEval
end EntryClock.Forest
end


section
namespace EntryClock.Instance.Copies
open PhaseClock Graph.Signed.Stationary.Grid.Wire
def planScans (u : Nat) (i : Nat × Plan) :=
  192*Meter.window (Meter.homes u (heightIndex u) (Rate.lg u)) (Series.density i.1) *
    (2^(Meter.g u)*(2^(Rate.lg u))^4660)
def planCalls (u : Nat) (i : Nat × Plan) :=
  192*Meter.window (Meter.homes u (heightIndex u) (Rate.lg u)) (Series.density i.1) *
    Meter.one (2^(Meter.g u)) i.2.D 304 (Meter.cost 10000 (Meter.r (Rate.lg u) 10000))
#print axioms planScans
#print axioms planCalls
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n : Nat) {w : Nat}
    (p : BankSlice S (Fin (labels q) × Aux w (256*q.D) (delay q)))

local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Rad" => usedRadius h n (0-(labels q-1))
local notation "Keep" => v.retained low h n (Rad)
local notation "M" => 2^rankBits v q h w

theorem keepRoot (c : Control) : (Keep) c = true := by
  rw [nameZero]
  exact decide_eq_true (Nat.zero_le _)

theorem rootLive : 0 < Route.size (AL) (Keep) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (Route.below (AL) ((AL).valid 0 (AL).pos) (keepRoot v q low h n _))


def rootChart (w : Nat) :=
  v.maskChart q h (Keep) w (show 0<labels q from Nat.two_pow_pos _) (rootLive v q low h n)
local notation "Root" => rootChart v q low h n w

theorem rootSize (w : Nat) :
    (rootChart v q low h n w).size = 2^rankBits v q h w := areaExact v q low n h w

theorem rootNumber (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w)
    (c : Control) (hc : (AL).ok c) :
    ((Root).rank (j,r,u,c)).val = v.outerNumber q low h n (Rad) j r u c :=
  v.maskPosition q h (Keep) (show 0<labels q from Nat.two_pow_pos _)
    (rootLive v q low h n) j r u c hc (keepRoot v q low h n c)

def rootPoint (i : Space S) (row k : Nat) : Space S :=
  let z := (Root).read k
  v.bandSource q p i z.1 (LocalStep.cell z.2.2.2 z.2.1 z.2.2.1 row)

theorem rootPointAt (i : Space S) (row : Nat) (j : Fin (labels q))
    (r : Ranks q) (hr : (shortChart q).ok r) (u : AllKeys w) (hu : (All).ok u)
    (c : Control) (hc : (AL).ok c) :
    rootPoint v q low h n p i row (v.outerNumber q low h n (Rad) j r u c) =
      v.bandSource q p i j (LocalStep.cell c r u row) := by
  have ok : (Root).ok (j,r,u,c) := ⟨trivial,hr,hu,hc,keepRoot v q low h n c⟩
  unfold rootPoint
  rw [←rootNumber v q low h n j r u c hc,(Root).read_rank _ ok]



theorem rootValue {g : Nat} {src : Port.Bank K} {x : Nat → Space S → K} {origin : Nat → Space S}
    (input : v.ordinaryInput q (g0:=g) low h n p (Rad) src x origin)
    (l row k : Nat) (hd : row<2^(2*g)) (hk : k<(M)) :
    src l row k = x l (rootPoint v q low h n p (origin l) row k) := by
  have ht : k<(Root).size := (rootSize v q low h n w).symm ▸ hk
  let z := (Root).read k
  have ok : (Root).ok z := (Root).valid k ht
  have num : v.outerNumber q low h n (Rad) z.1 z.2.1 z.2.2.1 z.2.2.2 = k :=
    (rootNumber v q low h n z.1 z.2.1 z.2.2.1 z.2.2.2 ok.2.2.2.1).symm.trans
      ((Root).rank_read k ht)
  have hit := input z.1 z.2.1 ok.2.1 z.2.2.1 ok.2.2.1 z.2.2.2 ok.2.2.2.1 ok.2.2.2.2 l row hd
  rw [num] at hit
  exact hit

theorem sectionValue (pos : 0<v.b) (g : Nat) (src : Port.Bank K) (origin : Nat → Space S)
    (l row k : Nat) (hd : row<2^(2*g)) (hk : k<(M)) :
    src l row k = sectionRead v q p low h n (Rad) src l
      (rootPoint v q low h n p (origin l) row k) :=
  rootValue v q low h n p (sectionRep v q p low h n (Rad) pos g src origin) l row k hd hk

#print axioms rootSize
#print axioms rootPointAt
#print axioms rootValue
#print axioms sectionValue
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared
open AuxStage KeySpace KeySpace.Contact PaperCompact.Cross PaperCompact
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
  (h n g : Nat) {w : Nat}
  (p : BankSlice S (Fin (labels q) × Aux w (256*q.D) (delay q)))
  (start : Nat → S) (t : T)
local notation "A" => fixedChart v h
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "R" => usedRadius h n (0-(labels q-1))
local notation "P" => 2^rankBits v q h w
local notation "Z" => (fun _ _ : Nat => false)



def commonRep (src : Port.Bank K) (x : Nat → Space T → K) :=
  ∀ l d k, d < 2^(2*g) → k < 2^g →
    src l d k = x (l*2^g + k/(A).size) (bundle ((Z),(A).read (k%(A).size)) d,t)

def represent (src : Port.Bank K) (l : Nat) (y : Space T) : K :=
  src (l/2^g) y.1.2.2.2 (l%2^g * (A).size + ((A).rank (index y.1).2).val)

theorem arbitraryInput (src : Port.Bank K) : commonRep v h g t src (represent v h g src) := by
  intro l d k _ hk
  have below : k/(A).size < 2^g := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hk
  unfold represent
  rw [Port.div_at _ below,Port.mod_at _ below]
  change src l d k = src l d (k/(A).size*(A).size+
    ((A).rank ((A).read (k%(A).size))).val)
  rw [(A).rank_read _ (Nat.mod_lt _ (A).pos),Nat.div_add_mod']

def liftLane (i : Nat) (x : Nat → Space T → K) (l : Nat) (y : Space S) : K :=
  let z := unpackPoint v q p y
  x (l*2^g + (i*highCount q h w + highRank q h w z.1 z.2.1 z.2.2.1 z.2.2.2.1.1))
    (bundle ((Z),z.2.2.2.1.2) z.2.2.2.2,t)

def projectBank (x : Nat → Space T → K) : Port.Bank K :=
  fun l d k => x (l*2^g + k/(A).size) (bundle ((Z),(A).read (k%(A).size)) d,t)

local notation "O" => (fun l => anchor (start l))
local notation "Acc" => v.ordinaryInput q (g0:=g) low h n p (R)

theorem projectedLane (pos : 0<v.b) (i : Nat) (x : Nat → Space T → K) :
    (Acc) (slice (P) i (projectBank v h g t x)) (liftLane v q h g p t i x) (O) := by
  intro j r hr u hu c hc _ l row _
  have a := commonDigits v q low h n w i j r u c
  simp only [slice,projectBank,liftLane,a.1,a.2,unpackSource v q p h pos _ j r hr u hu c hc]
  rw [(A).read_rank c.2 hc.2]

theorem agreeOnLanes (room : rankBits v q h w ≤ g) {x y : Port.Bank K}
    (matchAll : ∀ i, i<2^(g-rankBits v q h w) → ∃ a,
      (Acc) (slice (P) i x) a (O) ∧ (Acc) (slice (P) i y) a (O)) :
    Port.Box.Same (2*g) (2^g) x y := by
  intro l d k hd hk
  have small : k/(P) < 2^(g-rankBits v q h w) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_add,Nat.sub_add_cancel room]
    exact hk
  obtain ⟨a,ex,ey⟩ := matchAll _ small
  have same := (rootValue v q low h n p ex l d _ hd (Nat.mod_lt k (Nat.two_pow_pos _))).trans
    (rootValue v q low h n p ey l d _ hd (Nat.mod_lt k (Nat.two_pow_pos _))).symm
  simp only [slice,Nat.div_add_mod'] at same
  exact same

#print axioms arbitraryInput
#print axioms projectedLane
#print axioms agreeOnLanes



def auxPoint (s : S) (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) :=
  p.set s (j,layout (digitTape q (fromRank q r)) u (storedTail q (p.read s).2 r))

theorem sourceEntry (pos : 0<v.b) (s : S) (j : Fin (labels q))
    (r : Ranks q) (u : AllKeys w) (c : Control) (hc : (AL).ok c) (d : Nat) :
    v.bandSource q p (anchor s) j (LocalStep.cell c r u d) =
      (bundle c d,auxPoint q p s j r u) := by
  have e := v.replaceInput q h p j pos (anchor s) (fun _ => Nat.two_pow_pos _) c hc r u d
  exact Prod.ext (congrArg (fun z => bundle z d) e) rfl

theorem liftedSection (pos : 0<v.b) (i : Nat) (x : Nat → Space T → K)
    (l : Nat) (s : S) (j : Fin (labels q)) (r : Ranks q) (hr : (shortChart q).ok r)
    (u : AllKeys w) (hu : (All).ok u) (m : Nat → Bits.Word) (hm : (Codec.marks (2^h) (pool q)).ok m) :
    sectionAgrees v h m (Z) (auxPoint q p s j r u) t (liftLane v q h g p t i x l)
      (x (l*2^g + (i*highCount q h w + highRank q h w j r u m))) := by
  intro z hz d
  have hc : (AL).ok (m,z) := ⟨hm,hz⟩
  rw [←sourceEntry v q h p pos s j r u _ hc d]
  simp only [liftLane,unpackSource v q p h pos _ j r hr u hu _ hc]
#print axioms liftedSection



theorem transferBox (pos : 0<v.b) (room : rankBits v q h w ≤ g)
    (f : Family v S) (net : Family v T) (menus : sameMenu q low n f net)
    (box : Port.Box K (2*g) (2^g) g)
    (act : ∀ i, i < 2^(g-rankBits v q h w) → ∀ x src,
      (Acc) (slice (P) i src) x (O) →
      (Acc) (slice (P) i (box.eval v.half src))
        (fun l => (pageProduct (f.list q low h n)).app (x l)) (O))
    (x : Nat → Space T → K) :
    Port.Box.Same (2*g) (2^g) (box.eval v.half (projectBank v h g t x))
      (projectBank v h g t (fun l => (pageProduct (net.list q low h n)).app (x l))) := by
  apply agreeOnLanes v q low h n g p start room
  intro i hi
  have a := act i hi _ _ (projectedLane v q low h n g p start t pos i x)
  refine ⟨_,a,?_⟩
  intro j r hr u hu c hc live l d hd
  have read := projectedLane v q low h n g p start t pos i
    (fun l => (pageProduct (net.list q low h n)).app (x l)) j r hr u hu c hc live l d hd
  refine read.trans ?_
  have rel := liftedSection v q h g p t pos i x l (start l) j r hr u hu c.1 hc.1
  have eq := pageLocal q low n f net pos menus rel c.2 hc.2 d
  simp only [liftLane,unpackSource v q p h pos _ j r hr u hu c hc]
  rw [sourceEntry v q h p pos (start l) j r u c hc d]
  exact eq.symm

#print axioms transferBox
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n : Nat) {w : Nat}
    (p : BankSlice S (Fin (labels q) × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (op : Op K (Space S))
local notation "Rad" => usedRadius h n (0-(labels q-1))
local notation "Bits" => rankBits v q h w
local notation "M" => 2^(Bits)



def occupiedProduct (src : Port.Bank K) : Port.Bank K :=
  fun l row k =>
    let part := slice (M) (k/(M)) src
    op.app (sectionRead v q p low h n (Rad) part l)
      (rootPoint v q low h n p (origin l) row (k%(M)))

theorem occupiedAt {g : Nat} (pos : 0<v.b) (room : (Bits) ≤ g)
    (full : Port.Box K (2*g) (2^g) g)
    (act : ∀ i, i<2^(g-(Bits)) → ∀ x src,
      v.ordinaryInput q (g0:=g) low h n p (Rad) (slice (M) i src) x origin →
      v.ordinaryInput q (g0:=g) low h n p (Rad) (slice (M) i (full.eval v.half src))
        (fun l => op.app (x l)) origin)
    (src : Port.Bank K) (l row k : Nat) (hd : row<2^(2*g)) (hk : k<2^g) :
    full.eval v.half src l row k = occupiedProduct v q low h n p origin op src l row k := by
  have small : k/(M) < 2^(g-(Bits)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_add,Nat.sub_add_cancel room]
    exact hk
  have applyOne := act _ small _ src
    (sectionRep v q p low h n (Rad) pos g (slice (M) (k/(M)) src) origin)
  have e := rootValue v q low h n p applyOne l row _ hd (Nat.mod_lt k (Nat.two_pow_pos _))
  change full.eval v.half src l row (k/(M)*(M)+k%(M)) = _ at e
  rw [Nat.div_add_mod'] at e
  exact e

#print axioms occupiedAt

section Generated
variable (u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u)
    (start : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (mem : q ∈ Forest.plans v.m v.b low v.large hp)
local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R0" => Meter.window (Meter.homes u v.m v.b) (Series.density n)

def Occupied :=
  let lens := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id
    (fun _ => rfl) (fun _ => rfl)).pair (BankSlice.forPlan (W) mem)
  let product := pageProduct ((F).list q low (H) n)
  rankBits v q (H) (W) ≤ (G) ∧ ∃ full : Port.Box K (2*(G)) (2^(G)) (G),
    (∀ src l row k, row<2^(2*(G)) → k<2^(G) →
      full.eval v.half src l row k =
        occupiedProduct v q low (H) n lens start product src l row k) ∧
    full.fee ≤ 192*(R0)*(2^(G)*(2^v.b)^4660) ∧
    full.cost 1 (Meter.cost 10000) ≤ 192*(R0)*Meter.one (2^(G)) q.D 304 (Meter.cost 10000 (W))

theorem occupiedOfPadded (actual : Padded v q low n u hp lo eq start mem) :
    Occupied v q low n u hp lo eq start mem := by
  obtain ⟨room,full,act,fees,calls⟩ := actual
  refine ⟨room,full,?_,fees,calls⟩
  exact occupiedAt v q low (H) n _ start _ hp room full act
end Generated

section Template
variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Fit" => And.left (And.right (And.right (D)))



theorem occupiedWindow (n : Fin (plans u large low).length)
    (start : Nat → HomeBank u low ((plans u large low)[n.val])) :
    let q := (plans u large low)[n.val]
    let v := actualInstance inv u large low
    Occupied v q low n.val u (Pos) (Fit) rfl (fun l => anchor (start l)) (List.getElem_mem n.isLt) := by
  intro q v
  exact occupiedOfPadded v q low n.val u (Pos) (Fit) rfl _ _ (paddedWindow inv u large low n start)

#print axioms occupiedWindow
end Template
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Phases
open Lean.Grind Lean.Grind.Semiring Graph Merge Merge.Bit
variable {K : Type} [CommRing K] (p : Phases K) {t s k : Nat}
  (r : Forest K t s k) (i : Nat)

def diagonal : Op K (r.X × Nat) where
  app x y := p.code (i*2^(s-k)) (r.bits y.1) (fun d => x (y.1,d)) y.2
  linear x z y := by
    simpa only [one_mul] using congrFun (p.combo (i*2^(s-k)) (r.bits y.1)
      (fun d => x (y.1,d)) (fun d => z (y.1,d)) 1) y.2

def plain (a : Op K r.X) : Op K (r.X × Nat) where
  app x y := a.app (fun u => x (u,y.2)) y.1
  linear _ _ _ := a.linear _ _ _

theorem diagonalSq : p.diagonal r i * p.diagonal r i = 1 := by
  apply Op.point
  intro x y
  simp only [Op.mul_apply,Op.one_apply,diagonal]
  exact congrFun (p.cancel (i*2^(s-k)) (r.bits y.1) (fun d => x (y.1,d))) y.2

def onData (a : Op K r.X) := p.diagonal r i * plain r a * p.diagonal r i

theorem onData_apply (a : Op K r.X) (x : r.X × Nat → K) (z : r.X) (d : Nat) :
    (p.onData r i a).app x (z,d) = p.lifted r i a (fun y j => x (y,j)) z d := rfl

theorem onAdd (a b : Op K r.X) :
    p.onData r i (a+b) = p.onData r i a + p.onData r i b := by
  have eq : plain r (a+b) = plain r a + plain r b := by apply Op.point;intros;rfl
  rw [onData,onData,onData,eq,left_distrib,right_distrib]

theorem onMul (a b : Op K r.X) :
    p.onData r i (a*b) = p.onData r i a * p.onData r i b := by
  apply Op.point
  intro x z
  exact congrFun (congrFun (p.product r i a b (fun y j => x (y,j))) z.1) z.2

theorem onOne : p.onData r i 1 = 1 := by
  have eq : plain r 1 = 1 := by apply Op.point;intros;rfl
  rw [onData,eq,mul_one,diagonalSq]

theorem onSign (f : r.X → Bool) :
    p.onData r i (sign f) = sign (fun y => f y.1) := by
  have eq : plain r (sign f) = sign (fun y => f y.1) := by apply Op.point;intros;rfl
  have co : p.diagonal r i * sign (fun y => f y.1) =
      sign (fun y => f y.1) * p.diagonal r i := by
    apply Op.point
    intro x y
    simp only [Op.mul_apply,diagonal,sign]
    by_cases h : f y.1
    · simp only [h,ite_true]
      have e := congrFun (p.combo (i*2^(s-k)) (r.bits y.1)
        (fun _ => 0) (fun d => x (y.1,d)) (-1)) y.2
      simpa only [p.zero,Ring.neg_mul,one_mul,AddCommMonoid.zero_add] using e
    · simp [h]
  rw [onData,eq,co,mul_assoc,diagonalSq,mul_one]


theorem onReverse :
    let G := 1 + p.onData r i r.a
    let C := sign (fun y : r.X × Nat => r.p y.1)
    G*C*(G*C) = 1 := by
  have e := congrArg (p.onData r i) r.valid.2.2
  simpa only [p.onMul,p.onAdd,p.onSign,p.onOne] using e

def guardBody := 1 + down (p.onData r i r.a)

theorem guardRestore {h : K} (hh : h+h=1) :
    guardList (sign (fun y => r.p y.1)) h (p.guardBody r i) =
      duplicate (1 + p.onData r i r.a) := by
  have e := guardEval (1 + p.onData r i r.a) (sign (fun y => r.p y.1)) h
    (sign_sq _) (p.onReverse r i) hh
  rw [show 1 + p.onData r i r.a - 1 = p.onData r i r.a by grind] at e
  exact e

#print axioms guardRestore
end EntryClock.Phases

namespace EntryClock.Wiring
open Lean.Grind Lean.Grind.Semiring Graph Merge Merge.Bit
variable {K : Type} [CommRing K] {m : Nat} (r : Forest K (2^m) (8*m+8) 8)
    (p : Phases K) {U G : Nat} (idx : Nat → Nat → Nat)
    {a b : Nat} (ha : a < U) (hb : b < G)

def editGuard (t : Cells r.X) (a b : Nat) (v : Bool × r.X) :=
  { t with guard := fun j k => if j=a ∧ k=b then v else t.guard j k }

theorem editSelf (t : Cells r.X) (a b : Nat) : editGuard r t a b (t.guard a b) = t := by
  simp only [editGuard]
  congr 1
  funext j k
  split
  · next h => rcases h with ⟨rfl,rfl⟩;rfl
  · rfl

def guardSlice (x : Data (Addr r U G) K) (t : Cells r.X) (a b : Nat)
    (y : Bool × r.X × Nat) :=
  x (put r U G (editGuard r t a b (y.1,y.2.1))) y.2.2

include ha hb in


theorem packedGuard (x : Data (Addr r U G) K) (j : Addr r U G) (d : Nat) :
    let t := get r U G j
    let v := t.guard a b
    (physical r U G idx).factor p a b x j d =
      (p.guardBody r (idx a b)).app (guardSlice r x t a b) (v.1,v.2,d) := by
  intro t v
  have self : guardSlice r x t a b (v.1,v.2,d) = x j d := by
    change x (put r U G (editGuard r t a b (t.guard a b))) d = x j d
    rw [editSelf,put_get]
  rw [Phases.guardBody,Op.add_apply,Op.one_apply,self]
  simp only [factor,physical,many,ha,hb,and_self,decide_true,Bool.true_and]
  change x j d + (if v.1 then
      p.lifted r (idx a b) r.a
        (fun z => x (put r U G (editGuard r t a b (false,z)))) v.2
      else fun _ => 0) d =
    x j d + (down (p.onData r (idx a b) r.a)).app (guardSlice r x t a b) (v.1,v.2,d)
  simp only [down,pair,Op.zero_apply,add_zero]
  split <;> rfl

#print axioms packedGuard
end EntryClock.Wiring
end


section
namespace EntryClock.Instance.Copies.Serial
open PhaseClock Graph.Signed.Stationary.Grid.Wire
open EntryClock.Forest



theorem samePlans (m b : Nat) (l : 10≤m) (hp : 0<b) (x y : Nat → Bool)
    (same : lastLow x m = lastLow y m) :
    Forest.plans m b x l hp = Forest.plans m b y l hp := by
  have price := lastPrice x m
  rw [same,←lastPrice y m] at price
  have cap : capacity x m = capacity y m :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) price
  have top : ceilingD m b x = ceilingD m b y := by unfold ceilingD; rw [cap]
  have first : firstD m b x = firstD m b y := by unfold firstD; rw [same]
  unfold Forest.plans
  congr 1

def singleLow (i j : Nat) : Bool := decide (i=j)
theorem singleAt (i m : Nat) (hi : i≤m) : lastLow (singleLow i) m = i := by
  induction m with
  | zero => rw [lastLow];omega
  | succ m ih =>
    simp only [lastLow,singleLow,decide_eq_true_eq]
    split
    · omega
    · exact ih (by omega)

def atIndex (f : Nat × Plan → Nat) (qs : List Plan) (j : Nat) :=
  if h : j < qs.length then f (j,qs[j]) else 0


theorem asSpan (f : Nat × Plan → Nat) (qs : List Plan) (d n : Nat)
    (fit : qs.length ≤ n) (F : Nat → Nat)
    (atStep : ∀ j, j<n → F (d+j) =
      if hj : j < qs.length then f (d+j,qs[j]) else 0) :
    ((indexed qs d).map f).sum = Series.span F d n := by
  induction n generalizing qs d with
  | zero =>
    have z : qs=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst qs
    rfl
  | succ n ih =>
    rw [Series.span]
    have first := atStep 0 (Nat.succ_pos n)
    cases qs with
    | nil =>
      have gone : F d=0 := first
      rw [gone,Nat.zero_add]
      change ((indexed [] (d+1)).map f).sum = _
      apply ih [] _ (Nat.zero_le _)
      intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm 1,List.length_nil,Nat.not_lt_zero,dite_false] using atStep (j+1) (Nat.succ_lt_succ hj)
    | cons q qs =>
      have head : F d=f (d,q) := first
      rw [head,indexed,List.map_cons,List.sum_cons]
      apply congrArg (f (d,q)+·)
      apply ih _ _ (Nat.le_of_succ_le_succ fit)
      intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm 1,List.length_cons,Nat.succ_lt_succ_iff,
        List.getElem_cons_succ] using atStep (j+1) (Nat.succ_lt_succ hj)

theorem slots (f : Nat × Plan → Nat) (qs : List Plan) (n : Nat) (fit : qs.length ≤ n) :
    ((indexed qs 0).map f).sum = Series.span (atIndex f qs) 0 n := by
  apply asSpan f qs 0 n fit
  intro j _
  rw [Nat.zero_add]
  rfl

#print axioms samePlans
#print axioms slots
end EntryClock.Instance.Copies.Serial

namespace EntryClock.Instance.Copies.Serial
open PhaseClock Graph.Signed.Stationary.Grid.Wire
open EntryClock.Forest
variable (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "N" => Meter.lastIndex (M) (B)+1
local notation "G" => Meter.g u
local notation "W" => Meter.r (B) 10000
local notation "Q" => Meter.homes u (M) (B)
local notation "I" => lastLow low (M)
local notation "Ps" => plans u large low


def keyFee (i : Nat) := atIndex (planCalls u) (plans u large (singleLow i))

def scanFee (j : Nat) :=
  192*Meter.window (Q) (Series.density j) * (2^(G)*(2^(B))^4660)

theorem listBound : (Ps).length ≤ (N) :=
  lengthBound (B) _ (Pos) (EntryClock.Forest.enough (M) (B) low (Base)).1 _
    (EntryClock.Forest.enough (M) (B) low (Base)).2 _

theorem actual (i : Nat) (hi : i≤(M)) (j : Nat) :
    keyFee u large i j = 0 ∨ ∃ (lower : Nat → Bool) (hp : 0<(B))
      (hj : j < (Forest.plans (M) (B) lower (Base) hp).length),
      lastLow lower (M) = i ∧ keyFee u large i j ≤ 192*Meter.window (Q) (Series.density j)*
        Meter.one (2^(G)) (Forest.plans (M) (B) lower (Base) hp)[j].D 304
          (Meter.cost 10000 (W)) := by
  unfold keyFee atIndex
  split
  · next hk => exact .inr ⟨singleLow i,(Pos),hk,singleAt i _ hi,Nat.le_refl _⟩
  · exact .inl rfl

theorem exactKeys :
    ((indexed (Ps) 0).map (planCalls u)).sum = Series.span (keyFee u large (I)) 0 (N) := by
  have e : (Ps) = plans u large (singleLow (I)) :=
    samePlans (M) (B) (Base) (Pos) low _ (singleAt _ _ (Forest.height (M) low)).symm
  rw [slots _ _ _ (listBound u large low),e]
  rfl

theorem exactScans :
    ((indexed (Ps) 0).map (planScans u)).sum = Series.span (scanFee u) 0 (Ps).length := by
  apply asSpan _ _ 0 _ (Nat.le_refl _)
  intro j hj
  rw [dite_eq_left hj]
  rfl

theorem scanStep (j : Nat) : ∃ C, 0<C ∧
    scanFee u j ≤ 192*Meter.window (Q) C*(1*2^(G)*(2^(B))^4660) := by
  refine ⟨Series.density j,Series.positive j,?_⟩
  rw [Nat.one_mul]
  exact Nat.le_refl _

#print axioms actual
#print axioms exactKeys
#print axioms exactScans
#print axioms scanStep
end EntryClock.Instance.Copies.Serial
end


section
namespace EntryClock.Wiring.Column
open Lean.Grind Lean.Grind.Semiring Graph Merge PaperCompact

variable {A : Type} [Ring A]

theorem commuteTail (a : A) (xs : List A) (h : ∀ b ∈ xs, a*b = b*a) :
    a * pageProduct xs = pageProduct xs * a := by
  induction xs with
  | nil => rw [pageProduct,mul_one,one_mul]
  | cons b xs ih =>
    have e : a*(1+b) = (1+b)*a := by
      rw [left_distrib,right_distrib,mul_one,one_mul,h b (List.mem_cons_self ..)]
    rw [pageProduct,← mul_assoc,e,mul_assoc,ih (fun c hc => h c (List.mem_cons_of_mem _ hc)),
      mul_assoc]

theorem reversePages (C : A) (cc : C*C=1) (xs : List A)
    (nilp : ∀ a ∈ xs, a*a=0) (cross : ∀ a ∈ xs, ∀ b ∈ xs, a*b = b*a)
    (odd : ∀ a ∈ xs, C*a = -(a*C)) :
    pageProduct xs * C * (pageProduct xs * C) = 1 := by
  induction xs with
  | nil => rw [pageProduct,one_mul,cc]
  | cons a xs ih =>
    have mem : a∈a::xs := List.mem_cons_self ..
    have sub : ∀ b ∈ xs, b∈a::xs := fun _ hb => List.mem_cons_of_mem _ hb
    have recu := ih (fun b hb => nilp b (sub b hb))
      (fun b hb c hc => cross b (sub b hb) c (sub c hc)) (fun b hb => odd b (sub b hb))
    have sw : C*(1+a)=(1-a)*C := by
      rw [left_distrib,mul_one,odd a mem,Ring.sub_eq_add_neg,right_distrib,one_mul,Ring.neg_mul]
    have move : (1-a)*pageProduct xs = pageProduct xs*(1-a) :=
      commuteTail _ xs (by
        intro b hb
        rw [Ring.sub_eq_add_neg,right_distrib,left_distrib,Ring.neg_mul,Ring.mul_neg,
          one_mul,mul_one,cross a mem b (sub b hb)])
    rw [pageProduct]
    calc
      _ = (1+a) * (pageProduct xs * (C*(1+a))) * pageProduct xs * C := by simp only [mul_assoc]
      _ = (1+a) * ((1-a)*pageProduct xs) * C * pageProduct xs * C := by
        rw [sw,move];simp only [mul_assoc]
      _ = (1+a)*(1-a) * (pageProduct xs*C*(pageProduct xs*C)) := by simp only [mul_assoc]
      _ = 1 := by rw [recu,mul_one];exact (upper_cancel _ (nilp a mem)).2

variable {K H J S : Type} [CommRing K] [DecidableEq H] {p : Phases K}

def parityBit (hs : List H) (u : H → Bool × J) := hs.foldr (fun i b => (u i).1 ^^ b) false

theorem parityAway {i : H} {hs : List H} (hi : i ∉ hs) (u : H → Bool × J) (v : J) :
    parityBit hs (lower u i v) = parityBit hs u := by
  induction hs with
  | nil => rfl
  | cons j hs ih =>
    simp only [List.mem_cons,_root_.not_or] at hi
    have z := ih hi.2
    unfold parityBit at *
    rw [List.foldr_cons,List.foldr_cons,z,show lower u i v j=u j by simp [lower,Ne.symm hi.1]]

theorem parityFlip {i : H} {hs : List H} (nd : hs.Nodup) (hi : i ∈ hs)
    (u : H → Bool × J) (hut : (u i).1=true) (v : J) :
    parityBit hs (lower u i v) = !(parityBit hs u) := by
  induction hs with
  | nil => cases hi
  | cons j hs ih =>
    obtain ⟨hj,n⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with e|h
    · subst j
      have z := parityAway hj u v
      simp only [parityBit,List.foldr_cons] at z ⊢
      rw [z,show lower u i v i=(false,v) by simp [lower],hut]
      simp
    · have z := ih n h
      have ne : j ≠ i := by intro e;subst j;exact hj h
      simp only [parityBit,List.foldr_cons] at z ⊢
      rw [z,show lower u i v j=u j by simp [lower,ne]]
      cases (u j).1 <;> simp

def paritySign (K J S : Type) [CommRing K] (hs : List H) : Op K (Index H J S) :=
  sign (fun z => parityBit hs z.1)

theorem oddAt (S : Type) {i : H} {hs : List H} (nd : hs.Nodup) (hi : i ∈ hs)
    (f : Cell J K) (hf : ByRows p f) :
    paritySign K J S hs * atom S i f hf = -(atom S i f hf * paritySign K J S hs) := by
  apply Op.point
  rintro x ⟨u,s,d⟩
  by_cases e : (u i).1
  · have z (v : J) := parityFlip nd hi u e v
    simp only [Op.mul_apply,Op.neg_apply,paritySign,sign,atom,e,ite_true]
    unfold read
    simp only [z]
    cases eq : parityBit hs u with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
      have q := congrFun ((hf (u i).2).distribute (read x u s i) (-1)) d
      unfold read at q
      simp only [Ring.neg_mul,one_mul] at q
      rw [q];grind
  · simp [Op.mul_apply,Op.neg_apply,paritySign,sign,atom,e]
    grind

def series (S : Type) (f : H → Cell J K) (h : ∀ i, ByRows p (f i)) (hs : List H) :=
  pageProduct (hs.map fun i => atom S i (f i) (h i))

theorem reverseSeries (S : Type) (f : H → Cell J K) (h : ∀ i, ByRows p (f i))
    (hs : List H) (nd : hs.Nodup) :
    series S f h hs * paritySign K J S hs * (series S f h hs * paritySign K J S hs) = 1 := by
  apply reversePages _ (sign_sq _)
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact zeroAt ..
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact move ..
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact oddAt _ nd hi _ _

#print axioms reverseSeries
end EntryClock.Wiring.Column
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
set_option synthInstance.maxSize 512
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
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Net" => network (V) (G) (W) 0 0 (Room)
local notation "Homes" => leaves [] (H)

set_option maxHeartbeats 900000
local notation "T" => baseAux (W) 0 0
local notation "QS" => plans u large low
local notation "Run" => Serial.indexed (QS) 0
local notation "Read" => projectBank (V) (H) (G) (T)
local notation "Does" => Serial.Implements (2*(G)) (2^(G)) (G) (Instance.half (V)) 1 (Meter.cost 10000) (Read)
local notation "Scan" => List.sum (List.map (planScans u) (Run))
local notation "Calls" => List.sum (List.map (planCalls u) (Run))
set_option exponentiation.threshold 4660 in
theorem onePlan (i : Fin (QS).length) :
    let q := (QS)[i.val]
    (Does) (fun x l => (pageProduct ((Net).list q low (H) i.val)).app (x l))
      (planScans u (i.val,q)) (planCalls u (i.val,q)) := by
  intro q
  dsimp only [planScans,planCalls]
  let start := fun _ : Nat => baseHome u low q
  have h := paddedWindow inv u large low i start
  obtain ⟨room,box,act,fees,calls⟩ := h
  let lens := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id
    (fun _ => rfl) (fun _ => rfl)).pair (BankSlice.forPlan (W) (List.getElem_mem i.isLt))
  let f := (V).bandNet low (Room) (labels q)
  exact ⟨box,transferBox (V) q low (H) i.val (G) lens start (T) (Pos) room f (Net)
    (bandMenu (V) q low i.val (Room) (labels q) 0 0) box act,fees,calls⟩



theorem allWindows :
    (Does) (fun x l => ((Net).applyAll low (Homes) (QS) 0).app (x l)) (Scan) (Calls) :=
  Serial.fromIndices (V).half 1 (Meter.cost 10000) (Net) low (H) (Read)
    (planScans u) (planCalls u) (QS) (onePlan inv u large low)
#print axioms onePlan
#print axioms allWindows
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies.Serial
open PhaseClock Graph.Signed.Stationary.Grid.Wire EntryClock.Forest


def markAt (a : Nat) (flag : Bool) (low : Nat → Bool) (t : Nat) :=
  if t=a then flag else low t

theorem older (low : Nat → Bool) (a m : Nat) (small : m<a) (flag : Bool) :
    lastLow (markAt a flag low) m = lastLow low m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lastLow,lastLow,ih (by omega)]
    simp only [markAt,ite_eq_right (Nat.ne_of_lt small)]

theorem here (low : Nat → Bool) (m : Nat) (flag : Bool) :
    lastLow (markAt (m+1) flag low) (m+1) = if flag then m+1 else lastLow low m := by
  rw [lastLow,older low _ m (by omega)]
  simp only [markAt,ite_true]



def words : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | m+1 =>
    let a := (words m).map (markAt (m+1) true)
    let b := (words m).map (markAt (m+1) false)
    a ++ b ++ a

theorem wordCount (m : Nat) : (words m).length = 3^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem addLast (f : Nat → Nat) (d n : Nat) :
    Series.span f d (n+1) = Series.span f d n + f (d+n) := by
  induction n generalizing d with
  | zero => simp only [Series.span,Nat.add_zero,Nat.zero_add]
  | succ n ih =>
    rw [Series.span,ih,Series.span,show d+1+n=d+(n+1) by omega,Nat.add_assoc (f d)]

theorem constantSum {X : Type} (xs : List X) (a : Nat) :
    (xs.map (fun _ => a)).sum = xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem countByLevel (fee : Nat → Nat) (m : Nat) :
    ((words m).map (fun low => fee (lastLow low m))).sum =
      Series.span (fun i => Series.copies i * fee i) 0 (m+1) := by
  induction m with
  | zero => simp only [words,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      lastLow,Series.span,Series.copies,Nat.one_mul]
  | succ m ih =>
    rw [addLast]
    simp only [words,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      here,ite_true,Bool.false_eq_true,ite_false,constantSum,wordCount,ih,Nat.zero_add]
    rw [Series.copies,Nat.mul_assoc]
    omega

theorem factor (a : Nat) (f : Nat → Nat) (d n : Nat) :
    Series.span (fun j => a*f j) d n = a*Series.span f d n := by
  induction n generalizing d with
  | zero => simp only [Series.span,Nat.mul_zero]
  | succ n ih => rw [Series.span,Series.span,ih,Nat.mul_add]

variable (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "N" => Meter.lastIndex (M) (B)+1



theorem allCalls :
    81*((words (M)).map (fun low =>
      ((indexed (plans u large low) 0).map (planCalls u)).sum)).sum =
      Meter.allKey (keyFee u large) (fun _ => Meter.lastIndex (M) (B)) (M) := by
  simp only [exactKeys,Meter.allKey,factor]
  exact congrArg (81*·) (countByLevel (fun i => Series.span (keyFee u large i) 0 (N)) (M))

#print axioms wordCount
#print axioms countByLevel
#print axioms allCalls
end EntryClock.Instance.Copies.Serial

namespace EntryClock.Instance.Copies.Serial
open PhaseClock Graph.Signed.Stationary.Grid.Wire
variable (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "N" => Meter.lastIndex (M) (B)+1
local notation "G" => Meter.g u
local notation "Q" => Meter.homes u (M) (B)
local notation "Bound" => 81*3^(M)*(N)

theorem maxScan (j : Nat) : scanFee u j ≤ scanFee u 0 := by
  unfold scanFee
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  rw [Meter.window,Meter.window,Series.density,Nat.div_one]
  apply Nat.le_of_not_lt
  intro h
  have a := Nat.le_trans (Nat.sqrt_le ((Q)/Series.density j)) (Nat.div_le_self _ _)
  exact Nat.not_le_of_lt (Nat.lt_succ_sqrt (Q)) (Nat.le_trans (Nat.mul_le_mul h h) a)

theorem maxList (low : Nat → Bool) :
    ((indexed (plans u large low) 0).map (planScans u)).sum ≤ (N)*scanFee u 0 := by
  rw [exactScans]
  have a := Meter.spanCap (x:=scanFee u) (w:=1) (t:=scanFee u 0)
    (n:=(plans u large low).length) (fun i _ => by rw [Nat.mul_one];exact maxScan u i)
  rw [Nat.mul_one] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (listBound u large low))

theorem listCap {X : Type} (xs : List X) (f : X → Nat) (t : Nat) (ok : ∀ x, f x ≤ t) :
    (xs.map f).sum ≤ xs.length*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ t]
    exact Nat.add_le_add (ok x) ih

theorem spanConstant (t d n : Nat) : Series.span (fun _ => t) d n = n*t := by
  induction n generalizing d with
  | zero => simp [Series.span]
  | succ n ih => rw [Series.span,ih,Nat.succ_mul,Nat.add_comm]



theorem allScans :
    (Bound) ≤ 1+81*3^(M)*(2*(B)+64*(M)+2) ∧
    (∀ i : Nat, i<(Bound) → ∃ C, 0<C ∧
      scanFee u 0 ≤ 192*Meter.window (Q) C*(1*2^(G)*(2^(B))^4660)) ∧
    81*((words (M)).map (fun low =>
      ((indexed (plans u large low) 0).map (planScans u)).sum)).sum ≤
        Series.span (fun _ => scanFee u 0) 0 (Bound) := by
  refine ⟨Nat.le_add_left _ _,fun _ _ => scanStep u 0,?_⟩
  have a := listCap (words (M)) _ _ (maxList u large)
  rw [wordCount] at a
  rw [spanConstant,Nat.mul_assoc (81*_),Nat.mul_assoc 81]
  exact Nat.mul_le_mul_left _ a

#print axioms allScans
end EntryClock.Instance.Copies.Serial
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
set_option synthInstance.maxSize 512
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
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Net" => network (V) (G) (W) 0 0 (Room)
local notation "Homes" => leaves [] (H)

set_option maxHeartbeats 900000
local notation "T" => baseAux (W) 0 0
local notation "QS" => plans u large low
local notation "Run" => Serial.indexed (QS) 0
local notation "Read" => projectBank (V) (H) (G) (T)

open Graph.Signed.Stationary.Grid.Wire
local notation "A" => fixedChart (V) (H)
local notation "Z" => (fun _ _ : Nat => false)
local notation "I" => Forest.lastLow low (M)
local notation "N" => Meter.lastIndex (M) (B)+1



def idealBranch (src : Port.Bank K) (l d k : Nat) : K :=
  let y : Control := ((Z),(A).read (k%(A).size))
  ((List.range' 0 (2^(H))).foldr (homeStep (V) (Room))
    (fun z i => src l i (k/(A).size * (A).size +
      ((A).rank ((V).embed y z).2).val))) ((V).extract y) d

theorem readBranch (src : Port.Bank K) (l d k : Nat) (hk : k<2^(G)) :
    (Read) (fun j => ((Net).applyAll low (Homes) (QS) 0).app
      (represent (V) (H) (G) src j)) l d k = idealBranch inv u large low src l d k := by
  have below : k/(A).size < 2^(G) := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hk
  dsimp only [projectBank]
  rw [fixedFold inv u large low]
  simp only [represent,Port.div_at _ below,Port.mod_at _ below]
  rfl



theorem paidHomeFold :
    ∃ box : Port.Box K (2*(G)) (2^(G)) (G),
      (∀ src l d k, d<2^(2*(G)) → k<2^(G) →
        box.eval (V).half src l d k = idealBranch inv u large low src l d k) ∧
      box.fee ≤ Series.span (Serial.scanFee u) 0 (QS).length ∧
      box.cost 1 (Meter.cost 10000) ≤ Series.span (Serial.keyFee u large (I)) 0 (N) := by
  obtain ⟨box,act,scans,calls⟩ := allWindows inv u large low
  rw [Serial.exactKeys] at calls
  rw [Serial.exactScans] at scans
  refine ⟨box,?_,scans,calls⟩
  intro src l d k hd hk
  let x : Nat → Space (Aux (W) 0 0) → K := represent (V) (H) (G) src
  have eq : Port.Box.Same (2*(G)) (2^(G)) src ((Read) x) :=
    arbitraryInput (V) (H) (G) (T) src
  exact (box.respect (V).half eq l d k hd hk).trans
    ((act x l d k hd hk).trans (readBranch inv u large low src l d k hk))

#print axioms readBranch
#print axioms paidHomeFold
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies.Serial
open Lean.Grind PaperCompact Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512

theorem sumPerm {X : Type} {xs ys : List X} (p : xs.Perm ys) (f : X → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem manyCopies {X : Type} (xs : List X) (n : Nat) (f : X → Nat) :
    ((List.replicate n xs).flatten.map f).sum = n*(xs.map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,ih,Nat.succ_mul,Nat.add_comm]

theorem separate {X Y : Type} (xs : List (Sum X Y)) (f : X → Nat) (g : Y → Nat) :
    (xs.map (Sum.elim f g)).sum =
      ((xs.filterMap Sum.getLeft?).map f).sum + ((xs.filterMap Sum.getRight?).map g).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp only [List.map_cons,List.sum_cons,ih,List.filterMap_cons,
      Sum.getLeft?,Sum.getRight?,Sum.elim] <;> omega

variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "N" => Meter.lastIndex (M) (B)+1
local notation "Rate0" => Meter.cost 10000
local notation "J" => Port.Box K (2*(G)) (2^(G)) (G)
local notation "Stage" => Sum (J) (Nat → Bool)



def execute : (Stage) → Port.Bank K → Port.Bank K :=
  Sum.elim (fun b => b.eval (inv.inv 1)) (idealBranch inv u large)

def costScan (low : Nat → Bool) :=
  ((indexed (plans u large low) 0).map (planScans u)).sum

def costChild (low : Nat → Bool) :=
  ((indexed (plans u large low) 0).map (planCalls u)).sum

theorem buildScript (xs : List (Stage)) :
    Implements (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Rate0) id
      (fun src => xs.foldl (fun y s => execute inv u large s y) src)
      ((xs.map (Sum.elim Port.Box.fee (costScan u large))).sum)
      ((xs.map (Sum.elim (fun b => b.cost 1 (Rate0)) (costChild u large))).sum) := by
  apply schedule
  intro s _
  cases s with
  | inl b => exact ⟨b,fun _ _ _ _ _ _ => rfl,Nat.le_refl _,Nat.le_refl _⟩
  | inr low =>
    obtain ⟨b,act,scan,call⟩ := paidHomeFold inv u large low
    rw [← exactScans] at scan
    rw [← exactKeys] at call
    exact ⟨b,act,scan,call⟩
#print axioms buildScript

local notation "Over" => 81*3^(M)*(N)
local notation "Bank" => 2^(G)
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Keys" => Meter.allKey (keyFee u large) (fun _ => Meter.lastIndex (M) (B)) (M)


theorem mount (xs : List (Stage)) (a : Nat)
    (live : (xs.filterMap Sum.getRight?).Perm (List.replicate 81 (words (M))).flatten)
    (ordinary : ((xs.filterMap Sum.getLeft?).map Port.Box.fee).sum ≤ a*scanFee u 0)
    (early : ((xs.filterMap Sum.getLeft?).map (fun b => b.cost 1 (Rate0))).sum ≤ (Early)) :
    Implements (2*(G)) (Bank) (G) (inv.inv 1) 1 (Rate0) id
      (fun src => xs.foldl (fun y s => execute inv u large s y) src)
      (Series.span (fun _ => (a+1)*scanFee u 0) 0 (1+(Over))) ((Early)+(Keys)) := by
  obtain ⟨b,act,scans,calls⟩ := buildScript inv u large xs
  refine ⟨b,act,?_,?_⟩
  · rw [separate,sumPerm live,manyCopies] at scans
    refine Nat.le_trans scans (Nat.le_trans (Nat.add_le_add ordinary (allScans u large).2.2) ?_)
    rw [spanConstant,spanConstant,Nat.add_mul 1,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · rw [separate,sumPerm live,manyCopies] at calls
    rw [←allCalls u large]
    exact Nat.le_trans calls (Nat.add_le_add early (Nat.le_refl _))
#print axioms mount




theorem supplyFromScript (xs : List (Stage)) (a gen : Nat)
    (live : (xs.filterMap Sum.getRight?).Perm (List.replicate 81 (words (M))).flatten)
    (ordinary : ((xs.filterMap Sum.getLeft?).map Port.Box.fee).sum ≤ a*scanFee u 0)
    (early : ((xs.filterMap Sum.getLeft?).map (fun b => b.cost 1 (Rate0))).sum ≤ (Early))
    (kernel : ∀ src l d k, d<2^(2*(G)) → k<(Bank) →
      xs.foldl (fun y s => execute inv u large s y) src l d k =
        Window.kernel (inv.inv 1) (G) (fun j => src l j k) d)
    (setup : gen ≤ 77952*(a+1)*2^(2*(G))) :
    ∃ b : (J), Nonempty (Meter.Supply (inv.inv 1) u (G) (a+1) gen b) := by
  obtain ⟨b,act,scan,call⟩ := mount inv u large xs a live ordinary early
  refine ⟨b,⟨⟨(M),(B),304,(Base),(Fit),rfl,by decide,Meter.tableRoom (Nat.le_refl _),
    fun src l d k hd hk => (act src l d k hd hk).trans (kernel src l d k hd hk),
    keyFee u large,fun i hi j _ => actual u large i hi j,call,
    (fun _ => (a+1)*scanFee u 0),1+(Over),Nat.le_refl _,?_,scan,setup⟩⟩⟩
  intro i _
  refine ⟨Series.density 0,Series.positive 0,?_⟩
  unfold scanFee
  rw [Nat.mul_left_comm,←Nat.mul_assoc (a+1)]
  exact Nat.le_refl _

#print axioms supplyFromScript
end EntryClock.Instance.Copies.Serial
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)

def trackBits := 2^h*(1+v.bits)
def unpackStrip (z : v.Strip) : Bits.Word × Reg :=
  (fun i => (z i).1, fun i => (z i).2.val)

def physicalSlot (high : Nat) (z : v.Strip) :=
  high*(fixedChart v h).size + ((fixedChart v h).rank (unpackStrip v z)).val

theorem trackSize (hp : 0<v.b) :
    (fixedChart v h).size = 2^trackBits v h := by
  change (Codec.word (2^h)).size*(Codec.regs (2^h) (Raw.width v.bits)).size = _
  simp only [Codec.word,Codec.regs,Codec.bank_size]
  change 2^(2^h)*(2^(4*Raw.width v.bits))^(2^h) = _
  rw [v.exactNibble hp,←Nat.pow_mul,←Nat.pow_add,trackBits,Nat.mul_add,Nat.mul_one,Nat.mul_comm v.bits]

theorem trackBudget {u : Nat} (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) :
    4*trackBits v (Meter.height u v.m v.b) ≤ Meter.g u := by
  obtain ⟨_,_,wide,_,_,geo⟩ := Meter.geometry v.large lo eq
  have tiny := privateBits v
  rw [v.exactNibble (by have := v.large;omega)] at tiny
  rw [trackBits,Nat.mul_left_comm,←geo,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (by omega : 4*(1+v.bits) ≤ Meter.size v.m v.b*32) (Nat.mul_le_mul_left _ wide)

local notation "A" => fixedChart v h
local notation "Z" => (fun _ _ : Nat => false)
theorem stripRead (z : v.Strip) : v.extract ((Z),unpackStrip v z) = z := by
  funext i
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt (z i).2.isLt))

theorem stripWrite (z y : v.Strip) :
    (v.embed ((Z),unpackStrip v z) y).2 = unpackStrip v y := by
  refine Prod.ext rfl ?_
  funext i
  change (z i).2.val / 2^v.bits * 2^v.bits + (y i).2.val = (y i).2.val
  rw [Nat.div_eq_of_lt (z i).2.isLt,Nat.zero_mul,Nat.zero_add]
#print axioms trackSize
#print axioms trackBudget
#print axioms stripRead
#print axioms stripWrite
theorem slotFits {g high : Nat} (hp : 0<v.b) (room : trackBits v h ≤ g)
    (fit : high<2^(g-trackBits v h)) (z : v.Strip) : physicalSlot v h high z < 2^g := by
  have e := Port.below fit ((A).rank (unpackStrip v z)).isLt
  rw [show 2^(g-trackBits v h)*(A).size=2^g by
    rw [trackSize v h hp,←Nat.pow_add,Nat.sub_add_cancel room]] at e
  exact e

end EntryClock.Instance.Copies
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
set_option synthInstance.maxSize 512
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
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Net" => network (V) (G) (W) 0 0 (Room)
local notation "Homes" => leaves [] (H)

set_option maxHeartbeats 900000
local notation "T" => baseAux (W) 0 0
local notation "QS" => plans u large low
local notation "Run" => Serial.indexed (QS) 0
local notation "Read" => projectBank (V) (H) (G) (T)
open Graph.Signed.Stationary.Grid.Wire
local notation "N" => Meter.lastIndex (M) (B)+1

local notation "F" => fixedChart (V) (H)
local notation "T0" => trackBits (V) (H)
local notation "Slot" => physicalSlot (V) (H)


theorem readStrip (src : Port.Bank K) (l d high : Nat) (z : (V).Strip)
    (ok : (F).ok (unpackStrip (V) z)) :
    idealBranch inv u large low src l d ((Slot) high z) =
      ((List.range' 0 (2^(H))).foldr (homeStep (V) (Room))
        (fun y i => src l i ((Slot) high y))) z d := by
  unfold idealBranch physicalSlot
  simp only [Port.div_at _ ((F).rank (unpackStrip (V) z)).isLt,
    Port.mod_at _ ((F).rank (unpackStrip (V) z)).isLt,(F).read_rank _ ok,stripWrite,stripRead]

#print axioms slotFits
#print axioms readStrip



theorem paidStrip :
    4*(T0) ≤ (G) ∧ ∃ box : Port.Box K (2*(G)) (2^(G)) (G),
    (∀ src l d high z, d<2^(2*(G)) → high<2^((G)-(T0)) → (F).ok (unpackStrip (V) z) →
      box.eval (inv.inv 1) src l d ((Slot) high z) =
        ((List.range' 0 (2^(H))).foldr (homeStep (V) (Room))
          (fun y i => src l i ((Slot) high y))) z d) ∧
    box.fee ≤ Series.span (Serial.scanFee u) 0 (QS).length ∧
    box.cost 1 (Meter.cost 10000) ≤
      Series.span (Serial.keyFee u large (Forest.lastLow low (M))) 0 (N) := by
  have cap : 4*(T0) ≤ (G) := trackBudget (V) (Fit) rfl
  obtain ⟨box,act,s,c⟩ := paidHomeFold inv u large low
  refine ⟨cap,box,?_,s,c⟩
  intro src l d high z hd hh ok
  exact (act src l d _ hd (slotFits (V) (H) (Pos)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<4)) cap) hh z)).trans
      (readStrip inv u large low src l d high z ok)

#print axioms paidStrip
end EntryClock.Instance.Copies
end
