import Submission.HalitZiyaKARTAL_14_PageRanksAndOccupiedLayouts




section

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
def Builder (s : Meter K) (D : View K X m) (a : Op K X) (u r : Nat) :=
  {B : Port.Box K s.k m s.g // embeds s.c D B a ∧ B.fee≤u ∧ B.cost s.J s.rate≤r}
def RouteBuilder (s : Meter K) (D : View K X m) (E : View K X n) (a : Op K X) (u r : Nat) :=
  ∀ i, {rs : List (Port.Row K) // bill (scans 1) rs≤u ∧ bill (price s.J s.rate) rs≤r ∧
    ∀ fr : Frame K, fr.p=i → (0<m → fr.s fr.p=m) →
      let z := move s.c fr rs
      Good s.g (2^s.k) rs fr.p fr.s ∧ (0<n → z.s z.p=n) ∧
        ∀ x, D.rep (fr.data fr.p) x → E.rep (z.data z.p) (fun l => a.app (x l))}
def RouteBuilder.thenOp (h : RouteBuilder s D E a u r) (j : RouteBuilder s E F b v t) :
    RouteBuilder s D F (b*a) (u+v) (r+t) := by
  intro i
  obtain ⟨rs,x,y,hr⟩ := h i
  obtain ⟨ts,z,w,ht⟩ := j (i+rs.length)
  refine ⟨rs++ts,by rw [Graph.Signed.Keys.append_bill];exact Nat.add_le_add x z,by rw [Graph.Signed.Keys.append_bill];exact Nat.add_le_add y w,?_⟩
  intro fr e hs
  subst i
  obtain ⟨g1,h1,a1⟩ := hr fr rfl hs
  obtain ⟨g2,h2,a2⟩ := ht (move s.c fr rs) rfl h1
  simp only [compose]
  exact ⟨append_good g1 g2,h2,fun f q => a2 _ (a1 f q)⟩
def Builder.routeOp (h : Builder s D a u r) (st : stable D) : RouteBuilder s D D a u r := by
  obtain ⟨B,e,x,y⟩ := h
  intro i
  have j := launchBill B i s.J s.rate
  refine ⟨launch B i,Nat.le_trans j.1 x,Nat.le_trans j.2 y,?_⟩
  intro fr eq hs
  subst i
  have w := launchGood B s.c fr hs
  exact ⟨w.1,w.2,fun f p => st (e f _ p) (fun l d i hi => (launchRead B s.c fr l d i hi).symm)⟩
def RouteBuilder.fits (h : RouteBuilder s D D a u r) (pos : 0<m) : Builder s D a u r := by
  obtain ⟨rs,x,y,hr⟩ := h 0
  have w (src : Port.Bank K) := hr (base m src) rfl (fun _ => rfl)
  have z := w (fun _ _ _ => 0)
  refine ⟨⟨rs,z.1,by simpa only [move,base,Nat.zero_add] using z.2.1 pos⟩,?_,x,y⟩
  intro f src h
  simpa only [move,base,Nat.zero_add,Port.Box.eval] using (w src).2.2 f h
#print axioms RouteBuilder.fits
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
def Builder.bound (h : Builder s D a u r) (hu : u≤v) (hr : r≤t) : Builder s D a v t := by
  obtain ⟨B,e,x,y⟩ := h
  exact ⟨B,e,Nat.le_trans x hu,Nat.le_trans y hr⟩
def Builder.add (h : Builder s D a u r) (j : Builder s D b v t) (pos : 0<m) :
    Builder s D (a+b) (u+v+3*m) (r+t) := by
  obtain ⟨A,e,x,y⟩ := h
  obtain ⟨B,f,z,w⟩ := j
  have u := togetherBill pos A B s.J s.rate
  exact ⟨together A B,collect e f,u.1 ▸ Nat.add_le_add_right (Nat.add_le_add x z) _,
    u.2 ▸ Nat.add_le_add y w⟩
def Builder.blank (e : emptyRead D) (no : ¬0<m) : Builder s D a u r :=
  ⟨Port.Box.skip,fun _ _ _ => e (Nat.eq_zero_of_not_pos no) _ _,Nat.zero_le _,Nat.zero_le _⟩
def Builder.zero (e : emptyRead D) (z : zeros D) : Builder s D 0 m 0 := by
  if pos : 0<m then
    let B : Port.Box K s.k m s.g :=
      ⟨[zeroRow pos],⟨⟨.inl rfl,fun _ _ _ h => False.elim (List.not_mem_nil h)⟩,trivial⟩,
       by simp only [finalSize,put,List.length_singleton,ite_true,zeroRow]⟩
    refine ⟨B,?_,?_,?_⟩
    · intro x y _
      simp only [B,Port.Box.eval,List.length_singleton,Port.newest]
      have he : (zeroRow pos).eval (Window.arithmetic s.c) (fun _ => y) = fun _ _ _ => 0 := by
        funext h d i; simp only [zeroRow,Row.eval,ite_true,sumEdges,Window.arithmetic]
      have z0 : (fun l => (0:Op K X).app (x l)) = fun _ _ => 0 := by funext l i;rw [Op.zero_apply]
      rw [he,z0]; exact z
    · simp [B,Port.Box.fee,bill,scans,Row.count,zeroRow,total_const]
    · simp [B,Port.Box.cost,bill,price,zeroRow]
  else exact Builder.blank e pos
variable {I : Type}
#print axioms Builder.zero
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
local notation "A0" => v.barrier low n
variable {ell : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (j t k : Fin ell)
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
variable (f : Family v S) (ok : Portal.Agree f (v.network g0 w (256*q.D) (delay q) fit)) (b : CutAt)
local notation "Xsum" => fullBand (v.outerTerm q fit low h n cut d p)
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
variable (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g0)
    (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars K)

local notation "C0" => (0:Nat)
local notation "R0" => usedRadius h n (C0)
local notation "Obs" => v.readView q h n (w:=w) low (R0) (2*g0)
local notation "Pair" => v.duet q (A0) fit cut d h n room useRow z s low (C0) ell
local notation "M0" => Codec.size (All)*Route.size (AL) (v.retained low h n (R0))
local notation "Ext" => ell*(Codec.size (shortChart q)*(M0))

variable (hc : s.c=v.half) (hg : 0<h) (hel : 0<ell)
local notation "Ord" => v.uncutOrdinaryBox q fit low h n cut d room useRow z s hc hg hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok
variable (origin : Nat → Space S)
local notation "LV" => v.labelView q low h n p (R0) origin g0
local notation "Pitch" => Codec.size (shortChart q)*(M0)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)

variable (inv : Division K) (J : Nat) (rate : Nat → Nat)
local notation "P" => Ribbon.shortHorner inv (Port.Box.pinCalls (Ord) (fun t => t/(Pitch)) ell) 0 (2^h)
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
local notation "Allowance" => v.labelAllowance q (A0) fit cut d h n room useRow z s low
variable (lo : 2^(8*v.m) ≤ v.b)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))

local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))

local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)
variable (Q : Nat)
local notation "R" => Meter.window Q (Series.density n)



set_option maxHeartbeats 520000 in
def explicitUncut (cap : (Series.density n)^2*ell^4 ≤ Q) (small : (2^h)^4 ≤ Q) :
    { prog : Port.Box K (2*g0) (Ext) g0 //
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      prog.fee ≤ (R)*((LocalFee)+9*(Ref)) ∧ prog.cost J rate ≤ (R)*(Calls) } := by
  have a := v.uncutHorner q fit low h n cut d p space size f ok room useRow z s
    hc hg hel origin hp zero inv J rate cap small
  have fee := v.uncutPhysicalScans q fit low h n cut d space size room useRow z s
    hc hg hel lo high big len bd
  have cost := v.uncutPhysicalChildren q fit low h n cut d space size room useRow z s
    hc hg hel J rate lo high big len bd
  have r : (R0) = 0 := by simp [usedRadius]
  have out : (Den)=1 := by rw [unitsOut,ite_eq_left r]
  have inn : (Num)=1 := by rw [unitsIn,ite_eq_left r]
  rw [out,inn,Nat.mul_one,Nat.mul_one] at fee cost
  have sizeBound : (Ext) ≤ (Ref) := by
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    unfold Route.size indices
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
  exact ⟨(P),a.1,Nat.le_trans a.2.1 (Nat.mul_le_mul_left _
    (Nat.add_le_add fee (Nat.mul_le_mul_left _ sizeBound))),Nat.le_trans a.2.2 (Nat.mul_le_mul_left _ cost)⟩
#print axioms explicitUncut
end EntryClock.Instance
end


section
namespace EntryClock.Ascent.Global
open Lean.Grind PaperCompact
variable {K : Type} [CommRing K]
abbrev Plan (K : Type) (w : Nat) := Port.Box K (2*w) (2^w) w


def threshold (a : Nat) := 2^(2^a)
def cutoff := threshold (2^80)
def generate (w : Nat) := 77952*379*2^(2*w)
def constant := 2*(77952*379)+5*(cutoff+1)

theorem thresholdLarge {a j : Nat} (h : threshold a ≤ 2^j) : a ≤ Rate.lg j := by
  have e := (Nat.pow_le_pow_iff_right (show 1<2 by decide)).mp h
  have z := Rate.lg_mono e
  rwa [Rate.lg_pow] at z

def Pointwise (inv : Division K) : Prop :=
  ∀ u : Nat, 2^80 ≤ Rate.lg u →
    ∃ b : Plan K (Meter.g u),
      Nonempty (Meter.Supply (inv.inv 1) u (Meter.g u) 379 (generate (Meter.g u)) b)



structure Builder (inv : Division K) where
  make : ∀ j : Nat, 2^80 ≤ Rate.lg j → Plan K (2^j)
  valid : ∀ j h, Nonempty (Meter.Supply (inv.inv 1) j (2^j) 379
      (generate (2^j)) (make j h))

variable (inv : Division K)
noncomputable def select (sup : Pointwise inv) : Builder inv where
  make j h := Classical.choose (sup j h)
  valid j h := Classical.choose_spec (sup j h)

namespace Builder
variable {inv : Division K} (b : Builder inv)

def relocate {j w : Nat} (e : 2^j=w) (x : Plan K (2^j)) : Plan K w := e ▸ x



def program (w : Nat) : Plan K w :=
  if h : cutoff≤w ∧ 2^w.log2 = w then
    relocate h.2 (b.make w.log2 (thresholdLarge (h.2.symm ▸ h.1)))
  else Port.Box.chain []

theorem programAt (j : Nat) (h : cutoff ≤ 2^j) :
    b.program (2^j) = b.make j (thresholdLarge h) := by
  have z : 2^(2^j).log2 = 2^j := by rw [Nat.log2_two_pow]
  rw [program,dite_eq_left (And.intro h z)]
  have substAt (i : Nat) (e : 2^i = 2^j) (p : 2^80 ≤ Rate.lg i) :
      relocate e (b.make i p) = b.make j (thresholdLarge h) := by
    have k := (Nat.pow_right_inj (show 1<2 by decide)).mp e
    subst i
    rfl
  exact substAt _ _ _

noncomputable def large (j : Nat) (h : cutoff ≤ 2^j) :
    Meter.Supply (inv.inv 1) j (2^j) 379 (generate (2^j)) (b.program (2^j)) := by
  rw [programAt b j h]
  exact Classical.choice (b.valid j (thresholdLarge h))

end Builder

variable (sup : Pointwise inv)
noncomputable def program := (select inv sup).program
noncomputable def large (j : Nat) (h : cutoff ≤ 2^j) :
    Meter.Supply (inv.inv 1) j (2^j) 379 (generate (2^j)) (program inv sup (2^j)) :=
  (select inv sup).large j h

noncomputable def make (w : Nat) := Meter.emit (program inv sup w)
noncomputable def chosen := Rows.Raw.choose (inv.inv 1) cutoff (make inv sup)
noncomputable def setup := Rows.Raw.setup cutoff (make inv sup) generate

theorem family (w : Nat) (dy : Rows.dyadic w) :
    Rows.Correct (inv.inv 1) w (chosen inv sup w) ∧
    Rows.Budget w (2*(77952*379)+5*(cutoff+1)) (setup inv sup w) (Meter.cost 10000) (chosen inv sup w) :=
  Meter.supplyFamily (inv.inv 1) cutoff 379 id generate (program inv sup) (large inv sup) w dy

theorem paired (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer (inv.inv 1) w x (Rows.descend (chosen inv sup) fuel w x) ∧
    Rows.expense (chosen inv sup) (setup inv sup) fuel w x.size ≤
      4*Rows.overhead (2*(77952*379)+5*(cutoff+1))*(x.size*(w.sqrt*2^(56*Rate.star w))) :=
  Meter.paidOfSupply (inv.inv 1) cutoff 379 id generate (program inv sup) (large inv sup)
    w fuel dy room x pos mul

#print axioms Builder.programAt
#print axioms large
#print axioms family
#print axioms paired
end EntryClock.Ascent.Global
end


section
namespace EntryClock.Ascent.Global
open Lean.Grind Instance.Copies
variable (u : Nat)
def active := 2^(u - 2*Rate.lg u)
local notation "B" => Rate.lg u
local notation "Z" => 2^(B)
local notation "G" => Meter.g u
local notation "M" => active u

theorem fullWidth (big : 20≤B) : 10800*(B)<u :=
  Nat.lt_of_le_of_lt (Meter.stretch big) (Rate.lower u (B) rfl (by omega))

theorem activeExact (big : 20≤B) : (M)*((Z)*(Z)) = (G) := by
  have e := fullWidth u big
  rw [active,←Nat.pow_add,←Nat.pow_add,show u-2*(B)+((B)+(B))=u by omega]

theorem activeRoom {K : Type} [CommRing K] (v : Instance K)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) :
    4*trackBits v (Meter.height u v.m v.b) ≤ (M) := by
  have b : 20≤v.b := Nat.le_trans (by decide : 20 ≤ 2^5)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := v.large;omega)) lo)
  have geo := (Meter.geometry v.large lo eq).2.2.2.2.2
  have tiny := privateBits v
  rw [v.exactNibble (by omega)] at tiny
  have rate : 32*((Z)*(Z)) ≤ Meter.r v.b 10000 := by
    rw [show 32=2^5 by decide,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    : 0 < (Z)*(Z))
  rw [activeExact u (by omega),←geo,trackBits,Nat.mul_left_comm 4,Nat.mul_assoc,Nat.mul_assoc _ (Meter.size v.m v.b)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ Meter.size v.m v.b*32*((Z)*(Z)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = Meter.size v.m v.b*(32*((Z)*(Z))) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ rate

theorem absorbDegree (big : 20≤B) (c d : Nat) (hc : c≤Z) (hd : d≤Z) :
    c*(2^(M)+2)^d ≤ 2^(G) := by
  have p : 1 ≤ M := Nat.two_pow_pos _
  have z : 4 ≤ Z := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
  have fit : c+((M)+2)*d ≤ G := by
    rw [←activeExact u big,←Nat.mul_assoc]
    have e := Nat.mul_le_mul_left (M) z
    have w : 1+((M)+2) ≤ (M)*(Z) := by omega
    exact Nat.le_trans (Nat.add_le_add hc (Nat.mul_le_mul_left _ hd))
      (by rw [Nat.add_comm (Z),←Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega))
  have h : 2^(M)+2 ≤ 2^((M)+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    have := Nat.two_pow_pos (M)
    omega
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left h d)) ?_
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) fit



theorem paddedSetup (big : 20≤B) (c d total : Nat) (hc : c≤Z) (hd : d≤Z)
    (spent : total ≤ 2^(G)*(c*(2^(M)+2)^d)) :
    total ≤ 2^(2*(G)) := by
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.le_trans spent (Nat.mul_le_mul_left _ (absorbDegree u big c d hc hd))

#print axioms activeExact
#print axioms activeRoom
#print axioms absorbDegree
#print axioms paddedSetup
end EntryClock.Ascent.Global
end


section

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
variable {I : Type} {idx : X → I} (w : Mesh s idx)
def Mesh.Sender := ∀ (u v j : Filter I), Includes j u →
    RouteBuilder s (w.grid u) (w.grid v) ((Native.masks K idx).cut j) (2*w.width v) 0
variable (send : w.Sender)
include send
local notation "C" => Masks.cut (Native.masks K idx)
local notation "G" => Mesh.grid w
local notation "V" => Mesh.width w
variable {P Q T L R : Filter I}
def Mesh.makeThrough (hp : Includes L T) (hq : Includes R P)
    (ha : Builder s ((G) P) a u r) :
    Builder s ((G) T) ((C) R * a * (C) L) (u+2*((V) T+(V) P)) r := by
  if pos : 0<(V) T then
    have z := (((send T P L hp).thenOp (ha.routeOp (w.stableAt _))).thenOp (send P T R hq)).fits pos
    rw [←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  else exact Builder.blank (w.vacuous T) pos
def Mesh.makeCross (hp : Includes L T) (hq : Includes R Q)
    (ha : Builder s ((G) P) (freeze ((C) P) a) u r) (hb : Builder s ((G) Q) b v t) :
    Builder s ((G) T) ((C) R * b * freeze ((C) P) a * (C) L)
      (u+v+2*((V) T+(V) P+(V) Q)) (r+t) := by
  if pos : 0<(V) T then
    have q := ((send T P L hp).thenOp (ha.routeOp (w.stableAt _))).thenOp (send P Q P (fun _ e => e))
    have z := ((q.thenOp (hb.routeOp (w.stableAt _))).thenOp (send Q T R hq)).fits pos
    have idp : (C) P * freeze ((C) P) a = freeze ((C) P) a := by
      rw [freeze,←mul_assoc,←mul_assoc,(Native.nested K idx P P (fun _ e => e)).1]
    rw [←mul_assoc ((C) P),idp,←mul_assoc,←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  else exact Builder.blank (w.vacuous T) pos
def Mesh.makeDeep (hp : Includes L T) (hq : Includes L P)
    (ha : Builder s ((G) P) a u r) (hb : Builder s ((G) P) b v t) :
    Builder s ((G) T) ((C) L * b * a * (C) L)
      (u+v+2*((V) T+(V) P)) (r+t) := by
  if pos : 0<(V) T then
    have q := (send T P L hp).thenOp (ha.routeOp (w.stableAt _))
    have z := ((q.thenOp (hb.routeOp (w.stableAt _))).thenOp (send P T L hq)).fits pos
    rw [←mul_assoc,←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  else exact Builder.blank (w.vacuous T) pos
#print axioms Mesh.makeCross
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
variable {I : Type} {idx : X → I} (w : Mesh s idx)
variable (send : w.Sender)
include send
local notation "C" => Masks.cut (Native.masks K idx)
local notation "G" => Mesh.grid w
local notation "V" => Mesh.width w
local notation "M" => Native.masks K idx
variable {d : Nat} {x y z : I → Nat}
local notation "T" => gate x d
local notation "A" => gate y (mark d)
local notation "B" => gate z (mark d)
local notation "L" => branch x z d
local notation "R" => branch x y d
local notation "S" => shared x y z d
local notation "DL" => gate y (deeper d)
local notation "DR" => gate z (deeper d)
variable {U W : Op K X} {cL cR cA cB cX cY fL fR fA fB fX fY : Nat}
def Mesh.makeLevelbill (hd : 0<d) (sp : ∀ i, x i ≤ y i + z i)
    (left : Builder s ((G) (DL)) U cL fL)
    (right : Builder s ((G) (DR)) W cR fR)
    (ya : Builder s ((G) (A)) (freeze ((C) (A)) b) cA fA)
    (xb : Builder s ((G) (B)) (freeze ((C) (B)) a) cB fB)
    (yl : Builder s ((G) (DL)) (freeze ((C) (DL)) b) cX fX)
    (xr : Builder s ((G) (DR)) (freeze ((C) (DR)) a) cY fY) :
    Builder s ((G) (T)) (level (M) x y z d a b U W)
      (cL+cR+3*(cA+cB)+cX+cY+22*(V) (T)+2*(3*((V) (A)+(V) (B))+(V) (DL)+(V) (DR)))
      (fL+fR+3*(fA+fB)+fX+fY) := by
  if pos : 0<(V) (T) then
    have rev (i : I) : x i≤z i+y i := by rw [Nat.add_comm]; exact sp i
    have lt : Includes (L) (T) := fun _ h => (Bool.and_eq_true_iff.mp h).1
    have rt : Includes (R) (T) := fun _ h => (Bool.and_eq_true_iff.mp h).1
    have st : Includes (S) (T) := fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have sa : Includes (S) (A) := fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    have sb : Includes (S) (B) := fun _ h => (Bool.and_eq_true_iff.mp h).2
    have lsum : (C) (fun i => (L) i || (S) i) = (C) (L)+(C) (S) := by
      apply cutSum;intro i e;simp only [branch,miss,Bool.and_eq_true,Bool.not_eq_true'] at e
      simp [LocalProduct.shared,meet,e.2]
    have rsum : (C) (fun i => (R) i || (S) i) = (C) (R)+(C) (S) := by
      apply cutSum;intro i e;simp only [branch,miss,Bool.and_eq_true,Bool.not_eq_true'] at e
      simp [LocalProduct.shared,meet,e.2]
    have merge {i j u : Filter I} (e : Includes i u) (f : Includes j u) :
        Includes (fun k => i k || j k) u := by
      intro k g;exact (Bool.or_eq_true_iff.mp g).elim (e k) (f k)
    have a1 := w.makeDeep send lt (reaches sp) yl left
    have a2 := w.makeDeep send rt (reaches rev) xr right
    have a3 := w.makeCross send (merge lt st) (merge (own hd rev) sb) ya xb
    have a4 := w.makeCross send rt (merge (own hd sp) sa) xb ya
    have a5 := w.makeCross send st (own hd sp) xb ya
    rw [lsum,rsum] at a3
    rw [lsum] at a4
    have all := ((((a1.add a2 pos).add a3 pos).add a4 pos).add a5 pos)
    exact all.bound (by omega) (by omega)
  else exact Builder.blank (w.vacuous _) pos
#print axioms Mesh.makeLevelbill
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance.Copies.Serial
open Lean.Grind Graph Graph.Signed PhaseClock PaperCompact PaperCompact.Cross
open Port Port.Box
set_option synthInstance.maxSize 512
variable {K X I : Type} [CommRing K] {k m g : Nat}
    (c : K) (J : Nat) (rate : Nat → Nat)



def Checked (k m g : Nat) (c : K) (J : Nat) (rate : Nat → Nat)
    (read : X → Bank K) (run : X → X) (scan calls : Nat) :=
  {b : Box K k m g //
    (∀ x, Same k m (b.eval c (read x)) (read (run x))) ∧
    b.fee ≤ scan ∧ b.cost J rate ≤ calls}

variable (read : X → Bank K) (act : I → X → X) (scan calls : I → Nat)
local notation "Does" => Checked k m g c J rate read

def checkedSchedule (each : ∀ i, (Does) (act i) (scan i) (calls i)) :
    (xs : List I) → (Does) (fun x => xs.foldl (fun y i => act i y) x)
      (xs.map scan).sum (xs.map calls).sum
  | [] => ⟨skip,fun _ _ _ _ _ _ => rfl,Nat.le_refl _,Nat.le_refl _⟩
  | i::xs => by
    let a := each i
    let b := checkedSchedule each xs
    refine ⟨a.val.serial b.val,fun x => serial_with a.val b.val c
      (a.property.1 x) (b.property.1 (act i x)),?_,?_⟩
    · rw [serial_fee,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.property.2.1 b.property.2.1
    · rw [serial_cost,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.property.2.2 b.property.2.2

variable {S : Type} {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)
    (project : (Nat → Space S → K) → Bank K) (scans children : Nat × Plan → Nat)
local notation "Realizes" => Checked k m g c J rate project


def checkedPlans : (qs : List Plan) → (j : Nat) →
    (∀ i : Fin qs.length,
      (Realizes) (fun x l => (pageProduct (f.list qs[i.val] low h (j+i.val))).app (x l))
        (scans (j+i.val,qs[i.val])) (children (j+i.val,qs[i.val]))) →
    (Realizes) (fun x l => (f.applyAll low (Stationary.leaves [] h) qs j).app (x l))
      ((indexed qs j).map scans).sum ((indexed qs j).map children).sum
  | [], j, _ => by
    refine ⟨skip,?_,Nat.le_refl _,Nat.le_refl _⟩
    intro x
    have e : (fun l => (f.applyAll low (Stationary.leaves [] h) [] j).app (x l)) = x := by
      funext l t
      simp only [Family.applyAll,Op.one_apply]
    dsimp only
    rw [e]
    exact fun _ _ _ _ _ => rfl
  | q::qs,j,each => by
    let a := each 0
    let b := checkedPlans qs (j+1) (fun i => by
      have z := each i.succ
      simp only [Fin.val_succ,List.getElem_cons_succ,show j+(i.val+1)=j+1+i.val by omega] at z
      exact z)
    refine ⟨a.val.serial b.val,fun x => serial_with a.val b.val c
      (a.property.1 x) (b.property.1 _),?_,?_⟩
    · rw [serial_fee,indexed,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.property.2.1 b.property.2.1
    · rw [serial_cost,indexed,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.property.2.2 b.property.2.2

#print axioms checkedSchedule
#print axioms checkedPlans
end EntryClock.Instance.Copies.Serial
end


section
namespace EntryClock.Ascent.Global
open Lean.Grind PaperCompact


def limit (c d : Nat) := threshold (max (2^80) (max c d))

theorem thresholdMono {a b : Nat} (le : a ≤ b) : threshold a ≤ threshold b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le)

theorem after (c d : Nat) : cutoff ≤ limit c d :=
  thresholdMono (Nat.le_max_left (2^80) (max c d))

theorem generateCost {c d u total : Nat} (h : limit c d ≤ 2^u)
    (spent : total ≤ 2^(Meter.g u)*(c*(2^(active u)+2)^d)) :
    total ≤ generate (Meter.g u) := by
  have b := thresholdLarge (a:=max (2^80) (max c d)) h
  have e := Nat.le_trans b (Nat.le_of_lt Nat.lt_two_pow_self)
  have fit := paddedSetup u (by omega) c d total (by omega) (by omega) spent
  exact Nat.le_trans fit (Nat.le_mul_of_pos_left _ (by decide : 0 < 77952*379))

variable {K : Type} [CommRing K] {inv : Division K} (b : Builder inv)
variable (c d : Nat)
noncomputable def atLimit (j : Nat) (h : limit c d ≤ 2^j) :
    Meter.Supply (inv.inv 1) j (2^j) 379 (generate (2^j)) (b.program (2^j)) :=
  b.large j (Nat.le_trans (after c d) h)

def withLimit :=
  Rows.Raw.choose (inv.inv 1) (limit c d) (fun w => Meter.emit (b.program w))

def prepLimit :=
  Rows.Raw.setup (limit c d) (fun w => Meter.emit (b.program w)) generate

theorem paidLimit (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer (inv.inv 1) w x (Rows.descend (withLimit b c d) fuel w x) ∧
    Rows.expense (withLimit b c d) (prepLimit b c d) fuel w x.size ≤
      4*Rows.overhead (2*(77952*379)+5*(limit c d+1))*(x.size*(w.sqrt*2^(56*Rate.star w))) :=
  Meter.paidOfSupply (inv.inv 1) (limit c d) 379 id generate b.program (atLimit b c d)
    w fuel dy room x pos mul

#print axioms after
#print axioms generateCost
#print axioms atLimit
#print axioms paidLimit
end EntryClock.Ascent.Global
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary.Grid
open PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X I : Type} [CommRing K] {s : Meter K} {idx : X → I}
variable {n scan child : Nat} {D : View K X n} {H : Filter I} {A : Op K X}
namespace Frozen
variable (f : Frozen s idx H D A scan child)
local notation "Cut" => Masks.cut (Native.masks K idx) H
local notation "Op0" => freeze (Cut) A
local notation "Copy" => pick f.reorder f.m

include f in
def builder : Builder s D (Op0) ((scan+4)*n) (child*n) := by
  have eq : f.L*f.m=n := f.count.symm.trans (f.reorder.equal.symm.trans f.width)
  have a := Nat.mul_le_mul_left f.L f.fee
  have b := Nat.mul_le_mul_left f.L f.costs
  rw [Nat.mul_left_comm,eq] at a b
  refine ⟨f.run,f.executes,?_,?_⟩
  · rw [f.charges.1,Nat.add_mul]; omega
  · rw [f.charges.2]; exact b
end Frozen
#print axioms Frozen.builder
end EntryClock.Instance.Ribbon
namespace EntryClock.Instance.Ribbon
variable {K X : Type} [Lean.Grind.CommRing K]
def Builder.castView {m n : Nat} {s : Meter K} {a : Graph.Op K X} {u r : Nat}
    {D : View K X m} {E : View K X n} (e : m=n) (v : HEq D E) (h : Builder s D a u r) :
    Builder s E a u r := by
  subst n
  rw [←eq_of_heq v]
  exact h
end EntryClock.Instance.Ribbon
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Shared Port
open Graph.Signed.Stationary Graph.Signed.Stationary.Route KeySpace EntryClock.Contact KeySpace.Contact
open PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (h : Nat) {w ell : Nat}
variable (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (origin : Nat → Space S)
variable (g : Nat) (U V T : Control → Bool)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Len" => Route.size (AL)
local notation "Wid" => v.maskedWidth q h w ell
local notation "Idx" => fun i : Space S => Graph.Signed.index (Prod.fst i)
local notation "View" => v.maskView q h p origin g
variable (he : 0<ell)
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
variable (J : Nat) (rate : Nat → Nat)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate

include hp zero he in
def buildSend (inc : Includes T U) :
    Ribbon.RouteBuilder (Pay) ((View) U) ((View) V)
      ((Native.masks K (Idx)).cut T) (2*((Wid) V)) 0 := by
  intro i
  have b := v.maskBill q h (w:=w) U V T he i J rate
  refine ⟨v.maskMove q h U V T w he i,b.1,Nat.le_of_eq b.2,?_⟩
  intro r eq sz
  subst i
  have m := v.maskGood q h (w:=w) U V T he r.p c r g (2*g)
    (fun pos => ⟨Nat.le_refl _,sz pos⟩)
  refine ⟨m.1,m.2,?_⟩
  intro x ha j z hz u hu b ok kept l row bound
  rw [v.maskRead q h U V T he r.p c r inc l row j z hz u hu b ok kept]
  simp only [Native.masks,Native.read,v.replaceInput q h p j hp _ (zero l) b ok z u row]
  split
  · next h0 => exact ha j z hz u hu b ok (inc _ h0) l row bound
  · rfl
#print axioms buildSend
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies.Serial
open Lean.Grind PaperCompact Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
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


def HomeSource :=
  ∀ low, Checked (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Rate0) id
    (idealBranch inv u large low) (costScan u large low) (costChild u large low)

variable (source : HomeSource inv u large)

def checkedScript (xs : List (Stage)) :
    Checked (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Rate0) id
      (fun src => xs.foldl (fun y s => execute inv u large s y) src)
      ((xs.map (Sum.elim Port.Box.fee (costScan u large))).sum)
      ((xs.map (Sum.elim (fun b => b.cost 1 (Rate0)) (costChild u large))).sum) := by
  refine checkedSchedule (inv.inv 1) 1 (Rate0) id (execute inv u large) _ _ ?_ xs
  intro s
  cases s with
  | inl b => exact ⟨b,fun _ _ _ _ _ _ => rfl,Nat.le_refl _,Nat.le_refl _⟩
  | inr low => exact source low
#print axioms checkedScript
local notation "Over" => 81*3^(M)*(N)
local notation "Bank" => 2^(G)
local notation "Early" => (Bank)*Meter.early 10000 56 (G) (W) (M)
local notation "Keys" => Meter.allKey (keyFee u large) (fun _ => Meter.lastIndex (M) (B)) (M)


def checkedMount (xs : List (Stage)) (a : Nat)
    (live : (xs.filterMap Sum.getRight?).Perm (List.replicate 81 (words (M))).flatten)
    (ordinary : ((xs.filterMap Sum.getLeft?).map Port.Box.fee).sum ≤ a*scanFee u 0)
    (early : ((xs.filterMap Sum.getLeft?).map (fun b => b.cost 1 (Rate0))).sum ≤ (Early)) :
    Checked (2*(G)) (Bank) (G) (inv.inv 1) 1 (Rate0) id
      (fun src => xs.foldl (fun y s => execute inv u large s y) src)
      (Series.span (fun _ => (a+1)*scanFee u 0) 0 (1+(Over))) ((Early)+(Keys)) := by
  let ⟨b,act,scans,calls⟩ := checkedScript inv u large source xs
  refine ⟨b,act,?_,?_⟩
  · rw [separate,sumPerm live,manyCopies] at scans
    refine Nat.le_trans scans (Nat.le_trans (Nat.add_le_add ordinary (allScans u large).2.2) ?_)
    rw [spanConstant,spanConstant,Nat.add_mul 1,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · rw [separate,sumPerm live,manyCopies] at calls
    rw [←allCalls u large]
    exact Nat.le_trans calls (Nat.add_le_add early (Nat.le_refl _))
#print axioms checkedMount




def checkedSupply (xs : List (Stage)) (a gen : Nat)
    (live : (xs.filterMap Sum.getRight?).Perm (List.replicate 81 (words (M))).flatten)
    (ordinary : ((xs.filterMap Sum.getLeft?).map Port.Box.fee).sum ≤ a*scanFee u 0)
    (early : ((xs.filterMap Sum.getLeft?).map (fun b => b.cost 1 (Rate0))).sum ≤ (Early))
    (kernel : ∀ src l d k, d<2^(2*(G)) → k<(Bank) →
      xs.foldl (fun y s => execute inv u large s y) src l d k =
        Window.kernel (inv.inv 1) (G) (fun j => src l j k) d)
    (setup : gen ≤ 77952*(a+1)*2^(2*(G))) :
    {b : (J) // Nonempty (Meter.Supply (inv.inv 1) u (G) (a+1) gen b)} := by
  let ⟨b,act,scan,call⟩ := checkedMount inv u large source xs a live ordinary early
  refine ⟨b,⟨⟨(M),(B),304,(Base),(Fit),rfl,by decide,Meter.tableRoom (Nat.le_refl _),
    fun src l d k hd hk => (act src l d k hd hk).trans (kernel src l d k hd hk),
    keyFee u large,fun i hi j _ => actual u large i hi j,call,
    (fun _ => (a+1)*scanFee u 0),1+(Over),Nat.le_refl _,?_,scan,setup⟩⟩⟩
  intro i _
  refine ⟨Series.density 0,Series.positive 0,?_⟩
  unfold scanFee
  rw [Nat.mul_left_comm,←Nat.mul_assoc (a+1)]
  exact Nat.le_refl _

#print axioms checkedSupply
end EntryClock.Instance.Copies.Serial
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X I : Type} [CommRing K] {s : Meter K} {idx : X → I} {scan child : Nat}
variable (w : Mesh s idx) (a0 : LocalProduct.Bank (Native.masks K idx))
local notation "CW" => Masks.cut (Native.masks K idx)
local notation "G" => Mesh.grid w
local notation "VW" => Mesh.width w
local notation "Vol" => Mesh.volume w a0



def Mesh.PlansData (R scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →
    7≤j → 32*R≤2^j → 242≤R*2^j →
    ∀ (b : Bool) d, 3≤d → d≤2^(j+1) →
    16^3*R^2*2^(j+1) ≤ d^3 → 484*2^(j+1) ≤ R*d^2 →
    ∀ z, z=LocalProduct.mark d ∨ z=deeper d →
      let U := gate (a0.load (b::p)) z
      0<w.width U → (Frozen s idx U (w.grid U) (a0.call ((!b)::p)) scan child)

variable (send : w.Sender)
include send
def Mesh.buildTail {R depth : Nat} (hd : a0.Sound depth)
    (plans : w.PlansData a0 R scan child depth)
    (hr : 0<R) (p : Path) (d j : Nat) (dep : p.length+j=depth)
    (room : 16^3*R^2*2^j ≤ d^3) (base : 484*2^j ≤ R*d^2) :
    let P := gate (a0.load p) d
    Builder s ((G) P) (a0.run p d j) (22*(VW) P+(scan+4+24)*(Vol) p d j) (child*(Vol) p d j) := by
  have empty (p : Path) d :
      Builder s ((G) (gate (a0.load p) d)) 0 ((VW) (gate (a0.load p) d)) 0 :=
    Builder.zero (w.vacuous _) (w.zerosAt _)
  induction j generalizing p d with
  | zero =>
    rw [LocalProduct.Bank.run]; exact (empty p d).bound (by omega) (Nat.zero_le _)
  | succ j ih =>
    rw [LocalProduct.Bank.run]
    split
    · exact (empty p d).bound (by omega) (Nat.zero_le _)
    · next h =>
      have three := roomThree room hr
      have pos : 0<d := by omega
      have small : d≤2^(j+1) := by omega
      have rich := childDensity room small
      have many := childSize base small
      have high := childHeight rich many
      have lower : 16^3*R^2*2^j ≤ (deeper d)^3 := by
        apply descend d _ _ pos
        rw [Nat.mul_comm 2 (2^j), ←Nat.pow_succ]
        exact room
      have recu (b : Bool) := ih (b::p) (deeper d) (by simp only [List.length_cons];omega)
        lower (descendSquare pos base)
      have z (b : Bool) (u : Nat) (sel : u=mark d ∨ u=deeper d) :
          let H := gate (a0.load (b::p)) u
          Builder s ((G) H) (freeze ((CW) H) (a0.call ((!b)::p))) ((scan+4)*(VW) H) (child*(VW) H) := by
        intro H
        if live : 0<w.width H then
          let f := plans p j dep high rich many b d three small room base u sel live
          exact f.builder
        else exact Builder.blank (w.vacuous H) live
      have e := w.makeLevelbill send pos (hd.triangle p (by omega))
        (recu false) (recu true)
        (z false _ (.inl rfl))
        (z true _ (.inl rfl))
        (z false _ (.inr rfl))
        (z true _ (.inr rfl))
      simp only [Bool.not_true,Bool.not_false] at e
      simp only [Mesh.volume,LocalProduct.cost,ite_eq_right h,localFee,Mesh.sizes] at e ⊢
      refine e.bound ?_ ?_
      all_goals
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm scan 3,Nat.mul_left_comm child 3]
        omega
variable (xs : List I) (copies : Nat)
  (width : ∀ u, w.width u ≤ copies*(xs.filter u).length)

include width in
def Mesh.buildRoot {R d k V : Nat} (cap : copies*xs.length≤V)
    (sound : a0.Sound k) (plans : w.PlansData a0 R scan child k)
    (grades : a0.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hr : 0<R) (base : 484*2^k ≤ R*d^2) :
    let z := w.volume a0 [] d k
    {_body : Builder s (w.grid (fun _ => true)) (a0.run [] d k)
      (scan*z+32*V) (child*z) // 48*z ≤ V} := by
  let z := w.volume a0 [] d k
  have three := roomThree room hr
  have hd : 0<d := by omega
  have small : 48*z ≤ V := by
    have a := Nat.mul_le_mul_left 48 (w.scaleVolume a0 xs copies width [] d k)
    rw [Nat.mul_left_comm] at a
    exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left copies
      (LocalProduct.volume grades room hd hr base)) cap)
  have bound (u : Filter I) : w.width u ≤ V :=
    Nat.le_trans (width u) (Nat.le_trans (Nat.mul_le_mul_left copies (List.length_filter_le _ _)) cap)
  have req : 2*2^k ≤ d^3 := Nat.le_trans (Nat.mul_le_mul_right _
    (show 2 ≤ 16^3*R^2 from Nat.le_trans (show 2 ≤ 16^3*1 by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_pos hr)))) room
  let P := gate (a0.load []) d
  let C := (Native.masks K idx).cut P
  have fix : C*(a0.run [] d k)*C = a0.run [] d k := by
    have f : C*C=C := (Native.nested K idx P P (fun _ h => h)).1
    rw [LocalProduct.Bank.correct (p:=[]) sound (Native.nested K idx) (Nat.zero_add k) hd req]
    change C*(C*a0.call []*C)*C=C*a0.call []*C
    rw [←mul_assoc,←mul_assoc,f,mul_assoc _ C C,f]
  have e := w.buildTail a0 send sound plans hr [] d k (Nat.zero_add _) room base
  have y := w.makeThrough send (T:=fun _ => true) (L:=P) (R:=P) (fun _ _ => rfl) (fun _ h => h) e
  refine ⟨?_,small⟩
  change Builder s _ (C*(a0.run [] d k)*C)
    (22*w.width P+(scan+4+24)*z+2*(w.width (fun _ => true)+w.width P)) (child*z) at y
  rw [fix,Nat.add_mul,Nat.add_mul (scan)] at y
  unfold z at y small
  exact y.bound (by have t := bound P; have u := bound (fun _ => true); omega) (Nat.le_refl _)

#print axioms Mesh.buildTail
#print axioms Mesh.buildRoot
end EntryClock.Instance.Ribbon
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

def PackedHeight (g j : Nat) :=
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  let start := usedRadius j n (0-(ell-1))
  { prog : Port.Box K (2*g) (v.area q low j n start w ell) g //
    Ribbon.embeds c (v.labelView q low j n p start origin g) prog
      (pageProduct (f.list q low j n)) ∧
    priced prog J rate (192*R*(2^(160+697*q.b)*ref+16*ref))
      (192*R*(16*Shared.ticks q*304*(J*ref*rate w)))}
end EntryClock.Instance.Copies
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

def HeightData :=
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan (W) mem)
    PackedHeight v q low n p origin v.half 1 (Meter.cost 10000) (F) (R) (G) (H)
#print axioms HeightData
#print axioms PackedHeight
end EntryClock.Instance.Copies
end


section
namespace Meter
theorem linearBill {x s m b a bits : Nat}
    (geom : homes s m b*size m b*r b 10000=g s)
    (work : x^2 ≤ (a*2^bits*(2^b)^(4660+2))^2*homes s m b) :
    x ≤ a*2^(bits+s) := by
  have sq : ((2^b)^(4660+2))^2 ≤ r b 10000 := by
    rw [← Nat.pow_mul 2 b (4660+2), ← Nat.pow_mul 2 (b*(4660+2)) 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have aux {i j k l : Nat} (le : i ≤ j) (pos : 0 < k) : i*l ≤ l*k*j := by
    rw [Nat.mul_comm i]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ pos) le
  have pos : 0 < size m b := Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have avail := Nat.le_trans (aux (l:=homes s m b) sq pos) (Nat.le_of_eq geom)
  have total : x^2 ≤ (a*2^(bits+s))^2 := by
    calc
      _ ≤ _ := work
      _ = (a*2^bits)^2*(((2^b)^(4660+2))^2*homes s m b) := by
        rw [Nat.mul_pow (a*2^bits), Nat.mul_assoc]
      _ ≤ (a*2^bits)^2*g s := Nat.mul_le_mul_left _ avail
      _ = a^2*2^(bits*2+s) := by rw [Nat.mul_pow a, Nat.mul_assoc, Nat.pow_add, Nat.pow_mul]
      _ ≤ a^2*2^((bits+s)*2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [Nat.mul_pow a, Nat.pow_mul]
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide)) total)

variable {K : Type} [Lean.Grind.CommRing K] {half : K} {s bits a gen : Nat}
    {p : Port.Box K (2*g s) (2^bits) (g s)}

theorem Supply.compact (u : Supply half s bits a gen p) :
    Port.bill (Port.scans 1) (emit p).rows ≤ 77952*a*2^bits*g s := by
  obtain ⟨fit,_,_,_,_,geom⟩ := geometry u.low u.scale u.eq
  have subtotal := ordinaryOfBounds fit u.count u.scans u.block u.work
  have h := linearBill (m:=u.m) (b:=u.b) geom subtotal
  rw [Nat.pow_add,←Nat.mul_assoc] at h
  exact Nat.le_trans (Nat.le_of_eq (p.place_fee 0 0)) h

#print axioms linearBill
#print axioms Supply.compact
end Meter
namespace EntryClock.Ascent.Global
theorem wide {s : Nat} (big : 20≤Rate.lg s) : Meter.g s ≤ 2^(active s) := by
  have l := fullWidth s big
  have q := (Rate.above s (Rate.lg s)).mp (Nat.le_refl _)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans q
    (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms wide
end EntryClock.Ascent.Global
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
include hp zero hel in
def buildCenter :
    {bodies : Port.Box K (2*g0) (FullSize) g0 × Port.Box K (2*g0) (FullSize) g0 //
      let A := bodies.1
      let B' := bodies.2

      Ribbon.embeds s.c (LV) A (Win).M ∧
      Ribbon.embeds s.c (LV) B' (1-(Win).M) ∧
      A.fee=2*(FullSize) ∧ B'.fee=2*(FullSize) ∧
      ∀ J rate, A.cost J rate=0 ∧ B'.cost J rate=0} := by
  have size0 := v.occupiedPositive q (w:=w) low h n hel
  have hn : 0<(Len0) := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left size0))
  let I := v.centralFlag low h n
  let run := v.residentTest q low h n (Zero0) hel hn (w:=w) g0
  have bill (a : Control → Bool) : (run a).fee=2*(FullSize) ∧ ∀ J rate, (run a).cost J rate=0 := by
    unfold run residentTest Port.Box.preLabel
    constructor
    · rw [Port.Box.mix_fee _ size0,Port.Box.expense,Port.Box.expense]
      simp only [Port.Box.fee, Port.Box.skip,Port.bill,Nat.zero_add,List.length_cons,List.length_nil]
      exact Nat.mul_comm _ 2
    intro J rate;rw [Port.Box.mix_cost _ _ _ size0];rfl
  let O := fun c => !(I c)
  refine ⟨(run I,run O),v.testSound q low h n p (Zero0) origin hel hn I s.c hp zero,?_,
    (bill I).1,(bill O).1,fun J rate => ⟨(bill I).2 J rate,(bill O).2 J rate⟩⟩
  have eq : 1-(Win).M =
      Native.filter K (fun i => O (Graph.Signed.index i.1)) := by
    change 1-Native.filter K (fun i : Space S => I (Graph.Signed.index i.1))=_
    apply Op.point
    intro x i
    simp only [Op.sub_apply,Op.one_apply,Native.read,O]
    cases I (Graph.Signed.index i.1) <;>simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,AddCommGroup.sub_self] <;>grind
  rw [eq];exact v.testSound q low h n p (Zero0) origin hel hn O s.c hp zero
#print axioms buildCenter
end EntryClock.Instance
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


include he hp zero free in
def freezeData (live : 0<v.maskedWidth q h w ell U)
    (program : Ribbon.Builder (Pay) (Inner) (Act) (scan*(W)) (child*(W))) :
    (Ribbon.Frozen (Pay) (Idx) U (v.maskView q h p origin g U)
      ((f.external q low h n).call path) scan child) := by
  obtain ⟨box,action,fees,calls⟩ := program
  let a := subtree path dep
  have pos := alive v q U h live
  let outside := a.outside (pool q) (Raw.width v.bits) U free pos
  let parent := v.maskChart q h U w he pos
  let small := v.maskChart q j (One) w he (Block.allLive (pool q) (Raw.width v.bits))
  exact {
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
    costs := calls }



def ProductData (R depth : Nat) :=
  ∀ (r : Path) (k : Nat), 0<r.length → r.length+k=depth → 7≤k → 32*R≤2^k → 242≤R*2^k →
    let m := v.maskedWidth q k w ell (One)
    Ribbon.Builder (Pay) (v.maskView q k p origin g (One))
      (pageProduct ((localFamily f r).list q low k n)) (scan*m) (child*m)

def buildPositive {R depth : Nat}
    (programs : ProductData v q low n p origin g c J rate f scan child R depth) :
    (v.physicalMesh q depth p origin g c J rate hp zero he).PlansData
      (f.external q low depth n) R scan child depth := by
  clear free dep path h j U
  intro r k eq high rich many b d _ _ _ _ z _ _ live
  have len : ((!b)::r).length+k=depth := by rw [List.length_cons]; omega
  have pr := programs ((!b)::r) k (Nat.succ_pos _) len high rich many
  exact freezeData v q low n ((!b)::r) len _
    (oppositeIndependent v low n r b eq z) he p origin g hp zero c J rate f scan child live pr

#print axioms freezeData
#print axioms buildPositive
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
include hp zero in
def buildStreams :
    {bodies : Port.Box K (2*g0) (FullSize) g0 × Port.Box K (2*g0) (FullSize) g0 //
      let pre := bodies.1
      let post := bodies.2

      Ribbon.embeds s.c (LV) pre ((Layer).leftStream inv) ∧
      Ribbon.embeds s.c (LV) post ((Layer).rightStream inv) ∧
      pre.fee=(Sink).fee ∧ post.fee=(Rise).fee ∧
      ∀ J rate, pre.cost J rate=(Sink).cost J rate ∧ post.cost J rate=(Rise).cost J rate} := by
  rw [nameZero]
  refine ⟨((Sink),(Rise)),?_,?_,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  · intro x src u
    have y := v.sinkRun q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv
      x origin src hp zero u (Span)
    exact v.ordinarySame q low h n p 0 _ _ origin hp zero y
  · intro x src u
    have y := v.riseRun q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv
      x origin src hp zero u (Span)
    exact v.ordinarySame q low h n p 0 _ _ origin hp zero y
#print axioms buildStreams

end EntryClock.Instance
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



def BuiltWindow (mem : q ∈ Forest.plans v.m v.b low v.large hp) :=
  let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan (W) mem)
  let view := v.labelView q low (H) n p (usedRadius (H) n (0-(labels q-1))) origin (G)
  let op := pageProduct ((F).list q low (H) n)
  {prog : Port.Box K (2*(G)) (B) (G) //
    (∀ x src, view.rep src x → view.rep (prog.eval v.half src) (fun l => op.app (x l))) ∧
    prog.fee ≤ 192*(R)*((B)*(2^v.b)^4660) ∧
    prog.cost 1 (Meter.cost 10000) ≤ 192*(R)*Meter.one (B) q.D 304 (Meter.cost 10000 (W))}

set_option maxHeartbeats 720000 in
def buildWindow (raw : HeightData v q low n u hp lo eq index actual origin) :
    BuiltWindow v q low n u hp lo eq origin (by rw [actual]; exact List.getElem_mem index) := by
  obtain ⟨prog,act,fee,cost⟩ := raw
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

#print axioms buildWindow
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
include hp zero hc lg wide hel room useRow z in
def buildPaidLayer (hv : v.Encoded low)
    (pre post ext : Port.Box K (2*g0) (FullSize) g0)
    (left : Ribbon.embeds s.c (LV) pre ((Layer).leftStream inv))
    (right : Ribbon.embeds s.c (LV) post ((Layer).rightStream inv))
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      prog.fee=2*((Count)*((ell+1)*(ABox).fee+(3*ell+13)*(FullSize)))+12*(FullSize)+
        pre.fee+post.fee+ext.fee ∧
      ∀ J rate, prog.cost J rate=2*((Count)*((ell+1)*(ABox).cost J rate))+
        pre.cost J rate+post.cost J rate+ext.cost J rate} := by
  let pair := v.corrections q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin inv hp zero
  obtain ⟨⟨lo,hi⟩,hl,hh,lof,hif,bills⟩ := v.buildCenter q fit low h n cut d p space size f ok s hel origin hp zero
  refine ⟨Ribbon.whole pair.val.1 pair.val.2 lo hi pre post ext,?_,?_⟩
  · rw [←Family.completeProgram (Layer) inv hv lg wide]
    exact Ribbon.joinProgram (v.labelStable q low h n p (Zero0) origin)
      pair.property.1 pair.property.2 hl hh left right other
  have pos := v.occupiedPositive q (w:=w) low h n hel
  let label := fun t : Nat => t/(Pitch)
  have e := Ribbon.wholeBill pos pair.val.1 pair.val.2 lo hi pre post ext
  let u := (Count)*((ell+1)*(ABox).fee+(3*ell+13)*(FullSize))
  let r := fun J rate => (Count)*((ell+1)*(ABox).cost J rate)
  have x (J : Nat) (rate : Nat → Nat) :
      pair.val.1.fee=u ∧ pair.val.1.cost J rate=r J rate :=
    Ribbon.triangleBudget inv pos (ABox) label ell J rate false
  have y (J : Nat) (rate : Nat → Nat) :
      pair.val.2.fee=u ∧ pair.val.2.cost J rate=r J rate :=
    Ribbon.triangleBudget inv pos (ABox) label ell J rate true
  constructor
  · rw [(e 0 id).1,lof,hif,(x 0 id).1,(y 0 id).1]
    unfold u;omega
  intro J rate
  rw [(e J rate).2,(bills J rate).1,(bills J rate).2,(x J rate).2,(y J rate).2]
  unfold r;omega
#print axioms buildPaidLayer
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire
open PhaseClock Shared KeySpace.Contact KeySpace PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (g off : Nat)

variable (v : Instance K) (q : Plan) (h : Nat) {w ell : Nat}
    (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (origin : Nat → Space S)
    (c : K) (J : Nat) (rate : Nat → Nat) (U : Control → Bool)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate
local notation "View" => v.maskView q h p origin g U



def transportData {A B : Op K (Space S)} {fee cost : Nat}
    (step : Transport g off A B) (body : Ribbon.Builder (Pay) (View) A fee cost) :
    Ribbon.Builder (Pay) (View) B fee cost := by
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

#print axioms transportData
end EntryClock.Instance.Copies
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

def BuiltProduct (g j : Nat) :=
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  let start := usedRadius j n (0-(ell-1))
  {prog : Port.Box K (2*g) (v.area q low j n start w ell) g //
    Ribbon.embeds c (v.labelView q low j n p start origin g) prog
      (pageProduct (f.list q low j n)) ∧
    priced prog J rate (192*R*(2^(160+697*q.b)*ref+16*ref))
      (192*R*(16*Shared.ticks q*304*(J*ref*rate w)))}

def smallerData {h : Nat} (steps : LocalPages v q low n f w g h)
    (smaller : ∀ j, 0<j → j<h → BuiltProduct v q low n p origin c J rate f R g j) :
    ProductData v q low n p origin g c J rate f (192*R*(X0)) (192*R*(Y0)) (Series.density n) h := by
  intro path j nonempty dep high _ _ m
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  have width : m=ref := by
    unfold m
    rw [v.poolMaskSize,List.filter_eq_self.mpr (by intro i _; rfl)]
    exact v.poolChartSize q j w ell
  have head : Ribbon.Builder (Pay)
      (v.labelView q low j n p (usedRadius j n (0-(ell-1))) origin g)
      (pageProduct (f.list q low j n)) (192*R*(X0)*m) (192*R*(Y0)*m) := by
    have a : 192*R*(X0)*m=192*R*(2^(160+697*q.b)*ref+16*ref) := by
      rw [width,Nat.mul_assoc, Nat.add_mul]
    have b : 192*R*(Y0)*m=192*R*(16*Shared.ticks q*304*(J*ref*rate w)) := by
      rw [width];ac_rfl
    rw [a,b]
    exact smaller j (by omega) (by omega)
  have full := Ribbon.Builder.castView (v.poolRootSize q low j n w ell).symm
    (v.maskFull q j p origin g low n).symm head
  exact transportData g (displacement v w path j) v q j p origin c J rate (fun _ => true)
    (transportProduct _ _ _ _ _ (steps path j nonempty dep high)) full

#print axioms smallerData
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]
def buildMultiply {g bits m b R D w : Nat} (c : K) (op : Op K X)
    (view : Ribbon.View K X m) (stable : Ribbon.stable view)
    (size : m = 2^bits) (room : bits≤g)
    (prog : Port.Box K (2*g) (2^bits) g)
    (act : ∀ x src, view.rep src x → view.rep (prog.eval c src) (fun l => op.app (x l)))
    (fee : prog.fee ≤ 192*R*(2^bits*(2^b)^4660))
    (cost : prog.cost 1 (Meter.cost 10000) ≤ 192*R*Meter.one (2^bits) D 304 (Meter.cost 10000 w)) :
    {full : Port.Box K (2*g) (2^g) g //
      (∀ i, i<2^(g-bits) → ∀ x src, view.rep (slice (2^bits) i src) x →
        view.rep (slice (2^bits) i (full.eval c src)) (fun l => op.app (x l))) ∧
      full.fee ≤ 192*R*(2^g*(2^b)^4660) ∧
      full.cost 1 (Meter.cost 10000) ≤ 192*R*Meter.one (2^g) D 304 (Meter.cost 10000 w) } := by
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

def BuiltPadded :=
  let p := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan (W) mem)
  let view := v.labelView q low (H) n p (usedRadius (H) n (0-(labels q-1))) origin (G)
  let op := pageProduct ((F).list q low (H) n)
  {full : Port.Box K (2*(G)) (2^(G)) (G) // (Bits) ≤ (G) ∧
    (∀ i, i<2^((G)-(Bits)) → ∀ x src, view.rep (slice (2^(Bits)) i src) x →
      view.rep (slice (2^(Bits)) i (full.eval v.half src)) (fun l => op.app (x l))) ∧
    full.fee ≤ 192*(R0)*(2^(G)*(2^v.b)^4660) ∧
    full.cost 1 (Meter.cost 10000) ≤ 192*(R0)*Meter.one (2^(G)) q.D 304 (Meter.cost 10000 (W)) }

def buildPadded (qb : q.b = v.b) (clock : q.D ≤ 2*Meter.size v.m v.b)
    (actual : BuiltWindow v q low n u hp lo eq origin mem) :
    BuiltPadded v q low n u hp lo eq origin mem := by
  obtain ⟨prog,act,fee,cost⟩ := actual
  have space := rankRoom v lo eq q qb clock
  let full := buildMultiply (b:=v.b) (D:=q.D) (w:=(W)) (g:=(G)) (R:=(R0)) (bits:=(Bits)) v.half
    (pageProduct ((F).list q low (H) n)) _ (v.labelStable q low (H) n _ _ origin)
    (areaExact v q low n (H) (W)) space prog act fee cost
  exact ⟨full.val,space,full.property⟩

#print axioms buildMultiply
#print axioms buildPadded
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
include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
def buildPricedLayer (ext : Port.Box K (2*g0) (FullSize) g0)
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    {prog : Port.Box K (2*g0) (FullSize) g0 //
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      ∀ R, (B) ≤ 23*R → 4*ell^2 ≤ R → ∀ J rate,
        priced prog J rate (104*R*((LocalFee)+16*(Ref))+ext.fee)
          (104*R*((Calls) J rate)+ext.cost J rate)} := by
  obtain ⟨⟨pre,post⟩,l,r,pf,qf,costs⟩ := v.buildStreams q fit low h n cut d p space size f ok
    room useRow z s hc lg wide hel origin hp zero inv
  obtain ⟨prog,works,fees,calls⟩ := v.buildPaidLayer q fit low h n cut d p space size f ok
    room useRow z s hc lg wide hel origin hp zero inv en pre post ext l r other
  refine ⟨prog,works,?_⟩
  intro R rb fitR J rate
  have base := v.firstCharges q fit low h n cut d space size room useRow z s hc lg wide hel J rate
    lo en high big len bd
  have y := v.paidStreams q fit low h n cut d space size room useRow z s hc lg wide hel J rate
    lo en high big len bd (Span) (Span)
  have a := v.sinkCost q fit low h n cut d size room useRow z s hc lg wide hel inv J rate (Span)
  have b := v.riseCost q fit low h n cut d size room useRow z s hc lg wide hel inv J rate (Span)
  refine billProgram (ABox) pre post ext prog J rate rb hel fitR base ?_ ?_ ?_ ?_ fees (calls J rate)
  · rw [pf]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 a.1) y.1
  · rw [qf]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 b.1) y.2.1
  · rw [(costs J rate).1]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 a.2) (y.2.2 (Span))
  · rw [(costs J rate).2]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 b.2) (y.2.2 (Span))
#print axioms buildPricedLayer
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies.Serial
open Lean.Grind Graph Graph.Signed PhaseClock PaperCompact PaperCompact.Cross
open Port Port.Box
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {k m g : Nat}
    (c : K) (J : Nat) (rate : Nat → Nat)
    {S : Type} {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)
    (project : (Nat → Space S → K) → Bank K) (scans children : Nat × Plan → Nat)
def Performs (act : (Nat → Space S → K) → (Nat → Space S → K))
    (scan child : Nat) (b : Box K k m g) :=
  (∀ x, Same k m (b.eval c (project x)) (project (act x))) ∧
    b.fee ≤ scan ∧ b.cost J rate ≤ child
local notation "Run" => Performs c J rate project

theorem direct (qs : List Plan) (j : Nat)
    (each : Fin qs.length → Box K k m g)
    (acts : ∀ i : Fin qs.length,
      (Run) (fun x l => (pageProduct (f.list qs[i.val] low h (j+i.val))).app (x l))
        (scans (j+i.val,qs[i.val])) (children (j+i.val,qs[i.val])) (each i)) :
    (Run) (fun x l => (f.applyAll low (Stationary.leaves [] h) qs j).app (x l))
      ((indexed qs j).map scans).sum ((indexed qs j).map children).sum
      (Port.Box.chain (List.ofFn each)) := by
  induction qs generalizing j with
  | nil =>
    refine ⟨?_,Nat.le_refl _,Nat.le_refl _⟩
    intro x
    have e : (fun l => (f.applyAll low (Stationary.leaves [] h) [] j).app (x l)) = x := by
      funext l t
      simp only [Family.applyAll,Op.one_apply]
    dsimp only
    rw [e]
    exact fun _ _ _ _ _ => rfl
  | cons q qs ih =>
    have a := acts 0
    have b := ih (j+1) (fun i=>each i.succ) (fun i=>by
      have z := acts i.succ
      simp only [Fin.val_succ,List.getElem_cons_succ,show j+(i.val+1)=j+1+i.val by omega] at z
      exact z)
    rw [List.ofFn_succ,Port.Box.chain]
    refine ⟨fun x => serial_with _ _ c (a.1 x) (b.1 _),?_,?_⟩
    · rw [serial_fee,indexed,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.2.1 b.2.1
    · rw [serial_cost,indexed,List.map_cons,List.sum_cons]
      exact Nat.add_le_add a.2.2 b.2.2
#print axioms direct
end EntryClock.Instance.Copies.Serial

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
local notation "Does" => Serial.Checked (2*(G)) (2^(G)) (G) (Instance.half (V)) 1 (Meter.cost 10000) (Read)
local notation "Scan" => List.sum (List.map (planScans u) (Run))
local notation "Calls" => List.sum (List.map (planCalls u) (Run))

def HeightSource :=
  ∀ (i : Fin (QS).length),
    let q := (QS)[i.val]
    HeightData (V) q low i.val u (Pos) (Fit) rfl i.isLt rfl
      (fun _ => anchor (baseHome u low q))

variable (source : HeightSource inv u large low)
set_option exponentiation.threshold 4660 in
def explicitOne (i : Fin (QS).length) :
    let q := (QS)[i.val]
    (Does) (fun x l => (pageProduct ((Net).list q low (H) i.val)).app (x l))
      (planScans u (i.val,q)) (planCalls u (i.val,q)) := by
  intro q
  dsimp only [planScans,planCalls]
  let start := fun _ : Nat => baseHome u low q
  have len := Meter.planLengths (M) (B) low (Base) (Pos) i.val i.isLt (labels q) (labelBounds q).2
  let inner := buildWindow (V) q low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun l => anchor (start l)) (source i)
  let h := buildPadded (V) q low i.val u (Pos) (Fit) rfl
    (fun l => anchor (start l)) (List.getElem_mem i.isLt) len.1 len.2.1 inner
  obtain ⟨box,room,act,fees,calls⟩ := h
  let lens := (BankSlice.joint (id : Fin (labels q) → Fin (labels q)) id
    (fun _ => rfl) (fun _ => rfl)).pair (BankSlice.forPlan (W) (List.getElem_mem i.isLt))
  let f := (V).bandNet low (Room) (labels q)
  exact ⟨box,transferBox (V) q low (H) i.val (G) lens start (T) (Pos) room f (Net)
    (bandMenu (V) q low i.val (Room) (labels q) 0 0) box act,fees,calls⟩

def explicitAll :
    (Does) (fun x l => ((Net).applyAll low (Homes) (QS) 0).app (x l)) (Scan) (Calls) :=
  ⟨Port.Box.chain (List.ofFn (fun i=>(explicitOne inv u large low source i).val)),
    Serial.direct (V).half 1 (Meter.cost 10000) (Net) low (H) (Read)
      (planScans u) (planCalls u) (QS) 0 (fun i=>(explicitOne inv u large low source i).val)
      (fun i=>by
        rw [Nat.zero_add]
        exact (explicitOne inv u large low source i).property)⟩

#print axioms explicitOne
#print axioms explicitAll
end EntryClock.Instance.Copies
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


def explicitHome (source : HeightSource inv u large low) :
    Serial.Checked (2*(G)) (2^(G)) (G) (inv.inv 1) 1 (Meter.cost 10000) id
      (idealBranch inv u large low) (Serial.costScan u large low) (Serial.costChild u large low) := by
  obtain ⟨box,act,scans,calls⟩ := explicitAll inv u large low source
  refine ⟨box,?_,scans,calls⟩
  intro src l d k hd hk
  let x : Nat → Space (Aux (W) 0 0) → K := represent (V) (H) (G) src
  have eq : Port.Box.Same (2*(G)) (2^(G)) src ((Read) x) :=
    arbitraryInput (V) (H) (G) (T) src
  exact (box.respect (V).half eq l d k hd hk).trans
    ((act x l d k hd hk).trans (readBranch inv u large low src l d k hk))


def explicitHomes (source : ∀ l, HeightSource inv u large l) :
    Serial.HomeSource inv u large :=
  fun l => explicitHome inv u large l (source l)

#print axioms explicitHome
#print axioms explicitHomes
end EntryClock.Instance.Copies
end
