import Submission.HalitZiyaKARTAL_11_ResidualIdentities




section

namespace EntryClock.Instance
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
open Series
theorem splitRange (f : Nat → Nat) (n i d : Nat) :
    Series.span f d (i+n) = Series.span f d i + Series.span f (d+i) n := by
  induction i generalizing d with
  | zero => simp [Series.span]
  | succ i ih =>
    rw [Nat.succ_add,Series.span,Series.span,ih,show d+1+i=d+i.succ by omega,Nat.add_assoc (f d)]
theorem shiftRate (f : Nat → Nat) (d i n : Nat) :
    Series.span (fun x => f (d+x)) i n = Series.span f (d+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Series.span,Series.span,ih,Nat.add_assoc]
theorem cappedPrefix (f : Nat → Nat) (D X i n : Nat) (start : i+n≤D)
    (c : ∀ t, t<D → f t≤X) : Series.span f i n ≤ X*n := by
  induction n generalizing i with
  | zero => simp [Series.span]
  | succ n ih =>
    rw [Series.span,Nat.mul_succ,Nat.add_comm (X*n)]
    exact Nat.add_le_add (c _ (by omega)) (ih _ (by omega))

theorem wholeBill (f : Nat → Nat) (h j m n X : Nat) (big : 2≤Family.radius h j)
    (cap : ∀ t, f t*unitsOut (usedRadius h j (t-m)) ≤ X*unitsIn (Family.radius h j) (usedRadius h j (t-m))) :
    5*Series.span f 0 n ≤ X*(5*(2*Family.radius h j+m)+5+Family.radius h j) := by
  let B := Family.radius h j
  let D := 2*B+m
  have early (t : Nat) (a : t<D) : f t ≤ X := by
    have r : usedRadius h j (t-m)=0 := by
      change (if t-m<2*B then 0 else t-m-B)=0
      unfold D at a
      rw [ite_eq_left (by omega)]
    simpa [r,unitsIn,unitsOut] using cap t
  have late (i : Nat) (a : B≤i) : f (B+m+i)*i^6≤X*B^6 := by
    have r : usedRadius h j (B+m+i-m)=i := by
      change (if B+m+i-m<2*B then 0 else B+m+i-m-B)=i
      rw [ite_eq_right (by omega)];omega
    have b : i≠0 := by unfold B at a;omega
    simpa only [r,unitsIn,unitsOut,ite_eq_right b] using cap (B+m+i)
  have bound (k : Nat) : 5*Series.span f D k ≤ X*(5+B) := by
    have r := Series.stream (fun i => f (B+m+i)) B k X (by unfold B;omega) late
    rw [shiftRate,show B+m+B=D by unfold D;omega] at r
    exact r
  change 5*Series.span f 0 n ≤ X*(5*D+5+B)
  rw [Nat.add_assoc,Nat.mul_add X,Nat.mul_left_comm X 5]
  by_cases a:n≤D
  · have e := cappedPrefix f D X 0 n (by omega) early
    have u := Nat.le_trans e (Nat.mul_le_mul_left X a)
    omega
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge a)
    rw [eq,splitRange f k D 0,Nat.zero_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cappedPrefix f D X 0 D (by omega) early)) (bound k)
#print axioms wholeBill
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

variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))

local notation "Work" => fun t0 => v.ordinaryBox q fit low h n cut d room useRow z s t0 hc lg wide hel size
local notation "Base" => 5*(2*(Cutoff)+(ell-1))+5+(Cutoff)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

theorem priceFactor (a b c d e : Nat) : a*(b*(c*d)*e)=a*(b*c*e)*d := by
  ac_rfl
include lo space en high big len bd in
theorem ordinaryStream (steps : Nat) :
    5*Series.span (fun t0 => ((Work) t0).fee) 0 steps ≤ (LocalFee)*(Base) ∧
    5*Series.span (fun t0 => ((Work) t0).cost J rate) 0 steps ≤ (Calls)*(Base) := by
  have hr := (cutoffSize h n lg wide).1
  constructor
  · apply wholeBill _ h n (ell-1) steps _ hr
    intro u
    refine Nat.le_trans (v.physicalScans q fit low h n cut d space size room useRow z s u hc lg wide hel lo en high big len bd) (Nat.le_of_eq ?_)
    exact (Nat.mul_assoc _ _ _).symm
  · apply wholeBill _ h n (ell-1) steps _ hr
    intro u
    refine Nat.le_trans (v.physicalChildren q fit low h n cut d space size room useRow z s u hc lg wide hel J rate lo en high big len bd) (Nat.le_of_eq ?_)
    exact priceFactor _ _ _ _ _
#print axioms ordinaryStream
end EntryClock.Instance




namespace EntryClock.Instance
open Graph.Signed.Stationary.Grid.Wire Port
theorem totalSpan (f : Nat → Nat) (n : Nat) : Port.total n f = Series.span f 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Port.total,ih,splitRange f 1 n 0,Nat.zero_add,show Series.span f n 1=f n by simp [Series.span]]
theorem sumFees (f v : Nat → Nat) (n a : Nat) :
    Port.total n (fun k => f k+a*v k) = Port.total n f + a*Port.total n v := by
  induction n with
  | zero => simp [Port.total]
  | succ n ih =>
    rw [Port.total,ih,Port.total,Port.total,Nat.mul_add]
    omega
theorem shiftFees (v : Nat → Nat) (n : Nat) :
    v 0+Port.total n (fun k => v (k+1)) = Port.total (n+1) v := by
  induction n with
  | zero => simp [Port.total]
  | succ n ih =>
    change v 0+(Port.total n (fun k => v (k+1))+v (n+1))=Port.total (n+1) v+v (n+1)
    rw [←Nat.add_assoc,ih]

theorem projectedFees (f v : Nat → Nat) (L V T t u : Nat)
    (fees : ∀ n, 5*Series.span f 0 n ≤ L*T)
    (vol : ∀ n, 5*Series.span v 0 n ≤ V*T) :
    5*(2*v t + Port.total t (fun k => f k + 5*v k)) ≤ (L+5*V)*T ∧
    5*(Port.total u (fun k => f k + 2*v (k+1)) + v 0 + Port.total (u+1) v) ≤ (L+5*V)*T := by
  simp only [← totalSpan] at fees vol
  rw [sumFees, sumFees f (fun k => v (k+1)) u 2, Nat.add_mul, Nat.mul_assoc 5]
  have a := vol (t+1)
  rw [Port.total] at a
  have c := shiftFees v u
  have b := fees t
  have d := fees u
  have e := vol (u+1)
  omega
#print axioms projectedFees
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

variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))

local notation "Work" => fun t0 => v.ordinaryBox q fit low h n cut d room useRow z s t0 hc lg wide hel size
local notation "Base" => 5*(2*(Cutoff)+(ell-1))+5+(Cutoff)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)


local notation "Flat" => fun u => ell*(Codec.size (shortChart q)*(Codec.size (All)*
    Route.size (AL) (v.retained low h n (usedRadius h n (u-(ell-1))))))
include lo space en high big fit cut d s lg wide in
theorem exteriorVolume (steps : Nat) :
    5*Series.span (Flat) 0 steps ≤ (Ref)*(Base) := by
  apply wholeBill _ h n (ell-1) steps _ (cutoffSize h n lg wide).1
  intro u
  let i : Fin (Shared.ticks q) := ⟨0,by have := q.size;have := q.pos;unfold Shared.ticks;omega⟩
  have geo := geometryAt q h n (u-(ell-1)) lg wide high big
  have a := (v.tickSlice q (A0) fit cut d i h n s low _ lo space en (Cutoff) geo).1
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))

include lo space en high big len bd in
theorem paidStreams (l r : Nat) :
    5*(2*(Flat) l + Port.total l (fun k => ((Work) k).fee + 5*(Flat) k)) ≤ ((LocalFee)+5*(Ref))*(Base) ∧
    5*(Port.total r (fun k => ((Work) k).fee + 2*(Flat) (k+1)) + (Flat) 0 +
       Port.total (r+1) (Flat)) ≤ ((LocalFee)+5*(Ref))*(Base) ∧
    ∀ n0, 5*Port.total n0 (fun k => ((Work) k).cost J rate) ≤ (Calls)*(Base) := by
  have e := v.ordinaryStream q fit low h n cut d space size room useRow z s hc lg wide hel J rate lo en high big len bd
  have a := v.exteriorVolume q fit low h n cut d (ell:=ell) space s lg wide lo en high big
  obtain ⟨x,y⟩ := projectedFees (fun k => ((Work) k).fee) (Flat) _ _ _ l r (fun t => (e t).1) a
  exact ⟨x,y,fun t => by rw [totalSpan];exact (e t).2⟩
#print axioms paidStreams
end EntryClock.Instance




namespace EntryClock.Instance
def countRate (B ell : Nat) := 5*(2*B+(ell-1))+5+B

theorem countLong (B ell R : Nat) (b : B≤23*R) (e : 0<ell)
    (c : 4*ell^2≤R) :
    5*(2*(2*(ell-1)*(ell+1))+1)+2*countRate B ell ≤ 5*(104*R) := by
  have u : (ell-1)*(ell+1)+1=ell^2 := by
    have p := Nat.sub_add_cancel e
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.pow_two]
    have := Nat.mul_le_mul_left ell e
    rw [Nat.mul_one] at this
    omega
  have t := Nat.mul_le_mul_left ell e
  rw [Nat.mul_one,←Nat.pow_two] at t
  rw [Nat.mul_assoc 2 (ell-1)]
  unfold countRate
  omega

theorem twoArmCap {B ell R x y A V T w1 w2 : Nat}
    (b : B≤23*R) (e : 0<ell) (c : 4*ell^2≤R)
    (h : A≤x) (v : V≤y) (reserve : x+16*y≤T)
    (l : 5*w1≤(x+5*y)*countRate B ell)
    (r : 5*w2≤(x+5*y)*countRate B ell) :
    2*(2*(ell-1)*((ell+1)*A+(3*ell+13)*V))+12*V+w1+w2 ≤ 104*R*T := by
  have t : (ell+1)*A+(3*ell+13)*V ≤ (ell+1)*T := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ reserve)
    rw [Nat.mul_add,←Nat.mul_assoc (ell+1)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
      (Nat.mul_le_mul (by omega) v)
  have m : 2*(2*(ell-1)*((ell+1)*A+(3*ell+13)*V))+12*V ≤ (2*(2*(ell-1)*(ell+1))+1)*T := by
    rw [Nat.succ_mul _ T,Nat.mul_assoc 2 (2*(ell-1)*(ell+1)),Nat.mul_assoc (2*(ell-1))]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ t)) (by omega)
  have s := Nat.mul_le_mul_right T (countLong B ell R b e c)
  rw [Nat.add_mul,Nat.mul_assoc 5,Nat.mul_assoc 2 (countRate B ell),Nat.mul_assoc 5 (104*R)] at s
  have g := Nat.mul_le_mul_right (countRate B ell) (show x+5*y≤T by omega)
  rw [Nat.mul_comm T] at g
  omega
#print axioms twoArmCap
end EntryClock.Instance




namespace EntryClock.Instance
theorem noExtraCap {B ell R x A w1 w2 : Nat}
    (b : B≤23*R) (e : 0<ell) (c : 4*ell^2≤R)
    (h : A≤x) (l : 5*w1≤x*countRate B ell)
    (r : 5*w2≤x*countRate B ell) :
    2*(2*(ell-1)*((ell+1)*A))+w1+w2 ≤ 104*R*x := by
  simpa only [Nat.mul_zero,Nat.add_zero] using
    (twoArmCap (T:=x) (V:=0) (y:=0) b e c h (Nat.le_refl _)
      (by simp) (w1:=w1) (w2:=w2) (by simpa using l) (by simpa using r))

theorem joinedCap {B ell R x y A V T left right ext result : Nat}
    (b : B≤23*R) (e : 0<ell) (c : 4*ell^2≤R)
    (h : A≤x) (v : V≤y) (reserve : x+16*y≤T)
    (l : 5*left≤(x+5*y)*countRate B ell)
    (r : 5*right≤(x+5*y)*countRate B ell)
    (sum : result=2*(2*(ell-1)*((ell+1)*A+(3*ell+13)*V))+12*V+left+right+ext) :
    result ≤ 104*R*T+ext := by
  rw [sum]
  exact Nat.add_le_add_right (twoArmCap b e c h v reserve l r) _

theorem rimCap {R x z v u : Nat} (p : 0<R)
    (recursion : z ≤ 192*R*v+32*x)
    (density : 48*v≤x) (subtotal : u≤104*R*x+z) : u≤192*R*x := by
  have a := Nat.mul_le_mul_left R density
  rw [Nat.mul_left_comm] at a
  have c := Nat.mul_le_mul_right x p
  rw [Nat.one_mul] at c
  rw [Nat.mul_assoc 192] at recursion
  rw [Nat.mul_assoc 104] at subtotal
  rw [Nat.mul_assoc 192]
  omega
#print axioms noExtraCap
#print axioms joinedCap
#print axioms rimCap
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

variable (lo : 2^(8*v.m) ≤ v.b) (en : v.Encoded low)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))

local notation "Work" => fun t0 => v.ordinaryBox q fit low h n cut d room useRow z s t0 hc lg wide hel size
local notation "Base" => 5*(2*(Cutoff)+(ell-1))+5+(Cutoff)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)


local notation "Flat" => fun u => ell*(Codec.size (shortChart q)*(Codec.size (All)*
    Route.size (AL) (v.retained low h n (usedRadius h n (u-(ell-1))))))

include lo space en high big len bd in
theorem firstCharges :
    ((Work) 0).fee ≤ (LocalFee) ∧
    ((Work) 0).cost J rate ≤ (Calls) ∧
    (Flat) 0 ≤ (Ref) := by
  have hz : usedRadius h n (0-(ell-1))=0 := by unfold usedRadius;split <;>omega
  have a := v.physicalScans q fit low h n cut d space size room useRow z s 0 hc lg wide hel lo en high big len bd
  have r := v.physicalChildren q fit low h n cut d space size room useRow z s 0 hc lg wide hel J rate lo en high big len bd
  let i : Fin (Shared.ticks q) := ⟨0,by have := q.size;have := q.pos;unfold Shared.ticks;omega⟩
  have geo := geometryAt q h n (0-(ell-1)) lg wide high big
  have x := (v.tickSlice q (A0) fit cut d i h n s low _ lo space en (Cutoff) geo).1
  have o : unitsOut (usedRadius h n (0-(ell-1))) = 1 := by rw [hz];rfl
  have i0 : unitsIn (Cutoff) (usedRadius h n (0-(ell-1))) = 1 := by rw [hz];rfl
  simp only [o,i0,Nat.mul_one] at a r x
  exact ⟨a,r,Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ x))⟩
#print axioms firstCharges
end EntryClock.Instance




namespace EntryClock.Instance
open Lean.Grind
variable {K : Type} {k m g : Nat}

def priced (b : Port.Box K k m g) (J : Nat) (rate : Nat → Nat) (x y : Nat) :=
  b.fee ≤ x ∧ b.cost J rate ≤ y
theorem billProgram (a pre post ext prog : Port.Box K k m g)
    (J : Nat) (rate : Nat → Nat)
    {B ell R x V y : Nat}
    (b : B≤23*R) (e : 0<ell) (c : 4*ell^2≤R)
    (fixed : a.fee≤x ∧ a.cost J rate≤y ∧ m≤V)
    (l : 5*pre.fee ≤ (x+5*V)*countRate B ell)
    (r : 5*post.fee ≤ (x+5*V)*countRate B ell)
    (lc : 5*pre.cost J rate ≤ y*countRate B ell)
    (rc : 5*post.cost J rate ≤ y*countRate B ell)
    (sc : prog.fee=2*(2*(ell-1)*((ell+1)*a.fee+(3*ell+13)*m))+12*m+
       pre.fee+post.fee+ext.fee)
    (cc : prog.cost J rate = 2*(2*(ell-1)*((ell+1)*a.cost J rate))+
       pre.cost J rate+post.cost J rate+ext.cost J rate) :
    priced prog J rate (104*R*(x+16*V)+ext.fee) (104*R*y+ext.cost J rate) := by
  refine ⟨joinedCap b e c fixed.1 fixed.2.2 (Nat.le_refl _) l r sc,?_⟩
  rw [cc]
  exact Nat.add_le_add_right (noExtraCap b e c fixed.2.1 lc rc) _

theorem fullCap (prog ext : Port.Box K k m g) (J : Nat) (rate : Nat → Nat)
    {R X Y v u : Nat} (p : 0<R)
    (localCost : priced prog J rate (104*R*X+ext.fee) (104*R*Y+ext.cost J rate))
    (exterior : priced ext J rate (192*R*v+32*X) (192*R*u))
    (dv : 48*v≤X) (du : 48*u≤Y) :
    priced prog J rate (192*R*X) (192*R*Y) :=
  ⟨rimCap p exterior.1 dv localCost.1,
    rimCap p (Nat.le_trans exterior.2 (Nat.le_add_right _ (32*Y))) du localCost.2⟩
#print axioms billProgram
#print axioms fullCap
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
local notation "M0" => Codec.size (All)*(Len)
variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "E0" => Codec.size (shortChart q)*(M0)
local notation "L" => fun t : Nat => t/(E0)
local notation "O" => v.outerNumber q low h n rad
local notation "Num" => numberedLabel p
variable (e : 0<ell) (hn : 0<Route.size (Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)) (v.retained low h n rad))
local notation "Grid" => v.outerChart q low h n rad hn w e
local notation "LV" => v.labelView q low h n p rad origin g0
def residentTest (g0 : Nat) (test : Control → Bool) : Port.Box K (2*g0) (ell*(E0)) g0 :=
  Port.Box.preLabel (fun i => if test ((v.outerChart q low h n rad hn w e).read i).2.2.2 then 1 else 0) 1
variable (test : Control → Bool)
theorem testRead (half : K) (r : Ranks q) (hr : (shortChart q).ok r)
    (u : AllKeys w) (hu : (All).ok u)
    (c : Control) (valid : (AL).ok c) (keep : (G0) c=true) (l row : Nat) :
    (v.residentTest q low h n rad e hn (w:=w) g0 test).eval half src l row ((O) j r u c) =
      if test c then src l row ((O) j r u c) else 0 := by
  rw [residentTest,Port.Box.preLabelEval _ _ _ _ _ _ _ (v.outerIndex q low h n j rad r u c valid keep).1]
  have z : (Grid).read ((O) j r u c) = (j,r,u,c) := by
    unfold outerNumber
    rw [←v.exteriorNumber q low h n e rad hn j r u c valid keep]
    exact (Grid).read_rank _ ⟨trivial,hr,hu,valid,keep⟩
  simp only [z];cases test c <;>rfl

theorem testSound (half : K) (hp : 0<v.b)
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits) :
    Ribbon.embeds half (LV) (v.residentTest q low h n rad e hn (w:=w) g0 test)
      (Native.filter K (fun i => test (Graph.Signed.index i.1))) := by
  intro x src input j r hr u hu c valid keep l row bound
  rw [v.testRead q low h n j rad src e hn test half r hr u hu c valid keep l row,
    input j r hr u hu c valid keep l row bound]
  simp only [Native.read,v.replaceInput q h p j hp _ (zero l) c valid r u row]
#print axioms testSound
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
def centralFlag (c : Control) := decide (2^h-(B)≤v.offset low h n c ∧ v.offset low h n c≤2^h+(B))
include hp zero hel in
theorem centerCalls :
    ∃ A B' : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) A (Win).M ∧
      Ribbon.embeds s.c (LV) B' (1-(Win).M) ∧
      A.fee=2*(FullSize) ∧ B'.fee=2*(FullSize) ∧
      ∀ J rate, A.cost J rate=0 ∧ B'.cost J rate=0 := by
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
  refine ⟨run I,run O,v.testSound q low h n p (Zero0) origin hel hn I s.c hp zero,?_,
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
#print axioms centerCalls
end EntryClock.Instance



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCutoff
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {A B : Port.Box K k m g} {a b : Op K X}
variable (st : stable D)

include st in
theorem connect (ha : embeds c D A a) (hb : embeds c D B b) :
    embeds c D (A.serial B) (b*a) := by
  intro x y h
  exact st (hb _ _ (ha _ _ h)) (fun l r i hi => (Port.Box.serial_eval _ _ _ _ _ _ _ hi).symm)

def together (A B : Port.Box K k m g) :=
  let f : Feed K m := ⟨fun _ => 1,id,fun _ h => h⟩
  mix [(f,A),(f,B)]

theorem collect (ha : embeds c D A a) (hb : embeds c D B b) :
    embeds c D (together A B) (a+b) := by
  intro x y h
  have u := D.combine false (ha _ _ h) (hb _ _ h) (z:=(together A B).eval c y)
  apply u
  intro l r i hi
  rw [together,mix_eval _ _ _ _ _ _ hi,weighted,weighted,weighted]
  simp only [id_eq,one_mul,add_zero,Bool.false_eq_true,ite_false]

def whole (a b lo hi pre post ext : Port.Box K k m g) :=
  together (together ((a.serial pre).serial lo) (((lo.serial post).serial b).serial hi)) ext
variable {lo hi pre post ext : Port.Box K k m g}
variable {L H P Q E : Op K X}
include st in
theorem joinProgram (ha : embeds c D A a) (hb : embeds c D B b)
    (hl : embeds c D lo L) (hh : embeds c D hi H)
    (hp : embeds c D pre P) (hq : embeds c D post Q) (he : embeds c D ext E) :
    embeds c D (whole A B lo hi pre post ext) (L*(P*a)+H*(b*(Q*L))+E) :=
  collect (collect (connect st (connect st ha hp) hl)
    (connect st (connect st (connect st hl hq) hb) hh)) he
#print axioms joinProgram
end EntryClock.Instance.Ribbon



namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices LocalProduct Cross
variable {R : Type} [Ring R] (q : Division R) (T F : Nat → R)
def stored (x : R) (n : Nat) :=
  let z := save q T F x n
  gatherList (z.1::z.2)
theorem seedDown (x : R) (k n : Nat) :
    down q T F 1 k n*x=down q T F x k n := by
  induction n generalizing k with
  | zero => rw [down,down,mul_one]
  | succ n ih =>
    rw [down,down,right_distrib,mul_one,mul_assoc,mul_assoc,ih]

theorem seedSave (x : R) (n : Nat) :
    stored q T F 1 n*x=stored q T F x n := by
  suffices (save q T F 1 n).1*x = (save q T F x n).1 ∧
      stored q T F 1 n*x=stored q T F x n from this.2
  induction n with
  | zero => simp only [stored,save,gatherList,AddCommMonoid.zero_add,one_mul,and_self]
  | succ n ih =>
    have h : (save q T F 1 (n+1)).1*x = (save q T F x (n+1)).1 := by
      simp only [save.eq_2,mul_assoc,ih.1]
    refine ⟨h,?_⟩
    change (stored q T F 1 n + (save q T F 1 (n+1)).1)*x =
        stored q T F x n + (save q T F x (n+1)).1
    rw [right_distrib,h,ih.2]
variable {I K : Type} [Ring K] {z : Action R I K} {us : List R} {ell : Nat} {H : R}
  {s : Supplier z us H ell} (w : Window s)
theorem correctionFormula (r : Plan w T F) (exterior : R) :
    let n := us.length
    let d := 2*(ell-1)
    let Q := fun k => T k * F k
    let D := pageSum us
    w.M*(down q T Q 1 0 n * applyTriangle q (-H) D 1 d) +
    (1-w.M)*(applyTriangle q D (-H) 1 d * (stored q T Q 1 n*w.M)) + exterior =
      OneTail.run w q T F 1 exterior := by
  rw [←padRun w q T F r]
  simp only [OneTail.run,mul_one,seedDown,seedSave,executable]
  rfl
#print axioms correctionFormula
end PaperCompact.OneTail



namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock PaperCompact PaperCompact.Cross PaperCutoff
open Graph.Signed.Stationary.Grid.Wire
variable {K S : Type} [CommRing K] {v : Instance K} {q : Plan} {low : Nat → Bool} {h n : Nat} {f : Family v S}
variable (r : Layer f q low h n) (inv : Division K)
local notation "B" => radius h n
local notation "Win" => Native.window r.sup (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) r.rise
local notation "T" => OneTail.tailBank (Win) (B)
local notation "R" => 2*(r.ell-1)
local notation "U" => Native.liftDivision (I:=Space S) inv
local notation "W" => f.list q low h n
local notation "P" => pageSum (W)
local notation "J" => Prod.fst (Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
def Layer.leftStream := OneTail.down (U) (T) (fun k => (T) k*r.F k) 1 0 (W).length
def Layer.rightStream := OneTail.stored (U) (T) (fun k => (T) k*r.F k) 1 (W).length
theorem completeProgram (hv : v.Encoded low) (lg : 484≤2^h) (wide : Series.density n ^ 7 ≤ 2^h) :
    (Win).M * (r.leftStream inv * applyTriangle (U) (-r.H) (P) 1 (R)) +
    (1-(Win).M) * (applyTriangle (U) (P) (-r.H) 1 (R) * (r.rightStream inv * (Win).M)) + (J) =
      pageProduct (W) := by
  have e := (r.realizes hv lg wide inv 1).1
  rw [mul_one] at e
  refine Eq.trans ?_ e
  unfold Layer.apply
  rw [mul_one]
  exact OneTail.correctionFormula (U) (T) r.F (Win) (OneTail.ready (Win) (B) r.links) (J)
#print axioms completeProgram
end EntryClock.Instance.Family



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
theorem physicalLayer (hv : v.Encoded low)
    (pre post ext : Port.Box K (2*g0) (FullSize) g0)
    (left : Ribbon.embeds s.c (LV) pre ((Layer).leftStream inv))
    (right : Ribbon.embeds s.c (LV) post ((Layer).rightStream inv))
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) := by
  let pair := v.corrections q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin inv hp zero
  obtain ⟨lo,hi,hl,hh,_⟩ := v.centerCalls q fit low h n cut d p space size f ok s hel origin hp zero
  refine ⟨Ribbon.whole pair.val.1 pair.val.2 lo hi pre post ext,?_⟩
  rw [←Family.completeProgram (Layer) inv hv lg wide]
  exact Ribbon.joinProgram (v.labelStable q low h n p (Zero0) origin)
    pair.property.1 pair.property.2 hl hh left right other
#print axioms physicalLayer
end EntryClock.Instance



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact
variable {K : Type} [CommRing K] {k m g : Nat}
variable (pos : 0<m) (a b lo hi pre post ext : Port.Box K k m g) (J : Nat) (rate : Nat → Nat)
include pos in
theorem togetherBill :
    (together a b).fee=a.fee+b.fee+3*m ∧
    (together a b).cost J rate=a.cost J rate+b.cost J rate := by
  rw [together,mix_fee _ pos,mix_cost _ _ _ pos,expense,expense,expense]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact ⟨congrArg (_+·) (Nat.mul_comm m 3),trivial⟩
include pos in
theorem wholeBill :
    let w := whole a b lo hi pre post ext
    w.fee=a.fee+b.fee+(lo.fee+lo.fee+hi.fee)+pre.fee+post.fee+ext.fee+6*m ∧
    w.cost J rate=a.cost J rate+b.cost J rate+(lo.cost J rate+lo.cost J rate+hi.cost J rate)+
      pre.cost J rate+post.cost J rate+ext.cost J rate := by
  simp only [whole,(togetherBill pos _ _ J rate).1,(togetherBill pos _ _ J rate).2,serial_fee,serial_cost]
  omega
#print axioms wholeBill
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
theorem paidLayer (hv : v.Encoded low)
    (pre post ext : Port.Box K (2*g0) (FullSize) g0)
    (left : Ribbon.embeds s.c (LV) pre ((Layer).leftStream inv))
    (right : Ribbon.embeds s.c (LV) post ((Layer).rightStream inv))
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      prog.fee=2*((Count)*((ell+1)*(ABox).fee+(3*ell+13)*(FullSize)))+12*(FullSize)+
        pre.fee+post.fee+ext.fee ∧
      ∀ J rate, prog.cost J rate=2*((Count)*((ell+1)*(ABox).cost J rate))+
        pre.cost J rate+post.cost J rate+ext.cost J rate := by
  let pair := v.corrections q fit low h n cut d p space size f ok room useRow z s hc lg wide hel origin inv hp zero
  obtain ⟨lo,hi,hl,hh,lof,hif,bills⟩ := v.centerCalls q fit low h n cut d p space size f ok s hel origin hp zero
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
#print axioms paidLayer
end EntryClock.Instance
end


section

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
def restore (w : Nat) (e : 0<ell) (start : Nat) : List (Port.Row K) :=
  if b : 0<(After) then
    [Ribbon.plusSeed (v.outerChart q low h n 0 (v.stillLive q low h n 0 rad (Nat.zero_le _) b) w e)
      (v.outerChart q low h n rad b w e) ptr weight start]
  else []
local notation "Rs" => v.restore q low h n rad ptr weight w e
local notation "Dst" => Ribbon.move c fr ((Rs) (Ribbon.Frame.p fr))
theorem restoreGood (g k : Nat) (src : 0<(From) → ptr≤fr.p ∧ fr.s ptr=(From))
    (cur : 0<(To) → fr.s fr.p=(To)) :
    Port.Good g (2^k) ((Rs) fr.p) fr.p fr.s ∧ (0<(To) → (Dst).s (Dst).p=(To)) := by
  unfold restore;split
  · next hn =>
    let a := v.outerChart q low h n 0 (v.stillLive q low h n 0 rad (Nat.zero_le _) hn) w e
    let b := v.outerChart q low h n rad hn w e
    have z := src a.pos
    have h0 := Ribbon.seedGood a b ptr weight c fr g k z.1 z.2 (cur b.pos)
    exact ⟨h0.1,fun _ => h0.2⟩
  next no =>
    refine ⟨trivial,fun pos => ?_⟩
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at pos
    exact False.elim (Nat.lt_irrefl _ pos)
theorem restoreBill (J start : Nat) (rate : Nat → Nat) :
    Port.bill (Port.scans 1) ((Rs) start) = 3*(To) ∧ Port.bill (Port.price J rate) ((Rs) start) = 0 := by
  unfold restore;split
  · exact Ribbon.seedBill _ _ _ _ _ J rate
  next no => simp only [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Port.bill,and_self]
#print axioms restoreGood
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
local notation "Rs" => v.restore q low h n rad ptr weight w e
local notation "Dst" => Ribbon.move c fr ((Rs) (Ribbon.Frame.p fr))
variable (y : Nat → Space S → K)
theorem restoreRead
    (src : v.ordinaryOutput q (g0:=g0) low h n p 0 (fr.data ptr) x origin)
    (cur : v.ordinaryOutput q (g0:=g0) low h n p rad (fr.data fr.p) y origin) :
    v.ordinaryOutput q (g0:=g0) low h n p rad ((Dst).data (Dst).p)
      (fun l i => x l i + weight*y l i) origin := by
  intro l i same valid keep bound
  have hn : 0<(After) := Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) valid keep)
  have h0 := v.stillLive q low h n 0 rad (Nat.zero_le _) hn
  have old := v.older low h n 0 rad (Nat.zero_le _) _ keep
  let a := v.outerChart q low h n 0 h0 w e
  let b := v.outerChart q low h n rad hn w e
  let yy := (p.read i.2).2
  let r := shortRank q (nowTape q yy)
  let u := currentKeys q yy
  let j := (p.read i.2).1
  have e0 := Ribbon.seedRead a b ptr weight c fr l i.1.2.2.2 (j,r,u,Graph.Signed.index i.1)
    ⟨trivial,shortValid q _,chartKeys q _,valid,keep⟩
  unfold a b at e0
  rw [v.exteriorNumber q low h n e rad hn j r u _ valid keep,
    v.exteriorNumber q low h n e 0 h0 j r u _ valid old] at e0
  unfold restore
  erw [dite_eq_left hn]
  refine e0.trans ?_
  exact congr (congrArg (fun z => fun b : K => z+b) (src l i same valid old bound))
    (congrArg (weight*·) (cur l i same valid keep bound))
#print axioms restoreRead
end EntryClock.Instance



namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring Graph
variable {K I : Type} [CommRing K] (d : Division K) (T F : Nat → Op K I)
def guarded (k n : Nat) := down (Native.liftDivision d) T (fun j => T j*F j) 1 k n
theorem gzero (k : Nat) : guarded d T F k 0=T k := by rw [guarded,down,mul_one]
theorem gsucc (k n : Nat) :
    guarded d T F k (n+1) = T k+Op.scalar (d.inv k)*(T k*F k*guarded d T F (k+1) n) := by
  rw [guarded,down,mul_one];rfl
theorem gseal (k n : Nat) (id : T k*T k=T k) : T k*guarded d T F k n=guarded d T F k n := by
  cases n with
  | zero => rw [gzero,id]
  | succ n =>
    have a : T k*(Op.scalar (d.inv k))=Op.scalar (d.inv k)*T k :=
      ((Native.liftDivision (I:=I) d).central k (T k)).symm
    rw [gsucc,left_distrib,id,←mul_assoc,a,mul_assoc,←mul_assoc (T k),←mul_assoc (T k) (T k),id]
#print axioms gseal
end PaperCompact.OneTail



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
local notation "T0" => OneTail.tailBank (Window0) (B)
variable (inv : Division K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "Step" => Family.Layer.F (Layer)
local notation "Pass" => OneTail.guarded inv (T0) (Step)
theorem shrinkDown (k t : Nat) (l : Nat) :
    ((T0) k).app (((Pass) k t).app (x l)) = ((Pass) k t).app (x l) := by
  have a : (T0) k*(T0) k=(T0) k := by
    apply Op.point;intro z i;simp only [OneTail.tailBank,Op.mul_apply,Native.read];split <;>rfl
  rw [←Op.mul_apply,OneTail.gseal inv _ _ k t a]
include lg wide in
theorem sinkValue (k t : Nat) (l : Nat) (i : Space S)
    (keep : v.retained low h n (usedRadius h n (k-(ell-1))) (Graph.Signed.index i.1)=true) :
    ((Pass) k (t+1)).app (x l) i =
      x l i + inv.inv k * ((Step) k).app (((T0) (k+1)).app (((Pass) (k+1) t).app (x l))) i := by
  rw [OneTail.gsucc,v.shrinkDown q fit low h n cut d p space size f ok inv x,Op.add_apply,
      Op.mul_apply,Op.scalar_apply,Op.mul_apply,Op.mul_apply,
      v.tailRead q fit low h n cut d p space size f ok k lg wide,ite_eq_left keep,
      v.tailRead q fit low h n cut d p space size f ok k lg wide,ite_eq_left keep]
#print axioms sinkValue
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s
def sink : Nat → Nat → List (Port.Row K)
  | k,0 => v.flex q low h n 0 ((Radius) k) 0 1 w hel
  | k,t+1 =>
    let a := sink (k+1) t
    let b := (Slide) k hc lg wide hel (k+1) a.length 1 a.length
    a ++ (b ++ v.restore q low h n ((Radius) k) 0 (inv.inv k) w hel (a.length+b.length))
local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
theorem sinkGood (k t : Nat) :
    let rs := (Sink) k t
    Port.Good g0 (2^(2*g0)) rs 0 (fun _ => (Full)) ∧
      (0<(Area) ((Radius) k) w ell →
        Port.finalSize rs 0 (fun _ => (Full)) rs.length=(Area) ((Radius) k) w ell) := by
  let y := Ribbon.base (Full) (K:=K) (fun _ _ _ => 0)
  induction t generalizing k with
  | zero =>
    have a := v.flexGood q low h n hel 0 ((Radius) k) 0 s.c y 1 g0 (2*g0) (fun _ => ⟨Nat.le_refl _,rfl⟩)
    rw [sink]
    simp only [Ribbon.move,y,Ribbon.base,Nat.zero_add] at a
    exact a
  | succ t ih =>
    let a := (Sink) (k+1) t
    let b := (Slide) k hc lg wide hel (k+1) a.length 1 a.length
    let x := Ribbon.move s.c y a
    let x' := Ribbon.move s.c x b
    have a0 := ih (k+1)
    have b0 := v.slideGood q fit low h n cut d size room useRow z s k hc lg wide hel (k+1) a.length 1 x
      (fun pos => ⟨by simp [x,Ribbon.move,y,Ribbon.base],a0.2 pos⟩)
    have c0 := v.restoreGood q low h n hel ((Radius) k) 0 s.c x' (inv.inv k) g0 (2*g0)
      (fun _ => ⟨Nat.zero_le _,(Port.Box.earlier _ _ _ (Nat.zero_le _)).trans
        (Port.Box.earlier _ _ _ (Nat.zero_le _))⟩) (by simpa only [x',b,x,y,Ribbon.move,Ribbon.base,Nat.zero_add] using b0.2)
    rw [sink]
    simp only [x',x,y,Ribbon.move,Ribbon.base,Nat.zero_add] at c0 b0
    refine ⟨?_,?_⟩
    · apply Port.Box.append_good a0.1
      rw [Nat.zero_add];exact Port.Box.append_good b0.1 c0.1
    simp only [Port.Box.append_size,List.length_append,Nat.zero_add,Nat.add_assoc] at c0 ⊢
    exact c0.2
#print axioms sinkGood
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s
local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
theorem fullArea (hel : 0<ell) : 0<(Full) := by
  let x := (AL).read 0
  have valid : (AL).ok x := (AL).valid 0 (AL).pos
  have keep : v.retained low h n 0 x=true := _root_.decide_eq_true (Nat.zero_le _)
  exact Nat.mul_pos hel (Nat.mul_pos (shortChart q).pos (Nat.mul_pos (All).pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) valid keep))))
theorem nameZero (h n ell : Nat) : usedRadius h n (0-(ell-1))=0 := by
  unfold usedRadius;split <;>omega
def sinkBox (t : Nat) : Port.Box K (2*g0) (Full) g0 where
  rows := (Sink) 0 t
  good := (v.sinkGood q fit low h n cut d size room useRow z s hc lg wide hel inv 0 t).1
  square := by
    have a := (v.sinkGood q fit low h n cut d size room useRow z s hc lg wide hel inv 0 t).2
    simp only [nameZero] at a
    exact a (v.fullArea q low h n hel)
#print axioms sinkBox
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
local notation "T0" => OneTail.tailBank (Window0) (B)
variable (inv : Division K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "Step" => Family.Layer.F (Layer)
local notation "Pass" => OneTail.guarded inv (T0) (Step)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s
local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Full" => v.area q low h n 0 w ell
variable (src : Port.Bank K) (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "Seed" => Ribbon.base (Full) src
include hp zero in
theorem sinkRead (start : v.ordinaryOutput q (g0:=g0) low h n p 0 src x origin) (k t : Nat) :
    let last := Ribbon.move s.c (Seed) ((Sink) k t)
    v.ordinaryOutput q (g0:=g0) low h n p ((Radius) k) (last.data last.p)
      (fun l => ((Pass) k t).app (x l)) origin := by
  induction t generalizing k with
  | zero =>
    rw [sink]
    have a := v.flexOutput q low h n hel 0 ((Radius) k) 0 s.c (Seed) 1 p x origin (g0:=g0) start
    intro last l i same valid keep bound
    have g := a l i same valid keep bound
    simp only [retained,Nat.zero_le,decide_true,ite_true,one_mul] at g
    dsimp only
    rw [OneTail.gzero,v.tailRead q fit low h n cut d p space size f ok k lg wide,ite_eq_left keep]
    exact g
  | succ t ih =>
    let a := (Sink) (k+1) t
    let first := Ribbon.move s.c (Seed) a
    let b := (Slide) k hc lg wide hel (k+1) first.p 1 first.p
    let second := Ribbon.move s.c first b
    have step := v.slideRead q fit low h n cut d p space size f ok room useRow z s k hc lg wide hel
      (k+1) first.p first (fun l => ((Pass) (k+1) t).app (x l)) origin hp zero (ih (k+1))
    have seed : v.ordinaryOutput q (g0:=g0) low h n p 0 (second.data 0) x origin := by
      have eq : second.data 0=src := (Port.old _ _ _ _ _ (Nat.zero_le _)).trans
        (Port.old _ _ _ _ _ (Nat.zero_le _))
      rw [eq];exact start
    have y := v.restoreRead q low h n hel ((Radius) k) 0 s.c second (inv.inv k) p x origin _ seed step
    intro last l i same valid keep bound
    have u := y l i same valid keep bound
    dsimp only
    rw [v.sinkValue q fit low h n cut d p space size f ok lg wide inv x k t l i keep]
    unfold last
    rw [sink,Ribbon.compose,Ribbon.compose]
    simp only [second,b,first,a,Ribbon.move,Ribbon.base,Nat.zero_add] at u ⊢
    exact u
#print axioms sinkRead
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
local notation "T0" => OneTail.tailBank (Window0) (B)
variable (inv : Division K) (x : Nat → Space S → K) (origin : Nat → Space S)
local notation "Step" => Family.Layer.F (Layer)
local notation "Pass" => OneTail.guarded inv (T0) (Step)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s
local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Full" => v.area q low h n 0 w ell
variable (src : Port.Bank K) (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "Seed" => Ribbon.base (Full) src
local notation "Box0" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv
include hp zero in
theorem sinkRun (start : v.ordinaryInput q (g0:=g0) low h n p 0 src x origin) (t : Nat) :
    v.ordinaryOutput q (g0:=g0) low h n p 0 (((Box0) t).eval s.c src)
      (fun l => ((Pass) 0 t).app (x l)) origin := by
  have a := v.sinkRead q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv x origin src hp zero
    (v.ordinaryBack q low h n p 0 src x origin start) 0 t
  simp only [Ribbon.move,Ribbon.base,Nat.zero_add,nameZero] at a
  exact a
#print axioms sinkRun
end EntryClock.Instance



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Port
variable {K X : Type} [CommRing K] (a b : Codec X) (f : X → Bool)
theorem countGate (n : Nat) (g : Nat → Bool) :
    total n (fun i => if g i then 1 else 0) = ((List.range n).filter g).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih,List.range_succ,List.filter_append,List.length_append]
    cases h : g n <;> simp [h]
theorem sparseCount (ok : ∀ x, a.ok x → f x=true → b.ok x) :
    total a.size (fun i => if f (a.read i) then 1 else 0) ≤ b.size := by
  let xs := (List.range a.size).filter (fun i => f (a.read i))
  let p := fun i => (b.rank (a.read i)).val
  have dec (i) (hi : i ∈ xs) :
      (a.rank (b.read (p i))).val=i := by
    obtain ⟨lt,valid⟩ := List.mem_filter.mp hi
    have e := List.mem_range.mp lt
    rw [show p i=(b.rank (a.read i)).val from rfl,b.read_rank _ (ok _ (a.valid _ e) valid),a.rank_read _ e]
  have sub : xs.map p ⊆ List.range b.size := by
    intro y hy;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (b.rank _).isLt
  have seen : (xs.map p).Nodup := by
    have h : xs.Nodup := List.Pairwise.sublist List.filter_sublist List.nodup_range
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ h)
    intro i j hi hj ne eq
    exact ne ((dec i hi).symm.trans ((congrArg (fun z => (a.rank (b.read z)).val) eq).trans (dec j hj)))
  have h := seen.length_le_of_subset sub
  rw [List.length_map,List.length_range] at h
  rw [countGate _ (fun i => f (a.read i))]
  exact h
theorem totalPlus (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega
#print axioms sparseCount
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
def climb (t start : Nat) :=
  let a := Ribbon.launch ((Plane) t) start
  a ++ v.flex q low h n ((Radius) t) ((Radius) (t+1)) (start+a.length) (inv.inv t) w hel
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
def climbList : Nat → List (Port.Row K)
  | 0 => []
  | k+1 =>
    let a := climbList k
    a ++ (Cl) k a.length
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
theorem climbGood (sz : 0<(Ext) → fr.s fr.p=(Ext)) :
    Port.Good g0 (2^(2*g0)) ((Cl) clock fr.p) fr.p fr.s ∧
    (0<(Area) ((Radius) (clock+1)) w ell → (Step).s (Step).p=(Area) ((Radius) (clock+1)) w ell) := by
  have a := Ribbon.launchGood (Ord) s.c fr sz
  let b := Ribbon.move s.c fr (Ribbon.launch (Ord) fr.p)
  have y := v.flexGood q low h n hel ((Radius) clock) ((Radius) (clock+1)) b.p s.c b (inv.inv clock)
    g0 (2*g0) (fun h0 => ⟨Nat.le_refl _,a.2 h0⟩)
  simp only [climb,Ribbon.compose]
  exact ⟨Port.Box.append_good a.1 y.1,y.2⟩
#print axioms climbGood
end EntryClock.Instance



namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring Graph
variable {K I : Type} [CommRing K] (d : Division K) (T F : Nat → Op K I)
def archive (k : Nat) := save (Native.liftDivision d) T (fun j => T j*F j) 1 k
def headAt (k : Nat) := (archive d T F k).1
def collect (k : Nat) := gatherList (headAt d T F k::(archive d T F k).2)
theorem headZero : headAt d T F 0=1 := rfl
theorem headSucc (k : Nat) :
    headAt d T F (k+1) = T (k+1)*(Op.scalar (d.inv k)*(T k*F k*headAt d T F k)) := rfl
theorem collectZero : collect d T F 0=1 := by
  rw [collect,headZero,archive,save];simp only [gatherList,AddCommMonoid.zero_add]
theorem collectSucc (k : Nat) :
    collect d T F (k+1)=collect d T F k+headAt d T F (k+1) := rfl
#print axioms collectSucc
end PaperCompact.OneTail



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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "T0" => OneTail.tailBank (Window0) (B)
local notation "F0" => Family.Layer.F (Layer)
local notation "Up" => OneTail.headAt inv (T0) (F0)
variable (x : Nat → Space S → K) (origin : Nat → Space S) (src : Port.Bank K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
include hp zero in
theorem climbRead
    (input : v.ordinaryOutput q (g0:=g0) low h n p (R0) (fr.data fr.p)
      (fun l => ((Up) clock).app (x l)) origin) :
    v.ordinaryOutput q (g0:=g0) low h n p ((Radius) (clock+1)) ((Step).data (Step).p)
      (fun l => ((Up) (clock+1)).app (x l)) origin := by
  have z0 := v.ordinarySame q low h n p (R0) (fr.data fr.p) _ origin hp zero input
  have z1 := v.invoke q fit low h n cut d p space size f ok room useRow z s clock hc lg wide hel _ origin fr z0
  let b := Ribbon.move s.c fr (Ribbon.launch (Ord) fr.p)
  have z2 := v.flexOutput q low h n hel (R0) ((Radius) (clock+1)) b.p s.c b (inv.inv clock)
    p _ origin z1
  intro l i same val keep bound
  have y := z2 l i same val keep bound
  simp only [climb,Ribbon.compose]
  refine y.trans ?_
  rw [OneTail.headSucc,Op.mul_apply,
    v.tailRead q fit low h n cut d p space size f ok (clock+1) lg wide,ite_eq_left keep,
    Op.mul_apply,Op.scalar_apply,Op.mul_apply,Op.mul_apply,
    v.tailRead q fit low h n cut d p space size f ok clock lg wide]
  dsimp only
  split <;> first | rfl | rw [mul_zero]
#print axioms climbRead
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "T0" => OneTail.tailBank (Window0) (B)
local notation "F0" => Family.Layer.F (Layer)
local notation "Up" => OneTail.headAt inv (T0) (F0)
variable (x : Nat → Space S → K) (origin : Nat → Space S) (src : Port.Bank K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
include hp zero in
theorem climbTrace (start : v.ordinaryOutput q (g0:=g0) low h n p 0 src x origin) (t : Nat) :
    let last := Ribbon.move s.c (Ribbon.base (Full) src) ((Cs) t)
    v.ordinaryOutput q (g0:=g0) low h n p ((Radius) t) (last.data last.p)
      (fun l => ((Up) t).app (x l)) origin := by
  induction t with
  | zero =>
    simp only [nameZero,OneTail.headZero,show ∀ r : Space S → K,(1:Op K (Space S)).app r=r from
      fun _ => funext fun _ => Op.one_apply ..]
    exact start
  | succ t ih =>
    let y := Ribbon.move s.c (Ribbon.base (Full) src) ((Cs) t)
    have z := v.climbRead q fit low h n cut d p space size f ok room useRow z s t hc lg wide hel inv y x origin hp zero ih
    rw [climbList,Ribbon.compose]
    simp only [y,Ribbon.move,Ribbon.base,Nat.zero_add] at z ⊢
    exact z
#print axioms climbTrace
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "V" => fun k => (Area) ((Radius) k) w ell
theorem climbSize (t : Nat) :
    let a := (Cs) t
    Port.Good g0 (2^(2*g0)) a 0 (fun _ => (Full)) ∧
      ∀ i, i≤t → 0<(V) i →
       ((Cs) i).length≤a.length ∧ Port.finalSize a 0 (fun _ => (Full)) ((Cs) i).length=(V) i := by
  induction t with
  | zero =>
    refine ⟨trivial,?_⟩
    intro i hi _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp only [nameZero]
    exact ⟨Nat.le_refl _,rfl⟩
  | succ t ih =>
    let a := (Cs) t
    let y := Ribbon.move s.c (Ribbon.base (Full) (fun _ _ _ => 0)) a
    have b := v.climbGood q fit low h n cut d size room useRow z s t hc lg wide hel inv y (by
      intro pos
      simp only [y,Ribbon.move,Ribbon.base,Nat.zero_add]
      exact (ih.2 t (Nat.le_refl _) pos).2)
    simp only [y,Ribbon.move,Ribbon.base,Nat.zero_add] at b
    rw [climbList]
    refine ⟨?_,?_⟩
    · apply Port.Box.append_good ih.1;rw [Nat.zero_add];exact b.1
    intro i hi pos
    simp only [List.length_append,Port.Box.append_size,Nat.zero_add]
    by_cases h0 : i=t+1
    · subst i
      rw [climbList,List.length_append]
      exact ⟨Nat.le_refl _,b.2 pos⟩
    have e := ih.2 i (by omega) pos
    exact ⟨Nat.le_trans e.1 (Nat.le_add_right ..),(Port.Box.earlier _ _ _ e.1).trans e.2⟩
#print axioms climbSize
end EntryClock.Instance



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Port
variable {K X : Type} [CommRing K] (a : Codec X)
structure Parcel (a : Codec X) where
  live : X → Bool
  pos : X → Nat
  size : Nat
  legal : ∀ x, a.ok x → live x=true → pos x < size
  sparse : total a.size (fun i => if live (a.read i) then 1 else 0) ≤ size
variable (b : Nat → Parcel a) (ptr : Nat → Nat)
def gatherEdge (i : Nat) (x : X) : List (Edge K) :=
  if (b i).live x then [⟨ptr i,(b i).pos x,1,0⟩] else []
def gathered (x : X) : Nat → List (Edge K)
  | 0 => gatherEdge a b ptr 0 x
  | t+1 => gatherEdge a b ptr (t+1) x ++ gathered x t
def gatherRow (t : Nat) : Row K :=
  ⟨0,a.size,fun i => gathered a b ptr (a.read i) t,a.pos,Nat.one_dvd _⟩
theorem gatherLegal (t p g k : Nat) (s : Shape)
    (valid : ∀ i, i≤t → 0<(b i).size → ptr i≤p ∧ s (ptr i)=(b i).size) :
    Good g (2^k) [gatherRow (K:=K) a b ptr t] p s := by
  refine ⟨⟨.inl rfl,?_⟩,trivial⟩
  intro i hi e he
  have edge (j : Nat) (hj : j≤t) (hx : e ∈ gatherEdge a b ptr j (a.read i)) :
      e.src≤p ∧ e.rank<s e.src ∧ e.mask<2^k := by
    unfold gatherEdge at hx;split at hx
    · next h =>
      obtain rfl := List.mem_singleton.mp hx
      have lt := (b j).legal _ (a.valid _ hi) h
      have v := valid j hj (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
      exact ⟨v.1,Nat.lt_of_lt_of_eq lt v.2.symm,Nat.pow_pos (by decide)⟩
    · exact False.elim (List.not_mem_nil hx)
  have all (u : Nat) (hu : u≤t) (hx : e ∈ gathered a b ptr (a.read i) u) :
      e.src≤p ∧ e.rank<s e.src ∧ e.mask<2^k := by
    induction u with
    | zero => exact edge _ hu hx
    | succ u ih =>
      rw [gathered,List.mem_append] at hx
      exact hx.elim (edge _ hu) (ih (by omega))
  exact all t (Nat.le_refl _) he
#print axioms gatherLegal
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Port
variable {K X : Type} [CommRing K] (a : Codec X)
variable (b : Nat → Parcel a) (ptr : Nat → Nat)
theorem gatherPrice (t J : Nat) (rate : Nat → Nat) :
    scans 1 (gatherRow (K:=K) a b ptr t) ≤ a.size+total (t+1) (fun i => (b i).size) ∧
    price J rate (gatherRow (K:=K) a b ptr t)=0 := by
  have e (k : Nat) : total a.size (fun i => (gatherEdge (K:=K) a b ptr k (a.read i)).length) ≤ (b k).size := by
    have z (i : Nat) : (gatherEdge (K:=K) a b ptr k (a.read i)).length=if (b k).live (a.read i) then 1 else 0 := by
      unfold gatherEdge;split <;>rfl
    simp only [z];exact (b k).sparse
  refine ⟨?_,rfl⟩
  rw [scans,Nat.one_mul]
  apply Nat.add_le_add_left
  change total a.size (fun i => (gathered (K:=K) a b ptr (a.read i) t).length) ≤ _
  induction t with
  | zero => exact Nat.le_trans (e 0) (Nat.le_add_left ..)
  | succ t ih =>
    simp only [gathered,List.length_append]
    rw [totalPlus,total.eq_2 (fun i => (b i).size) (t+1),Nat.add_comm]
    exact Nat.add_le_add ih (e (t+1))

theorem gatherApply (c : K) (x : Store K) (l d : Nat) (u : X) (hu : a.ok u)
    (z r : Nat → K) (r0 : r 0=z 0) (rs : ∀ k, r (k+1)=r k+z (k+1)) (t : Nat)
    (ok : ∀ k, k≤t → (if (b k).live u then x (ptr k) l d ((b k).pos u) else 0)=z k) :
    (gatherRow a b ptr t).eval (Window.arithmetic c) x l d (a.rank u).val = r t := by
  simp only [Row.eval,gatherRow,ite_true,a.read_rank u hu]
  induction t with
  | zero =>
    rw [r0,←ok 0 (Nat.le_refl _),gathered,gatherEdge]
    split <;> simp only [sumEdges,Window.arithmetic,Nat.xor_zero,one_mul,add_zero]
  | succ t ih =>
    rw [gathered,rs,←ok _ (Nat.le_refl _),←ih (fun k hk => ok k (by omega)),gatherEdge]
    split
    · simp only [List.cons_append,List.nil_append,sumEdges,Window.arithmetic,Nat.xor_zero,one_mul]
      exact AddCommMonoid.add_comm ..
    · simp only [List.nil_append,add_zero]
#print axioms gatherPrice
#print axioms gatherApply
end EntryClock.Instance.Ribbon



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
theorem allPositive : 0<(Before) := by
  let x := (AL).read 0
  have valid : (AL).ok x := (AL).valid 0 (AL).pos
  have keep : v.retained low h n 0 x=true := _root_.decide_eq_true (Nat.zero_le _)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) valid keep)
def allOuter (w : Nat) (e : 0<ell) := v.outerChart q low h n 0 (v.allPositive q low h n) w e
local notation "Cell" => Fin ell × Ranks q × AllKeys w × Control
local notation "Whole" => v.allOuter q low h n w e
local notation "Num" => v.outerNumber q low h n rad (w:=w) (ell:=ell)
def depot (w : Nat) (e : 0<ell) : Ribbon.Parcel (v.allOuter q low h n w e) where
  live y := (New) y.2.2.2
  pos y := v.outerNumber q low h n rad y.1 y.2.1 y.2.2.1 y.2.2.2
  size := v.area q low h n rad w ell
  legal y ok keep := Ribbon.numLt q y.1 y.2.1
    (Port.below (((Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)).rank y.2.2.1).isLt)
      (Route.below (AL) ok.2.2.2.1 keep))
  sparse := by
    let a := v.allOuter q low h n w e
    by_cases pos : 0<(After)
    · exact Ribbon.sparseCount a (v.outerChart q low h n rad pos w e) (fun y => (New) y.2.2.2)
        (fun _ ok keep => ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,keep⟩)
    have no (i : Nat) (hi : i<a.size) : ¬ (New) (a.read i).2.2.2=true :=
      fun h => pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) (a.valid i hi).2.2.2.1 h))
    have z (n : Nat) (hn : n≤a.size) :
        total n (fun i => if (New) (a.read i).2.2.2 then 1 else 0)=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [total,ih (by omega),ite_eq_right (no n hn)]
    exact Nat.le_trans (Nat.le_of_eq (z _ (Nat.le_refl _))) (Nat.zero_le _)
#print axioms depot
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "T0" => OneTail.tailBank (Window0) (B)
local notation "F0" => Family.Layer.F (Layer)
local notation "Up" => OneTail.headAt inv (T0) (F0)
variable (x : Nat → Space S → K) (origin : Nat → Space S) (src : Port.Bank K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "A" => v.allOuter q low h n w hel
local notation "Batches" => fun j => v.depot q low h n ((Radius) j) w hel
local notation "Ptrs" => fun j => List.length ((Cs) j)
local notation "StepRow" => Ribbon.gatherRow (K:=K) (A) (Batches) (Ptrs)
local notation "V" => fun k => (Area) ((Radius) k) w ell
theorem archiveAt (t j : Nat) (hj : j≤t) :
    Port.run (Window.arithmetic s.c) ((Cs) t) 0 (fun _ => src) ((Cs) j).length =
      Port.run (Window.arithmetic s.c) ((Cs) j) 0 (fun _ => src) ((Cs) j).length := by
  have pre (t' : Nat) (a : j≤t') : ((Cs) j).length ≤ ((Cs) t').length := by
    induction t' with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero a; exact Nat.le_refl _
    | succ l ih =>
      by_cases b : j=l+1
      · rw [b];exact Nat.le_refl _
      rw [climbList,List.length_append]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
  induction t with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj;rfl
  | succ t ih =>
    by_cases b : j=t+1
    · rw [b]
    have e : j≤t := by omega
    rw [climbList,Port.run_append,Nat.zero_add,Port.old _ _ _ _ _ (pre t e),ih e]
def riseBox (t : Nat) : Port.Box K (2*g0) (Full) g0 where
  rows := (Cs) t ++ [(StepRow) t]
  good := by
    have a := v.climbSize q fit low h n cut d size room useRow z s hc lg wide hel inv t
    apply Port.Box.append_good a.1
    rw [Nat.zero_add]
    exact Ribbon.gatherLegal (A) (Batches) (Ptrs) t _ g0 (2*g0) _ a.2
  square := by
    simp only [List.length_append,List.length_singleton,Port.Box.append_size,Port.finalSize,Nat.zero_add,Port.put,ite_true,
      Ribbon.gatherRow]
    rfl
#print axioms riseBox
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "T0" => OneTail.tailBank (Window0) (B)
local notation "F0" => Family.Layer.F (Layer)
local notation "Up" => OneTail.headAt inv (T0) (F0)
variable (x : Nat → Space S → K) (origin : Nat → Space S) (src : Port.Bank K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "A" => v.allOuter q low h n w hel
local notation "Batches" => fun j => v.depot q low h n ((Radius) j) w hel
local notation "Ptrs" => fun j => List.length ((Cs) j)
local notation "StepRow" => Ribbon.gatherRow (K:=K) (A) (Batches) (Ptrs)
local notation "V" => fun k => (Area) ((Radius) k) w ell
local notation "Vec" => Port.run (Window.arithmetic s.c)
local notation "Cell" => Fin ell × Ranks q × AllKeys w × Control
def location (i : Space S) : Cell :=
  ((p.read i.2).1,shortRank q (nowTape q (p.read i.2).2),currentKeys q (p.read i.2).2,Graph.Signed.index i.1)
include hp zero in
theorem archiveValue (start : v.ordinaryOutput q (g0:=g0) low h n p 0 src x origin)
    (l : Nat) (i : Space S) (same : v.sameOuter q p (origin l) i)
    (valid : (AL).ok (Graph.Signed.index i.1)) (bound : i.1.2.2.2 < 2^(2*g0))
    (t j : Nat) (hj : j≤t) :
    let point := location q p i
    let b := (Batches) j
    (if b.live point then (Vec) ((Cs) t) 0 (fun _ => src) ((Cs) j).length l i.1.2.2.2 (b.pos point)
      else 0) = ((Up) j).app (x l) i := by
  intro point b
  have e0 : b.live point=v.retained low h n ((Radius) j) (Graph.Signed.index i.1) := rfl
  rw [e0]
  split
  · next keep =>
    rw [v.archiveAt q fit low h n cut d size room useRow z s hc lg wide hel inv src t j hj]
    have a := v.climbTrace q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv
      x origin src hp zero start j l i same valid keep bound
    simp only [Ribbon.move,Ribbon.base,Nat.zero_add] at a
    exact a
  next no =>
    cases j with
    | zero => exact False.elim (no (by simp only [nameZero,retained,Nat.zero_le,decide_true]))
    | succ j =>
      rw [OneTail.headSucc,Op.mul_apply,v.tailRead q fit low h n cut d p space size f ok (j+1) lg wide,ite_eq_right no]
#print axioms archiveValue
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "T0" => OneTail.tailBank (Window0) (B)
local notation "F0" => Family.Layer.F (Layer)
local notation "Up" => OneTail.headAt inv (T0) (F0)
variable (x : Nat → Space S → K) (origin : Nat → Space S) (src : Port.Bank K)
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
local notation "A" => v.allOuter q low h n w hel
local notation "Batches" => fun j => v.depot q low h n ((Radius) j) w hel
local notation "Ptrs" => fun j => List.length ((Cs) j)
local notation "StepRow" => Ribbon.gatherRow (K:=K) (A) (Batches) (Ptrs)
local notation "V" => fun k => (Area) ((Radius) k) w ell
local notation "Vec" => Port.run (Window.arithmetic s.c)
local notation "Cell" => Fin ell × Ranks q × AllKeys w × Control
local notation "Box0" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Collected" => OneTail.collect inv (T0) (F0)
include hp zero in
theorem riseRun (input : v.ordinaryInput q (g0:=g0) low h n p 0 src x origin) (t : Nat) :
    v.ordinaryOutput q (g0:=g0) low h n p 0 (((Box0) t).eval s.c src)
      (fun l => ((Collected) t).app (x l)) origin := by
  have start := v.ordinaryBack q low h n p 0 src x origin input
  intro l i same valid keep bound
  have h0 : (A).ok (location q p i) := ⟨trivial,shortValid q _,chartKeys q _,valid,keep⟩
  have step := v.archiveValue q fit low h n cut d p space size f ok room useRow z s hc lg wide hel
    inv x origin src hp zero start l i same valid bound t
  have val := Ribbon.gatherApply (A) (Batches) (Ptrs) s.c ((Vec) ((Cs) t) 0 (fun _ => src))
    l i.1.2.2.2 (location q p i) h0 (fun j => ((Up) j).app (x l) i)
    (fun j => ((Collected) j).app (x l) i)
    (by rw [OneTail.collectZero,OneTail.headZero])
    (by intro k;rw [OneTail.collectSucc,Op.add_apply]) t step
  have eq : ((A).rank (location q p i)).val = v.outerNumber q low h n 0 (p.read i.2).1
      (shortRank q (nowTape q (p.read i.2).2)) (currentKeys q (p.read i.2).2) (Graph.Signed.index i.1) :=
    v.exteriorNumber q low h n hel 0 (v.allPositive q low h n) _ _ _ _ valid keep
  rw [eq] at val
  simp only [Port.Box.eval,riseBox,List.length_append,List.length_singleton,Port.run_append,
    Nat.zero_add,Port.newest]
  exact val
#print axioms riseRun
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
local notation "B" => Family.radius h n
local notation "Win" => Native.window (Family.Layer.sup (Layer)) (fun i => v.offset low h n (Graph.Signed.index (Prod.fst i)))
  (2^h-(B)) (2^h+(B)) (Family.Layer.rise (Layer))
local notation "Out" => Prod.fst (Family.Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=n))
local notation "Span" => List.length (f.list q low h n)
local notation "Sink" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
local notation "Rise" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv (Span)
include hp zero in
theorem streamPair :
    ∃ pre post : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) pre ((Layer).leftStream inv) ∧
      Ribbon.embeds s.c (LV) post ((Layer).rightStream inv) ∧
      pre.fee=(Sink).fee ∧ post.fee=(Rise).fee ∧
      ∀ J rate, pre.cost J rate=(Sink).cost J rate ∧ post.cost J rate=(Rise).cost J rate := by
  rw [nameZero]
  refine ⟨(Sink),(Rise),?_,?_,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  · intro x src u
    have y := v.sinkRun q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv
      x origin src hp zero u (Span)
    exact v.ordinarySame q low h n p 0 _ _ origin hp zero y
  · intro x src u
    have y := v.riseRun q fit low h n cut d p space size f ok room useRow z s hc lg wide hel inv
      x origin src hp zero u (Span)
    exact v.ordinarySame q low h n p 0 _ _ origin hp zero y
#print axioms streamPair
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "V" => fun k => (Area) ((Radius) k) w ell
variable (J : Nat) (rate : Nat → Nat)
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel
theorem slideBill (prev ptr : Nat) (weight : K) (start : Nat) :
    Port.bill (Port.scans 1) ((Slide) prev ptr weight start) ≤ 2*(V) clock+(Ord).fee ∧
    Port.bill (Port.price J rate) ((Slide) prev ptr weight start) ≤ (Ord).cost J rate := by
  have x := v.flexBill q low h n hel ((Radius) prev) (R0) ptr weight J rate (w:=w)
  unfold slide
  rw [Port.Box.append_fee,Port.Box.append_fee,x.2,Nat.zero_add]
  exact ⟨Nat.add_le_add x.1 (Ribbon.launchBill (Ord) _ J rate).1,(Ribbon.launchBill (Ord) _ J rate).2⟩
theorem climbBill (start : Nat) :
    Port.bill (Port.scans 1) ((Cl) clock start) ≤ (Ord).fee+2*(V) (clock+1) ∧
    Port.bill (Port.price J rate) ((Cl) clock start) ≤ (Ord).cost J rate := by
  have x := v.flexBill q low h n hel (R0) ((Radius) (clock+1))
    (start+(Ribbon.launch (Ord) start).length) (inv.inv clock) J rate (w:=w)
  unfold climb
  rw [Port.Box.append_fee,Port.Box.append_fee,x.2,Nat.add_zero]
  exact ⟨Nat.add_le_add (Ribbon.launchBill (Ord) _ J rate).1 x.1,(Ribbon.launchBill (Ord) _ J rate).2⟩
#print axioms climbBill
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "V" => fun k => (Area) ((Radius) k) w ell
variable (J : Nat) (rate : Nat → Nat)
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Sink" => v.sink q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Box0" => v.sinkBox q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "S0" => fun k => Port.Box.fee ((Plane) k) + 5*(V) k
local notation "P0" => fun k => Port.Box.cost ((Plane) k) J rate
theorem sinkCount (k t : Nat) :
    Port.bill (Port.scans 1) ((Sink) k t) + Port.total k (S0) ≤
      2*(V) (k+t) + Port.total (k+t) (S0) ∧
    Port.bill (Port.price J rate) ((Sink) k t)+Port.total k (P0)≤Port.total (k+t) (P0) := by
  induction t generalizing k with
  | zero =>
    rw [sink]
    have a := v.flexBill q low h n hel 0 ((Radius) k) 0 1 J rate (w:=w)
    rw [a.2,Nat.zero_add,Nat.add_zero]
    exact ⟨Nat.add_le_add_right a.1 _,Nat.le_refl _⟩
  | succ t ih =>
    let a := (Sink) (k+1) t
    let b := v.slide q fit low h n cut d size room useRow z s k hc lg wide hel (k+1) a.length 1 a.length
    have h0 := ih (k+1)
    have c0 := v.slideBill q fit low h n cut d size room useRow z s k hc lg wide hel J rate (k+1) a.length 1 a.length
    have d0 := v.restoreBill q low h n hel ((Radius) k) 0 (inv.inv k) J (a.length+b.length) rate (w:=w)
    rw [Port.total.eq_2 _ k,Port.total.eq_2 (P0) k] at h0
    rw [sink,Port.Box.append_fee,Port.Box.append_fee,Port.Box.append_fee,Port.Box.append_fee,
      show k+t.succ=k+1+t by omega]
    unfold b a at *
    dsimp only [area] at *
    omega
theorem sinkCost (t : Nat) :
    ((Box0) t).fee ≤ 2*(V) t + Port.total t (S0) ∧
    ((Box0) t).cost J rate ≤ Port.total t (P0) := by
  have h0 := v.sinkCount q fit low h n cut d size room useRow z s hc lg wide hel inv J rate 0 t
  rw [Nat.zero_add] at h0
  exact h0
#print axioms sinkCost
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
variable (inv : Division K)
local notation "Radius" => fun k => usedRadius h n (k-(ell-1))
local notation "Area" => v.area q low h n
local notation "Full" => (Area) 0 w ell
local notation "Plane" => fun t => v.ordinaryBox q fit low h n cut d room useRow z s t hc lg wide hel size
local notation "Cl" => v.climb q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "Cs" => v.climbList q fit low h n cut d size room useRow z s hc lg wide hel inv
variable (fr : Ribbon.Frame K)
local notation "Step" => Ribbon.move s.c fr ((Cl) clock (Ribbon.Frame.p fr))
local notation "V" => fun k => (Area) ((Radius) k) w ell
variable (J : Nat) (rate : Nat → Nat)
local notation "Slide" => v.slide q fit low h n cut d size room useRow z s clock hc lg wide hel
local notation "Box0" => v.riseBox q fit low h n cut d size room useRow z s hc lg wide hel inv
local notation "S0" => fun k => Port.Box.fee ((Plane) k) + 2*(V) (k+1)
local notation "P0" => fun k => Port.Box.cost ((Plane) k) J rate
local notation "A" => v.allOuter q low h n w hel
local notation "Batches" => fun j => v.depot q low h n ((Radius) j) w hel
local notation "Ptrs" => fun j => List.length ((Cs) j)
theorem climbCount (t : Nat) :
    Port.bill (Port.scans 1) ((Cs) t) ≤ Port.total t (S0) ∧
    Port.bill (Port.price J rate) ((Cs) t)≤Port.total t (P0) := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    have a := v.climbBill q fit low h n cut d size room useRow z s t hc lg wide hel inv J rate ((Cs) t).length
    rw [climbList,Port.Box.append_fee,Port.Box.append_fee,Port.total,Port.total]
    exact ⟨Nat.add_le_add ih.1 a.1,Nat.add_le_add ih.2 a.2⟩
theorem riseCost (t : Nat) :
    ((Box0) t).fee ≤ Port.total t (S0) + (V) 0 + Port.total (t+1) (V) ∧
    ((Box0) t).cost J rate ≤ Port.total t (P0) := by
  have a := v.climbCount q fit low h n cut d size room useRow z s hc lg wide hel inv J rate t
  have y := Ribbon.gatherPrice (K:=K) (A) (Batches) (Ptrs) t J rate
  unfold Port.Box.fee Port.Box.cost riseBox
  simp only [Port.Box.append_fee,Port.bill,Nat.add_zero]
  rw [y.2,Nat.add_zero,Nat.add_assoc,nameZero]
  exact ⟨Nat.add_le_add a.1 y.1,a.2⟩
#print axioms riseCost
end EntryClock.Instance
end
