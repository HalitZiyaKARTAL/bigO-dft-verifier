import Submission.HalitZiyaKARTAL_12_StreamCostsAndCentralBands




section

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
structure Meter (K : Type) where
  c : K
  k : Nat
  g : Nat
  J : Nat
  rate : Nat → Nat
variable {s : Meter K}
def Fits (s : Meter K) (D : View K X m) (a : Op K X) (u r : Nat) :=
  ∃ B : Port.Box K s.k m s.g, embeds s.c D B a ∧ B.fee≤u ∧ B.cost s.J s.rate≤r
def RouteOp (s : Meter K) (D : View K X m) (E : View K X n) (a : Op K X) (u r : Nat) :=
  ∀ i, ∃ rs : List (Port.Row K), bill (scans 1) rs≤u ∧ bill (price s.J s.rate) rs≤r ∧
    ∀ fr : Frame K, fr.p=i → (0<m → fr.s fr.p=m) →
      let z := move s.c fr rs
      Good s.g (2^s.k) rs fr.p fr.s ∧ (0<n → z.s z.p=n) ∧
        ∀ x, D.rep (fr.data fr.p) x → E.rep (z.data z.p) (fun l => a.app (x l))
theorem RouteOp.thenOp (h : RouteOp s D E a u r) (j : RouteOp s E F b v t) :
    RouteOp s D F (b*a) (u+v) (r+t) := by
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
theorem Fits.routeOp (h : Fits s D a u r) (st : stable D) : RouteOp s D D a u r := by
  obtain ⟨B,e,x,y⟩ := h
  intro i
  have j := launchBill B i s.J s.rate
  refine ⟨launch B i,Nat.le_trans j.1 x,Nat.le_trans j.2 y,?_⟩
  intro fr eq hs
  subst i
  have w := launchGood B s.c fr hs
  exact ⟨w.1,w.2,fun f p => st (e f _ p) (fun l d i hi => (launchRead B s.c fr l d i hi).symm)⟩
theorem RouteOp.fits (h : RouteOp s D D a u r) (pos : 0<m) : Fits s D a u r := by
  obtain ⟨rs,x,y,hr⟩ := h 0
  have w (src : Port.Bank K) := hr (base m src) rfl (fun _ => rfl)
  have z := w (fun _ _ _ => 0)
  refine ⟨⟨rs,z.1,by simpa only [move,base,Nat.zero_add] using z.2.1 pos⟩,?_,x,y⟩
  intro f src h
  simpa only [move,base,Nat.zero_add,Port.Box.eval] using (w src).2.2 f h
#print axioms RouteOp.fits
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
theorem Fits.bound (h : Fits s D a u r) (hu : u≤v) (hr : r≤t) : Fits s D a v t := by
  obtain ⟨B,e,x,y⟩ := h
  exact ⟨B,e,Nat.le_trans x hu,Nat.le_trans y hr⟩
theorem Fits.add (h : Fits s D a u r) (j : Fits s D b v t) (pos : 0<m) :
    Fits s D (a+b) (u+v+3*m) (r+t) := by
  obtain ⟨A,e,x,y⟩ := h
  obtain ⟨B,f,z,w⟩ := j
  have u := togetherBill pos A B s.J s.rate
  exact ⟨together A B,collect e f,u.1 ▸ Nat.add_le_add_right (Nat.add_le_add x z) _,
    u.2 ▸ Nat.add_le_add y w⟩
theorem Fits.blank (e : emptyRead D) (no : ¬0<m) : Fits s D a u r :=
  ⟨Port.Box.skip,fun _ _ _ => e (Nat.eq_zero_of_not_pos no) _ _,Nat.zero_le _,Nat.zero_le _⟩
theorem Fits.zero (e : emptyRead D) (z : zeros D) : Fits s D 0 m 0 := by
  by_cases pos : 0<m
  · let B : Port.Box K s.k m s.g :=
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
  exact Fits.blank e pos
variable {I : Type}
structure Mesh (s : Meter K) (idx : X → I) where
  width : Filter I → Nat
  grid : (u : Filter I) → View K X (width u)
  stableAt : ∀ i, stable (grid i)
  vacuous : ∀ i, emptyRead (grid i)
  zerosAt : ∀ i, zeros (grid i)
  send : ∀ (u v j : Filter I), Includes j u →
    RouteOp s (grid u) (grid v) ((Native.masks K idx).cut j) (2*width v) 0
#print axioms Fits.zero
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
variable {I : Type} {idx : X → I} (w : Mesh s idx)
local notation "C" => Masks.cut (Native.masks K idx)
local notation "G" => Mesh.grid w
local notation "V" => Mesh.width w
variable {P Q T L R : Filter I}
theorem Mesh.through (hp : Includes L T) (hq : Includes R P)
    (ha : Fits s ((G) P) a u r) :
    Fits s ((G) T) ((C) R * a * (C) L) (u+2*((V) T+(V) P)) r := by
  by_cases pos : 0<(V) T
  · have z := (((w.send T P L hp).thenOp (ha.routeOp (w.stableAt _))).thenOp (w.send P T R hq)).fits pos
    rw [←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  exact Fits.blank (w.vacuous T) pos
theorem Mesh.cross (hp : Includes L T) (hq : Includes R Q)
    (ha : Fits s ((G) P) (freeze ((C) P) a) u r) (hb : Fits s ((G) Q) b v t) :
    Fits s ((G) T) ((C) R * b * freeze ((C) P) a * (C) L)
      (u+v+2*((V) T+(V) P+(V) Q)) (r+t) := by
  by_cases pos : 0<(V) T
  · have q := ((w.send T P L hp).thenOp (ha.routeOp (w.stableAt _))).thenOp (w.send P Q P (fun _ e => e))
    have z := ((q.thenOp (hb.routeOp (w.stableAt _))).thenOp (w.send Q T R hq)).fits pos
    have idp : (C) P * freeze ((C) P) a = freeze ((C) P) a := by
      rw [freeze,←mul_assoc,←mul_assoc,(Native.nested K idx P P (fun _ e => e)).1]
    rw [←mul_assoc ((C) P),idp,←mul_assoc,←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  exact Fits.blank (w.vacuous T) pos
theorem Mesh.deep (hp : Includes L T) (hq : Includes L P)
    (ha : Fits s ((G) P) a u r) (hb : Fits s ((G) P) b v t) :
    Fits s ((G) T) ((C) L * b * a * (C) L)
      (u+v+2*((V) T+(V) P)) (r+t) := by
  by_cases pos : 0<(V) T
  · have q := (w.send T P L hp).thenOp (ha.routeOp (w.stableAt _))
    have z := ((q.thenOp (hb.routeOp (w.stableAt _))).thenOp (w.send P T L hq)).fits pos
    rw [←mul_assoc,←mul_assoc] at z
    exact z.bound (by omega) (by omega)
  exact Fits.blank (w.vacuous T) pos
#print axioms Mesh.cross
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
variable {I : Type} {idx : X → I} (w : Mesh s idx)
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
theorem cutSum {l q : Filter I} (disj : ∀ i, l i=true → q i=false) :
    (C) (fun i => l i || q i) = (C) l + (C) q := by
  apply Op.point
  intro x i
  simp only [Native.masks,Native.read,Op.add_apply]
  cases h : l (idx i)
  · simp [Lean.Grind.AddCommMonoid.zero_add]
  · simp [disj _ h,add_zero]
variable {U W : Op K X} {cL cR cA cB cX cY fL fR fA fB fX fY : Nat}
theorem Mesh.levelBill (hd : 0<d) (sp : ∀ i, x i ≤ y i + z i)
    (left : Fits s ((G) (DL)) U cL fL)
    (right : Fits s ((G) (DR)) W cR fR)
    (ya : Fits s ((G) (A)) (freeze ((C) (A)) b) cA fA)
    (xb : Fits s ((G) (B)) (freeze ((C) (B)) a) cB fB)
    (yl : Fits s ((G) (DL)) (freeze ((C) (DL)) b) cX fX)
    (xr : Fits s ((G) (DR)) (freeze ((C) (DR)) a) cY fY) :
    Fits s ((G) (T)) (level (M) x y z d a b U W)
      (cL+cR+3*(cA+cB)+cX+cY+22*(V) (T)+2*(3*((V) (A)+(V) (B))+(V) (DL)+(V) (DR)))
      (fL+fR+3*(fA+fB)+fX+fY) := by
  by_cases pos : 0<(V) (T)
  · have rev (i : I) : x i≤z i+y i := by rw [Nat.add_comm]; exact sp i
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
    have a1 := w.deep lt (reaches sp) yl left
    have a2 := w.deep rt (reaches rev) xr right
    have a3 := w.cross (merge lt st) (merge (own hd rev) sb) ya xb
    have a4 := w.cross rt (merge (own hd sp) sa) xb ya
    have a5 := w.cross st (own hd sp) xb ya
    rw [lsum,rsum] at a3
    rw [lsum] at a4
    have all := ((((a1.add a2 pos).add a3 pos).add a4 pos).add a5 pos)
    exact all.bound (by omega) (by omega)
  exact Fits.blank (w.vacuous _) pos
#print axioms Mesh.levelBill
end EntryClock.Instance.Ribbon



namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X : Type} [CommRing K] {k g J m n p : Nat} {rate : Nat → Nat}
variable {c : K} {D : View K X m} {E : View K X n} {F : View K X p}
variable {a b : Op K X} {u v r t : Nat}
variable {s : Meter K}
variable {I : Type} {idx : X → I} (w : Mesh s idx)
local notation "C" => Masks.cut (Native.masks K idx)
local notation "G" => Mesh.grid w
local notation "V" => Mesh.width w
local notation "M" => Native.masks K idx
variable (a0 : PaperCompact.LocalProduct.Bank (Native.masks K idx))
def Mesh.sizes : Sizes where
  marked p d := (V) (gate (a0.load p) (mark d))
  deep p d := (V) (gate (a0.load p) (deeper d))
def Mesh.volume := LocalProduct.cost (localFee (w.sizes a0))
variable (scan child depth : Nat)
def Mesh.Supplies := ∀ (p : Path) j, p.length+(j+1)=depth →
    ∀ (b : Bool) d, 0<d → d≤2^(j+1) →
    ∀ z, z=mark d ∨ z=deeper d →
      let H := gate (a0.load (b::p)) z
      Fits s ((G) H) (freeze ((C) H) (a0.call ((!b)::p))) (scan*(V) H) (child*(V) H)
local notation "Vol" => Mesh.volume w a0
theorem Mesh.tail (hd : a0.Sound depth) (supply : w.Supplies a0 scan child depth)
    (p : Path) (d j : Nat) (dep : p.length+j=depth) (pos : 0<d) :
    let P := gate (a0.load p) d
    Fits s ((G) P) (a0.run p d j) (22*(V) P+(scan+24)*(Vol) p d j) (child*(Vol) p d j) := by
  have empty (p : Path) d :
      Fits s ((G) (gate (a0.load p) d)) 0 ((V) (gate (a0.load p) d)) 0 :=
    Fits.zero (w.vacuous _) (w.zerosAt _)
  induction j generalizing p d with
  | zero =>
    rw [LocalProduct.Bank.run]; exact (empty p d).bound (by omega) (Nat.zero_le _)
  | succ j ih =>
    rw [LocalProduct.Bank.run]
    split
    · exact (empty p d).bound (by omega) (Nat.zero_le _)
    · next h =>
      have deeperPos : 0<deeper d := by have := (rounding d pos).2.1;omega
      have recu (b : Bool) := ih (b::p) (deeper d) (by simp only [List.length_cons];omega) deeperPos
      have z := supply p j dep
      have e := w.levelBill pos (hd.triangle p (by omega))
        (recu false) (recu true)
        (z false d pos (by omega) _ (.inl rfl))
        (z true d pos (by omega) _ (.inl rfl))
        (z false d pos (by omega) _ (.inr rfl))
        (z true d pos (by omega) _ (.inr rfl))
      simp only [Bool.not_true,Bool.not_false] at e
      simp only [Mesh.volume,LocalProduct.cost,ite_eq_right h,localFee,Mesh.sizes] at *
      refine e.bound ?_ ?_
      all_goals
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm scan 3,Nat.mul_left_comm child 3]
        omega
#print axioms Mesh.tail
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Port Port.Box PaperCompact
variable {K I X : Type} [CommRing K] {k m g : Nat}
variable (enter body leave : I → Port.Box K k m g) (rank : I → Nat → Nat) (ell : Nat)


def shortAtom (i : I) :=
  ((enter i).serial ((body i).pinCalls (rank i) ell)).serial (leave i)

local notation "A" => shortAtom enter body leave rank ell


def shortChain : List I → Port.Box K k m g
  | [] => Port.Box.skip
  | i::is => (shortChain is).serial (together Port.Box.skip ((A) i))

local notation "S" => shortChain enter body leave rank ell

theorem shortProduct {c : K} {D : View K X m} (st : stable D)
    (op : I → Op K X) (sites : List I) (J : Nat) (rate : Nat → Nat)
    {x y q C : Nat} (pos : 0<m) (labels : 0<ell)
    (density : 0<C) (room : C^2*ell^4 ≤ q) (small : sites.length^4 ≤ q)
    (single : ∀ i ∈ sites, embeds c D ((A) i) (op i))
    (layout : ∀ i ∈ sites, (enter i).fee+(leave i).fee ≤ 4*m ∧
        (enter i).cost J rate + (leave i).cost J rate = 0)
    (localPrice : ∀ i ∈ sites, (body i).fee ≤ x ∧ (body i).cost J rate ≤ y) :
    embeds c D ((S) sites) (pageProduct (sites.map op)) ∧
    ((S) sites).fee ≤ Meter.window q C * (x+11*m) ∧
    ((S) sites).cost J rate ≤ Meter.window q C * y := by
  have cap := Meter.short density room small
  suffices embeds c D ((S) sites) (pageProduct (sites.map op)) ∧
      ((S) sites).fee ≤ sites.length*ell*(x+11*m) ∧
      ((S) sites).cost J rate ≤ sites.length*ell*y from
    ⟨this.1,Nat.le_trans this.2.1 (Nat.mul_le_mul_right _ cap),
      Nat.le_trans this.2.2 (Nat.mul_le_mul_right _ cap)⟩
  clear cap small
  induction sites with
  | nil => exact ⟨pass, Nat.zero_le _, Nat.zero_le _⟩
  | cons i is ih =>
    have here : i ∈ i::is := List.mem_cons_self
    obtain ⟨ok,fees,costs⟩ := ih (fun j u => single j (List.mem_cons_of_mem i u))
      (fun j u => layout j (List.mem_cons_of_mem i u))
      (fun j u => localPrice j (List.mem_cons_of_mem i u))
    refine ⟨connect st ok (collect pass (single i here)),?_⟩
    have t := togetherBill pos (Port.Box.skip : Port.Box K k m g) ((A) i) J rate
    have p := pinsBill (body i) (rank i) ell pos J rate
    have e := layout i here
    have f := Nat.mul_le_mul_left ell (localPrice i here).1
    have b := Nat.mul_le_mul_left ell (localPrice i here).2
    have m0 := Nat.le_mul_of_pos_left m labels
    have z : (Port.Box.skip : Port.Box K k m g).fee=0 := rfl
    have z' : (Port.Box.skip : Port.Box K k m g).cost J rate=0 := rfl
    simp only [shortChain,serial_fee,serial_cost,t.1,t.2,z,z']
    simp only [shortAtom,serial_fee,serial_cost,p.1,p.2,List.length_cons,Nat.succ_mul,Nat.add_mul]
    constructor
    · simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm m ell] at fees ⊢
      omega
    · omega
#print axioms shortProduct
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X I : Type} [CommRing K] {s : Meter K} {idx : X → I} (w : Mesh s idx)
    (a0 : PaperCompact.LocalProduct.Bank (Native.masks K idx))
    (xs : List I) (copies : Nat)
    (width : ∀ u, w.width u ≤ copies*(xs.filter u).length)
include width in
theorem Mesh.scaleVolume (p : Path) (d k : Nat) :
    w.volume a0 p d k ≤ copies*LocalProduct.cost (localFee (a0.sizes xs)) p d k := by
  have step (t : Path) (u : Nat) :
      localFee (w.sizes a0) t u ≤ copies*localFee (a0.sizes xs) t u := by
    simp only [localFee,Mesh.sizes,LocalProduct.Bank.sizes,Nat.mul_add copies,
      Nat.mul_left_comm copies 3]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3
      (Nat.add_le_add (width _) (width _))) (width _)) (width _)
  unfold Mesh.volume
  induction k generalizing p d with
  | zero => simp [LocalProduct.cost]
  | succ k ih =>
    rw [LocalProduct.cost,LocalProduct.cost]
    split
    · simp
    rw [Nat.mul_add copies,Nat.mul_add copies]
    exact Nat.add_le_add (Nat.add_le_add (ih _ _) (ih _ _)) (step _ _)

include width in
theorem Mesh.rootPrice {R d k scan child V : Nat} (cap : copies*xs.length≤V)
    (sound : a0.Sound k) (supply : w.Supplies a0 scan child k)
    (grades : a0.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0<d) (hr : 0<R) (base : 484*2^k ≤ R*d^2) :
    let z := w.volume a0 [] d k
    48*z ≤ V ∧ Fits s (w.grid (fun _ => true)) (a0.run [] d k)
      (scan*z+32*V) (child*z) := by
  let z := w.volume a0 [] d k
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
  have e := w.tail a0 scan child k sound supply [] d k (Nat.zero_add _) hd
  have y := w.through (T:=fun _ => true) (L:=P) (R:=P) (fun _ _ => rfl) (fun _ h => h) e
  refine ⟨small,?_⟩
  change Fits s _ (C*(a0.run [] d k)*C)
    (22*w.width P+(scan+24)*z+2*(w.width (fun _ => true)+w.width P)) (child*z) at y
  rw [fix,Nat.add_mul] at y
  unfold z at y
  exact y.bound (by have t := bound P; have u := bound (fun _ => true); omega) (Nat.le_refl _)
#print axioms Mesh.scaleVolume
#print axioms Mesh.rootPrice
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperVolume
open Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire Shared KeySpace
set_option synthInstance.maxSize 512

variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (h n w ell : Nat)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))

def chartCopies := ell*(Codec.size (shortChart q)*Codec.size (All))


theorem chartCapStrict (hel : 0<ell) (cut : v.markers q (v.barrier low n) ≤ C q) :
    chartCopies q w ell * (v.chart q low h 0 (.entry .forward) n).length < (Ref) := by
  have mk : v.markers q (v.barrier low n) < pool q :=
    Nat.lt_of_le_of_lt cut (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2)
      (show 128*q.b < 1024*q.b by have := q.pos; omega)) (Nat.le_mul_of_pos_left (P q) (Nat.succ_pos _)))
  have sz : (v.chart q low h 0 (.entry .forward) n).length =
      (Codec.all (2^h) (v.markers q (v.barrier low n)) (2^h) (Raw.width v.bits)).size := by
    simp only [chart, List.length_map, Homes.ranks, List.length_finRange]
    cases n <;> rfl
  rw [sz, chartCopies, Nat.mul_assoc, Nat.mul_assoc, Codec.all_size, Codec.all_size]
  refine Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left ?_ (All).pos) (shortChart q).pos) hel
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide) mk) (Nat.ne_of_gt (Nat.two_pow_pos h)))
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _)))

theorem chartCap (cut : v.markers q (v.barrier low n) ≤ C q) :
    chartCopies q w ell * (v.chart q low h 0 (.entry .forward) n).length ≤ (Ref) := by
  cases ell with
  | zero => simp only [chartCopies,Nat.zero_mul,Nat.le_refl]
  | succ k => exact Nat.le_of_lt (v.chartCapStrict q low h n w _ (Nat.succ_pos k) cut)


def poolChart : List Control := (Homes.ranks (AL)).map Deck.atRank

def maskedWidth (u : Control → Bool) :=
  ell*(Codec.size (shortChart q)*(Codec.size (All)*Route.size (AL) u))

theorem poolChartSize : chartCopies q w ell * (v.poolChart q h).length = (Ref) := by
  simp only [chartCopies, poolChart, List.length_map, Homes.ranks, List.length_finRange,
    Nat.mul_assoc]

theorem poolMaskSize (u : Control → Bool) :
    v.maskedWidth q h w ell u = chartCopies q w ell * ((v.poolChart q h).filter u).length := by
  simp only [poolChart, List.filter_map, List.length_map, chartCopies, maskedWidth, Nat.mul_assoc]
  rfl

theorem poolRootSize :
    v.maskedWidth q h w ell (fun _ => true) =
    v.area q low h n (usedRadius h n (0-(ell-1))) w ell := by
  rw [nameZero]
  have e : v.retained low h n 0 = (fun _ => true) := by
    funext x
    exact decide_eq_true (Nat.zero_le _)
  unfold area
  rw [e]
  rfl

variable {v}
theorem Family.poolGrades (f : Family v S) (cut : v.markers q (v.barrier low n) ≤ C q)
    (d : Capped q.D (4*q.b+1)) (hv : v.Encoded low) :
    (f.external q low h n).Grades (v.poolChart q h) (Series.density n) h := by
  let a := v.barrier low n
  let t : Fin (Shared.ticks q) := ⟨0,by have := q.size; have := q.pos; unfold Shared.ticks; omega⟩
  let u := v.gradedRow q a (Nat.le_refl 0) cut d t h 0 low n
  have ht : u.height = h := v.gradedHeight q a (Nat.le_refl 0) cut d t h 0 low n
  have r : ∀ p : Path, p.length=u.height → u.Interval p (Series.density n) :=
    fun p hp => v.ratedEntry q a (Nat.le_refl 0) cut d t h 0 low n hv p (hp.trans ht)
  have b := u.laws r
  intro p j hp
  have est := u.estimate (Deck.Cell.all_ok ..) b.1 b.2 p j (hp.trans ht.symm)
  apply transport _ _ _ _ _ est
  intro i
  change _ = v.load low h n p (Deck.atRank i)
  unfold EntryClock.Instance.load EntryClock.Instance.sub Deck.mass Deck.subtotal Stationary.Homes.sum
  rw [show h-p.length=j by omega]
  apply congrArg Int.natAbs
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact v.gradeEntry q a (Nat.le_refl 0) cut d t h 0 low n y ((leaf_len hy).trans hp) _

#print axioms chartCapStrict
#print axioms chartCap
#print axioms poolChartSize
#print axioms poolMaskSize
#print axioms poolRootSize
#print axioms Family.poolGrades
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
include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem pricedLayer (ext : Port.Box K (2*g0) (FullSize) g0)
    (other : Ribbon.embeds s.c (LV) ext (Out)) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      ∀ R, (B) ≤ 23*R → 4*ell^2 ≤ R → ∀ J rate,
        priced prog J rate (104*R*((LocalFee)+16*(Ref))+ext.fee)
          (104*R*((Calls) J rate)+ext.cost J rate) := by
  obtain ⟨pre,post,l,r,pf,qf,costs⟩ := v.streamPair q fit low h n cut d p space size f ok
    room useRow z s hc lg wide hel origin hp zero inv
  obtain ⟨prog,works,fees,calls⟩ := v.paidLayer q fit low h n cut d p space size f ok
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
#print axioms pricedLayer
end EntryClock.Instance
end


section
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

def maskNum (j : Fin ell) (r : Ranks q) (u : AllKeys w) (c : Control) :=
  Ribbon.numbered q ((All).size*((Len) U)) j r (((All).rank u).val*((Len) U)+Route.rank (AL) U c)

theorem maskBelow (j : Fin ell) (r : Ranks q) (u : AllKeys w) (c : Control)
    (ok : (AL).ok c) (kept : U c=true) : v.maskNum q h U j r u c < (Wid) U :=
  Ribbon.numLt q j r (Port.below ((All).rank u).isLt (Route.below (AL) ok kept))


def maskView : Ribbon.View K (Space S) ((Wid) U) where
  rep src x := ∀ (j : Fin ell) (r : Ranks q), (shortChart q).ok r →
    ∀ (u : AllKeys w), (All).ok u →
    ∀ c, (AL).ok c → U c=true →
    ∀ l row, row<2^(2*g) →
      src l row (v.maskNum q h U j r u c) =
        x l (v.bandSource q p (origin l) j (LocalStep.cell c r u row))
  combine := by
    intro a b x y z sign ha hb eq j r hr u hu c ok kept l row bound
    rw [eq l row _ (v.maskBelow q h U j r u c ok kept),ha j r hr u hu c ok kept l row bound,
      hb j r hr u hu c ok kept l row bound]

local notation "View" => v.maskView q h p origin g
theorem maskStable : Ribbon.stable ((View) U) := by
  intro a b x ha eq j r hr u hu c ok kept l row bound
  rw [←eq _ _ _ (v.maskBelow q h U j r u c ok kept)]
  exact ha j r hr u hu c ok kept l row bound

theorem maskEmpty : Ribbon.emptyRead ((View) U) := by
  intro hz _ _ j r hr u hu c ok kept
  exact False.elim (Nat.not_lt_zero _ (hz ▸ v.maskBelow q h U j r u c ok kept))

theorem maskFull (low : Nat → Bool) (n : Nat) :
    HEq ((View) (fun _ => true)) (v.labelView q low h n p (usedRadius h n (0-(ell-1))) origin g) := by
  rw [nameZero]
  have e : v.retained low h n 0 = (fun _ => true) := by
    funext c
    exact decide_eq_true (Nat.zero_le _)
  rw [←e]; rfl

variable (he : 0<ell)
def maskChart (w : Nat) (he : 0<ell) (live : 0<(Len) U) :=
  Codec.pair (labelCodec he) (Codec.pair (shortChart q)
    (Codec.pair (Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q))
      (retain (AL) U live)))

theorem maskPosition (live : 0<(Len) U)
    (j : Fin ell) (r : Ranks q) (u : AllKeys w) (c : Control)
    (ok : (AL).ok c) (kept : U c=true) :
    ((v.maskChart q h U w he live).rank (j,r,u,c)).val = v.maskNum q h U j r u c := by
  unfold maskNum Ribbon.numbered
  rw [Nat.add_assoc]
  change _ + (_ + (_ + Route.rank (AL) U c % ((Len) U))) = _
  rw [Nat.mod_eq_of_lt (Route.below (AL) ok kept)]
  rfl


def maskRow (w : Nat) (he : 0<ell) (ptr : Nat) (live : 0<(Len) V) : Port.Row K :=
  let b := v.maskChart q h V w he live
  if a : 0<(Len) U then
    let y := v.maskChart q h U w he a
    ⟨0,b.size,fun i =>
      let x := b.read i
      [⟨ptr,(y.rank x).val,if T x.2.2.2 then 1 else 0,0⟩],b.pos,Nat.one_dvd _⟩
  else ⟨0,b.size,fun _ => [],b.pos,Nat.one_dvd _⟩

def maskMove (w : Nat) (he : 0<ell) (ptr : Nat) :=
  if b : 0<(Len) V then [v.maskRow q h U V T w he ptr b] else []
variable (ptr : Nat) (c : K) (fr : Ribbon.Frame K)
local notation "Tr" => v.maskMove q h U V T w he ptr
local notation "Done" => Ribbon.move c fr (Tr)

theorem maskGood (g k : Nat) (ok : 0<(Wid) U → ptr≤fr.p ∧ fr.s ptr=(Wid) U) :
    Good g (2^k) (Tr) fr.p fr.s ∧ (0<(Wid) V → (Done).s (Done).p=(Wid) V) := by
  unfold maskMove
  split
  · next hn =>
    unfold maskRow; dsimp only
    split
    · next a =>
      let d := v.maskChart q h U w he a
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
    unfold maskedWidth at u
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at u
    exact False.elim (Nat.lt_irrefl _ u)

theorem maskBill (J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (Tr)≤2*((Wid) V) ∧ bill (price J rate) (Tr)=0 := by
  unfold maskMove;split
  · next hn =>
    have sz : (v.maskChart q h V w he hn).size = (Wid) V := rfl
    unfold maskRow;dsimp only
    split <;> simp only [bill,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
        Nat.one_mul,Nat.add_zero,sz] <;> exact ⟨by omega,trivial⟩
  · exact ⟨Nat.zero_le _,rfl⟩

theorem maskRead (inc : Includes T U) (l d : Nat) (j : Fin ell) (r : Ranks q) (hr : (shortChart q).ok r)
    (u : AllKeys w) (hu : (All).ok u)
    (x : Control) (ok : (AL).ok x) (kept : V x=true) :
    (Done).data (Done).p l d (v.maskNum q h V j r u x) =
      if T x then fr.data ptr l d (v.maskNum q h U j r u x) else 0 := by
  have hn : 0<(Len) V := Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok kept)
  let b := v.maskChart q h V w he hn
  have hb : b.ok (j,r,u,x) := ⟨trivial,hr,hu,ok,kept⟩
  have next := b.read_rank _ hb
  rw [←v.maskPosition q h V he hn j r u x ok kept]
  unfold maskMove;erw [dite_eq_left hn]
  unfold maskRow;dsimp only
  split
  · next ha =>
    unfold b at next
    simp only [Ribbon.move,List.length_singleton,Port.newest,Port.Row.eval,ite_true,Port.sumEdges,
      Window.arithmetic,Nat.xor_zero,add_zero,next]
    split
    · next hx => rw [v.maskPosition q h U he ha j r u x ok (inc x hx),one_mul]
    · rw [zero_mul]
  next na =>
    have z : ¬T x=true := fun z =>
      na (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok (inc x z)))
    simp only [ite_eq_right z,Ribbon.move,List.length_singleton,Port.newest,Port.Row.eval,
      ite_true,Port.sumEdges,Window.arithmetic]
variable (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
variable (J : Nat) (rate : Nat → Nat)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate

include hp zero he in
theorem maskSend (inc : Includes T U) :
    Ribbon.RouteOp (Pay) ((View) U) ((View) V)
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



def physicalMesh (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (he : 0<ell) : Ribbon.Mesh (Pay) (Idx) where
  width := (Wid)
  grid := (View)
  stableAt := v.maskStable q h p origin g
  vacuous := v.maskEmpty q h p origin g
  zerosAt := by intro _ j r hr u hu x ok kept l row bound; rfl
  send := fun u a t => v.maskSend q h p origin g u a t he c hp zero J rate

theorem physicalMeshRoot (low : Nat → Bool) (n : Nat) :
    let mesh := v.physicalMesh q h p origin g c J rate hp zero he
    mesh.width = (Wid) ∧ HEq (mesh.grid (fun _ => true))
      (v.labelView q low h n p (usedRadius h n (0-(ell-1))) origin g) :=
  ⟨rfl,v.maskFull q h p origin g low n⟩

#print axioms maskFull
#print axioms maskSend
#print axioms physicalMesh
#print axioms physicalMeshRoot
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Ribbon
variable {K X : Type} [Lean.Grind.CommRing K]
theorem Fits.castView {m n : Nat} {s : Meter K} {a : Graph.Op K X} {u r : Nat}
    {D : View K X m} {E : View K X n} (e : m=n) (v : HEq D E) (h : Fits s D a u r) :
    Fits s E a u r := by
  subst n
  rw [←eq_of_heq v]
  exact h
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
theorem longProduct (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).Supplies (Bank0) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate)) := by
  let mesh := (Grid0)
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
  have e := mesh.rootPrice (Bank0) (Xs) copies width cap (f.sound q low h n) smaller
    (f.poolGrades q low h n cut d en) (Series.fit pos wide lower) (Nat.succ_pos _) pos lower
  obtain ⟨small,root⟩ := e
  obtain ⟨ext,other,fees,calls⟩ := Ribbon.Fits.castView eq view root
  obtain ⟨prog,ok0,bill⟩ := v.pricedLayer q fit low h n cut d p space size f ok room useRow z s hc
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
#print axioms longProduct
end EntryClock.Instance
end


section
namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest



theorem bandBounds (p : PhaseClock.Plan) {H J R V b B a slots D u z x y : Nat}
    (bits : p.b ≤ b) (ticks : p.D ≤ D) (width : 304 ≤ slots) (rate : u ≤ z)
    (scanSize : H*V ≤ a*B) (childSize : J*V ≤ B)
    (bill : x ≤ 192*R*(2^(160+697*p.b)*V+16*V) ∧
      y ≤ 192*R*(16*EntryClock.Shared.ticks p*304*(J*V*u))) :
    H*x ≤ 192*R*(a*B*(2^b)^4660) ∧ y ≤ 192*R*one B D slots z := by
  have c : 2^(160+697*p.b)+16 ≤ (2^b)^4660 := by
    have e : 16 ≤ 2^(160+697*p.b) :=
      Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) (by omega)
    rw [← Nat.pow_mul 2 b 4660]
    apply Nat.le_trans (m:=2^(160+697*p.b+1))
    · rw [Nat.pow_succ]; omega
    exact Nat.pow_le_pow_right (by decide) (by have := p.pos; omega)
  constructor
  · refine Nat.le_trans (Nat.mul_le_mul_left H bill.1) ?_
    rw [← Nat.add_mul, Nat.mul_left_comm H, Nat.mul_comm _ V, ← Nat.mul_assoc H]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul scanSize c)
  · refine Nat.le_trans bill.2 (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ 16*(256*D)*slots*(B*z) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ticks))
          width) (Nat.mul_le_mul childSize rate)
      _ = one B D slots z := by unfold one; rw [show 16=2*8 by decide]; ac_rfl

#print axioms bandBounds

theorem chargeOfBound {q C U x : Nat} (pos : 0<C) (h : x ≤ 192*window q C*U) :
    x^2*C ≤ (192*U)^2*q := by
  calc
    _ ≤ (192*window q C*U)^2*C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (192*U)^2*(C*(window q C)^2) := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (range pos).1

theorem ordinaryOfBounds {m b n a B q A x : Nat}
    (scale : 64*m≤b) (count : n ≤ 1+81*3^m*(2*b+64*m+2)) (rows : Nat → Nat)
    (block : ∀ i, i<n → ∃ C, 0<C ∧ rows i ≤ 192*window q C*(a*B*(2^b)^A))
    (total : x≤span rows 0 n) :
    x^2 ≤ ((77952*a)*B*(2^b)^(A+2))^2*q := by
  have u := spanCap (x:=rows) (w:=1) (t:=192*q.sqrt*(a*B*(2^b)^A)) (n:=n) (by
    intro i hi
    obtain ⟨C,_,e⟩ := block i hi
    have small : window q C ≤ q.sqrt := by
      apply Nat.le_of_not_lt
      intro k
      have t := Nat.le_trans (Nat.sqrt_le (q/C)) (Nat.div_le_self _ _)
      exact Nat.not_le_of_lt (Nat.lt_succ_sqrt q) (Nat.le_trans (Nat.mul_le_mul k k) t)
    rw [Nat.mul_one]
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)))
  rw [Nat.mul_one] at u
  have r := Nat.le_trans total (Nat.le_trans u (Nat.mul_le_mul_right _ (countPlan scale count)))
  rw [show 406*(2^b)^2*(192*q.sqrt*(a*B*(2^b)^A)) = (77952*a*B*(2^b)^(A+2))*q.sqrt by
    rw [Nat.pow_add,show 77952 = 406*192 by decide]; ac_rfl] at r
  have l := Nat.pow_le_pow_left r 2
  rw [Nat.mul_pow _ q.sqrt,Nat.pow_two q.sqrt] at l
  exact Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.sqrt_le q))



theorem closedOfBounds {K : Type} (P : Rows.Recipe K) (s m b a prep slots : Nat)
    (low : 10≤m) (scale : 2^(8*m)≤b) (eq : b=Rate.lg s) (fits : slots≤338)
    (fee : Nat → Nat → Nat)
    (actual : ∀ i, i≤m → ∀ j, j≤lastIndex m b →
      fee i j = 0 ∨ ∃ (lower : Nat → Bool) (hp : 0<b)
        (hj : j < (plans m b lower low hp).length),
        lastLow lower m = i ∧ fee i j ≤ 192*window (homes s m b) (density j)*
          one P.B (plans m b lower low hp)[j].D slots (cost 10000 (r b 10000)))
    (calls : Port.bill (Port.price 1 (cost 10000)) P.rows ≤
      P.B*early 10000 56 (g s) (r b 10000) m + allKey fee (fun _ => lastIndex m b) m)
    (scans : Nat → Nat) (n : Nat) (count : n ≤ 1+81*3^m*(2*b+64*m+2))
    (block : ∀ i, i<n → ∃ C, 0<C ∧
      scans i ≤ 192*window (homes s m b) C*(a*P.B*(2^b)^4660))
    (work : Port.bill (Port.scans 1) P.rows ≤ span scans 0 n)
    (length : P.rows.length ≤ prep) (setup : prep ≤ 2*(77952*a)*2^(2*g s)) :
    Rows.Budget (g s) (2*(77952*a)) prep (cost 10000) P := by
  obtain ⟨fit,room,keys,wide,_,geom⟩ := geometry low scale eq
  have limit : 4*117*101*blocks slots*8 ≤ 100*2^56 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fits))) original
  refine joint (q:=homes s m b) (A:=4660+2) ⟨by decide,eq,wide,room,geom,by decide,
    keys,by omega,limit,(fun _ => lastIndex m b),fee,?_,calls,
    ordinaryOfBounds fit count scans block work,length,setup⟩
  intro i hi j hj
  rcases actual i hi j hj with zero|⟨u,hp,rj,y,w⟩
  · exact .inl zero
  exact .inr ⟨u,low,hp,rj,y,Nat.le_trans (chargeOfBound (positive j) w)
    (Nat.le_of_eq (by unfold blocks one; simp only [Nat.mul_assoc]; ac_rfl))⟩

#print axioms chargeOfBound
#print axioms ordinaryOfBounds
#print axioms closedOfBounds
end Meter
end


section
namespace EntryClock.Instance
open Lean.Grind Graph Graph.Signed PhaseClock KeySpace.Contact Shared
open PaperSupport PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512





theorem externalResidual {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g ell : Nat} (fit : w ≤ g) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
    (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
    (f : Family v S) (ok : Portal.Agree f (v.network g w (256*q.D) (delay q) fit)) :
    let H := fullBand (v.outerTerm q fit low h n cut d p)
    let D := pageSum (f.list q low h n)
    Gap (fun i => (p.read i.2).1.val) Op.app 1 (H-D) ∧
      delta D (delta D (H-D)) = 0 := by
  intro H D
  have e := v.bandEvidence q fit low h n cut d p space size f ok (windowCut h n (ell-1) 0)
  refine ⟨e.strict, ?_⟩
  have sub (x y : ProgramOp K S) : delta y (x-y) = delta y x := by
    unfold delta
    grind (ematch := 0)
  rw [sub]
  exact e.second
#print axioms externalResidual


theorem planResidual {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g : Nat} (fit : w≤g) (low : Nat → Bool) (h n ell : Nat) (hp : 0<v.b)
    (mem : q ∈ Forest.plans v.m v.b low v.large hp)
    (big : 2^(8*v.m)≤v.b) (wide : 2*v.b+64*v.m≤4*v.b) (top : h≤2^v.b) :
    let cap := v.planRoom q low h n hp mem big wide top
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    let H := fullBand (v.outerTerm q fit low h n cap.1 cap.2.1 p)
    let D := pageSum ((v.bandNet low fit ell).list q low h n)
    Gap (fun i => i.2.1.val) Op.app 1 (H-D) ∧ delta D (delta D (H-D)) = 0 := by
  intro cap p
  exact v.externalResidual q fit low h n cap.1 cap.2.1 p cap.2.2.1 cap.2.2.2
    (v.bandNet low fit ell) (fun _ _ _ _ => rfl)
#print axioms planResidual
end EntryClock.Instance
end


section
namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest



theorem tableBound {x s m b a bits : Nat}
    (room : bits*2+s ≤ (2*g s)*2)
    (geom : homes s m b*size m b*r b 10000=g s)
    (work : x^2 ≤ (a*2^bits*(2^b)^(4660+2))^2*homes s m b) :
    x ≤ a*2^(2*g s) := by
  have sq : ((2^b)^(4660+2))^2 ≤ r b 10000 := by
    rw [← Nat.pow_mul 2 b (4660+2), ← Nat.pow_mul 2 (b*(4660+2)) 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have aux {i j k l : Nat} (le : i ≤ j) (pos : 0 < k) : i*l ≤ l*k*j := by
    rw [Nat.mul_comm i]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ pos) le
  have pos : 0 < size m b := Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have avail := Nat.le_trans (aux (l:=homes s m b) sq pos) (Nat.le_of_eq geom)
  have total : x^2 ≤ (a*2^(2*g s))^2 := by
    calc
      _ ≤ _ := work
      _ = (a*2^bits)^2*(((2^b)^(4660+2))^2*homes s m b) := by
        rw [Nat.mul_pow (a*2^bits), Nat.mul_assoc]
      _ ≤ (a*2^bits)^2*g s := Nat.mul_le_mul_left _ avail
      _ = a^2*2^(bits*2+s) := by rw [Nat.mul_pow a, Nat.mul_assoc, Nat.pow_add, Nat.pow_mul]
      _ ≤ a^2*2^((2*g s)*2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
      _ = _ := by rw [Nat.mul_pow a, Nat.pow_mul]
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide)) total)


theorem generationBound {gen c q degree a s : Nat}
    (measured : gen ≤ c*(2^q+2)^degree) (coeff : c ≤ 77952*a)
    (fit : (q+2)*degree ≤ 2*g s) : gen ≤ 77952*a*2^(2*g s) := by
  have size : 2^q+2 ≤ 2^(q+2) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    have := Nat.two_pow_pos q
    omega
  refine Nat.le_trans measured (Nat.mul_le_mul coeff ?_)
  refine Nat.le_trans (Nat.pow_le_pow_left size degree) ?_
  rw [← Nat.pow_mul 2 (q+2) degree]
  exact Nat.pow_le_pow_right (by decide) fit


theorem tableRoom {bits s : Nat} (h : bits ≤ g s) : bits*2+s ≤ (2*g s)*2 := by
  have hi : s < g s := Nat.lt_two_pow_self
  omega

variable {K : Type}
def emit {width bits : Nat} (p : Port.Box K (2*width) (2^bits) width) : Rows.Recipe K :=
  ⟨2^bits,p.dest 0 0,p.place 0 0⟩

variable [Lean.Grind.CommRing K]


structure Supply (half : K) (s bits a gen : Nat) (p : Port.Box K (2*g s) (2^bits) (g s)) where
  m : Nat
  b : Nat
  slots : Nat
  low : 10 ≤ m
  scale : 2^(8*m) ≤ b
  eq : b = Rate.lg s
  fits : slots ≤ 338
  room : bits*2+s ≤ (2*g s)*2
  kernel : ∀ (x : Port.Bank K) h d j, d < 2^(2*g s) → j < 2^bits →
    p.eval half x h d j = Window.kernel half (g s) (fun i => x h i j) d
  fee : Nat → Nat → Nat
  actual : ∀ i, i≤m → ∀ j, j≤lastIndex m b →
    fee i j = 0 ∨ ∃ (lower : Nat → Bool) (hp : 0<b)
      (hj : j < (plans m b lower low hp).length),
      lastLow lower m = i ∧ fee i j ≤ 192*window (homes s m b) (density j)*
        one (2^bits) (plans m b lower low hp)[j].D slots (cost 10000 (r b 10000))
  calls : p.cost 1 (cost 10000) ≤
    2^bits*early 10000 56 (g s) (r b 10000) m + allKey fee (fun _ => lastIndex m b) m
  scans : Nat → Nat
  n : Nat
  count : n ≤ 1+81*3^m*(2*b+64*m+2)
  block : ∀ i, i<n → ∃ C, 0<C ∧
    scans i ≤ 192*window (homes s m b) C*(a*2^bits*(2^b)^4660)
  work : p.fee ≤ span scans 0 n
  generate : gen ≤ 77952*a*2^(2*g s)

variable {half : K} {s bits a gen : Nat} {p : Port.Box K (2*g s) (2^bits) (g s)}
theorem Supply.certify (u : Supply half s bits a gen p) :
    Rows.Correct half (g s) (emit p) ∧
    Rows.Budget (g s) (2*(77952*a)) (gen+p.fee) (cost 10000) (emit p) := by
  have r := u.room
  have legal := p.place_ok (s:=fun _ => 2^bits) (Nat.le_refl 0) rfl
  constructor
  · refine ⟨Nat.two_pow_pos _, Nat.pow_dvd_pow 2 (show bits ≤ 2*g s by omega),
      ⟨legal.1,by simpa only [Nat.zero_add,emit] using p.dest_le (Nat.le_refl 0),legal.2⟩,?_⟩
    intro x h d j hd hj
    exact (p.place_eval half (Nat.le_refl 0) x h d j hj).trans (u.kernel _ _ _ _ hd hj)
  obtain ⟨fit,_,_,_,_,geom⟩ := geometry u.low u.scale u.eq
  have subtotal := ordinaryOfBounds fit u.count u.scans u.block u.work
  have tables := tableBound u.room (m:=u.m) (b:=u.b) geom subtotal
  refine closedOfBounds (emit p) s u.m u.b a _ u.slots u.low u.scale u.eq u.fits
    u.fee u.actual ?_ u.scans u.n u.count u.block ?_ ?_ ?_
  · exact Nat.le_trans (Nat.le_of_eq (p.place_cost 1 (cost 10000) 0 0)) u.calls
  · exact Nat.le_trans (Nat.le_of_eq (p.place_fee 0 0)) u.work
  · exact Nat.le_trans (Rows.Raw.listSize _) (Nat.le_trans (Nat.le_of_eq (p.place_fee 0 0))
      (Nat.le_add_left _ gen))
  · rw [Nat.mul_assoc 2 (77952*a), Nat.two_mul (77952*a*2^(2*g s))]
    exact Nat.add_le_add u.generate tables

section
variable (c : K) (G A : Nat) (lanesBits generate : Nat → Nat)
    (program : ∀ w, Port.Box K (2*w) (2^(lanesBits w)) w)
    (large : ∀ j, G ≤ 2^j →
      Supply c j (lanesBits (2^j)) A (generate (2^j)) (program (2^j)))

local notation "Make" => fun w => emit (program w)
local notation "Chosen" => Rows.Raw.choose c G (Make)
local notation "Setup" => Rows.Raw.setup G (Make) generate
local notation "C" => 2*(77952*A)+5*(G+1)

include large in
theorem supplyFamily (w : Nat) (dy : Rows.dyadic w) :
    Rows.Correct c w ((Chosen) w) ∧ Rows.Budget w (C) ((Setup) w) (cost 10000) ((Chosen) w) := by
  obtain ⟨j,rfl⟩ := dy
  have price : 1 ≤ cost 10000 (2^j) :=
    Nat.mul_pos (Rate.root_pos (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  rw [Rows.Raw.choose, Rows.Raw.setup]
  split
  · exact ⟨Pair.correct _ _,Rate.budget c _ _ _ price
      (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ price)) (by omega)⟩
  · obtain ⟨ok,b⟩ := (large j (by omega)).certify
    have copy : Port.bill (Port.scans 1) (emit (program (2^j))).rows = (program (2^j)).fee :=
      (program (2^j)).place_fee 0 0
    simp only [copy]
    exact ⟨ok,b.positive,b.size,
      Nat.le_trans b.setup (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),
      Nat.le_trans b.localWork (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),b.calls⟩

include large in


theorem paidOfSupply (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)
    (x : Rows.Tape K) (pos : 0<x.size) (mul : 2^(4*w) ∣ x.size) :
    Rows.Answer c w x (Rows.descend (Chosen) fuel w x) ∧
    Rows.expense (Chosen) (Setup) fuel w x.size ≤
      4*Rows.overhead (C)*(x.size*(w.sqrt*2^(56*Rate.star w))) := by
  have h := supplyFamily c G A lanesBits generate program large
  have ok := fun k hk => (h k hk).1
  refine ⟨Rows.all_sizes ok fuel w dy room x mul,Nat.le_trans
    (Rows.paid ok (fun k hk => (h k hk).2) fuel w x.size dy pos mul) ?_⟩
  have pw : 0<w := by obtain ⟨j,rfl⟩ := dy; exact Nat.two_pow_pos _
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Rate.dominated 10000 w pw)))))
end

#print axioms tableBound
#print axioms generationBound
#print axioms tableRoom
#print axioms Supply.certify
#print axioms supplyFamily
#print axioms paidOfSupply
end Meter
end


section
namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest PhaseClock EntryClock.Shared
theorem actualCap (b top : Nat) (hp : 0<b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) (n : Nat) (p : Plan)
    (mem : p ∈ windows b top hp ht a ha n) : p.b=b ∧ p.D≤top := by
  induction n generalizing a with
  | zero =>
    simp only [windows,List.mem_singleton] at mem
    subst p
    exact ⟨rfl, Nat.min_le_left _ _⟩
  | succ n ih =>
    rw [windows] at mem
    split at mem
    · simp only [List.mem_singleton] at mem
      subst p
      exact ⟨rfl,Nat.le_refl _⟩
    · next h =>
      rcases List.mem_cons.mp mem with h0|h1
      · subst p
        exact ⟨rfl,by dsimp;omega⟩
      · exact ih _ _ h1

theorem planLengths (m b : Nat) (low : Nat → Bool) (l : 10≤m) (hp : 0<b)
    (j : Nat) (hj : j < (plans m b low l hp).length)
    (ell : Nat) (bd : ell≤2*count (plans m b low l hp)[j]) :
    let p := (plans m b low l hp)[j]
    p.b=b ∧ p.D≤2*size m b ∧ j≤lastIndex m b ∧ ell≤4*(256*p.D) := by
  intro p
  have a := actualCap b _ hp (EntryClock.Forest.enough m b low l).1 _
    (EntryClock.Forest.enough m b low l).2 (2*b+64*m+1) p (List.getElem_mem hj)
  have c : ceilingD m b low ≤ 2*size m b := by
    unfold size
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    rw [Nat.mul_comm b 2,show 32*m*2=64*m by omega]
    exact peak low _ _
  have k : (plans m b low l hp).length ≤ 2*b+64*m+1+1 :=
    lengthBound b _ hp (EntryClock.Forest.enough m b low l).1 _
      (EntryClock.Forest.enough m b low l).2 _
  refine ⟨a.1,Nat.le_trans a.2 c,by unfold lastIndex;omega,?_⟩
  change ell ≤ 2*count p at bd
  unfold count ticks Plan.B at bd
  have := Nat.div_le_self (256*p.D-1) (64*p.b)
  have := p.size
  have := p.pos
  omega
#print axioms actualCap
#print axioms planLengths



theorem branchAt {s m b : Nat} (low : Nat → Bool)
    (l : 10≤m) (scale : 2^(8*m)≤b) (eq : b=Rate.lg s) (hp : 0<b)
    (j : Nat) (hj : j < (plans m b low l hp).length)
    (ell : Nat) (bd : ell≤2*count (plans m b low l hp)[j])
    (h : Nat) (small : h≤height s m b) :
    let Q := homes s m b
    let C := density j
    let R := window Q C
    0<height s m b ∧ 2^h≤Q ∧ C^2*ell^4≤Q ∧ 4*ell^2≤R ∧ 22≤R ∧
      (((2^h)^4 < Q ∧ 2^h*ell ≤ R) ∨ (Q ≤ (2^h)^4 ∧ 484≤2^h ∧ C^7≤2^h)) := by
  intro Q C R
  have far := (geometry l scale eq).2.2.2.2.1
  obtain ⟨_,clock,limit,labels⟩ := planLengths m b low l hp j hj ell bd
  obtain ⟨high,volume,room0,far0⟩ := install limit clock labels far
  refine ⟨by unfold field at far;omega,Nat.pow_le_pow_right (by decide) small,
    volume,room0,far0,?_⟩
  by_cases e : (2^h)^4 < Q
  · exact .inl ⟨e,short (positive j) volume (Nat.le_of_lt e)⟩
  have live := Nat.le_of_not_lt e
  have floor : 484 ≤ 2^h := by
    have f : 9*4 ≤ height s m b := by unfold field at far;omega
    have q0 : (2^9)^4 ≤ Q := by
      rw [←Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) f
    exact Nat.le_trans (show 484≤2^9 by decide)
      (Nat.le_of_not_lt (fun t => Nat.not_le_of_lt
        (Nat.pow_lt_pow_left t (show 4≠0 by decide)) (Nat.le_trans q0 live)))
  exact .inr ⟨live,floor,long high live⟩
#print axioms branchAt
end Meter
end


section
namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring
variable {R : Type} [Ring R] (q : Division R) (A : R)


def shortTail (j : Nat) : Nat → R
  | 0 => 1
  | n+1 => 1 + q.inv j * (A * shortTail (j+1) n)

theorem shortTailSum (j n : Nat) :
    total (exp q A) j + exp q A (j+1) * shortTail q A (j+1) n =
      total (exp q A) (j+1+n) := by
  induction n generalizing j with
  | zero => rw [shortTail,mul_one,Nat.add_zero,total.eq_2 _ j]
  | succ n ih =>
    have step (x : R) : exp q A (j+1) * (q.inv (j+1) * (A*x)) =
        exp q A (j+1+1) * x := by
      rw [←mul_assoc,←q.central,mul_assoc,←mul_assoc (exp q A (j+1)),commutes,
          ←mul_assoc,exp.eq_2 q A (j+1)]
    rw [shortTail.eq_2,left_distrib,mul_one,step,←add_assoc,←total.eq_2,ih]
    rw [show j+1+1+n=j+1+(n+1) by omega]

theorem shortTailZero (n : Nat) : shortTail q A 0 n = total (exp q A) n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := shortTailSum q A 0 n
    rw [total.eq_1,exp.eq_1,exp.eq_2,exp.eq_1,mul_one,mul_assoc,
        show 0+1+n=n+1 by omega] at h
    exact h
end PaperCompact

namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Port Port.Box PaperCompact
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (inv : Division K) (B : Port.Box K k m g)


def shortHorner (j : Nat) : Nat → Port.Box K k m g
  | 0 => Port.Box.skip
  | n+1 => together Port.Box.skip (weigh (inv.inv j) ((shortHorner (j+1) n).serial B))

variable {c : K} {D : View K X m}
theorem shortHornerAction (st : stable D) (wt : weightedRead D)
    {a : Op K X} (diag : embeds c D B a) (j n : Nat) :
    embeds c D (shortHorner inv B j n) (shortTail (Native.liftDivision inv) a j n) := by
  induction n generalizing j with
  | zero => exact pass
  | succ n ih =>
    exact collect pass (weight st wt _ (connect st (ih (j+1)) diag))

theorem shortHornerBill (pos : 0<m) (J : Nat) (rate : Nat → Nat) (j n : Nat) :
    (shortHorner inv B j n).fee=n*(B.fee+5*m) ∧
    (shortHorner inv B j n).cost J rate=n*B.cost J rate := by
  induction n generalizing j with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    let P := (shortHorner inv B (j+1) n).serial B
    have z : (Port.Box.skip : Port.Box K k m g).fee=0 := rfl
    have z' : (Port.Box.skip : Port.Box K k m g).cost J rate=0 := rfl
    have t := togetherBill pos Port.Box.skip (weigh (inv.inv j) P) J rate
    have w := weighBill pos P J rate (inv.inv j)
    rw [shortHorner.eq_2,t.1,t.2,w.1,w.2,z,z']
    simp only [P,serial_fee,serial_cost,(ih (j+1)).1,(ih (j+1)).2,Nat.succ_mul]
    omega

theorem shortHornerProduct (st : stable D) (wt : weightedRead D)
    {sites : List (Op K X)} (ok : Pages sites)
    (diag : embeds c D B (pageSum sites)) :
    embeds c D (shortHorner inv B 0 sites.length) (pageProduct sites) := by
  have h := shortHornerAction inv B st wt diag 0 sites.length
  rw [shortTailZero,(pages _ sites ok).2] at h
  exact h
#print axioms shortHornerProduct
#print axioms shortHornerBill



theorem shortPinned (st : stable D) (wt : weightedRead D)
    {sites : List (Op K X)} (ok : Pages sites)
    (rank : Nat → Nat) (ell : Nat) (pos : 0<m) (labels : 0<ell)
    (diag : embeds c D (B.pinCalls rank ell) (pageSum sites))
    (J : Nat) (rate : Nat → Nat) {q C : Nat}
    (density : 0<C) (room : C^2*ell^4 ≤ q) (small : sites.length^4 ≤ q) :
    let P := shortHorner inv (B.pinCalls rank ell) 0 sites.length
    embeds c D P (pageProduct sites) ∧
    P.fee ≤ Meter.window q C * (B.fee+9*m) ∧
    P.cost J rate ≤ Meter.window q C * B.cost J rate := by
  refine ⟨shortHornerProduct inv _ st wt ok diag,?_⟩
  have cap := Meter.short density room small
  have p := pinsBill B rank ell pos J rate
  have t := shortHornerBill inv (B.pinCalls rank ell) pos J rate 0 sites.length
  rw [t.1,t.2,p.1,p.2]
  constructor
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ cap)
    rw [Nat.mul_assoc sites.length ell]
    apply Nat.mul_le_mul_left
    have h := Nat.le_mul_of_pos_left m labels
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm m ell,Nat.mul_left_comm ell 2,
      Nat.mul_left_comm ell 9]
    omega
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cap
#print axioms shortPinned
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Signed PhaseClock KeySpace.Contact Shared
open PaperSupport PaperCompact PaperCutoff Family
open Graph.Signed.Stationary.Grid.Wire Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static KeySpace
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g ell : Nat} (fit : w ≤ g) (low : Nat → Bool) (h n : Nat)
    (cut : v.markers q (v.barrier low n) ≤ C q) (d : Capped q.D (4*q.b+1))
    (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
    (f : Family v S) (ok : Portal.Agree f (v.network g w (256*q.D) (delay q) fit))
    (origin : Nat → Space S)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Len" => Route.size (AL) (v.retained low h n 0)
local notation "Pitch" => Codec.size (shortChart q)*(Codec.size (All)*(Len))
local notation "LV" => v.labelView q low h n p 0 origin g
local notation "H" => fullBand (v.outerTerm q fit low h n cut d p)

include space size ok in


theorem shortExternal (inv : Division K) (c : K)
    (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (hel : 0<ell) (B : Port.Box K (2*g) (ell*(Pitch)) g)
    (sound : Ribbon.embeds c (LV) B (H))
    (J : Nat) (rate : Nat → Nat) {Q : Nat}
    (room : (Series.density n)^2*ell^4 ≤ Q) (small : (2^h)^4 ≤ Q) :
    let P := Ribbon.shortHorner inv (B.pinCalls (fun t => t/(Pitch)) ell) 0 (2^h)
    Ribbon.embeds c (LV) P (pageProduct (f.list q low h n)) ∧
    P.fee ≤ Meter.window Q (Series.density n) * (B.fee+9*(ell*(Pitch))) ∧
    P.cost J rate ≤ Meter.window Q (Series.density n) * B.cost J rate := by
  have e := v.bandEvidence q fit low h n cut d p space size f ok (windowCut h n (ell-1) 0)
  have pin := v.pinnedCall q low h n p f 0 origin c hp zero B (H) (fun y x => sound x y) e.strict
  have span : (f.list q low h n).length = 2^h := by
    rw [Family.list,List.length_map]
    exact (Single.depth [] h).1
  have pos := v.occupiedPositive q (w:=w) low h n hel
  simp only [usedRadius,Nat.zero_sub,ite_self] at pos
  have a := Ribbon.shortPinned inv B (v.labelStable q low h n p 0 origin (g0:=g))
    (v.labelWeight q low h n p 0 origin (g0:=g)) (f.pages q low h n)
    (fun t => t/(Pitch)) ell pos hel (fun x y => pin y x) J rate (Series.positive n)
    room (by rw [span]; exact small)
  rw [span] at a
  exact a
#print axioms shortExternal
end EntryClock.Instance
end


section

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
variable (low : Nat → Bool) (rad : Nat)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "Act" => v.layerSum q a fit cut d bH

variable (hc : s.c=v.half) (xs : List (Command q)) (hg : 0<bH)
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
local notation "Rad" => usedRadius bH j 0
local notation "Mask" => realCut bH j 0
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back 0 inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back 0
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back 0
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back 0
local notation "Side" => Mid.program (w:=w) v q bH j low (Rad) (homeList bH) g0
local notation "Oper" => Mid.go v q d (homeList bH) fit
local notation "Paid" => v.paidEnd q a fit cut d bH j low
variable (size : 64*bH ≤ q.D)
local notation "Pair" => v.duet q a fit cut d bH j room useRow z s low 0 ell

local notation "BRun" => v.bandRun q a fit cut d bH j room useRow z s low back 0 ell
local notation "PE" => v.paidEnd q a fit cut d bH j low back 0

theorem radiusPositive (h n : Nat) : 0<Family.radius h n := Nat.succ_pos _

theorem uncutMask (u : (X) → K) :
    ((realCut bH j 0).T (G)).app u = v.admitted q bH low j (usedRadius bH j 0) u := by
  have free : (realCut bH j 0).free=true :=
    _root_.decide_eq_true (Nat.mul_pos (by decide : 0<2) (radiusPositive bH j))
  funext y
  simp [CutAt.T,free,Native.read,admitted,liveCell,retained,usedRadius]

include hg hc in
theorem uncutVisible :
    Ribbon.embeds s.c (Obs) ((BV) back ix)
      ((Cut) * ((Act) back ix) * (Cut)) := by
  intro F y hy
  have ok : (Rad)=0 ∨ 2≤(Rad) := Or.inl (by simp [usedRadius])
  have r := v.layerRead q a fit cut d bH j room useRow z s F y low (Rad) back ix hg ok hc hy
  simp only [Op.mul_apply,v.uncutMask q bH j low _]
  exact v.maskInput q bH j _ _ low (Rad) r

include hg hc in
theorem uncutDoLayers (r : Ribbon.Frame K) (a0 : Nat → Op K (X))
    (hr : Ribbon.live (Obs) r ptr (Ribbon.exhibit f a0) Lmax) :
    let out := (Shader) r.p
    Port.Good g0 (2^(2*g0)) out.rows r.p r.s ∧
    Ribbon.live (Obs) (Ribbon.move s.c r out.rows) out.ptr
      (Ribbon.exhibit f (xs.foldl (fun a b => Ribbon.shift inverse ((Charged) b) a) a0)) Lmax := by
  have e := Ribbon.chainAction s.c (Obs) inverse r ptr (Ribbon.exhibit f a0)
    (Order) (Charged) xs Lmax
    (fun t => v.uncutVisible q a fit cut d bH j room useRow z s low t.1 t.2 hc hg) hr
    (v.noRank q bH j (g0:=g0) low 0)
  rw [Ribbon.streamEq] at e
  exact e

include hg hc in
theorem uncutRibbonRead (r : Ribbon.Frame K) (a0 : Nat → Op K (X))
    (hr : Ribbon.live (Obs) r ptr (Ribbon.exhibit f a0) Lmax) :
    let out := (RC) r.p
    Port.Good g0 (2^(2*g0)) out.rows r.p r.s ∧
    Ribbon.live (Obs) (Ribbon.move s.c r out.rows) out.ptr
      (Ribbon.exhibit f (if inverse then Ribbon.inverse (CL) (Shared.count q) a0
        else Ribbon.direct (CL) (Shared.count q) a0)) Lmax := by
  have e := v.uncutDoLayers q a fit cut d bH j room useRow z s f low hc (direction q back inverse)
    hg inverse ptr Lmax r a0 hr
  unfold ribbonCode
  cases inverse <;>
    simp only [direction,orderedPass,Bool.false_eq_true,ite_false,ite_true,
      Ribbon.shift,←List.map_reverse,List.foldl_map,Ribbon.inverse,Ribbon.direct,chargedLink] at e ⊢ <;>
    exact e

include hg in
theorem uncutEndVisible :
    Ribbon.embeds s.c (Obs) ((End) last bH low j (Rad) s) ((CE) last) := by
  intro F y hy
  have ok : (Rad)=0 ∨ 2≤(Rad) := Or.inl (by simp [usedRadius])
  have r := v.endRanked q a cut d back last bH low j (Rad) s F y hg ok hy
  simp only [chargedEnd,Op.mul_apply,v.uncutMask q bH j low _]
  exact v.maskInput q bH j _ _ low (Rad) r

include hg hc in
theorem uncutBandActs (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (BRun)
      (fun a t => Threshold.sum (List.finRange ell) (fun u => (PE) u.val t.val * a u)) := by
  have stable : Ribbon.stable (Obs) := v.readStable q (w:=w) (g0:=g0) bH j low 0
  refine Ribbon.occupyAction (Shared.count q) v.half (CL) ((CE) false) ((CE) true) ?_
    (Ribbon.pointwiseRuns (Start) ((CE) false) stable
      (v.uncutEndVisible q a cut d bH j s low back hg false)) ?_
    (Ribbon.pointwiseRuns (Stop) ((CE) true) stable
      (v.uncutEndVisible q a cut d bH j s low back hg true))
    (v.scaleView q bH j low 0) (v.noRank q bH j low 0) (v.zeroView q bH j low 0) hel
  · intro r f ptr a0 hr
    exact v.uncutRibbonRead q a fit cut d bH j room useRow z s f low back hc hg true ptr (ellN) r a0 hr
  intro r f ptr a0 hr
  exact v.uncutRibbonRead q a fit cut d bH j room useRow z s f low back hc hg false ptr (ellN) r a0 hr

include hg hc size in
theorem uncutDuetActs (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (Pair)
      (fun a k' => Threshold.sum (List.finRange ell) (fun j' => Threshold.sum (List.finRange ell)
        (fun t => Ribbon.pipe ((Oper) false) ((Oper) true) ((Paid) false 0) ((Paid) true 0)
          j'.val t.val k'.val * a j'))) := by
  have st : Ribbon.stable (Obs) := v.readStable q (w:=w) (g0:=g0) bH j low 0
  have mid (flag : Bool) : Ribbon.embeds s.c (Obs) ((Side) flag) ((Oper) flag) :=
    fun x src h => Mid.runs v q bH s.c src x j low (Rad) d (homeList bH) fit
      (distinctHomes bH) (insideHomes bH) size room flag h
  exact Ribbon.flowActs (f:=(Paid) false 0) (r:=(Paid) true 0)
    (v.uncutBandActs q a fit cut d bH j room useRow z s low false hc hg ell hel)
    (Ribbon.pointLabels ((Side) true) ((Oper) true) st (mid true) hel)
    (Ribbon.pointLabels ((Side) false) ((Oper) false) st (mid false) hel)
    (v.uncutBandActs q a fit cut d bH j room useRow z s low true hc hg ell hel)
    (v.noRank q bH j low 0) hel

include hg hc size in
theorem uncutDuetPaid (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (Pair)
      (fun A k' => Threshold.sum (List.finRange ell) (fun j' => Threshold.sum (List.finRange ell)
        (fun t => v.bandPaid q fit low bH j a cut d j'.val t.val k'.val (realCut bH j 0) * A j'))) := by
  have r := v.uncutDuetActs q a fit cut d bH j room useRow z s low hc hg ell size hel
  simp only [paidPipe] at r
  exact r

end EntryClock.Instance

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
include hc hg size in
theorem uncutDuetValid (live : 0<(M0)) : Ribbon.legalShell q s.c live hel (Pair) g0 (2*g0) :=
  Ribbon.legalOfActs q s.c live hel (Pair)
    (v.uncutDuetPaid q (A0) fit cut d h n room useRow z s low hc hg ell size hel)
    (v.readStable q (w:=w) (g0:=g0) h n low (C0)) (v.zeroView q h n low (C0))
local notation "Legal" => v.uncutDuetValid q fit low h n cut d size room useRow z s hc hg hel
def uncutOrdinaryBox (hc : s.c=v.half) (hg : 0<h)
    (hel : 0<ell) (size : 64*h ≤ q.D) : Port.Box K (2*g0) (Ext) g0 :=
  if live : 0<(M0) then Ribbon.boxOfShell q s.c live hel (Pair)
    (v.uncutDuetValid q fit low h n cut d size room useRow z s hc hg hel live)
  else Port.Box.skip

local notation "Ord" => v.uncutOrdinaryBox q fit low h n cut d room useRow z s hc hg hel size
local notation "Layer" => v.bandLayer q fit low h n cut d p space size f ok

set_option maxHeartbeats 600000 in
theorem uncutPhysicalBand (hc : s.c=v.half) (hg : 0<h) (hel : 0<ell)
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
          ((v.bandLayer q fit low h n cut d p space size f ok).F 0).app (x l) i := by
  intro out last
  have e := v.uncutDuetPaid q (A0) fit cut d h n room useRow z s low hc hg ell size hel
  let mat := fun a b k : Fin ell =>
    v.bandPaid q fit low h n (A0) cut d a.val b.val k.val (realCut h n 0)
  have matEq : mat = v.bandMatrix q fit low h n cut d 0 := by
    funext a b k
    simp only [mat,bandMatrix,Nat.zero_sub]
  have act := Ribbon.expose (v.tagLine q hel) mat
    e r src (fun j l => v.bandEntrance q p (x l) (origin l) j) input
  rw [matEq] at act
  refine ⟨act.1,fun k => ⟨(act.2 k).1,(act.2 k).2.1⟩,?_⟩
  intro l i same valid keep bound
  have pos := radiusPositive h n
  exact (v.readExit q low h n p (R0) i l _ _ (act.2 (p.read i.2).1).2.2 valid keep bound).trans
    (v.outerRead q fit low h n cut d p space size f ok 0 (by omega) x origin l i same)

variable (src : Port.Bank K) (x : Nat → Space S → K) (origin : Nat → Space S)
theorem uncutOrdinaryRun (input : v.ordinaryInput q (g0:=g0) low h n p (R0) src x origin) :
    v.ordinaryOutput q (g0:=g0) low h n p (R0) ((Ord).eval s.c src)
      (fun l => ((Layer).F 0).app (x l)) origin := by
  intro l i same valid keep bound
  let y := (p.read i.2).2
  have ht := Port.below ((All).rank (currentKeys q y)).isLt (Route.below (AL) valid keep)
  have live' : 0<(M0) := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  have init := v.entryRead q low h n p (R0) src x origin live' hel s.c input
  have run := (v.uncutPhysicalBand q fit low h n cut d p space size f ok room useRow z s hc hg hel x origin
      _ (Ribbon.starts 0) init).2.2 l i same valid keep bound
  have endrow := Ribbon.boxRead q s.c live' hel (Pair) ((Legal) live') src l i.1.2.2.2 _
    (shortValid q (nowTape q y)) ht (p.read i.2).1
  unfold uncutOrdinaryBox
  erw [dite_eq_left live']
  refine endrow.trans ?_
  simp only [Ribbon.move,Ribbon.base,Nat.zero_add] at run ⊢
  exact run

variable (J : Nat) (rate : Nat → Nat)
local notation "Sc" => v.labelScans q (A0) fit cut d h n room useRow z s low
local notation "Vol" => Codec.size (rankChart q)*(M0)
local notation "Outside" => Codec.size (shortChart q)*(M0)
local notation "N0" => Ribbon.depth (Shared.count q) ell
local notation "Bill" => 4*((N0)*(Shared.ticks q*272*(J*(Vol)*rate w)))+
    4*((N0)*(Shared.ticks q*32*(J*(Vol)*rate w)))
theorem uncutOrdinaryBill :
    (Ord).fee ≤
      (Sc) false (C0) ell + (Sc) true (C0) ell + ell*(7*(Vol))+
        ell*(2*(Vol))+ell*(2*(Outside)) ∧
    (Ord).cost J rate = (Bill) := by
  unfold uncutOrdinaryBox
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
#print axioms uncutOrdinaryRun
#print axioms uncutOrdinaryBill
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

include hp zero space ok in
theorem uncutExternal :
    Ribbon.embeds s.c (LV) (Ord) (Xsum) := by
  intro x src u
  have a := v.uncutOrdinaryRun q fit low h n cut d p space size f ok room useRow z s
    hc hg hel src x origin u
  rw [v.zeroIsFull q fit low h n cut d p space size f ok (radiusPositive h n)] at a
  exact v.ordinarySame q low h n p (R0) _ _ origin hp zero a

variable (inv : Division K) (J : Nat) (rate : Nat → Nat)
local notation "P" => Ribbon.shortHorner inv (Port.Box.pinCalls (Ord) (fun t => t/(Pitch)) ell) 0 (2^h)
include hp zero space ok in
theorem uncutHorner {Q : Nat} (cap : (Series.density n)^2*ell^4 ≤ Q) (small : (2^h)^4 ≤ Q) :
    Ribbon.embeds s.c (LV) (P) (pageProduct (f.list q low h n)) ∧
    (P).fee ≤ Meter.window Q (Series.density n)*((Ord).fee+9*(Ext)) ∧
    (P).cost J rate ≤ Meter.window Q (Series.density n)*(Ord).cost J rate := by
  have h0 := v.uncutExternal q fit low h n cut d p space size f ok room useRow z s
    hc hg hel origin hp zero
  have e := v.bandEvidence q fit low h n cut d p space size f ok (windowCut h n (ell-1) 0)
  have pin := v.pinnedCall q low h n p f (R0) origin s.c hp zero (Ord) (Xsum)
    (fun y x => h0 x y) e.strict
  have span : (f.list q low h n).length = 2^h := by
    rw [Family.list,List.length_map]
    exact (Single.depth [] h).1
  have pos : 0<(Ext) := by
    have t := v.occupiedPositive q (w:=w) low h n hel
    rw [Nat.zero_sub] at t
    exact t
  have a := Ribbon.shortPinned inv (Ord) (v.labelStable q low h n p (R0) origin (g0:=g0))
    (v.labelWeight q low h n p (R0) origin (g0:=g0)) (f.pages q low h n)
    (fun t => t/(Pitch)) ell pos hel (fun x y => pin y x) J rate (Series.positive n)
    cap (by rw [span]; exact small)
  rw [span] at a
  exact a
#print axioms uncutExternal
#print axioms uncutHorner
end EntryClock.Instance
end


section

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact EntryClock.Contact.Phase
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open PaperCompact.Cross PaperCompact.LocalSum
set_option synthInstance.maxSize 512
variable {K Y : Type} [CommRing K] {m H R w k C : Nat}
  (q : Plan) (h B d : Nat)

structure UncutGeometry (q : Plan) (h d : Nat) : Prop where
  high : h≤2^q.b
  big : 4≤q.b
  tall : 0<h
  full : d=0

variable (s : Scalars K) (u v : Wire.Deck K Y H m R w k)
local notation "AL" => Codec.all H m R w
local notation "U" => Route.size (AL) (v.homes.zone [] d)

theorem uncutSliceCost (geo : UncutGeometry q h d) (hu : u.height=h)
    (small : Capped u.labels.length (645*q.b+11)) :
    (U)*unitsOut d ≤ (AL).size*unitsIn B d ∧
    Port.bill (Port.scans 1) ((if d=0 then u.allPlus else v).charge s (launchRadius h d))*unitsOut d ≤
      halfRate q*((AL).size*unitsIn B d) := by
  have amount : 2*(u.labels.length*cubePrice h+1+7) ≤ halfRate q :=
    movingRate q h geo.high small geo.big
  have eq := geo.full
  subst d
  simp only [unitsOut,unitsIn,launchRadius,ite_true,Nat.mul_one]
  constructor
  · unfold Route.size indices
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
  have x := (u.fullInvoice s (by rw [hu];exact geo.tall) 1 (fun _ => 0)).2
  rw [hu,Nat.one_mul] at x
  refine Nat.le_trans x (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ amount))
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2];rfl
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
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "D" => Twin.digits w 17
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "N" => Route.size (AL) (G0)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad

variable (lo : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (B : Nat)
    (geo : UncutGeometry q bH rad)
local notation "Out" => unitsOut rad
local notation "In" => unitsIn B rad
local notation "Slice" => (Codec.size (AL)*(In))
local notation "FrontVolume" => Codec.size (All)*(Slice)

include lo space geo in
theorem uncutTickSlice :
    (N)*(Out) ≤ (Slice) ∧
    Port.bill (Port.scans 1) ((A0).charge s (R0))*(Out) ≤ halfRate q*(Slice) := by
  have mv : Capped (DD).labels.length (645*q.b+11) := by
    change Capped (v.movingList q a t).length _
    rw [v.moveCount]
    exact (v.linkCap q a d lo space t _).widen (by omega)
  have e := uncutSliceCost q bH B rad s (DD) (GD) geo rfl mv
  rw [v.gradedZone] at e
  exact e

include lo space geo in
theorem uncutTickEnvelope :
    (FT).fee*(Out) ≤ scanRate q*(FrontVolume) ∧
    (BT).fee*(Out) ≤ scanRate q*(FrontVolume) := by
  have inv := v.uncutTickSlice q a fit cut d t bH j s low rad lo space B geo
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
variable (back : Bool)
local notation "FullV" => Codec.size (rankChart q)*(FrontVolume)
local notation "RV" => Codec.size (rankChart q)*(V0)

include geo space lo fit cut d s in
theorem uncutRetainedScale :
    (RV)*(Out) ≤ (FullV) := by
  let t0 : Fin (Shared.ticks q) := ⟨0,by have := q.size;have := q.pos;unfold Shared.ticks;omega⟩
  have inv := (v.uncutTickSlice q a fit cut d t0 bH j s low rad lo space B geo).1
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ inv)

include geo space lo in
theorem uncutTrackMax :
    v.trackFee q a fit cut d bH j room useRow z s low rad back*(Out) ≤
      Shared.count q * (scanRate q*(FullV)) := by
  have inv := v.uncutRetainedScale q a fit cut d bH j s low rad lo space B geo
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
      have y := v.uncutTickEnvelope q a fit cut d p bH j room useRow z s low rad lo space B geo
      split
      · exact stretch y.2 _
      · exact stretch y.1 _
    rw [List.length_finRange];exact Nat.le_refl _
#print axioms uncutRetainedScale
#print axioms uncutTrackMax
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
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "EndBox" => v.endBox q (g0:=g0) (w:=w) a cut d back stop h low j rad s
variable (B : Nat) (geo : UncutGeometry q h rad)
local notation "Full" => Codec.size (rankChart q) * (Codec.size (All)*(Codec.size (AL)*unitsIn B rad))
include geo in
theorem uncutEndLimit :
    (EndBox).fee*unitsOut rad ≤ halfRate q*(Full) := by
  let u := v.endDeck q a cut d back stop h (2*g0)
  let y := v.edgeGraded q a cut d back stop h (2*g0) low j
  have small : Capped u.labels.length (645*q.b+11) := by
    change Capped (T).length _
    rw [v.endLabels]
    exact lastCap q d stop back
  have z := uncutSliceCost q h B rad s u y geo rfl small
  rw [(v.endPrice (w:=w) (g0:=g0) q a cut d back stop h low j rad s 1 (fun _ => 0)).1,
    Nat.mul_assoc,Nat.mul_assoc]
  rw [Nat.mul_left_comm (halfRate q),Nat.mul_left_comm (halfRate q)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z.2)
#print axioms uncutEndLimit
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
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "D" => Twin.digits w 17
variable (low : Nat → Bool) (rad : Nat)
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
variable (lo : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m≤4*q.b)
    (B : Nat)

variable (clock ell : Nat) (back : Bool)
local notation "Rad" => usedRadius bH j clock
variable (geo : UncutGeometry q bH (usedRadius bH j clock))
local notation "L0" => Shared.count q
local notation "Scale" => unitsOut (Rad)
local notation "N0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*unitsIn B (Rad)))
local notation "Allowance" => v.labelAllowance q a fit cut d bH j room useRow z s low
include lo space geo in
theorem uncutBandScale (hel : 0<ell) (len : Shared.count q ≤ ell) :
    (Allowance) back clock ell*(Scale) ≤ (32*(L0)+11)*ell*(scanRate q*(N0)) := by
  have r := v.uncutRetainedScale q a fit cut d bH j s low (Rad) lo space B geo
  have h := v.uncutTrackMax q a fit cut d bH j room useRow z s low (Rad) lo space B geo back
  have e (c : Bool) := v.uncutEndLimit (w:=w) (g0:=g0) q a cut d back c bH low j (Rad) s B geo
  refine Ribbon.armBound ?_ h ?_ hel ?_
  · exact Nat.mul_le_mul (show 2 ≤ scanRate q from Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ scanExponent q by unfold scanExponent;omega)) r
  · rw [Nat.add_mul,←twiceHalf,Nat.add_mul]
    exact Nat.add_le_add (e false) (e true)
  · unfold Ribbon.depth;omega
#print axioms uncutBandScale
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
theorem uncutOrdinaryEnvelope (hl : 0<Shared.count q) (bd : ell≤2*Shared.count q) :
    (Ord).fee ≤ (Allowance) false (C0) ell + (Allowance) true (C0) ell + ell*(3*(Vol)+4*(Outside)) ∧
    (Ord).cost J rate = (Bill) := by
  have a := v.uncutOrdinaryBill q fit low h n cut d size room useRow z s hc hg hel J rate
  refine ⟨Nat.le_trans a.1 ?_,a.2⟩
  rw [labelIdentity,labelIdentity]
  exact Ribbon.slackFull (Vol) (Outside) (N0) (Shared.count q) ell _ _ _ _ hl bd

variable (lo : 2^(8*v.m) ≤ v.b)
  (high : h≤2^q.b) (big : 4≤q.b) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
local notation "Cutoff" => Family.radius h n
local notation "Num" => unitsIn (Cutoff) (R0)
local notation "Den" => unitsOut (R0)
local notation "Full0" => Codec.size (All)*Codec.size (AL)
local notation "Y0" => Codec.size (rankChart q)*(Codec.size (All)*(Codec.size (AL)*(Num)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Full0))
include lo space high big len bd in
theorem uncutPhysicalScans :
    (Ord).fee*(Den) ≤ 2^(160+697*q.b)*((Ref)*(Num)) := by
  have geo : UncutGeometry q h (R0) := ⟨high,big,hg,by simp [usedRadius]⟩
  have sc (back : Bool) := v.uncutBandScale q (A0) fit cut d h n room useRow z s low lo space
    (Cutoff) (C0) ell back geo hel len
  have inv := v.uncutRetainedScale q (A0) fit cut d h n s low (R0) lo space (Cutoff) geo
  have hl : 0<Shared.count q := by
    have := q.size;have := q.pos;unfold Shared.count Shared.ticks;omega
  have bill := (v.uncutOrdinaryEnvelope q fit low h n cut d size room useRow z s hc hg hel 1
    (fun _ => 0) hl bd).1
  have ratio : ell*(Y0) ≤ 2*((Ref)*(Num)) := shortFactor (rankRatio q d big)
  have small : (Outside) ≤ (Vol) := Nat.mul_le_mul_right _ (noGain q)
  exact Nat.le_trans (jointInvoice bill small (sc false) (sc true) inv (Nat.two_pow_pos _) ratio)
    (Nat.mul_le_mul_right _ (jointCap q d big))
#print axioms uncutPhysicalScans

include lo high big len bd space in
theorem uncutPhysicalChildren :
    (Ord).cost J rate*(Den) ≤ 16*Shared.ticks q*304*(J*((Ref)*(Num))*rate w) := by
  have geo : UncutGeometry q h (R0) := ⟨high,big,hg,by simp [usedRadius]⟩
  have inv := v.uncutRetainedScale q (A0) fit cut d h n s low (R0) lo space (Cutoff) geo
  have hl : 0<Shared.count q := by
    have := q.size;have := q.pos;unfold Shared.count Shared.ticks;omega
  rw [(v.uncutOrdinaryEnvelope q fit low h n cut d size room useRow z s hc hg hel J rate hl bd).2]
  have ratio : ell*(Y0) ≤ 2*((Ref)*(Num)) := shortFactor (rankRatio q d big)
  exact cappedChildren J _ (by unfold Ribbon.depth;omega) inv ratio
#print axioms uncutPhysicalChildren


local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)
variable (Q : Nat)
local notation "R" => Meter.window Q (Series.density n)



include hp zero ok space lo high big len bd cut d size room useRow z hc hg hel inv in
set_option maxHeartbeats 520000 in
theorem uncutProduct (cap : (Series.density n)^2*ell^4 ≤ Q) (small : (2^h)^4 ≤ Q) :
    ∃ prog : Port.Box K (2*g0) (Ext) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      prog.fee ≤ (R)*((LocalFee)+9*(Ref)) ∧ prog.cost J rate ≤ (R)*(Calls) := by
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
#print axioms uncutProduct
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary.Grid
open PaperCompact PaperCompact.LocalProduct PaperCompact.Cross
variable {K X I : Type} [CommRing K] {s : Meter K} {idx : X → I}
variable {n scan child : Nat} {D : View K X n} {H : Filter I} {A : Op K X}


def pick {U V : Type} {a : Codec U} {b : Codec V} (e : Recode a b)
    (m j : Nat) (src : Port.Bank K) : Port.Bank K :=
  fun l r i => src l r (e.src (j*m+i))


structure Frozen (s : Meter K) (idx : X → I) (H : Filter I) (D : View K X n)
    (A : Op K X) (scan child : Nat) where
  U : Type
  V : Type
  Y : Type
  outer : Codec U
  packed : Codec V
  reorder : Recode outer packed
  width : outer.size = n
  L : Nat
  m : Nat
  count : packed.size = L*m
  pos : 0<L
  point : Fin L → Nat → Y → X
  inside : ∀ j l y, H (idx (point j l y))=true
  view : Fin L → View K Y m
  fixed : ∀ j, stable (view j)
  split : ∀ src f, D.rep src f ↔ ∀ j, (view j).rep (pick reorder m j.val src)
    (fun l y => f l (point j l y))
  inner : Fin L → Op K Y
  restrict : ∀ j l (x : X → K) y, A.app x (point j l y) =
    (inner j).app (fun z => x (point j l z)) y
  body : Port.Box K s.k m s.g
  action : ∀ j, embeds s.c (view j) body (inner j)
  fee : body.fee ≤ scan*m
  costs : body.cost s.J s.rate ≤ child*m

namespace Frozen
variable (f : Frozen s idx H D A scan child)
local notation "Cut" => Masks.cut (Native.masks K idx) H
local notation "Op0" => freeze (Cut) A
local notation "Copy" => pick f.reorder f.m

def run : Port.Box K s.k n s.g :=
  Sheet.resize (Sheet.sandwich f.reorder (f.body.across f.pos) f.count) f.width

theorem charges : f.run.fee=4*n+f.L*f.body.fee ∧
    f.run.cost s.J s.rate = f.L*f.body.cost s.J s.rate := by
  have a := Sheet.sandCost f.reorder (f.body.across f.pos) f.count s.J s.rate
  have b := f.body.acrossFee f.pos s.J s.rate
  have e := Sheet.sameFee (Sheet.sandwich f.reorder (f.body.across f.pos) f.count) f.width s.J s.rate
  exact ⟨e.1.trans (a.1.trans (by rw [f.width,b.1])), e.2.trans (a.2.trans b.2)⟩

theorem read (src : Port.Bank K) (j : Fin f.L) (l r i : Nat) (hi : i<f.m) :
    (Copy) j.val (f.run.eval s.c src) l r i =
      f.body.eval s.c ((Copy) j.val src) l r i := by
  have h : j.val*f.m+i < f.packed.size := f.count.symm ▸ Port.below j.isLt hi
  have ok : f.reorder.src (j.val*f.m+i) < f.outer.size := (f.outer.rank _).isLt
  unfold run pick
  rw [Sheet.resized, Sheet.sandEval _ _ _ _ _ _ _ _ ok, f.reorder.ts _ h]
  refine f.body.acrossEval f.pos s.c _ _ _ j.isLt ?_ l r i hi
  intro _ _ _ _
  rw [Sheet.permuted]

theorem frozenRead (j : Fin f.L) (l : Nat) (x : X → K) (y : f.Y) :
    (Op0).app x (f.point j l y) = (f.inner j).app (fun z => x (f.point j l z)) y := by
  have pass : ∀ z, (Cut).app x (f.point j l z) = x (f.point j l z) := by
    intro z
    simp only [Native.masks, Native.read, f.inside, ite_true]
  rw [freeze,Op.mul_apply,Op.mul_apply]
  simp only [Native.masks, Native.read, f.inside, ite_true]
  rw [f.restrict]
  exact congrArg (fun p => (f.inner j).app p y) (funext pass)

theorem executes : embeds s.c D f.run (Op0) := by
  intro x src hx
  apply (f.split _ _).mpr
  intro j
  have y := f.action j _ _ ((f.split _ _).mp hx j)
  simp only [f.frozenRead]
  exact f.fixed j y (fun l r i hi => (f.read src j l r i hi).symm)

include f in
theorem fits : Fits s D (Op0) ((scan+4)*n) (child*n) := by
  have eq : f.L*f.m=n := f.count.symm.trans (f.reorder.equal.symm.trans f.width)
  have a := Nat.mul_le_mul_left f.L f.fee
  have b := Nat.mul_le_mul_left f.L f.costs
  rw [Nat.mul_left_comm,eq] at a b
  refine ⟨f.run,f.executes,?_,?_⟩
  · rw [f.charges.1,Nat.add_mul]; omega
  · rw [f.charges.2]; exact b
end Frozen

variable (w : Mesh s idx) (a0 : LocalProduct.Bank (Native.masks K idx))


def Mesh.ChildPlans (scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →
    ∀ (b : Bool) d, 0<d → d≤2^(j+1) →
    ∀ z, z=LocalProduct.mark d ∨ z=deeper d →
      let U := gate (a0.load (b::p)) z
      0<w.width U → Nonempty (Frozen s idx U (w.grid U) (a0.call ((!b)::p)) scan child)

theorem Mesh.assemble {depth : Nat} (h : w.ChildPlans a0 scan child depth) :
    w.Supplies a0 (scan+4) child depth := by
  intro p j dep b d pos small z select U
  by_cases live : 0 < w.width U
  · obtain ⟨f⟩ := h p j dep b d pos small z select live
    exact f.fits
  exact Fits.blank (w.vacuous U) live

variable (xs : List I) (copies : Nat)
  (width : ∀ u, w.width u ≤ copies*(xs.filter u).length)

include width in
theorem Mesh.frozenRoot {R d k V : Nat} (cap : copies*xs.length≤V)
    (sound : a0.Sound k) (plans : w.ChildPlans a0 scan child k)
    (grades : a0.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hd : 0<d) (hr : 0<R) (base : 484*2^k ≤ R*d^2) :
    let z := w.volume a0 [] d k
    48*z ≤ V ∧ Fits s (w.grid (fun _ => true)) (a0.run [] d k)
      (scan*z+32*V) (child*z) := by
  let z := w.volume a0 [] d k
  have supply := w.assemble a0 plans
  have small : 48*z ≤ V := (w.rootPrice a0 xs copies width cap sound supply
    grades room hd hr base).1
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
  have e := w.tail a0 (scan+4) child k sound supply [] d k (Nat.zero_add _) hd
  have y := w.through (T:=fun _ => true) (L:=P) (R:=P) (fun _ _ => rfl) (fun _ h => h) e
  refine ⟨small,?_⟩
  change Fits s _ (C*(a0.run [] d k)*C)
    (22*w.width P+(scan+4+24)*z+2*(w.width (fun _ => true)+w.width P)) (child*z) at y
  rw [fix,Nat.add_mul,Nat.add_mul (scan)] at y
  unfold z at y small
  exact y.bound (by have t := bound P; have u := bound (fun _ => true); omega) (Nat.le_refl _)

#print axioms Frozen.charges
#print axioms Frozen.executes
#print axioms Frozen.fits
#print axioms Mesh.assemble
#print axioms Mesh.frozenRoot
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Family
open Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross
variable {K S Y : Type} [CommRing K] {v : Instance K} (f : Family v S)
    (q : PhaseClock.Plan) (low : Nat → Bool) (h n : Nat)


theorem restrictCall (p : Path) (point : Y → Space S) (page : Path → Op K Y)
    (step : ∀ t ∈ Stationary.leaves p (h-p.length), ∀ (x : Space S → K) y,
      (f.unit q low n t).app x (point y) = (page t).app (fun z => x (point z)) y)
    (x : Space S → K) (y : Y) :
    ((f.external q low h n).call p).app x (point y) =
      (pageProduct ((Stationary.leaves p (h-p.length)).map page)).app (fun z => x (point z)) y := by
  simp only [external,block]
  generalize Stationary.leaves p (h-p.length) = ts at *
  induction ts generalizing y with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,pageProduct,Op.mul_apply,Op.add_apply,Op.one_apply]
    have ind := fun z => ih z (fun u h => step u (List.mem_cons_of_mem t h))
    rw [step t List.mem_cons_self, ind y, funext ind]
#print axioms restrictCall
end EntryClock.Instance.Family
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


include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem longProductFromCopies (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).ChildPlans (Bank0) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate)) := by
  let mesh := (Grid0)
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
  have e := mesh.frozenRoot (Bank0) (Xs) copies width cap (f.sound q low h n) smaller
    (f.poolGrades q low h n cut d en) (Series.fit pos wide lower) (Nat.succ_pos _) pos lower
  obtain ⟨small,root⟩ := e
  obtain ⟨ext,other,fees,calls⟩ := Ribbon.Fits.castView eq view root
  obtain ⟨prog,ok0,bill⟩ := v.pricedLayer q fit low h n cut d p space size f ok room useRow z s hc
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
#print axioms longProductFromCopies
end EntryClock.Instance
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

theorem childDensity {R d j : Nat}
    (room : 16^3*R^2*2^(j+1) ≤ d^3) (live : d ≤ 2^(j+1)) :
    32*R ≤ 2^j := by
  have t := Nat.le_trans room (Nat.pow_le_pow_left live 3)
  rw [show (2^(j+1))^3 = (2^(j+1))^2 * 2^(j+1) from Nat.pow_succ ..] at t
  have e := Nat.le_of_mul_le_mul_right t (Nat.pow_pos (by decide : 0<2))
  rw [Nat.pow_succ 2 j,Nat.mul_pow] at e
  apply Nat.le_of_not_lt
  intro small
  have bad := Nat.pow_lt_pow_left small (by decide : 2 ≠ 0)
  rw [Nat.mul_pow] at bad
  omega

theorem descendSquare {R d j : Nat} (hd : 0 < d) (base : 484*2^(j+1) ≤ R*d^2) :
    484*2^j ≤ R*(deeper d)^2 := by
  have h := Nat.pow_le_pow_left (rounding d hd).2.1 2
  change (5*d)^2 ≤ (6*deeper d)^2 at h
  rw [Nat.mul_pow,Nat.mul_pow] at h
  have t := Nat.mul_le_mul_left R h
  rw [Nat.mul_left_comm R, Nat.mul_left_comm R (6^2)] at t
  rw [Nat.pow_succ] at base
  omega

theorem childSize {R d j : Nat} (base : 484*2^(j+1) ≤ R*d^2) (live : d ≤ 2^(j+1)) :
    242 ≤ R*2^j := by
  have h := Nat.le_trans base (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left live 2))
  rw [Nat.pow_two, ←Nat.mul_assoc] at h
  have t := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide : 0<2))
  rw [Nat.pow_succ, ←Nat.mul_assoc] at t
  omega

theorem childHeight {R j : Nat} (density : 32*R ≤ 2^j) (size : 242 ≤ R*2^j) : 7 ≤ j := by
  apply Nat.le_of_not_lt
  intro low
  have a : 2^j ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.mul_le_mul (by omega : R ≤ 2) a
  omega

theorem roomThree {d R k : Nat} (room : 16^3*R^2*2^k ≤ d^3) (hr : 0<R) :
    3 ≤ d := by
  have h := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2) (n:=k))) room
  have a : 16^3 ≤ d^3 := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)) h
  apply Nat.le_of_not_gt
  intro small
  have t := Nat.pow_le_pow_left (by omega : d ≤ 2) 3
  omega



def Mesh.PositivePlans (R scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →
    7≤j → 32*R≤2^j → 242≤R*2^j →
    ∀ (b : Bool) d, 3≤d → d≤2^(j+1) →
    16^3*R^2*2^(j+1) ≤ d^3 → 484*2^(j+1) ≤ R*d^2 →
    ∀ z, z=LocalProduct.mark d ∨ z=deeper d →
      let U := gate (a0.load (b::p)) z
      0<w.width U → Nonempty (Frozen s idx U (w.grid U) (a0.call ((!b)::p)) scan child)

theorem Mesh.positiveTail {R depth : Nat} (hd : a0.Sound depth)
    (plans : w.PositivePlans a0 R scan child depth)
    (hr : 0<R) (p : Path) (d j : Nat) (dep : p.length+j=depth)
    (room : 16^3*R^2*2^j ≤ d^3) (base : 484*2^j ≤ R*d^2) :
    let P := gate (a0.load p) d
    Fits s ((G) P) (a0.run p d j) (22*(VW) P+(scan+4+24)*(Vol) p d j) (child*(Vol) p d j) := by
  have empty (p : Path) d :
      Fits s ((G) (gate (a0.load p) d)) 0 ((VW) (gate (a0.load p) d)) 0 :=
    Fits.zero (w.vacuous _) (w.zerosAt _)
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
          Fits s ((G) H) (freeze ((CW) H) (a0.call ((!b)::p))) ((scan+4)*(VW) H) (child*(VW) H) := by
        intro H
        by_cases live : 0<w.width H
        · obtain ⟨f⟩ := plans p j dep high rich many b d three small room base u sel live
          exact f.fits
        exact Fits.blank (w.vacuous H) live
      have e := w.levelBill pos (hd.triangle p (by omega))
        (recu false) (recu true)
        (z false _ (.inl rfl))
        (z true _ (.inl rfl))
        (z false _ (.inr rfl))
        (z true _ (.inr rfl))
      simp only [Bool.not_true,Bool.not_false] at e
      simp only [Mesh.volume,LocalProduct.cost,ite_eq_right h,localFee,Mesh.sizes] at *
      refine e.bound ?_ ?_
      all_goals
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm scan 3,Nat.mul_left_comm child 3]
        omega
variable (xs : List I) (copies : Nat)
  (width : ∀ u, w.width u ≤ copies*(xs.filter u).length)

include width in
theorem Mesh.positiveRoot {R d k V : Nat} (cap : copies*xs.length≤V)
    (sound : a0.Sound k) (plans : w.PositivePlans a0 R scan child k)
    (grades : a0.Grades xs R k) (room : 16^3*R^2*2^k ≤ d^3)
    (hr : 0<R) (base : 484*2^k ≤ R*d^2) :
    let z := w.volume a0 [] d k
    48*z ≤ V ∧ Fits s (w.grid (fun _ => true)) (a0.run [] d k)
      (scan*z+32*V) (child*z) := by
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
  have e := w.positiveTail a0 sound plans hr [] d k (Nat.zero_add _) room base
  have y := w.through (T:=fun _ => true) (L:=P) (R:=P) (fun _ _ => rfl) (fun _ h => h) e
  refine ⟨small,?_⟩
  change Fits s _ (C*(a0.run [] d k)*C)
    (22*w.width P+(scan+4+24)*z+2*(w.width (fun _ => true)+w.width P)) (child*z) at y
  rw [fix,Nat.add_mul,Nat.add_mul (scan)] at y
  unfold z at y small
  exact y.bound (by have t := bound P; have u := bound (fun _ => true); omega) (Nat.le_refl _)

#print axioms Mesh.positiveTail
#print axioms Mesh.positiveRoot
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
variable (J : Nat) (rate : Nat → Nat) (Q : Nat)
local notation "R" => Meter.window Q (Series.density n)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Grid0" => v.physicalMesh q h p origin g0 s.c J rate hp zero hel
local notation "Xs" => v.poolChart q h
local notation "Bank0" => f.external q low h n


include fit cut d space size ok hp zero hc lg wide hel room useRow z lo en high big len bd inv in
theorem longProductPositive (top : 2^h ≤ Q) (far : 22≤(R)) (there : 4*ell^2 ≤ (R))
    (smaller : (Grid0).PositivePlans (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate)) := by
  let mesh := (Grid0)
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
  have e := mesh.positiveRoot (Bank0) (Xs) copies width cap (f.sound q low h n) smaller
    (f.poolGrades q low h n cut d en) (Series.fit pos wide lower) pos lower
  obtain ⟨small,root⟩ := e
  obtain ⟨ext,other,fees,calls⟩ := Ribbon.Fits.castView eq view root
  obtain ⟨prog,ok0,bill⟩ := v.pricedLayer q fit low h n cut d p space size f ok room useRow z s hc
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
#print axioms longProductPositive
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


theorem planProduct (widthEq : v.b = Rate.lg u) (hg : 0 < h)
    (level : h ≤ Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (smaller : (Q0) ≤ (2^h)^4 →
      (Grid0).PositivePlans (Bank0) (Series.density n) (192*(R)*(X0)) (192*(R)*(Y0)) h) :
    ∃ prog : Port.Box K (2*g0) (FullSize) g0,
      Ribbon.embeds s.c (LV) prog (pageProduct (f.list q low h n)) ∧
      priced prog J rate (192*(R)*((LocalFee)+16*(Ref))) (192*(R)*((Calls) J rate)) := by
  have b1 : ell ≤ 2*Shared.count (Forest.plans v.m v.b low v.large hp)[n] := by
    rw [←actual]
    exact bd
  obtain ⟨_,top,cap,there,far,branch⟩ := Meter.branchAt low v.large lo widthEq hp n index ell b1 h level
  rcases branch with ⟨small,_⟩|⟨long,lg0,wide0⟩
  · have res := v.uncutProduct q fit low h n cut d p space size f ok room useRow z s
      hc hg hel origin hp zero inv J rate lo high big len bd (Q0) cap (Nat.le_of_lt small)
    have er : (Zero0) = usedRadius h n 0 := congrArg (usedRadius h n) (Nat.zero_sub (ell-1))
    rw [←er] at res
    obtain ⟨prog,good,fees,calls⟩ := res
    have w0 : (R) ≤ 192*(R) := Nat.le_mul_of_pos_left _ (by decide)
    exact ⟨prog,good,Nat.le_trans fees (Nat.mul_le_mul w0
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 9≤16 by decide)) _)),
      Nat.le_trans calls (Nat.mul_le_mul_right _ w0)⟩
  · exact v.longProductPositive q fit low h n cut d p space size f ok room useRow z s hc
      lg0 wide0 hel origin hp zero inv lo en high big len bd J rate (Q0) top far there (smaller long)
#print axioms planProduct
end EntryClock.Instance
end
