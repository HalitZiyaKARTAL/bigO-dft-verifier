prelude
import Submission.HalitZiyaKARTAL_24_OccupiedProductsAndActiveHeights
import Submission.HalitZiyaKARTAL_26_GeometryAndRankTransfers




section
namespace EntryClock.Shared
open Graph.Signed PhaseClock

def recode (b c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => recode b c n (i/b)*c + (i%b)%c

def defects (b c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => defects b c n (i/b) + ((i%b+1)-c)

theorem recodeLt {b c : Nat} (hc : 0<c) (n i : Nat) : recode b c n i < c^n := by
  induction n generalizing i with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    rw [recode,Nat.pow_succ]
    exact Port.below (ih _) (Nat.mod_lt _ hc)

theorem digits {X : Type} (x : X) (p q : Codec X)
    (digit : ∀ i, (q.rank (p.read (i%p.size))).val=(i%p.size)%q.size)
    (n i : Nat) :
    ((Codec.bank q x n).rank ((Codec.bank p x n).read i)).val = recode p.size q.size n i := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    change ((Codec.bank q x n).rank ((Codec.bank p x n).read (i/p.size))).val*q.size +
      (q.rank (p.read (i%p.size))).val = _
    rw [ih,digit,recode]

theorem blanks {X : Type} (x : X) (p : Codec X) (n i : Nat) (j : Nat) (h : n≤j) :
    (Codec.bank p x n).read i j = x := by
  induction n generalizing i j with
  | zero=>rfl
  | succ n ih=>
    cases j with
    | zero=>omega
    | succ j=>exact ih _ _ (by omega)

theorem validDigits {X : Type} (x : X) (p : Codec X) (c : Nat) (test : X→Prop)
    (digit : ∀ i, test (p.read (i%p.size)) ↔ i%p.size<c)
    (n i : Nat) :
    (∀ j, j<n → test ((Codec.bank p x n).read i j)) ↔ defects p.size c n i=0 := by
  induction n generalizing i with
  | zero=>simp [defects]
  | succ n ih=>
    rw [defects,Nat.add_eq_zero_iff,←ih,Nat.sub_eq_zero_iff_le,←Nat.succ_eq_add_one]
    change _ ↔ _ ∧ i%p.size < c
    rw [←digit]
    constructor
    · intro a
      exact ⟨fun j h=>a (j+1) (by omega),a 0 (by omega)⟩
    · rintro ⟨a,b⟩ j h
      cases j with
      | zero=>exact b
      | succ j=>exact a j (by omega)

variable (q : Plan)
local notation "x" => Fin.mk 0 (hasRank q)
local notation "s" => shortDigits q
local notation "r" => rankDigits q

theorem refill (p : Codec (Fin (R q))) (i : Nat) :
    fillRank q (fun j=>(Codec.bank p (x) q.B).read i j.val) = (Codec.bank p (x) q.B).read i := by
  funext j
  unfold fillRank
  split
  · rfl
  · next h=>exact (blanks _ _ _ _ _ (Nat.le_of_not_lt h)).symm

theorem inward (i : Nat) :
    ((shortChart q).rank ((rankChart q).read i)).val = recode (R q) (Y q) q.B i := by
  change ((Codec.bank (s) (x) q.B).rank (fillRank q (fun j=>(Codec.bank (r) (x) q.B).read i j.val))).val = _
  rw [refill]
  exact digits (x) (r) (s) (fun a=>by
    change (a%R q%R q)%Y q = a%R q%Y q
    rw [Nat.mod_mod]) _ _

theorem outward (i : Nat) :
    ((rankChart q).rank ((shortChart q).read i)).val = recode (Y q) (R q) q.B i := by
  change ((Codec.bank (r) (x) q.B).rank (fillRank q (fun j=>(Codec.bank (s) (x) q.B).read i j.val))).val = _
  rw [refill]
  exact digits (x) (s) (r) (fun a=>by
    change a%Y q%Y q = (a%Y q)%R q
    rw [Nat.mod_mod,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (positiveOrd q)) (Nat.le_add_right ..))]) _ _

theorem deck (i : Nat) :
    plainDeck q (fromRank q ((rankChart q).read i)) = true ↔ defects (R q) (Y q) q.B i = 0 := by
  erw [shortPlain,←validDigits (x) (r) (Y q) (fun y=>y.val<Y q)
    (fun a=>by change a%R q%R q < Y q ↔ a%R q < Y q;rw [Nat.mod_mod])]
  exact ⟨fun t j h=>t ⟨j,h⟩,fun t j=>t j.val j.isLt⟩

#print axioms inward
#print axioms outward
#print axioms deck
end EntryClock.Shared
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared Active
variable {U a b c n : ι→Nat}

theorem power (limit : Small B U)
    (Y : PolyCan mode B U s w x b) (pb : ∀ i, 0<b i)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (sd : Small B (fun i=>b i ^ n i)) :
    PolyCan mode B U s w x (fun i=>b i ^ n i) := by
  refine PolyCan.loop (t:=w) (v:=fun i j=>b i ^ j) N (Can.wc 1) ?_ (sn.trans limit) sn
  let h (d:During n) := (x d.i,d.j,b d.i^d.j)
  have y : PolyCan mode (fun d:During n=>B d.i) (fun d=>U d.i) (p s (p w w)) w h
      (fun d=>b d.i) := Can.pipe Can.first (Y.reindex During.i)
  have ss : Small (fun d:During n=>B d.i) (fun d=>b d.i^d.j) :=
    (sd.reindex During.i).mono fun d=>Nat.pow_le_pow_right (pb d.i) (Nat.le_of_lt d.hj)
  have sg : Small (fun d:During n=>B d.i) (fun d=>b d.i) :=
    (sd.reindex During.i).mono fun d=>Nat.le_self_pow (by have := d.hj;omega) _
  exact (Can.second.snd.wmul y (ss.mul sg)).congr fun d=>(Nat.pow_succ _ _).symm

omit F in
theorem defectSize (b c n a : Nat) : defects b c n a ≤ n*(a+1) := by
  induction n generalizing a with
  | zero=>simp [defects]
  | succ n ih=>
    rw [defects,Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.div_le_self ..))))
      (Nat.le_trans (Nat.sub_le ..) (Nat.succ_le_succ (Nat.mod_le ..)))

omit F in
theorem quotient {a b n j : Nat} (lt : j<n) :
    a/b^(n-(j+1))/b = a/b^(n-j) := by
  rw [Nat.div_div_eq_div_mul,←Nat.pow_succ,show (n-(j+1)).succ=n-j by omega]

#print axioms power
#print axioms defectSize
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared Active
variable {U a b c n : ι→Nat}

def workDigit (b c n a j : Nat) : Nat × Nat :=
  let i := a/b^(n-j)
  (recode b c j i,defects b c j i)

theorem both (limit : Small B U)
    (A : PolyCan mode B U s w x a) (sa : Small B a)
    (Y : PolyCan mode B U s w x b) (pb : ∀ i, 0<b i)
    (C : PolyCan mode B U s w x c) (pc : ∀ i, 0<c i) (sc : Small B c)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (sd : Small B (fun i=>b i ^ n i)) (se : Small B (fun i=>c i ^ n i)) :
    PolyCan mode B U s (p w w) x (fun i=>(recode (b i) (c i) (n i) (a i),
      defects (b i) (c i) (n i) (a i))) := by
  suffices h : PolyCan mode B U s (p w w) x (fun i=>workDigit (b i) (c i) (n i) (a i) (n i)) from
    h.congr fun i=>by simp only [workDigit,Nat.sub_self,Nat.pow_zero,Nat.div_one]
  refine PolyCan.loop (t:=p w w) (v:=fun i j=>workDigit (b i) (c i) (n i) (a i) j) N
    ((Can.wc 0).pair (Can.wc 0)) ?_ (sn.trans limit) sn
  let u (d:During n) := (x d.i,d.j,workDigit (b d.i) (c d.i) (n d.i) (a d.i) d.j)
  let bnd (d:During n) := B d.i
  let span (d:During n) := U d.i
  have atStep {f:ι→Nat} (P : PolyCan mode B U s w x f) :
      PolyCan mode bnd span (p s (p w (p w w))) w u (fun d=>f d.i) :=
    Can.pipe Can.first (P.reindex During.i)
  have k : PolyCan mode bnd span (p s (p w (p w w))) w u During.j := Can.second.fst
  have depth := (atStep N).wsub (k.wadd (Can.wc 1)
    (((sn.trans limit).during).add (.const _ 1))) (((sn.trans limit).reindex During.i).sub)
  have step := power (limit.reindex During.i) (atStep Y) (fun d=>pb d.i) depth
    ((sn.reindex During.i).sub)
    ((sd.reindex During.i).mono fun d=>Nat.pow_le_pow_right (pb d.i) (Nat.sub_le ..))
  have rem := ((atStep A).wdiv step (sa.reindex During.i).div).wmod (atStep Y)
    (sa.reindex During.i).div.mod
  have t := atStep C
  have newDigit := rem.wmod t (sa.reindex During.i).div.mod.mod
  have sp : Small bnd (fun d=>(u d).2.2.1) :=
    (se.reindex During.i).mono fun d=>Nat.le_trans (Nat.le_of_lt (recodeLt (pc d.i) _ _))
      (Nat.pow_le_pow_right (pc d.i) (Nat.le_of_lt d.hj))
  have sq : Small bnd (fun d=>(u d).2.2.2) :=
    ((sn.trans limit).during.mul ((sa.reindex During.i).div.add (.const _ 1))).mono
      fun _=>defectSize _ _ _ _
  have old : PolyCan mode bnd span (p s (p w (p w w))) (p w w) u (fun d=>(u d).2.2) := Can.second.snd
  have acc := (old.fst.wmul t (sp.mul (sc.reindex During.i))).wadd newDigit
    ((sp.mul (sc.reindex During.i)).add (sa.reindex During.i).div.mod.mod)
  have plus := rem.wadd (Can.wc 1) ((sa.reindex During.i).div.mod.add (.const _ 1))
  have bad := plus.wsub t ((sa.reindex During.i).div.mod.add (.const _ 1)).sub
  have total := old.snd.wadd bad (sq.add ((sa.reindex During.i).div.mod.add (.const _ 1)).sub)
  refine (acc.pair total).congr ?_
  intro d
  simp only [u,workDigit,recode,defects,quotient d.hj]

#print axioms both
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {b : Bench mode ι} {U n m : ι→Nat} {q : ι→Plan}

structure Data (b : Bench mode ι) (U : ι→Nat) (q : ι→Plan) (m n : ι→Nat) : Prop where
  limit : Small b.size U
  y : b.WordIn U (fun i=>Y (q i))
  r : b.WordIn U (fun i=>R (q i))
  count : b.WordIn U (fun i=>(q i).B)
  span : b.WordIn U m
  labels : b.WordIn U n
  cnt : Small U (fun i=>(q i).B)
  sm : Small U m
  sn : Small U n
  width : Small U (fun i=>R (q i)^(q i).B)

namespace Data
variable (d : Data b U q m n)
include d

theorem scan (p : ι→Nat) :
    Data (b.scan p) (fun i=>U i.i) (fun i=>q i.i) (fun i=>m i.i) (fun i=>n i.i) :=
  ⟨d.limit.reindex During.i,d.y.transfer (.scan _ _),d.r.transfer (.scan _ _),
    d.count.transfer (.scan _ _),d.span.transfer (.scan _ _),d.labels.transfer (.scan _ _),
    d.cnt.reindex During.i,d.sm.reindex During.i,d.sn.reindex During.i,d.width.reindex During.i⟩

theorem smallY : Small U (fun i=>Y (q i)^(q i).B) :=
  d.width.mono fun _=>Nat.pow_le_pow_left (Nat.le_add_right ..) _

theorem plain : b.WordIn U (fun i=>(shortChart (q i)).size) := by
  have h := d.smallY.trans d.limit
  exact WordIn.congr ⟨power d.limit d.y.dry (fun _=>positiveOrd _) d.count.dry d.cnt h,h⟩
    (fun i=>(shortSize (q i)).symm)

theorem full : b.WordIn U (fun i=>(rankChart (q i)).size) := by
  have h := d.width.trans d.limit
  exact WordIn.congr ⟨power d.limit d.r.dry (fun _=>hasRank _) d.count.dry d.cnt h,h⟩
    (fun i=>(rankVolume (q i)).symm)

theorem smallFull : Small U (fun i=>(rankChart (q i)).size*m i) :=
  (d.width.mul d.sm).mono fun i=>by rw [rankVolume];exact Nat.le_refl _

theorem smallPlain : Small U (fun i=>n i*((shortChart (q i)).size*m i)) :=
  (d.sn.mul (d.smallY.mul d.sm)).mono fun i=>by rw [shortSize];exact Nat.le_refl _

theorem moveIn {a : ι→Nat} (A : b.WordIn U a) :
    b.WordIn U (fun i=>recode (R (q i)) (Y (q i)) (q i).B (a i)) ∧
    b.PolyMoves U w (fun i=>defects (R (q i)) (Y (q i)) (q i).B (a i)) := by
  have h := both d.limit A.dry A.small d.r.dry (fun _=>hasRank _) d.y.dry
    (fun _=>positiveOrd _) d.y.small d.count.dry d.cnt (d.width.trans d.limit) (d.smallY.trans d.limit)
  exact ⟨⟨h.fst,(d.smallY.trans d.limit).mono fun _=>Nat.le_of_lt (recodeLt (positiveOrd _) _ _)⟩,h.snd⟩

theorem moveOut {a : ι→Nat} (A : b.WordIn U a) :
    b.WordIn U (fun i=>recode (Y (q i)) (R (q i)) (q i).B (a i)) := by
  have h := both d.limit A.dry A.small d.y.dry (fun _=>positiveOrd _) d.r.dry
    (fun _=>hasRank _) d.r.small d.count.dry d.cnt (d.smallY.trans d.limit) (d.width.trans d.limit)
  exact ⟨h.fst,(d.width.trans d.limit).mono fun _=>Nat.le_of_lt (recodeLt (hasRank _) _ _)⟩

#print axioms moveIn
#print axioms moveOut
end Data
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {b : Bench mode ι} {U n m : ι→Nat} {q : ι→Plan}

namespace Data
variable (d : Data b U q m n)
include d

theorem inlet (J : ∀ i, Fin (n i)) (j : b.WordIn U (fun i=>(J i).val))
    (hm : ∀ i, 0<m i) :
    b.PolyMoves U rowTy (fun i=>opcode (enter (q i) (m i) (J i) (hm i))) := by
  let r i := enter (K:=F.K) (q i) (m i) (J i) (hm i)
  let size i := (rankChart (q i)).size*m i
  have z := d.scan size
  have S := d.full.mul d.span
  have X := Bench.scanIndex S
  have h := z.moveIn (X.div z.span)
  have start := (j.transfer (.scan _ size)).mul (z.plain.mul z.span)
  have adr := (start.add (h.1.mul z.span)).add (X.residue z.span)
  have coeff : (b.scan size).PolyMoves (fun i=>U i.i) sc
      (fun i=>if plainDeck (q i.i) (fromRank (q i.i) ((rankChart (q i.i)).read (i.j/m i.i))) then 1 else 0) := by
    refine (PolyCan.branch h.2 Can.one Can.zero).congr ?_
    intro i
    simp only [deck]
  have cells : (b.scan size).PolyMoves (fun i=>U i.i) edgesTy
      (fun i=>edges ((r i.i).edges i.j)) := by
    refine (Active.singleton (t:=edgeTy) edge (fun i:During size=>⟨0,
      (J i.i).val*((shortChart (q i.i)).size*m i.i)+
        recode (R (q i.i)) (Y (q i.i)) (q i.i).B (i.j/m i.i)*m i.i+i.j%m i.i,
      if plainDeck (q i.i) (fromRank (q i.i) ((rankChart (q i.i)).read (i.j/m i.i))) then 1 else 0,0⟩)
        (((Can.wc 0).pair adr.dry).pair ((Can.wc 0).pair coeff))).congr ?_
    intro i
    simp only [r,enter,numbered,inward]
    rfl
  have mesh : b.PolyMoves U edgeNet (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i k=>edges ((r i).edges k))
      S.dry cells S.small d.smallFull
  exact ((Can.wc 0).pair (Can.wc 1)).pair ((S.div (.wc 1)).dry.pair mesh)

theorem initial (hm : ∀ i, 0<m i) (hn : ∀ i, 0<n i) :
    b.PolyMoves U (.a rowTy) (fun i=>sequence (entries (q i) (n i) (hm i) (hn i))) := by
  let rs i := entries (K:=F.K) (q i) (n i) (hm i) (hn i)
  have h := (d.scan n).inlet (fun a=>⟨a.j%n a.i,Nat.mod_lt _ (hn a.i)⟩)
    ((Bench.scanIndex d.labels).residue (d.scan n).labels) (fun a=>hm a.i)
  refine Active.listing (t:=rowTy) opcode rs d.limit d.labels.dry d.sn
    (fun i=>by simp [rs,entries]) (h.congr ?_)
  intro a
  simp only [rs,entries,List.getElem_map,List.getElem_range]

#print axioms inlet
#print axioms initial
end Data
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {b : Bench mode ι} {U n m : ι→Nat} {q : ι→Plan}

namespace Data
variable (d : Data b U q m n)
include d

theorem outlet (hm : ∀ i, 0<m i) (hn : ∀ i, 0<n i)
    (ptr : ι→Nat→Nat) (P : b.PolyMoves U (.a w) (fun i=>Tape.tab (n i) (ptr i))) :
    b.PolyMoves U rowTy (fun i=>opcode (EntryClock.Instance.Ribbon.output (q i) (m i)
      (n i) (ptr i) (hm i) (hn i))) := by
  let r i := EntryClock.Instance.Ribbon.output (K:=F.K) (q i) (m i) (n i) (ptr i) (hm i) (hn i)
  let size i := n i*((shortChart (q i)).size*m i)
  have z := d.scan size
  have S := d.labels.mul (d.plain.mul d.span)
  have X := Bench.scanIndex S
  have pitch := z.plain.mul z.span
  have h := z.moveOut ((X.residue pitch).div z.span)
  have adr := (h.mul z.span).add (X.residue z.span)
  have src : (b.scan size).PolyMoves (fun i=>U i.i) w
      (fun i=>ptr i.i (i.j/((shortChart (q i.i)).size*m i.i))) := by
    refine (Can.look (P.transfer (.scan _ size)) (X.div pitch).dry).congr ?_
    intro i
    have lt : i.j/((shortChart (q i.i)).size*m i.i) < n i.i :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos (shortChart _).pos (hm i.i))).mpr i.hj
    rw [Tape.look_tab,ite_eq_left lt]
  have cells : (b.scan size).PolyMoves (fun i=>U i.i) edgesTy
      (fun i=>edges ((r i.i).edges i.j)) := by
    refine (Active.singleton (t:=edgeTy) edge (fun i:During size=>
      ⟨ptr i.i (i.j/((shortChart (q i.i)).size*m i.i)),
      recode (Y (q i.i)) (R (q i.i)) (q i.i).B
        (i.j%((shortChart (q i.i)).size*m i.i)/m i.i)*m i.i+i.j%m i.i,1,0⟩)
        ((src.pair adr.dry).pair ((Can.wc 0).pair Can.one))).congr ?_
    intro i
    simp only [r,EntryClock.Instance.Ribbon.output,outward]
    rfl
  have mesh : b.PolyMoves U edgeNet (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i k=>edges ((r i).edges k))
      S.dry cells S.small d.smallPlain
  exact ((Can.wc 0).pair (Can.wc 1)).pair ((S.div (.wc 1)).dry.pair mesh)

#print axioms outlet
end Data
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {b : Bench mode ι} {U n m : ι→Nat} {q : ι→Plan}

namespace Data
variable (d : Data b U q m n)
include d

theorem wrap (hm : ∀ i, 0<m i) (hn : ∀ i, 0<n i)
    (W : ι→Run F.K)
    (P : b.PolyMoves U (.a w) (fun i=>Tape.tab (n i) ((W i) (starts 0) (n i)).ptr))
    (Q : b.PolyMoves U (.a rowTy) (fun i=>sequence ((W i) (starts 0) (n i)).rows))
    (sz : Small U (fun i=>(shell (q i) (hm i) (hn i) (W i)).length)) :
    b.PolyMoves U (.a rowTy) (fun i=>sequence (shell (q i) (hm i) (hn i) (W i))) := by
  let rows i := entries (K:=F.K) (q i) (n i) (hm i) (hn i)
  let work i := (W i) (starts 0) (n i)
  let out i := EntryClock.Instance.Ribbon.output (K:=F.K) (q i) (m i) (n i)
    (work i).ptr (hm i) (hn i)
  have first := d.initial hm hn
  have last := Active.singleton (t:=rowTy) opcode out (d.outlet hm hn (fun i=>(work i).ptr) P)
  have firstSize : Small U (fun i=>(rows i).length) := by
    simpa only [rows,entries,List.length_map,List.length_range] using d.sn
  have midSize : Small U (fun i=>(work i).rows.length) := sz.mono fun i=>by
    simp only [shell,entries,List.length_append,List.length_map,List.length_range,work]
    omega
  have tail := Active.append (t:=rowTy) opcode (ys:=fun i=>(work i).rows)
    (zs:=fun i=>[out i]) d.limit Q last midSize (.const _ 1)
  have both := Active.append (t:=rowTy) opcode (ys:=rows)
    (zs:=fun i=>(work i).rows++[out i]) d.limit first tail firstSize
    (by simpa only [List.length_append,List.length_cons,List.length_nil] using midSize.add (.const _ 1))
  refine both.congr ?_
  intro i
  simp only [shell,entries,List.length_map,List.length_range,work,out,rows,sequence]

#print axioms wrap
end Data
end Shell
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {b : Bench mode ι} {U n m : ι→Nat} {q : ι→Plan}

theorem Data.reindex {κ : Type} (d : Data b U q m n) (f : κ→ι) :
    Data (b.along f) (fun i=>U (f i)) (fun i=>q (f i)) (fun i=>m (f i)) (fun i=>n (f i)) :=
  ⟨d.limit.reindex f,d.y.transfer (.along _ f),d.r.transfer (.along _ f),
    d.count.transfer (.along _ f),d.span.transfer (.along _ f),d.labels.transfer (.along _ f),
    d.cnt.reindex f,d.sm.reindex f,d.sn.reindex f,d.width.reindex f⟩

theorem ordinaryCode {k p g : ι→Nat}
    (a : ∀ i, Port.Box F.K (k i) (p i) (g i))
    (d : Data b U q m n) (hn : ∀ i, 0<n i)
    (W : ι→Run F.K)
    (eq : ∀ i,(a i).rows=if h:0<m i then shell (q i) h (hn i) (W i) else [])
    (fee : Small U (fun i=>(a i).fee))
    (P : (b.onlyWhere (fun i=>m i≠0)).PolyMoves (fun i=>U i.val) (.a w)
      (fun i=>Tape.tab (n i.val) ((W i.val) (starts 0) (n i.val)).ptr))
    (Q : (b.onlyWhere (fun i=>m i≠0)).PolyMoves (fun i=>U i.val) (.a rowTy)
      (fun i=>sequence ((W i.val) (starts 0) (n i.val)).rows)) :
    Active.Code mode b.size U b.tray b.env a := by
  refine PolyCan.testz d.span.dry ?_ ?_
  · refine (Shift.empty (d.limit.reindex (Subtype.val (p:=fun i=>m i=0)))).congr ?_
    intro i
    rw [eq,dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq i.property))]
  let f := Subtype.val (p:=fun i=>m i≠0)
  have h (i) : 0<m (f i) := Nat.pos_of_ne_zero i.property
  have hl : Small (fun i=>U (f i)) (fun i=>(shell (q (f i)) (h i) (hn (f i)) (W (f i))).length) := by
    refine (fee.reindex f).mono ?_
    intro i
    have len := Rows.Raw.listSize (a (f i)).rows
    rw [eq,dite_eq_left (h i)] at len
    unfold Port.Box.fee
    rw [eq,dite_eq_left (h i)]
    exact len
  refine ((d.reindex f).wrap h (fun i=>hn (f i)) (fun i=>W (f i)) P Q hl).congr ?_
  intro i
  rw [eq,dite_eq_left (h i)]

#print axioms ordinaryCode
end Shell
end
end HalitZiyaKARTALNative71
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

theorem ordinaryShape :
    (Ord).rows = if live:0<(M0) then Ribbon.shell q live hel (Pair) else [] := by
  unfold ordinaryBox
  split <;> rfl

#print axioms ordinaryShape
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


variable (clock : Nat)
local notation "Rad" => usedRadius (H) n (clock-(labels q-1))
local notation "Slice" => Codec.size (All)*Route.size (AL) (v.retained low (H) n (Rad))
local notation "Pitch" => labels q*(Codec.size (shortChart q)*(Slice))
def ordinaryAt : Port.Box K (2*(G)) (Pitch) (G) := by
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
    (cubeConstants v inv) clock rfl reached.2.1 reached.2.2
    (show 0<labels q from Nat.two_pow_pos _) cap.2.2.2

def duetAt : Ribbon.Run K := by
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

  exact v.duet q (v.barrier low n) enough.1 cap.1 cap.2.1 (H) n enough.2
    (rowUse v.large lo eq (Nat.le_refl (H)) rfl rfl pos (Static.chart (2^(H)) (pool q)))
    (Twin.Source.plain (Static.chart (2^(H)) (pool q)) (W))
    (cubeConstants v inv) low (clock-(labels q-1)) (labels q)

theorem clockRows :
    (ordinaryAt v q low n u hp lo eq index actual inv clock).rows =
      if t:0<(Slice) then Ribbon.shell q t (show 0<labels q from Nat.two_pow_pos _)
        (duetAt v q low n u hp lo eq index actual inv clock) else [] := by
  unfold ordinaryAt duetAt
  apply ordinaryShape

theorem startClock :
    ordinaryAt v q low n u hp lo eq index actual inv 0 =
    heightOrdinary v q low n u hp lo eq index actual inv := by rfl

#print axioms ordinaryAt
#print axioms duetAt
#print axioms clockRows
#print axioms startClock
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
open KeySpace
local notation "AL" => Codec.all (2^(H)) (pool (Q)) (2^(H)) (Raw.width (Instance.bits (V)))
local notation "All" => Codec.bank (Twin.digits (W) 17) (fun _ => Twin.blank (W)) (Shared.ticks (Q))

def widthAt (clock : Nat) :=
  (All).size * Route.size (AL)
    ((V).retained low (H) i.val (usedRadius (H) i.val (clock-(labels (Q)-1))))

def bandAt (clock : Nat) :=
  ordinaryAt (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv clock

def coreAt (clock : Nat) :=
  duetAt (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv clock

theorem bandRows (clock : Nat) :
    (bandAt inv u large low i clock).rows =
    if pos:0<widthAt inv u large low i clock then
      Ribbon.shell (Q) pos (show 0<labels (Q) from Nat.two_pow_pos _) (coreAt inv u large low i clock)
      else [] := clockRows (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv clock

theorem widthZero :
    2^(Bits)/labels (Q)/(shortChart (Q)).size = widthAt inv u large low i 0 := by
  have h : labels (Q)*((shortChart (Q)).size*widthAt inv u large low i 0) = 2^(Bits) :=
    areaExact (V) (Q) low i.val (H) (W)
  rw [←h,Nat.mul_div_cancel_left _ (show 0<labels (Q) from Nat.two_pow_pos _),
    Nat.mul_div_cancel_left _ (shortChart (Q)).pos]

theorem zeroRows :
    (ordinary inv u large low i).rows=(bandAt inv u large low i 0).rows := by
  have eq {k m l g : Nat} (h : m=l) (a : Port.Box K k m g) :
      (Ribbon.changeBox h a).rows=a.rows := by subst l;rfl
  unfold ordinary
  erw [eq]
  rfl

#print axioms widthAt
#print axioms bandRows
#print axioms widthZero
#print axioms zeroRows
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph Port PaperCompact
variable {K : Type} [CommRing K] {k m g n : Nat}
theorem expense {inv : Division K} {pos : 0<m} {a : Port.Box K k m g}
    {p : Pieces K k m g} (ok : Motion inv n pos a p) (large : 2≤n) :
    a.fee ≤ p.box.fee := by
  have price : p.before.fee = 2*(n-1)*((n+1)*a.fee+(3*n+13)*m) := by
    unfold Port.Box.fee
    rw [ok.1]
    exact (triangleBudget inv pos a (fun t=>t/(m/n)) n 0 id false).1
  have t : p.before.fee ≤ p.box.fee := by
    simp only [Pieces.box,whole,(togetherBill pos _ _ 1 id).1,Port.Box.serial_fee]
    omega
  refine Nat.le_trans ?_ t
  rw [price]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_left _ (by omega)))

theorem ample (q : PhaseClock.Plan) : 2 ≤ Copies.labels q := by
  refine Nat.le_trans ?_ (Copies.labelBounds q).1
  have u := q.pos
  have v := q.size
  change 2 ≤ 256*q.D+q.B
  omega
#print axioms expense
#print axioms ample
end EntryClock.Instance.Ribbon
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
namespace Planner
variable [F : Venue] [Char0] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4660
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "Inv" => division (F:=F)
local notation "u" => level
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)
local notation "Input" => Planner.liveInput (F:=F) j low idx
local notation "Q" => Planner.current j low idx
open EntryClock.Shared
local notation "Rk" => fun i=>innerBits (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Live" => liveBench (F:=F) j low idx mode

theorem shortRankSmall : Small (U) (fun i=>Y ((Q) i)^((Q) i).B) := by
  refine (currentSize (F:=F) (mode:=false) j low idx).small.mono ?_
  intro i
  change (2^(256*((Q) i).b))^((Q) i).B ≤ 2^((Rk) i)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem fullRankSmall : Small (U) (fun i=>R ((Q) i)^((Q) i).B) := by
  refine ((shortRankSmall (F:=F) j low idx).pow 2).mono ?_
  intro i
  let q := (Q) i
  change (2^(256*q.b)+2^(244*q.b))^q.B ≤ ((2^(256*q.b))^q.B)^2
  rw [←Nat.pow_mul,Nat.mul_comm q.B,Nat.pow_mul (2^(256*q.b)) 2 q.B]
  apply Nat.pow_le_pow_left
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show 244*q.b≤256*q.b by omega)
  have v := q.pos
  have eq := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤256*q.b by omega)
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.add_le_add_left h _)
    (by rw [←Nat.two_mul];exact Nat.mul_le_mul_right _ eq)

theorem shellData {z : ι→Nat} (Z : (Live).PolyWord z) :
    Shell.Data (Live) (U) (Q) z (fun i=>labels ((Q) i)) := by
  have cnt := currentCount (mode:=mode) (F:=F) j low idx
  have lab := currentLabel (mode:=mode) (F:=F) j low idx
  have d := currentBlocks (mode:=mode) (F:=F) j low idx
  have n := currentB (mode:=mode) (F:=F) j low idx
  have p : Small (U) (fun i=>Y ((Q) i)) :=
    (shortRankSmall (F:=F) j low idx).mono fun i=>Nat.le_self_pow (Nat.succ_ne_zero _) _
  have s1 := ((WordIn.wc 256).mul n).pow2 p
  have s2 := ((WordIn.wc 244).mul n).pow2 (p.mono fun _=>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (show 244≤256 by decide)))
  have len := lab.pow2 (((Small.const _ 2).mul cnt.small).mono fun _=>(labelBounds _).2)
  exact ⟨Small.self _,s1,s1.add s2,d,Z,len,d.small,Z.small,len.small,fullRankSmall (F:=F) j low idx⟩

#print axioms shortRankSmall
#print axioms fullRankSmall
#print axioms shellData
end
end Planner
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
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

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))


theorem routing : Score.Router (Live) (V) low (H) (fun i=>(idx i).val) (Q) (WW)
    (fun i=>labels ((Q) i)) := by
  have D0 := shellData (mode:=mode) (F:=F) j low idx (WordIn.wc 0)
  exact ⟨inputs j low idx, rawCap j low idx, outerScale j low idx, D0.labels,fun _=>Nat.two_pow_pos _⟩
#print axioms routing
end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
namespace Active
variable [F : Venue] [Char0] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4660
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "Inv" => division (F:=F)
local notation "u" => level
local notation "Box" => fun i => innerBox (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "D" => fun i => innerPieces (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)
local notation "Input" => Planner.liveInput (F:=F) j low idx
local notation "Ready" => Code mode (N0) (U) Planner.liveTy (Input)

theorem pieceFee : Small (U) (fun i=>(((D) i).box.fee)) := by
  refine (Copy.feeSmall j low idx).mono ?_
  intro i
  exact Nat.le_of_eq (congrArg (Port.bill (Port.scans 1))
    (innerAssembly (Inv) (u (j i)) (large (j i)) (low i) (idx i)).symm)

theorem complete :
  let d := (D)
  ∀
    (_before : (Ready) (fun i=>(d i).before))
    (_after : (Ready) (fun i=>(d i).after))
    (_center : (Ready) (fun i=>(d i).low))
    (_high : (Ready) (fun i=>(d i).high))
    (_sink : (Ready) (fun i=>(d i).sink))
    (_rise : (Ready) (fun i=>(d i).rise))
    (_outer : (Ready) (fun i=>(d i).outer)),
    (Ready) (Box) := by
  intro d before after center high sink rise outer
  have z : (Ready) (fun i=>(d i).box) :=
    assemble (F:=F) (mode:=mode) d (smallActive.reindex j) (fun _=>Nat.two_pow_pos _)
      (Planner.innerSize (F:=F) (mode:=mode) j low idx) before after center high sink rise outer
      (pieceFee (F:=F) j low idx)
  exact z.congr (fun i=>congrArg sequence
    (innerAssembly (Inv) (u (j i)) (large (j i)) (low i) (idx i)).symm)

#print axioms pieceFee
#print axioms complete

end
end Active
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shift
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem marchCode [Char0] {r : ι→Nat} (limit : Small B U)
    (R : PolyCan mode B U s w x r) (sr : Small U r)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (left : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee))
    (right : Code mode B U s x C) (sc : Small U (fun i=>(C i).fee)) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence
      (march division (pos i) (A i) (C i) (r i) 0 0 (r i)).rows) := by
  let z i n := march division (pos i) (A i) (C i) (r i) 0 0 n
  suffices PolyCan mode B U s stateTy x (fun i=>state (z i (r i))) from this.fst
  refine PolyCan.loop (t:=stateTy) (v:=fun i y=>state (z i y)) R ?_ ?_ (sr.trans limit) sr
  · exact (empty limit).pair ((Can.wc 0).pair ((Can.wc 0).pair (Can.wc 0)))
  let localIn (d:During r) := (x d.i,d.j,state (z d.i d.j))
  have liftState {T : Ty} {y : ι→T.Cell} (Y : PolyCan mode B U s T x y) :
      PolyCan mode (fun d:During r=>B d.i) (fun d=>U d.i) (p s (p w stateTy)) T localIn
        (fun d=>y d.i) := Can.pipe Can.first (Y.reindex During.i)
  have sz : Small (fun d:During r=>U d.i) (fun d=>(z d.i d.j).rows.length) := by
    refine (sr.during.mul (((sa.add sc).add ((Small.const _ 10).mul sm)).reindex During.i)).mono ?_
    intro d
    exact Nat.le_trans (Rows.Raw.listSize _) (Nat.le_of_eq
      (marchBill division (pos d.i) (A d.i) (C d.i) (r d.i) 0 id 0 0 d.j).1)
  exact proceed (A:=fun d:During r=>A d.i) (C:=fun d:During r=>C d.i)
    (z:=fun d:During r=>z d.i d.j) (limit.reindex During.i) (liftState R) (sr.reindex During.i)
    Can.second.fst sr.during (fun d=>pos d.i) (liftState M) (sm.reindex During.i)
    (liftState left) (sa.reindex During.i) (liftState right) (sc.reindex During.i)
    Can.second.snd sz

#print axioms marchCode
end Shift
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71.Pin
open Lean.Grind Port Port.Box
variable {K : Type} [CommRing K] {k m g : Nat}
variable (A : Box K k m g) (d n : Nat)

def part (j : Nat) : Term K k m g :=
  (selectAt (fun t=>t/d) j, (preLabel (fun t=>t/d) j).serial A)

def body := (List.range n).map (part A d)

theorem pin : A.pinCalls (fun t=>t/d) n = mix (body A d n) := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [body,←e,List.map_map]
  rfl

theorem step : body A d (n+1) = body A d n ++ [part A d n] := by
  simp only [body,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem partSize (pos : 0<m) :
    (part A d n).2.rows.length = 1+A.rows.length := by
  simp only [part,serial,List.length_append,place_length,preLabel,mix,dite_eq_left pos,liveMix,stage,List.append_nil]
  rfl

theorem partFee (pos : 0<m) :
    (part A d n).2.fee = 2*m+A.fee := by
  unfold part
  dsimp only
  rw [serial_fee,preLabel,mix_fee _ pos,expense,expense]
  simp only [fee,skip,bill,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_comm m]

omit [CommRing K] in
theorem grow (xs : List (Term K k m g)) (y : Term K k m g) (p : Nat) :
    stage (xs++[y]) p = stage xs p ++ y.2.place (p+(stage xs p).length) 0 := by
  induction xs generalizing p with
  | nil=>simp only [List.nil_append,stage,List.length_nil,Nat.add_zero,List.append_nil]
  | cons a xs ih=>
    simp only [List.cons_append,stage,ih,List.length_append,List.append_assoc,Nat.add_assoc]

omit [CommRing K] in
theorem fetch (xs : List (Term K k m g)) (y : Term K k m g) (p t : Nat) :
    feeders (xs++[y]) p t = feeders xs p t ++
    [⟨y.2.dest (p+(stage xs p).length) 0,y.1.rank t,y.1.weight t,0⟩] := by
  induction xs generalizing p with
  | nil=>simp only [List.nil_append,stage,List.length_nil,Nat.add_zero,feeders]
  | cons a xs ih=>
    simp only [List.cons_append,stage,feeders,ih,List.length_append,Nat.add_assoc]

theorem rows (pos : 0<m) :
    (stage (body A d n) 0).length=n*(1+A.rows.length) := by
  induction n with
  | zero=>simp only [body,List.range_zero,List.map_nil,stage,List.length_nil,Nat.zero_mul]
  | succ n ih=>rw [step,grow,List.length_append,place_length,partSize A d n pos,ih,Nat.succ_mul]

theorem growStage :
    stage (body A d (n+1)) 0 = stage (body A d n) 0 ++
      (part A d n).2.place (stage (body A d n) 0).length 0 := by
  rw [step,grow,Nat.zero_add]

def word (t j : Nat) : Edge K :=
  ⟨j*(1+A.rows.length)+(1+A.rows.length),t,if t/d=j then 1 else 0,0⟩

theorem feed (pos : 0<m) (t : Nat) :
    feeders (body A d n) 0 t = (List.range n).map (word A d t) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [step,fetch,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      Nat.zero_add,rows A d n pos,dest,partSize A d n pos,tau,ite_eq_right (by omega)]
    rfl

#print axioms pin
#print axioms rows
#print axioms feed
end HalitZiyaKARTALNative71.Pin
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Pin
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g d j : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem mark (D : PolyCan mode B U s w x d)
    (J : PolyCan mode B U s w x j) (sj : Small B j)
    (T : PolyCan mode B U s w x n) (sn : Small B n) :
    PolyCan mode B U s sc x (fun i=>if n i / d i = j i then 1 else 0) := by
  have y := T.wdiv D sn.div
  have l := y.wsub J sn.div.sub
  have r := J.wsub y sj.sub
  refine (PolyCan.branch (l.wadd r (sn.div.sub.add sj.sub)) Can.one Can.zero).congr ?_
  intro i
  split <;> split <;> first |rfl|omega

theorem label (limit : Small B U) (D : PolyCan mode B U s w x d)
    (J : PolyCan mode B U s w x j) (sj : Small B j)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m) :
    Code mode B U s x (fun i=>preLabel (k:=k i) (m:=m i) (g:=g i) (fun t=>t/d i) (j i)) := by
  let r i : Row := Port.Box.join (k:=k i) (m:=m i) (g:=g i)
    [(selectAt (fun t=>t/d i) (j i),skip)] (pos i)
  have val := mark (lift D m) (lift J m) (sj.reindex During.i) Can.second (sm.trans limit).during
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) M ?_ (sm.trans limit) sm
    exact singleton (t:=edgeTy) edge (fun a:During m=>⟨0,a.j,if a.j/d a.i=j a.i then 1 else 0,0⟩)
      (((Can.wc 0).pair Can.second).pair ((Can.wc 0).pair val))
  refine (singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))).congr ?_
  intro i
  dsimp only
  rw [Port.Box.preLabel,Port.Box.mix,dite_eq_left (pos i)]
  rfl

theorem piece (limit : Small B U) (D : PolyCan mode B U s w x d)
    (J : PolyCan mode B U s w x j) (sj : Small B j)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    Code mode B U s x (fun i=>(part (A i) (d i) (j i)).2) := by
  refine Active.serial limit (label limit D J sj pos M sm) Y ?_
  exact (((Small.const _ 2).mul sm).add sa).mono
    (fun i=>Nat.le_of_eq (partFee (A i) (d i) (j i) (pos i)))

#print axioms mark
#print axioms label
#print axioms piece
end Pin
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Pin
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g d j : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

def firstN {k m g : Nat} (a : Port.Box F.K k m g) (q j : Nat) :=
  Port.Box.stage (body a q j) 0

theorem prior (limit : Small B U) (D : PolyCan mode B U s w x d)
    (J : PolyCan mode B U s w x j) (sj : Small U j)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee))
    (prev : PolyCan mode B U s (.a rowTy) x (fun i=>sequence (firstN (A i) (d i) (j i)))) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence (firstN (A i) (d i) (j i+1))) := by
  let ys i := firstN (A i) (d i) (j i)
  let c i := (part (A i) (d i) (j i)).2
  have sc : Small U (fun i=>(c i).fee) :=
    (((Small.const _ 2).mul sm).add sa).mono
      (fun i=>Nat.le_of_eq (partFee (A i) (d i) (j i) (pos i)))
  have sl : Small U (fun i=>(ys i).length) :=
    (sj.mul ((Small.const _ 1).add (sa.mono fun _=>Rows.Raw.listSize _))).mono
      (fun i=>Nat.le_of_eq (rows (A i) (d i) (j i) (pos i)))
  have y := length (t:=rowTy) (f:=opcode) (ys:=ys) prev (sl.trans limit)
  have addition := Active.place (A:=c) limit y (sl.trans limit)
    (piece limit D J (sj.trans limit) pos M sm Y sa) sc
  have len : Small U (fun i=>((c i).place (ys i).length 0).length) := by
    simp only [place_length]
    exact sc.mono fun _=>Rows.Raw.listSize _
  refine (append (t:=rowTy) opcode (ys:=ys) (zs:=fun i=>(c i).place (ys i).length 0)
    limit prev addition sl len).congr ?_
  intro i
  simp only [firstN,growStage,sequence,c,ys]

theorem stream (limit : Small B U) (D : PolyCan mode B U s w x d)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence (firstN (A i) (d i) (n i))) := by
  refine PolyCan.loop (t:=.a rowTy) (v:=fun i h=>sequence (firstN (A i) (d i) h)) N
    (Shift.empty limit) ?_ (sn.trans limit) sn
  let localIn (a:During n) := (x a.i,a.j,sequence (firstN (A a.i) (d a.i) a.j))
  have liftState {T : Ty} {y : ι→T.Cell} (P : PolyCan mode B U s T x y) :
      PolyCan mode (fun a:During n=>B a.i) (fun a=>U a.i) (p s (p w (.a rowTy))) T localIn
        (fun a=>y a.i) := Can.pipe Can.first (P.reindex During.i)
  exact prior (A:=fun a:During n=>A a.i) (limit.reindex During.i) (liftState D)
    Can.second.fst sn.during (fun a=>pos a.i) (liftState M) (sm.reindex During.i)
    (liftState Y) (sa.reindex During.i) Can.second.snd

#print axioms prior
#print axioms stream
end Pin
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Pin
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g d j : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem lanes {a : ι→Nat}
    (limit : Small B U) (D : PolyCan mode B U s w x d)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (T : PolyCan mode B U s w x a) (st : Small B a)
    (pos : ∀ i, 0<m i)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s edgesTy x (fun i=>edges (feeders (body (A i) (d i) (n i)) 0 (a i))) := by
  have sl : Small B (fun i=>(A i).rows.length) :=
    (sa.trans limit).mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y sl
  have sw := (Small.const _ 1).add sl
  have span := (Can.wc 1).wadd L sw
  have mult := Can.second.wmul (lift span n) ((sn.trans limit).during.mul (sw.reindex During.i))
  have addr := mult.wadd (lift span n)
    (((sn.trans limit).during.mul (sw.reindex During.i)).add (sw.reindex During.i))
  have coeff := mark (lift D n) Can.second (sn.trans limit).during (lift T n) (st.reindex During.i)
  let out i := (List.range (n i)).map (word (A i) (d i) (a i))
  have l (i:ι) : (out i).length=n i := by simp [out]
  have code : PolyCan mode B U s edgesTy x (fun i=>edges (out i)) := by
    refine listing (t:=edgeTy) edge out limit N sn l
      (((addr.pair (lift T n)).pair ((Can.wc 0).pair coeff)).congr ?_)
    intro b
    simp only [out,List.getElem_map,List.getElem_range]
    rfl
  refine code.congr ?_
  intro i
  rw [feed _ _ _ (pos i)]

theorem joinCode (limit : Small B U) (D : PolyCan mode B U s w x d)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence [Port.Box.join (body (A i) (d i) (n i)) (pos i)]) := by
  let r i := Port.Box.join (body (A i) (d i) (n i)) (pos i)
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) M ?_ (sm.trans limit) sm
    exact lanes (A:=fun b:During m=>A b.i) (limit.reindex During.i) (lift D m)
      (lift N m) (sn.reindex During.i) Can.second (sm.trans limit).during (fun b=>pos b.i)
      (lift Y m) (sa.reindex During.i)
  exact singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))

#print axioms lanes
#print axioms joinCode
end Pin
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Pin
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g d j : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem pinCode (limit : Small B U) (D : PolyCan mode B U s w x d)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    Code mode B U s x (fun i=>(A i).pinCalls (fun t=>t/d i) (n i)) := by
  have sl : Small U (fun i=>(firstN (A i) (d i) (n i)).length) :=
    (sn.mul ((Small.const _ 1).add (sa.mono fun _=>Rows.Raw.listSize _))).mono
      (fun i=>Nat.le_of_eq (rows (A i) (d i) (n i) (pos i)))
  have part1 := stream limit D N sn pos M sm Y sa
  have part2 := joinCode limit D N sn pos M sm Y sa
  have out := append (t:=rowTy) opcode (ys:=fun i=>firstN (A i) (d i) (n i))
    (zs:=fun i=>[Port.Box.join (body (A i) (d i) (n i)) (pos i)]) limit part1 part2 sl (.const _ 1)
  refine out.congr ?_
  intro i
  dsimp only
  rw [pin,Port.Box.mix,dite_eq_left (pos i)]
  rfl

theorem motions [Char0] (limit : Small B U) (D : PolyCan mode B U s w x d)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    let negative i := EntryClock.Instance.Ribbon.weigh (-1) (A i)
    let pinched i := (A i).pinCalls (fun t=>t/d i) (n i)
    let r i := 2*(n i-1)
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence
      (march division (pos i) (negative i) (pinched i) (r i) 0 0 (r i)).rows) ∧
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence
      (march division (pos i) (pinched i) (negative i) (r i) 0 0 (r i)).rows) := by
  intro negative pinched r
  have sneg : Small U (fun i=>(negative i).fee) :=
    (sa.add ((Small.const _ 2).mul sm)).mono (fun i=>Nat.le_of_eq (weighBill (pos i) _ 0 id _).1)
  have spin : Small U (fun i=>(pinched i).fee) :=
    ((sn.mul (((Small.const _ 2).mul sm).add sa)).add (sm.mul ((Small.const _ 1).add sn))).mono
      (fun i=>Nat.le_of_eq (pinsBill (A i) _ (n i) (pos i) 0 id).1)
  have P := pinCode limit D N sn pos M sm Y sa
  have V : Code mode B U s x negative := Shift.weight limit ((Can.neg Can.one).toPoly U) pos M sm Y sa
  have sr : Small U r := (Small.const _ 2).mul sn.sub
  have R := (Can.wc 2).wmul (N.wsub (Can.wc 1) (sn.trans limit).sub) (sr.trans limit)
  exact ⟨Shift.marchCode limit R sr pos M sm V sneg P spin,
    Shift.marchCode limit R sr pos M sm P spin V sneg⟩

#print axioms pinCode
#print axioms motions
end Pin
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Pin
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g d j : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem emit [Char0] (p : ∀ i, Pieces F.K (k i) (m i) (g i))
    (limit : Small B U)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A)
    (valid : ∀ i, Motion division (n i) (pos i) (A i) (p i))
    (many : ∀ i, 2≤n i) (bill : Small U (fun i=>(p i).box.fee)) :
    Code mode B U s x (fun i=>(p i).before) ∧ Code mode B U s x (fun i=>(p i).after) := by
  have sa : Small U (fun i=>(A i).fee) := bill.mono fun i=>
    EntryClock.Instance.Ribbon.expense (valid i) (many i)
  have pair := motions limit (M.wdiv N (sm.trans limit).div) N sn pos M sm Y sa
  exact ⟨pair.1.congr (fun i=>congrArg sequence (valid i).1.symm),
    pair.2.congr (fun i=>congrArg sequence (valid i).2.symm)⟩

#print axioms emit
end Pin
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
namespace Active
variable [F : Venue] [Char0] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4660
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "Inv" => division (F:=F)
local notation "u" => level
local notation "Box" => fun i => innerBox (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "D" => fun i => innerPieces (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)
local notation "Input" => Planner.liveInput (F:=F) j low idx
local notation "Ready" => Code mode (N0) (U) Planner.liveTy (Input)
local notation "Q" => Planner.current j low idx
local notation "Ord" => fun i=>EntryClock.Instance.Copies.ordinary (Inv) (u (j i)) (large (j i)) (low i) (idx i)

theorem correctionCodes (Y : (Ready) (Ord)) :
    (Ready) (fun i=>((D) i).before) ∧ (Ready) (fun i=>((D) i).after) := by
  have small : Small (U) (fun i=>labels ((Q) i)) :=
    ((Small.const _ 2).mul (Planner.currentCount (F:=F) (mode:=mode) j low idx).small).mono
      fun i=>(labelBounds ((Q) i)).2
  have count := (Planner.currentLabel (F:=F) (mode:=mode) j low idx).pow2 small
  have native := PolyCan.weaken count.dry (smallActive.reindex j) (Small.self _)
  exact Pin.emit (A:=(Ord)) (D) (smallActive.reindex j) native small
    (fun _=>Nat.two_pow_pos _) (Planner.innerSize j low idx)
    (Planner.currentSize (F:=F) (mode:=mode) j low idx).small Y
    (fun i=>actualMotion (Inv) (u (j i)) (large (j i)) (low i) (idx i))
    (fun i=>EntryClock.Instance.Ribbon.ample ((Q) i)) (pieceFee (F:=F) j low idx)

#print axioms correctionCodes
end
end Active
end HalitZiyaKARTALNative71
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

variable (hel : 0<ell) (step : ∀ k,k≤h→(Meter.homes u v.m v.b)≤(2^k)^4→Copies.LocalPages v q low n (v.bandNet low (Meter.homeWidth v.large lo eq level hw hg0).1 ell) w g0 k)
include hel step
def heightBook (N : Nat) (bound : N≤h) :
  let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
  let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan w mem)
  ∀ k,0<k→k≤N→Copies.BuiltProduct v q low n p origin s.c J rate (F0) (R) g0 k := by
  intro mem p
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

#print axioms heightBook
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

variable (hel : 0<ell) (step : ∀ k,k≤h→(Meter.homes u v.m v.b)≤(2^k)^4→Copies.LocalPages v q low n (v.bandNet low (Meter.homeWidth v.large lo eq level hw hg0).1 ell) w g0 k)
include hel step

local notation "Book" => v.heightBook q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hel step

theorem heightBookFull (hg : 0<h) :
    (v.explicitAcross q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hg hel step).val.rows =
    ((Book) h (Nat.le_refl _) h hg (Nat.le_refl _)).val.rows := rfl

theorem bookEarlier (N : Nat) (bound : N≤h) (k:Nat) (pos : 0<k) (le : k≤N) :
    ((Book) N bound k pos le).val.rows =
    ((Book) k (Nat.le_trans le bound) k pos (Nat.le_refl _)).val.rows := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases last : k=N+1
    · subst k; rfl
    · have l : k≤N:=by omega
      refine Eq.trans ?_ (ih (by omega) l)
      unfold heightBook
      dsimp only [Nat.recAux,Nat.rec]
      erw [dite_eq_right last]
      <;> rfl
#print axioms heightBookFull
#print axioms bookEarlier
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

variable (hel : 0<ell) (step : ∀ k,k≤h→(Meter.homes u v.m v.b)≤(2^k)^4→Copies.LocalPages v q low n (v.bandNet low (Meter.homeWidth v.large lo eq level hw hg0).1 ell) w g0 k)
include hel step

local notation "Book" => v.heightBook q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc origin zero inv en J rate hel step

theorem bookCurrent (k : Nat) (bound : k≤h) (pos : 0<k) :
  let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
  let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
    (BankSlice.forPlan w mem)
  ((Book) k bound k pos (Nat.le_refl _)).val.rows =
    (v.explicitChildren q low k n u hp lo eq (Nat.le_trans bound level)
      index actual ell len bd hw hg0 (useRow k pos bound) (z k pos bound)
      s hc origin zero inv en J rate pos hel
      (fun long => Copies.smallerData v q low n p origin s.c J rate (F0) (R)
        (step k bound long) (fun j hj lt => (Book) (k-1) (by omega) j hj (by omega)))).val.rows := by
  cases k with
  | zero => omega
  | succ k =>
    intro mem p
    unfold heightBook
    dsimp only [Nat.succ_sub_one,Nat.recAux,Nat.rec]
    erw [dite_eq_left (Eq.refl (k+1))]
    <;> rfl
#print axioms bookCurrent
end EntryClock.Instance
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

structure Shelf (K : Type) [CommRing K] where
  v : Instance K
  q : Plan
  low : Nat → Bool
  n : Nat
  u : Nat
  hp : 0<v.b
  lo : 2^(8*v.m)≤v.b
  eq : v.b=Rate.lg u
  index : n < (Forest.plans v.m v.b low v.large hp).length
  actual : q = (Forest.plans v.m v.b low v.large hp)[n]
  inv : Division K
  origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low))
  zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits
  en : v.Encoded low

namespace Shelf
variable (d : Shelf K)
def H := Meter.height d.u d.v.m d.v.b
def W := Meter.r d.v.b 10000
def G := Meter.g d.u
def Q := Meter.homes d.u d.v.m d.v.b
def R := Meter.window d.Q (Series.density d.n)
theorem pos : 0<d.H := by
  have h := (Meter.geometry d.v.large d.lo d.eq).2.2.2.2.1
  unfold Meter.field at h
  unfold H
  omega

theorem fit : d.W≤d.G := (Meter.homeRoom d.v.large d.lo d.eq (Nat.le_refl d.H)).1
theorem mem : d.q ∈ Forest.plans d.v.m d.v.b d.low d.v.large d.hp := by
  rw [d.actual];exact List.getElem_mem d.index
def p := (BankSlice.joint (id : Fin (labels d.q) → Fin (labels d.q)) id
    (fun _=>rfl) (fun _=>rfl)).pair (BankSlice.forPlan d.W d.mem)
def net := d.v.bandNet d.low d.fit (labels d.q)
theorem useRow (k : Nat) (_pos : 0<k) (_bound : k≤d.H) :
    Twin.Use d.G d.W (Twin.outer (Static.chart (2^k) (pool d.q)) d.W).size :=
  rowUse d.v.large d.lo d.eq (Nat.le_refl d.H) rfl rfl d.pos (Static.chart (2^k) (pool d.q))
def z (k : Nat) (_pos : 0<k) (_bound : k≤d.H) :=
  Twin.Source.plain (Static.chart (2^k) (pool d.q)) d.W
theorem active (k : Nat) (bound : k≤d.H) (_long : d.Q≤(2^k)^4) :
    LocalPages d.v d.q d.low d.n d.net d.W d.G k :=
  localPages d.v d.q d.low d.n k d.fit (labels d.q)
    (Meter.homeWidth d.v.large d.lo d.eq bound (w:=d.W) (g0:=d.G) rfl rfl).2
def tape := d.v.heightBook d.q d.low d.H d.n d.u d.hp d.lo d.eq (Nat.le_refl _)
  d.index d.actual (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl
  d.useRow d.z (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en
  1 (Meter.cost 10000) (Nat.two_pow_pos _) d.active

#print axioms tape
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Graph.Signed PhaseClock
variable {K : Type} {q : Plan} {k m g : Nat}

structure Parts (K : Type) (q : Plan) (k m g : Nat) where
  layer : Bool→Fin (Shared.count q)→Port.Box K k m g
  edge : Bool→Bool→Port.Box K k m g
  middle : Bool→Port.Box K k m g

namespace Parts
variable (a : Parts K q k m g) [CommRing K]
def pass (ell : Nat) (back inverse : Bool) : Run K :=
  fun src p=>chain inverse src (fun t : Command q=>a.layer t.1 t.2)
    (direction q back inverse) (depth (Shared.count q) ell) p

def band (half : K) (ell : Nat) (back : Bool) : Run K :=
  occupy (Shared.count q) half m ell (a.pass ell back true)
    (pointwise (a.edge back false) (depth (Shared.count q) ell))
    (a.pass ell back false)
    (pointwise (a.edge back true) (depth (Shared.count q) ell))

def run (half : K) (ell : Nat) : Run K :=
  flow m ell (a.band half ell false) (pointwise (a.middle true) (ell-1))
    (pointwise (a.middle false) (ell-1)) (a.band half ell true)

#print axioms run
end Parts
end EntryClock.Instance.Ribbon
end


section
namespace EntryClock.Instance.Ribbon.Parts
open Lean.Grind Port Port.Box PhaseClock Shared
variable {K : Type} [CommRing K] {q : Plan} {k m g : Nat}
variable (a : Parts K q k m g) (hm : 0<m) (half : K) (n : Nat)
set_option maxHeartbeats 700000
local notation "L" => Shared.count q
local notation "D" => depth (L) n
local notation "Z" => fun _ : Nat=>0

def cover (W : Run K) (t : Nat) : Prop :=
  ∀ src p, t ≤ bill (scans 1) (W src p).rows

omit [CommRing K] in
theorem pointCover (B : Box K k m g) (u : Nat) :
    cover (pointwise B u) B.fee := by
  intro src p
  rw [(pointwisePrice B 0 (Z) u src p).1]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

local notation "Ops" => fun t : Command q=>Parts.layer a (Prod.fst t) (Prod.snd t)
local notation "OpsFee" => fun t : Command q=>Port.Box.fee ((Ops) t)
local notation "OpsCost" => fun t : Command q=>Port.Box.cost ((Ops) t) 0 (Z)
include hm in
theorem passSpend (back inverse : Bool) :
    spends 0 (Z) (a.pass n back inverse)
      ((D)*(((direction q back inverse).map (OpsFee)).sum +
        (direction q back inverse).length*(3*m)))
      ((D)*((direction q back inverse).map (OpsCost)).sum) := by
  intro src p
  exact chainPrice inverse src (Ops) (direction q back inverse) (D) 0 (Z) p
    (fun h=>False.elim ((Nat.ne_of_gt hm) h))

def loaded (back : Bool) (s : Nat) : Prop :=
  (∀ e,(a.edge back e).fee≤s) ∧ (∀ i,(a.layer back i).fee≤s)

omit [CommRing K] in
theorem underSum {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil=>simp at h
  | cons x xs ih=>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|e
    · rw [e];exact Nat.le_add_right ..
    · exact Nat.le_trans (ih e) (Nat.le_add_left ..)

variable (hn : 0<n) (hl : 0<Shared.count q)
include hm hn hl in
theorem bandBound (back : Bool) :
    ∃ f c, spends 0 (Z) (a.band half n back) f c ∧ a.loaded back f := by
  have h := occupyPrice (m:=m) (ell:=n) (L) half
    (a.passSpend hm n back true) (pointwisePrice (a.edge back false) 0 (Z) (D))
    (a.passSpend hm n back false) (pointwisePrice (a.edge back true) 0 (Z) (D))
  refine ⟨_,_,h,?_,?_⟩
  · intro e
    have b := Nat.le_mul_of_pos_left (a.edge back e).fee (show 0 < (D)+1 by omega)
    cases e <;> omega
  · intro i
    have yes : (back,i) ∈ direction q back false := by
      simp [direction,orderedPass]
    have e := underSum (a:=(a.layer back i).fee) (l:=List.map (OpsFee)
      (direction q back false)) (List.mem_map.mpr ⟨(back,i),yes,rfl⟩)
    have depthPos : 0<(D) := by unfold depth;omega
    have total := Nat.le_mul_of_pos_left
      (((direction q back false).map (OpsFee)).sum+(direction q back false).length*(3*m)) depthPos
    omega

#print axioms bandBound
end EntryClock.Instance.Ribbon.Parts
end


section
namespace EntryClock.Instance.Ribbon.Parts
open Lean.Grind Port Port.Box PhaseClock Shared
variable {K : Type} [CommRing K] {q : Plan} {k m g : Nat}
variable (a : Parts K q k m g) (hm : 0<m) (half : K) (n : Nat)
set_option maxHeartbeats 700000
local notation "L" => Shared.count q
local notation "D" => depth (L) n
local notation "Z" => fun _ : Nat=>0

variable (hn : 0<n) (hl : 0<Shared.count q)
omit [CommRing K] in
theorem loaded.enlarge {a : Parts K q k m g} {b : Bool} {x y : Nat}
    (h : a.loaded b x) (le : x≤y) : a.loaded b y :=
  ⟨fun i=>Nat.le_trans (h.1 i) le,fun i=>Nat.le_trans (h.2 i) le⟩

include hm hn hl in
theorem runBound (src : Nat→Nat) (p : Nat) (back : Bool) :
    a.loaded back (bill (scans 1) (a.run half n src p).rows) := by
  obtain ⟨f,l,F,lf⟩ := a.bandBound hm half n hn hl false
  obtain ⟨r,t,R,lr⟩ := a.bandBound hm half n hn hl true
  have y := pointwisePrice (a.middle true) 0 (Z) (n-1)
  have z := pointwisePrice (a.middle false) 0 (Z) (n-1)
  have s := F.thenDo (y.plusPair (m:=m) (N:=n-1) (z.thenDo R))
  unfold run flow
  rw [(s src p).1]
  cases back
  · exact lf.enlarge (Nat.le_add_right ..)
  · exact lr.enlarge (by omega)

variable (ell : Nat) {m0 : Nat} (hm0 : 0<m0)
    (v : Parts K q k ((rankChart q).size*m0) g) (he : 0<ell)

include hl in
theorem shellBound (back : Bool) :
    v.loaded back (bill (scans 1) (shell q hm0 he (v.run half ell))) := by
  have e := v.runBound (Nat.mul_pos (rankChart q).pos hm0) half ell he hl
    (starts 0) (entries (K:=K) q ell hm0 he).length back
  refine e.enlarge ?_
  rw [shell,append_fee,append_fee]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)

#print axioms runBound
#print axioms shellBound
end EntryClock.Instance.Ribbon.Parts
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


variable (clock : Nat)
local notation "Rad" => usedRadius (H) n (clock-(labels q-1))
local notation "Slice" => Codec.size (All)*Route.size (AL) (v.retained low (H) n (Rad))
local notation "Pitch" => labels q*(Codec.size (shortChart q)*(Slice))
def partsAt : Ribbon.Parts K q (2*(G)) ((rankChart q).size*(Slice)) (G) := by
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


  let useRow := rowUse v.large lo eq (Nat.le_refl (H)) (w:=(W)) (g:=(G)) rfl rfl pos
    (Static.chart (2^(H)) (pool q))
  let z := Twin.Source.plain (Static.chart (2^(H)) (pool q)) (W)
  let s := cubeConstants v inv
  exact ⟨v.layerBox q (v.barrier low n) enough.1 cap.1 cap.2.1 (H) n enough.2 useRow z s low (Rad),
    fun b t=>v.endBox q (w:=(W)) (g0:=(G)) (v.barrier low n) cap.1 cap.2.1 b t (H) low n (Rad) s,
    Mid.program (w:=(W)) v q (H) n low (Rad) (homeList (H)) (G)⟩

theorem partsRun :
    (partsAt v q low n u hp lo eq index actual inv clock).run v.half (labels q) =
      duetAt v q low n u hp lo eq index actual inv clock := by rfl

#print axioms partsAt
#print axioms partsRun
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

def deckAt (clock : Nat) : Ribbon.Parts K (Q) (2*(G))
    ((rankChart (Q)).size*widthAt inv u large low i clock) (G) :=
  partsAt (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv clock

theorem deckCore (clock : Nat) :
    (deckAt inv u large low i clock).run (inv.inv 1) (labels (Q)) =
      coreAt inv u large low i clock :=
  partsRun (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl inv clock

#print axioms deckCore
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record

theorem ordinaryMark (b : Nat) (l : List Nat) :
    Patch.flags (l.map (fragment b)) = 0 ↔ ∀ t ∈ l,t < offset b := by
  induction l with
  | nil=>simp [Patch.flags]
  | cons x xs ih=>
    rw [List.map_cons]
    by_cases h : x < offset b
    · rw [show fragment b x = none from ite_eq_left h,Patch.flags,ih]
      simp [h]
    · rw [show fragment b x = some _ from ite_eq_right h,Patch.flags]
      simp [h]

theorem noMarks (q : Plan) (r : Ranks q) :
    Patch.flags (fromRank q r).frags = 0 ↔ plainDeck q (fromRank q r) = true := by
  rw [Deck.frags,ordinaryMark,shortPlain]
  change (∀ t ∈ (List.finRange q.B).map (fun i=>(r i).val), t < Y q) ↔
    (∀ i : Fin q.B,(r i).val < Y q)
  simp

#print axioms noMarks
end EntryClock.Shared

namespace EntryClock.Instance.Mid
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (w bH stage : Nat) (low : Nat→Bool) (rad : Nat) (hs : List Nat) (g : Nat)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "N" => Route.size (AL) (v.retained low bH stage rad)
local notation "Size" => Codec.size (All)*(N)
variable (pos : 0 < (Size))
def bare (m : Nat) (hm : 0<m) : Port.Row K :=
  ⟨0,(rankChart q).size*m,fun i=>
    [⟨0,i,if plainDeck q (fromRank q ((rankChart q).read (i/m))) then 1 else 0,0⟩],
    Nat.mul_pos (rankChart q).pos hm,Nat.one_dvd _⟩

theorem plainRows (pos : 0 < (Size)) :
    (program (w:=w) v q bH stage low rad hs g true).rows = [bare q (Size) pos] := by
  have live : 0<(N) := Nat.pos_of_mul_pos_left pos
  unfold program
  erw [dite_eq_left live]
  simp only [rowCode,tables,ite_true,noMarks,Nat.zero_mod,bare]
  rfl

#print axioms plainRows
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound

def rad (clock : Nat) := usedRadius k d.n (clock-((E)-1))
def span (clock : Nat) := (All).size *
  Route.size (AL) (d.v.retained d.low k d.n (d.rad k clock))
def pitch (clock : Nat) := (E)*((shortChart d.q).size*d.span k clock)

include bound in
theorem capDuet :
    d.v.markers d.q (A) ≤ C d.q ∧ Capped d.q.D (4*d.q.b+1) ∧
    2*d.v.b+64*d.v.m≤4*d.q.b ∧ 64*k≤d.q.D := by
  have upper : d.H≤2^d.v.b :=
    Nat.le_trans (Nat.sub_le ..) ((Rate.above d.u d.v.b).mp (Nat.le_of_eq d.eq.symm))
  have extra := (Meter.geometry d.v.large d.lo d.eq).1
  exact d.v.planRoom d.q d.low k d.n d.hp d.mem d.lo (by omega) (Nat.le_trans bound upper)

local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)

def pieces (clock : Nat) : Ribbon.Parts K d.q (2*d.G)
    ((rankChart d.q).size*d.span k clock) d.G :=
  ⟨d.v.layerBox d.q (A) d.fit (Cap).1 (Cap).2.1 k d.n (Room) (R) (Z) (S)
    d.low (d.rad k clock),
    fun b t=>d.v.endBox d.q (w:=d.W) (g0:=d.G) (A) (Cap).1 (Cap).2.1 b t
      k d.low d.n (d.rad k clock) (S),
    Mid.program (w:=d.W) d.v d.q k d.n d.low (d.rad k clock) (homeList k) d.G⟩

def shortPitch := (E)*((shortChart d.q).size*((All).size*
  Route.size (AL) (d.v.retained d.low k d.n (usedRadius k d.n 0))))

theorem shortEq : d.shortPitch k = d.pitch k 0 := by
  unfold shortPitch pitch span rad
  rw [Nat.zero_sub]

theorem pitchPos : 0<d.pitch k 0 := by
  have e : d.pitch k 0 = 2^rankBits d.v d.q k d.W := areaExact d.v d.q d.low d.n k d.W
  rw [e]
  exact Nat.two_pow_pos _

theorem spanPos : 0<d.span k 0 := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (d.pitchPos k))

theorem shortPos : 0<d.shortPitch k := d.shortEq k |>.symm ▸ d.pitchPos k

def short : Port.Box K (2*d.G) (d.shortPitch k) d.G :=
  d.v.uncutOrdinaryBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Room) (R) (Z) (S)
    rfl pos0 (show 0<(E) from Nat.two_pow_pos _) (Cap).2.2.2

variable (long : d.Q≤(2^k)^4)

include bound long in
theorem reachDuet : 484≤2^k ∧ Series.density d.n^7≤2^k := by
  have len : (E)≤2*Shared.count ((Forest.plans d.v.m d.v.b d.low d.v.large d.hp)[d.n]'d.index) := by
    rw [←d.actual];exact (labelBounds d.q).2
  have branch := (Meter.branchAt d.low d.v.large d.lo d.eq d.hp d.n d.index (E)
    len k bound).2.2.2.2.2
  exact (branch.resolve_left (fun a=>Nat.not_lt.mpr long a.1)).2

def normal (clock : Nat) : Port.Box K (2*d.G) (d.pitch k clock) d.G :=
  d.v.ordinaryBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Room) (R) (Z) (S)
    clock rfl (d.reachDuet k bound long).1 (d.reachDuet k bound long).2
    (show 0<(E) from Nat.two_pow_pos _) (Cap).2.2.2

#print axioms pieces
#print axioms short
#print axioms normal
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound

def visible (clock : Nat) : List (Port.Row K) :=
  if hm : 0<d.span k clock then Ribbon.shell d.q hm (show 0<(E) from Nat.two_pow_pos _)
    ((d.pieces k pos0 bound clock).run d.v.half (E)) else []

theorem normalRows (long : d.Q≤(2^k)^4) (clock : Nat) :
    (d.normal k pos0 bound long clock).rows = d.visible k pos0 bound clock := by
  unfold normal
  apply ordinaryShape

local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)

def unpadded (t : Nat) : List (Port.Row K) :=
  if hm : 0<(All).size * Route.size (AL) (d.v.retained d.low k d.n (usedRadius k d.n t)) then
    Ribbon.shell d.q hm (show 0<(E) from Nat.two_pow_pos _)
      (d.v.duet d.q (A) d.fit (Cap).1 (Cap).2.1 k d.n (Room) (R) (Z) (S) d.low t (E))
    else []

theorem shortRows :
    (d.short k pos0 bound).rows = d.visible k pos0 bound 0 := by
  change _ = d.unpadded k pos0 bound (0-((E)-1))
  rw [Nat.zero_sub]
  unfold short uncutOrdinaryBox unpadded
  split <;> rfl
theorem visibleBound (clock : Nat) (hm : 0<d.span k clock) (back : Bool) :
    (d.pieces k pos0 bound clock).loaded back (Port.bill (Port.scans 1) (d.visible k pos0 bound clock)) := by
  unfold visible
  rw [dite_eq_left hm]
  exact Ribbon.Parts.shellBound d.v.half (labelsPositive d.q) (E) hm
    (d.pieces k pos0 bound clock) (show 0<(E) from Nat.two_pow_pos _) back

#print axioms normalRows
#print axioms shortRows
#print axioms visibleBound
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
variable (clock : Nat) (back : Bool)
local notation "Rad" => d.rad k clock

def patchLeaf (j : Fin d.q.B) : Port.Box K (2*d.G)
    ((rankChart d.q).size * d.span k clock) d.G :=
  Stamp.swift (w:=d.W) (g0:=d.G) d.v d.q k d.n d.low (Rad) (S) j (Cap).2.1 back

def tickLeaf (j : Fin (Shared.ticks d.q)) : Port.Box K (2*d.G) (d.span k clock) d.G :=
  if back then d.v.backTick d.q (Cap).2.1 j k d.n (Room) (R) (Z) (S) d.low (Rad)
  else d.v.frontTick d.q (A) d.fit (Cap).1 (Cap).2.1 j k d.n (Room) (R) (Z) (S) d.low (Rad)

local notation "Layer" => (d.pieces k pos0 bound clock).layer back

theorem atPatch (j : Fin d.q.B) :
    (Layer) (Shared.patch d.q j) = d.patchLeaf k bound clock back j := by
  unfold pieces Ribbon.Parts.layer layerBox
  dsimp only
  rw [Shared.onPatch]
  rfl

theorem atTick (j : Fin (Shared.ticks d.q)) :
    (Layer) (Shared.tick d.q j) =
    (d.tickLeaf k pos0 bound clock back j).across (rankChart d.q).pos := by
  unfold pieces Ribbon.Parts.layer layerBox
  dsimp only
  rw [Shared.onTick]
  cases back <;> rfl

#print axioms atPatch
#print axioms atTick
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
open Family
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
local notation "Ref" => (E)*((shortChart d.q).size*((All).size*(AL).size))
def ceiling := 2^(160+697*d.q.b)*(Ref)

include bound in
theorem heightFacts : k≤2^d.q.b ∧ 4≤d.q.b := by
  have upper : k≤2^d.v.b := Nat.le_trans bound
    (Nat.le_trans (Nat.sub_le ..) ((Rate.above d.u d.v.b).mp (Nat.le_of_eq d.eq.symm)))
  have b0 : d.q.b = d.v.b := (planBound d.q d.v.m d.v.b d.v.large d.hp d.low d.mem
    (by have := (Meter.geometry d.v.large d.lo d.eq).1;omega)).1
  rw [b0]
  exact ⟨upper,by have := d.v.large;have := (Meter.geometry d.v.large d.lo d.eq).1;omega⟩

theorem shortFee : (d.short k pos0 bound).fee ≤ d.ceiling k := by
  have high := d.heightFacts k bound
  have t := d.v.uncutPhysicalScans d.q d.fit d.low k d.n (Cap).1 (Cap).2.1
    (Cap).2.2.1 (Cap).2.2.2 (Room) (R) (Z) (S) rfl pos0
    (show 0<(E) from Nat.two_pow_pos _) d.lo high.1 high.2 (labelBounds d.q).1 (labelBounds d.q).2
  have r : usedRadius k d.n 0 = 0 := by simp [usedRadius]
  rw [unitsIn,ite_eq_left r,unitsOut,ite_eq_left r,Nat.mul_one,Nat.mul_one] at t
  exact t
#print axioms shortFee
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
open Family
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
local notation "Ref" => (E)*((shortChart d.q).size*((All).size*(AL).size))
theorem noRatio (clock : Nat) :
    unitsIn (Family.radius k d.n) (d.rad k clock) ≤ unitsOut (d.rad k clock) := by
  unfold unitsIn unitsOut
  split
  · exact Nat.le_refl _
  · next h=>
    apply Nat.pow_le_pow_left
    unfold rad usedRadius at h ⊢
    split at h
    · contradiction
    · next e=>rw [ite_eq_right e];omega

theorem normalFee (long : d.Q≤(2^k)^4) (clock : Nat) :
    (d.normal k pos0 bound long clock).fee ≤ d.ceiling k := by
  have high := d.heightFacts k bound
  have g := d.reachDuet k bound long
  have t := d.v.physicalScans d.q d.fit d.low k d.n (Cap).1 (Cap).2.1
    (Cap).2.2.1 (Cap).2.2.2 (Room) (R) (Z) (S) clock rfl g.1 g.2
    (show 0<(E) from Nat.two_pow_pos _) d.lo d.en high.1 high.2 (labelBounds d.q).1 (labelBounds d.q).2
  have p : 0<unitsOut (d.rad k clock) := by
    unfold unitsOut
    split
    · exact Nat.zero_lt_one
    · next hn=>exact Nat.pow_pos (Nat.pos_of_ne_zero hn)
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans t ?_) p
  unfold ceiling
  rw [Nat.mul_assoc (2^(160+697*d.q.b))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (d.noRatio k clock))

#print axioms normalFee
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
variable (clock : Nat) (back : Bool)
local notation "Rad" => d.rad k clock
variable (hm : 0<d.span k clock) (seen : clock=0 ∨ d.Q ≤ (2^k)^4)
include hm seen
theorem allCharged : (d.pieces k pos0 bound clock).loaded back (d.ceiling k) := by
  refine (d.visibleBound k pos0 bound clock hm back).enlarge ?_
  rcases seen with e|e
  · subst clock
    rw [←d.shortRows]
    exact d.shortFee k pos0 bound
  · rw [←d.normalRows k pos0 bound e clock]
    exact d.normalFee k pos0 bound e clock

include pos0 in
theorem patchFee (j : Fin d.q.B) : (d.patchLeaf k bound clock back j).fee ≤ d.ceiling k := by
  rw [←d.atPatch k pos0]
  exact (d.allCharged k pos0 bound clock back hm seen).2 _

theorem tickFee (j : Fin (Shared.ticks d.q)) :
    (d.tickLeaf k pos0 bound clock back j).fee ≤ d.ceiling k := by
  have z := (d.allCharged k pos0 bound clock back hm seen).2 (Shared.tick d.q j)
  rw [d.atTick,((d.tickLeaf k pos0 bound clock back j).acrossFee (rankChart d.q).pos 0 id).1] at z
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (rankChart d.q).pos) z

#print axioms allCharged
#print axioms patchFee
#print axioms tickFee
end Shelf
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
variable (clock : Nat) (back : Bool)
local notation "Rad" => d.rad k clock
local notation "Key" => Twin.digits d.W 17
local notation "Cut" => d.v.retained d.low k d.n (Rad)
local notation "N" => Route.size (AL) (Cut)
variable (hm : 0<d.span k clock) (j : Fin (Shared.ticks d.q))

include hm in
theorem liveTick : 0<(N) := Nat.pos_of_mul_pos_left hm
local notation "Nz" => d.liveTick k clock hm
local notation "Keep" => retain (AL) (Cut) (Nz)
local notation "Full" => d.tickLeaf k pos0 bound clock back j

def tickBody : Port.Box K (2*d.G) ((Key).size * (N)) d.G :=
  let pos := d.v.sections d.q k d.n (Z) d.low (Rad) (Nz)
  if back then d.v.returnPacket d.q (Cap).2.1 j k (Room) (R) (Z) (S) (Cut)
    (d.v.stillRetained k d.n d.low (Rad)) pos (Nz)
  else d.v.bothBox d.q (A) d.fit (Cap).1 (Cap).2.1 j k d.n (Room) (R) (Z) (S)
    d.low (Rad) pos (Nz)

local notation "Body" => d.tickBody k pos0 bound clock back hm j

theorem tickPacked :
    (Full) = Sheet.surround (Key) (fun _=>Twin.blank d.W) (Keep) j (Body) := by
  cases back <;> simp only [tickLeaf,backTick,frontTick,Bool.false_eq_true,
    dite_eq_left (Nz)] <;> rfl

theorem bodyFee (seen : clock=0 ∨ d.Q≤(2^k)^4) :
    (Body).fee ≤ d.ceiling k := by
  have e := d.tickFee k pos0 bound clock back hm seen j
  rw [d.tickPacked k pos0 bound clock back hm j] at e
  have f := (Sheet.surroundPrice (Key) (fun _=>Twin.blank d.W) (Keep) j (Body) 0 id).1
  have e0 := Nat.le_trans (Nat.le_of_eq f.symm) e
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Codec.bank (Key) (fun _=>Twin.blank d.W) (Shared.ticks d.q-1)).pos)
    (Nat.le_trans (Nat.le_add_left ..) e0)

#print axioms tickPacked
#print axioms bodyFee
end Shelf
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

abbrev ptr (b : Bench mode ι) (U n : ι→Nat) (p : ι→Nat→Nat) :=
  b.PolyMoves U (.a w) (fun i=>Tape.tab (n i) (p i))

structure ListCode (b : Bench mode ι) (U : ι→Nat) (l : ι→List Row) : Prop where
  code : b.PolyMoves U (.a rowTy) (fun i=>sequence (l i))
  small : Small U (fun i=>(l i).length)

theorem ListCode.len {l : ι→List Row} (z : ListCode b U l) (limit : Small b.size U) :
    b.WordIn U (fun i=>(l i).length) :=
  ⟨Active.length (t:=rowTy) (f:=opcode) (ys:=l) z.code (z.small.trans limit),z.small.trans limit⟩

theorem ListCode.concat {l r : ι→List Row} (x : ListCode b U l) (y : ListCode b U r)
    (limit : Small b.size U) : ListCode b U (fun i=>l i++r i) :=
  ⟨Active.append (t:=rowTy) opcode (ys:=l) (zs:=r) limit x.code y.code x.small y.small,
    by simpa only [List.length_append] using x.small.add y.small⟩

structure BatchCode (b : Bench mode ι) (U n : ι→Nat) (Z : ι→Batch F.K) : Prop where
  rows : ListCode b U (fun i=>(Z i).rows)
  ptrs : ptr b U n (fun i=>(Z i).ptr)

def Ready (b : Bench mode ι) (U n : ι→Nat) (W : ι→Run F.K) :=
  ∀ {src : ι→Nat→Nat} {p : ι→Nat}, ptr b U n src → b.WordIn U p →
    BatchCode b U n (fun i=>W i (src i) (p i))

theorem Ready.thenRun (h : Ready b U n W) (g : Ready b U n V) (limit : Small b.size U) :
    Ready b U n (fun i=>after (W i) (V i)) := by
  intro src p init pi
  have z := h init pi
  have y := g z.ptrs (pi.add (z.rows.len limit))
  exact ⟨z.rows.concat y.rows limit,y.ptrs⟩

theorem ptr.fetch {src : ι→Nat→Nat} {a : ι→Nat} (h : ptr b U n src)
    (A : b.WordIn U a) (lt : ∀ i,a i<n i) : b.PolyMoves U w (fun i=>src i (a i)) := by
  refine (Can.look h A.dry).congr ?_
  intro i
  rw [Tape.look_tab,ite_eq_left (lt i)]

theorem ptr.atIndex {src : ι→Nat→Nat} (h : ptr b U n src) (N : b.WordIn U n) :
    (b.scan n).PolyMoves (fun i=>U i.i) w (fun i=>src i.i i.j) := by
  have scan : ptr (b.scan n) (fun i=>U i.i) (fun i=>n i.i) (fun i=>src i.i) :=
    PolyMoves.transfer h (.scan _ _)
  exact scan.fetch (Bench.scanIndex N) (fun i=>i.hj)

#print axioms Ready.thenRun
#print axioms ptr.atIndex
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

def chunk (r : Nat→List Row) (n : Nat) := (List.range n).flatMap r

theorem concatenated (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n)
    (r : ι→Nat→List Row)
    (Y : ListCode (b.scan n) (fun i=>U i.i) (fun i=>r i.i i.j)) :
    ListCode b U (fun i=>chunk (r i) (n i)) := by
  obtain ⟨k,bound⟩ := Y.small
  have z (i) (j : Nat) (h : j≤n i) :
      (chunk (r i) j).length ≤ j*(U i+2)^k := by
    induction j with
    | zero=>simp [chunk]
    | succ j ih=>
      have t := Nat.add_le_add (ih (by omega)) (bound ⟨i,j,h⟩)
      simpa only [chunk,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,Nat.succ_mul] using t
  have sz : Small (fun i:During n=>U i.i) (fun i=>(chunk (r i.i) i.j).length) :=
    (sn.during.mul ((Small.poly U k).reindex During.i)).mono fun i=>z _ _ (Nat.le_of_lt i.hj)
  refine ⟨?_,(sn.mul (Small.poly U k)).mono fun i=>z _ _ (Nat.le_refl _)⟩
  let rows i j := sequence (chunk (r i) j)
  refine PolyCan.loop (v:=rows) (t:=.a rowTy) N.dry (Shift.empty limit) ?_ N.small sn
  have arg : (b.climbs n (.a rowTy) rows).PolyMoves (fun i=>U i.i) (p b.tray w)
      (fun i=>(b.env i.i,i.j)) := Can.first.pair Can.second.fst
  have current := Can.pipe arg Y.code
  refine (Active.append (t:=rowTy) opcode (ys:=fun i:During n=>chunk (r i.i) i.j)
    (zs:=fun i=>r i.i i.j) (limit.reindex During.i) Can.second.snd current sz Y.small).congr ?_
  intro i
  simp only [rows,sequence,chunk,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem batch (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n)
    (Z : ι→Batch F.K) (r : ι→Nat→List Row)
    (Y : ListCode (b.scan n) (fun i=>U i.i) (fun i=>r i.i i.j))
    (P : (b.scan n).PolyMoves (fun i=>U i.i) w (fun i=>(Z i.i).ptr i.j))
    (eq : ∀ i,(Z i).rows=chunk (r i) (n i)) :
    BatchCode b U n Z := by
  constructor
  · rw [funext eq]
    exact concatenated limit N sn r Y
  exact PolyCan.tab (t:=w) (v:=fun i=>(Z i).ptr) N.dry P N.small sn

#print axioms concatenated
#print axioms batch
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
section
variable {k g m0 : Nat} (A : Port.Box F.K k m0 g) (back : Bool) (hm : 0<m0)
  (src : Nat→Nat) (p : Nat)

def headAt (i : Nat) := if i=0 then src i else p+i*(A.rows.length+1)
def partAt (i : Nat) :=
  augment A back hm (p+i*(A.rows.length+1)) (src (i+1))
    (if back then headAt A src p i else src i)

theorem rollLen (j : Nat) :
    (EntryClock.Instance.Ribbon.roll A back hm src p j).rows.length = j*(A.rows.length+1) := by
  induction j with
  | zero=>simp [EntryClock.Instance.Ribbon.roll]
  | succ j ih=>
    rw [EntryClock.Instance.Ribbon.roll,List.length_append,ih,Nat.succ_mul]
    simp only [augment,List.length_append,Port.Box.place_length,List.length_cons,List.length_nil]

theorem rollPtr (j i : Nat) (h : i≤j) :
    (EntryClock.Instance.Ribbon.roll A back hm src p j).ptr i = headAt A src p i := by
  induction j with
  | zero=>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | succ j ih=>
    simp only [EntryClock.Instance.Ribbon.roll,Port.put]
    split
    · next eq=>
      rw [eq,headAt,ite_eq_right (Nat.succ_ne_zero j),List.length_append,rollLen,Nat.succ_mul]
      simp only [augment,List.length_append,Port.Box.place_length,List.length_cons,List.length_nil]
    · exact ih (by omega)

theorem rollRows (j : Nat) :
    (EntryClock.Instance.Ribbon.roll A back hm src p j).rows = chunk (partAt A back hm src p) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [EntryClock.Instance.Ribbon.roll,rollLen,rollPtr _ _ _ _ _ _ _ (Nat.le_refl _),ih]
    unfold chunk
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

#print axioms rollPtr
#print axioms rollRows
end
end Duet
end
end HalitZiyaKARTALNative71
end
