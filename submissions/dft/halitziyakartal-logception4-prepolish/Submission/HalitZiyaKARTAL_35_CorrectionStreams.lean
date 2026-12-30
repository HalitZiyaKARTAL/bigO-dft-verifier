prelude
import Submission.HalitZiyaKARTAL_31_SignedSweepsAndFrozenLayouts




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

theorem prefixCode (_T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Up) i).run (t i)).length))
    (X : b.PolyWord x) (le : ∀ i,x i≤t i) :
    PolyCan mode B b.size b.tray Ty.w b.env (fun i=>(((Up) i).run (x i)).length) := by
  have bound : Small b.size (fun i=>(((Up) i).run (x i)).length) :=
    len.mono fun i=>Passage.mono _ (le i)
  have res : Ready b B x a0 := fun _ u f he k z hk=>
    y0 _ u f he k z (fun i=>Nat.lt_of_lt_of_le (hk i) (le (u i)))
  have p0 := data.upCode lim a0 X res bound
  exact Active.length (t:=rowTy) (f:=opcode) (ys:=fun i=>((Up) i).run (x i)) p0 (bound.trans lim)

omit data lim [Char0] in
theorem readyScan (y0 : Ready b B t a0) (n : ι→Nat) :
    Ready (b.scan n) (fun i=>B i.i) (fun i=>t i.i) (fun i=>a0 i.i) := by
  intro κ c u f he k z hk
  exact y0 c (fun j=>(u j).i) (f.next (.scan b n)) he k z hk

#print axioms prefixCode
#print axioms readyScan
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

open Ribbon
local notation "F0" => fun i=>Instance.allOuter (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i)
local notation "J0" => fun i=>Instance.depot (v i) (q i) (l i) (h i) (j i) (r i) (w0 i) (Router.pos data i)
local notation "Ret" => fun i=>Instance.allPositive (v i) (q i) (l i) (h i) (j i)
local notation "LA" => fun i=>labelCodec (Router.pos data i)
local notation "Zero" => fun _ : ι=>0
local notation "R0" => fun i=>retain ((C) i) ((M) (Zero) i) ((Ret) i)

theorem depotRank (D0 : b.PolyWord r) (X : b.PolyWord x)
    (ok : ∀ i,x i<((F0) i).size) :
    b.PolyWord (fun i=>((J0) i).pos (((F0) i).read (x i))) := by
  have f0 := data.route (WordIn.wc 0)
  have f1 := data.route D0
  let raw i := ((R0) i).read (x i % ((R0) i).size)
  have z := f1.rank (z:=raw) (f0.readRaw (Ret) (X.residue f0.size))
  refine (((X.div f0.size).mul f1.size).add z).congr ?_
  intro i
  let t0 := ((F0) i).read (x i)
  have u0 : headRank ((LA) i) ((Y) i) ((Z) i) t0*((R0) i).size+
      (((R0) i).rank t0.2.2.2).val=x i :=
    (rankFrame ((LA) i) ((Y) i) ((Z) i) ((R0) i) t0).symm.trans (((F0) i).rank_read _ (ok i))
  have dp := Port.div_at (headRank ((LA) i) ((Y) i) ((Z) i) t0) (((R0) i).rank t0.2.2.2).isLt
  rw [u0] at dp
  have eq : t0.2.2.2=raw i := (crossing ((LA) i) ((Y) i) ((Z) i) ((R0) i) ((R0) i)
    (x i) (ok i)).1
  erw [dp,←eq]
  dsimp only [depot,outerNumber,numbered,headRank,labelCodec]
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  try rfl
#print axioms depotRank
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

open Ribbon
local notation "F0" => fun i=>Instance.allOuter (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i)
local notation "J0" => fun i=>Instance.depot (v i) (q i) (l i) (h i) (j i) (r i) (w0 i) (Router.pos data i)
local notation "Ret" => fun i=>Instance.allPositive (v i) (q i) (l i) (h i) (j i)
local notation "LA" => fun i=>labelCodec (Router.pos data i)
local notation "Zero" => fun _ : ι=>0
local notation "R0" => fun i=>retain ((C) i) ((M) (Zero) i) ((Ret) i)

omit data in
theorem keepEdge {f : ι→Bool} (lim : Small B b.size)
    (read0 : b.PolyWord (fun i=>(f i).toNat))
    (rank0 : b.PolyWord r) (ptr : PolyCan mode B b.size b.tray Ty.w b.env p) :
    PolyCan mode B b.size b.tray edgesTy b.env
      (fun i=>edges (if f i then [⟨p i,r i,1,0⟩] else [])) := by
  have single0 := Active.singleton (t:=edgeTy) edge (fun i=>⟨p i,r i,1,0⟩)
    ((ptr.pair (up lim rank0.dry)).pair (Can.pair (Can.wc 0) Can.one))
  have no := up lim (Active.blankEdges (b:=b))
  refine (PolyCan.branch (up lim read0.dry) no single0).congr ?_
  intro i
  cases f i <;> rfl
#print axioms keepEdge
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

open Ribbon
local notation "F0" => fun i=>Instance.allOuter (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i)
local notation "J0" => fun i=>Instance.depot (v i) (q i) (l i) (h i) (j i) (r i) (w0 i) (Router.pos data i)
local notation "Ret" => fun i=>Instance.allPositive (v i) (q i) (l i) (h i) (j i)
local notation "LA" => fun i=>labelCodec (Router.pos data i)
local notation "Zero" => fun _ : ι=>0
local notation "R0" => fun i=>retain ((C) i) ((M) (Zero) i) ((Ret) i)

include lim in
theorem depotEdge (D0 : b.PolyWord r) (X : b.PolyWord x)
    (ok : ∀ i,x i<((F0) i).size) (ptr : PolyCan mode B b.size b.tray Ty.w b.env p) :
    PolyCan mode B b.size b.tray edgesTy b.env
      (fun i=>edges (if ((J0) i).live (((F0) i).read (x i)) then
        [⟨p i,((J0) i).pos (((F0) i).read (x i)),1,0⟩] else [])) := by
  have gate := gateFrame (LA) (Y) (Z) (data.route (WordIn.wc 0)) (Ret) data.input D0 X ok
  exact keepEdge (f:=fun i=>((J0) i).live (((F0) i).read (x i)))
    lim gate (data.depotRank D0 X ok) ptr
#print axioms depotEdge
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

local notation "F0" => fun i=>Instance.allOuter (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i)
local notation "Depot" => fun (i : ι) (d : Nat)=>Instance.depot (v i) (q i) (l i) (h i) (j i)
  (usedRadius (h i) (j i) (d-(ell i-1))) (w0 i) (Router.pos data i)
local notation "Ptr" => fun (i : ι) (d : Nat)=>List.length (Passage.run ((Up) i) d)
local notation "FinRow" => fun i=>Instance.endWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) ((Ptr) i) (t i)

theorem gatherRecords (T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Up) i).run (t i)).length)) (X : b.PolyWord x)
    (ok : ∀ i,x i<((F0) i).size) :
    PolyCan mode B b.size b.tray edgesTy b.env (fun i=>edges (((FinRow) i).edges (x i))) := by
  refine Active.gather (F0) (Depot) (Ptr) (fun i=>((F0) i).read (x i)) lim T.small
    (up lim T.dry) ?_ ?_
  · have ptr := data.prefixCode lim a0 T y0 len (WordIn.wc 0) (fun _=>Nat.zero_le _)
    exact data.depotEdge lim (data.clock (WordIn.wc 0)) X ok ptr
  have f : (b.scan t).FreeReads b During.i := .scan b t
  have d0 := data.extend f rfl
  have l0 := lim.reindex (During.i (n:=t))
  have clock := (Bench.scanIndex T).add (WordIn.wc 1)
  have ptr := d0.prefixCode l0 (fun i=>a0 i.i) (T.transfer f)
    (readyScan a0 y0 t) (len.reindex During.i) clock (fun i=>i.hj)
  exact d0.depotEdge l0 (d0.clock clock) (X.transfer f) (fun i=>ok i.i) ptr

#print axioms gatherRecords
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

local notation "F0" => fun i=>Instance.allOuter (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i)
local notation "Depot" => fun (i : ι) (d : Nat)=>Instance.depot (v i) (q i) (l i) (h i) (j i)
  (usedRadius (h i) (j i) (d-(ell i-1))) (w0 i) (Router.pos data i)
local notation "Ptr" => fun (i : ι) (d : Nat)=>List.length (Passage.run ((Up) i) d)
local notation "FinRow" => fun i=>Instance.endWalk (v i) (q i) (l i) (h i) (j i) (w0 i) (Router.pos data i) ((Ptr) i) (t i)

local notation "Len" => fun i=>Codec.size ((F0) i)
theorem gatherProgram (T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Up) i).run (t i)).length)) :
    RowsCode b B (fun i=>[((FinRow) i)]) := by
  have N : b.PolyWord (Len) := data.size (WordIn.wc 0)
  have f : (b.scan (Len)).FreeReads b During.i := .scan b _
  have d0 := data.extend f rfl
  have cells := d0.gatherRecords (lim.reindex During.i) (fun i=>a0 i.i) (T.transfer f)
    (readyScan a0 y0 (Len)) (len.reindex During.i) (Bench.scanIndex N) (fun i=>i.hj)
  have tab : PolyCan mode B b.size b.tray edgeNet b.env (fun i=>net ((FinRow) i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges (((FinRow) i).edges j)) (up lim N.dry)
      cells (N.small.trans lim) N.small
  exact Active.singleton (t:=rowTy) opcode (FinRow)
    ((Can.pair (Can.wc 0) (Can.wc 1)).pair
      ((up lim (N.div (WordIn.wc 1)).dry).pair tab))

theorem upFull (T : b.PolyWord t) (y0 : Ready b B t a0)
    (len : Small b.size (fun i=>(((Up) i).run (t i)).length)) :
    RowsCode b B (fun i=>((Up) i).run (t i) ++ [(FinRow) i]) :=
  Active.append (t:=rowTy) opcode (ys:=fun i=>((Up) i).run (t i)) (zs:=fun i=>[(FinRow) i])
    lim (data.upCode lim a0 T y0 len) (data.gatherProgram lim a0 T y0 len) len (Small.const _ 1)
#print axioms gatherProgram
#print axioms upFull
end Router
end
end HalitZiyaKARTALNative71.Score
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


variable (long : d.Q≤(2^k)^4)
local notation "Part" => d.parts k pos0 bound long
local notation "Band" => d.normal k pos0 bound long
local notation "Cap" => d.capDuet k bound
local notation "Reach" => d.reachDuet k bound long
local notation "Room" => (Meter.homeWidth d.v.large d.lo d.eq bound (w:=d.W) (g0:=d.G) rfl rfl).2
local notation "Hel" => (show 0<(E) from Nat.two_pow_pos _)
local notation "Sink" => d.v.sinkBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)
local notation "Rise" => d.v.riseBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)

theorem rawStreams : (Part).sink.rows=(Sink).rows ∧ (Part).rise.rows=(Rise).rows := by
  unfold parts childPieces productPieces
  apply dispatchAtSpan
#print axioms rawStreams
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


variable (long : d.Q≤(2^k)^4)
local notation "Part" => d.parts k pos0 bound long
local notation "Band" => d.normal k pos0 bound long
local notation "Cap" => d.capDuet k bound
local notation "Reach" => d.reachDuet k bound long
local notation "Room" => (Meter.homeWidth d.v.large d.lo d.eq bound (w:=d.W) (g0:=d.G) rfl rfl).2
local notation "Hel" => (show 0<(E) from Nat.two_pow_pos _)
local notation "Sink" => d.v.sinkBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)
local notation "Rise" => d.v.riseBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)

local notation "Down" => d.v.downWalk d.q d.low k d.n d.W (Hel) d.inv (Band) (2^k)
local notation "Up" => d.v.upWalk d.q d.low k d.n d.W (Hel) d.inv (Band)
local notation "Out" => d.v.endWalk d.q d.low k d.n d.W (Hel)

theorem streams :
    (Part).sink.rows=(Down).run (2^k) ∧
    (Part).rise.rows=(Up).run (2^k) ++ [(Out) (fun t=>((Up).run t).length) (2^k)] := by
  have s := d.rawStreams k pos0 bound long
  constructor
  · refine s.1.trans ?_
    symm
    unfold normal
    apply downRows
  · refine s.2.trans ?_
    unfold normal
    apply riseLayer
#print axioms streams
end Shelf
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
set_option quotPrecheck false
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)


open Outer
local notation "Pcs" => fun i=>(d i).parts (h i) (pos i) (bound i) (long i)
local notation "Arr" => fun i=>(d i).normal (h i) (pos i) (bound i) (long i)
local notation "Cap" => fun i=>2^(h i)
local notation "Down" => fun i=>(d i).v.downWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i) (2^(h i))
local notation "Up" => fun i=>(d i).v.upWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i)
local notation "End0" => fun i=>(d i).v.endWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _)
variable [Char0]

theorem allWalks (lim : Small B b.size) (rt : RT) (inv0 : ∀ i,(d i).inv=division (F:=F))
    (T : b.PolyWord (Cap)) (fee : Small b.size (fun i=>((Pcs) i).box.fee))
    (y0 : Score.Router.Ready b B (Cap) (Arr)) :
    RowsCode b B (fun i=>((Pcs) i).sink.rows) ∧
    RowsCode b B (fun i=>((Pcs) i).rise.rows) := by
  have eq (i) : ((Pcs) i).sink.rows=((Down) i).run ((Cap) i) ∧
      ((Pcs) i).rise.rows=((Up) i).run ((Cap) i) ++
        [((End0) i) (fun j=>(((Up) i).run j).length) ((Cap) i)] := by
    rw [←inv0 i]
    exact (d i).streams (h i) (pos i) (bound i) (long i)
  have e (i) := streamCharge ((Pcs) i) ((d i).pitchPos (h i))
  constructor
  · have len : Small b.size (fun i=>(((Down) i).run ((Cap) i)).length) :=
      fee.mono fun i=>by rw [←(eq i).1];exact Nat.le_trans (Rows.Raw.listSize _) (e i).1
    exact (rt.downCode lim (Arr) T y0 len).congr fun i=>congrArg sequence (eq i).1.symm
  · have len : Small b.size (fun i=>(((Up) i).run ((Cap) i)).length) := by
      refine fee.mono ?_
      intro i
      have p0 := Nat.le_trans (Rows.Raw.listSize ((Pcs) i).rise.rows) (e i).2
      rw [(eq i).2,List.length_append] at p0
      exact Nat.le_trans (Nat.le_add_right ..) p0
    exact (rt.upFull lim (Arr) T y0 len).congr fun i=>congrArg sequence (eq i).2.symm
#print axioms allWalks
end
end HalitZiyaKARTALNative71.Cold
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


variable (long : d.Q≤(2^k)^4)
local notation "Part" => d.parts k pos0 bound long
local notation "Band" => d.normal k pos0 bound long
local notation "Cap" => d.capDuet k bound
local notation "Reach" => d.reachDuet k bound long
local notation "Room" => (Meter.homeWidth d.v.large d.lo d.eq bound (w:=d.W) (g0:=d.G) rfl rfl).2
local notation "Hel" => (show 0<(E) from Nat.two_pow_pos _)
local notation "Sink" => d.v.sinkBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)
local notation "Rise" => d.v.riseBox d.q d.fit d.low k d.n (Cap).1 (Cap).2.1 (Cap).2.2.2 (Room)
    (R) (Z) (S) rfl (Reach).1 (Reach).2 (Hel) d.inv (2^k)

theorem correctionsAt :
    Ribbon.Motion d.inv (E) (d.pitchPos k) ((Band) 0) (Part) := by
  unfold normal parts childPieces productPieces
  apply dispatchMotion
#print axioms correctionsAt
end Shelf
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
set_option quotPrecheck false
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)


open Outer
local notation "Pcs" => fun i=>(d i).parts (h i) (pos i) (bound i) (long i)
local notation "Arr" => fun i=>(d i).normal (h i) (pos i) (bound i) (long i)
local notation "Cap" => fun i=>2^(h i)
local notation "Down" => fun i=>(d i).v.downWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i) (2^(h i))
local notation "Up" => fun i=>(d i).v.upWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i)
local notation "End0" => fun i=>(d i).v.endWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _)
variable [Char0]

local notation "Bands" => fun i=>((Arr) i) 0
def ClockPrograms (b : Bench mode ι) (B : ι→Nat) : Prop :=
  ∀ {κ : Type} (c : Bench mode κ) (u : κ→ι), c.FreeReads b u → c.size=(fun i=>b.size (u i)) →
    ∀ (x : κ→Nat), c.PolyWord x → (∀ i,x i<(Cap) (u i)) →
      RowsCode c (fun i=>B (u i)) (fun i=>(((Arr) (u i)) (x i)).rows)

theorem allCorrections (lim : Small B b.size) (rt : RT)
    (inv0 : ∀ i,(d i).inv=division (F:=F))
    (fee : Small b.size (fun i=>((Pcs) i).box.fee))
    (y0 : RowsCode b B (fun i=>((Bands) i).rows)) :
    RowsCode b B (fun i=>((Pcs) i).before.rows) ∧
    RowsCode b B (fun i=>((Pcs) i).after.rows) := by
  have sz := Duet.width d rt (WordIn.wc 0)
  refine Pin.emit (A:=(Bands)) (Pcs) lim (up lim rt.label.dry) rt.label.small
    (fun i=>(d i).pitchPos (h i)) (up lim sz.dry) sz.small y0 ?_
    (fun i=>Ribbon.ample (d i).q) fee
  intro i
  rw [←inv0 i]
  exact (d i).correctionsAt (h i) (pos i) (bound i) (long i)
#print axioms allCorrections
end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
set_option quotPrecheck false
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)


open Outer
local notation "Pcs" => fun i=>(d i).parts (h i) (pos i) (bound i) (long i)
local notation "Arr" => fun i=>(d i).normal (h i) (pos i) (bound i) (long i)
local notation "Cap" => fun i=>2^(h i)
local notation "Down" => fun i=>(d i).v.downWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i) (2^(h i))
local notation "Up" => fun i=>(d i).v.upWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _) (division (F:=F)) ((Arr) i)
local notation "End0" => fun i=>(d i).v.endWalk (d i).q (d i).low (h i) (d i).n (d i).W
    (ell:=labels (d i).q) (Nat.two_pow_pos _)
variable [Char0]

local notation "Bands" => fun i=>((Arr) i) 0

omit [Char0] in
theorem allLaunches (lim : Small B b.size) (rt : RT) (G : Small b.size (fun i=>(d i).G))
    (y0 : ClockPrograms d pos bound long b B) :
    Score.Router.Ready b B (Cap) (Arr) := by
  have ceil0 := Duet.smallShelf d rt G
  intro κ c u access eq x X ok
  have z := rt.extend access eq
  have lm : Small (fun i=>B (u i)) c.size := by rw [eq];exact lim.reindex u
  have cost : Small c.size (fun i=>((Arr) (u i) (x i)).fee) := by
    rw [eq]
    exact (ceil0.reindex u).mono fun i=>
      (d (u i)).normalFee (h (u i)) (pos (u i)) (bound (u i)) (long (u i)) (x i)
  exact launchReady (A:=fun i=>(Arr) (u i) (x i)) lm (y0 c u access eq x X ok) cost (z.size (z.clock X))
#print axioms allLaunches
end
end HalitZiyaKARTALNative71.Cold
end
