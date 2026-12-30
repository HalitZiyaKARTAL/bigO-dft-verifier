prelude
import Submission.HalitZiyaKARTAL_39_LongWindowsAndPacketGeneration




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

abbrev OpC (b : Bench mode ι) (B : ι→Nat) (t : Ty) (z : ι→t.Cell) :=
  PolyCan mode B b.size b.tray t b.env z

theorem pairEdges {es : ι→List (Port.Edge F.K)} {z : ι→F.K} {o : ι→Nat}
    (lim : Small B b.size) (X : OpC b B w x) (Y : OpC b B w y) (Z : OpC b B sc z)
    (C : OpC b B edgesTy (fun i=>edges (es i)))
    (sz : Small b.size (fun i=>(es i).length)) (O : OpC b B w o) :
    OpC b B edgesTy (fun i=>edges (⟨x i,y i,z i,o i⟩::es i)) :=
  Active.append (t:=edgeTy) edge (ys:=fun i=>[⟨x i,y i,z i,o i⟩]) (zs:=es)
    lim (Active.singleton (t:=edgeTy) edge _ ((X.pair Y).pair (O.pair Z))) C (Small.const _ 1) sz

theorem unaryRow {r : ι→Row} (lim : Small B b.size) (M : b.PolyWord m)
    (desc : ∀ i,(r i).width=0 ∧ Port.Row.block (r i)=1 ∧ (r i).size=m i)
    (E : OpC (b.scan m) (fun i=>B i.i) edgesTy (fun i=>edges ((r i.i).edges i.j))) :
    RowsCode b B (fun i=>[r i]) := by
  have mesh : OpC b B edgeNet (fun i=>net (r i)) := by
    unfold net
    simp only [fun i=>(desc i).2.2]
    exact PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
      (Outer.up lim M.dry) E (M.small.trans lim) M.small
  refine Active.singleton (t:=rowTy) opcode r ?_
  refine (((Can.wc 0).pair (Can.wc 1)).pair
    (((Outer.up lim M.dry).wdiv (Can.wc 1) (M.small.trans lim).div).pair mesh)).congr ?_
  intro i
  simp only [opcode,(desc i).1,(desc i).2.1,(desc i).2.2]

variable {A C : ∀ i, Port.Box F.K (k i) (m i)}

structure Paid (b : Bench mode ι) (B : ι→Nat) (A : ∀ i,Port.Box F.K (k i) (m i)) : Prop where
  code : RowsCode b B (fun i=>(A i).rows)
  fee : Small b.size (fun i=>(A i).fee)

theorem Paid.short (h : Paid b B A) : Small b.size (fun i=>(A i).rows.length) :=
  h.fee.mono (fun _=>Rows.Raw.listSize _)

theorem Paid.len (h : Paid b B A) (lim : Small B b.size) :
    OpC b B w (fun i=>(A i).rows.length) :=
  Active.length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) h.code (h.short.trans lim)

theorem Paid.serial (h : Paid b B A) (d : Paid b B C) (lim : Small B b.size) :
    Paid b B (fun i=>(A i).serial (C i)) := by
  have f : Small b.size (fun i=>((A i).serial (C i)).fee) :=
    (h.fee.add d.fee).mono (fun i=>Nat.le_of_eq (Port.Box.serial_fee ..))
  exact ⟨Active.serial (A:=A) (C:=C) lim h.code d.code f,f⟩

theorem Paid.fork (h : Paid b B A) (d : Paid b B C) (lim : Small B b.size)
    (M : b.PolyWord m) (pos : ∀ i,0<m i) {z₁ z₂ : ι→F.K}
    (V : OpC b B sc z₁) (W : OpC b B sc z₂) (X : OpC b B w x)
    (ok : ∀ i,(A i).seen (x i)) :
    Paid b B (fun i=>(A i).fork (C i) (pos i) (z₁ i) (z₂ i) (ok i)) := by
  let r i := (A i).linked (C i) (pos i) (z₁ i) (z₂ i) (x i)
  have L := h.len lim
  have D := Shift.tau X L (d.len lim) (h.short.trans lim) (d.short.trans lim)
  have Y : RowsCode b B (fun i=>[r i]) := by
    refine unaryRow lim M (fun _=>⟨rfl,rfl,rfl⟩) ?_
    refine pairEdges (b:=b.scan m) (es:=fun j=>[⟨(C j.i).dest (A j.i).rows.length (x j.i),j.j,z₂ j.i,0⟩])
      (lim.reindex During.i) (Active.lift L m) Can.second (Active.lift V m) ?_ (Small.const _ 1) (Can.wc 0)
    exact Active.singleton (t:=edgeTy) edge _ (((Active.lift D m).pair Can.second).pair
      ((Can.wc 0).pair (Active.lift W m)))
  let p i := (C i).place (A i).rows.length (x i)
  have P : RowsCode b B p := Shift.place (A:=C) lim X L (h.short.trans lim) d.code d.fee
  have sp : Small b.size (fun i=>(p i).length) :=
    d.short.mono fun i=>Nat.le_of_eq (Port.Box.place_length ..)
  have T := Active.append (t:=rowTy) opcode (ys:=p) (zs:=fun i=>[r i]) lim P Y sp (Small.const _ 1)
  refine ⟨Active.append (t:=rowTy) opcode (ys:=fun i=>(A i).rows) (zs:=fun i=>p i++[r i])
    lim h.code T h.short ((sp.add (Small.const _ 1)).mono fun _=>Nat.le_of_eq (List.length_append ..)),?_⟩
  exact ((h.fee.add d.fee).add ((Small.const _ 3).mul M.small)).mono
    fun _=>Nat.le_of_eq (Port.Box.fork_fee ..)

theorem Paid.shared (h : Paid b B A) (d : Paid b B C) (lim : Small B b.size)
    (M : b.PolyWord m) (pos : ∀ i,0<m i) :
    Paid b B (fun i=>(A i).shared (C i) (pos i)) := by
  have two : OpC b B sc (fun _=>-(2:F.K)) := by
    have eq : (2:F.K) = 1+1 := by grind
    rw [eq]
    have plus : OpC b B sc (fun _=>(1:F.K)+1) := Can.add Can.one Can.one
    exact PolyCan.neg plus
  have u := h.serial d lim
  have inner := u.fork (d.serial h lim) lim M pos two Can.one (Can.wc 0)
    (fun _=>Port.Box.origin _)
  exact (inner.serial h lim).fork u lim M pos Can.one Can.one (h.len lim)
    (fun i=>(A i).sharedInput (C i) (pos i))
#print axioms Paid.shared

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box Port.Box.Tri Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

theorem natural (r : Nat) : OpC b B sc (fun _=>(Nat.cast r : F.K)) := by
  induction r with
  | zero => rw [Semiring.natCast_zero];exact Can.zero
  | succ r h => rw [Semiring.natCast_succ];exact Can.add h Can.one

theorem integer (r : Int) : OpC b B sc (fun _=>(Int.cast r : F.K)) := by
  cases r with
  | ofNat r => rw [Int.ofNat_eq_natCast,Ring.intCast_natCast];exact natural _
  | negSucc r =>
    rw [show Int.negSucc r = -Int.ofNat (r+1) from rfl,Ring.intCast_neg,Int.ofNat_eq_natCast,Ring.intCast_natCast]
    exact PolyCan.neg (natural _)

variable {A : ∀ i, Port.Box F.K (k i) (m i)}

theorem Paid.stacked (a : Paid b B A) (lim : Small B b.size) (D : Nat) :
    Paid b B (fun i=>Tri.up (A i) D) := by
  induction D with
  | zero => exact ⟨blank lim,Small.const _ 0⟩
  | succ d ih => simpa only [Tri.up] using ih.serial a lim

theorem Paid.sparse (a : Paid b B A) (lim : Small B b.size) (_M : b.PolyWord m)
    (D j r : Nat) (t : Triangle.Table) {v : ι→Nat→F.K}
    (V : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>v i.i i.j)) :
    OpC (b.scan m) (fun i=>B i.i) edgesTy (fun i=>edges (Tri.sparse (A i.i) D
      (D-j) i.j (weights D t (v i.i) j i.j) r)) := by
  induction r with
  | zero => exact Outer.up (lim.reindex During.i) Outer.noEdge
  | succ r ih =>
    by_cases hr : takeAt D (D-j) r
    · simp only [Tri.sparse,ite_eq_left hr]
      have R := (Can.wc r).wmul (a.len lim) ((Small.const _ r).mul (a.short.trans lim))
      refine pairEdges (lim.reindex During.i) (Active.lift R m) Can.second
        (Can.mul V (integer (t (D-j) r))) ih ?_ (Can.wc 0)
      simp only [sparse_length]
      exact Small.const _ _
    · simpa only [Tri.sparse,ite_eq_right hr] using ih
#print axioms Paid.sparse

theorem Paid.plusLine {D : Nat} {t : ∀ i,Trace (A i) D}
    (a : Paid b B A) (h : Paid b B (fun i=>(t i).plan)) (lim : Small B b.size) (M : b.PolyWord m)
    (hp : ∀ i,0<m i) (j : Nat) (hj : j≤D) (T : Triangle.Table) {v : ι→Nat→F.K}
    (V : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>v i.i i.j)) :
    Paid b B (fun i=>((t i).append (hp i) (weights D T (v i) j) j hj).plan) := by
  let r i := (t i).line (hp i) (weights D T (v i) j) j
  have Y : RowsCode b B (fun i=>[r i]) := by
    refine unaryRow lim M (fun _=>⟨rfl,rfl,rfl⟩) ?_
    have E := a.sparse lim M D j (j+1) T V
    by_cases c : j=0
    · simpa only [r,Trace.line,Trace.carry,ite_eq_left c,List.nil_append] using E
    · simp only [r,Trace.line,Trace.carry,ite_eq_right c,List.cons_append,List.nil_append]
      refine pairEdges (lim.reindex During.i) (Active.lift (h.len lim) m)
        Can.second Can.one E ?_ (Can.wc 0)
      simp only [sparse_length]
      exact Small.const _ _
  exact ⟨Active.append (t:=rowTy) opcode (ys:=fun i=>(t i).plan.rows) (zs:=fun i=>[r i])
    lim h.code Y h.short (Small.const _ 1),
    (h.fee.add (M.small.mul (Small.const _ (Trace.charge D j)))).mono
      fun _=>Nat.le_of_eq (Trace.fee ..)⟩

theorem Paid.plan (a : Paid b B A) (lim : Small B b.size) (M : b.PolyWord m)
    (hp : ∀ i,0<m i) (D : Nat) (T : Triangle.Table) {v : ι→Nat→F.K}
    (V : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>v i.i i.j)) :
    Paid b B (fun i=>Tri.plan (A i) (hp i) D T (v i)) := by
  suffices ∀ j (hj : j≤D),Paid b B (fun i=>(Tri.build (A i) (hp i) D T (v i) j hj).plan) from
    this D (Nat.le_refl _)
  intro j hj
  induction j with
  | zero =>
    simp only [Tri.build]
    exact a.plusLine (t:=fun i=>Trace.start (A i) D) (a.stacked lim D) lim M hp 0 hj T V
  | succ j ih =>
    simp only [Tri.build]
    exact a.plusLine (t:=fun i=>(Tri.build (A i) (hp i) D T (v i) j (by omega)).more)
      ((ih (by omega)).serial a lim) lim M hp (j+1) hj T V
#print axioms Paid.plan

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box RecodeNative Active
variable (t : ∀ i,Port.Box.Body F.K (k i) (m i)) {z y₁ : ι→Nat→F.K}

theorem stretchCode (a : Paid b B (fun i=>(t i).box)) (lim : Small B b.size)
    (M : b.PolyWord m) (Z : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>z i.i i.j)) :
    OpC b B rowTy (fun i=>opcode ((t i).output (z i))) := by
  have Y := lastCode t lim a.fee a.code
  let es (j:During m) := (t j.i).last.edges j.j
  have E : OpC (b.scan m) (fun i=>B i.i) edgesTy (fun j=>edges (es j)) := by
    refine ((Active.lift Y.snd.snd m).look Can.second).congr ?_
    intro j
    change (net (t j.i).last).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left (by rw [(t j.i).size];exact j.hj)]
  have bound : Small (b.scan m).size (fun j=>(es j).length) := by
    refine (a.fee.reindex During.i).mono ?_
    intro j
    have e := (allClean (t j.i).good rfl (t j.i).last (by simp)).2
    exact Nat.le_trans (entryBound (fun l=>((t j.i).last.edges l).length)
      (show j.j<(t j.i).last.size by rw [(t j.i).size];exact j.hj)) (Nat.le_trans (Nat.le_add_left ..) e)
  have out : OpC (b.scan m) (fun i=>B i.i) edgesTy
      (fun j=>edges ((t j.i).output (z j.i) |>.edges j.j)) := by
    refine mapCodes (t:=edgeTy) edge es (fun j=>Body.stretch (z j.i j.j))
      (lim.reindex During.i) bound E ?_
    intro l _ _ read
    exact read.fst.pair (read.snd.fst.pair (Can.mul (Active.lift Z l) read.snd.snd))
  refine Y.fst.pair (Y.snd.fst.pair ?_)
  change OpC b B edgeNet (fun i=>Tape.tab (t i).last.size (fun j=>edges (((t i).output (z i)).edges j)))
  simp only [fun i=>(t i).size]
  exact PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges (((t i).output (z i)).edges j))
    (Outer.up lim M.dry) out (M.small.trans lim) M.small

theorem flankCode (a : Paid b B (fun i=>(t i).box)) (lim : Small B b.size)
    (M : b.PolyWord m) (Z : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>z i.i i.j))
    (J : OpC (b.scan m) (fun i=>B i.i) sc (fun i=>y₁ i.i i.j)) :
    Paid b B (fun i=>(t i).flank (z i) (y₁ i)) := by
  have P := Active.append (t:=rowTy) opcode (ys:=fun i=>(t i).init)
    (zs:=fun i=>[(t i).output (z i)]) lim (initCode t lim a.fee a.code)
    (Active.singleton (t:=rowTy) opcode _ (stretchCode t a lim M Z))
    (lengthSmall t a.fee) (.const _ 1)
  have C : Coeff mode B b.size b.tray b.env m y₁ :=
    PolyCan.tab (t:=sc) (v:=y₁) (Outer.up lim M.dry) J (M.small.trans lim) M.small
  exact ⟨scaledCode (v:=fun i=>((t i).post (z i)).box) lim C P
    (a.fee.mono fun _=>Nat.le_of_eq (Body.post_fee ..)),
    a.fee.mono fun _=>Nat.le_of_eq (Body.flank_fee ..)⟩
#print axioms flankCode

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms
variable {s : ι→Scalars F.K} {v : ∀ i, Supply (n i) (s i).c (k i) 22875}

structure Input (b : Bench mode ι) (B : ι→Nat) (s : ι→Scalars F.K)
    (v : ∀ i,Supply (n i) (s i).c (k i) 22875) : Prop where
  lim : Small B b.size
  space : Space b n
  K : b.PolyWord k
  room : Small B (fun i=>2^k i)
  half : b.Computes sc (fun i=>(s i).c)
  code : ∀ q : Axis, RowsCode b B (fun i=>((v i).slot q).rows)

theorem Space.volume (a : Space b n) : b.PolyWord (fun i=>(chart (n i)).size) :=
  chartCode a.dim a.cap

theorem Space.wide (a : Space b n) : b.PolyWord (fun i=>6*(chart (n i)).size) :=
  (WordIn.wc 6).mul a.volume

theorem Input.paid (a : Input b B s v) (q : Axis) :
    Paid b B (fun i=>(v i).slot q) :=
  ⟨a.code q,(a.space.volume.small.mul
    (priceBound (D:=22875) (width q a.space.dim a.space.cap).small)).mono
    fun i=>(v i).price q⟩

theorem Input.six (a : Input b B s v) (q : Axis) :
    Paid b B (fun i=>(v i).six q) :=
  ⟨tiled a.lim (fun i=>(v i).slot q) (fun _=>by decide) a.space.volume (WordIn.wc 6)
    (a.code q) (a.paid q).fee,((Small.const _ 6).mul (a.paid q).fee).mono
      fun i=>Nat.le_of_eq ((v i).six_fee q)⟩

theorem Paid.replace {A : ∀ i,Port.Box F.K (k i) (m i)} {C : ∀ i,Port.Box F.K (k i) (x i)}
    (a : Paid b B A) (eq : ∀ i,(C i).rows=(A i).rows) : Paid b B C :=
  ⟨a.code.congr fun i=>congrArg sequence (eq i).symm,a.fee.mono fun i=>by
    simp only [Port.Box.fee,eq,Nat.le_refl]⟩

theorem castBox {d e l : Nat} (A : Port.Box F.K l d) (eq : d=e) :
    (eq ▸ A : Port.Box F.K l e).rows=A.rows := by subst e;rfl

theorem Input.layer (a : Input b B s v) (q : Axis) (u : Bool) :
    Paid b B (fun i=>(q.body (v i) u).box) := by
  have L : Paid b B (fun i=>q.layer (n i) (v i) u) := by
    cases u with
    | true => exact a.six q
    | false => exact (a.paid q).replace (fun i=>by rw [Axis.layer,castBox])
  exact L.replace fun i=>by rw [Axis.body_eq]
#print axioms Input.layer

theorem Input.arm (a : Input b B s v) (q : Axis) (g : ∀ i, Arms.Guard F.K (n i))
    (R : (b.scan (fun i=>6*(chart (n i)).size)).PolyWord
      (fun i=>(g i.i).endpt.atRank i.j))
    (Z : (b.scan (fun i=>6*(chart (n i)).size)).Computes sc
      (fun i=>(g i.i).endpt.sign i.j)) :
    Paid b B (fun i=>(g i).emit (v i) q) := by
  let A i := (v i).six q
  let e i := (g i).endpt
  have live (i:ι) : (A i).rows ≠ [] := Axis.layer_live (v i) q true
  let U i := Arms.Endpoint.body (A i) (live i)
  have h : Paid b B (fun i=>(U i).box) := (a.six q).replace fun i=>by
    rw [show U i=Arms.Endpoint.body (A i) (live i) from rfl,Arms.Endpoint.equal]
  let p (i:ι) : Port.Box.Frame (k i) (6*(chart (n i)).size) :=
    ⟨_,_,(e i).fits _,(e i).fits _,(e i).inverse⟩
  have T := RecodeNative.tabulate a.lim a.space.wide (fun i=>(e i).map) R (Can.wc 0)
  let D i := (e i).moved (A i) (live i)
  have d : Paid b B D := by
    refine ⟨RecodeNative.rechart U p a.lim a.K a.room h.fee h.code T T,h.fee.mono ?_⟩
    intro i
    unfold D Arms.Endpoint.moved
    rw [Port.Box.Body.fee_eq _ _ _ (e i).inverse]
    exact Nat.le_refl _
  let L i := Arms.Endpoint.body (D i) ((e i).live (A i) (live i))
  have c : Paid b B (fun i=>(L i).box) :=
    d.replace fun i=>by unfold L;rw [Arms.Endpoint.equal]
  refine (flankCode (z:=fun i=>(e i).sign) (y₁:=fun i=>(e i).sign) L c a.lim a.space.wide (Outer.up (a.lim.reindex During.i) Z)
    (Outer.up (a.lim.reindex During.i) Z)).replace ?_
  intro i
  change ((e i).apply (A i)).rows=_
  rw [Arms.Endpoint.apply,dite_eq_left (live i)]
#print axioms Input.arm

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

abbrev Bit (b : Bench mode ι) (z : ι→Bool) := BitIn b b.size z
theorem chooseZero (X : b.PolyWord x) (Y : b.PolyWord y) (K : b.PolyWord k) :
    b.PolyWord (fun i=>if x i=0 then y i else k i) :=
  ⟨PolyCan.branch X.dry Y.dry K.dry,(Y.small.add K.small).mono fun i=>by split <;> omega⟩

theorem pickEq (X : b.PolyWord x) (Y : b.PolyWord y) (K : b.PolyWord k) (N : b.PolyWord n) :
    b.PolyWord (fun i=>if x i=y i then k i else n i) := by
  refine (chooseZero ((X.sub Y).add (Y.sub X)) K N).congr ?_
  intro i
  split <;> split <;> omega

theorem eqBit (X : b.PolyWord x) (Y : b.PolyWord y) :
    Bit b (fun i=>decide (x i=y i)) :=
  (pickEq X Y (.wc 1) (.wc 0)).congr fun i=>by by_cases h : x i=y i <;> simp [h]

theorem eqChoose {t : Ty} {u v : ι→t.Cell} (X : b.PolyWord x) (Y : b.PolyWord y)
    (U : b.Computes t u) (V : b.Computes t v) :
    b.Computes t (fun i=>if x i=y i then u i else v i) := by
  refine (PolyCan.branch ((X.sub Y).add (Y.sub X)).dry U V).congr ?_
  intro i
  have e : x i-y i+(y i-x i)=0 ↔ x i=y i := by omega
  simp only [e]

theorem expo (X : b.PolyWord x) (pos : ∀ i,0<x i) (N : b.PolyWord n)
    (lim : Small b.size (fun i=>x i ^ n i)) :
    b.PolyWord (fun i=>x i^n i) :=
  ⟨HalitZiyaKARTALNative71.Shell.power (Small.self _) X.dry pos N.dry N.small lim,lim⟩

theorem xorSum (N : b.PolyWord n) (z : ι→Nat→Bool) {u : ι→Nat→Bool}
    (h : Bit (b.scan n) (fun j=>u j.i j.j)) (e : ∀ i,z i 0=false)
    (r : ∀ i j,z i (j+1) = xor (z i j) (u i j)) : Bit b (fun i=>z i (n i)) := by
  have a (i:ι) (l:Nat) : Port.total l (fun j=>(u i j).toNat)%2=(z i l).toNat := by
    induction l with
    | zero => rw [e];rfl
    | succ l ih =>
      rw [r,Port.total,Nat.add_mod,ih]
      cases z i l <;> cases u i l <;> rfl
  exact (parityCode (f:=u) N N.small h).congr fun i=>a i _

theorem rawBit (X : b.PolyWord x) (_N : b.PolyWord n) (J : b.PolyWord y)
    (cap : Small b.size (fun i=>2^n i)) (lt : ∀ i,y i<n i) :
    Bit b (fun i=>(Codec.word (n i)).read (x i) (y i)) :=
  ((X.div (J.pow2 (cap.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (lt i))))).residue
    (.wc 2)).congr fun i=>(readBit _ _ _ (lt i)).symm

theorem Space.wordSize (a : Space b n) : b.PolyWord (fun i=>(Codec.word (n i)).size) :=
  (a.size a.dim (fun _=>Nat.le_refl _)).congr (fun _=>(word_size _).symm)

theorem Space.tag (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((chart (n i)).read (x i)).1.rank) :=
  (X.div a.wordSize).div (a.auxSize.mul a.bankSize)
#print axioms Space.tag
#print axioms xorSum

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Spectators
def unitBits (n : Nat) := 6+2*Price.grade n
def cellPair (n : Nat) := (Codec.nat (Price.m n) (mpos n)).pair (Codec.nat 2 (by decide))

omit F in
theorem unitEq (n : Nat) : (cellPair n).size=2^unitBits n := by
  change Price.m n * 2=_
  rw [dyadic,unitBits,show 6+2*Price.grade n=(5+2*Price.grade n)+1 by omega,Nat.pow_succ]

theorem Space.units (a : Space b n) : b.PolyWord (fun i=>unitBits (n i)) :=
  (WordIn.wc 6).add ((WordIn.wc 2).mul (grading a.dim))

theorem Space.tagRoom (a : Space b n) (i:ι) :
    Price.m (n i)*unitBits (n i) ≤ n i := by
  have z := Price.fits _ (a.big i)
  have d := Price.decrease _ (a.big i)
  rw [split_bits] at z
  rw [Nat.mul_comm]
  change tagSize _ ≤ _
  omega

theorem Space.limit (a : Space b n) :
    b.PolyWord (fun i=>OccupiedCube.volume (Price.m (n i)-1)) := by
  refine (a.size (a.units.mul a.cells) (fun i=>by rw [Nat.mul_comm];exact a.tagRoom i)).congr ?_
  intro i
  rw [tag_eq];rfl

theorem Space.first (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) :
    b.PolyWord (fun i=>((Arms.digits (n i)).read (x i) (y i)).1) ∧
    b.PolyWord (fun i=>((Arms.digits (n i)).read (x i) (y i)).2) := by
  have Y := a.indexed X a.units J ok a.tagRoom
  have e (i:ι) : (Arms.digits (n i)).read (x i) (y i)=
      (cellPair (n i)).read (index (x i) (unitBits (n i)) (y i)) := by
    rw [Arms.digits,bankRead _ _ _ (ok i)]
    change (cellPair _).read (x i / (cellPair _).size ^ y i % (cellPair _).size) = _
    rw [unitEq,←Nat.pow_mul,Nat.mul_comm];rfl
  simp only [e]
  exact ⟨Y.div (.wc 2),Y.residue (.wc 2)⟩

theorem Space.encode (a : Space b n) (p : ι→OccupiedCube.Chart)
    (L : (b.scan (fun i=>Price.m (n i))).PolyWord
      (fun i=>(Collector.atCell (p i.i) i.j).1))
    (R : (b.scan (fun i=>Price.m (n i))).PolyWord
      (fun i=>(Collector.atCell (p i.i) i.j).2)) :
    b.PolyWord (fun i=>(Arms.encode (n i) (p i)).val) := by
  have A : Layout b b.size (fun i=>Price.m (n i)) (fun i=>unitBits (n i)) :=
    ⟨a.cells,a.cells.small,⟨a.units,a.units.small,a.cap.mono fun i=>Nat.pow_le_pow_right
      (by decide) (Nat.le_trans (Nat.le_mul_of_pos_left _ (mpos _)) (a.tagRoom i))⟩,
      a.cap.mono fun i=>Nat.pow_le_pow_right (by decide) (a.tagRoom i)⟩
  let f i j := ((cellPair (n i)).rank (Collector.atCell (p i) j)).val
  have X : Each b b.size (fun i=>Price.m (n i)) f :=
    ((L.residue (a.cells.transfer (.scan _ _))).mul (.wc 2)).add (R.residue (.wc 2))
  refine (packCode A (f:=f) (fun i j _=>by rw [←unitEq];exact (Fin.isLt _)) X).congr ?_
  intro i
  exact (bankWord (cellPair (n i)) (0,0) (Price.m (n i)) _ (Collector.atCell (p i)) (unitEq _)).symm
#print axioms Space.encode
#print axioms Space.first

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms Spectators
theorem Space.cellBits (a : Space b n) :
    b.PolyWord (fun i=>5+2*Price.grade (n i)) :=
  (WordIn.wc 5).add ((WordIn.wc 2).mul (grading a.dim))

theorem Space.cellCap (a : Space b n) :
    Small b.size (fun i=>2^(5+2*Price.grade (n i))) :=
  a.cells.small.mono fun _=>Nat.le_of_eq (dyadic _).symm

theorem Space.auxTest (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k) (hk : ∀ i,k i<Price.m (n i)-1) :
    Bit b (fun i=> (Dense.aux (n i)).read (x i) (y i) (k i+1)) := by
  have d := a.cells.sub (.wc 1)
  have fit (i:ι) : Price.m (n i)*(Price.m (n i)-1)≤n i :=
    Nat.le_trans (Nat.le_add_right ..) (a.room i)
  have R := a.indexed X d J ok fit
  have e i : (Dense.aux (n i)).read (x i) (y i) (k i+1)=
      (Codec.word (Price.m (n i)-1)).read (index (x i) (Price.m (n i)-1) (y i)) (k i) := by
    rw [Dense.aux,bankRead _ _ _ (ok i)]
    change (Codec.word (Price.m (n i)-1)).read
      (x i / (Codec.word (Price.m (n i)-1)).size^y i % (Codec.word (Price.m (n i)-1)).size) (k i)=_
    rw [word_size,←Nat.pow_mul,Nat.mul_comm];rfl
  simp only [e]
  exact rawBit R d K (a.cap.mono fun i=>Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (mpos _)) (fit i))) hk

theorem Space.mask (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) :
    b.PolyWord (fun i=>Collector.mask ((Dense.aux (n i)).read (x i)) (y i) (Price.m (n i)-1)) := by
  let r i := Price.m (n i)-1
  let z i := Collector.mask ((Dense.aux (n i)).read (x i)) (y i)
  have fit (i:ι) j (hj:j≤r i) : z i j < 2^(5+2*Price.grade (n i)) :=
    Collector.mask_fits _ _ _ _ (by rw [←dyadic];unfold r at hj;have := mpos (n i);omega)
  have D := a.cells.sub (.wc 1)
  refine ⟨Bench.loop (t:=w) D z (Can.wc 0) ?_,a.cellCap.mono fun i=>Nat.le_of_lt (fit i _ (Nat.le_refl _))⟩
  let c := b.climbs r w z
  let f := FreeReads.scan b r
  have p : c.PolyReads (b.scan r) id := .select (.climbs _ _ _) Can.second.fst
  have U := (a.pull f).auxTest (X.transfer f) (J.transfer f) (fun i=>ok i.i)
    (Bench.scanIndex D) (fun i=>i.hj)
  have A : c.PolyWord (fun i=>z i.i i.j) :=
    ⟨Can.second.snd,(a.cellCap.reindex During.i).mono fun i=>Nat.le_of_lt (fit _ _ (Nat.le_of_lt i.hj))⟩
  have C := draw p ((a.pull f).cellBits)
  have T := draw p (chooseZero U (.wc 0) ((Bench.scanIndex D).add (.wc 1)))
  refine (Gate.xorCode C C.small (a.cellCap.reindex During.i) A T
    (fun i=>fit _ _ (Nat.le_of_lt i.hj)) ?_).dry.congr ?_
  · intro i
    simp only [id_eq,←dyadic]
    have h : i.j < Price.m (n i.i)-1 := i.hj
    split <;> omega
  · intro i
    unfold z
    rw [Collector.mask]
    simp only [id_eq]
    cases (Dense.aux (n i.i)).read (x i.i) (y i.i) (i.j+1) <;> rfl
#print axioms Space.mask

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms Spectators
theorem Space.spacer (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=> ((Dense.aux (n i)).rank ((chart (n i)).read (x i)).1.aux).val) ∧
    b.PolyWord (fun i=> ((banks (n i)).rank ((chart (n i)).read (x i)).1.banks).val) ∧
    b.PolyWord (fun i=> ((Codec.word (n i)).rank ((chart (n i)).read (x i)).2).val) := by
  have C := (X.div a.wordSize).residue (a.auxSize.mul a.bankSize)
  exact ⟨(C.div a.bankSize).congr fun i=>((Dense.aux (n i)).rank_read _
    ((Nat.div_lt_iff_lt_mul (banks (n i)).pos).mpr (Nat.mod_lt _ (Nat.mul_pos (Dense.aux _).pos (banks _).pos)))).symm,
    (C.residue a.bankSize).congr fun i=>((banks (n i)).rank_read _ (Nat.mod_lt _ (banks _).pos)).symm,
    (X.residue a.wordSize).congr fun i=>((Codec.word (n i)).rank_read _ (Nat.mod_lt _ (Codec.word _).pos)).symm⟩

theorem Space.retag (a : Space b n) (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.PolyWord (fun i=>((chart (n i)).rank (Dense.Shell.retag ((chart (n i)).read (x i)) (y i))).val) := by
  obtain ⟨c,r,z⟩ := a.spacer X
  exact ((((Y.residue a.limit).mul (a.auxSize.mul a.bankSize)).add
    ((c.mul a.bankSize).add r)).mul a.wordSize).add z

omit F in
theorem twistCell {d j : Nat} (z : Arms.Wide) (h : j<Price.m d) :
    Collector.atCell (OccupiedCube.Outer.twist (Price.m d-1) (Arms.outer d z)).1 j =
      (((Arms.digits d).read z.2.1.rank j).1 ^^^ Collector.mask z.2.1.aux j (Price.m d-1),
        ((Arms.digits d).read z.2.1.rank j).2) := by
  have e : j<(Arms.status d z).1.length := by simp [Arms.status,Arms.decode,h]
  have c := Arms.read_cell d z.1 z.2.1.rank j h
  change Collector.atCell (Arms.status d z) j=_ at c
  have t : j<(OccupiedCube.Outer.twist (Price.m d-1) (Arms.outer d z)).1.1.length := by
    simpa only [OccupiedCube.Outer.twist,Arms.outer,List.length_mapIdx] using e
  rw [Collector.atCell,List.getElem?_eq_getElem e] at c
  rw [Collector.atCell,List.getElem?_eq_getElem t]
  simp only [OccupiedCube.Outer.twist,Arms.outer,List.getElem_mapIdx,Option.getD_some] at c ⊢
  rw [c]

theorem Space.twisted (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>Arms.rank (n i) (Arms.twist (n i) (Arms.read (n i) (x i)))) := by
  let l i := Price.m (n i)
  let z i := Arms.read (n i) (x i)
  let p i := (OccupiedCube.Outer.twist (l i-1) (Arms.outer (n i) (z i))).1
  let f := FreeReads.scan b l
  have P := a.pull f
  have R := X.residue a.volume
  have J := Bench.scanIndex a.cells
  obtain ⟨L,D⟩ := P.first ((a.tag R).transfer f) J (fun i=>i.hj)
  have U := ((R.div a.wordSize).residue (a.auxSize.mul a.bankSize)).div a.bankSize
  have V := P.mask (U.transfer f) J (fun i=>i.hj)
  have h (i:During l) := twistCell (d:=n i.i) (j:=i.j) (z i.i) i.hj
  have A := Gate.xorCode P.cellBits P.cellBits.small P.cellCap L V
    (fun i=>by
      rw [←dyadic,Arms.digits,bankRead _ _ _ i.hj]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        (Nat.mod_lt _ (Nat.mul_pos (mpos _) (by decide))))
    (fun i=>Collector.mask_fits _ _ _ _ (by rw [←dyadic];have := mpos (n i.i);omega))
  have E := a.encode p (A.congr (fun i=>congrArg Prod.fst (h i).symm))
    (D.congr (fun i=>(congrArg Prod.snd (h i)).symm))
  exact ((X.div a.volume).mul a.volume).add (a.retag R E)

theorem Input.ctrl {s : ι→Scalars F.K} {v : ∀ i, Supply (n i) (s i).c (k i) 22875}
    (a : Input b B s v) : Paid b B (fun i=>Arms.ctrl (v i)) :=
  a.arm .control (fun i=>Arms.control _ (n i))
    ((a.space.pull (.scan b _)).twisted (Bench.scanIndex a.space.wide)) Can.one
#print axioms Input.ctrl

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Geometry
theorem digitCode (Q : b.PolyWord n) (X : b.PolyWord x) (j : Nat) :
    b.PolyWord (fun i=>Geometry.digit (n i) (x i) j) := by
  induction j generalizing x with
  | zero => exact X.residue Q
  | succ j ih => exact ih (X.div Q)

theorem packNat (Q : b.PolyWord n) (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.PolyWord (fun i=>Geometry.pack (n i) (x i) (y i)) :=
  X.add (Q.mul Y)

theorem keyCode (Q : b.PolyWord n) (X : b.PolyWord x) (t : Triple) :
    b.PolyWord (fun i=>Geometry.key (n i) (x i) t) :=
  packNat Q (digitCode Q X _) (packNat Q (digitCode Q X _) (digitCode Q X _))

theorem sequenceParity (Q : b.PolyWord n) (X : b.PolyWord x) (Y : b.PolyWord y)
    (ts : List Triple) (u : ι→Parity.Word)
    (h : ∀ {j : ι→Nat},b.PolyWord j → (∀ i,j i∈Geometry.sequence (n i) (x i) (y i) ts) →
      Bit b (fun i=>u i (j i))) :
    Bit b (fun i=>Geometry.parity (u i) (Geometry.sequence (n i) (x i) (y i) ts)) := by
  induction ts generalizing y with
  | nil => exact .wc 0
  | cons t ts ih =>
    simp only [Geometry.sequence,Geometry.parity]
    exact bx (h (packNat (powerFixed Q 3) (keyCode Q X t) Y)
      (fun i=>List.mem_cons_self ..)) (ih (Y.add (.wc 1)) fun J mem=>h J
        (fun i=>List.mem_cons_of_mem _ (mem i)))

theorem namesParity (Q : b.PolyWord n) (C : b.PolyWord y) (X : b.PolyWord x)
    (u : ι→Parity.Word)
    (h : ∀ {j : ι→Nat},b.PolyWord j → (∀ i,j i∈Geometry.names (n i) (y i) (x i)) →
      Bit b (fun i=>u i (j i))) :
    Bit b (fun i=>Geometry.parity (u i) (Geometry.names (n i) (y i) (x i))) :=
  sequenceParity Q X ((WordIn.wc 35).mul C) triples u h
#print axioms namesParity

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Geometry Spectators
theorem Space.group (a : Space b n) : b.PolyWord (fun i=>DenseCode.group (n i)) :=
  a.help.add (powerFixed a.quota 7)

theorem Space.cellRoom (a : Space b n) (i : ι) :
    DenseCode.group (n i)≤n i :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (mpos _)) (Nat.le_trans (Nat.le_add_left ..) (a.room i))

theorem Space.helperCap (a : Space b n) :
    Small b.size (fun i=>2^Price.helpers (n i)) :=
  a.cap.mono fun i=>Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_add_right ..) (a.cellRoom i))

theorem Space.pureCap (a : Space b n) :
    Small b.size (fun i=>2^(Price.Q (n i)^7)) :=
  a.cap.mono fun i=>Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_add_left ..) (a.cellRoom i))

theorem Space.bankL (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k)
    (lk : ∀ i,k i<Price.helpers (n i)) :
    Bit b (fun i=>((banks (n i)).read (x i) (y i)).1 (k i)) := by
  have A := a.indexed X a.group J ok (fun i=>Nat.le_trans (Nat.le_add_left ..) (a.room i))
  have P := ((powerFixed a.quota 7).pow2 a.pureCap).congr
    fun i=>(word_size (Price.Q (n i)^7)).symm
  simp only [fun i=>bankCell (n i) (x i) _ (ok i)]
  exact rawBit (A.div P) a.help K a.helperCap lk

theorem Space.bankR (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k)
    (lk : ∀ i,k i<Price.Q (n i)^7) :
    Bit b (fun i=>((banks (n i)).read (x i) (y i)).2 (k i)) := by
  have A := a.indexed X a.group J ok (fun i=>Nat.le_trans (Nat.le_add_left ..) (a.room i))
  have P := ((powerFixed a.quota 7).pow2 a.pureCap).congr
    fun i=>(word_size (Price.Q (n i)^7)).symm
  simp only [fun i=>bankCell (n i) (x i) _ (ok i)]
  exact rawBit (A.residue P) (powerFixed a.quota 7) K a.pureCap lk

theorem Space.label (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k) (lk : ∀ i,k i<n i) :
    Bit b (fun i=>Geometry.parity ((banks (n i)).read (x i) (y i)).1
      (Rows.label (Price.Q (n i)) (k i))) := by
  have D := powerFixed a.quota 7
  refine namesParity a.quota (K.div D) (K.residue D) _ ?_
  intro j h l
  refine a.bankL X J ok h ?_
  intro i
  have r := Geometry.names_lt (Price.qpos _) (Price.named _ _ (lk i)) (l i)
  rw [Price.helpers]
  exact Nat.lt_of_lt_of_eq r (by ac_rfl)
#print axioms Space.label

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Geometry
theorem digitsVar (Q : b.PolyWord n) (X : b.PolyWord x) (J : b.PolyWord y) :
    b.PolyWord (fun i=>Geometry.digit (n i) (x i) (y i)) := by
  let z i j := x i / n i^j
  have h (r d j : Nat) : Geometry.digit d r j = r/d^j%d := by
    induction j generalizing r with
    | zero => simp [Geometry.digit]
    | succ j ih => rw [Geometry.digit,ih,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm d]
  have A : b.PolyWord (fun i=>z i (y i)) := by
    refine ⟨Bench.loop (t:=w) J z (X.dry.congr ?_) ?_,X.small.mono fun _=>Nat.div_le_self ..⟩
    · intro i;simp [z]
    let c := b.climbs y w z
    have p : c.PolyReads b During.i := .climbs _ _ _
    have a : c.PolyWord (fun i=>z i.i i.j) :=
      ⟨Can.second.snd,(X.small.reindex During.i).mono fun _=>Nat.div_le_self ..⟩
    refine (a.div (draw p Q)).dry.congr ?_
    intro i
    simp only [z,Nat.pow_succ,Nat.div_div_eq_div_mul]
  exact (A.residue Q).congr fun _=>(h ..).symm

theorem fixedPair (J : b.PolyWord y) (l : List (Nat×Nat)) (f : Nat×Nat→Nat) :
    b.PolyWord (fun i=>f ((l[y i]?).getD (0,0))) := by
  induction l generalizing y with
  | nil => simp only [List.getElem?_nil,Option.getD_none];exact .wc _
  | cons a l ih =>
    refine (chooseZero J (.wc (f a)) (ih (J.sub (.wc 1)))).congr ?_
    intro i
    cases y i <;> rfl

theorem testDigit (Q : b.PolyWord n) (J : b.PolyWord k) (V : b.PolyWord x) (T : b.PolyWord y) :
    Bit b (fun i=>Rows.testDigit (n i) (k i) (x i) (y i)) := by
  refine (pickEq J (.wc 7) (.wc 1) (eqBit V (digitsVar Q T J))).congr ?_
  intro i
  simp only [Rows.testDigit]
  split <;> rfl

theorem settings (Q : b.PolyWord n) (X : b.PolyWord x) (J : b.PolyWord y) :
    Bit b (fun i=>(Copies.settings (n i) (x i)).1 (y i)) ∧
    Bit b (fun i=>(Copies.settings (n i) (x i)).2 (y i)) := by
  have S := X.sub (.wc 1)
  have L := (WordIn.wc 28).mul (powerFixed Q 2)
  have R := (S.div Q).div Q
  have E : b.PolyWord (fun i=>(Rows.decodeRank ((x i-1)/n i/n i)).2) := by
    unfold Rows.decodeRank
    exact fixedPair R _ Prod.snd
  have D : b.PolyWord (fun i=>(Rows.decodeRank ((x i-1)/n i/n i)).1) := by
    unfold Rows.decodeRank
    exact fixedPair R _ Prod.fst
  have A := testDigit Q E (S.residue Q) J
  have C := testDigit Q D ((S.div Q).residue Q) J
  have V := S.sub L
  have U := testDigit Q (V.div Q) (V.residue Q) J
  constructor
  · refine (chooseZero (S.cmp L) (bn (bx U U)) (bn (bx A C))).congr ?_
    intro i
    have h (r s : Bool) : (!(r ^^ s)) = (r == s) := by decide +revert
    simp only [Copies.settings,h]
    split <;> rfl
  · refine (chooseZero (S.cmp L) (ba (bn U) (bn U)) (ba (bn A) (bn C))).congr ?_
    intro i
    simp only [Copies.settings]
    split <;> rfl
#print axioms settings

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms
theorem Space.at (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) :
    b.PolyWord (fun i=>(Collector.atCell (Arms.status (n i) (Arms.read (n i) (x i))) (y i)).1) :=
  (a.first (a.tag (X.residue a.volume)) J ok).1.congr fun i=>
    (congrArg Prod.fst (Arms.read_cell (n i) (Arms.read (n i) (x i)).1 _ _ (ok i))).symm

theorem Space.banks (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=> ((x i%(chart (n i)).size)/(Codec.word (n i)).size %
        ((Dense.aux (n i)).size*(Dense.banks (n i)).size))%(Dense.banks (n i)).size) :=
  ((((X.residue a.volume).div a.wordSize).residue (a.auxSize.mul a.bankSize)).residue a.bankSize)

theorem Space.flag (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) :
    Bit b (fun i=>Arms.flag (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i)))
      (Arms.read (n i) (x i)).2.1.banks (y i)) := by
  have D := powerFixed a.quota 7
  let f := FreeReads.scan b (fun i=>Price.Q (n i)^7)
  have T := Bench.scanIndex D
  have s := (settings (b:=b.scan (fun i=>Price.Q (n i)^7)) (a.pull f).quota ((a.at X J ok).transfer f) T).2
  have u := (a.pull f).bankR ((a.banks X).transfer f) (J.transfer f) (fun i=>ok i.i)
    T (fun i=>i.hj)
  refine xorSum D (fun i=>Rows.signMask
    (Arms.setting (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i))) (y i)).2
    (Dense.blank,(Arms.read (n i) (x i)).2.1.banks (y i))) (u:=fun i j=>
      (Arms.setting (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i))) (y i)).2 j &&
      ((Arms.read (n i) (x i)).2.1.banks (y i)).2 j) (ba s u) (fun _=>rfl) (fun _ _=>rfl)

theorem Space.phase (a : Space b n) (X : b.PolyWord x) :
    b.Computes sc (fun i=>(Arms.rowGuard F.K (n i)).endpt.sign (x i)) := by
  let f := FreeReads.scan b (fun i=>Price.m (n i))
  have h := (a.pull f).flag (X.transfer f) (Bench.scanIndex a.cells) (fun i=>i.hj)
  have H := xorSum a.cells (fun i=>Arms.flags (Price.Q (n i))
    (Arms.status (n i) (Arms.read (n i) (x i))) (Arms.read (n i) (x i)).2.1.banks)
    (u:=fun i=>Arms.flag (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i)))
    (Arms.read (n i) (x i)).2.1.banks) h (fun _=>rfl) (fun _ _=>rfl)
  exact signedGain H
#print axioms Space.phase

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms
theorem Space.change (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k) (lk : ∀ i,k i<n i) :
    Bit b (fun i=>Arms.mask (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i)))
      (Arms.read (n i) (x i)).2.1.banks (y i) (k i)) := by
  have T := K.residue (powerFixed a.quota 7)
  have s := (settings a.quota (a.at X J ok) T).1
  have u := a.bankR (a.banks X) J ok T (fun i=>Nat.mod_lt _ (Nat.pow_pos (Price.qpos _)))
  exact ba (ba s u) (a.label (a.banks X) J ok K lk)

theorem Space.swapBit (a : Space b n) (X : b.PolyWord x) (K : b.PolyWord k)
    (lk : ∀ i,k i<n i) :
    Bit b (fun i=>(Arms.swapData (n i) (Arms.read (n i) (x i))).2.2 (k i)) := by
  let f := FreeReads.scan b (fun i=>Price.m (n i))
  have h := (a.pull f).change (X.transfer f) (Bench.scanIndex a.cells) (fun i=>i.hj)
    (K.transfer f) (fun i=>lk i.i)
  have H := xorSum a.cells (fun i l=>Arms.shifts (Price.Q (n i))
    (Arms.status (n i) (Arms.read (n i) (x i))) (Arms.read (n i) (x i)).2.1.banks l (k i))
    (u:=fun i j=>Arms.mask (Price.Q (n i)) (Arms.status (n i) (Arms.read (n i) (x i)))
    (Arms.read (n i) (x i)).2.1.banks j (k i)) h (fun _=>rfl) (fun _ _=>rfl)
  have Z := rawBit ((X.residue a.volume).residue a.wordSize) a.dim K a.cap lk
  refine (bx Z H).congr ?_
  intro i
  simp only [Arms.swapData,Arms.delta,ite_eq_left (lk i)];rfl

theorem Space.swapRank (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>Arms.rank (n i) (Arms.swapData (n i) (Arms.read (n i) (x i)))) := by
  let f := FreeReads.scan b n
  have h := (a.pull f).swapBit (X.transfer f) (Bench.scanIndex a.dim) (fun i=>i.hj)
  have Y := toNatWord (fun i=>(Arms.swapData (n i) (Arms.read (n i) (x i))).2.2)
    a.dim a.cap h
  have R := X.residue a.volume
  obtain ⟨c,r,_⟩ := a.spacer R
  have T := a.tagCode R (fun i=>Nat.mod_lt _ (chart _).pos)
  exact ((X.div a.volume).mul a.volume).add
    ((((T.mul (a.auxSize.mul a.bankSize)).add ((c.mul a.bankSize).add r)).mul a.wordSize).add Y)

theorem Input.row {s : ι→Scalars F.K} {v : ∀ i, Supply (n i) (s i).c (k i) 22875}
    (a : Input b B s v) : Paid b B (fun i=>Arms.row (v i)) :=
  a.arm .rows (fun i=>Arms.rowGuard _ (n i))
    ((a.space.pull (.scan b _)).swapRank (Bench.scanIndex a.space.wide))
    ((a.space.pull (.scan b _)).phase (Bench.scanIndex a.space.wide))
#print axioms Input.row

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast
theorem recoverScalar {u v : ι→F.K} (V : b.Computes sc v)
    (eq : ∀ i,u i*v i=1) : b.Computes sc u := by
  have p (i:ι) : v i ≠ 0 := fun h=>zero_ne_one (by
    have z := eq i
    rw [h,mul_zero] at z
    exact z)
  refine (Can.inv V p).congr ?_
  intro i
  change (v i)⁻¹=_
  rw [←one_mul (v i)⁻¹,←eq i,mul_assoc,mul_inv_cancel (p i),mul_one]

theorem gain (s : ι→Scalars F.K) (C : b.Computes sc (fun i=>(s i).c)) :
    b.Computes sc (fun i=>Dense.Shell.gain (s i)) := by
  have H : b.Computes sc (fun _=>(128:F.K)) := by
    rw [Semiring.ofNat_eq_natCast]
    exact natural _
  have T := recoverScalar (u:=fun i=>(s i).v) H (fun i=>(s i).hv)
  exact Can.mul T (Can.mul C C)

theorem uCode (s : ι→Scalars F.K) :
    b.Computes sc (fun i=>(s i).u) :=
  recoverScalar (integer _) (fun i=>(s i).hu)

theorem fixedSum (v : ι→Nat→F.K) (d : Nat) (V : ∀ j,b.Computes sc (fun i=>v i j)) :
    b.Computes sc (fun i=>Triangle.sum (v i) d) := by
  induction d with
  | zero => exact Can.zero
  | succ d ih => exact Can.add ih (V d)

theorem deposits {z : ι→F.K} (X : b.PolyWord x) (Z : b.Computes sc z) (Y : b.PolyWord y) :
    b.Computes sc (fun i=>Rows.deposit (x i) (z i) (y i)) :=
  eqChoose Y (X.add (.wc 1)) Z Can.zero

theorem coefCode (Q : b.PolyWord n) (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.Computes sc (fun i=>Rows.coefficient (n i) (x i) (y i)) := by
  have V (j:Nat) : b.PolyWord (fun i=>Rows.val (n i) (x i) j) := by
    by_cases e : j=7
    · simp only [Rows.val,ite_eq_left e];exact .wc _
    · simp only [Rows.val,ite_eq_right e]
      exact digitCode Q (X.residue (powerFixed Q 7)) j
  have H (r : Nat) : b.Computes sc (fun _=>(OfNat.ofNat r : F.K)) := by
    rw [Semiring.ofNat_eq_natCast]
    exact natural _
  unfold Rows.coefficient
  refine Can.add (fixedSum _ _ fun j=>fixedSum _ _ fun k=>?_) (fixedSum _ _ fun j=>?_)
  · exact deposits (packNat Q (V k) (packNat Q (V j) (.wc (Rows.rank j k)))) (H 4) Y
  · exact deposits (((WordIn.wc 28).mul (powerFixed Q 2)).add (packNat Q (V j) (.wc j)))
      (PolyCan.neg (H 6)) Y
#print axioms gain
#print axioms uCode
#print axioms coefCode

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box.Tri Geometry Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

omit F in
theorem pc (u : Parity.Word) (l : Nat) :
    Port.total l (fun j=>(u j).toNat)=Parity.count u l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Port.total,Parity.count,ih];cases u l <;>rfl

theorem Space.helperRead (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Axis.helpers.width (n i)) :
    Bit b (fun i=>(Axis.helpers.view (n i) (x i)).2 (y i)) := by
  have R := a.roll .helpers (X.residue a.volume) (fun i=>Nat.mod_lt _ (chart _).pos)
  have D := width .helpers a.dim a.cap
  have Y := (a.axis .helpers).congr fun i=>(word_size (Axis.helpers.width (n i))).symm
  exact rawBit (R.residue Y) D J (a.axis .helpers).small ok

theorem Space.parityCount (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>Parity.count (Axis.helpers.view (n i) (x i)).2 (Axis.helpers.width (n i))) := by
  have D := width .helpers a.dim a.cap
  let f := FreeReads.scan b (fun i=>Axis.helpers.width (n i))
  have E := (a.pull f).helperRead (X.transfer f) (Bench.scanIndex D) (fun i=>i.hj)
  let z i := (Axis.helpers.view (n i) (x i)).2
  refine (Wrap.sumCode (f:=fun i j=>(z i j).toNat) D D.small E
    (D.small.mono (fun i=>fromBits (z i) _))).congr fun _=>pc _ _

theorem factorF (X : b.PolyWord x) :
    b.Computes sc (fun i=>Int.cast (Parity.f (x i))) := by
  refine (PolyCan.branch ((X.div (.wc 2)).residue (.wc 2)).dry
    (integer 1) (integer (-1))).congr ?_
  intro i
  simp only [Parity.f]
  split <;> rfl

omit F in
theorem parityLaw {R : Type} [Ring R] (x : Parity.Word) (z : R) (l : List Nat) :
    Port.Box.Tri.parity x z l = if Geometry.parity x l then -z else z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Port.Box.Tri.parity,Geometry.parity,ih]
    unfold Physical.z
    cases x i <;> cases Geometry.parity x l <;>
      simp [Ring.intCast_neg,Ring.intCast_one,Ring.neg_mul,Semiring.one_mul] <;> grind
#print axioms parityLaw
#print axioms Space.parityCount

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Geometry Spectators
def Hwt (K : Type) [Lean.Grind.CommRing K] (u : Bool) (n : Nat) :
    Nat × Axis.Fixed → Nat → Nat → K :=
  if u then Helper.branchWeight n else Helper.plainWeight n

theorem Space.nonzero (a : Space b n) (i : ι) : 0<n i :=
  Nat.lt_trans (Price.upos _) (Price.decrease _ (a.big i))

theorem Space.weight (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)*n i) (u : Bool) :
    b.Computes sc (fun i=>Hwt F.K u (n i) (Axis.helpers.index (n i) (x i))
      (y i/n i) (y i%n i)) := by
  have L := J.div a.dim
  have R := J.residue a.dim
  have T : b.PolyWord (fun i=>(Axis.helpers.index (n i) (x i)).2.1) := by
    refine (a.tag (X.residue a.volume)).congr ?_
    intro i
    rw [Axis.index,Axis.view,Axis.data,Axis.toLow_read _ _ _ (Nat.mod_lt _ (chart _).pos)]
    rfl
  cases u with
  | false =>
    exact eqChoose (T.residue ((a.cells.sub (.wc 1)).add (.wc 1))) L Can.one Can.zero
  | true =>
    obtain ⟨p,q⟩ := a.first T L (fun i=>(Nat.div_lt_iff_lt_mul (a.nonzero i)).mpr (ok i))
    have W := coefCode a.quota R p
    refine (PolyCan.branch q.dry W (PolyCan.neg W)).congr ?_
    intro i
    simp only [Hwt,ite_true,Helper.branchWeight,Copies.weights,Collector.signed,
      Arms.read_cell _ _ _ _ ((Nat.div_lt_iff_lt_mul (a.nonzero i)).mpr (ok i))]

theorem Space.helperParity (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)*n i) :
    Bit b (fun i=>Geometry.parity (Axis.helpers.view (n i) (x i)).2 (Helper.namesAt (n i) (y i))) := by
  have D := powerFixed a.quota 7
  have R := J.residue a.dim
  have W := packNat ((WordIn.wc (2^11)).mul (powerFixed a.quota 4)) (R.div D) (J.div a.dim)
  exact namesParity a.quota W (R.residue D) _
    (fun K h=>a.helperRead X K (fun i=>Helper.fits _ (a.nonzero i) _ (ok i) _ (h i)))

theorem Space.term (a : Space b n) (X : b.PolyWord x) (s : ι→Scalars F.K) (u : Bool)
    (J : b.PolyWord y) (ok : ∀ i,y i<Price.m (n i)*n i) :
    b.Computes sc (fun i=>Port.Box.Tri.parity (Axis.helpers.view (n i) (x i)).2
      (Helper.scaledAt (s i) (n i) (Hwt F.K u (n i)) (Axis.helpers.index (n i) (x i)) (y i))
      (Helper.namesAt (n i) (y i))) := by
  have W := Can.mul (uCode (b:=b) s) (a.weight X J ok u)
  have H := a.helperParity X J ok
  refine (PolyCan.branch H.dry W (PolyCan.neg W)).congr ?_
  intro i
  simp only [parityLaw]
  have e (d:Bool) (z:F.K) : (if d.toNat=0 then z else -z)=(if d then -z else z) := by cases d <;> rfl
  exact e _ _
#print axioms Space.term

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box.Tri
theorem sumField (N : b.PolyWord n) (z : ι→Nat→F.K)
    (Z : (b.scan n).Computes sc (fun i=>z i.i i.j)) :
    b.Computes sc (fun i=>Triangle.sum (z i) (n i)) := by
  let f i := Triangle.sum (z i)
  refine Bench.loop (t:=sc) N f Can.zero ?_
  let c := b.climbs n sc f
  have p : c.PolyReads (b.scan n) id := .select (.climbs _ _ _) Can.second.fst
  exact Can.add Can.second.snd (pull p Z)

theorem Space.value (a : Space b n) (X : b.PolyWord x) (s : ι→Scalars F.K) (u : Bool) :
    b.Computes sc (fun i=>Port.Box.Tri.value (fun j=>(Axis.helpers.view (n i) j).2)
      (fun _=>Helper.namesAt (n i))
      (fun j=>Helper.scaledAt (s i) (n i) (Hwt F.K u (n i)) (Axis.helpers.index (n i) j))
      (Price.m (n i)*n i) (x i)) := by
  let f := FreeReads.scan b (fun i=>Price.m (n i)*n i)
  have D := a.cells.mul a.dim
  unfold Port.Box.Tri.value
  refine sumField D _ ?_
  exact (a.pull f).term (X.transfer f) (fun i=>s i.i) u (Bench.scanIndex D) (fun i=>i.hj)
#print axioms Space.value

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Port.Box.Tri
variable {s : ι→Scalars F.K} {v : ∀ i, Supply (n i) (s i).c (k i) 22875}

theorem Input.helper (a : Input b B s v) (u : Bool) :
    Paid b B (fun i=>Helper.action (wide:=u) (s i) (n i) (Axis.body (v i) .helpers u)
      (Hwt F.K u (n i))) := by
  let d i := Axis.copies u*(chart (n i)).size
  let f := FreeReads.scan b d
  have D : b.PolyWord d := (WordIn.wc (Axis.copies u)).mul a.space.volume
  have P := a.space.pull f
  have J := Bench.scanIndex D
  have S := P.parityCount J
  let t i := Axis.body (v i) .helpers u
  let r (i:ι) (j:Nat) := (Axis.helpers.view (n i) j).2
  let N i := Axis.helpers.width (n i)
  have A : Paid b B (fun i=>letter (t i) (N i) (r i)) := by
    refine flankCode t (a.layer .helpers u) a.lim D ?_ ?_
    · exact Outer.up (a.lim.reindex During.i) (factorF (S.add (.wc 3)))
    · exact Outer.up (a.lim.reindex During.i) (factorF S)
  let y i := Port.Box.Tri.value (r i) (fun _=>Helper.namesAt (n i))
    (fun j=>Helper.scaledAt (s i) (n i) (Hwt F.K u (n i)) (Axis.helpers.index (n i) j))
    (Price.m (n i)*n i)
  exact A.plan (v:=y) a.lim D (fun i=>(t i).size ▸ (t i).last.positive) 35 (scaled 35)
    (Outer.up (a.lim.reindex During.i) (P.value J (fun i=>s i.i) u))

theorem Input.plain (a : Input b B s v) :
    Paid b B (fun i=>Helper.plain (s i) (n i) (v i)) := by
  refine (a.helper false).replace ?_
  intro i
  unfold Helper.plain
  exact castBox _ _

theorem Input.wide (a : Input b B s v) :
    Paid b B (fun i=>Arms.wide (s i) (n i) (v i)) :=
  a.ctrl.shared (a.row.shared (a.helper true) a.lim a.space.wide (fun _=>Arms.positive _))
    a.lim a.space.wide (fun _=>Arms.positive _)
#print axioms Input.plain
#print axioms Input.wide

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Geometry
omit F in
theorem changed (i : Nat) (z : Parity.Word) (l : List Nat) :
    change z l i = xor (z i) (Geometry.parity (fun j=>decide (i=j)) l) := by
  induction l generalizing z with
  | nil => simp [change,Geometry.parity]
  | cons a l ih =>
    rw [change,ih,Geometry.parity]
    by_cases h : i=a <;> simp [Parity.toggle,h]

def pulse (q : Nat) (z : Parity.Word) (i : Nat) (j : Nat) :=
  z j && Geometry.parity (fun k=>decide (i=k)) (Rows.label q j)
def pulseSum (q : Nat) (z : Parity.Word) (i : Nat) : Nat→Bool
  | 0 => false
  | j+1 => xor (pulseSum q z i j) (pulse q z i j)

omit F in
theorem maskEq (q : Nat) (z p : Parity.Word) (i r : Nat) :
    Rows.mask q z p r i = xor (p i) (pulseSum q z i r) := by
  induction r with
  | zero => simp [Rows.mask,pulseSum]
  | succ j ih =>
    rw [Rows.mask,pulseSum,pulse]
    cases h : z j <;> simp [changed,ih]

theorem Space.pulses (a : Space b n) (X : b.PolyWord x) (J : b.PolyWord y) :
    Bit b (fun i=>pulseSum (Price.Q (n i)) ((chart (n i)).read (x i)).2 (y i) (n i)) := by
  let f := FreeReads.scan b n
  have Q := (a.pull f).quota
  have D := powerFixed Q 7
  have K := Bench.scanIndex a.dim
  have Z := (a.pull f).dim
  have W := rawBit (b:=b.scan n) ((X.residue a.wordSize).transfer f) Z K (a.pull f).cap (fun i=>i.hj)
  have P := namesParity Q (K.div D) (K.residue D) (fun i j=>decide (y i.i=j))
    (fun L _=>eqBit (b:=b.scan n) (J.transfer f) L)
  exact xorSum a.dim (fun i=>pulseSum (Price.Q (n i)) ((chart (n i)).read (x i)).2 (y i)) (u:=fun i=>pulse (Price.Q (n i)) ((chart (n i)).read (x i)).2 (y i))
    (ba W P) (fun _=>rfl) (fun _ _=>rfl)
#print axioms Space.pulses

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Dense.Shell
theorem Space.bankIndex (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((x i/(Codec.word (n i)).size)%
      ((Dense.aux (n i)).size*(Dense.banks (n i)).size))%(Dense.banks (n i)).size) :=
  ((X.div a.wordSize).residue (a.auxSize.mul a.bankSize)).residue a.bankSize

theorem Space.jBit (a : Space b n) (X : b.PolyWord x) (J0 : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) (K : b.PolyWord k) (lk : ∀ i,k i<Price.helpers (n i)) :
    Bit b (fun i=>((J (n i) ((chart (n i)).read (x i))).1.banks (y i)).1 (k i)) := by
  have E := a.bankL (a.bankIndex X) J0 ok K lk
  have L := (a.tag X).residue ((a.cells.sub (.wc 1)).add (.wc 1))
  refine (pickEq J0 L (bx E (a.pulses X K)) E).congr ?_
  intro i
  let z := (chart (n i)).read (x i)
  change (if y i=Dense.Shell.key (n i) z then
    (xor ((z.1.banks (y i)).1 (k i)) (pulseSum (Price.Q (n i)) z.2 (k i) (n i))).toNat
      else ((z.1.banks (y i)).1 (k i)).toNat) =
    (((J (n i) z).1.banks (y i)).1 (k i)).toNat
  simp only [J,Helper.replace,Copies.put,Helper.state]
  split
  · next h => rw [h];exact congrArg Bool.toNat (maskEq ..).symm
  · rfl

theorem Space.jCell (a : Space b n) (X : b.PolyWord x) (J0 : b.PolyWord y)
    (ok : ∀ i,y i<Price.m (n i)) :
    b.PolyWord (fun i=>((cell (n i)).rank ((J (n i) ((chart (n i)).read (x i))).1.banks (y i))).val) := by
  let z i := (chart (n i)).read (x i)
  let f := FreeReads.scan b (fun i=>Price.helpers (n i))
  have H := toNatWord (fun i=>((J (n i) (z i)).1.banks (y i)).1) a.help a.helperCap
    ((a.pull f).jBit (X.transfer f) (J0.transfer f) (fun i=>ok i.i)
      (Bench.scanIndex a.help) (fun i=>i.hj))
  let g := FreeReads.scan b (fun i=>Price.Q (n i)^7)
  have P := powerFixed a.quota 7
  have R := toNatWord (fun i=>( (z i).1.banks (y i)).2) P a.pureCap
    ((a.pull g).bankR ((a.bankIndex X).transfer g) (J0.transfer g) (fun i=>ok i.i)
      (Bench.scanIndex P) (fun i=>i.hj))
  have e (i:ι) : ((J (n i) (z i)).1.banks (y i)).2=((z i).1.banks (y i)).2 := by
    simp only [J,Helper.replace,Copies.put,Helper.state]
    split
    · next h=>rw [h];rfl
    · rfl
  refine ((H.mul ((P.pow2 a.pureCap).congr fun i=>(word_size (Price.Q (n i)^7)).symm)).add R).congr ?_
  intro i
  change _= ((Codec.word (Price.helpers (n i))).rank ((J (n i) (z i)).1.banks (y i)).1).val*
    (Codec.word (Price.Q (n i)^7)).size+
    ((Codec.word (Price.Q (n i)^7)).rank ((J (n i) (z i)).1.banks (y i)).2).val
  rw [e]
#print axioms Space.jCell

end
end HalitZiyaKARTALNative71.DenseCode
end


section
namespace OccupiedCube
set_option maxHeartbeats 700000
set_option maxRecDepth 3700

theorem spreadLookup (k n z v j : Nat) (lt : j<n) :
    (spread k n z v).1[j]? = some (v/k^j%k+1,z/2^j%2) := by
  induction j generalizing n z v with
  | zero=>
    cases n with
    | zero=>omega
    | succ n=>rw [Nat.pow_zero,Nat.pow_zero,Nat.div_one,Nat.div_one];rfl
  | succ j ih=>
    cases n with
    | zero=>omega
    | succ n=>
      change (spread k n (z/2) (v/k)).1[j]?=_
      rw [ih n _ _ (by omega),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
        Nat.pow_succ',Nat.pow_succ']

theorem putLookup (t f j : Nat) (cs : List Cell) (ok : f≤cs.length) :
    (put t f cs)[j]? =
      if j=f then some (0,t) else cs[j-(if f<j then 1 else 0)]? := by
  induction f generalizing j cs with
  | zero=>
    cases j with
    | zero=>rfl
    | succ j=>rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_left (Nat.succ_pos _),
        Nat.add_sub_cancel];rfl
  | succ f ih=>
    cases cs with
    | nil=>simp at ok
    | cons c cs=>
      cases j with
      | zero=>rw [ite_eq_right (Nat.zero_ne_add_one f),Nat.zero_sub];rfl
      | succ j=>
        rw [put,List.getElem?_cons_succ,ih _ _ (by simpa using ok)]
        by_cases eq : j=f
        · rw [ite_eq_left eq,ite_eq_left (congrArg Nat.succ eq)]
        rw [ite_eq_right eq,ite_eq_right (by omega : j+1≠f+1)]
        have h : j+1-(if f+1<j+1 then 1 else 0)=j-(if f<j then 1 else 0)+1 := by
          split <;> split <;> omega
        rw [h,List.getElem?_cons_succ]

theorem encodeLookup (k r e j : Nat) (hk : 0<k) (le : j≤k) :
    let z := r/(k+1)%2^k
    let v := r/(k+1)/2^k
    let f := r%(k+1)
    let s := j-(if f<j then 1 else 0)
    Collector.atCell (encode k r e) j =
      if j=f then (0,e) else (v/k^s%k+1,z/2^s%2) := by
  intro z v f s
  have ok : f≤(spread k k z v).1.length := by
    rw [(spread_spec k hk k z v (Nat.mod_lt _ (Nat.two_pow_pos _))).1]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos k))
  change (((put e f (spread k k z v).1)[j]?).getD (0,0))=_
  rw [putLookup e f j _ ok]
  split
  · rfl
  · have small : s<k := by have m : f≤k := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _));unfold s;split <;> omega
    rw [spreadLookup _ _ _ _ _ small]
    rfl

theorem encodeRemainder (k r e : Nat) (hk : 0<k) :
    (encode k r e).2=r/(k+1)/2^k/k^k :=
  (spread_spec k hk k _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).2.2.1

theorem powerFitsVolume (k d j : Nat) (hd : d≤2*(k+1)) (hj : j≤k) :
    d^j ≤ volume k := by
  rw [volume_eq]
  exact Nat.le_trans (Nat.pow_le_pow_left hd _)
    (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.le_succ_of_le hj))

#print axioms spreadLookup
#print axioms putLookup
#print axioms encodeLookup
#print axioms encodeRemainder
#print axioms powerFitsVolume
end OccupiedCube
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Arms Spectators

theorem Space.chartPower (a : Space b n) (K : b.PolyWord k) (pos : ∀i,0<k i)
    (hk : ∀i,k i≤2*(Price.m (n i)-1+1)) (Y : b.PolyWord y)
    (lt : ∀i,y i≤Price.m (n i)-1) : b.PolyWord (fun i=>k i^y i) :=
  expo K pos Y (a.limit.small.mono fun i=>powerFitsVolume _ _ _ (hk i) (lt i))

theorem Space.insertCells (a : Space b n) (X : b.PolyWord x) (e : Nat) :
    b.PolyWord (fun i=>(Arms.encode (n i) (OccupiedCube.encode
      (Price.m (n i)-1) ((chart (n i)).read (x i)).1.rank e)).val) := by
  let k i := Price.m (n i)-1
  let r i := ((chart (n i)).read (x i)).1.rank
  let p i := OccupiedCube.encode (k i) (r i) e
  have K : b.PolyWord k := a.cells.sub (.wc 1)
  have W := K.add (.wc 1)
  have V := a.chartPower (.wc 2) (fun _=>by decide) (fun _=>by omega) K (fun _=>Nat.le_refl _)
  have R : b.PolyWord r := a.tag X
  let n₀ i := Price.m (n i)
  let f := FreeReads.scan b n₀
  have b₀ := a.pull f
  have J := Bench.scanIndex a.cells
  have G := (R.residue W).transfer f
  have v := ((R.div W).div V).transfer f
  have z := ((R.div W).residue V).transfer f
  have S := J.sub (G.cmp J)
  have lt (i : During n₀) : i.j≤k i.i := Nat.le_sub_one_of_lt i.hj
  have hs (i : During n₀) : i.j-(if r i.i%(k i.i+1)<i.j then 1 else 0)≤k i.i :=
    Nat.le_trans (Nat.sub_le ..) (lt i)
  have L := b₀.chartPower (K.transfer f) (fun i=>Dense.Shell.pos _)
    (fun _=>by unfold k;omega) S hs
  have T := b₀.chartPower (.wc 2) (fun _=>by decide) (fun _=>by omega) S hs
  have left := pickEq J G (.wc 0) (((v.div L).residue (K.transfer f)).add (.wc 1))
  have right := pickEq J G (.wc e) ((z.div T).residue (.wc 2))
  refine a.encode p (left.congr ?_) (right.congr ?_)
  all_goals
    intro i
    unfold p
    rw [encodeLookup _ _ _ _ (Dense.Shell.pos _) (lt i)]
    split <;> rfl

theorem Space.insertRank (a : Space b n) (X : b.PolyWord x)
    (ok : ∀i,x i<(chart (n i)).size) (e : Nat) (he : e<2) :
    b.PolyWord (fun i=>Arms.rank (n i)
      (Dense.Shell.insert (n i) ((chart (n i)).read (x i)) e)) := by
  let k i := Price.m (n i)-1
  let p i := OccupiedCube.encode (k i) ((chart (n i)).read (x i)).1.rank e
  have K : b.PolyWord k := a.cells.sub (.wc 1)
  have T := a.chartPower (.wc 2) (fun _=>by decide) (fun _=>by omega) K (fun _=>Nat.le_refl _)
  have V := a.chartPower K (fun _=>Dense.Shell.pos _) (fun _=>by unfold k;omega) K
    (fun _=>Nat.le_refl _)
  have coeff : b.PolyWord (fun i=>(p i).2) :=
    ⟨((((a.tag X).div (K.add (.wc 1))).div T).div V).dry.congr
        (fun _=>(encodeRemainder _ _ _ (Dense.Shell.pos _)).symm),
     (Small.const _ 6).mono fun i=>Nat.le_of_lt
        (Dense.Shell.admitted (n i) ((chart (n i)).valid _ (ok i)) he).1.1⟩
  exact (coeff.mul a.volume).add (a.retag X (a.insertCells X e))
#print axioms Space.chartPower
#print axioms Space.insertCells
#print axioms Space.insertRank
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Dense.Shell
theorem Space.jRank (a : Space b n) (X : b.PolyWord x)
    (ok : ∀ i,x i<(chart (n i)).size) :
    b.PolyWord (fun i=>((chart (n i)).rank (J (n i) ((chart (n i)).read (x i)))).val) := by
  let z i := J (n i) ((chart (n i)).read (x i))
  have A : Layout b b.size (fun i=>Price.m (n i)) (fun i=>DenseCode.group (n i)) :=
    ⟨a.cells,a.cells.small,⟨a.group,a.group.small,a.cap.mono fun i=>Nat.pow_le_pow_right
      (by decide) (a.cellRoom i)⟩,
      a.cap.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left ..) (a.room i))⟩
  let d i j := ((cell (n i)).rank ((z i).1.banks j)).val
  let f := FreeReads.scan b (fun i=>Price.m (n i))
  have K := (a.pull f).jCell (X.transfer f) (Bench.scanIndex a.cells) (fun i=>i.hj)
  have D : b.PolyWord (fun i=>((Dense.banks (n i)).rank (z i).1.banks).val) := by
    refine (packCode A (f:=d) (fun i j _=>by rw [←cellSize];exact (Fin.isLt _)) K).congr ?_
    intro i
    exact (bankWord (cell (n i)) (Dense.blank,Dense.blank) (Price.m (n i)) _
      (z i).1.banks (cellSize _)).symm
  obtain ⟨c,_,r⟩ := a.spacer X
  have T := a.tagCode X ok
  exact (((T.mul (a.auxSize.mul a.bankSize)).add ((c.mul a.bankSize).add D)).mul a.wordSize).add r

theorem Space.need (a : Space b n) (X : b.PolyWord x)
    (ok : ∀ i,x i<(chart (n i)).size) (e : Nat) (he : e<2) :
    b.PolyWord (fun i=>Dense.Shell.need (n i) (x i) e) := by
  refine (a.insertRank (a.jRank X ok) (fun i=>Fin.isLt _) e he).congr ?_
  intro i
  rw [(chart (n i)).read_rank _ (valid_J _ ((chart (n i)).valid _ (ok i)))]
  rfl
#print axioms Space.need

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Dense.Shell Arms
def found (n x : Nat) := (Dense.Shell.inverse n (Arms.read n x)).map
  (fun p=>(((chart n).rank (J n p.1)).val,p.2))

omit F in
theorem validFound {n x j e : Nat} (hx : x<6*(chart n).size) (h : found n x=some (j,e)) :
    j<(chart n).size ∧ e<2 ∧ Dense.Shell.need n j e=x := by
  obtain ⟨⟨z,t⟩,hz,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have hy : Arms.Valid n (Arms.read n x) := Arms.inRange hx
  obtain ⟨u,w,g⟩ := accepted n hy hz
  refine ⟨Fin.isLt _,w,?_⟩
  rw [Dense.Shell.need,(chart n).read_rank _ (valid_J n u),twice,g,Arms.rank_read]

omit F in
theorem findNeed {n j e : Nat} (hj : j<(chart n).size) (he : e<2) :
    found n (Dense.Shell.need n j e)=some (j,e) := by
  have a := admitted n (valid_J n ((chart n).valid j hj)) he
  rw [found,Dense.Shell.need,Arms.read_rank a.1,a.2,Option.map_some]
  dsimp only
  rw [twice,(chart n).rank_read _ hj]

def soFar (K : Type) [Lean.Grind.Ring K] (n x r : Nat) : List (Port.Edge K) :=
  match found n x with
  | none => []
  | some (j,e) => if j<r then [⟨0,j,Collector.signed e 1,0⟩] else []

omit F in
theorem farStep (K : Type) [Lean.Grind.Ring K] {n x j : Nat}
    (hx : x<6*(chart n).size) (hj : j<(chart n).size) :
    soFar K n x (j+1) =
      if x=Dense.Shell.need n j 0 then [⟨0,j,1,0⟩] else
      if x=Dense.Shell.need n j 1 then [⟨0,j,-1,0⟩] else soFar K n x j := by
  by_cases e : x=Dense.Shell.need n j 0
  · rw [ite_eq_left e,soFar,e,findNeed hj (by decide : 0<2)]
    simp [Collector.signed]
  rw [ite_eq_right e]
  by_cases f : x=Dense.Shell.need n j 1
  · rw [ite_eq_left f,soFar,f,findNeed hj (by decide : 1<2)]
    simp [Collector.signed]
  rw [ite_eq_right f,soFar,soFar]
  cases h : found n x with
  | none => rfl
  | some p =>
    obtain ⟨r,t⟩ := p
    obtain ⟨_,ht,hh⟩ := validFound hx h
    have ne : r≠j := by
      intro u
      subst r
      rcases (show t=0 ∨ t=1 by omega) with w|w
      · subst t;exact e hh.symm
      · subst t;exact f hh.symm
    simp only [show (r<j+1)=(r<j) by apply propext;omega]

theorem farEnd {n x : Nat} (_h : x<6*(chart n).size) :
    soFar F.K n x (chart n).size=entrance n x := by
  unfold soFar found entrance
  cases e : Dense.Shell.inverse n (Arms.read n x) with
  | none => rfl
  | some z =>
    obtain ⟨v,t⟩ := z
    simp only [Option.map_some,ite_eq_left (Fin.isLt ((chart n).rank (J n v)))]

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Dense.Shell
omit F in
theorem farEmpty (K : Type) [Lean.Grind.Ring K] (n x : Nat) :
    soFar K n x 0=[] := by
  rw [soFar];split <;> simp

theorem Space.entrance (a : Space b n) (X : b.PolyWord x)
    (ok : ∀ i,x i<6*(chart (n i)).size) :
    b.Computes edgesTy (fun i=>edges (Dense.Shell.entrance (n i) (x i))) := by
  let l i := (chart (n i)).size
  let v i j := edges (soFar F.K (n i) (x i) j)
  refine (Bench.loop (t:=edgesTy) a.volume v ?_ ?_).congr (fun i=>congrArg edges (farEnd (ok i)))
  · simpa only [v,farEmpty] using (Outer.noEdge (b:=b))
  let c := b.climbs l edgesTy v
  let f := FreeReads.scan b l
  have p : c.PolyReads (b.scan l) id := .select (.climbs _ _ _) Can.second.fst
  have A := a.pull f
  have N := Bench.scanIndex a.volume
  have J := draw p N
  have D := draw (show c.PolyReads b During.i from .climbs _ _ _) X
  have M e (he:e<2) := draw p (A.need N (fun i=>i.hj) e he)
  have value (z:F.K) (Z : c.Computes sc (fun _=>z)) :
      c.Computes edgesTy (fun i=>edges [⟨0,i.j,z,0⟩]) :=
    Active.singleton (t:=edgeTy) edge _ (((Can.wc 0).pair J.dry).pair ((Can.wc 0).pair Z))
  have prev : c.Computes edgesTy (fun i=>v i.i i.j) := Can.second.snd
  refine (eqChoose D (M 0 (by decide)) (value 1 Can.one)
    (eqChoose D (M 1 (by decide)) (value (-1) (PolyCan.neg Can.one)) prev)).congr ?_
  intro i
  simp only [id_eq,v,farStep F.K (ok i.i) i.hj]
  split
  · rfl
  · split <;> rfl
#print axioms Space.entrance

end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer Dense Wrap
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat}
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section

open Dense.Shell
theorem Space.exit (a : Space b n) (lim : Small B b.size)
    (X : OpC b B w x) (Y : OpC b B w y) {z : ι→F.K} (Z : b.Computes sc z) :
    RowsCode b B (fun i=>[Dense.Shell.exit (n i) (z i) (x i) (y i)]) := by
  refine unaryRow lim a.volume (fun _=>⟨rfl,rfl,rfl⟩) ?_
  let d i := (chart (n i)).size
  let c := b.scan d
  have P := a.pull (.scan b d)
  have J := Bench.scanIndex a.volume
  have L : Small (fun i:During d=>B i.i) c.size := lim.reindex During.i
  have N e (he:e<2) := Outer.up L (P.need J (fun i=>i.hj) e he).dry
  have W := Active.lift (Outer.up lim Z) d
  have U := Active.lift Y d
  let r (i:During d) (e : Nat) : Port.Edge F.K := ⟨y i.i,Dense.Shell.need (n i.i) i.j e,z i.i,0⟩
  refine pairEdges (b:=c) (es:=fun i=>[r i 0,r i 1]) L (Active.lift X d) Can.second
    Can.one ?_ (Small.const _ 2) (Can.wc 0)
  refine pairEdges (b:=c) (es:=fun i=>[r i 1]) L U (N 0 (by decide)) W ?_
    (Small.const _ 1) (Can.wc 0)
  exact Active.singleton (t:=edgeTy) edge (fun i=>r i 1) ((U.pair (N 1 (by decide))).pair
    ((Can.wc 0).pair W))

variable {s : ι→Scalars F.K} {v : ∀ i, Supply (n i) (s i).c (k i) 22875}
theorem Input.init (a : Input b B s v) :
    Outer.Enrolled b B (fun i=>Dense.Shell.init (n i)
      (Helper.plain (s i) (n i) (v i)) (Arms.wide (s i) (n i) (v i))) := by
  let p i := Helper.plain (s i) (n i) (v i)
  let u i := Arms.wide (s i) (n i) (v i)
  let d i := (p i).rows.length+1
  let moved i := (u i).place (d i) (d i)
  let r i := Dense.Shell.enter (K:=F.K) (n i)
  have E : RowsCode b B (fun i=>[r i]) := by
    refine unaryRow a.lim a.space.wide (fun _=>⟨rfl,rfl,rfl⟩) ?_
    exact Outer.up (a.lim.reindex During.i) ((a.space.pull (.scan b _)).entrance
      (Bench.scanIndex a.space.wide) (fun i=>i.hj))
  have D : Small b.size d := a.plain.short.add (Small.const _ 1)
  have C : OpC b B w d := (a.plain.len a.lim).wadd (.wc 1) (D.trans a.lim)
  have M : RowsCode b B moved := Shift.place (A:=u) a.lim C C (D.trans a.lim) a.wide.code a.wide.fee
  have H : Small b.size (fun i=>(moved i).length) :=
    a.wide.short.mono fun _=>Nat.le_of_eq (Port.Box.place_length ..)
  have T := Active.append (t:=rowTy) opcode (ys:=fun i=>[r i]) (zs:=moved) a.lim E M
    (Small.const _ 1) H
  refine ⟨Active.append (t:=rowTy) opcode (ys:=fun i=>(p i).rows) (zs:=fun i=>r i::moved i)
    a.lim a.plain.code T a.plain.short (H.add (Small.const _ 1)),?_⟩
  exact (D.add a.wide.short).mono fun i=>Nat.le_of_eq (Dense.Shell.length ..)

theorem Input.finish (a : Input b B s v) :
    RowsCode b B (fun i=>(Dense.Shell.node (s i) (n i) (v i)).box.rows) := by
  let p i := Helper.plain (s i) (n i) (v i)
  let u i := Arms.wide (s i) (n i) (v i)
  let r i := Dense.Shell.init (n i) (p i) (u i)
  let z i := Dense.Shell.exit (n i) (Dense.Shell.gain (s i)) (p i).rows.length (r i).length
  have E := a.space.exit a.lim (a.plain.len a.lim) (a.init.length a.lim).dry (gain s a.half)
  exact Active.append (t:=rowTy) opcode (ys:=r) (zs:=fun i=>[z i]) a.lim a.init.code E
    a.init.short (Small.const _ 1)

theorem runShell : RunShell (F:=F) mode := by
  intro ι b B k n s v lim a K room half code
  exact Input.finish (v:=v) (s:=s) ⟨lim,a,K,room,half,code⟩
#print axioms runShell

end
end HalitZiyaKARTALNative71.DenseCode
end
