prelude
import Submission.HalitZiyaKARTAL_38_ClockDispatchAndReachability
import Submission.HalitZiyaKARTAL_40_DenseShellAndCoefficientLookup




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

def VecC (b : Bench mode ι) (p : ∀ i,Pack (X i)) (f : ∀ i,X i→F.K) : Prop :=
  ∀ ⦃κ : Type⦄ ⦃c : Bench mode κ⦄ ⦃u : κ→ι⦄, c.PolyReads b u →
    ∀ (x : ∀ i,X (u i)), c.PolyWord (fun i=>(p (u i)).put (x i)) →
      c.Computes sc (fun i=>f (u i) (x i))

def Acts (b : Bench mode ι) (p : ∀ i,Pack (X i)) (A : ∀ i, Op F.K (X i)) : Prop :=
  ∀ ⦃κ : Type⦄ ⦃c : Bench mode κ⦄ ⦃u : κ→ι⦄, c.PolyReads b u →
    ∀ (f : ∀ i,X (u i)→F.K), VecC c (fun i=>p (u i)) f →
      ∀ (x : ∀ i,X (u i)), c.PolyWord (fun i=>(p (u i)).put (x i)) →
        c.Computes sc (fun i=>(A (u i)).app (f i) (x i))

theorem VecC.via {f : ∀ i,X i→F.K} (a : VecC b p f) (h : c.PolyReads b u) :
    VecC c (fun i=>p (u i)) (fun i=>f (u i)) := by
  intro _ _ _ r
  exact a (r.next h)

theorem Acts.via (a : Acts b p A) (h : c.PolyReads b u) :
    Acts c (fun i=>p (u i)) (fun i=>A (u i)) := by
  intro _ _ _ r
  exact a (r.next h)

theorem eye (b : Bench mode ι) : b.PolyReads b id := ⟨Can.id,Small.self _⟩

theorem one : Acts b p (fun _=>1) := by
  intro _ _ _ _ f h x y
  simp only [Op.one_apply]
  exact h (eye _) x y

theorem zero : Acts b p (fun _=>0) := by
  intro _ _ _ _ _ _ _ _
  simp only [Op.zero_apply]
  exact Can.zero

theorem Acts.add (a : Acts b p A) (z : Acts b p B) : Acts b p (fun i=>A i+B i) := by
  intro _ _ _ r f h x y
  exact Can.add (a r f h x y) (z r f h x y)

theorem Acts.sub (a : Acts b p A) (z : Acts b p B) : Acts b p (fun i=>A i-B i) := by
  intro _ _ _ r f h x y
  exact Can.sub (a r f h x y) (z r f h x y)

theorem Acts.neg (a : Acts b p A) : Acts b p (fun i=>-A i) := by
  intro _ _ _ r f h x y
  exact PolyCan.neg (a r f h x y)

theorem Acts.mul (a : Acts b p A) (z : Acts b p B) : Acts b p (fun i=>A i*B i) := by
  intro κ c u r f h x y
  refine a r (fun i=>(B (u i)).app (f i)) ?_ x y
  intro _ _ _ g
  exact z (g.next r) _ (h.via g)

theorem scalar {v : ι→F.K} (V : b.Computes sc v) : Acts b p (fun i=>Op.scalar (v i)) := by
  intro κ c u r f h x y
  exact Can.mul (pull r V) (h (eye _) x y)
#print axioms Acts.mul

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

theorem Acts.product (a : Acts b p A) (z : Acts b p B)
    (L : b.PolyWord (fun i=>2^(p i).bits)) :
    Acts b (fun i=>(p i).double) (fun i=>Merge.prod (A i) (B i)) := by
  intro κ c u link f h x y
  have d := draw link L
  have low : c.PolyWord (fun i=>(p (u i)).put (x i).1) :=
    (y.residue d).congr fun i=>Port.mod_at _ ((p (u i)).bound _)
  have top : c.PolyWord (fun i=>(p (u i)).put (x i).2) :=
    (y.div d).congr fun i=>Port.div_at _ ((p (u i)).bound _)
  refine a link (fun i t=>(B (u i)).app (fun s=>f i (t,s)) (x i).2) ?_
    (fun i=>(x i).1) low
  intro ρ g v path r R
  refine z (path.next link) (fun i s=>f (v i) (r i,s)) ?_ (fun i=>(x (v i)).2) (draw path top)
  intro _ _ w read l H
  exact h (read.next path) (fun i=>(r (w i),l i))
    ((H.mul (draw (read.next path) d)).add (draw read R))

theorem Acts.pair (a : Acts b p A) (z : Acts b p B) (c₁ : Acts b p C) (d₁ : Acts b p D)
    (L : b.PolyWord (fun i=>2^(p i).bits)) :
    Acts b (fun i=>Pack.bit.pair (p i)) (fun i=>Merge.Bit.pair (A i) (B i) (C i) (D i)) := by
  intro κ c u link f h x y
  have d := draw link L
  have lo : c.PolyWord (fun i=>(p (u i)).put (x i).2) :=
    (y.residue d).congr fun i=>Port.mod_at _ ((p (u i)).bound _)
  have bit : c.PolyWord (fun i=>(x i).1.toNat) :=
    (y.div d).congr fun i=>Port.div_at _ ((p (u i)).bound _)
  have g (r:Bool) : VecC c (fun i=>p (u i)) (fun i l=>f i (r,l)) := by
    intro ρ q v path s S
    exact h path (fun i=>(r,s i)) (((WordIn.wc r.toNat).mul (draw path d)).add S)
  let w i := (x i).2
  refine (PolyCan.branch bit.dry (Can.add (a link (fun i l=>f i (false,l)) (g false) w lo) (z link (fun i l=>f i (true,l)) (g true) w lo))
    (Can.add (c₁ link (fun i l=>f i (false,l)) (g false) w lo) (d₁ link (fun i l=>f i (true,l)) (g true) w lo))).congr ?_
  intro i
  simp only [Merge.Bit.pair]
  cases (x i).1 <;> rfl

theorem signCode {q : ∀ i,X i→Bool}
    (Q : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
      ∀ (x : ∀ i,X (u i)), c.PolyWord (fun i=>(p (u i)).put (x i)) →
        c.PolyWord (fun i=>(q (u i) (x i)).toNat)) :
    Acts b p (fun i=>Merge.sign (q i)) := by
  intro κ c u link f h x y
  have v := h (eye c) x y
  refine (PolyCan.branch (Q link x y).dry v (PolyCan.neg v)).congr ?_
  intro i
  simp only [Merge.sign,id_eq]
  cases q (u i) (x i) <;> rfl
#print axioms Acts.product
#print axioms Acts.pair
#print axioms signCode

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

variable {r : ∀ i,Forest F.K (t i) (s i) k}

structure Suite (b : Bench mode ι) (r : ∀ i,Forest F.K (t i) (s i) k) : Prop where
  weights : Score.Ready b r
  flags : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    ∀ (x : ∀ i,(r (u i)).X), c.PolyWord (fun i=>(r (u i)).pack.put (x i)) →
      c.PolyWord (fun i=>((r (u i)).p (x i)).toNat)
  act : Acts b (fun i=>(r i).pack) (fun i=>(r i).a)

theorem Suite.twice {q : ∀ i,Forest F.K (t i) (s i) (k+1)} (a : Suite b q) :
    Suite b (fun i=>(q i).double) := by
  refine ⟨a.weights.twice,?_,(((one.add a.act).product (one.add a.act) a.weights.cap).sub one)⟩
  intro κ c u link x y
  have d := draw link a.weights.cap
  have low := a.flags link (fun i=>(x i).1)
    ((y.residue d).congr fun i=>Port.mod_at _ ((q (u i)).pack.bound _))
  have top := a.flags link (fun i=>(x i).2)
    ((y.div d).congr fun i=>Port.div_at _ ((q (u i)).pack.bound _))
  exact Wrap.bx low top

theorem Suite.group {q : ∀ i,Forest F.K (t i) (s i) 8} (a : Suite b q) :
    Suite b (fun i=>eight (q i)) :=
  a.twice.twice.twice.twice.twice.twice.twice.twice

theorem Suite.read (a : Suite b r) (path : c.PolyReads b u)
    (x : ∀ i,(r (u i)).X) (X : c.PolyWord (fun i=>(r (u i)).pack.put (x i))) :
    c.PolyWord (fun i=>(r (u i)).w (x i)) :=
  (a.weights.read path X (fun _=>Pack.bound _ _)).congr fun _=>by rw [Score.word,Pack.left]

def levelRead {v w l : Nat} (r : Forest F.K v w l) :=
  r.meter.read r.w (fun x=>(r.bits x).count true) v r.pos

theorem Suite.strip (a : Suite b r) (T : b.PolyWord t) :
    Acts b (fun i=>(r i).pack) (fun i=>(levelRead (r i)).strip (t i) (r i).a) := by
  intro κ c u link f h x y
  let v i z := if (r (u i)).w (x i)<(r (u i)).w z+2*t (u i) then f i z else (0:F.K)
  refine a.act link v ?_ x y
  intro ρ d g path l L
  have S := draw path (a.read link x y)
  have M := a.read (path.next link) l L
  have E := S.cmp (M.add ((WordIn.wc 2).mul (draw (path.next link) T)))
  refine (PolyCan.branch E.dry Can.zero (h path l L)).congr ?_
  intro i
  simp only [v]
  split <;> rfl

theorem seed : Suite b (fun _=>Forest.seed (K:=F.K)) := by
  refine ⟨Score.Ready.seed,?_,?_⟩
  · intro _ _ _ _ _ y
    exact y
  intro κ c u link f h x y
  have V := h (eye c) (fun _=>false) (.wc 0)
  refine (PolyCan.branch y.dry Can.zero V).congr ?_
  intro i
  change (if (x i).toNat=0 then (0:F.K) else f i false) =
    ((Merge.Block.lower (1:F.K)-1).app (f i) (x i))
  have Z (z : Bool) (g:Bool→F.K) : (if z.toNat=0 then (0:F.K) else g false) =
      ((Merge.Block.lower (1:F.K)-1).app g z) := by
    rw [Op.sub_apply,Op.one_apply]
    cases z <;> simp [Merge.Block.lower,Merge.Block.mat] <;> grind
  exact Z _ _
#print axioms Suite.group
#print axioms Suite.strip
#print axioms seed

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

theorem center (x : Acts b p A) (y : Acts b p B) (z : Acts b p C) :
    Acts b p (fun i=>Merge.positiveCenter (A i) (B i) (C i)) :=
  ((one.sub x).mul (z.sub (x.mul y))).mul (one.sub y)

theorem select {l : ι→Bool} (h : b.PolyWord (fun i=>(l i).toNat))
    (a : Acts b p A) (z : Acts b p B) : Acts b p (fun i=>if l i then A i else B i) := by
  intro κ c u link f v x y
  refine (PolyCan.branch (draw link h).dry (z link f v x y) (a link f v x y)).congr ?_
  intro i
  cases e : l (u i) <;> simp only [e] <;> rfl

variable {r : ∀ i,Forest F.K (t i) (s i) 0} {a : F.K}
theorem Suite.branch (e : a+a=1) {l : ι→Bool}
    (p : Suite b r) (h : b.PolyWord (fun i=>(l i).toNat)) (q : b.PolyWord t)
    (V : b.Computes sc (fun _=>a)) : Suite b (fun i=>(r i).branch e (l i)) := by
  refine ⟨p.weights.branch e h q,?_,?_⟩
  · intro κ c u link x y
    have d := draw link p.weights.cap
    have lo : c.PolyWord (fun i=>(r (u i)).pack.put (x i).2) :=
      (y.residue d).congr fun i=>Port.mod_at _ ((r (u i)).pack.bound _)
    have bit : c.PolyWord (fun i=>(x i).1.toNat) :=
      (y.div d).congr fun i=>Port.div_at _ ((r (u i)).pack.bound _)
    have H := p.flags link (fun i=>(x i).2) lo
    refine (DenseCode.chooseZero (draw link h) (Wrap.bx bit H) bit).congr ?_
    intro i
    simp only [Forest.branch]
    cases l (u i) <;> rfl
  · have L := p.strip q
    have U := p.act.sub L
    have S := signCode (q:=fun i=>(r i).p) (p:=fun i=>(r i).pack) (b:=b) p.flags
    have M := L.mul (scalar V)
    have d := p.weights.cap
    have P := M.pair M M.neg M.neg d
    have Q := M.pair M.neg M M.neg d
    have R := U.pair zero zero ((S.mul U).mul S) d
    exact select h (zero.pair zero L zero d) (center P Q R)
#print axioms Suite.branch

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

variable {r : ∀ i,Forest F.K (t i) (s i) k}
abbrev matrixTy := Ty.a (.a sc)
abbrev stateTy := Ty.p (.a w) (.p (.a w) matrixTy)
def phase {v w l : Nat} (r : Forest F.K v w l) (x:Nat) := (r.p (r.pack.get x)).toNat
def coeff {v w l : Nat} (r : Forest F.K v w l) (y x:Nat) :=
  r.pack.entry r.a x (r.pack.get y)
def matrix {v w l : Nat} (r : Forest F.K v w l) : matrixTy.Cell :=
  Tape.tab (2^r.pack.bits) (fun j=>Tape.tab (2^r.pack.bits) (coeff r j))
def state {v w l : Nat} (r : Forest F.K v w l) : stateTy.Cell :=
  (Score.bank r,Tape.tab (2^r.pack.bits) (phase r),matrix r)

theorem Suite.entry {m n : κ→Nat} (a : Suite b r) (path : c.PolyReads b u) (M : c.PolyWord m)
    (N : c.PolyWord n) (hn : ∀ i,n i<2^(r (u i)).pack.bits) :
    c.Computes sc (fun i=>coeff (r (u i)) (n i) (m i)) := by
  refine a.act path (fun i x=>if (r (u i)).pack.put x=m i then 1 else 0) ?_
    (fun i=>(r (u i)).pack.get (n i)) (N.congr fun i=>((r (u i)).pack.right _ (hn i)).symm)
  intro ρ g v read x y
  exact DenseCode.eqChoose y (draw read M) Can.one Can.zero

theorem Suite.table (a : Suite b r) : b.Computes stateTy (fun i=>state (r i)) := by
  let d i := 2^(r i).pack.bits
  have L := a.weights.cap
  have Y := Bench.scanIndex L
  have f := PolyReads.scan b d
  refine a.weights.tab.pair (Can.pair ?_ ?_)
  · refine Bench.tab (t:=w) L (fun i=>phase (r i)) ?_
    exact (a.flags f (fun j=>(r j.i).pack.get j.j)
      (Y.congr fun j=>((r j.i).pack.right _ j.hj).symm)).dry
  · refine Bench.tab (t:=.a sc) L (fun i j=>Tape.tab (d i) (coeff (r i) j)) ?_
    have E := draw f L
    refine Bench.tab (t:=sc) E (fun j=>coeff (r j.i) j.j) ?_
    let g := PolyReads.scan (b.scan d) (fun j=>d j.i)
    exact a.entry (g.next f) (Bench.scanIndex E) (draw g Y) (fun i=>i.i.hj)
#print axioms Suite.table

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

variable {r : ∀ i,Forest F.K (t i) (s i) k}
theorem readMatrix (L : b.PolyWord (fun i=>2^(r i).pack.bits))
    (M : b.Computes matrixTy (fun i=>matrix (r i)))
    (f : ∀ i,(r i).X→F.K) (tf : VecC b (fun i=>(r i).pack) f)
    (x : ∀ i,(r i).X) (Y : b.PolyWord (fun i=>(r i).pack.put (x i))) :
    b.Computes sc (fun i=>(r i).a.app (f i) (x i)) := by
  have row : b.Computes (.a sc) (fun i=>Tape.tab (2^(r i).pack.bits)
      (fun j=>(r i).pack.entry (r i).a j (x i))) := by
    refine (M.look Y.dry).congr ?_
    intro i
    simp only [matrix,Tape.look_tab,ite_eq_left ((r i).pack.bound _)]
    exact congrArg (Tape.tab _) (funext fun j=>by rw [coeff,Pack.left])
  let d i := 2^(r i).pack.bits
  let v i := (r i).pack.row (r i).a (f i) (x i)
  refine (Bench.loop (t:=sc) L v Can.zero ?_).congr (fun i=>(r i).pack.eval _ (r i).valid.2.1 _ _)
  let c := b.climbs d sc v
  have p : c.PolyReads b During.i := .climbs _ _ _
  have J : c.PolyWord During.j := Bench.climbIndex (t:=sc) L v
  have value := tf p (fun j=>(r j.i).pack.get j.j)
    (J.congr fun j=>((r j.i).pack.right _ j.hj).symm)
  have A : c.Computes sc (fun j=>(r j.i).pack.entry (r j.i).a j.j (x j.i)) :=
    ((pull p row).look J.dry).congr fun j=>by rw [Tape.look_tab,ite_eq_left j.hj]
  exact Can.add Can.second.snd (Can.mul A value)

theorem load (z : b.Computes stateTy (fun i=>state (r i)))
    (size : b.PolyWord (fun i=>2^(r i).pack.bits))
    (bound : Small b.size n) (lim : ∀ i,(r i).Below (n i)) : Suite b r := by
  refine ⟨Score.Ready.load z.fst size bound lim,?_,?_⟩
  · intro κ c u link x y
    refine ⟨((pull link z.snd.fst).look y.dry).congr ?_,(Small.const _ 1).mono ?_⟩
    · intro i
      change (Tape.tab _ (phase (r (u i)))).look _ _=_
      rw [Tape.look_tab,ite_eq_left ((r (u i)).pack.bound (x i)),phase,Pack.left]
    · intro i
      cases (r (u i)).p (x i) <;> decide
  · intro κ c u link f h x y
    exact readMatrix (r:=fun i=>r (u i)) (draw link size) (pull link z.snd.snd) f h x y
#print axioms load

end
end HalitZiyaKARTALNative71.Trees
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact Graph
namespace HalitZiyaKARTALNative71.Trees
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 512
noncomputable section
variable {X : ι→Type} {p : ∀ i,Pack (X i)}
    {A B C D : ∀ i,Op F.K (X i)}

open Score
variable {a : F.K} {l : ι→Nat→Bool}

theorem carry {p q p' q' : Nat} {r : Forest F.K p q 8} {r' : Forest F.K p' q' 8}
    (ht : p=p') (hs : q=q') (h : HEq r' r) : state r=state r' := by
  subst p' q'
  rw [eq_of_heq h]

theorem advance (e : a+a=1) (l : Nat→Bool) (j : Nat) :
    state ((eight (Forest.tree e l j)).branch e (l (j+1))) = state (Forest.tree e l (j+1)) := by
  rw [Forest.tree]
  refine carry (by rw [Nat.pow_succ,Nat.mul_comm]) (by omega) ?_
  exact HEq.trans (Forest.back _ _) (HEq.trans (Forest.back _ _) (Forest.back _ _))

theorem tower (e : a+a=1) (U : b.Computes sc (fun _=>a))
    (M : b.PolyWord m)
    (wide : b.PolyWord (fun i=>2^(8*m i)))
    (sz : Small b.size (fun i=>2^treeWord (m i)))
    (V : b.Computes (.a w) (fun i=>Tape.tab (m i) (fun j=>(l i (j+1)).toNat))) :
    Suite b (fun i=>Forest.tree e (l i) (m i)) := by
  have d : b.PolyWord (fun i=>treeWord (m i)) :=
    (((WordIn.wc 256).mul wide).sub (.wc 1)).div (.wc 255)
  refine load (n:=fun i=>2^(8*m i)) ?_
    ((d.pow2 sz).congr (fun _=>by rw [treeBits])) wide.small
    (fun i=>Score.below e (l i) (m i))
  let stack i j := state (Forest.tree e (l i) j)
  refine Bench.loop (t:=stateTy) M stack seed.table ?_
  let T := b.climbs m stateTy stack
  have J : T.PolyWord (fun j=>j.j) := Bench.climbIndex (t:=stateTy) M stack
  have S := FreeReads.climbs (t:=stateTy) b m stack
  have bit : T.PolyWord (fun j=>(l j.i (j.j+1)).toNat) :=
    ⟨((PolyMoves.transfer V S).look J.dry).congr (fun j=>by
        rw [Tape.look_tab,ite_eq_left j.hj]),
      (Small.const _ 1).mono fun j=>by cases l j.i (j.j+1) <;> decide⟩
  have max8 : Small T.size (fun j=>2^(8*j.j)) :=
    (wide.small.reindex During.i).mono fun j=>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt j.hj))
  have p8 := ((WordIn.wc 8).mul J).pow2 max8
  have prev : T.PolyWord (fun i=>treeWord i.j) :=
    (((WordIn.wc 256).mul p8).sub (.wc 1)).div (.wc 255)
  have cap := prev.pow2 ((sz.reindex During.i).mono fun j=>
    Nat.pow_le_pow_right (by decide) (treeMono (Nat.le_of_lt j.hj)))
  have read : Suite T (fun j=>Forest.tree e (l j.i) j.j) :=
    load (n:=fun j=>2^(8*j.j))
      (PolyMoves.token (t:=stateTy) b m b.size stack)
      (cap.congr (fun _=>by rw [treeBits])) max8 (fun j=>Score.below e (l j.i) j.j)
  have p := J.pow2 (max8.mono fun j=>Nat.pow_le_pow_right (by decide) (by omega))
  have C := PolyMoves.transfer U S
  exact (read.group.branch e bit p C).table.congr
    fun j=>advance e (l j.i) j.j
#print axioms tower

end
end HalitZiyaKARTALNative71.Trees
end


section
namespace EntryClock.Instance.Mid.Validation
open Patch Patch.Clock Patch.Clock.Record PhaseClock Shared
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

theorem allPush (b lim i c t : Nat) (rs : List Nat) (r : Nat) :
    all b lim i c t (rs++[r]) ↔ all b lim i c t rs ∧
      test b lim i (c+Patch.flags (rs.map (fragment b))) (t+rs.length*(64*b)) r := by
  induction rs generalizing c t with
  | nil=>simp [all,Patch.flags]
  | cons u us ih=>
    have count : c+Patch.flags ((u::us).map (fragment b)) =
        c+(fragment b u).isSome.toNat+Patch.flags (us.map (fragment b)) := by
      rw [List.map_cons]
      cases fragment b u <;>
        simp only [Patch.flags,Option.isSome_none,Option.isSome_some,
          Bool.toNat_false,Bool.toNat_true] <;> omega
    have tick : t+(u::us).length*(64*b)=t+64*b+us.length*(64*b) := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    rw [count,tick,List.cons_append,all,all,ih,and_assoc]

variable {q : Plan}
def tested (d : Deck q) (f k : Nat) :=
  all q.b (Shared.ticks q) f 0 0 (d.data.take k)

theorem testedStep (d : Deck q) (f k : Nat) (lt : k<q.B) :
    tested d f (k+1) ↔ tested d f k ∧
      test q.b (Shared.ticks q) f (d.tally k).val (k*(64*q.b)) (d.chosen ⟨k,lt⟩).val := by
  have h : k<d.data.length := by rw [d.size];exact lt
  unfold tested
  rw [List.take_succ_eq_append_getElem h,allPush,List.length_take,
    Nat.min_eq_left (Nat.le_of_lt h),Nat.zero_add,Nat.zero_add]
  rfl

theorem testedEnd (d : Deck q) (f : Nat) :
    tested d f q.B ↔ all q.b (Shared.ticks q) f 0 0 d.data := by
  unfold tested
  rw [List.take_of_length_le (Nat.le_of_eq d.size)]

theorem tallyStep (q : Plan) (j k : Nat) (lt : k<q.B) :
    let d := deckAtWord q j
    let r := j/(R q)^k%R q
    (d.tally (k+1)).val=(d.tally k).val+(1-(if r<Y q then 1 else 0)) := by
  intro d r
  have read : (d.chosen ⟨k,lt⟩).val=r := deckWord q j _ lt
  have a := d.recount ⟨k,lt⟩
  rw [read,fragmentWord] at a
  by_cases h : r<Y q
  · rw [ite_eq_left h] at *
    exact a
  · rw [ite_eq_right h] at *
    exact a

#print axioms allPush
#print axioms testedStep
#print axioms testedEnd
#print axioms tallyStep
end EntryClock.Instance.Mid.Validation
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Mid EntryClock.Instance.Mid.Validation
open Patch.Clock Patch.Clock.Record PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {j f : ι→Nat} {q : ι→Plan}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
noncomputable section

theorem Meta.allCode (a : Meta b q) (A : b.PolyWord f) (J : b.PolyWord j) :
    Tests b (fun i=>Validation.all (q i).b (Shared.ticks (q i)) (f i) 0 0
      (deckAtWord (q i) (j i)).data) := by
  let d i := deckAtWord (q i) (j i)
  let n i := (q i).B
  let data i k := ((d i |>.tally k).val,truth (tested (d i) (f i) k))
  have out : b.Computes (p w w) (fun i=>data i (n i)) := by
    refine Bench.loop (t:=p w w) a.blocks data ?_ ?_
    · refine ((Can.wc 0).pair (Can.wc 1)).congr ?_
      intro i
      simp [data,tested,Deck.tally,Patch.flags,Validation.all,truth]
    let c := b.climbs n (p w w) data
    have p₀ : c.PolyReads b During.i := .climbs _ _ _
    have z := a.via p₀
    have K : c.PolyWord During.j := climbIndex (t:=p w w) a.blocks data
    have rank := z.rank (draw p₀ J) K During.hj
    have acc : c.Computes (p w w) (fun i=>data i.i i.j) := Can.second.snd
    let m (i : During n) := ((d i.i).tally i.j).val
    have e (i : During n) : m i ≤ (q i.i).B := Nat.le_of_lt_succ ((d i.i).tally i.j).isLt
    have C : c.PolyWord m := ⟨acc.fst,z.blocks.small.mono e⟩
    have T := K.mul ((WordIn.wc 64).mul z.value)
    have h := z.testCode (draw p₀ A) C e T rank (fun i=>Nat.mod_lt _ (hasRank _))
    have prev : Tests c (fun i=>tested (d i.i) (f i.i) i.j) := .fromCode acc.snd
    have next : Tests c (fun i=>tested (d i.i) (f i.i) (i.j+1)) := by
      refine (prev.both h).congr ?_
      intro i
      have read : ((d i.i).chosen ⟨i.j,i.hj⟩).val =
          j i.i/(R (q i.i))^i.j%R (q i.i) := deckWord _ _ _ i.hj
      have step := testedStep (d i.i) (f i.i) i.j i.hj
      rw [read] at step
      exact step.symm
    have count := C.add ((WordIn.wc 1).sub (rank.cmp z.y))
    exact (count.dry.pair (WordIn.dry next)).congr
      fun i=>Prod.ext (tallyStep (q i.i) (j i.i) i.j i.hj).symm rfl
  have allDone : Tests b (fun i=>tested (d i) (f i) (n i)) := .fromCode out.snd
  exact allDone.congr fun _=>testedEnd ..

theorem Meta.verifier (a : Meta b q) : Verifier b q := by
  intro j f J A
  have flags := (a.decoder J).1
  have count := (Tests.eq flags (.wc 0)).either (Tests.le a.threshold flags)
  have h : Tests b (fun i=>let z:=deckAtWord (q i) (j i)
    guardWord (f i) (visibleDest z) z = true) :=
    (count.both (a.allCode A J)).congr fun _=>(guardIff ..).symm
  refine WordIn.congr h ?_
  intro i
  dsimp only
  cases guardWord (f i) (visibleDest (deckAtWord (q i) (j i))) (deckAtWord (q i) (j i))
    <;> simp [truth]

theorem checkAll (mode : Bool) : CheckAll (F:=F) mode := by
  intro ι b q a
  exact a.verifier

#print axioms Meta.allCode
#print axioms Meta.verifier
#print axioms checkAll
end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue]
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit
open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem fromPackets (program : ∀ mode,PacketPrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromPacketPrograms Gate.checkAll program

#print axioms fromPackets
end Emit
end
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Stamp
open PhaseClock Shared HalitZiyaKARTALNative71 Graph Graph.Signed
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
variable (q : Plan) (back : Bool)

theorem pixelOrder (j : Nat) (h : j<(pixels q).length) :
    ((pixels q)[j]).1.val=j/R q ∧ ((pixels q)[j]).2.val=j%R q := by
  unfold pixels spread
  rw [Planner.readFlat _ _ (fun _=>by rw [List.length_map,List.length_finRange]) (hasRank q) j h]
  rw [List.getElem_map,List.getElem_finRange,List.getElem_finRange]
  exact ⟨rfl,rfl⟩

def cursorCount := if back then 1 else C q

theorem cursorCountPos : 0<cursorCount q back := by
  cases back
  · exact Nat.two_pow_pos _
  · exact Nat.zero_lt_one

theorem cursorCountEq : (cursors q back).length=cursorCount q back := by
  cases back <;> simp [cursorCount,cursors]

theorem cursorOrder (j : Nat) (h : j<(cursors q back).length) :
    ((cursors q back)[j]).val=j := by
  cases back
  · simp [cursors]
  · have e : j=0 := by simp [cursors] at h;exact h
    subst j
    rfl

theorem sliceOrder (j : Nat) (h : j<(slices q back).length) :
    ((slices q back)[j]).1.val=j/cursorCount q back ∧
    ((slices q back)[j]).2.val=j%cursorCount q back := by
  unfold slices spread
  rw [Planner.readFlat _ _ (fun _=>by rw [List.length_map,cursorCountEq])
    (cursorCountPos q back) j h]
  rw [List.getElem_map,List.getElem_finRange]
  exact ⟨rfl,cursorOrder ..⟩

theorem pairOrder (j : Nat) (h : j<(pairIndex q back).length) :
    ((pairIndex q back)[j]).1.toNat=1-j%2 ∧
    ((pairIndex q back)[j]).2.1.val=j/2/cursorCount q back ∧
    ((pairIndex q back)[j]).2.2.val=j/2%cursorCount q back := by
  have small : j/2<(slices q back).length := by
    rw [twoCount] at h
    rw [sliceCount]
    omega
  have f := sliceOrder q back _ small
  unfold pairIndex
  rw [Planner.readFlat (slices q back) (fun a=>[(true,a),(false,a)]) (fun _=>rfl) (by decide : 0<2) j h]
  rcases Nat.mod_two_eq_zero_or_one j with e|e
  · simp only [e,List.getElem_cons_zero]
    exact ⟨rfl,f⟩
  · simp only [e,List.getElem_cons_succ,List.getElem_cons_zero]
    exact ⟨rfl,f⟩

#print axioms pixelOrder
#print axioms cursorCountPos
#print axioms cursorCountEq
#print axioms cursorOrder
#print axioms sliceOrder
#print axioms pairOrder
end EntryClock.Instance.Stamp
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Stamp
open PhaseClock Shared
namespace HalitZiyaKARTALNative71.Gate.Meta
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {q : ι→Plan}
set_option maxHeartbeats 720000
set_option maxRecDepth 3300
noncomputable section
variable (a : Meta b q)
include a

theorem pairSize (back : Bool) :
    b.PolyWord (fun i=>(pairIndex (q i) back).length) := by
  have C : b.PolyWord (fun i=>cursorCount (q i) back) := by
    cases back
    · exact a.cursorSize
    · exact .wc 1
  exact (((a.blocks.add (.wc 1)).mul C).mul (.wc 2)).congr (fun _=>(twoCount ..).symm)

theorem pairCode (back : Bool) {k : ι→Nat} (K : b.PolyWord k)
    (h : ∀i,k i<(pairIndex (q i) back).length) :
    let p i := (pairIndex (q i) back)[k i]'(h i)
    b.PolyWord (fun i=>(p i).1.toNat) ∧ b.PolyWord (fun i=>(p i).2.1.val) ∧
      b.PolyWord (fun i=>(p i).2.2.val) := by
  have C : b.PolyWord (fun i=>cursorCount (q i) back) := by
    cases back
    · exact a.cursorSize
    · exact .wc 1
  have e i := pairOrder _ _ _ (h i)
  exact ⟨((WordIn.wc 1).sub (K.residue (.wc 2))).congr (fun i=>(e i).1.symm),
    ((K.div (.wc 2)).div C).congr (fun i=>(e i).2.1.symm),
    ((K.div (.wc 2)).residue C).congr (fun i=>(e i).2.2.symm)⟩

theorem pixelSize : b.PolyWord (fun i=>(pixels (q i)).length) :=
  (a.y.mul a.r).congr (fun _=>(pixelCount ..).symm)

theorem pixelCode {k : ι→Nat} (K : b.PolyWord k) (h : ∀i,k i<(pixels (q i)).length) :
    let p i := (pixels (q i))[k i]'(h i)
    b.PolyWord (fun i=>(p i).1.val) ∧ b.PolyWord (fun i=>(p i).2.val) := by
  have e i := pixelOrder _ _ (h i)
  exact ⟨(K.div a.r).congr (fun i=>(e i).1.symm),
    (K.residue a.r).congr (fun i=>(e i).2.symm)⟩

theorem pinCode (d : ∀ i,Capped (q i).D (4*(q i).b+1)) (j : ∀ i,Fin (q i).B)
    (high : ι→Bool) (s : ∀ i,SliceId (q i)) (x : ∀ i,Pixel (q i))
    (J : b.PolyWord (fun i=>(j i).val)) (H : b.PolyWord (fun i=>(high i).toNat))
    (A : b.PolyWord (fun i=>(s i).1.val)) (U : b.PolyWord (fun i=>(s i).2.val))
    (Y : b.PolyWord (fun i=>(x i).1.val)) (R : b.PolyWord (fun i=>(x i).2.val)) :
    b.PolyWord (fun i=>(pin (q i) (j i) (d i) (high i) (s i) (x i)).val) := by
  have T : b.PolyWord (fun i=>(patch (q i) (j i)).val) :=
    (J.mul ((WordIn.wc 64).mul a.value)).add J
  let old (i : ι) : Tag (q i) := ((s i).2,(s i).1,(x i).1,(x i).2)
  let new (i : ι) : Tag (q i) := ((s i).2,newTail ((old i).2) (x i).1 (x i).2)
  have lo := a.tagIndex d old T U A Y R
  have B : b.PolyWord (fun i=>(new i).2.1.val) := by
    refine ((A.add ((WordIn.wc 1).sub (R.cmp a.y))).minimum a.blocks).congr ?_
    intro i
    dsimp only [new,newTail,old]
    rw [Mid.fragmentWord]
    by_cases h : (x i).2.val<Shared.Y (q i)
    · rw [ite_eq_left h,ite_eq_left h];rfl
    · rw [ite_eq_right h,ite_eq_right h];rfl
  have hi := a.tagIndex d new (T.add (.wc 1)) U B Y R
  refine ⟨(PolyCan.branch H.dry lo.dry hi.dry).congr ?_,a.poolCode.small.mono fun _=>Nat.le_of_lt (Fin.isLt _)⟩
  intro i
  cases high i <;> rfl

#print axioms pairSize
#print axioms pairCode
#print axioms pixelSize
#print axioms pixelCode
#print axioms pinCode
end
end HalitZiyaKARTALNative71.Gate.Meta
end


section
namespace EntryClock.Instance.Stamp
open Lean.Grind Graph.Signed PhaseClock Shared
set_option maxHeartbeats 720000
set_option maxRecDepth 3200
variable (q : Plan) {X : Type} (D : Codec X)
    (j : Fin q.B) (u v : Fin (R q))
    {K : Type} [CommRing K]
set_option quotPrecheck false
local notation "G" => Codec.pair (rankChart q) D

def readFeed (r : Digits q) : Port.Box.Feed K (G).size where
  weight i :=
    let x := (G).read i
    match r with | none => 1 | some z => if x.1 j=z.2 then 1 else 0
  rank i :=
    let x := (G).read i
    ((G).rank ((match r with | none => x.1 | some z => Shared.update x.1 j z.1),x.2)).val
  safe _ _ := ((G).rank _).isLt

theorem changeRank (r : Ranks q) :
    ((rankChart q).rank (Shared.update r j u)).val + (r j).val * R q ^ j.val =
      ((rankChart q).rank r).val + u.val * R q ^ j.val := by
  have eq := Sheet.changeSlot (rankDigits q) ⟨0,hasRank q⟩
    (fillRank q r) (fillRank q (Shared.update r j u)) j.val j.isLt (by
      intro k h
      unfold fillRank
      split
      · rename_i lt
        have neq : (⟨k,lt⟩ : Fin q.B)≠j := fun e=>h (congrArg Fin.val e)
        rw [Shared.update,ite_eq_right neq]
      · rfl)
  have e (x : Ranks q) : fillRank q x j.val=x j := dite_eq_left j.isLt
  rw [e,e,show Shared.update r j u j=u by simp [Shared.update]] at eq
  exact eq

theorem feedOff (i : Nat) (h : i<(G).size) :
    (readFeed (K:=K) q D j none).rank i=i := (G).rank_read i h

theorem feedOn (i : Nat) (h : i<(G).size) :
    let a := i/D.size
    let z := a/R q^j.val%R q
    (readFeed (K:=K) q D j (some (u,v))).rank i =
      (a+u.val*R q^j.val-z*R q^j.val)*D.size + i%D.size := by
  intro a z
  let r := (rankChart q).read a
  have e : ((rankChart q).rank r).val = a := (rankChart q).rank_read _
    ((Nat.div_lt_iff_lt_mul D.pos).mpr h)
  have t := changeRank q j u r
  rw [e,show (r j).val=z from HalitZiyaKARTALNative71.Duet.rankDigit _ _ _ j.isLt] at t
  change ((rankChart q).rank (Shared.update r j u)).val*D.size +
    (D.rank (D.read (i%D.size))).val=_
  rw [Nat.eq_sub_of_add_eq t,D.rank_read _ (Nat.mod_lt _ D.pos)]

theorem feedWeight (i : Nat) :
    (readFeed (K:=K) q D j (some (u,v))).weight i =
      if i/D.size/R q^j.val%R q = v.val then 1 else 0 := by
  change (if (rankChart q).read (i/D.size) j=v then (1:K) else 0)=_
  rw [←HalitZiyaKARTALNative71.Duet.rankDigit _ _ _ j.isLt];simp only [Fin.ext_iff]

#print axioms changeRank
#print axioms feedOff
#print axioms feedOn
#print axioms feedWeight
end EntryClock.Instance.Stamp
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Stamp
open PhaseClock Shared Graph.Signed
namespace HalitZiyaKARTALNative71.Gate.Meta
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {q : ι→Plan}
  {X : ι→Type}
set_option maxHeartbeats 240000
set_option maxRecDepth 3800
noncomputable section
variable (a : Meta b q) (D : ∀ i,Codec (X i)) (j : ∀ i,Fin (q i).B)
    (high : ι→Bool) (u v : ∀ i,Fin (R (q i)))
set_option quotPrecheck false
local notation "W" => fun i=>(rankChart (q i)).size*(D i).size
include a

theorem readCode (M : b.PolyWord (W)) (S : b.PolyWord (fun i=>(D i).size))
    (J : b.PolyWord (fun i=>(j i).val)) (H : b.PolyWord (fun i=>(high i).toNat))
    (U : b.PolyWord (fun i=>(u i).val)) (V : b.PolyWord (fun i=>(v i).val)) :
    Duet.FeedCode (m:=(W)) b (fun i=>readFeed (K:=F.K) (q i) (D i) (j i)
      (if high i then some (u i,v i) else none)) := by
  have lim : Small b.size (fun i=>R (q i)^(j i).val) :=
    a.cap.mono fun i=>Nat.pow_le_pow_right (hasRank _) (Nat.le_of_lt (j i).isLt)
  have pow : b.PolyWord (fun i=>R (q i)^(j i).val) :=
    ⟨Shell.power (.self _) a.r.dry (fun _=>hasRank _) J.dry J.small lim,lim⟩
  have p : (b.scan (W)).PolyReads b During.i := .scan _ _
  have I : (b.scan (W)).PolyWord During.j := scanIndex M
  have w := draw p S
  have q₀ := I.div w
  have z := (a.via p).rank q₀ (draw p J) (fun i=>(j i.i).isLt)
  have idx := ((((q₀.add (draw p (U.mul pow))).sub (z.mul (draw p pow))).mul w).add
    (I.residue w))
  have pick := draw p H
  refine ⟨(PolyCan.branch pick.dry I.dry idx.dry).congr ?_,?_⟩
  · intro i
    dsimp only
    cases high i.i
    · exact (feedOff (K:=F.K) (q i.i) (D i.i) (j i.i) i.j i.hj).symm
    · exact (feedOn (K:=F.K) (q i.i) (D i.i) (j i.i) (u i.i) (v i.i) i.j i.hj).symm
  have eq := Tests.eq z (draw p V)
  have wt := PolyCan.branch (t:=sc) (WordIn.dry eq) Can.zero Can.one
  refine (PolyCan.branch pick.dry Can.one wt).congr ?_
  intro i
  dsimp only
  cases high i.i
  · rfl
  · change _ = (readFeed (K:=F.K) (q i.i) (D i.i) (j i.i) (some (u i.i,v i.i))).weight i.j
    rw [feedWeight]
    by_cases h : i.j/(D i.i).size/R (q i.i)^(j i.i).val%R (q i.i)=(v i.i).val <;>
      simp [truth,h]

theorem unitsCode (back : Bool) (x : ∀ i,Pixel (q i)) (M : b.PolyWord (W))
    (S : b.PolyWord (fun i=>(D i).size))
    (J : b.PolyWord (fun i=>(j i).val)) (H : b.PolyWord (fun i=>(high i).toNat))
    (Y : b.PolyWord (fun i=>(x i).1.val)) (R : b.PolyWord (fun i=>(x i).2.val)) :
    Duet.FeedCode (m:=(W)) b (fun i=>readFeed (K:=F.K) (q i) (D i) (j i)
      (Stamp.units (q i) back (high i) (x i))) := by
  cases back
  · exact a.readCode D j high (fun i=>embedRank (q i) (x i).1) (fun i=>(x i).2) M S J H Y R
  · exact a.readCode D j high (fun i=>(x i).2) (fun i=>embedRank (q i) (x i).1) M S J H R Y

#print axioms readCode
#print axioms unitsCode
end
end HalitZiyaKARTALNative71.Gate.Meta
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Port.Box
namespace HalitZiyaKARTALNative71.Duet.Blend
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {A : ι→Type}
    {B k m g : ι→Nat}
set_option maxHeartbeats 710000
set_option maxRecDepth 3500
noncomputable section
set_option quotPrecheck false
variable (xs : ∀ i,List (A i)) (v : ∀ i,A i→Term F.K (k i) (m i) (g i))
local notation "n" => fun i=>(xs i).length
local notation "J" => During (n)
local notation "u" => fun i:J=>v i.i ((xs i.i)[i.j]'i.hj)

theorem mappedMix (lim : Small B b.size) (M : b.PolyWord m) (N : b.PolyWord (n))
    (pos : ∀i,0<m i) (W : FeedCode (b.scan (n)) (fun i=>((u) i).1))
    (Y : Cold.BoxCode (b.scan (n)) (fun i=>B i.i) (fun i=>((u) i).2))
    (fee : Small (b.scan (n)).size (fun i=>((u) i).2.fee)) :
    Cold.BoxCode b B (fun i=>Port.Box.mix ((xs i).map (v i))) := by
  let deflt (i : ι) : Term F.K (k i) (m i) (g i) :=
    (⟨fun _=>1,id,fun _ h=>h⟩,Port.Box.skip)
  let f i j := if h : j<(xs i).length then v i (xs i)[j] else deflt i
  have eq : (fun i:J=>f i.i i.j)=(u) := funext fun i=>dite_eq_left i.hj
  have wm : FeedCode (b.scan (n)) (fun i=>(f i.i i.j).1) :=
    congrArg (fun p : ∀ i:J,Term F.K (k i.i) (m i.i) (g i.i)=>
      FeedCode (b.scan (n)) (fun i=>(p i).1)) eq.symm ▸ W
  have ym : Cold.BoxCode (b.scan (n)) (fun i=>B i.i) (fun i=>(f i.i i.j).2) := by
    exact Eq.mpr (congrArg (fun p : ∀ i:J,Term F.K (k i.i) (m i.i) (g i.i)=>
      Cold.BoxCode (b.scan (n)) (fun i=>B i.i) (fun i=>(p i).2)) eq) Y
  have sm : Small (b.scan (n)).size (fun i=>(f i.i i.j).2.fee) := by
    exact fee.mono fun i=>by rw [show f i.i i.j=(u) i from congrFun eq i];exact Nat.le_refl _
  have h := mixed f lim M N pos wm ym sm
  refine h.congr ?_
  intro i
  have list : (List.range ((xs i).length)).map (f i)=(xs i).map (v i) := by
    apply List.ext_getElem (by simp)
    intro j l r
    have lt : j<(xs i).length := by simpa using r
    simp only [List.getElem_map,List.getElem_range,f,dite_eq_left lt]
  exact congrArg (fun l=>sequence (Port.Box.mix l).rows) list
#print axioms mappedMix
end
end HalitZiyaKARTALNative71.Duet.Blend
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Duet
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open OccupiedCube
set_option quotPrecheck false
open EntryClock.Contact
variable {d : ι→Shelf F.K} {h t : ι→Nat} {z : ι→Control}

abbrev stampLight (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (p : Fin (pool d.q)) :=
  Stamp.light (d.v.retained d.low h d.n (d.rad h t)) (d.liveTick h t hm)
    (d.v.stillRetained h d.n d.low (d.rad h t)) (markerRoom d.q)
    (homeList h) (distinctHomes h) (insideHomes h) p (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) (2*d.G) d.G
abbrev stampLanes (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (p : Fin (pool d.q)) :=
  Stamp.lanes (w:=d.W) (g0:=d.G) d.v d.q h d.n d.low (d.rad h t) (d.liveTick h t hm)
    (markerRoom d.q) (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) p

theorem colRateSmall (N : b.PolyWord n) : Small b.size (fun i=>Stamp.colRate (n i)) := by
  have z : Small b.size (fun i=>Price.vol (n i)) := by
    refine ((N.small.add (Small.const _ 1)).pow 42).mono ?_
    intro i
    unfold Price.vol Price.F
    have := Nat.log2_le_self (n i)
    exact Nat.pow_le_pow_left (by omega) _
  exact ((Small.const _ 4).mul (((Small.const _ (Price.constant 22875)).mul z).add
    (Small.const _ 1))).add (Small.const _ 1)

variable (hm : ∀ i,0<(d i).span (h i) (t i)) (p : ∀ i,Fin (pool (d i).q))
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "U" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "Nz" => fun i=>(d i).liveTick (h i) (t i) (hm i)
local notation "Light" => fun i=>stampLight (d i) (h i) (t i) (hm i) (p i)
local notation "Lane" => fun i=>stampLanes (d i) (h i) (t i) (hm i) (p i)
local notation "All" => fun i=>(Twin.digits (d i).W 17).bank (fun _=>Twin.blank (d i).W)
    (Shared.ticks (d i).q)

theorem lanes81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (hm : ∀ i,0<(d i).span (h i) (t i))
    (p : ∀ i,Fin (pool (d i).q)) (P0 : b.PolyWord (fun i=>(p i).val)) :
    Cold.BoxCode b B (fun i=>stampLanes (d i) (h i) (t i) (hm i) (p i)) ∧
    Small b.size (fun i=>(stampLanes (d i) (h i) (t i) (hm i) (p i)).fee) := by
  let y i := stampLight (d i) (h i) (t i) (hm i) (p i)
  have l : Cold.BoxCode b B y := Edge.gammaRows hm p rule a clock P0
  have m := (a.geom.grid.route (a.geom.grid.clock clock)).size
  have u := allSize d a.geom
  have v := a.geom.base.full
  have sf : Small b.size (fun i=>(y i).fee) := by
    refine ((colRateSmall a.geom.grid.input.strip.page.count).mul m.small).mono ?_
    intro i
    let x := d i
    let j := h i
    exact (Stamp.lightPrice (x.v.retained x.low j x.n (x.rad j (t i))) (x.liveTick j (t i) (hm i))
      (x.v.stillRetained j x.n x.low (x.rad j (t i))) (markerRoom x.q)
      (homeList j) (distinctHomes j) (insideHomes j) (p i) (Nat.le_of_eq (countHomes j))
      (cubeConstants x.v x.inv) (k:=2*x.G) x.G 0 id).1
  let y0 i := (y i).across ((All i).pos)
  have l0 : Cold.BoxCode b B y0 := Cold.across a.lim (fun i=>(All i).pos) m u l sf
  have sf0 : Small b.size (fun i=>(y0 i).fee) :=
    (u.small.mul sf).mono fun i=>Nat.le_of_eq ((y i).acrossFee (All i).pos 0 id).1
  refine ⟨Cold.across a.lim (fun i=>(rankChart (d i).q).pos) (u.mul m) v l0 sf0,?_⟩
  exact (v.small.mul sf0).mono fun i=>Nat.le_of_eq
    ((y0 i).acrossFee (rankChart (d i).q).pos 0 id).1
#print axioms stampLanes
#print axioms colRateSmall
#print axioms lanes81
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {B h t : ι→Nat} {d : ι→EntryClock.Instance.Copies.Shelf F.K}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open EntryClock.Contact
set_option quotPrecheck false

abbrev stampGrid (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) :=
  Codec.pair ((Twin.digits d.W 17).bank (fun _=>Twin.blank d.W) (Shared.ticks d.q))
    (retain (Score.chart d.v h (pool d.q)) (d.v.retained d.low h d.n (d.rad h t))
      (d.liveTick h t hm))

abbrev stampTint (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (hl : h≤d.H)
    (j : Fin d.q.B) (back high : Bool) (z : Stamp.SliceId d.q) :=
  Stamp.tint (w:=d.W) (g0:=d.G) d.v d.q h d.n d.low (d.rad h t) (d.liveTick h t hm)
    (markerRoom d.q) (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) j (d.capDuet h hl).2.1 back high z

abbrev stampPaint (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (hl : h≤d.H)
    (j : Fin d.q.B) (back high : Bool) (z : Stamp.SliceId d.q) :=
  Stamp.paint (w:=d.W) (g0:=d.G) d.v d.q h d.n d.low (d.rad h t) (d.liveTick h t hm)
    (markerRoom d.q) (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) j (d.capDuet h hl).2.1 back high z

theorem paint81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (hm : ∀i,0<(d i).span (h i) (t i))
    (j : ∀i,Fin (d i).q.B) (back : Bool) (high : ι→Bool) (z : ∀i,Stamp.SliceId (d i).q)
    (J : b.PolyWord (fun i=>(j i).val)) (H : b.PolyWord (fun i=>(high i).toNat))
    (A : b.PolyWord (fun i=>(z i).1.val)) (U : b.PolyWord (fun i=>(z i).2.val)) :
    Cold.BoxCode b B (fun i=>stampPaint (d i) (h i) (t i) (hm i) (a.bound i) (j i) back
      (high i) (z i)) := by
  let xs i := Stamp.pixels (d i).q
  let n i := (xs i).length
  let v i := stampTint (d i) (h i) (t i) (hm i) (a.bound i) (j i) back (high i) (z i)
  let grid i := stampGrid (d i) (h i) (t i) (hm i)
  have S := spanCode d a.geom.grid clock a.geom.base
  have M := a.geom.base.full.mul S
  have g := Gate.ofGeometry d a.geom
  have p : (b.scan n).PolyReads b During.i := .scan _ _
  have y := g.via p
  let x (i : During n) := (xs i.i)[i.j]'i.hj
  let z₀ (i : During n) := z i.i
  let cap i := ((d i).capDuet (h i) (a.bound i)).2.1
  have pix := y.pixelCode (scanIndex g.pixelSize) During.hj
  have pins := y.pinCode (fun i=>cap i.i) (fun i=>j i.i) (fun i=>high i.i) z₀ x
    (draw p J) (draw p H) (draw p A) (draw p U) pix.1 pix.2
  have lane := lanes81 rule (a.via p rfl) (draw p clock) (fun i=>hm i.i)
    (fun i=>Stamp.pin (d i.i).q (j i.i) (cap i.i) (high i.i) (z i.i) (x i)) pins
  have feed := y.unitsCode (fun i=>grid i.i) (fun i=>j i.i) (fun i=>high i.i) back x
    (draw p M) (draw p S) (draw p J) (draw p H) pix.1 pix.2
  exact Blend.mappedMix xs v a.lim M g.pixelSize
    (fun i=>Nat.mul_pos (rankChart (d i).q).pos (hm i)) feed lane.1 lane.2

#print axioms stampGrid
#print axioms stampTint
#print axioms stampPaint
#print axioms paint81
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {B h t : ι→Nat} {d : ι→EntryClock.Instance.Copies.Shelf F.K}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open EntryClock.Contact
set_option quotPrecheck false

abbrev stampOrder (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (hl : h≤d.H)
    (j : Fin d.q.B) (back high : Bool) (z : Stamp.SliceId d.q) :=
  Stamp.orderPair (w:=d.W) (g0:=d.G) d.v d.q h d.n d.low (d.rad h t) (d.liveTick h t hm)
    (markerRoom d.q) (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) j (d.capDuet h hl).2.1 back high z

theorem order81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (hm : ∀i,0<(d i).span (h i) (t i))
    (j : ∀i,Fin (d i).q.B) (back : Bool) (high : ι→Bool) (z : ∀i,Stamp.SliceId (d i).q)
    (J : b.PolyWord (fun i=>(j i).val)) (H : b.PolyWord (fun i=>(high i).toNat))
    (A : b.PolyWord (fun i=>(z i).1.val)) (U : b.PolyWord (fun i=>(z i).2.val)) :
    let v i := stampOrder (d i) (h i) (t i) (hm i) (a.bound i) (j i) back (high i) (z i)
    Cold.BoxCode b B v ∧ Small b.size (fun i=>(v i).fee) := by
  intro v
  have fee : Small b.size (fun i=>(v i).fee) := by
    have rate := colRateSmall a.geom.grid.input.strip.page.count
    have g := Gate.ofGeometry d a.geom
    have shade : Small b.size (fun i=>Stamp.shadeCost (d i).q (2^h i)) :=
      (Small.const _ 1).add ((g.y.mul g.r).small.mul ((Small.const _ 1).add rate))
    have M := a.geom.base.full.mul (spanCode d a.geom.grid clock a.geom.base)
    refine ((shade.add shade).mul M.small).mono ?_
    intro i
    let x := d i
    let k := h i
    exact (Stamp.orderPrice (w:=x.W) (g0:=x.G) x.v x.q k x.n x.low (x.rad k (t i))
      (x.liveTick k (t i) (hm i)) (markerRoom x.q) (homeList k) (distinctHomes k)
      (insideHomes k) (Nat.le_of_eq (countHomes k)) (cubeConstants x.v x.inv)
      (j i) (x.capDuet k (a.bound i)).2.1 back (high i) (z i) 0 id).1
  have rev : b.PolyWord (fun i=>(!high i).toNat) := by
    refine ((WordIn.wc 1).sub H).congr ?_
    intro i
    cases high i <;> rfl
  have first := paint81 rule a clock hm j back (fun i=>!high i) z J rev A U
  have second := paint81 rule a clock hm j back high z J H A U
  let paint (r : ι→Bool) i :=
    stampPaint (d i) (h i) (t i) (hm i) (a.bound i) (j i) back (r i) (z i)
  exact ⟨Active.serial (A:=paint (fun i=>!high i)) (C:=paint high) a.lim first second fee,fee⟩

#print axioms stampOrder
#print axioms order81
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
  {B h t : ι→Nat} {d : ι→EntryClock.Instance.Copies.Shelf F.K}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open EntryClock.Contact
set_option quotPrecheck false

abbrev stampMix (d : Shelf F.K) (h t : Nat) (hm : 0<d.span h t) (hl : h≤d.H)
    (j : Fin d.q.B) (back : Bool) :=
  Stamp.mixPair (w:=d.W) (g0:=d.G) d.v d.q h d.n d.low (d.rad h t) (d.liveTick h t hm)
    (markerRoom d.q) (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h))
    (cubeConstants d.v d.inv) j (d.capDuet h hl).2.1 back

theorem stampMixFeed (a : Gate.SetUp b B d h)
    (hm : ∀i,0<(d i).span (h i) (t i))
    (j : ∀i,Fin (d i).q.B) (back : Bool) (z : ∀i,Stamp.BranchId (d i).q)
    (H : b.PolyWord (fun i=>(z i).1.toNat)) :
    FeedCode b (fun i=>(stampMix (d i) (h i) (t i) (hm i) (a.bound i) (j i) back (z i)).1) := by
  have u := a.geom.half
  have sign : b.Computes sc (fun i=>Stamp.sign (d i).v.half (z i).1) := by
    refine (PolyCan.branch H.dry (PolyCan.neg u) u).congr ?_
    intro i
    cases (z i).1 <;> rfl
  let m i := (rankChart (d i).q).size * (d i).span (h i) (t i)
  exact ⟨Can.second,pull (PolyReads.scan b m) sign⟩

theorem swift81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (hm : ∀i,0<(d i).span (h i) (t i))
    (j : ∀i,Fin (d i).q.B) (back : Bool) (J : b.PolyWord (fun i=>(j i).val)) :
    Cold.BoxCode b B (fun i=>(d i).patchLeaf (h i) (a.bound i) (t i) back (j i)) := by
  let xs i := Stamp.pairIndex (d i).q back
  let n i := (xs i).length
  let v i := stampMix (d i) (h i) (t i) (hm i) (a.bound i) (j i) back
  have M := a.geom.base.full.mul (spanCode d a.geom.grid clock a.geom.base)
  have g := Gate.ofGeometry d a.geom
  have p : (b.scan n).PolyReads b During.i := .scan _ _
  let z (i : During n) := (xs i.i)[i.j]'i.hj
  have N := g.pairSize back
  have input := (g.via p).pairCode back (scanIndex N) During.hj
  have s := a.via p rfl
  have hs (i : During n) := hm i.i
  have ordered := order81 rule s (draw p clock) hs (fun i=>j i.i) back
    (fun i=>(z i).1) (fun i=>(z i).2) (draw p J) input.1 input.2.1 input.2.2
  have feed := stampMixFeed s hs (fun i=>j i.i) back z input.1
  have x := Blend.mappedMix xs v a.lim M N
    (fun i=>Nat.mul_pos (rankChart (d i).q).pos (hm i)) feed ordered.1 ordered.2
  refine x.congr ?_
  intro i
  dsimp only
  unfold Shelf.patchLeaf Stamp.swift
  erw [dite_eq_left ((d i).liveTick (h i) (t i) (hm i))]
  rfl

theorem patch81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (clock : b.PolyWord t) (hm : ∀i,0<(d i).span (h i) (t i)) :
    PatchCode d a.bound t b B := by
  intro κ c u link eq back j J
  exact swift81 rule (a.via link eq) (draw link clock) (fun i=>hm (u i)) j back J

#print axioms stampMix
#print axioms stampMixFeed
#print axioms swift81
#print axioms patch81
end
end HalitZiyaKARTALNative71.Duet
end
