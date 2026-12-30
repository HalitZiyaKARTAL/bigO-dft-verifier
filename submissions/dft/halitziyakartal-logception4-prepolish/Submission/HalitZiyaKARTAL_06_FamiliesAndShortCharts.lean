import Submission.HalitZiyaKARTAL_05_ContactsAndTicketRecords




section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h : Nat) (j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
attribute [local instance] decB

def via := (v.enriched R).accepted q (v.auxHalf S) (v.auxOp q S)
    (fun d => decide (v.barrier low j ≤ d))

theorem from_input (p : Path) (x : Data (Fin (2^v.bits) × S) K)
    (y : Control) (hy : y.2.1 (Raw.number p) = true) (s : S)
    (nz : v.via q low j R x (v.project p y,s) ≠ 0) :
    ∃ z, x z ≠ 0 ∧ ∀ r : Control, r.2.1 (Raw.number p) = false → v.project p r = z.1 →
      v.scale low j p r + 1 ≤ v.scale low j p y := by
  let score := Wiring.value v.forest v.U v.G
  have a := v.cells.bankScore S (Wiring.physicalScore v.forest v.U v.G (Wiring.ordinal v.m))
  have step := (v.cells.withBank S).raised v.ops v.valid R v.large v.b v.small _ a
  obtain ⟨z,d,hz,_,cut,e⟩ := (v.enriched R).degree q (v.auxHalf S) (v.auxOp q S) _
    step (fun d => decide (v.barrier low j ≤ d)) x (v.project p y,s) nz
  have u : v.barrier low j ≤ d := of_decide_eq_true cut
  change score z.1 + d ≤ score (v.project p y) at e
  refine ⟨z,hz,fun r hr read => ?_⟩
  rw [← read] at e
  change v.massAt (r.2.2 (Raw.number p)) + d ≤ v.massAt (y.2.2 (Raw.number p)) at e
  cases j with
  | zero => simp [scale,hr,hy]
  | succ j =>
    rw [barrier] at u
    simp only [scale,Home.grade,hr,hy,Bool.false_eq_true,ite_false,ite_true]
    split <;> split <;> omega
#print axioms from_input
end EntryClock.Instance

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K S J : Type} [CommRing K] {m : Nat} {r : Forest K (2^m) (8*m+8) 8}
    (u : Wiring r J) (p c : Phases K) (h : p.Stable) (R : Defect (J × S) K)
    (l : 10≤m) (b : Nat) (small : b<2^(8*m+8))

def Uniform (c : Phases K) (y : Data (J × S) K → Data (J × S) K) :=
  ∀ j, ∃ f, Piece c f ∧ ∀ s x, y x (j,s) = f (sectionAt s x)

local notation "F" => home (withBank u S) p h R l b small

theorem uniform_step (lib : ∀ i, ∃ j, p.T i=c.T j)
    (a : (u.withBank S).Ids) (y : Data (J × S) K → Data (J × S) K)
    (given : Uniform c y) :
    Uniform c (fun x => ((F).entry a).word.effect (y x)) := by
  intro j
  rcases a with i|⟨⟨i,g⟩,e⟩
  · obtain ⟨f,hf,eq⟩ := given (u.src i j)
    simp only [home,Action.upper,Word.openUpper,opening,withBank]
    split
    · exact ⟨f,hf,eq⟩
    · exact ⟨_,.zero,fun _ _ => rfl⟩
  · let z := r.pack.get e.val.2
    let t := r.pack.get e.val.1
    let is := (r.trace (u.slot i g).i z t).filterMap id
    obtain ⟨f,hf,eq⟩ := given ((u.slot i g).src j z)
    simp only [home,Slot.build,Slot.payload,withBank]
    by_cases a : ((u.slot i g).hit j && decide (r.pack.put ((u.slot i g).dst j) = e.val.1)) = true
    · exact ⟨_,Piece.run lib (.scale (r.pack.entry r.a e.val.2 t) hf) is,fun s x => by
        erw [ite_eq_left a];dsimp only [is,t,z];erw [show y x ((u.slot i g).src j (r.pack.get e.val.2),s) = _ from eq s x]⟩
    · exact ⟨_,Piece.run lib (.zero) is,fun _ _ => by erw [ite_eq_right a]⟩

theorem uniform_path (lib : ∀ i, ∃ j, p.T i=c.T j) (t : Home.Position)
    (ws : List (Word (Data (J × S) K))) (hw : ws ∈ (F).uncut t)
    (y : Data (J × S) K → Data (J × S) K) (given : Uniform c y) :
    Uniform c (fun x => (Word.sequence ws).effect (y x)) := by
  rw [(F).uncut_eq,List.mem_cons] at hw
  rcases hw with rfl|hw
  · exact given
  obtain ⟨e,he,z⟩ := List.mem_flatMap.mp hw
  obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp z
  exact uniform_path lib e.2 tail ht _ (u.uniform_step p c h R l b small lib e.1 y given)
termination_by ((u.withBank S).home p h R l b small).height t
decreasing_by exact ((u.withBank S).home p h R l b small).lower t e he
#print axioms uniform_path
end EntryClock.Wiring

namespace EntryClock.Wiring
open PhaseClock Lean.Grind
variable {K S J : Type} [CommRing K] {c : Phases K}

theorem uniform_sum {T : Type} (xs : List T) (f : T → Data (J × S) K → Data (J × S) K)
    (h : ∀ t∈xs, Uniform c (f t)) :
    Uniform c (fun x => Cursor.sum (fun t => f t x) xs) := by
  induction xs with
  | nil => exact fun _ => ⟨_,.zero,fun _ _ => rfl⟩
  | cons t xs ih =>
    intro j
    obtain ⟨a,u,w⟩ := h t (List.mem_cons_self ..) j
    obtain ⟨b,v,k⟩ := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq)) j
    refine ⟨_,.plus u v,fun s x => ?_⟩
    change f t x (j,s) + Cursor.sum (fun u => f u x) xs (j,s) = _
    dsimp only at k;rw [w,k]
end EntryClock.Wiring

namespace EntryClock.Instance
open PhaseClock Lean.Grind Wiring
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
attribute [local instance] decB

theorem uniform (c : Phases K) (lib : ∀ i, ∃ l, v.ops.T i=c.T l) :
    Uniform c (v.via q low j R) := by
  have eq := (v.enriched R).readCut q (v.auxHalf S) (v.auxOp q S)
    (fun d => decide (v.barrier low j ≤ d))
  unfold via Home.accepted
  rw [funext eq]
  apply uniform_sum _ (fun ws => (Word.sequence ws).effect)
  intro ws hw
  have a := (List.mem_filter.mp hw).1
  exact v.cells.uniform_path v.ops c v.valid R v.large v.b v.small lib _ ws a id
    (fun i => ⟨_,.get i,fun _ _ => rfl⟩)
#print axioms uniform
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Signed Graph.Signed.Stationary.Grid.Wire
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (h : Nat) (j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
attribute [local instance] decB
theorem linear (x y : Data (Fin (2^v.bits) × S) K) :
    v.via q low j R (x+y) = v.via q low j R x + v.via q low j R y := by
  funext z
  obtain ⟨_,hf,eq⟩ := v.uniform q low j R v.ops (fun i => ⟨i,rfl⟩) z.1
  change v.via q low j R (x+y) (z.1,z.2) = v.via q low j R x (z.1,z.2) + v.via q low j R y (z.1,z.2)
  rw [eq z.2,eq z.2,eq z.2]
  exact hf.mix (Wiring.sectionAt z.2 x) (Wiring.sectionAt z.2 y)


def replaceAt (p : Path) (y : Control) (z : Fin (2^v.bits)) : Control :=
  let i := Raw.number p
  (y.1,fun t => if t=i then false else y.2.1 t,
    put y.2.2 i ((y.2.2 i / 2^v.bits)*2^v.bits + z.val))

theorem backAt (p : Path) (y : Control) (z : Fin (2^v.bits)) :
    (v.replaceAt p y z).2.1 (Raw.number p) = false ∧
    v.project p (v.replaceAt p y z) = z := by
  simp only [replaceAt,project,put,ite_true,true_and]
  exact Fin.ext (Port.mod_at _ z.isLt)

theorem unaffected (p t : Path) (hp : p.length=t.length) (ne : t≠p)
    (y : Control) (z : Fin (2^v.bits)) :
    v.scale low j t (v.replaceAt p y z) = v.scale low j t y := by
  have disjoint : Raw.number t ≠ Raw.number p := by
    intro bad
    apply ne
    rw [← (Raw.named p).1,hp,← bad,(Raw.named t).1]
  simp only [scale,replaceAt,put,disjoint,ite_false]

local notation "J" => Index Graph.Signed.Data × S

def inlet (p : Path) (x : J → K) (y : Control) : Data (Fin (2^v.bits) × S) K :=
  fun z d => x (bundle (v.replaceAt p y z.1) d,z.2)

def directed (p : Path) : Graph.Op K (Index Graph.Signed.Data × S) where
  app x i :=
    let y := index i.1
    if y.2.1 (Raw.number p) then
      v.via q low j R (v.inlet p x y) (v.project p y,i.2) i.1.2.2.2
    else 0
  linear x y i := by
    dsimp only
    split
    · exact congrFun (congrFun (v.linear q low j R (v.inlet p x (index i.1))
        (v.inlet p y (index i.1))) _) _
    · exact (Semiring.add_zero _).symm

theorem gap (p : Path) (hp : p ∈ Stationary.leaves [] h) :
    PaperSupport.Gap (fun i : J => v.offset low h j (index i.1)) Graph.Op.app 1
      (v.directed q low j R p) := by
  intro d x hx i hi
  let y := index i.1
  apply Classical.byContradiction
  intro nz
  have hy : y.2.1 (Raw.number p)=true := by
    apply Classical.byContradiction
    intro e
    apply nz
    exact ite_eq_right e
  have nz' : v.via q low j R (v.inlet p x y) (v.project p y,i.2) ≠ 0 := by
    intro bad
    apply nz
    simp only [directed,show index i.1=y from rfl,hy,ite_true,bad]
    rfl
  obtain ⟨z,hz,e⟩ := v.from_input q low j R p _ y hy _ nz'
  have a := v.backAt p y z.1
  let r := v.replaceAt p y z.1
  have b : v.measure low h j r+1 ≤ v.measure low h j y :=
    sum_step _ _ p _ hp (e r a.1 a.2) (fun t ht ne =>
      v.unaffected low j p t ((leaf_len hp).trans (leaf_len ht).symm) ne y _)
  have l := v.limit low h j r
  have u : v.offset low h j r < d := by
    change v.offset low h j y < d+1 at hi
    unfold offset at hi ⊢;omega
  apply hz
  funext d'
  exact hx (bundle r d',z.2) u
#print axioms gap
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Wiring Graph.Signed
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
local notation "J" => Index Graph.Signed.Data × S

theorem uniformRow (c : Phases K) (lib : ∀ i, ∃ l, v.ops.T i=c.T l) (p : Path)
    (y : Control) :
    ∃ f : EntryClock.Data (Fin (2^v.bits)) K → Nat → K, Piece c f ∧
      ∀ s : S, ∀ r : Control, r.2.1 (Raw.number p) = y.2.1 (Raw.number p) →
        v.project p r = v.project p y →
        ∀ (x : J → K) (d : Nat), (v.directed q low j R p).app x (bundle r d,s) =
          f (fun z l => x (bundle (v.replaceAt p r z) l,s)) d := by
  cases hp : y.2.1 (Raw.number p) with
  | false =>
    refine ⟨_,.zero,fun s r hr _ x d => ?_⟩
    simp only [directed,show index (bundle r d) = r from rfl,hr,Bool.false_eq_true,ite_false]
  | true =>
    obtain ⟨f,hf,eq⟩ := v.uniform q low j R c lib (v.project p y)
    refine ⟨f,hf,fun s r hr u x d => ?_⟩
    simp only [directed,show index (bundle r d) = r from rfl,hr,ite_true,u]
    exact congrFun (eq s (v.inlet p x r)) d

theorem row (c : Phases K) (lib : ∀ i, ∃ l, v.ops.T i=c.T l) (p : Path)
    (y : Control) (s : S) :
    ∃ f : EntryClock.Data (Fin (2^v.bits)) K → Nat → K, Piece c f ∧
      ∀ r : Control, r.2.1 (Raw.number p) = y.2.1 (Raw.number p) →
        v.project p r = v.project p y →
        ∀ (x : J → K) (d : Nat), (v.directed q low j R p).app x (bundle r d,s) =
          f (fun z l => x (bundle (v.replaceAt p r z) l,s)) d := by
  obtain ⟨g,hg,e⟩ := v.uniformRow q low j R c lib p y
  exact ⟨g,hg,e s⟩
variable (u : Instance K) (p t : Path) (ne : Raw.number p ≠ Raw.number t)
include ne

theorem stable (x : Control) (z : Fin (2^u.bits)) :
    (u.replaceAt t x z).2.1 (Raw.number p) = x.2.1 (Raw.number p) ∧
      v.project p (u.replaceAt t x z) = v.project p x := by
  simp [replaceAt,Graph.Signed.put,project,ne]

theorem swaps (x : Control) (z : Fin (2^v.bits)) (b : Fin (2^u.bits)) :
    u.replaceAt t (v.replaceAt p x z) b = v.replaceAt p (u.replaceAt t x b) z := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i;simp only [replaceAt];split <;> split <;> grind
  · funext i;simp only [replaceAt,Graph.Signed.put,ne,Ne.symm ne,ite_false]
    split <;> split <;> grind
#print axioms row
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Wiring Graph Graph.Signed
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan)
  (low : Nat → Bool) (j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
  (u : Instance K) (q' : Plan) (low' : Nat → Bool) (j' : Nat)
  (T : Defect (Fin (2^u.bits) × S) K)

local notation "J" => Index Graph.Signed.Data × S

theorem kills (p t : Path) (eq : Raw.number p = Raw.number t) :
    v.directed q low j R p * u.directed q' low' j' T t = 0 := by
  apply Op.point
  intro x i
  let y := index i.1
  have e : v.inlet p ((u.directed q' low' j' T t).app x) y =
      v.inlet p (fun _ : J => 0) y := by
    funext z d
    simp only [inlet,directed,show index (bundle (v.replaceAt p y z.1) d) = v.replaceAt p y z.1 from rfl,
      ← eq,(v.backAt p y z.1).1,Bool.false_eq_true,ite_false]
  rw [Op.mul_apply,Op.zero_apply,← (v.directed q low j R p).app_zero i]
  simp only [directed] at e
  simp only [directed,show index i.1=y from rfl,e]

theorem exchange (c : Phases K) (a : ∀ i, ∃ l, v.ops.T i=c.T l)
    (b : ∀ i, ∃ l, u.ops.T i=c.T l) (p t : Path) :
    v.directed q low j R p * u.directed q' low' j' T t =
      u.directed q' low' j' T t * v.directed q low j R p := by
  by_cases ne : Raw.number p = Raw.number t
  · rw [v.kills _ _ _ _ _ _ _ _ _ _ _ ne,u.kills _ _ _ _ _ _ _ _ _ _ _ ne.symm]
  apply Op.point
  intro x i
  let y := index i.1
  let s := i.2
  let d := i.1.2.2.2
  obtain ⟨f,hf,rf⟩ := v.row q low j R c a p y s
  obtain ⟨g,hg,rg⟩ := u.row q' low' j' T c b t y s
  rw [Op.mul_apply,Op.mul_apply,show i=(bundle y d,s) from rfl,rf y rfl rfl,rg y rfl rfl]
  have l (z : Fin (2^v.bits)) (d : Nat) :=
    rg _ (u.stable v t p (Ne.symm ne) y z).1 (u.stable v t p (Ne.symm ne) y z).2 x d
  have r (z : Fin (2^u.bits)) (d : Nat) :=
    rf _ (v.stable u p t ne y z).1 (v.stable u p t ne y z).2 x d
  simp only [l,r,v.swaps u p t ne]
  exact congrFun (hf.interchange hg (fun z w l =>
    x (bundle (v.replaceAt p (u.replaceAt t y w) z) l,s))) d
#print axioms exchange
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K)

structure Family (v : Instance K) (S : Type) where
  ops : Path → Phases K
  stable : ∀ p, (ops p).Stable
  direct : Path → Defect (Fin (2^v.bits)) K
  bank : Path → Defect (Fin (2^v.bits) × S) K
  library : Phases K
  common : ∀ p i, ∃ l, (ops p).T i=library.T l

namespace Family
variable {v} (f : Family v S) (q : PhaseClock.Plan) (low : Nat → Bool) (h j : Nat)

def atHome (p : Path) := v.rebase (f.ops p) (f.stable p) (f.direct p)
def unit (p : Path) := (f.atHome p).directed q low j (f.bank p) p
def list := (Stationary.leaves [] h).map (f.unit q low j)

theorem pages : Pages (f.list q low h j) := by
  unfold list
  generalize Stationary.leaves [] h = xs
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    refine ⟨(f.atHome p).kills q low j _ _ _ _ _ _ _ _ rfl,?_,ih⟩
    clear ih
    induction xs with
    | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
    | cons t xs ih =>
      have e : f.unit q low j p * f.unit q low j t = f.unit q low j t * f.unit q low j p :=
        (f.atHome p).exchange q low j (f.bank p) (f.atHome t) q low j (f.bank t)
          f.library (f.common p) (f.common t) p t
      rw [List.map_cons,pageSum,left_distrib,right_distrib,e,ih]

theorem raises : PaperSupport.Gap (fun i : Index Graph.Signed.Data × S =>
    v.offset low h j (index i.1)) Op.app 1 (pageSum (f.list q low h j)) := by
  unfold list
  have r (p : Path) (hp : p ∈ Stationary.leaves [] h) := (f.atHome p).gap q low h j (f.bank p) p hp
  intro d x hx i hi
  generalize Stationary.leaves [] h = xs at *
  induction xs with
  | nil => exact Op.zero_apply x i
  | cons p xs ih =>
    rw [List.map_cons,pageSum,Op.add_apply,ih (fun t ht => r t (List.mem_cons_of_mem _ ht)),add_zero]
    exact r p (List.mem_cons_self ..) d x hx i hi
#print axioms pages
#print axioms raises
end Family
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {S : Type} (R : Defect (Fin (2^v.bits) × S) K)
attribute [local instance] dec

open Lean.Grind.Semiring
def requestId {I : Type} : Event I → Nat
  | .vote j _ | .complete j _ => j
  | _ => 0

theorem fullRead (t : Nat) (ht : t<256*q.D) (e : Event v.cells.Ids)
    (x : q.Count → Data (Fin (2^v.bits) × S) K) (c : q.Count) (i : Fin (2^v.bits)) (s : S) (d : Nat) :
    let L := v.auxHalf S
    let ρ := v.auxOp q S
    ρ.act ((v.full q a R).decode q L ρ t ht e) x c (i,s) d =
      (e.inside v.half v.fetch).action (Wiring.sectionAt s (x c)) i d +
      Contact.beta v.half e * (v.ops.request v.valid R (requestId e)).Z q.shift t x c (i,s) d := by
  intro L ρ
  cases e with
  | first k =>
    rw [Event.inside,show Contact.beta v.half (.first k) = 0 from rfl,zero_mul,add_zero]
    exact congrFun (congrFun (Wiring.auxRead _ _ _ (Wiring.ordinal v.m) v.ops v.valid R v.large v.b v.small v.defect k (x c) s).symm i) d
  | pass =>
    rw [Event.inside,scalar_read,one_mul,Contact.beta.eq_def,zero_mul,add_zero]
    exact congrFun (congrFun (congrFun (ρ.one x) c) (i,s)) d
  | blank =>
    rw [Event.inside,scalar_read,one_mul,Contact.beta.eq_def,zero_mul,add_zero]
    rfl
  | vote j σ =>
    rw [Event.inside,scalar_read,Contact.beta,requestId]
    erw [Tickets.decode,ρ.recover]
    cases σ
    · rw [ite_eq_right (by decide),Ring.neg_mul,← Ring.mul_neg];exact left_distrib _ _ _
    · exact left_distrib _ _ _
  | complete j last =>
    rw [Event.inside,scalar_read,Contact.beta,one_mul,requestId]
    change finish ((v.ops.request v.valid R j).votes L q.shift) t 0 last x c (i,s) d = _
    simp only [finish,ite_true,Leaf.free]
    have eq : signed last x c (i,s) d = signed last 1 * x c (i,s) d := by
      unfold signed
      split
      · exact (one_mul _).symm
      split
      · rw [Ring.neg_mul,one_mul];rfl
      · rw [zero_mul];rfl
    exact (congrArg (_ + ·) eq).trans (add_comm _ _)
#print axioms fullRead
end EntryClock.Instance

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

theorem scalarLocal {x : KeySpace.A K w} (h : Local x) (c : K) :
    x * Op.scalar c = Op.scalar c * x := by
  induction h with
  | single h => exact pass h c
  | mul _ _ hx hy => rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]
  | neg _ hx => rw [Ring.neg_mul,Ring.mul_neg,hx]

def hit (w g k t : Nat) (a c : K) (r s : Fin 16) : KeySpace.A K w :=
  let x : Tick K := ⟨t,k,s,r,true,0,c⟩
  (Job.last x).box g k w a * (Job.mid x).box g k w a * (Job.first x).box g k w a

theorem hitSum (t : Nat) (a c : K) (fit : w ≤ g) (ha : a+a=1)
    (ss : List (Fin 16)) (x : Data (Controls w) K) (z : Controls w) (d : Nat) :
    atTick t (hit w g k t a c) ss x z d =
      c * atTick t (fun r s => Rk w a g k (r.val+1) (s.val+1)) ss x z d := by
  induction ss with
  | nil => exact (mul_zero _).symm
  | cons s ss ih =>
    have eq (r : Fin 16) : hit w g k t a c r s = Op.scalar c * Rk w a g k (r.val+1) (s.val+1) :=
      (marked (⟨t,k,s,r,true,0,c⟩ : Tick K) a fit ha rfl).trans (scalarLocal (localR ..) c)
    simp only [atTick,eq,Op.mul_apply,Op.scalar_apply,ih,left_distrib]

theorem concrete {J : Type} (n pad : Nat) (a c : K) (fit : w ≤ g) (ha : a+a=1)
    (base : Nat → Nat) (j : Nat) (t : Fin n) (x : Data (J × Aux w n pad) K)
    (b : J) (v : Aux w n pad) (d : Nat) :
    atTick t (hit w g (base j) t a c) (List.finRange 16)
      (fun u => x (b,Active.restrict u,v.2)) (Active.expand v.1) d =
    c * (Defect.concrete J w n pad a g base).apply j t x (b,v) d := by
  rw [Defect.concreteAt,hitSum _ _ _ fit ha]
  rfl
#print axioms concrete
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

def mainArm (w g k t : Nat) (a b c : K) (r s : Fin 16) : KeySpace.A K w :=
  (Job.first (⟨t,k,s,r,false,b,c⟩ : Tick K)).box g k w a

theorem mainEntry (t : Nat) (a b c : K) (fit : w ≤ g) (ha : a+a=1)
    (s : Fin 16) (x : Data (Controls w) K) (z : Controls w) (d : Nat) :
    headAt t (mainArm w g k t a b c) s x z d =
    (if s = (z t).1 then b*x z d + c*Pair.part a g k w (x z) d else 0) +
    headAt t (hit w g k t a c) s x z d := by
  have eq (r : Fin 16) : mainArm w g k t a b c r s =
      (if s=r then Op.scalar b + Op.scalar c * Tk w a g k else 0) + hit w g k t a c r s := by
    have p := plain (⟨t,k,s,r,false,b,c⟩ : Tick K) a fit ha rfl
    have m := marked (⟨t,k,s,r,true,0,c⟩ : Tick K) a fit ha rfl
    simp only [Tick.i,Tick.j,Nat.add_right_cancel_iff,Fin.val_inj] at p m
    rw [pass (Built.T w 0 a g k) c,← m] at p
    exact p
  simp only [headAt,eq,Op.add_apply]
  split
  · next h =>
    have same : put z t (s,(z t).2) = z := by
      rw [h]
      funext i
      simp only [put]
      split <;> grind
    simp only [Op.add_apply,Op.mul_apply,Op.scalar_apply,Tk,focus,same]
  · simp only [Op.zero_apply]

theorem mainSum (t : Nat) (a b c : K) (fit : w ≤ g) (ha : a+a=1)
    (ss : List (Fin 16)) (nd : ss.Nodup) (x : Data (Controls w) K) (z : Controls w) (d : Nat) :
    atTick t (mainArm w g k t a b c) ss x z d =
      (if (z t).1 ∈ ss then b*x z d + c*Pair.part a g k w (x z) d else 0) +
        atTick t (hit w g k t a c) ss x z d := by
  induction ss with
  | nil => simp [atTick,add_zero]
  | cons s ss ih =>
    have eq := mainEntry (k:=k) t a b c fit ha s x z d
    unfold headAt at eq
    simp only [atTick,eq,ih (List.nodup_cons.mp nd).2,List.mem_cons]
    have h := (List.nodup_cons.mp nd).1
    grind
#print axioms mainSum
end EntryClock.Contact

namespace EntryClock.Contact
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

variable {J I : Type} {n pad : Nat}
def scan (t : Fin n) (M : Matrix K w) (x : Data (J × Aux w n pad) K)
    (i : J) (v : Aux w n pad) (d : Nat) :=
  atTick t M (List.finRange 16) (fun u => x (i,Active.restrict u,v.2)) (Active.expand v.1) d

theorem combine (t : Fin n) (a b c : K) (fit : w ≤ g) (ha : a+a=1)
    (base : Nat → Nat) (j : Nat) (x y : Data (J × Aux w n pad) K)
    (i : J) (v : Aux w n pad) (d : Nat) :
    scan t (mainArm w g (base j) t a b c) x i v d +
      scan t (hit w g (base j) t a c) (y + -x) i v d =
    b*x (i,v) d + c*(Pair.part a g (base j) w (x (i,v)) d +
      (Defect.concrete J w n pad a g base).apply j t y (i,v) d) := by
  unfold scan
  rw [mainSum _ _ _ _ fit ha _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
  rw [concrete n pad a c fit ha base j t x i v, concrete n pad a c fit ha base j t (y + -x) i v]
  simp only [Active.recover]
  have eq : x + (y + -x) = y := by funext z l;change x z l + (y z l + -x z l) = _;grind
  have ad := (Defect.concrete J w n pad a g base).add j t x (y + -x)
  rw [eq] at ad
  rw [ad]
  change _ = b*x (i,v) d + c*(Pair.part a g (base j) w (x (i,v)) d + (_ + _))
  grind
#print axioms combine
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

open PhaseClock
variable {J I : Type} {n pad : Nat}
def parent (s : Shift I) (t : Nat) (x : I → Data J K) (l : I) : Data J K :=
  match s.prev t l with
  | some r => x r
  | none => 0

theorem previous (p : Phases K) (h : p.Stable) (R : Defect J K)
    (s : Shift I) (t j : Nat) (x : I → Data J K) (l : I) :
    (p.request h R j).hit s t x l = R.apply j t (parent s t x l) := by
  unfold Leaf.hit parent
  cases s.prev t l with
  | some => rfl
  | none =>
    have eq := R.add j t 0 0
    rw [show 0 + 0 = (0 : Data J K) by funext i d;exact add_zero _] at eq
    funext i d
    have ad := congrFun (congrFun eq i) d
    change R.apply j t 0 i d = R.apply j t 0 i d + R.apply j t 0 i d at ad
    change 0 = R.apply j t 0 i d
    grind

def duplex (t : Fin n) (a b c : K) (g k : Nat) (s : Shift I) (x : I → Data (J × Aux w n pad) K)
    (l : I) (i : J) (v : Aux w n pad) (d : Nat) :=
  scan t (mainArm w g k t a b c) (x l) i v d +
    scan t (hit w g k t a c) (parent s t x l + -(x l)) i v d

theorem exactDuplex (t : Fin n) (a b c : K) (fit : w ≤ g) (ha : a+a=1)
    (p : Phases K) (h : p.Stable) (base : Nat → Nat) (j : Nat) (hp : p.T j = Pair.part a g (base j) w)
    (s : Shift I) (x : I → Data (J × Aux w n pad) K)
    (l : I) (i : J) (v : Aux w n pad) (d : Nat) :
    duplex t a b c g (base j) s x l i v d =
      b*x l (i,v) d + c*(p.request h (Defect.concrete J w n pad a g base) j).Z s t x l (i,v) d := by
  rw [duplex,combine _ _ _ _ fit ha base j,Leaf.Z,previous]
  rw [←hp]
  rfl
#print axioms exactDuplex
end EntryClock.Contact

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program Lean.Grind.Semiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w n pad g : Nat} (base : Nat → Nat)


def calls {I : Type} : Event I → Bool
  | .vote _ _ | .complete _ _ => true
  | _ => false

def eventAction (g : Nat) (t : Fin n) (e : Event v.cells.Ids)
    (x : q.Count → Data (Fin (2^v.bits) × Aux w n pad) K) (c : q.Count)
    (i : Fin (2^v.bits)) (s : Aux w n pad) (d : Nat) : K :=
  if calls e then
    Contact.duplex t v.half (Contact.alpha v.half e) (Contact.beta v.half e)
      g (base (requestId e)) q.shift x c i s d
  else
    (e.inside v.half v.fetch).action (Wiring.sectionAt s (x c)) i d

theorem delivered (fit : w≤g) (hp : ∀ j, v.ops.T j = Pair.part v.half g (base j) w)
    (t : Fin n) (ht : t.val<256*q.D) (e : Event v.cells.Ids)
    (x : q.Count → Data (Fin (2^v.bits) × Aux w n pad) K) (c : q.Count)
    (i : Fin (2^v.bits)) (s : Aux w n pad) (d : Nat) :
    let R := Defect.concrete (Fin (2^v.bits)) w n pad v.half g base
    let L := v.auxHalf (Aux w n pad)
    let ρ := v.auxOp q (Aux w n pad)
    ρ.act ((v.full q a R).decode q L ρ t ht e) x c (i,s) d =
      v.eventAction q base g t e x c i s d := by
  intro R L ρ
  refine (v.fullRead q a R t ht e x c i s d).trans ?_
  unfold eventAction
  split
  · rw [Contact.exactDuplex _ _ _ _ fit v.hh v.ops v.valid base _ (hp _)]
    cases e <;> simp only [calls,Bool.false_eq_true] at * <;>
      simp only [Event.inside,scalar_read,Contact.alpha,Wiring.sectionAt] <;> rfl
  · have z : Contact.beta v.half e = 0 := by cases e <;> first | rfl | contradiction
    rw [z,zero_mul,add_zero]
#print axioms delivered
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)

def address (w : Nat) (p : Path) (i : Nat) :=
  w*(Raw.number p*2^(2*v.b+64*v.m)+i)

def network (g w n pad : Nat) (fit : w≤g) : Family v (Aux w n pad) where
  ops p := Phases.paired v.half v.hh g w fit (v.address w p)
  stable p := Phases.stable v.half v.hh g w fit (v.address w p)
  direct _ := v.defect
  bank p := Defect.concrete _ w n pad v.half g (v.address w p)
  library := Phases.paired v.half v.hh g w fit id
  common p i := ⟨v.address w p i,rfl⟩

theorem network_pages (q : PhaseClock.Plan) (low : Nat → Bool) (h j g w n pad : Nat)
    (fit : w≤g) :
    let us := (v.network g w n pad fit).list q low h j
    Pages us ∧ PaperSupport.Gap (fun i : Index Graph.Signed.Data × Aux w n pad =>
      v.offset low h j (index i.1)) Op.app 1 (pageSum us) :=
  ⟨Family.pages ..,(v.network g w n pad fit).raises q low h j⟩
#print axioms network_pages
end EntryClock.Instance

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (low : Nat → Bool)
local notation "J" => Index Graph.Signed.Data × S
abbrev ProgramOp (K S : Type) [CommRing K] := Op K (Index Graph.Signed.Data × S)

def sum (p : Path) : List PhaseClock.Plan → Nat → ProgramOp K S
  | [],_ => 0
  | q::qs,j => f.unit q low j p + sum p qs (j+1)

def applyAll (ps : List Path) : List PhaseClock.Plan → Nat → ProgramOp K S
  | [],_ => 1
  | q::qs,j => applyAll ps qs (j+1) * pageProduct (ps.map (f.unit q low j))

theorem disjoint (p : Path) (qs : List PhaseClock.Plan) (q : PhaseClock.Plan) (i j : Nat) :
    f.sum low p qs j * f.unit q low i p = 0 := by
  induction qs generalizing j with
  | nil => rw [sum,zero_mul]
  | cons u qs ih =>
    have z : f.unit u low j p * f.unit q low i p = 0 :=
      (f.atHome p).kills _ _ _ _ _ _ _ _ _ _ _ rfl
    rw [sum,right_distrib,z,ih,add_zero]

theorem commutes (p t : Path) (qs : List PhaseClock.Plan) (q : PhaseClock.Plan) (i j : Nat) :
    f.sum low p qs j * f.unit q low i t = f.unit q low i t * f.sum low p qs j := by
  induction qs generalizing j with
  | nil => rw [sum,zero_mul,mul_zero]
  | cons u qs ih =>
    have z : f.unit u low j p * f.unit q low i t = f.unit q low i t * f.unit u low j p :=
      (f.atHome p).exchange _ _ _ _ _ _ _ _ _ f.library (f.common p) (f.common t) p t
    rw [sum,right_distrib,left_distrib,z,ih]

theorem commuteProduct {R : Type} [Ring R] (X : R) (xs : List R)
    (h : ∀ y ∈ xs, X*y = y*X) : X * pageProduct xs = pageProduct xs * X := by
  induction xs with
  | nil => rw [pageProduct,one_mul,mul_one]
  | cons x xs ih =>
    have c : X*(1+x) = (1+x)*X := by rw [left_distrib,right_distrib,mul_one,one_mul,h x (.head _)]
    rw [pageProduct,← mul_assoc,c,mul_assoc,ih (fun y e => h y (.tail _ e)),mul_assoc]

theorem transpose (ps : List Path) (qs : List PhaseClock.Plan) (j : Nat) :
    f.applyAll low ps qs j = pageProduct (ps.map (fun p => f.sum low p qs j)) := by
  induction qs generalizing j with
  | nil =>
    rw [applyAll]
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,pageProduct,sum,add_zero,one_mul,ih]
  | cons q qs ih =>
    rw [applyAll,ih]
    clear ih
    induction ps with
    | nil => simp [pageProduct,one_mul]
    | cons p ps ih =>
      let z := pageProduct (ps.map (fun p => f.sum low p qs (j+1)))
      have u : f.unit q low j p * z = z * f.unit q low j p := by
        apply commuteProduct
        intro b hb
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
        exact (f.commutes low t p qs q j (j+1)).symm
      have e : z * (1+f.unit q low j p) = (1+f.unit q low j p) * z := by
        rw [left_distrib,right_distrib,u,mul_one,one_mul]
      have pair : (1+f.sum low p qs (j+1)) * (1+f.unit q low j p) =
          1+f.sum low p (q::qs) j := by
        rw [right_distrib,one_mul,left_distrib,mul_one,f.disjoint,add_zero,sum,add_assoc]
      simp only [List.map_cons,pageProduct]
      rw [mul_assoc,← mul_assoc z,e,mul_assoc,← mul_assoc _ (1+_),pair,ih]
#print axioms transpose
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (low : Nat → Bool)
  (p : Path)
local notation "J" => Index Graph.Signed.Data × S
attribute [local instance] decB

def collected (ps : List PhaseClock.Plan) (a : Nat) :=
  let u := f.atHome p
  let H := u.enriched (f.bank p)
  fun x => H.windows (u.auxHalf S) (fun q => u.auxOp q S) x ps a

theorem reading (top : Nat) (hp : 0<v.b) (ht : 4096*v.b ≤ top) (z : Nat)
    (hz : 4096*v.b ≤ z) (n j : Nat) (eq : z=v.lower low j) (ok : v.barrier low j ≤ z)
    (x : J → K) (i : J) :
    let ps := Forest.windows v.b top hp ht z hz n
    let y := index i.1
    (f.sum low p ps j).app x i =
      if y.2.1 (Raw.number p) then
       f.collected p ps (v.barrier low j) (v.inlet p x y) (v.project p y,i.2) i.1.2.2.2
      else 0 := by
  have step (q : PhaseClock.Plan) (qs : List PhaseClock.Plan) (b : Nat) :
      f.collected p (q::qs) (v.barrier low b) (v.inlet p x (index i.1)) =
        (f.atHome p).via q low b (f.bank p) (v.inlet p x (index i.1)) +
          f.collected p qs (max (v.barrier low b) (q.D+1)) (v.inlet p x (index i.1)) := rfl
  have singleton (q : PhaseClock.Plan) (b : Nat) :
      (f.sum low p [q] b).app x i =
        if (index i.1).2.1 (Raw.number p) then
          f.collected p [q] (v.barrier low b) (v.inlet p x (index i.1))
            (v.project p (index i.1),i.2) i.1.2.2.2 else 0 := by
    rw [sum,sum,add_zero,step]
    simp only [unit,directed]
    split
    · exact (add_zero _).symm
    · rfl
  induction n generalizing j z with
  | zero => rw [Forest.windows];exact singleton _ _
  | succ n ih =>
    rw [Forest.windows]
    split
    · exact singleton _ _
    · have next : v.barrier low (j+1) = z+1 := by rw [barrier,eq]
      have e : z*2 = v.lower low (j+1) := by rw [eq,lower,lower,Nat.pow_succ];ac_rfl
      have u := ih (z*2) (by omega) (j+1) e (by omega)
      dsimp only at u ⊢
      rw [sum,Op.add_apply,u,step,next,Nat.max_eq_right (show v.barrier low j ≤ z+1 by omega)]
      simp only [unit,directed]
      split <;> first | rfl | exact add_zero _
#print axioms reading
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact.Cross Wiring
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (low : Nat → Bool)
  (hp : 0<v.b) (wt : v.forest.Below (Forest.capacity low v.m))
attribute [local instance] decB

include wt in
theorem collect (p : Path) (x : EntryClock.Data (Fin (2^v.bits) × S) K) (s : S) :
    sectionAt s (f.collected p (Forest.plans v.m v.b low v.large hp) 0 x) =
      idealCell v.forest v.U v.G (f.ops p) (sectionAt s x) := by
  let u := f.atHome p
  let score := value v.forest v.U v.G
  have ok := v.cells.bankScore S (physicalScore v.forest v.U v.G (ordinal v.m))
  have step := (v.cells.withBank S).raised (f.ops p) (f.stable p) (f.bank p)
    v.large v.b v.small _ ok
  let ps := Forest.plans v.m v.b low v.large hp
  obtain ⟨q,e,c⟩ := Forest.paidCap v.m v.b low v.large hp
  have bound (t : Fin (2^v.bits) × S) : ∃ q ∈ ps, score t.1 ≤ q.D :=
    ⟨q,e,Nat.le_trans (bounded v.forest v.U v.G _ wt _) c⟩
  have a := (u.enriched (f.bank p)).scored (u.auxHalf S) (fun q => u.auxOp q S)
    _ step ps bound x
  change f.collected p ps 0 x = _ at a
  rw [a]
  have b := (v.cells.withBank S).identify (f.ops p) (f.stable p) (f.bank p)
    v.large v.b v.small x
  refine (congrArg (sectionAt s) b).trans ?_
  rw [bankProduct]
  unfold idealCell
  rw [← pullProduct,retract]
  rfl

local notation "J" => Index Graph.Signed.Data × S

include wt in
theorem completeAt (p : Path) (x : J → K) (i : J) :
    let y := index i.1
    (f.sum low p (Forest.plans v.m v.b low v.large hp) 0).app x i =
      if y.2.1 (Raw.number p) then
        idealCell v.forest v.U v.G (f.ops p) (sectionAt i.2 (v.inlet p x y))
          (v.project p y) i.1.2.2.2 else 0 := by
  have a := f.reading low p _ hp (Forest.enough v.m v.b low v.large).1 _
    (Forest.enough v.m v.b low v.large).2 (2*v.b+64*v.m+1) 0
    (by simpa [Graph.Signed.Stationary.Grid.Wire.Series.clock] using v.clock_eq low 0)
    (Nat.zero_le _) x i
  refine a.trans ?_
  split
  · exact congrFun (congrFun (f.collect low hp wt p _ i.2) (v.project p (index i.1))) _
  · rfl
#print axioms completeAt
end EntryClock.Instance.Family

namespace EntryClock.Instance
open Lean.Grind Graph.Signed PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K)
abbrev Strip := Nat → Bool × Fin (2^v.bits)

def extract (x : Control) : v.Strip :=
  fun i => (x.2.1 i, Packet.low v.bits (x.2.2 i))

def embed (x : Control) (u : v.Strip) : Control :=
  (x.1,fun i => (u i).1,fun i => (x.2.2 i/2^v.bits)*2^v.bits + (u i).2.val)

theorem recover (x : Control) : v.embed x (v.extract x) = x :=
  Prod.ext rfl (Prod.ext rfl (funext (fun _ => Nat.div_add_mod' ..)))

theorem unwrap (x : Control) (u : v.Strip) (p : Path) :
    v.project p (v.embed x u) = (u (Raw.number p)).2 :=
  Fin.ext (Port.mod_at _ (u (Raw.number p)).2.isLt)

theorem reset (x : Control) (u : v.Strip) (p : Path) (z : Fin (2^v.bits)) :
    v.replaceAt p (v.embed x u) z =
      v.embed x (Wiring.Column.lower u (Raw.number p) z) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    simp only [embed,replaceAt,Wiring.Column.lower];split <;> rfl
  · funext i
    simp only [embed,replaceAt,Graph.Signed.put,Wiring.Column.lower,
      Port.div_at _ (u (Raw.number p)).2.isLt]
    split
    · next e => rw [e]
    · rfl

abbrev Plane (S : Type) := Wiring.Column.Index Nat (Fin (2^v.bits)) S
abbrev Space (S : Type) := Index Graph.Signed.Data × S

def sliceAt (y : Control) (x : Space S → K) (t : v.Plane S) :=
  x (bundle (v.embed y t.1) t.2.2,t.2.1)

theorem sectionAtPoint (x : Space S → K) (i : Space S) :
    v.sliceAt (index i.1) x (v.extract (index i.1),i.2,i.1.2.2.2) = x i := by
  rw [sliceAt,recover];rfl
#print axioms reset
end EntryClock.Instance

namespace EntryClock.Instance.Family
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross Wiring
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (low : Nat → Bool)
  (hp : 0<v.b) (wt : v.forest.Below (Forest.capacity low v.m))

def ideal (p : Path) : Op K (v.Plane S) :=
  Column.atom S (Raw.number p) (idealCell v.forest v.U v.G (f.ops p))
    (idealRows _ _ _ (f.common p))

local notation "ps" => Forest.plans v.m v.b low v.large hp

include wt in
theorem leaf_eq (p : Path) (y : Control) (x : Space S → K) :
    v.sliceAt y ((f.sum low p ps 0).app x) = (f.ideal p).app (v.sliceAt y x) := by
  funext t
  obtain ⟨u,s,d⟩ := t
  rw [sliceAt,f.completeAt low hp wt]
  simp only [show index (bundle (v.embed y u) d) = v.embed y u from rfl,
    v.unwrap,ideal,Column.atom]
  change (if (u (Raw.number p)).1 then _ else 0) = _
  split
  · apply congrFun
    apply congrFun
    apply congrArg
    funext z d'
    simp only [sectionAt,inlet,Column.read,sliceAt,v.reset]
  · rfl

include wt in
theorem cells (homes : List Path) (y : Control) (x : Space S → K) :
    v.sliceAt y ((f.applyAll low homes ps 0).app x) =
      (pageProduct (homes.map f.ideal)).app (v.sliceAt y x) := by
  rw [f.transpose]
  induction homes with
  | nil => simp only [List.map_nil,pageProduct]
           funext t;simp only [sliceAt,Op.one_apply]
  | cons p homes ih =>
    rw [List.map_cons,List.map_cons,pageProduct,pageProduct,Op.mul_apply,Op.mul_apply]
    have eq (u : Space S → K) :
        v.sliceAt y ((1+f.sum low p ps 0).app u) =
          (1+f.ideal p).app (v.sliceAt y u) := by
      funext t
      have c := congrFun (f.leaf_eq low hp wt p y u) t
      simp only [sliceAt,Op.add_apply,Op.one_apply] at c ⊢
      rw [c]
    rw [eq,ih]

include wt in
theorem output (h : Nat) (x : Space S → K) (i : Space S) :
    let y := index i.1
    (f.applyAll low (Stationary.leaves [] h) ps 0).app x i =
      (pageProduct ((Stationary.leaves [] h).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) := by
  intro y
  rw [← f.cells low hp wt]
  exact (v.sectionAtPoint _ i).symm
#print axioms output
end EntryClock.Instance.Family

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross Wiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
    (g w b : Nat) (fit : w≤g) (l : 10≤m) (small : b<2^(8*m+8))

def template :=
  dft e low g w 0 b fit l small ⟨fun _ _ => id,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem network_output (hp : 0<b) (h n pad : Nat) (x : Space (Aux w n pad) → K)
    (i : Space (Aux w n pad)) :
    let v := template e low g w b fit l small
    let f := v.network g w n pad fit
    let ps := Forest.plans m b low l hp
    let homes := Stationary.leaves [] h
    let y := index i.1
    (f.applyAll low homes ps 0).app x i =
      (pageProduct (homes.map f.ideal)).app (v.sliceAt y x) (v.extract y,i.2,i.1.2.2.2) := by
  intro v f ps homes y
  exact f.output low hp (Forest.ceiling e low m) h x i
#print axioms network_output
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)
  (R : Defect (Fin (2^v.bits) × S) K)
local notation "J" => Index Graph.Signed.Data × S

def test (K S : Type) [CommRing K] := Native.masks K (fun i : Index Graph.Signed.Data × S => index i.1)
def sub (p : Path) (x : Control) :=
  ((Stationary.leaves p (h-p.length)).map (fun r => v.scale low j r x)).sum
def load (p : Path) (x : Control) := (v.sub low h j p x).natAbs

theorem preserve (p : Path) (b : Bool) (t : Path)
    (ht : t ∈ Stationary.leaves ((!b)::p) (h-(p.length+1))) (x : Control)
    (z : Fin (2^v.bits)) : v.load low h j (b::p) (v.replaceAt t x z) = v.load low h j (b::p) x := by
  unfold load sub
  rw [List.length_cons]
  apply congrArg Int.natAbs
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => v.unaffected low j t r
    ((leaf_len ht).trans (leaf_len hr).symm) (Stationary.separate hr ht) x z)

theorem untouched (p : Path) (testBit : Control → Bool)
    (fixed : ∀ x z, testBit (v.replaceAt p x z) = testBit x) :
    (test K S).cut testBit * v.directed q low j R p =
      v.directed q low j R p * (test K S).cut testBit := by
  apply Op.point
  intro x i
  let y := index i.1
  let m := (test K S).cut testBit
  have a : v.inlet p (m.app x) y = v.inlet p (if testBit y then x else fun _ => 0) y := by
    funext u d
    change (if testBit (v.replaceAt p y u.1) then _ else 0) = _
    rw [fixed];split <;> rfl
  have e : (v.directed q low j R p).app (m.app x) i =
      (v.directed q low j R p).app (if testBit y then x else fun _ => 0) i := by
    simp only [directed,show index i.1=y from rfl,a]
  rw [Op.mul_apply,Op.mul_apply,e]
  change (if testBit y then _ else 0) = _
  split
  · rfl
  · exact (Op.app_zero _ _).symm
#print axioms untouched
end EntryClock.Instance

namespace EntryClock.Instance.Family
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def block (p : Path) := (Stationary.leaves p (h-p.length)).map (f.unit q low j)

def external : LocalProduct.Bank (test K S) where
  load := v.load low h j
  call p := pageProduct (f.block q low h j p)

theorem mul_append {R : Type} [Ring R] (xs ys : List R) :
    pageProduct (xs++ys) = pageProduct xs * pageProduct ys := by
  induction xs with
  | nil => rw [List.nil_append,pageProduct,one_mul]
  | cons x xs ih => rw [List.cons_append,pageProduct,ih,pageProduct,mul_assoc]

theorem order (ps ts : List Path) :
    pageProduct (ps.map (f.unit q low j)) * pageProduct (ts.map (f.unit q low j)) =
    pageProduct (ts.map (f.unit q low j)) * pageProduct (ps.map (f.unit q low j)) := by
  symm
  apply commuteProduct
  intro y hy
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
  symm
  apply commuteProduct
  intro z hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
  exact (f.atHome p).exchange q low j (f.bank p) (f.atHome t) q low j (f.bank t)
     f.library (f.common p) (f.common t) p t

theorem sound : (f.external q low h j).Sound h := by
  have depth (p : Path) (hp : p.length<h) : h-p.length = h-(p.length+1)+1 := by omega
  constructor
  · intro p hp x
    simp only [external,load,sub,List.length_cons,depth p hp,Stationary.leaves,
      List.map_append,List.sum_append]
    omega
  · intro p hp b
    simp only [external,block,List.length_cons,depth p hp,Stationary.leaves,
      List.map_append,mul_append]
    cases b
    · rfl
    · exact f.order q low j _ _
  · intro p hp b d
    unfold external
    dsimp only [block]
    apply commuteProduct
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rw [List.length_cons] at ht
    apply (f.atHome t).untouched q low j (f.bank t) t
    intro x z
    unfold LocalProduct.gate
    exact congrArg (fun i => decide (d≤i)) (v.preserve low h j p b t ht x z)
  · intro p hp x
    have a : v.load low h j p x = (v.scale low j p x).natAbs := by
      simp [load,sub,hp,Stationary.leaves]
    change v.load low h j p x ≤ 1
    rw [a]
    cases j <;> simp only [scale,Home.grade] <;> split <;> first | decide | (split <;> decide)
#print axioms sound
end EntryClock.Instance.Family
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperVolume
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512

theorem transport {X Y : Type} (xs : List X) (read : X → Y)
    (p : X → Nat) (f : Y → Nat) (e : ∀ i, p i=f (read i))
    {C M B : Nat} (a : Bound xs p C M B) :
    Bound (xs.map read) f C M B := by
  have h (k : Nat) (ys : List X) : moments (ys.map read) f k = moments ys p k := by
    induction ys with
    | nil => rfl
    | cons y ys ih => unfold moments at *;rw [List.map_cons,sum,sum,ih,e]
  constructor
  · rw [h,List.length_map];exact a.two
  · rw [h,List.length_map];exact a.four
  · rw [h,List.length_map];exact a.six

variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (j : Nat)

def chart (v : Instance K) (q : PhaseClock.Plan) (low : Nat → Bool) (h k : Nat)
    (st : EntryClock.Stage) (j : Nat) :=
  let t := v.schedule q low h k st 1 0 j
  (Stationary.Homes.ranks (Deck.full t.H t.m t.R t.w)).map Deck.atRank

theorem Family.grades (hv : v.Encoded low) :
    (f.external q low h j).Grades (v.chart q low h k st j) (Series.density j) h := by
  let t := v.schedule q low h k st 1 0 j
  have a : t.v.height=h := by unfold t;cases j <;> rfl
  have r : ∀ p : Path, p.length=t.v.height → t.v.Interval p (Series.density j) :=
    fun p hp => v.scheduled q low h k st 1 0 hv j p (hp.trans a)
  have b := t.v.laws r
  intro p n hp
  have u := t.v.estimate (Deck.Cell.all_ok ..) b.1 b.2 p n (hp.trans a.symm)
  apply transport _ _ _ _ _ u
  intro i
  change _ = v.load low h j p (Deck.atRank i)
  unfold load sub Deck.mass Deck.subtotal Stationary.Homes.sum
  rw [show h-p.length=n by omega]
  apply congrArg Int.natAbs
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have len : y.length=h := (leaf_len hy).trans hp
  cases j with
  | zero =>
    change v.points q low h k st 0 _ _ = _
    unfold points
    rw [Deck.score,ite_eq_left (show y.length=(v.schedule q low h k st 1 0 0).v.height from len)]
    rfl
  | succ j => exact v.clipped_eq q low h k st j y len _
#print axioms Family.grades
end EntryClock.Instance

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h k : Nat) (st : EntryClock.Stage) (j : Nat)
  {H : ProgramOp K S} {ell : Nat}
  {sup : Supplier (Native.action K (Space S)) (f.list q low h j) H ell}
  (w : PaperCompact.Window sup) (B : Nat)

theorem exterior (same : w.grade = fun i => v.offset low h j (index i.1))
    (lo : w.low+B=2^h) (hi : w.high=2^h+B) :
    LocalProduct.project (test K S) ((f.external q low h j).load []) (B+1) = 1-w.M := by
  rw [← OneTail.outside w B lo hi]
  apply congrArg (Native.filter K)
  funext i
  rw [same]
  exact (congrArg (fun r => decide (B+1≤r)) (v.absolute low h j (index i.1))).symm

def outsideCost (B : Nat) :=
  (f.external q low h j).bill (v.chart q low h k st j) (B+1) h

theorem paired (hv : v.Encoded low) (wide : (Series.density j)^7 ≤ 2^h)
    (same : w.grade = fun i => v.offset low h j (index i.1))
    (lo : w.low+B=2^h) (hi : w.high=2^h+B) (base : 484*2^h ≤ Series.density j*B^2)
    (F : Nat → ProgramOp K S) (links : ∀ i, OneTail.Rel (w.L i) (w.A i) H (F i))
    (inv : Division K) (x : ProgramOp K S) :
    let cost := f.outsideCost q low h k st j B
    OneTail.run w (Native.liftDivision inv) (OneTail.tailBank w B) F x (cost.1*x) =
      pageProduct (f.list q low h j) * x ∧ 48*cost.2 ≤ (v.chart q low h k st j).length := by
  have rad := Nat.le_trans base (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B) 2))
  exact OneTail.paired w (Native.liftDivision inv) (OneTail.ready w B links)
    (Native.nested K (fun i : Space S => index i.1)) (f.sound q low h j)
    (f.grades q low h k st j hv) (Series.fit (Series.positive j) wide rad)
    (Nat.succ_pos _) (Series.positive j) rad (f.exterior q low h j w B same lo hi) rfl (f.pages q low h j) x
#print axioms paired
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def radius (h j : Nat) := Series.cut (Series.density j) (2^h)

structure Layer where
  H : ProgramOp K S
  ell : Nat
  sup : Supplier (Native.action K (Space S)) (f.list q low h j) H ell
  rise : PaperSupport.Gap (fun i => v.offset low h j (index i.1)+sup.label i) Op.app 1 H
  F : Nat → ProgramOp K S
  links :
    let b := radius h j
    let w := Native.window sup (fun i => v.offset low h j (index i.1)) (2^h-b) (2^h+b) rise
    ∀ i, OneTail.Rel (w.L i) (w.A i) H (F i)

variable {f q low h j} (r : Layer f q low h j)
def Layer.cost := f.outsideCost q low h 0 (.entry .forward) j (radius h j)
def Layer.apply (inv : Division K) (x : ProgramOp K S) :=
  let b := radius h j
  let w := Native.window r.sup (fun i => v.offset low h j (index i.1)) (2^h-b) (2^h+b) r.rise
  OneTail.run w (Native.liftDivision inv) (OneTail.tailBank w b) r.F x
    ((Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=j)).1*x)

theorem Layer.realizes (hv : v.Encoded low) (room : 484≤2^h) (wide : (Series.density j)^7 ≤ 2^h)
    (inv : Division K) (x : ProgramOp K S) :
    r.apply inv x = pageProduct (f.list q low h j)*x ∧
    48*(Layer.cost (f:=f) (q:=q) (low:=low) (h:=h) (j:=j)).2 ≤
      (v.chart q low h 0 (.entry .forward) j).length := by
  let b := radius h j
  let w := Native.window r.sup (fun i => v.offset low h j (index i.1)) (2^h-b) (2^h+b) r.rise
  obtain ⟨base,small,_⟩ := Series.exact_cut (Series.positive j) wide
  have lim : b ≤ 2^h := by
    apply Nat.le_of_not_lt
    intro e
    have u := Nat.mul_le_mul_right (2^h) room
    rw [← Nat.pow_two] at u
    have t := Nat.le_trans u (Nat.pow_le_pow_left (show 2^h ≤ b-1 by omega) 2)
    exact Nat.not_lt_of_ge (Nat.le_trans t (Nat.le_mul_of_pos_left _ (Series.positive j))) small
  exact f.paired q low h 0 (.entry .forward) j w b hv wide rfl
    (Nat.sub_add_cancel lim) rfl base r.F r.links inv x
#print axioms Layer.realizes
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K I : Type} [CommRing K]

theorem joint {a b : I → Nat} {r s : Nat} {u : Op K I}
    (ha : Gap a Op.app r u) (hb : Gap b Op.app s u) :
    Gap (fun i => a i+b i) Op.app (r+s) u := by
  intro d x hx i hi
  change a i + b i < d+(r+s) at hi
  by_cases h : a i < r
  · exact ha 0 x (by intro t e;omega) i (by omega)
  by_cases k : b i < s
  · exact hb 0 x (by intro t e;omega) i (by omega)
  let y := fun t => if a i-r < a t then x t else 0
  let z := fun t => if a i-r < a t then 0 else x t
  have e : x = fun t => y t + z t := by
    funext t
    unfold y z
    split <;> simp only [add_zero,AddCommMonoid.zero_add]
  have ya : High a (a i-r+1) y := fun t ht => ite_eq_right (by omega)
  have zb : High b (b i-s+1) z := by
    intro t ht
    unfold z
    split
    · rfl
    exact hx t (by dsimp;omega)
  rw [e,u.linear,ha _ y ya i (by omega),hb _ z zb i (by omega),add_zero]

theorem joint_of_difference {a b : I → Nat} {u v : Op K I}
    (hu : Gap a Op.app 0 u) (hv : Gap a Op.app 1 v)
    (hl : Gap b Op.app 0 v) (hs : Gap b Op.app 1 (u-v)) :
    Gap (fun i => a i+b i) Op.app 1 u := by
  have hd : Gap a Op.app 0 (u-v) := by
    intro d x hx i hi
    rw [Op.sub_apply,hu d x hx i hi,hv d x hx i (by omega),AddCommGroup.sub_self]
  intro d x hx i hi
  have e := joint hd hs d x hx i hi
  rw [Op.sub_apply,joint hv hl d x hx i hi] at e
  grind (ematch := 0)

variable {S : Type} {v : Instance K} {f : Family v S} {q : PhaseClock.Plan}
  {low : Nat → Bool} {h j : Nat} {H : ProgramOp K S} {ell : Nat}

theorem jointRise (sup : Supplier (Native.action K (Space S)) (f.list q low h j) H ell)
    (mono : Gap (fun i => v.offset low h j (index i.1)) Op.app 0 H) :
    Gap (fun i => v.offset low h j (index i.1)+sup.label i) Op.app 1 H :=
  joint_of_difference mono (f.raises q low h j) sup.diagonal sup.strict
#print axioms jointRise
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

theorem switches (c : Space S → Nat) (r : Nat)
    (move : ∀ p ∈ Stationary.leaves [] h, ∀ i : Space S, i.1.2.1 (Raw.number p) = true →
      ∀ z d, c (bundle (v.replaceAt p (index i.1) z) d,i.2)+r ≤ c i) :
    Gap c Op.app r (pageSum (f.list q low h j)) := by
  intro d x hx i hi
  let y := index i.1
  change c i < d+r at hi
  unfold list
  generalize Stationary.leaves [] h = xs at *
  induction xs with
  | nil => exact Op.zero_apply x i
  | cons p xs ih =>
    rw [List.map_cons,pageSum,Op.add_apply,ih (fun t ht => move t (List.mem_cons_of_mem _ ht)),add_zero]
    by_cases hy : y.2.1 (Raw.number p)=true
    · obtain ⟨g,hg,e⟩ := (f.atHome p).row q low j (f.bank p) f.library (f.common p) p y i.2
      have eq : (fun (z : Fin (2^v.bits)) k => x (bundle (v.replaceAt p y z) k,i.2)) = (fun _ _ => 0) := by
        funext z k
        apply hx (bundle (v.replaceAt p y z) k,i.2)
        have u := move p (List.mem_cons_self ..) i hy z k
        unfold y;omega
      exact (e y rfl rfl x i.1.2.2.2).trans (congrFun ((congrArg g eq).trans hg.none) _)
    exact ite_eq_right hy

def occupancy (xs : List Path) (y : Control) :=
  (xs.filter (fun p => y.2.1 (Raw.number p))).length

theorem resetPage (xs : List Path) (p : Path) (hp : p ∈ xs) (y : Control)
    (hy : y.2.1 (Raw.number p)=true) (z : Fin (2^v.bits)) :
    occupancy xs (v.replaceAt p y z) + 1 ≤ occupancy xs y := by
  suffices ∀ ts : List Path, occupancy ts (v.replaceAt p y z) ≤ occupancy ts y ∧
      (p ∈ ts → occupancy ts (v.replaceAt p y z) + 1 ≤ occupancy ts y) from (this xs).2 hp
  intro ts
  induction ts with
  | nil => simp [occupancy]
  | cons t ts ih =>
    unfold occupancy at *
    rw [List.filter_cons,List.filter_cons,List.mem_cons]
    by_cases hk : Raw.number t = Raw.number p
    · simp only [replaceAt,hk,hy,ite_true,Bool.false_eq_true,ite_false,List.length_cons] at *
      omega
    · have ne : p ≠ t := fun e => hk (e ▸ rfl)
      simp only [replaceAt,hk,ite_false,ne,false_or] at *
      split <;> grind

theorem countGap : Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1))
    Op.app 1 (pageSum (f.list q low h j)) :=
  f.switches q low h j _ 1 (fun p hp i hi z _ => resetPage _ p hp (index i.1) hi z)
#print axioms countGap
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def sign (K S : Type) [CommRing K] (k : Nat) : ProgramOp K S where
  app x i := twist (i.1.2.1 k) (x i)
  linear x y i := by dsimp only [twist]; split <;> grind

theorem hit (k : Nat) (p : Path) :
    delta (f.unit q low j p) (sign K S k) =
      if Raw.number p = k then -(f.unit q low j p) - f.unit q low j p else 0 := by
  apply Op.point
  intro x i
  let y := index i.1
  let U := f.unit q low j p
  rw [delta,Op.sub_apply,Op.mul_apply,Op.mul_apply]
  have sy : (sign K S k).app (U.app x) i = twist (y.2.1 k) (U.app x i) := rfl
  rw [sy]
  obtain ⟨g,hg,e⟩ := (f.atHome p).row q low j (f.bank p) f.library (f.common p) p y i.2
  have r (x : Space S → K) : U.app x i =
      g (fun z d => x (bundle (v.replaceAt p y z) d,i.2)) i.1.2.2.2 := e y rfl rfl x _
  by_cases he : Raw.number p = k
  · rw [ite_eq_left he,Op.sub_apply,Op.neg_apply]
    have a : twist (y.2.1 k) (U.app x i) = -(U.app x i) := by
      cases hv : y.2.1 k with
      | true => rfl
      | false =>
        have z : U.app x i = 0 := ite_eq_right (show ¬ y.2.1 (Raw.number p)=true by rw [he,hv];decide)
        rw [z];unfold twist;grind
    rw [a,r ((sign K S k).app x),r x]
    simp only [sign,bundle,replaceAt,he,ite_true,twist,Bool.false_eq_true,ite_false]
  rw [ite_eq_right he,Op.zero_apply,r ((sign K S k).app x),r x]
  simp only [sign,bundle,replaceAt,Ne.symm he,ite_false]
  cases hv : y.2.1 k with
  | false => exact AddCommGroup.sub_self _
  | true =>
    have a := hg.distribute (fun z d => x (bundle (v.replaceAt p y z) d,i.2)) (-1)
    simp only [Ring.neg_mul,one_mul,bundle,replaceAt] at a
    simp only [twist,ite_true]
    rw [a,AddCommGroup.sub_self]

theorem signSecond (k : Nat) :
    let D := pageSum (f.list q low h j)
    delta D (delta D (sign K S k)) = 0 := by
  intro D
  have step (p : Path) : f.unit q low j p * D = D * f.unit q low j p := by
    unfold D list
    generalize Stationary.leaves [] h = xs
    induction xs with
    | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
    | cons t xs ih =>
      have e : f.unit q low j p * f.unit q low j t = f.unit q low j t * f.unit q low j p :=
        (f.atHome p).exchange q low j (f.bank p) (f.atHome t) q low j (f.bank t)
          f.library (f.common p) (f.common t) p t
      rw [List.map_cons,pageSum,left_distrib,right_distrib,e,ih]
  suffices ∀ ps : List Path, delta D (delta (pageSum (ps.map (f.unit q low j))) (sign K S k)) = 0 from
    this (Stationary.leaves [] h)
  intro ps
  induction ps with
  | nil => rw [List.map_nil,pageSum];unfold delta;grind (ematch := 0)
  | cons p ps ih =>
    have h₁ : delta D (delta (f.unit q low j p) (sign K S k))=0 := by
      rw [f.hit]
      have := step p
      split
      · unfold delta
        rw [show ∀ a b : ProgramOp K S, (-a-a)*b = -(a*b)-a*b by intros;grind,
          show ∀ a b : ProgramOp K S, b*(-a-a) = -(b*a)-b*a by intros;grind,this,AddCommGroup.sub_self]
      · rw [delta,mul_zero,zero_mul,AddCommGroup.sub_self]
    rw [List.map_cons,pageSum]
    rw [show ∀ a b d s : ProgramOp K S, delta d (delta (a+b) s) = delta d (delta a s)+delta d (delta b s) by intros;unfold delta;grind (ematch := 0),h₁,ih,add_zero]
#print axioms signSecond
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

local notation "D" => pageSum (f.list q low h j)

inductive Framed : ProgramOp K S → Prop where
  | edge (k : Nat) : Framed (sign K S k)
  | clear (X) : X * D = D * X → Framed X
  | sum {X Y} : Framed X → Framed Y → Framed (X+Y)
  | diff {X Y} : Framed X → Framed Y → Framed (X-Y)
  | left {X Y} : Framed Y → X * D = D * X → Framed (X*Y)
  | right {X Y} : Framed X → Y * D = D * Y → Framed (X*Y)

theorem Framed.second {X} (a : f.Framed q low h j X) : delta D (delta D X) = 0 := by
  induction a with
  | edge k => exact f.signSecond q low h j k
  | clear x e => rw [delta,delta,e,AddCommGroup.sub_self,mul_zero,zero_mul,AddCommGroup.sub_self]
  | sum x y u w =>
    rw [show ∀ a b d : ProgramOp K S, delta d (delta d (a+b)) = delta d (delta d a)+delta d (delta d b)
      by intros;unfold delta;grind (ematch := 0),u,w,add_zero]
  | diff x y u w =>
    rw [show ∀ a b d : ProgramOp K S, delta d (delta d (a-b)) = delta d (delta d a)-delta d (delta d b)
      by intros;unfold delta;grind (ematch := 0),u,w,AddCommGroup.sub_self]
  | @left x y _ e ih =>
    have r (z : ProgramOp K S) : delta D (x*z) = x*delta D z := by
      rw [delta,delta,← mul_assoc _ x,← e];grind (ematch := 0)
    rw [r,r,ih,mul_zero]
  | @right x y _ e ih =>
    have r (z : ProgramOp K S) : delta D (z*y) = delta D z*y := by
      rw [delta,delta,mul_assoc z y,e];grind (ematch := 0)
    rw [r,r,ih,zero_mul]
#print axioms Framed.second
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def pin (K : Type) [CommRing K] (label : I → Nat) (u : Nat) :=
  Native.filter K (fun i => decide (label i = u))

theorem strict {X Y : Op K I} {c : I → Nat}
    (mx : Gap c Op.app 0 X) (my : Gap c Op.app 0 Y)
    (matchAt : ∀ d, pin K c d * X * pin K c d = pin K c d * Y * pin K c d) :
    Gap c Op.app 1 (X-Y) := by
  intro d x hx i hi
  rw [Op.sub_apply]
  by_cases a : c i = d
  · let t := pin K c d
    let z := fun u => if c u = d then 0 else x u
    have e : x = fun u => t.app x u + z u := by
      funext u
      simp only [t,pin,Native.read,decide_eq_true_eq,z]
      split <;> simp only [add_zero,AddCommMonoid.zero_add]
    have hz : High c (d+1) z := by
      intro u hu
      unfold z
      split
      · rfl
      exact hx u (by omega)
    have eq := congrArg (fun r : Op K I => r.app x i) (matchAt d)
    simp only [Op.mul_apply,pin,Native.read,a,decide_true,ite_true] at eq
    rw [e,X.linear,Y.linear,mx _ z hz i hi,my _ z hz i hi,add_zero,add_zero]
    exact (show _ from (congrArg (fun k => k - Y.app (t.app x) i) eq).trans (AddCommGroup.sub_self _))
  rw [mx d x hx i (by omega),my d x hx i (by omega),AddCommGroup.sub_self]

structure Circuit where
  H : ProgramOp K S
  ell : Nat
  label : (Nat → Bits.Word) → S → Fin ell
  labelUp : Gap (fun i => (label i.1.1 i.2).val) Op.app 0 H
  equal : ∀ d, let p := pin K (fun i : Space S => (label i.1.1 i.2).val) d
    p*H*p = p*pageSum (f.list q low h j)*p
  pages : Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1)) Op.app 1 H
  grade : Gap (fun i => v.offset low h j (index i.1)) Op.app 0 H
  frame : f.Framed q low h j H

variable {f q low h j} (a : Circuit f q low h j)

def Circuit.supply : Supplier (Native.action K (Space S)) (f.list q low h j) a.H a.ell :=
  let c := fun i : Space S => (a.label i.1.1 i.2).val
  have d := f.switches q low h j c 0 (fun _ _ _ _ _ _ => Nat.le_refl _)
  { label := c
    count i := occupancy (Stationary.leaves [] h) (index i.1)
    labels i := (a.label i.1.1 i.2).isLt
    counts i := by rw [list,List.length_map];exact List.length_filter_le ..
    diagonal := d
    strict := strict a.labelUp d a.equal
    page := a.pages
    second := Framed.second _ _ _ _ _ a.frame }

def Circuit.layer : Layer f q low h j :=
  let s := a.supply
  let b := radius h j
  let w := Native.window s (fun i => v.offset low h j (index i.1)) (2^h-b) (2^h+b) (jointRise s a.grade)
  { H := a.H
    ell := a.ell
    sup := s
    rise := jointRise s a.grade
    F t := OneTail.tailBank w b t * a.H * OneTail.tailBank w b t
    links t := OneTail.completed w b t a.H a.grade }
#print axioms Circuit.layer
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def cut (c : I → Nat) (d : Nat) (X : Op K I) := pin K c d * X * pin K c d

theorem cutSum (c : I → Nat) (d : Nat) (X Y : Op K I) :
    cut c d (X+Y) = cut c d X + cut c d Y := by
  rw [cut,cut,cut,left_distrib,right_distrib]

theorem cutMul {c : I → Nat} (d : Nat) {X Y : Op K I}
    (x : Gap c Op.app 0 X) (y : Gap c Op.app 0 Y) :
    cut c d (X*Y) = cut c d X * cut c d Y := by
  let p := pin K c d
  have sq : p*p=p := by
    apply Op.point
    intro z i
    simp only [p,pin,Op.mul_apply,Native.read]
    split <;> rfl
  have cancel : p * X * ((1-p)*(Y*p)) = 0 := by
    apply Op.point
    intro z i
    have u : High c d (p.app z) := by
      intro r hr
      simp only [p,pin,Native.read,decide_eq_true_eq,ite_eq_right (show c r ≠ d by omega)]
    have w : High c (d+1) (((1-p)*(Y*p)).app z) := by
      intro r hr
      simp only [Op.mul_apply,Op.sub_apply,Op.one_apply,p,pin,Native.read,decide_eq_true_eq]
      split
      · rw [AddCommGroup.sub_self]
      · rw [show Y.app ((Native.filter K (fun i => decide (c i=d))).app z) r = 0 from
          y d _ u r (by omega),AddCommGroup.sub_self]
    rw [Op.zero_apply,Op.mul_apply,Op.mul_apply]
    by_cases r : c i = d
    · simp only [p,pin,Native.read,r,decide_true,ite_true]
      exact x _ _ w i (by omega)
    simp only [p,pin,Native.read,decide_eq_true_eq,r,ite_false]
  simp only [cut,← mul_assoc]
  change p*X*Y*p = p*X*p*p*Y*p
  rw [mul_assoc (p*X) p p,sq]
  simp only [Ring.sub_eq_add_neg,right_distrib,left_distrib,Ring.neg_mul,Ring.mul_neg,
    one_mul,← mul_assoc] at cancel
  grind (ematch := 0)
#print axioms cutMul
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

theorem follow {X Y : Op K I} {c : I → Nat} {a b : Nat}
    (x : Gap c Op.app a X) (y : Gap c Op.app b Y) : Gap c Op.app (b+a) (X*Y) := by
  intro d z hz i hi
  exact x (d+b) _ (y d z hz) i (by omega)

theorem combine {X Y : Op K I} {c : I → Nat} {a : Nat}
    (x : Gap c Op.app a X) (y : Gap c Op.app a Y) : Gap c Op.app a (X+Y) := by
  intro d z hz i hi
  rw [Op.add_apply,x d z hz i hi,y d z hz i hi,add_zero]

structure Sweep where
  ell : Nat
  label : (Nat → Bits.Word) → S → Fin ell
  A : ProgramOp K S
  U : ProgramOp K S
  V : ProgramOp K S
  B : ProgramOp K S
  R : ProgramOp K S
  flags : ∀ X ∈ [U,V,B,R], X * pageSum (f.list q low h j) = pageSum (f.list q low h j) * X
  edge : f.Framed q low h j A
  moving : ∀ X ∈ [U,V,B,R,A], Gap (fun i => v.offset low h j (index i.1)) Op.app 0 X
  triangular : ∀ X ∈ [U,V,B,R,A], Gap (fun i => (label i.1.1 i.2).val) Op.app 0 X
  keep : ∀ X ∈ [U,V,B,R], Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1)) Op.app 0 X
  lift : Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1)) Op.app 1 A
  leading : ∀ d, let p := cut (fun i : Space S => (label i.1.1 i.2).val) d
    (p U+p V*p B*p R)*p A = p (pageSum (f.list q low h j))

variable {f q low h j} (a : Sweep f q low h j)

theorem Sweep.moves {c : Space S → Nat} {r : Nat}
    (k : ∀ X ∈ [a.U,a.V,a.B,a.R], Gap c Op.app 0 X) (z : Gap c Op.app r a.A) :
    Gap c Op.app r ((a.U+a.V*a.B*a.R)*a.A) :=
  follow (combine (k a.U (by simp)) (follow (follow (k a.V (by simp))
    (k a.B (by simp))) (k a.R (by simp)))) z

def Sweep.circuit : Circuit f q low h j where
  H := (a.U+a.V*a.B*a.R)*a.A
  ell := a.ell
  label := a.label
  labelUp := a.moves (fun X hx => a.triangular X (by simp at hx ⊢;grind)) (a.triangular a.A (by simp))
  equal := by
    intro d
    let c := fun i : Space S => (a.label i.1.1 i.2).val
    have v := a.triangular a.V (by simp)
    have b := a.triangular a.B (by simp)
    have r := a.triangular a.R (by simp)
    have y := follow v b
    have z := follow y r
    change cut c d _ = cut c d _
    rw [cutMul d (combine (a.triangular a.U (by simp)) z) (a.triangular a.A (by simp)),
      cutSum,cutMul d y r,cutMul d v b]
    exact a.leading d
  pages := a.moves a.keep a.lift
  grade := a.moves (fun X hx => a.moving X (by simp at hx ⊢;grind)) (a.moving a.A (by simp))
  frame := .left a.edge (by
    let D := pageSum (f.list q low h j)
    have u := a.flags a.U (by simp)
    have b := a.flags a.B (by simp)
    have r := a.flags a.R (by simp)
    have k := a.flags a.V (by simp)
    rw [right_distrib,left_distrib,u,mul_assoc _ a.R,r,← mul_assoc _ _ a.R,mul_assoc a.V a.B,b,
      ← mul_assoc a.V,k,mul_assoc,mul_assoc,mul_assoc])

def Sweep.layer : Layer f q low h j :=
  let c := a.circuit
  let s := c.supply
  let b := radius h j
  let w := Native.window s (fun i => v.offset low h j (index i.1)) (2^h-b) (2^h+b) (jointRise s c.grade)
  let T := OneTail.tailBank w b
  let clip := fun t X => T t * X * T t
  { H := c.H
    ell := c.ell
    sup := s
    rise := jointRise s c.grade
    F t := (clip t a.U + clip t a.V * clip t a.B * clip t a.R) * clip t a.A
    links := by
      intro _ _ t
      have step (X) (hx : X ∈ [a.U,a.V,a.B,a.R,a.A]) := OneTail.completed w b t X (a.moving X hx)
      exact ((step a.U (by simp)).add (((step a.V (by simp)).mul
        (step a.B (by simp))).mul (step a.R (by simp)))).mul (step a.A (by simp)) }
#print axioms Sweep.layer
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)

inductive Chain : List PhaseClock.Plan → Nat → Type 1 where
  | done {j} : Chain [] j
  | more {q qs j} : Layer f q low h j → Chain qs (j+1) → Chain (q::qs) j

variable {f low h} {ps : List PhaseClock.Plan} {j : Nat}

def Chain.run (inv : Division K) :
    {ps : List PhaseClock.Plan} → {j : Nat} → Chain f low h ps j → ProgramOp K S → ProgramOp K S
  | _,_,.done,x => x
  | _,_,.more r rs,x => Chain.run inv rs (r.apply inv x)

theorem Chain.exact (inv : Division K) (hv : v.Encoded low)
    (room : 7*(14+6*(2*v.b+64*v.m)) ≤ h) (r : Chain f low h ps j)
    (bound : j+ps.length ≤ 2*v.b+64*v.m+2) (x : ProgramOp K S) :
    r.run inv x = f.applyAll low (Stationary.leaves [] h) ps j * x := by
  have large : 484≤2^h := Nat.le_trans (show 484 ≤ 2^9 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  induction r generalizing x with
  | done => rw [run,applyAll,one_mul]
  | @more q qs j a b ih =>
    rw [List.length_cons] at bound
    have size := wide (m:=v.m) (b:=v.b) (j:=j) (by omega) room
    rw [run,ih (by omega),(a.realizes hv large size inv x).1,applyAll,mul_assoc]
    rfl

theorem Chain.output (inv : Division K) (hv : v.Encoded low)
    (room : 7*(14+6*(2*v.b+64*v.m)) ≤ h) (hp : 0<v.b)
    (wt : v.forest.Below (Forest.capacity low v.m))
    (r : Chain f low h (Forest.plans v.m v.b low v.large hp) 0)
    (x : Space S → K) (i : Space S) :
    let y := index i.1
    (r.run inv 1).app x i =
      (pageProduct ((Stationary.leaves [] h).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) := by
  have b := Forest.lengthBound v.b _ hp (Forest.enough v.m v.b low v.large).1 _
    (Forest.enough v.m v.b low v.large).2 (2*v.b+64*v.m+1)
  rw [r.exact inv hv room (by unfold Forest.plans;omega),mul_one]
  exact f.output low hp wt h x i
#print axioms Chain.output
end EntryClock.Instance.Family
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperCutoff
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
    (g w b : Nat) (fit : w≤g) (l : 10≤m) (small : b<2^(8*m+8))

theorem ready (hp : 0<b) (h n pad : Nat)
    (room : 7*(14+6*(2*b+64*m)) ≤ h)
    (r : Family.Chain ((template e low g w b fit l small).network g w n pad fit)
      low h (Forest.plans m b low l hp) 0)
    (inv : Division K) (x : Space (Aux w n pad) → K) (i : Space (Aux w n pad)) :
    let v := template e low g w b fit l small
    let f := v.network g w n pad fit
    let y := index i.1
    (r.run inv 1).app x i =
      (pageProduct ((Stationary.leaves [] h).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) := by
  intro v f y
  have a : v.Encoded low := Forest.encoded e low m b
  exact r.output inv a room hp (Forest.ceiling e low m) x i
#print axioms ready
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K]

def Family.passes {v : Instance K} (f : Family v S) (low : Nat → Bool) (h : Nat)
    (ps : List Plan) (j : Nat)
    (supply : ∀ r : Fin ps.length, f.Sweep ps[r] low h (j+r.val)) : f.Chain low h ps j :=
  match ps with
  | [] => .done
  | q::qs => .more (supply ⟨0,Nat.succ_pos _⟩).layer
      (f.passes low h qs (j+1) (fun r => by
        rw [Nat.add_assoc,Nat.add_comm 1]
        exact supply ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩))

variable {m : Nat} {a : K} (e : a+a=1) (low : Nat → Bool)
    (g w b : Nat) (fit : w≤g) (l : 10≤m) (small : b<2^(8*m+8))

theorem swept (hp : 0<b) (h n pad : Nat)
    (room : 7*(14+6*(2*b+64*m)) ≤ h)
    (make : let f := (template e low g w b fit l small).network g w n pad fit
      let ps := Forest.plans m b low l hp
      ∀ r : Fin ps.length, f.Sweep ps[r] low h (0+r.val))
    (inv : Division K) (x : Space (Aux w n pad) → K) (i : Space (Aux w n pad)) :
    let v := template e low g w b fit l small
    let f := v.network g w n pad fit
    let ps := Forest.plans m b low l hp
    let y := index i.1
    ((f.passes low h ps 0 make).run inv 1).app x i =
      (pageProduct ((Stationary.leaves [] h).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) := by
  intro v f ps y
  exact ready e low g w b fit l small hp h n pad room (f.passes low h ps 0 make) inv x i
#print axioms swept
end EntryClock.Instance

namespace EntryClock.Wiring
open Lean.Grind
variable {K J : Type} [CommRing K]

theorem Piece.shift {p : Phases K} {f : Data J K → Nat → K}
    (h : Piece p f) (pass : ∀ i m x, p.T i (Pair.shift m x) = Pair.shift m (p.T i x))
    (x : Data J K) (m : Nat) :
    f (fun j => Pair.shift m (x j)) = Pair.shift m (f x) := by
  induction h with
  | get => rfl
  | zero => rfl
  | plus _ _ s t => dsimp only; rw [s,t];rfl
  | scale _ _ s => dsimp only;rw [s];rfl
  | call i _ s => dsimp only;rw [s,pass]
end EntryClock.Wiring
namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def Shifts := ∀ i m x, f.library.T i (Pair.shift m x) = Pair.shift m (f.library.T i x)

theorem shifted (v : Instance K) (g w n pad : Nat) (fit : w≤g) :
    (v.network g w n pad fit).Shifts := by
  intro i m x
  funext d
  simp only [network,Phases.paired,Pair.part,Pair.shift,Pair.exchange d _ m]

abbrev State (S : Type) := (Nat → Bits.Word) × S
abbrev Pick (K S : Type) := State S → K × State S × Nat
def jump (r : Pick K S) : ProgramOp K S where
  app x i :=
    let z := r (i.1.1,i.2)
    z.1 * x ((z.2.1.1,i.1.2.1,i.1.2.2.1,i.1.2.2.2 ^^^ z.2.2),z.2.1.2)
  linear _ _ _ := left_distrib ..

theorem jumpUnit (r : Pick K S) (p : Path) (shift : f.Shifts) :
    jump r * f.unit q low j p = f.unit q low j p * jump r := by
  apply Op.point
  intro x i
  let y := index i.1
  let z := r (i.1.1,i.2)
  let u : Control := (z.2.1.1,y.2)
  let c := (f.atHome p)
  let d := i.1.2.2.2
  obtain ⟨g,hg,e⟩ := c.uniformRow q low j (f.bank p) f.library (f.common p) p y
  rw [Op.mul_apply,Op.mul_apply]
  change z.1*(f.unit q low j p).app x (bundle u (d ^^^ z.2.2),z.2.1.2) =
    (f.unit q low j p).app ((jump r).app x) (bundle y d,i.2)
  unfold unit
  rw [e i.2 y rfl rfl,e z.2.1.2 u rfl rfl]
  let a := fun t d' => x (bundle (c.replaceAt p u t) d',z.2.1.2)
  change z.1*g a (d ^^^ z.2.2) = g (fun t d' => z.1 * Pair.shift z.2.2 (a t) d') d
  rw [hg.distribute,hg.shift shift]
  rfl

theorem jumpClear (r : Pick K S) (shift : f.Shifts) :
    jump r * pageSum (f.list q low h j) = pageSum (f.list q low h j) * jump r := by
  unfold list
  generalize Stationary.leaves [] h = ps
  induction ps with
  | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
  | cons p ps ih => rw [List.map_cons,pageSum,left_distrib,right_distrib,f.jumpUnit q low j r p shift,ih]
#print axioms jumpClear
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
abbrev Labels (S : Type) (ell : Nat) := (Nat → Bits.Word) → S → Fin ell

inductive Still (c : Labels S ell) : ProgramOp K S → Prop where
  | read (r : Pick K S) :
    (∀ i : State S, (r i).1 ≠ 0 → (c (r i).2.1.1 (r i).2.1.2).val ≤ (c i.1 i.2).val) → Still c (jump r)
  | add {X Y} : Still c X → Still c Y → Still c (X+Y)
  | sub {X Y} : Still c X → Still c Y → Still c (X-Y)
  | mul {X Y} : Still c X → Still c Y → Still c (X*Y)

theorem Still.keeps {c : Labels S ell} {X : ProgramOp K S} (ok : Still c X)
    (k : Space S → Nat)
    (step : ∀ i r s d, (c r s).val ≤ (c i.1.1 i.2).val →
        k ((r,i.1.2.1,i.1.2.2.1,d),s) ≤ k i) :
    Gap k Op.app 0 X := by
  induction ok with
  | read r e =>
    intro t x hx i hi
    let z := r (i.1.1,i.2)
    change z.1 * x ((z.2.1.1,i.1.2.1,i.1.2.2.1,i.1.2.2.2 ^^^ z.2.2),z.2.1.2) = 0
    by_cases u : z.1 = 0
    · rw [u,zero_mul]
    rw [hx _ (Nat.lt_of_le_of_lt (step i _ _ _ (e _ u)) hi),mul_zero]
  | add _ _ a b => exact combine a b
  | mul _ _ a b => exact follow a b
  | sub _ _ a b =>
    intro t x hx i hi
    rw [Op.sub_apply,a t _ hx i hi,b t _ hx i hi,AddCommGroup.sub_self]

theorem Still.clears {c : Labels S ell} {X : ProgramOp K S} (ok : Still c X) (s : f.Shifts) :
    X * pageSum (f.list q low h j) = pageSum (f.list q low h j) * X := by
  induction ok with
  | read r _ => exact f.jumpClear q low h j r s
  | add _ _ a b => rw [right_distrib,left_distrib,a,b]
  | mul _ _ a b => rw [mul_assoc,b,←mul_assoc,a,mul_assoc]
  | sub _ _ a b =>
    simp only [Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.neg_mul,Ring.mul_neg,a,b]

theorem Still.grade {c : Labels S ell} {X : ProgramOp K S} (ok : Still c X) (v : Instance K) :
    Gap (fun i => v.offset low h j (index i.1)) Op.app 0 X :=
  ok.keeps _ (fun _ _ _ _ _ => Nat.le_refl _)

theorem Still.count {c : Labels S ell} {X : ProgramOp K S} (ok : Still c X) :
    Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1)) Op.app 0 X :=
  ok.keeps _ (fun _ _ _ _ _ => Nat.le_refl _)

theorem Still.label {c : Labels S ell} {X : ProgramOp K S} (ok : Still c X) :
    Gap (fun i => (c i.1.1 i.2).val) Op.app 0 X :=
  ok.keeps _ (fun _ _ _ _ e => e)
#print axioms Still.clears
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

def dropPage (k : Nat) (y : Control) : Control :=
  (y.1,fun t => if t=k then false else y.2.1 t,y.2.2)

def finish (K S : Type) [CommRing K] (k : Nat) : ProgramOp K S where
  app x i := if i.1.2.1 k then x (bundle (dropPage k (index i.1)) i.1.2.2.2,i.2) else 0
  linear x y i := by dsimp only;split <;> simp only [add_zero]

theorem finishGap (k : Nat) (c : Control → Nat) (r : Nat)
    (step : ∀ y : Control, y.2.1 k = true → c (dropPage k y)+r ≤ c y) :
    Gap (fun i : Space S => c (index i.1)) Op.app r (finish K S k) := by
  intro d x hx i hi
  let y := index i.1
  change c y < d+r at hi
  by_cases e : y.2.1 k = true
  · have u := step y e
    exact (ite_eq_left e).trans (hx (bundle (dropPage k y) i.1.2.2.2,i.2)
      (show c (dropPage k y) < d by omega))
  exact ite_eq_right e

theorem finishCount (p : Path) (hp : p ∈ Stationary.leaves [] h) (v : Instance K) :
    Gap (fun i : Space S => occupancy (Stationary.leaves [] h) (index i.1)) Op.app 1
      (finish K S (Raw.number p)) :=
  finishGap _ _ _ (fun y hy => resetPage _ p hp y hy (v.project p y))

theorem finishGrade (k : Nat) (v : Instance K) :
    Gap (fun i : Space S => v.offset low h j (index i.1)) Op.app 0 (finish K S k) := by
  apply finishGap
  intro y hy
  have m : v.measure low h j (dropPage k y) ≤ v.measure low h j y := by
    unfold measure
    generalize Stationary.leaves [] h = ps
    induction ps with
    | nil => exact Int.le_refl _
    | cons p ps ih =>
      have l : v.scale low j p (dropPage k y) ≤ v.scale low j p y := by
        by_cases e : Raw.number p = k
        · cases j <;> simp only [scale,dropPage,e,hy,ite_true,Home.grade,Bool.false_eq_true,ite_false]
          all_goals first | omega | split <;> split <;> omega
        simp only [scale,dropPage,e,ite_false,Int.le_refl]
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Int.add_le_add l ih
  unfold offset;omega

theorem finishClear (k : Nat) :
    finish K S k * pageSum (f.list q low h j) = pageSum (f.list q low h j) * finish K S k := by
  suffices ∀ p, finish K S k * f.unit q low j p = f.unit q low j p * finish K S k by
    unfold list
    generalize Stationary.leaves [] h = ps
    induction ps with
    | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
    | cons p ps ih => rw [List.map_cons,pageSum,left_distrib,right_distrib,this p,ih]
  intro p
  apply Op.point
  intro x i
  let y := index i.1
  let s := i.2
  let d := i.1.2.2.2
  let a := f.atHome p
  let u := dropPage k y
  obtain ⟨g,hg,e⟩ := a.row q low j (f.bank p) f.library (f.common p) p y s
  rw [Op.mul_apply,Op.mul_apply]
  unfold unit
  change (if y.2.1 k then (a.directed q low j (f.bank p) p).app x (bundle u d,s) else 0) =
    (a.directed q low j (f.bank p) p).app ((finish K S k).app x) (bundle y d,s)
  rw [e y rfl rfl]
  by_cases ne : Raw.number p = k
  · have z : (a.directed q low j (f.bank p) p).app x (bundle u d,s) = 0 :=
      ite_eq_right (show ¬u.2.1 (Raw.number p) = true by simp [u,dropPage,ne])
    rw [z,ite_self];simp only [finish,bundle,index,replaceAt,ne,ite_true,Bool.false_eq_true,ite_false]
    exact (congrFun hg.none d).symm
  have eq (z : Fin (2^a.bits)) : dropPage k (a.replaceAt p y z) = a.replaceAt p u z := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext t
    simp only [dropPage,replaceAt,u]
    split <;> split <;> grind
  rw [e u (by simp [u,dropPage,ne]) rfl]
  cases hy : y.2.1 k with
  | true =>
    simp only [ite_true,finish,show ∀ r n, index (bundle r n) = r from fun _ _ => rfl,eq]
    simp only [bundle,replaceAt,Ne.symm ne,ite_false,hy,ite_true]
  | false =>
    simp only [finish,bundle,replaceAt,Ne.symm ne,ite_false,hy,Bool.false_eq_true]
    exact (congrFun hg.none d).symm
#print axioms finishClear
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}

structure Lift (c : Labels S ell) (X : ProgramOp K S) (r : Nat) : Prop where
  label : Gap (fun i => (c i.1.1 i.2).val) Op.app 0 X
  grade : Gap (fun i => v.offset low h j (index i.1)) Op.app 0 X
  pages : Gap (fun i => occupancy (Stationary.leaves [] h) (index i.1)) Op.app r X

def Quiet (c : Labels S ell) (X : ProgramOp K S) (r : Nat) :=
  Lift (v:=v) low h j c X r ∧ X * pageSum (f.list q low h j) = pageSum (f.list q low h j) * X

def Front (c : Labels S ell) (X : ProgramOp K S) (r : Nat) :=
  Lift (v:=v) low h j c X r ∧ f.Framed q low h j X

variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}

theorem Still.quiet (shift : f.Shifts) (a : Still c X) :
    f.Quiet q low h j c X 0 :=
  ⟨⟨a.label,a.grade low h j v,a.count h⟩,a.clears f q low h j shift⟩

theorem quietEnd (p : Path) (hp : p ∈ Stationary.leaves [] h) :
    f.Quiet q low h j c (finish K S (Raw.number p)) 1 := by
  refine ⟨⟨?_,finishGrade low h j _ v,finishCount h p hp v⟩,f.finishClear q low h j _⟩
  intro d x hx i hi
  simp only [finish]
  split
  · exact hx _ hi
  · rfl

theorem frontStart (k : Nat) : f.Front q low h j c (sign K S k) 0 := by
  have ok (a : Space S → Nat) : Gap a Op.app 0 (sign K S k) := by
    intro d x hx i hi
    change twist (i.1.2.1 k) (x i) = 0
    rw [hx i hi];unfold twist
    split <;> grind
  exact ⟨⟨ok _,ok _,ok _⟩,.edge k⟩

variable {f q low h j}

theorem Lift.mul (a : Lift (v:=v) low h j c X r) (b : Lift (v:=v) low h j c Y s) :
    Lift (v:=v) low h j c (X*Y) (s+r) :=
  ⟨follow a.label b.label,follow a.grade b.grade,follow a.pages b.pages⟩

theorem Quiet.mul (a : f.Quiet q low h j c X r) (b : f.Quiet q low h j c Y s) :
    f.Quiet q low h j c (X*Y) (s+r) :=
  ⟨a.1.mul b.1,by rw [mul_assoc,b.2,←mul_assoc,a.2,mul_assoc]⟩

theorem Front.left (a : f.Front q low h j c Y s) (b : f.Quiet q low h j c X r) :
    f.Front q low h j c (X*Y) (s+r) := ⟨b.1.mul a.1,.left a.2 b.2⟩

theorem Front.right (a : f.Front q low h j c X r) (b : f.Quiet q low h j c Y s) :
    f.Front q low h j c (X*Y) (s+r) := ⟨a.1.mul b.1,.right a.2 b.2⟩

theorem Front.add (a : f.Front q low h j c X r) (b : f.Front q low h j c Y r) :
    f.Front q low h j c (X+Y) r :=
  ⟨⟨combine a.1.label b.1.label,combine a.1.grade b.1.grade,combine a.1.pages b.1.pages⟩,.sum a.2 b.2⟩

theorem subGap {a : Space S → Nat} (u : Gap a Op.app r X) (w : Gap a Op.app r Y) :
    Gap a Op.app r (X-Y) := by
  intro d x hx i hi
  rw [Op.sub_apply,u d x hx i hi,w d x hx i hi,AddCommGroup.sub_self]

theorem Front.sub (a : f.Front q low h j c X r) (b : f.Front q low h j c Y r) :
    f.Front q low h j c (X-Y) r :=
  ⟨⟨subGap a.1.label b.1.label,subGap a.1.grade b.1.grade,subGap a.1.pages b.1.pages⟩,.diff a.2 b.2⟩
#print axioms Front.sub
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}

def marker {m : Nat} (K S : Type) [CommRing K] (t : V m) : ProgramOp K S :=
  jump (fun z => (twist (Bits.beforeBit (z.1 t.1) t.2.val) 1,(mark t z.1,z.2),0))

theorem markerActs {m : Nat} (t : V m) (x : Space S → K) (i : Space S) :
    (marker K S t).app x i = (g t).app (fun j => x (j,i.2)) i.1 := by
  simp only [marker,jump,g,Nat.xor_zero,twist]
  split <;> simp only [Ring.neg_mul,one_mul]

theorem markerStill {m : Nat} (t : V m)
    (ok : ∀ x s, c (mark t x) s = c x s) : Still (K:=K) c (marker K S t) :=
  .read _ (fun x _ => Nat.le_of_eq (congrArg Fin.val (ok x.1 x.2)))

structure Assembly where
  ell : Nat
  label : Labels S ell
  A : ProgramOp K S
  U : ProgramOp K S
  V : ProgramOp K S
  B : ProgramOp K S
  R : ProgramOp K S
  forward : f.Front q low h j label A 1
  stationary : ∀ X ∈ [U,V,B,R], Still label X
  leading : ∀ d, let p := cut (fun i : Space S => (label i.1.1 i.2).val) d
    (p U+p V*p B*p R)*p A = p (pageSum (f.list q low h j))

variable {f q low h j}

def Assembly.sweep (a : Assembly f q low h j) (sh : f.Shifts) : Sweep f q low h j where
  ell := a.ell
  label := a.label
  A := a.A
  U := a.U
  V := a.V
  B := a.B
  R := a.R
  flags X hx := (a.stationary X hx).clears f q low h j sh
  edge := a.forward.2
  keep X hx := (a.stationary X hx).count h
  lift := a.forward.1.pages
  leading := a.leading
  moving X hx := by
    by_cases e : X=a.A
    · rw [e];exact a.forward.1.grade
    exact (a.stationary X (by simp [e] at hx;simpa using hx)).grade low h j v
  triangular X hx := by
    by_cases e : X=a.A
    · rw [e];exact a.forward.1.label
    exact (a.stationary X (by simp [e] at hx;simpa using hx)).label
#print axioms Assembly.sweep
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}

theorem levels_induct (P : ProgramOp K S → Prop) (m : ProgramOp K S)
    (E : Nat → ProgramOp K S) (d : Nat) (initial : P m) (zero : P 0)
    (step : ∀ i, i<d → ∀ x y z, P x → P y → P z → P (x + E i*y-z*E i)) :
    ∀ n, P (levels m E d n) := by
  induction d with
  | zero => intro n;simp only [levels];split <;> assumption
  | succ d ih =>
    have a := ih (fun i hi => step i (by omega))
    intro n
    rw [levels]
    induction n with
    | zero => exact a 0
    | succ n h => rw [sweep];exact step d (by omega) _ _ _ (a _) (a _) h

variable {f q low h j}

theorem zeros : Still (K:=K) c 0 := by
  let p : Pick K S := fun i => (0,i,0)
  have e : jump p = 0 := by
    apply Op.point
    intro x i
    simp only [jump,p,zero_mul,Op.zero_apply]
  rw [← e]
  exact .read p (fun _ _ => Nat.le_refl _)

theorem frontZero : f.Front q low h j c 0 r := by
  have a (k : Space S → Nat) (n : Nat) : Gap k Op.app n (0 : ProgramOp K S) :=
    fun _ _ _ _ _ => Op.zero_apply _ _
  exact ⟨⟨a _ _,a _ _,a _ _⟩,.clear _ (by rw [zero_mul,mul_zero])⟩

theorem forwardCoefficients {L Z : ProgramOp K S} {E : Nat → ProgramOp K S}
    (d : Nat) (start : f.Front q low h j c L 0) (stop : f.Quiet q low h j c Z 1)
    (links : ∀ i, i < d → f.Quiet q low h j c (E i) 0)
    (input : f.Quiet q low h j c X 0) (a b : Nat) :
    f.Front q low h j c (Slices.bracket L E d Z (Slices.pulse a X) b) 1 := by
  have r := levels_induct (fun x => f.Front q low h j c x 0) L E d start frontZero
    (fun i hi _ _ _ u v w => (u.add (v.left (links i hi))).sub (w.right (links i hi)))
  rw [Slices.entry]
  split
  · exact frontZero
  · exact (((r _).left stop).sub ((r _).right stop)).right input

theorem returnCoefficients {L Z : ProgramOp K S} {E : Nat → ProgramOp K S}
    (d : Nat) (start : Still c L) (stop : Still c Z)
    (links : ∀ i, i < d → Still c (E i))
    (input : Still c X) (a b : Nat) :
    Still c (Slices.bracket L E d Z (Slices.pulse a X) b) := by
  have r := levels_induct (Still c) L E d start zeros
    (fun i hi _ _ _ u v w => (u.add ((links i hi).mul v)).sub (w.mul (links i hi)))
  rw [Slices.entry]
  split
  · exact zeros
  · exact ((stop.mul (r _)).sub ((r _).mul stop)).mul input
#print axioms forwardCoefficients
#print axioms returnCoefficients
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}

def zIndex (c : Labels S ell) (i : Space S) := (c i.1.1 i.2).val

structure Hop (K : Type) [CommRing K] (c : Labels S ell) where
  src : State S → State S
  prev : ∀ i, let n := (c i.1 i.2).val
    0<n → (c (src i).1 (src i).2).val + 1 = n

def Hop.go (m : Hop K c) : ProgramOp K S :=
  jump (fun i => (if (c i.1 i.2).val=0 then 0 else 1,m.src i,0))

theorem Hop.still (m : Hop K c) : Still c m.go := by
  apply Still.read
  intro i hi
  by_cases e : (c i.1 i.2).val=0
  · exact False.elim (hi (ite_eq_left e))
  exact Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq (m.prev i (by omega))))

theorem Hop.strict (m : Hop K c) : Gap (zIndex c) Op.app 1 m.go := by
  intro d x hx i hi
  let z := (i.1.1,i.2)
  let n := (c z.1 z.2).val
  change n < d+1 at hi
  change (if n=0 then (0 : K) else 1)*x (((m.src z).1,i.1.2.1,i.1.2.2.1,i.1.2.2.2 ^^^ 0),(m.src z).2) = 0
  by_cases e : n=0
  · rw [ite_eq_left e,zero_mul]
  have r : (c (m.src z).1 (m.src z).2).val + 1 = n := m.prev z (by change 0<n;omega)
  rw [hx (((m.src z).1,i.1.2.1,i.1.2.2.1,i.1.2.2.2 ^^^ 0),(m.src z).2) (show (c (m.src z).1 (m.src z).2).val < d by omega),mul_zero]

def band (m : Hop K c) (A : Nat → ProgramOp K S) : Nat → ProgramOp K S
  | 0 => A 0
  | n+1 => A 0 + band m (fun i => A (i+1)) n * m.go

theorem pinBand (m : Hop K c) (A : Nat → ProgramOp K S)
    (g : ∀ i, Gap (zIndex c) Op.app 0 (A i)) (n d : Nat) :
    cut (zIndex c) d (band m A n) = cut (zIndex c) d (A 0) := by
  have off : cut (zIndex c) d m.go = 0 := by
    apply Op.point
    intro x i
    let p := pin K (zIndex c) d
    have u : High (zIndex c) d (p.app x) := by
      intro r hr
      simp only [p,pin,Native.read,decide_eq_true_eq,ite_eq_right (show zIndex c r ≠ d by omega)]
    rw [cut,Op.zero_apply,Op.mul_apply,Op.mul_apply]
    change (if decide (zIndex c i=d) then m.go.app (p.app x) i else 0) = 0
    simp only [decide_eq_true_eq];split
    · exact m.strict d _ u i (by omega)
    · rfl
  have up (M : Nat → ProgramOp K S) (e : ∀ i, Gap (zIndex c) Op.app 0 (M i)) (i : Nat) :
      Gap (zIndex c) Op.app 0 (band m M i) := by
    induction i generalizing M with
    | zero => exact e 0
    | succ i ih => exact combine (e 0) (follow (ih _ (fun j => e (j+1))) m.still.label)
  cases n with
  | zero => rfl
  | succ n =>
    rw [band,cutSum,cutMul d (up _ (fun i => g (i+1)) n) m.still.label,off,mul_zero,add_zero]
#print axioms pinBand
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}
variable {f q low h j} (m : Hop K c)

theorem oneStill : Still (K:=K) c 1 := by
  let p : Pick K S := fun i => (1,i,0)
  have e : jump p = 1 := by
    apply Op.point
    intro x i
    simp only [jump,p,one_mul,Nat.xor_zero,Op.one_apply]
  rw [← e]
  exact .read p (fun _ _ => Nat.le_refl _)

theorem Still.band {M : Nat → ProgramOp K S} (e : ∀ i, Still c (M i)) (n : Nat) :
    Still c (Family.band m M n) := by
  induction n generalizing M with
  | zero => exact e 0
  | succ n ih => exact (e 0).add ((ih (fun i => e (i+1))).mul m.still)

theorem Front.band (sh : f.Shifts) {M : Nat → ProgramOp K S}
    (e : ∀ i, f.Front q low h j c (M i) 1) (n : Nat) :
    f.Front q low h j c (Family.band m M n) 1 := by
  induction n generalizing M with
  | zero => exact e 0
  | succ n ih => exact (e 0).add ((ih (fun i => e (i+1))).right (m.still.quiet _ _ _ _ _ sh))

structure Arm (K S : Type) [CommRing K] where
  d : Nat
  start : ProgramOp K S
  stop : ProgramOp K S
  link : Nat → ProgramOp K S

def Arm.entry (a : Arm K S) (n : Nat) :=
  Slices.bracket a.start a.link a.d a.stop (Slices.pulse 0 1) (a.d+n)

structure Ordered where
  forward : Arm K S
  back : Arm K S
  I : ProgramOp K S
  input : Still c I
  U : ProgramOp K S
  V : ProgramOp K S
  R : ProgramOp K S
  start : f.Front q low h j c forward.start 0
  stop : f.Quiet q low h j c forward.stop 1
  links : ∀ i, i<forward.d → f.Quiet q low h j c (forward.link i) 0
  fix : ∀ X ∈ [U,V,R,back.start,back.stop], Still c X
  ret : ∀ i, i<back.d → Still c (back.link i)
  leading : ∀ d, let p := cut (zIndex c) d
    (p U+p V*p (back.entry 0)*p R)*(p (forward.entry 0)*p I) = p (pageSum (f.list q low h j))

def Ordered.assemble (a : Ordered (f:=f) (q:=q) (low:=low) (h:=h) (j:=j) (c:=c)) (sh : f.Shifts) :
    Assembly f q low h j :=
  have fw (n : Nat) : f.Front q low h j c (a.forward.entry n) 1 :=
    forwardCoefficients _ a.start a.stop a.links (oneStill.quiet _ _ _ _ _ sh) 0 _
  have bk (n : Nat) : Still c (a.back.entry n) := returnCoefficients _
    (a.fix _ (by simp)) (a.fix _ (by simp)) a.ret oneStill 0 _
  { ell := ell
    label := c
    A := band m a.forward.entry (ell-1) * a.I
    B := band m a.back.entry (ell-1)
    U := a.U
    V := a.V
    R := a.R
    forward := (Front.band m sh fw _).right (a.input.quiet _ _ _ _ _ sh)
    stationary := by
      intro X hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact a.fix _ (by simp)
      · exact a.fix _ (by simp)
      · exact Still.band m bk _
      · exact a.fix _ (by simp)
    leading := by
      intro d
      dsimp only
      erw [cutMul d (Front.band m sh fw (ell-1)).1.label a.input.label,pinBand m a.forward.entry (fun i => (fw i).1.label),
        pinBand m a.back.entry (fun i => (bk i).label)]
      exact a.leading d }
#print axioms Ordered.assemble
end EntryClock.Instance.Family

namespace EntryClock.Instance.Family
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact PaperCompact.Cross PaperSupport
open Graph.Signed.Stationary.Grid.Wire PaperCutoff
set_option synthInstance.maxSize 512
variable {K S I : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
  (low : Nat → Bool) (h j : Nat)

variable {ell : Nat}
variable {c : Labels S ell} {X Y : ProgramOp K S} {r s : Nat}
open Graph.Slices
variable (m : Hop K c) (u : Arm K S)

def load (n i : Nat) : ProgramOp K S := if i≤n then m.go^(n-i) else 0

theorem expandBand (a : Nat → ProgramOp K S) (n : Nat) :
    band m a (n+1) = a (n+1)*m.go^(n+1)+band m a n := by
  induction n generalizing a with
  | zero => rw [band,band,band,pow_one,add_comm]
  | succ n ih =>
    rw [band,ih,band.eq_2 m a n,pow_succ m.go (n+1),right_distrib,← mul_assoc,← add_assoc,add_comm (a 0),add_assoc]

theorem loadDot (a : Nat → ProgramOp K S) (d n : Nat) :
    dot a (load m n) (d+n) = band m (fun i => a (d+i)) n := by
  induction n with
  | zero =>
    have e : load m 0 = pulse 0 1 := by
      funext t
      simp only [load,pulse,Nat.le_zero,Nat.zero_sub,pow_zero]
    rw [e,impulse,ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero,mul_one,band]
  | succ n ih =>
    have e : tail (load m (n+1)) = load m n := by
      funext t
      simp only [tail,load,Nat.succ_le_succ_iff,Nat.add_sub_add_right]
    rw [Nat.add_succ d n,dot,e,ih,expandBand]
    simp only [load,Nat.zero_le,ite_true,Nat.sub_zero,Nat.add_succ]

theorem adDot (A Y : ProgramOp K S) (E : Nat → ProgramOp K S) (d : Nat)
    (x : Nat → ProgramOp K S) (n : Nat) :
    Slices.bracket A E d Y x n = dot (fun i => ad Y (levels A E d i)) x n := by
  rw [Slices.bracket,Slices.passes,Slices.passes]
  induction n generalizing x with
  | zero => rw [dot,dot,dot,ad];grind (ematch := 0)
  | succ n ih =>
    rw [dot,dot,dot,← ih (tail x),ad]
    rw [show tail (fun i => Y*x i) = fun i => Y*tail x i from rfl]
    grind (ematch := 0)

theorem bandAt (n : Nat) :
    Slices.bracket u.start u.link u.d u.stop (load m n) (u.d+n) = band m u.entry n := by
  rw [adDot,loadDot]
  have a : u.entry = fun i => ad u.stop (levels u.start u.link u.d (u.d+i)) := by
    funext i
    rw [Arm.entry,Slices.entry,ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero,mul_one]
  rw [a]
#print axioms bandAt
end EntryClock.Instance.Family

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program Lean.Grind.Semiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w n pad g : Nat} (base : Nat → Nat)

attribute [local instance] dec decB

abbrev ContactSpace (w n pad : Nat) := q.Count → Data (Fin (2^v.bits) × Aux w n pad) K

def output (g w pad : Nat) (t : Fin n) (e : v.Incidence) :=
  (e.src,e.dst,fun (x : v.ContactSpace q w n pad) (c : q.Count) (z : Fin (2^v.bits) × Aux w n pad) =>
    v.eventAction q base g t e.weight x c z.1 z.2)

theorem allEdges (fit : w≤g) (hp : ∀ j, v.ops.T j = Pair.part v.half g (base j) w)
    (pad : Nat) (t : Fin n) (ht : t.val<256*q.D) :
    let R := Defect.concrete (Fin (2^v.bits)) w n pad v.half g base
    let ρ := v.auxOp q (Aux w n pad)
    ((v.tags q a).labels q v.L (v.ρ q) (v.z q) t).map (v.output q base g w pad t) =
      ((v.bankClock q a R).edges (v.z q) t).map (fun e => (e.src,e.dst,ρ.act e.weight)) := by
  intro R ρ
  erw [← v.coverage q a R t ht,List.map_map]
  apply List.map_congr_left
  intro e _
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext x c z d
  exact (v.delivered q a base fit hp t ht e.weight x c z.1 z.2 d).symm

variable {m : Nat} {c : K} (e : c+c=1) (low : Nat → Bool) (homeId b : Nat) (fit : w≤g)
    (l : 10≤m) (small : b<2^(8*m+8))
    (R : Defect (Wiring.Addr (Forest.tree e low m) (2^(2*b)) (2^(56*m))) K)
def origin (m b w i j : Nat) := w*(i*2^(2*b+64*m)+j)

theorem dftEdges (pad : Nat) (t : Fin n) (ht : t.val<256*q.D) :
    let v := dft e low g w homeId b fit l small R
    let f := origin m b w homeId
    let D := Defect.concrete (Fin (2^v.bits)) w n pad v.half g f
    let ρ := v.auxOp q (Aux w n pad)
    ((v.tags q a).labels q v.L (v.ρ q) (v.z q) t).map (v.output q f g w pad t) =
      ((v.bankClock q a D).edges (v.z q) t).map (fun u => (u.src,u.dst,ρ.act u.weight)) := by
  intro v f D ρ
  exact v.allEdges q a f fit (fun _ => rfl) pad t ht

#print axioms dftEdges
end EntryClock.Instance

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

variable {t : Nat}
def left (a : K) (s : Fin 16) : Job K := ⟨.marked (s.val+1),a⟩
def core (K : Type) [CommRing K] : Job K := ⟨.middle,-1⟩
def right (K : Type) [CommRing K] (r : Fin 16) : Job K := ⟨.ordinary 0 (r.val+1),1⟩

def collapse (w g k t : Nat) (a c : K) (x : Data (Controls w) K) (z : Controls w) :
    List (Fin 16) → Place w → K
  | [] => fun _ => 0
  | s::ss => fun u => ((left c s).box g k w a).app (focus x z t s) u + collapse w g k t a c x z ss u

def spread (w g k t : Nat) (a : K) (z : Controls w) :=
  (right K (z t).1).box g k w a * (core K).box g k w a

theorem collapsed (a c : K) (x : Data (Controls w) K) (z : Controls w)
    (ss : List (Fin 16)) (d : Nat) :
    atTick t (hit w g k t a c) ss x z d =
    (spread w g k t a z).app (collapse w g k t a c x z ss) ((z t).2,d) := by
  induction ss with
  | nil => exact (Op.app_zero _ _).symm
  | cons s ss ih =>
    simp only [atTick,collapse,ih,Op.linear]
    rfl

def oneHub {J : Type} {n pad : Nat} (t : Fin n) (a c : K) (g k : Nat)
    (x : Data (J × Aux w n pad) K) (i : J) (v : Aux w n pad) (d : Nat) :=
  let z := Active.expand v.1
  let y := fun u => x (i,Active.restrict u,v.2)
  (spread w g k t a z).app (collapse w g k t a c y z (List.finRange 16)) ((z t).2,d)

theorem shared {J : Type} {n pad : Nat} (t : Fin n) (a c : K) (g k : Nat)
    (x : Data (J × Aux w n pad) K) (i : J) (v : Aux w n pad) (d : Nat) :
    scan t (hit w g k t a c) x i v d = oneHub t a c g k x i v d :=
  collapsed ..

theorem sameHub (a c : K) (x : Data (Controls w) K) (z : Controls w)
    (ss : List (Fin 16)) (u : Box w) :
    collapse w g k t a c x (put z t u) ss = collapse w g k t a c x z ss := by
  have eq (s : Fin 16) : focus x (put z t u) t s = focus x z t s := by
    funext p
    unfold focus
    rw [show put (put z t u) t (s,p.1) = put z t (s,p.1) by funext j;unfold put;split <;> simp_all]
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [collapse,ih,eq]
#print axioms sameHub
#print axioms shared
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

deriving instance DecidableEq for Slot

namespace Slot
def prepared : List Slot :=
  ((List.range 16).map (fun s => .marked (s+1))) ++
  ((List.range 16).flatMap fun i => (List.range (16-i)).map fun l => .ordinary i (i+l+1))

def catalogue : List Slot := .idle :: .middle :: prepared

theorem unique : catalogue.Nodup := by
  unfold catalogue prepared
  decide +kernel
theorem bill : prepared.length * 2 = 304 := by decide +kernel

theorem incoming (s : Fin 16) : marked (s.val+1) ∈ catalogue :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map.mpr ⟨s.val,List.mem_range.mpr s.isLt,rfl⟩)))

theorem pair {i j : Nat} (lt : i<j) (le : j ≤ 16) : ordinary i j ∈ catalogue := by
  apply List.mem_cons_of_mem;apply List.mem_cons_of_mem
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨j-i-1,List.mem_range.mpr (by omega),congrArg (ordinary i) (by omega)⟩⟩)

theorem start (x : Tick K) : (Job.first x).slot ∈ catalogue := by
  unfold Job.first
  split
  · exact incoming x.src
  split
  · exact List.mem_cons_self
  next h =>
    unfold Tick.i Tick.j at *
    split <;> exact pair (by omega) (by omega)

theorem endJob (x : Tick K) : (Job.last x).slot ∈ catalogue := by
  unfold Job.last
  split
  · exact pair (Nat.succ_pos _) x.dst.isLt
  · exact List.mem_cons_self

theorem midJob (x : Tick K) : (Job.mid x).slot ∈ catalogue := by
  unfold Job.mid
  split
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

#print axioms unique
end Slot
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Chirp KeySpace KeySpace.Contact
namespace Slot
variable {X A : Type} [Ring A]
    (slot : X → Slot) (raw : X → A) (left right : Slot → A)

def batch (xs : List X) (s : Slot) :=
  left s * total raw (xs.filter fun x => decide (slot x=s)) * right s

theorem step (xs : List X) (x : X) (l : List Slot) (nd : l.Nodup) :
    total (batch slot raw left right (x::xs)) l =
    (if slot x ∈ l then left (slot x) * raw x * right (slot x) else 0) +
      total (batch slot raw left right xs) l := by
  induction l with
  | nil => simp [total,add_zero]
  | cons s l ih =>
    rw [total,total,ih (List.nodup_cons.mp nd).2]
    by_cases h : slot x=s
    · have no := (List.nodup_cons.mp nd).1
      simp only [batch,h,List.filter_cons,decide_true,ite_true,total,left_distrib,right_distrib,
        List.mem_cons,true_or,no,ite_false]
      grind
    · simp only [batch,h,List.filter_cons,decide_false,Bool.false_eq_true,ite_false,
        List.mem_cons,false_or]
      grind

theorem group (xs : List X) (ok : ∀ x ∈ xs, slot x ∈ catalogue) :
    total (batch slot raw left right xs) catalogue =
    total (fun x => left (slot x) * raw x * right (slot x)) xs := by
  induction xs with
  | nil =>
    rw [total]
    generalize catalogue = us
    induction us with
    | nil => rfl
    | cons u us ih => rw [total,ih,batch,List.filter_nil,total,mul_zero,zero_mul,add_zero]
  | cons x xs ih =>
    rw [step _ _ _ _ _ _ _ unique,ite_eq_left (ok _ List.mem_cons_self),
      ih (fun z hz => ok _ (List.mem_cons_of_mem _ hz)),total]
#print axioms group
end Slot
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

open Graph.Paths
namespace Slot
def prep (a : K) (w : Nat) : Slot → KeySpace.A K w
  | .ordinary i j => Kk w a i * Sk w i j
  | .marked j => Qk w a 0 * Sk w 0 j
  | _ => 1

def finish (a : K) (w : Nat) : Slot → KeySpace.A K w
  | .ordinary i j => Sk w i j * Kk w a i
  | .marked j => Sk w 0 j * Qk w a 0
  | _ => 1

theorem simple (x : Job K) (g w k : Nat) (a : K) :
    finish a w x.slot * x.raw g k w * prep a w x.slot = x.box g k w a := by
  unfold Job.box
  cases x.slot <;> simp only [finish,prep,one_mul,mul_one,sandwich]

theorem share {X : Type} (job : X → Job K) (base : X → Nat) (a : K) (g w : Nat)
    (xs : List X) (ok : ∀ x ∈ xs, (job x).slot ∈ catalogue) :
    total (batch (fun x => (job x).slot) (fun x => (job x).raw g (base x) w)
      (finish a w) (prep a w) xs) catalogue =
    total (fun x => (job x).box g (base x) w a) xs := by
  rw [group _ _ _ _ _ ok]
  simp only [simple]

#print axioms share
#print axioms bill
end Slot
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Chirp KeySpace KeySpace.Contact
variable {K : Type} [CommRing K] {w g k : Nat}

inductive Role where
  | free (s r : Fin 16)
  | forward (s : Fin 16)
  | middle
  | back (r : Fin 16)

namespace Role
def all : List Role := ((List.finRange 16).flatMap fun s => (List.finRange 16).map (free s)) ++
    (List.finRange 16).map forward ++ [.middle] ++ (List.finRange 16).map back

theorem size : all.length = 289 := by decide +kernel

def job (b c : K) : Role → Job K
  | .free s r => Job.first ⟨0,0,s,r,false,b,c⟩
  | .forward s => left c s
  | .middle => core K
  | .back r => right K r

theorem legal (b c : K) (r : Role) : (r.job b c).slot ∈ Slot.catalogue := by
  cases r with
  | free s r => exact Slot.start ⟨0,0,s,r,false,b,c⟩
  | forward s => exact Slot.incoming s
  | middle => exact List.mem_cons_of_mem _ List.mem_cons_self
  | back r => exact Slot.pair (Nat.succ_pos _) r.isLt

variable {m n : Nat}
def extent (m n : Nat) := 16*m+2*n
def pin (n : Nat) (i : Fin m) (s : Fin 16) : Fin (extent m n) := ⟨16*i.val+s.val,by unfold extent;omega⟩
def hub (m : Nat) (i : Fin n) (r : Bool) : Fin (extent m n) :=
  ⟨16*m+2*i.val+r.toNat,by unfold extent;cases r <;>simp <;> omega⟩
theorem hub_id (i j : Fin n) (r s : Bool) (e : hub m i r = hub m j s) : i=j ∧ r=s := by
  have a := congrArg Fin.val e
  cases r <;> cases s <;> simp [hub] at a ⊢ <;> omega
theorem pin_id (i j : Fin m) (r s : Fin 16) (e : pin n i r = pin n j s) : i=j ∧ r=s := by
  have a := congrArg Fin.val e
  simp only [pin] at a
  omega

def edge (b c : K) (base : Nat → Nat) (i j : Fin m) (ne : i≠j) (u : Fin n) (r : Role) :
    Edge K (extent m n) :=
  match r with
  | .free s z => ⟨pin n j z,pin n i s,fun e => ne (pin_id _ _ _ _ e).1,job b c r,base⟩
  | .forward s => ⟨hub m u false,pin n i s,by intro h;have a := congrArg Fin.val h;simp [hub,pin] at a;omega,
      job b c r,base⟩
  | .middle => ⟨hub m u true,hub m u false,fun e => Bool.false_ne_true (hub_id _ _ _ _ e).2,
      job b c r,base⟩
  | .back z => ⟨pin n j z,hub m u true,by intro h;have a := congrArg Fin.val h;simp [hub,pin] at a;omega,
      job b c r,base⟩

theorem posted (b c : K) (base : Nat → Nat) (i j : Fin m) (ne : i≠j) (u : Fin n) (r : Role) :
    (edge b c base i j ne u r).job = job b c r := by cases r <;>rfl
#print axioms posted
end Role
end EntryClock.Contact

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program Lean.Grind.Semiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w n pad g : Nat} (base : Nat → Nat)

open Contact
attribute [local instance] dec

def rawLinks (t : Nat) : List v.Incidence := (v.tags q a).labels q v.L (v.ρ q) (v.z q) t

def finishLink (t : Nat) (e : v.Incidence) :=
  if t+1=256*q.D then (v.clock q a).stop e.dst else true

def linksAt (t : Nat) := (v.rawLinks q a t).filter (v.finishLink q a t)

theorem rawMem {t : Nat} {e : v.Incidence} (h : e ∈ v.linksAt q a t) :
    e ∈ v.rawLinks q a t := (List.mem_filter.mp h).1

def family (t : Nat) (u : Fin (v.linksAt q a t).length) (w : Nat) (r : Role) :=
  let e := (v.linksAt q a t)[u]
  let j := requestId e.weight
  let f := fun i => origin v.m v.b w i j
  let pool := (v.clock q a).names (v.z q)
  Role.edge (Contact.alpha v.half e.weight) (Contact.beta v.half e.weight) f
    (register pool t e.src) (register pool (t+1) e.dst) (distinct pool t e.src e.dst) u r

def placed (t w : Nat) :=
  ((List.finRange (v.linksAt q a t).length).filter fun u =>
    calls (v.linksAt q a t)[u].weight).flatMap fun u => Role.all.map (v.family q a t u w)

theorem admissible (t w : Nat) :
    ∀ x ∈ v.placed q a t w, x.job.slot ∈ Slot.catalogue := by
  intro x hx
  obtain ⟨u,_,hr⟩ := List.mem_flatMap.mp hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  simp only [family,Role.posted]
  exact Role.legal ..

def selected (t w : Nat) (s : Contact.Slot) :=
  (v.placed q a t w).filter fun e => decide (e.job.slot = s)

def packetFast (t w g h : Nat) (s : Contact.Slot) (c : OccupiedCube.Substitute.Scalars K) :=
  Edge.fast w g h (by unfold Role.extent;omega) (v.selected q a t w s) c

theorem packetAll (t w g id : Nat) :
    Graph.Paths.total (Slot.batch (fun x => x.job.slot)
      (fun x => x.job.raw g (x.base id) w) (Slot.finish v.half w)
      (Slot.prep v.half w) (v.placed q a t w)) Slot.catalogue =
    Graph.Paths.total (fun x => x.job.box g (x.base id) w v.half) (v.placed q a t w) :=
  Slot.share _ _ _ _ _ _ (v.admissible q a t w)

#print axioms packetAll
#print axioms packetFast
end EntryClock.Instance

namespace EntryClock.Program.Tickets
open Lean.Grind PhaseClock Graph.Paths
variable {V I W A : Type} [Add W] [Zero W] [Neg W] [Ring A]
  [DecidableEq V] [DecidableEq I] {P : Program V I W} (s : Tickets P)
  (q : Plan) (L : Halving W) (r : Rep A (q.Count → W))

omit [DecidableEq V] [DecidableEq I] in
theorem picked (x : At V I) (y : At V I × Event I) (h : y ∈ s.dispatch x)
    (k : Instance.calls y.2) :
    ∃ v i j, x.1 = some (v,some (i,j)) ∧ some (Instance.requestId y.2) ∈ s.trace i := by
  have no (v : V) (m : y ∈ decideAt P v) : False := by
    rw [decideAt,List.mem_append] at m
    rcases m with a|a
    · split at a
      · obtain rfl := List.mem_singleton.mp a;contradiction
      · contradiction
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a;contradiction
  obtain ⟨_|⟨v,_|⟨i,j⟩⟩,a,l⟩ := x
  · obtain rfl := List.mem_singleton.mp h;contradiction
  · exact False.elim (no v h)
  rw [dispatch] at h
  cases eq : (s.trace i).drop j with
  | nil => rw [eq] at h;exact False.elim (no v h)
  | cons b bs =>
    rw [eq] at h
    cases b with
    | none => obtain rfl := List.mem_singleton.mp h;contradiction
    | some b =>
      have mem : some b ∈ s.trace i := List.mem_of_mem_drop (i:=j) (by rw [eq];exact List.mem_cons_self)
      refine ⟨v,i,j,rfl,?_⟩
      by_cases z : a=0 <;> simp [z] at h
      · rcases h with rfl|rfl|rfl <;> exact mem
      · rcases h with rfl|rfl <;> exact mem

theorem bounded (vs : List V) (ids : List I) (v : V) (hv : v ∈ vs)
    (c : P.closed vs ids q.D) (t : Nat) (e : Edge (At V I) (Event I))
    (m : e ∈ s.labels q L r (some (v,none),0,0) t) (k : Instance.calls e.weight) :
    ∃ i ∈ ids, some (Instance.requestId e.weight) ∈ s.trace i := by
  obtain ⟨x,hx,hy⟩ := gatherMem _ _ _ m
  obtain ⟨y,hm,rfl⟩ := List.mem_map.mp hy
  obtain ⟨u,i,j,eq,hi⟩ := s.picked x y hm k
  have ok := (clock q L r P).cover (some (v,none),0,0) (fun _ w => P.ok vs ids q.D w.1)
    (show P.ok vs ids q.D (some (v,none)) from ⟨hv,by simp⟩) (P.progress q L r vs ids c) t x hx
  rw [eq] at ok
  exact ⟨i,(ok.2 i j rfl).1,hi⟩
#print axioms bounded
end EntryClock.Program.Tickets

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program Lean.Grind.Semiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w n pad g : Nat} (base : Nat → Nat)

attribute [local instance] dec
theorem fits (t : Nat) (e : v.Incidence) (mem : e ∈ v.linksAt q a t) (he : calls e.weight) :
    requestId e.weight < 2^(2*v.b + 64*v.m) := by
  obtain ⟨i,hi,r⟩ := (v.tags q a).bounded q v.L (v.ρ q) (v.home.sites q.D)
    v.home.catalog ((0,0),q.D) ((v.home.site _ _).mpr (by simp)) (v.home.closure _ _) t e (v.rawMem q a mem) he
  change some (requestId e.weight) ∈ Wiring.rawTrace v.forest v.U v.G (Wiring.ordinal v.m) v.b i at r
  rw [Home.catalog,List.mem_append] at hi
  rcases hi with hi|hi
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    change some (requestId e.weight) ∈ List.replicate (2*v.b) none at r
    simp at r
  · obtain ⟨u,hu,hy⟩ := List.mem_flatMap.mp hi
    obtain ⟨z,hz,hj⟩ := List.mem_flatMap.mp hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hj
    erw [Wiring.rawTrace,List.mem_append] at r
    rcases r with r|r
    · simp at r
    · exact (Wiring.requested (b:=v.b) v.forest ⟨u,List.mem_range.mp hu⟩ ⟨z,List.mem_range.mp hz⟩ _ _ r).2.2

theorem keySpace (t w : Nat) (x : Contact.Edge K _) (h : x ∈ v.placed q a t w)
    (i : Nat) (ok : w * ((i+1)*2^(2*v.b+64*v.m)) ≤ g) :
    x.base i + w ≤ g := by
  obtain ⟨u,hu,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  have less := v.fits q a t _ (List.getElem_mem u.isLt) (List.mem_filter.mp hu).2
  have z := Nat.le_trans (Nat.mul_le_mul_left w (Nat.add_le_add_left
    (show requestId (v.linksAt q a t)[u].weight + 1 ≤ 2^(2*v.b+64*v.m) from less)
      (i*2^(2*v.b+64*v.m)))) (show _ ≤ g by rw [← Nat.succ_mul];exact ok)
  rw [← Nat.add_assoc,Nat.mul_succ] at z
  cases r <;> exact z
#print axioms keySpace
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Program Lean.Grind.Semiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w n pad g : Nat} (base : Nat → Nat)

open Graph.Signed KeySpace Chirp
attribute [local instance] dec

theorem readPacket (t w h : Nat) (s : Contact.Slot) (x : Contact.Edge K _)
    (hx : x ∈ v.selected q a t w s) (fit : w * (2^h * 2^(2*v.b+64*v.m)) ≤ g)
    (p : PaperCompact.Cross.Path) (hp : p.length=h) (r : Reg) (d : Nat) (f : Place w → K) :
    let u := (Contact.Edge.shape w g h (by unfold Contact.Role.extent;omega) (v.selected q a t w s)).atom p x
    u.c r * f (Contact.Edge.unpack w (u.src r),d ^^^ u.mask r) =
      (x.job.raw g (x.base (Raw.number p)) w).app f (Contact.Edge.unpack w r,d) := by
  have ok : Raw.number p + 1 ≤ 2^h := hp ▸ (Raw.named p).2
  have hf := v.keySpace q a t w x (List.mem_filter.mp hx).1 (Raw.number p)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ok)) fit)
  exact Contact.Edge.correct _ _ _ _ _ _ _ _ _ hf f
#print axioms readPacket
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)

def upperSlack (u : Nat) (tail : Ticks) : Prop :=
  ∀ x n, (∀ y, region (64*v.m+2*v.b) 0 y → bitLength (x ^^^ y) ≤ n+64*v.m+2*v.b) →
    (∀ i, u=i+1 → ∀ y, region (64*v.m) i y → bitLength (x ^^^ y) ≤ n+64*v.m) → Walk x n tail

theorem resetUpper {u : Nat} (hu : u<v.U) {tail : Ticks} (h : v.upperSlack (u+1) tail) :
    v.upperSlack 0 (List.replicate (2*v.b+1) none ++ tail) := by
  intro x n global _
  apply Walk.delay
  apply h
  · intro y hy
    have := global y hy
    omega
  · intro i eq y hy
    have sub : region (64*v.m+2*v.b) 0 y := by
      unfold region at *
      rw [Nat.pow_add,← Nat.div_div_eq_div_mul,hy]
      exact Nat.div_eq_of_lt (Nat.succ.inj eq ▸ hu)
    have := global y sub
    omega

theorem guards {i : Nat} (hu : i<v.U) {tail xs : Ticks} (h : v.upperSlack (i+1) tail)
    (s : Segment (region (64*v.m) i) (64*v.m) xs) :
    v.upperSlack (i+1) (xs ++ tail) := by
  intro x n global near
  apply s.2 x n _ _ (h x n global near)
  · intro y hy
    apply h
    · intro z hz
      have sub : region (64*v.m+2*v.b) 0 y := by
        unfold region at *
        rw [Nat.pow_add,← Nat.div_div_eq_div_mul,hy,Nat.div_eq_of_lt hu]
      simpa only [Nat.zero_add] using span _ _ y sub _ hz
    · rintro j eq z hz
      obtain rfl := Nat.succ.inj eq
      simpa only [Nat.zero_add] using span _ _ y hy _ hz
  · intro y hy
    exact near i rfl y hy
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)

variable (q : Plan) (a : Nat)
theorem safeStep (p : Home.Position) (hp : p.1 ≤ v.U) (e : v.cells.Ids × Home.Position)
    (he : e ∈ v.home.choices p) {tail : Ticks} (h : v.upperSlack e.2.1 tail) :
    v.upperSlack p.1 (none :: (v.tags q a).trace e.1 ++ tail) := by
  obtain ⟨u,g⟩ := p
  rw [Home.choices,List.mem_append] at he
  rcases he with he|he
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'] at hj
    have hj' : j<v.U := by
      change u≤v.U at hp
      change ∃ i, i<v.U-u ∧ j=u+1*i at hj
      omega
    have res := v.resetUpper hj' h
    rw [List.replicate_succ,List.cons_append] at res
    intro x n hn _
    exact res x n hn (by intros;contradiction)
  cases u with
  | zero => contradiction
  | succ u =>
    obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp he
    rw [List.mem_range'] at hj
    change ∃ i, i<v.G-g ∧ j=g+1*i at hj
    have jg : j<v.G := by omega
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp k
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    let f := fun _ : Nat => [true]
    have step := parent (Wiring.ordinal v.m u j/2^8) (56*v.m-8)
      (v.forest.walk f (Wiring.ordinal v.m u j) (v.forest.pack.get p.val.2) (v.forest.pack.get p.val.1))
    have l := v.large
    have eq : Wiring.ordinal v.m u j / 2^(56*v.m)=u := by
      rw [Wiring.ordinal,Nat.mul_comm,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt jg,Nat.add_zero]
    have same (ts : Ticks) : expand f ts = ts := by
      induction ts with
      | nil => rfl
      | cons t ts ih => rw [← List.singleton_append,expand_append,ih];cases t <;>rfl
    rw [show 8*v.m+8+(56*v.m-8)=64*v.m by omega,Nat.div_div_eq_div_mul,
      ← Nat.pow_add,show 8+(56*v.m-8)=56*v.m by omega,eq,same,
      show 56*v.m-8=56*v.m-9+1 by omega,List.replicate_succ,List.cons_append] at step
    exact v.guards hp h step
#print axioms safeStep
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)


def cont (p : Option (v.cells.Ids × Nat)) : Ticks :=
  match p with
  | none => []
  | some (i,j) => ((v.tags q a).trace i).drop j

def liveAt (y : v.Vertex) (xs : Ticks) : Prop :=
  match y.1 with
  | none => Walk 0 0 xs
  | some (r,p) => r.1.1 ≤ v.U ∧ ∀ tail, v.upperSlack r.1.1 tail →
    Walk 0 0 (xs ++ (v.cont q a p ++ tail))

theorem rootLive : v.liveAt q a (v.z q) [] := by
  refine ⟨Nat.zero_le _,?_⟩
  intro tail h
  exact h 0 0 (by simpa only [Nat.zero_add] using span (64*v.m+2*v.b) 0 0 (by simp [region]))
    (by simp)

theorem liveAt_done (y : v.Vertex) (xs : Ticks) (h : v.liveAt q a y xs) :
    Walk 0 0 xs := by
  unfold liveAt at h
  cases eq : y.1 <;> rw [eq] at h
  · assumption
  · exact (Walk.cut (h.2 [] (by intro _ _ _ _;exact .done _ _))).1

def stamp {I : Type} (e : Event I) := if calls e then some (requestId e) else none

theorem openAt (r : Home.Position × Nat) (xs : Ticks) (h : r.1.1 ≤ v.U)
    (inv : ∀ tail, v.upperSlack r.1.1 tail → Walk 0 0 (xs ++ tail))
    (e : v.Vertex × Event v.cells.Ids) (he : e ∈ Tickets.decideAt (v.program q a) r) :
    v.liveAt q a e.1 (xs ++ [stamp e.2]) := by
  rw [Tickets.decideAt,List.mem_append] at he
  rcases he with he|he
  · split at he
    · obtain rfl := List.mem_singleton.mp he
      exact inv [none] (by intro _ _ _ _;exact .idle (.done ..))
    · contradiction
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨op,hop,hz⟩ := List.mem_flatMap.mp hz
  dsimp only at hz
  split at hz
  · obtain rfl := List.mem_singleton.mp hz
    refine ⟨(v.home.after _ h op hop).1,?_⟩
    intro tail ht
    rw [List.append_assoc]
    exact inv _ (v.safeStep q a _ h op hop ht)
  · contradiction

theorem twice {x n j : Nat} {xs ys : Ticks} (h : Walk x n (xs ++ some j::ys)) :
    Walk x n (xs ++ some j::some j::ys) := by
  induction xs generalizing x n with
  | nil =>
    cases h with
    | marked e t => exact .marked e (.marked (by simp [bitLength]) t)
  | cons k xs ih =>
    rw [List.cons_append] at h
    cases h with
    | idle t => exact .idle (ih t)
    | hidden e t => exact .hidden e (ih t)
    | marked e t => exact .marked e (ih t)
#print axioms openAt
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)

theorem advance (y : v.Vertex) (xs : Ticks) (h : v.liveAt q a y xs)
    (e : v.Vertex × Event v.cells.Ids) (he : e ∈ (v.tags q a).dispatch y) :
    v.liveAt q a e.1 (xs ++ [stamp e.2]) := by
  obtain ⟨_|⟨r,_|⟨i,j⟩⟩,u,l⟩ := y
  · obtain rfl := List.mem_singleton.mp he
    exact Walk.pad (show Walk 0 0 xs from h) 1
  · exact v.openAt q a r xs h.1 h.2 e he
  have inv : ∀ tail, v.upperSlack r.1.1 tail →
      Walk 0 0 (xs ++ (((v.tags q a).trace i).drop j ++ tail)) := h.2
  rw [Tickets.dispatch] at he
  cases d : ((v.tags q a).trace i).drop j with
  | nil =>
    rw [d] at he inv
    exact v.openAt q a r xs h.1 inv e he
  | cons s ss =>
    have nxt : ((v.tags q a).trace i).drop (j+1) = ss := by
      rw [← List.drop_drop,d];rfl
    rw [d] at he inv
    have move (k : Event v.cells.Ids) (hk : stamp k = s) :
        v.liveAt q a (some (r,some (i,j+1)),0,0) (xs ++ [stamp k]) := by
      refine ⟨h.1,?_⟩
      intro tail ht
      rw [List.append_assoc,cont,nxt,hk]
      exact inv tail ht
    cases s with
    | none =>
      obtain rfl := List.mem_singleton.mp he
      exact move _ rfl
    | some k =>
      have dwell (n m : Int) (b : Bool) :
          v.liveAt q a (some (r,some (i,j)),n,m) (xs ++ [stamp (Event.vote (I:=v.cells.Ids) k b)]) := by
        refine ⟨h.1,?_⟩
        intro tail ht
        rw [List.append_assoc,cont,d]
        exact twice (show Walk 0 0 (xs ++ some k :: (ss ++ tail)) from inv tail ht)
      by_cases z : u=0 <;> simp [z] at he
      · rcases he with rfl|rfl|rfl
        · exact dwell _ _ true
        · exact dwell _ _ false
        · exact move _ rfl
      · rcases he with rfl|rfl
        · exact dwell _ _ true
        · exact dwell _ _ false
#print axioms advance
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)

open Graph.Paths
attribute [local instance] dec
abbrev Call := Event v.cells.Ids
abbrev Journey := Path v.Vertex v.Call

def route (n : Nat) : List v.Journey := paths [(v.z q,.pass)] (v.linksAt q a) n

def word : v.Journey → List v.Call
  | .start _ => []
  | .step p i => word p ++ [i.weight]

theorem tracked (n : Nat) (p : v.Journey) (h : p ∈ v.route q a n) :
    (v.word p).length = n ∧
    v.liveAt q a (tip p) ((v.word p).map stamp) ∧
    ∀ e ∈ v.word p, calls e → requestId e < 2^(2*v.b+64*v.m) := by
  induction n generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,v.rootLive q a,by simp [word]⟩
  | succ n ih =>
    obtain ⟨y,hy,g⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp g
    split at hp
    · next eq =>
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨z,j,hj⟩ := ih y hy
      rw [word,List.map_append,List.map_singleton,List.length_append,z]
      refine ⟨rfl,?_,?_⟩
      · obtain ⟨r,_,hr⟩ := gatherMem _ _ _ (v.rawMem q a he)
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        change r = tip y at eq
        rw [eq] at hu
        exact v.advance q a _ _ j u hu
      · intro b hb hk
        rcases List.mem_append.mp hb with hb|hb
        · exact hj b hb hk
        · obtain rfl := List.mem_singleton.mp hb
          exact v.fits q a _ e he hk
    · contradiction
#print axioms tracked
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)

def spool : Nat → List v.Call → Record.Tape q.b
  | _,[] => []
  | t,e::es =>
    let flag := if take t && calls e then some (Packet.low (4*q.b) (requestId e)) else none
    (flag,dst t) :: spool (t+1) es

theorem len (t : Nat) (es : List v.Call) :
    (v.spool q take dst t es).length = es.length := by
  induction es generalizing t <;> simp_all [spool]

theorem trailed (t : Nat) (es : List v.Call) (x k : Nat)
    (ok : ∀ e ∈ es, calls e → requestId e < 2^(4*q.b))
    (walk : Walk x k (es.map stamp)) :
    Walk x k (ticks (v.spool q take dst t es)) := by
  induction es generalizing t x k with
  | nil => exact .done ..
  | cons e es ih =>
    have lt := ok e List.mem_cons_self
    have line := fun x k => ih (t+1) x k (fun u h => ok _ (List.mem_cons_of_mem _ h))
    by_cases h : calls e
    · simp only [List.map_cons,stamp,h,ite_true] at walk
      cases walk with
      | marked a w =>
        have size : (Packet.low (4*q.b) (requestId e)).val = requestId e :=
          Nat.mod_eq_of_lt (lt h)
        cases t0 : take t <;> simp only [spool,ticks,List.map_cons,h,t0,Bool.and_true,ite_true,
          Bool.false_eq_true,ite_false,Option.map_some,Option.map_none,size]
        · exact .hidden a (line _ _ w)
        · exact .marked a (line _ _ w)
    · simp only [List.map_cons,stamp,h] at walk
      have no : calls e = false := by cases he : calls e <;>simp_all
      simp only [spool,ticks,List.map_cons,no,Bool.and_false,Bool.false_eq_true,ite_false,Option.map_none]
      cases walk with
      | idle w => exact .idle (line _ _ w)
      | hidden a w => exact .hidden a (line _ _ w)
#print axioms trailed
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)

def delay (q : Plan) := 64*q.b*q.B - 256*q.D
def longWord (p : v.Journey) := v.word p ++ List.replicate (delay q) (.pass : v.Call)
def record (p : v.Journey) : Record.Tape q.b := v.spool q take dst 0 (v.longWord q p)

theorem longLength (p : v.Journey) (h : p ∈ v.route q a (256*q.D)) :
    (v.longWord q p).length = 64*q.b*q.B := by
  rw [longWord,List.length_append,List.length_replicate,(v.tracked q a _ _ h).1]
  have pos : 0<256*q.D := by have := q.pos;have := q.size;omega
  have bd := (Nat.div_lt_iff_lt_mul (show 0<64*q.b by have := q.pos;omega)).mp (q.blockFits (t:=256*q.D-1) (by omega))
  rw [Nat.mul_comm q.B] at bd
  unfold delay
  omega

theorem history {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D)) :
    History q (2^H) i (v.record q take dst p) := by
  have c := v.tracked q a _ _ h
  refine ⟨?_,⟨0,0,v.trailed q take dst 0 _ 0 0 ?_ ?_⟩,⟨H,Nat.le_refl _,size⟩,hi⟩
  · rw [record,len,v.longLength q a p h]
  · intro e he hc
    rcases List.mem_append.mp he with a|a
    · exact Nat.lt_of_lt_of_le (c.2.2 _ a hc) (Nat.pow_le_pow_right (by decide) space)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
      contradiction
  · rw [longWord,List.map_append,List.map_replicate]
    exact (v.liveAt_done q a _ _ c.2.1).pad (delay q)
#print axioms history
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

def before : List v.Call → Fin (2^v.bits)
  | [] => u
  | e::es => Packet.low v.bits ((before es).val ^^^ (e.inside v.half v.fetch).mask)

def eventAt (es : List v.Call) (t : Nat) := es[t]?.getD .pass

def traceLine (es : List v.Call) (home : Nat) : Line K w g v.half where
  fit := fit
  half := v.hh
  base := origin v.m v.b w home
  src t := if t<es.length then src t else dst t
  leaf t := requestId (v.eventAt es t)
  α t := ((v.eventAt es t).inside v.half v.fetch).weight (v.before u (es.drop (t+1)))
  β t := Contact.beta v.half (v.eventAt es t)

theorem privateAction (e : v.Call) (es : List v.Call) (x : Data (Fin (2^v.bits)) K)
    (d : Nat) :
    (e.inside v.half v.fetch).action x (v.before u es) d =
      (e.inside v.half v.fetch).weight (v.before u es)*x (v.before u (e::es)) d := rfl

theorem silent (es : List v.Call) (home t : Nat) (ht : es.length ≤ t) :
    (v.traceLine dst src fit u es home).quiet t (dst t) = 1 := by
  have p : v.eventAt es t = .pass := by
    rw [eventAt,List.getElem?_eq_none ht];rfl
  have z : (Op.scalar (0:K) : KeySpace.A K w) = 0 := by
    apply Op.point;intros;simp [Op.scalar_apply,Op.zero_apply,zero_mul]
  simp only [Line.quiet,traceLine,ite_eq_right (Nat.not_lt.mpr ht),ite_true,p,
    Event.inside,constantPacket,show Contact.beta v.half (.pass : v.Call)=0 from rfl,
    z,mul_zero,add_zero,Contact.Job.unit]
#print axioms silent
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

def armAt (L : Line K w g v.half) (t : Nat) (e : v.Call) :=
  if take t && calls e then
    Contact.hit w g (L.base (requestId e)) t v.half (L.β t) (dst t) (L.src t)
  else L.quiet t (dst t)

def chrono (L : Line K w g v.half) : Nat → List v.Call → All K w
  | _,[] => 1
  | t,e::es =>
    chrono L (t+1) es * bankAt t (v.armAt take dst L t e)

theorem armEq (L : Line K w g v.half) (t : Nat) (e : v.Call)
    (size : calls e → requestId e < 2^(4*q.b)) :
    let slot : Record.Slot q.b :=
      (if take t && calls e then some (Packet.low (4*q.b) (requestId e)) else none,dst t)
    (L.stage t slot false).f = v.armAt take dst L t e := by
  intro slot
  unfold slot armAt
  split
  · next h =>
    let j := Packet.low (4*q.b) (requestId e)
    have eq : j.val = requestId e := Nat.mod_eq_of_lt (size (Bool.and_eq_true _ _ |>.mp h).2)
    let x := L.hit t j.val (dst t)
    change x.target g w v.half = _
    rw [←Contact.Job.complete x _ L.fit L.half]
    unfold x Line.hit
    rw [eq]
    rfl
  · rfl

theorem pathEq (L : Line K w g v.half) (t : Nat) (es : List v.Call)
    (size : ∀ e ∈ es, calls e → requestId e < 2^(4*q.b)) :
    L.path t (v.spool q take dst t es) = v.chrono take dst L t es := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [spool,Line.path,Line.chain,Piece.run,chrono]
    rw [← ih (t+1) (fun z h => size z (List.mem_cons_of_mem _ h)),
      ← v.armEq q take dst L t e (size _ List.mem_cons_self)]
    rfl
#print axioms pathEq
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem strip (L : Line K w g v.half) (es : List v.Call) (t n : Nat)
    (empty : ∀ j, t+es.length ≤ j → L.quiet j (dst j) = 1) :
    v.chrono take dst L t (es ++ List.replicate n .pass) = v.chrono take dst L t es := by
  induction es generalizing t with
  | nil =>
    rw [List.nil_append,chrono]
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      have z : v.armAt take dst L t .pass = 1 := by rw [armAt,calls.eq_def,Bool.and_false,ite_eq_right (by decide)];exact empty t (Nat.le_refl _)
      rw [List.replicate_succ,chrono,z,bankOne,mul_one]
      exact ih _ (fun j h => empty j (by omega))
  | cons e es ih =>
    rw [List.cons_append,chrono,chrono,ih]
    intro j h;apply empty;rw [List.length_cons];omega

theorem projected {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D)) :
    let ys := v.record q take dst p
    let L := v.traceLine dst src fit u (v.word p)
    Threshold.sum (admitted q ys) (Line.readMask L q (2^H) i ys) =
    if q.accepts (q.ticks (signals q.B ys))
    then v.chrono take dst (L i) 0 (v.word p) else 0 := by
  intro ys L
  have hist := v.history q a take dst hi size space p h
  rw [Line.agreement L hist]
  have fitAll : ∀ e ∈ v.longWord q p, calls e → requestId e < 2^(4*q.b) := by
    intro e he hc
    rcases List.mem_append.mp he with he|he
    · exact Nat.lt_of_lt_of_le ((v.tracked q a _ p h).2.2 _ he hc) (Nat.pow_le_pow_right (by decide) space)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
      contradiction
  unfold ys
  rw [record,v.pathEq q take dst (L i) 0 _ fitAll,longWord,
    v.strip take dst (L i) _ _ _ (by intro j hj;exact v.silent dst src fit u _ _ _ (by omega))]
#print axioms projected
end EntryClock.Instance

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

def choices (y : Record.Slot b) (r : Bool) :=
  match y.1 with
  | none => [y]
  | some _ => if r then [y] else [(none,y.2),y]

def expand : Record.Tape b → Mask → List (Record.Tape b)
  | [],_ => [[]]
  | y::ys,m => (choices y (m.headD false)).flatMap fun z =>
      (expand ys m.tail).map (z :: ·)

theorem same {ys zs : Record.Tape b} {m : Mask} (h : zs ∈ expand ys m) :
    select zs m = select ys m := by
  induction ys generalizing zs m with
  | nil => obtain rfl := List.mem_singleton.mp h;rfl
  | cons y ys ih =>
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
    obtain ⟨ts,hz',rfl⟩ := List.mem_map.mp h
    cases m with
    | nil => rfl
    | cons r m =>
      rw [select,select,ih (m:=m) hz']
      obtain ⟨_|j,d⟩ := y <;> cases r <;> simp [choices] at hz <;>
        first | subst z;rfl | rcases hz with rfl|rfl <;> rfl

theorem combo (t : Nat) (j : Fin (2^(4*b))) (d : Fin 16) (eq : L.leaf t = j.val) :
    L.quiet t d + (L.stage t (some j,d) false).f =
      Contact.mainArm w g (L.base j.val) t a (L.α t) (L.β t) d (L.src t) := by
  have e := Contact.plain (⟨t,L.base j.val,L.src t,d,false,L.α t,L.β t⟩ : Tick K) a L.fit L.half rfl
  simp only [Tick.i,Tick.j,Nat.add_right_cancel_iff,Fin.val_inj] at e
  rw [Line.quiet,eq]
  exact e.symm
#print axioms combo
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

def merge (t : Nat) (y : Record.Slot b) (r : Bool) : Piece K w :=
  match y.1 with
  | none => L.stage t y false
  | some v =>
    if r then L.stage t y true
    else
      let c : Tick K := ⟨t,L.base v.val,L.src t,y.2,false,L.α t,L.β t⟩
      .direct (c.f g w a) (c.local_f L.fit L.half)

def Aligned : Nat → Record.Tape b → Prop
  | _,[] => True
  | t,y::ys => (∀ j, y.1 = some j → L.leaf t = j.val) ∧ Aligned (t+1) ys

theorem addBank (t : Nat) (x y : KeySpace.A K w) :
    bankAt t (x+y) = bankAt t x + bankAt t y := by
  apply Op.point;intros;rfl

theorem sumArm (t : Nat) (y : Record.Slot b) (r : Bool)
    (h : ∀ j, y.1 = some j → L.leaf t = j.val) :
    sum (choices y r) (fun z => bankAt t (L.stage t z false).f) =
    bankAt t (merge L t y r).fused := by
  obtain ⟨_|v,d⟩ := y
  · rw [choices,Threshold.single]
    exact congrArg (bankAt t) (L.stage_eq t (none,d) false).symm
  cases r with
  | true =>
    simp only [choices,ite_true,Threshold.single]
    exact congrArg (bankAt t) (L.stage_eq t (some v,d) true).symm
  | false =>
    have eq := combo L t v d (h _ rfl)
    let c : Tick K := ⟨t,L.base v.val,L.src t,d,false,L.α t,L.β t⟩
    have all : (merge L t (some v,d) false).fused = c.f g w a := by
      simp only [merge,Bool.false_eq_true,ite_false,Piece.fused,Piece.direct,one_mul,c]
    rw [all,← Contact.Job.forward c a L.fit]
    change sum [(none,d),(some v,d)] _ = _
    rw [Threshold.sum,Threshold.single,← addBank]
    exact congrArg (bankAt t) eq
#print axioms sumArm
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

def circuit : Nat → Record.Tape b → Mask → List (Piece K w)
  | _,[],_ => []
  | t,y::ys,m => merge L t y (m.headD false) :: circuit (t+1) ys m.tail

theorem collapse (t : Nat) (ys : Record.Tape b) (m : Mask) (h : Aligned L t ys) :
    sum (expand ys m) (L.path t) = Piece.run Piece.fused t (circuit L t ys m) := by
  induction ys generalizing t m with
  | nil => rw [expand,Threshold.single];rfl
  | cons y ys ih =>
    rw [expand,Threshold.bind_sum,circuit,Piece.run,← ih _ _ h.2,←sumArm L _ _ _ h.1,←Threshold.left]
    apply congrArg (sum _)
    funext z
    rw [Threshold.mapped,←Threshold.right]
    rfl

def sweep (t : Nat) (ys : Record.Tape b) (m : Mask) :=
  let cs := circuit L t ys m
  Piece.run Piece.r t cs * Piece.run Piece.m t cs * Piece.run Piece.f t cs

theorem merged (t : Nat) (ys : Record.Tape b) (m : Mask) (h : Aligned L t ys) :
    sweep L t ys m = sum (expand ys m) (L.path t) := by
  rw [sweep,Piece.combine,collapse L t ys m h]

#print axioms merged
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable {p : PhaseClock.Plan} {q i : Nat} {ys : Record.Tape p.b} {ms : List Mask}
  (lines : Nat → Line K w g a)

theorem one (h : History p q i ys) (m : ms ∈ admitted p ys)
    (zs : Record.Tape p.b) (hz : zs ∈ expand ys ms.flatten) :
    Line.readMask lines p q i zs ms =
    Threshold.lambda (All K w) (29*p.b) p.threshold ms * (lines i).path 0 zs := by
  have r := (h.route m).2.2.2
  dsimp only [Line.readMask]
  rw [same hz,r]
  split
  · next e =>
    rw [Threshold.single]
    simp only [Line.routeValue,(lines i).plain 0 zs _ (Line.noPick e),Line.path]
  · rw [Threshold.single]
    exact congrArg (_ * ·) ((lines i).fold 0 zs ms.flatten)

theorem grouped (h : History p q i ys) (m : ms ∈ admitted p ys)
    (ok : Aligned (lines i) 0 ys) :
    sum (expand ys ms.flatten) (fun zs => Line.readMask lines p q i zs ms) =
      Threshold.lambda (All K w) (29*p.b) p.threshold ms *
        sweep (lines i) 0 ys ms.flatten := by
  rw [merged _ _ _ _ ok,←Threshold.left]
  generalize eq : expand ys ms.flatten = us
  have inc : ∀ z ∈ us, z ∈ expand ys ms.flatten := by rw [eq];intros;assumption
  clear eq
  induction us with
  | nil => rfl
  | cons z zs ih =>
    rw [Threshold.sum,Threshold.sum,one lines h m z (inc z List.mem_cons_self),
      ih (fun x hx => inc x (List.mem_cons_of_mem _ hx))]
#print axioms grouped
end EntryClock.Ghost

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem aligned (t : Nat) (es : List v.Call) (L : Line K w g v.half)
    (ok : ∀ j e, es[j]? = some e → calls e →
      requestId e < 2^(4*q.b) ∧ L.leaf (t+j) = requestId e) :
    Ghost.Aligned L t (v.spool q take dst t es) := by
  induction es generalizing t with
  | nil => trivial
  | cons e es ih =>
    rw [spool]
    refine ⟨?_,ih (t+1) ?_⟩
    · intro j h
      dsimp only at h
      split at h
      · next c =>
        obtain rfl := Option.some.inj h
        have z := ok 0 e rfl (Bool.and_eq_true _ _ |>.mp c).2
        exact z.2.trans (Nat.mod_eq_of_lt z.1).symm
      · contradiction
    · intro j u hj hu
      rw [show t+1+j=t+(j+1) by omega]
      exact ok (j+1) u hj hu

theorem alignAll (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey)
    (h : p ∈ v.route q a (256*q.D)) (i : Nat) :
    Ghost.Aligned (v.traceLine dst src fit u (v.word p) i) 0 (v.record q take dst p) := by
  apply v.aligned
  intro j e he hc
  rw [longWord] at he
  by_cases good : j < (v.word p).length
  · rw [List.getElem?_append_left good] at he
    refine ⟨Nat.lt_of_lt_of_le ((v.tracked q a _ p h).2.2 _ (List.mem_of_getElem? he) hc)
      (Nat.pow_le_pow_right (by decide) space),?_⟩
    simp only [traceLine,eventAt,Nat.zero_add,he,Option.getD_some]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt good)] at he
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? he)
    contradiction
#print axioms alignAll
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem physicalGroups {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q take dst p)) :
    let ys := v.record q take dst p
    let L := v.traceLine dst src fit u (v.word p)
    Threshold.sum (Ghost.expand ys ms.flatten) (fun zs => Line.readMask L q (2^H) i zs ms) =
      Threshold.lambda (All K w) (29*q.b) q.threshold ms * Ghost.sweep (L i) 0 ys ms.flatten :=
  Ghost.grouped _ (v.history q a take dst hi size space p h) m
    (v.alignAll q a take dst src fit u space p h i)
#print axioms physicalGroups
end EntryClock.Instance

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record Threshold
variable {X Y Z : Type} {b : Nat}

theorem image {xs : List X} (nd : xs.Nodup) (f : X → Y) (hf : ∀ x y, f x = f y → x=y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨d,t⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih t⟩
    intro m
    obtain ⟨y,a,e⟩ := List.mem_map.mp m
    exact d (hf y x e ▸ a)

theorem pool {xs : List X} (nd : xs.Nodup) (ys : X → List Y) (m : ∀ x, (ys x).Nodup)
    (f : X → Y → Z) (hf : ∀ x y u v, f x y = f u v → x=u ∧ y=v) :
    (xs.flatMap fun x => (ys x).map (f x)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨d,t⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨image (m _) _ (fun _ _ e => (hf _ _ _ _ e).2),ih t,?_⟩
    intro a ha c hc eq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,g⟩ := List.mem_flatMap.mp hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp g
    exact d ((hf _ _ _ _ eq).1.symm ▸ hu)

theorem masksUnique (xs : Block X) : (masks xs).Nodup := by
  induction xs with
  | nil => simp [masks]
  | cons x xs ih =>
    have n (k : Bool) := image ih (List.cons k) (by intros;simp_all)
    cases x with
    | none => exact n false
    | some x =>
      rw [masks,List.nodup_append]
      refine ⟨n _,n _,?_⟩
      intro a ha c hc eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      cases eq

theorem tuplesUnique (bs : List (Block X)) : (tuples bs).Nodup := by
  induction bs with
  | nil => simp [tuples]
  | cons x xs ih =>
    exact pool (masksUnique x) (fun _ => tuples xs) (fun _ => ih)
      List.cons (fun _ _ _ _ h => List.cons.inj h)

theorem branchesUnique (ys : Record.Tape b) (m : Mask) : (expand ys m).Nodup := by
  induction ys generalizing m with
  | nil => simp [expand]
  | cons y ys ih =>
    have n (r : Bool) : (choices y r).Nodup := by
      obtain ⟨_|j,d⟩ := y <;> cases r <;> simp [choices]
    exact pool (n _) (fun _ => expand ys m.tail) (fun _ => ih _) List.cons
      (fun _ _ _ _ h => List.cons.inj h)

theorem admittedUnique (p : PhaseClock.Plan) (ys : Record.Tape p.b) :
    (admitted p ys).Nodup := List.Pairwise.filter _ (tuplesUnique _)
#print axioms branchesUnique
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record Threshold
variable {X Y Z : Type} {b : Nat}

theorem starts (x y : Record.Slot b) (xs ys : Record.Tape b) (m : Mask) :
    (x::xs) ∈ expand (y::ys) m ↔ x ∈ choices y (m.headD false) ∧ xs ∈ expand ys m.tail := by
  simp [expand]

theorem lens {xs ys : Record.Tape b} {m : Mask} (h : xs ∈ expand ys m) :
    xs.length = ys.length := by
  induction ys generalizing xs m with
  | nil => obtain rfl := List.mem_singleton.mp h;rfl
  | cons y ys ih =>
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨_,hu,rfl⟩ := List.mem_map.mp hm
    exact congrArg Nat.succ (ih hu)

theorem flip (xs ys : Record.Tape b) (m : Mask) :
    (xs ∈ expand ys [] ∧ permit xs m) ↔ (xs ∈ expand ys m ∧ permit ys m) := by
  induction ys generalizing xs m with
  | nil => simp [expand];intro e;rw [e]
  | cons y ys ih =>
    cases xs with
    | nil => simp [expand]
    | cons x xs =>
      cases m with
      | nil => simp [permit,ticks,compatible]
      | cons r m =>
        have j := ih xs m
        obtain ⟨_|s,i⟩ := x <;> obtain ⟨_|t,l⟩ := y <;> cases r <;>
          simp only [starts,List.headD_cons,List.headD_nil,List.tail_cons,List.tail_nil,
            choices,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,
            Prod.mk.injEq,Option.some.injEq,reduceCtorEq,
            permit,ticks,List.map_cons,Option.map,compatible] at * <;> grind
#print axioms flip
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record Threshold
variable {X Y Z : Type} {b : Nat}

theorem splitMask (xs ys : Record.Tape b) (m r : Mask) (h : xs.length = m.length)
    (ok : permit (xs++ys) (m++r)) : permit xs m ∧ permit ys r := by
  induction xs generalizing m with
  | nil =>
    have e : m=[] := List.eq_nil_of_length_eq_zero h.symm
    subst m
    exact ⟨trivial,ok⟩
  | cons x xs ih =>
    cases m with
    | nil => contradiction
    | cons z m =>
      have len := Nat.succ.inj h
      obtain ⟨_|u,s⟩ := x <;> cases z <;> first | exact ih m len ok | contradiction

theorem matchBy {n : Nat} {ys zs : Record.Tape b} {ms : List Mask}
    (ok : matchAll (signals n ys) ms) (same : zs.length = ys.length)
    (can : permit zs ms.flatten) : matchAll (signals n zs) ms := by
  induction n generalizing ys zs ms with
  | zero => exact ok
  | succ n ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      have hm : permit (ys.take (64*b)) m ∧ matchAll (signals n (ys.drop (64*b))) ms := ok
      have eq := (selection hm.1).2
      have len : (zs.take (64*b)).length = m.length := by
        rw [←eq,mask,ticks,List.length_map,List.length_map,(selection hm.1).1,
          List.length_take,List.length_take,same]
      rw [List.flatten_cons] at can
      have ⟨f,g⟩ := splitMask _ (zs.drop (64*b)) m ms.flatten len (by rw [List.take_append_drop];exact can)
      exact ⟨f,ih hm.2 (by simp [same]) g⟩

theorem swap {p : PhaseClock.Plan} (xs ys : Record.Tape p.b) (ms : List Mask)
    (full : ys.length = 64*p.b*p.B) :
    (xs ∈ expand ys [] ∧ ms ∈ admitted p xs) ↔
    (xs ∈ expand ys ms.flatten ∧ ms ∈ admitted p ys) := by
  constructor
  · rintro ⟨a,h⟩
    have e := List.mem_filter.mp h
    have u := (tuples_exact ..).mp e.1
    have tiny := (selected_blocks ((lens a).trans full) u (legalEnough e.2)).1
    have t := (flip _ _ _).mp ⟨a,tiny⟩
    exact ⟨t.1,List.mem_filter.mpr ⟨(tuples_exact ..).mpr (matchBy u (lens a).symm t.2),e.2⟩⟩
  · rintro ⟨a,h⟩
    have e := List.mem_filter.mp h
    have u := (tuples_exact ..).mp e.1
    have tiny := (selected_blocks full u (legalEnough e.2)).1
    have t := (flip _ _ _).mpr ⟨a,tiny⟩
    exact ⟨t.1,List.mem_filter.mpr ⟨(tuples_exact ..).mpr (matchBy u (lens a) t.2),e.2⟩⟩
#print axioms swap
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record Threshold
variable {X Y Z : Type} {b : Nat}

open Lean.Grind Lean.Grind.Semiring
variable {R : Type} [Ring R]
theorem permute (f : X → R) {xs ys : List X} (e : xs.Perm ys) :
    sum xs f = sum ys f := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [sum,sum,ih]
  | swap => simp only [sum];grind
  | trans _ _ ih jh => exact ih.trans jh

theorem fubini {p : PhaseClock.Plan} (ys : Record.Tape p.b)
    (full : ys.length = 64*p.b*p.B)
    (f : Record.Tape p.b → List Mask → R) :
    sum (expand ys []) (fun xs => sum (admitted p xs) (f xs)) =
    sum (admitted p ys) (fun ms => sum (expand ys ms.flatten) (fun xs => f xs ms)) := by
  have n := pool (branchesUnique ys []) (admitted p) (admittedUnique p) Prod.mk
    (fun _ _ _ _ h => Prod.mk.inj h)
  have m := pool (admittedUnique p ys) (fun ms => expand ys ms.flatten)
    (fun _ => branchesUnique _ _) (fun m x => (x,m)) (fun _ _ _ _ h => (Prod.mk.inj h).symm)
  have eq := (List.perm_ext_iff_of_nodup n m).mpr (by
    rintro ⟨xs,ms⟩
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
    have t := swap xs ys ms full
    grind)
  have c := permute (fun z => f z.1 z.2) eq
  simp only [bind_sum,mapped] at c
  exact c
#print axioms fubini
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable {p : PhaseClock.Plan} {q i : Nat} {ys zs : Record.Tape p.b}
  (lines : Nat → Line K w g a)

theorem inheritWalk {xs ys : Record.Tape b} {x k : Nat} (h : xs ∈ expand ys [])
    (u : Walk x k (ticks ys)) : Walk x k (ticks xs) := by
  induction ys generalizing xs x k with
  | nil => obtain rfl := List.mem_singleton.mp h;exact u
  | cons y ys ih =>
    obtain ⟨z,hz,r⟩ := List.mem_flatMap.mp h
    obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp r
    obtain ⟨_|v,d⟩ := y
    · obtain rfl := List.mem_singleton.mp hz
      change Walk x k (none :: ticks ys) at u
      cases u with
      | idle w => exact .idle (ih ht w)
      | hidden e w => exact .hidden e (ih ht w)
    · change Walk x k (some v.val :: ticks ys) at u
      cases u with
      | marked e w =>
        rcases List.mem_cons.mp hz with rfl|hz
        · exact .hidden e (ih ht w)
        · obtain rfl := List.mem_singleton.mp hz
          exact .marked e (ih ht w)

theorem inheritHist (h : History p q i ys) (hz : zs ∈ expand ys []) : History p q i zs := by
  obtain ⟨x,k,u⟩ := h.walk
  exact ⟨(lens hz).trans h.full,⟨x,k,inheritWalk hz u⟩,h.fits,h.home⟩

theorem sameSum {X R : Type} [Ring R] (xs : List X) (f g : X → R)
    (h : ∀ x ∈ xs, f x = g x) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Threshold.sum,Threshold.sum,h x List.mem_cons_self,
      ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))]

def total (L : Line K w g a) (p : PhaseClock.Plan) (ys : Record.Tape p.b) :=
  sum (admitted p ys) fun ms =>
    Threshold.lambda (All K w) (29*p.b) p.threshold ms * sweep L 0 ys ms.flatten

theorem projection (h : History p q i ys) (ok : Aligned (lines i) 0 ys) :
    total (lines i) p ys = sum (expand ys []) fun xs =>
      if p.accepts (p.ticks (signals p.B xs)) then (lines i).path 0 xs else 0 := by
  have t := fubini ys h.full (fun xs => Line.readMask lines p q i xs)
  refine Eq.trans ?_ (Eq.trans t.symm ?_)
  · exact sameSum _ _ _ (fun m hm => (grouped lines h hm ok).symm)
  · exact sameSum _ _ _ (fun x hx => Line.agreement lines (inheritHist h hx))
#print axioms projection
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

abbrev Series (K : Type) [CommRing K] (w : Nat) := List Nat → All K w

def edge (t : Nat) (x : Series K w) (y : Record.Slot b) (l : List Nat) :=
  bankAt t (L.stage t y false).f * x (if y.1.isSome then t::l else l)

def mixed : Nat → Record.Tape b → Series K w → Series K w
  | _, [], x => x
  | t, y::ys, x => mixed (t+1) ys (fun l => sum (choices y false) (fun z => edge L t x z l))

theorem unfoldEdge (t : Nat) (y : Record.Slot b) (ys : Record.Tape b)
    (x : Series K w) (l : List Nat) :
    L.path (t+1) ys * edge L t x y (Line.tokens (t+1) ys ++ l) =
    L.path t (y::ys) * x (Line.tokens t (y::ys) ++ l) := by
  rw [edge,Line.path,Line.path,Line.chain,Piece.run,mul_assoc]
  cases e : y.1 <;> simp only [Line.tokens,ticks,List.map_cons,e,Option.map,PhaseClock.Plan.positions,
    List.cons_append,List.headD_nil,List.tail_nil] <;> rfl

theorem split (t : Nat) (ys : Record.Tape b) (x : Series K w) (l : List Nat) :
    mixed L t ys x l = sum (expand ys []) (fun zs => L.path t zs * x (Line.tokens t zs ++ l)) := by
  induction ys generalizing t x with
  | nil => rw [expand,Threshold.single];exact (one_mul _).symm
  | cons y ys ih =>
    rw [mixed,ih,expand,Threshold.bind_sum]
    have transp {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → All K w) :
        sum xs (fun z => sum ys (f z)) = sum ys (fun u => sum xs (fun z => f z u)) := by
      induction xs with
      | nil => exact (Threshold.zeroes ys).symm
      | cons z zs r => simp only [Threshold.sum,r,Threshold.add]
    simp only [List.headD_nil,List.tail_nil,Threshold.mapped]
    rw [transp]
    apply sameSum
    intro zs _
    rw [←Threshold.left]
    exact sameSum _ _ _ (fun z _ => unfoldEdge L t z zs x l)
#print axioms split
end EntryClock.Ghost

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

def read (t : Nat) (y : Record.Slot b) (x : Series K w) (l : List Nat) :=
  match y.1 with
  | none => bankAt t (L.quiet t y.2) * x l
  | some j =>
    let c := L.base j.val
    bankAt t (Contact.mainArm w g c t a (L.α t) (L.β t) y.2 (L.src t)) * x l +
      bankAt t (Contact.hit w g c t a (L.β t) y.2 (L.src t)) * (x (t::l) + -(x l))

def execute : Nat → Record.Tape b → Series K w → Series K w
  | _,[],x => x
  | t,y::ys,x => execute (t+1) ys (read L t y x)

theorem fromJobs (t : Nat) (y : Record.Slot b) (x : Series K w) (l : List Nat)
    (h : ∀ j, y.1 = some j → L.leaf t = j.val) :
    read L t y x l = sum (choices y false) (fun z => edge L t x z l) := by
  obtain ⟨_|v,d⟩ := y
  · rw [show choices ((none,d) : Record.Slot b) false = [(none,d)] from rfl,Threshold.single]
    rfl
  · let c := L.hit t v.val d
    have eq : Contact.hit w g (L.base v.val) t a (L.β t) d (L.src t) =
        (L.stage t (some v,d) false).f := Contact.Job.complete c a L.fit L.half
    simp only [read,choices,Bool.false_eq_true,ite_false,Threshold.sum,add_zero]
    rw [← combo L _ _ _ (h _ rfl),eq,addBank]
    change _ = bankAt t (L.quiet t d)*x l + bankAt t (L.stage t (some v,d) false).f*x (t::l)
    rw [right_distrib,left_distrib,Ring.mul_neg]
    grind

theorem exactExec (t : Nat) (ys : Record.Tape b) (x : Series K w) (ok : Aligned L t ys) :
    execute L t ys x = mixed L t ys x := by
  induction ys generalizing t x with
  | nil => rfl
  | cons y ys ih =>
    rw [execute,mixed,ih _ _ ok.2,show read L t y x = _ from funext (fun l => fromJobs L t y x l ok.1)]
#print axioms exactExec
end EntryClock.Ghost
end


section
namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable (p : PhaseClock.Plan) {q i : Nat} {ys : Record.Tape p.b}
  (lines : Nat → Line K w g a)

def seed (x : All K w) : Series K w := fun ts =>
  if p.accepts ts then x else 0

theorem rankProjection (h : History p q i ys) (ok : Aligned (lines i) 0 ys) (x : All K w) :
    execute (lines i) 0 ys (seed p x) [] = total (lines i) p ys * x := by
  rw [exactExec _ _ _ _ ok,split,projection lines h ok,←Threshold.right]
  apply sameSum
  intro zs hz
  rw [Line.aligned _ _ _ ((lens hz).trans h.full),List.append_nil,seed]
  split <;> simp only [mul_zero,zero_mul]
#print axioms rankProjection
end EntryClock.Ghost
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem relayProjection {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (x : All K w) :
    let ys := v.record q (fun _ => true) dst p
    let L := v.traceLine dst src fit u (v.word p)
    Ghost.execute (L i) 0 ys (Ghost.seed q x) [] = Ghost.total (L i) q ys * x :=
  Ghost.rankProjection q _ (v.history q a _ dst hi size space p h)
    (v.alignAll q a _ dst src fit u space p h i) x

#print axioms relayProjection
end EntryClock.Instance

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable (lines : Nat → Line K w g a) {p : PhaseClock.Plan} {q i : Nat}
    {ys : Record.Tape p.b} {ms : List Mask}

theorem noReturn (t : Nat) (ys : Record.Tape b) (m : Mask) (z : Threshold.marks m = 0) :
    Piece.run Piece.r t (circuit L t ys m) = 1 ∧ Piece.run Piece.m t (circuit L t ys m) = 1 := by
  induction ys generalizing t m with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    have h : m.headD false = false ∧ Threshold.marks m.tail = 0 := by
      cases m with
      | nil => exact ⟨rfl,rfl⟩
      | cons a m => cases a <;> simp_all [Threshold.marks]
    have c := ih (t+1) _ h.2
    have one : (merge L t y false).r = 1 ∧ (merge L t y false).m = 1 := by
      obtain ⟨_|j,d⟩ := y <;>exact ⟨rfl,rfl⟩
    simp only [circuit,h.1,Piece.run,c.1,c.2,one.1,one.2,bankOne,one_mul,true_and]

def transfer (i : Nat) (xs : Record.Tape b) (m : Mask) (r : Route) :=
  let cs (j : Nat) := circuit (lines j) 0 xs m
  let f := Piece.run Piece.f 0 (cs i)
  match r with
  | none => f
  | some (j,k) => Piece.run Piece.r 0 (cs j) * Piece.run Piece.m 0 (cs k) * f

def readRank (p : PhaseClock.Plan) (q i : Nat) (ys : Record.Tape p.b) (ms : List Mask) :=
  let rs := physical p.b p.B i (select ys ms.flatten) []
  Threshold.lambda (All K w) (29*p.b) p.threshold ms *
    sum (routes p.b q p.D rs) (transfer lines i ys ms.flatten)

theorem readRank_eq (h : History p q i ys) (m : ms ∈ admitted p ys) :
    readRank lines p q i ys ms = Threshold.lambda (All K w) (29*p.b) p.threshold ms *
      sweep (lines i) 0 ys ms.flatten := by
  dsimp only [readRank,sweep]
  rw [(h.route m).2.2.2]
  split
  · next e =>
    have c := noReturn (lines i) 0 ys ms.flatten (Line.noPick e)
    rw [Threshold.single,c.1,c.2,one_mul,one_mul];rfl
  · rw [Threshold.single];rfl
#print axioms readRank_eq
end EntryClock.Ghost

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem stripExec (L : Line K w g v.half) (es : List v.Call) (t n : Nat)
    (x : Ghost.Series K w) (idle : ∀ j, t+es.length ≤ j → L.quiet j (dst j) = 1) :
    Ghost.execute L t (v.spool q (fun _ => true) dst t (es ++ List.replicate n .pass)) x =
    Ghost.execute L t (v.spool q (fun _ => true) dst t es) x := by
  induction es generalizing t x with
  | nil =>
    rw [List.nil_append,spool,Ghost.execute]
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,spool,Ghost.execute]
      have eq : Ghost.read L t ((none,dst t) : Record.Slot q.b) x = x := by
        funext l
        simp only [Ghost.read,idle t (Nat.le_refl _),bankOne,one_mul]
      change Ghost.execute L (t+1) _ (Ghost.read L t ((none,dst t) : Record.Slot q.b) x) = _
      rw [eq]
      exact ih (t+1) (fun j hj => idle j (by omega))
  | cons e es ih =>
    rw [List.cons_append,spool,spool,Ghost.execute,Ghost.execute]
    exact ih _ _ (fun j h => idle j (by rw [List.length_cons];omega))

def scores (H i : Nat) (p : v.Journey) :=
  let ys := v.record q (fun _ => true) dst p
  let L := v.traceLine dst src fit u (v.word p)
  Threshold.sum (admitted q ys) (Ghost.readRank L q (2^H) i ys)

def actionAt (i : Nat) (p : v.Journey) (x : All K w) :=
  let ys := v.spool q (fun _ => true) dst 0 (v.word p)
  let L := v.traceLine dst src fit u (v.word p)
  Ghost.execute (L i) 0 ys (Ghost.seed q x) []

theorem rankEq {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (x : All K w) :
    v.actionAt q dst src fit u i p x = v.scores q dst src fit u H i p * x := by
  have eq := v.relayProjection q a dst src fit u hi size space p h x
  dsimp only [record,longWord] at eq
  rw [v.stripExec q dst _ _ _ _ _ (by intro j hj;exact v.silent dst src fit u _ _ _ (by omega))] at eq
  refine eq.trans (congrArg (· * x) ?_)
  exact Ghost.sameSum _ _ _ (fun ms hm =>
    (Ghost.readRank_eq _ (v.history q a _ dst hi size space p h) hm).symm)
#print axioms rankEq
end EntryClock.Instance

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K X : Type} [CommRing K] {m : Nat}

def spectator (p : Op K X) : Graph.Signed.A K X where
  app f z := p.app (fun x => f (z.1,z.2.1,x)) z.2.2
  linear f g z := p.linear (fun x => f (z.1,z.2.1,x)) (fun x => g (z.1,z.2.1,x)) z.2.2

theorem twirl (p : Op K X) (u : Bool) (x : X → K) (i : X) :
    p.app (fun j => twist u (x j)) i = twist u (p.app x i) := by
  cases u
  · rfl
  · have h := p.linear x (fun j => -x j) i
    have e : (fun j => x j + -x j) = (fun _ => (0:K)) := by funext j;grind
    rw [e,p.app_zero] at h
    change p.app (fun j => -x j) i = -p.app x i
    grind

theorem commutes (p : Op K X) (i : V m) : spectator p * g i = g i * spectator p := by
  apply Op.point;intro f z
  exact twirl p (Bits.beforeBit (z.1 i.1) i.2.val) (fun x => f (mark i z.1,z.2.1,x)) z.2.2

def relay (u v : V m) (p : Op K X) := g v * g u * spectator p

theorem connect (u v w : V m) (p q : Op K X) :
    relay v w q * relay u v p = relay u w (q*p) := by
  have mult : spectator (q*p) = spectator q * spectator p := rfl
  simp only [relay,mult,←mul_assoc]
  rw [mul_assoc _ (spectator q),commutes,←mul_assoc,mul_assoc (g w),sq,mul_one,
    mul_assoc _ (spectator q),commutes,←mul_assoc]

def signed (i : Nat) (e : Edge K m) (w g : Nat) (a : K) :=
  relay (i,e.src) (i,e.dst) (e.job.box g (e.base i) w a)

#print axioms connect
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K X : Type} [CommRing K] {m : Nat}

namespace Role
variable {n : Nat} (a b c : K) (base : Nat → Nat) (i j : Fin m) (ne : i≠j)
    (u : Fin n) (w g h : Nat) (s r : Fin 16)

theorem signedHub (t : Nat) :
    signed h (edge b c base i j ne u (.back r)) w g a *
      signed h (edge b c base i j ne u .middle) w g a *
      signed h (edge b c base i j ne u (.forward s)) w g a =
    relay (h,pin n i s) (h,pin n j r) (hit w g (base h) t a c r s) := by
  change relay (h,hub m u true) (h,pin n j r) ((right K r).box g (base h) w a) *
    relay (h,hub m u false) (h,hub m u true) ((core K).box g (base h) w a) *
    relay (h,pin n i s) (h,hub m u false) ((left c s).box g (base h) w a) = _
  rw [connect,connect]
  rfl

theorem signedFree (t : Nat) :
    signed h (edge b c base i j ne u (.free s r)) w g a =
    relay (h,pin n i s) (h,pin n j r) (mainArm w g (base h) t a b c r s) := by
  rfl
#print axioms signedHub
end Role
end EntryClock.Contact

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K X : Type} [CommRing K] {m : Nat}

theorem front (p : Op K X) (s : Mode) (i : V m) :
    spectator p * a s i = a s i * spectator p := by
  cases s with
  | decoder => rfl
  | forward =>
    apply Op.point;intro f z
    exact twirl p (z.2.1 i.1) (fun x => f (z.1,z.2.1,x)) z.2.2

theorem finish (p : Op K X) (s : Mode) (i j : V m) (h : j.1 = i.1) :
    b s j * g j * relay i j p * (g i * a s i) = b s j * spectator p := by
  rw [relay,←mul_assoc,←mul_assoc,←mul_assoc,mul_assoc (b s j) (g j) (g j),sq,mul_one,
    mul_assoc _ (spectator p),commutes,←mul_assoc,mul_assoc (b s j),
    sq,mul_one,mul_assoc,front,←mul_assoc,Graph.Signed.right s _ _ h]

variable {w : Nat}
def travel (v : Nat → V m) : Nat → List (Piece K w) → Graph.Signed.A K (AllKeys w × Nat)
  | _,[] => 1
  | t,y::ys => travel v (t+1) ys * relay (v t) (v (t+1)) (bankAt t y.fused)

theorem travel_eq (v : Nat → V m) (t : Nat) (ys : List (Piece K w)) :
    travel v t ys = relay (v t) (v (t+ys.length)) (Piece.run Piece.fused t ys) := by
  induction ys generalizing t with
  | nil =>
    rw [travel,List.length_nil,Nat.add_zero,relay,Piece.run,sq,one_mul]
    rfl
  | cons y ys ih =>
    rw [travel,ih,connect,Piece.run,List.length_cons,show t+1+ys.length=t+(ys.length+1) by omega]

def bracketed (s : Mode) (v : Nat → V m) (ys : List (Piece K w)) :=
  b s (v ys.length) * g (v ys.length) * travel v 0 ys * (g (v 0) * a s (v 0))

theorem readout (s : Mode) (v : Nat → V m) (ys : List (Piece K w))
    (h : ∀ i, (v i).1 = (v 0).1) :
    bracketed s v ys = b s (v ys.length) * spectator
      (Piece.run Piece.r 0 ys * Piece.run Piece.m 0 ys * Piece.run Piece.f 0 ys) := by
  rw [bracketed,travel_eq,Nat.zero_add,finish _ s _ _ (h _),Piece.combine]
#print axioms readout
end EntryClock.Contact

namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable (lines : Nat → Line K w g a) {p : PhaseClock.Plan} {q i : Nat}
    {ys : Record.Tape p.b} {ms : List Mask}
open Graph.Signed

theorem cLen (t : Nat) (ys : Record.Tape b) (m : Mask) : (circuit L t ys m).length = ys.length := by
  induction ys generalizing t m with
  | nil => rfl
  | cons y ys ih => exact congrArg Nat.succ (ih (t+1) m.tail)

theorem signedOne {M : Nat} (s : Mode) (v : Nat → V M) (home : ∀ j, (v j).1 = (v 0).1)
    (h : History p q i ys) (m : ms ∈ admitted p ys) :
    let cost := Threshold.lambda (All K w) (29*p.b) p.threshold ms
    Contact.spectator cost * Contact.bracketed s v (circuit (lines i) 0 ys ms.flatten) =
      Contact.spectator cost * (Graph.Signed.b s (v ys.length) *
        Contact.spectator (sum (routes p.b q p.D
          (physical p.b p.B i (select ys ms.flatten) [])) (transfer lines i ys ms.flatten))) := by
  intro cost
  rw [Contact.readout _ _ _ home,cLen,(h.route m).2.2.2]
  split
  · next e =>
    have z := noReturn (lines i) 0 ys ms.flatten (Line.noPick e)
    rw [Threshold.single,z.1,z.2,one_mul,one_mul];rfl
  · rw [Threshold.single];rfl
#print axioms signedOne
end EntryClock.Ghost

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K X : Type} [CommRing K] {m : Nat}

theorem rear (p : Op K X) (s : Mode) (i : V m) :
    spectator p * b s i = b s i * spectator p := by
  cases s with
  | decoder =>
    apply Op.point;intro f z
    exact twirl p (Bits.beforeBit (z.1 i.1) m) (fun x => f (z.1,z.2.1,x)) z.2.2
  | forward =>
    apply Op.point;intro f z
    simp only [Op.mul_apply,spectator,b]
    split
    · rfl
    · exact p.app_zero _

theorem spectatorSum {Y : Type} (f : Y → Op K X) (xs : List Y) :
    Threshold.sum xs (fun y => spectator (f y)) = spectator (Threshold.sum xs f) := by
  induction xs with
  | nil => apply Op.point;intros;rfl
  | cons y ys ih => rw [Threshold.sum,Threshold.sum,ih];rfl
end EntryClock.Contact
namespace EntryClock.Ghost
open Patch.Clock Patch.Clock.Record KeySpace KeySpace.Contact Graph Lean.Grind Lean.Grind.Semiring
open Threshold (sum Mask)
variable {K : Type} [CommRing K] {a : K} {g w b : Nat} (L : Line K w g a)

variable (lines : Nat → Line K w g a) {p : PhaseClock.Plan} {q i : Nat}
    {ys : Record.Tape p.b} {ms : List Mask}
open Graph.Signed
def recSum {M : Nat} (s : Mode) (v : Nat → V M) (p : PhaseClock.Plan)
    (ys : Record.Tape p.b) :=
  sum (admitted p ys) (fun ms =>
    Contact.spectator (Threshold.lambda (All K w) (29*p.b) p.threshold ms) *
      Contact.bracketed s v (circuit L 0 ys ms.flatten))

theorem signedAll {M : Nat} (s : Mode) (v : Nat → V M) (home : ∀ j, (v j).1 = (v 0).1)
    (h : History p q i ys) :
    recSum (lines i) s v p ys =
    Graph.Signed.b s (v ys.length) * Contact.spectator (sum (admitted p ys) (readRank lines p q i ys)) := by
  rw [recSum,←Contact.spectatorSum,←Threshold.left]
  apply sameSum
  intro ms m
  rw [signedOne lines s v home h m,←mul_assoc,Contact.rear,mul_assoc]
  rfl
#print axioms signedAll
end EntryClock.Ghost

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

open Graph.Paths
attribute [local instance] dec

def vertexAt : v.Journey → Nat → v.Vertex
  | .start z,_ => z.1
  | .step y e,t => if t ≤ (v.word y).length then vertexAt y t else e.dst

theorem terminal (p : v.Journey) (t : Nat) (bound : (v.word p).length ≤ t) :
    v.vertexAt p t = tip p := by
  cases p with
  | start => rfl
  | step y e =>
    rw [word,List.length_append,List.length_singleton] at bound
    rw [vertexAt,ite_eq_right (by omega)]
    rfl

def markerAt (i : Nat) (p : v.Journey) (t : Nat) : Graph.Signed.V (v.markers q a) :=
  (i,register ((v.clock q a).names (v.z q)) (min t (256*q.D)) (v.vertexAt p t))

theorem signedProjection {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (s : Graph.Signed.Mode) (x : All K w) :
    let ys := v.record q (fun _ => true) dst p
    let L := v.traceLine dst src fit u (v.word p)
    let out := (i,register ((v.clock q a).names (v.z q)) (256*q.D) (tip p))
    Ghost.recSum (L i) s (v.markerAt q a i p) q ys * Contact.spectator x =
      Graph.Signed.b s out * Contact.spectator (v.actionAt q dst src fit u i p x) := by
  intro ys L out
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have full : (v.word p).length ≤ ys.length := by
    simp only [ys,record,len,longWord,List.length_append]
    omega
  have e : v.markerAt q a i p ys.length = out := by
    have eq := (v.tracked q a _ p h).1
    rw [markerAt,v.terminal _ _ full,Nat.min_eq_right (by omega)];rfl
  rw [Ghost.signedAll L s _ (fun _ => rfl) hist,e,mul_assoc,
    v.rankEq q a dst src fit u hi size space p h x]
  rfl
#print axioms signedProjection
end EntryClock.Instance

namespace EntryClock
abbrev Capped (n k : Nat) := n ≤ 2^k
namespace Capped
variable {m n x y : Nat}
theorem widen (h : Capped m x) (e : x≤y) : Capped m y :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) e)
theorem mul (a : Capped m x) (b : Capped n y) : Capped (m*n) (x+y) := by
  unfold Capped;rw [Nat.pow_add];exact Nat.mul_le_mul a b
theorem add (a : Capped m x) (b : Capped n y) : Capped (m+n) (max x y+1) := by
  have g := widen a (Nat.le_max_left x y)
  have k := widen b (Nat.le_max_right x y)
  unfold Capped at *
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_le_add g k
theorem bigger (a : Capped m x) (b : Capped n y) : Capped (max m n) (max x y) :=
  Nat.max_le.mpr ⟨widen a (Nat.le_max_left ..),widen b (Nat.le_max_right ..)⟩
theorem one : Capped 1 0 := by decide
theorem three : Capped 3 2 := by decide
theorem clock (d : Capped m (4*n+1)) : Capped (256*m) (4*n+9) :=
  widen (mul (show Capped 256 8 by decide) d) (by omega)
theorem self (n : Nat) : Capped (2^n) n := Nat.le_refl _
end Capped

namespace Instance
open PhaseClock Lean.Grind Graph.Paths
attribute [local instance] dec
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
  (low : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))

include low space d in
theorem maxLinks (t : Nat) (ht : t≤256*q.D) :
    Capped ((v.clock q a).edges (v.z q) t).length (100*q.b) := by
  have u : Capped v.home.uppers (2*v.b) := Capped.self _
  have g : Capped v.home.guards (56*v.m) := Capped.self _
  have x : Capped ((2^v.b)^4) (4*v.b) := by
    rw [← Nat.pow_mul,Nat.mul_comm];exact Capped.self _
  have f := v.home.finite q v.L (v.ρ q) (fun k => decide (a≤k)) _ t
    (v.cells.count v.ops v.valid v.defect v.large v.b v.small low)
  have e := Capped.one
  have r := (u.add e).mul ((g.add e).mul (d.add e))
  have v1 := (u.add (u.mul (g.mul x))).mul ((show Capped 18 5 by decide).mul d)
  have cap := (r.mul (v1.add e)).add e
  have z : Capped t (4*q.b+9) := Nat.le_trans ht (Capped.clock d)
  have b := (((show Capped 2 1 by decide).mul z).add e).mul Capped.three
  have bound := (cap.mul b).mul (Capped.three.bigger ((u.add (g.mul x)).add e))
  have large := v.large
  exact Nat.le_trans f (bound.widen (by omega))
#print axioms maxLinks
end Instance
end EntryClock

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Paths
attribute [local instance] dec
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
  (low : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))

include low space d in
theorem cursor : Capped (v.markers q a) (128*q.b) := by
  have layerCap (t : Nat) (ht : t ∈ List.range (256*q.D+1)) :
      (List.map (fun u => (t,u)) (layer [(v.z q,1)] ((v.clock q a).edges (v.z q)) t)).length ≤
      2^(100*q.b) := by
    rw [List.length_map]
    cases t with
    | zero => exact Nat.pow_pos (by decide)
    | succ t =>
      rw [layer,List.length_map]
      have h := List.mem_range.mp ht
      exact v.maxLinks q a low space d _ (by omega)
  have c := smallFlat _ _ _ layerCap
  rw [List.length_range] at c
  have cap := (((Capped.clock d).add Capped.one).mul (Capped.self (100*q.b))).add
    (show Capped 2 1 by decide)
  have pos := q.pos
  exact Nat.le_trans (Nat.add_le_add_right c 2) (cap.widen (by omega))

theorem planBound (m b : Nat) (l : 10≤m) (h : 0<b) (cost : Nat → Bool)
    (hm : q ∈ Forest.plans m b cost l h) (wide : 2*b+64*m≤4*b) :
    q.b=b ∧ Capped q.D (4*q.b+1) := by
  obtain ⟨e,f⟩ := Wiring.allWindows _ _ _ _ _ _ _ _ hm
  refine ⟨e,?_⟩
  rw [e]
  exact Nat.le_trans f (Nat.le_trans (Forest.peak ..)
    (((show Capped 2 1 by decide).mul ((Capped.self _).mul (Capped.self _))).widen (by omega)))
#print axioms cursor
#print axioms planBound
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

abbrev C := 2^(128*q.b)
abbrev Y := offset q.b
abbrev R := offset q.b + 2^(244*q.b)
abbrev spanSize := R q * Y q * (q.B+1) * C q
abbrev P := 2^(1024*q.b)
abbrev Tag := Fin (C q) × Fin (q.B+1) × Fin (Y q) × Fin (R q)

theorem room (d : Capped q.D (4*q.b+1)) : spanSize q ≤ P q := by
  have u : Capped (q.B+1) (4*q.b+11) := by
    have e : q.B ≤ 256*q.D+1 := by unfold Plan.B;have := Nat.div_le_self (256*q.D-1) (64*q.b);omega
    exact Nat.le_trans (Nat.succ_le_succ e) (((Capped.clock d).add Capped.one).add Capped.one
      |>.widen (by omega))
  have r : Capped (R q) (257*q.b) :=
    ((Capped.self (256*q.b)).add (Capped.self (244*q.b))).widen (by have := q.pos;omega)
  have e := ((r.mul (Capped.self (256*q.b))).mul u).mul (Capped.self (128*q.b))
  exact e.widen (by have := q.pos;omega)

def duo {m n : Nat} (x : Fin m) (y : Fin n) : Fin (m*n) := ⟨x.val*n+y.val,Port.below x.isLt y.isLt⟩
theorem decode {m n : Nat} {x a : Fin m} {y b : Fin n} (h : duo x y = duo a b) : x=a ∧ y=b := by
  have e := congrArg Fin.val h
  have u := congrArg (· / n) e
  have v := congrArg (· % n) e
  simp only [duo,Port.div_at _ y.isLt,Port.div_at _ b.isLt,Port.mod_at _ y.isLt,Port.mod_at _ b.isLt] at u v
  exact ⟨Fin.ext u,Fin.ext v⟩

variable {q}
def label (z : Tag q) : Fin (spanSize q) :=
  duo (duo (duo z.2.2.2 z.2.2.1) z.2.1) z.1

theorem inject {x y : Tag q} (h : label x = label y) : x=y := by
  obtain ⟨e,f⟩ := decode h
  obtain ⟨j,k⟩ := decode e
  obtain ⟨s,t⟩ := decode j
  exact Prod.ext f (Prod.ext k (Prod.ext t s))

def mark {N : Nat} (d : Capped q.D (4*q.b+1)) (t : Fin N) (x : Tag q) : Fin (N*P q) :=
  duo t ⟨(label x).val,Nat.lt_of_lt_of_le (label x).isLt (room q d)⟩

theorem recover {N : Nat} {d : Capped q.D (4*q.b+1)} {t u : Fin N} {x y : Tag q}
    (h : mark d t x = mark d u y) : t=u ∧ x=y := by
  have g := decode h
  have a := congrArg Fin.val g.2
  exact ⟨g.1,inject (Fin.ext a)⟩

theorem ordered {N : Nat} (d : Capped q.D (4*q.b+1)) {t u : Fin N} (h : t.val < u.val)
    (x y : Tag q) : (mark d t x).val < (mark d u y).val := by
  have j := Nat.mul_le_mul_right (P q) h
  rw [Nat.succ_mul] at j
  have a := Nat.lt_of_lt_of_le (label x).isLt (room q d)
  simp only [mark,duo]
  omega
#print axioms ordered
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

def inputs (src : Nat → Fin 16) (j : Nat) : Record.Tape q.b :=
  (List.range (64*q.b)).map fun t => (none,src (64*q.b*j + t))

def ordinary (src : Nat → Fin 16) (j : Nat) : Fin (Y q) := by
  let ys := inputs q src j
  have eq : ys.length = 64*q.b := by simp [ys,inputs]
  have h := (Record.recover (valid_shorts ys)).2
  rw [fours,eq,show 4*(64*q.b)=256*q.b by omega] at h
  exact ⟨_,h⟩

theorem lookup (src : Nat → Fin 16) (j : Nat) :
    Patch.unpack (List.replicate (64*q.b) 4) (ordinary q src j).val =
      (List.range (64*q.b)).map fun t => (src (64*q.b*j+t)).val := by
  have h := (Record.recover (valid_shorts (inputs q src j))).1
  simpa only [ordinary,inputs,List.length_map,List.length_range,shorts,List.map_map,Function.comp_def] using h

structure Deck (q : Plan) where
  data : List Nat
  size : data.length = q.B
  room : ∀ r ∈ data, r < R q

variable {q}
namespace Deck
variable (z : Deck q)
def tally (j : Nat) : Fin (q.B+1) :=
  ⟨Patch.flags ((z.data.take j).map (fragment q.b)),by
    have h := Patch.flags_le_length ((z.data.take j).map (fragment q.b))
    rw [List.length_map,List.length_take,z.size] at h;omega⟩

def chosen (j : Fin q.B) : Fin (R q) :=
  let h : j.val < z.data.length := z.size.symm ▸ j.isLt
  ⟨z.data[j.val],z.room _ (List.getElem_mem h)⟩

theorem recount (j : Fin q.B) :
    (z.tally (j.val+1)).val = (z.tally j.val).val +
      (fragment q.b (z.chosen j).val).isSome.toNat := by
  have h : j.val < z.data.length := z.size.symm ▸ j.isLt
  have a (xs : Patch.Blocks) (e : Option Nat) : Patch.flags (xs ++ [e]) = Patch.flags xs + e.isSome.toNat := by
    induction xs with
    | nil => cases e <;>rfl
    | cons x xs ih => cases x <;> simp [Patch.flags,ih] <;> omega
  simp only [tally,List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some,List.map_append,List.map_singleton,a]
  rfl

end Deck
#print axioms Deck.recount
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

theorem rankLength (i : Nat) (ys : Record.Tape q.b) :
    (physical q.b q.B i ys []).length = q.B := by
  have sendLength (xs : List Keep) (k : Nat) : (send q.b i k xs).length = xs.length := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [send,ih]
  have cut (n : Nat) (xs : Record.Tape q.b) : (blocks n xs).length=n := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => rw [blocks,List.length_cons,ih]
  rw [physical,sendLength,List.length_map,cut]

variable {q} {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
def issued (h : History q H i ys) (m : ms ∈ admitted q ys) : Deck q :=
  ⟨physical q.b q.B i (select ys ms.flatten) [],rankLength ..,(h.route m).2.1⟩

theorem prefixCount (h : History q H i ys) (m : ms ∈ admitted q ys) :
    ((issued h m).tally q.B).val = Threshold.flags ms := by
  have len := (issued h m).size
  simp only [Deck.tally,List.take_of_length_le (Nat.le_of_eq len)]
  exact (h.route m).2.2.1

theorem decoded (h : History q H i ys) (m : ms ∈ admitted q ys) :
    ((issued h m).data.map (kept q.b)).flatMap (expose q.b) = (select ys ms.flatten).map view := by
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨mem,e⟩ := List.mem_filter.mp m
  obtain ⟨c,ok,_⟩ := selected_blocks h.full ((Threshold.tuples_exact ..).mp mem) (legalEnough e)
  have d := select_walk c a
  have size : (select ys ms.flatten).length + ([] : List (Fin 16)).length = 64*q.b*q.B :=
    (selection c).1.trans h.full
  have g := Record.full i d size (by simpa [padded] using ok)
  simpa only [issued,List.map_nil,List.append_nil] using g.2.2.1
#print axioms decoded
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

abbrev pitch := 64*q.b
abbrev ticks := 256*q.D
abbrev count := ticks q + q.B
abbrev pool := (count q + 1)*P q

theorem blockStarts (j : Fin q.B) : j.val*pitch q < ticks q := by
  have h : j.val ≤ (ticks q-1)/pitch q := Nat.le_of_lt_succ j.isLt
  have e := Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self ..)
  have pos : 0<ticks q := by unfold ticks;have := q.size;have := q.pos;omega
  omega

def patch (j : Fin q.B) : Fin (count q) :=
  ⟨j.val * pitch q + j.val,Nat.add_lt_add (blockStarts q j) j.isLt⟩

def tick (t : Fin (ticks q)) : Fin (count q) :=
  ⟨t.val + (t.val / pitch q) + 1,by
    have h : t.val / pitch q < q.B := q.blockFits t.isLt
    have u := t.isLt
    unfold count;omega⟩

theorem tick_order {s t : Fin (ticks q)} (h : s.val < t.val) :
    (tick q s).val < (tick q t).val := by
  have m := Nat.div_le_div_right (c:=pitch q) (Nat.le_of_lt h)
  simp only [tick];omega

theorem block_order (j : Fin q.B) (t : Fin (ticks q)) :
    (patch q j).val < (tick q t).val ↔ j.val * pitch q ≤ t.val := by
  have hp : 0<pitch q := by unfold pitch;have := q.pos;omega
  simp only [patch,tick]
  have h := Nat.le_div_iff_mul_le hp (x:=j.val) (y:=t.val)
  omega

theorem totalOrder : ∀ i : Fin (count q),
    (∃ j, patch q j=i) ∨ (∃ t, tick q t=i) := by
  intro i
  let j := i.val / (pitch q+1)
  let k := i.val % (pitch q+1)
  have lower := Nat.div_add_mod' i.val (pitch q+1)
  have lt : k < pitch q+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have bound : ticks q ≤ q.B*pitch q := by
    have pos := q.pos
    have len := q.size
    have z := (Nat.div_lt_iff_lt_mul (show 0<pitch q by unfold pitch;omega)).mp
      (show (ticks q-1)/pitch q<q.B from Nat.lt_succ_self _)
    omega
  have e : j*(pitch q+1)+k=i.val := lower
  have hj : j<q.B := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    (Nat.lt_of_lt_of_le i.isLt (by rw [Nat.mul_succ];exact Nat.add_le_add_right bound _))
  rw [Nat.mul_succ] at e
  cases h : k with
  | zero => exact .inl ⟨⟨j,hj⟩,Fin.ext (by simp only [patch];omega)⟩
  | succ u =>
    have top : j*pitch q+u < ticks q := by
      by_cases last : j+1=q.B
      · have a : i.val < ticks q + q.B := i.isLt
        omega
      · have a := blockStarts q ⟨j+1,by omega⟩
        dsimp only at a
        rw [Nat.succ_mul] at a
        omega
    refine .inr ⟨⟨_,top⟩,Fin.ext ?_⟩
    simp only [tick,Port.div_at _ (show u < pitch q by omega)]
    omega
#print axioms totalOrder
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

theorem distinct (j : Fin q.B) (t : Fin (ticks q)) : patch q j ≠ tick q t := by
  intro eq
  have lt := Nat.mod_lt t.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
  have a : (patch q j).val = j.val*(pitch q+1)+0 := by simp [patch,Nat.mul_succ]
  have e : (tick q t).val = t.val/pitch q*(pitch q+1)+(t.val % pitch q + 1) := by
    have x := Nat.div_add_mod' t.val (pitch q)
    simp only [tick,Nat.mul_succ];omega
  have c := congrArg (fun h : Fin (count q) => h.val % (pitch q+1)) eq
  rw [a,e,Port.mod_at _ (Nat.succ_pos _),Port.mod_at _ (Nat.succ_lt_succ lt)] at c
  omega

def layer (n : Nat) : Fin (count q+1) := ⟨min n (count q),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

def index (d : Capped q.D (4*q.b+1)) (t : Nat) (x : Tag q) : Fin (pool q) :=
  mark d (layer q t) x

theorem strict (d : Capped q.D (4*q.b+1)) (t : Nat) (ht : t<count q)
    (x y : Tag q) : (index q d t x).val < (index q d (t+1) y).val :=
  ordered d (by simp only [layer];omega) x y

variable {q}
namespace Deck
variable (z : Deck q) (src : Nat → Fin 16)
def atBlock (u : Fin (C q)) (j : Fin q.B) : Tag q :=
  (u,z.tally (j.val+1),ordinary q src j.val,z.chosen j)

def init (q : Plan) (u : Fin (C q)) : Tag q :=
  (u,⟨0,Nat.succ_pos _⟩,⟨0,Nat.pow_pos (by decide)⟩,⟨0,Nat.add_pos_left (Nat.pow_pos (by decide)) _⟩)

def atTime (u : Fin (C q)) (t : Fin (ticks q)) : Tag q :=
  z.atBlock src u ⟨t.val/pitch q,q.blockFits t.isLt⟩

theorem keyStep (u v : Fin (C q)) (t : Fin (ticks q)) :
    (z.atTime src u t).2 = (z.atTime src v t).2 := rfl

theorem atFirst (j : Fin q.B) (u : Fin (C q)) :
    z.atTime src u ⟨_,blockStarts q j⟩ = z.atBlock src u j := by
  have e : (⟨_,q.blockFits (blockStarts q j)⟩ : Fin q.B)=j :=
    Fin.ext (Nat.mul_div_cancel _ (by unfold pitch;have := q.pos;omega))
  unfold atTime
  congr
end Deck
#print axioms strict
end EntryClock.Shared

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph.Paths
attribute [local instance] dec
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
  (low : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))

open Shared
variable (cut : v.markers q a ≤ C q)

def shortId (t : Nat) (x : v.Vertex) : Fin (C q) :=
  let j := register ((v.clock q a).names (v.z q)) t x
  ⟨j.val,Nat.lt_of_lt_of_le j.isLt cut⟩

theorem shortUnique {t u : Nat} {x y : v.Vertex}
    (hx : (t,x) ∈ (v.clock q a).names (v.z q)) (hy : (u,y) ∈ (v.clock q a).names (v.z q))
    (eq : v.shortId q a cut t x = v.shortId q a cut u y) : (t,x)=(u,y) := by
  have e := congrArg Fin.val eq
  exact unique hx hy (Fin.ext e)

variable (deck : Shared.Deck q) (src : Nat → Fin 16)

def chip (t : Fin (ticks q)) (e : v.Incidence) :=
  (index q d (Shared.tick q t) (deck.atTime src (v.shortId q a cut t e.src) t),
   index q d ((Shared.tick q t).val+1) (deck.atTime src (v.shortId q a cut (t.val+1) e.dst) t))

theorem chipBelow (t : Fin (ticks q)) (e : v.Incidence) :
    (v.chip q a d cut deck src t e).1.val < (v.chip q a d cut deck src t e).2.val :=
  strict q d _ (Shared.tick q t).isLt _ _

theorem endpoints (t : Fin (ticks q)) (x y : v.Incidence)
    (hx : x ∈ v.linksAt q a t) (hy : y ∈ v.linksAt q a t)
    (eq : v.chip q a d cut deck src t x = v.chip q a d cut deck src t y) :
    x.src=y.src ∧ x.dst=y.dst := by
  have j := (v.tags q a).numbered q v.L (v.ρ q) (v.z q) t t.isLt x (v.rawMem q a hx)
  have k := (v.tags q a).numbered q v.L (v.ρ q) (v.z q) t t.isLt y (v.rawMem q a hy)
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  exact ⟨(Prod.mk.inj (v.shortUnique q a cut j.1 k.1
      (congrArg Prod.fst (Shared.recover l).2))).2,
    (Prod.mk.inj (v.shortUnique q a cut j.2 k.2
      (congrArg Prod.fst (Shared.recover r).2))).2⟩
#print axioms endpoints
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
abbrev Ranks (q : Plan) := Fin q.B → Fin (R q)
abbrev Bank (q : Plan) (w : Nat) := Ranks q × AllKeys w × Nat
abbrev Endo (K : Type) [CommRing K] (q : Plan) (w : Nat) := Op K (Bank q w)

def update (r : Ranks q) (j : Fin q.B) (a : Fin (R q)) : Ranks q :=
  fun k => if k=j then a else r k

def unit (j : Fin q.B) (x y : Fin (R q)) : Endo K q w where
  app f z := if z.1 j=y then f (update z.1 j x,z.2) else 0
  linear f g z := by split <;>simp [add_zero]

theorem units {i j : Fin q.B} (ne : i≠j) (a b c d : Fin (R q)) :
    (unit i a b : Endo K q w)*unit j c d = unit j c d * unit i a b := by
  apply Op.point
  intro f z
  have a1 : update (update z.1 i a) j c = update (update z.1 j c) i a := by
    funext k;unfold update;split <;> split <;>grind
  have a2 : update z.1 i a j=z.1 j := by simp [update,Ne.symm ne]
  have a3 : update z.1 j c i=z.1 i := by simp [update,ne]
  simp only [Op.mul_apply,unit,a1,a2,a3]
  split <;>split <;>rfl

def widen (x : All K w) : Endo K q w where
  app f z := x.app (fun a => f (z.1,a)) z.2
  linear f g z := x.linear (fun a => f (z.1,a)) (fun a => g (z.1,a)) z.2

theorem ignore (j : Fin q.B) (x y : Fin (R q)) (l : All K w) :
    unit j x y * widen l = widen l * unit j x y := by
  apply Op.point;intro f z
  simp only [Op.mul_apply,unit,widen]
  split
  · rfl
  · exact (l.app_zero _).symm

inductive Legal (q : Plan) : Nat → Endo K q w → Prop where
  | rank (j : Fin q.B) (x y : Fin (R q)) : Legal q (patch q j).val (unit j x y)
  | key (t : Fin (ticks q)) (x : KeySpace.A K w) (h : Local x) :
      Legal q (tick q t).val (widen (bankAt t x))

theorem compatible {a b : Endo K q w} {i j : Nat} (h : Legal q i a) (k : Legal q j b)
    (ne : i≠j) : a*b=b*a := by
  cases h <;>cases k
  · apply units;intro eq;subst eq;contradiction
  · exact ignore ..
  · exact (ignore ..).symm
  · rename_i t x hx u y hy
    have e : t.val≠u.val := by intro eq;obtain rfl := Fin.ext eq;contradiction
    exact congrArg (widen (q:=q)) (bankSwap e hx hy)
#print axioms compatible
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

structure Arc (K : Type) [CommRing K] (q : Plan) (w t : Nat) where
  home : Nat
  src : Tag q
  dst : Tag q
  op : Endo K q w
  ok : Legal q t op

abbrev PinAt (q : Plan) := Nat × Tag q

def depth (q : Plan) (v : V (pool q)) := v.2.val/P q

def pin (k : Nat) (p : PinAt q) : U K (Bank q w) (pool q) :=
  ((p.1,index q d k p.2),1)

def arc (k : Nat) (e : Arc K q w k) : E K (Bank q w) (pool q) :=
  ⟨(e.home,index q d k e.src),(e.home,index q d (k+1) e.dst),Contact.spectator e.op⟩

theorem depth_eq (k : Nat) (hk : k ≤ count q) (i : Nat) (x : Tag q) :
    depth q (i,index q d k x) = k := by
  have l := Nat.lt_of_lt_of_le (label x).isLt (room q d)
  change ((layer q k).val*P q+(label x).val)/P q=k
  rw [Port.div_at _ l]
  exact Nat.min_eq_left hk

variable (s : Mode) (xs ys : List (PinAt q)) (es : (k : Nat) → List (Arc K q w k))

theorem lawful (p : Endo K q w) : Bare (pool q) s (Contact.spectator p) :=
  ⟨Contact.commutes p,Contact.front p s,Contact.rear p s⟩

theorem orderedAll :
    Ordered (depth q) s (xs.map (pin d 0)) (fun k => (es k).map (arc d k))
      (ys.map (pin d (count q))) (count q) := by
  have bare : Bare (pool q) s (1 : Graph.Signed.A K (Bank q w)) :=
    lawful (q:=q) s (1 : Endo K q w)
  constructor
  · intro u hu
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨depth_eq d 0 (Nat.zero_le _) _ _,bare⟩
  · intro k hk e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    refine ⟨depth_eq d _ (Nat.le_of_lt hk) _ _,depth_eq d _ hk _ _,rfl,lawful s _,?_,?_⟩
    · intro u hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
      simp only [pin,one_mul,mul_one]
    · intro i hi f hf
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hf
      exact congrArg Contact.spectator (compatible y.ok x.ok (Nat.ne_of_lt hi))
  · intro u hu
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨depth_eq d _ (Nat.le_refl _) _ _,bare,by intros;simp [pin,one_mul,mul_one],
      by intros;simp [pin,one_mul,mul_one]⟩
#print axioms orderedAll
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths

def external (i : Nat) (src dst : Tag q) (j : Fin q.B) (x y : Fin (R q)) :
    Arc K q w (patch q j).val :=
  ⟨i,src,dst,unit j x y,.rank j x y⟩

def phase (s : Mode) (i : Nat) (src dst : Tag q) (t : Fin (ticks q))
    (x : Piece K w) : Arc K q w (tick q t).val :=
  match s with
  | .forward => ⟨i,src,dst,widen (bankAt t x.f),.key t x.f x.lf⟩
  | .decoder => ⟨i,src,dst,widen (bankAt t x.r),.key t x.r x.lr⟩

variable (s : Mode) (xs ys : List (PinAt q)) (es : (k : Nat) → List (Arc K q w k))
def run (j : Nat) :=
  Slices.bracket (M g (a s) (xs.map (pin d 0))) (Xk g (fun k => (es k).map (arc d k))) (count q)
    (J g (b s) (ys.map (pin d (count q)))) (Slices.pulse j 1)
def accepted :=
  complete (xs.map (pin d 0)) (fun k => (es k).map (arc d k)) (count q) (ys.map (pin d (count q)))

theorem leading (j : Nat) (c : K) (h : c+c=1) :
    (∀ i, i<j → run d s xs ys es j (count q+i) = 0) ∧
    normalize (Op.scalar c) (count q+1) (run d s xs ys es j (count q+j)) =
      total (result (b s)) (accepted d xs ys es) :=
  (orderedAll d s xs ys es).retained c h j
#print axioms leading
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths
structure Strand (K : Type) [CommRing K] (q : Plan) (w : Nat) where
  home : Nat
  vertex : Nat → Tag q
  payload : Nat → Endo K q w
  ok : ∀ k, k < count q → Legal q k (payload k)

namespace Strand
variable (z : Strand K q w)
def pointAt (t : Nat) : PinAt q := (z.home,z.vertex t)

def links (t : Nat) : List (Arc K q w t) :=
  if h : t<count q then [⟨z.home,z.vertex t,z.vertex (t+1),z.payload t,z.ok t h⟩] else []

def node (t : Nat) : V (pool q) := (z.home,index q d t (z.vertex t))

def trace : Nat → Path (V (pool q)) (Graph.Signed.A K (Bank q w))
  | 0 => .start (z.node d 0,1)
  | t+1 => .step (trace t) ⟨z.node d t,z.node d (t+1),Contact.spectator (z.payload t)⟩

def weight : Nat → Endo K q w
  | 0 => 1
  | t+1 => z.payload t * weight t

theorem tipAt (t : Nat) : tip (z.trace d t) = z.node d t := by cases t <;>rfl
theorem valueAt (t : Nat) : value (z.trace d t) = Contact.spectator (z.weight t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [trace,value,ih];rfl

theorem only (t : Nat) (ht : t ≤ count q) :
    paths ([z.pointAt 0].map (pin d 0)) (fun k => (z.links k).map (arc d k)) t =
    [z.trace d t] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [paths,ih (by omega),joins]
    simp only [links,dite_eq_left (show t < count q from ht),List.map_singleton,List.flatMap_singleton,tipAt]
    exact ite_eq_left rfl

theorem endList :
    accepted d [z.pointAt 0] [z.pointAt (count q)] z.links =
      [(z.trace d (count q),(z.node d (count q),1))] := by
  rw [accepted,complete,z.only d _ (Nat.le_refl _),joins]
  simp only [List.map_singleton,List.flatMap_singleton,tipAt]
  exact ite_eq_left rfl

theorem leadingAt (s : Mode) (j : Nat) (c : K) (h : c+c=1) :
    normalize (Op.scalar c) (count q+1)
      (run d s [z.pointAt 0] [z.pointAt (count q)] z.links j (count q+j)) =
      b s (z.node d (count q)) * Contact.spectator (z.weight (count q)) := by
  rw [(leading d s _ _ _ j c h).2,z.endList]
  simp only [total,result,z.valueAt,one_mul,add_zero]
#print axioms leadingAt
end Strand
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

variable (q)
def runAt {X : Type} (j : Fin q.B → X) (t : Fin (ticks q) → X) (fallback : X) (n : Nat) : X :=
  let b := n / (pitch q + 1)
  if n % (pitch q + 1)=0 then
    if h : b < q.B then j ⟨b,h⟩ else fallback
  else
    if h : n-(b+1) < ticks q then t ⟨n-(b+1),h⟩ else fallback

variable {X : Type} (j : Fin q.B → X) (t : Fin (ticks q) → X) (fallback : X)
theorem onPatch (i : Fin q.B) : runAt q j t fallback (patch q i).val = j i := by
  have e : (patch q i).val = i.val * (pitch q+1)+0 := by simp [patch,Nat.mul_succ]
  simp only [runAt,e,Port.div_at _ (Nat.succ_pos _),Port.mod_at _ (Nat.succ_pos _),
    ite_true,dite_eq_left i.isLt]

theorem onTick (i : Fin (ticks q)) : runAt q j t fallback (tick q i).val = t i := by
  have lt := Nat.mod_lt i.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
  have e : (tick q i).val = i.val/pitch q*(pitch q+1)+(i.val % pitch q + 1) := by
    have x := Nat.div_add_mod' i.val (pitch q)
    simp only [tick,Nat.mul_succ];omega
  have r : (tick q i).val/(pitch q+1)=i.val/pitch q := by
    rw [e,Port.div_at _ (Nat.succ_lt_succ lt)]
  have s : (tick q i).val%(pitch q+1)≠0 := by
    rw [e,Port.mod_at _ (Nat.succ_lt_succ lt)];omega
  have a : (tick q i).val-(i.val/pitch q+1) = i.val := by simp only [tick];omega
  simp only [runAt,r,s,ite_false,a,dite_eq_left i.isLt]
#print axioms onTick
end EntryClock.Shared
end


section
namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

structure Book (K : Type) [CommRing K] (q : Plan) (w : Nat) where
  home : Nat
  cursor : Nat → Fin (C q)
  deck : Deck q
  source : Nat → Fin 16
  piece : Fin (ticks q) → Piece K w

namespace Book
variable (z : Book K q w) (s : Mode)

def vertex : Nat → Tag q
  | 0 => Deck.init q (z.cursor 0)
  | k+1 => runAt q
    (fun j => z.deck.atBlock z.source (z.cursor (j.val*pitch q)) j)
    (fun t => z.deck.atTime z.source (z.cursor (t.val+1)) t) (Deck.init q (z.cursor 0)) k

def digit (j : Fin q.B) : Fin (R q) :=
  ⟨(ordinary q z.source j.val).val,Nat.lt_of_lt_of_le (ordinary q z.source j.val).isLt
    (Nat.le_add_right ..)⟩

def transfer (j : Fin q.B) : Endo K q w :=
  match s with
  | .forward => unit j (z.digit j) (z.deck.chosen j)
  | .decoder => unit j (z.deck.chosen j) (z.digit j)

def port (t : Fin (ticks q)) : Endo K q w :=
  match s with
  | .forward => widen (bankAt t (z.piece t).f)
  | .decoder => widen (bankAt t (z.piece t).r)

def strand : Strand K q w where
  home := z.home
  vertex := z.vertex
  payload := runAt q (z.transfer s) (z.port s) 1
  ok k hk := by
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,g⟩|⟨t,g⟩
    · have c := congrArg Fin.val g
      change (patch q j).val=k at c
      rw [← c,onPatch]
      cases s <;> exact .rank _ _ _
    · have c := congrArg Fin.val g
      change (tick q t).val=k at c
      rw [← c,onTick]
      cases s
      · exact .key t _ (z.piece t).lf
      · exact .key t _ (z.piece t).lr

theorem openBlock (j : Fin q.B) :
    z.vertex ((patch q j).val+1) =
      z.deck.atBlock z.source (z.cursor (j.val*pitch q)) j := by rw [vertex,onPatch]
theorem closeTick (t : Fin (ticks q)) :
    z.vertex ((tick q t).val+1) =
      z.deck.atTime z.source (z.cursor (t.val+1)) t := by rw [vertex,onTick]
#print axioms strand
end Book
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

namespace Book
variable (z : Book K q w) (s : Mode)

theorem beforeTick (t : Fin (ticks q)) :
    z.vertex (tick q t).val = z.deck.atTime z.source (z.cursor t) t := by
  let j : Fin q.B := ⟨t.val/pitch q,q.blockFits t.isLt⟩
  have a : j.val * pitch q ≤ t.val := Nat.div_mul_le_self ..
  by_cases h : j.val * pitch q = t.val
  · have e : (tick q t).val = (patch q j).val+1 := by simp only [patch,tick,h,j]
    rw [e,openBlock,h]
    rfl
  · let p : Fin (ticks q) := ⟨t.val-1,by have := t.isLt;omega⟩
    have hp : p.val+1=t.val := by unfold p;dsimp only;omega
    have eq : p.val/pitch q = t.val/pitch q := by
      have ge : j.val ≤ p.val/pitch q := (Nat.le_div_iff_mul_le (show 0<pitch q by unfold pitch;have := q.pos;omega)).mpr (by omega)
      exact Nat.le_antisymm (Nat.div_le_div_right (by omega)) ge
    have e : (tick q t).val = (tick q p).val+1 := by simp only [tick,eq];omega
    rw [e,closeTick,hp]
    exact congrArg (z.deck.atBlock z.source (z.cursor t.val)) (Fin.ext eq)
#print axioms beforeTick
end Book
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

def seen : Nat → Nat
  | 0 => 0
  | k+1 => k/(pitch q+1)+1
def visits (k : Nat) := k-seen q k

theorem patchTime (j : Fin q.B) :
    seen q (patch q j) = j.val ∧ seen q ((patch q j).val+1)=j.val+1 ∧
    visits q (patch q j) = visits q ((patch q j).val+1) := by
  have e : (patch q j).val=j.val*(pitch q+1) := (Nat.mul_succ ..).symm
  have s : seen q (patch q j) = j.val := by
    rw [e]
    cases hn : j.val with
    | zero => rw [Nat.zero_mul];rfl
    | succ u =>
      rw [Nat.succ_mul,← Nat.add_assoc,seen,Port.div_at _ (Nat.lt_succ_self _)]
  have t : seen q ((patch q j).val+1) = j.val+1 := by
    rw [seen,e,Nat.mul_div_cancel _ (Nat.succ_pos _)]
  exact ⟨s,t,by unfold visits;omega⟩

theorem tickTime (t : Fin (ticks q)) :
    visits q (tick q t) = t.val ∧ visits q ((tick q t).val+1)=t.val+1 ∧
    seen q (tick q t) = seen q ((tick q t).val+1) := by
  have lt := Nat.mod_lt t.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
  have e : (tick q t).val = t.val/pitch q*(pitch q+1)+t.val % pitch q + 1 := by
    have x := Nat.div_add_mod' t.val (pitch q)
    simp only [tick,Nat.mul_succ];omega
  have s : seen q (tick q t) = t.val/pitch q+1 := by
    rw [e,seen,Port.div_at _ (by omega)]
  have r : seen q ((tick q t).val+1) = t.val/pitch q+1 := by
    rw [seen,e,Nat.add_assoc,Port.div_at _ (by omega)]
  rw [visits,visits,s,r]
  simp only [tick,Nat.add_assoc,Nat.add_sub_cancel_right]
  refine ⟨trivial,?_,trivial⟩
  generalize t.val / pitch q = n
  omega

theorem terminalTime : seen q (count q)=q.B ∧ visits q (count q)=ticks q := by
  have pos : 0<ticks q := by unfold ticks;have := q.pos;have := q.size;omega
  let t : Fin (ticks q) := ⟨ticks q - 1,by omega⟩
  have e : t.val / pitch q+1=q.B := rfl
  have b : t.val+1=ticks q := by simp only [t];omega
  have f : (tick q t).val+1=count q := by simp only [tick,count];omega
  have z := (tickTime q t).2.1
  rw [f,b] at z
  refine ⟨?_,z⟩
  unfold visits count at *
  omega
#print axioms terminalTime
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

def product {A : Type} [Ring A] {N : Nat} (f : Fin N → A) : Nat → A
  | 0 => 1
  | k+1 => if h : k<N then f ⟨k,h⟩ * product f k else product f k

theorem step {A : Type} [Ring A] {N : Nat} (f : Fin N → A) (k : Fin N) :
    product f (k.val+1) = f k * product f k.val := by
  rw [product,dite_eq_left k.isLt]

namespace Book
variable (z : Book K q w) (s : Mode)
theorem untouched (x : All K w) (k : Nat) :
    widen x * product (z.transfer s) k = product (z.transfer s) k * widen x := by
  induction k with
  | zero => rw [product,mul_one,one_mul]
  | succ k ih =>
    rw [product]
    split
    · apply Graph.Signed.prod _ ih
      cases s <;> exact (ignore ..).symm
    · exact ih

theorem alternate (k : Nat) (h : k ≤ count q) :
    (z.strand s).weight k = product (z.transfer s) (seen q k) * product (z.port s) (visits q k) := by
  induction k with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    rw [Strand.weight,ih (by omega)]
    change runAt q (z.transfer s) (z.port s) 1 k * _ = _
    rcases totalOrder q ⟨k,h⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      have a := patchTime q j
      rw [← x,onPatch,a.1,a.2.1,a.2.2,step,mul_assoc]
    · have x : (tick q t).val=k := congrArg Fin.val e
      have a := tickTime q t
      rw [← x,onTick,a.1,a.2.1,a.2.2,step,←mul_assoc]
      have u : z.port s t * product (z.transfer s) (seen q ((tick q t).val+1)) =
          product (z.transfer s) (seen q ((tick q t).val+1)) * z.port s t := by
        cases s <;> exact z.untouched _ _ _
      rw [u,mul_assoc]

theorem completed :
    (z.strand s).weight (count q) = product (z.transfer s) q.B * product (z.port s) (ticks q) := by
  rw [z.alternate s _ (Nat.le_refl _),(terminalTime q).1,(terminalTime q).2]
#print axioms completed
end Book
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

variable (x y : Ranks q)
def rows (j : Fin q.B) : Endo K q w := unit j (x j) (y j)
def stamped (n : Nat) (z : Ranks q) : Ranks q := fun i => if i.val<n then x i else z i

theorem selected (n : Nat) (h : n≤q.B) (f : Bank q w → K) (r : Ranks q) (p : AllKeys w × Nat) :
    (product (rows x y) n).app f (r,p) =
      if (∀ j : Fin q.B, j.val < n → r j = y j) then f (stamped x n r,p) else 0 := by
  induction n generalizing r with
  | zero =>
    have z : stamped x 0 r = r := by funext i; simp [stamped]
    simp [product,Op.one_apply,z]
  | succ n ih =>
    let u : Fin q.B := ⟨n,h⟩
    have prev : stamped x n (update r u (x u)) = stamped x (n+1) r := by
      funext i;unfold stamped update
      by_cases e : i=u
      · subst i;simp [u]
      · have ne : i.val≠n := fun k => e (Fin.ext k)
        simp only [e,ite_false];split <;>split <;>first | rfl | omega
    have test : (∀ j : Fin q.B, j.val<n+1 → r j=y j) ↔
        r u=y u ∧ ∀ j : Fin q.B, j.val<n → update r u (x u) j=y j := by
      constructor
      · intro a;refine ⟨a u (Nat.lt_succ_self _),?_⟩
        intro i hi
        have ne : i ≠ u := fun e => Nat.ne_of_lt hi (congrArg Fin.val e)
        rw [update,ite_eq_right ne];exact a i (by omega)
      · rintro ⟨a,b⟩ i hi
        by_cases e : i=u
        · subst i;exact a
        · have ne : i.val≠n := fun k => e (Fin.ext k)
          have f := b i (by omega)
          simpa [update,e] using f
    rw [product,dite_eq_left (show n<q.B from h),Op.mul_apply]
    change (if r u=y u then (product (rows x y) n).app f (update r u (x u),p) else 0) = _
    rw [ih (by omega),prev]
    grind

theorem matrix (f : Bank q w → K) (r : Ranks q) (p : AllKeys w × Nat) :
    (product (rows x y) q.B).app f (r,p) = if (∀ i, r i=y i) then f (x,p) else 0 := by
  have z : stamped x q.B r = x := by funext i;simp [stamped,i.isLt]
  rw [selected _ _ _ (Nat.le_refl _),z]
  split <;>split
  · rfl
  · next a b => exact False.elim (b (fun i => a i i.isLt))
  · next a b => exact False.elim (a (fun i _ => b i))
  · rfl
#print axioms matrix
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

namespace Book
variable (z : Book K q w) (s : Mode)

def choose (s : Mode) : Piece K w → KeySpace.A K w :=
  match s with
  | .forward => Piece.f
  | .decoder => Piece.r

theorem portAt (t : Fin (ticks q)) :
    z.port s t = widen (bankAt t (choose s (z.piece t))) := by cases s <;> rfl

theorem orderedKeys (t : Nat) (ys : List (Piece K w)) (size : t+ys.length=ticks q)
    (ok : ∀ i x, ys[i]?=some x → ∀ ht : t+i<ticks q, z.piece ⟨t+i,ht⟩ = x) :
    product (z.port s) (ticks q) =
      widen (Piece.run (choose s) t ys) * product (z.port s) t := by
  induction ys generalizing t with
  | nil =>
    have h : t=ticks q := size
    rw [h,Piece.run]
    exact (one_mul _).symm
  | cons y ys ih =>
    rw [List.length_cons] at size
    have ht : t < ticks q := by omega
    have m : ∀ i x, ys[i]?=some x → ∀ a : t+1+i<ticks q, z.piece ⟨t+1+i,a⟩ = x := by
      intro i x h a
      have eq := ok (i+1) x h (by omega)
      rw [← eq]
      exact congrArg z.piece (Fin.ext (by dsimp;omega))
    have e : z.piece ⟨t,ht⟩ = y := ok 0 y rfl ht
    rw [ih (t+1) (by omega) m,product,dite_eq_left ht,z.portAt,e,←mul_assoc,Piece.run]
    rfl

theorem serial (ys : List (Piece K w)) (size : ys.length=ticks q)
    (ok : ∀ t : Fin (ticks q), ys[t.val]? = some (z.piece t)) :
    product (z.port s) (ticks q) = widen (Piece.run (choose s) 0 ys) := by
  rw [z.orderedKeys s 0 ys (by omega) _,product,mul_one]
  intro i x h ht
  have hi : i<ticks q := by omega
  rw [ok ⟨i,hi⟩] at h
  rw [←Option.some.inj h]
  exact congrArg z.piece (Fin.ext (Nat.zero_add _))
#print axioms serial
end Book
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

theorem relayUnit (x y z : Ranks q) :
    product (rows y z) q.B * product (rows x y) q.B = (product (rows x z) q.B : Endo K q w) := by
  apply Op.point
  rintro f ⟨r,p⟩
  rw [Op.mul_apply,matrix,matrix,matrix,ite_eq_left (show ∀ j, y j=y j from fun _ => rfl)]

theorem both (x y z : Ranks q) (f m r : All K w) :
    product (rows y z) q.B * (widen r : Endo K q w) * widen m *
      (product (rows x y) q.B * widen f) =
    product (rows x z) q.B * widen (r*m*f) := by
  have shift (p : All K w) (n : Nat) :
      widen p * product (rows x y) n = product (rows x y) n * widen p := by
    induction n with
    | zero => rw [product,one_mul,mul_one]
    | succ n ih =>
      rw [product]
      split
      · exact Graph.Signed.prod (ignore ..).symm ih
      · exact ih
  rw [←mul_assoc,mul_assoc _ (widen m),shift,←mul_assoc,
    mul_assoc _ (widen r),shift,←mul_assoc,relayUnit,mul_assoc,mul_assoc]
  rfl

namespace Book
variable (z : Book K q w)
def bits := z.deck.chosen
def plain := z.digit
theorem together (z' : Book K q w) (fixed : z'.deck=z.deck) (ys : List (Piece K w))
    (len : ys.length=ticks q)
    (same : ∀ t : Fin (ticks q), ys[t.val]?=some (z.piece t))
    (other : ∀ t : Fin (ticks q), ys[t.val]?=some (z'.piece t)) :
    (z'.strand .decoder).weight (count q) * widen (Piece.run Piece.m 0 ys) *
      (z.strand .forward).weight (count q) =
    product (rows z.plain z'.plain) q.B * widen (Piece.run Piece.fused 0 ys) := by
  rw [z.completed,z'.completed,z.serial _ _ len same,z'.serial _ _ len other,← Piece.combine]
  have eq : z'.transfer .decoder = rows z.bits z'.plain (K:=K) (w:=w) := by
    funext j;rw [transfer,fixed];rfl
  rw [eq]
  exact both z.plain z.bits z'.plain _ _ _
#print axioms together
end Book
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths
namespace Book
variable (z : Book K q w) (s : Mode)

def lead (a : K) (j : Nat) :=
  let r := z.strand s
  normalize (Op.scalar a) (count q+1)
    (run d s [r.pointAt 0] [r.pointAt (count q)] r.links j (count q+j))

def finish := (z.strand .forward).node d (count q)

theorem normalized (a : K) (h : a+a=1) (j : Nat) :
    z.lead d s a j =
      b s (z.finish d) * Contact.spectator ((z.strand s).weight (count q)) :=
  (z.strand s).leadingAt d _ _ _ h

theorem parity (i j : V (pool q)) (e : i.1=j.1) :
    b .decoder i * b .decoder j = (1 : Graph.Signed.A K (Bank q w)) := by
  apply Op.point;intros;simp only [Op.mul_apply,b,e,Graph.Signed.twice,Op.one_apply]

theorem aside (i j : V (pool q)) (e : i.1=j.1) (x y z : Endo K q w) :
    b .decoder j * Contact.spectator z * (b .decoder i * Contact.spectator y) *
      (b .forward i * Contact.spectator x) =
    b .forward i * Contact.spectator (z*y*x) := by
  rw [←mul_assoc _ (b .decoder i),mul_assoc _ (Contact.spectator z),Contact.rear,←mul_assoc (b .decoder j),parity _ _ e.symm,one_mul]
  have eq : Contact.spectator (z*y) = Contact.spectator z * Contact.spectator y := rfl
  rw [←eq,←mul_assoc,Contact.rear,mul_assoc]
  rfl

theorem paired (z' : Book K q w) (fixed : z'.deck=z.deck) (home : z.home=z'.home)
    (ys : List (Piece K w)) (len : ys.length=ticks q)
    (same : ∀ t : Fin (ticks q), ys[t.val]?=some (z.piece t))
    (other : ∀ t : Fin (ticks q), ys[t.val]?=some (z'.piece t))
    (a : K) (h : a+a=1) (j k : Nat) :
    z'.lead d .decoder a k * (b .decoder (z.finish d) * Contact.spectator (widen (Piece.run Piece.m 0 ys))) *
      z.lead d .forward a j =
    b .forward (z.finish d) * Contact.spectator
      (product (rows z.plain z'.plain) q.B * widen (Piece.run Piece.fused 0 ys)) := by
  rw [z.normalized d _ a h,z'.normalized d _ a h,aside _ _ home,z.together z' fixed ys len same other]
#print axioms paired
end Book
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))

theorem stripAll (L : Line K w g v.half) (t : Nat) (es : List v.Call) (m : Threshold.Mask) (n : Nat)
    (idle : ∀ j, t+es.length ≤ j → L.quiet j (dst j)=1) :
    Piece.run Piece.fused t (Ghost.circuit L t
      (v.spool q (fun _ => true) dst t (es ++ List.replicate n .pass)) m) =
    Piece.run Piece.fused t (Ghost.circuit L t (v.spool q (fun _ => true) dst t es) m) := by
  induction es generalizing t m with
  | nil =>
    rw [List.nil_append,spool,Ghost.circuit,Piece.run]
    induction n generalizing t m with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,spool,Ghost.circuit,Piece.run,ih _ _ (fun j h => idle _ (by omega))]
      have one : (Ghost.merge L t ((none,dst t) : Record.Slot q.b) (m.headD false)).fused=1 := by
        simp only [Ghost.merge,Line.stage,Piece.direct,Piece.fused,one_mul,idle t (Nat.le_refl _)]
      erw [one,bankOne,mul_one]
  | cons e es ih =>
    rw [List.cons_append,spool,spool,Ghost.circuit,Ghost.circuit,Piece.run,Piece.run,
      ih _ _ (fun j h => idle _ (by rw [List.length_cons];omega))]

def parts (i : Nat) (p : v.Journey) (ms : List Threshold.Mask) :=
  Ghost.circuit (v.traceLine dst src fit u (v.word p) i) 0
    (v.spool q (fun _ => true) dst 0 (v.word p)) ms.flatten

theorem stripReal (i : Nat) (p : v.Journey) (ms : List Threshold.Mask) :
    let ys := v.record q (fun _ => true) dst p
    let L := v.traceLine dst src fit u (v.word p) i
    Piece.run Piece.fused 0 (v.parts q dst src fit u i p ms) = Ghost.sweep L 0 ys ms.flatten := by
  intro ys L
  simp only [Ghost.sweep,Piece.combine,ys,record,longWord]
  exact (v.stripAll q dst L 0 _ _ _ (fun j h => v.silent dst src fit u _ i _ (by omega))).symm
#print axioms stripReal
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

include h in
theorem partLength : (v.parts q dst src fit u i p ms).length = Shared.ticks q := by
  rw [parts,Ghost.cLen,len,(v.tracked q a _ _ h).1]

def packet (source : Nat → Fin 16) : Book K q w where
  home := i
  cursor t := v.shortId q a cut t (v.vertexAt p t)
  deck := issued (v.history q a _ dst hi size space p h) m
  source := source
  piece t := (v.parts q dst src fit u i p ms)[t.val]'(by
    rw [v.partLength q a dst src fit u p h ms]
    exact t.isLt)
#print axioms packet
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

def untouched (dst : Nat → Fin 16) (r n : Nat) : Record.Tape q.b :=
  (List.range' r n).map (fun t => (none,dst t))

theorem packPlain (dst : Nat → Fin 16) (j : Nat) :
    untouched q dst (pitch q*j) (pitch q) = inputs q dst j := by
  unfold untouched inputs
  apply List.ext_getElem
  · simp [pitch]
  intro i hi hj
  simp [List.getElem_range',pitch]

theorem simplePlain (dst : Nat → Fin 16) (j : Nat) :
    retain (inputs q dst j) = .inl (ordinary q dst j).val := by
  have none (xs : List Nat) :
      hits (b:=q.b) (xs.map fun x => (none,dst (pitch q*j+x))) = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  have e : hits (inputs q dst j) = 0 := none _
  rw [retain,ite_eq_left e]
  simp only [ordinary,inputs]

theorem quietWire (dst : Nat → Fin 16) (i j n c : Nat) :
    send q.b i c ((blocks n (untouched q dst (pitch q*j) (pitch q*n))).map retain) =
    (List.range' j n).map (fun k => (ordinary q dst k).val) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have cat : untouched q dst (pitch q*j) (pitch q*(n+1)) =
        inputs q dst j ++ untouched q dst (pitch q*(j+1)) (pitch q*n) := by
      rw [←packPlain,untouched,untouched,untouched,Nat.mul_succ,Nat.add_comm (pitch q*n),
        ← List.range'_append,List.map_append,Nat.mul_succ,Nat.one_mul]
    have len : (inputs q dst j).length=64*q.b := by simp [inputs]
    rw [cat,blocks,← len,List.take_left,List.drop_left,List.map_cons,simplePlain,
      send,ih,List.range'_succ,List.map_cons]
#print axioms quietWire
end EntryClock.Shared

namespace EntryClock.ShortChart
open Bits Lean.Grind Lean.Grind.Semiring
variable {X Y I J Z K : Type}

structure Prefix (X : Type) where
  put : X → Bits.Word → Bits.Word
  get : Bits.Word → X × Bits.Word
  read : ∀ x s, get (put x s) = (x,s)
  back : ∀ t, put (get t).1 (get t).2 = t

def zero : Prefix Unit where
  put _ s := s
  get s := ((),s)
  read _ _ := rfl
  back _ := rfl

def bit : Prefix Bool where
  put b s := fun n => match n with | 0 => b | i+1 => s i
  get t := (t 0,fun i => t (i+1))
  read _ _ := rfl
  back _ := by funext n;cases n <;> rfl

def pair (a : Prefix X) (b : Prefix Y) : Prefix (X × Y) where
  put x s := a.put x.1 (b.put x.2 s)
  get t := let u := a.get t; let v := b.get u.2; ((u.1,v.1),v.2)
  read x s := by simp only [a.read,b.read]
  back t := by simp only [a.back,b.back]

def union (a : Prefix X) (b : Prefix Y) : Prefix (Sum X Y) where
  put x s := match x with
    | .inl u => bit.put false (a.put u s)
    | .inr v => bit.put true (b.put v s)
  get t := let z := bit.get t
           if z.1 then (.inr (b.get z.2).1,(b.get z.2).2)
           else (.inl (a.get z.2).1,(a.get z.2).2)
  read x s := by cases x <;> simp [bit.read,a.read,b.read]
  back t := by
    have e := bit.back t
    cases h : bit.get t with
    | mk r u =>
      rw [h] at e
      cases r <;> simp only [ite_true,Bool.false_eq_true,ite_false,a.back,b.back] <;> exact e

def Digits (X : Type) : Nat → Type
  | 0 => Unit
  | n+1 => X × Digits X n

def repeated (a : Prefix X) : (n : Nat) → Prefix (Digits X n)
  | 0 => zero
  | n+1 => pair a (repeated a n)

def shorts (b B : Nat) := repeated (repeated bit (256*b)) B
def records (b B : Nat) := repeated (union (repeated bit (256*b)) (repeated bit (244*b))) B

structure Chart (I X : Type) where
  enc : Bits.Word → I → X
  dec : X → Bits.Word × I
  read : ∀ s i, dec (enc s i) = (s,i)
  back : ∀ x, enc (dec x).1 (dec x).2 = x

def chart (a : Prefix X) (b : Prefix I) (Y : Type) : Chart (Y × I) (Y × X × Bits.Word) where
  enc s i := (i.1,a.get (b.put i.2 s))
  dec x := let v := b.get (a.put x.2.1 x.2.2); (v.2,x.1,v.1)
  read s i := by simp only [a.back,b.read]
  back x := by simp only [b.back,a.read]

def Chart.lift (a : Chart I X) (b : Chart J X)
    (T : (I → K) → J → K) (x : X → K) (z : X) :=
  let t := b.dec z
  T (fun i => x (a.enc t.1 i)) t.2

theorem Chart.atSlot (a : Chart I X) (b : Chart J X)
    (T : (I → K) → J → K) (x : X → K) (s : Bits.Word) (j : J) :
    a.lift b T x (b.enc s j) = T (fun i => x (a.enc s i)) j := by
  simp only [lift,b.read]

theorem Chart.compose (a : Chart I X) (b : Chart J X) (c : Chart Z X)
    (T : (I → K) → J → K) (U : (J → K) → Z → K) (x : X → K) :
    b.lift c U (a.lift b T x) = a.lift c (fun y => U (T y)) x := by
  funext z
  rw [← c.back z,c.atSlot (a:=b),a.atSlot]
  simp only [atSlot]

theorem Chart.whole (a : Chart I X) (x : X → K) : a.lift a id x = x := by
  funext i
  simp only [lift,id,a.back]

variable [CommRing K]
def Chart.op (a : Chart I X) (b : Chart J X)
    (T : (I → K) → J → K) (linear : ∀ x y j, T (fun i => x i+y i) j = T x j + T y j) :
    Graph.Op K X where
  app := a.lift b T
  linear _ _ _ := linear _ _ _

theorem common (a : Prefix X) (b : Prefix I) (s : Bits.Word) (y : Y) (u : I)
    (c : Y → Nat) : c ((chart a b Y).enc s (y,u)).1 = c y := rfl

omit [CommRing K] in
theorem untouched (a : Prefix X) (b : Prefix I) (x : Y × X × Bits.Word → K)
    (T : (Y → K) → Y → K) :
    let r := chart a b Y
    r.lift r (fun z j => T (fun y => z (y,j.2)) j.1) x =
      fun i => T (fun y => x (y,i.2)) i.1 := by
  intro r
  funext i
  simp only [r,Chart.lift,chart,b.back,a.read]


def Chart.Reads (a : Chart I X) (b : Chart J X) (T : Graph.Op K X)
    (f : (I → K) → J → K) :=
  ∀ x s j, T.app x (b.enc s j) = f (fun i => x (a.enc s i)) j

theorem Chart.Reads.mul {a : Chart I X} {b : Chart J X} {c : Chart Z X}
    {T U : Graph.Op K X} {f : (I → K) → J → K} {g : (J → K) → Z → K}
    (u : b.Reads c U g) (t : a.Reads b T f) :
    a.Reads c (U*T) (fun x => g (f x)) := by
  intro x s j
  rw [Graph.Op.mul_apply,u (T.app x) s j]
  simp only [t x s]

theorem Chart.Reads.add {a : Chart I X} {b : Chart J X}
    {T U : Graph.Op K X} {f g : (I → K) → J → K}
    (u : a.Reads b U g) (t : a.Reads b T f) :
    a.Reads b (U+T) (fun x i => g x i+f x i) := by
  intro x s j
  rw [Graph.Op.add_apply,u x s j,t x s j]

theorem Chart.supplier (a : Chart I X) (b : Chart J X)
    (E A U V B R : Graph.Op K X) (e : (I → K) → J → K)
    (f g r : (J → K) → J → K) (u v : (J → K) → I → K)
    (he : a.Reads b E e) (hf : b.Reads b A f) (hg : b.Reads b B g)
    (hr : b.Reads b R r) (hu : b.Reads a U u) (hv : b.Reads a V v) :
    a.Reads a ((U+V*B*R)*(A*E))
      (fun x i => u (f (e x)) i + v (g (r (f (e x)))) i) :=
  (hu.add ((hv.mul hg).mul hr)).mul (hf.mul he)
#print axioms Chart.compose
#print axioms untouched
#print axioms Chart.supplier
end EntryClock.ShortChart

namespace Graph.Signed.Stationary
variable {X Y : Type}
def selected (n d : Nat) (test : Nat → Bool) :=
  (List.range (n*d)).filter (fun r => test (r%d))

theorem blocks (n d : Nat) (test : Nat → Bool) :
    selected (n+1) d test = selected n d test ++
      ((List.range d).filter test).map (n*d+·) := by
  rw [selected, Nat.succ_mul, List.range_add,List.filter_append,List.filter_map]
  congr 2
  exact List.filter_congr fun j h => congrArg test (Port.mod_at _ (List.mem_range.mp h))

theorem blockVolume (n d : Nat) (test : Nat → Bool) :
    (selected n d test).length = n*((List.range d).filter test).length := by
  induction n with
  | zero => simp [selected]
  | succ n ih => rw [blocks,List.length_append,List.length_map,ih,Nat.succ_mul]

theorem flat (n d : Nat) (test : Nat → Bool) (i j : Nat) (hi : i<n)
    (hj : j<((List.range d).filter test).length) :
    let xs := (List.range d).filter test
    (selected n d test)[i*xs.length+j]? = some (i*d+xs[j]) := by
  intro xs
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    by_cases e : i=n
    · subst i
      rw [List.getElem?_append_right (by rw [blockVolume];exact Nat.le_add_right ..),blockVolume]
      change (((List.range d).filter test).map (n*d+·))[n*xs.length+j-n*xs.length]? = _
      rw [Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hj]
      rfl
    · rw [List.getElem?_append_left (by rw [blockVolume];exact Port.below (by omega : i<n) hj)]
      exact ih (by omega)

theorem numbers (a : Codec X) (f : X → Bool) :
    (indices a f).map Fin.val = (List.range a.size).filter (fun i => f (a.read i)) := by
  have e : (List.finRange a.size).map Fin.val = List.range a.size := by
    apply List.ext_getElem <;> simp
  rw [← e,List.filter_map]
  rfl

variable (a : Codec X) (b : Codec Y) (f : Y → Bool)

theorem ordered :
    (indices (a.pair b) (fun x => f x.2)).map Fin.val =
      selected a.size b.size (fun i => f (b.read i)) := by
  rw [numbers]
  rfl

theorem retained_size :
    (indices (a.pair b) (fun x => f x.2)).length = a.size*(indices b f).length := by
  have t := congrArg List.length (ordered a b f)
  rw [List.length_map,blockVolume,← numbers,List.length_map] at t
  exact t
#print axioms flat
#print axioms retained_size

variable (hb : 0<(indices b f).length)
  (hp : 0<(indices (a.pair b) (fun z => f z.2)).length)

theorem retained_read (i j : Nat) (hi : i<a.size) (hj : j<(indices b f).length) :
    (retain (a.pair b) (fun z => f z.2) hp).read (i*(indices b f).length+j) =
      (a.read i, (retain b f hb).read j) := by
  have e : i*(indices b f).length+j < (indices (a.pair b) (fun z => f z.2)).length := by
    rw [retained_size];exact Port.below hi hj
  have u := flat a.size b.size (fun i => f (b.read i)) i j hi
    (by rw [← numbers,List.length_map];exact hj)
  simp only [← ordered,← numbers,List.length_map,List.getElem_map,
    List.getElem?_map,List.getElem?_eq_getElem e,Option.map_some] at u
  simp only [retain,List.get_eq_getElem,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt hj]
  rw [Option.some.inj u]
  exact Prod.ext (congrArg a.read (Port.div_at i (indices b f)[j].isLt))
    (congrArg b.read (Port.mod_at i (indices b f)[j].isLt))

theorem retained_rank (x : X) (y : Y) (hx : a.ok x) (hy : b.ok y ∧ f y=true) :
    ((retain (a.pair b) (fun z => f z.2) hp).rank (x,y)).val =
      (a.rank x).val*(indices b f).length+((retain b f hb).rank y).val := by
  let e := retain b f hb
  let t := retain (a.pair b) (fun z => f z.2) hp
  have u := retained_read a b f hb hp _ _ (a.rank x).isLt (e.rank y).isLt
  rw [a.read_rank _ hx,e.read_rank y hy] at u
  conv => lhs;rw [← u]
  apply t.rank_read
  change _ < (indices (a.pair b) (fun z => f z.2)).length
  rw [retained_size]
  exact Port.below (a.rank x).isLt (e.rank y).isLt

#print axioms retained_rank
end Graph.Signed.Stationary

namespace KeySpace.Twin
open Lean.Grind Lean.Grind.Semiring Chirp EntryClock
variable {K : Type} [CommRing K] {w i j : Nat}

def decode (u : Keys w) (i j r : Nat) :=
  set (set u j (r/M w)) i (r%M w)

theorem bump_eq (u : Keys w) (i j r : Nat) {m : Nat} (hm : m < M w) :
    decode u i j (r ^^^ m) = bump (decode u i j r) i m := by
  unfold decode M at *
  rw [divX,Nat.div_eq_of_lt hm,Nat.xor_zero,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hm]
  exact (write _ _ _ (Nat.mod_lt _ (by exact Nat.pow_pos (by decide))) m).symm

theorem packed (u : Keys w) (i j : Nat) :
    let r := (u j).val * M w + (u i).val
    r < 2^(4*w) ∧ decode u i j r = u := by
  dsimp only
  constructor
  · rw [show 4*w=2*w+2*w by omega,Nat.pow_add]
    exact Port.below (u j).isLt (u i).isLt
  · rw [decode,Port.div_at _ (u i).isLt,Port.mod_at _ (u i).isLt,stay,stay]

def flank (w src n : Nat) (pos : 0<n) (take : Nat → Nat) (c : Nat → K) : Port.Row K where
  width := w
  size := n * 2^(4*w)
  positive := Nat.mul_pos pos (Nat.pow_pos (by decide))
  aligned := Nat.dvd_mul_left _ _
  edges r := [⟨src,take r,c r,0⟩]

variable {src n : Nat} (pos : 0<n) (take : Nat → Nat) (c : Nat → K)

omit [CommRing K] in
theorem price (hw : w ≠ 0) (src J : Nat) (rate : Nat → Nat) :
    let r := flank w src n pos take c
    Port.scans J r = J*(r.size+r.size) ∧ Port.price J rate r = J*r.size*rate w := by
  intro r
  rw [Port.exact_price]
  simp [r,flank,hw,Port.scans,Port.Row.count,Port.total_const]

theorem apply (hw : w ≠ 0) (a : K) (x : Port.Store K) (z d b r : Nat)
    (hr : r < 2^(4*w)) (u : Keys w) (i j : Nat) (y : Place w → K)
    (input : ∀ v, v<2^(4*w) → let k := b*2^(4*w)+v
      c k * x src z d (take k) = y (decode u i j v,d)) :
    (flank w src n pos take c).eval (Window.arithmetic a) x z d (b*2^(4*w)+r) =
    (Kk w a i).app y (decode u i j r,d) := by
  rw [Window.row_kernel _ _ hw]
  simp only [Port.Row.block,flank,Port.div_at b hr,Port.mod_at b hr,
    Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero,Kk,avg,Window.kernel]
  rw [words]
  refine congrArg _ (Window.sum_congr fun p hp => Window.sum_congr fun q hq => ?_)
  have hm : q*2^w+p<M w := by rw [M,Nat.two_mul,Nat.pow_add];exact Port.below hq hp
  have hb : q*2^w+p < 2^(4*w) :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega : 2*w≤4*w))
  rw [input _ (Nat.xor_lt_two_pow hr hb),bump_eq _ _ _ _ hm]

theorem complete (u : Keys w) (h : i ≠ j) {r : Nat} (hr : r<2^(4*w)) :
    let y := decode u i j r
    (y j).val * M w + (y i).val = r := by
  have hm : 0<M w := Nat.pow_pos (by decide)
  have hi : r/M w<M w := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [M,← Nat.pow_add,show 2*w+2*w=4*w by omega]
    exact hr
  simp only [decode,set,Ne.symm h,ite_false,ite_true,Nat.mod_eq_of_lt hi,Nat.mod_mod]
  exact Nat.div_add_mod' _ _

omit [CommRing K] in
theorem valid (p g k : Nat) (ha : src ≤ p) (hg : w < g)
    (hw : ∃ e : Nat, w = 2^e) {shape : Port.Shape}
    (bound : ∀ t, t<n*2^(4*w) → take t < shape src) :
    (flank w src n pos take c).Valid p shape g (2^k) := by
  refine ⟨.inr ⟨hg,hw⟩,?_⟩
  intro r hr e he
  simp only [flank,List.mem_singleton] at he
  subst e
  exact ⟨ha,bound _ hr,Nat.pow_pos (by decide)⟩

theorem sandwich (a : K) (i : Nat) (R : A K w) (h : Ck w i * R = R * Ck w i) :
    Qk w a i * R * Qk w a i = Ck w i * (Kk w a i * R * Kk w a i) * Ck w i := by
  rw [Qk,mul_assoc _ (Ck w i) R,h]
  simp only [mul_assoc,← mul_assoc (Ck w i) (Ck w i),cc,one_mul]

#print axioms packed
#print axioms complete
#print axioms apply
#print axioms valid
#print axioms price
#print axioms sandwich
end KeySpace.Twin

namespace EntryClock.Contact.Slot
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths KeySpace
variable {K : Type} [CommRing K]

def enter (a : K) (w : Nat) (s : Slot) : KeySpace.A K w :=
  match s with
  | .marked j => Kk w a 0 * Ck w 0 * Sk w 0 j
  | _ => prep a w s

def leave (a : K) (w : Nat) (s : Slot) : KeySpace.A K w :=
  match s with
  | .marked j => Sk w 0 j * Ck w 0 * Kk w a 0
  | _ => finish a w s

theorem cancelPair (j g k w : Nat) (c a : K) :
    let r := shifted g k w 0 j c
    leave a w (.marked j) * r * enter a w (.marked j) =
    finish a w (.marked j) * r * prep a w (.marked j) := by
  intro r
  have e : Ck w 0 * r = r * Ck w 0 := by
    apply Op.point
    rintro x ⟨u,d⟩
    simp only [r,shifted,Op.mul_apply,Ck,row,id_eq,Nat.xor_zero,← mul_assoc]
    rw [CommSemiring.mul_comm (Chirp.C w (u 0).val : K) c]
  have h := congrArg (fun p => Sk w 0 j * p * Sk w 0 j) (Twin.sandwich a 0 r e)
  simp only [mul_assoc] at h
  simp only [enter,leave,finish,prep,mul_assoc]
  exact h.symm

theorem direct (x : Job K) (g w k : Nat) (a : K) :
    leave a w x.slot * x.raw g k w * enter a w x.slot = x.box g k w a := by
  rw [← simple]
  obtain ⟨s,c⟩ := x
  cases s with
  | marked j => exact cancelPair j g k w c a
  | _ => rfl

theorem compact {X : Type} (job : X → Job K) (base : X → Nat) (a : K) (g w : Nat)
    (xs : List X) (ok : ∀ x ∈ xs, (job x).slot ∈ catalogue) :
    total (batch (fun x => (job x).slot) (fun x => (job x).raw g (base x) w)
      (leave a w) (enter a w) xs) catalogue =
    total (fun x => (job x).box g (base x) w a) xs := by
  rw [group _ _ _ _ _ ok]
  simp only [direct]
#print axioms compact
end EntryClock.Contact.Slot

namespace Port.Box
variable {K : Type} {k m g : Nat} (b : Box K k m g) (H : Nat) (r : Nat → Nat)

def liftTo (u : Box K k m) (g : Nat) : Box K k m g where
  rows := u.rows
  good := by
    suffices ∀ (xs : List (Row K)) (p : Nat) (s : Shape),
        Good 0 (2^k) xs p s → Good g (2^k) xs p s from this _ _ _ u.good
    intro xs p s e
    induction xs generalizing p s with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨⟨e.1.1.imp_right (fun h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.zero_le g),h.2⟩),
        e.1.2⟩,ih _ _ e.2⟩
  square := u.square

def cost := bill (price H r) b.rows

theorem place_cost (p a : Nat) : bill (price H r) (b.place p a) = b.cost H r :=
  (copy_bill p a 1 (Nat.lt_succ_self 0) H r b.rows 0 (fun _ => m)).2.trans (Nat.one_mul _)

theorem serial_cost (v : Box K k m g) : (b.serial v).cost H r = b.cost H r + v.cost H r := by
  rw [cost,serial,append_fee,place_cost];rfl

theorem mix_cost (xs : List (Term K k m g)) (hm : 0 < m) :
    (mix xs).cost H r = (xs.map fun x => x.2.cost H r).sum := by
  rw [mix,dite_eq_left hm,cost,liveMix,append_fee]
  simp only [bill,price,join,ite_true,Nat.add_zero]
  suffices ∀ p, bill (Port.price H r) (stage xs p) = (xs.map fun x => x.2.cost H r).sum from this _
  intro p
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [stage,append_fee,place_cost,ih,List.map_cons,List.sum_cons]
#print axioms mix_cost
end Port.Box

namespace KeySpace.Twin
open Port Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {w n g k : Nat}

structure Use (g w n : Nat) where
  pos : 0<n
  small : w<g
  dyad : ∃ e : Nat, w = 2^e

abbrev span (n w : Nat) := n*2^(4*w)
variable (p : Use g w n)

omit [CommRing K] in
theorem Use.nz (p : Use g w n) : w ≠ 0 := by
  obtain ⟨j,rfl⟩ := p.dyad
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

def call (f : Box.Feed K (span n w)) (k : Nat) : Box K k (span n w) g where
  rows := [flank w 0 n p.pos f.rank f.weight]
  good := ⟨valid p.pos f.rank f.weight 0 g k (Nat.le_refl _) p.small p.dyad f.safe,trivial⟩
  square := rfl

def pair (f : Box.Feed K (span n w)) (b : Box K k (span n w)) :=
  ((call p f k).serial (b.liftTo g)).serial (call p ⟨fun _ => (1:K),id,fun _ h => h⟩ k)

theorem exact_bill (f : Box.Feed K (span n w)) (b : Box K k (span n w)) (H : Nat) (rate : Nat → Nat) :
    (pair p f b).fee = b.fee + 4*span n w ∧
    (pair p f b).cost H rate = 2*(H*span n w*rate w) := by
  have one (u : Box.Feed K (span n w)) :
      (call p u k).fee = span n w + span n w ∧
      (call p u k).cost H rate = H*span n w*rate w := by
    simp only [call,Box.cost,Box.fee,bill,Nat.add_zero,
      (price p.pos u.rank u.weight p.nz 0 1 rate).1,
      (price p.pos u.rank u.weight p.nz 0 H rate).2,Nat.one_mul]
    exact ⟨rfl,rfl⟩
  have e : (b.liftTo g).cost H rate = 0 := b.free _ _
  have t : (b.liftTo g).fee = b.fee := rfl
  simp only [pair,Box.serial_fee,Box.serial_cost,e,t,(one _).1,(one _).2]
  omega

variable (i j : Nat) (a : K) (b : Box K k (span n w)) (f : Box.Feed K (span n w))

def Holds (k n : Nat) (z : Nat → Keys w) (x : Port.Bank K) (X : Nat → Nat → Place w → K) :=
  ∀ h d u r, d<2^k → u<n → r<2^(4*w) →
    x h d (u*2^(4*w)+r) = X h u (decode (z u) i j r,d)

def Reads (k n : Nat) (z : Nat → Keys w) (x : Port.Bank K) (X : Nat → Nat → Place w → K) :=
  ∀ h d u r, d<2^k → u<n → r<2^(4*w) → let q := u*2^(4*w)+r
    f.weight q * x h d (f.rank q) = X h u (decode (z u) i j r,d)

theorem first {z : Nat → Keys w} {x : Port.Bank K} {X : Nat → Nat → Place w → K}
    (r : Reads i j f k n z x X) :
    Holds i j k n z ((call p f k).eval a x) (fun h u => (Kk w a i).app (X h u)) := by
  intro h d u v hd hu hv
  exact apply p.pos f.rank f.weight p.nz a (fun _ => x) h d u v hv _ _ _ _ (r h d u · hd hu ·)

theorem run_pair {z : Nat → Keys w} {x : Port.Bank K} {X Y : Nat → Nat → Place w → K}
    (r : Reads i j f k n z x X)
    (body : ∀ y, Holds i j k n z y (fun h u => (Kk w a i).app (X h u)) →
        Holds i j k n z (b.eval a y) Y) :
    Holds i j k n z ((pair p f b).eval a x) (fun h u => (Kk w a i).app (Y h u)) := by
  have t := body _ (first p i j a f r)
  intro h d u v hd hu hv
  rw [pair,Box.serial_eval _ _ _ _ _ _ _ (Port.below hu hv)]
  apply apply p.pos _ _ p.nz a (fun _ => _) _ _ _ _ hv
  intro t' ht'
  dsimp only
  rw [one_mul,id_eq,Box.serial_eval _ _ _ _ _ _ _ (Port.below hu ht')]
  exact t h d u t' hd hu ht'
#print axioms exact_bill
#print axioms run_pair
end KeySpace.Twin

namespace KeySpace.Twin
open Chirp Graph.Signed
variable {w : Nat}

def blank (w : Nat) : Fin (M w) := ⟨0,Nat.pow_pos (by decide)⟩

def digit (w : Nat) : Codec (Fin (M w)) where
  size := M w
  pos := Nat.pow_pos (by decide)
  ok _ := True
  read r := ⟨r%M w,Nat.mod_lt _ (blank w).isLt⟩
  rank t := t
  valid _ _ := trivial
  read_rank x _ := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rank_read _ h := Nat.mod_eq_of_lt h

def digits (w n : Nat) := Codec.bank (digit w) (blank w) n

def turn (a b : Nat) (u : Keys w) : Keys w :=
  fun i => u (if i=a then b else if i=b then a else i)

theorem twice (a b : Nat) (u : Keys w) : turn a b (turn a b u) = u := by
  funext i
  simp only [turn]
  split <;> grind

structure Slot where
  i : Nat
  j : Nat
  lt : i < j
  bound : j < 17

namespace Slot
variable (s : Slot)
def toWork (u : Keys w) := turn 1 s.j (turn 0 s.i u)
def toUser (u : Keys w) := turn 0 s.i (turn 1 s.j u)

theorem outIn (u : Keys w) : s.toUser (s.toWork u) = u := by
  rw [toUser,toWork,twice,twice]
theorem inOut (u : Keys w) : s.toWork (s.toUser u) = u := by
  rw [toUser,toWork,twice,twice]

theorem low (u : Keys w) : s.toWork u 0 = u s.i := by
  have z : 0≠s.j := by have := s.lt;omega
  simp [toWork,turn,z]
theorem high (u : Keys w) : s.toWork u 1 = u s.j := by
  have l := s.lt
  simp [toWork,turn,show s.j≠0 by omega,show s.j≠s.i by omega]

theorem valid (u : Keys w) (hu : (digits w 17).ok u) :
    (digits w 17).ok (s.toWork u) ∧ (digits w 17).ok (s.toUser u) ∧
      (digits w 17).ok (shear u s.i s.j) := by
  simp only [digits,Codec.bank_ok] at *
  have hb := s.bound
  have hl := s.lt
  refine ⟨⟨fun _ _ => trivial,?_⟩,⟨fun _ _ => trivial,?_⟩,⟨fun _ _ => trivial,?_⟩⟩
  · intro k hk
    simp only [toWork,turn,ite_eq_right (show k≠1 by omega),ite_eq_right (show k≠s.j by omega),
      ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠s.i by omega),hu.2 k hk]
  · intro k hk
    simp only [toUser,turn,ite_eq_right (show k≠1 by omega),ite_eq_right (show k≠s.j by omega),
      ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠s.i by omega),hu.2 k hk]
  · intro k hk
    rw [fixed _ _ (by omega),hu.2 k hk]

theorem pull (u : Keys w) (m n : Nat) :
    s.toWork (set (set u s.j n) s.i m) =
      Codec.cons ((digit w).read m) (Codec.cons ((digit w).read n) (Codec.tail (Codec.tail (s.toWork u)))) := by
  funext k
  have l := s.lt
  match k with
  | 0 => rw [low];simp [set,digit,Codec.cons]
  | 1 => rw [high];simp [set,digit,Codec.cons,show s.j≠s.i by omega]
  | k+2 =>
    simp only [Codec.cons,Codec.tail,toWork,turn,set]
    split <;> grind
#print axioms pull
end Slot
end KeySpace.Twin

namespace KeySpace.Twin
open Graph.Signed Codec Chirp
variable {X : Type} (a : Codec X) (w : Nat)

abbrev space := a.pair (digits w 17)
abbrev outer := a.pair (digits w 15)
abbrev volume := span (outer a w).size w

theorem size : (space a w).size = volume a w := by
  change a.size * (digits w 17).size = a.size * (digits w 15).size * 2^(4*w)
  simp only [digits,bank_size]
  change a.size * M w ^ 17 = a.size * M w ^ 15 * 2^(4*w)
  rw [show 17=15+2 by decide,Nat.pow_add,Nat.mul_assoc,M,← Nat.pow_mul,← Nat.pow_mul,show 2*w*2=4*w by omega]

namespace Slot
variable (s : Slot)
def cut (t : X × Keys w) := (t.1,Codec.tail (Codec.tail (s.toWork t.2)))
def base (b : Nat) := s.toUser (Codec.cons (blank w)
  (Codec.cons (blank w) (((outer a w).read b).2)))
def point (b r : Nat) :=
  (((outer a w).read b).1,decode (s.base a w b) s.i s.j r)

theorem ok (b r : Nat) (hb : b < (outer a w).size) :
    (space a w).ok (s.point a w b r) := by
  obtain ⟨t,u⟩ := (outer a w).valid b hb
  refine ⟨t,?_⟩
  let y := (s.point a w b r).2
  have e : (digits w 17).ok (s.toWork y) := by
    dsimp only [y,point,decode]
    rw [pull,base,inOut]
    exact ⟨⟨u,trivial⟩,trivial⟩
  have z := (s.valid _ e).2.1
  rw [s.outIn] at z
  exact z

def encode (t : X × Keys w) :=
  ((outer a w).rank (s.cut w t)).val * 2^(4*w) +
    ((t.2 s.j).val * M w + (t.2 s.i).val)

theorem inside (t : X × Keys w) : s.encode a w t < volume a w :=
  Port.below ((outer a w).rank (s.cut w t)).isLt (packed t.2 s.i s.j).1

theorem decode_encode (t : X × Keys w) (h : (space a w).ok t) :
    s.point a w (s.encode a w t / 2^(4*w)) (s.encode a w t % 2^(4*w)) = t := by
  have l := (packed t.2 s.i s.j).1
  have v : (outer a w).ok (s.cut w t) := ⟨h.1,(s.valid t.2 h.2).1.1.1⟩
  rw [encode,Port.div_at _ l,Port.mod_at _ l,point,base,(outer a w).read_rank _ v]
  refine Prod.ext rfl ?_
  dsimp only [decode,cut]
  apply (fun e => (s.outIn _).symm.trans ((congrArg s.toUser e).trans (s.outIn t.2)))
  rw [pull,inOut,Port.div_at _ (t.2 s.i).isLt,Port.mod_at _ (t.2 s.i).isLt]
  funext k
  cases k with
  | zero => simp [Codec.cons,low,digit,Nat.mod_eq_of_lt (t.2 s.i).isLt]
  | succ k =>
    cases k with
    | zero => simp [Codec.cons,high,digit,Nat.mod_eq_of_lt (t.2 s.j).isLt]
    | succ k => rfl

#print axioms decode_encode
end Slot
end KeySpace.Twin

namespace KeySpace.Twin
open Graph.Signed Lean.Grind Lean.Grind.Semiring Chirp
variable {K X : Type} [CommRing K] {a : Codec X} {w g k : Nat}

structure Source (a : Codec X) (w : Nat) where
  chart : Codec (X × Keys w)
  size : chart.size = volume a w
  fits : ∀ t, chart.ok t ↔ (space a w).ok t

def Source.plain (a : Codec X) (w : Nat) : Source a w := ⟨space a w,Twin.size a w,fun _ => .rfl⟩

abbrev Signal (X K : Type) (w : Nat) := Nat → X → Place w → K
def data (a : Codec X) (f : Signal X K w) (h b : Nat) := f h ((outer a w).read b).1

namespace Slot
variable (s : Slot) (z : Source a w) (sign : Keys w → K)
def toggle (p : X × Keys w) := (p.1,shear p.2 s.i s.j)
theorem flip_ok (p : X × Keys w) (h : (space a w).ok p) :
    (space a w).ok (s.toggle p) := ⟨h.1,(s.valid p.2 h.2).2.2⟩

def start : Port.Box.Feed K (volume a w) :=
  let y := fun r => s.point a w (r/2^(4*w)) (r%2^(4*w))
  ⟨fun r => sign (y r).2,fun r => (z.chart.rank (s.toggle (y r))).val,
    fun _ _ => Nat.lt_of_lt_of_eq (z.chart.rank _).isLt z.size⟩

def stop : Port.Box.Feed K (volume a w) :=
  let y := fun r => s.toggle (z.chart.read r)
  ⟨fun r => sign (y r).2,fun r => s.encode a w (y r),fun _ _ => s.inside ..⟩

def into (F : Signal X K w) : Signal X K w :=
  fun h y v => sign v.1 * F h y (shear v.1 s.i s.j,v.2)
def out (F : Signal X K w) : Signal X K w :=
  fun h y v => let j := shear v.1 s.i s.j
               sign j * F h y (j,v.2)
def act (i : Nat) (c : K) (F : Signal X K w) : Signal X K w :=
  fun h y => (Kk w c i).app (F h y)

def Matches (k : Nat) (x : Port.Bank K) (F : Signal X K w) :=
  ∀ h d r, d<2^k → r<volume a w → let t := z.chart.read r
    x h d r = F h t.1 (t.2,d)

theorem gather {x : Port.Bank K} {F : Signal X K w} (ok : Matches z k x F) :
    Reads s.i s.j (s.start z sign) k (outer a w).size (s.base a w) x (data a (s.into sign F)) := by
  intro h d b r hd hb hr
  have u := (z.fits _).mpr (s.flip_ok _ (s.ok a w b r hb))
  simp only [start,Port.div_at _ hr,Port.mod_at _ hr]
  rw [ok _ _ _ hd (Nat.lt_of_lt_of_eq (z.chart.rank _).isLt z.size), z.chart.read_rank _ u]
  rfl

theorem scatter {x : Port.Bank K} {F : Signal X K w}
    (ok : Holds s.i s.j k (outer a w).size (s.base a w) x (data a F))
    (h d r : Nat) (hd : d<2^k) (hr : r<volume a w) :
    (s.stop z sign).weight r * x h d ((s.stop z sign).rank r) =
      s.out sign F h (z.chart.read r).1 ((z.chart.read r).2,d) := by
  let t := s.toggle (z.chart.read r)
  let q := s.encode a w t
  have e := s.decode_encode a w t (s.flip_ok _ ((z.fits _).mp (z.chart.valid r (Nat.lt_of_lt_of_eq hr z.size.symm))))
  have b := ok h d (q/2^(4*w)) (q%2^(4*w)) hd
    ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (s.inside a w t))
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.div_add_mod'] at b
  change x h d q = F h (s.point a w (q/2^(4*w)) (q%2^(4*w))).1 ((s.point a w (q/2^(4*w)) (q%2^(4*w))).2,d) at b
  rw [e] at b
  exact congrArg (sign t.2 * ·) b

#print axioms gather
#print axioms scatter
end Slot
end KeySpace.Twin

namespace KeySpace.Twin
open Graph.Signed Lean.Grind Lean.Grind.Semiring
variable {K X : Type} [CommRing K] {a : Codec X} {w g k : Nat}

structure Job (a : Codec X) (K : Type) (w k : Nat) where
  slot : Slot
  weight : Keys w → K
  body : Port.Box K k (volume a w)

variable (p : Use g w (outer a w).size) (z : Source a w) (c : K)

def Job.term (t : Job a K w k) : Port.Box.Term K k (volume a w) g :=
  (t.slot.stop z t.weight, pair p (t.slot.start z t.weight) t.body)

def batch (ts : List (Job a K w k)) := Port.Box.mix (ts.map (Job.term p z))

theorem batch_bill (ts : List (Job a K w k)) (H : Nat) (rate : Nat → Nat) :
    (batch p z ts).fee =
      (ts.map (fun t => t.body.fee)).sum + (5*ts.length+1)*volume a w ∧
    (batch p z ts).cost H rate = (2*ts.length)*(H*volume a w*rate w) := by
  have hp : 0 < volume a w := Nat.mul_pos p.pos (Nat.pow_pos (by decide))
  rw [batch,Port.Box.mix_fee _ hp,Port.Box.mix_cost _ _ _ hp,List.length_map]
  induction ts with
  | nil => simp [Port.Box.expense]
  | cons t ts ih =>
    have u := exact_bill p (t.slot.start z t.weight) t.body H rate
    simp only [List.map_cons,Port.Box.expense,List.sum_cons,Job.term,List.length_cons,
      u.1,u.2,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
    unfold volume at *
    omega

abbrev Work (a : Codec X) (K : Type) (w k : Nat) :=
  Job a K w k → Signal X K w → Signal X K w

variable (F : Signal X K w) (R : Work a K w k)
def Job.entered (t : Job a K w k) := Slot.act t.slot.i c (t.slot.into t.weight F)
def Job.answer (t : Job a K w k) :=
  t.slot.out t.weight (Slot.act t.slot.i c (R t (t.entered c F)))

def Job.Ready (t : Job a K w k) :=
  ∀ y, Holds t.slot.i t.slot.j k (outer a w).size (t.slot.base a w) y (data a (t.entered c F)) →
    Holds t.slot.i t.slot.j k (outer a w).size (t.slot.base a w) (t.body.eval c y)
      (data a (R t (t.entered c F)))

def result (ts : List (Job a K w k)) : Signal X K w :=
  fun h x y => Graph.Paths.total (fun t => Job.answer c F R t h x y) ts

theorem batch_read {x : Port.Bank K} (input : Slot.Matches z k x F)
    (ts : List (Job a K w k)) (ok : ∀ t ∈ ts, t.Ready c F R) :
    Slot.Matches z k ((batch p z ts).eval c x) (result c F R ts) := by
  intro h d i hd hi
  rw [batch,Port.Box.mix_eval _ _ _ _ _ _ hi]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,Port.Box.weighted]
    have e := run_pair p t.slot.i t.slot.j c t.body (t.slot.start z t.weight)
      (t.slot.gather z t.weight input) (ok t List.mem_cons_self)
    have v := t.slot.scatter z t.weight (F:=Slot.act t.slot.i c (R t (t.entered c F))) e h d i hd hi
    exact congr (congrArg (fun a b => a+b) v) (ih fun u m => ok u (List.mem_cons_of_mem _ m))

#print axioms batch_bill
#print axioms batch_read
end KeySpace.Twin

namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths KeySpace
variable {X K : Type} [CommRing K] {w : Nat}

structure Arc (K X : Type) where
  src : X → X
  slot : Slot
  coeff : X → K
  base : X → Nat

def Arc.job (e : Arc K X) (x : X) : Job K := ⟨e.slot,e.coeff x⟩

def along (src : X → X) (op : X → KeySpace.A K w) : Op K (X × Place w) where
  app y t := (op t.1).app (fun z => y (src t.1,z)) t.2
  linear _ _ t := (op t.1).linear _ _ _

def spreadAt (u : KeySpace.A K w) : Op K (X × Place w) := along id (fun _ => u)

variable (a : K) (g w : Nat)
def Arc.raw (e : Arc K X) := along e.src (fun x => (e.job x).raw g (e.base x) w)
def Arc.done (e : Arc K X) := along e.src (fun x => (e.job x).box g (e.base x) w a)

theorem Arc.factor (e : Arc K X) :
    spreadAt (Slot.leave a w e.slot) * e.raw g w * spreadAt (Slot.enter a w e.slot) =
      e.done a g w := by
  apply Op.point
  rintro x ⟨i,t⟩
  change (Slot.leave a w (e.job i).slot * (e.job i).raw g (e.base i) w *
    Slot.enter a w (e.job i).slot).app (fun z => x (e.src i,z)) t = _
  rw [Slot.direct]
  rfl

def assembled (es : List (Arc K X)) :=
  Slot.batch Arc.slot (Arc.raw g w) (fun s => spreadAt (Slot.leave a w s))
    (fun s => spreadAt (Slot.enter a w s)) es

theorem incidence (es : List (Arc K X)) (h : ∀ e ∈ es, e.slot ∈ Slot.catalogue) :
    total (assembled a g w es) Slot.catalogue = total (Arc.done a g w) es := by
  rw [assembled,Slot.group _ _ _ _ _ h]
  simp only [Arc.factor]
#print axioms incidence
end EntryClock.Contact
end
