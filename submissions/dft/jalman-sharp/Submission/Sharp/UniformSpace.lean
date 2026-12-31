import Submission.Sharp.UniformFan
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! # Polynomially generated references

Only the numeric labels of inputs are needed during setup. Higher-level
routines may choose their own label types and encodings. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 720000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {P : ι → Prop} {t : Ty}

theorem casesM {x : ι → t.Cell} (d : b.Decides P)
    (l : (b.onlyWhere P).Computes t fun i => x i.val)
    (r : (b.onlyWhere fun i => ¬P i).Computes t fun i => x i.val) : b.Computes t x := by
  classical
  exact (branchM (x:=x) (y:=x) d l r).congr fun i => ite_self _

theorem casesN {x : ι → ℕ} (d : b.Decides P)
    (l : (b.onlyWhere P).PolyWord fun i => x i.val)
    (r : (b.onlyWhere fun i => ¬P i).PolyWord fun i => x i.val) : b.PolyWord x := by
  classical
  exact (branchN (x:=x) (y:=x) d l r).congr fun i => ite_self _

abbrev Rank (X : ι → Type) := ∀ i, X i → ℕ
abbrev Rank.via {X : ι → Type} (x : Rank X) (f : κ → ι) : Rank (X ∘ f) :=
  fun j => x (f j)

abbrev finRank (n : ι → ℕ) : Rank (fun i => Fin (n i)) := fun _ => Fin.val

def Ref.tag {X : Type} : Ref X → ℕ
  | .blank => 0
  | .input _ => 1
  | .out i _ => i+2

def Ref.mark {X : Type} (x : X → ℕ) : Ref X → ℕ
  | .blank => 0
  | .input u => x u
  | .out _ r => r
variable {X Y : ι → Type} {x : Rank X} {y : Rank Y}
  {a : ∀ i, Ref (X i)} {s t : ι → ℕ}

structure Mark (b : Bench mode ι) (x : Rank X) (a : ∀ i, Ref (X i)) : Prop where
  tag : b.PolyWord fun i => (a i).tag
  line : b.PolyWord fun i => (a i).mark (x i)

namespace Mark

theorem via (h : Mark b x a) (e : c.PolyReads b f) :
    Mark c (Rank.via x f) (fun j => a (f j)) :=
  ⟨draw e h.tag,draw e h.line⟩

theorem congr {a' : ∀ i, Ref (X i)} (h : Mark b x a) (eq : ∀ i, a i = a' i) :
    Mark b x a' := (funext eq : a = a') ▸ h

theorem cases (d : b.Decides P)
    (l : Mark (b.onlyWhere P) (Rank.via x Subtype.val) (fun i => a i.val))
    (r : Mark (b.onlyWhere fun i => ¬P i) (Rank.via x Subtype.val) (fun i => a i.val)) :
    Mark b x a :=
  ⟨casesN d l.tag r.tag,casesN d l.line r.line⟩

theorem blank : Mark b x (fun _ => .blank) := ⟨.wc 0,.wc 0⟩

theorem input {u : ∀ i, X i} (h : b.PolyWord fun i => x i (u i)) :
    Mark b x (fun i => .input (u i)) := ⟨.wc 1,h⟩

theorem out (hs : b.PolyWord s) (ht : b.PolyWord t) :
    Mark b x (fun i => .out (s i) (t i)) := ⟨hs.add (.wc 2),ht⟩

theorem place (h : Mark b x a) (hs : b.PolyWord s) (l : ∀ i, X i → Ref (Y i))
    (hl : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x (f j) (u j)) →
        Mark c (Rank.via y f) (fun j => l (f j) (u j))) :
    Mark b y (fun i => (a i).place (s i) (l i)) := by
  refine cases (Decides.eq h.tag (.wc 1)) ?_ ?_
  · let I := {i : ι // (a i).tag = 1}
    have has (i : I) : ∃ u, a i.val = Ref.input u := by
      have p := i.property
      cases e : a i.val <;> simp_all [Ref.tag]
    let u (i : I) := (has i).choose
    have e (i : I) : a i.val = Ref.input (u i) := (has i).choose_spec
    let z := restricted b (fun i => (a i).tag = 1)
    exact (hl z u ((draw z h.line).congr fun i => by rw [e]; rfl)).congr fun i => by rw [e]; rfl
  · let I := {i : ι // ¬ (a i).tag = 1}
    let z := restricted b (fun i => ¬ (a i).tag = 1)
    refine cases (Decides.eq (draw z h.tag) (.wc 0)) ?_ ?_
    · refine blank.congr ?_
      intro i
      have p : (a i.val.val).tag = 0 := i.property
      cases e : a i.val.val <;> simp_all [Ref.tag,Ref.place]
    · let d := (restricted _ (fun i : I => ¬ (a i.val).tag = 0)).next z
      refine (out ((draw d hs).add ((draw d h.tag).sub (.wc 2))) (draw d h.line)).congr ?_
      intro i
      have p : ¬ (a i.val.val).tag = 0 := i.property
      have q : ¬ (a i.val.val).tag = 1 := i.val.property
      cases e : a i.val.val <;> simp_all [Ref.tag,Ref.place,Ref.mark]

theorem shift (h : Mark b x a) (hs : b.PolyWord s) :
    Mark b x (fun i => (a i).place (s i) Ref.input) :=
  h.place hs (fun _ => Ref.input) (fun _ _ v => input v)

theorem address {n : ι → ℕ} {a : ∀ i, Ref (Fin (n i))} (h : Mark b (finRank n) a)
    (hn : b.PolyWord n) : b.Computes addressTy fun i => (a i).address := by
  refine (((h.tag.sub (.wc 1)).dry.pair
    (iteN (Decides.eq h.tag (.wc 0)) hn h.line).dry)).congr ?_
  intro i
  cases a i <;> simp [Ref.address,Ref.tag,Ref.mark,finRank]
end Mark
end
end Sharp.Uniform

/-! # Generation of variable-size instruction arrays

The relation is stable under polynomial changes to the setup inputs.
A call to a component can therefore be made after computing its
parameters, for instance from a block number in a longer program.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 850000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {f : κ → ι} {P : ι → Prop} {t : Ty}

theorem decidesVia (h : b.Decides P) (e : c.PolyReads b f) :
    c.Decides fun j => P (f j) := by
  obtain ⟨v,g,m⟩ := h
  exact ⟨_,draw e g,fun j => m (f j)⟩

abbrev restrictMap (e : c.PolyReads b f) (P : ι → Prop) :
    (c.onlyWhere fun j => P (f j)).PolyReads (b.onlyWhere P) (fun j => ⟨f j.val,j.property⟩) :=
  let v := (restricted c (fun j => P (f j))).next e
  ⟨v.whtInputs,v.size⟩
variable {X Y Z : ι → Type} {x : Rank X} {y : Rank Y} {z : Rank Z}
  {a : ι → Head} {u : ∀ i, Box (X i)} {s : ι → ℕ}

structure GenHead (b : Bench mode ι) (a : ι → Head) : Prop where
  header : b.Computes headerTy fun i => (a i).header
  inputs : b.PolyWord fun i => (a i).inputs

namespace GenHead

theorem via (h : GenHead b a) (e : c.PolyReads b f) : GenHead c (fun j => a (f j)) :=
  ⟨pull e h.header,draw e h.inputs⟩

theorem cases (d : b.Decides P)
    (l : GenHead (b.onlyWhere P) (fun i => a i.val))
    (r : GenHead (b.onlyWhere fun i => ¬P i) (fun i => a i.val)) :
    GenHead b a := ⟨casesM d l.header r.header,casesN d l.inputs r.inputs⟩
end GenHead

structure GenBox (b : Bench mode ι) (x : Rank X) (u : ∀ i, Box (X i)) : Prop where
  head : GenHead b fun i => (u i).head
  src : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ j, c.PolyWord j → (∀ k, j k < (u (f k)).head.inputs) →
      Mark c (Rank.via x f) fun k => (u (f k)).src (j k)

namespace GenBox

theorem congr {u' : ∀ i, Box (X i)} (h : GenBox b x u) (eq : ∀ i, u i = u' i) :
    GenBox b x u' := (funext eq : u = u') ▸ h

theorem cases (d : b.Decides P)
    (l : GenBox (b.onlyWhere P) (Rank.via x Subtype.val) (fun i => u i.val))
    (r : GenBox (b.onlyWhere fun i => ¬P i) (Rank.via x Subtype.val) (fun i => u i.val)) :
    GenBox b x u := by
  refine ⟨GenHead.cases d l.head r.head,?_⟩
  intro κ c f e j v p
  exact Mark.cases (decidesVia d e)
    (l.src (restrictMap e P) _ (draw (restricted c _) v) (fun i => p i.val))
    (r.src (restrictMap e (fun i => ¬P i)) _ (draw (restricted c _) v) (fun i => p i.val))

theorem place (h : GenBox b x u) (hs : b.PolyWord s) (l : ∀ i, X i → Ref (Y i))
    (hl : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ a : ∀ j, X (f j), c.PolyWord (fun j => x (f j) (a j)) →
        Mark c (Rank.via y f) (fun j => l (f j) (a j))) :
    GenBox b y (fun i => (u i).place (s i) (l i)) := by
  refine ⟨h.head,?_⟩
  intro κ c f e j v p
  exact (h.src e j v p).place (draw e hs) (fun j => l (f j)) (fun d => hl (d.next e))

theorem shift (h : GenBox b x u) (hs : b.PolyWord s) :
    GenBox b x (fun i => (u i).place (s i) Ref.input) :=
  h.place hs (fun _ => Ref.input) (fun _ _ v => Mark.input v)

theorem code {n : ι → ℕ} {u : ∀ i, Box (Fin (n i))} (h : GenBox b (finRank n) u)
    (hn : b.PolyWord n) : b.Computes boxTy fun i => (u i).code := by
  let e := PolyReads.scan b (fun i => (u i).head.inputs)
  exact h.head.header.pair (tab (t:=addressTy) h.head.inputs
    (fun i r => ((u i).src r).address)
    ((h.src e _ (scanIndex h.head.inputs) During.hj).address (draw e hn)))
end GenBox

structure Gen (b : Bench mode ι) (x : Rank X) (y : Rank Y)
    (q : ∀ i, Plan (X i) (Y i)) : Prop where
  len : b.PolyWord fun i => (q i).length
  box : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ j, c.PolyWord j → (∀ k, j k < (q (f k)).length) →
      GenBox c (Rank.via x f) fun k => (q (f k)).box (j k)
  read : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ a : ∀ j, Y (f j), c.PolyWord (fun j => y (f j) (a j)) →
      Mark c (Rank.via x f) (fun j => (q (f j)).read (a j))

namespace Gen
variable {q : ∀ i, Plan (X i) (Y i)} {r : ∀ i, Plan (Y i) (Z i)}

theorem via (h : Gen b x y q) (e : c.PolyReads b f) :
    Gen c (Rank.via x f) (Rank.via y f) (fun j => q (f j)) :=
  ⟨draw e h.len,fun v => h.box (v.next e),fun v => h.read (v.next e)⟩

theorem congr {q' : ∀ i, Plan (X i) (Y i)} (h : Gen b x y q) (eq : ∀ i, q i = q' i) :
    Gen b x y q' := (funext eq : q = q') ▸ h

theorem chain (a : Gen b x y q) (d : Gen b y z r) :
    Gen b x z (fun i => (q i).chain (r i)) := by
  refine ⟨a.len.add d.len,?_,?_⟩
  · intro κ c f e j v p
    let test k := j k < (q (f k)).length
    refine GenBox.cases (Decides.lt v (draw e a.len)) ?_ ?_
    · exact (a.box (e.res (P:=test)) _ (draw (restricted c _) v) Subtype.property).congr
        fun i => by simp only [Plan.chain]; exact (ite_eq_left i.property).symm
    · let g := restricted c (fun k => ¬test k)
      let z := g.next e
      have length (k : {k : κ // ¬test k}) :
          j k.val - (q (f k.val)).length < (r (f k.val)).length := by
        have h : j k.val < (q (f k.val)).length + (r (f k.val)).length := p k.val
        have h' : ¬j k.val < (q (f k.val)).length := k.property
        omega
      have hb := d.box z _ ((draw g v).sub (draw z a.len)) length
      have l := hb.place (y:=Rank.via x _) (draw z a.len)
        (fun i => (q (f i.val)).read) (fun w => a.read (w.next z))
      exact l.congr fun i => by simp only [Plan.chain]; exact (ite_eq_right i.property).symm
  · intro κ c f e u hv
    exact (d.read e u hv).place (draw e a.len) (fun j => (q (f j)).read)
      (fun w => a.read (w.next e))

theorem code {n l : ι → ℕ} {q : ∀ i, Plan (Fin (n i)) (Fin (l i))}
    (h : Gen b (finRank n) (finRank l) q) (hn : b.PolyWord n) (hl : b.PolyWord l) :
    b.Computes codeTy fun i => (q i).code := by
  let e := PolyReads.scan b (fun i => (q i).length)
  have entry := h.box e _ (scanIndex h.len) During.hj
  let g := PolyReads.scan b l
  have get := h.read g (fun i => ⟨i.j,i.hj⟩) (scanIndex hl)
  refine (tab (t:=boxTy) h.len (fun i j => ((q i).box j).code)
    (entry.code (draw e hn))).pair (tab (t:=addressTy) hl (fun i => (q i).outputRefs) ?_)
  exact (get.address (draw g hn)).congr fun i => by simp only [Plan.outputRefs,dite_eq_left i.hj]
end Gen
end
end Sharp.Uniform

/-! # Generating primitive instructions and pure wiring -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
  {X Y Z : ι → Type} {x : Rank X} {y : Rank Y} {z : Rank Z}
  {q : ∀ i, Plan (X i) (Y i)} {a : ι → Head} {k : ι → ℕ}

theorem GenHead.linear {u v : ι → ℂ} (h : b.Computes sc u) (j : b.Computes sc v) :
    GenHead b (fun i => .linear (u i) (v i)) :=
  ⟨((Can.wc 0).pair (Can.wc 0)).pair ((Can.wc 0).pair (h.pair j)),.wc 2⟩

theorem GenHead.cube (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i) :
    GenHead b (fun i => .cube (k i)) :=
  ⟨((Can.wc 1).pair (Can.wc 1)).pair (h.dry.pair (Can.zero.pair Can.zero)),
    h.twoPow h.small cap⟩

theorem Gen.call (h : GenHead b a) (l : ∀ i, ℕ → Option (X i))
    (g : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ j, c.PolyWord j → (∀ k, j k < (a (f k)).inputs) →
        Mark c (Rank.via x f) fun k => (l (f k) (j k)).elim .blank Ref.input) :
    Gen b x (finRank fun i => (a i).outputs) (fun i => Plan.call (a i) (l i)) :=
  ⟨.wc 1,fun e _ _ _ => ⟨h.via e,fun u => g (u.next e)⟩,
    fun _ _ hj => Mark.out (.wc 0) hj⟩

theorem Gen.route (l : ∀ i, Y i → Option (X i))
    (g : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ u : ∀ j, Y (f j), c.PolyWord (fun j => y (f j) (u j)) →
        Mark c (Rank.via x f) fun j => (l (f j) (u j)).elim .blank Ref.input) :
    Gen b x y (fun i => Plan.route (l i)) := by
  refine ⟨.wc 0,?_,g⟩
  intro κ c f e j v p
  refine ⟨GenHead.linear Can.zero Can.zero,?_⟩
  intro μ d g z t u p
  exact Mark.blank

theorem Gen.post (h : Gen b x y q) (l : ∀ i, Z i → Y i)
    (g : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ u : ∀ j, Z (f j), c.PolyWord (fun j => z (f j) (u j)) →
        c.PolyWord fun j => y (f j) (l (f j) (u j))) :
    Gen b x z (fun i => (q i).post (l i)) :=
  h.chain (Gen.route (fun i => some ∘ l i) fun e u v => Mark.input (g e u v))

theorem Gen.pre (h : Gen b x y q) (l : ∀ i, X i → Z i)
    (g : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x (f j) (u j)) →
        c.PolyWord fun j => z (f j) (l (f j) (u j))) :
    Gen b z y (fun i => (q i).pre (l i)) :=
  (Gen.route (x:=z) (y:=x) (fun i => some ∘ l i) fun e u v => Mark.input (g e u v)).chain h
end
end Sharp.Uniform

/-! # Prefix sums and selection in polynomially accessible families -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 700000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {f : κ → ι} {n m : ι → ℕ}

theorem sumWords (hn : b.PolyWord n) (x : ι → ℕ → ℕ)
    (h : (b.scan n).PolyWord (fun j => x j.i j.j)) :
    b.PolyWord (fun i => ∑ j ∈ range (n i), x i j) := by
  let state (i : ι) (j : ℕ) := ∑ k ∈ range j, x i k
  obtain ⟨d,cap⟩ := h.small
  have upper (i : ι) (j : ℕ) (le : j ≤ n i) : state i j ≤ n i * (b.size i + 2)^d := by
    calc
      _ ≤ ∑ _ ∈ range j, (b.size i+2)^d := sum_le_sum fun k hk =>
        cap ⟨i,k,(mem_range.mp hk).trans_le le⟩
      _ = j * (b.size i+2)^d := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ le
  have size := hn.small.mul (Small.poly b.size d)
  refine ⟨loop (t:=w) hn state ?_ ?_,size.mono fun i => upper i _ le_rfl⟩
  · exact (Can.wc 0).congr fun _ => by simp [state]
  let a := b.climbs n w state
  have v : a.PolyWord (fun j => state j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b n b.size state,
      (size.reindex During.i).mono fun j => upper j.i _ j.hj.le⟩
  have e : a.PolyReads (b.scan n) id := ⟨Can.first.pair Can.second.fst, Small.self _⟩
  exact (v.add (draw e h)).dry.congr fun _ => (sum_range_succ ..).symm

theorem uniqueWord {u : ι → ℕ} (hn : b.PolyWord n) (hu : ∀ i, u i < n i)
    (h : (b.scan n).Decides (fun j => j.j = u j.i)) : b.PolyWord u := by
  have r := Ram.polyLast (P:=fun i j => j = u i) hn h
  exact (r.sub (.wc 1)).congr fun i =>
    Ram.lastHit_spec (P:=fun j => j = u i) ⟨u i,hu i,rfl⟩

structure Test (b : Bench mode ι) {n : ι → ℕ} (a : ∀ i, Fin (n i) → ℕ) : Prop where
  get :
    ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, Fin (n (f j)), c.PolyWord (fun j => (u j).val) →
      c.PolyWord (fun j => a (f j) (u j))

namespace Test
variable {a : ∀ i, Sizes (n i)}

theorem via (h : Test b a) (e : c.PolyReads b f) :
    Test c (fun j => a (f j)) := ⟨fun v => h.get (v.next e)⟩

theorem offset (h : Test b a) (hm : b.PolyWord m) (le : ∀ i, m i ≤ n i) :
    b.PolyWord fun i => (a i).offset (m i) := by
  let e := PolyReads.scan b m
  refine sumWords hm (fun i => (a i).width) ?_
  let t (j : During m) : Fin (n j.i) := ⟨j.j,j.hj.trans_le (le _)⟩
  exact (h.get e t (scanIndex hm)).congr fun j => by
    rw [Sizes.width,dite_eq_left (j.hj.trans_le (le _))]

theorem size (h : Test b a) (hn : b.PolyWord n) :
    b.PolyWord fun i => (a i).size := h.offset hn (fun _ => le_rfl)

theorem index (h : Test b a) (hn : b.PolyWord n) (t : ∀ i, Fin (a i).size)
    (ht : b.PolyWord fun i => (t i).val) :
    b.PolyWord fun i => ((a i).index (t i)).val := by
  let e := PolyReads.scan b n
  let u (j : During n) : Fin (n j.i) := ⟨j.j,j.hj⟩
  have start := (h.via e).offset (scanIndex hn) (fun j => j.hj.le)
  have width := h.get e u (scanIndex hn)
  refine uniqueWord hn (fun _ => Fin.isLt _) ?_
  refine ((Decides.le start (draw e ht)).both
    (Decides.lt (draw e ht) (start.add width))).of_iff ?_
  intro j
  change (u j).val = ((a j.i).index (t j.i)).val ↔
    (a j.i).valid (t j.i) (u j)
  rw [← Fin.ext_iff]
  exact ⟨fun v => v.symm ▸ (a j.i).index_ok _,fun v =>
    (a j.i).unique _ _ v ((a j.i).index_ok _)⟩
end Test
end
end Sharp.Uniform

/-! # Generating fan-out programs with variable block lengths -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 750000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {n : ι → ℕ}
  {X : ι → Type} {Y : ∀ i, Fin (n i) → Type}
  {x : Rank X} {y : ∀ i t, Y i t → ℕ}
  {q : ∀ i t, Plan (X i) (Y i t)}

abbrev sigRank (y : ∀ i t, Y i t → ℕ) : Rank (fun i => Σ t, Y i t) :=
  fun i a => a.1.val + n i * y i a.1 a.2

theorem low {u : ∀ i, Fin (n i)} {v : ι → ℕ} (hn : b.PolyWord n)
    (h : b.PolyWord fun i => (u i).val + n i * v i) :
    b.PolyWord fun i => (u i).val := by
  exact (h.residue hn).congr fun i => by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (u i).isLt]

theorem high {u : ∀ i, Fin (n i)} {v : ι → ℕ} (hn : b.PolyWord n)
    (h : b.PolyWord fun i => (u i).val + n i * v i) : b.PolyWord v := by
  exact (h.div hn).congr fun i => by
    have p : 0 < n i := (u i).pos
    rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (u i).isLt,Nat.zero_add]

theorem Gen.fan (hn : b.PolyWord n)
    (make : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
        ∀ t : ∀ j, Fin (n (f j)), c.PolyWord (fun j => (t j).val) →
        Gen c (Rank.via x f) (fun j => y (f j) (t j)) (fun j => q (f j) (t j))) :
    Gen b x (sigRank y) (fun i => Plan.fan (q i)) := by
  have a : Test b (fun i => Plan.lengths (q i)) :=
    ⟨fun e t v => (make e t v).len⟩
  refine ⟨a.size hn,?_,?_⟩
  · intro κ c f e j v p
    let s k := Plan.lengths (q (f k))
    let t k := (s k).index ⟨j k,p k⟩
    have ht : c.PolyWord (fun k => (t k).val) :=
      (a.via e).index (draw e hn) (fun k => ⟨j k,p k⟩) v
    have offset := (a.via e).offset ht (fun k => (t k).isLt.le)
    have entry := make e t ht
    have seen (k) : (s k).valid (j k) (t k) := (s k).index_ok _
    have length (k) : j k - (s k).offset (t k) < (q (f k) (t k)).length := by
      have w : j k < (s k).offset (t k) + (q (f k) (t k)).length := (seen k).2
      have left := (seen k).1
      omega
    have run := entry.box (PolyReads.along c id) _ (v.sub offset) length
    refine (run.shift offset).congr ?_
    intro k
    simp only [Plan.fan,Sizes.flat,dite_eq_left (show j k < (Plan.lengths (q (f k))).size from p k)]
    rfl
  · intro κ c f e u v
    have ht := low (u:=fun j => (u j).1) (v:=fun j => y (f j) _ (u j).2) (draw e hn) v
    have hv := high (u:=fun j => (u j).1) (v:=fun j => y (f j) _ (u j).2) (draw e hn) v
    have offset := (a.via e).offset ht (fun k => (u k).1.isLt.le)
    have entry := make e (fun j => (u j).1) ht
    exact (entry.read (PolyReads.along c id) (fun j => (u j).2) hv).shift offset
end
end Sharp.Uniform

/-! # Numbering finite sets used in uniform program generation

Each set is numbered by a bijection with an initial segment, with a
polynomially computable length. A map need only be evaluated on valid
labels. Its inverses on the image can be found by bounded search.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {d : Bench mode μ} {f : κ → ι} {g : μ → κ}
  {X Y Z : ι → Type}

structure Space (b : Bench mode ι) (X : ι → Type) where
  n : ι → ℕ
  id : ∀ i, X i ≃ Fin (n i)
  size : b.PolyWord n

namespace Space

abbrev rank (x : Space b X) : Rank X := fun i p => (x.id i p).val

def via (x : Space b X) (e : c.PolyReads b f) : Space c (fun j => X (f j)) :=
  ⟨fun j => x.n (f j),fun j => x.id (f j),draw e x.size⟩

theorem card [∀ i, Fintype (X i)] (x : Space b X) (i : ι) : Fintype.card (X i) = x.n i :=
  (Fintype.card_congr (x.id i)).trans (Fintype.card_fin _)
variable {x : Space b X} {y : Space b Y}
  {u : ∀ i, X i} {v : ∀ i, Y i}

theorem eq {u' : ∀ i, X i} (hu : b.PolyWord fun i => x.rank i (u i)) (hv : b.PolyWord fun i => x.rank i (u' i)) :
    b.Decides (fun i => u i = u' i) := by
  exact (Decides.eq hu hv).of_iff fun i => by simp [rank,← Fin.ext_iff]

def fin {n : ι → ℕ} (h : b.PolyWord n) : Space b (fun i => Fin (n i)) :=
  ⟨n,fun _ => Equiv.refl _,h⟩

def fixed (X : Type) [Fintype X] : Space b (fun _ => X) :=
  ⟨fun _ => Fintype.card X, fun _ => Fintype.equivFin _, .wc _⟩

def unit : Space b (fun _ => Unit) := fixed _

def rename (x : Space b X) (τ : ∀ i, Y i ≃ X i) : Space b Y :=
  ⟨x.n,fun i => (τ i).trans (x.id i),x.size⟩

def prod (x : Space b X) (y : Space b Y) : Space b (fun i => X i × Y i) :=
  ⟨fun i => x.n i * y.n i,
    fun i => (Equiv.prodCongr (x.id i) (y.id i)).trans finProdFinEquiv,x.size.mul y.size⟩

theorem pair (hu : b.PolyWord fun i => x.rank i (u i)) (hv : b.PolyWord fun i => y.rank i (v i)) :
    b.PolyWord fun i => (x.prod y).rank i (u i,v i) :=
  hv.add (y.size.mul hu)

theorem fst {a : ∀ i, X i × Y i} (h : b.PolyWord fun i => (x.prod y).rank i (a i)) :
    b.PolyWord fun i => x.rank i (a i).1 :=
  high (u:=fun i => y.id i (a i).2) y.size h

theorem snd {a : ∀ i, X i × Y i} (h : b.PolyWord fun i => (x.prod y).rank i (a i)) :
    b.PolyWord fun i => y.rank i (a i).2 :=
  low (v:=fun i => x.rank i (a i).1) y.size h

theorem choice (x : Space b X) (u : ∀ i, X i)
    (test : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ v : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (v j)) →
        c.Decides fun j => v j = u (f j)) :
    b.PolyWord fun i => x.rank i (u i) := by
  let e := PolyReads.scan b x.n
  let v (j : During x.n) := (x.id j.i).symm ⟨j.j,j.hj⟩
  have eq (j : During x.n) : x.rank j.i (v j) = j.j := by simp [rank,v]
  refine uniqueWord x.size (fun i => (x.id i (u i)).isLt) ?_
  refine (test e v ((scanIndex x.size).congr fun i => (eq i).symm)).of_iff ?_
  intro i
  rw [← eq i,rank,Fin.ext_iff.symm,Equiv.apply_eq_iff_eq]
end Space

variable {x : Space b X} {y : Space b Y} {z : Space b Z}
  {F : ∀ i, X i → Y i} {G : ∀ i, Y i → Z i}

structure Func (x : Space b X) (y : Space b Y) (F : ∀ i, X i → Y i) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
      c.PolyWord fun j => y.rank (f j) (F (f j) (u j))

namespace Func

theorem via (h : Func x y F) (e : c.PolyReads b f) :
    Func (x.via e) (y.via e) (fun i => F (f i)) :=
  ⟨fun v => h.get (v.next e)⟩

theorem id (x : Space b X) : Func x x (fun _ => _root_.id) := ⟨fun _ _ v => v⟩

theorem comp (h : Func x y F) (j : Func y z G) :
    Func x z (fun i => G i ∘ F i) :=
  ⟨fun e u v => j.get e _ (h.get e u v)⟩

theorem pair {H : ∀ i, X i → Z i} (h : Func x y F) (j : Func x z H) :
    Func x (y.prod z) (fun i a => (F i a,H i a)) := by
  constructor
  intro κ c f e u v
  exact Space.pair (x:=y.via e) (y:=z.via e) (h.get e u v) (j.get e u v)

theorem fst (x : Space b X) (y : Space b Y) :
    Func (x.prod y) x (fun _ => Prod.fst) :=
  ⟨fun e u v => Space.fst (x:=x.via e) (y:=y.via e) (a:=u) v⟩

theorem snd (x : Space b X) (y : Space b Y) :
    Func (x.prod y) y (fun _ => Prod.snd) :=
  ⟨fun e u v => Space.snd (x:=x.via e) (y:=y.via e) (a:=u) v⟩

theorem inv {E : ∀ i, X i ≃ Y i} (h : Func x y (fun i => E i)) :
    Func y x (fun i => (E i).symm) := by
  constructor
  intro κ c f e u v
  refine (x.via e).choice (fun j => (E (f j)).symm (u j)) ?_
  intro μ d g t a w
  refine (Decides.eq (h.get (t.next e) a w) (draw t v)).of_iff ?_
  intro j
  exact (Equiv.eq_symm_apply _).trans ((y.id _).apply_eq_iff_eq.symm.trans Fin.ext_iff)
end Func
end
end Sharp.Uniform
