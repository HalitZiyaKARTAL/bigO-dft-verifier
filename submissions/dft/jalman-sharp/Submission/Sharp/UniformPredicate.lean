import Submission.Sharp.UniformSpace

set_option autoImplicit false

/-! # Numbering dependent disjoint unions without padding

Variable-size components occupy consecutive intervals. The first
component of an encoded label is found by searching the prefix sums,
and its second component is the remaining offset.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {X : ι → Type} {Y : ∀ i, X i → Type} {x : Space b X} {f : κ → ι}

structure Bundle (x : Space b X) (Y : ∀ i, X i → Type) where
  n : ∀ i, X i → ℕ
  id : ∀ i t, Y i t ≃ Fin (n i t)
  size : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ t : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (t j)) →
      c.PolyWord fun j => n (f j) (t j)

namespace Bundle
variable (d : Bundle x Y)

def item (e : c.PolyReads b f) (t : ∀ j, X (f j))
    (v : c.PolyWord (fun j => x.rank (f j) (t j))) :
    Space c (fun j => Y (f j) (t j)) :=
  ⟨_,fun j => d.id (f j) (t j),d.size e t v⟩

def via (e : c.PolyReads b f) :
    Bundle (x.via e) (fun j => Y (f j)) :=
  ⟨fun j => d.n (f j),fun j => d.id (f j),fun a => d.size (a.next e)⟩

def sizes (i : ι) : Sizes (x.n i) := fun k => d.n i ((x.id i).symm k)

theorem test : Test b d.sizes := by
  constructor
  intro κ c f e u v
  exact d.size e (fun j => (x.id (f j)).symm (u j)) (v.congr fun j => by simp [Space.rank])

@[simp] theorem length (i : ι) (t : X i) : d.sizes i (x.id i t) = d.n i t := by
  simp [sizes]

def addr (i : ι) (u : Σ t, Y i t) :=
  (d.sizes i).offset (x.rank i u.1) + (d.id i u.1 u.2).val

theorem valid (i : ι) (u : Σ t, Y i t) :
    (d.sizes i).valid (d.addr i u) (x.id i u.1) := by
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [length]
  exact Nat.add_lt_add_left (d.id i u.1 u.2).isLt _

def encode (i : ι) : (Σ t, Y i t) → Fin (d.sizes i).size :=
  fun u => ⟨d.addr i u,(d.valid i u).2.trans_le ((d.sizes i).end_le _)⟩

theorem inj (i : ι) : Function.Injective (d.encode i) := by
  rintro ⟨u,p⟩ ⟨v,q⟩ h
  have eq : d.addr i ⟨u,p⟩ = d.addr i ⟨v,q⟩ := congrArg Fin.val h
  have first : u = v := (x.id i).injective ((d.sizes i).unique _ _
    (d.valid i ⟨u,p⟩) (eq.symm ▸ d.valid i ⟨v,q⟩))
  subst v
  have second : p = q := (d.id i u).injective (Fin.ext (Nat.add_left_cancel eq))
  rw [second]

theorem surj (i : ι) : Function.Surjective (d.encode i) := by
  intro r
  let a := d.sizes i
  let u := (x.id i).symm (a.index r)
  have e : x.id i u = a.index r := by simp [u]
  have valid : a.valid r (x.id i u) := e.symm ▸ a.index_ok r
  have cap : r.val - a.offset (x.rank i u) < d.n i u := by
    rw [← d.length]
    unfold Space.rank
    have l := valid.1
    have h := valid.2
    change r.val - a.offset (x.id i u) < a (x.id i u)
    omega
  let v := (d.id i u).symm ⟨_,cap⟩
  refine ⟨⟨u,v⟩,Fin.ext ?_⟩
  change a.offset (x.rank i u) + (d.id i u v).val = r.val
  rw [show d.id i u v = ⟨_,cap⟩ from Equiv.apply_symm_apply ..]
  exact Nat.add_sub_of_le valid.1

def sig : Space b (fun i => Σ t, Y i t) :=
  ⟨_,fun i => Equiv.ofBijective (d.encode i) ⟨d.inj i,d.surj i⟩,d.test.size x.size⟩
variable {d} {u : ∀ i, X i} {v : ∀ i, Y i (u i)} {p : ∀ i, Σ t, Y i t}

theorem pair (hu : b.PolyWord fun i => x.rank i (u i))
    (hv : b.PolyWord fun i => (d.id i (u i) (v i)).val) :
    b.PolyWord fun i => d.sig.rank i ⟨u i,v i⟩ :=
  (d.test.offset hu fun i => (x.id i (u i)).isLt.le).add hv

theorem fst (h : b.PolyWord fun i => d.sig.rank i (p i)) :
    b.PolyWord fun i => x.rank i (p i).1 := by
  have v := d.test.index x.size (fun i => d.encode i (p i)) h
  exact v.congr fun i => congrArg Fin.val ((d.sizes i).unique _ _
    ((d.sizes i).index_ok _) (d.valid i (p i)))

theorem snd (h : b.PolyWord fun i => d.sig.rank i (p i)) :
    b.PolyWord fun i => (d.id i (p i).1 (p i).2).val := by
  have k := fst (d:=d) (p:=p) h
  exact (h.sub (d.test.offset k fun i => (x.id i (p i).1).isLt.le)).congr fun i =>
    Nat.add_sub_cancel_left ..
end Bundle
end
end Sharp.Uniform

/-! # Generating parallel programs on disjoint unions -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6000

namespace Plan
variable {n w : ℕ} {X I : Type} {Y : I → Type} (e : I ≃ Fin n) (q : ∀ i, Plan X (Y i))

def together : Plan X (Σ t, Y t) :=
  (fan (fun t => q (e.symm t))).post (Equiv.sigmaCongrLeft' e)

@[simp] theorem together_eval (v : X → ℂ) (p : Σ t, Y t) :
    (together e q).eval v p = (q p.1).eval v p.2 := by
  obtain ⟨⟨i,y⟩,rfl⟩ := (Equiv.sigmaCongrLeft (β:=Y) e.symm).surjective p
  rw [together,post_eval,Equiv.sigmaCongrLeft',Equiv.symm_apply_apply,fan_eval]
  rfl

@[simp] theorem together_price [Fintype I] : (together e q).price = ∑ i, (q i).price := by
  rw [together,post_price,fan_price]
  exact Equiv.sum_comp e.symm (fun t => (q t).price)

theorem Within.together {q : ∀ i, Plan X (Y i)} (h : ∀ i, (q i).Within w) :
    (together e q).Within w :=
  (Within.fan (fun i => h (e.symm i))).post _
end Plan

variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X I : ι → Type} {Y : ∀ i, I i → Type}
  {x : Space b X} {g : Space b I} {d : Bundle g Y}
  {q : ∀ i t, Plan (X i) (Y i t)}

theorem sigVal {X : Type} {Y : X → Type} {n : ℕ} (e : X ≃ Fin n)
    (y : ∀ t, Y t → ℕ) (p : Σ t, Y t) :
    let z := Equiv.sigmaCongrLeft' e p
    z.1.val + n * y (e.symm z.1) z.2 = (e p.1).val + n * y p.1 p.2 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (Equiv.sigmaCongrLeft (β:=Y) e.symm).surjective p
  rw [Equiv.sigmaCongrLeft',Equiv.symm_apply_apply]
  change i.val + n * y (e.symm i) u = (e (e.symm i)).val + n * y (e.symm i) u
  rw [Equiv.apply_symm_apply]

theorem Gen.together
    (make : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
      ∀ t : ∀ j, I (f j), ∀ h : c.PolyWord (fun j => g.rank (f j) (t j)),
        Gen c (Rank.via x.rank f) (d.item e t h).rank (fun j => q (f j) (t j))) :
    Gen b x.rank d.sig.rank (fun i => Plan.together (g.id i) (q i)) := by
  let l i (j : Fin (g.n i)) := (g.id i).symm j
  have go : Gen b x.rank (sigRank (n:=g.n) (Y:=fun i j => Y i (l i j))
      (fun i t u => (d.id i (l i t) u).val)) (fun i => Plan.fan (fun j => q i (l i j))) := by
    refine Gen.fan g.size ?_
    intro κ c f e t h
    exact make e (fun j => l (f j) (t j)) (h.congr fun j => by simp [Space.rank,l])
  refine go.post (fun i => Equiv.sigmaCongrLeft' (g.id i)) ?_
  intro κ c f e u v
  have k := Bundle.fst (d:=d.via e) (p:=u) v
  have s := Bundle.snd (d:=d.via e) (p:=u) v
  exact (k.add ((draw e g.size).mul s)).congr fun j =>
    (sigVal (g.id (f j)) (fun t p => (d.id (f j) t p).val) (u j)).symm
end
end Sharp.Uniform

/-! # A sequence of an arbitrary number of instruction blocks

Composition uses wiring only, including at a stage which changes a
small part of a much larger collection of labels. No stage is charged
for unchanged entries. -/
namespace Sharp.Uniform.Plan
open Finset
noncomputable section
set_option maxHeartbeats 550000
variable {n w : ℕ} {X : Type} (q : Fin n → Plan X X)

def first : ℕ → Plan X X
  | 0 => route some
  | j+1 => if h : j < n then (first j).chain (q ⟨j,h⟩) else first j

def series := first q n

@[simp] theorem first_length (j : ℕ) (hj : j ≤ n) :
    (first q j).length = (lengths q).offset j := by
  induction j with
  | zero => rw [Sizes.start]; rfl
  | succ j ih =>
    rw [first,dite_eq_left (show j < n from hj)]
    have u := (lengths q).step ⟨j,hj⟩
    exact ((congrArg (· + (q ⟨j,hj⟩).length) (ih (Nat.le_of_succ_le hj))).trans u.symm)

theorem series_length : (series q).length = (lengths q).size := first_length q n le_rfl

theorem first_agree {i j t : ℕ} (hi : i ≤ j) (hj : j ≤ n) (ht : t < (first q i).length) :
    (first q j).box t = (first q i).box t := by
  induction hi with
  | refl => rfl
  | @step j h ih =>
    have le : (first q i).length ≤ (first q j).length := by
      rw [first_length q _ (Nat.le_trans h (Nat.le_of_succ_le hj)),first_length q _ (Nat.le_of_succ_le hj)]
      exact (lengths q).mono h
    rw [first,dite_eq_left (show j < n from hj)]
    simp only [chain,ite_eq_left (ht.trans_le le),ih (Nat.le_of_succ_le hj)]

theorem series_box (i : Fin n) {j : ℕ} (hj : j < (q i).length) :
    (series q).box ((lengths q).offset i+j) =
      ((q i).box j).place ((lengths q).offset i) (first q i).read := by
  have le : (lengths q).offset i+j < (first q (i.val+1)).length := by
    rw [first_length q _ i.isLt,Sizes.step]
    exact Nat.add_lt_add_left hj _
  rw [series,first_agree q i.isLt le_rfl le,first,dite_eq_left i.isLt]
  rw [← first_length q _ i.isLt.le]
  exact (chain_end ..).eq j hj

@[simp] theorem first_initial (v : X → ℂ) : (first q 0).eval v = v := by
  funext i
  simp only [first,route_eval,Option.elim_some]

@[simp] theorem first_step (v : X → ℂ) (i : Fin n) :
    (first q (i.val+1)).eval v = (q i).eval ((first q i).eval v) := by
  rw [first,dite_eq_left i.isLt,chain_eval]

@[simp] theorem series_price : (series q).price = ∑ i, (q i).price := by
  let f : Sizes n := fun i => (q i).price
  suffices ∀ j, j ≤ n → (first q j).price = f.offset j from
    (this n le_rfl).trans f.total
  intro j
  induction j with
  | zero => intro _; simp [first]
  | succ j ih =>
    intro h
    rw [first,dite_eq_left (show j < n from h),chain_price,ih (Nat.le_of_succ_le h)]
    exact (f.step ⟨j,h⟩).symm

theorem Within.series {q : Fin n → Plan X X} (h : ∀ i, (q i).Within w) :
    (series q).Within w := by
  suffices ∀ j, j ≤ n → (first q j).Within w from this n le_rfl
  intro j
  induction j with
  | zero => intro _; exact route_within _ _
  | succ j ih =>
    intro hl
    rw [first,dite_eq_left (show j < n from hl)]
    exact (ih (Nat.le_of_succ_le hl)).chain (h _)
end
end Sharp.Uniform.Plan

/-! # Recording and reading arrays of references

Only the output wiring is needed when generating a later stage.
Both fields of a reference remain polynomial in the setup size. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 700000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {X : ι → Type} {f : κ → ι}

abbrev archiveTy := a (p w w)

namespace Space
variable (x : Space b X) (l : ∀ i, X i → Ref (X i))

def record (i : ι) (r : ℕ) : ℕ × ℕ :=
  if h : r < x.n i then
    let a := l i ((x.id i).symm ⟨r,h⟩)
    (a.tag,a.mark (x.rank i))
  else (0,0)

def archive (i : ι) := Tape.tab (x.n i) (x.record l i)

theorem record_rank (i : ι) (u : X i) :
    x.record l i (x.rank i u) = ((l i u).tag,(l i u).mark (x.rank i)) := by
  simp only [record,rank,dite_eq_left (x.id i u).isLt,Fin.eta,Equiv.symm_apply_apply]

theorem store (h : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
      Mark c (Rank.via x.rank f) (fun j => l (f j) (u j))) :
    b.Computes archiveTy (x.archive l) := by
  refine tab (t:=p w w) x.size (x.record l) ?_
  let e := PolyReads.scan b x.n
  let u (j : During x.n) := (x.id j.i).symm ⟨j.j,j.hj⟩
  have eq (j : During x.n) : x.rank j.i (u j) = j.j := by simp [rank,u]
  have p := h e u ((scanIndex x.size).congr fun i => (eq i).symm)
  exact (p.tag.dry.pair p.line.dry).congr fun j =>
    ((congrArg (x.record l j.i) (eq j).symm).trans (x.record_rank l j.i (u j))).symm
variable {x l}

theorem recover (store : b.Computes archiveTy (x.archive l))
    {T L : ι → ℕ} (t : Small b.size T) (cap : Small b.size L)
    (ht : ∀ i u, (l i u).tag ≤ T i)
    (hl : ∀ i u, (l i u).mark (x.rank i) ≤ L i)
    (e : c.PolyReads b f) (u : ∀ j, X (f j))
    (hu : c.PolyWord (fun j => x.rank (f j) (u j))) :
    Mark c (Rank.via x.rank f) (fun j => l (f j) (u j)) := by
  have z := (Can.pick (t:=p w w) (n:=fun j => x.n (f j))
    (fun j => x.record l (f j)) (pull e store) hu.dry
    (fun j => (x.id (f j) (u j)).isLt)).congr (fun j => x.record_rank l _ _)
  exact ⟨⟨z.fst,((t.reindex f).trans e.size).mono fun j => ht _ _⟩,
    ⟨z.snd,((cap.reindex f).trans e.size).mono fun j => hl _ _⟩⟩
end Space

theorem tag_le {X : Type} (q : Plan X X) (u : X) :
    (q.read u).tag ≤ q.length + 1 := by
  have e := q.ends u
  cases p : q.read u with
  | blank => exact Nat.zero_le _
  | input => exact Nat.succ_pos _
  | out i l =>
    rw [p] at e
    exact Nat.succ_le_succ e

theorem line_le {X : Type} {n m : ℕ} (q : Fin n → Plan X X) (x : X → ℕ)
    (h : ∀ u, x u ≤ m) (g : ∀ i u, ((q i).read u).mark x ≤ m)
    (t : ℕ) (u : X) : ((Plan.first q t).read u).mark x ≤ m := by
  induction t generalizing u with
  | zero => exact h _
  | succ j ih =>
    rw [Plan.first]
    split
    next p =>
      have a := g ⟨j,p⟩ u
      simp only [Plan.chain]
      cases e : (q ⟨j,p⟩).read u with
      | blank => exact Nat.zero_le _
      | input v => exact ih v
      | out i r => rw [e] at a; exact a
    exact ih _
end
end Sharp.Uniform

/-! # Computing the wiring of a prefix of stages -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Plan (first lengths)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {X : ι → Type} {n t : ι → ℕ} {f : κ → ι}

structure Stages (x : Space b X) (q : ∀ i, Fin (n i) → Plan (X i) (X i)) : Prop where
  count : b.PolyWord n
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ j : ∀ k, Fin (n (f k)), c.PolyWord (fun k => (j k).val) →
      Gen c (Rank.via x.rank f) (Rank.via x.rank f) (fun k => q (f k) (j k))

namespace Stages
variable {x : Space b X} {q : ∀ i, Fin (n i) → Plan (X i) (X i)}

theorem via (a : Stages x q) (e : c.PolyReads b f) :
    Stages (x.via e) (fun j => q (f j)) :=
  ⟨draw e a.count,fun v => a.get (v.next e)⟩

theorem lengths_test (a : Stages x q) : Test b (fun i => lengths (q i)) :=
  ⟨fun e j v => (a.get e j v).len⟩

theorem sizes (a : Stages x q) (ht : b.PolyWord t) (bound : ∀ i, t i ≤ n i) :
    b.PolyWord fun i => (first (q i) (t i)).length :=
  (a.lengths_test.offset ht bound).congr fun i => (Plan.first_length _ _ (bound i)).symm

theorem bounds (a : Stages x q) :
    ∃ L, Small b.size L ∧ ∀ i t u,
      ((first (q i) t).read u).mark (x.rank i) ≤ L i := by
  let e := PolyReads.scan b n
  let v (i : During n) := x.n i.i
  let w := PolyReads.scan (b.scan n) v
  let j (i : During n) : Fin (n i.i) := ⟨i.j,i.hj⟩
  let u (i : During v) := (x.id i.i.i).symm ⟨i.j,i.hj⟩
  have g := a.get e j (scanIndex a.count)
  have r := g.read w u ((scanIndex (draw e x.size)).congr fun i => by simp [u,Space.rank,Rank.via])
  obtain ⟨d,h⟩ := r.line.small
  refine ⟨_,x.size.small.add (Small.poly b.size d),fun i t u₀ => line_le _ _
    (fun z => (x.id i z).isLt.le.trans (Nat.le_add_right ..)) ?_ _ _⟩
  intro k y
  let p : During n := ⟨i,k,k.isLt⟩
  let z : During v := ⟨p,x.rank i y,(x.id i y).isLt⟩
  have got := h z
  change ((q i k).read ((x.id i).symm (x.id i y))).mark (x.rank i) ≤ (b.size i+2)^d at got
  rw [Equiv.symm_apply_apply] at got
  exact got.trans (Nat.le_add_left ..)

def saved (x : Space b X) (q : ∀ i, Fin (n i) → Plan (X i) (X i)) (i : ι) (j : ℕ) :=
  x.archive (fun i => (first (q i) j).read) i

theorem step (a : Stages x q) (t : ι → ℕ) (v : b.PolyWord t) (inside : ∀ i, t i < n i)
    (prev : b.Computes archiveTy fun i => saved x q i (t i)) :
    b.Computes archiveTy fun i => saved x q i (t i + 1) := by
  let j i : Fin (n i) := ⟨t i,inside i⟩
  let old i := (first (q i) (t i)).read
  have size := a.sizes v (fun i => (inside i).le)
  obtain ⟨L,cap,bound⟩ := a.bounds
  have next := a.get (PolyReads.along b id) j v
  refine x.store (fun i => (first (q i) (t i+1)).read) ?_
  intro κ c f e u hv
  have input := next.read e u hv
  refine (input.place (draw e size) (fun i => old (f i)) ?_).congr ?_
  · intro μ d g w y val
    exact Space.recover (x:=x) (l:=old) prev (size.small.add (.const _ 1)) cap
      (fun _ _ => tag_le ..) (fun i z => bound i _ z) (w.next e) y val
  · intro k
    rw [first,dite_eq_left (inside _)]
    rfl

theorem store (a : Stages x q) (ht : b.PolyWord t) (bound : ∀ i, t i ≤ n i) :
    b.Computes archiveTy fun i => saved x q i (t i) := by
  refine loop (t:=archiveTy) ht (saved x q) ?_ ?_
  · exact x.store (fun i => (first (q i) 0).read) (fun _ _ v => Mark.input v)
  let e := PolyReads.climbs (t:=archiveTy) b t (saved x q)
  exact (a.via e).step During.j (climbIndex (t:=archiveTy) ht (saved x q))
    (fun i => i.hj.trans_le (bound _)) (PolyMoves.token (t:=archiveTy) b t b.size (saved x q))

theorem read (a : Stages x q) (ht : b.PolyWord t) (bound : ∀ i, t i ≤ n i)
    (u : ∀ i, X i) (v : b.PolyWord (fun i => x.rank i (u i))) :
    Mark b x.rank (fun i => (first (q i) (t i)).read (u i)) := by
  obtain ⟨L,cap,len⟩ := a.bounds
  exact Space.recover (x:=x) (l:=fun i => (first (q i) (t i)).read)
    (a.store ht bound) ((a.sizes ht bound).small.add (.const _ 1)) cap
      (fun _ _ => tag_le ..) (fun i z => len i _ z) (PolyReads.along b id) u v
end Stages
end
end Sharp.Uniform

/-! # Polynomial generation of a variable-length serial program -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Plan (first lengths series)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
  {X : ι → Type} {n : ι → ℕ} {x : Space b X}
  {q : ∀ i, Fin (n i) → Plan (X i) (X i)}

theorem Stages.gen (a : Stages x q) :
    Gen b x.rank x.rank (fun i => series (q i)) := by
  refine ⟨a.sizes a.count (fun _ => le_rfl),?_,?_⟩
  · intro κ c f e j v p
    let s k := lengths (q (f k))
    have l (k) : j k < (s k).size := (p k).trans_eq (Plan.series_length _)
    let t k := (s k).index ⟨j k,l k⟩
    have ht : c.PolyWord (fun k => (t k).val) :=
      (a.lengths_test.via e).index (draw e a.count) (fun k => ⟨j k,l k⟩) v
    have offset := (a.lengths_test.via e).offset ht (fun k => (t k).isLt.le)
    have entry := a.get e t ht
    have seen (k) : (s k).valid (j k) (t k) := (s k).index_ok _
    have length (k) : j k - (s k).offset (t k) < (q (f k) (t k)).length := by
      have w : j k < (s k).offset (t k) + (q (f k) (t k)).length := (seen k).2
      have := (seen k).1
      omega
    have run := entry.box (PolyReads.along c id) _ (v.sub offset) length
    refine (run.place offset (fun k => (first (q (f k)) (t k)).read) ?_).congr ?_
    · intro μ d g h u w
      exact (a.via (h.next e)).read (draw h ht) (fun k => (t (g k)).isLt.le) u w
    · intro k
      have eq := Plan.series_box (q (f k)) (t k) (length k)
      rw [Nat.add_sub_of_le (seen k).1] at eq
      exact eq.symm
  · intro κ c f e u h
    exact (a.via e).read (draw e a.count) (fun _ => le_rfl) u h
end
end Sharp.Uniform

/-! # Uniform realization with explicit price and Walsh width

The proof object records all the conditions on the instruction arrays.
The price counts every matrix row charged by the interpreter. Unchanged
wires and reindexings are free here since they compile away in setup.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

abbrev Transfer (X Y : Type) := (X → ℂ) → Y → ℂ
abbrev Transform {ι : Type} (X Y : ι → Type) := ∀ i, Transfer (X i) (Y i)
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {X Y Z : ι → Type} {f : κ → ι}

def Does (x : Space b X) (y : Space b Y) (d : ι → ℕ) (T : Transform X Y) (W : ι → ℕ) : Prop :=
  ∃ q : ∀ i, Plan (X i) (Y i), Gen b x.rank y.rank q ∧ ∀ i,
    (q i).eval = T i ∧ (q i).Within (d i) ∧ (q i).price ≤ W i
variable {x : Space b X} {y : Space b Y} {z : Space b Z} {d W V : ι → ℕ} {T : Transform X Y}
    {U : Transform Y Z}

namespace Does

theorem via (h : Does x y d T W) (e : c.PolyReads b f) :
    Does (x.via e) (y.via e) (d ∘ f) (fun j => T (f j)) (W ∘ f) := by
  obtain ⟨q,g,t⟩ := h
  exact ⟨_,g.via e,fun j => t (f j)⟩

theorem congr {T' : Transform X Y} (h : Does x y d T W) (eq : ∀ i, T i = T' i) :
    Does x y d T' W := (funext eq : T = T') ▸ h

theorem mono (h : Does x y d T W) (le : ∀ i, W i ≤ V i) : Does x y d T V := by
  obtain ⟨q,g,t⟩ := h
  exact ⟨q,g,fun i => ⟨(t i).1,(t i).2.1,(t i).2.2.trans (le i)⟩⟩

theorem seq (h : Does x y d T W) (u : Does y z d U V) :
    Does x z d (fun i => U i ∘ T i) (fun i => W i + V i) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,g⟩ := u
  refine ⟨_,hp.chain hq,fun i => ⟨?_,(e i).2.1.chain (g i).2.1,?_⟩⟩
  · funext v
    rw [Plan.chain_eval,(e i).1,(g i).1]
    rfl
  · rw [Plan.chain_price]
    exact Nat.add_le_add (e i).2.2 (g i).2.2

theorem post (h : Does x y d T W) {F : ∀ i, Z i → Y i} (u : Func z y F) :
    Does x z d (fun i v => T i v ∘ F i) W := by
  obtain ⟨q,g,t⟩ := h
  refine ⟨_,g.post F u.get,fun i => ⟨?_,(t i).2.1.post _,?_⟩⟩
  · funext v z
    rw [Plan.post_eval,(t i).1]
    rfl
  · rw [Plan.post_price]
    exact (t i).2.2

theorem pre (h : Does x y d T W) {F : ∀ i, X i → Z i} (u : Func x z F) :
    Does z y d (fun i v => T i (v ∘ F i)) W := by
  obtain ⟨q,g,t⟩ := h
  refine ⟨_,g.pre F u.get,fun i => ⟨?_,(t i).2.1.pre _,?_⟩⟩
  · funext v
    rw [Plan.pre_eval,(t i).1]
  · rw [Plan.pre_price]
    exact (t i).2.2

theorem wire {F : ∀ i, Y i → X i} (u : Func y x F) : Does x y d (fun i v => v ∘ F i) W := by
  refine ⟨_,Gen.route (fun i => some ∘ F i) (fun e v h => Mark.input (u.get e v h)),
    fun i => ⟨?_,Plan.route_within _ _,?_⟩⟩
  · funext v z
    rw [Plan.route_eval]
    rfl
  · rw [Plan.route_price]
    exact Nat.zero_le _

theorem id (x : Space b X) : Does x x d (fun _ => _root_.id) W :=
  wire (Func.id x)

theorem zero (x : Space b X) (y : Space b Y) : Does x y d (fun _ _ _ => 0) W := by
  refine ⟨_,Gen.route (fun _ _ => none) (fun _ _ _ => Mark.blank),
    fun _ => ⟨?_,Plan.route_within _ _,?_⟩⟩
  · funext v z; rw [Plan.route_eval]; rfl
  · rw [Plan.route_price]; exact Nat.zero_le _
end Does
end
end Sharp.Uniform

/-! # Scanning a finite label type

The setup bench is augmented by one input label, encoded using the
given numbering. A single uniform program on this bench suffices to
construct all components of a disjoint union.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
  {X I : ι → Type} {Y : ∀ i, I i → Type} {x : Space b X} {g : Space b I}
  {f : κ → ι}

namespace Space
variable (g : Space b I)

def scan : Bench mode (Σ i, I i) :=
  ⟨fun z => b.size z.1,p b.tray w,fun z => (b.env z.1,g.rank z.1 z.2)⟩

theorem base : g.scan.PolyReads b Sigma.fst := ⟨Can.first,Small.self _⟩

theorem token : g.scan.PolyWord (fun z => g.rank z.1 z.2) :=
  ⟨Can.second,(g.size.small.reindex Sigma.fst).mono fun _j => (g.id _ _).isLt.le⟩

theorem select (e : c.PolyReads b f) (t : ∀ j, I (f j))
    (v : c.PolyWord fun j => g.rank (f j) (t j)) :
    c.PolyReads g.scan (fun j => ⟨f j,t j⟩) :=
  ⟨e.whtInputs.pair v.dry,e.size⟩

theorem sum [∀ i, Fintype (I i)] {v : ∀ i, I i → ℕ}
    (h : g.scan.PolyWord fun j => v j.1 j.2) :
    b.PolyWord fun i => ∑ k, v i k := by
  let e := PolyReads.scan b g.n
  let u (j : During g.n) := (g.id j.i).symm ⟨j.j,j.hj⟩
  have m := g.select e u ((scanIndex g.size).congr fun i => by simp [u,rank])
  let f i : Sizes (g.n i) := fun k => v i ((g.id i).symm k)
  refine (sumWords g.size (fun i => (f i).width) ?_).congr ?_
  · exact (draw m h).congr fun j => by rw [Sizes.width,dite_eq_left j.hj]
  · intro i
    exact ((f i).total).trans (Equiv.sum_comp (g.id i).symm (v i))
end Space

def Bundle.scan (a : Bundle g Y) : Space g.scan (fun j => Y j.1 j.2) :=
  a.item g.base Sigma.snd g.token

theorem Does.together [∀ i, Fintype (I i)] {a : Bundle g Y}
    {d : ι → ℕ} {T : ∀ i t, Transfer (X i) (Y i t)} {W : ∀ i, I i → ℕ}
    (h : Does (x.via g.base) a.scan (fun j => d j.1) (fun j => T j.1 j.2)
      (fun j => W j.1 j.2)) :
    Does x a.sig d (fun i v p => T i p.1 v p.2) (fun i => ∑ t, W i t) := by
  obtain ⟨q,u,h⟩ := h
  let r (i) (t : I i) := q ⟨i,t⟩
  refine ⟨_,Gen.together (q:=r) (fun e t v => u.via (g.select e t v)),?_⟩
  intro i
  refine ⟨?_,Plan.Within.together _ (fun t => (h ⟨i,t⟩).2.1),?_⟩
  · funext v p
    rw [Plan.together_eval]
    exact congrFun (congrFun (h ⟨i,p.1⟩).1 v) p.2
  · rw [Plan.together_price]
    exact Finset.sum_le_sum fun k _ => (h ⟨i,k⟩).2.2

theorem Does.collect [∀ i, Fintype (I i)]
    {d : ι → ℕ} {T : ∀ i, Transfer (X i) (I i)} {W : ∀ i, I i → ℕ}
    (h : Does (x.via g.base) Space.unit (fun j => d j.1)
      (fun j v _ => T j.1 v j.2) (fun j => W j.1 j.2)) :
    Does x g d T (fun i => ∑ t, W i t) := by
  let unit : Space b (fun _ => Unit) := Space.unit
  let a : Bundle g (fun _ _ => Unit) :=
    ⟨fun i _ => unit.n i,fun i _ => unit.id i,fun e _ _ => draw e unit.size⟩
  have go := Does.together (x:=x) (a:=a) (W:=W) (d:=d) (T:=fun i t v _ => T i v t) h
  have take : Func g a.sig (fun _ t => ⟨t,()⟩) := by
    constructor
    intro κ c f e u v
    exact Bundle.pair (d:=a.via e) (v:=fun _ => ()) v
      (.wc ((Fintype.equivFin Unit) ()).val)
  exact go.post take
end
end Sharp.Uniform

/-! # Deciding predicates on a finite space -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 5500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {X : ι → Type}
    {x : Space b X} {f : κ → ι} {P Q : ∀ i, X i → Prop}

structure Pred (x : Space b X) (P : ∀ i, X i → Prop) : Prop where
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ u : ∀ j, X (f j), c.PolyWord (fun j => x.rank (f j) (u j)) →
      c.Decides fun j => P (f j) (u j)

namespace Pred

theorem via (h : Pred x P) (e : c.PolyReads b f) :
    Pred (x.via e) (fun j => P (f j)) :=
  ⟨fun v => h.get (v.next e)⟩

theorem ofScan (h : x.scan.Decides fun j => P j.1 j.2) : Pred x P :=
  ⟨fun e u v => decidesVia h (x.select e u v)⟩

theorem scan (h : Pred x P) : x.scan.Decides fun j => P j.1 j.2 :=
  h.get x.base _ x.token

theorem neg (h : Pred x P) : Pred x (fun i u => ¬P i u) :=
  ⟨fun e u v => (h.get e u v).neg⟩

theorem both (h : Pred x P) (j : Pred x Q) : Pred x (fun i u => P i u ∧ Q i u) :=
  ⟨fun e u v => (h.get e u v).both (j.get e u v)⟩

theorem of_iff (h : Pred x P) (e : ∀ i u, Q i u ↔ P i u) : Pred x Q :=
  ⟨fun a u v => (h.get a u v).of_iff fun _j => e _ _⟩

theorem either (h : Pred x P) (j : Pred x Q) : Pred x (fun i u => P i u ∨ Q i u) :=
  (h.neg.both j.neg).neg.of_iff fun _ _ => by tauto

theorem all (h : Pred x P) : b.Decides fun i => ∀ u, P i u := by
  let g i (j : ℕ) := ∀ p : j < x.n i, P i ((x.id i).symm ⟨j,p⟩)
  let e := PolyReads.scan b x.n
  let u (j : During x.n) := (x.id j.i).symm ⟨j.j,j.hj⟩
  have d := h.get e u ((scanIndex x.size).congr fun j => by simp [Space.rank,u])
  refine (Ram.polyAll (P:=g) x.size (d.of_iff fun j => ⟨fun t => t j.hj,fun t _ => t⟩)).of_iff ?_
  intro i
  refine ⟨fun a _ _ _ => a _,fun a v => ?_⟩
  simpa only [Fin.eta,Equiv.symm_apply_apply] using a (x.id i v).val (x.id _ _).isLt (x.id _ _).isLt

theorem some (h : Pred x P) : b.Decides fun i => ∃ u, P i u :=
  h.neg.all.neg.of_iff fun _ => by simp

theorem card [∀ i, Fintype (X i)] [∀ i, DecidablePred (P i)] (h : Pred x P) :
    b.PolyWord fun i => (Finset.univ.filter (P i)).card := by
  refine (x.sum (v:=fun i u => if P i u then 1 else 0)
    (iteN h.scan (.wc 1) (.wc 0))).congr fun i => ?_
  simp

theorem find (h : Pred x P) {u : ∀ i, X i} (s : ∀ i, P i (u i))
    (e : ∀ i v, P i v → v = u i) :
    b.PolyWord fun i => x.rank i (u i) := by
  refine x.choice u ?_
  intro κ c f a v w
  exact (h.get a v w).of_iff fun j => ⟨fun g => g.symm ▸ s _,e _ _⟩
end Pred
end
end Sharp.Uniform
