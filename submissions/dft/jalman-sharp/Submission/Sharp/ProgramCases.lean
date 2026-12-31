import Submission.Sharp.ProgramNumbers
import Submission.Sharp.ProgramSearch
import Submission.Sharp.UniformProgramTop

set_option autoImplicit false

set_option maxRecDepth 7200

/-! # Enumerating compressed labels by their ancestor counts -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open Abel.Moment (BitSet)
open scoped Classical
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 540
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l k n : ι → ℕ}

attribute [local irreducible] digit rounds count

theorem count_image {n r : ℕ} (s : BitSet n) :
    ((numbers s).image (fun x => x/r)).card =
      (univ.filter (fun y : Fin n => ∃ i, i ∈ s ∧ i.val / r = y.val)).card := by
  rw [←number_card]
  congr 1
  ext j
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨i,v,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨_,(Nat.div_le_self _ _).trans_lt i.isLt⟩,
      mem_filter.mpr ⟨mem_univ _,i,v,rfl⟩,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨_,i,v,e⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨_,(number_mem s i).mpr v,e⟩

theorem card_image_word {u : b.PolyWord n} {s : ∀ i, BitSet (n i)} (a : Mask (Space.fin u) s)
    (r : b.PolyWord k) :
    b.PolyWord (fun i => ((numbers (s i)).image (fun j => j/k i)).card) := by
  let P i (y : Fin (n i)) := ∃ v, v ∈ s i ∧ v.val / k i = y.val
  have h : Pred (Space.fin u) P := by
    constructor
    intro κ c f e y w
    refine Pred.some (x:=Space.fin (draw e u)) (P:=fun i v =>
      v ∈ s (f i) ∧ v.val / k (f i) = (y i).val) ?_
    constructor
    intro μ d g t v z
    exact (Pred.get a (t.next e) v z).both
      (Decides.eq (z.div (draw (t.next e) r)) (draw t w))
  exact h.card.congr fun _ => (count_image _).symm

structure Depth (b : Bench mode ι) (q l : ι → ℕ) : Prop extends Allow b q where
  level : b.PolyWord l
  le : ∀ i, l i ≤ rounds (q i)

namespace Depth
variable (t : Depth b q l)

include t

theorem via (e : c.PolyReads b f) :
    Depth c (fun j => q (f j)) (fun j => l (f j)) :=
  ⟨t.toAllow.via e,draw e t.level,fun _ => t.le _⟩

theorem next (u : ∀ i, l i < rounds (q i)) :
    Depth b q (fun i => l i+1) :=
  ⟨t.toAllow,t.level.add (.wc 1),u⟩

theorem short (i) : l i ≤ q i := (t.le i).trans (t.rounds_le i)

theorem scale : b.PolyWord (fun i => digit^(l i)) := t.power t.level t.short

theorem length : b.PolyWord (fun i => size (q i) (l i)) := t.word.mul t.scale

theorem room : Small b.size (fun i => 2^size (q i) (l i)) := t.by_depth t.short

def sites : Space b (fun i => Fin (size (q i) (l i))) := Space.fin t.length
def masks : Space b (fun i => Leaves (q i) (l i)) := t.sites.sets t.room

theorem ancestors {s : ∀ i, Leaves (q i) (l i)} (a : Mask t.sites s) :
    b.PolyWord (fun i => weight (l i) (numbers (s i))) := by
  let y := Space.fin (t.level.add (.wc 1))
  have p : y.scan.PolyWord fun j => digit^j.2.val :=
    (t.via y.base).power y.token (fun j => (Nat.le_of_lt_succ j.2.isLt).trans (t.short _))
  let v i (j : Fin (l i+1)) :=
    ((numbers (s i)).image (fun x => x/digit^j.val)).card
  refine (y.sum (v:=v) (card_image_word (u:=draw y.base t.length) (a.via y.base) p)).congr ?_
  intro i
  rw [weight_eq,sum_range]

theorem ok : Pred t.masks (fun i => valid (q i) (l i)) := by
  constructor
  intro κ c f e a y
  have h : Mask (t.via e).sites a :=
    Mask.fromRank (x:=(t.via e).sites) (cap:=(t.via e).room) y
  have v := draw e t.word
  have small := Decides.le ((t.via e).ancestors h) ((WordIn.wc 4).mul v)
  have u := Decides.le h.card v
  have root := Decides.eq (draw e t.level) (.wc 0)
  have full : c.Decides (fun i => a i = univ) :=
    Space.eq (x:=(t.via e).masks) (u:=a) (u':=fun _ => univ) y
      ((Mask.univ _).rank (t.via e).room)
  exact small.both (u.both ((root.both full.neg).neg.of_iff fun _ => by tauto))

def leaves : Space b (fun i => Leaf (q i) (l i)) := t.ok.sub

theorem unpack {s : ∀ i, Leaf (q i) (l i)}
    (h : b.PolyWord fun i => t.leaves.rank i (s i)) : Mask t.sites (fun i => (s i).val) :=
  Mask.fromRank (cap:=t.room) (t.ok.forget.get (PolyReads.along b id) s h)
end Depth
end
end Sharp.Uniform.Zed.Tree

/-! # Testing a proposed split without enumerating all histories -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open Abel.Moment (BitSet)
open scoped Classical
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 540
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l k n : ι → ℕ}

attribute [local irreducible] digit rounds count

theorem pos_count {n : ℕ} (s : BitSet n) (r : ℕ) :
    position (numbers s) r = (univ.filter fun i => i ∈ s ∧ i.val < r).card := by
  unfold position
  rw [←number_card]
  congr 1
  ext i
  constructor
  · intro h
    obtain ⟨v,e⟩ := mem_filter.mp h
    obtain ⟨i,u,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u,e⟩,rfl⟩
  · intro h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    obtain ⟨_,v,e⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨(number_mem s i).mpr v,e⟩

theorem pos_word {h : b.PolyWord n} {s : ∀ i, BitSet (n i)} (a : Mask (Space.fin h) s)
    (u : b.PolyWord k) :
    b.PolyWord (fun i => position (numbers (s i)) (k i)) := by
  have v : Pred (Space.fin h) (fun i j => j.val < k i) :=
    ⟨fun e _ w => Decides.lt w (draw e u)⟩
  exact ((Pred.both a v).card).congr fun _ => (pos_count _ _).symm

namespace Depth
variable {t : Depth b q l} {s : ∀ i, Leaf (q i) (l i)}

theorem box_test (h : Mask t.sites (fun i => (s i).val)) {u : ∀ i, Fin (q i)}
    (p : b.PolyWord fun i => (u i).val) :
    Pred t.sites (fun i j => j.val ∈ box (s i) (u i)) := by
  constructor
  intro κ c f e j w
  have a := h.via e
  have g := pos_word (h:=draw e t.length) a w
  exact ((a.mem (u:=j) w).both (Decides.eq g (draw e p))).of_iff fun _ => by
    rw [box,mem_filter,number_mem]
    rfl

theorem take_test (h : Mask t.sites (fun i => (s i).val)) {z : ∀ i, BitSet (q i)}
    (a : Mask (Space.fin t.word) z) :
    Pred t.sites (fun i j => j.val ∈ take (s i) (z i)) := by
  constructor
  intro κ c f e j w
  have g : Pred (Space.fin (draw e t.word)) (fun i k =>
      k ∈ z (f i) ∧ (j i).val ∈ box (s (f i)) k) := by
    constructor
    intro μ d p v k y
    let q := v.next e
    exact (Pred.get a q k y).both
      ((box_test (t:=t.via q) (s:=fun i => s (f (p i))) (h.via q) (u:=k) y).get
        (PolyReads.along d id) (fun i => j (p i)) (draw v w))
  exact g.some.of_iff fun _ => mem_biUnion

theorem fits_test (u : ∀ i, l i < rounds (q i))
    (h : Mask t.sites (fun i => (s i).val)) {z : ∀ i, BitSet (q i)}
    (a : Mask (Space.fin t.word) z) :
    Pred ((t.next u).leaves.prod (t.next u).leaves) (fun i => Fits (s i) (z i)) := by
  constructor
  intro κ c f e p w
  let r := (t.next u).via e
  have x := r.unpack (s:=fun i => (p i).1)
    (Space.fst (x:=r.leaves) (y:=r.leaves) (a:=p) w)
  have y := r.unpack (s:=fun i => (p i).2)
    (Space.snd (x:=r.leaves) (y:=r.leaves) (a:=p) w)
  have g := take_test (t:=t) (s:=s) h a
  have ok : Pred r.sites (fun i j => ¬(j ∈ (p i).1.val ∧ j ∈ (p i).2.val) ∧
      ((j ∈ (p i).1.val ∨ j ∈ (p i).2.val) ↔ parent j.val ∈ take (s (f i)) (z (f i)))) := by
    constructor
    intro μ d b' v j k
    have p := Pred.get x v j k
    have p' := Pred.get y v j k
    have k' : d.PolyWord fun i => (j i).val := k
    have r := g.get (v.next e) (fun i => ancestor (j i)) (k'.div (.wc digit))
    exact ((p.both p').neg.both
      ((((p.neg.both p'.neg).neg.both r.neg).neg).both
       ((p.neg.both p'.neg).both r).neg)).of_iff fun _ => by
        unfold ancestor
        dsimp only
        tauto
  exact ok.all.of_iff fun _ => fits_iff _ _ _
end Depth
end
end Sharp.Uniform.Zed.Tree

/-! # A uniform table of balanced descendants for each parent and erasure mask -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch

open scoped Classical
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 540
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l k : ι → ℕ}

attribute [local irreducible] digit rounds count
open Abel.Moment (cutoff)
open TinySearch (At pick)

theorem low_test {w : b.PolyWord q} {z : ∀ i, Low (q i)}
    (a : Mask (Space.fin w) (fun i => (z i).1))
    (d : Mask (Space.fin w) (fun i => (z i).2)) :
    b.Decides fun i => (z i).1.card ≤ cutoff (q i) ∧ (z i).2 ⊆ (z i).1 :=
  (Decides.le a.card (w.div (.wc (2^32)))).both
    ((Decides.eq (d.diff a).card (.wc 0)).of_iff fun _ => by rw [card_eq_zero,sdiff_eq_empty_iff_subset])

theorem retained_mask {w : b.PolyWord q} {z : ∀ i, Low (q i)}
    (a : Mask (Space.fin w) (fun i => (z i).1))
    (d : Mask (Space.fin w) (fun i => (z i).2)) :
    Mask (Space.fin w) (fun i => retained (z i)) := by
  constructor
  intro κ c f e j y
  exact ((decidesVia (low_test (z:=z) a d) e).both (Pred.get d e j y)).of_iff fun i => by
    change j i ∈ retained (z (f i)) ↔ _
    unfold retained
    split
    · next h => simp [h]
    · next h => simp [h]

theorem sign_money {w : b.PolyWord q} {z : ∀ i, Low (q i)}
    (a : Mask (Space.fin w) (fun i => (z i).1))
    (d : Mask (Space.fin w) (fun i => (z i).2)) :
    Money b (fun i => signLow (z i)) := by
  have h := (Money.cast (parity_weight (a.diff d).card))
  refine (Money.branch (low_test (z:=z) a d) h Money.zero).congr fun i => ?_
  simp [signLow]

abbrev Choice (q l : ℕ) := Leaf q l → Low q → Two q l

structure Rule (t : Depth b q l) (u : ∀ i, l i < rounds (q i))
    (p : ∀ i, Choice (q i) (l i)) : Prop where
  fits : ∀ i s z, Fits s (retained z) (p i s z)
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ s : ∀ i, Leaf (q (f i)) (l (f i)), c.PolyWord (fun i => t.leaves.rank (f i) (s i)) →
    ∀ z : ∀ i, Low (q (f i)),
    Mask (Space.fin (draw e t.word)) (fun i => (z i).1) →
    Mask (Space.fin (draw e t.word)) (fun i => (z i).2) →
    c.PolyWord (fun i => (t.next u).leaves.rank (f i) (p (f i) (s i) (z i)).1) ∧
    c.PolyWord (fun i => (t.next u).leaves.rank (f i) (p (f i) (s i) (z i)).2)

theorem rule (t : Depth b q l) (u : ∀ i, l i < rounds (q i)) :
    ∃ p : ∀ i, Choice (q i) (l i), Rule t u p := by
  let bits := (Space.fin t.word).sets t.bits
  let xs := t.leaves.prod (bits.prod bits)
  let ts := t.via xs.base
  have go : ∀ j : Σ i, Leaf (q i) (l i) × Low (q i),
      l j.1 < rounds (q j.1) := fun _ => u _
  have token : At ((t.leaves.via xs.base).prod ((bits.via xs.base).prod (bits.via xs.base))) Sigma.snd :=
    ⟨xs.token⟩
  have root := ts.unpack (s:=fun i => i.2.1) token.left.word
  have left : Mask (Space.fin ts.word) (fun i => i.2.2.1) :=
    Mask.fromRank (cap:=ts.bits) token.right.left.word
  have right : Mask (Space.fin ts.word) (fun i => i.2.2.2) :=
    Mask.fromRank (cap:=ts.bits) token.right.right.word
  have g := Depth.fits_test (t:=ts) (s:=fun i => i.2.1) go root
    (retained_mask (z:=fun i => i.2.2) left right)
  obtain ⟨p,y,v⟩ := pick g (fun i => split_exists (by have := ts.big i;omega) (go i) i.2.1 i.2.2)
  refine ⟨fun i a z => p ⟨i,a,z⟩,fun i a z => v ⟨i,a,z⟩,?_⟩
  intro κ c f e s w z x a
  let bits' := bits.via e
  have l : At bits' (fun i => (z i).1) := ⟨x.rank (t.via e).bits⟩
  have r : At bits' (fun i => (z i).2) := ⟨a.rank (t.via e).bits⟩
  have d : At (t.leaves.via e) s := ⟨w⟩
  let k := xs.select e (fun i => (s i,z i)) (d.pair (l.pair r)).word
  exact ⟨draw k y.left.word,draw k y.right.word⟩
end
end Sharp.Uniform.Zed.Tree

/-! # The prepared nonterminal program -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q m l k : ι → ℕ}

namespace Tree
open Abel.Shared (Program Line Low)
attribute [local irreducible] tower
section
variable {X J D Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup D] [Fintype D]
  [DecidableEq D] {S : Abel.Spectrum X} {G : Abel.Tone D} {q : ℕ}
  {goal : J → X → ℂ} {child : Z → X → ℂ}

def advance (a : J → Line S G q) (r : J → Low q → Z × Z)
    (v : ∀ j, goal j = Line.value (a j))
    (s : ∀ j z ξ, (∏ i ∈ Abel.Shared.retained z, (a j i).value ξ) =
      child (r j z).1 ξ * child (r j z).2 ξ) :
    Program q 0 S G goal child where
  line := a
  first j z := (r j z).1
  second j z := (r j z).2
  phases j e := Line.limit (a j) e.val
  keep t := t.2ᶜ
  extra _ := univ
  alpha := Abel.Shared.signLow
  beta _ := 1
  wa t := Abel.Shared.signLow_bound t _ _
  wb _ := .one
  eq := by
    intro j ξ H E C hC
    simp only [Line.limit_value,one_mul,←s,v]
    exact Abel.Shared.split_expand _ _ _ _ hC
end
end Tree
open Abel.Shared (Program Line Low count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {s : Space b D} {j : Space b J} {z : Space b Z}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
    {goal : ∀ i, J i → X i → ℂ} {child : ∀ i, Z i → X i → ℂ}

namespace Tree

theorem limit_guided {h : b.PolyWord q}
    {a : ∀ i, Line (S i) (G i) (q i)} {z : ∀ i, BitSet (q i)}
    (g : Guided x s a) (w : Mask (Space.fin h) z) :
    Guided x s (fun i => Line.limit (a i) (z i)) := by
  constructor
  intro κ c f e j p
  have d := Pred.get w e j p
  apply Trace.cases d
  · refine ((g.get e j p).via (restricted c _)).congr ?_
    intro i
    rw [Line.limit,ite_eq_left i.property]
  · refine Trace.blank.congr ?_
    intro i
    rw [Line.limit,ite_eq_right i.property]

def Listed (x : Space b X) (s : Space b D) (j : Space b J)
    (a : ∀ i, J i → Line (S i) (G i) (q i)) :=
  Guided (x.via j.base) (s.via j.base)
    (S:=fun i => S i.1) (G:=fun i => G i.1) (q:=fun i => q i.1)
    (fun i => a i.1 i.2)

namespace Listed
variable {a : ∀ i, J i → Line (S i) (G i) (q i)}

theorem get (h : Listed x s j a) (e : c.PolyReads b f)
    (u : ∀ i, J (f i)) (v : c.PolyWord (fun i => j.rank (f i) (u i))) :
    Guided (x.via e) (s.via e) (fun i => a (f i) (u i)) :=
  Guided.via h (j.select e u v)

theorem via (h : Listed x s j a) (e : c.PolyReads b f) :
    Listed (x.via e) (s.via e) (j.via e) (fun i => a (f i)) :=
  h.get ((j.via e).base.next e) _ (j.via e).token
end Listed

theorem ready_advance (w : b.PolyWord q)
    (a : ∀ i, J i → Line (S i) (G i) (q i))
    (r : ∀ i, J i → Low (q i) → Z i × Z i)
    (v : ∀ i j, goal i j = Line.value (a i j))
    (u : ∀ i j z ξ, (∏ k ∈ Abel.Shared.retained z, (a i j k).value ξ) =
      child i (r i j z).1 ξ * child i (r i j z).2 ξ)
    (l : Listed x s j a)
    (fwd : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
      ∀ y : ∀ i, J (f i), c.PolyWord (fun i => j.rank (f i) (y i)) →
      ∀ t : ∀ i, Low (q (f i)),
      Mask (Space.fin (draw e w)) (fun i => (t i).1) →
      Mask (Space.fin (draw e w)) (fun i => (t i).2) →
      c.PolyWord (fun i => z.rank (f i) (r (f i) (y i) (t i)).1) ∧
      c.PolyWord (fun i => z.rank (f i) (r (f i) (y i) (t i)).2)) :
    ∃ p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (child i),
      Prepared w x s j z p := by
  refine ⟨fun i => advance (a i) (r i) (v i) (u i),?_⟩
  constructor
  · exact fun e y p => l.get e y p
  · exact fun _ t d o => ⟨sign_money (z:=t) d o,o.compl⟩
  · exact fwd
  · exact fun _ _ _ => ⟨Money.one,Mask.univ _⟩
  · exact fun e y p _ m => limit_guided (l.get e y p) m
end Tree
end
end Sharp.Uniform.Zed

/-! # Dispatch between terminal and nonterminal metadata at setup time -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q l : ι → ℕ}

open Abel.Shared (Program Line count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {s : Space b D} {j : Space b J} {z : Space b Z}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
    {goal : ∀ i, J i → X i → ℂ} {child : ∀ i, Z i → X i → ℂ}

namespace Tree
variable {P : ι → Prop} {a : ∀ i, Line (S i) (G i) (q i)}
    {p : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (child i)}

theorem join_mask (h : Allow b q) {v : ∀ i, BitSet (q i)} (u : b.Decides P)
    (a : Mask (Space.fin (draw (restricted b P) h.word)) (fun i => v i.val))
    (d : Mask (Space.fin (draw (restricted b (fun i => ¬ P i)) h.word)) (fun i => v i.val)) :
    Mask (Space.fin h.word) v := by
  apply Mask.fromRank (cap:=h.bits)
  exact casesN u (a.rank (h.bits.reindex _)) (d.rank (h.bits.reindex _))

theorem join_guided (u : b.Decides P)
    (l : Guided (x.via (restricted b P)) (s.via (restricted b P)) (fun i => a i.val))
    (r : Guided (x.via (restricted b fun i => ¬ P i))
      (s.via (restricted b fun i => ¬ P i)) (fun i => a i.val)) :
    Guided x s a := by
  constructor
  intro κ c f e j w
  apply Trace.cases (decidesVia u e)
  · exact l.get (restrictMap e P) (fun i => j i.val) (draw (restricted c _) w)
  · exact r.get (restrictMap e (fun i => ¬P i)) (fun i => j i.val) (draw (restricted c _) w)

theorem join_prepared (h : Allow b q) (u : b.Decides P)
    (left : Prepared (draw (restricted b P) h.word)
      (x.via (restricted b P)) (s.via (restricted b P)) (j.via (restricted b P))
      (z.via (restricted b P)) (fun i => p i.val))
    (right : Prepared (draw (restricted b fun i => ¬P i) h.word)
      (x.via (restricted b fun i => ¬P i)) (s.via (restricted b fun i => ¬P i))
      (j.via (restricted b fun i => ¬P i)) (z.via (restricted b fun i => ¬P i))
      (fun i => p i.val)) :
    Prepared h.word x s j z p := by
  constructor
  · intro κ c f e v w
    exact join_guided (decidesVia u e)
      (left.line (restrictMap e P) (fun i => v i.val) (draw (restricted c _) w))
      (right.line (restrictMap e (fun i => ¬P i)) (fun i => v i.val) (draw (restricted c _) w))
  · intro κ c f e y o a
    let l := restricted c fun i => P (f i)
    let r := restricted c fun i => ¬ P (f i)
    have d := left.low (restrictMap e P) (fun i => y i.val) (o.via l) (a.via l)
    have g := right.low (restrictMap e (fun i => ¬P i)) (fun i => y i.val) (o.via r) (a.via r)
    exact ⟨Money.cases (decidesVia u e) d.1 g.1,join_mask (h.via e) (decidesVia u e) d.2 g.2⟩
  · intro κ c f e v w y o a
    let l := restricted c fun i => P (f i)
    let r := restricted c fun i => ¬ P (f i)
    have d := left.ids (restrictMap e P) (fun i => v i.val) (draw l w)
      (fun i => y i.val) (o.via l) (a.via l)
    have g := right.ids (restrictMap e (fun i => ¬P i)) (fun i => v i.val) (draw r w)
      (fun i => y i.val) (o.via r) (a.via r)
    exact ⟨casesN (decidesVia u e) d.1 g.1,casesN (decidesVia u e) d.2 g.2⟩
  · intro κ c f e y o
    let l := restricted c fun i => P (f i)
    let r := restricted c fun i => ¬ P (f i)
    have d := left.high (restrictMap e P) (fun i => y i.val) (o.via l)
    have g := right.high (restrictMap e (fun i => ¬P i)) (fun i => y i.val) (o.via r)
    exact ⟨Money.cases (decidesVia u e) d.1 g.1,join_mask (h.via e) (decidesVia u e) d.2 g.2⟩
  · intro κ c f e v w y o
    let l := restricted c fun i => P (f i)
    let r := restricted c fun i => ¬ P (f i)
    exact join_guided (decidesVia u e)
      (left.phases (restrictMap e P) (fun i => v i.val) (draw l w)
        (fun i => y i.val) (o.via l))
      (right.phases (restrictMap e (fun i => ¬P i)) (fun i => v i.val) (draw r w)
        (fun i => y i.val) (o.via r))

def PreparedRow (h : b.PolyWord q) (x : Space b X) (s : Space b D)
    (j : Space b J) (z : Space b Z) (S : ∀ i, Abel.Spectrum (X i)) (G : ∀ i, Abel.Tone (D i))
    (a : ∀ i, J i → X i → ℂ) (u : ∀ i, Z i → X i → ℂ) :=
  ∃ p : ∀ i, Program (q i) 0 (S i) (G i) (a i) (u i), Prepared h x s j z p

theorem dispatch (h : Allow b q) (u : b.Decides P)
    (left : PreparedRow (draw (restricted b P) h.word)
      (x.via (restricted b P)) (s.via (restricted b P)) (j.via (restricted b P))
      (z.via (restricted b P)) (fun i => S i.val) (fun i => G i.val)
      (fun i => goal i.val) (fun i => child i.val))
    (right : PreparedRow (draw (restricted b fun i => ¬P i) h.word)
      (x.via (restricted b fun i => ¬P i)) (s.via (restricted b fun i => ¬P i))
      (j.via (restricted b fun i => ¬P i)) (z.via (restricted b fun i => ¬P i))
      (fun i => S i.val) (fun i => G i.val)
      (fun i => goal i.val) (fun i => child i.val)) :
    PreparedRow h.word x s j z S G goal child := by
  classical
  obtain ⟨l,v⟩ := left
  obtain ⟨r,w⟩ := right
  refine ⟨fun i => if y : P i then l ⟨i,y⟩ else r ⟨i,y⟩,join_prepared h u ?_ ?_⟩
  · simpa only [dite_eq_left (Subtype.property _)] using v
  · have neg (i : {i // ¬P i}) : ¬P i.val := i.property
    simpa only [dite_eq_right (neg _)] using w
end Tree
end
end Sharp.Uniform.Zed
