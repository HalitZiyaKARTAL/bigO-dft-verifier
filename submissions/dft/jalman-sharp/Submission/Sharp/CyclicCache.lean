import Submission.Sharp.CyclicInverse
import Submission.Sharp.UniformSubtype

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-! # Stable ordering of active Fourier slots -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Digits
variable {n : ℕ} (d : Fin n → ℕ)

def count := (univ.filter fun a => 2 ≤ d a).card
def score (a : Fin n) := d a * n + a.val
def rank (a : Fin n) :=
  (univ.filter fun t => 2 ≤ d t ∧ score d t < score d a).card

theorem inj : Function.Injective (score d) := by
  intro a b h
  have u := congrArg (· % n) h
  rw [score,score,Nat.add_comm (d a*n),Nat.add_comm (d b*n),
    Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at u
  exact Fin.ext u

theorem strict {a b : Fin n} (p : 2 ≤ d a) (h : score d a < score d b) :
    rank d a < rank d b := by
  refine card_lt_card ⟨?_,?_⟩
  · intro t ht
    obtain ⟨_,v,u⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,v,u.trans h⟩
  · intro t
    exact Nat.lt_irrefl _ (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ _,p,h⟩))).2.2

def place (a : {a // 2 ≤ d a}) : Fin (count d) :=
  ⟨rank d a.val,card_lt_card ⟨fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,
    fun h => Nat.lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,a.property⟩))).2.2⟩⟩

def order : {a // 2 ≤ d a} ≃ Fin (count d) := by
  refine Equiv.ofBijective (place d) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro a b h
    have e : rank d a.val = rank d b.val := congrArg Fin.val h
    rcases lt_trichotomy (score d a.val) (score d b.val) with t | t | t
    · exact False.elim (Nat.ne_of_lt (strict d a.property t) e)
    · exact Subtype.ext (inj d t)
    exact False.elim (Nat.ne_of_gt (strict d b.property t) e)
  rw [Fintype.card_subtype,Fintype.card_fin]; rfl

def slot (k : Fin (count d)) := ((order d).symm k).val

theorem active (k : Fin (count d)) : 2 ≤ d (slot d k) := ((order d).symm k).property

theorem place_eq (k : Fin (count d)) : rank d (slot d k) = k.val :=
  congrArg Fin.val ((order d).apply_symm_apply k)

theorem slot_place {a : Fin n} (pa : 2 ≤ d a) : slot d (order d ⟨a,pa⟩) = a :=
  congrArg Subtype.val ((order d).symm_apply_apply ⟨a,pa⟩)

theorem monotone {a b : Fin (count d)} (h : a.val ≤ b.val) :
    d (slot d a) ≤ d (slot d b) := by
  by_contra! t
  have lt : score d (slot d b) < score d (slot d a) := by
    refine lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
    exact (Nat.add_lt_add_left (slot d b).isLt _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ t)
  have r := strict d (active d b) lt
  rw [place_eq,place_eq] at r
  omega

theorem score_unique {k : Fin (count d)} {a : Fin n} :
    a = slot d k ↔ 2 ≤ d a ∧ rank d a = k.val := by
  refine ⟨fun h => h.symm ▸ ⟨active d k,place_eq d k⟩,?_⟩
  rintro ⟨p,e⟩
  have q : order d ⟨a,p⟩ = k := Fin.ext e
  rw [← q,slot_place]

abbrev shape : Shape where
  l := count d
  r i := if t : i < count d then d (slot d ⟨i,t⟩) else 2
  good i h := by dsimp only; rw [dite_eq_left h]; exact active d _

theorem shape_r (k : Fin (count d)) : (shape d).r k = d (slot d k) := by
  simp

theorem sorted {a b : ℕ} (hab : a ≤ b) (hb : b < (shape d).l) :
    (shape d).r a ≤ (shape d).r b := by
  let u : Fin (count d) := ⟨a,lt_of_le_of_lt hab hb⟩
  let v : Fin (count d) := ⟨b,hb⟩
  change (shape d).r u ≤ (shape d).r v
  rw [shape_r,shape_r]
  exact monotone d hab
end Digits

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {n : ι → ℕ} {d : ∀ i, Fin (n i) → ℕ}

structure Sortable (b : Bench mode ι) {n : ι → ℕ} (d : ∀ i, Fin (n i) → ℕ) : Prop where
  len : b.PolyWord n
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ a : ∀ j, Fin (n (f j)), c.PolyWord (fun j => (a j).val) →
      c.PolyWord fun j => d (f j) (a j)

namespace Sortable
variable (g : Sortable b d)

include g

theorem via (e : c.PolyReads b f) : Sortable c (fun i => d (f i)) :=
  ⟨draw e g.len,fun t => g.get (t.next e)⟩

theorem count : b.PolyWord fun i => Digits.count (d i) :=
  Pred.card (x:=Space.fin g.len) (P:=fun i a => 2 ≤ d i a)
    ⟨fun e a w => Decides.le (.wc 2) (g.get e a w)⟩

theorem score {a : ∀ i, Fin (n i)} (v : b.PolyWord fun i => (a i).val) :
    b.PolyWord fun i => Digits.score (d i) (a i) :=
  ((g.get (PolyReads.along b id) a v).mul g.len).add v

theorem rank {a : ∀ i, Fin (n i)} (v : b.PolyWord fun i => (a i).val) :
    b.PolyWord fun i => Digits.rank (d i) (a i) := by
  refine Pred.card (x:=Space.fin g.len)
    (P:=fun i t => 2 ≤ d i t ∧ Digits.score (d i) t < Digits.score (d i) (a i)) ?_
  constructor
  intro κ c f e t w
  exact (Decides.le (.wc 2) (g.get e t w)).both
    (Decides.lt ((g.via e).score (a:=t) w) (draw e (g.score (a:=a) v)))

theorem slot {a : ∀ i, Fin (Digits.count (d i))} (v : b.PolyWord fun i => (a i).val) :
    b.PolyWord fun i => (Digits.slot (d i) (a i)).val := by
  refine (Space.fin g.len).choice (fun i => Digits.slot (d i) (a i)) ?_
  intro κ c f e t w
  exact ((Decides.le (.wc 2) (g.get e t w)).both
    (Decides.eq ((g.via e).rank (a:=t) w) (draw e v))).of_iff fun _ => Digits.score_unique _

theorem info (cap : Small b.size fun i => (Digits.shape (d i)).N) :
    Shape.Info b (fun i => Digits.shape (d i)) := by
  refine ⟨g.count,?_,cap⟩
  intro κ c f e t w
  exact (g.get e (fun j => Digits.slot (d (f j)) (t j)) ((g.via e).slot (a:=t) w)).congr
    fun _ => (Digits.shape_r ..).symm
end Sortable
end
end Sharp.Cyclic

/-! # Canonical coordinates in each Fourier block -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Panel
variable {X : Type} (P : Panel X)

abbrev Key := {x // P.key x = x}
abbrev Fiber (k : P.Key) := {x // P.key x = k.val}

abbrev shape (k : P.Key) := Digits.shape (P.order k.val)

namespace Good
variable {P} {M : ℕ} (g : P.Good M) (k : P.Key)

def key (x : X) : P.Key := ⟨P.key x,g.stable x⟩
include g in
theorem same_key (x : P.Fiber k) : P.order x.val = P.order k.val := by
  rw [← g.same x.val,x.property]
include g in
theorem lt (x : P.Fiber k) (a : Fin P.n) : P.digit x.val a < P.order k.val a := by
  rw [← g.same_key k x]
  exact g.bound ..
include g in
theorem inactive (x : P.Fiber k) {a : Fin P.n} (h : ¬2 ≤ P.order k.val a) :
    P.digit x.val a = 0 := by
  have := g.lt k x a
  omega

def digits (x : P.Fiber k) : (P.shape k).Coord := fun i =>
  ⟨P.digit x.val (Digits.slot (P.order k.val) i),by
    change _ < (Digits.shape (P.order k.val)).r i
    rw [Digits.shape_r]
    exact g.lt k x _⟩

theorem digits_inj : Function.Injective (g.digits k) := by
  intro x y e
  apply Subtype.ext
  refine g.unique _ _ (x.property.trans y.property.symm) ?_
  funext a
  by_cases h : 2 ≤ P.order k.val a
  · have eq : P.digit x.val (Digits.slot (P.order k.val) (Digits.order (P.order k.val) ⟨a,h⟩)) =
        P.digit y.val (Digits.slot (P.order k.val) (Digits.order (P.order k.val) ⟨a,h⟩)) :=
      congrArg Fin.val (congrFun e (Digits.order (P.order k.val) ⟨a,h⟩))
    rw [Digits.slot_place] at eq
    exact eq
  rw [g.inactive k x h,g.inactive k y h]

theorem digits_surj : Function.Surjective (g.digits k) := by
  intro v
  let d := P.order k.val
  let e := Digits.order d
  let r a := if h : 2 ≤ d a then (v (e ⟨a,h⟩)).val else 0
  have hr : ∀ a, r a < d a := by
    intro a
    unfold r
    split
    · rename_i h
      have t : (v (e ⟨a,h⟩)).val < (Digits.shape d).r (Digits.order d ⟨a,h⟩) :=
        (v _).isLt
      exact lt_of_lt_of_eq t (by rw [Digits.shape_r,Digits.slot_place])
    exact Nat.zero_lt_of_lt (g.bound k.val _)
  obtain ⟨y,hy,eq⟩ := g.full k.val r hr
  let x : P.Fiber k := ⟨y,hy.trans k.property⟩
  refine ⟨x,funext fun i => Fin.ext ?_⟩
  change P.digit y (Digits.slot d i) = _
  rw [eq]
  unfold r
  rw [dite_eq_left (Digits.active d i)]
  have h : e ⟨Digits.slot d i,Digits.active d i⟩ = i := e.apply_symm_apply i
  rw [h]

def coord : P.Fiber k ≃ (P.shape k).Coord :=
  Equiv.ofBijective (g.digits k) ⟨g.digits_inj k,g.digits_surj k⟩

def slot : P.Fiber k ≃ Fin (P.shape k).N := (g.coord k).trans (P.shape k).decode.symm

theorem slot_digit (x : P.Fiber k) (a : Fin (P.shape k).l) :
    (((P.shape k).decode (g.slot k x)) a).val =
      P.digit x.val (Digits.slot (P.order k.val) a) := by
  rw [slot,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem point_eq (x y : P.Fiber k) :
    P.point x.val y.val =
      (P.shape k).fourier ((P.shape k).decode (g.slot k x)) ((P.shape k).decode (g.slot k y)) := by
  let d := P.order k.val
  unfold point Shape.fourier
  symm
  refine Fintype.prod_of_injective (Digits.slot d) ?_ _ _ ?_ ?_
  · exact Subtype.val_injective.comp (Digits.order d).symm.injective
  · intro a ha
    have t : ¬2 ≤ d a := fun h => ha ⟨_,Digits.slot_place d h⟩
    rw [g.inactive k x t,zero_mul,pow_zero]
  intro a
  rw [g.slot_digit,g.slot_digit,g.same_key k x]
  change knot ((Digits.shape d).r a) ^ _ = _
  rw [Digits.shape_r]
end Good
end Panel
end
end Sharp.Cyclic

/-! # Exact layout and evaluation of all Fourier blocks -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset

namespace Panel.Good
variable {X : Type} {P : Panel X} {M : ℕ} (g : P.Good M)

def layout : X ≃ (Σ k : P.Key, Fin (P.shape k).N) :=
  (Equiv.sigmaFiberEquiv g.key).symm.trans
    (Equiv.sigmaCongrRight fun k =>
      (Equiv.subtypeEquivRight (p:=fun x => g.key x = k)
        (q:=fun x => P.key x = k.val)
        (fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)).trans (g.slot k))

def index (x : X) : Fin (P.shape (g.key x)).N := g.slot _ ⟨x,rfl⟩

def label (k : P.Key) (u : Fin (P.shape k).N) := ((g.slot k).symm u).val
include g in
theorem label_lt [Fintype X] (k : P.Key) : (P.shape k).N ≤ Fintype.card X := by
  have q := Fintype.card_le_of_injective (g.label k)
    (Subtype.val_injective.comp (g.slot k).symm.injective)
  rwa [Fintype.card_fin] at q
include g in
theorem total [Fintype X] [DecidableEq X] :
    ∑ k : P.Key, (P.shape k).N = Fintype.card X := by
  rw [Fintype.card_congr g.layout,Fintype.card_sigma]
  simp
include g in
theorem shape_cap (k : P.Key) (a : ℕ) (ha : a < (P.shape k).l) : (P.shape k).r a ≤ M := by
  have e := Digits.shape_r (P.order k.val) ⟨a,ha⟩
  exact le_trans e.le (g.cap ..)
variable [Fintype X] [DecidableEq X]

def data (v : X → ℂ) (k : P.Key) (a : Fin (P.shape k).N) :=
  P.coeff (g.label k a) * v (P.src (g.label k a))

theorem eval (v : X → ℂ) (x : X) :
    P.mat.mulVec v x =
      tensor (P.shape (g.key x)).r (P.shape (g.key x)).l
        (line (g.data v (g.key x)))
        (g.index x) := by
  let k := g.key x
  rw [Panel.eval,Shape.tensor_eq (P.shape k),← Equiv.sum_comp (P.shape k).decode]
  symm
  refine Fintype.sum_of_injective (g.label k)
    (Subtype.val_injective.comp (g.slot k).symm.injective) _ _ ?_ ?_
  · intro y hy
    refine ite_eq_right ?_
    intro e
    let t : P.Fiber k := ⟨y,e.symm⟩
    exact hy ⟨g.slot k t,by rw [label,Equiv.symm_apply_apply]⟩
  intro a
  have p : P.key (g.label k a) = P.key x := ((g.slot k).symm a).property
  have t := g.point_eq k (⟨x,rfl⟩ : P.Fiber k) ((g.slot k).symm a)
  rw [Equiv.apply_symm_apply] at t
  rw [Equiv.symm_apply_apply,line_at,ite_eq_left p.symm]
  exact congrArg (· * g.data v k a) t.symm
end Panel.Good
end
end Sharp.Cyclic

/-! # Polynomial setup for the canonical block layout -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {x : Space b X} {P : ∀ i, Panel (X i)} {M : ι → ℕ}

structure Model (x : Space b X) (M : ι → ℕ) (P : ∀ i, Panel (X i)) : Prop extends Made x P where
  good : ∀ i, (P i).Good (M i)

namespace Model
variable (h : Model x M P)

include h in
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem via (e : c.PolyReads b f) : Model (x.via e) (M ∘ f) (fun i => P (f i)) :=
  ⟨h.toMade.via e,fun _ => h.good _⟩
include h in
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem fixed : Pred x (fun i u => (P i).key u = u) where
  get e u v := Space.eq (x:=x.via e) (u:=fun j => (P _).key (u j)) (u':=u) (h.key.get e u v) v

abbrev keys : Space b (fun i => (P i).Key) := h.fixed.sub

theorem toKey : Func x h.keys (fun i => (h.good i).key) :=
  h.key.sub h.fixed (fun i a => (h.good i).stable a)

theorem sortable : Sortable h.keys.scan (fun j => (P j.1).order j.2.val) := by
  refine ⟨draw h.keys.base h.len,?_⟩
  intro κ c f e a w
  exact (h.get (e.next h.keys.base) (fun i => (f i).2.val)
    (draw e (h.fixed.forget.get h.keys.base Sigma.snd h.keys.token)) a w).1

theorem info : Shape.Info h.keys.scan (fun j => (P j.1).shape j.2) :=
  h.sortable.info ((x.size.small.reindex Sigma.fst).mono fun i =>
    le_trans ((h.good i.1).label_lt i.2) (x.card i.1).le)

def blocks : Bundle h.keys (fun i k => Fin ((P i).shape k).N) where
  n i k := ((P i).shape k).N
  id _ _ := Equiv.refl _
  size e u v := draw (h.keys.select e u v) h.info.total

theorem index {u : ∀ i, X i} (v : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => ((h.good i).index (u i)).val := by
  let k i := (h.good i).key (u i)
  have e := h.keys.select (PolyReads.along b id) k
    (h.toKey.get (PolyReads.along b id) u v)
  let w i := (h.good i).coord (k i) (⟨u i,rfl⟩ : (P i).Fiber (k i))
  refine (h.info.via e).build (v:=w) ?_
  intro κ c f t a l
  have j := (h.sortable.via (t.next e)).slot (a:=a) l
  let g i := Digits.slot ((P (f i)).order (k (f i)).val) (a i)
  exact (h.get t (fun i => u (f i)) (draw t v) g j).2

theorem layout : Func x h.blocks.sig (fun i => (h.good i).layout) := by
  constructor
  intro κ c f e u v
  exact Bundle.pair (d:=h.blocks.via e) (u:=fun i => (h.good (f i)).key (u i))
    (v:=fun i => (h.good (f i)).index (u i))
    (h.toKey.get e u v) ((h.via e).index (u:=u) v)

theorem label {k : ∀ i, (P i).Key} {a : ∀ i, Fin ((P i).shape (k i)).N}
    (u : b.PolyWord fun i => h.keys.rank i (k i)) (v : b.PolyWord fun i => (a i).val) :
    b.PolyWord fun i => x.rank i ((h.good i).label (k i) (a i)) :=
  (h.layout.inv (E:=fun i => (h.good i).layout)).get (PolyReads.along b id)
    (fun i => ⟨k i,a i⟩) (Bundle.pair (d:=h.blocks) (u:=k) (v:=a) u v)
end Model
end
end Sharp.Cyclic

/-! # Charging polynomial setup separately from linear data movement -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {b c q : Bench false ι} {B W V : ι → ℕ} {t s : Ty} {x : ι → t.Cell}
    {y : ι → s.Cell}

def Cost (b : Bench false ι) (B W : ι → ℕ) (t : Ty) (x : ι → t.Cell) : Prop :=
  ∃ U, Small B U ∧ b.Moves (fun i => W i + U i) t x

namespace Cost

theorem ofMoves (a : b.Moves W t x) : Cost b B W t x :=
  ⟨_,Small.const _ 0,a⟩

theorem ofNow (a : b.Now t x) : Cost b B W t x := ofMoves a.anyCost

theorem ofSetup (e : b.FreeReads c id) (a : c.Computes t x) : Cost b c.size W t x := by
  obtain ⟨n,h⟩ := a
  exact ⟨_,Small.poly _ n,(Moves.transfer h e).mono fun _ => Nat.le_add_left ..⟩

theorem mono (a : Cost b B V t x) (le : ∀ i, V i ≤ W i) : Cost b B W t x := by
  obtain ⟨_,s,h⟩ := a
  exact ⟨_,s,h.mono fun i => Nat.add_le_add_right (le i) _⟩

theorem congr {z : ι → t.Cell} (a : Cost b B W t x) (eq : ∀ i, x i = z i) :
    Cost b B W t z := funext eq ▸ a

theorem hold (a : Cost b B W t x)
    (g : ∀ {q : Bench false ι}, q.FreeReads b id → q.Now t x → Cost q B W s y) :
    Cost b B W s y := by
  obtain ⟨U,l,h⟩ := a
  obtain ⟨V,r,k⟩ := g (FreeReads.extend (t:=t) b x) Can.second
  exact ⟨_,l.add r,(h.save k).weaken ((Dom.of_le fun _ => Nat.add_le_add_left
    (Nat.le_add_right ..) _).add (Dom.of_le fun _ => Nat.add_le_add_left (Nat.le_add_left ..) _))⟩

theorem prepare (e : b.FreeReads c id) (a : c.Computes t x)
    (g : ∀ {q : Bench false ι}, q.FreeReads b id → q.Now t x → Cost q c.size W s y) :
    Cost b c.size W s y := (ofSetup e a).hold g

theorem word {n : ι → ℕ} (e : b.FreeReads c id) (a : c.PolyWord n)
    (g : ∀ {q : Bench false ι}, q.FreeReads b id → q.FreeWord n → Cost q c.size W s y) :
    Cost b c.size W s y :=
  prepare e a.dry fun v w => g v ⟨w.toPoly _,a.small.trans (v.next e).covers⟩
end Cost
end
end Sharp.Cyclic

/-! # Finite tables on two setup scales -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
open Sharp.Uniform
open Finset
variable {ι : Type} {b c : Bench false ι} {t : Ty} {X : ι → Type}
  {x : Space c X} {v : ∀ i, X i → t.Cell}

def book {α : Type} (x : Space c X) (v : ∀ i, X i → α) (i : ι) : Tape α :=
  ⟨x.n i,fun j => v i ((x.id i).symm j)⟩

def scan (b : Bench false ι) (x : Space c X) : Bench false (Σ i, X i) :=
  ⟨fun z => b.size z.1,p b.tray w,fun z => (b.env z.1,x.rank z.1 z.2)⟩

theorem book_pick {u : ∀ i, X i} (h : b.Now (a t) (book x v))
    (k : b.Now w fun i => x.rank i (u i)) : b.Now t fun i => v i (u i) :=
  (h.look k).congr fun i => by
    simp [book,Tape.look,Space.rank]
    exact congrArg (v i) ((x.id i).symm_apply_apply _)

theorem book_at {κ : Type} {d : Bench false κ} {f : κ → ι} {u : ∀ i, X (f i)}
    (h : d.Now (a t) fun i => book x v (f i))
    (k : d.Now w fun i => x.rank (f i) (u i)) : d.Now t fun i => v (f i) (u i) :=
  book_pick (x:=x.via (PolyReads.along c f)) (u:=u) (v:=fun i => v (f i)) h k

theorem scan_base (b : Bench false ι) (x : Space c X) :
    (scan b x).FreeReads b Sigma.fst := ⟨Can.first,Small.self _⟩

theorem scan_setup (e : b.FreeReads c id) (x : Space c X) :
    (scan b x).FreeReads x.scan id :=
  ⟨(e.prep.transfer (scan_base b x)).pair Can.second,e.covers.reindex Sigma.fst⟩

theorem scan_token (e : b.FreeReads c id) (x : Space c X) :
    (scan b x).FreeWord fun j => x.rank j.1 j.2 :=
  ⟨Can.second,x.token.small.trans (scan_setup e x).covers⟩

def entry (x : Space c X) (v : ∀ i, X i → t.Cell) (i : ι) (j : ℕ) :=
  if h : j < x.n i then v i ((x.id i).symm ⟨j,h⟩) else t.pad

def atIndex (x : Space c X) (j : During x.n) : Σ i, X i :=
  ⟨j.i,(x.id j.i).symm ⟨j.j,j.hj⟩⟩

theorem rank_at (x : Space c X) (j : During x.n) :
    x.rank j.i (atIndex x j).2 = j.j := by simp [Space.rank,atIndex]

theorem entry_at (j : During x.n) :
    v (atIndex x j).1 (atIndex x j).2 = entry (t:=t) x v j.i j.j := by
  unfold entry
  rw [dite_eq_left j.hj]
  rfl

theorem tab_entry (i : ι) :
    Tape.tab (x.n i) (entry (t:=t) x v i) = book x v i := by
  refine Tape.ext_look rfl t.pad ?_
  intro j h
  change j < x.n i at h
  simp [entry,book,Tape.look,h,Tape.tab]

theorem book_code (h : x.scan.Computes t fun j => v j.1 j.2) :
    c.Computes (a t) (book x v) := by
  have e := x.select (PolyReads.scan c x.n) (fun j => (atIndex x j).2)
    ((scanIndex x.size).congr fun j => (rank_at x j).symm)
  refine (tab (t:=t) x.size (entry (t:=t) x v) ?_).congr ?_
  · exact (pull e h).congr (entry_at (t:=t) (v:=v))
  exact tab_entry (t:=t) (v:=v)

theorem total_eq (f : ℕ → ℕ) (r : ℕ) : Bill.total f r = ∑ i ∈ range r, f i := by
  induction r with
  | zero => simp [Bill.Prefix.start]
  | succ r ih => rw [Bill.Prefix.step,ih,sum_range_succ]

theorem sum_entries [∀ i, Fintype (X i)] (x : Space c X)
    (W : (Σ i, X i) → ℕ) (i : ι) :
    Bill.total (entry (t:=w) x (fun i u => W ⟨i,u⟩) i) (x.n i) =
      ∑ u, W ⟨i,u⟩ := by
  rw [total_eq,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (x.id i).symm (fun u => W ⟨i,u⟩)]
  exact sum_congr rfl fun j _ => dite_eq_left j.isLt

theorem cost_book [∀ i, Fintype (X i)] {W : (Σ i, X i) → ℕ}
    (e : b.FreeReads c id)
    (h : Cost (scan b x) x.scan.size W t (fun j => v j.1 j.2)) :
    Cost b c.size (fun i => ∑ u, W ⟨i,u⟩) (a t) (book x v) := by
  refine Cost.word e x.size ?_
  intro q r l
  obtain ⟨U,⟨d,s⟩,a⟩ := h
  have u : (q.scan x.n).FreeReads (scan b x) (atIndex x) :=
    ⟨(r.prep.transfer (FreeReads.scan q x.n)).pair (Can.second.congr (fun j =>
      (rank_at x j).symm)),r.covers.reindex During.i⟩
  let f j := W j + (c.size j.1+2)^d
  have k := Moves.transfer (a.mono (W':=f) fun j => Nat.add_le_add_left (s j) _) u
  refine ⟨_,x.size.small.add (x.size.small.mul (Small.poly _ d)),?_⟩
  have y := arrayM (t:=t) (u:=entry (t:=w) x (fun i z => f ⟨i,z⟩)) l (entry (t:=t) x v)
    ((k.congr (entry_at (t:=t) (v:=v))).mono fun j =>
      (entry_at (x:=x) (t:=w) (v:=fun i z => f ⟨i,z⟩) j).le)
  refine (y.congr (tab_entry (t:=t) (v:=v))).mono ?_
  intro i
  rw [sum_entries x f]
  simp only [f,sum_add_distrib,sum_const,card_univ,x.card,smul_eq_mul]
  omega
end
end Sharp.Cyclic
