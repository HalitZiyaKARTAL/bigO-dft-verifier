import Submission.Sharp.UniformColor
import Submission.Sharp.UniformSharedTop

set_option autoImplicit false

set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

/-! # Setup tables for normal, read, and write blocks -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

open Abel.Cell (Block)
variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {V : Abel.Digit.Device Y U} {q : ι → ℕ}
    {e m : ∀ i, Finset (Fin (q i))} {v : ∀ i, Fin (q i)}
    {u d : ι → Y} {l : ι → Y ⊕ U}

namespace Paint
variable (h : Trit.Signed V)

include h

theorem normal (a : b.Decides fun i => v i ∈ m i) (x : Color b u) (y : Color b d) :
    Paint b (fun i => Block.normal V (m i) (v i) (u i) (d i)) := by
  refine lookup ((Color.bool a).pair (x.pair y))
    (fun p => if p.1 then Block.keep V p.2.1 p.2.2 else Block.wire p.2.1 p.2.2)
    (fun _ => by simp [Block.normal]) fun _ => h.normal _ _ _ _

theorem left (a : b.Decides fun i => v i ∈ e i) (x : Color b u) (y : Color b l) :
    Paint b (fun i => Block.left V (e i) (v i) (u i) (l i)) := by
  refine lookup ((Color.bool a).pair (x.pair y))
    (fun p => match p.2.2 with
      | .inl d => if p.1 then Block.stop Y else Block.wire p.2.1 d
      | .inr d => if p.1 then Block.back V p.2.1 d else Block.stop Y)
    (fun i => ?_) fun _ => h.left _ _ _ _
  cases w : l i <;> simp [Block.left]

theorem right (a : b.Decides fun i => v i ∈ e i) (s : b.Decides fun i => v i ∈ m i)
    (x : Color b l) (y : Color b d) :
    Paint b (fun i => Block.right V (e i) (m i) (v i) (l i) (d i)) := by
  refine lookup (((Color.bool a).pair (Color.bool s)).pair (x.pair y))
    (fun p => match p.2.1 with
      | .inl d => if p.1.1 then Block.stop Y else if p.1.2 then Block.keep V d p.2.2
        else Block.wire d p.2.2
      | .inr d => if p.1.1 then Block.forward V d p.2.2 else Block.stop Y)
    (fun i => ?_) fun _ => h.right _ _ _ _ _
  cases w : l i <;> simp [Block.right,Block.normal]
end Paint
end
end Sharp.Uniform.Zed

/-! # Composition within the full array of tagged cells -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Space b X} {r : Space b I} {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)}

variable {C W T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {z : Space b C}
    {w : Space b W} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

open Abel.Shared (tag)

variable {H : Hall r s Y k}
open Abel.Shared (Store)

def Built (ρ : Tariff ι) (t : Space b T) (H : Hall r s Y k) (z : Space b C)
    (w : Space b W) (x : Space b X) (S : ∀ i, Abel.Spectrum (X i))
    (A : ∀ i, X i → Abel.Sq (Store (C i) (I i) (W i) Y (D i))) (n : ℕ) :=
  Cost ρ (H.full z w x) t
    (fun i => tag (Tag Y (k i)) ((S i).lift (A i))) n

namespace Built
variable {A B : ∀ i, X i → Abel.Sq (Store (C i) (I i) (W i) Y (D i))} {n m : ℕ}

omit [(i : ι) → DecidableEq (C i)] [(i : ι) → DecidableEq (W i)] in
theorem cost (u : Built ρ t H z w x S A n) :
    Cost ρ (H.full z w x) t (fun i => tag (Tag Y (k i)) ((S i).lift (A i))) n := u
omit [(i : ι) → DecidableEq (C i)] [(i : ι) → DecidableEq (W i)] in
theorem of_eq (u : Built ρ t H z w x S A n) (e : ∀ i ξ, A i ξ = B i ξ) :
    Built ρ t H z w x S B n := (funext fun i => funext (e i) : A = B) ▸ u
omit [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (W i)] in
theorem mul (u : Built ρ t H z w x S A n) (v : Built ρ t H z w x S B m) :
    Built ρ t H z w x S (fun i ξ => A i ξ * B i ξ) (n+m) := by
  refine (u.cost.mul v.cost).congr fun i => ?_
  rw [tag,tag,tag,Abel.Spectrum.lift_mul,←Matrix.mul_kronecker_mul,one_mul]
end Built
end
end Sharp.Uniform.Zed

/-! # The common three-phase calculation for packed digits -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {R : ι → ℕ}

open Abel.Cell (Kind Grid)
variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open _root_.Sharp.Walsh (Bits)
variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

variable {H : Hall r s Y k}
open Abel.Cell (Seat area)
open Abel.Shared (Line pin spread)
variable {q : ι → ℕ} {h : b.PolyWord q}

    {L : ∀ i, J i → Seat (I i) (q i)} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C} {E : Matrices J (fun i => Bits (I i))}
    {d : ∀ i, J i ↪ W i}
open Abel.Shared (core)

abbrev Seats (j : Space b J) (r : Space b I) (h : b.PolyWord q)
    (L : ∀ i, J i → Seat (I i) (q i)) :=
  Placed (draw j.base h) (r.via j.base) (fun i => L i.1 i.2)

abbrev Score (j : Space b J) (x : Space b X) (s : Space b D)
    (a : ∀ i, J i → Line (S i) (G i) (q i)) :=
  Guided (x.via j.base) (s.via j.base) (S:=fun i => S i.1) (G:=fun i => G i.1)
    (q:=fun i => q i.1) (fun i => a i.1 i.2)

namespace Feed
variable (F : Feed ρ t H z w x S G)

include F

theorem beatRun (fit : ∀ i, j.n i ≤ k i)
    (V : Abel.Digit.Device Y U) (v : Kind Y)
    (p : Lines j z P) (e : Lines j H.markers E) (g : Func j w (fun i => d i))
    (o : Seats j r h L) (m : Score j x s a) :
    Built ρ t H z w x S
      (fun i => Abel.Shared.beat V (d i) (P i) (E i) (L i) (a i) v) 4 := by
  have y := g.get j.base Sigma.snd j.token
  have q : Lines j w (fun i h => pin (d i h) (d i h)) :=
    ⟨Entry.pin y y,fun _ _ => Abel.Shared.pin_one _ _⟩
  have c := F.transform (a:=fun i l => spread (L i l) (a i l))
    fit V v p e q (Placed.trace o m) (R:=fun _ _ => 1) Lines.one
  refine c.congr fun i => ?_
  refine (Abel.Shared.plain_eq _ _).trans ?_
  rw [←Abel.Spectrum.lift_sum]
  rfl

theorem middle (fit : ∀ i, j.n i ≤ k i)
    (V : Abel.Digit.Device Y U)
    (p : Lines j z P) (g : Func j w (fun i => d i))
    (o : Seats j r h L) (m : Score j x s a) :
    Built ρ t H z w x S
      (fun i ξ => core (d i) (P i) (fun l => Abel.Shared.flip (area (L i l)))
        (fun l => Line.value (a i l) ξ • (1 : Abel.Sq (Grid (I i) Y (D i))))) 12 := by
  obtain ⟨u,v,ne,edge⟩ := V.edge
  have ev := V.orient u v ne edge
  have y : Lines j H.markers (fun i l => Abel.Shared.flip (area (L i l))) :=
    ⟨Entry.cast (Uniform.Entry.flip (cap:=(H.via j.base).cap) (Placed.mask o)),
      fun _ _ => Abel.Shared.flip_sparse _⟩
  have p1 := F.beatRun (d:=d) fit V (none,some u) p y g o m
  have p2 (v : Kind Y) := F.beatRun (d:=d) fit V v Lines.one Lines.one g o m
  apply ((p1.mul (p2 (some u,some v))).mul (p2 (some v,none))).of_eq
  intro i ξ
  simp only [Abel.Shared.beat,Abel.Shared.core_mul,mul_one,Abel.Shared.triple_grid V _ _ ev]
end Feed
end
end Sharp.Uniform.Zed

/-! # Passing metadata along computable lists of labels -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Space b X} {r : Space b I} {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

variable {C W J : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] {z : Space b C} {j : Space b J}

open Abel.Cell (Seat)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {L : ∀ i, J i → Seat (I i) (q i)}
    {a : ∀ i, J i → Line (S i) (G i) (q i)} {P : Matrices J C} {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {Q : ι → Type} [∀ i, Fintype (Q i)] {u : Space b Q} {σ : ∀ i, Q i → J i}
    {m : ∀ i, J i → Finset (Fin (q i))} {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

omit [(i : ι) → Fintype (J i)] [(i : ι) → Fintype (Q i)] in
theorem selectLabels (g : Func u j σ) :
    u.scan.PolyReads j.scan (fun i => ⟨i.1,σ i.1 i.2⟩) :=
  j.select u.base _ (g.get u.base _ u.token)
omit [(i : ι) → DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, Fintype (Q i)] in
theorem Lines.pick (l : Lines j z P) (g : Func u j σ) :
    Lines u z (fun i y => P i (σ i y)) :=
  ⟨l.coeff.via (selectLabels g),fun _ _ => l.sparse _ _⟩
omit [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (Q i)]
    [∀ i, Nonempty (I i)] in
theorem Seats.pick (l : Seats j r h L) (g : Func u j σ) :
    Seats u r h (fun i y => L i (σ i y)) := Placed.via l (selectLabels g)
omit [∀ i, Fintype (J i)] [∀ i, Fintype (Q i)] in
theorem Score.pick (l : Score j x s a) (g : Func u j σ) :
    Score u x s (fun i y => a i (σ i y)) := Guided.via l (selectLabels g)

def Badges (j : Space b J) (h : b.PolyWord q)
    (m : ∀ i, J i → Finset (Fin (q i))) :=
  Mask (Space.fin (draw j.base h)) (fun i => m i.1 i.2)
omit [∀ i, Fintype (J i)] [∀ i, Fintype (Q i)] in
theorem Badges.pick (l : Badges j h m) (g : Func u j σ) :
    Badges u h (fun i y => m i (σ i y)) := Pred.via l (selectLabels g)

abbrev letters (h : b.PolyWord q) (Y : Type) [Fintype Y]
    (p : Small b.size (fun i => Fintype.card Y ^ q i)) : Space b (fun i => Digits Y (q i)) :=
  (Space.fin h).arr (Space.fixed Y) p

def Text (j : Space b J) (h : b.PolyWord q) (v : ∀ i, J i → Fin (q i) → Y) :=
  Color (Space.fin (draw j.base h)).scan (fun i => v i.1.1 i.1.2 i.2)
omit [Fintype Y] [DecidableEq Y] [∀ i, Fintype (J i)] [∀ i, Fintype (Q i)] in
theorem Text.pick {v : ∀ i, J i → Fin (q i) → Y}
    (l : Text j h v) (g : Func u j σ) :
    Text u h (fun i y => v i (σ i y)) := by
  let z := Space.fin (draw j.base h)
  let y := Space.fin (draw u.base h)
  exact Color.via l (z.select (y.base.next (selectLabels g)) _ y.token)
omit [DecidableEq Y] [(i : ι) → Fintype (J i)] in
theorem Text.read {v : ∀ i, J i → Digits Y (q i)} (g : Func j (letters h Y wCap) v) :
    Text j h v := by
  let z := Space.fin (draw j.base h)
  let d := z.base.next j.base
  refine Color.ofFixed (Y:=Y) ?_
  exact Space.read (x:=Space.fin (draw d h)) (y:=Space.fixed Y)
    (cap:=(wCap.reindex _).trans d.size) (v:=fun i => v i.1.1 i.1.2)
    (g.get d _ (draw z.base j.token)) z.token
end
end Sharp.Uniform.Zed

/-! # Recognizing the rows selected by a given block direction -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

open Abel.Cell (Kind)
variable {D I X : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Space b X} {r : Space b I} {s : Space b D} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

variable {C W J : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] {z : Space b C} {w : Space b W}
    {j : Space b J} {k : ι → ℕ} {Z : ∀ i, X i → Abel.Sq (C i)}

open Abel.Cell (Seat area in_area scatter scatter_at Block)
open Abel.Shared (Line pin spread)
variable {q : ι → ℕ} {h : b.PolyWord q}
    {L : ∀ i, Seat (I i) (q i)} {a : ∀ i, Line (S i) (G i) (q i)}
variable {B : ∀ i, Fin (q i) → Block Y}

omit [Fintype Y] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem Placed.select (v : Placed h r L)
    (p : Paint (Space.fin h).scan (fun i => B i.1 i.2)) (k : Kind Y) :
    Mask r (fun i => (area (L i)).filter (fun u =>
      scatter (L i) (fun z => (B i z).route) (fun _ => (none,none)) u ∈ ({k} : Finset _))) := by
  have g : Pred (Space.fin h) (fun i z => (B i z).route = k) := Pred.ofScan (p.route.read k)
  constructor
  intro κ c f e u y
  refine (((v.via e).points (u:=u) y).both (g.via e)).some.of_iff fun i => ?_
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨a,d⟩
    obtain ⟨l,_,w⟩ := mem_image.mp a
    rw [←w,scatter_at] at d
    exact ⟨l,w,d⟩
  · rintro ⟨l,w,d⟩
    rw [←w,scatter_at]
    exact ⟨in_area _ _,d⟩
omit [(i : ι) → DecidableEq (C i)] [Fintype Y] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem Placed.run (v : Placed h r L)
    (g : Guided x s a)
    (p : Paint (Space.fin h).scan (fun i => B i.1 i.2))
    {E : ∀ i, Abel.Shared.Term (S i) (Z i) (I i) (W i) Y (G i)}
    (c : Entry z z (fun i => (E i).P))
    {l d : ∀ i, W i}
    (left : b.PolyWord fun i => w.rank i (l i)) (right : b.PolyWord fun i => w.rank i (d i))
    (atD : ∀ i, (E i).d = (∏ z, (B i z).weight) • pin (l i) (d i))
    (atA : ∀ i, (E i).A = area (L i))
    (atK : ∀ i, (E i).k = scatter (L i) (fun z => (B i z).route) (fun _ => (none,none)))
    (atP : ∀ i, (E i).a = spread (L i) (a i)) :
    TermData r s z w x E := by
  refine ⟨c,?_,?_,?_⟩
  · have q := Money.prod (Space.fin h) (u:=fun i z => (B i z).weight)
      p.weight (fun i j => p.signed ⟨i,j⟩)
    exact ((Entry.pin (w:=w) (u:=l) (v:=d) left right).smul q).congr fun i => (atD i).symm
  · intro k
    simp only [Abel.Shared.Term.selected,atA,atK]
    exact v.select (B:=B) p k
  · exact (v.trace g).congr fun _ => congrFun (atP _).symm _
end
end Sharp.Uniform.Zed

/-! # Uniform routing through an arbitrary family of selected rows -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
open _root_.Sharp.Walsh (Bits)
variable {C W J T : ι → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T}
    {k : ι → ℕ} {ρ : Tariff ι}
    {Z : ∀ i, X i → Abel.Sq (C i)}
open Abel.Shared (atom tag)

variable {H : Hall r s Y k}
open Abel.Cell (Seat area scatter scatter_out Block)
open Abel.Shared (Line pin spread)
variable {q : ι → ℕ} {h : b.PolyWord q}

    {L : ∀ i, J i → Seat (I i) (q i)} {a : ∀ i, J i → Line (S i) (G i) (q i)}
    {P : Matrices J C} {E : Matrices J (fun i => Bits (I i))}
    {d : ∀ i, J i ↪ W i}

open Abel.Shared (Term rise)
open Abel.Cell (route batch_move)

theorem Feed.routes (F : Feed ρ t H z w x S G) (fit : ∀ i, j.n i ≤ k i)
    (V : Abel.Digit.Device Y U)
    (p : Lines j z P) (o : Seats j r h L) (m : Score j x s a)
    {X₁ X₂ : Type} {l d : ∀ i, J i → W i}
    (read : Func j w l) (write : Func j w d)
    (B : ∀ i, J i → Fin (q i) → X₁ → X₂ → Block Y)
    (u : ∀ i, J i → Fin (q i) → X₁) (v : ∀ i, J i → Fin (q i) → X₂)
    (ok : Paint (Space.fin (draw j.base h)).scan
      (fun i => B i.1.1 i.1.2 i.2 (u i.1.1 i.1.2 i.2) (v i.1.1 i.1.2 i.2))) :
    Built ρ t H z w x S
      (fun i ξ => ∑ a', atom (P i a') (rise (area (L i a'))) (pin (l i a') (d i a'))
        (route (L i a') V (a i a') ξ (B i a') (u i a') (v i a'))) (calls Y) := by
  let b' (i : ι) (y : J i) (e : Fin (q i)) := B i y e (u i y e) (v i y e)
  let E (i : ι) (y : J i) : Term (S i) (fun _ => (0:Abel.Sq (C i)))
      (I i) (W i) Y (G i) := {
    P := P i y
    d := (∏ z, (b' i y z).weight) • pin (l i y) (d i y)
    A := area (L i y)
    k := scatter (L i y) (fun z => (b' i y z).route) (fun _ => (none,none))
    a := spread (L i y) (a i y)
    p_sparse := p.sparse i y
    d_sparse := Abel.Shared.pin_sparse _ _ _
    comm := fun _ => .zero_right _
    clear := fun _ hi => scatter_out _ _ _ hi }
  have data : TermData (ι:=Σ i, J i) (X:=fun j => X j.1) (C:=fun j => C j.1)
      (D:=fun j => D j.1) (I:=fun j => I j.1) (W:=fun j => W j.1)
      (r.via j.base) (s.via j.base) (z.via j.base) (w.via j.base)
      (x.via j.base) (S:=fun i => S i.1) (G:=fun i => G i.1)
      (Z:=fun _ _ => 0) (fun i => E i.1 i.2) :=
    Placed.run (B:=fun i => b' i.1 i.2) o m ok p.coeff
      (l:=fun i => l i.1 i.2) (d:=fun i => d i.1 i.2)
      (read.get j.base _ j.token) (write.get j.base _ j.token)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine (F.synthesize (E:=E) fit V data).congr fun i => ?_
  apply congrArg (tag _)
  apply congrArg (S i).lift
  funext ξ
  apply sum_congr rfl
  intro y _
  rw [route,batch_move,←Abel.Shared.atom_weight]
  rfl
end
end Sharp.Uniform.Zed

/-! # The first calculation with no erased digits -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 440000
variable {ι : Type} {mode : Bool} {b : Bench mode ι}

variable {D I X : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {x : Space b X} {r : Space b I} {s : Space b D}
    {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}

variable {C W J T : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : Space b C} {w : Space b W} {j : Space b J} {t : Space b T} {k : ι → ℕ} {ρ : Tariff ι}

variable {H : Hall r s Y k}
open Abel.Cell (Seat Block)
open Abel.Shared (Line)
variable {q : ι → ℕ} {h : b.PolyWord q} {L : ∀ i, J i → Seat (I i) (q i)}
    {a : ∀ i, J i → Line (S i) (G i) (q i)} {P : Matrices J C} {d : ∀ i, J i ↪ W i}

open Abel.Cell (Digits)
variable {m e : ∀ i, J i → Finset (Fin (q i))}
    {wCap : Small b.size (fun i => Fintype.card Y ^ q i)}

open Abel.Cell (packet packet_plain)
variable {V : Abel.Digit.Device Y U} {g : ∀ i, J i ↪ Digits Y (q i)}
   {v : ∀ i, J i → Fin (q i) → Y ⊕ U}

theorem Feed.normal (F : Feed ρ t H z (letters h Y wCap) x S G)
    (fit : ∀ i, j.n i * ((letters h Y wCap).n i * (letters h Y wCap).n i) ≤ k i)
    (sg : Trit.Signed V) (p : Lines j z P)
    (o : Seats j r h L) (l : Score j x s a) (b₁ : Badges j h m) :
    Built ρ t H z (letters h Y wCap) x S
      (fun i ξ => ∑ y, Abel.Shared.panel (L i y) (P i y)
        (packet (L i y) V (a i y) ξ ∅ (m i y))) (calls Y) := by
  let w := letters h Y wCap
  let g := Func.fst j (w.prod w)
  let d := (Func.snd j (w.prod w)).comp (Func.fst w w)
  let e := (Func.snd j (w.prod w)).comp (Func.snd w w)
  have a₁ := F.routes fit V (p.pick g) (o.pick g) (l.pick g) d e
    (fun i y => Block.normal V (m i y.1)) (fun _ y => y.2.1) (fun _ y => y.2.2)
    (Paint.normal (m:=fun i => m i.1.1 i.1.2.1) (v:=fun i => i.2) sg
      (Pred.scan (b₁.pick g)) (Text.read d) (Text.read e))
  exact a₁.of_eq fun i ξ => by simp only [Fintype.sum_prod_type,Abel.Shared.panel,packet_plain,Function.comp_apply]
end
end Sharp.Uniform.Zed
