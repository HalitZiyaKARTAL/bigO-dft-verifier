import Submission.Sharp.UniformFinite
import Submission.Sharp.UniformZBundleRun
import Submission.Sharp.CSharing

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Iterating an indexed assignment inside a polynomial setup -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {N : ι → ℕ}

variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}

theorem Space.runFold (h : b.PolyWord N) (u : ∀ i, ℕ → X i)
    (init : b.PolyWord fun i => x.rank i (u i 0))
    (step : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ j, c.PolyWord j → (∀ t, j t < N (f t)) →
      c.PolyWord (fun t => x.rank (f t) (u (f t) (j t))) →
      c.PolyWord fun t => x.rank (f t) (u (f t) (j t + 1))) :
    b.PolyWord fun i => x.rank i (u i (N i)) := by
  let a i j := x.rank i (u i j)
  refine ⟨loop (t:=w) h a init.dry ?_,x.size.small.mono fun i => (x.id i _).isLt.le⟩
  let d := b.climbs N w a
  have j : d.PolyReads (b.scan N) _root_.id := ⟨Can.first.pair Can.second.fst,Small.self _⟩
  have z : d.PolyWord (fun y => a y.i y.j) :=
    ⟨PolyMoves.token (t:=w) b N b.size a,(x.size.small.reindex During.i).mono fun i =>
      (x.id i.i _).isLt.le⟩
  exact (step (j.next (PolyReads.scan b N)) _ (draw j (scanIndex h)) During.hj z).dry

namespace Space

def advance (x : Space b X) (y : Space b Y)
    (F : ∀ i, Y i → X i → X i) (i : ι) (p : X i) : ℕ → X i
  | 0 => p
  | j+1 => if h : j < y.n i then
      F i ((y.id i).symm ⟨j,h⟩) (advance x y F i p j)
    else p

theorem access {j : κ → ℕ} (_e : c.PolyReads b f) (h : c.PolyWord j)
    (v : ∀ t, j t < x.n (f t)) :
    c.PolyWord fun t => x.rank (f t) ((x.id (f t)).symm ⟨j t,v t⟩) :=
  h.congr fun t => by simp [rank]

theorem fold_assign {F : ∀ i, Y i → X i → X i}
    (h : Func (x.via y.base) (x.via y.base) (fun i => F i.1 i.2)) :
    Func x x (fun i a => advance x y F i a (y.n i)) := by
  constructor
  intro κ c f e u v
  refine runFold (x:=x.via e) (draw e y.size)
    (fun t => advance x y F (f t) (u t)) v ?_
  intro μ d g p j z le hu
  have a := y.select (p.next e) _ (access (x:=y) (p.next e) z le)
  exact (h.get a _ hu).congr fun i => by rw [advance,dite_eq_left (le i)]; rfl
end Space
end
end Sharp.Uniform

/-! # Effective finite additive groups -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {N : ι → ℕ}

set_option synthInstance.maxSize 2600
variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] {x : Space b X} {y : Space b Y}
  {u v : ∀ i, X i}

structure GroupOps (x : Space b X) : Prop where
  zero : b.PolyWord fun i => x.rank i 0
  minus : Func x x (fun _ u => -u)
  plus : Func (x.prod x) x (fun _ p => p.1 + p.2)

namespace GroupOps
variable (g : GroupOps x)

include g

theorem via (e : c.PolyReads b f) : GroupOps (x.via e) :=
  ⟨draw e g.zero,g.minus.via e,g.plus.via e⟩

theorem neg (a : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => x.rank i (-u i) :=
  g.minus.get (PolyReads.along b id) u a

theorem add (a : b.PolyWord fun i => x.rank i (u i)) (d : b.PolyWord fun i => x.rank i (v i)) :
    b.PolyWord fun i => x.rank i (u i + v i) :=
  g.plus.get (PolyReads.along b id) (fun i => (u i,v i)) (Space.pair (x:=x) (y:=x) a d)

theorem sub (a : b.PolyWord fun i => x.rank i (u i)) (d : b.PolyWord fun i => x.rank i (v i)) :
    b.PolyWord fun i => x.rank i (u i - v i) :=
  (g.add a (g.neg d)).congr fun _ => by rw [sub_eq_add_neg]

theorem scale (n : b.PolyWord N) (a : b.PolyWord fun i => x.rank i (u i)) :
    b.PolyWord fun i => x.rank i (N i • u i) := by
  refine Space.runFold (x:=x) n (fun i j => j • u i) (g.zero.congr fun _ => by simp) ?_
  intro κ c f e j _ _ h
  exact ((g.via e).add h (draw e a)).congr fun _ => by rw [succ_nsmul]; rfl
end GroupOps
end
end Sharp.Uniform.Zed

/-! # Product and power representations carry pointwise group operations -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

set_option synthInstance.maxSize 2600
variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] {x : Space b X} {y : Space b Y}
  {u v : ∀ i, X i}

namespace GroupOps
variable (g : GroupOps x)

include g

theorem prod [∀ i, AddCommGroup (Y i)] (d : GroupOps y) : GroupOps (x.prod y) := by
  refine ⟨Space.pair (x:=x) (y:=y) g.zero d.zero,?_,?_⟩
  · exact ((Func.fst x y).comp g.minus).pair ((Func.snd x y).comp d.minus)
  · let f := Func.fst (x.prod y) (x.prod y)
    let t := Func.snd (x.prod y) (x.prod y)
    exact (((f.comp (Func.fst x y)).pair (t.comp (Func.fst x y))).comp g.plus).pair
      (((f.comp (Func.snd x y)).pair (t.comp (Func.snd x y))).comp d.plus)

theorem power [∀ i, Fintype (Y i)] (y : Space b Y)
    (cap : Small b.size fun i => x.n i ^ y.n i) :
    GroupOps (y.arr x cap) := by
  refine ⟨Space.write (x:=y) (y:=x) (v:=fun _ _ => 0) (draw y.base g.zero),?_,?_⟩
  · constructor
    intro κ c f e u r
    refine Space.build (x:=y.via e) (y:=x.via e)
      (cap:=(cap.reindex _).trans e.size) (v:=fun j => -(u j)) ?_
    intro μ d p w t h
    let a := w.next e
    exact (g.via a).neg (Space.read (x:=y.via a) (y:=x.via a)
      (cap:=(cap.reindex _).trans a.size) (v:=fun j => u (p j)) (draw w r) h)
  · constructor
    intro κ c f e u r
    have first := (Func.fst (y.arr x cap) (y.arr x cap)).get e u r
    have last := (Func.snd (y.arr x cap) (y.arr x cap)).get e u r
    refine Space.build (x:=y.via e) (y:=x.via e)
      (cap:=(cap.reindex _).trans e.size) (v:=fun j => (u j).1 + (u j).2) ?_
    intro μ d p w t h
    let a := w.next e
    exact (g.via a).add
      (Space.read (x:=y.via a) (y:=x.via a)
        (cap:=(cap.reindex _).trans a.size) (v:=fun j => (u (p j)).1) (draw w first) h)
      (Space.read (x:=y.via a) (y:=x.via a)
        (cap:=(cap.reindex _).trans a.size) (v:=fun j => (u (p j)).2) (draw w last) h)
end GroupOps
end
end Sharp.Uniform.Zed

/-! # Interface for the homogeneous small-order Fourier reduction -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Pro9.B10.Q64 (Y)
noncomputable section
set_option maxHeartbeats 220000
open Abel.Shared (count rounds)
variable {ι κ : Type} {b : Bench false ι} {c : Bench false κ} {f : κ → ι}
    {D T U : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

def Fourier (s : Space b D) (G : ∀ i, Abel.Tone (D i)) (t : Space b T)
    (n W : ι → ℕ) : Prop :=
  ∃ h : b.PolyWord n, ∃ cap : Small b.size (fun i => s.n i ^ n i),
    Copies ((Space.fin h).arr s cap) t (fun _ => 0)
      (fun i => Abel.tensor (fun _ : Fin (n i) => (G i).matrix)) W

structure Basis (s : Space b D) (G : ∀ i, Abel.Tone (D i)) : Prop where
  group : GroupOps s
  compute : ∀ {κ : Type} {c : Bench false κ} {f : κ → ι}, c.PolyReads b f →
    ∀ a d : ∀ j, D (f j), c.PolyWord (fun j => s.rank (f j) (a j)) →
      c.PolyWord (fun j => s.rank (f j) (d j)) →
      c.Computes sc (fun j => (G (f j)).χ (a j) (d j))

def Child (s : Space b D) (G : ∀ i, Abel.Tone (D i)) (t : Space b T)
    (q B : ι → ℕ) (A : ℕ) : Prop :=
  ∀ {κ : Type} {c : Bench false κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
  ∀ l : κ → ℕ, c.PolyWord l → (∀ j, l j ≤ rounds (q (f j))) →
    Fourier (s.via e) (fun j => G (f j)) (t.via e)
      (fun j => q (f j)*q (f j)*count (q (f j)) (l j))
      (fun j => A*((Abel.Shared.width (q (f j)) (B (f j)) (l j)).sqrt+1))

def panelBits (C m q B : ℕ) := C*(m + Abel.Shared.width q B 0) + 2^(C*q)

def panelRate (C A m q R B : ℕ) :=
  C*A*((m.sqrt+1)*((Abel.Shared.width q B 0).sqrt+1)/(R*R)+1)

def Panel (C : ℕ) : Prop :=
  ∀ {ι : Type} {b : Bench false ι} {D T U : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {t : Space b T} {y : Space b U}
    {m q R B ord : ι → ℕ} {A : ℕ}, 1 ≤ A →
    Basis s G →
    b.PolyWord m → b.PolyWord q → b.PolyWord R → b.PolyWord B → b.PolyWord ord →
    (∀ i, 2 ≤ R i) →
    (∀ i, C*(Y (m i) + R i*R i) ≤ q i) →
    (∀ i, (2^(C*(Y (R i))^2))^2*(R i)^4 ≤ (m i).sqrt) →
    (∀ i, Fintype.card (D i) ≤ 2^B i) →
    (∀ i, 2 ≤ ord i) → (∀ i, ord i ≤ 2^(q i/4)) →
    (∀ i x z, (G i).χ x z ^ ord i = 1) →
    ((∀ i, 2^(C*q i) ≤ B i) ∨ (∀ i, q i ^ C ≤ B i ∧ B i ≤ 2^q i)) →
    (∀ i, t.n i * 2^panelBits C (m i) (q i) (B i) ≤ y.n i) →
    Child s G t q B A →
    Small b.size (fun i => s.n i ^ (2*m i*count (q i) 0)) →
    Fourier s G y (fun i => 2*m i*count (q i) 0)
      (fun i => panelRate C A (m i) (q i) (R i) (B i))
end
end Sharp.Uniform.Zed
