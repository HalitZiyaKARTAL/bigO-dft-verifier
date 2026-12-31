import Submission.Sharp.Batch
import Submission.Sharp.UniformStock

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 7800

/-! # Computing tensor entries with sign-valued local factors -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {s : Space b I}
    [∀ i, Fintype (I i)]

theorem Sign.identity {X : Type} [DecidableEq X] (u v : X) :
    Sign ((1 : Matrix X X ℚ) u v) := by
  rw [Matrix.one_apply]; split <;> simp [Sign]

theorem Entry.tensor {A : ∀ i, I i → Matrix (X i) (Y i) ℚ}
    {large : Small b.size fun i => x.n i ^ s.n i} {cap : Small b.size fun i => y.n i ^ s.n i}
    (h : Entry (x.via s.base) (y.via s.base) (fun j => A j.1 j.2))
    (g : ∀ i a u v, Sign (A i a u v)) :
    Entry (s.arr x large) (s.arr y cap) (fun i => Sharp.tensor (A i)) := by
  constructor
  intro κ c f e u v a l
  let p := s.via e
  let r := p.base.next e
  have ux := Space.read (x:=s.via r) (y:=x.via r) (cap:=(large.reindex _).trans r.size)
    (u:=Sigma.snd) (v:=fun j => u j.1) (draw p.base a) p.token
  have vy := Space.read (x:=s.via r) (y:=y.via r) (cap:=(cap.reindex _).trans r.size)
    (u:=Sigma.snd) (v:=fun j => v j.1) (draw p.base l) p.token
  exact Weight.prod p (u:=fun j t => A (f j) t (u j t) (v j t))
    (h.get (s.select r Sigma.snd p.token) _ _ ux vy) (fun _ _ => g ..)
end
end Sharp.Uniform

/-! # Generating marker patterns by local sign matrices -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Marker
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X I : ι → Type} {x : Space b X} {s : Space b I}
    {A B : Mat X X} {P : ι → Prop}

theorem Entry.branch [DecidablePred P] (p : b.Decides P) (h : Entry x x A) (g : Entry x x B) :
    Entry x x (fun i => if P i then A i else B i) := by
  constructor
  intro κ c f e u v a l
  refine (Weight.branch (decidesVia p e) (h.get e u v a l) (g.get e u v a l)).congr fun i => ?_
  split <;> rfl

theorem Entry.E : Entry (Space.z2 (b:=b)) Space.z2 (fun _ => Marker.E) := by
  constructor
  intro κ c f e u v a l
  have p : ZWord c u := ⟨a⟩
  have q : ZWord c v := ⟨l⟩
  exact Weight.branch ((p.eq ZWord.one).both (q.eq ZWord.zero)) Weight.one Weight.zero

theorem Entry.Xor : Entry (Space.z2 (b:=b)) Space.z2 (fun _ => Marker.Xor) := by
  constructor
  intro κ c f e u v a l
  have p : ZWord c u := ⟨a⟩
  have q : ZWord c v := ⟨l⟩
  exact Weight.branch (p.eq (q.add ZWord.one)) Weight.one Weight.zero
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {m : ∀ i, Finset (I i)} {cap : Small b.size fun i => 2^s.n i}

theorem Sign.E {I : Type} [Fintype I] [DecidableEq I] (m : Finset I) (i : I) (u v : Bit) :
    Sign ((if i ∈ m then Marker.E else 1) u v) := by
  split
  · simp only [Marker.E,Matrix.of_apply]; split <;> simp [Sign]
  · exact Sign.identity ..

theorem Entry.rise (a : Mask s m) :
    Entry (s.arr Space.z2 cap) (s.arr Space.z2 cap) (fun i => Marker.rise (m i)) :=
  Entry.tensor (s:=s) (x:=Space.z2) (y:=Space.z2) (A:=fun i p => if p ∈ m i then Marker.E else 1)
    (Entry.branch (Pred.scan a) Entry.E Entry.one) (fun _ _ _ _ => Sign.E ..)

theorem Entry.flip (a : Mask s m) :
    Entry (s.arr Space.z2 cap) (s.arr Space.z2 cap) (fun i => Marker.flip (m i)) := by
  refine Entry.tensor (s:=s) (x:=Space.z2) (y:=Space.z2)
    (A:=fun i p => if p ∈ m i then Marker.Xor else 1)
    (Entry.branch (Pred.scan a) Entry.Xor Entry.one) ?_
  intro i p u v
  split
  · simp only [Marker.Xor,Matrix.of_apply]; split <;> simp [Sign]
  · exact Sign.identity ..
end
end Sharp.Uniform
