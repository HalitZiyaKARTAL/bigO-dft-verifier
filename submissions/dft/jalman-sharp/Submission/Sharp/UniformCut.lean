import Submission.Sharp.UniformZBundleRun
import Submission.Sharp.UniformStock
import Submission.Sharp.UniformFinite
import Submission.Sharp.SharedBound

set_option autoImplicit false

/-! # Uniform sign tags on a fixed number of bit registers -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
open Function Cluster Shared
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y L : ι → Type} {x : Space b X} {y : Space b Y} {l : Space b L}
    {A : Mat X X} {k : ι → ℕ}

theorem Space.updated [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {cap : Small b.size fun i => x.n i ^ y.n i} {p : ∀ i, Y i}
    {u : ∀ i, Y i → X i} {v : ∀ i, X i}
    (a : b.PolyWord fun i => (y.arr x cap).rank i (u i))
    (s : b.PolyWord fun i => y.rank i (p i)) (z : b.PolyWord fun i => x.rank i (v i)) :
    b.PolyWord fun i => (y.arr x cap).rank i (update (u i) (p i) (v i)) := by
  apply Space.build
  intro κ c f e t w
  have val := Space.read (x:=y.via e) (y:=x.via e) (cap:=(cap.reindex f).trans e.size)
    (u:=t) (v:=fun j => u (f j)) (draw e a) w
  refine (iteN (Space.eq (x:=y.via e) (u:=t) (u':=fun j => p (f j)) w (draw e s))
    (draw e z) val).congr fun j => ?_
  by_cases eq : t j = p (f j)
  · rw [ite_eq_left eq,eq,update_self]
  rw [ite_eq_right eq,update_of_ne eq]
  rfl

theorem Entry.put [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, DecidableEq (X i)] {cap : Small b.size fun i => x.n i ^ y.n i}
    {p : ∀ i, Y i} (h : Entry x x A) (s : b.PolyWord fun i => y.rank i (p i)) :
    Entry (y.arr x cap) (y.arr x cap) (fun i => Sites.put (p i) (A i)) := by
  constructor
  intro κ c f e u v a t
  let l := (cap.reindex _).trans e.size
  let r j := p (f j)
  have z := draw e s
  have k := Space.read (x:=y.via e) (y:=x.via e) (cap:=l) (u:=r) (v:=u) a z
  have m := Space.read (x:=y.via e) (y:=x.via e) (cap:=l) (u:=r) (v:=v) t z
  have w := Space.updated (x:=x.via e) (y:=y.via e) (cap:=l) (p:=r)
    (u:=u) (v:=fun i => v i (r i)) a z m
  have eq := Space.eq (x:=(y.via e).arr (x.via e) l) (u:=fun i => update (u i) (r i) (v i (r i)))
    (u':=v) w t
  exact Weight.branch eq (h.get e _ _ k m) Weight.zero

theorem Entry.gamma (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    {p : ∀ i, Fin (k i)} (s : b.PolyWord fun i => (p i).val) :
    Entry (Space.cube h cap) (Space.cube h cap) (fun i => Cluster.gamma (p i)) := by
  constructor
  intro κ c f e u v a z
  let l := (cap.reindex f).trans e.size
  let r j := p (f j)
  have t : CubeWord c v := ⟨z⟩
  have w : CubeWord c u := ⟨a⟩
  have m := CubeWord.single (draw e h) l (j:=r) (draw e s)
  exact Weight.branch (w.eq (t.add m (draw e h) l))
    (Weight.gammaSign (draw e h) l (p:=r) (draw e s) t) Weight.zero
variable (D : Type) [Fintype D] [DecidableEq D]

def stack (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    (large : Small b.size fun i => (2^k i)^Fintype.card (Option D)) :=
  (Space.fixed (Option D)).arr (Space.cube h cap) large

def place (l : Space b L) (s : ∀ i, l.n i ≤ k i) (i : ι) : L i ↪ Fin (k i) :=
  (l.id i).toEmbedding.trans (Fin.castLEEmb (s i))

theorem Lines.tags [∀ i, Fintype (L i)] (h : b.PolyWord k) (cap : Small b.size fun i => 2^k i)
    (large : Small b.size fun i => (2^k i)^Fintype.card (Option D))
    (s : ∀ i, l.n i ≤ k i) (t : Option D) :
    Lines l (stack D h cap large) (fun i => signs (place l s i) t) := by
  constructor
  · have a := Entry.gamma (draw l.base h) (cap.reindex Sigma.fst)
      (p:=fun j => place l s j.1 j.2) l.token
    exact a.put (y:=Space.fixed (Option D)) (cap:=large.reindex Sigma.fst) (p:=fun _ => t)
      (.wc ((Fintype.equivFin _) t).val)
  · exact fun i j => (signs_ok (place l s i) t).sparse j
end
end Sharp.Uniform
