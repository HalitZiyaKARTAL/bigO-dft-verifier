import Submission.Sharp.CyclicShape
import Submission.Sharp.UniformPredicate

set_option autoImplicit false

/-! # Reading, writing and decoding mixed-radix arrays -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
namespace Shape
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
variable {s : ι → Shape}

structure Info (b : Bench mode ι) (s : ι → Shape) : Prop where
  len : b.PolyWord fun i => (s i).l
  get : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ a : ∀ j, Fin (s (f j)).l, c.PolyWord (fun j => (a j).val) →
      c.PolyWord fun j => (s (f j)).r (a j)
  cap : Small b.size fun i => (s i).N

namespace Info
variable (g : Info b s)

include g

theorem via (e : c.PolyReads b f) : Info c (fun i => s (f i)) :=
  ⟨draw e g.len,fun t => g.get (t.next e),(g.cap.reindex _).trans e.size⟩

theorem upto {n : ι → ℕ} (hn : b.PolyWord n) (p : ∀ i, n i ≤ (s i).l) :
    b.PolyWord fun i => extent (s i).r (n i) := by
  let state i j := extent (s i).r j
  refine ⟨loop (t:=w) hn state (Can.wc 1) ?_,g.cap.mono fun i => (s i).good.extent_le (p i)⟩
  let d := b.climbs n w state
  have v : d.PolyWord (fun j => state j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b n b.size state,(g.cap.reindex During.i).mono fun j =>
      (s j.i).good.extent_le (le_trans j.hj.le (p j.i))⟩
  have e : d.PolyReads (b.scan n) id := ⟨Can.first.pair Can.second.fst, Small.self _⟩
  have u := g.get (e.next (PolyReads.scan b n))
    (fun j => ⟨j.j,lt_of_lt_of_le j.hj (p j.i)⟩) (draw e (scanIndex hn))
  exact (v.mul u).dry

theorem total : b.PolyWord fun i => (s i).N := g.upto g.len (fun _ => le_rfl)

def space : Space b (fun i => (s i).Coord) :=
  ⟨_,fun i => (s i).decode.symm,g.total⟩

theorem read {v : ∀ i, (s i).Coord} {a : ∀ i, Fin (s i).l}
    (x : b.PolyWord (fun i => g.space.rank i (v i))) (k : b.PolyWord fun i => (a i).val) :
    b.PolyWord fun i => (v i (a i)).val := by
  have p := g.upto (k.add (.wc 1)) (fun i => (a i).isLt)
  have t := g.get (PolyReads.along b id) a k
  refine ((x.div (g.total.div p)).residue t).congr ?_
  intro i
  change (((s i).decode ((s i).decode.symm (v i))) (a i)).val = _
  rw [Equiv.apply_symm_apply]

theorem build {v : ∀ i, (s i).Coord}
    (h : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
      ∀ a : ∀ j, Fin (s (f j)).l, c.PolyWord (fun j => (a j).val) →
        c.PolyWord fun j => (v (f j) (a j)).val) :
    b.PolyWord fun i => g.space.rank i (v i) := by
  refine g.space.choice v ?_
  intro κ c f e a p
  refine (Pred.all (x:=Space.fin (draw e g.len))
    (P:=fun i t => (a i t).val = (v (f i) t).val) ?_).of_iff ?_
  · constructor
    intro μ d u w t k
    exact Decides.eq ((g.via (w.next e)).read (a:=t) (v:=fun j => a (u j)) (draw w p) k)
      (h (w.next e) t k)
  intro i
  exact ⟨fun h t => by rw [h], fun h => funext fun t => Fin.ext (h t)⟩
end Info
end Shape
end
end Sharp.Cyclic
