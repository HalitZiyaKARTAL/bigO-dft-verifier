import Submission.Sharp.UniformFinite
import Submission.Sharp.UniformAlphabet

set_option autoImplicit false

/-! # Uniform permutations of array coordinates -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y S : ι → Type} {x : Space b X} {y : Space b Y} {s : Space b S}
    [∀ i, Fintype (S i)]

theorem Func.collected {F : ∀ i, X i → Y i} (p : Func x y F)
    {large : Small b.size fun i => x.n i ^ s.n i}
    {cap : Small b.size fun i => y.n i ^ s.n i} :
    Func (s.arr x large) (s.arr y cap) (fun i u a => F i (u a)) := by
  constructor
  intro κ c f e u a
  apply Space.build (x:=s.via e) (y:=y.via e) (cap:=(cap.reindex _).trans e.size)
    (v:=fun j v => F (f j) (u j v))
  intro μ d g r v z
  let k := r.next e
  exact p.get k _ (Space.read (x:=s.via k) (y:=x.via k) (cap:=(large.reindex _).trans k.size)
      (u:=v) (v:=fun i => u (g i)) (draw r a) z)
omit [(i : ι) → Fintype (S i)] in
theorem Func.focus {cap : Small b.size fun i => x.n i ^ s.n i}
    {u : ∀ i, S i} (p : b.PolyWord fun i => s.rank i (u i)) :
    Func (s.arr x cap) x (fun i v => v (u i)) :=
  ⟨fun e v a => Space.read (x:=s.via e) (y:=x.via e) (cap:=(cap.reindex _).trans e.size)
    (u:=fun _ => u _) (v:=v) a (draw e p)⟩
end
end Sharp.Uniform
