import Submission.Sharp.UniformProgramTop

set_option autoImplicit false

/-! # Effective concatenation of the terminal singleton lists -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {q : ι → ℕ}

open Abel.Shared (Line count rounds digit)
attribute [local irreducible] digit rounds count tower
variable {D X J Z : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}
    {s : Space b D} {j : Space b J} {z : Space b Z} {S : ∀ i, Abel.Spectrum (X i)}
    {G : ∀ i, Abel.Tone (D i)}

namespace Tree

def singles (s : Space b D) := (Space.fin (.wc 1)).arr s
  (s.size.small.mono (fun i => by change s.n i ^ 1 ≤ s.n i;rw [pow_one]))

theorem together_tracks (h : b.PolyWord q) {cq : Small b.size fun i => s.n i ^ q i}
    {a : ∀ i, Fin (q i) → X i → Fin 1 → D i}
    (v : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
      ∀ p : ∀ j, Fin (q (f j)), c.PolyWord (fun j => (p j).val) →
      Tracks (x.via e) ((singles s).via e) (fun j => S (f j))
        (fun j => (G (f j)).power (Fin 1)) (fun j => a (f j) (p j))) :
    Tracks x ((Space.fin h).arr s cq) S (fun i => (G i).power (Fin (q i)))
      (fun i ξ j => a i j ξ 0) := by
  constructor
  intro κ c f e z w
  let r := Space.fin (draw e h)
  let d := r.base.next e
  let F (i : κ) (j : Fin (q (f i))) (ξ : X (f i)) :=
    (G (f i)).χ (a (f i) j ξ 0) (z i j)
  refine Carrier.prod (a:=F) r ?_
  have y := v d Sigma.snd r.token
  have p : r.scan.PolyWord (fun i => s.rank (f i.1) (z i.1 i.2)) :=
    Space.read (x:=Space.fin (draw d h)) (y:=s.via d) (cap:=(cq.reindex _).trans d.size)
      (v:=fun i => z i.1) (u:=Sigma.snd) (draw r.base w) r.token
  let one : Space r.scan (fun _ => Fin 1) := Space.fin (.wc 1)
  have b : r.scan.PolyWord fun i => (singles s).rank (f i.1) (fun _ => z i.1 i.2) :=
    Space.write (x:=one) (y:=s.via d)
      (cap:=((s.via d).size.small.mono fun _ => by simp [one,Space.fin]))
      (v:=fun i _ => z i.1 i.2) (draw one.base p)
  refine (y.get (PolyReads.along r.scan id) (fun i _ => z i.1 i.2) b).congr ?_
  intro i ξ
  simp [F]

theorem together_trace (h : b.PolyWord q) {cq : Small b.size fun i => s.n i ^ q i}
    {a : ∀ i, Line (S i) ((G i).power (Fin 1)) (q i)}
    (v : Guided x (singles s) a) :
    Trace x ((Space.fin h).arr s cq) (fun i => Line.merge (a i)) := by
  constructor
  · exact together_tracks h (a:=fun i j => (a i j).x) (fun e p w => (v.get e p w).left)
  · exact together_tracks h (a:=fun i j => (a i j).y) (fun e p w => (v.get e p w).right)
end Tree
end
end Sharp.Uniform.Zed
