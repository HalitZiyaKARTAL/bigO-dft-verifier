import Submission.Sharp.UniformSharedTop
import Submission.Sharp.CShareClose

set_option autoImplicit false

/-! # Uniform lists of scalar sharing identities -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 7800
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}

set_option synthInstance.maxSize 2600
open Abel.Shared (Low High Program Line count rounds)

attribute [local irreducible] Abel.Shared.digit Abel.Shared.count Abel.Shared.rounds
variable {D X J Z : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {x : Space b X} {s : Space b D} {j : Space b J}
    {q : ι → ℕ} {S : ∀ i, Abel.Spectrum (X i)} {G : ∀ i, Abel.Tone (D i)}
    {goal : ∀ i, J i → X i → ℂ} {next : ∀ i, Z i → X i → ℂ}

structure Prepared (h : b.PolyWord q) (x : Space b X) (s : Space b D)
    (j : Space b J) (z : Space b Z)
    (A : ∀ i, Program (q i) 0 (S i) (G i) (goal i) (next i)) : Prop where
  line : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ a : ∀ i, J (f i), c.PolyWord (fun i => j.rank (f i) (a i)) →
      Guided (x.via e) (s.via e) (q:=fun i => q (f i)) (S:=fun i => S (f i))
        (G:=fun i => G (f i)) (fun i => (A (f i)).line (a i))
  low : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ l : ∀ i, Low (q (f i)),
    Mask (Space.fin (draw e h)) (fun i => (l i).1) →
    Mask (Space.fin (draw e h)) (fun i => (l i).2) →
      Money c (fun i => (A (f i)).alpha (l i)) ∧
      Mask (Space.fin (draw e h)) (fun i => (A (f i)).keep (l i))
  ids : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ a : ∀ i, J (f i), c.PolyWord (fun i => j.rank (f i) (a i)) →
    ∀ l : ∀ i, Low (q (f i)),
    Mask (Space.fin (draw e h)) (fun i => (l i).1) →
    Mask (Space.fin (draw e h)) (fun i => (l i).2) →
      c.PolyWord (fun i => z.rank (f i) ((A (f i)).first (a i) (l i))) ∧
      c.PolyWord (fun i => z.rank (f i) ((A (f i)).second (a i) (l i)))
  high : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ l : ∀ i, High (q (f i)), Mask (Space.fin (draw e h)) (fun i => (l i).val) →
      Money c (fun i => (A (f i)).beta (l i)) ∧
      Mask (Space.fin (draw e h)) (fun i => (A (f i)).extra (l i))
  phases : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ a : ∀ i, J (f i), c.PolyWord (fun i => j.rank (f i) (a i)) →
    ∀ l : ∀ i, High (q (f i)), Mask (Space.fin (draw e h)) (fun i => (l i).val) →
      Guided (x.via e) (s.via e) (q:=fun i => q (f i)) (S:=fun i => S (f i))
        (G:=fun i => G (f i)) (fun i => (A (f i)).phases (a i) (l i))

structure Series (h : b.PolyWord q) (x : Space b X) (s : Space b D)
    (j : Space b J) (S : ∀ i, Abel.Spectrum (X i)) (G : ∀ i, Abel.Tone (D i))
    (goal : ∀ i, J i → X i → ℂ) where
  n : ι → ℕ → ℕ
  value : ∀ i l, Fin (n i l) → X i → ℂ
  fits : ∀ i l, n i l ≤ 2^(Abel.Shared.Branch.tags*q i)
  word : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ l : κ → ℕ, c.PolyWord l → (∀ i, l i ≤ rounds (q (f i))+1) →
      c.PolyWord (fun i => n (f i) (l i))
  root : ∀ i, J i ≃ Fin (n i 0)
  rank : ∀ i u, (root i u).val = j.rank i u
  initial : ∀ i u, value i 0 (root i u) = goal i u
  last : ∀ i, n i (rounds (q i)+1) = 1
  trivial : ∀ i u ξ, value i (rounds (q i)+1) u ξ = 1
  step : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ l : κ → ℕ, c.PolyWord l → (∀ i, l i ≤ rounds (q (f i))) →
    ∀ (hn : c.PolyWord (fun i => n (f i) (l i)))
      (hn' : c.PolyWord (fun i => n (f i) (l i+1)))
      (hw : c.PolyWord (fun i => count (q (f i)) (l i)))
      (cap : Small c.size (fun i => s.n (f i) ^ count (q (f i)) (l i))),
    ∃ a : ∀ i, Program (q (f i)) 0 (S (f i))
        ((G (f i)).power (Fin (count (q (f i)) (l i))))
        (value (f i) (l i)) (value (f i) (l i+1)),
      Prepared (draw e h) (x.via e) ((Space.fin hw).arr (s.via e) cap)
        (Space.fin hn) (Space.fin hn') a

def ProgramTop (C : ℕ) : Prop :=
  ∀ {ι : Type} {b : Bench false ι} {D X J : ι → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (J i)]
    {s : Space b D} {G : ∀ i, Abel.Tone (D i)} {x : Space b X}
    {j : Space b J} {q ord : ι → ℕ} {S : ∀ i, Abel.Spectrum (X i)}
    {a : ∀ i, J i → Line (S i) ((G i).power (Fin (count (q i) 0))) (q i)}
    {h : b.PolyWord (fun i => count (q i) 0)}
    {cap : Small b.size (fun i => s.n i ^ count (q i) 0)},
    GroupOps s → ∀ hq : b.PolyWord q, b.PolyWord ord →
    (∀ i, C ≤ q i) → (∀ i, 2 ≤ ord i) → (∀ i, ord i ≤ 2^(q i/4)) →
    (∀ i a d, (G i).χ a d ^ ord i = 1) →
    Small b.size (fun i => 2^(2^(C*q i))) →
    (∀ i, j.n i ≤ 2^q i) →
    Guided (x.via j.base) (((Space.fin h).arr s cap).via j.base)
      (q:=fun i => q i.1) (S:=fun i => S i.1)
      (G:=fun i => (G i.1).power (Fin (count (q i.1) 0)))
      (fun i => a i.1 i.2) →
    Nonempty (Series hq x s j S G (fun i u => Line.value (a i u)))
end
end Sharp.Uniform.Zed
