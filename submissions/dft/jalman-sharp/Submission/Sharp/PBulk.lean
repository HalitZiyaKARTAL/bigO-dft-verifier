import Submission.Sharp.UniformRecipe
import Submission.Sharp.UniformZCast
import Submission.Sharp.CRowSize

set_option autoImplicit false

/-! # Shared sparse combinations of arbitrary paired subarrays -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 7800
open Sharp.Abel (cx)

structure Token where
  X : Type
  [fin : Fintype X]
  [de : DecidableEq X]
  [inh : Nonempty X]
  A : Abel.Sq X
  square : A*A=1

attribute [instance] Token.fin Token.de Token.inh

abbrev Paper (I : Type) (w : Token) := I → w.X
set_option synthInstance.maxSize 1400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {q : ι → ℕ} {w : ι → Token} {I T : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {s : Space b I} {t : Space b T} {ρ : Tariff ι}
    {n : ℕ}

structure Sheet (s : Space b I) (w : ι → Token) where
  pair : Space b (fun i => (w i).X)
  large : Small b.size (fun i => pair.n i ^ s.n i)

namespace Sheet
variable (h : Sheet s w)

abbrev page : Space b (fun i => Paper (I i) (w i)) := s.arr h.pair h.large

def via (e : c.PolyReads b f) : Sheet (s.via e) (fun i => w (f i)) :=
  ⟨h.pair.via e,(h.large.reindex _).trans e.size⟩
end Sheet

variable {G C J : ι → Type}
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (J i)]
    {g : Space b G} {z : Space b C} {j : Space b J}
    {h : Sheet s w} {d : ι → ℕ}
    {P : Uniform.Matrices J C} {A : ∀ i, J i → Finset (I i)}

def flatSum (P : Uniform.Matrices J C) (A : ∀ i, J i → Finset (I i)) (w : ι → Token) :
    Mat (fun i => C i × Paper (I i) (w i)) (fun i => C i × Paper (I i) (w i)) :=
  fun i => ∑ u, cx (P i u) ⊗ₖ Abel.RowBatch.stamped (A i u) (w i).A

def Batch (ρ : Tariff ι) (g : Space b G) (h : Sheet s w) (q d : ι → ℕ) (n : ℕ) : Prop :=
  ∀ {C J : ι → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (J i)] {z : Space b C} {j : Space b J}
    {P : Uniform.Matrices J C} {A : ∀ i, J i → Finset (I i)},
    Uniform.Lines j z P →
    Mask (s.via j.base) (fun l => A l.1 l.2) →
    (∀ i u, (A i u).card ≤ q i) →
    (∀ i, j.n i ≤ 2^q i) →
    (∀ i, z.n i * h.page.n i ≤ 2^d i) →
    Cost ρ (z.prod h.page) g (flatSum P A w) n

structure Bulk (ρ : Tariff ι) (g : Space b G) (h : Sheet s w) (q d : ι → ℕ) (n : ℕ) : Prop where
  run : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    Batch (ρ.via f) (g.via e) (h.via e) (fun j => q (f j)) (fun j => d (f j)) n

theorem Bulk.via (p : Bulk ρ g h q d n) (e : c.PolyReads b f) :
    Bulk (ρ.via f) (g.via e) (h.via e) (fun j => q (f j)) (fun j => d (f j)) n :=
  ⟨fun a => p.run (a.next e)⟩

theorem Bulk.apply (p : Bulk ρ g h q d n) : Batch ρ g h q d n :=
  p.run (PolyReads.along b id)
end
end Sharp.Uniform.Zed
