/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Solve

noncomputable section
open scoped Classical
open Finset
namespace Boost
variable {l : ℕ} {D : Domain} (C : Cover l D) {I : Type}

def channel {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) (q : Request C n j)
    (f g : Fin n → ℤ) : ℤ :=
  ∑ r ∈ records C T G q, f r.1 * g r.2.1

structure Weights (n k : I → ℕ) (e : I → Val) (w : ∀ i, Fin (k i) → Fin (n i) → ℤ) : Prop where
  fast : FastZ (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e k) (n ∘ Sigma.fst))
    (fun a => w a.1.1 a.1.2 a.2)
  poly : Poly (n ∘ Sigma.fst ∘ Sigma.fst)
    (fun a : Idx (n ∘ (Sigma.fst : Idx k → I)) => (w a.1.1 a.1.2 a.2).natAbs)

def answers {n d j k : ℕ} (T : Trial n d) (G : Rows C.p j d) (q : Request C n j)
    (f g : Fin k → Fin n → ℤ) := Val.tab fun a => .num (channel C T G q (f a) (g a))

abbrev ReqIdx {n d j : I → ℕ} (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows C.p (j i) (d i)) :=
  Σ i, ↥(requests C (T i) (G i))

def BatchOK : Prop :=
  ∀ {I : Type} {n d j s k : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) [NeZero C.p]
    (f g : ∀ i, Fin (k i) → Fin (n i) → ℤ) (post : ∀ i, Request C (n i) (j i) → ℤ),
  Ready n d e T → MatrixOK n d e j G → (∀ i, j i ≤ s i) → (∀ i, n i < 2^(1097334*l*s i)) →
  Slow n k → FastN n e k → Weights n k e f → Weights n k e g →
  FastZ (n ∘ Sigma.fst) (fun a : ReqIdx C T G =>
    .pair (ext e n ⟨a.1,a.2.val.2.1⟩) (answers C (T a.1) (G a.1) a.2.val (f a.1) (g a.1)))
    (fun a => post a.1 a.2.val) →
  Can n e (fun i => meter l (s i)) (fun i => .num (∑ q ∈ requests C (T i) (G i), post i q))

def ScoreOK (m : ℕ) : Prop :=
  ∀ {I : Type} {n d j s : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) [NeZero C.p],
  Ready n d e T → MatrixOK n d e j G → (∀ i, j i ≤ s i) → (∀ i, n i < 2^(1097334*l*s i)) →
  Poly n (fun i => potential C (T i) (G i) m) ∧
  Can n e (fun i => meter l (s i)) (fun i => .nat (potential C (T i) (G i) m))

def DetectOK (m : ℕ) : Prop :=
  ∀ {I : Type} {n d s : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (s i) (d i)) [NeZero C.p],
  Ready n d e T → MatrixOK n d e s G → (∀ i, n i < 2^(1097334*l*s i)) →
  (∀ i, (T i).Sound) → (∀ i q, q ∈ requests C (T i) (G i) → (support C (T i) (G i) q).card ≤ 2*C.p^m) →
  Can n e (fun i => meter l (s i)) (fun i => (T i).out)

def CountOK (p : ℕ) : Prop :=
  ∀ {I : Type} {n d j : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows p (j i) (d i)) [NeZero p],
  Ready n d e T → MatrixOK n d e j G → Can n e n (fun i => .nat (collisions (T i) (G i)))

def PruneOK (m : ℕ) : Prop :=
  ∀ {I : Type} {n d s : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (s i) (d i)) [NeZero C.p],
  Ready n d e T → MatrixOK n d e s G → (∀ i, n i < 2^(1097334*l*s i)) →
  (∀ i, (T i).Tags) → (∀ i, (T i).Modes C.p) → (∀ i, (T i).Sound) →
  (∀ i, potential C (T i) (G i) m = 0) → (∀ i, collisions (T i) (G i) * n i ≤ meter l (s i)) →
  Can n e (fun i => meter l (s i)) (fun i => (T i).out)

end Boost
