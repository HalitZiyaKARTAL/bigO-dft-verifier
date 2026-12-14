/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBasic
import Submission.Boost.Fast

noncomputable section
open scoped Classical
namespace Boost

variable {n d : ℕ}

def Trial.yes (T : Trial n d) : Prop :=
  ∃ a ∈ T.Ls, ∃ b ∈ T.Rs, ∃ c ∈ T.Us, T.l a + T.r b = T.u c

def Trial.Sound (T : Trial n d) : Prop :=
  ∀ a ∈ T.Ls, ∀ b ∈ T.Rs, ∀ c ∈ T.Us, T.l a + T.r b = T.u c → T.L a + T.R b = T.U c

def Trial.out (T : Trial n d) := Val.num (if T.yes then 1 else 0)

section
variable {I : Type} (n d : I → ℕ) (e : I → Val)

structure Feed (S : ∀ i, Finset (Fin (n i))) (V : ∀ i, Fin (n i) → Fin (d i) → ℤ)
    (w : ∀ i, Fin (n i) → ℤ) : Prop where
  mask : FastP (n ∘ Sigma.fst) (ext e n) (fun j => j.2 ∈ S j.1)
  digit : FastZ (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e n) (d ∘ Sigma.fst))
    (fun j => V j.1.1 j.1.2 j.2)
  small : ∃ g : ℕ, ∀ i a k, (V i a k).natAbs ≤ g
  mode : FastZ (n ∘ Sigma.fst) (ext e n) (fun j => w j.1 j.2)
  poly : Poly (n ∘ Sigma.fst) (fun j : Idx n => (w j.1 j.2).natAbs)

structure Ready (T : ∀ i, Trial (n i) (d i)) : Prop where
  short : Short n d
  width : FastN n e d
  left : Feed n d e (fun i => (T i).Ls) (fun i => (T i).L) (fun i => (T i).l)
  right : Feed n d e (fun i => (T i).Rs) (fun i => (T i).R) (fun i => (T i).r)
  target : Feed n d e (fun i => (T i).Us) (fun i => (T i).U) (fun i => (T i).u)

def matrix {p j d : ℕ} [NeZero p] (G : Rows p j d) := Val.tab fun i => vec (G i)

structure MatrixOK {p : ℕ} [NeZero p] (j : I → ℕ) (G : ∀ i, Rows p (j i) (d i)) : Prop where
  short : Short n j
  len : FastN n e j
  fast : Fast n e (fun i => matrix (G i))

end

def meter (l j : ℕ) : ℕ := 2^(2106643*l*j)

def Safe {l : ℕ} {D : Domain} (C : Cover l D) (m g n d s : ℕ) : Prop :=
  n < 2^(1097334*l*s) ∧
  (8*C.maps*2^(2194680*l)*2^(555584*l*m))^s *
    (n^(2*m+1)*d^(2*m)*((2*m).factorial*g^(2*m))^2) < (C.p^(2*m))^s ∧
  8^s * (2*n^2) * n ≤ C.p^s * meter l s

def TrialOK {l : ℕ} {D : Domain} (C : Cover l D) (m g : ℕ) : Prop :=
  ∀ {I : Type} {n d s : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i)),
  Ready n d e T → Short n s → FastN n e s →
  (∀ i, Safe C m g (n i) (d i) (s i)) →
  (∀ i, (T i).Bounded g) → (∀ i, (T i).Tags) → (∀ i, (T i).Modes C.p) → (∀ i, (T i).Sound) →
  Can n e (fun i => meter l (s i)) (fun i => (T i).out)

end Boost
