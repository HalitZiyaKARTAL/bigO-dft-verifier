/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Block
import Submission.Boost.Rows
import Submission.ThreeSum.TernaryPairedTensor

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost

structure Trial (n d : ℕ) where
  L : Fin n → Fin d → ℤ
  R : Fin n → Fin d → ℤ
  U : Fin n → Fin d → ℤ
  Ls : Finset (Fin n)
  Rs : Finset (Fin n)
  Us : Finset (Fin n)
  l : Fin n → ℤ
  r : Fin n → ℤ
  u : Fin n → ℤ

variable {n d j p l m : ℕ} {D : Domain}

abbrev Rows (p j d : ℕ) := Fin j → Fin d → ZMod p

def step (G : Rows p j d) (row : Fin d → ZMod p) : Rows p (j+1) d :=
  Fin.snoc G row

def hash (G : Rows p j d) (v : Fin d → ℤ) : Fin j → ZMod p :=
  fun i => ∑ k, G i k * (v k : ZMod p)

def clashes (G : Rows p j d) (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) :=
  (S ×ˢ S).filter fun ab => V ab.1 ≠ V ab.2 ∧ hash G (V ab.1) = hash G (V ab.2)

def collisions (T : Trial n d) (G : Rows p j d) : ℕ :=
  (clashes G T.Ls T.L).card + (clashes G T.Rs T.R).card

def clean (T : Trial n d) (G : Rows p j d) : Trial n d :=
  { T with Ls := T.Ls \ (clashes G T.Ls T.L).image Prod.fst
           Rs := T.Rs \ (clashes G T.Rs T.R).image Prod.fst }

abbrev Request (C : Cover l D) (n j : ℕ) := (Fin j → Fin C.maps) × Fin n × (Fin j → D.W)
abbrev Record (D : Domain) (n j : ℕ) := Fin n × Fin n × (Fin j → D.W) × (Fin j → D.W)

variable (C : Cover l D) (T : Trial n d) (G : Rows C.p j d)

def requests : Finset (Request C n j) :=
  univ.filter fun q => q.2.1 ∈ T.Us ∧ ∀ i,
    q.2.2 i ∈ C.allowed (q.1 i) ∧ C.target (q.1 i) (q.2.2 i) = hash G (T.U q.2.1) i

def records (q : Request C n j) : Finset (Record D n j) :=
  univ.filter fun r => r.1 ∈ T.Ls ∧ r.2.1 ∈ T.Rs ∧ ∀ i,
    r.2.2.1 i ∈ D.src ∧ r.2.2.2 i ∈ D.src ∧ D.add (r.2.2.1 i) (r.2.2.2 i) (q.2.2 i) ∧
    C.left (q.1 i) (r.2.2.1 i) = hash G (T.L r.1) i ∧
    C.right (q.1 i) (r.2.2.2 i) = hash G (T.R r.2.1) i

def support (q : Request C n j) : Finset ℤ :=
  (records C T G q).image fun r => T.l r.1 + T.r r.2.1

def potential (m : ℕ) : ℕ :=
  ∑ q ∈ requests C T G, ∑ e : Fin m → ↥(records C T G q),
    rowWeight (Sum.elim (fun i => T.L (e i).val.1) (fun i => T.R (e i).val.2.1))

end Boost
