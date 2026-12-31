import Submission.Sharp.ClusterRoute
import Submission.Sharp.ClusterMix

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Five factors for each cluster -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {n d K R : ℕ}
open Lift
variable {G : Type} [Group G] {C p t : ℕ}

namespace Layout
variable {A : Action n d C G} {P : Isolation d Letter} (L : Layout A P K R p t)
open Slots Private

def amplitude (i : Fin R) (v : P.family × Fin n) (u : Board d) : ℚ :=
  if L.cluster v.1 = i then if Spell v.1.1 (A.x v.2) u then 1 else 0 else 0

def multiplier (i : Fin R) (u : Board d) : Pair p → ℚ :=
  Cross.spectrum (fun v : P.family × Fin n => L.delta v.1) (fun v => L.amplitude i v u)

def skin (d p : ℕ) (i : Fin R) :=
  place i (fun _ : Board d => Cross.D p)

def wave (d p : ℕ) (i : Fin R) :=
  place i (fun _ : Board d => chirp p)

def score (i : Fin R) :=
  place i (fun u => Matrix.diagonal (L.multiplier i u))

def clusterProduct (i : Fin R) :=
  skin d p i * wave d p i * L.score i * wave d p i * skin d p i

theorem cluster_terms (i : Fin R) :
    L.clusterProduct i =
      ∑ v : P.family × Fin n, Matrix.diagonal (L.amplitude i v) ⊗ₖ
        onRegister i (perm (Equiv.addRight (L.delta v.1))) := by
  simp only [clusterProduct,skin,wave,score,Private.place_mul,multiplier,Cross.synthesize]
  exact place_sum i (fun v : P.family × Fin n => perm (Equiv.addRight (L.delta v.1)))
    (L.amplitude i)

theorem term (v : P.family × Fin n) :
    (∑ i, Matrix.diagonal (L.amplitude i v) ⊗ₖ
        onRegister i (perm (Equiv.addRight (L.delta v.1)))) =
      L.stencil v.1 v.2 := by
  rw [sum_eq_single_of_mem (L.cluster v.1) (mem_univ _),Private.shift]
  · rw [stencil,check_eq]
    have h : L.amplitude (L.cluster v.1) v =
        fun u => if Spell v.1.1 (A.x v.2) u then 1 else 0 := by funext; simp [amplitude]
    rw [h]
    rfl
  · intro i _ h
    ext x y
    simp [Matrix.diagonal_apply,amplitude,Ne.symm h]

theorem bundle_factor : L.bundle = ∑ i, L.clusterProduct i := by
  simp_rw [L.cluster_terms]
  rw [sum_comm]
  simp_rw [L.term]
  rw [Fintype.sum_prod_type]
  rfl

theorem wave_eq (d p : ℕ) (i : Fin R) :
    wave d p i = (1 : Matrix (Board d) (Board d) ℚ) ⊗ₖ onRegister i (chirp p) :=
  place_const i _
end Layout
end Cluster
end
end Sharp

/-! # The diagonal leaves are sparse and the dense leaves are shared chirps -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X : Type} {d R : ℕ}

namespace Ordered
variable [Fintype X] [DecidableEq X] {h b p q : ℕ}

open Layout
variable {m : ℕ}

theorem diag_sparse (v : X → ℚ) : Sparse (Matrix.diagonal v) 1 := by
  constructor
  · apply width.of_single
    intro i j k h g
    by_cases ij : i=j
    · by_cases ik : i=k
      · exact ij.symm.trans ik
      · exact False.elim (g (Matrix.diagonal_apply_ne _ ik))
    · exact False.elim (h (Matrix.diagonal_apply_ne _ ij))
  · apply width.of_single
    intro i j k h g
    by_cases ij : j=i
    · by_cases ik : k=i
      · exact ij.trans ik.symm
      · exact False.elim (g (Matrix.diagonal_apply_ne _ ik))
    · exact False.elim (h (Matrix.diagonal_apply_ne _ ij))

def cover (d R p h : ℕ) :=
  (2^R)^h * Fintype.card (Board d × Registers R p)

def allow (d R q b h m : ℕ) :=
  tower m (q+b+(2^R)^h * Fintype.card (Board d)+2)
end Ordered
end Cluster
end
end Sharp
