import Submission.Sharp.MarkerPack
import Submission.Sharp.ClusterCharge

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Counting operations in a matrix formula -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y : Type}

namespace Shared
open Marker
variable {T D L : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [Fintype L] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def join (T : L → Sq Y) (A : L → Sq X) := ∑ i, T i ⊗ₖ A i

structure Tags (G : L → Sq Y) : Prop where
  sq : ∀ i, G i * G i = 1
  anti : ∀ i j, i ≠ j → G j * G i = -(G i * G j)
  sparse : ∀ i, Sparse (G i) 1

namespace Tags
variable {G : L → Sq Y}

omit [Fintype L] [DecidableEq X] in
theorem mixed (tags : Tags G) (i j : L) (A B : Sq X) (D : Sq Y)
    (comm : Commute D (G j)) (cross : i ≠ j → Commute A B) [DecidableEq L] :
    (D ⊗ₖ A) * ((1:Sq Y) ⊗ₖ B) - ((1:Sq Y) ⊗ₖ B) * (D ⊗ₖ A) +
    ((G i * D) ⊗ₖ A) * (G j ⊗ₖ B) + (G j ⊗ₖ B) * ((G i * D) ⊗ₖ A) =
    if j=i then (2:ℚ) • (D ⊗ₖ (A*B)) else 0 := by
  simp only [←Matrix.mul_kronecker_mul,one_mul,mul_one]
  rw [mul_assoc (G i),comm.eq,←mul_assoc (G i),←mul_assoc (G j)]
  by_cases e : j=i
  · subst j
    rw [ite_eq_left rfl,tags.sq,one_mul]
    ext u v
    simp [Matrix.smul_apply]
    ring
  · rw [ite_eq_right e,tags.anti _ _ (Ne.symm e),(cross (Ne.symm e)).eq,sub_self,zero_add]
    ext u v
    simp
omit [DecidableEq X] in
theorem ordered (tags : Tags G) (T : L → Sq Y) (A B : L → Sq X)
    (comm : ∀ i j, Commute (T i) (G j)) (cross : ∀ i j, i ≠ j → Commute (A i) (B j)) :
    join T (fun i => A i * B i) =
    (1/2:ℚ) • (join T A * join (fun _ => 1) B - join (fun _ => 1) B * join T A +
      join (fun i => G i * T i) A * join G B + join G B * join (fun i => G i * T i) A) := by
  classical
  let u := fun i => T i ⊗ₖ A i
  let v := fun i => (1:Sq Y) ⊗ₖ B i
  let a := fun i => (G i*T i) ⊗ₖ A i
  let b := fun i => G i ⊗ₖ B i
  have prod (x y : L → Sq (Y × X)) :
      (∑ i, x i) * (∑ i, y i) = ∑ i, ∑ j, x i * y j := by rw [sum_mul]; simp [mul_sum]
  have rev (x y : L → Sq (Y × X)) :
      (∑ i, y i) * (∑ i, x i) = ∑ i, ∑ j, y j * x i := by rw [prod,sum_comm]
  have h (i j : L) : u i * v j - v j * u i + a i * b j + b j * a i =
      if j=i then (2:ℚ) • (T i ⊗ₖ (A i * B j)) else 0 :=
    tags.mixed i j (A i) (B j) (T i) (comm i j) (cross i j)
  unfold join
  rw [prod u v,rev u v,prod a b,rev a b]
  simp_rw [←sum_sub_distrib,←sum_add_distrib,h]
  simp [smul_sum,smul_smul]
end Tags
end Shared
end
end Sharp

/-! # A bounded stack of independent sign registers -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y : Type} {n l : ℕ}

namespace Shared
open Marker
variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

def plain (Y : Type) [DecidableEq Y] (A : L → Sq X) :=
  join (fun _ => (1 : Sq Y)) A
omit [Fintype X] [DecidableEq X] in
theorem plain_eq (Y : Type) [DecidableEq Y] (A : L → Sq X) :
    plain Y A = (1:Sq Y) ⊗ₖ (∑ i, A i) := by
  unfold plain join
  ext
  simp [Matrix.sum_apply,mul_sum]

abbrev Stack (D : Type) (n : ℕ) := Option D → Cube n

def signs (ι : L ↪ Fin n) (k : Option D) (i : L) : Sq (Stack D n) :=
  Sites.put k (Cluster.gamma (ι i))
omit [Fintype L] in
theorem signs_ok (ι : L ↪ Fin n) (k : Option D) : Tags (signs ι k) := by
  constructor
  · intro i
    rw [signs,Sites.put_mul,Cluster.gamma_sq,Digit.put_one]
  · intro i j ne
    rw [signs,signs,Sites.put_mul,Sites.put_mul,Cluster.gamma_anti _ _ (ι.injective.ne (Ne.symm ne))]
    ext x y
    by_cases h : Function.update x k (y k) = y <;> simp [Sites.put_apply,h]
  · intro i
    exact Sparse.put (Cluster.Ordered.signed_sparse _ _) k
omit [Fintype L] in
theorem separate (ι : L ↪ Fin n) {k l : Option D} (ne : k ≠ l) (i j : L) :
    Commute (signs ι k i) (signs ι l j) := Sites.put_comm ne _ _
end Shared
end
end Sharp

/-! # Sparse leaves and common changes of basis for ordered sums -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y : Type}

namespace Shared
open Marker
variable {D : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem kron_comm {A B : Sq X} {C D : Sq Y} (p : Commute A B) (q : Commute C D) :
    Commute (A ⊗ₖ C) (B ⊗ₖ D) := by
  change _*_=_*_
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,p.eq,q.eq]
end Shared
end
end Sharp
