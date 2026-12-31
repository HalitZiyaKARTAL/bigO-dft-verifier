import Submission.Sharp.CBound

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CMake
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section

variable {X Y Z I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ζ : ℂ}

def act [Fintype X] (A : Matrix Y X ℂ) (v : X → V) (i : Y) := ∑ j, A i j • v j
section
variable [Fintype X]

theorem act_mul [Fintype Y] (A : Matrix Z Y ℂ) (B : Matrix Y X ℂ) (v : X → V) :
    act (A * B) v = act A (act B v) := by
  funext i
  simp only [act,Matrix.mul_apply,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem act_smul (a : ℂ) (A : Matrix Y X ℂ) (v : X → V) :
    act (a • A) v = a • act A v := by
  funext i
  simp only [act,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

theorem act_add (A B : Matrix Y X ℂ) (v : X → V) (i : Y) :
    act (A + B) v i = act A v i + act B v i := by
  simp [act,add_smul,sum_add_distrib]
end

variable {t s u v p e h a b : ℕ}
variable {S T U : Set V} {x y : V}

def CWire (ζ : ℂ) (S : Set V) (x : V) (t : ℕ) :=
  x = 0 ∨ ∃ y ∈ S, ∃ a : ℂ, CWeak ζ t a ∧ x = a • y

namespace CWire

theorem zero (S : Set V) : CWire ζ S 0 t := .inl rfl
theorem base (h : x ∈ S) : CWire ζ S x t := .inr ⟨x,h,1,CWeak.one,(one_smul _ _).symm⟩

theorem smul {c : ℂ} (w : CWeak ζ s c) (h : CWire ζ S x t) : CWire ζ S (c • x) (s+t) := by
  rcases h with rfl|⟨y,e,a,ha,rfl⟩
  · rw [smul_zero];exact zero _
  · exact .inr ⟨y,e,c*a,w.mul ha,smul_smul ..⟩

theorem grow (h : CWire ζ S x t) (le : t ≤ s) : CWire ζ S x s := by
  rcases h with h|⟨y,e,a,ha,rfl⟩
  · exact .inl h
  · exact .inr ⟨y,e,a,ha.mono le,rfl⟩

theorem mono (h : CWire ζ S x t) (e : S ⊆ T) : CWire ζ T x t := by
  rcases h with h|⟨y,u,a,ha,rfl⟩
  · exact .inl h
  · exact .inr ⟨y,e u,a,ha,rfl⟩

theorem bind (h : CWire ζ S x t) (u : ∀ y ∈ S, CWire ζ T y s) : CWire ζ T x (s+t) := by
  rcases h with h|⟨y,e,a,ha,rfl⟩
  · exact .inl h
  · rw [add_comm]
    exact (u y e).smul ha
end CWire

inductive CMake (ζ : ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] : Set V → Set V → ℕ → ℕ → Prop
  | free {S T : Set V} {t : ℕ} (avail : ∀ y ∈ T, CWire ζ S y t) : CMake ζ S T 0 t
  | add {S : Set V} {x y : V} {t : ℕ} (a : CWire ζ S x t) (b : CWire ζ S y t) :
      CMake ζ S {x+y} 1 t
  | both {S T U : Set V} {n m t : ℕ} (a : CMake ζ S T n t) (b : CMake ζ S U m t) :
      CMake ζ S (T ∪ U) (n+m) t
  | trans {S T U : Set V} {n m s t : ℕ} (a : CMake ζ S T n s) (b : CMake ζ T U m t) :
      CMake ζ S U (n+m) (s+t)
  | mono {S T : Set V} {n m t : ℕ} (a : CMake ζ S T n t) (le : n ≤ m) : CMake ζ S T m t
  | grow {S T : Set V} {n s t : ℕ} (a : CMake ζ S T n s) (le : s ≤ t) : CMake ζ S T n t

namespace CMake

theorem of_sub (h : T ⊆ S) : CMake ζ S T 0 t := .free fun _ u => .base (h u)

theorem refl (S : Set V) : CMake ζ S S 0 t := .of_sub (fun _ e => e)

theorem input (h : CMake ζ S T n t) (sub : S ⊆ U) : CMake ζ U T n t := by
  simpa only [zero_add] using (of_sub (t:=0) sub).trans h

theorem output (h : CMake ζ S T n t) (sub : U ⊆ T) : CMake ζ S U n t :=
  h.trans (of_sub (t:=0) sub)

theorem relabel (h : CMake ζ S T n t) (ok : ∀ y ∈ U, CWire ζ T y s) : CMake ζ S U n (t+s) :=
  h.trans (.free ok)

theorem keep (h : CMake ζ S T n t) : CMake ζ S (S ∪ T) n t :=
  Nat.zero_add n ▸ (refl S).both h

theorem merge (h : CMake ζ S T n t) (g : CMake ζ S U m s) : CMake ζ S (T ∪ U) (n+m) (t+s) :=
  (h.grow (Nat.le_add_right ..)).both (g.grow (Nat.le_add_left ..))

theorem all (z : Finset I) (A : I → Set V) (cost : I → ℕ)
    (p : ∀ i ∈ z, CMake ζ S (A i) (cost i) t) :
    CMake ζ S {x | ∃ i ∈ z, x ∈ A i} (∑ i ∈ z, cost i) t := by
  classical
  induction z using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact .free (by simp)
  | @insert i z out ih =>
    rw [sum_insert out]
    refine ((p i (mem_insert_self ..)).both (ih (fun j hj => p j (mem_insert_of_mem hj)))).output ?_
    rintro v ⟨j,hj,e⟩
    rcases mem_insert.mp hj with rfl|h
    · exact .inl e
    · exact .inr ⟨_,h,e⟩

theorem collect [Fintype I] {f : I → V} (cost : I → ℕ)
    (p : ∀ i, CMake ζ S {f i} (cost i) t) : CMake ζ S (Set.range f) (∑ i, cost i) t := by
  apply (all univ (fun i => {f i}) cost (fun i _ => p i)).output
  rintro _ ⟨i,rfl⟩
  exact ⟨i,mem_univ _,rfl⟩

theorem sum (z : Finset I) {f : I → V} (p : ∀ i ∈ z, CWire ζ S (f i) t) :
    CMake ζ S {∑ i ∈ z, f i} z.card t := by
  classical
  let T : Set V := {x | ∃ i ∈ z, x = f i}
  have v : CMake ζ S T 0 t := by
    apply CMake.free
    rintro _ ⟨i,h,rfl⟩
    exact p i h
  have aux (w : Finset I) (e : w ⊆ z) : CMake ζ T {∑ i ∈ w, f i} w.card 0 := by
    induction w using Finset.induction_on with
    | empty =>
      rw [card_empty,sum_empty]
      exact .free fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ CWire.zero _
    | @insert i w ne ih =>
      rw [card_insert_of_notMem ne,sum_insert ne]
      refine (ih (fun j h => e (mem_insert_of_mem h))).keep.trans (t:=0) ?_
      exact .add (.base (.inl ⟨i,e (mem_insert_self ..),rfl⟩)) (.base (.inr rfl))
  simpa only [zero_add,add_zero] using v.trans (aux z (fun _ h => h))
end CMake

def CCircuit (ζ : ℂ) [Fintype X] (A : Matrix Y X ℂ) (n t : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (v : X → V),
    CMake ζ (Set.range v) (Set.range (act A v)) n t
end
end Sharp.Abel

-- Sharp.CCircuit
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ζ : ℂ}

section
variable {t s u v k p e r h a : ℕ}
variable [Fintype X]

namespace CCircuit
variable {A B : Matrix Y X ℂ}

theorem mono (ha : CCircuit ζ A n t) (h : n ≤ m) : CCircuit ζ A m t :=
  by intro V _ _ v; exact (ha V v).mono h

theorem grow (ha : CCircuit ζ A n t) (h : t ≤ s) : CCircuit ζ A n s :=
  by intro V _ _ v; exact (ha V v).grow h

theorem of_eq (ha : CCircuit ζ A n t) (h : A = B) : CCircuit ζ B n t := h ▸ ha

theorem mul [Fintype Y] {C : Matrix Z Y ℂ} (hc : CCircuit ζ C m s) (ha : CCircuit ζ A n t) :
    CCircuit ζ (C * A) (m+n) (s+t) := by
  intro V _ _ v
  rw [act_mul,Nat.add_comm m n,Nat.add_comm s t]
  exact (ha V v).trans (hc V _)

theorem smul (ha : CCircuit ζ A n t) {a : ℂ} (w : CWeak ζ s a) : CCircuit ζ (a • A) n (t+s) := by
  intro V _ _ v
  apply (ha V v).relabel
  rintro _ ⟨i,rfl⟩
  rw [act_smul,Pi.smul_apply]
  exact .inr ⟨_,⟨_,rfl⟩,a,w,rfl⟩

theorem neg (ha : CCircuit ζ A n t) : CCircuit ζ (-A) n t := by
  simpa using ha.smul (CWeak.one (t:=0)).neg

theorem add [Fintype Y] (ha : CCircuit ζ A n t) (hb : CCircuit ζ B m s) :
    CCircuit ζ (A + B) (n+m+Fintype.card Y) (t+s) := by
  intro V _ _ v
  refine ((ha V v).merge (hb V v)).trans (t:=0) ?_
  rw [← show (∑ _ : Y, (1:ℕ)) = Fintype.card Y by simp]
  refine CMake.collect _ fun i => ?_
  rw [act_add]
  exact .add (.base (.inl ⟨i,rfl⟩)) (.base (.inr ⟨i,rfl⟩))

theorem sub [Fintype Y] (ha : CCircuit ζ A n t) (hb : CCircuit ζ B m s) :
    CCircuit ζ (A - B) (n+m+Fintype.card Y) (t+s) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem cheap (w : CBound ζ A t) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) : CCircuit ζ A 0 t := by
  intro V _ _ v
  apply CMake.free
  rintro _ ⟨i,rfl⟩
  by_cases p : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := p
    rw [act,sum_eq_single_of_mem j (mem_univ _)]
    · exact .inr ⟨_,⟨j,rfl⟩,_,w i j,rfl⟩
    intro k _ ne
    rw [show A i k = 0 by by_contra hn; exact ne (h _ _ _ hn hj),zero_smul]
  · exact .inl (sum_eq_zero fun j _ => by
      rw [show A i j = 0 by by_contra hn; exact p ⟨_,hn⟩,zero_smul])

theorem zero : CCircuit ζ (0 : Matrix Y X ℂ) 0 0 := cheap CBound.zero (by simp)

theorem diagonal [DecidableEq X] {v : X → ℂ} (w : ∀ i, CWeak ζ t (v i)) : CCircuit ζ (Matrix.diagonal v) 0 t := by
  apply cheap (CBound.diagonal w)
  intro i j k hj hk
  have ij : i = j := by by_contra h; exact hj (Matrix.diagonal_apply_ne _ h)
  have ik : i = k := by by_contra h; exact hk (Matrix.diagonal_apply_ne _ h)
  exact ij.symm.trans ik

theorem one [DecidableEq X] : CCircuit ζ (1 : Matrix X X ℂ) 0 0 :=
  diagonal (fun _ => CWeak.one)

theorem rows (ha : CCircuit ζ A n t) (r : Z → Y) :
    CCircuit ζ (A.submatrix r id) n t := by
  intro V _ _ v
  apply (ha V v).output
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩

theorem submatrix [Fintype Z] (ha : CCircuit ζ A n t) (r : I → Y) (c : Z → X)
    (inj : Function.Injective c) : CCircuit ζ (A.submatrix r c) n t := by
  classical
  let P := (1 : Matrix X X ℂ).submatrix (Equiv.refl _) c
  have hp : CCircuit ζ P 0 0 := by
    apply cheap (CBound.one.submatrix _ _)
    intro i j k u v
    simp [Matrix.one_apply] at u v
    exact inj (u.symm.trans v)
  have e : A * P = A.submatrix id c := by
    unfold P
    rw [Matrix.mul_submatrix_one]
    rfl
  have p := (ha.mul hp).rows r
  rw [e] at p
  exact p

theorem reindex (ha : CCircuit ζ A n t) [Fintype Z] (r : Y ≃ I) (c : X ≃ Z) :
    CCircuit ζ (Matrix.reindex r c A) n t :=
  ha.submatrix _ _ c.symm.injective
end CCircuit
end

section
variable {t s u v p e h : ℕ}
variable [Fintype X] [Fintype Y]

namespace CCircuit

theorem sparse {A : Matrix Y X ℂ} (w : CBound ζ A t) :
    CCircuit ζ A (∑ i, (univ.filter fun j => A i j ≠ 0).card) t := by
  intro V _ _ v
  apply CMake.collect
  intro i
  let z := univ.filter fun j => A i j ≠ 0
  have e : act A v i = ∑ j ∈ z, A i j • v j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj no
    rw [show A i j = 0 by simpa [z] using no,zero_smul]
  rw [e]
  exact CMake.sum z (fun j _ => .inr ⟨_,⟨j,rfl⟩,_,w i j,rfl⟩)

theorem bound {A : Matrix Y X ℂ} (w : CBound ζ A t)
    (h : ∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ n) :
    CCircuit ζ A (Fintype.card Y * n) t := by
  apply (sparse w).mono
  simpa using sum_le_sum (s:= (univ : Finset Y)) (fun i _ => h i)

theorem dense {A : Matrix Y X ℂ} (w : CBound ζ A t) :
    CCircuit ζ A (Fintype.card Y * Fintype.card X) t :=
  bound w fun _ => card_le_univ _
omit [Fintype Y] in
theorem parallel [Fintype I] [DecidableEq I] (A : I → Matrix Y X ℂ) (cost : I → ℕ)
    (p : ∀ i, CCircuit ζ (A i) (cost i) t) :
    CCircuit ζ (Matrix.blockDiagonal A) (∑ i, cost i) t := by
  intro V _ _ v
  let u := fun i x => v (x,i)
  refine (CMake.all univ (fun i => Set.range (act (A i) (u i))) cost
    (fun i _ => (p i V (u i)).input ?_)).output ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨y,i⟩,rfl⟩
    refine ⟨i,mem_univ _,y,?_⟩
    simp [act,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_smul,u]
omit [Fintype Y] in
theorem copies {A : Matrix Y X ℂ}
    (ha : CCircuit ζ A n t) (I : Type) [Fintype I] [DecidableEq I] :
    CCircuit ζ ((1 : Matrix I I ℂ) ⊗ₖ A) (Fintype.card I * n) t := by
  intro V _ _ v
  let u := fun i x => v (i,x)
  rw [← show (∑ _ : I, n) = Fintype.card I * n by simp]
  refine (CMake.all univ (fun i => Set.range (act A (u i))) (fun _ => n)
    (fun i _ => (ha V (u i)).input ?_)).output ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨i,y⟩,rfl⟩
    refine ⟨i,mem_univ _,y,?_⟩
    simp [act,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,ite_smul,u]
omit [Fintype Y] in
theorem copyRight {A : Matrix Y X ℂ}
    (ha : CCircuit ζ A n t) (I : Type) [Fintype I] [DecidableEq I] :
    CCircuit ζ (A ⊗ₖ (1 : Matrix I I ℂ)) (Fintype.card I * n) t := by
  have h := parallel (fun _ : I => A) (fun _ => n) (fun _ => ha)
  rw [sum_const,card_univ,smul_eq_mul] at h
  apply h.of_eq
  ext ⟨y,i⟩ ⟨x,j⟩
  simp [Matrix.blockDiagonal_apply,Matrix.one_apply,mul_ite]
end CCircuit

theorem Sparse.hcheap {A : Matrix Y X ℂ} (h : Sparse A 1) (w : CBound ζ A t) :
    CCircuit ζ A 0 t := CCircuit.cheap w h.rows.single
theorem Sparse.happlies {A : Matrix Y X ℂ} (h : Sparse A n) (w : CBound ζ A t) :
    CCircuit ζ A (Fintype.card Y*n) t := CCircuit.bound w h.1
end
end
end Sharp.Abel
