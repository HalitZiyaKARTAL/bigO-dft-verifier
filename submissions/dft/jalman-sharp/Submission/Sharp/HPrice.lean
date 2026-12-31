import Submission.Sharp.HInverse

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Additive bounds on scalar heights along evaluation paths -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {t s u v p e h a b : ℕ}
variable {S T U : Set V} {x y : V}

def HWire (S : Set V) (x : V) (t : ℕ) :=
  x = 0 ∨ ∃ y ∈ S, ∃ a : ℚ, Weak t a ∧ x = a • y

namespace HWire

theorem zero (S : Set V) : HWire S 0 t := .inl rfl
theorem base (h : x ∈ S) : HWire S x t := .inr ⟨x,h,1,Weak.one,(one_smul _ _).symm⟩

theorem smul {c : ℚ} (w : Weak s c) (h : HWire S x t) : HWire S (c • x) (s+t) := by
  rcases h with rfl|⟨y,e,a,ha,rfl⟩
  · rw [smul_zero];exact zero _
  · exact .inr ⟨y,e,c*a,w.mul ha,smul_smul ..⟩
end HWire

inductive HMake {V : Type} [AddCommGroup V] [Module ℚ V] : Set V → Set V → ℕ → ℕ → Prop
  | free {S T : Set V} {t : ℕ} (avail : ∀ y ∈ T, HWire S y t) : HMake S T 0 t
  | add {S : Set V} {x y : V} {t : ℕ} (a : HWire S x t) (b : HWire S y t) :
      HMake S {x+y} 1 t
  | both {S T U : Set V} {n m t : ℕ} (a : HMake S T n t) (b : HMake S U m t) :
      HMake S (T ∪ U) (n+m) t
  | trans {S T U : Set V} {n m s t : ℕ} (a : HMake S T n s) (b : HMake T U m t) :
      HMake S U (n+m) (s+t)
  | mono {S T : Set V} {n m t : ℕ} (a : HMake S T n t) (le : n ≤ m) : HMake S T m t
  | grow {S T : Set V} {n s t : ℕ} (a : HMake S T n s) (le : s ≤ t) : HMake S T n t

namespace HMake

theorem of_sub (h : T ⊆ S) : HMake S T 0 t := .free fun _ u => .base (h u)

theorem refl (S : Set V) : HMake S S 0 t := .of_sub (fun _ e => e)

theorem input (h : HMake S T n t) (sub : S ⊆ U) : HMake U T n t := by
  simpa only [zero_add] using (of_sub (t:=0) sub).trans h

theorem output (h : HMake S T n t) (sub : U ⊆ T) : HMake S U n t :=
  h.trans (of_sub (t:=0) sub)

theorem relabel (h : HMake S T n t) (ok : ∀ y ∈ U, HWire T y s) : HMake S U n (t+s) :=
  h.trans (.free ok)

theorem keep (h : HMake S T n t) : HMake S (S ∪ T) n t :=
  Nat.zero_add n ▸ (refl S).both h

theorem merge (h : HMake S T n t) (g : HMake S U m s) : HMake S (T ∪ U) (n+m) (t+s) :=
  (h.grow (Nat.le_add_right ..)).both (g.grow (Nat.le_add_left ..))

theorem all (z : Finset I) (A : I → Set V) (cost : I → ℕ)
    (p : ∀ i ∈ z, HMake S (A i) (cost i) t) :
    HMake S {x | ∃ i ∈ z, x ∈ A i} (∑ i ∈ z, cost i) t := by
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
    (p : ∀ i, HMake S {f i} (cost i) t) : HMake S (Set.range f) (∑ i, cost i) t := by
  apply (all univ (fun i => {f i}) cost (fun i _ => p i)).output
  rintro _ ⟨i,rfl⟩
  exact ⟨i,mem_univ _,rfl⟩

theorem sum (z : Finset I) {f : I → V} (p : ∀ i ∈ z, HWire S (f i) t) :
    HMake S {∑ i ∈ z, f i} z.card t := by
  classical
  let T : Set V := {x | ∃ i ∈ z, x = f i}
  have v : HMake S T 0 t := by
    apply HMake.free
    rintro _ ⟨i,h,rfl⟩
    exact p i h
  have aux (w : Finset I) (e : w ⊆ z) : HMake T {∑ i ∈ w, f i} w.card 0 := by
    induction w using Finset.induction_on with
    | empty =>
      rw [card_empty,sum_empty]
      exact .free fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ HWire.zero _
    | @insert i w ne ih =>
      rw [card_insert_of_notMem ne,sum_insert ne]
      refine (ih (fun j h => e (mem_insert_of_mem h))).keep.trans (t:=0) ?_
      exact .add (.base (.inl ⟨i,e (mem_insert_self ..),rfl⟩)) (.base (.inr rfl))
  simpa only [zero_add,add_zero] using v.trans (aux z (fun _ h => h))
end HMake

def HCircuit [Fintype X] (A : Matrix Y X ℚ) (n t : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (v : X → V),
    HMake (Set.range v) (Set.range (act A v)) n t
end
end Sharp

/-! # Circuits with independent size and coefficient bounds -/
namespace Sharp
open Finset
noncomputable section

variable {X Y Z I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {t s u v k p e r h a : ℕ}
variable [Fintype X]

namespace HCircuit
variable {A B : Matrix Y X ℚ}

theorem mono (ha : HCircuit A n t) (h : n ≤ m) : HCircuit A m t :=
  by intro V _ _ v; exact (ha V v).mono h

theorem grow (ha : HCircuit A n t) (h : t ≤ s) : HCircuit A n s :=
  by intro V _ _ v; exact (ha V v).grow h

theorem of_eq (ha : HCircuit A n t) (h : A = B) : HCircuit B n t := h ▸ ha

theorem mul [Fintype Y] {C : Matrix Z Y ℚ} (hc : HCircuit C m s) (ha : HCircuit A n t) :
    HCircuit (C * A) (m+n) (s+t) := by
  intro V _ _ v
  rw [act_mul,Nat.add_comm m n,Nat.add_comm s t]
  exact (ha V v).trans (hc V _)

theorem smul (ha : HCircuit A n t) {a : ℚ} (w : Weak s a) : HCircuit (a • A) n (t+s) := by
  intro V _ _ v
  apply (ha V v).relabel
  rintro _ ⟨i,rfl⟩
  rw [act_smul,Pi.smul_apply]
  exact .inr ⟨_,⟨_,rfl⟩,a,w,rfl⟩

theorem neg (ha : HCircuit A n t) : HCircuit (-A) n t := by
  simpa using ha.smul (Weak.one (t:=0)).neg

theorem add [Fintype Y] (ha : HCircuit A n t) (hb : HCircuit B m s) :
    HCircuit (A + B) (n+m+Fintype.card Y) (t+s) := by
  intro V _ _ v
  refine ((ha V v).merge (hb V v)).trans (t:=0) ?_
  rw [← show (∑ _ : Y, (1:ℕ)) = Fintype.card Y by simp]
  refine HMake.collect _ fun i => ?_
  rw [act_add]
  exact .add (.base (.inl ⟨i,rfl⟩)) (.base (.inr ⟨i,rfl⟩))

theorem sub [Fintype Y] (ha : HCircuit A n t) (hb : HCircuit B m s) :
    HCircuit (A - B) (n+m+Fintype.card Y) (t+s) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem cheap (w : HBound A t) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) : HCircuit A 0 t := by
  intro V _ _ v
  apply HMake.free
  rintro _ ⟨i,rfl⟩
  by_cases p : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := p
    rw [act,sum_eq_single_of_mem j (mem_univ _)]
    · exact .inr ⟨_,⟨j,rfl⟩,_,w i j,rfl⟩
    intro k _ ne
    rw [show A i k = 0 by by_contra hn; exact ne (h _ _ _ hn hj),zero_smul]
  · exact .inl (sum_eq_zero fun j _ => by
      rw [show A i j = 0 by by_contra hn; exact p ⟨_,hn⟩,zero_smul])

theorem zero : HCircuit (0 : Matrix Y X ℚ) 0 0 := cheap HBound.zero (by simp)

theorem diagonal [DecidableEq X] {v : X → ℚ} (w : ∀ i, Weak t (v i)) : HCircuit (Matrix.diagonal v) 0 t := by
  apply cheap (HBound.diagonal w)
  intro i j k hj hk
  have ij : i = j := by by_contra h; exact hj (Matrix.diagonal_apply_ne _ h)
  have ik : i = k := by by_contra h; exact hk (Matrix.diagonal_apply_ne _ h)
  exact ij.symm.trans ik

theorem one [DecidableEq X] : HCircuit (1 : Matrix X X ℚ) 0 0 :=
  diagonal (fun _ => Weak.one)

theorem rows (ha : HCircuit A n t) (r : Z → Y) :
    HCircuit (A.submatrix r id) n t := by
  intro V _ _ v
  apply (ha V v).output
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩

theorem submatrix [Fintype Z] (ha : HCircuit A n t) (r : I → Y) (c : Z → X)
    (inj : Function.Injective c) : HCircuit (A.submatrix r c) n t := by
  classical
  let P := (1 : Matrix X X ℚ).submatrix (Equiv.refl _) c
  have hp : HCircuit P 0 0 := by
    apply cheap (HBound.one.submatrix _ _)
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

theorem reindex (ha : HCircuit A n t) [Fintype Z] (r : Y ≃ I) (c : X ≃ Z) :
    HCircuit (Matrix.reindex r c A) n t :=
  ha.submatrix _ _ c.symm.injective
end HCircuit
end
end Sharp

/-! # Bounded-height sparse and parallel constructions -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {t s u v p e h : ℕ}
variable [Fintype X] [Fintype Y]

namespace HCircuit

theorem sparse {A : Matrix Y X ℚ} (w : HBound A t) :
    HCircuit A (∑ i, (univ.filter fun j => A i j ≠ 0).card) t := by
  intro V _ _ v
  apply HMake.collect
  intro i
  let z := univ.filter fun j => A i j ≠ 0
  have e : act A v i = ∑ j ∈ z, A i j • v j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj no
    rw [show A i j = 0 by simpa [z] using no,zero_smul]
  rw [e]
  exact HMake.sum z (fun j _ => .inr ⟨_,⟨j,rfl⟩,_,w i j,rfl⟩)

theorem budget {A : Matrix Y X ℚ} (w : HBound A t) :
    HCircuit A (univ.filter fun p : Y × X => A p.1 p.2 ≠ 0).card t := by
  convert sparse w using 1
  simp [card_filter,Fintype.sum_prod_type]

theorem bound {A : Matrix Y X ℚ} (w : HBound A t)
    (h : ∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ n) :
    HCircuit A (Fintype.card Y * n) t := by
  apply (sparse w).mono
  simpa using sum_le_sum (s:= (univ : Finset Y)) (fun i _ => h i)

theorem dense {A : Matrix Y X ℚ} (w : HBound A t) :
    HCircuit A (Fintype.card Y * Fintype.card X) t :=
  bound w fun _ => card_le_univ _

theorem sum (s : Finset I) (A : I → Matrix Y X ℚ) (cost : I → ℕ)
    (p : ∀ i ∈ s, HCircuit (A i) (cost i) t) :
    HCircuit (∑ i ∈ s, A i) (∑ i ∈ s, (cost i + Fintype.card Y)) (s.card*t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : HCircuit (0 : Matrix Y X ℚ) 0 0)
  | @insert i s out ih =>
    rw [sum_insert out,sum_insert out,card_insert_of_notMem out,Nat.succ_mul]
    rw [add_comm (s.card*t) t]
    apply ((p i (mem_insert_self ..)).add (ih (fun j hj => p j (mem_insert_of_mem hj)))).mono
    omega
omit [Fintype Y] in
theorem parallel [Fintype I] [DecidableEq I] (A : I → Matrix Y X ℚ) (cost : I → ℕ)
    (p : ∀ i, HCircuit (A i) (cost i) t) :
    HCircuit (Matrix.blockDiagonal A) (∑ i, cost i) t := by
  intro V _ _ v
  let u := fun i x => v (x,i)
  refine (HMake.all univ (fun i => Set.range (act (A i) (u i))) cost
    (fun i _ => (p i V (u i)).input ?_)).output ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨y,i⟩,rfl⟩
    refine ⟨i,mem_univ _,y,?_⟩
    simp [act,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_smul,u]
omit [Fintype Y] in
theorem copies {A : Matrix Y X ℚ}
    (ha : HCircuit A n t) (I : Type) [Fintype I] [DecidableEq I] :
    HCircuit ((1 : Matrix I I ℚ) ⊗ₖ A) (Fintype.card I * n) t := by
  intro V _ _ v
  let u := fun i x => v (i,x)
  rw [← show (∑ _ : I, n) = Fintype.card I * n by simp]
  refine (HMake.all univ (fun i => Set.range (act A (u i))) (fun _ => n)
    (fun i _ => (ha V (u i)).input ?_)).output ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨i,y⟩,rfl⟩
    refine ⟨i,mem_univ _,y,?_⟩
    simp [act,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,ite_smul,u]
omit [Fintype Y] in
theorem copyRight {A : Matrix Y X ℚ}
    (ha : HCircuit A n t) (I : Type) [Fintype I] [DecidableEq I] :
    HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) (Fintype.card I * n) t := by
  have h := parallel (fun _ : I => A) (fun _ => n) (fun _ => ha)
  rw [sum_const,card_univ,smul_eq_mul] at h
  apply h.of_eq
  ext ⟨y,i⟩ ⟨x,j⟩
  simp [Matrix.blockDiagonal_apply,Matrix.one_apply,mul_ite]
end HCircuit

theorem Sparse.hcheap {A : Matrix Y X ℚ} (h : Sparse A 1) (w : HBound A t) :
    HCircuit A 0 t := HCircuit.cheap w h.rows.single
theorem Sparse.happlies {A : Matrix Y X ℚ} (h : Sparse A n) (w : HBound A t) :
    HCircuit A (Fintype.card Y*n) t := HCircuit.bound w h.1
end
end Sharp

/-! # Bookkeeping through triangular copies and independent flags -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable [Fintype I] [DecidableEq I] {f : Flag I} {A B : Matrix Y X ℚ} [Fintype X]

def HFlagged (f : Flag I) (A : Matrix Y X ℚ) (n t : ℕ) : Prop :=
  ∃ M, f.Spec M A ∧ HCircuit M n t

theorem HCircuit.flag (ha : HCircuit A n τ) (f : Flag I) :
    HFlagged f A (Fintype.card I * n) τ := ⟨_,.copy f _,ha.copies I⟩

namespace HFlagged
theorem mono (ha : HFlagged f A n τ) (e : n ≤ m) : HFlagged f A m τ := by
  obtain ⟨M,h,g⟩ := ha
  exact ⟨_,h,g.mono e⟩

theorem grow (ha : HFlagged f A n τ) (e : τ ≤ σ) : HFlagged f A n σ := by
  obtain ⟨M,h,g⟩ := ha
  exact ⟨_,h,g.grow e⟩

theorem of_eq (ha : HFlagged f A n τ) (h : A = B) : HFlagged f B n τ := h ▸ ha

theorem mul [Fintype Y] [Fintype Z] {C : Matrix Z Y ℚ}
    (hc : HFlagged f C m σ) (ha : HFlagged f A n τ) : HFlagged f (C * A) (m+n) (σ+τ) := by
  obtain ⟨L,hl,p⟩ := hc
  obtain ⟨M,hm,q⟩ := ha
  exact ⟨_,hl.mul hm,p.mul q⟩

theorem add [Fintype Y] (ha : HFlagged f A n τ) (hb : HFlagged f B m σ) :
    HFlagged f (A + B) (n+m+Fintype.card I * Fintype.card Y) (τ+σ) := by
  obtain ⟨M,hm,p⟩ := ha
  obtain ⟨N,hn,q⟩ := hb
  exact ⟨_,hm.add hn,by simpa only [Fintype.card_prod] using p.add q⟩

theorem smul (ha : HFlagged f A n τ) {a : ℚ} (w : Weak σ a) : HFlagged f (a • A) n (τ+σ) := by
  obtain ⟨M,h,p⟩ := ha
  exact ⟨_,h.smul a,p.smul w⟩

theorem neg (ha : HFlagged f A n τ) : HFlagged f (-A) n τ := by
  simpa using ha.smul (Weak.one (t:=0)).neg

theorem sub [Fintype Y] (ha : HFlagged f A n τ) (hb : HFlagged f B m σ) :
    HFlagged f (A - B) (n+m+Fintype.card I * Fintype.card Y) (τ+σ) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem submatrix [Fintype Z] (ha : HFlagged f A n τ) (r : J → Y) (c : Z → X)
    (inj : Function.Injective c) : HFlagged f (A.submatrix r c) n τ := by
  obtain ⟨M,h,p⟩ := ha
  exact ⟨_,h.submatrix r c,p.submatrix _ _ (Function.Injective.prodMap Function.injective_id inj)⟩

theorem reindex (ha : HFlagged f A n τ) [Fintype Z] (r : Y ≃ J) (c : X ≃ Z) :
    HFlagged f (Matrix.reindex r c A) n τ :=
  ha.submatrix _ _ c.symm.injective

theorem cheap (f : Flag I) (w : HBound A τ) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    HFlagged f A 0 τ := by simpa using (HCircuit.cheap w h).flag f

theorem diagonal [DecidableEq X] (f : Flag I) {v : X → ℚ} (w : ∀ i, Weak τ (v i)) :
    HFlagged f (Matrix.diagonal v) 0 τ := by simpa using (HCircuit.diagonal w).flag f

theorem one [DecidableEq X] (f : Flag I) : HFlagged f (1 : Matrix X X ℚ) 0 0 :=
  diagonal f (fun _ => Weak.one)
end HFlagged

variable [Fintype J] [DecidableEq J] {g : Flag J}

theorem HFlagged.parallel (A : J → Matrix Y X ℚ) (cost : J → ℕ)
    (p : ∀ j, HFlagged f (A j) (cost j) τ) :
    HFlagged f (Matrix.blockDiagonal A) (∑ j, cost j) τ := by
  choose M h g using p
  let r := Equiv.prodAssoc I Y J
  let c := Equiv.prodAssoc I X J
  refine ⟨_,?_,(HCircuit.parallel M cost g).reindex r c⟩
  intro i j le
  ext ⟨y,u⟩ ⟨x,v⟩
  by_cases h' : u = v
  · subst v
    have e := congrArg (fun B : Matrix Y X ℚ => B y x) (h u i j le)
    by_cases ij : i = j <;> simpa [Flag.change_apply,Matrix.reindex_apply,r,c,ij] using e
  · by_cases ij : i = j <;> simp [Flag.change_apply,Matrix.reindex_apply,r,c,ij,h',Matrix.blockDiagonal_apply]

theorem HFlagged.copyRight (ha : HFlagged f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    HFlagged f (A ⊗ₖ (1 : Matrix J J ℚ)) (Fintype.card J * n) τ := by
  have h := parallel (fun _ : J => A) (fun _ => n) (fun _ => ha)
  rw [sum_const,card_univ,smul_eq_mul] at h
  apply h.of_eq
  ext ⟨y,i⟩ ⟨x,j⟩
  simp [Matrix.blockDiagonal_apply,Matrix.one_apply,mul_ite]

theorem HFlagged.copies (ha : HFlagged f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    HFlagged f ((1 : Matrix J J ℚ) ⊗ₖ A) (Fintype.card J * n) τ := by
  apply ((ha.copyRight J).reindex (Equiv.prodComm Y J) (Equiv.prodComm X J)).of_eq
  ext ⟨i,y⟩ ⟨j,x⟩
  simp [Matrix.reindex_apply,mul_comm]

theorem HFlagged.bundle (A : J → Matrix Y X ℚ) (cost : J → ℕ)
    (p : ∀ j, HFlagged f (A j) (cost j) τ) :
    HFlagged f (Matrix.of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0 :
      Matrix (J × Y) (J × X) ℚ) (∑ j, cost j) τ := by
  apply ((HFlagged.parallel A cost p).reindex (Equiv.prodComm Y J) (Equiv.prodComm X J)).of_eq
  ext ⟨i,y⟩ ⟨j,x⟩
  simp [Matrix.reindex_apply,Matrix.blockDiagonal_apply]

theorem HFlagged.nest {B : Matrix (J × Y) (J × X) ℚ}
    (h : HFlagged f B n τ) (hb : g.Spec B A) : HFlagged (f.prod g) A n τ := by
  obtain ⟨M,hm,p⟩ := h
  exact ⟨_,hm.nest hb,p.submatrix _ _ (Equiv.prodAssoc _ _ _).injective⟩

theorem HFlagged.fold {A : Matrix Y X ℚ}
    (h : HFlagged f ((1 : Matrix J J ℚ) ⊗ₖ A) n τ) :
    HFlagged (f.prod (Flag.flat J)) A n τ :=
  h.nest (Flag.Spec.copy _ _)

theorem HFlagged.left (h : HFlagged f A n τ) (g : Flag J) :
    HFlagged (f.prod g) A (Fintype.card J * n) τ :=
  (h.copies J).nest (Flag.Spec.copy _ _)

theorem HFlagged.right (f : Flag I) (h : HFlagged g A n τ) :
    HFlagged (f.prod g) A (Fintype.card I * n) τ := by
  obtain ⟨M,hm,p⟩ := h
  exact (p.flag f).nest hm
end
end Sharp

/-! # Auxiliary labels with a separate height allowance -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable [Fintype X] {A B : Matrix Y X ℚ} {a b : ℕ}

def HBudget {X Y : Type} [Fintype X] (A : Matrix Y X ℚ) (g a τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ a ∧ f.len ≤ a ∧
    HFlagged f A (Fintype.card I * g) τ

theorem HFlagged.budget [Fintype I] [DecidableEq I] {f : Flag I}
    (h : HFlagged f A n τ) (pos : 0 < Fintype.card I) (size : Fintype.card I ≤ a)
    (len : f.len ≤ a) (hg : n ≤ Fintype.card I * m) : HBudget A m a τ :=
  ⟨I,_,_,f,pos,size,len,h.mono hg⟩

theorem HCircuit.budget_one (h : HCircuit A n τ) : HBudget A n 1 τ :=
  (h.flag (Flag.flat Unit)).budget (by simp) (by simp) le_rfl le_rfl

namespace HBudget

theorem mono (h : HBudget A n a τ) (hg : n ≤ m) (ha : a ≤ b) : HBudget A m b τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact q.budget p (u.trans ha) (v.trans ha) (Nat.mul_le_mul_left _ hg)

theorem grow (h : HBudget A n a τ) (le : τ ≤ σ) : HBudget A n a σ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨_,_,_,_,p,u,v,q.grow le⟩

theorem of_eq (h : HBudget A n a τ) (he : A = B) : HBudget B n a τ := he ▸ h

theorem both {L : Matrix Z J ℚ} [Fintype J] (h : HBudget A n a τ) (k : HBudget L m b σ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ a*b ∧ f.len ≤ a*b ∧
      HFlagged f A (Fintype.card I * n) τ ∧ HFlagged f L (Fintype.card I * m) σ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  obtain ⟨K,fk,dk,g,r,s,t,z⟩ := k
  refine ⟨I × K,_,_,f.prod g,?_,?_,Nat.mul_le_mul v t,?_,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos p r
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul u s
  · rw [Fintype.card_prod,mul_comm (Fintype.card I),mul_assoc]
    exact q.left g
  · rw [Fintype.card_prod,mul_assoc]
    exact z.right f

theorem mul [Fintype Y] [Fintype Z] {C : Matrix Z Y ℚ}
    (h : HBudget C m b σ) (k : HBudget A n a τ) : HBudget (C * A) (m+n) (b*a) (σ+τ) := by
  obtain ⟨I,fi,di,f,p,u,v,q,z⟩ := h.both k
  exact (q.mul z).budget p u v (by rw [mul_add])

theorem add [Fintype Y] (h : HBudget A n a τ) (k : HBudget B m b σ) :
    HBudget (A+B) (n+m+Fintype.card Y) (a*b) (τ+σ) := by
  obtain ⟨I,fi,di,f,p,u,v,q,z⟩ := h.both k
  exact (q.add z).budget p u v (by simp only [mul_add,le_refl])

theorem smul (h : HBudget A n a τ) {r : ℚ} (w : Weak σ r) : HBudget (r • A) n a (τ+σ) := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨_,_,_,_,p,u,v,q.smul w⟩

theorem submatrix [Fintype Z] (h : HBudget A n a τ) (r : J → Y) (c : Z → X)
    (inj : Function.Injective c) : HBudget (A.submatrix r c) n a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨_,_,_,_,p,u,v,q.submatrix r c inj⟩

theorem reindex [Fintype Z] (h : HBudget A n a τ) (r : Y ≃ J) (c : X ≃ Z) :
    HBudget (Matrix.reindex r c A) n a τ := h.submatrix _ _ c.symm.injective

theorem copies (h : HBudget A n a τ) (J : Type) [Fintype J] [DecidableEq J] :
    HBudget ((1 : Matrix J J ℚ) ⊗ₖ A) (Fintype.card J * n) a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact (q.copies J).budget p u v (by rw [mul_left_comm])

theorem copyRight (h : HBudget A n a τ) (J : Type) [Fintype J] [DecidableEq J] :
    HBudget (A ⊗ₖ (1 : Matrix J J ℚ)) (Fintype.card J * n) a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact (q.copyRight J).budget p u v (by rw [mul_left_comm])

theorem fold [Fintype J] [DecidableEq J]
    (h : HBudget ((1 : Matrix J J ℚ) ⊗ₖ A) n a τ)
    (hp : 0 < Fintype.card J) (hn : n ≤ Fintype.card J * m) :
    HBudget A m (a*Fintype.card J) τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  apply q.fold.budget
  · rw [Fintype.card_prod]; exact Nat.mul_pos p hp
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ u
  · change f.len * 1 ≤ _
    exact Nat.mul_le_mul v hp
  · rw [Fintype.card_prod,mul_assoc]
    exact Nat.mul_le_mul_left _ hn
end HBudget
end
end Sharp

/-! # Prices measured in gates per row and height per path -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}

variable {τ σ : ℕ}

def Cluster.HPrice {X : Type} [Fintype X] (A : Matrix X X ℚ) (p a τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I) (g : ℕ),
    0 < Fintype.card I ∧ Fintype.card I ≤ a ∧ f.len ≤ a ∧
    HFlagged f A g τ ∧ g ≤ Fintype.card I * Fintype.card X * p

def HReady (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℚ) (e m p τ : ℕ) : Prop :=
  Cluster.HPrice A p (tower e (m+2)) τ
open Cluster
variable [Fintype X] {A B : Matrix X X ℚ} {a b : ℕ}

theorem Cluster.HPrice.budget (h : HPrice A n a τ) : HBudget A (Fintype.card X * n) a τ := by
  obtain ⟨I,fi,di,f,g,p,u,v,q,hg⟩ := h
  exact q.budget p u v (by rwa [← mul_assoc])

theorem HBudget.price {m : ℕ} (h : HBudget A m a τ) (hg : m ≤ Fintype.card X * n) :
    HPrice A n a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨I,fi,di,f,_,p,u,v,q,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hg⟩

theorem HCircuit.price (h : HCircuit A m τ) (hg : m ≤ Fintype.card X * n) :
    HPrice A n 1 τ := h.budget_one.price hg

theorem HFlagged.price [Fintype I] [DecidableEq I] {f : Flag I} (h : HFlagged f A m τ)
    (p : 0 < Fintype.card I) (u : Fintype.card I ≤ a) (v : f.len ≤ a)
    (hg : m ≤ Fintype.card I * Fintype.card X * n) : HPrice A n a τ :=
  ⟨I,_,_,f,m,p,u,v,h,hg⟩

theorem Cluster.HPrice.ready [DecidableEq X] {e : ℕ}
    (h : HPrice A n (tower e (m+2)) τ) : HReady X A e m n τ := h

theorem HReady.price [DecidableEq X] {e : ℕ}
    (h : HReady X A e m n τ) : HPrice A n (tower e (m+2)) τ := h

namespace Cluster.HPrice

theorem mono (h : HPrice A n a τ) (hg : n ≤ m) (ha : a ≤ b) : HPrice A m b τ :=
  (h.budget.mono (Nat.mul_le_mul_left _ hg) ha).price le_rfl

theorem grow (h : HPrice A n a τ) (le : τ ≤ σ) : HPrice A n a σ :=
  (h.budget.grow le).price le_rfl

theorem of_eq (h : HPrice A n a τ) (he : A = B) : HPrice B n a τ := he ▸ h

theorem mul (h : HPrice A n a τ) (k : HPrice B m b σ) : HPrice (A*B) (n+m) (a*b) (τ+σ) :=
  (h.budget.mul k.budget).price (by rw [mul_add])

theorem add (h : HPrice A n a τ) (k : HPrice B m b σ) : HPrice (A+B) (n+m+1) (a*b) (τ+σ) :=
  (h.budget.add k.budget).price (by rw [mul_add,mul_add,mul_one])

theorem smul (h : HPrice A n a τ) {r : ℚ} (w : Weak σ r) : HPrice (r • A) n a (τ+σ) := (h.budget.smul w).price le_rfl

theorem neg (h : HPrice A n a τ) : HPrice (-A) n a τ := by simpa using h.smul (Weak.one (t:=0)).neg

theorem sub (h : HPrice A n a τ) (k : HPrice B m b σ) : HPrice (A-B) (n+m+1) (a*b) (τ+σ) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem reindex [Fintype Y] (h : HPrice A n a τ) (r c : X ≃ Y) :
    HPrice (Matrix.reindex r c A) n a τ :=
  (h.budget.reindex r c).price (by rw [Fintype.card_congr r])

theorem copies (h : HPrice A n a τ) (J : Type) [Fintype J] [DecidableEq J] :
    HPrice ((1 : Matrix J J ℚ) ⊗ₖ A) n a τ :=
  (h.budget.copies J).price (by rw [Fintype.card_prod,mul_assoc])

theorem copyRight (h : HPrice A n a τ) (J : Type) [Fintype J] [DecidableEq J] :
    HPrice (A ⊗ₖ (1 : Matrix J J ℚ)) n a τ :=
  (h.budget.copyRight J).price (by rw [Fintype.card_prod]; exact le_of_eq (by ring))

theorem fold [Fintype J] [DecidableEq J] (h : HPrice ((1 : Matrix J J ℚ) ⊗ₖ A) n a τ)
    (hp : 0 < Fintype.card J) : HPrice A n (a * Fintype.card J) τ :=
  (h.budget.fold hp (m := Fintype.card X * n) (by rw [Fintype.card_prod,mul_assoc])).price le_rfl

theorem extract [Fintype I] [DecidableEq I] [Fintype Y] {B : Matrix Y Y ℚ}
    (h : HPrice B n a τ) (r c : I × X → Y) (hc : Function.Injective c)
    (he : B.submatrix r c = (1 : Matrix I I ℚ) ⊗ₖ A)
    (hp : 0 < Fintype.card I) (hu : Fintype.card Y ≤ m * Fintype.card I * Fintype.card X) :
    HPrice A (m*n) (a*Fintype.card I) τ := by
  apply fold (J := I) _ hp
  apply ((h.budget.submatrix r c hc).of_eq he).price
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ hu).trans (le_of_eq (by ring))

theorem diagonal [DecidableEq X] {v : X → ℚ} (w : ∀ i, Weak τ (v i)) : HPrice (Matrix.diagonal v) 0 1 τ :=
  (HCircuit.diagonal w).price (by simp)
end Cluster.HPrice
end
end Sharp
