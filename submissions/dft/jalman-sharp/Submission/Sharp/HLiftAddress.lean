import Submission.Sharp.LiftAddress
import Submission.Sharp.HLiftBatch

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HLiftFamily
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type} {n m l : ℕ}

variable {τ ρ : ℕ}
variable {a b d p r : ℕ}

theorem HBudget.absorb [Fintype X] [Fintype I] [DecidableEq I] {f : Flag I}
    {A : Matrix Y X ℚ} {M : Matrix (I × Y) (I × X) ℚ} (h : HBudget M n a τ)
    (spec : f.Spec M A) (pos : 0 < Fintype.card I) (hl : f.len ≤ Fintype.card I)
    (g : n ≤ Fintype.card I * m) : HBudget A m (a * Fintype.card I) τ := by
  obtain ⟨K,fk,dk,s,u,v,w,t⟩ := h
  apply (t.nest spec).budget
  · rw [Fintype.card_prod]
    exact Nat.mul_pos u pos
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ v
  · exact Nat.mul_le_mul w hl
  · rw [Fintype.card_prod,mul_assoc]
    exact Nat.mul_le_mul_left _ g

namespace Lift
variable {S : Type}
variable [Fintype I] [DecidableEq I] {f : Flag I} {t : I → S} {A B : S → Matrix X X ℚ}
    {M : Matrix (I × X) (I × X) ℚ}

def HFamily [Fintype X] (A : S → Matrix X X ℚ) (n a τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I) (t : I → S) (b : ℕ)
    (M : Matrix (I × X) (I × X) ℚ),
    0 < Fintype.card I ∧ f.len ≤ Fintype.card I ∧ b * Fintype.card I ≤ a ∧
    Respects f t ∧ Delivers f t M A ∧ HBudget M (Fintype.card I * n) b τ
variable [Fintype J] [DecidableEq J] [Fintype X]

theorem HFamily.grow (h : HFamily A n a τ) (e : τ ≤ ρ) : HFamily A n a ρ := by
  obtain ⟨I,fi,di,f,t,u,M,p,l,v,r,d,g⟩ := h
  exact ⟨I,fi,di,f,t,u,M,p,l,v,r,d,g.grow e⟩

theorem HFamily.mono (h : HFamily A n a τ) (price : n ≤ m) (size : a ≤ b) : HFamily A m b τ := by
  obtain ⟨I,fi,di,f,t,u,M,p,l,v,r,d,g⟩ := h
  exact ⟨I,fi,di,f,t,u,M,p,l,v.trans size,r,d,g.mono (Nat.mul_le_mul_left _ price) le_rfl⟩

theorem HFamily.of_eq (h : HFamily A n a τ) (eq : A = B) : HFamily B n a τ := eq ▸ h

theorem HFamily.submatrix [Fintype Y] (h : HFamily A n a τ) (u v : Y → X)
    (inj : Function.Injective v) : HFamily (fun s => (A s).submatrix u v) n a τ := by
  obtain ⟨I,fi,di,f,t,w,M,p,l,e,r,d,g⟩ := h
  refine ⟨I,fi,di,f,t,w,_,p,l,e,r,d.sub u v,g.submatrix _ _ ?_⟩
  intro i j h
  exact Prod.ext (congrArg (Prod.fst : I × X → I) h) (inj (congrArg (Prod.snd : I × X → X) h))

theorem HFamily.absorb {B : S → Matrix (J × X) (J × X) ℚ} {g : Flag J}
    (h : HFamily B n a τ) (spec : ∀ s, g.Spec (B s) (A s))
    (pos : 0 < Fintype.card J) (hl : g.len ≤ Fintype.card J)
    (cost : n ≤ Fintype.card J * m) : HFamily A m (a * Fintype.card J) τ := by
  obtain ⟨I,fi,di,f,t,b,M,p,l,v,r,d,u⟩ := h
  refine ⟨I × J,inferInstance,inferInstance,f.prod g,fun z => t z.1,b,unnest M,?_,?_,?_,
    r.prod g,d.nest spec,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos p pos
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul l hl
  · rw [Fintype.card_prod,← mul_assoc]; exact Nat.mul_le_mul_right _ v
  · rw [Fintype.card_prod,mul_assoc]
    exact (u.submatrix _ _ (Equiv.prodAssoc I J X).injective).mono
      (Nat.mul_le_mul_left _ cost) le_rfl

theorem HFamily.finish {A : Matrix X X ℚ} (h : HFamily (fun _ : S => A) n a τ) :
    HBudget A n a τ := by
  obtain ⟨I,fi,di,f,t,b,M,p,l,v,r,d,u⟩ := h
  exact (u.absorb (f:=f) (A:=A) d p l le_rfl).mono le_rfl v
end Lift
end
end Sharp

-- Sharp.HLiftIncrement
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ ρ : ℕ}
variable {a c p r : ℕ}
variable {A B : Matrix Y X ℚ}
variable [Fintype X] [Fintype Y]

theorem HCircuit.increment (h : HCircuit A n τ) (e : HCircuit B m ρ) (z : Lift.Rows B r) :
    HCircuit (A+B) (n+m+r) (τ+ρ) := by
  classical
  obtain ⟨U,le,q⟩ := z
  intro V _ _ v
  have p : (∑ i : Y, if i ∈ U then 1 else 0) ≤ r := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
    exact le
  refine ((h V v).merge (e V v)).trans (t:=0) ((HMake.collect
    (fun i : Y => if i ∈ U then 1 else 0) ?_).mono p)
  intro y
  rw [act_add]
  by_cases hy : y ∈ U
  · rw [ite_eq_left hy]
    exact .add (.base (.inl ⟨y,rfl⟩)) (.base (.inr ⟨y,rfl⟩))
  · have zero : act B v y = 0 := by simp [act,q y hy]
    rw [ite_eq_right hy,zero,add_zero]
    exact .free fun _ w => .base (.inl ⟨y,(Set.mem_singleton_iff.mp w).symm⟩)

theorem HFlagged.increment [Fintype I] [DecidableEq I] {f : Flag I}
    (h : HFlagged f A n τ) (e : HCircuit B m ρ) (z : Lift.Rows B r) :
    HFlagged f (A+B) (n+Fintype.card I*m+Fintype.card I*r) (τ+ρ) := by
  obtain ⟨M,s,c⟩ := h
  exact ⟨_,s.add (Flag.Spec.copy f B),c.increment (e.copies I) (z.copies I)⟩

theorem HBudget.increment (h : HBudget A n a τ) (e : HCircuit B m ρ) (z : Lift.Rows B r) :
    HBudget (A+B) (n+m+r) a (τ+ρ) := by
  obtain ⟨I,fi,di,f,p,u,v,w⟩ := h
  exact (w.increment e z).budget p u v (by rw [mul_add,mul_add])
end
end Sharp

-- Sharp.HLiftVary
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {n m l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ ρ : ℕ}
variable {a b c d p r : ℕ}

namespace Lift
variable {S : Type}

section
variable [Fintype S]
variable [Fintype X]

theorem hstart [DecidableEq S] [Nonempty S] (h : S → ℕ) (A : S → Matrix X X ℚ)
    {M : Matrix (S × X) (S × X) ℚ} (g : HBudget M (Fintype.card S * n) a τ)
    (diag : ∀ i j, h j ≤ h i → block M i j = if i=j then A i else 0) :
    HFamily A n (a * Fintype.card S) τ := by
  refine ⟨S,inferInstance,inferInstance,descending h,id,a,M,Fintype.card_pos,le_rfl,
    le_rfl,?_,?_,g⟩
  · intro i j e
    exact Matrix.one_apply_ne e
  · intro i j le
    have w : (descending h).change M i j = block M i j := by
      ext x y
      simp [Flag.change_apply,descending,Matrix.one_apply,ite_mul,mul_ite,block]
    exact w.trans (diag i j (above_le le))
omit [Fintype S] in
theorem HFamily.copyRight {A : S → Matrix X X ℚ} (h : HFamily A n a τ)
    (J : Type) [Fintype J] [DecidableEq J] :
    HFamily (fun s => A s ⊗ₖ (1 : Matrix J J ℚ)) (Fintype.card J * n) a τ := by
  obtain ⟨I,fi,di,f,t,b,M,p,l,e,u,d,g⟩ := h
  let E := (Equiv.prodAssoc I X J).symm
  let N := (M ⊗ₖ (1 : Matrix J J ℚ)).submatrix E E
  have c := (g.copyRight J).submatrix E E E.injective
  rw [mul_left_comm] at c
  refine ⟨I,fi,di,f,t,b,N,p,l,e,u,?_,c⟩
  intro i j le
  have w : f.change N i j = (f.change M i j) ⊗ₖ (1 : Matrix J J ℚ) := by
    ext ⟨x,v⟩ ⟨y,w⟩
    simp [N,E,Flag.change_apply,sum_mul,mul_assoc]
  rw [w,d i j le]
  split <;> simp
end

variable [Fintype I] [DecidableEq I] {f : Flag I} {t : I → S}
  {A B : S → Matrix X X ℚ}
variable [Fintype X]

theorem fan_hcircuit (t : I → S) (h : ∀ s, HCircuit (B s) m ρ) :
    HCircuit (fan t B) (Fintype.card I * m) ρ := by
  have u := HCircuit.parallel _ (fun _ => m) (fun i => h (t i))
  rw [sum_const,card_univ,smul_eq_mul] at u
  apply (u.reindex (Equiv.prodComm ..) (Equiv.prodComm ..)).of_eq
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i=j <;> simp [fan,e,Matrix.blockDiagonal_apply,Matrix.reindex_apply]

theorem HFamily.increment (h : HFamily A n a τ) (cst : ∀ s, HCircuit (B s) m ρ)
    (rows : ∀ s, Rows (B s) r) : HFamily (fun s => A s+B s) (n+m+r) a (τ+ρ) := by
  obtain ⟨I,fi,di,f,t,u,M,p,l,e,w,d,g⟩ := h
  refine ⟨I,fi,di,f,t,u,_,p,l,e,w,d.add (fan_delivers w B),?_⟩
  rw [mul_add,mul_add]
  exact g.increment (fan_hcircuit t cst) (fan_rows t rows)

theorem HFamily.exchange (h : HFamily A n a τ) (T : Finset J)
    (old new : J → S → Matrix X X ℚ) (eq : ∀ s, A s = ∑ j ∈ T, old j s)
    (cost : ∀ j s, HCircuit (new j s-old j s) m ρ)
    (rows : ∀ j s, Rows (new j s-old j s) r) :
    HFamily (fun s => ∑ j ∈ T, new j s) (n+T.card*(m+r)) a (τ+T.card*ρ) := by
  classical
  have p (V : Finset J) :
      HFamily (fun s => A s + ∑ j ∈ V, (new j s-old j s)) (n+V.card*(m+r)) a (τ+V.card*ρ) := by
    induction V using Finset.induction_on with
    | empty => simpa using h
    | @insert j V out ih =>
      have q := ih.increment (B:=fun s => new j s-old j s) (cost j) (rows j)
      rw [card_insert_of_notMem out]
      refine ((q.mono (le_of_eq (by ring)) le_rfl).grow (le_of_eq (by ring))).of_eq ?_
      funext s
      rw [sum_insert out,add_comm (new j s-old j s),add_assoc]
  apply (p T).of_eq
  funext s
  rw [sum_sub_distrib,← eq s,add_comm,sub_add_cancel]
end Lift
end
end Sharp

-- Sharp.HLiftPublic
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ : ℕ}
variable {a b c k p r : ℕ}

namespace Lift
variable {S : Type}
variable [DecidableEq X] [Fintype X]

theorem hperm_delta {P Q : Equiv.Perm X} {E : Finset X}
    (ok : ∀ x ∉ E, P x=Q x) (le : E.card ≤ b) :
    HCircuit (perm P - perm Q) (2*b) 0 ∧ Rows (perm P - perm Q) (2*b) := by
  let U := E.image fun x => (P x,x)
  let V := E.image fun x => (Q x,x)
  have support : (univ.filter (fun z : X × X => (perm P - perm Q) z.1 z.2 ≠ 0)) ⊆ U ∪ V := by
    rintro ⟨i,j⟩ hz
    have ne : (perm P - perm Q) i j ≠ 0 := (mem_filter.mp hz).2
    rw [Matrix.sub_apply,perm_apply,perm_apply] at ne
    by_cases out : j ∈ E
    · by_cases p : i=P j
      · exact mem_union_left _ (mem_image.mpr ⟨j,out,Prod.ext p.symm rfl⟩)
      by_cases q : i=Q j
      · exact mem_union_right _ (mem_image.mpr ⟨j,out,Prod.ext q.symm rfl⟩)
      exact False.elim (ne (by simp [p,q]))
    · exact False.elim (ne (by rw [ok j out,sub_self]))
  have small : (U ∪ V).card ≤ 2*b := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans le)
      (card_image_le.trans le))
  have w : HBound (perm P - perm Q) 0 := by
    intro i j
    simp only [Matrix.sub_apply,perm_apply]
    split_ifs <;> simp only [sub_self,sub_zero,zero_sub] <;>
      first | exact Weak.zero | exact Weak.one
  refine ⟨(HCircuit.budget w).mono ((card_le_card support).trans small),
    ⟨(U ∪ V).image Prod.fst,card_image_le.trans small,?_⟩⟩
  intro i h j
  by_contra z
  exact h (mem_image.mpr ⟨(i,j),support (mem_filter.mpr ⟨mem_univ _,z⟩),rfl⟩)

theorem hvisible_delta (f : X → Cube n) (P : Equiv.Perm X) (i : Fin n)
    (err : (univ.filter fun y => f (P y) ≠ f y + bit i).card ≤ b) :
    let D := perm (skew (flip i) (fun _ => P)) - perm (visible f P)
    HCircuit D (2*(b*Fintype.card (Cube n))) 0 ∧ Rows D (2*(b*Fintype.card (Cube n))) := by
  let E := univ.filter fun y => f (P y) ≠ f y + bit i
  apply hperm_delta (E:=E ×ˢ univ)
  · rintro ⟨y,x⟩ out
    have eq : f (P y) = f y + bit i :=
      not_not.mp fun p => out (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,p⟩,mem_univ _⟩)
    change (P y,x+bit i) = (P y,x+f y+f (P y))
    rw [eq,← add_assoc,Binary.cancel_right]
  · rw [card_product,card_univ]
    exact Nat.mul_le_mul_right _ err
variable [Fintype S] [DecidableEq S] [Nonempty S]

theorem hpublic_blocks (height : S → ℕ) (f : S → X → Cube n) (P : S → Fin n → Equiv.Perm X)
    {M : Matrix (S × X) (S × X) ℚ}
    (g : HBudget M (Fintype.card S * Fintype.card X * r) a τ)
    (diag : ∀ i j, height j ≤ height i →
      block M i j = if i=j then ∑ k, perm (P i k) else 0) :
    HFamily (fun i => ∑ k, perm (visible (f i) (P i k)))
      (Fintype.card X * Fintype.card (Cube n) * r) (a * Fintype.card S) τ := by
  have c := (g.copyRight (Cube n)).submatrix (expose f) (expose f) (expose_injective f)
  have e : Fintype.card (Cube n) * (Fintype.card S * Fintype.card X * r) =
      Fintype.card S * (Fintype.card X * Fintype.card (Cube n) * r) := by ring
  rw [e] at c
  exact hstart height _ c (fun i j h => expose_blocks f P (diag i j h))
omit [Fintype S] [DecidableEq S] [Nonempty S] in
theorem hreadout (f : S → X → Cube n) (P : S → Fin n → Equiv.Perm X)
    (h : HFamily (fun i => ∑ j, perm (visible (f i) (P i j)))
      (Fintype.card X * Fintype.card (Cube n) * r) a τ)
    (bound : n*b ≤ Fintype.card X)
    (errors : ∀ s j, (univ.filter fun y => f s (P s j y) ≠ f s y + bit j).card ≤ b) :
    HFamily (fun i => transport flip (fun j _ => P i j))
      (Fintype.card X * Fintype.card (Cube n) * (r+4)) a τ := by
  have v (j : Fin n) (s : S) := hvisible_delta (f s) (P s j) j (errors s j)
  have u := h.exchange univ (fun j s => perm (visible (f s) (P s j)))
    (fun j s => perm (skew (flip j) (fun _ => P s j))) (fun _ => rfl)
    (fun j s => (v j s).1) (fun j s => (v j s).2)
  rw [mul_zero,add_zero] at u
  apply u.mono _ le_rfl
  rw [card_univ,Fintype.card_fin,mul_add _ r]
  apply Nat.add_le_add_left
  calc
    _ = n*b * Fintype.card (Cube n) * 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
end Lift
end
end Sharp

-- Sharp.HLiftCycle
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {m : ℕ}

variable {τ : ℕ}
variable {b k L p r : ℕ}

namespace Lift

theorem perm_height [DecidableEq X] (P : Equiv.Perm X) : HBound (perm P) τ := by
  intro i j
  rw [perm_apply]
  split
  · exact Weak.one
  · exact Weak.zero
end Lift

namespace Cycle
variable [NeZero k]

def correctedHeight (k : ℕ) := k*(k+1)+1

theorem single_height {X : Type} [DecidableEq X] (x y : X) :
    Weak τ ((Pi.single x 1 : X → ℚ) y) := by
  rw [Pi.single_apply]
  split
  · exact Weak.one
  · exact Weak.zero

theorem corrected_height : HBound (corrected k L) (correctedHeight k) := by
  intro i j
  have p : Weak 0 (next j i) := by
    unfold next
    split
    · exact single_height _ _
    · exact Weak.zero
  have w : Weak (k*(k+1)) (feedback k L j.val i) := by
    rw [feedback,Finset.sum_apply]
    have e := Weak.sum (range k) (t:=k) (v:=fun r =>
      (if k = segment L r + (j.val + 1) then
        coefficient k r • (Pi.single (↑(r%L) : ZMod k) (1:ℚ) : ZMod k → ℚ) else 0) i)
    rw [card_range] at e
    apply e
    intro r _
    split
    · rw [Pi.smul_apply,smul_eq_mul]
      have u : Weak k (coefficient k r) := by
        simpa [coefficient] using ((Weak.one (t:=0)).neg.pow (k-r)).mul
          (Weak.nat (Nat.choose_le_two_pow k r))
      exact u.mul (single_height (τ:=0) _ _)
    · exact Weak.zero
  exact (p.sub w).mono (by simp [correctedHeight])

def stepHeight (k m : ℕ) :=
  powHeight k (2^m) (correctedHeight k + invHeight k (correctedHeight k))

theorem step_height (t : ℤ) (b : t.natAbs ≤ 2^m) :
    HBound (step k L t) (stepHeight k m) := by
  have p (A : Mat k) (h : HBound A (correctedHeight k + invHeight k (correctedHeight k))) :
      HBound (A^t.natAbs) (stepHeight k m) := by
    apply (h.pow _).grow
    unfold stepHeight powHeight
    rw [ZMod.card]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) b)
  unfold step
  split
  · exact p _ (corrected_height.grow (Nat.le_add_right ..))
  · apply p
    apply (corrected_height.inv).grow
    rw [ZMod.card]
    exact Nat.le_add_left ..
end Cycle
end
end Sharp

-- Sharp.HLiftErase
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {n m : ℕ}

variable {τ : ℕ}
variable {a b c d k L p r : ℕ}

namespace Lift
open Sharp.Cycle
variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [NeZero k]

theorem hslice_combine (P : Equiv.Perm X) (u : X → Mat k)
    (cst : ∀ x, HCircuit (u x ⊗ₖ (1 : Matrix J J ℚ)) m τ) :
    HCircuit (slice J P u) (Fintype.card X * m) τ := by
  let c : ZMod k × X × J → (ZMod k × J) × X := fun p => ((p.1,p.2.2),p.2.1)
  let r : ZMod k × X × J → (ZMod k × J) × X := fun p => ((p.1,p.2.2),P.symm p.2.1)
  have inj : Function.Injective c := by
    rintro ⟨i,x,b⟩ ⟨j,y,d⟩ eq
    simp only [c,Prod.mk.injEq] at eq
    exact Prod.ext eq.1.1 (Prod.ext eq.2 eq.1.2)
  have h := HCircuit.parallel _ (fun _ => m) cst
  rw [sum_const,card_univ,smul_eq_mul] at h
  apply (h.submatrix r c inj).of_eq
  ext ⟨i,x,b⟩ ⟨j,y,d⟩
  by_cases e : x = P y
  · subst x
    simp [r,c,slice,Matrix.blockDiagonal_apply,Matrix.one_apply]
  · have a : P.symm x ≠ y := fun h => e (by rw [← h,P.apply_symm_apply])
    simp [r,c,slice,Matrix.blockDiagonal_apply,e,a]

def sliceHeight (k m : ℕ) := Batch.strHeight m (stepHeight k m + 0 + 1)

theorem hslice_cost (eq : k=L*L) (pos : 0 < L) (size : Fintype.card J = 2^m)
    (P : Equiv.Perm X) (t : X → ℤ) (bound : ∀ x, (t x).natAbs * L ≤ 2^m) :
    let D := adjusted J k L P t - physical J k P t
    HCircuit D (Fintype.card X * (20*7^m)) (sliceHeight k m) ∧ Rows D (Fintype.card X * (2^m)^2) := by
  dsimp only [adjusted,physical]
  rw [slice_sub]
  constructor
  · apply hslice_combine
    intro x
    obtain ⟨R,C,r,c,h⟩ := (step_spec eq pos (t x)).2
    exact Batch.hpadded size (r.trans (bound x)) (c.trans (bound x)) _
      ((step_height (k:=k) (L:=L) (m:=m) (t x) ((Nat.le_mul_of_pos_right _ pos).trans (bound x))).sub (perm_height (τ:=0) (cyclic k (t x))))
      (fun i j e => sub_eq_zero.mpr (h i j e))
  · rw [pow_two,← size]
    apply slice_rows
    intro x
    obtain ⟨R,C,r,c,h⟩ := (step_spec eq pos (t x)).2
    exact ⟨R,(r.trans (bound x)).trans_eq size.symm,
      fun i e j => sub_eq_zero.mpr (h i j (.inl e))⟩
variable {S : Type}

theorem herase_families (eq : k=L*L) (pos : 0 < L) (size : Fintype.card J = 2^m)
    (fee : n * (20*7^m+(2^m)^2) ≤ k*L)
    (P : S → Fin n → Equiv.Perm X) (t : S → Fin n → X → ℤ)
    (bound : ∀ s j x, (t s j x).natAbs * L ≤ 2^m)
    (h : HFamily (fun s => ∑ j, physical J k (P s j) (t s j)) (k * Fintype.card X * r) a τ) :
    HFamily (fun s => (∑ j, perm (P s j)) ⊗ₖ (1 : Matrix J J ℚ))
      (Fintype.card X * (r+L)) (a*k) (τ+n*sliceHeight k m) := by
  have z (j : Fin n) (s : S) := hslice_cost eq pos size (P s j) (t s j) (bound s j)
  have u := h.exchange univ (fun j s => physical J k (P s j) (t s j))
    (fun j s => adjusted J k L (P s j) (t s j)) (fun _ => rfl)
    (fun j s => (z j s).1) (fun j s => (z j s).2)
  rw [card_univ,Fintype.card_fin] at u
  rw [show a*k=a*Fintype.card (ZMod k) by rw [ZMod.card]]
  apply u.absorb (fun s => adjusted_spec eq pos (P s) (t s)) Fintype.card_pos
  · change k ≤ _
    exact (ZMod.card k).symm.le
  · rw [ZMod.card]
    calc
      _ = k * Fintype.card X * r + Fintype.card X * (n * (20*7^m+(2^m)^2)) := by ring
      _ ≤ k * Fintype.card X * r + Fintype.card X * (k*L) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ fee) _
      _ = _ := by ring
variable [Fintype I] [LinearOrder I]

theorem hno_axes (empty : Fintype.card I = 0)
    (σ : Fin n → Equiv.Perm X) (P : S → Fin n → X → Equiv.Perm (Window k I))
    (h : HFamily (fun s => transport σ (P s) ⊗ₖ (1 : Matrix J J ℚ)) r a τ) :
    HFamily (fun _ : S => (∑ j, perm (σ j)) ⊗ₖ (1 : Matrix J J ℚ)) r a τ := by
  let _ := Fintype.card_eq_zero_iff.mp empty
  let u : X × J → (Window k I × X) × J := fun p => ((0,p.1),p.2)
  have inj : Function.Injective u := by
    intro x y e
    exact congrArg (fun z : (Window k I × X) × J => (z.1.2,z.2)) e
  apply (h.submatrix u u inj).of_eq
  funext s
  ext ⟨x,b⟩ ⟨y,c⟩
  have hit (j : Fin n) : P s j y 0 = (0 : Window k I) := Subsingleton.elim ..
  simp [Matrix.sum_apply,transport,perm_apply,skew,u,hit]
end Lift
end
end Sharp

-- Sharp.HLiftStrip
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I J : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ : ℕ}
variable {a b c k L p r : ℕ}
open Cluster

theorem Cluster.HPrice.dropRight [Fintype X] [Fintype J] [DecidableEq J]
    {A : Matrix X X ℚ} (h : HPrice (A ⊗ₖ (1 : Matrix J J ℚ)) p a τ)
    (pos : 0 < Fintype.card J) : HPrice A p (a * Fintype.card J) τ := by
  have z := h.reindex (Equiv.prodComm X J) (Equiv.prodComm X J)
  have u : HPrice ((1 : Matrix J J ℚ) ⊗ₖ A) p a τ := by
    apply z.of_eq
    ext ⟨j,x⟩ ⟨i,y⟩
    simp [Matrix.reindex_apply,mul_comm]
  exact u.fold pos

namespace Lift
open Sharp.Cycle
variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [NeZero k]
variable {S : Type}
variable [Fintype I] [LinearOrder I]

theorem hstrip_family_dim (eq : k=L*L) (pos : 0 < L) (size : Fintype.card J = 2^m)
    (fee : n * (20*7^m+(2^m)^2) ≤ k*L) (extent : b*L ≤ 2^m)
    (σ : Fin n → Equiv.Perm X) (p : ℕ) (count : Fintype.card I = p)
    (P : S → Fin n → X → Equiv.Perm (Window k I)) (tri : ∀ s j x, Tri (P s j x) b)
    (h : HFamily (fun s => transport σ (P s) ⊗ₖ (1 : Matrix J J ℚ))
      (k^p * Fintype.card X * r) a τ) :
    HFamily (fun _ : S => (∑ j, perm (σ j)) ⊗ₖ (1 : Matrix J J ℚ))
      (Fintype.card X * (r+p*L)) (a*k^p) (τ+p*(n*sliceHeight k m)) := by
  induction p generalizing I r a τ with
  | zero =>
    simp only [pow_zero,one_mul,mul_one,zero_mul,add_zero] at h ⊢
    exact hno_axes count σ P h
  | succ p ih =>
    have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    let i := (univ : Finset I).max' univ_nonempty
    have last (j : I) : j ≤ i := le_max' univ _ (mem_univ _)
    have c : Fintype.card (Rest i) = p := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq,count]
      omega
    choose Q t valid charge decomp using fun s j x => peel (tri s j x) last
    let W := Window k (Rest i)
    have w : Fintype.card W = k^p := (window_size _).trans (by rw [c])
    have hq : k^(p+1) * Fintype.card X * r = k * Fintype.card (W × X) * r := by
      rw [Fintype.card_prod,w,pow_succ']
      ring
    rw [hq] at h
    let U (s : S) (j : Fin n) := skew (σ j) (Q s j)
    let V (s : S) (j : Fin n) (p : W × X) := t s j p.2 p.1
    have z := h.submatrix (combine i) (combine i) (combine_inj i)
    have init : HFamily (fun s => ∑ j, physical J k (U s j) (V s j))
        (k * Fintype.card (W × X) * r) a τ :=
      z.of_eq (funext fun s => regroup_sum i σ (P s) (Q s) (t s) (decomp s))
    have paid := herase_families eq pos size fee U V (fun s j p =>
      (Nat.mul_le_mul_right _ (charge s j p.2 p.1)).trans extent) init
    rw [Fintype.card_prod,w] at paid
    have out := ih c Q valid paid
    rw [pow_succ',Nat.succ_mul,add_comm (p*L),← add_assoc r,← mul_assoc a k]
    exact out.grow (le_of_eq (by ring))
open Cluster

theorem hstrip_family (eq : k=L*L) (pos : 0 < L)
    (size : Fintype.card J = 2^m) (fee : n * (20*7^m+(2^m)^2) ≤ k*L)
    (extent : b*L ≤ 2^m) (save : p*L ≤ 2^m)
    (σ : Fin n → Equiv.Perm X) (P : S → Fin n → X → Equiv.Perm (Window k I))
    (count : Fintype.card I = p) (tri : ∀ s j x, Tri (P s j x) b)
    (h : HFamily (fun s => transport σ (P s))
      (Fintype.card (Window k I) * Fintype.card X * r) a τ) :
    HPrice (∑ j, perm (σ j)) (r+1) (a*k^p*2^m) (τ+p*(n*sliceHeight k m)) := by
  have c := h.copyRight J
  rw [window_size,count,mul_comm (Fintype.card J),mul_assoc _ r,mul_comm r] at c
  have x := hstrip_family_dim eq pos size fee extent σ p count P tri c
  have v : HPrice ((∑ j, perm (σ j)) ⊗ₖ (1 : Matrix J J ℚ)) (r+1) (a*k^p) (τ+p*(n*sliceHeight k m)) := by
    apply x.finish.price
    rw [Fintype.card_prod,mul_assoc,mul_add (Fintype.card J) r 1,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (save.trans_eq size.symm))
  have z := v.dropRight (by rw [size]; positivity)
  rwa [size] at z
end Lift
end
end Sharp

-- Sharp.HLiftAddress
namespace Sharp
open Finset
noncomputable section

variable {J : Type} {n m : ℕ}

variable {τ : ℕ}
variable {a d k L p r : ℕ}

namespace Lift
variable {D : Type}
open Cluster
variable {q C u : ℕ} {G S : Type} [Group G] [DecidableEq G] [Fintype D] [LinearOrder D]
  [NeZero k] [Fintype S] [DecidableEq S] [Nonempty S]

theorem haddress (hn : 1 ≤ n) (A : Action n d C G) (w : Fin p → G)
    (choice : Fits n (2*d) q k L m) (num : Fintype.card D*p=q)
    (chance : n*u ≤ Fintype.card (Tape k p)) (small : ∀ j, (errors A w k j).card ≤ u)
    (height : S → ℕ) (select : S → D) (P : S → Fin n → Equiv.Perm (Bank k D p))
    (order : ∀ s j, Tri (P s j) (2*d))
    (placed : ∀ s j z, project (select s) (P s j z) =
      program A w k j (project (select s) z))
    {M : Matrix (S × Bank k D p) (S × Bank k D p) ℚ} (g : HPrice M r a τ)
    (diag : ∀ i j, height j ≤ height i →
      block M i j = if i=j then ∑ v, perm (P i v) else 0) :
    HPrice (adj n) (r+5) (a * Fintype.card S * k^q * 2^m) (τ+q*(n*sliceHeight k m)) := by
  have gm := g.budget
  rw [Fintype.card_prod] at gm
  let reader (s : S) (z : Bank k D p) := observe A w (project (select s) z)
  have v := hpublic_blocks height reader P gm diag
  have e := hreadout reader P v (Nat.mul_div_le (Fintype.card (Bank k D p)) n)
    (fun s j => reads_bank hn A w chance small _ _ _ (placed s j))
  have result := hstrip_family (J:=Fin (2^m)) choice.eq choice.pos (Fintype.card_fin _)
    choice.fee choice.extent choice.save flip (fun s j _ => P s j)
    ((axes_count D p).trans num) (fun s j _ => order s j) e
  rwa [flip_sum] at result
end Lift
end
end Sharp
