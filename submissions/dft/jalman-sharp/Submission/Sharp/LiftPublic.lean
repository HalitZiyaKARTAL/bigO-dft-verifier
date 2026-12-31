import Submission.Sharp.LiftBank

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Flags whose prescribed diagonal blocks depend on frozen labels

The slot construction already has a flag before cycle erasure. Different
physical slices can carry different words. The label map is constant on
the support of each row of the basis change, so a correction can still
be routed on the original labels.
-/
namespace Sharp
open Finset
noncomputable section

variable {I J X Y : Type} {p r : ℕ}

namespace Lift
variable {S : Type}
variable [Fintype I] [DecidableEq I] {f : Flag I} {t : I → S}
  {A B : S → Matrix X X ℚ} {M N : Matrix (I × X) (I × X) ℚ}

def Respects (f : Flag I) (t : I → S) :=
  ∀ i j, t i ≠ t j → f.U i j = 0

def Delivers (f : Flag I) (t : I → S) (M : Matrix (I × X) (I × X) ℚ)
    (A : S → Matrix X X ℚ) :=
  ∀ i j, f.rank i ≤ f.rank j → f.change M i j = if i=j then A (t i) else 0

theorem Delivers.add (h : Delivers f t M A) (e : Delivers f t N B) :
    Delivers f t (M + N) (fun s => A s + B s) := by
  intro i j le
  have u : f.change (M+N) i j = f.change M i j + f.change N i j := by
    ext
    simp [Flag.change_apply,mul_add,sum_add_distrib]
  rw [u,h i j le,e i j le]
  split <;> simp

theorem Delivers.sub (h : Delivers f t M A) (u v : Y → X) :
    Delivers f t (M.submatrix (Prod.map id u) (Prod.map id v))
      (fun s => (A s).submatrix u v) := by
  intro i j le
  have q : f.change (M.submatrix (Prod.map id u) (Prod.map id v)) i j =
      (f.change M i j).submatrix u v := by
    ext
    simp [Flag.change_apply]
  rw [q,h i j le]
  split <;> rfl
variable [Fintype J] [DecidableEq J]

theorem Respects.prod (u : Respects f t) (g : Flag J) :
    Respects (f.prod g) (fun p => t p.1) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ neq
  change t i ≠ t r at neq
  simp [Flag.prod,u i r neq]

theorem Delivers.nest {B : S → Matrix (J × X) (J × X) ℚ}
    {M : Matrix (I × J × X) (I × J × X) ℚ} {g : Flag J}
    (h : Delivers f t M B) (p : ∀ s, g.Spec (B s) (A s)) :
    Delivers (f.prod g) (fun x => t x.1) (unnest M) A := by
  rintro ⟨i,j⟩ ⟨r,z⟩ le
  obtain ⟨ir,jz⟩ := Flag.prod_rank le
  rw [Flag.change_prod,h i r ir]
  by_cases eq : i=r
  · subst r
    simp [p (t i) _ _ (jz rfl)]
  · simp [eq,Flag.change,block]
end Lift
end
end Sharp

/-! # Starting a family on height-ordered physical labels -/
namespace Sharp
open Finset
noncomputable section

variable {r : ℕ}

namespace Lift
variable {S : Type}
variable [Fintype S]

def above (h : S → ℕ) (x : S) := univ.filter fun y => h x < h y

theorem above_lt (h : S → ℕ) (x : S) : (above h x).card < Fintype.card S := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun q => (lt_irrefl _ ((mem_filter.mp (q (mem_univ x))).2))⟩

theorem above_le {h : S → ℕ} {x y : S} (le : (above h x).card ≤ (above h y).card) :
    h y ≤ h x := by
  by_contra! lt
  have ss : above h y ⊂ above h x := by
    refine ⟨?_,?_⟩
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt.trans (mem_filter.mp hi).2⟩
    · intro r
      exact lt_irrefl _ (mem_filter.mp (r (show y ∈ above h x from
        mem_filter.mpr ⟨mem_univ _,lt⟩))).2
  exact (card_lt_card ss).not_ge le

def descending [DecidableEq S] (h : S → ℕ) : Flag S where
  U := 1
  V := 1
  uv := one_mul _
  vu := one_mul _
  rank := fun x => (above h x).card
  len := Fintype.card S
  lt := above_lt h
end Lift
end
end Sharp

/-! # Corrections varying by physical label -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I X : Type} {r : ℕ}

namespace Lift
variable {S : Type}
variable [Fintype I] [DecidableEq I] {f : Flag I} {t : I → S} {B : S → Matrix X X ℚ}

def fan (t : I → S) (B : S → Matrix X X ℚ) : Matrix (I × X) (I × X) ℚ :=
  Matrix.of fun i j => if i.1 = j.1 then B (t i.1) i.2 j.2 else 0

theorem fan_delivers (r : Respects f t) (B : S → Matrix X X ℚ) :
    Delivers f t (fan t B) B := by
  intro i j _
  have eq : f.change (fan t B) i j =
      f.change ((1 : Matrix I I ℚ) ⊗ₖ B (t i)) i j := by
    ext x y
    rw [Flag.change_apply,Flag.change_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases e : t i=t u
    · simp [fan,e,Matrix.one_apply,ite_mul]
    · simp [r i u e]
  rw [eq,f.change_copy]
variable [Fintype X]

omit [Fintype X] in
theorem fan_rows (t : I → S) (h : ∀ s, Rows (B s) r) : Rows (fan t B) (Fintype.card I * r) := by
  classical
  choose U le z using h
  let F (i : I) := (U (t i)).image (Prod.mk i)
  refine ⟨univ.biUnion F,card_biUnion_le.trans ?_,?_⟩
  · have u (i : I) (_ : i ∈ univ) : (F i).card ≤ r := card_image_le.trans (le _)
    simpa using sum_le_sum u
  rintro ⟨i,x⟩ out ⟨j,y⟩
  have nx : x ∉ U (t i) := fun e =>
    out (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ e⟩)
  simp [fan,z _ x nx]
end Lift
end
end Sharp

/-! # Correcting permutations on exceptional columns -/
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n p : ℕ}

namespace Lift

variable [DecidableEq X] [Fintype X]

def visible (f : X → Cube n) (P : Equiv.Perm X) : Equiv.Perm (X × Cube n) where
  toFun p := (P p.1,p.2 + f p.1 + f (P p.1))
  invFun p := (P.symm p.1,p.2 + f p.1 + f (P.symm p.1))
  left_inv := by rintro ⟨y,x⟩; simp [Binary.cancel_right]
  right_inv := by rintro ⟨y,x⟩; simp [Binary.cancel_right]

def flip (i : Fin n) : Equiv.Perm (Cube n) := Equiv.addRight (bit i)
end Lift
end
end Sharp

/-! # Public readout on dependent diagonal blocks -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X : Type} {k n p : ℕ}

namespace Lift
variable {S : Type}
variable [Fintype X] [DecidableEq X]

def expose (f : S → X → Cube n) (p : S × X × Cube n) : (S × X) × Cube n :=
  ((p.1,p.2.1),p.2.2+f p.1 p.2.1)
omit [Fintype X] [DecidableEq X] in
theorem expose_injective (f : S → X → Cube n) : Function.Injective (expose f) := by
  rintro ⟨s,y,x⟩ ⟨t,z,w⟩ q
  simp only [expose,Prod.mk.injEq] at q
  obtain ⟨⟨rfl,rfl⟩,eq⟩ := q
  rw [add_right_cancel eq]
omit [Fintype X] in
theorem visible_entry (P : Equiv.Perm X) (f : X → Cube n) (u v : X) (x y : Cube n) :
    perm P u v * (1 : Matrix (Cube n) (Cube n) ℚ) (x+f u) (y+f v) =
      perm (visible f P) (u,x) (v,y) := by
  have q : x+f u = y+f v ↔ x = y+f v+f u :=
    ⟨fun e => by rw [← e,Binary.cancel_right],fun e => by rw [e,Binary.cancel_right]⟩
  by_cases h : u=P v
  · subst u
    simp only [perm_apply,Matrix.one_apply,visible,Equiv.coe_fn_mk,Prod.mk.injEq,
      q,ite_true,one_mul,true_and]
  · simp [perm_apply,visible,h]
variable [Fintype S] [DecidableEq S] [Nonempty S]

omit [Fintype X] [Fintype S] [Nonempty S] in
theorem expose_blocks (f : S → X → Cube n) (P : S → Fin n → Equiv.Perm X)
    {M : Matrix (S × X) (S × X) ℚ} {i j : S}
    (diag : block M i j = if i=j then ∑ k, perm (P i k) else 0) :
    block ((M ⊗ₖ (1 : Matrix (Cube n) (Cube n) ℚ)).submatrix (expose f) (expose f)) i j =
      if i=j then ∑ k, perm (visible (f i) (P i k)) else 0 := by
  ext ⟨u,x⟩ ⟨v,y⟩
  change block M i j u v * (1 : Matrix (Cube n) (Cube n) ℚ)
    (x+f i u) (y+f j v) = _
  rw [diag]
  by_cases h : i=j
  · subst j
    simp only [ite_true,Matrix.sum_apply,sum_mul]
    exact sum_congr rfl fun k _ => visible_entry _ _ _ _ _ _
  · simp [h]
end Lift
end
end Sharp
