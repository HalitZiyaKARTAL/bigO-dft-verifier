import Submission.Sharp.RatePad
import Submission.Sharp.LiftCycle
import Submission.Sharp.LiftPadding
import Submission.Sharp.LiftProgram
import Mathlib.Data.Prod.Lex

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Paying only for rows affected by an additive correction -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I X Y : Type} {r : ℕ} {A : Matrix Y X ℚ}

namespace Lift

def Rows (A : Matrix Y X ℚ) (r : ℕ) : Prop :=
  ∃ U : Finset Y, U.card ≤ r ∧ ∀ y ∉ U, ∀ x, A y x = 0

theorem Rows.copies (h : Rows A r) (I : Type) [Fintype I] [DecidableEq I] :
    Rows ((1 : Matrix I I ℚ) ⊗ₖ A) (Fintype.card I * r) := by
  obtain ⟨U,le,z⟩ := h
  refine ⟨univ ×ˢ U,?_,?_⟩
  · rw [card_product,card_univ]
    exact Nat.mul_le_mul_left _ le
  rintro ⟨i,y⟩ no ⟨j,x⟩
  have u : y ∉ U := fun p => no (mem_product.mpr ⟨mem_univ _,p⟩)
  simp [z y u]
end Lift
end
end Sharp

/-! # Erasing a controlled unipotent motion on a flag -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I J X Y : Type} {k L r : ℕ}

theorem Flag.Spec.sum [Fintype I] [DecidableEq I] {f : Flag I}
    (s : Finset J) (M : J → Matrix (I × Y) (I × X) ℚ) (A : J → Matrix Y X ℚ)
    (h : ∀ j, f.Spec (M j) (A j)) : f.Spec (∑ j ∈ s, M j) (∑ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i j _
    ext y x
    simp [Flag.change_apply]
  | @insert j s out ih =>
    rw [sum_insert out,sum_insert out]
    exact (h j).add ih

namespace Lift
open Sharp.Cycle
variable [DecidableEq X] [DecidableEq J]

def slice (J : Type) [DecidableEq J] (P : Equiv.Perm X) (u : X → Mat k) :
    Matrix (ZMod k × X × J) (ZMod k × X × J) ℚ :=
  Matrix.of fun x y =>
    if x.2.1 = P y.2.1 then (if x.2.2 = y.2.2 then u y.2.1 x.1 y.1 else 0) else 0

theorem slice_sub (P : Equiv.Perm X) (u v : X → Mat k) :
    slice J P u - slice J P v = slice J P (fun i => u i - v i) := by
  ext x y
  by_cases h : x.2.1 = P y.2.1 <;> by_cases e : x.2.2 = y.2.2 <;> simp [slice,h,e]

theorem sandwich [Fintype I] (A B V : Matrix I I ℚ) (i j : I) :
    (∑ u, ∑ v, A i u * V v j * B u v) = (A*B*V) i j := by
  rw [mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun v _ => by ring
variable [NeZero k]

theorem remove (P : Equiv.Perm X) (u : X → Mat k) (h : ∀ x, Aligned L (u x)) :
    (frame k L).Spec (slice J P u) (perm P ⊗ₖ (1 : Matrix J J ℚ)) := by
  intro i j le
  ext ⟨x,r⟩ ⟨y,s⟩
  rw [Flag.change_apply]
  by_cases e : x = P y
  · by_cases t : r=s
    · simp only [slice,Matrix.of_apply,e,t,ite_true]
      rw [sandwich,h y i j le]
      split <;> simp [perm_apply]
    · split <;> simp [slice,t]
  · split <;> simp [slice,e,perm_apply]
end Lift
end
end Sharp

/-! # Summing the cost of corrections on disjoint slices -/
namespace Sharp
open Finset
noncomputable section

variable {J X : Type} {b k L p : ℕ}

namespace Lift
open Sharp.Cycle
variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [NeZero k]

omit [NeZero k] in
theorem slice_rows (P : Equiv.Perm X) (u : X → Mat k) (h : ∀ x, Rows (u x) b) :
    Rows (slice J P u) (Fintype.card X * (b * Fintype.card J)) := by
  choose S le z using h
  let F (x : X) := (S x ×ˢ (univ : Finset J)).image fun p => (p.1,P x,p.2)
  refine ⟨univ.biUnion F,card_biUnion_le.trans ?_,?_⟩
  · have v (x : X) (_ : x ∈ univ) : (F x).card ≤ b * Fintype.card J :=
      card_image_le.trans (by rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ (le x))
    simpa using sum_le_sum v
  rintro ⟨i,x,v⟩ out ⟨j,y,w⟩
  by_cases e : x=P y
  · have no : i ∉ S y := fun p =>
      out (mem_biUnion.mpr ⟨y,mem_univ _,mem_image.mpr ⟨(i,v),mem_product.mpr ⟨p,mem_univ _⟩,
        by simp [e]⟩⟩)
    simp [slice,z y i no]
  · simp [slice,e]

def physical (J : Type) [DecidableEq J] (k : ℕ) (P : Equiv.Perm X) (t : X → ℤ) :=
  slice J P (fun x => perm (cyclic k (t x)))

def adjusted (J : Type) [DecidableEq J] (k L : ℕ) [NeZero k] (P : Equiv.Perm X) (t : X → ℤ) :=
  slice J P (fun x => step k L (t x))
end Lift
end
end Sharp

/-! # One step of cycle erasure -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {J X : Type} {k L n : ℕ}

namespace Lift
open Sharp.Cycle
variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [NeZero k]

omit [Fintype X] [Fintype J] in
theorem adjusted_spec (eq : k=L*L) (pos : 0 < L)
    (P : Fin n → Equiv.Perm X) (t : Fin n → X → ℤ) :
    (frame k L).Spec (∑ j, adjusted J k L (P j) (t j))
      ((∑ j, perm (P j)) ⊗ₖ (1 : Matrix J J ℚ)) := by
  have h : ((∑ j, perm (P j)) ⊗ₖ (1 : Matrix J J ℚ)) =
      ∑ j, perm (P j) ⊗ₖ (1 : Matrix J J ℚ) := by
    ext x y
    simp [Matrix.sum_apply,sum_mul]
  rw [h]
  exact Flag.Spec.sum _ _ _ (fun j => remove _ _ (fun x => (step_spec eq pos (t j x)).1))
end Lift
end
end Sharp

/-! # Triangular increments and their composition -/
namespace Sharp
open Finset
noncomputable section
namespace Lift
variable {k p n d : ℕ} {G : Type} [Group G] [DecidableEq G]

abbrev Window (k : ℕ) (I : Type) := I → ZMod k
variable {I : Type} [Preorder I] {f g : Window k I → Window k I} {m : ℕ}

def Tri (f : Window k I → Window k I) (b : ℕ) :=
  ∀ (i : I) (y : Window k I), ∃ t : ℤ, t.natAbs ≤ b ∧
    ∀ z : Window k I, (∀ j, j < i → y j = z j) → f z i = z i + t

theorem Tri.mono (h : Tri f n) (le : n ≤ m) : Tri f m := by
  intro i y
  obtain ⟨t,u,v⟩ := h i y
  exact ⟨t,u.trans le,v⟩

theorem Tri.earlier (h : Tri f n) {i : I} {y z : Window k I}
    (eq : ∀ j, j < i → y j = z j) : ∀ j, j < i → f y j = f z j := by
  intro j hj
  obtain ⟨t,_,ok⟩ := h j y
  rw [ok y (fun _ _ => rfl),ok z (fun r hr => eq r (lt_trans hr hj)),eq j hj]

theorem Tri.comp (h : Tri f n) (u : Tri g m) : Tri (fun z => f (g z)) (n+m) := by
  intro i y
  obtain ⟨s,hs,a⟩ := h i (g y)
  obtain ⟨t,ht,b⟩ := u i y
  refine ⟨t+s,(Int.natAbs_add_le ..).trans (by omega),?_⟩
  intro z hz
  change f (g z) i = _
  rw [a _ (u.earlier hz),b _ hz,Int.cast_add,add_assoc]

theorem Tri.mul {P Q : Equiv.Perm (Window k I)} (h : Tri P n) (u : Tri Q m) :
    Tri (P*Q : Equiv.Perm (Window k I)) (n+m) := h.comp u

theorem tri_one : Tri (1 : Equiv.Perm (Window k I)) n := by
  intro i y
  exact ⟨0,by simp,fun z _ => by simp⟩

theorem tri_list {X : Type} (L : List X) (P : X → Equiv.Perm (Window k I))
    (h : ∀ x, Tri (P x) 1) : Tri (L.map P).prod L.length := by
  induction L with
  | nil => exact tri_one
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (h i).mul ih

theorem tri_via (P : Fin d → Equiv.Perm (Window k I)) (h : ∀ i, Tri (P i) 1)
    (w : Cube d) : Tri (via P w : Equiv.Perm (Window k I)) d := (tri_list _ P h).mono (letters_length w)

theorem move_tri (b : ℤ) (hb : b.natAbs ≤ 1) (a : Fin p → G) (s : G) :
    Tri (move (b : ZMod k) a s) 1 := by
  induction p generalizing s with
  | zero => intro i; exact i.elim0
  | succ p ih =>
    obtain ⟨g,a,rfl⟩ := split a
    intro i y
    obtain ⟨x,y,rfl⟩ := split y
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨if s=g then b else 0,by split <;> simp [hb],?_⟩
      intro z _
      obtain ⟨u,v,rfl⟩ := split z
      by_cases e : s=g <;> simp only [move_cons,e,ite_true,ite_false,prepend,
        Fin.cons_zero,Int.cast_zero,add_zero]
    · by_cases e : s=g
      · refine ⟨0,by simp,?_⟩
        intro z _
        obtain ⟨u,v,rfl⟩ := split z
        rw [move_cons,ite_eq_left e]
        simp [prepend]
      obtain ⟨t,ht,f⟩ := ih a (twisted g x s) j y
      refine ⟨t,ht,?_⟩
      intro z hz
      obtain ⟨u,v,rfl⟩ := split z
      have ex : x=u := by simpa [prepend] using hz 0 (Fin.succ_pos j)
      have ev : ∀ r, r < j → y r = v r := fun r hr => by
        simpa [prepend] using hz r.succ (Fin.succ_lt_succ_iff.mpr hr)
      rw [move_cons,ite_eq_right e,← ex]
      simpa [prepend] using f v ev

theorem shift_tri (a : Fin p → G) (s : G) : Tri (shift k a s) 1 := by
  change Tri (move (1:ZMod k) a s) 1
  simpa only [Int.cast_one] using move_tri (k:=k) 1 (by decide) a s

theorem inverse_tri (a : Fin p → G) (s : G) : Tri ((shift k a s)⁻¹ : Equiv.Perm (Tape k p)) 1 := by
  change Tri (move (-1:ZMod k) a s) 1
  simpa only [Int.cast_neg,Int.cast_one] using move_tri (k:=k) (-1) (by decide) a s
end Lift
end
end Sharp

/-! # Splitting off the last coordinate of a triangular permutation -/
namespace Sharp
open Finset
noncomputable section
variable {I : Type} {a b k p r : ℕ}

namespace Lift
variable [LinearOrder I]

abbrev Rest (i : I) := {j : I // j ≠ i}

def join (i : I) : ZMod k × Window k (Rest i) ≃ Window k I :=
  (Equiv.piSplitAt i (fun _ => ZMod k)).symm

theorem join_here (i : I) (z : ZMod k) (y : Window k (Rest i)) :
    join i (z,y) i = z :=
  congrArg Prod.fst ((join i).symm_apply_apply (z,y))

theorem join_there (i : I) (z : ZMod k) (y : Window k (Rest i)) (j : Rest i) :
    join i (z,y) j.1 = y j :=
  congrFun (congrArg Prod.snd ((join i).symm_apply_apply (z,y))) j

theorem join_earlier {i q : I} (le : q ≤ i) (x z : ZMod k)
    {u y : Window k (Rest i)}
    (e : ∀ j : Rest i, j.1 < q → u j = y j) :
    ∀ j, j < q → join i (x,u) j = join i (z,y) j := by
  intro j h
  let r : Rest i := ⟨j,(h.trans_le le).ne⟩
  exact (join_there i x u r).trans ((e r h).trans (join_there i z y r).symm)
variable {i : I} {P : Equiv.Perm (Window k I)}

def bottom (i : I) (P : Equiv.Perm (Window k I)) (y : Window k (Rest i)) :
    Window k (Rest i) := fun j => P (join i (0,y)) j.1

theorem bottom_tri (h : Tri P b) (last : ∀ j, j ≤ i) : Tri (bottom i P) b := by
  intro j y
  obtain ⟨t,le,w⟩ := h j.1 (join i (0,y))
  refine ⟨t,le,?_⟩
  intro z eq
  have v := w (join i (0,z)) (join_earlier (last _) _ _ eq)
  rw [join_there] at v
  exact v

theorem split_form (h : Tri P b) (last : ∀ j, j ≤ i) :
    ∃ t : Window k (Rest i) → ℤ, (∀ y, (t y).natAbs ≤ b) ∧
      ∀ z y, P (join i (z,y)) = join i (z+(t y : ZMod k),bottom i P y) := by
  choose t cost valid using (fun y : Window k (Rest i) => h i (join i (0,y)))
  refine ⟨t,cost,?_⟩
  intro z y
  have p := join_earlier (i:=i) le_rfl (0:ZMod k) z (u:=y) (y:=y) (fun _ _ => rfl)
  funext j
  by_cases e : j=i
  · subst j
    rw [valid y _ p,join_here,join_here]
  · let r : Rest i := ⟨j,e⟩
    exact (h.earlier p j (lt_of_le_of_ne (last j) e)).symm.trans
      (join_there i _ (bottom i P y) r).symm

theorem peel [Fintype I] [NeZero k] (h : Tri P b) (last : ∀ j, j ≤ i) :
    ∃ (Q : Equiv.Perm (Window k (Rest i))) (t : Window k (Rest i) → ℤ),
      Tri Q b ∧ (∀ y, (t y).natAbs ≤ b) ∧
        ∀ z y, P (join i (z,y)) = join i (z+(t y : ZMod k),Q y) := by
  obtain ⟨t,cost,v⟩ := split_form h last
  have inj : Function.Injective (bottom i P) := by
    intro u y e
    have w : P (join i (-(t u : ZMod k),u)) = P (join i (-(t y : ZMod k),y)) := by
      rw [v,v,neg_add_cancel,neg_add_cancel,e]
    exact congrArg Prod.snd ((join i).injective (P.injective w))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),
    t,bottom_tri h last,cost,v⟩
end Lift
end
end Sharp

/-! # Repacking one cyclic coordinate as a family of slices -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I J X Y : Type} {b c k n p : ℕ}

namespace Lift
variable [LinearOrder I] [DecidableEq X] [DecidableEq J]

def skew (σ : Equiv.Perm X) (P : X → Equiv.Perm Y) : Equiv.Perm (Y × X) where
  toFun z := (P z.2 z.1,σ z.2)
  invFun z := ((P (σ.symm z.2)).symm z.1,σ.symm z.2)
  left_inv := by rintro ⟨y,x⟩; simp
  right_inv := by rintro ⟨y,x⟩; simp

def transport (σ : Fin n → Equiv.Perm X) [DecidableEq Y] (P : Fin n → X → Equiv.Perm Y) :=
  ∑ j, perm (skew (σ j) (P j))

def combine (i : I) (x : ZMod k × (Window k (Rest i) × X) × J) :
    (Window k I × X) × J :=
  ((join i (x.1,x.2.1.1),x.2.1.2),x.2.2)
omit [DecidableEq X] [DecidableEq J] in
theorem combine_inj (i : I) :
    Function.Injective (combine (X:=X) (J:=J) (k:=k) i) := by
  rintro ⟨s,⟨y,x⟩,b⟩ ⟨t,⟨z,w⟩,c⟩ e
  simp only [combine,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at *
  exact ⟨e.1.1.1,⟨e.1.1.2,e.1.2⟩,e.2⟩
variable [Fintype I]

theorem regroup (i : I) (σ : Equiv.Perm X) (P : X → Equiv.Perm (Window k I))
    (Q : X → Equiv.Perm (Window k (Rest i))) (t : X → Window k (Rest i) → ℤ)
    (h : ∀ x z y, P x (join i (z,y)) = join i (z+(t x y : ZMod k),Q x y)) :
    ((perm (skew σ P)) ⊗ₖ (1 : Matrix J J ℚ)).submatrix (combine i) (combine i) =
      physical J k (skew σ Q) (fun p => t p.2 p.1) := by
  ext ⟨s,⟨y,x⟩,b⟩ ⟨v,⟨z,w⟩,c⟩
  simp only [Matrix.submatrix_apply,combine,Matrix.kroneckerMap_apply,perm_apply,skew,
    Equiv.coe_fn_mk,h,Prod.mk.injEq,Equiv.apply_eq_iff_eq,Matrix.one_apply,physical,
    slice,Matrix.of_apply,Sharp.Cycle.cyclic,Equiv.coe_addRight]
  split_ifs <;> simp_all

theorem regroup_sum (i : I) (σ : Fin n → Equiv.Perm X)
    (P : Fin n → X → Equiv.Perm (Window k I))
    (Q : Fin n → X → Equiv.Perm (Window k (Rest i)))
    (t : Fin n → X → Window k (Rest i) → ℤ)
    (h : ∀ j x z y, P j x (join i (z,y)) = join i (z+(t j x y : ZMod k),Q j x y)) :
    ((transport σ P) ⊗ₖ (1 : Matrix J J ℚ)).submatrix (combine i) (combine i) =
      ∑ j, physical J k (skew (σ j) (Q j)) (fun p => t j p.2 p.1) := by
  simp_rw [← regroup i _ _ _ _ (h _)]
  ext x y
  simp [transport,Matrix.sum_apply,sum_mul]
end Lift
end
end Sharp

/-! # Several independent cyclic registers as one ordered family -/
namespace Sharp
open Finset
noncomputable section

variable {b c k n p : ℕ}

namespace Lift
variable {D : Type}

abbrev Axis (D : Type) (p : ℕ) := D ×ₗ Fin p
abbrev Bank (k : ℕ) (D : Type) (p : ℕ) := Window k (Axis D p)

def project (i : D) (y : Bank k D p) : Tape k p := fun j => y (toLex (i,j))

def expand : Bank k D p ≃ (D → Tape k p) where
  toFun y i := project i y
  invFun y u := y (ofLex u).1 (ofLex u).2
  left_inv _ := rfl
  right_inv _ := rfl

def parallel (P : D → Equiv.Perm (Tape k p)) : Equiv.Perm (Bank k D p) :=
  expand.trans ((Equiv.piCongrRight P).trans expand.symm)

@[simp] theorem project_parallel (P : D → Equiv.Perm (Tape k p)) (i : D)
    (y : Bank k D p) : project i (parallel P y) = P i (project i y) := rfl

@[simp] theorem project_inverse (P : D → Equiv.Perm (Tape k p)) (i : D)
    (y : Bank k D p) :
    project i ((parallel P)⁻¹ y) = (P i)⁻¹ (project i y) := rfl

theorem project_ext {x y : Bank k D p} (eq : ∀ i, project i x = project i y) : x=y :=
  expand.injective (funext eq)

theorem comm_parallel {P Q : D → Equiv.Perm (Tape k p)}
    (h : ∀ i, Commute (P i) (Q i)) : Commute (parallel P) (parallel Q) := by
  apply Equiv.ext
  intro y
  apply project_ext
  intro i
  exact DFunLike.congr_fun (h i).eq (project i y)

theorem tri_parallel [LinearOrder D] {P : D → Equiv.Perm (Tape k p)}
    (h : ∀ i, Tri (P i) b) : Tri (parallel P) b := by
  intro j y
  let i := (ofLex j).1
  let v := (ofLex j).2
  obtain ⟨t,c,u⟩ := h i v (project i y)
  refine ⟨t,c,?_⟩
  intro z hz
  exact u (project i z) fun q hq => hz (toLex (i,q))
    (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,hq⟩))

theorem tri_parallel_inverse [LinearOrder D] {P : D → Equiv.Perm (Tape k p)}
    (h : ∀ i, Tri ((P i)⁻¹ : Equiv.Perm (Tape k p)) b) :
    Tri ((parallel P)⁻¹ : Equiv.Perm (Bank k D p)) b :=
  tri_parallel (P:=fun i => (P i)⁻¹) h
variable [Fintype D] [LinearOrder D]

omit [LinearOrder D] in
theorem axes_count (D : Type) [Fintype D] (p : ℕ) :
    Fintype.card (Axis D p) = Fintype.card D*p := by
  rw [Fintype.card_lex,Fintype.card_prod,Fintype.card_fin]

def focus (i : D) : Bank k D p ≃ Tape k p × (Rest i → Tape k p) :=
  expand.trans (Equiv.piSplitAt i (fun _ => Tape k p))
variable [NeZero k]

theorem project_count (i : D) (E : Finset (Tape k p)) :
    (univ.filter (fun y : Bank k D p => project i y ∈ E)).card =
      E.card * Fintype.card (Rest i → Tape k p) := by
  rw [card_filter,← Equiv.sum_comp (focus i).symm,Fintype.sum_prod_type]
  have e (x : Tape k p) (y : Rest i → Tape k p) :
      project i ((focus i).symm (x,y)) = x :=
    congrArg Prod.fst ((focus i).apply_symm_apply (x,y))
  simp [e]

theorem project_bound (i : D) {E : Finset (Tape k p)} (h : n * E.card ≤ Fintype.card (Tape k p)) :
    n * (univ.filter (fun y : Bank k D p => project i y ∈ E)).card ≤ Fintype.card (Bank k D p) := by
  rw [project_count,← mul_assoc,Fintype.card_congr (focus i),Fintype.card_prod]
  exact Nat.mul_le_mul_right _ h
end Lift
end
end Sharp
