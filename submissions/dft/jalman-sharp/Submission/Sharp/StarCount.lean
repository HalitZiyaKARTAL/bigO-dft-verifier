import Submission.Sharp.RatePad
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Splitting a sparse support into weighted permutations

Greedy coloring suffices. We use one more than twice the maximum
degree, since the extra factor changes the logarithmic estimate by
only an absolute constant. -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {a k t : ℕ}

def Proper (S : Finset (X × X)) (c : X × X → Fin k) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, c e = c f → e.1 = f.1 ∨ e.2 = f.2 → e = f

theorem colors (h : Sparse A t) (S : Finset (X × X))
    (supp : ∀ e ∈ S, A e.1 e.2 ≠ 0) :
    ∃ c : X × X → Fin (2*t+1), Proper S c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Proper]⟩
  | @insert e S out ih =>
    obtain ⟨c,hc⟩ := ih (fun f hf => supp f (mem_insert_of_mem hf))
    let R := (univ.filter fun y => A e.1 y ≠ 0).image fun y => c (e.1,y)
    let C := (univ.filter fun x => A x e.2 ≠ 0).image fun x => c (x,e.2)
    have size : (R ∪ C).card < Fintype.card (Fin (2*t+1)) := by
      rw [Fintype.card_fin]
      have r : R.card ≤ t := card_image_le.trans (h.1 _)
      have s : C.card ≤ t := card_image_le.trans (h.2 _)
      have u := card_union_le R C
      omega
    have miss : ∃ p, p ∉ R ∪ C := by
      by_contra! hn
      have sub : univ ⊆ R ∪ C := fun x _ => hn x
      exact Nat.not_le_of_lt size (by simpa only [card_univ] using card_le_card sub)
    obtain ⟨p,hp⟩ := miss
    have skip : ∀ f ∈ S, e.1 = f.1 ∨ e.2 = f.2 → p ≠ c f := by
      intro f hf ne eq
      have hs := supp f (mem_insert_of_mem hf)
      apply hp
      rcases ne with h|h
      · apply mem_union_left
        refine mem_image.mpr ⟨f.2,mem_filter.mpr ⟨mem_univ _,by rwa [h]⟩,?_⟩
        rw [h,eq]
      · apply mem_union_right
        refine mem_image.mpr ⟨f.1,mem_filter.mpr ⟨mem_univ _,by rwa [h]⟩,?_⟩
        rw [h,eq]
    have diff : ∀ f ∈ S, f ≠ e := fun f hf he => out (he ▸ hf)
    refine ⟨update c e p,?_⟩
    intro f hf g hg eq rel
    rcases mem_insert.mp hf with rfl|h1 <;> rcases mem_insert.mp hg with rfl|h2
    · rfl
    · exact (skip _ h2 rel (by simpa [diff _ h2] using eq)).elim
    · exact (skip _ h1 (rel.imp Eq.symm Eq.symm) (by simpa [diff _ h1] using eq.symm)).elim
    · exact hc _ h1 _ h2 (by simpa [diff _ h1,diff _ h2] using eq) rel

structure Matching (k : ℕ) (A : Matrix X X ℚ) where
  perm : Fin k → Equiv.Perm X
  weight : Fin k → X → ℚ
  eqn : ∀ y x, A y x = ∑ i, if y = perm i x then weight i x else 0
  entries : ∀ i x, weight i x = 0 ∨ weight i x = A (perm i x) x

theorem split_support (h : Sparse A t) : Nonempty (Matching (2*t+1) A) := by
  let S := univ.filter fun e : X × X => A e.1 e.2 ≠ 0
  obtain ⟨c,hc⟩ := colors h S (fun _ he => (mem_filter.mp he).2)
  have ext (p : Fin (2*t+1)) :
      ∃ π : Equiv.Perm X, ∀ e ∈ S, c e = p → π e.2 = e.1 := by
    let E := {e : X × X // e ∈ S ∧ c e = p}
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun e : E => e.val.2) (fun e : E => e.val.1)
      (fun e f eq => Subtype.ext (hc _ e.property.1 _ f.property.1
        (e.property.2.trans f.property.2.symm) (.inr eq)))
      (fun e f eq => Subtype.ext (hc _ e.property.1 _ f.property.1
        (e.property.2.trans f.property.2.symm) (.inl eq)))
    exact ⟨π,fun e he eq => hπ ⟨e,he,eq⟩⟩
  choose π hπ using ext
  let w := fun i x => if c (π i x,x) = i then A (π i x) x else 0
  refine ⟨π,w,fun y x => ?_,fun i x => ?_⟩
  · rw [sum_eq_single_of_mem (c (y,x)) (mem_univ _)]
    · by_cases nz : A y x = 0
      · by_cases eq : y = π (c (y,x)) x
        · simp [w,← eq,nz]
        · simp [nz,eq]
      · have eq := hπ (c (y,x)) (y,x) (mem_filter.mpr ⟨mem_univ _,nz⟩) rfl
        change π (c (y,x)) x = y at eq
        simp [w,eq]
    intro i _ ne
    by_cases eq : y = π i x
    · simp [w,← eq,Ne.symm ne]
    · simp [eq]
  · unfold w
    split <;> simp
end Stars
end
end Sharp

/-! # Transporting a local rule by the same bijection at every site -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type}

namespace Sites
open Function Cluster
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A : Matrix X X ℚ}

omit [Fintype X] in
theorem total_reindex (I : Type) [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (A : Matrix X X ℚ) (r : X ≃ Y) :
    total I (Matrix.reindex r r A) =
      Matrix.reindex ((Equiv.refl I).arrowCongr r) ((Equiv.refl I).arrowCongr r) (total I A) := by
  ext x y
  simp only [total_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
  apply sum_congr rfl
  intro i _
  simp [put_apply,update_eq_iff,Equiv.arrowCongr_apply]

theorem bracket_diag (A : Matrix X X ℚ) (d : X → ℚ) (x y : X) :
    bracket A (Matrix.diagonal d) x y = A x y * (d y - d x) := by
  simp [bracket, Matrix.mul_diagonal,Matrix.diagonal_mul];ring
end Sites
end
end Sharp

/-! # Viewing a single large hypercube as many sites of ordinary bits -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
namespace Stars
open Function Cluster Sites
variable {I X : Type} [Fintype X] [DecidableEq X] {k n : ℕ}

def flip (p : Fin k) (y : Cube k × X) : Cube k × X := (y.1 + bit p,y.2)
omit [Fintype X] [DecidableEq X] in
theorem flip_flip (p : Fin k) (y : Cube k × X) : flip p (flip p y) = y := by
  simp [flip,Binary.cancel_right]

def raw (k : ℕ) (X : Type) [DecidableEq X] : Matrix (Cube k × X) (Cube k × X) ℚ :=
  adj k ⊗ₖ (1 : Matrix X X ℚ)
omit [Fintype X] in
theorem raw_apply (x y : Cube k × X) :
    raw k X x y = ∑ p, if x = flip p y then 1 else 0 := by
  rcases x with ⟨u,r⟩
  rcases y with ⟨v,s⟩
  by_cases h : r = s <;> simp [raw,adj_apply,flip,h]
omit [Fintype X] in
theorem raw_symm (x y : Cube k × X) : raw k X x y = raw k X y x := by
  rw [raw_apply,raw_apply]
  apply sum_congr rfl
  intro p _
  have e : x = flip p y ↔ y = flip p x :=
    ⟨fun h => by rw [h,flip_flip],fun h => by rw [h,flip_flip]⟩
  simp only [e]

def flatten (X : Type) (e : I × Fin k ≃ Fin n) :
    (I → Cube k × X) ≃ (Cube n × (I → X)) where
  toFun y := (fun j => (y (e.symm j).1).1 (e.symm j).2, fun i => (y i).2)
  invFun z i := (fun p => z.1 (e (i,p)),z.2 i)
  left_inv := by intro y; funext i; simp
  right_inv := by intro z; simp
variable [Fintype I] [DecidableEq I]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem flatten_update (e : I × Fin k ≃ Fin n) (y : I → Cube k × X)
    (i : I) (p : Fin k) :
    flatten X e (update y i (flip p (y i))) =
      flip (e (i,p)) (flatten X e y) := by
  apply Prod.ext
  · funext l
    obtain ⟨⟨j,r⟩,rfl⟩ := e.surjective l
    by_cases h : j = i <;> simp [flatten,flip,bit,h]
  · funext j
    by_cases h : j = i <;> simp [flatten,flip,h]
omit [Fintype X] in
theorem raw_local (x y : I → Cube k × X) (i : I) :
    put i (raw k X) x y = ∑ p, if x = update y i (flip p (y i)) then 1 else 0 := by
  rw [put_apply,raw_apply]
  by_cases h : update x i (y i) = y
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro p _
    have eq : x = update y i (flip p (y i)) ↔ x i = flip p (y i) := by
      rw [eq_comm,update_eq_iff,eq_comm]
      exact and_iff_left (fun j hj => ((update_eq_iff.mp h).2 j hj).symm)
    simp only [eq]
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro eq
  apply h
  rw [eq,update_idem,update_eq_self]
omit [Fintype X] in
theorem raw_total (e : I × Fin k ≃ Fin n) (x y : I → Cube k × X) :
    total I (raw k X) x y = raw n (I → X) (flatten X e x) (flatten X e y) := by
  rw [total_apply,raw_apply,← e.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [raw_local]
  apply sum_congr rfl
  intro p _
  simp only [← flatten_update,(flatten X e).injective.eq_iff]
end Stars
end
end Sharp

/-! # Decoding the center and leaves of each star -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {k t d : ℕ}

structure Alphabet (k d : ℕ) where
  leaf : Fin k ↪ Cube d
  star : Cube d
  star_ne : star ≠ 0
  nz : ∀ i, leaf i ≠ 0
  different : ∀ i, leaf i ≠ star

abbrev Symbol (k d : ℕ) (X : Type) := Cube d × Cube k × X

namespace Alphabet
variable (L : Alphabet k d)

def checkBits (e : Cube k) : Cube d := ∑ p, if e p = 0 then 0 else L.leaf p

theorem check_flip (e : Cube k) (p : Fin k) :
    L.checkBits (e + bit p) = L.checkBits e + L.leaf p := by
  unfold checkBits
  rw [← add_sum_erase univ _ (mem_univ p),← add_sum_erase univ
    (fun i => if e i = 0 then 0 else L.leaf i) (mem_univ p),add_right_comm]
  congr 1
  · by_cases h : e p = 0
    · simp [bit,h]
    · simp [bit,Binary.dichotomy _ h,CharTwo.add_self_eq_zero,Binary.cancel]
  · apply sum_congr rfl
    intro i hi
    simp [bit,(mem_erase.mp hi).1]

def correct (s : Cube d) : Cube k := ∑ p, if L.leaf p = s then bit p else 0

@[simp] theorem correct_zero : L.correct 0 = 0 := by simp [correct,L.nz]
@[simp] theorem correct_leaf (p : Fin k) : L.correct (L.leaf p) = bit p := by
  simp [correct]

def syndrome (e : Cube k) (u : Cube d) := u + L.checkBits e

def decode (X : Type) : Cube k × Cube d × X ≃ Symbol k d X where
  toFun z := let s := L.syndrome z.1 z.2.1
             (s,z.1 + L.correct s,z.2.2)
  invFun z := let e := z.2.1 + L.correct z.1
              (e,z.1 + L.checkBits e,z.2.2)
  left_inv := by intro z; simp [syndrome,Binary.cancel_right]
  right_inv := by intro z; simp [syndrome,Binary.cancel_right]
omit [Fintype X] [DecidableEq X] in
theorem decode_flip (z : Cube k × Cube d × X) (p : Fin k) (h : (L.decode X z).1 = 0) :
    L.decode X (flip p z) = (L.leaf p,(L.decode X z).2) := by
  change z.2.1 + L.checkBits z.1 = 0 at h
  simp [decode,flip,syndrome,L.check_flip,← add_assoc,h,Binary.cancel_right]

def jump (X : Type) [DecidableEq X] : Matrix (Symbol k d X) (Symbol k d X) ℚ :=
  Matrix.reindex (L.decode X) (L.decode X) (raw k (Cube d × X))
omit [Fintype X] in
theorem jump_symm (x y : Symbol k d X) : L.jump X x y = L.jump X y x := raw_symm _ _
omit [Fintype X] in
theorem jump_center (x y : Symbol k d X) (h : y.1 = 0) :
    L.jump X x y = ∑ p, if x = (L.leaf p,y.2) then 1 else 0 := by
  obtain ⟨z,rfl⟩ := (L.decode X).surjective y
  simp only [jump,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,raw_apply]
  apply sum_congr rfl
  intro p _
  simp only [Equiv.symm_apply_eq,L.decode_flip z p h]
omit [Fintype X] in
theorem jump_zeros (x y : Symbol k d X) (hx : x.1 = 0) (hy : y.1 = 0) :
    L.jump X x y = 0 := by
  rw [L.jump_center _ _ hy]
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro e
  exact L.nz p ((congrArg Prod.fst e).symm.trans hx)

def out (X : Type) [DecidableEq X] : Matrix (Symbol k d X) (Symbol k d X) ℚ :=
  Matrix.of fun x y => if y.1 = 0 then ∑ p, if x = (L.leaf p,y.2) then 1 else 0 else 0
omit [Fintype X] in
theorem out_apply (x y : Symbol k d X) :
    L.out X x y = if y.1 = 0 then L.jump X x y else 0 := by
  by_cases h : y.1 = 0
  · simp [out,L.jump_center x y h,h]
  · simp [out,h]
end Alphabet
end Stars
end
end Sharp

/-! # The two directed stars from commutators with the center count -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {k d : ℕ}

namespace Alphabet
variable (L : Alphabet k d)

def center (x : Symbol k d X) : ℚ := if x.1 = 0 then 1 else 0

theorem split_star (X : Type) [Fintype X] [DecidableEq X] :
    let D := Matrix.diagonal (center : Symbol k d X → ℚ)
    let T := bracket (L.jump X) D
    L.out X = (1/2 : ℚ) • (bracket T D + T) ∧
      (L.out X).transpose = (1/2 : ℚ) • (bracket T D - T) := by
  dsimp only
  constructor <;> ext x y <;>
    simp only [Matrix.transpose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      smul_eq_mul,bracket_diag,out_apply,center]
  · by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · simp [hx,hy,L.jump_zeros x y hx hy]
    all_goals simp [hx,hy] <;> ring
  · rw [L.jump_symm y x]
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · simp [hx,hy,L.jump_zeros x y hx hy]
    all_goals simp [hx,hy] <;> ring
end Alphabet
end Stars
end
end Sharp

/-! # Transport by the leaf permutation and leaf weights -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X Y : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {a b k d : ℕ}

namespace Alphabet
variable (L : Alphabet k d) (M : Matching k A)

def atLeaf {Y : Type} (b : Y) (v : Fin k → Y) : Cube d → Y :=
  Function.extend L.leaf v (fun _ => b)

@[simp] theorem leaf_value {Y : Type} (b : Y) (v : Fin k → Y) (p : Fin k) :
    L.atLeaf b v (L.leaf p) = v p :=
  L.leaf.injective.extend_apply _ _ _

@[simp] theorem base_value {Y : Type} (b : Y) (v : Fin k → Y) :
    L.atLeaf b v 0 = b :=
  Function.extend_apply' _ _ _ (by simp [L.nz])

def twist : Equiv.Perm (Symbol k d X) :=
  Equiv.prodShear (Equiv.swap 0 L.star) fun s =>
    Equiv.prodCongr (Equiv.refl _) (L.atLeaf (Equiv.refl _) (fun p => (M.perm p).symm) s)
omit [Fintype X] in
@[simp] theorem twist_center (z : Cube k × X) :
    L.twist M (0,z) = (L.star,z) := by simp [twist]
omit [Fintype X] in
@[simp] theorem twist_leaf (p : Fin k) (e : Cube k) (x : X) :
    L.twist M (L.leaf p,e,x) = (L.leaf p,e,(M.perm p).symm x) := by
  simp [twist,Equiv.swap_apply_of_ne_of_ne (L.nz p) (L.different p)]
omit [Fintype X] in
theorem twist_start (x : Symbol k d X) (h : x.1 = 0) :
    L.twist M x = (L.star,x.2) := by
  rcases x with ⟨s,r⟩
  change s = 0 at h
  subst s
  exact L.twist_center M r

def back := Matrix.reindex (L.twist M) (L.twist M) (L.out X).transpose
omit [Fintype X] in
theorem back_apply (x y : Symbol k d X) :
    L.back M (L.twist M x) (L.twist M y) = L.out X y x := by
  simp [back,Matrix.reindex_apply]

theorem back_zero (x y : Symbol k d X) (hx : x.1 ≠ L.star) :
    L.back M x y = 0 := by
  obtain ⟨u,rfl⟩ := (L.twist M).surjective x
  obtain ⟨v,rfl⟩ := (L.twist M).surjective y
  have ne : u.1 ≠ 0 := fun h => hx (congrArg Prod.fst (L.twist_start M u h))
  simp [L.back_apply,out_apply,ne]
omit [Fintype X] in
theorem out_at_leaf (x : Symbol k d X) (p : Fin k) (v : Cube k × X) :
    L.out X (L.leaf p,v) x = if x = (0,v) then 1 else 0 := by
  rcases x with ⟨s,u⟩
  by_cases h : s = 0
  · subst s
    by_cases e : u = v
    · subst v; simp [out,-sum_boole]
    · simp [out,e,Ne.symm e]
  · simp [out,h]
omit [Fintype X] in
theorem back_leaf (x : Symbol k d X) (p : Fin k) (e : Cube k) (y : X) :
    L.back M x (L.leaf p,e,y) =
      if x = (L.star,e,M.perm p y) then 1 else 0 := by
  obtain ⟨u,rfl⟩ := (L.twist M).surjective x
  have h := L.back_apply M u (L.leaf p,e,M.perm p y)
  rw [L.out_at_leaf,L.twist_leaf,Equiv.symm_apply_apply] at h
  rw [h]
  simp only [← L.twist_center M (e,M.perm p y),(L.twist M).injective.eq_iff]

def toll (x : Symbol k d X) : ℚ := L.atLeaf 0 (fun p => M.weight p x.2.2) x.1
omit [Fintype X] in
theorem toll_center (x : Symbol k d X) (h : x.1 = 0) : L.toll M x = 0 := by
  simp [toll,h]
omit [Fintype X] in
@[simp] theorem toll_leaf (v : Cube k × X) (p : Fin k) :
    L.toll M (L.leaf p,v) = M.weight p v.2 := by simp [toll]
end Alphabet
end Stars
end
end Sharp

/-! # A double commutator isolates one weighted move at a single site -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {k d : ℕ}

namespace Alphabet
variable (L : Alphabet k d) (M : Matching k A)

theorem toll_first :
    bracket (Matrix.diagonal (L.toll M)) (L.out X) = Matrix.diagonal (L.toll M) * L.out X := by
  have z : L.out X * Matrix.diagonal (L.toll M) = 0 := by
    ext x y
    by_cases h : y.1 = 0
    · simp [Matrix.mul_diagonal,L.toll_center M y h]
    · simp [Matrix.mul_diagonal,L.out_apply,h]
  rw [bracket,z,sub_zero]

theorem back_first :
    L.out X * L.back M = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro z _
  by_cases h : z.1 = 0
  · have nz : z.1 ≠ L.star := by rw [h]; exact L.star_ne.symm
    simp [L.back_zero M z y nz]
  · simp [L.out_apply,h]

def arrow (A : Matrix X X ℚ) : Matrix (Symbol k d X) (Symbol k d X) ℚ :=
  Matrix.of fun x y =>
    if y.1 = 0 ∧ x.1 = L.star ∧ x.2.1 = y.2.1 then A x.2.2 y.2.2 else 0

theorem through (x y : Symbol k d X) (hy : y.1 = 0) :
    ((L.back M * Matrix.diagonal (L.toll M)) * L.out X) x y =
      ∑ p, (if x = (L.star,y.2.1,M.perm p y.2.2) then (1:ℚ) else 0) * M.weight p y.2.2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,out,Matrix.of_apply,hy,ite_true,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem (L.leaf p,y.2) (mem_univ _)]
  · rcases y with ⟨s,e,v⟩
    simp [L.back_leaf]
  intro z _ nz
  simp [nz]

theorem double :
    bracket (L.back M) (bracket (Matrix.diagonal (L.toll M)) (L.out X)) = L.arrow A := by
  rw [L.toll_first,bracket,Matrix.mul_assoc (Matrix.diagonal _),L.back_first,
    Matrix.mul_zero,sub_zero,← Matrix.mul_assoc]
  ext x y
  by_cases h : y.1 = 0
  · rw [L.through M x y h]
    rcases x with ⟨s,e,v⟩
    simp only [arrow,Matrix.of_apply,h,true_and,Prod.mk.injEq]
    by_cases hs : s = L.star
    · by_cases he : e = y.2.1
      · rw [M.eqn v y.2.2]
        simp [hs,he,ite_mul]
      · simp [hs,he]
    · simp [hs]
  · simp [arrow,h,Matrix.mul_apply,L.out_apply]
end Alphabet
end Stars
end
end Sharp

/-! # Packing disjoint matrix copies in the active part of the array -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} {a k t d : ℕ}

namespace Alphabet
variable (L : Alphabet k d)

abbrev Neutral := {s : Cube d // ¬ (s = 0 ∨ s = L.star)}

abbrev Label (X : Type) := Σ i : Fin k, Cube k × ({j : Fin k // j ≠ i} → L.Neutral × Cube k × X)

def port (z : Cube d) (v : L.Label X × X) (j : Fin k) : Symbol k d X :=
  if h : j = v.1.1 then (z,v.1.2.1,v.2) else
    let a := v.1.2.2 ⟨j,h⟩
    (a.1.val,a.2)
omit [Fintype X] [DecidableEq X] in
@[simp] theorem at_port (z : Cube d) (v : L.Label X) (x : X) :
    L.port z (v,x) v.1 = (z,v.2.1,x) := by simp [port]
omit [Fintype X] [DecidableEq X] in
theorem far_port {z : Cube d} (v : L.Label X) (x : X)
    {j : Fin k} (h : j ≠ v.1) :
    ¬ ((L.port z (v,x) j).1 = 0 ∨ (L.port z (v,x) j).1 = L.star) := by
  simpa [port,h] using (v.2.2 ⟨j,h⟩).1.property
omit [Fintype X] [DecidableEq X] in
theorem port_update (z t : Cube d) (v : L.Label X) (x y : X) :
    update (L.port z (v,x)) v.1 (t,v.2.1,y) = L.port t (v,y) := by
  funext j
  by_cases eq : j = v.1 <;> simp [port,eq]
omit [Fintype X] [DecidableEq X] in
theorem port_injective {z : Cube d} (h : z = 0 ∨ z = L.star) :
    Function.Injective (L.port (X := X) z) := by
  rintro ⟨⟨i,e,r⟩,x⟩ ⟨⟨j,g,s⟩,y⟩ eq
  have ij : i = j := by
    by_contra ne
    have ee := congrArg Prod.fst (congrFun eq i)
    have a : z = (L.port z (⟨j,g,s⟩,y) i).1 := by simpa [port,ne] using ee
    exact L.far_port (z:=z) ⟨j,g,s⟩ y ne (by rw [← a]; exact h)
  subst j
  have e1 := congrFun eq i
  simp [port] at e1
  obtain ⟨rfl,rfl⟩ := e1
  have rs : r = s := by
    funext a
    have v := congrFun eq a.val
    simp [port,a.property] at v
    exact Prod.ext (Subtype.ext v.1) v.2
  rw [rs]
omit [Fintype X] in
theorem port_cross (u v : L.Label X) (x y : X) (ne : u ≠ v) :
    put v.1 (L.arrow A) (L.port L.star (u,x)) (L.port 0 (v,y)) = 0 := by
  rw [put_apply]
  by_cases h : update (L.port L.star (u,x)) v.1 (L.port 0 (v,y) v.1) = L.port 0 (v,y)
  · rw [ite_eq_left h,arrow,Matrix.of_apply,L.at_port]
    apply ite_eq_right
    intro good
    let r := L.port L.star (u,x)
    have e : r = L.port L.star (v,(r v.1).2.2) := by
      rw [← L.port_update 0 L.star v y]
      symm
      apply update_eq_iff.mpr
      exact ⟨Prod.ext good.2.1.symm (Prod.ext good.2.2.symm rfl),
        fun j hj => ((update_eq_iff.mp h).2 j hj).symm⟩
    exact ne (congrArg Prod.fst (L.port_injective (.inr rfl) e))
  · rw [ite_eq_right h]
open scoped Classical

theorem port_extract (A : Matrix X X ℚ) :
    (total (Fin k) (L.arrow A)).submatrix (L.port L.star) (L.port 0) =
      (1 : Matrix (L.Label X) (L.Label X) ℚ) ⊗ₖ A := by
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [Matrix.submatrix_apply,total_apply,sum_eq_single_of_mem v.1 (mem_univ _)]
  · by_cases e : u = v
    · subst u
      simp [put_apply,L.port_update,arrow]
    · rw [L.port_cross u v x y e]
      simp [e]
  intro j _ ne
  have nz : (L.port 0 (v,y) j).1 ≠ 0 := fun h => L.far_port v y ne (.inl h)
  simp [put_apply,arrow,nz]
end Alphabet
end Stars
end
end Sharp

/-! # Relative volume of the packed matrix copies -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {b k d n : ℕ}

open scoped Classical

theorem nonzero_count (s : Cube d) (hs : s ≠ 0) :
    Fintype.card {x : Cube d // ¬ (x = 0 ∨ x = s)} = 2^d-2 := by
  rw [Fintype.card_subtype_compl,Binary.card,Fintype.card_subtype]
  have eq : (univ.filter fun x : Cube d => x = 0 ∨ x = s) = {0,s} := by ext; simp
  rw [eq,card_pair hs.symm]

theorem alphabet (k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℕ, 4*k ≤ 2^d ∧ 2^d ≤ 8*k ∧ Nonempty (Alphabet k d) := by
  let d := Nat.clog 2 (4*k)
  have lo : 4*k ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hi : 2^d ≤ 8*k := by
    have z : d ≠ 0 := by intro e; rw [e,pow_zero] at lo; omega
    have b : 2^d.pred < 4*k := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have e : d.pred+1 = d := Nat.succ_pred_eq_of_pos (by omega)
    calc
      _ = 2^d.pred*2 := by rw [← pow_succ,e]
      _ ≤ _ := by omega
  have : Nontrivial (Cube d) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Binary.card];omega)
  obtain ⟨s,hs⟩ := exists_ne (0 : Cube d)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card {x : Cube d // ¬ (x = 0 ∨ x = s)} from
      by rw [Fintype.card_fin,nonzero_count _ hs]; omega)
  exact ⟨d,lo,hi,⟨⟨e.trans (Function.Embedding.subtype _),s,hs,
    fun i h => (e i).property (.inl h),fun i h => (e i).property (.inr h)⟩⟩⟩

theorem loss_basic (n q : ℕ) (h : 2 ≤ q) :
    q^n * q ≤ (q-2)^n * q + 2*n*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : (q-2)^n ≤ q^n := Nat.pow_le_pow_left (Nat.sub_le ..) _
    have e : q = (q-2)+2 := by omega
    rw [pow_succ,pow_succ]
    calc
      _ ≤ ((q-2)^n * q + 2*n*q^n)*q := Nat.mul_le_mul_right _ ih
      _ = (q-2)^n * (q-2) * q + 2*n*(q^n*q) + 2*((q-2)^n*q) := by
        conv_lhs => arg 1; arg 1; arg 2; rw [e]
        ring
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right q u]

theorem loss_half (n q : ℕ) (h : 2 ≤ q) (hk : 4*n ≤ q) :
    q^n ≤ 2*(q-2)^n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  have u := Nat.mul_le_mul_right (q^n) hk
  have v := loss_basic n q h
  nlinarith

namespace Alphabet
variable (L : Alphabet k d)

theorem card_label (X : Type) [Fintype X] :
    Fintype.card (L.Label X) =
      k * (2^k * ((2^d-2)*(2^k*Fintype.card X))^(k-1)) := by
  have r (i : Fin k) : Fintype.card {j : Fin k // j ≠ i} = k-1 := by
    change Fintype.card {j : Fin k // ¬ j = i} = k-1
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
    simp
  have z : Fintype.card L.Neutral = 2^d-2 := nonzero_count _ L.star_ne
  simp only [Label,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,r,z,
    ZMod.card,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem volume (X : Type) [Fintype X] :
    Fintype.card (Fin k → Symbol k d X) = (2^d * (2^k * Fintype.card X))^k := by
  rw [Fintype.card_fun,Fintype.card_fin]
  simp only [Symbol,Fintype.card_prod,Binary.card]

theorem ratio (X : Type) [Fintype X] (hk : 1 ≤ k)
    (lo : 4*k ≤ 2^d) (hi : 2^d ≤ 8*k) :
    Fintype.card (Fin k → Symbol k d X) ≤ 16 * Fintype.card (L.Label X) * Fintype.card X := by
  rw [volume,L.card_label,mul_pow,mul_pow (2^d - 2)]
  have lo' := loss_half (k-1) (2^d) (by omega) (by omega)
  have u := Nat.mul_le_mul lo' hi
  rw [← pow_succ,Nat.sub_add_cancel hk] at u
  apply (Nat.mul_le_mul_right _ u).trans
  have eq : (2^k * Fintype.card X)^k =
      (2^k * Fintype.card X)^(k-1) * (2^k * Fintype.card X) := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [eq]
  exact le_of_eq (by ring)
end Alphabet
end Stars
end
end Sharp
