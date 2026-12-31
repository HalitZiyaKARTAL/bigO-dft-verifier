import Submission.Sharp.WidePlan
import Submission.Sharp.CRational

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Words of involutions as tensor products on selected axes -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y I : Type} {n k : ℕ}
variable {D : I → Type} [Fintype I] [DecidableEq I] [∀ i, DecidableEq (D i)]

def axes (B : ∀ i, Square (D i)) : Square (∀ i, D i) :=
  Matrix.of fun x y => ∏ i, B i (x i) (y i)
omit [DecidableEq I] [∀ i, DecidableEq (D i)] in
@[simp] theorem axes_apply (B : ∀ i, Square (D i)) (x y) :
    axes B x y = ∏ i, B i (x i) (y i) := rfl
omit [DecidableEq I] in
theorem axes_one : axes (fun i => (1 : Square (D i))) = 1 := by
  ext x y
  simp [Matrix.one_apply,prod_boole,funext_iff]
omit [∀ i, DecidableEq (D i)] in
theorem axes_mul [∀ i, Fintype (D i)] (A B : ∀ i, Square (D i)) :
    axes A * axes B = axes (fun i => A i * B i) := by
  ext x y
  simp only [axes_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ:=D)]
  simp [prod_mul_distrib]

def masked (B : ∀ i, Square (D i)) (s : Finset I) :=
  axes fun i => if i ∈ s then B i else 1

theorem masked_empty (B : ∀ i, Square (D i)) : masked B ∅ = 1 := by
  unfold masked
  simp [axes_one]

theorem masked_univ (B : ∀ i, Square (D i)) : masked B univ = axes B := by
  unfold masked
  simp

def toggle (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s
omit [Fintype I] in
theorem toggle_size (i : I) (s : Finset I) : (toggle i s).card ≤ s.card + 1 := by
  unfold toggle
  split
  · exact (card_erase_le ..).trans (Nat.le_succ _)
  · exact card_insert_le _ _
variable [∀ i, Fintype (D i)] {B : ∀ i, Square (D i)}

def put (B : ∀ i, Square (D i)) (i : I) := masked B {i}

theorem put_toggle (h : ∀ i, B i * B i = 1) (i : I) (s : Finset I) :
    put B i * masked B s = masked B (toggle i s) := by
  rw [put,masked,masked,masked,axes_mul]
  congr 1
  funext j
  by_cases ji : j=i
  · subst j
    by_cases hi : i ∈ s <;> simp [toggle,hi,h]
  · by_cases hi : i ∈ s <;> simp [toggle,ji,hi]

theorem put_sq (h : ∀ i, B i * B i = 1) (i : I) :
    put B i * put B i = 1 := by
  change put B i * masked B {i} = _
  rw [put_toggle h]
  simp [toggle,masked_empty]

theorem put_comm (B : ∀ i, Square (D i)) (i j : I) :
    put B i * put B j = put B j * put B i := by
  unfold put masked
  rw [axes_mul,axes_mul]
  congr 1
  funext a
  by_cases h : a=i <;> by_cases e : a=j <;> simp [h,e]

theorem word_masked (h : ∀ i, B i * B i = 1) (w : List I) :
    ∃ s : Finset I, s.card ≤ w.length ∧ word (put B) w = masked B s := by
  induction w with
  | nil => exact ⟨∅,by simp,(masked_empty B).symm⟩
  | cons i w ih =>
    obtain ⟨s,u,v⟩ := ih
    refine ⟨toggle i s,(toggle_size _ _).trans (Nat.succ_le_succ u),?_⟩
    change put B i * word (put B) w = _
    rw [v,put_toggle h]

theorem word_unique (h : ∀ i, B i * B i = 1) (w : List I) (u : w.Nodup) :
    word (put B) w = masked B w.toFinset := by
  induction w with
  | nil => exact (masked_empty B).symm
  | cons i w ih =>
    obtain ⟨e,n⟩ := List.nodup_cons.mp u
    change put B i * word (put B) w = _
    rw [ih n,put_toggle h]
    simp [toggle,e]

theorem word_all {k : ℕ} {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] {A : ∀ i, Square (Y i)} (h : ∀ i, A i * A i = 1) :
    word (put A) (List.finRange k) = batchTensor A := by
  rw [word_unique h _ (List.nodup_finRange _),
    show (List.finRange k).toFinset = univ by ext; simp,masked_univ]
  rfl
end
end Sharp.Abel.Wide

/-! # Iterating the cut construction over selected axes -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I : Type} {n p b d : ℕ}

def commute (X Y Z : Type) : X × Y × Z ≃ Y × X × Z where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
variable {D : I → Type} [Fintype I] [DecidableEq I]
  [∀ i, DecidableEq (D i)] {s : Finset I} {i : I}

def isolate (X : Type) (D : I → Type) (i : I) :
    X × (∀ j, D j) ≃ D i × X × (∀ j : {j // j ≠ i}, D j.val) :=
  (Equiv.prodCongr (Equiv.refl X) (Equiv.piSplitAt i D)).trans (commute _ _ _)
omit [Fintype I] in
theorem subtype_card (h : i ∈ s) :
    (s.subtype (· ≠ i)).card + 1 = s.card := by
  have eq : s.filter (· ≠ i) = s.erase i := by ext; simp [and_comm]
  rw [Finset.card_subtype,eq,card_erase_add_one h]

theorem rest_product (i : I) (f : I → ℂ) :
    ∏ j, f j = f i * ∏ j : {j // j ≠ i}, f j.val := by
  rw [Fintype.prod_eq_mul_prod_compl i,
    Finset.prod_subtype ({i}ᶜ) (p:=fun j => j ≠ i) (by simp)]

theorem isolated (P : Square X) (A : ∀ i, Square (D i)) (h : i ∈ s) :
    P ⊗ₖ masked A s =
      (A i ⊗ₖ (P ⊗ₖ masked (D:=fun j : {j // j ≠ i} => D j.val)
        (fun j => A j.val) (s.subtype (· ≠ i)))).submatrix (isolate X D i) (isolate X D i) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.submatrix_apply,masked,axes_apply]
  rw [rest_product i]
  simp [isolate,commute,h,mul_left_comm]
variable {ζ : ℂ} {M : ℕ}

theorem selected [Fintype X] [DecidableEq X]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    {P : Square X} (sp : Sparse P 1) (hp : CBound ζ P M)
    {A : ∀ i, Square (D i)} (f : ∀ i, Expansion ζ b M (A i))
    (d : ∀ i, CCircuit ζ (A i) (Fintype.card (D i)*2^b) M)
    (hs : s.card = n) :
    Chain ζ b M (P ⊗ₖ masked A s) n := by
  induction n generalizing I with
  | zero =>
    rw [card_eq_zero.mp hs,masked_empty]
    exact Chain.last (sp.kron Sparse.one) (hp.kron (CBound.one (t:=0)))
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    rw [isolated P A hi]
    refine Chain.step _ (f i) (d i) ?_
    exact ih (D:=fun j : {j // j ≠ i} => D j.val) (A:=fun j => A j.val)
      (fun j => f j.val) (fun j => d j.val) (by have := subtype_card hi; omega)
end
end Sharp.Abel.Wide

/-! # A common work register and fixed auxiliary labels for all words -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I : Type} {b : ℕ}

abbrev Reserve (I : Type) (b : ℕ) := I → Extra b

def repartition (X : Type) (D : I → Type) (b : ℕ) :
    Reserve I b × (X × (∀ i, D i)) ≃ X × (∀ i, Extra b × D i) where
  toFun a := (a.2.1,fun i => (a.1 i,a.2.2 i))
  invFun a := (fun i => (a.2 i).1,a.1,fun i => (a.2 i).2)
  left_inv _ := rfl
  right_inv _ := rfl
variable {D : I → Type} [Fintype I] [DecidableEq I] [∀ i, DecidableEq (D i)]

def augment (b : ℕ) (A : ∀ i, Square (D i)) (i : I) :=
  (1 : Square (Extra b)) ⊗ₖ A i

theorem masked_augmented (b : ℕ) (s : Finset I) (A : ∀ i, Square (D i))
    (x y : ∀ i, Extra b × D i) :
    masked (augment b A) s x y =
      (1 : Square (Reserve I b)) (fun i => (x i).1) (fun i => (y i).1) *
        masked A s (fun i => (x i).2) (fun i => (y i).2) := by
  have u (i : I) :
      (if i ∈ s then augment b A i else 1) =
      ((1 : Square (Extra b)) ⊗ₖ (if i ∈ s then A i else 1)) := by
    split
    · rfl
    · exact Matrix.one_kronecker_one.symm
  simp [masked,u,Matrix.one_apply,prod_ite_zero,funext_iff]

theorem repartition_masked (P : Square X) (b : ℕ) (s : Finset I) (A : ∀ i, Square (D i)) :
    (P ⊗ₖ masked (augment b A) s).submatrix (repartition X D b) (repartition X D b) =
      (1 : Square (Reserve I b)) ⊗ₖ (P ⊗ₖ masked A s) := by
  ext x y
  rw [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,masked_augmented,mul_left_comm]
  rfl
variable [Fintype X] [DecidableEq X] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {ζ : ℂ} {M t : ℕ}

theorem word_plan {P : Square X} {B : ∀ i, Square (D i)}
    (sp : Sparse P 1) (hp : CBound ζ P M)
    (cap : ∀ i, Fintype.card (D i) ≤ 2^b) (bounds : ∀ i, CBound ζ (B i) M)
    (sq : ∀ i, B i * B i = 1) (s : Supply b M)
    (w : Enough M b (Fintype.card (Reserve I b × (X × (∀ i, D i)))))
    (j : List I) :
    ∃ l ≤ j.length, Plan ζ b M ((1 : Square (Reserve I b)) ⊗ₖ (P ⊗ₖ word (put B) j))
      l t (allowance b l t) := by

  obtain ⟨a,sz,eq⟩ := word_masked sq j
  let f := fun i => Classical.choice (one_cut s.room (cap i) (bounds i))
  have r := selected (D:=fun i => Extra b × D i) (A:=augment b B) (s:=a) sp hp f
    (fun i => Chain.axis (bounds i) (cap i) (Extra b)) rfl
  have v : Enough M b (Fintype.card (X × (∀ i, Extra b × D i))) :=
    by rw [Fintype.card_congr (repartition X D b).symm]; exact w
  refine ⟨a.card,sz,?_⟩
  rw [eq,← repartition_masked]
  exact Plan.pull _ (r.plan s v t)
end
end Sharp.Abel.Wide

/-! # Collecting the contributions of all active words -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I : Type} {n b k : ℕ}
variable {ζ : ℂ} {M l t : ℕ}

theorem Plan.grow [Fintype X] {T : Square X}
    (a : Plan ζ b M T l t (allowance b l t)) (base : 3 ≤ M) (le : l ≤ k) :
    Plan ζ b M T k t (allowance b k t) := by
  obtain ⟨z,val,sz,r⟩ := a
  refine ⟨z,val,sz.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le))),r.grow base ?_ ?_
    (Nat.mul_le_mul_right _ le)⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  · unfold exponent; omega

def targetDegree (b k : ℕ) := 2^k * allowance b k (5*k)

theorem sum_size {u : Fin n → ℕ} {x : ℕ} (num : n ≤ 2^k)
    (h : ∀ i, u i * 2^(3*(5*k)) ≤ 2^(11*k)*x) : (∑ i, u i)*2^(3*k) ≤ x := by
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← sum_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  have z := e.trans (Nat.mul_le_mul_right _ num)
  rw [←mul_assoc (2^k),← pow_add,show 3*(5*k) = 3*k+(k+11*k) by omega,
    pow_add 2 (3*k),←mul_assoc,mul_comm _ x] at z
  exact Nat.le_of_mul_le_mul_right z (by positivity)

theorem fare_bound (le : b ≤ k) : fare b k ≤ 2^(3*k) := by
  unfold fare
  apply (Nat.mul_le_mul_right _ (@Nat.lt_two_pow_self k).le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Collected (ζ : ℂ) (b k M : ℕ) [Fintype X] (T : Square X) :=
  ∃ a : Part X (Cube b), a.val = T ⊗ₖ (1 : Square (Cube b)) ∧
    a.size * 2^(3*k) ≤ Fintype.card X ∧
    a.Rated ζ M (targetDegree b k) (exponent k+2) (fare b k)

theorem collect [Fintype X] {T : Fin n → Square X}
    (base : 3 ≤ M) (num : n ≤ 2^k) (few : n ≤ M)
    (h : ∀ i, Plan ζ b M (T i) k (5*k) (allowance b k (5*k))) :
    Collected ζ b k M (∑ i, T i) := by
  choose a val sz r using h
  refine ⟨Part.collect a,?_,?_,?_⟩
  · rw [Part.val_collect]
    ext x y
    simp only [Matrix.sum_apply,val,Matrix.kroneckerMap_apply,sum_mul]
  · rw [Part.size_collect]
    exact sum_size (u:=fun i => (a i).size) num sz
  · refine (Part.Rated.collect r base (by rw [Fintype.card_fin]; exact few)).grow
      base ?_ le_rfl le_rfl
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ num

theorem gather [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
    {P : Fin n → Square X} {B : ∀ i, Square (D i)}
    {w : Fin n → List I}
    (num : n ≤ 2^k) (few : 2^k ≤ M)
    (sp : ∀ i, Sparse (P i) 1) (hp : ∀ i, CBound ζ (P i) M)

    (len : ∀ i, (w i).length ≤ k)
    (cap : ∀ i, Fintype.card (D i) ≤ 2^b) (bounds : ∀ i, CBound ζ (B i) M)
    (sq : ∀ i, B i * B i = 1) (s : Supply b M)
    (v : Enough M b (Fintype.card (Reserve I b × (X × (∀ i, D i))))) :
    Collected ζ b k M ((1 : Square (Reserve I b)) ⊗ₖ
      (∑ i, P i ⊗ₖ word (put B) (w i))) := by
  have e : (1 : Square (Reserve I b)) ⊗ₖ (∑ i, P i ⊗ₖ word (put B) (w i)) =
      ∑ i, (1 : Square (Reserve I b)) ⊗ₖ (P i ⊗ₖ word (put B) (w i)) := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,mul_sum]
  rw [e]
  apply collect s.room.base num (num.trans few)
  intro i
  obtain ⟨l,a,r⟩ := word_plan (t:=5*k) (sp i) (hp i) cap bounds sq s v (w i)
  exact r.grow s.room.base (a.trans (len i))
end
end Sharp.Abel.Wide

/-! # Applying square sparse calls to two rectangular factors -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y : Type} {n p : ℕ}
variable {ζ : ℂ} {t a u : ℕ}

def Advice (ζ : ℂ) (X : Type) [Fintype X] (n t p a u : ℕ) :=
  ∀ A : Square X, Sparse A n → CBound ζ A t → CPrice ζ A p a u

def fill (f : Y ↪ X) (A : Matrix Y X ℂ) : Square X :=
  Matrix.of fun x j => if h : ∃ i, f i = x then A h.choose j else 0

@[simp] theorem fill_apply (f : Y ↪ X) (A : Matrix Y X ℂ) (i j) :
    fill f A (f i) j = A i j := by
  simp [fill]

theorem no_fill (f : Y ↪ X) (A : Matrix Y X ℂ) {i : X} (h : ¬∃ y, f y = i) (j) :
    fill f A i j = 0 := by simp [fill,h]

theorem sparse_fill [Fintype X] [Fintype Y] (f : Y ↪ X) {A : Matrix Y X ℂ} (s : Sparse A n) :
    Sparse (fill f A) n := by
  constructor
  · intro i
    by_cases h : ∃ y, f y = i
    · obtain ⟨y,rfl⟩ := h
      simpa only [fill_apply] using s.1 y
    · simp [no_fill f A h]
  · intro j
    let R := univ.filter fun y => A y j ≠ 0
    have sub : (univ.filter fun i => fill f A i j ≠ 0) ⊆ R.image f := by
      intro i e
      have ne := (mem_filter.mp e).2
      by_cases h : ∃ y, f y = i
      · obtain ⟨y,rfl⟩ := h
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by simpa using ne⟩,rfl⟩
      · exact (ne (no_fill f A h j)).elim
    exact (card_le_card sub).trans (card_image_le.trans (s.2 j))

theorem bound_fill (f : Y ↪ X) {A : Matrix Y X ℂ} (h : CBound ζ A t) :
    CBound ζ (fill f A) t := by
  intro i j
  by_cases e : ∃ y, f y = i
  · obtain ⟨y,rfl⟩ := e
    rw [fill_apply]
    exact h _ _
  · rw [no_fill f A e]
    exact CWeak.zero
variable [Fintype X] [Fintype Y]

theorem Advice.up (call : Advice ζ X n t p a u)
    (size : Fintype.card Y ≤ Fintype.card X) {A : Matrix X Y ℂ}
    (s : Sparse A n) (h : CBound ζ A t) :
    CBudget ζ A (Fintype.card X*p) a u := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  have c := call _ (sparse_fill f s.transpose).transpose (bound_fill f h.transpose).transpose
  apply (c.budget.submatrix id f f.injective).of_eq
  ext
  simp

theorem Advice.down (call : Advice ζ X n t p a u)
    (size : Fintype.card Y ≤ Fintype.card X) {A : Matrix Y X ℂ}
    (s : Sparse A n) (h : CBound ζ A t) :
    CBudget ζ A (Fintype.card X*p) a u := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  have c := call _ (sparse_fill f s) (bound_fill f h)
  apply (c.budget.submatrix f id Function.injective_id).of_eq
  ext
  simp
end
end Sharp.Abel.Wide

/-! # Three sparse calls and the directly computed middle -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I J : Type} {p b k : ℕ}
variable {ζ : ℂ} {M a u : ℕ} [Fintype X]

def support (b k : ℕ) := targetDegree b k * 2^b
def height (M k : ℕ) := M^(exponent k+2)

theorem execute {T : Square X} (h : Collected ζ b k M T) (le : b ≤ k)
    (call : Advice ζ (X × Cube b) (support b k) (height M k) p a u) :
    CPrice ζ (T ⊗ₖ (1 : Square (Cube b))) (3*p+2) (a*(a*1*a)) (u+(u+height M k+u)) := by
  obtain ⟨f,val,sz,r⟩ := h
  have cap : f.size ≤ Fintype.card X :=
    (Nat.le_mul_of_pos_right f.size (by positivity)).trans sz
  have vol : Fintype.card (f.route.Core × Cube b) ≤ Fintype.card (X × Cube b) :=
    by rw [Fintype.card_prod,Fintype.card_prod]; exact Nat.mul_le_mul_right _ cap
  have cost : Fintype.card (f.route.Core × Cube b) * fare b k ≤ Fintype.card (X × Cube b) := by
    rw [Fintype.card_prod,Fintype.card_prod,mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (fare_bound le)).trans sz)
  unfold support at call
  rw [← Binary.card b] at call
  have left := call.up vol r.via.first.sparse r.via.upper
  have right := call.down vol r.via.second.sparse r.via.lower
  have light := (call _ r.direct.thin.sparse r.direct.height).budget
  have middle := (r.compute.mono cost).budget_one
  rw [← val,Part.val]
  apply (light.add ((left.mul middle).mul right)).price
  exact le_of_eq (by ring)

theorem fold_work {T : Square X}
    (h : CPrice ζ (T ⊗ₖ (1 : Square (Cube b))) p a u) :
    CPrice ζ T p (a*Fintype.card (Cube b)) u := by
  apply CPrice.fold (J:=Cube b) _ Fintype.card_pos
  apply (h.reindex (Equiv.prodComm X (Cube b)) (Equiv.prodComm X (Cube b))).of_eq
  ext x y
  exact mul_comm _ _

theorem apply_collected {T : Square X} [Fintype I] [DecidableEq I]
    (h : Collected ζ b k M ((1 : Square I) ⊗ₖ T)) (le : b ≤ k)
    (pos : 0 < Fintype.card I)
    (call : Advice ζ ((I × X) × Cube b) (support b k) (height M k) p a u) :
    CPrice ζ T (3*p+2) (a*(a*1*a)*Fintype.card (Cube b)*Fintype.card I)
      (u+(u+height M k+u)) := (fold_work (execute h le call)).fold pos
end
end Sharp.Abel.Wide

/-! # Sparse degree and elementary sizes for one active set -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {n q b k d m : ℕ}
variable {C r H : ℕ}

structure Context (C m r b : ℕ) : Prop where
  const : 1 ≤ C
  bits : 1 ≤ b
  cols : b ≤ r
  fit : r*r ≤ m

def roomSize (C m : ℕ) := tower (C+70) (m+2)
def depth (C : ℕ) := C+80
def bill (C H : ℕ) := C+H+100
def finalDepth (C H : ℕ) := C+H+120
def offer (C : ℕ) := (3*strength*8200 + 2) * C

theorem large (C m : ℕ) : 1000000000000 ≤ tower (C+41) (m+2) := by
  have t : 40 ≤ tower (C+40) (m+2) := (by omega : 40 ≤ C+40).trans (tower.const _ _)
  exact (by decide : 1000000000000 ≤ 2^40).trans (Nat.pow_le_pow_right (by decide) t)

theorem nextpow {h : ℕ} (a : n ≤ tower h (m+2)) : 2^n ≤ tower (h+1) (m+2) :=
  Nat.pow_le_pow_right (by decide) a

namespace Context
variable (s : Context C m r b)

include s

theorem rpos : 1 ≤ r := s.bits.trans s.cols
theorem rle : r ≤ m := (Nat.le_mul_of_pos_left _ s.rpos).trans s.fit
theorem kmin : b ≤ C*r := s.cols.trans (Nat.le_mul_of_pos_left r s.const)

theorem sparse : support b (C*r) ≤ 2^(offer C*r*(b.sqrt+1)) := by
  have k : 1 ≤ C*r := s.bits.trans s.kmin
  have l := levels_le s.bits
  have d : 5*(C*r)+C*r+levels b+1 ≤ 8200*(C*r) := by
    have h := s.kmin
    omega

  unfold support targetDegree allowance offer
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : 1 ≤ b.sqrt+1 := by omega
  apply (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_right (C*r) e) (Nat.mul_le_mul_left _ d))
    (s.kmin.trans (Nat.le_mul_of_pos_right (C*r) e))).trans
  exact le_of_eq (by ring)

theorem rb : r ≤ tower (C+41) (m+2) := s.rle.trans
  ((by omega : m ≤ m+2).trans (tower.input _ _))

theorem bb : b ≤ tower (C+41) (m+2) := s.cols.trans s.rb
theorem lb : levels b ≤ tower (C+43) (m+2) :=
  (levels_le s.bits).trans (tower.mul ((by decide : 8192 ≤ 1000000000000).trans (large C m)) s.bb)
theorem kb : C*r ≤ tower (C+43) (m+2) :=
  tower.mul ((by omega : C ≤ C+41).trans (tower.const _ _)) s.rb
theorem controls : 2^(C*r*r) ≤ tower (C+46) (m+2) :=
  nextpow (tower.mul s.kb (s.rb.trans (tower.depth _ (by omega))))

theorem steps : 2^(C*(r.log2+1)^2) ≤ tower (C+49) (m+2) := by
  have v : r.log2 ≤ tower (C+41) (m+2) := (Nat.log2_le_self r).trans s.rb
  have a := tower.add v ((by decide : 1 ≤ 1000000000000).trans (large C m))
  have y := tower.pow a ((by decide : 2 ≤ 1000000000000).trans
    ((large C m).trans (tower.depth _ (by omega))))
  exact (nextpow (tower.mul ((by omega : C ≤ C+45).trans (tower.const _ _)) y)).trans
    (tower.depth _ (by omega))

theorem reserve : Fintype.card (Reserve (Fin (r*r)) b) ≤ tower (C+47) (m+2) := by
  have q : r*r ≤ tower (C+44) (m+2) :=
    s.fit.trans ((by omega : m ≤ m+2).trans (tower.input _ _))
  unfold Reserve
  rw [Fintype.card_fun,Fintype.card_fin,extra_card]
  exact tower.pow (nextpow s.lb) q

theorem radius_bound : 2^radius b (levels b) ≤ tower (C+47) (m+2) := by
  have one := (by decide : 1 ≤ 1000000000000).trans (large C m)
  have d := tower.add ((Nat.sqrt_le_self b).trans s.bb) one
  have a := tower.mul ((large C m).trans (tower.depth _ (by omega))) d
  have e := tower.add s.lb (one.trans (tower.depth _ (by omega)))
  exact nextpow (tower.mul a e)

theorem supply : Supply b (roomSize C m) := by
  have small : 1000000000000 ≤ tower (C+43) (m+2) :=
    (large C m).trans (tower.depth _ (by omega))
  have volume := tower.mul' (tower.mul' (nextpow s.lb) (nextpow s.bb)) (nextpow s.bb)
  refine ⟨⟨(by decide : 3 ≤ 1000000000000).trans (small.trans (tower.depth _ (by omega))),
    s.radius_bound.trans (tower.depth _ (by omega)),volume.trans (tower.depth _ (by omega))⟩,?_⟩
  rw [Fintype.card_fin]
  exact (tower.add s.lb ((by decide : 1 ≤ 1000000000000).trans small)).trans
    (tower.depth _ (by omega))
end Context
end
end Sharp.Abel.Wide

/-! # A uniform elementary bound on the active-set construction -/
namespace Sharp.Abel.Wide
open Cut
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X I : Type} {p q b d m : ℕ}
variable {C r H : ℕ}

namespace Context
variable (s : Context C m r b)

include s
omit s in
theorem weak : m ≤ roomSize C m := (by omega : m ≤ m+2).trans (tower.input _ _)
theorem calls : 2^(C*r) ≤ roomSize C m := (nextpow s.kb).trans (tower.depth _ (by omega))

theorem sizes [Fintype X] [Fintype I] (a : Fintype.card I ≤ 2^(C*r*r))
    (d : Fintype.card X ≤ 2^m) :
    Fintype.card (Reserve (Fin (r*r)) b × (I × X)) ≤ tower (C+50) (m+2) := by
  rw [Fintype.card_prod,Fintype.card_prod]
  have u : m ≤ tower (C+45) (m+2) := (by omega : m ≤ m+2).trans (tower.input _ _)
  exact tower.mul (s.reserve.trans (tower.depth _ (by omega)))
    (tower.mul (a.trans s.controls) (d.trans (nextpow u)))

theorem enough [Fintype X] [Fintype I] (a : Fintype.card I ≤ 2^(C*r*r))
    (d : Fintype.card X ≤ 2^m) :
    Enough (roomSize C m) b (Fintype.card (Reserve (Fin (r*r)) b × (I × X))) := by
  have c := (by decide : 2^10 ≤ 1000000000000).trans (large C m)
  exact (tower.mul' (tower.mul' c (s.sizes a d)) (nextpow s.bb)).trans
    (tower.depth _ (by omega))

theorem coefficients : height (roomSize C m) (C*r) ≤ tower (depth C) (m+2) := by
  have q := large C m
  have a := tower.add' ((by decide : 11 ≤ 1000000000000).trans q)
    (tower.mul' ((by decide : 6 ≤ 1000000000000).trans q) s.kb)
  have e := tower.add' a ((by decide : 2 ≤ 1000000000000).trans q)

  exact (tower.pow' (le_refl (tower (C+70) (m+2))) e).trans
    (tower.depth _ (by unfold depth; omega))

theorem advice {ζ : ℂ} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (call : SparseCall ζ (offer C) (depth C) m r b p H)
    (a : Fintype.card I ≤ 2^(C*r*r)) (d : Fintype.card X ≤ 2^m) :
    Advice ζ ((Reserve (Fin (r*r)) b × (I × X)) × Cube b) (support b (C*r))
      (height (roomSize C m) (C*r)) (p*r*(b.sqrt+1))
      (tower H (m+2)) (tower H (m+2)) := by
  intro A u w
  apply call _ A _ (u.mono s.sparse) (w.grow s.coefficients)
  rw [Fintype.card_prod,Binary.card]
  exact (tower.mul' (s.sizes a d) (nextpow s.bb)).trans
    (tower.depth _ (by unfold depth; omega))

theorem batch (H : ℕ) :
    let u := tower H (m+2)
    u*(u*1*u)*Fintype.card (Cube b)*Fintype.card (Reserve (Fin (r*r)) b) ≤
      tower (bill C H) (m+2) := by
  dsimp only
  rw [mul_one,Binary.card]
  have u := le_refl (tower H (m+2))
  exact (tower.mul' (tower.mul' (tower.mul' u (tower.mul u u)) (nextpow s.bb))
    s.reserve).trans (tower.depth _ (by unfold bill; omega))

theorem scalars (H : ℕ) :
    let u := tower H (m+2)
    u+(u+height (roomSize C m) (C*r)+u) ≤ tower (bill C H) (m+2) := by
  have u := le_refl (tower H (m+2))
  exact (tower.add' u (tower.add' (tower.add' u s.coefficients) u)).trans
    (tower.depth _ (by unfold bill depth; omega))

theorem collected_price {ζ : ℂ} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (call : SparseCall ζ (offer C) (depth C) m r b p H)
    (a : Fintype.card I ≤ 2^(C*r*r)) (d : Fintype.card X ≤ 2^m)
    {T : Square (I × X)}
    (h : Collected ζ b (C*r) (roomSize C m) ((1 : Square (Reserve (Fin (r*r)) b)) ⊗ₖ T))
    (hp : 1 ≤ p) :
    CPrice ζ T (5*p*r*(b.sqrt+1)) (tower (bill C H) (m+2)) (tower (bill C H) (m+2)) := by
  have u := apply_collected h s.kmin Fintype.card_pos (s.advice call a d)
  apply (u.mono _ (s.batch _)).grow (s.scalars _)
  have h : 1 ≤ p*r*(b.sqrt+1) :=
    Nat.mul_pos (Nat.mul_pos hp s.rpos) (Nat.succ_pos _)
  rw [show 5*p*r*(b.sqrt+1) = 5*(p*r*(b.sqrt+1)) by ring]
  omega
end Context
end
end Sharp.Abel.Wide
