import Submission.Sharp.CSharing

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Flat leaf numbers and their parents -/
namespace Sharp.Abel.Shared.Branch
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {n : ℕ}

abbrev SetOf := Finset ℕ
variable {i j : ℕ} {A B : SetOf}

theorem digit_pos : 0 < digit := by unfold digit; positivity

def node (i j : ℕ) := i * digit + j
def parent (i : ℕ) := i / digit
def slot (i : ℕ) := i % digit

theorem node_parent (i : ℕ) : node (parent i) (slot i) = i := by
  rw [node,parent,slot,mul_comm,Nat.div_add_mod]

theorem parent_node (i : ℕ) (h : j < digit) : parent (node i j) = i := by
  rw [parent,node,add_comm,Nat.add_mul_div_right _ _ digit_pos,Nat.div_eq_of_lt h,zero_add]

theorem slot_node (i : ℕ) (h : j < digit) : slot (node i j) = j := by
  rw [slot,node,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem monotone : Monotone parent := fun _ _ e => Nat.div_le_div_right e

def descendants (i : ℕ) : SetOf := (range digit).image (node i)
def children (A : SetOf) := A.biUnion descendants
def above (A : SetOf) := A.image parent

@[simp] theorem mem_descendants : j ∈ descendants i ↔ parent j = i := by
  constructor
  · intro e
    obtain ⟨x,a,rfl⟩ := mem_image.mp e
    exact parent_node _ (mem_range.mp a)
  · rintro rfl
    exact mem_image.mpr ⟨slot j,mem_range.mpr (Nat.mod_lt j digit_pos),node_parent j⟩

@[simp] theorem mem_children : i ∈ children A ↔ parent i ∈ A := by
  simp [children]

theorem above_children (A : SetOf) : above (children A) = A := by
  ext i
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_children.mp ha
  · intro h
    exact mem_image.mpr ⟨node i 0,mem_children.mpr (by rwa [parent_node i digit_pos]),
      parent_node i digit_pos⟩

theorem subset_children (A : SetOf) : A ⊆ children (above A) := by
  intro i hi
  exact mem_children.mpr (mem_image_of_mem _ hi)

theorem above_mono (h : A ⊆ B) : above A ⊆ above B := image_mono parent h

theorem children_card (A : SetOf) : (children A).card = A.card * digit := by
  have sub : (A : Set ℕ).PairwiseDisjoint descendants := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun a ai aj => ne
      ((mem_descendants.mp ai).symm.trans (mem_descendants.mp aj))
  have card (i) : (descendants i).card = digit := by
    rw [descendants,card_image_of_injective,card_range]
    exact fun _ _ h => Nat.add_left_cancel h
  rw [children,card_biUnion sub]
  simp [card]

theorem inside (h : A ⊆ range (n*digit)) : above A ⊆ range n := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul digit_pos).mpr (mem_range.mp (h hx)))

theorem expand (h : A ⊆ range n) : children A ⊆ range (n*digit) := by
  intro i hi
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul digit_pos).mp
    (mem_range.mp (h (mem_children.mp hi))))
end
end Sharp.Abel.Shared.Branch

/-! # Counting compressed slot labels by charging their ancestors -/
namespace Sharp.Abel.Shared.Branch
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q k d m : ℕ}

attribute [local irreducible] digit
variable {A B : SetOf} {l t : ℕ}

def weight : ℕ → SetOf → ℕ
  | 0, A => A.card
  | l+1, A => A.card + weight l (above A)

theorem weight_mono (h : A ⊆ B) (l : ℕ) : weight l A ≤ weight l B := by
  induction l generalizing A B with
  | zero => exact card_le_card h
  | succ l ih => exact Nat.add_le_add (card_le_card h) (ih (above_mono h))

theorem size_le_weight (l : ℕ) (A : SetOf) : A.card ≤ weight l A := by
  cases l
  · exact le_rfl
  · exact Nat.le_add_right _ _

@[simp] theorem weight_empty (l : ℕ) : weight l ∅ = 0 := by
  induction l <;> simp [weight,above, *]

def forest (q l t : ℕ) :=
  (range (q*digit^l)).powerset.filter fun A => weight l A ≤ t

def total (q l t : ℕ) := ∑ A ∈ forest q l t, 2^(digit*A.card)

theorem mem_forest : A ∈ forest q l t ↔ A ⊆ range (q*digit^l) ∧ weight l A ≤ t := by
  simp only [forest,mem_filter,mem_powerset]

theorem upper (h : A ∈ forest q (l+1) t) : above A ∈ forest q l (t-A.card) := by
  obtain ⟨u,v⟩ := mem_forest.mp h
  rw [pow_succ,←mul_assoc] at u
  rw [weight] at v
  exact mem_forest.mpr ⟨inside u,by omega⟩

theorem layer_card (q l t k : ℕ) :
    ((forest q (l+1) t).filter fun A => A.card=k).card ≤ total q l (t-k) := by
  let D := (forest q l (t-k)).biUnion fun A => (children A).powerset
  have u : (forest q (l+1) t).filter (fun A => A.card=k) ⊆ D := by
    intro S h
    obtain ⟨e,rfl⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨above S,upper e,mem_powerset.mpr (subset_children S)⟩
  apply (card_le_card u).trans
  apply card_biUnion_le.trans
  simp only [card_powerset,children_card,mul_comm _ digit,total,le_refl]

theorem total_zero (q t : ℕ) : total q 0 t ≤ 2^(q+(digit+1)*t) := by
  have a : (forest q 0 t).card ≤ 2^q := by
    apply (card_filter_le _ _).trans
    simp
  have w (A) (h : A ∈ forest q 0 t) :
      2^(digit*A.card) ≤ 2^((digit+1)*t) :=
    Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (Nat.le_succ _) ((size_le_weight _ _).trans (mem_forest.mp h).2))
  apply (sum_le_sum w).trans
  rw [sum_const,smul_eq_mul,pow_add 2 q]
  exact Nat.mul_le_mul_right _ a

theorem geometric {f : ℕ → ℕ} {t : ℕ}
    (cap : ∀ i ∈ range t, f i * 2^i ≤ m) :
    ∑ i ∈ range t, f i ≤ 2*m := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    have low : f 0 ≤ m := by simpa using cap 0 (by simp)
    rw [sum_range_succ']
    have hi : ∑ i ∈ range t, 2*f (i+1) ≤ 2*m := by
      apply ih
      intro i e
      rw [mul_comm 2,mul_assoc,← pow_succ']
      exact cap _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp e)))
    rw [← mul_sum] at hi
    omega

theorem total_bound (q l t : ℕ) : total q l t ≤ 2^(q+(digit+1)*t+l) := by
  induction l generalizing t with
  | zero => exact total_zero _ _
  | succ l ih =>
    have u (S) (h : S ∈ forest q (l+1) t) : S.card ∈ range (t+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((size_le_weight _ _).trans (mem_forest.mp h).2))
    unfold total
    rw [← sum_fiberwise_of_maps_to' u (fun j => 2^(digit*j)),← add_assoc,pow_succ']
    apply geometric
    intro k hk
    rw [sum_const,smul_eq_mul,mul_assoc,←pow_add]
    apply (Nat.mul_le_mul_right _ ((layer_card _ _ _ _).trans (ih (t-k)))).trans
    rw [←pow_add]
    have e : (t-k)+k=t := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))
    apply Nat.pow_le_pow_right (by decide)
    have d := congrArg ((digit+1)*·) e
    rw [mul_add,add_mul digit 1 k,one_mul] at d
    omega

theorem card_forest (q l t : ℕ) : (forest q l t).card ≤ 2^(q+(digit+1)*t+l) := by
  apply le_trans _ (total_bound q l t)
  simpa [total] using (sum_le_sum (s:=forest q l t)
    (show ∀ A ∈ forest q l t, 1 ≤ 2^(digit*A.card) from
      fun _ _ => Nat.one_le_pow _ _ (by decide)))
end
end Sharp.Abel.Shared.Branch

/-! # A cut of the slots with at most one shared path -/
namespace Sharp.Abel.Shared.Branch
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {L : Type} {n p q b d : ℕ}
variable {A B D : SetOf} {l : ℕ}

def Before (A B : SetOf) := ∀ i ∈ A, ∀ j ∈ B, i ≤ j

theorem Before.up (h : Before A B) : Before (above A) (above B) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact monotone (h x hx y hy)

theorem Before.inter (h : Before A B) : (A ∩ B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_inter.mp hi
  obtain ⟨c,d⟩ := mem_inter.mp hj
  exact le_antisymm (h i a j d) (h j c i b)

theorem Before.merge (h : Before A B) (l : ℕ) :
    weight l A + weight l B ≤ weight l (A ∪ B) + l+1 := by
  have c := card_union_add_card_inter A B
  have u := h.inter
  induction l generalizing A B with
  | zero => simp only [weight];omega
  | succ l ih =>
    have a := ih h.up (card_union_add_card_inter _ _) h.up.inter
    rw [weight,weight,weight,show above (A ∪ B) = above A ∪ above B from image_union A B]
    omega

theorem increment (i l : ℕ) (A : SetOf) :
    weight l (insert i A) ≤ weight l A + l+1 := by
  induction l generalizing A i with
  | zero => exact card_insert_le _ _
  | succ l ih =>
    have h := ih (parent i) (above A)
    have e := card_insert_le i A
    rw [weight,weight,show above (insert i A) = insert (parent i) (above A) from image_insert parent i A]
    omega

def initial (A : SetOf) (i : ℕ) := A.filter (· < i)

theorem initial_next (A : SetOf) (i : ℕ) :
    initial A (i+1) ⊆ insert i (initial A i) := by
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact mem_insert.mpr (or_iff_not_imp_left.mpr fun e => mem_filter.mpr ⟨a,by omega⟩)

theorem find_half (inside : A ⊆ range n) (high : 2*q ≤ weight l A) :
    ∃ i : ℕ, 2*q ≤ weight l (initial A i) ∧ weight l (initial A i) ≤ 2*q+l+1 := by
  have e : initial A n = A := filter_true_of_mem fun _ h => mem_range.mp (inside h)
  have p : ∃ i : ℕ, 2*q ≤ weight l (initial A i) := ⟨n,by rw [e];exact high⟩
  refine ⟨Nat.find p,Nat.find_spec p,?_⟩
  generalize hi : Nat.find p = i
  cases i with
  | zero => simp [initial]
  | succ i =>
    have a : ¬ 2*q ≤ weight l (initial A i) := Nat.find_min p (by omega)
    exact ((weight_mono (initial_next A i) l).trans (increment _ _ _)).trans (by omega)

theorem divide (lt : l+1 ≤ q) (inside : A ⊆ range n) (cap : weight l A ≤ 5*q) :
    ∃ B D : SetOf, Disjoint B D ∧ B ∪ D = A ∧
      weight l B ≤ 4*q ∧ weight l D ≤ 4*q := by
  by_cases h : 2*q ≤ weight l A
  · obtain ⟨i,a,b⟩ := find_half inside h
    let L := initial A i
    let R := A.filter fun j => ¬j < i
    have dis : Disjoint L R := disjoint_left.mpr fun j u v =>
      (mem_filter.mp v).2 (mem_filter.mp u).2
    have eq : L ∪ R = A := filter_union_filter_not_eq _ _
    have sep : Before L R :=
      fun x u y v => le_trans (Nat.le_of_lt (mem_filter.mp u).2)
        (le_of_not_gt (mem_filter.mp v).2)
    have e := sep.merge l
    rw [eq] at e
    change 2*q ≤ weight l L at a
    refine ⟨L,R,dis,eq,b.trans (by omega),?_⟩
    omega
  · exact ⟨A,∅,by simp,by simp,by omega,by simp⟩
end
end Sharp.Abel.Shared.Branch

/-! # Balanced descent stays within a fixed label family -/
namespace Sharp.Abel.Shared.Branch
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {J L : Type} {q d : ℕ}
variable {l : ℕ}

def shapes (q l : ℕ) := (forest q l (4*q)).filter fun A => A.card ≤ q
abbrev Shape (q l : ℕ) := ↥(shapes q l)
abbrev Label (J : Type) (q l : ℕ) := J × Shape q l

theorem rounds_bound (hq : 3 ≤ q) : rounds q + 1 ≤ q := by
  have a : q < 2^(q-1) := lt_of_lt_of_le (by omega) (tower.twice (q-1))
  have e := (Nat.log2_lt (by omega : q ≠ 0)).mpr a
  unfold rounds
  omega

theorem mem_shapes {A : SetOf} :
    A ∈ shapes q l ↔ (A ⊆ range (q*digit^l) ∧ weight l A ≤ 4*q) ∧ A.card ≤ q := by
  simp only [shapes,mem_filter,mem_forest]

def top (q : ℕ) : Shape q 0 :=
  ⟨range q,mem_shapes.mpr (by simp [weight];omega)⟩

def tags : ℕ := (digit+1)*4 + 3

theorem shape_card (q l : ℕ) :
    Fintype.card (Shape q l) ≤ 2^(q+(digit+1)*(4*q)+l) :=
  by rw [Fintype.card_coe]; exact (card_filter_le _ _).trans (card_forest _ _ _)

theorem label_card [Fintype J] (hJ : Fintype.card J ≤ 2^q) (hl : l ≤ q) :
    Fintype.card (Label J q l) ≤ 2^(tags*q) := by
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul hJ (shape_card q l)).trans
  rw [←pow_add,tags,add_mul ((digit+1)*4) 3 q,mul_assoc (digit+1) 4 q]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_limit (a : Shape q l) : a.val.card ≤ q := (mem_shapes.mp a.property).2

theorem subdivide (hq : 3 ≤ q) (hl : l < rounds q) (a : Shape q l) {T : SetOf}
    (sub : T ⊆ a.val) (size : T.card ≤ q/digit) :
    ∃ u v : Shape q (l+1), Disjoint u.val v.val ∧ u.val ∪ v.val = children T := by
  obtain ⟨⟨u,w⟩,_⟩ := mem_shapes.mp a.property
  have z : (children T).card ≤ q := by
    rw [children_card]
    exact (Nat.mul_le_mul_right _ size).trans (Nat.div_mul_le_self _ _)
  have e : children T ⊆ range (q*digit^(l+1)) := by
    rw [pow_succ,←mul_assoc]
    exact expand (sub.trans u)
  have h : weight (l+1) (children T) ≤ 5*q := by
    rw [weight,above_children]
    have d := (weight_mono sub l).trans w
    omega
  obtain ⟨L,R,dis,eq,pl,pr⟩ := divide
    (by have := rounds_bound hq;omega) e h
  have good (A : SetOf) (ha : A ⊆ children T) (hw : weight (l+1) A ≤ 4*q) :
      A ∈ shapes q (l+1) := mem_shapes.mpr ⟨⟨ha.trans e,hw⟩,(card_le_card ha).trans z⟩
  refine ⟨⟨L,good L (by rw [←eq];exact subset_union_left) pl⟩,
    ⟨R,good R (by rw [←eq];exact subset_union_right) pr⟩,dis,eq⟩
end
end Sharp.Abel.Shared.Branch

/-! # Padding the surviving paths to a fixed number of slots -/
namespace Sharp.Abel.Shared.Branch
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {U : Type} {q k : ℕ}
variable {l : ℕ}

def place (a : Shape q l) : a.val ↪ Fin q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact width_limit a))

def bucket (a : Shape q l) (i : Fin q) :=
  a.val.filter fun j => ∃ h : j ∈ a.val, place a ⟨j,h⟩ = i

def kept (a : Shape q l) (U : Finset (Fin q)) := U.biUnion (bucket a)

theorem bucket_small (a : Shape q l) (i : Fin q) : (bucket a i).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨u,e⟩ := (mem_filter.mp hj).2
  obtain ⟨v,f⟩ := (mem_filter.mp hk).2
  exact congrArg Subtype.val ((place a).injective (e.trans f.symm))

theorem bucket_disjoint (a : Shape q l) (U : Finset (Fin q)) :
    (U : Set (Fin q)).PairwiseDisjoint (bucket a) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro k hi hj
  obtain ⟨u,e⟩ := (mem_filter.mp hi).2
  obtain ⟨v,f⟩ := (mem_filter.mp hj).2
  exact ne (e.symm.trans f)

theorem kept_subset (a : Shape q l) (U : Finset (Fin q)) : kept a U ⊆ a.val := by
  intro j hj
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
  exact (mem_filter.mp h).1

theorem kept_small (a : Shape q l) (U : Finset (Fin q)) : (kept a U).card ≤ U.card := by
  rw [kept,card_biUnion (bucket_disjoint _ _)]
  exact (sum_le_sum fun i _ => bucket_small a i).trans (by simp)

@[simp] theorem kept_all (a : Shape q l) : kept a univ = a.val := by
  apply Subset.antisymm (kept_subset _ _)
  intro j hj
  exact mem_biUnion.mpr ⟨place a ⟨j,hj⟩,mem_univ _,mem_filter.mpr ⟨hj,hj,rfl⟩⟩

theorem kept_product (a : Shape q l) (U : Finset (Fin q)) (f : ℕ → ℂ) :
    (∏ i ∈ U, ∏ j ∈ bucket a i, f j) = ∏ j ∈ kept a U, f j :=
  (prod_biUnion (bucket_disjoint _ _)).symm

theorem descend_product {A : SetOf} {f g : ℕ → ℂ}
    (h : ∀ i, ∏ j : Fin digit, g (node i j.val) = f i) :
    ∏ j ∈ children A, g j = ∏ i ∈ A, f i := by
  have sub : (A : Set ℕ).PairwiseDisjoint descendants := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ ai aj => ne
      ((mem_descendants.mp ai).symm.trans (mem_descendants.mp aj))
  rw [children,prod_biUnion sub]
  apply prod_congr rfl
  intro i _
  have inj : Function.Injective (node i) := fun _ _ h => Nat.add_left_cancel h
  rw [descendants,prod_image inj.injOn,← Fin.prod_univ_eq_prod_range (fun j => g (node i j))]
  exact h i
end
end Sharp.Abel.Shared.Branch
