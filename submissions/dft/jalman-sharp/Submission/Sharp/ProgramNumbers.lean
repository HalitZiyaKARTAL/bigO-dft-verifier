import Submission.Sharp.CShareNext

set_option autoImplicit false

set_option maxHeartbeats 360000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 600

/-! # Leaf sets for a bounded, ordered family of recursive labels -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open Abel.Moment (BitSet)
open scoped Classical Matrix Kronecker
noncomputable section
attribute [local irreducible] digit rounds count
variable {q l n k : ℕ}

def size (q l : ℕ) := q * digit^l
abbrev Leaves (q l : ℕ) := BitSet (size q l)

def numbers (s : BitSet n) := s.image Fin.val

@[simp] theorem number_mem (s : BitSet n) (i : Fin n) :
    i.val ∈ numbers s ↔ i ∈ s := by simp [numbers,←Fin.ext_iff]

theorem numbers_inj : Function.Injective (numbers (n:=n)) := by
  intro s t h
  ext i
  rw [←number_mem,←number_mem,h]

theorem in_range (s : BitSet n) : numbers s ⊆ range n := by
  intro j h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr i.isLt

theorem number_card (s : BitSet n) : (numbers s).card = s.card :=
  card_image_of_injective _ Fin.val_injective

theorem of_range {S : Finset ℕ} (h : S ⊆ range n) :
    ∃ s : BitSet n, numbers s = S := by
  refine ⟨univ.filter fun i => i.val ∈ S,?_⟩
  ext j
  constructor
  · intro e
    obtain ⟨i,u,rfl⟩ := mem_image.mp e
    exact (mem_filter.mp u).2
  · intro e
    exact mem_image.mpr ⟨⟨j,mem_range.mp (h e)⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

def valid (q l : ℕ) (s : Leaves q l) :=
  weight l (numbers s) ≤ 4*q ∧ s.card ≤ q ∧ (l = 0 → s = univ)

abbrev Leaf (q l : ℕ) := {s : Leaves q l // valid q l s}

def shape (s : Leaf q l) : Shape q l :=
  ⟨numbers s.val,mem_shapes.mpr
    ⟨⟨in_range _,s.property.1⟩,by rw [number_card];exact s.property.2.1⟩⟩

theorem shape_inj : Function.Injective (shape (q:=q) (l:=l)) :=
  fun _ _ h => Subtype.ext (numbers_inj (congrArg Subtype.val h))

theorem shape_next (s : Shape q (l+1)) : ∃ u : Leaf q (l+1), shape u = s := by
  obtain ⟨⟨v,w⟩,p⟩ := mem_shapes.mp s.property
  obtain ⟨a,e⟩ := of_range (n:=size q (l+1)) v
  have k : valid q (l+1) a := by
    unfold valid
    rw [←number_card,e]
    exact ⟨w,p,by simp⟩
  exact ⟨⟨a,k⟩,Subtype.ext e⟩

theorem shape_card_bound (q l : ℕ) :
    Fintype.card (Leaf q l) ≤ Fintype.card (Shape q l) :=
  Fintype.card_le_of_injective _ shape_inj

def root (q : ℕ) : Leaf q 0 :=
  ⟨univ, by
    unfold valid
    rw [weight,number_card,card_univ,Fintype.card_fin]
    simp only [size,pow_zero,mul_one]
    exact ⟨by omega,le_rfl,fun _ => rfl⟩⟩

theorem leaf_root (x : Leaf q 0) : x = root q := Subtype.ext (x.property.2.2 rfl)

theorem root_all (s : Leaf q 0) : (shape s).val = range q := by
  rw [leaf_root s]
  change numbers (univ : Leaves q 0) = range q
  have e : size q 0 = q := by rw [size,pow_zero,mul_one]
  ext i
  constructor
  · intro v
    exact mem_range.mpr ((mem_range.mp (in_range _ v)).trans_eq e)
  · intro v
    exact mem_image.mpr ⟨⟨i,(mem_range.mp v).trans_eq e.symm⟩,mem_univ _,rfl⟩

theorem root_count (q : ℕ) : Fintype.card (Leaf q 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨root q,leaf_root⟩

theorem weight_eq (s : Finset ℕ) (l : ℕ) :
    weight l s = ∑ i ∈ range (l+1), (s.image (fun j => j / digit^i)).card := by
  induction l generalizing s with
  | zero => simp [weight]
  | succ l ih =>
    rw [weight,ih,sum_range_succ' _ (l+1),add_comm]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [above,image_image,Function.comp_def,parent,Nat.div_div_eq_div_mul,pow_succ']
    · simp
end
end Sharp.Uniform.Zed.Tree

/-! # Numbering surviving paths by their order among the leaves -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open Abel.Moment (BitSet)
open scoped Classical Matrix Kronecker
noncomputable section
attribute [local irreducible] digit rounds count
variable {q l k : ℕ}

def position (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).card

theorem position_mono {s : Finset ℕ} {i j : ℕ} (u : i ∈ s) (v : i < j) :
    position s i < position s j := by
  apply card_lt_card
  constructor
  · intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,b.trans v⟩
  · intro e
    exact Nat.lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨u,v⟩))).2

theorem position_small {s : Finset ℕ} {i : ℕ} (u : i ∈ s) :
    position s i < s.card :=
  card_lt_card ⟨filter_subset _ _,fun h => Nat.lt_irrefl _ (mem_filter.mp (h u)).2⟩

def box (a : Leaf q l) (i : Fin q) :=
  (numbers a.val).filter fun j => position (numbers a.val) j = i.val

theorem box_small (a : Leaf q l) (i : Fin q) : (box a i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨u,e⟩ := mem_filter.mp hx
  obtain ⟨v,d⟩ := mem_filter.mp hy
  rcases lt_trichotomy x y with t|t|t
  · exact ((position_mono u t).ne (e.trans d.symm)).elim
  · exact t
  · exact ((position_mono v t).ne (d.trans e.symm)).elim

theorem box_disjoint (a : Leaf q l) (s : BitSet q) :
    (s : Set (Fin q)).PairwiseDisjoint (box a) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro k u v
  exact ne (Fin.ext ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))

def take (a : Leaf q l) (s : BitSet q) := s.biUnion (box a)

theorem take_subset (a : Leaf q l) (s : BitSet q) : take a s ⊆ numbers a.val := by
  intro i h
  obtain ⟨j,_,u⟩ := mem_biUnion.mp h
  exact (mem_filter.mp u).1

theorem take_card (a : Leaf q l) (s : BitSet q) : (take a s).card ≤ s.card := by
  rw [take,card_biUnion (box_disjoint _ _)]
  exact (sum_le_sum fun i _ => box_small a i).trans (by simp)

theorem take_all (a : Leaf q l) : take a univ = numbers a.val := by
  apply Subset.antisymm (take_subset _ _)
  intro j h
  have v := (position_small h).trans_le (width_limit (shape a))
  exact mem_biUnion.mpr ⟨⟨_,v⟩,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩

abbrev Two (q l : ℕ) := Leaf q (l+1) × Leaf q (l+1)

def Fits (a : Leaf q l) (s : BitSet q) (v : Two q l) : Prop :=
  Disjoint (numbers v.1.val) (numbers v.2.val) ∧
    numbers v.1.val ∪ numbers v.2.val = children (take a s)

theorem split_exists (big : 3 ≤ q) (step : l < rounds q) (a : Leaf q l) (t : Low q) :
    ∃ v : Two q l, Fits a (retained t) v := by
  obtain ⟨u,v,d,e⟩ := subdivide big step (shape a) (take_subset a (retained t))
    ((take_card a _).trans (retained_few t))
  obtain ⟨x,rfl⟩ := shape_next u
  obtain ⟨y,rfl⟩ := shape_next v
  exact ⟨(x,y),d,e⟩

theorem parent_lt (i : Fin (size q (l+1))) : parent i.val < size q l := by
  apply (Nat.div_lt_iff_lt_mul digit_pos).mpr
  have e := i.isLt
  simp only [size,pow_succ,←mul_assoc] at e
  exact e

def ancestor (i : Fin (size q (l+1))) : Fin (size q l) := ⟨_,parent_lt i⟩

theorem fits_iff (a : Leaf q l) (s : BitSet q) (v : Two q l) :
    Fits a s v ↔ ∀ i : Fin (size q (l+1)), ¬(i ∈ v.1.val ∧ i ∈ v.2.val) ∧
      ((i ∈ v.1.val ∨ i ∈ v.2.val) ↔ parent i.val ∈ take a s) := by
  have h : children (take a s) ⊆ range (size q (l+1)) := by
    rw [size,pow_succ,←mul_assoc]
    exact expand ((take_subset a s).trans (in_range _))
  constructor
  · rintro ⟨d,e⟩ i
    refine ⟨fun u => disjoint_left.mp d ((number_mem _ _).mpr u.1)
      ((number_mem _ _).mpr u.2),?_⟩
    rw [←mem_children,←e,mem_union,number_mem,number_mem]
  · intro k
    constructor
    · apply disjoint_left.mpr
      intro i u w
      let j : Fin (size q (l+1)) := ⟨i,mem_range.mp (in_range _ u)⟩
      exact (k j).1 ⟨(number_mem _ j).mp u,(number_mem _ j).mp w⟩
    · ext i
      by_cases u : i < size q (l+1)
      · let j : Fin (size q (l+1)) := ⟨i,u⟩
        have r := (k j).2
        rw [←number_mem,←number_mem,←mem_union,←mem_children] at r
        exact r
      have d : i ∉ range (size q (l+1)) := mt mem_range.mp u
      exact iff_of_false (fun r => d ((union_subset (in_range _) (in_range _)) r))
        (fun r => d (h r))
end
end Sharp.Uniform.Zed.Tree

/-! # Explicit breadth-first addressing of descendant list coordinates -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open scoped Classical Matrix Kronecker
noncomputable section
attribute [local irreducible] digit rounds count
variable {q m n : ℕ} {X D : Type}
variable {u w t r : ℕ}

def block (e : u*w=n) : Fin u × Fin w ≃ Fin n :=
  finProdFinEquiv.trans (finCongr e)

theorem block_val (e : u*w=n) (i : Fin u) (j : Fin w) :
    (block e (i,j)).val = j.val + w*i.val := rfl

theorem first_block (e : u*w=n) (i : Fin n) :
    ((block e).symm i).1.val = i.val / w := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (block e).surjective i
  rw [Equiv.symm_apply_apply,block_val]
  exact (show b.val / w + a.val = a.val from by rw [Nat.div_eq_of_lt b.isLt,zero_add]).symm.trans
    (Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt b.isLt)).symm

theorem last_block (e : u*w=n) (i : Fin n) :
    ((block e).symm i).2.val = i.val % w := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (block e).surjective i
  rw [Equiv.symm_apply_apply,block_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

theorem index_div (u i : ℕ) (j : Fin digit) :
    node i j.val / (u*digit) = i/u := by
  rw [mul_comm u,←Nat.div_div_eq_div_mul]
  exact congrArg (· / u) (parent_node i j.isLt)

theorem index_mod (u i : ℕ) (j : Fin digit) :
    node i j.val % (u*digit) = node (i%u) j.val := by
  apply Nat.add_right_cancel (m:=(u*digit)*(node i j.val/(u*digit)))
  rw [Nat.mod_add_div,index_div,node,node]
  calc
    _ = (i%u+u*(i/u))*digit+j.val := by rw [Nat.mod_add_div]
    _ = _ := by ring
variable [Fintype X] [DecidableEq X] [AddCommGroup D] [Fintype D] [DecidableEq D]
  {S : Abel.Spectrum X} {G : Abel.Tone D}

def portion (a : Line S (G.power (Fin n)) q) (h : 0 < u) (e : u*w=n) (i : ℕ) :
    Pair S (G.power (Fin w)) :=
  if r : i/u < q then
    (a ⟨_,r⟩).slice (block e) ⟨i%u,Nat.mod_lt _ h⟩
  else Pair.blank _ _

theorem nested {a : Pair S (G.power (Fin n))} (h : 0 < u)
    (e : u*w=n) (t : digit*r=w) (e' : (u*digit)*r=n) (i : ℕ) (j : Fin digit) (ξ : X) :
    ((a.slice (block e') ⟨node i j.val % (u*digit),Nat.mod_lt _
      (Nat.mul_pos h digit_pos)⟩).value ξ) =
    (((a.slice (block e) ⟨i%u,Nat.mod_lt _ h⟩).slice (block t) j).value ξ) := by
  simp only [Pair.slice,Pair.value,Abel.Tone.power_χ]
  apply prod_congr rfl
  intro v _
  have s :
      block e' (⟨node i j.val % (u*digit),Nat.mod_lt _ (Nat.mul_pos h digit_pos)⟩,v) =
      block e (⟨i%u,Nat.mod_lt _ h⟩,block t (j,v)) := by
    apply Fin.ext
    rw [block_val,block_val,block_val]
    dsimp only
    rw [index_mod,node,←t]
    ring
  rw [s]

theorem portion_product (a : Line S (G.power (Fin n)) q)
    (h : 0 < u) (e : u*w=n) (t : digit*r=w) (e' : (u*digit)*r=n) (i : ℕ) (ξ : X) :
    (∏ j : Fin digit, (portion a (Nat.mul_pos h digit_pos) e' (node i j.val)).value ξ) =
    (portion a h e i).value ξ := by
  rw [←Pair.slice_product (portion a h e i) (block t)]
  refine prod_congr rfl ?_
  intro j _
  unfold portion
  simp only [index_div]
  split
  · exact nested h e t e' i j ξ
  · simp [Pair.blank,Pair.slice,Pair.value]

theorem portion_root (a : Line S (G.power (Fin n)) q) (e : 1*w=n) (i : Fin q) (ξ : X) :
    (portion a (by decide : 0 < 1) e i.val).value ξ = (a i).value ξ := by
  rw [←Pair.slice_product (a i) (block e)]
  simp [portion,i.isLt]
  rw [show (⟨i.val % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) = 0 from Subsingleton.elim ..]
end
end Sharp.Uniform.Zed.Tree

/-! # The value of each compressed label and its two descendants -/
namespace Sharp.Uniform.Zed.Tree
open Finset Abel.Shared Abel.Shared.Branch
open Abel.Moment (BitSet)
open scoped Classical Matrix Kronecker
noncomputable section
attribute [local irreducible] digit rounds count
variable {q l k : ℕ} {X D : Type}

theorem positive (l : ℕ) : 0 < digit^l := pow_pos digit_pos _

def rest (q l : ℕ) := digit^(rounds q - l)

theorem product (u : l ≤ rounds q) :
    digit^l * rest q l = count q 0 := by
  have p : 0 < rounds q := by unfold rounds;omega
  rw [rest,←pow_add,Nat.add_sub_of_le u,count_rule,ite_eq_left p,Nat.sub_zero]

theorem divide_rest (u : l < rounds q) : digit * rest q (l+1) = rest q l := by
  have v : rounds q - l = rounds q - (l+1) + 1 := by omega
  rw [rest,rest,v,pow_succ']

theorem last_rest (u : l = rounds q) : rest q l = 1 := by rw [rest,u,Nat.sub_self,pow_zero]
variable [Fintype X] [DecidableEq X] [AddCommGroup D] [Fintype D] [DecidableEq D]
  {S : Abel.Spectrum X} {G : Abel.Tone D}

def write (a : ℕ → Pair S G) (s : Leaf q l) : Line S G q :=
  fun i => if h : (box s i).Nonempty then a h.choose else Pair.blank _ _

theorem write_at (a : ℕ → Pair S G) (s : Leaf q l) (i : Fin q)
    {j : ℕ} (u : j ∈ box s i) : write a s i = a j := by
  have h : (box s i).Nonempty := ⟨j,u⟩
  rw [write,dite_eq_left h,card_le_one.mp (box_small s i) _ h.choose_spec _ u]

theorem write_product (a : ℕ → Pair S G) (s : Leaf q l) (t : BitSet q) (ξ : X) :
    ∏ i ∈ t, (write a s i).value ξ = ∏ j ∈ take s t, (a j).value ξ := by
  rw [take,prod_biUnion (box_disjoint _ _)]
  apply prod_congr rfl
  intro i _
  by_cases h : (box s i).Nonempty
  · rw [write_at a s i h.choose_spec,prod_eq_single_of_mem h.choose h.choose_spec]
    intro j p v
    exact (v (card_le_one.mp (box_small s i) _ p _ h.choose_spec)).elim
  · rw [write,dite_eq_right h,not_nonempty_iff_eq_empty.mp h,prod_empty,Pair.value_blank]

abbrev Input (S : Abel.Spectrum X) (G : Abel.Tone D) (q : ℕ) :=
  Line S (G.power (Fin (count q 0))) q

def amount (a : Input S G q) (u : l ≤ rounds q) (i : ℕ) (ξ : X) :=
  (portion a (positive l) (product u) i).value ξ

def value (a : Input S G q) (u : l ≤ rounds q) (s : Leaf q l) (ξ : X) :=
  ∏ i ∈ numbers s.val, amount a u i ξ

theorem root_amount (a : Input S G q) (i : Fin q) (ξ : X) :
    amount a (Nat.zero_le _) i.val ξ = (a i).value ξ := by
  have h (v : ℕ) (p : 0 < v) (e : v * rest q 0 = count q 0) (r : v = 1) :
      (portion a p e i.val).value ξ = (a i).value ξ := by
    subst v
    exact portion_root a e i ξ
  exact h _ (positive _) (product (Nat.zero_le _)) (pow_zero _)

theorem initial (a : Input S G q) (s : Leaf q 0) :
    value a (Nat.zero_le _) s = Line.value a := by
  funext ξ
  have e : numbers s.val = range q := root_all s
  rw [value,e,prod_range,Line.value]
  exact prod_congr rfl fun i _ => root_amount a i ξ

theorem pieces (a : Input S G q) (u : l < rounds q) (i : ℕ) (ξ : X) :
    (∏ j : Fin digit, amount a (Nat.succ_le_of_lt u) (node i j.val) ξ) =
      amount a u.le i ξ := by
  have h (v : ℕ) (p : 0 < v) (e : v * rest q (l+1) = count q 0) (r : v = digit^l*digit) :
      (∏ j : Fin digit, (portion a p e (node i j.val)).value ξ) = amount a u.le i ξ := by
    subst v
    exact portion_product a (positive l) (product u.le) (divide_rest u) e i ξ
  exact h _ (positive _) (product (Nat.succ_le_of_lt u)) (pow_succ ..)

def row (a : Input S G q) (s : Leaf q l) (e : digit^l*k=count q 0) :=
  write (portion a (positive l) e) s

theorem row_product (a : Input S G q) (u : l ≤ rounds q) (s : Leaf q l)
    (e : digit^l*k=count q 0) (v : k = rest q l) (t : BitSet q) (ξ : X) :
    ∏ i ∈ t, (row a s e i).value ξ = ∏ i ∈ take s t, amount a u i ξ := by
  subst k
  exact write_product _ _ _ _

theorem row_value (a : Input S G q) (u : l ≤ rounds q) (s : Leaf q l)
    (e : digit^l*k=count q 0) (v : k = rest q l) :
    Line.value (row a s e) = value a u s := by
  funext ξ
  rw [Line.value,row_product a u s e v _ ξ,take_all,value]

theorem row_split (a : Input S G q) (u : l < rounds q) (s : Leaf q l)
    (e : digit^l*k=count q 0) (v : k = rest q l) (t : BitSet q) {p : Two q l}
    (fit : Fits s t p) (ξ : X) :
    ∏ i ∈ t, (row a s e i).value ξ =
      value a (Nat.succ_le_of_lt u) p.1 ξ * value a (Nat.succ_le_of_lt u) p.2 ξ := by
  rw [row_product a u.le s e v,value,value,←prod_union fit.1,fit.2]
  exact (descend_product (fun i => pieces a u i ξ)).symm
end
end Sharp.Uniform.Zed.Tree
