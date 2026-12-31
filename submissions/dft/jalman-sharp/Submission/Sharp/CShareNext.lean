import Submission.Sharp.MomentFinal
import Submission.Sharp.BranchSlots

set_option autoImplicit false

set_option maxRecDepth 7200

/-! # Two lists of data characters for a single phase -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {X I J L : Type} {k d : ℕ}
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D}

theorem chi_zero (G : Tone D) (x : D) : G.χ x 0 = 1 := by rw [G.swap,G.zero]

theorem chi_scale (G : Tone D) (x y : D) (a : ℕ) :
    G.χ (a • x) y = G.χ x y ^ a := by
  induction a with
  | zero => rw [zero_smul,pow_zero,G.zero]
  | succ a ih => rw [succ_nsmul,G.add,ih,pow_succ]

theorem Characters.scale {x : X → D} (h : Characters S G x) (a : ℕ) :
    Characters S G (fun ξ => a • x ξ) := by
  intro y
  simp only [chi_scale]
  induction a with
  | zero => simp only [pow_zero];exact .const _ _
  | succ a ih => simp only [pow_succ];exact ih.mul (h _)

structure Pair (S : Spectrum X) (G : Tone D) where
  x : X → D
  y : X → D
  px : Characters S G x
  py : Characters S G y

namespace Pair

def value (a : Pair S G) (ξ : X) := G.χ (a.x ξ) (a.y ξ)

def blank (S : Spectrum X) (G : Tone D) : Pair S G where
  x := fun _ => 0
  y := fun _ => 0
  px := fun i => .const S (G.χ 0 i)
  py := fun i => .const S (G.χ 0 i)

@[simp] theorem value_blank (ξ : X) : (blank S G).value ξ = 1 := G.zero _

def scale (a : Pair S G) (d : ℕ) : Pair S G where
  x ξ := d • a.x ξ
  y := a.y
  px := a.px.scale d
  py := a.py

@[simp] theorem value_scale (a : Pair S G) (d : ℕ) (ξ : X) :
    (a.scale d).value ξ = (a.value ξ)^d := chi_scale _ _ _ _
variable [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem sliced (e : I × J ≃ L) (i : I) {x : X → L → D}
    (h : Characters S (G.power L) x) :
    Characters S (G.power J) (fun ξ j => x ξ (e (i,j))) := by
  intro y
  let z : L → D := fun j => if (e.symm j).1 = i then y (e.symm j).2 else 0
  have u (ξ) : (G.power L).χ (x ξ) z =
      (G.power J).χ (fun j => x ξ (e (i,j))) y := by
    rw [Tone.power_χ,← Equiv.prod_comp e,Fintype.prod_prod_type,Tone.power_χ]
    rw [prod_eq_single_of_mem i (mem_univ i)]
    · simp [z]
    · intro j _ ne
      simp [z,ne,chi_zero]
  simp_rw [←u]
  exact h z

def slice (a : Pair S (G.power L)) (e : I × J ≃ L) (i : I) : Pair S (G.power J) where
  x ξ j := a.x ξ (e (i,j))
  y ξ j := a.y ξ (e (i,j))
  px := sliced e i a.px
  py := sliced e i a.py

theorem slice_product (a : Pair S (G.power L)) (e : I × J ≃ L) (ξ : X) :
    ∏ i, (a.slice e i).value ξ = a.value ξ := by
  simp only [slice,value,Tone.power_χ]
  rw [← Equiv.prod_comp e (fun i => G.χ (a.x ξ i) (a.y ξ i)),Fintype.prod_prod_type]
end Pair
end
end Sharp.Abel.Shared

/-! # Merging the final product into one character pairing -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {X I J : Type} {q m : ℕ}
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D}

abbrev Line (S : Spectrum X) (G : Tone D) (q : ℕ) := Fin q → Pair S G

namespace Line

def value (a : Line S G q) (ξ : X) := ∏ i, (a i).value ξ

theorem together {x : Fin q → X → Fin 1 → D}
    (h : ∀ i, Characters S (G.power (Fin 1)) (x i)) :
    Characters S (G.power (Fin q)) (fun ξ i => x i ξ 0) := by
  intro z
  apply Spectrum.Phase.prod univ (fun i ξ => G.χ (x i ξ 0) (z i))
  intro i _
  simpa using h i (fun _ => z i)

def merge (a : Line S (G.power (Fin 1)) q) : Pair S (G.power (Fin q)) where
  x ξ i := (a i).x ξ 0
  y ξ i := (a i).y ξ 0
  px := together fun i => (a i).px
  py := together fun i => (a i).py

theorem merge_value (a : Line S (G.power (Fin 1)) q) (ξ : X) :
    (merge a).value ξ = value a ξ := by
  simp [merge,Pair.value,value]
end Line

theorem lifted_order (r : ∀ x y, G.χ x y ^ m = 1)
    [Fintype I] [DecidableEq I] (x y : I → D) :
    (G.power I).χ x y ^ m = 1 := by
  rw [Tone.power_χ,← Finset.prod_pow]
  simp [r]

theorem lifted_bound {ζ : ℂ} (h : ∀ x y, CWeak ζ m (G.χ x y))
    [Fintype I] [DecidableEq I] (x y : I → D) :
    CWeak ζ (Fintype.card I*m) ((G.power I).χ x y) := by
  rw [Tone.power_χ,←card_univ]
  exact CWeak.prod _ fun i _ => h _ _
variable {C : Type} [Fintype C] {Z₀ : X → Sq C}

namespace Request
variable (r : Request J S C G q Z₀)

def slots (j : J) : Line S G q :=
  fun i => ⟨r.x j i,r.y j i,r.px _ _,r.py _ _⟩
end Request
end
end Sharp.Abel.Shared

/-! # Scalar identities used by a sharing level -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {X Z J : Type} {q k : ℕ}
open Moment
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D} {ζ : ℂ}
attribute [local irreducible] tower

abbrev Low (q : ℕ) := BitSet q × BitSet q
abbrev High (q : ℕ) := ↥(heavy q)

theorem low_size (q : ℕ) : Fintype.card (Low q) = 2^(2*q) := by
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,←pow_add,two_mul]

theorem high_size (q : ℕ) : Fintype.card (High q) ≤ 2^q := by
  have h := Fintype.card_le_of_injective (fun s : High q => s.val) Subtype.val_injective
  simpa [Fintype.card_finset] using h

theorem high_many (e : High q) : q / digit < e.val.card :=
  (mem_filter.mp e.property).2

def select (u v : Fin q → ℂ) (s : BitSet q) := ∏ i, if i∈s then u i else v i

def piece (H E C : Fin q → ℂ) (e c : BitSet q) :=
  ∏ i, if i∈e then E i else if i∈c then C i else H i

theorem piece_low (H E C : Fin q → ℂ) (c : BitSet q) :
    piece H E C ∅ c = select C H c := by simp [piece,select]

theorem select_add (u v : Fin q → ℂ) :
    ∏ i, (u i + v i) = ∑ s, select u v s := by
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro s _
  rw [select,← prod_mul_prod_compl s]
  congr 1
  · exact prod_congr rfl fun _ h => (ite_eq_left h).symm
  · exact prod_congr rfl fun _ h => (ite_eq_right (mem_compl.mp h)).symm

/-- Both the recursive split and the final interpolation are scalar identities
for arbitrary identity, error, and main entries at each slot. -/
structure Program (q : ℕ) (ζ : ℂ) (S : Spectrum X) (G : Tone D)
    (goal : J → X → ℂ) (child : Z → X → ℂ) where
  line : J → Line S G q
  first : J → Low q → Z
  second : J → Low q → Z
  phases : J → High q → Line S G q
  keep : Low q → BitSet q
  extra : High q → BitSet q
  alpha : Low q → ℂ
  beta : High q → ℂ
  wa : ∀ l, CWeak ζ (tower 36 (q+2)) (alpha l)
  wb : ∀ e, CWeak ζ (tower 36 (q+2)) (beta e)
  eq : ∀ j ξ (H E C : Fin q → ℂ), (∀ i, C i = (line j i).value ξ * (H i - E i)) →
    (∑ l, alpha l * (child (first j l) ξ * child (second j l) ξ) *
      piece H E C ∅ (keep l)) +
    (∑ e, beta e * Line.value (phases j e) ξ * piece H E C e.val (extra e)) =
    goal j ξ * ∏ i, H i
end
end Sharp.Abel.Shared

/-! # Common child labels for every term and every erasure choice -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {X : Type} {n q d : ℕ}
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D}

abbrev Book (S : Spectrum X) (G : Tone D) := ℕ → Pair S G

namespace Book
open Branch
variable {l : ℕ}

def root (a : Line S G q) : Book S G :=
  fun i => if h : i < q then a ⟨i,h⟩ else Pair.blank _ _

def put (x : Book S G) (a : Shape q l) : Line S G q :=
  fun i => if h : (bucket a i).Nonempty then x h.choose else Pair.blank _ _

theorem put_value (x : Book S G) (a : Shape q l) (i : Fin q) (ξ : X) :
    (put x a i).value ξ = ∏ j ∈ bucket a i, (x j).value ξ := by
  unfold put
  split
  next h =>
    symm
    apply prod_eq_single_of_mem h.choose h.choose_spec
    intro j hj ne
    exact (ne (card_le_one.mp (bucket_small a i) _ hj _ h.choose_spec)).elim
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty,Pair.value_blank]

theorem put_product (x : Book S G) (a : Shape q l) (u : Finset (Fin q)) (ξ : X) :
    ∏ i ∈ u, (put x a i).value ξ = ∏ j ∈ kept a u, (x j).value ξ := by
  simp_rw [put_value]
  exact kept_product _ _ _

theorem line_value (x : Book S G) (a : Shape q l) (ξ : X) :
    Line.value (put x a) ξ = ∏ j ∈ a.val, (x j).value ξ := by
  rw [Line.value,put_product,kept_all]

theorem root_value (a : Line S G q) (ξ : X) :
    Line.value (put (root a) (top q)) ξ = Line.value a ξ := by
  rw [line_value,Line.value]
  change ∏ j ∈ range q, (root a j).value ξ = _
  rw [← Fin.prod_univ_eq_prod_range (fun j => (root a j).value ξ)]
  exact prod_congr rfl fun i _ => by simp [root]

def blocks (n : ℕ) : Fin digit × Fin (digit^n) ≃ Fin (digit^(n+1)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,pow_succ'])

def child (x : Book S (G.power (Fin (digit^(n+1))))) :
    Book S (G.power (Fin (digit^n))) :=
  fun i => (x (parent i)).slice (blocks n) ⟨slot i,Nat.mod_lt i digit_pos⟩

theorem all_children (x : Book S (G.power (Fin (digit^(n+1))))) (A : SetOf) (ξ : X) :
    ∏ j ∈ children A, (child x j).value ξ = ∏ i ∈ A, (x i).value ξ := by
  apply descend_product
  intro i
  rw [← Pair.slice_product (x i) (blocks n) ξ]
  apply prod_congr rfl
  intro j _
  have u : (⟨slot (node i j.val),Nat.mod_lt _ digit_pos⟩ : Fin digit) = j :=
    Fin.ext (slot_node _ j.isLt)
  simp only [child,parent_node i j.isLt,u]

theorem divide (hq : 3 ≤ q) (hl : l < rounds q)
    (a : Shape q l) (u : Finset (Fin q)) (few : u.card ≤ q/digit) :
    ∃ r s : Shape q (l+1), ∀ (x : Book S (G.power (Fin (digit^(n+1))))) (ξ : X),
      ∏ i ∈ u, (put x a i).value ξ =
        Line.value (put (child x) r) ξ * Line.value (put (child x) s) ξ := by
  obtain ⟨r,s,d,e⟩ := subdivide hq hl a (kept_subset a u) ((kept_small a u).trans few)
  refine ⟨r,s,?_⟩
  intro x ξ
  rw [put_product,line_value,line_value,← prod_union d,e,all_children]
end Book
end
end Sharp.Abel.Shared

/-! # Final interpolation with arbitrary identity entries -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {q b k m : ℕ}
open Moment

attribute [local irreducible] tower

theorem select_times (a b v : Fin q → ℂ) (s : BitSet q) :
    select (fun i => a i * b i) v s = (∏ i ∈ s, a i) * select b v s := by
  have e : (∏ i ∈ s, a i) = ∏ i, if i∈s then a i else 1 := by rw [←prod_filter];simp
  rw [select,select,e,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i∈s <;> simp [h]

theorem select_hidden (H E : Fin q → ℂ) (z : BitSet q) :
    select (fun i => H i - E i) H z =
      ∑ s, if s ⊆ z then (-1:ℂ)^s.card * select E H s else 0 := by
  let b (i : Fin q) : ℂ := if i ∈ z then -1 else 0
  have k : select (fun i => H i - E i) H z = ∏ i, (b i * E i + H i) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i∈z <;> simp [b,h]; ring
  rw [k,select_add]
  apply sum_congr rfl
  intro s _
  rw [select_times]
  by_cases h : s ⊆ z
  · have l : (∏ i ∈ s, b i) = (-1:ℂ)^s.card :=
      (prod_congr rfl (fun i hi => show b i = -1 from ite_eq_left (h hi))).trans (prod_const _)
    rw [l,ite_eq_left h]
  · obtain ⟨i,hi,hz⟩ := not_subset.mp h
    rw [ite_eq_right h,prod_eq_zero hi (show b i = 0 from ite_eq_right hz),zero_mul]

theorem select_supported {a : Fin q → ℕ} {w : BitSet q → ℚ}
    (s : Supports m a w) {x : ℂ} (r : x^m = 1)
    (H E C : Fin q → ℂ) (u : ∀ i, C i = x^(a i) * (H i - E i)) (z : BitSet q) :
    (w z : ℂ) * select C H z = x * ((w z : ℂ) * select (fun i => H i - E i) H z) := by
  by_cases h : w z = 0
  · simp [h]
  have t : ∏ i ∈ z, x^(a i) = x := by
    rw [prod_pow_eq_pow_sum]
    calc
      _ = x^((∑ i ∈ z, a i) % m + m*((∑ i ∈ z, a i)/m)) :=
        congrArg (x ^ ·) (Nat.mod_add_div _ _).symm
      _ = x := by rw [pow_add,pow_mul,r,one_pow,mul_one,s z h,pow_one]
  rw [show C = fun i => x^(a i) * (H i - E i) from funext u,select_times,t,mul_left_comm]

theorem select_correction (w : BitSet q → ℚ) (H E : Fin q → ℂ) :
    ∑ z, (w z : ℂ) * select (fun i => H i - E i) H z =
      ∑ s, (correction w s : ℂ) * select E H s := by
  simp only [select_hidden,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [correction,total,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,Rat.cast_neg,
    Rat.cast_one,sum_mul]
  exact sum_congr rfl fun z _ => by by_cases h : s ⊆ z <;> simp [h,mul_assoc]

theorem select_heavy {w : BitSet q → ℚ} (h : Moments w) (H E : Fin q → ℂ) :
    ∑ s, (correction w s : ℂ) * select E H s =
      (∏ i, H i) + ∑ s : High q, (correction w s.val : ℂ) * select E H s.val := by
  let v (s : BitSet q) := (correction w s : ℂ) * select E H s
  have e (s : BitSet q) : v s =
      (if s = ∅ then ∏ i, H i else 0) + if cutoff q < s.card then v s else 0 := by
    by_cases a : cutoff q < s.card
    · have ne : s ≠ ∅ := fun e => by rw [e,card_empty] at a;omega
      simp [ne,a]
    · dsimp only [v]
      rw [h.light (le_of_not_gt a)]
      by_cases z : s=∅ <;> simp [z,a,select]
  have r := sum_subtype (F:=inferInstanceAs (Fintype (High q))) (heavy q) (fun i => Iff.rfl) v
  change (∑ s, v s) = (∏ i, H i) + ∑ s : High q, v s.val
  rw [←r,sum_congr rfl (fun i _ => e i),sum_add_distrib,heavy,sum_filter]
  simp

theorem select_terminal {a : Fin q → ℕ} {w : BitSet q → ℚ}
    (s : Supports m a w) (h : Moments w) {x : ℂ} (r : x^m = 1)
    (H E C : Fin q → ℂ) (u : ∀ i, C i = x^(a i) * (H i - E i)) :
    (∑ z, (w z : ℂ) * piece H E C ∅ z) +
    (∑ e : High q, -(correction w e.val : ℂ) * x * piece H E C e.val ∅) =
    x * ∏ i, H i := by
  simp only [piece_low,select_supported s r H E C u]
  rw [←mul_sum,select_correction,select_heavy h,mul_add,mul_sum,add_assoc]
  have k (e : High q) : -(correction w e.val : ℂ) * x * piece H E C e.val ∅ =
      -(x * ((correction w e.val : ℂ) * select E H e.val)) := by
    simp [piece,select]
    ring
  simp only [k,sum_neg_distrib,add_neg_cancel,add_zero]
end
end Sharp.Abel.Shared

/-! # Re-expanding only terms with few erasures -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {K : Type} {q b k : ℕ}
open Moment
variable {ζ : ℂ}

attribute [local irreducible] tower

def retained (z : Low q) := if z.1.card ≤ cutoff q ∧ z.2 ⊆ z.1 then z.2 else ∅

theorem retained_few (z : Low q) : (retained z).card ≤ q / digit := by
  rw [retained]
  split
  next h => exact (card_le_card h.2).trans h.1
  next => simp

def signLow (z : Low q) : ℂ :=
  if z.1.card ≤ cutoff q ∧ z.2 ⊆ z.1 then (-1)^(z.1 \ z.2).card else 0

theorem signLow_bound (z : Low q) (ζ : ℂ) (k : ℕ) : CWeak ζ k (signLow z) := by
  rw [signLow]
  split
  · exact ((CWeak.one (ζ:=ζ) (t:=0)).neg.pow _).mono (by rw [mul_zero];exact Nat.zero_le _)
  · exact .zero

theorem sdiff_prod (s t : BitSet q) :
    (∏ i ∈ tᶜ, if i∈s then (-1:ℂ) else 1) = (-1)^(s \ t).card := by
  have e : (tᶜ).filter (fun i => i ∈ s) = s \ t := by ext; simp [and_comm]
  rw [← prod_filter,e,prod_const]

theorem select_compl (C H : Fin q → ℂ) (t : BitSet q) :
    select C H tᶜ = (∏ i ∈ t, H i) * ∏ i ∈ tᶜ, C i := by
  rw [select,←prod_mul_prod_compl t]
  congr 1
  · exact prod_congr rfl fun _ h => ite_eq_right (notMem_compl.mpr h)
  · exact prod_congr rfl fun _ h => ite_eq_left h

theorem low_expand (K H E C : Fin q → ℂ) (u : ∀ i, C i = K i * (H i - E i))
    (s : BitSet q) :
    (if s.card ≤ cutoff q then select (fun i => K i * E i) C s else 0) =
      ∑ t : BitSet q, signLow (s,t) * (∏ i ∈ retained (s,t), K i) * piece H E C ∅ tᶜ := by
  by_cases h : s.card ≤ cutoff q
  swap
  · simp [signLow,h]
  rw [ite_eq_left h]
  let a i := if i∈s then K i * H i else 0
  let b i := (if i∈s then (-1:ℂ) else 1) * C i
  have e : select (fun i => K i * E i) C s = ∏ i, (a i + b i) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i∈s <;> simp [a,b,hi,u]; ring
  rw [e,Fintype.prod_add]
  apply sum_congr rfl
  intro t _

  by_cases ht : t ⊆ s
  · have ma : (∏ i ∈ t, a i) = (∏ i ∈ t, K i) * ∏ i ∈ t, H i := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun _ hi => ite_eq_left (ht hi)
    have mb : (∏ i ∈ tᶜ, b i) = (-1)^(s \ t).card * ∏ i ∈ tᶜ, C i := by
      dsimp only [b]
      rw [prod_mul_distrib,sdiff_prod]
    rw [ma,mb,piece_low,select_compl]
    simp [signLow,retained,h,ht]
    ring
  · obtain ⟨i,hi,ne⟩ := not_subset.mp ht
    rw [prod_eq_zero hi (show a i = 0 from ite_eq_right ne),zero_mul]
    simp [signLow,ht]

theorem high_expand (K H E C : Fin q → ℂ) (s : BitSet q) :
    select (fun i => K i * E i) C s =
      (∏ i ∈ s, K i) * piece H E C s univ := by
  rw [select_times]
  simp [piece,select]

theorem split_expand (K H E C : Fin q → ℂ) (u : ∀ i, C i = K i * (H i - E i)) :
    (∑ z : Low q, signLow z * (∏ i ∈ retained z, K i) * piece H E C ∅ z.2ᶜ) +
    (∑ e : High q, (∏ i ∈ e.val, K i) * piece H E C e.val univ) =
      (∏ i, K i) * ∏ i, H i := by
  have h : (∏ i, K i) * ∏ i, H i = ∏ i, (K i * E i + C i) := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [u]; ring
  rw [h,select_add,Fintype.sum_prod_type]
  let v (s : BitSet q) := (∏ i ∈ s, K i) * piece H E C s univ
  have r := sum_subtype (F:=inferInstanceAs (Fintype (High q))) (heavy q) (fun i => Iff.rfl) v

  dsimp only [v] at r
  rw [←r,heavy,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [← low_expand K H E C u s,←high_expand]
  by_cases g : s.card ≤ cutoff q
  · simp [g,not_lt.mpr g]
  · simp [g,lt_of_not_ge g]
end
end Sharp.Abel.Shared

/-! # Combining the splitting formula with two child sums -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {X Z J : Type} {q k : ℕ}
open Moment
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D} {ζ : ℂ}
attribute [local irreducible] tower

def Line.limit (a : Line S G q) (s : BitSet q) : Line S G q :=
  fun i => if i∈s then a i else .blank S G

theorem Line.limit_value (a : Line S G q) (s : BitSet q) (ξ : X) :
    Line.value (a.limit s) ξ = ∏ i ∈ s, (a i).value ξ := by
  have k (i) : (a.limit s i).value ξ = if i∈s then (a i).value ξ else 1 := by
    by_cases h : i ∈ s <;> simp [Line.limit,h]
  simp only [Line.value,k,←prod_filter]
  simp

theorem split_program (ζ : ℂ) (a : J → Line S G q) (child : Z → X → ℂ)
    (u v : J → Low q → Z)
    (h : ∀ j t ξ, (∏ i ∈ retained t, (a j i).value ξ) =
      child (u j t) ξ * child (v j t) ξ) :
    Nonempty (Program q ζ S G (fun j => Line.value (a j)) child) := by
  refine ⟨{
    line := a
    first := u
    second := v
    phases := fun j e => Line.limit (a j) e.val
    keep := fun t => t.2ᶜ
    extra := fun _ => univ
    alpha := signLow
    beta := fun _ => 1
    wa := fun t => signLow_bound t _ _
    wb := fun _ => .one
    eq := ?_}⟩
  intro j ξ H E C hC
  simp only [Line.limit_value,one_mul,←h]
  exact split_expand _ _ _ _ hC
end
end Sharp.Abel.Shared

/-! # The recursive program with shared child labels -/
namespace Sharp.Abel.Shared
set_option synthInstance.maxSize 320
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 100000
variable {X Z J : Type} {n q : ℕ}
open Moment
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D} {ζ : ℂ}
attribute [local irreducible] tower digit
open Branch
variable {l : ℕ}

def bookLine (x : J → Book S G) (i : Label J q l) := Book.put (x i.1) i.2

def bookValue (x : J → Book S G) (i : Label J q l) := Line.value (bookLine x i)

theorem next_program (hq : 3 ≤ q) (hl : l < rounds q)
    (ζ : ℂ) (x : J → Book S (G.power (Fin (digit^(n+1)))))
    (z : Z → Label J q l) :
    Nonempty (Program q ζ S (G.power (Fin (digit^(n+1))))
      (fun j => bookValue x (z j))
      (fun i : Label J q (l+1) => bookValue (fun j => (x j).child) i)) := by

  have h (j : Z) (t : Low q) := Book.divide (n:=n) (G:=G) (S:=S)
    hq hl (z j).2 (retained t) (retained_few t)
  choose u v euv using h

  exact split_program ζ (fun j => bookLine x (z j))
    (fun i : Label J q (l+1) => bookValue (fun j => Book.child (x j)) i)
    (fun j t => ((z j).1,u j t)) (fun j t => ((z j).1,v j t))
    (fun j t ξ => euv j t (x (z j).1) ξ)
end
end Sharp.Abel.Shared
