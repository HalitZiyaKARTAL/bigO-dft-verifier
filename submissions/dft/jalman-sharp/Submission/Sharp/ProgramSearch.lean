import Submission.Sharp.MomentFinal
import Submission.Sharp.ScheduleSearch
import Submission.Sharp.BranchSlots
import Submission.Sharp.UniformZCast

set_option autoImplicit false

set_option maxRecDepth 7200

/-! # Common integer bounds for the Gram matrix certificate -/
namespace Sharp.Uniform.Zed.Cert
open Finset Abel.Moment
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 500000
variable {I : Type} {n p b k m : ℕ}

/-- An integer represented in the rationals, of controlled magnitude. -/
structure Size (n : ℕ) (x : ℚ) : Prop where
  den : Den 1 x
  abs : |x| ≤ n

namespace Size
variable {x y : ℚ}

theorem grow (h : Size n x) (u : n ≤ m) : Size m x :=
  ⟨h.den,h.abs.trans (by exact_mod_cast u)⟩

theorem zero : Size n 0 := ⟨Den.zero _,by simp⟩

theorem one : Size 1 1 := ⟨Den.one _,by simp⟩

theorem neg (h : Size n x) : Size n (-x) := ⟨h.den.neg,by rw [abs_neg];exact h.abs⟩

theorem mul (h : Size n x) (k : Size m y) : Size (n*m) (x*y) := by
  refine ⟨by simpa using h.den.mul k.den,?_⟩
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul h.abs k.abs (abs_nonneg _) (Nat.cast_nonneg _)

theorem sum (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Size n (f i)) :
    Size (s.card*n) (∑ i ∈ s, f i) := by
  refine ⟨Den.sum _ _ (fun i v => (h i v).den),?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun i v => (h i v).abs).trans (by simp)

theorem prod (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Size n (f i)) :
    Size (n^s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s t ih =>
    rw [prod_insert t,card_insert_of_notMem t,pow_succ']
    exact (h _ (mem_insert_self ..)).mul (ih fun i v => h _ (mem_insert_of_mem v))

theorem pair (h : Size n x) :
    ∃ a b : Fin (n+1), x = (a.val:ℚ)-b.val := by
  obtain ⟨a,b,u⟩ := h.den
  rw [Nat.cast_one,one_mul] at u
  rcases Nat.le_total a b with t|t
  · have e : x = -((b-a:ℕ):ℚ) := by rw [Nat.cast_sub t,neg_sub,u]
    have k := h.abs
    rw [e,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at k
    have j : b-a ≤ n := by exact_mod_cast k
    exact ⟨⟨0,by omega⟩,⟨b-a,by omega⟩,by simpa using e⟩
  · have e : x = ((a-b:ℕ):ℚ) := by rw [Nat.cast_sub t,u]
    have k := h.abs
    rw [e,abs_of_nonneg (Nat.cast_nonneg _)] at k
    have j : a-b ≤ n := by exact_mod_cast k
    exact ⟨⟨a-b,by omega⟩,⟨0,by omega⟩,by simpa using e⟩
variable [Fintype I] [DecidableEq I] {A : Matrix I I ℚ}

theorem det (h : ∀ i j, Size n (A i j)) (u : Fintype.card I ≤ n) (p : 1 ≤ n) :
    Size (n^n*n^n) A.det := by
  rw [Matrix.det_apply']
  have t (σ : Equiv.Perm I) :
      Size 1 ((↑(Equiv.Perm.sign σ : ℤ) : ℚ)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
    · simpa [e] using one
    · simpa [e] using one.neg
  apply (sum univ (fun σ _ => (t σ).mul (prod univ (f:=fun i => A (σ i) i)
    (fun i _ => h _ _)))).grow
  rw [card_univ,card_univ,Fintype.card_perm,one_mul]
  have k := Nat.pow_le_pow_right p u
  exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left u _).trans k)) k

theorem adj (h : ∀ i j, Size n (A i j)) (u : Fintype.card I ≤ n) (p : 1 ≤ n)
    (i j : I) : Size (n^n*n^n) (A.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det ?_ u p
  intro x y
  rw [Matrix.updateRow_apply,Pi.single_apply]
  split_ifs
  · exact one.grow p
  · exact zero
  · exact h _ _
end Size
end
end Sharp.Uniform.Zed.Cert

/-! # A single positive denominator and a bounded signed numerator per row -/
namespace Sharp.Uniform.Zed.Cert
open Finset Abel.Moment
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 500000
variable {n p q b d m : ℕ}

def cap (q : ℕ) := 2^(2^(4*q))
abbrev Code (q : ℕ) := Fin (cap q + 1)

theorem fit (hq : 1 ≤ q) :
    2^q*(2^q*((2^q)^(2^q)*(2^q)^(2^q))) ≤ cap q := by
  have a : q ≤ 2^(q+q) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have b : q*2^q ≤ 2^(q+q) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  unfold cap
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (show q+q+2 ≤ 4*q by omega))
  rw [pow_add _ (q+q) 2]
  omega

theorem size_sign (S z : BitSet q) : Size 1 (sign S z) := by
  unfold sign
  apply (Size.prod z (n:=1) (f:=spin S) ?_).grow (by simp)
  intro i _
  rw [spin]
  split
  · exact Size.one.neg
  · exact Size.one

theorem size_selected (a : Seed q m) (z : BitSet q) (i : Row q) :
    Size 1 (selected a z i) := by
  rw [selected,Matrix.of_apply]
  split
  · exact size_sign _ _
  · exact Size.zero

theorem size_gram (a : Seed q m) (i j : Row q) :
    Size (2^q) (gram a i j) := by
  rw [gram,Matrix.mul_apply]
  apply (Size.sum univ (fun z _ => (size_sign i.val z).mul (size_selected a z j))).grow
  simp

theorem scaled {a : Seed q m} (unit : IsUnit (gram a)) (z : BitSet q) :
    (gram a).det * coeff a z =
      ∑ i : Row q, ∑ j : Row q, selected a z j * (gram a).adjugate j i := by
  have v := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  simp only [coeff,lift,Matrix.mul_apply,Matrix.inv_def,Ring.inverse_eq_inv,
    Matrix.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  field_simp

theorem size_scaled (hq : 1 ≤ q) {a : Seed q m} (unit : IsUnit (gram a)) (z : BitSet q) :
    Size (cap q) ((gram a).det * coeff a z) := by
  rw [scaled unit]
  have h := Size.adj (size_gram a) (row_full q) (Nat.one_le_pow _ _ (by decide))
  apply (Size.sum univ (fun i _ => Size.sum univ
    (fun j _ => (size_selected a z j).mul (h j i)))).grow
  rw [card_univ,one_mul]
  exact (Nat.mul_le_mul (row_full q) (Nat.mul_le_mul_right _ (row_full q))).trans (fit hq)

theorem common_aux {x : ℚ} (h : Size n x) (p : 0 < x) :
    ∃ d : Fin (n+1), 0 < d.val ∧ x = d.val := by
  obtain ⟨u,v,t⟩ := h.pair
  have u' := u.isLt
  have g := sub_pos.mp (t ▸ p : 0 < (u.val : ℚ) - v.val)
  have e : v.val < u.val := by exact_mod_cast g
  exact ⟨⟨u.val-v.val,by omega⟩,by dsimp;omega,by dsimp;rw [Nat.cast_sub e.le,t]⟩

theorem common (hq : 1 ≤ q) {a : Seed q m} (unit : IsUnit (gram a)) :
    ∃ d : Code q, 0 < d.val ∧ ∀ z, Size (cap q) ((d.val:ℚ)*coeff a z) := by
  have h := Size.det (size_gram a) (row_full q) (Nat.one_le_pow _ _ (by decide))
  have g := h.grow ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^q)).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^q)).trans (fit hq)))
  have v := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  rcases lt_or_gt_of_ne v with e|e
  · obtain ⟨d,p,t⟩ := common_aux g.neg (neg_pos.mpr e)
    exact ⟨d,p,fun z => by rw [←t,neg_mul]; exact (size_scaled hq unit z).neg⟩
  · obtain ⟨d,p,t⟩ := common_aux g e
    exact ⟨d,p,fun z => by rw [←t]; exact size_scaled hq unit z⟩
end
end Sharp.Uniform.Zed.Cert

/-! # Finite search space for the last-level interpolation -/
namespace Sharp.Uniform.Zed.Cert
open Finset Abel.Moment
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 500000
variable {p q b d m : ℕ}

abbrev Data (q m : ℕ) := (Fin q → Fin m) × Code q × (BitSet q → Code q × Code q)

def residue (a : Data q m) (i : Fin q) := (a.1 i).val
def den (a : Data q m) := a.2.1.val

def weight (a : Data q m) (z : BitSet q) : ℚ :=
  (((a.2.2 z).1.val:ℚ) - (a.2.2 z).2.val) / den a

def Good (a : Data q m) := 0 < den a ∧ Supports m (residue a) (weight a) ∧ Moments (weight a)

theorem exists_good (hq : 128 ≤ q) (pos : 2 ≤ m) (small : m ≤ 2^(q/4)) :
    ∃ a : Data q m, Good a := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : Fact (1<m) := ⟨pos⟩
  obtain ⟨a,u⟩ := gram_exists hq small
  obtain ⟨d,p,w⟩ := common (by omega) u
  choose s t st using fun z => (w z).pair
  let b : Data q m := (fun i => ⟨(a i).val,ZMod.val_lt _⟩,d,fun z => (s z,t z))
  have e : weight b = coeff a := by
    funext z
    change ((s z).val - ((t z).val:ℚ)) / (d.val:ℚ) = coeff a z
    rw [←st,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr p.ne')]
  refine ⟨b,p,?_,e.symm ▸ (coeff_matches u).moments⟩
  rw [e]
  intro z hz
  have y : ∑ i ∈ z, a i = 1 := coeff_support hz
  change (∑ i ∈ z, (a i).val) % m = 1
  rw [← ZMod.val_natCast,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val,y,ZMod.val_one]

attribute [local irreducible] tower

theorem height (a : Data q m) (z : BitSet q) :
    Weak (tower 32 (q+2)) (weight a z) := by
  have f (r : Code q) : Weak (2^(4*q)) (r.val:ℚ) := Weak.nat (Nat.le_of_lt_succ r.isLt)
  have u : q ≤ tower 0 (q+2) := (Nat.le_add_right ..).trans (tower.input _ _)
  have v : 4*q ≤ tower 6 (q+2) := tower.mul' (tower.const 4 _) u
  have y : 2^(4*q) ≤ tower 7 (q+2) := by
    rw [show 7 = 6+1 from rfl,tower_succ]
    exact Nat.pow_le_pow_right (by decide) v
  have r := tower.add' (tower.add' (tower.add y y) (tower.const 1 (q+2))) y
  exact (((f (a.2.2 z).1).sub (f (a.2.2 z).2)).div (f a.2.1)).mono
    (r.trans (tower.depth _ (by decide)))
end
end Sharp.Uniform.Zed.Cert

/-! # The setup budget covers the search and all masks of leaf numbers -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {q m l k n : ι → ℕ}

open Abel.Shared (rounds digit)
open Abel.Shared.Branch (rounds_bound)
open Cert (cap)

structure Allow (b : Bench mode ι) (q : ι → ℕ) : Prop where
  word : b.PolyWord q
  big : ∀ i, 128 ≤ q i
  limit : Small b.size fun i => 2^(2^(128*q i))

namespace Allow
variable (h : Allow b q)

include h

theorem via (e : c.PolyReads b f) : Allow c (fun j => q (f j)) :=
  ⟨draw e h.word,fun _ => h.big _,(h.limit.reindex _).trans e.size⟩

theorem single {v : ι → ℕ} (a : ∀ i, v i ≤ 128*q i) :
    Small b.size (fun i => 2^v i) :=
  h.limit.mono fun i => (Nat.pow_le_pow_right (by decide) (a i)).trans Nat.lt_two_pow_self.le

theorem double {v : ι → ℕ} (a : ∀ i, v i ≤ 128*q i) :
    Small b.size (fun i => 2^(2^v i)) :=
  h.limit.mono fun i => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (a i))

theorem bits : Small b.size (fun i => 2^q i) := h.single (fun _ => by omega)

theorem cap_word : b.PolyWord (fun i => cap (q i)) :=
  powerPoly (.wc 2) (powerPoly (.wc 2) ((WordIn.wc 4).mul h.word)
    (h.single (fun _ => by omega))) (h.double (fun _ => by omega))

theorem arrays (u : ∀ i, m i ≤ 2^(q i / 4)) :
    Small b.size (fun i => m i ^ q i) := by
  apply (h.double (v:=fun i => q i+q i) (fun _ => by omega)).mono
  intro i
  apply (Nat.pow_le_pow_left ((u i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_self _ _))) _).trans
  rw [←pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)

theorem table : Small b.size (fun i => ((cap (q i)+1)*(cap (q i)+1))^(2^q i)) := by
  apply (h.double (v:=fun i => 4*q i+2+q i) (fun i => by have := h.big i;omega)).mono
  intro i
  have p : 1 ≤ cap (q i) := Nat.one_le_pow _ _ (by decide)
  have a : cap (q i)+1 ≤ 2^(2^(4*q i+1)) := by
    rw [pow_succ (2:ℕ) (4*q i),mul_two,pow_add]
    have e : 2 ≤ cap (q i) := Nat.one_lt_two_pow (by positivity)
    exact (show cap (q i)+1 ≤ 2 * cap (q i) from by omega).trans (Nat.mul_le_mul_right _ e)
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul a a) _).trans
  rw [←pow_add,←pow_mul,←mul_two,←pow_succ,←pow_add]

theorem by_depth (u : ∀ i, l i ≤ q i) :
    Small b.size (fun i => 2^(q i*digit^(l i))) := by
  apply (h.double (v:=fun i => q i + 32*l i) (fun i => by have := u i;omega)).mono
  intro i
  rw [pow_add, pow_mul _ 32]
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul_right _ (@Nat.lt_two_pow_self (q i)).le)

theorem power (y : b.PolyWord l) (u : ∀ i, l i ≤ q i) :
    b.PolyWord (fun i => digit^(l i)) := by
  apply powerPoly (.wc digit) y
  unfold digit
  simp_rw [←pow_mul]
  exact h.single (fun i => by have := u i;omega)

theorem rounds_word : b.PolyWord (fun i => rounds (q i)) := by
  have w : Pred (Space.fin h.word)
      (fun i j => 2^j.val ≤ q i ∧ q i < 2^(j.val+1)) := by
    constructor
    intro κ c f e j a
    have p : c.PolyWord fun i => (j i).val := a
    have v := h.via e
    have lo := powerPoly (.wc 2) p (v.single (fun i => by have := (j i).isLt;omega))
    have hi := powerPoly (.wc 2) (p.add (.wc 1))
      (v.single (fun i => by have := (j i).isLt;omega))
    exact (Decides.le lo v.word).both (Decides.lt v.word hi)
  have r (i) : q i ≠ 0 := by have := h.big i;omega
  let u (i : ι) : Fin (q i) := ⟨(q i).log2,(Nat.log2_lt (r i)).mpr Nat.lt_two_pow_self⟩
  have p : b.PolyWord fun i => (u i).val := by
    refine w.find (u:=u) (fun i => ⟨Nat.log2_self_le (r i),Nat.lt_log2_self⟩) ?_
    intro i y a
    apply Fin.ext
    have k := (Nat.log2_lt (r i)).mpr a.2
    have j := mt (Nat.log2_lt (n:=q i) (k:=y.val) (r i)).mp (not_lt.mpr a.1)
    change y.val = (q i).log2
    omega
  exact p.add (.wc 1)

theorem rounds_le (i) : rounds (q i) ≤ q i :=
  (Nat.le_succ _).trans (rounds_bound (by have := h.big i;omega))
end Allow
end
end Sharp.Uniform.Zed

/-! # Access to the complete table of rational interpolation weights -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 90000
set_option synthInstance.maxSize 420
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {q m : ι → ℕ}

open TinySearch (At)

namespace Cert
structure Scope (b : Bench mode ι) (q m : ι → ℕ)  : Prop extends Allow b q where
  ord : b.PolyWord m
  pos : ∀ i, 2 ≤ m i
  small : ∀ i, m i ≤ 2^(q i/4)

namespace Scope
variable (t : Scope b q m)

include t in
theorem via (e : c.PolyReads b f) : Scope c (fun j => q (f j)) (fun j => m (f j)) :=
  ⟨t.toAllow.via e,draw e t.ord,fun _ => t.pos _,fun _ => t.small _⟩

def codes : Space b (fun i => Code (q i)) := Space.fin (t.cap_word.add (.wc 1))

def sets : Space b (fun i => BitSet (q i)) := (Space.fin t.word).sets t.bits

def labels : Space b (fun i => Data (q i) (m i)) :=
  ((Space.fin t.word).arr (Space.fin t.ord) (t.arrays t.small)).prod
    (t.codes.prod (t.sets.arr (t.codes.prod t.codes) t.table))
end Scope

variable {t : Scope b q m} {a : ∀ i, Data (q i) (m i)}

abbrev Ready (t : Scope b q m) (a : ∀ i, Data (q i) (m i)) := At t.labels a

namespace Ready

theorem via (h : Ready t a) (e : c.PolyReads b f) :
    Ready (t.via e) (fun j => a (f j)) :=
  TinySearch.At.via h e

theorem den_word (h : Ready t a) : b.PolyWord fun i => den (a i) :=
  h.right.left.word

theorem res_word (h : Ready t a) {u : ∀ i, Fin (q i)}
    (v : b.PolyWord fun i => (u i).val) :
    b.PolyWord (fun i => residue (a i) (u i)) :=
  (h.left.read (u:=u) ⟨v⟩).word

theorem part (h : Ready t a) {z : ∀ i, BitSet (q i)} (v : Mask (Space.fin t.word) z) :
    At (t.codes.prod t.codes) (fun i => (a i).2.2 (z i)) :=
  h.right.right.read (u:=z) ⟨v.rank t.bits⟩

theorem value (h : Ready t a) (d : ∀ i, 0 < den (a i)) {z : ∀ i, BitSet (q i)}
    (v : Mask (Space.fin t.word) z) : Weight b (fun i => weight (a i) (z i)) :=
  Weight.pair (h.part v).left.word (h.part v).right.word h.den_word d

theorem count (h : Ready t a) {z : ∀ i, BitSet (q i)} (v : Mask (Space.fin t.word) z) :
    b.PolyWord fun i => ∑ u ∈ z i, residue (a i) u := by
  let s := Space.fin t.word
  let w i u := if u ∈ z i then residue (a i) u else 0
  refine (s.sum (v:=w) (iteN (Pred.scan v)
    ((Ready.via h s.base).res_word (u:=Sigma.snd) s.token) (.wc 0))).congr ?_
  intro i
  simp [w]

theorem total_weight (h : Ready t a) (d : ∀ i, 0 < den (a i))
    {z : ∀ i, BitSet (q i)} (v : Mask (Space.fin t.word) z) :
    Weight b (fun i => total (weight (a i)) (z i)) := by
  let f i (u : BitSet (q i)) := if z i ⊆ u then weight (a i) u else 0
  refine Weight.sum t.sets (v:=f) ?_ h.den_word d ?_
  · have w := Ready.via h t.sets.base
    have p : Mask (Space.fin (t.via t.sets.base).word) Sigma.snd :=
      Mask.fromRank (cap:=(t.via t.sets.base).bits) t.sets.token
    have test := Decides.eq ((v.via t.sets.base).diff p).card (.wc 0)
    have ok : t.sets.scan.Decides (fun j => z j.1 ⊆ j.2) := test.of_iff fun j => by
      rw [card_eq_zero,sdiff_eq_empty_iff_subset]
    exact Weight.branch ok (w.value (fun _ => d _) p) Weight.zero
  · intro i u
    unfold f
    split
    · exact ⟨_,_,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (d i).ne')⟩
    · exact Den.zero _
end Ready
end Cert
end
end Sharp.Uniform.Zed

/-! # Polynomial setup search for a suitable moment certificate -/
namespace Sharp.Uniform.Zed
open Finset Abel.Moment
open OAI.PowerSaving RAM Ty Bench
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1500
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ} {q m n : ι → ℕ}

open TinySearch (pick)

theorem parity_weight (w : b.PolyWord n) : Weight b (fun i => (-1:ℚ)^n i) := by
  have d := Decides.eq (w.residue (.wc 2)) (.wc 0)
  refine (Weight.branch d Weight.one Weight.one.neg).congr ?_
  intro i
  have u := Nat.mod_add_div (n i) 2
  conv_rhs => rw [←u,pow_add,pow_mul]
  have a := Nat.mod_lt (n i) (by decide : 0 < 2)
  split
  · next h => simp [h]
  · next h => simp [show n i % 2 = 1 by omega]

namespace Cert
variable {t : Scope b q m} {a : ∀ i, Data (q i) (m i)}

namespace Ready
variable (h : Ready t a) (p : ∀ i, 0 < den (a i))

include h p

theorem support : b.Decides (fun i => Supports (m i) (residue (a i)) (weight (a i))) := by
  refine Pred.all (x:=t.sets) (P:=fun i z =>
    weight (a i) z ≠ 0 → (∑ v ∈ z, residue (a i) v) % m i = 1) ?_
  constructor
  intro κ c f e z w
  have v : Mask (Space.fin (t.via e).word) z := Mask.fromRank (cap:=(t.via e).bits) w
  have g := Ready.via h e
  have a := (g.value (fun _ => p _) v).isZero
  have r := Decides.eq ((g.count v).residue (draw e t.ord)) (.wc 1)
  exact (a.neg.both r.neg).neg.of_iff fun _ => by tauto

theorem moments : b.Decides (fun i => Moments (weight (a i))) := by
  refine Pred.all (x:=t.sets) (P:=fun i z => z.card ≤ cutoff (q i) →
    total (weight (a i)) z = if z = ∅ then 1 else 0) ?_
  constructor
  intro κ c f e z w
  have v : Mask (Space.fin (t.via e).word) z := Mask.fromRank (cap:=(t.via e).bits) w
  have g := Ready.via h e
  have d : c.Decides (fun i => z i = ∅) :=
    (Decides.eq v.card (.wc 0)).of_iff fun _ => card_eq_zero.symm
  have a := (g.total_weight (fun _ => p _) v).eq (Weight.branch d Weight.one Weight.zero)
  have u := Decides.le v.card ((draw e t.word).div (.wc (2^32)))
  exact (u.both a.neg).neg.of_iff fun _ => by unfold cutoff;tauto

theorem correction_weight {z : ∀ i, BitSet (q i)} (v : Mask (Space.fin t.word) z) :
    Weight b (fun i => correction (weight (a i)) (z i)) :=
  (h.total_weight p v).mul (parity_weight v.card)
end Ready

theorem search (t : Scope b q m) :
    ∃ a : ∀ i, Data (q i) (m i), Ready t a ∧ ∀ i, Good (a i) := by
  have d : Pred t.labels (fun _ a => 0 < den a) := by
    constructor
    intro κ c f e u w
    exact Decides.lt (.wc 0) (Ready.den_word (t:=t.via e) (a:=u) ⟨w⟩)
  have v : Pred d.sub (fun _ a => Good a.val) := by
    constructor
    intro κ c f e u w
    have g : Ready (t.via e) (fun i => (u i).val) := ⟨d.forget.get e u w⟩
    have p i : 0 < den (u i).val := (u i).property
    exact ((g.support p).both (g.moments p)).of_iff fun i => by
      simp only [Good,p i,true_and]
  have e i : ∃ a : {a : Data (q i) (m i) // 0 < den a}, Good a.val := by
    obtain ⟨a,u⟩ := exists_good (t.big i) (t.pos i) (t.small i)
    exact ⟨⟨a,u.1⟩,u⟩
  obtain ⟨a,u,w⟩ := pick v e
  exact ⟨fun i => (a i).val,⟨d.forget.get (PolyReads.along b id) a u.word⟩,w⟩
end Cert
end
end Sharp.Uniform.Zed
