import Submission.Sharp.ScheduleMark
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NoncommProd

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # An elementary concentration estimate for a uniformly random control
Irrespective of the computation, the mass of a test is measured over
all labels. The threshold grows linearly in the depth. -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
open Real

def score (S p : Finset I) : ℝ := (S ∩ p).card
def dev (S p : Finset I) : ℝ := 2*score S p - S.card
def window (d n : ℕ) : ℝ := 16*((d:ℝ)+1)*√(n:ℝ)
def rent (d : ℕ) : ℝ := (1/1024:ℝ)^(d+1)

theorem rent_pos (d : ℕ) : 0 < rent d := by unfold rent; positivity

theorem rent_le (d : ℕ) : rent d ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem rent_step (d : ℕ) : rent (d+1) = rent d/1024 := by
  rw [rent,rent,pow_succ]
  ring
omit [Fintype I] in
theorem moment_pair (A p : Finset I) {i : I} (h : i ∉ A) (u : i ∉ p) (t : ℝ) :
    exp (t*dev (insert i A) p) + exp (t*dev (insert i A) (insert i p)) =
    2*cosh t * exp (t*dev A p) := by
  have e : i ∉ A ∩ p := by simp [h]
  have lo : t*dev (insert i A) p = -t + t*dev A p := by
    rw [dev,dev,score,score,insert_inter_of_notMem u,card_insert_of_notMem h]
    push_cast
    ring
  have hi : t*dev (insert i A) (insert i p) = t + t*dev A p := by
    rw [dev,dev,score,score,insert_inter_of_mem (mem_insert_self ..),
      inter_insert_of_notMem h,card_insert_of_notMem h,card_insert_of_notMem e]
    push_cast
    ring
  rw [lo,hi,exp_add,exp_add t,cosh_eq]
  ring
omit [Fintype I] in
theorem moment_set (S A : Finset I) (t : ℝ) :
    ∑ p ∈ A.powerset, exp (t*dev (S ∩ A) p) =
      2^A.card * (cosh t)^(S ∩ A).card := by
  induction A using Finset.induction_on with
  | empty => simp [dev,score]
  | @insert i A no ih =>
    have h : i ∉ S ∩ A := by simp [no]
    rw [sum_powerset_insert no,← sum_add_distrib,card_insert_of_notMem no]
    by_cases a : i ∈ S
    · rw [inter_insert_of_mem a,card_insert_of_notMem h]
      have u (p : Finset I) (hp : p ∈ A.powerset) : i ∉ p :=
        fun e => no (mem_powerset.mp hp e)
      rw [sum_congr rfl (fun p hp => moment_pair _ p h (u p hp) t),
        ← mul_sum,ih,pow_succ,pow_succ]
      ring
    · rw [inter_insert_of_notMem a]
      have u (p : Finset I) : dev (S ∩ A) (insert i p) = dev (S ∩ A) p := by
        rw [dev,dev,score,score,inter_insert_of_notMem h]
      simp_rw [u]
      rw [sum_add_distrib,ih,pow_succ]
      ring

theorem moment_le (S : Finset I) (t : ℝ) :
    ∑ p : Finset I, exp (t*dev S p) ≤ Fintype.card (Finset I) * exp (S.card * (t^2/2)) := by
  have e := moment_set S univ t
  rw [powerset_univ,inter_univ,card_univ] at e
  rw [e,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq t) _) (by positivity)

def bad (d : ℕ) (S : Finset I) : Finset (Finset I) :=
  univ.filter fun p => window d S.card < |dev S p|

theorem not_bad {S p : Finset I} (h : p ∉ bad d S) :
    |dev S p| ≤ window d S.card := by simpa [bad] using h

theorem bad_diff {S p q : Finset I} (u : p ∉ bad d S) (v : q ∉ bad d S) :
    score S p - score S q ≤ window d S.card := by
  have a := (abs_le.mp (not_bad u)).2
  have b := (abs_le.mp (not_bad v)).1
  unfold dev at a b
  linarith

theorem total_score (S : Finset I) (p : 0 < S.card) :
    (∑ x : Finset I, (exp ((4/√(S.card:ℝ))*dev S x) + exp ((-(4/√(S.card:ℝ)))*dev S x))) ≤
    2 * Fintype.card (Finset I) * exp 8 := by
  have e : (S.card:ℝ) * ((4/√(S.card:ℝ))^2/2) = 8 := by
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
    norm_num
  have a := moment_le S (4/√(S.card:ℝ))
  have b := moment_le S (-(4/√(S.card:ℝ)))
  rw [even_two.neg_pow] at b
  rw [e] at a b
  rw [sum_add_distrib]
  exact (add_le_add a b).trans (le_of_eq (by ring))

theorem bad_score (S : Finset I) (p : 0 < S.card) {x : Finset I} (h : x ∈ bad d S) :
    exp (64*((d:ℝ)+1)) ≤
      exp ((4/√(S.card:ℝ))*dev S x) + exp ((-(4/√(S.card:ℝ)))*dev S x) := by
  have w := (mem_filter.mp h).2.le
  have z : 64*((d:ℝ)+1) ≤ 4/√(S.card:ℝ)*|dev S x| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
    rw [window]
    field_simp
    norm_num
  by_cases r : 0 ≤ dev S x
  · rw [abs_of_nonneg r] at z
    exact (exp_le_exp.mpr z).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_neg (lt_of_not_ge r),mul_neg,← neg_mul] at z
  exact (exp_le_exp.mpr z).trans (le_add_of_nonneg_left (exp_pos _).le)
end
end Sharp.Schedule

/-! # Loading the two tests into one retained port -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
open Real

theorem rent_bound (d : ℕ) :
    4*exp 8 ≤ exp (64*((d:ℝ)+1)) * rent d ^ 4 := by
  have a : (2:ℝ)^(40*(d+1)+2) ≤ exp (64*((d:ℝ)+1)-8) := by
    apply (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _).trans
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have b : (2:ℝ)^(40*(d+1)+2) = 4*(1024^((d+1)*4)) := by
    rw [pow_add,mul_comm (d+1) 4,show 40*(d+1) = 10*(4*(d+1)) by ring,pow_mul]
    norm_num
    ring
  rw [b,exp_sub,le_div_iff₀ (exp_pos _)] at a
  rw [rent,← pow_mul,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [a]

theorem bad_card (S : Finset I) (d : ℕ) :
    2*((bad d S).card:ℝ) ≤ Fintype.card (Finset I) * rent d ^ 4 := by
  by_cases p : 0 < S.card
  · have h := sum_le_sum (s:=bad d S) (fun x h => bad_score S p (x:=x) h)
    rw [sum_const,nsmul_eq_mul] at h
    have u := h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by positivity)).trans (total_score S p))
    have v := mul_le_mul_of_nonneg_left (rent_bound d)
      (show (0:ℝ) ≤ Fintype.card (Finset I) by positivity)
    apply le_of_mul_le_mul_right _ (exp_pos (64*((d:ℝ)+1)))
    linarith only [u,v]
  have e : S=∅ := card_eq_zero.mp (by omega)
  subst S
  simp [bad,dev,score,window]
  positivity

def test (d : ℕ) (H P : Finset I) : Port (Finset I) where
  live := bad d H ∪ bad d P
  rent := rent d
  nonneg := (rent_pos d).le
  le := rent_le d
  rare := by
    have u : (((bad d H) ∪ bad d P).card:ℝ) ≤ (bad d H).card + ((bad d P).card:ℝ) := by
      exact_mod_cast card_union_le (bad d H) (bad d P)
    linarith only [u,bad_card H d,bad_card P d]

theorem test_diff {H P p q : Finset I} (hp : p ∉ (test d H P).live)
    (hq : q ∉ (test d H P).live) :
    score H p - score H q ≤ window d H.card ∧ score P p - score P q ≤ window d P.card := by
  rw [test] at hp hq
  exact ⟨bad_diff (fun a => hp (mem_union_left _ a)) (fun a => hq (mem_union_left _ a)),
    bad_diff (fun a => hp (mem_union_right _ a)) (fun a => hq (mem_union_right _ a))⟩
end
end Sharp.Schedule

/-! # Charging work to changes of enclosing controls
Weights of any untouched controls cancel out at both ends of a record.
For a succession of records the weight differences telescope. -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
variable {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def FixedOff (S x y : Finset I) := ∀ i ∉ S, i ∈ x ↔ i ∈ y

namespace FixedOff
variable {S T x y z : Finset I}

omit [Fintype I] [DecidableEq I] in
theorem trans (u : FixedOff S x y) (v : FixedOff S y z) : FixedOff S x z :=
  fun i hi => (u i hi).trans (v i hi)
omit [Fintype I] [DecidableEq I] in
theorem mono (u : FixedOff S x y) (sub : S ⊆ T) : FixedOff T x y :=
  fun i hi => u i (fun a => hi (sub a))
omit [Fintype I] in
theorem frozen (u : FixedOff S x y) (dis : Disjoint S T) : score T x = score T y := by
  have e : T ∩ x = T ∩ y := by
    ext i
    by_cases hi : i ∈ T
    · simp only [mem_inter,hi,true_and,u i (fun a => disjoint_left.mp dis a hi)]
    · simp [hi]
  rw [score,score,e]
end FixedOff

omit [Fintype I] in
theorem score_union {S H : Finset I} (dis : Disjoint S H) (p : Finset I) :
    score (S ∪ H) p = score S p + score H p := by
  have e : Disjoint (S ∩ p) (H ∩ p) := dis.mono inter_subset_left inter_subset_left
  rw [score,score,score,union_inter_distrib_right,card_union_of_disjoint e,Nat.cast_add]
omit [Fintype I] in
theorem larger_diff {S D H x y : Finset I}
    (u : FixedOff (S ∪ D) x y) (sub : S ⊆ H) (dis : Disjoint D H) :
    score S x - score S y = score H x - score H y := by
  have dd : Disjoint (S ∪ D) (H \ S) :=
    disjoint_union_left.mpr ⟨disjoint_sdiff,dis.mono_right sdiff_subset⟩
  have g (p : Finset I) : score H p = score S p + score (H \ S) p :=
    (congrArg (fun K => score K p) (union_sdiff_of_subset sub).symm).trans
      (score_union disjoint_sdiff p)
  rw [g x,g y,u.frozen dd]
  ring

namespace Paths

def Scope (a : Paths (Finset I) k) (S : Finset I) :=
  Each a (fun y x _ => FixedOff S y x)

def Meter (a : Paths (Finset I) k) (H : Finset I) (c : ℝ) :=
  Each a (fun y x p => (p:ℝ) ≤ c + 512 * (score H y - score H x))
variable {a b : Paths (Finset I) k} {S H D : Finset I} {p q : ℝ}

omit [DecidableEq I] in
theorem Scope.join (u : Scope a S) (v : Scope b S) : Scope (join a b) S :=
  Each.join u v (fun _ _ _ _ _ x y => FixedOff.trans x y)
omit [DecidableEq I] in
theorem Scope.mono (u : Scope a S) (sub : S ⊆ H) : Scope a H :=
  Each.imp u (fun _ _ _ x => FixedOff.mono x sub)

theorem Meter.join (u : Meter a H p) (v : Meter b H q) : Meter (join a b) H (p+q) := by
  unfold Meter
  refine Each.join u v ?_
  intro y z x i j f g
  simp only [Nat.cast_add]
  linarith

theorem Meter.mono (u : Meter a H p) (le : p ≤ q) : Meter a H q :=
  Each.imp u (fun _ _ _ x => le_trans x (add_le_add_left le _))

theorem Meter.lift (u : Meter a S p) (v : Scope a (S ∪ D)) (sub : S ⊆ H)
    (dis : Disjoint D H) : Meter a H p := by
  intro t ht y x nz
  rw [← larger_diff (v _ ht _ _ nz) sub dis]
  exact u _ ht _ _ nz

theorem meter_frozen (u : Bound a p) (v : Scope a D) (dis : Disjoint D H) :
    Meter a H p := by
  intro t ht y x nz
  rw [(v t ht y x nz).frozen dis,sub_self,mul_zero,add_zero]
  exact u _ ht _ _ nz
end Paths

namespace Net
open Paths
variable {P : Net (Finset I) k} {S H D : Finset I} {p : ℝ}

theorem bracket_scope (u : P.direct.Scope D) (s : Port (Finset I)) :
    (P.bracket s).direct.Scope D :=
  bracket_each (fun t ht y x nz _ _ => u t ht y x nz)

theorem bracket_meter (u : P.direct.Meter (H ∪ S) p) (dis : Disjoint H S) :
    (P.bracket (test d H S)).direct.Meter H (p + 512 * window d S.card) := by
  apply bracket_each
  intro t ht y x nz a b
  have e := u t ht y x nz
  dsimp only at e
  rw [score_union dis,score_union dis] at e
  linarith only [e,(test_diff a b).2]

theorem bracket_full (u : P.direct.Meter (H ∪ S) p) (dis : Disjoint H S) :
    (P.bracket (test d H S)).direct.Bound
      (p + 512 * window d S.card + 512 * window d H.card) := by
  apply bracket_each
  intro t ht y x nz a b
  have e := u t ht y x nz
  dsimp only at e
  rw [score_union dis,score_union dis] at e
  linarith only [e,(test_diff a b).1,(test_diff a b).2]
end Net
end
end Sharp.Schedule

/-! # Elementary control operations
A signed stationary branch, a negative insertion, and a complement. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

inductive Kind where
 | stay | rise | invertBit

namespace Bit
open Kind

def toggle (i : I) (p : Finset I) := if i ∈ p then p.erase i else insert i p

def prev (i : I) (a : Kind) (p : Finset I) : Finset I := match a with
  | stay => p
  | rise => p.erase i
  | invertBit => toggle i p

def wt (i : I) (a : Kind) (p : Finset I) : ℚ := match a with
  | stay => if i ∈ p then 1 else -1
  | rise => if i ∈ p then -1 else 0
  | invertBit => 1

def op (i : I) (a : Kind) : Mat (Finset I) :=
  Matrix.of fun p q => if prev i a p = q then wt i a p else 0
omit [Fintype I] in
theorem ne_iff {i : I} {a : Kind} {p q : Finset I} :
    op i a p q ≠ 0 ↔ prev i a p = q ∧ wt i a p ≠ 0 := by
  simp [op]
omit [Fintype I] in
theorem twice (i : I) (p : Finset I) : toggle i (toggle i p) = p := by
  by_cases h : i ∈ p
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h]
omit [Fintype I] in
theorem fixed {i j : I} (ne : j ≠ i) (a : Kind) (p : Finset I) :
    j ∈ prev i a p ↔ j ∈ p := by
  cases a <;> simp [prev,toggle,ne]
  split <;> simp [ne]
omit [Fintype I] in
theorem on_bit (i : I) (a : Kind) (p : Finset I) :
    i ∈ prev i a p ↔ match a with
    | stay => i ∈ p
    | rise => False
    | invertBit => i ∉ p := by
  cases a <;> simp [prev,toggle]
  split <;> simp_all
omit [Fintype I] in
theorem commute_prev {i j : I} (ne : i ≠ j) (a b : Kind) (p : Finset I) :
    prev i a (prev j b p) = prev j b (prev i a p) := by
  ext u
  by_cases l : u = i
  · subst u
    rw [fixed ne b,on_bit,on_bit]
    cases a <;> simp only [fixed ne b]
  by_cases r : u = j
  · subst u
    rw [fixed l a,on_bit,on_bit]
    cases b <;> simp only [fixed l a]
  rw [fixed l,fixed r,fixed r,fixed l]
omit [Fintype I] in
theorem wt_prev {i j : I} (ne : i ≠ j) (a b : Kind) (p : Finset I) :
    wt i a (prev j b p) = wt i a p := by
  cases a <;> simp [wt,fixed ne]

theorem sparse (i : I) (a : Kind) : Sparse (op i a) 1 := by
  constructor
  · intro p
    exact card_le_one.mpr fun q hq r hr =>
      ((ne_iff.mp (mem_filter.mp hq).2).1.symm.trans (ne_iff.mp (mem_filter.mp hr).2).1)
  intro q
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨e,hp⟩ := ne_iff.mp (mem_filter.mp hp).2
  obtain ⟨g,hr⟩ := ne_iff.mp (mem_filter.mp hr).2
  have u := e.trans g.symm
  cases a with
  | stay => exact u
  | rise =>
    have pi : i ∈ p := by by_contra no; simp [wt,no] at hp
    have ri : i ∈ r := by by_contra no; simp [wt,no] at hr
    exact (insert_erase pi).symm.trans
      ((congrArg (insert i) u).trans (insert_erase ri))
  | invertBit =>
    exact (twice i p).symm.trans ((congrArg (toggle i) u).trans (twice i r))

theorem signed (i : I) (a : Kind) : Signed (op i a) := by
  refine ⟨sparse i a,fun p q => ?_⟩
  rw [op,Matrix.of_apply]
  split
  · by_cases h : i ∈ p <;> cases a <;> simp [Sign,wt,h]
  exact Or.inl rfl

theorem action (i : I) (a : Kind) (A : Mat (Finset I)) (p q : Finset I) :
    (op i a * A) p q = wt i a p * A (prev i a p) q := by
  simp [Matrix.mul_apply,op,ite_mul]

theorem commute {i j : I} (ne : i ≠ j) (a b : Kind) :
    op i a * op j b = op j b * op i a := by
  ext p q
  rw [action,action]
  simp only [op,Matrix.of_apply,commute_prev ne,wt_prev ne,wt_prev ne.symm]
  split <;> simp [mul_comm]
omit [Fintype I] in
theorem stay_ne {i : I} {p q : Finset I} (u : op i stay p q ≠ 0) : p=q := (ne_iff.mp u).1
omit [Fintype I] in
theorem rise_ne {i : I} {p q : Finset I} (u : op i rise p q ≠ 0) :
    i ∈ p ∧ q = p.erase i := by
  obtain ⟨e,v⟩ := ne_iff.mp u
  exact ⟨by by_contra no; simp [wt,no] at v,e.symm⟩
omit [Fintype I] in
theorem support {i : I} {p q : Finset I} {a : Kind} (u : op i a p q ≠ 0)
    {S : Finset I} (hi : i ∈ S) : FixedOff S p q := by
  rw [← (ne_iff.mp u).1]
  exact fun j no => (fixed (fun e : j = i => no (e.symm ▸ hi)) a p).symm
omit [Fintype I] in
theorem rise_score {i : I} {S p q : Finset I} (hi : i ∈ S) (u : op i rise p q ≠ 0) :
    score S p = score S q + 1 := by
  obtain ⟨m,rfl⟩ := rise_ne u
  simp only [score,inter_erase]
  exact_mod_cast (card_erase_add_one (mem_inter.mpr ⟨hi,m⟩)).symm
end Bit
end
end Sharp.Schedule

/-! # Identities on one control bit -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Bit
open Kind

theorem station_sq (i : I) : op i stay * op i stay = 1 := by
  ext p q
  rw [action]
  by_cases h : i ∈ p <;> simp [op,wt,prev,Matrix.one_apply,h]

theorem rise_sq (i : I) : op i rise * op i rise = 0 := by
  ext p q
  rw [action]
  simp [op,wt,prev]

theorem opposite (i : I) : op i stay * op i rise + op i rise * op i stay = 0 := by
  ext p q
  rw [Matrix.add_apply,action,action]
  by_cases h : i ∈ p
  · simp [op,wt,prev,h]
    split <;> simp
  · simp [op,wt,prev,h]

def turn (i : I) := op i invertBit * op i stay
def floor (i : I) := op i invertBit * op i rise

theorem turn_action (i : I) (A : Mat (Finset I)) (p q : Finset I) :
    (turn i * A) p q = wt i stay (toggle i p) * A (toggle i p) q := by
  rw [turn,Matrix.mul_assoc,action,action]
  rw [show wt i invertBit p=1 from rfl,one_mul]
  rfl

theorem floor_action (i : I) (A : Mat (Finset I)) (p q : Finset I) :
    (floor i * A) p q = if i ∈ p then 0 else - A p q := by
  rw [floor,Matrix.mul_assoc,action,action]
  by_cases h : i ∈ p <;> simp [prev,wt,toggle,h]

theorem turn_entry (i : I) (p q : Finset I) :
    turn i p q = wt i stay (toggle i p) * (1 : Mat (Finset I)) (toggle i p) q := by
  simpa only [Matrix.mul_one] using turn_action i 1 p q

theorem floor_entry (i : I) (p q : Finset I) :
    floor i p q = if i ∈ p then 0 else -(1 : Mat (Finset I)) p q := by
  simpa only [Matrix.mul_one] using floor_action i 1 p q

theorem turn_sq (i : I) : turn i * turn i = -1 := by
  ext p q
  rw [turn_action,turn_entry,twice]
  by_cases h : i ∈ p <;> simp [wt,toggle,h]

theorem floor_sq (i : I) : floor i * floor i = -floor i := by
  ext p q
  rw [floor_action,Matrix.neg_apply]
  by_cases h : i ∈ p <;> simp [floor_entry,h]

theorem cross (i : I) : turn i * floor i + floor i * turn i = -turn i := by
  ext p q
  rw [Matrix.add_apply,turn_action,floor_entry,floor_action,Matrix.neg_apply,turn_entry]
  by_cases h : i ∈ p <;> simp [toggle,h]
end Bit

section Algebra
variable {R : Type} [Ring R]

theorem optional_square {A B Z : R}
    (a : A*A=1) (b : B*B=0) (c : A*B+B*A=0) (az : Commute Z A) (bz : Commute Z B) :
    (A+B*Z)*(A+B*Z)=1 := by
  rw [add_mul,mul_add,mul_add,a,mul_assoc B Z A,az.eq,
    mul_assoc B Z (B*Z),← mul_assoc Z B,bz.eq,mul_assoc B Z Z,
    ← mul_assoc B B,b,zero_mul,add_zero,← mul_assoc A B,← mul_assoc B A,
    add_assoc,← add_mul,c,zero_mul,add_zero]

theorem triple_product {A B Z : R}
    (a : A*A= -1) (b : B*B= -B) (c : A*B+B*A= -A)
    (az : Commute Z A) (bz : Commute Z B) (z : Z*Z=1) :
    (A+B*Z)^3 = Z := by
  have w : (A+B*Z)*(A+B*Z) = -1 - (A+B*Z)*Z := by
    rw [add_mul,mul_add,mul_add,a,mul_assoc B Z A,az.eq,
      mul_assoc B Z (B*Z),← mul_assoc Z B,bz.eq,mul_assoc B Z Z,z,
      mul_one,b,← mul_assoc A B,← mul_assoc B A,add_assoc,← add_assoc (A*B*Z),
      ← add_mul,c,neg_mul,add_mul,mul_assoc B Z Z,z,mul_one]
    abel
  let T := A+B*Z
  have e : Commute Z T := az.add_right (bz.mul_right (Commute.refl _))
  change T*T = -1 - T*Z at w
  change T^3=Z
  rw [pow_succ,pow_two,w,sub_mul,mul_assoc,e.eq,← mul_assoc,w,
    sub_mul,mul_assoc T Z Z,z,mul_one]
  simp
  abel
end Algebra
end
end Sharp.Schedule

/-! # Flexible products of commuting letters
A finite set can be regrouped into batches on the next level. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section

variable {J K R : Type} [Monoid R]
  {f g : J → R} {s t : Finset J} {z : R}

def pack (f : J → R) (s : Finset J) := (s.toList.map f).prod

def Together (f : J → R) := ∀ i j, Commute (f i) (f j)

@[simp] theorem pack_empty (f : J → R) : pack f ∅ = 1 := by simp [pack]

theorem pack_commutes (v : ∀ i ∈ s, Commute z (f i)) : Commute z (pack f s) := by
  suffices ∀ l : List J, (∀ i ∈ l, Commute z (f i)) → Commute z (l.map f).prod from
    this s.toList (by simpa using v)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h
    exact (h i (List.mem_cons_self)).mul_right (ih fun j u => h j (List.mem_cons_of_mem _ u))

theorem Together.packs (v : Together f) (s t : Finset J) :
    Commute (pack f s) (pack f t) :=
  pack_commutes (fun i _ => (pack_commutes (fun j _ => v i j)).symm)

theorem Together.groups (v : Together f) (G : K → Finset J) : Together (fun i => pack f (G i)) :=
  fun _ _ => v.packs _ _
variable [DecidableEq J]

theorem Together.list (v : Together f) (w : List J) (nd : w.Nodup) :
    pack f w.toFinset = (w.map f).prod := by
  have h (t : List J) (d : t.Nodup) : (t.map f).prod =
      t.toFinset.noncommProd f (fun i _ j _ _ => v i j) :=
    (noncommProd_toFinset t f _ d).symm
  rw [pack,h _ (nodup_toList _),h _ nd]
  simp only [toList_toFinset]

theorem Together.adding (v : Together f) {i : J} (u : i ∉ s) :
    pack f (insert i s) = f i * pack f s := by
  have e := v.list (i::s.toList) (List.nodup_cons.mpr ⟨by simpa using u,nodup_toList _⟩)
  simpa [pack] using e

theorem Together.union (v : Together f) (dis : Disjoint s t) :
    pack f (s ∪ t) = pack f s * pack f t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s u ih =>
    obtain ⟨a,b⟩ := disjoint_insert_left.mp dis
    rw [insert_union,v.adding (by simp [a,u]),ih b,v.adding u,mul_assoc]

theorem Together.biUnion [DecidableEq K] (v : Together f) (G : K → Finset J)
    (dis : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (h : Finset K) :
    pack f (h.biUnion G) = pack (fun i => pack f (G i)) h := by
  induction h using Finset.induction_on with
  | empty => simp
  | @insert i s u ih =>
    rw [biUnion_insert,v.union,(v.groups G).adding u,ih]
    exact (disjoint_biUnion_right _ _ _).mpr fun j hj => dis i j (by rintro rfl; contradiction)

theorem Together.square (v : Together f) (sq : ∀ i, f i * f i = 1) (s : Finset J) :
    pack f s * pack f s = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s u ih =>
    have h : Commute (f i) (pack f s) := pack_commutes (fun j _ => v i j)
    rw [v.adding u,← pow_two,h.mul_pow,pow_two,pow_two,sq,ih,one_mul]

theorem Together.cube (a : Together f) (b : Together g)
    (cross : ∀ i j, i ≠ j → Commute (f i) (g j)) (s : Finset J)
    {w : J → R} (c : Together w) (e : ∀ i, (f i * g i)^3 = w i) :
    (pack f s * pack g s)^3 = pack w s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s u ih =>
    have r : Commute (g i) (pack f s) :=
      pack_commutes (fun j hj => (cross j i (by rintro rfl; contradiction)).symm)
    have t : Commute (f i * g i) (pack f s * pack g s) := by
      apply Commute.mul_left
      · exact (pack_commutes (fun j _ => a i j)).mul_right
          (pack_commutes (fun j hj => cross i j (by rintro rfl; contradiction)))
      · exact r.mul_right (pack_commutes (fun j _ => b i j))
    rw [a.adding u,b.adding u,c.adding u,mul_assoc,← mul_assoc (pack f s),← r.eq,
      mul_assoc (g i),← mul_assoc,t.mul_pow,e,ih]
omit [DecidableEq J] in
theorem pack_congr (h : ∀ i ∈ s, f i = g i) : pack f s = pack g s := by
  apply congrArg List.prod
  exact List.map_congr_left (fun i hi => h i (mem_toList.mp hi))
omit [DecidableEq J] in
theorem pack_trivial (h : ∀ i ∈ s, f i = 1) : pack f s = 1 := by
  rw [pack_congr (g:=fun _ => 1) h]
  simp [pack]

theorem Together.image [DecidableEq K] (a : Together f) (u : K ↪ J) (s : Finset K) :
    pack f (s.map u) = pack (fun i => f (u i)) s := by
  have b : Together (fun i => f (u i)) := fun i j => a _ _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s no ih =>
    rw [map_insert,a.adding (by simpa),b.adding no,ih]
end
end Sharp.Schedule
