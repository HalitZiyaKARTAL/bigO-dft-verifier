import Submission.Sharp.ClockWrap
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Submission.Sharp.ClockBound
import Submission.Sharp.SparseOps
import Submission.Sharp.Tower

set_option autoImplicit false

set_option maxHeartbeats 800000

/-! # Reading the crossing of a cutoff in the long clock -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ}

def high (u : Fin m) (p : Space X m) : Space X (3*m) :=
  (⟨m+u.val+p.1.val,by omega⟩,p.2)

def low (u : Fin m) (q : Space X m) : Space X (3*m) :=
  (⟨m-1+u.val-q.1.val,by omega⟩,q.2)
omit [Fintype X] [DecidableEq X] in
theorem low_inj (u : Fin m) : Function.Injective (low (X:=X) u) := by
  intro p q e
  have := congrArg (fun z => z.1.val) e
  exact Prod.ext (Fin.ext (by dsimp [low] at this; omega)) (congrArg (fun z : Space X (3*m) => z.2) e)

theorem crossing (u : Fin m) (p q : Space X m) :
    (openClock X (3*m) * before X (3*m) (m+u.val) * undo X (3*m)) (high u p) (low u q) =
      leftWeight p.1.val * bridge X m p q * rightWeight q.1.val := by
  rw [openClock,through id _ _ (by omega) (by dsimp only [low]; omega)]
  simp only [low,high,id_eq,bridge,Matrix.of_apply]
  rw [show m + u.val - 1 - (m-1+u.val-q.1.val) = q.1.val by omega]
  have iff : m+u.val+p.1.val = m-1+u.val-q.1.val+(p.2 \ q.2).card ↔
      (p.2 \ q.2).card = p.1.val+q.1.val+1 := by omega
  simp only [iff]
  split
  · rename_i e
    exact cutSum_cross _ _ _ e.2
  · simp
end
end Sharp.Clock

/-! # Counting bits and invariant cuts in the hidden basis
The clock's weight offset is invariant under a simultaneous rise, so the
second group of slots stays diagonal after conjugation. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m k : ℕ}
variable {n : ℕ} {D : Type} [DecidableEq D] [Fintype D]

def boolDiag (f : D → Bool) : Mat D :=
  Matrix.diagonal fun d => if f d then 1 else 0

def masked (Q V : Mat D) (f : D → Bool) : Mat D := Q * boolDiag f * V

def active (f : Fin n → D → Bool) (d : D) := univ.filter fun i => f i d

def initial (f : Fin n → D → Bool) (i : Fin n) (d : D) : Bool :=
  decide (i.val < (active f d).card)

def bundle {I : Type} [DecidableEq I] (A : I → Mat D) : Mat (I × D) :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

def hides (Q V : Mat D) (f : Fin n → D → Bool) :=
  bundle fun i => masked Q V (f i)

abbrev labels (m : ℕ) := m + (4*m-1)
abbrev Long (m : ℕ) := Space (Fin m) (3*m)

def bit (i : X) (d : Space X h) : Bool := decide (i ∈ d.2)

def offset (m b : ℕ) (d : Space X h) : Bool :=
  decide (d.2.card + b < m + d.1.val)

def slots (m : ℕ) : Fin (labels m) → Long m → Bool :=
  Fin.addCases (m:=m) (n:=4*m-1) (motive:=fun _ => Long m → Bool)
    (fun i => bit i) (fun i => offset m i.val)

theorem count_lt (n k : ℕ) (le : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  rcases le.eq_or_lt with rfl|lt
  · simp
  let i : Fin n := ⟨k,lt⟩
  have eq : (univ.filter fun j : Fin n => j.val < k) = Iio i := by
    ext j
    simp [i,Fin.lt_def]
  exact (congrArg card eq).trans (Fin.card_Iio i)

theorem active_slots (d : Long m) : (active (slots m) d).card = m + d.1.val := by
  have le := card_le_univ d.2
  rw [Fintype.card_fin] at le
  have E : (univ.filter fun i : Fin (4*m-1) => d.2.card + i.val < m + d.1.val) =
      (univ.filter fun i : Fin (4*m-1) => i.val < m + d.1.val - d.2.card) := by
    ext i
    simp
    omega
  rw [active,← Nat.cast_id (univ.filter fun i => slots m i d).card,← sum_boole,Fin.sum_univ_add (a:=m) (b:=4*m-1)]
  simp only [slots,Fin.addCases_left,Fin.addCases_right,bit,offset,decide_eq_true_eq,
    sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,E]
  rw [count_lt (4*m-1) (m + d.1.val - d.2.card) (by omega)]
  omega

def pick (u : Fin m) : Fin (labels m) := ⟨2*m+u.val-1, by unfold labels; omega⟩

theorem pick_inj (m : ℕ) : Function.Injective (pick (m:=m)) := by
  intro u v h
  have eq := congrArg Fin.val h
  dsimp only [pick] at eq
  exact Fin.ext (by omega)

theorem first_pick (u : Fin m) (d : Long m) :
    initial (slots m) (pick u) d = decide (m + u.val ≤ d.1.val) := by
  simp only [initial,active_slots,pick]
  apply decide_eq_decide.mpr
  omega
end
end Sharp.Clock

/-! # Extracting ordinary zeta and Walsh from the cyclic clock -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m : ℕ}
open Kronecker

def rot [NeZero h] (x : Finset X) : Fin h := ⟨x.card % h,Nat.mod_lt _ (NeZero.pos _)⟩

def turn (X : Type) (h : ℕ) [NeZero h] : Space X h ≃ Space X h where
  toFun p := (p.1+rot p.2,p.2)
  invFun p := (p.1-rot p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
omit [Fintype X] in
private theorem time_eq [NeZero h] (p q : Space X h) (sub : q.2 ⊆ p.2) :
    (p.1+rot p.2).val = ((q.1+rot q.2).val + (p.2 \ q.2).card) % h ↔ p.1 = q.1 := by
  have eq : ((q.1+rot q.2).val + (p.2 \ q.2).card) % h = (q.1+rot p.2).val := by
    simp only [Fin.val_add,rot,Nat.add_mod_mod,Nat.mod_add_mod,
      Nat.add_assoc,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
  rw [eq,← Fin.ext_iff,add_left_inj]
omit [Fintype X] in
theorem rotate (X : Type) [DecidableEq X] (h : ℕ) [NeZero h] :
    (cyclic X h).submatrix (turn X h) (turn X h) =
      (1 : Mat (Fin h)) ⊗ₖ zeta X := by
  ext p q
  simp only [Matrix.submatrix_apply,turn,Equiv.coe_fn_mk,cyclic,rise,Matrix.of_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,zeta]
  by_cases sub : q.2 ⊆ p.2
  · simp [time_eq p q sub,sub]
  · simp [sub]

def complement (X : Type) [Fintype X] [DecidableEq X] : Finset X ≃ Finset X where
  toFun x := xᶜ
  invFun x := xᶜ
  left_inv _ := compl_compl _
  right_inv _ := compl_compl _

theorem reversed (X : Type) [DecidableEq X] [Fintype X] :
    (zeta X).submatrix (complement X) (complement X) = (zeta X).transpose := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.transpose_apply,zeta,Matrix.of_apply,
    complement,Equiv.coe_fn_mk]
  have iff : yᶜ ⊆ xᶜ ↔ x ⊆ y := compl_le_compl_iff_le
  simp only [iff]

def sign (X : Type) [DecidableEq X] : Mat (Finset X) :=
  Matrix.diagonal fun x => (-2:ℚ)^x.card
omit [DecidableEq X] [Fintype X] in
theorem binomial (x : Finset X) :
    (∑ u ∈ x.powerset, (-2:ℚ)^u.card) = (-1:ℚ)^x.card := by
  have h := prod_one_add (f:=fun _ => (-2:ℚ)) x
  simpa only [prod_const,show (1:ℚ)+(-2) = -1 by norm_num] using h.symm

theorem factor (m : ℕ) :
    walsh m = zeta (Fin m) * sign (Fin m) * (zeta (Fin m)).transpose := by
  ext x y
  rw [walsh,Matrix.of_apply,Matrix.mul_apply,← binomial]
  have eq : (x ∩ y).powerset = univ.filter (fun u => u ⊆ x ∧ u ⊆ y) := by
    ext u
    simp [subset_inter_iff]
  rw [eq,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [sign,Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [zeta,Matrix.of_apply]
  split_ifs <;> first | rfl | simp_all
end
end Sharp.Clock

/-! # A partition into bounded groups supplies the short-product schedule -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m k : ℕ}
variable {I : Type} {C l : ℕ}

def coverage (d : I → Finset X) : List I → Finset X
  | [] => ∅
  | i::w => d i ∪ coverage d w
omit [Fintype X] in
theorem covered {d : I → Finset X} {x : X} {w : List I} :
    x ∈ coverage d w ↔ ∃ i ∈ w, x ∈ d i := by
  induction w with
  | nil => simp [coverage]
  | cons i w ih => simp [coverage,ih]
omit [Fintype X] in
theorem coverage_le {d : I → Finset X} (s : ∀ i, (d i).card ≤ k) (w : List I) :
    (coverage d w).card ≤ w.length * k := by
  induction w with
  | nil => simp [coverage]
  | cons i w ih =>
    rw [coverage,List.length_cons,Nat.succ_mul]
    exact (card_union_le _ _).trans (by have := s i; omega)

theorem word_support (d : I → Finset X) (w : List I) (p q : Space X h)
    (e : word (fun i => gate h (d i)) w p q ≠ 0) : moves (coverage d w) p q := by
  induction w generalizing p with
  | nil =>
    simp [word,Matrix.one_apply] at e
    subst q
    simp [moves]
  | cons i w ih =>
    rw [coverage]
    have eq : word (fun i => gate h (d i)) (i::w) =
        gate h (d i) * word (fun i => gate h (d i)) w := by simp [word]
    rw [eq,Matrix.mul_apply] at e
    by_contra no
    apply e
    refine sum_eq_zero fun r _ => ?_
    by_cases t : moves (d i) p r
    · apply mul_eq_zero_of_right
      by_contra ne
      exact no (move_comp t (ih _ ne))
    · simp [gate,t]

theorem words (d : I → Finset X) (s : ∀ i, (d i).card ≤ k) (hk : 1 ≤ k) (kl : k ≤ 2^l)
    (w : List I) (len : w.length ≤ C*h) :
    supportBound (word (fun i => gate h (d i)) w) (2^((2*C+l)*h)) := by
  have b := supported (word_support (h:=h) d w)
  have c := small_pow hk ((coverage_le s w).trans (Nat.mul_le_mul_right k len)) kl
  exact ⟨fun i => (b.1 i).trans c,fun j => (b.2 j).trans c⟩

theorem full_word (d : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (d i) (d j))
    (w : List I) (nd : w.Nodup) (h : ℕ) :
    word (fun i => gate h (d i)) w = gate h (coverage d w) := by
  induction w with
  | nil => simp [word,coverage,gate_empty]
  | cons i w ih =>
    have u := List.nodup_cons.mp nd
    have v : Disjoint (d i) (coverage d w) := by
      refine disjoint_left.mpr fun x a b => ?_
      obtain ⟨j,hj,c⟩ := covered.mp b
      exact disjoint_left.mp (dis i j (by rintro rfl; exact u.1 hj)) a c
    rw [coverage,← gate_join v,← ih u.2]
    simp [word]

def group (m k : ℕ) (i : Fin (h*h)) : Finset (Fin m) :=
  univ.filter fun x => x.val / k = i.val

theorem groups_small (m : ℕ) (hk : 1 ≤ k) (i : Fin (h*h)) : (group m k i).card ≤ k := by
  conv_rhs => rw [← card_range k]
  refine card_le_card_of_injOn (fun x => x.val % k) (fun x _ =>
    mem_range.mpr (Nat.mod_lt _ hk)) ?_
  intro x hx y hy e
  dsimp only at e
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  exact Fin.ext (by rw [← Nat.mod_add_div x.val k,← Nat.mod_add_div y.val k,e,a,b])

theorem groups_disjoint (m k : ℕ) (i j : Fin (h*h)) (ne : i ≠ j) :
    Disjoint (group m k i) (group m k j) :=
  disjoint_left.mpr fun _ a b => ne (Fin.ext ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))

theorem groups_full (hk : 1 ≤ k) (fit : m ≤ h*h*k) :
    coverage (group m k) (List.finRange (h*h)) = univ := by
  apply eq_univ_of_forall
  intro x
  let i : Fin (h*h) := ⟨x.val/k,(Nat.div_lt_iff_lt_mul hk).mpr (x.isLt.trans_le fit)⟩
  exact covered.mpr ⟨i,List.mem_finRange _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

def groups (m h k : ℕ) (i : Fin (h*h)) := gate h (group m k i)

theorem groups_comm (m h k : ℕ) (i j : Fin (h*h)) :
    groups m h k i * groups m h k j = groups m h k j * groups m h k i := by
  by_cases e : i = j
  · rw [e]
  exact gate_comm (groups_disjoint _ _ _ _ e) _

theorem groups_word (hk : 1 ≤ k) (fit : m ≤ h*h*k) :
    word (groups m h k) (List.finRange (h*h)) * signAll (Fin m) h = openClock (Fin m) h := by
  unfold groups
  rw [full_word _ (groups_disjoint m k) _ (List.nodup_finRange _),
    groups_full hk fit,gate_all]
end
end Sharp.Clock

/-! # Price and volume of the interior calculation -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {h m : ℕ}

theorem volume (m h : ℕ) :
    Fintype.card (Space (Fin m) h) = h * 2^m := by
  simp [Space,Fintype.card_finset]

theorem volume_le (le : h ≤ m) : Fintype.card (Space (Fin m) h) ≤ 2^(2*m) := by
  rw [volume,two_mul,pow_add]
  exact Nat.mul_le_mul (le.trans (Nat.lt_two_pow_self).le) le_rfl
end
end Sharp.Clock

/-! # Conjugating a single bit costs at most one addition per row -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m : ℕ}

def pred (h : ℕ) (i : X) : Mat (Space X h) :=
  Matrix.of fun p q =>
    if i ∈ p.2 ∧ q.1.val + 1 = p.1.val ∧ q.2 = p.2.erase i then 1 else 0

theorem pred_open (i : X) (p q : Space X h) :
    (pred h i * openClock X h) p q =
      if i ∈ p.2 ∧ i ∉ q.2 then openClock X h p q else 0 := by
  rw [Matrix.mul_apply]
  by_cases inX : i ∈ p.2
  · by_cases z : p.1.val = 0
    · rw [sum_eq_zero (fun r _ => by simp [pred,z])]
      by_cases inY : i ∈ q.2
      · simp [inY]
      · have pos := card_pos.mpr ⟨i,mem_sdiff.mpr ⟨inX,inY⟩⟩
        have ne : 0 ≠ q.1.val + (p.2 \ q.2).card := by omega
        simp [openClock,rise,z,ne]
    · let r : Space X h := (⟨p.1.val-1,by omega⟩,p.2.erase i)
      have t : r.1.val + 1 = p.1.val := by dsimp only [r]; omega
      rw [sum_eq_single_of_mem r (mem_univ _)]
      · rw [pred,Matrix.of_apply,ite_eq_left ⟨inX,t,rfl⟩,one_mul]
        simp only [r,openClock,rise,Matrix.of_apply,id_eq,subset_erase,erase_sdiff_comm]
        by_cases inY : i ∈ q.2
        · simp [inY]
        · have c := card_erase_add_one (mem_sdiff.mpr ⟨inX,inY⟩)
          have iff : p.1.val - 1 = q.1.val + ((p.2 \ q.2).erase i).card ↔
              p.1.val = q.1.val + (p.2 \ q.2).card := by omega
          simp only [iff]
          simp [inY,inX]
      intro u _ ne
      have no : ¬ (i ∈ p.2 ∧ u.1.val+1=p.1.val ∧ u.2=p.2.erase i) :=
        fun a => ne (Prod.ext (Fin.ext (by omega)) a.2.2)
      rw [pred,Matrix.of_apply,ite_eq_right no,zero_mul]
  · simp [pred,inX]

theorem bit_open (i : X) (h : ℕ) :
    openClock X h * boolDiag (bit i) =
      (boolDiag (bit i) - pred h i) * openClock X h := by
  ext p q
  rw [Matrix.sub_mul,Matrix.sub_apply,pred_open i p q,boolDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [bit,decide_eq_true_eq]
  by_cases inX : i ∈ p.2
  · by_cases inY : i ∈ q.2 <;> simp [inX,inY]
  · by_cases inY : i ∈ q.2
    · have no : ¬ q.2 ⊆ p.2 := fun t => inX (t inY)
      simp [inX,openClock,rise,no]
    · simp [inX,inY]

theorem bit_mask (i : X) (h : ℕ) :
    masked (openClock X h) (undo X h) (bit i) =
      boolDiag (bit i) - pred h i := by
  rw [masked,bit_open,Matrix.mul_assoc,cancel,Matrix.mul_one]

theorem offset_open (m b h : ℕ) :
    openClock X h * boolDiag (offset m b) = boolDiag (offset m b) * openClock X h := by
  ext p q
  rw [boolDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [openClock,rise,Matrix.of_apply,offset,id_eq,decide_eq_true_eq]
  split
  · rename_i e
    have := card_sdiff_of_subset e.1
    have := card_le_card e.1
    simp only [one_mul,mul_one]
    split_ifs <;> first | rfl | omega
  · simp

theorem offset_mask (m b h : ℕ) :
    masked (openClock X h) (undo X h) (offset m b) = boolDiag (offset m b) := by
  rw [masked,offset_open,Matrix.mul_assoc,cancel,Matrix.mul_one]
end
end Sharp.Clock

/-! # Recovering all m copies of the boundary map from a single cutoff -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {m : ℕ}
open scoped Kronecker

def cutoff (m : ℕ) :=
  hides (openClock (Fin m) (3*m)) (undo (Fin m) (3*m)) (initial (slots m))

def input (v : Fin m × Space (Fin m) m) := (pick v.1,low v.1 v.2)
def output (v : Fin m × Space (Fin m) m) := (pick v.1,high v.1 v.2)

theorem input_inj (m : ℕ) : Function.Injective (input (m:=m)) := by
  rintro ⟨u,p⟩ ⟨v,q⟩ e
  have f : pick u = pick v := congrArg Prod.fst e
  have g : low u p = low v q := congrArg Prod.snd e
  have eq := pick_inj m f
  subst v
  rw [low_inj u g]

theorem complement_pick (u : Fin m) :
    1 - boolDiag (initial (slots m) (pick u)) = before (Fin m) (3*m) (m+u.val) := by
  ext p q
  by_cases e : p = q
  · subst q
    simp only [Matrix.sub_apply,Matrix.one_apply_eq,boolDiag,Matrix.diagonal_apply_eq,
      first_pick,decide_eq_true_eq,before]
    split_ifs <;> first | rfl | omega | norm_num
  · simp [boolDiag,before,e]

theorem cutoff_entry (u v : Fin m) (p q : Long m) :
    (1 - cutoff m) (pick u,p) (pick v,q) =
    if u = v then
      (openClock (Fin m) (3*m) * before (Fin m) (3*m) (m+u.val) * undo (Fin m) (3*m)) p q
    else 0 := by
  by_cases e : u = v
  · subst v
    simp only [cutoff,hides,bundle,Matrix.sub_apply,Matrix.of_apply,ite_true,masked,
      ← complement_pick,Matrix.mul_sub,Matrix.sub_mul,cancel,Matrix.mul_one]
    simp [Matrix.one_apply]
  · simp [cutoff,hides,bundle,(pick_inj m).ne e,e]

def outScale (m : ℕ) : Mat (Fin m × Space (Fin m) m) :=
  Matrix.diagonal fun p => (leftWeight p.2.1.val)⁻¹

def inScale (m : ℕ) : Mat (Fin m × Space (Fin m) m) :=
  Matrix.diagonal fun p => (rightWeight p.2.1.val)⁻¹

theorem extract (m : ℕ) :
    outScale m * (1-cutoff m).submatrix output input * inScale m =
      (1 : Mat (Fin m)) ⊗ₖ bridge (Fin m) m := by
  ext ⟨u,p⟩ ⟨v,q⟩
  rw [inScale,outScale,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  dsimp only [output,input]
  rw [cutoff_entry]
  split
  · rename_i e
    subst v
    rw [crossing,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (left_ne _),one_mul,mul_assoc,
      mul_inv_cancel₀ (right_ne _),mul_one]
  · simp
end
end Sharp.Clock

/-! # From a hidden selector to the long clock's central block
Each of m different cuts exposes a copy of the same weighted block. The
whole batch is folded into the flag. -/
namespace Sharp.Clock
open Finset
noncomputable section
variable {m : ℕ}

theorem long_volume (m : ℕ) : Fintype.card (Long m) = 3*m*2^m := volume _ _

theorem aux_bound {x : ℕ} (le : x ≤ 2*labels m*labels m*labels m*Fintype.card (Long m)) :
    x*m ≤ tower 16 (m+2) := by
  have a : m ≤ tower 3 (m+2) := (Nat.le_add_right _ _).trans (tower.input _ _)
  have b : 2 ≤ tower 3 (m+2) := le_trans (by omega) (tower.input _ _)
  have c : 3 ≤ tower 3 (m+2) := tower.const _ _
  have d : 2^m ≤ tower 5 (m+2) := tower.depth _ (by decide : 1 ≤ 5) |>.trans'
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ 2))
  have y : Fintype.card (Long m) ≤ tower 7 (m+2) := by
    rw [long_volume]
    exact tower.mul (tower.mul c a) d
  have r : labels m ≤ tower 5 (m+2) := by
    have f : 5 ≤ tower 3 (m+2) := (show 5 ≤ tower 2 2 by decide).trans
      (tower.both (by decide) (by omega))
    exact le_trans (by unfold labels; omega) (tower.mul f a)
  have q := tower.mul' b r
  have u := tower.mul' q r
  have v := tower.mul' u r
  have g := tower.mul' v y
  exact (tower.mul' (le.trans g) a).trans (tower.depth _ (by decide))
end
end Sharp.Clock
