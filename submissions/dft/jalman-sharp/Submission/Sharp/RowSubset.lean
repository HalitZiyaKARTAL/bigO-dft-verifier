import Submission.Sharp.ScheduleClock
import Submission.Sharp.MarkerPack

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Partitioning a tensor power by its set of active rows -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {b : ℕ}

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g p : ℕ}

abbrev power (g : ℕ) (A : Sq X) := tensor (fun _ : Fin g => A)
omit [Fintype X] in
theorem power_null (A : Sq X) : power 0 A = 1 := by
  ext x y
  simp [power,Matrix.one_apply,Subsingleton.elim x y]

def mask (s : Step I X) (x : Fin g → I × X) :=
  univ.filter fun i => (x i).1 ∈ s.active

@[simp] theorem mem_mask {i : Fin g} {x : Fin g → I × X} :
    i ∈ mask s x ↔ (x i).1 ∈ s.active := by simp [mask]

abbrev Fiber (s : Step I X) (a : Finset (Fin g)) :=
  {x : Fin g → I × X // mask s x = a}

abbrev Off (s : Step I X) (a : Finset (Fin g)) :=
  {i // i ∉ a} → {j // j ∉ s.active} × X

theorem active_iff {a : Finset (Fin g)} (x : Fiber s a) (i : Fin g) :
    (x.val i).1 ∈ s.active ↔ i ∈ a :=
  mem_mask.symm.trans (by rw [x.property])

def split (s : Step I X) (a : Finset (Fin g)) :
    Fiber s a ≃ (a → s.active × X) × Off s a where
  toFun x :=
    (fun i => (⟨(x.val i).1,(active_iff x i).mpr i.property⟩,(x.val i).2),
     fun i => (⟨(x.val i).1,mt (active_iff x i).mp i.property⟩,(x.val i).2))
  invFun v :=
    ⟨fun i => if h : i ∈ a then ((v.1 ⟨i,h⟩).1.val,(v.1 ⟨i,h⟩).2)
      else ((v.2 ⟨i,h⟩).1.val,(v.2 ⟨i,h⟩).2),by
        ext i
        rw [mem_mask]
        by_cases h : i ∈ a
        · rw [dite_eq_left h]
          exact iff_of_true (v.1 ⟨i,h⟩).1.property h
        · simp [h,(v.2 ⟨i,h⟩).1.property]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ a <;> simp [h]
  right_inv v := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]

theorem inward {x y : Fin g → I × X} (h : power g s.inside x y ≠ 0) :
    mask s x = mask s y := by
  ext i
  rw [mem_mask,mem_mask]
  have p : s.inside (x i) (y i) ≠ 0 :=
    fun e => h (prod_eq_zero (mem_univ i) e)
  by_cases a : (x i).1 ∈ s.active
  · by_cases b : (y i).1 ∈ s.active
    · exact iff_of_true a b
    · simp [Step.inside,a,b] at p
  have e : x i = y i := by
    by_contra ne
    simp [Step.inside,a,ne] at p
  rw [e]

theorem restrict (s : Step I X) (a : Finset (Fin g)) :
    Matrix.reindex (split s a).symm (split s a).symm
      ((tensor fun _ : a => s.R) ⊗ₖ (1:Sq (Off s a))) =
    (power g s.inside).submatrix (Subtype.val : Fiber s a → _) Subtype.val := by
  ext x y
  rw [Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,tensor_apply,Matrix.one_apply,power,tensor_apply,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ a)]
  congr 1
  · refine prod_congr ?_ ?_
    · exact congrArg (@Finset.univ a) (Subsingleton.elim _ _)
    intro i _
    have hx := (active_iff x _).mpr i.property
    have hy := (active_iff y _).mpr i.property
    simp [split,Step.inside,hx,hy]
  · have e (i : {i // i ∉ a}) : s.inside (x.val i) (y.val i) =
        if (split s a x).2 i = (split s a y).2 i then 1 else 0 := by
      have hx := mt (active_iff x _).mp i.property
      simp [split,Step.inside,hx,Prod.ext_iff]
    simp [e,prod_boole,funext_iff]
end RowBatch
end
end Sharp

/-! # Cost of one stage on many independent rows -/
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g p u : ℕ} {f : Flag J}

def slices (_f : Flag J) (s : Step I X) (g p u : ℕ) : ℕ :=
  ∑ x : Fin g → I × X, Fintype.card J * ((mask s x).card.sqrt*p+u)

theorem slice_cases (f : Flag J) (s : Step I X) (g p u : ℕ) :
    (∑ a : Finset (Fin g), Fintype.card J * Fintype.card (Fiber s a) * (a.card.sqrt*p+u)) =
    slices f s g p u := by
  unfold slices
  rw [← Fintype.sum_fiberwise (fun x : Fin g → I × X => mask s x)]
  apply sum_congr rfl
  intro a _
  have e (x : Fiber s a) : mask s x.val = a := x.property
  simp_rw [e]
  rw [sum_const,card_univ,smul_eq_mul]
  ring
end RowBatch
end
end Sharp

/-! # First moment and square-root moment of the number of active rows -/
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g : ℕ} {f : Flag J}

abbrev Data (I X : Type) (g : ℕ) := Fin g → I × X

theorem mark (s : Step I X) (i : Fin g) :
    (∑ x : Data I X g, if (x i).1 ∈ s.active then 1 else 0) * Fintype.card I =
       Fintype.card (Data I X g) * s.active.card := by
  let e := Equiv.piSplitAt i (fun _ => I × X)
  unfold Data
  rw [Fintype.sum_equiv e (fun x => if (x i).1 ∈ s.active then 1 else (0:ℕ))
    (fun v => if v.1.1 ∈ s.active then 1 else 0) (fun _ => rfl),
    Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ x : I, ∑ _ : X, ∑ _ : ({ j // j ≠ i } → I × X),
    if x ∈ s.active then 1 else 0) * _ = _
  simp only [sum_const,card_univ,smul_eq_mul]
  rw [← mul_sum,← mul_sum,sum_boole]
  simp
  ring

theorem first (s : Step I X) (g : ℕ) :
    (∑ x : Data I X g, (mask s x).card) * Fintype.card I =
      Fintype.card (Data I X g) * g * s.active.card := by
  have e (x : Data I X g) :
      (mask s x).card = ∑ i, if (x i).1 ∈ s.active then 1 else 0 := by
    simp [mask,sum_boole]
  simp_rw [e]
  rw [sum_comm,sum_mul]
  simp_rw [mark]
  simp
  ring

theorem rounded (g : ℕ) : Real.sqrt g ≤ (g.sqrt:ℝ)+1 := by
  apply (Real.sqrt_le_iff ..).mpr
  exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' g).le⟩

theorem avg (s : Step I X) (g : ℕ) :
    (∑ x : Data I X g, ((mask s x).card.sqrt:ℝ)) * Real.sqrt (Fintype.card I) ≤
    (Fintype.card (Data I X g) : ℝ) * (g.sqrt+1) * Real.sqrt s.active.card := by
  have e : (∑ x : Data I X g, ((mask s x).card:ℝ)) * Fintype.card I =
      (Fintype.card (Data I X g) : ℝ) * g * s.active.card := by
    exact_mod_cast first s g
  calc
    _ ≤ (∑ x : Data I X g, Real.sqrt ((mask s x).card : ℝ)) * Real.sqrt (Fintype.card I) := by
      gcongr
      exact Real.nat_sqrt_le_real_sqrt
    _ ≤ (Real.sqrt (Fintype.card (Data I X g)) *
        Real.sqrt (∑ x : Data I X g, ((mask s x).card:ℝ))) * Real.sqrt (Fintype.card I) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      simpa using Real.sum_sqrt_mul_sqrt_le (f:=fun _ : Data I X g => 1)
        (g:=fun x => ((mask s x).card:ℝ)) univ (by intros; norm_num) (by intros;positivity)
    _ = (Fintype.card (Data I X g) : ℝ) * Real.sqrt g * Real.sqrt s.active.card := by
      rw [mul_assoc,← Real.sqrt_mul' _ (by positivity),e,Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity),← mul_assoc,← mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := by gcongr; exact rounded _
end RowBatch
end
end Sharp

/-! # Amortized bound for a replicated product schedule -/
namespace Sharp
open Finset
noncomputable section

variable {X I J : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace RowBatch
open Marker Schedule
variable {s : Step I X} {g p d u C : ℕ} {f : Flag J}

def gates (f : Flag J) (L : List (Step I X)) (g p u : ℕ) : ℕ :=
  (L.map fun s => slices f s g p u).sum

def mass (L : List (Step I X)) :=
  (L.map fun s => Real.sqrt (s.active.card : ℝ)).sum

theorem account (f : Flag J) (L : List (Step I X)) (g p u : ℕ) :
    (gates f L g p u : ℝ) * Real.sqrt (Fintype.card I) ≤
    (Fintype.card J : ℝ) * Fintype.card (Data I X g) *
      ((g.sqrt+1)*(p:ℝ)*mass L + L.length*(u:ℝ)*Real.sqrt (Fintype.card I)) := by
  induction L with
  | nil => simp [mass,gates]
  | cons s L ih =>
    have e : slices f s g p u = Fintype.card J *
      ((∑ x : Data I X g, (mask s x).card.sqrt)*p + Fintype.card (Data I X g)*u) := by
      unfold slices
      rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,card_univ,smul_eq_mul]
    rw [show gates f (s :: L) g p u = slices f s g p u + gates f L g p u by simp [gates],
        show mass (s :: L) = Real.sqrt (s.active.card:ℝ) + mass L by simp [mass],
        e,List.length_cons]
    push_cast
    have h := mul_le_mul_of_nonneg_left (avg s g)
      (by positivity : (0:ℝ) ≤ Fintype.card J * (p:ℝ))
    linarith only [h,ih]

theorem pay (f : Flag J) (L : List (Step I X)) (hi : 0 < Fintype.card I)
    (hs : mass L ≤ C * Real.sqrt (Fintype.card I)) (hl : L.length ≤ d) :
    gates f L g p u ≤
      Fintype.card J * Fintype.card (Data I X g) * (C*(g.sqrt+1)*p + d*u) := by
  have h := account f L g p u
  have hh : (gates f L g p u:ℝ) ≤
      Fintype.card J * (Fintype.card (Data I X g):ℝ) * ((C:ℝ)*(g.sqrt+1)*p + (d:ℝ)*u) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hi))
    apply h.trans
    calc
      _ ≤ (Fintype.card J : ℝ) * Fintype.card (Data I X g) *
          ((g.sqrt+1)*(p:ℝ)*(C * Real.sqrt (Fintype.card I)) + d*(u:ℝ)*Real.sqrt (Fintype.card I)) := by
        gcongr
      _ = _ := by ring
  exact_mod_cast hh
end RowBatch
end
end Sharp

/-! # Tensor words of single-site involutions -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

namespace RowBatch
open Marker Schedule
variable {g : ℕ}
open Clock

def stamped (a : Finset I) (A : Sq X) := tensor fun j => if j ∈ a then A else 1

theorem fresh {a : Finset I} {i : I} (e : i ∉ a) (A : Sq X) :
    Sites.put i A * stamped a A = stamped (insert i a) A := by
  rw [←tensor_point,stamped,tensor_mul]
  apply congrArg tensor
  funext j
  by_cases t : j=i
  · simp [t,e]
  · simp [t]

theorem twice {a : Finset I} {i : I} (e : i ∈ a) {A : Sq X} (sq : A*A=1) :
    Sites.put i A * stamped a A = stamped (a.erase i) A := by
  rw [←tensor_point,stamped,tensor_mul]
  apply congrArg tensor
  funext j
  by_cases t : j=i
  · simp [t,e,sq]
  · simp [t]

theorem support {A : Sq X} (sq : A*A=1) (w : List I) :
    ∃ a : Finset I, a.card ≤ w.length ∧ word (fun i => Sites.put i A) w = stamped a A := by
  induction w with
  | nil => exact ⟨∅,by simp,by simp [word,stamped,tensor_one]⟩
  | cons i w ih =>
    obtain ⟨a,ha,e⟩ := ih
    rw [List.length_cons,word,List.map_cons,List.prod_cons,←word,e]
    by_cases t : i ∈ a
    · exact ⟨a.erase i,le_trans (card_erase_le ..) (by omega),twice t sq⟩
    · exact ⟨insert i a,by rw [card_insert_of_notMem t];omega,fresh t _⟩

theorem nodup (A : Sq X) (w : List I) (hd : w.Nodup) :
    word (fun i => Sites.put i A) w = stamped w.toFinset A := by
  induction w with
  | nil => simp [word,stamped,tensor_one]
  | cons i w ih =>
    rw [List.nodup_cons] at hd
    rw [word,List.map_cons,List.prod_cons,←word,ih hd.2,List.toFinset_cons]
    exact fresh (by simpa using hd.1) _

theorem all_sites (g : ℕ) (A : Sq X) :
    word (fun i => Sites.put i A) (List.finRange g) = power g A := by
  rw [nodup _ _ (List.nodup_finRange _)]
  simp [stamped,power]

theorem square {A : Sq X} (sq : A*A=1) (i : I) :
    Sites.put i A * Sites.put i A = 1 := by rw [Sites.put_mul,sq,Digit.put_one]

theorem commute (A : Sq X) (i j : I) :
    Sites.put i A * Sites.put j A = Sites.put j A * Sites.put i A := by
  by_cases t : i=j
  · rw [t]
  exact Sites.put_comm t A A
end RowBatch
end
end Sharp
