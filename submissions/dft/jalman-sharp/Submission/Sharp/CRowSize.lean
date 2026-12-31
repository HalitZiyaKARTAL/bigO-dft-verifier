import Submission.Sharp.CCommon
import Submission.Sharp.CSwitch
import Submission.Sharp.CSharing

set_option autoImplicit false

set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CRowMask
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {X I J : Type} {n : ℕ}

variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p : ℕ} {f : Flag J}

abbrev power (g : ℕ) (A : Sq X) := tensor (fun _ : Fin g => A)
omit [DecidableEq X] in
theorem hrate_power {A : Sq X} {L : Type} [Fintype L] [DecidableEq L]
    (h : CRate ζ f (power (Fintype.card L) A) n τ) : CRate ζ f (tensor fun _ : L => A) n τ := by
  let e := Fintype.equivFin L
  apply (h.reindex (e.symm.arrowCongr (Equiv.refl X)) (e.symm.arrowCongr (Equiv.refl X))).of_eq
  ext x y
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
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
end Sharp.Abel

-- Sharp.CRowBook
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
open scoped Kronecker
variable {X I J : Type}

variable {τ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p d u C : ℕ} {f : Flag J}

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

def CCases (ζ : ℂ) (f : Flag J) (s : Step I X) (g p u τ : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ g → CRate ζ f (power a s.R) (a.sqrt*p+u) τ

theorem hprice (mono : Sparse s.mono 1) (bs : CBound ζ s.mono 1) (h : CCases ζ f s g p u τ) :
    CFlagged ζ f (power g s.eval) (slices f s g p u) (g+τ) := by
  have pay : CFlagged ζ f (power g s.inside) (slices f s g p u) τ := by
    rw [← slice_cases]
    refine CFlagged.assemble (S:=fun a : Finset (Fin g) => Fiber s a) (T:=fun a => Fiber s a) _ (fun _ => Subtype.val) (fun _ => Subtype.val)
      (fun x => ⟨mask s x,⟨x,rfl⟩,rfl⟩) (fun _ => Subtype.val_injective)
      (fun a x y ne => ⟨⟨y,(inward ne).symm.trans x.property⟩,rfl⟩)
      _ ?_
    intro a
    have ha : CRate ζ f (power a.card s.R) (a.card.sqrt*p+u) τ := by
      by_cases e : a.card = 0
      · rw [e,power_null]
        exact ((CRate.one f).mono (Nat.zero_le _)).grow (Nat.zero_le _)
      exact h _ (by omega) (by simpa using card_le_univ a)
    rw [← Fintype.card_coe] at ha
    have hz := (hrate_power (L:=a) ha).copyRight (Off s a)
    have ht := ((hz.reindex (split s a).symm (split s a).symm).of_eq (restrict s a)).proof
    rw [Fintype.card_coe] at ht
    exact ht
  have zero : CCircuit ζ (power g (s.mono ⊗ₖ (1 : Sq X))) 0 g := by
    apply (Sparse.tensor _ (fun _ => (mono.kron Sparse.one))).hcheap
    exact (CBound.tensor (fun _ => bs.kron (CBound.one (t:=0)))).grow (by simp)
  have hp := (zero.flag f).mul pay
  rw [mul_zero,zero_add] at hp
  exact hp.of_eq (tensor_mul _ _)

theorem hcost (L : List (Step I X)) (hi : 0 < Fintype.card I)
    (hs : mass L ≤ C * Real.sqrt (Fintype.card I)) (hl : L.length ≤ d)
    (h : ∀ s ∈ L, Sparse s.mono 1 ∧ CBound ζ s.mono 1 ∧ CCases ζ f s g p u τ) :
    CRate ζ f (power g (L.map Step.eval).prod) (C*(g.sqrt+1)*p + d*u) (d*(g+τ)) := by
  suffices b : CFlagged ζ f (power g (L.map Step.eval).prod) (gates f L g p u) (L.length*(g+τ)) from
    (b.rate (pay _ _ hi hs hl)).grow (Nat.mul_le_mul_right _ hl)
  clear hs hl
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,power,tensor_one,gates,List.sum_nil,List.length_nil,zero_mul]
    exact (CCircuit.one.flag f).mono (by simp)
  | cons s L ih =>
    obtain ⟨mo,bs,ha⟩ := h _ (List.mem_cons_self ..)
    rw [List.map_cons,List.prod_cons,show gates f (s :: L) g p u =
      slices f s g p u + gates f L g p u by simp [gates],List.length_cons,Nat.succ_mul,add_comm (L.length*(g+τ))]
    exact ((hprice mo bs ha).mul (ih fun z e => h _ (List.mem_cons_of_mem _ e))).of_eq (tensor_mul _ _)

theorem hrepeat_cost (L : List (Step I X)) (A : Sq X) (hi : 0 < Fintype.card I)
    (hs : mass L ≤ C * Real.sqrt (Fintype.card I)) (hl : L.length ≤ d)
    (h : ∀ s ∈ L, Sparse s.mono 1 ∧ CBound ζ s.mono 1 ∧ CCases ζ f s g p u τ)
    (eq : (L.map Step.eval).prod = (1:Sq I) ⊗ₖ A) :
    CRate ζ f ((1 : Sq (Fin g → I)) ⊗ₖ power g A) (C*(g.sqrt+1)*p + d*u) (d*(g+τ)) := by
  have v := hcost L hi hs hl h
  rw [eq] at v
  let e := Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => I) (fun _ => X)
  apply (v.reindex e e).of_eq
  exact (tensor_kron (fun _ : Fin g => (1:Sq I)) (fun _ => A)).trans (by rw [tensor_one])
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowStamp
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

namespace RowBatch
open Sharp.Abel.Schedule
variable {g : ℕ}

theorem put_one (i : I) : Sites.put i (1:Sq X) = 1 := by
  rw [←tensor_point]
  simp [tensor_one]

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
    Sites.put i A * Sites.put i A = 1 := by rw [Sites.put_mul,sq,put_one]

theorem commute (A : Sq X) (i j : I) :
    Sites.put i A * Sites.put j A = Sites.put j A * Sites.put i A := by
  by_cases t : i=j
  · rw [t]
  exact Sites.put_comm t A A
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowCodes
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type} {l : ℕ}

variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {u : ℕ}
open Sharp.Abel.Switch
variable [AddCommGroup X] (T : Tone X)

abbrev Bits (r : ℕ) := Fin r → Bool
abbrev Plane (r : ℕ) (X : Type) := Fin r → X × X
abbrev Row (r : ℕ) (X : Type) := Fin r → Switch.Wire X
abbrev Assignment (a : Finset (Fin r)) := a → Bool
def readBits (a : Finset (Fin r)) (v : Bits r) : Assignment a := fun i => v i

def select (b : Bool) : Sq Bool :=
  Matrix.of fun i j => if j=b ∧ i= !b then 1 else 0

theorem select_thin (b : Bool) : Sparse (select b) 1 := by
  constructor <;> apply width.of_single <;> intro i j k a b' <;>
    simp only [select,Matrix.of_apply,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at a b' <;> grind

theorem select_cap (b : Bool) : CBound ζ (select b) 0 := by
  intro i j
  simp only [select,Matrix.of_apply]
  split
  · exact CWeak.one
  · exact CWeak.zero

def which {a : Finset (Fin r)} (s : Assignment a) (i : Fin r) :=
  if h : i ∈ a then s ⟨i,h⟩ else false

def label {a : Finset (Fin r)} (s : Assignment a) : Sq (Bits r) :=
  tensor fun i => if i ∈ a then select (which s i) else 1

def payload {a : Finset (Fin r)} (s : Assignment a) : Sq (Plane r X) :=
  tensor fun i => if i ∈ a then chirp T (which s i) else 1

theorem label_thin {a : Finset (Fin r)} (s : Assignment a) : Sparse (label s) 1 := by
  apply Sparse.tensor
  intro i
  split
  · exact select_thin _
  · exact Sparse.one

theorem label_cap {a : Finset (Fin r)} (s : Assignment a) : CBound ζ (label s) 0 := by
  apply (CBound.tensor (I:=Fin r) (t:=0) _).grow (by simp)
  intro i
  split
  · exact select_cap _
  · exact CBound.one

theorem label_zero {a : Finset (Fin r)} (s : Assignment a) (u v : Bits r)
    (e : s ≠ readBits a v) : label s u v = 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  change s i ≠ v i at h
  have l : which s i = s i := by simp [which,i.property]
  unfold label
  rw [tensor_apply]
  apply prod_eq_zero (mem_univ i.val)
  rw [ite_eq_left i.property,l]
  simp [select,Ne.symm h]

def pairAt (u : Bits r) (x : Plane r X) : Row r X := fun i => (u i,x i)

theorem expand_bits (a : Finset (Fin r)) (u v : Bits r) (x y : Plane r X) :
    stamped a (W T) (pairAt u x) (pairAt v y) =
      ∑ s : Assignment a, label s u v * payload T s x y := by
  rw [sum_eq_single_of_mem (readBits a v) (mem_univ _)]
  · simp only [stamped,label,payload,tensor_apply,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ a
    · simp [h,pairAt,Switch.apply,which,readBits,select,ite_mul]
    · simp [h,pairAt,Matrix.one_apply,mul_ite,←ite_and,and_comm]
  · intro s _ h
    rw [label_zero s u v h,zero_mul]
end RowBatch
end
end Sharp.Abel

-- Sharp.CSpectralRow
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {e k a b h : ℕ}

variable [AddCommGroup X] {T : Tone X}

namespace Switch
open Slide

theorem scalar_power (T : Tone X) (v : I → X → ℂ) :
    (spectrum (T.power I)).scalar (fun x => ∏ i, v i (x i)) =
      tensor fun i => (spectrum T).scalar (v i) := by
  ext x y
  rw [Spectrum.scalar_apply,tensor_apply]
  simp_rw [Spectrum.scalar_apply]
  rw [Fintype.prod_sum (κ:=fun _ : I => X)]
  refine sum_congr rfl fun i _ => ?_
  simp [Slide.spectrum,Slide.dual,Tone.matrix,prod_mul_distrib]

theorem scalar_site (T : Tone X) (i : I) (v : X → ℂ) :
    (spectrum (T.power I)).scalar (fun x => v (x i)) =
      Sites.put i ((spectrum T).scalar v) := by
  have u : (fun x : I → X => ∏ j : I, (if j=i then v (x j) else 1)) = (fun x => v (x i)) := by
    funext x;simp
  rw [←u,scalar_power T (fun j x => if j=i then v x else 1),←tensor_point]
  apply congrArg tensor
  funext j
  by_cases h : j=i <;> simp [h]

theorem phase_character (T : Tone X) (z : X) : (spectrum T).Phase fun x => T.χ x z := by
  let φ (x : X) := x - z
  have h : (spectrum T).scalar (fun x => T.χ x z) = line φ (fun _ => 1) := by
    ext x y
    rw [Spectrum.scalar_apply]
    change (∑ i, (Fintype.card X:ℂ)⁻¹ * T.χ (-x) i * T.χ i z * T.χ i y) = _
    have eq (i : X) : (Fintype.card X:ℂ)⁻¹ * T.χ (-x) i * T.χ i z * T.χ i y =
        (Fintype.card X:ℂ)⁻¹ * T.χ (-x+(z+y)) i := by
      rw [T.add,T.add,T.swap z,T.swap y]; ring
    simp_rw [eq]
    rw [←mul_sum,T.orth]
    have e : -x+(z+y) = 0 ↔ φ x = y := by
      rw [neg_add_eq_zero,add_comm z]
      exact (sub_eq_iff_eq_add).symm
    simp [e,mul_ite,line]
  rw [Spectrum.Phase,h]
  refine ⟨line_width _ _,width.of_single ?_⟩
  intro i j k a b
  simp [line,φ] at a b
  exact sub_left_injective (a.trans b.symm)

theorem phase_site (i : I) {u : X → ℂ} (h : (spectrum T).Phase u) :
    (spectrum (T.power I)).Phase fun x => u (x i) := by
  rw [Spectrum.Phase,scalar_site]
  exact Sparse.put h i

theorem character_x (T : Tone X) (a : Bool) : Shared.Characters (spectrum (pair T)) T
    (fun x => pol a x.1) := by
  intro z
  have h := phase_character (pair T) (pol a z,0)
  have e (x : X) : T.χ x 0 = 1 := by rw [T.swap,T.zero]
  simpa only [pair,e,mul_one,pol_move] using h

theorem character_y (T : Tone X) : Shared.Characters (spectrum (pair T)) T
    (fun x => x.2) := by
  intro z
  have h := phase_character (pair T) (0,z)
  have e (x : X) : T.χ x 0 = 1 := by rw [T.swap,T.zero]
  simpa only [pair,e,one_mul] using h
end Switch
end
end Sharp.Abel

-- Sharp.CRowSign
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 140000

variable {X I : Type} {l : ℕ}

variable {ξ : ℕ}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {q r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g p u : ℕ}
open Sharp.Abel.Switch
variable [AddCommGroup X] (T : Tone X)

abbrev Tape (g r : ℕ) (X : Type) := Fin g → Plane r X
def chart (r : ℕ) := Slide.spectrum ((pair T).power (Fin r))
def spect (g r : ℕ) := Slide.spectrum (((pair T).power (Fin r)).power (Fin g))
variable {a : Finset (Fin r)}

def fieldX (s : Assignment a) (i : Fin g) (l : ℕ) (ξ : Tape g r X) :=
  if h : l < a.card then
    let z := ((Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨l,h⟩)
    pol (s z) (ξ i z).1
  else 0
def fieldY (a : Finset (Fin r)) (i : Fin g) (l : ℕ) (ξ : Tape g r X) :=
  if h : l < a.card then (ξ i ((Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨l,h⟩)).2
  else 0

theorem fieldX_ok (s : Assignment a) (i : Fin g) (l : ℕ) :
    Shared.Characters (spect T g r) T (fieldX s i l) := by
  intro z
  by_cases h : l < a.card
  · let j : a := (Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨l,h⟩
    simp only [fieldX,h,dite_true]
    have p := phase_site (T:=pair T) j.val (u:=fun x => T.χ (pol (s j) x.1) z)
      (character_x T (s j) z)
    have q := phase_site (T:=(pair T).power (Fin r)) i
      (u:=fun x => T.χ (pol (s j) (x j).1) z) p
    exact q
  · simp only [fieldX,h,dite_false,T.zero,Spectrum.Phase,Spectrum.scalar_one]
    exact Sparse.one

theorem fieldY_ok (a : Finset (Fin r)) (i : Fin g) (l : ℕ) :
    Shared.Characters (spect T g r) T (fieldY a i l) := by
  intro z
  by_cases h : l < a.card
  · let j : a := (Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm ⟨l,h⟩
    simp only [fieldY,h,dite_true]
    have p := phase_site (T:=pair T) j.val (u:=fun x => T.χ x.2 z) (character_y T z)
    have q := phase_site (T:=(pair T).power (Fin r)) i
      (u:=fun x => T.χ (x j).2 z) p
    exact q
  · simp only [fieldY,h,dite_false,T.zero,Spectrum.Phase,Spectrum.scalar_one]
    exact Sparse.one

def tone (s : Assignment a) (ξ : Plane r X) := ∏ j ∈ a, Switch.sign T (which s j) (ξ j)

theorem sign_eq (s : Assignment a) (i : Fin g) (ξ : Tape g r X) (h : a.card ≤ q) :
    (∏ z : Fin q, T.χ (fieldX s i z ξ) (fieldY a i z ξ)) = tone T s (ξ i) := by
  let u := fun z => T.χ (fieldX s i z ξ) (fieldY a i z ξ)
  change (∏ z : Fin q, u z.val) = _
  rw [Fin.prod_univ_eq_prod_range,←prod_subset (range_mono h) (by
    intro j _ e
    simp [u,fieldX,T.zero,show ¬ j < a.card from mt mem_range.mpr e]),←Fin.prod_univ_eq_prod_range,
    tone,← prod_attach a]
  refine Fintype.prod_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe a)).symm _
    (fun j : a => Switch.sign T (which s j) (ξ i j)) ?_
  intro j
  simp [u,fieldX,fieldY,Switch.sign,which,j.isLt]

theorem tone_chart (s : Assignment a) :
    (chart T r).scalar (tone T s) = payload T s := by
  let t := fun j : Fin r => if j ∈ a then Switch.sign T (which s j)
      else fun _ => (1:ℂ)
  have e : (tone T s : Plane r X → ℂ) = fun x => ∏ j, t j (x j) := by
    ext x
    simp [tone,t,ite_apply,prod_ite_mem]
  rw [e,chart,scalar_power _ t]
  apply congrArg tensor
  funext j
  by_cases hj : j ∈ a <;> simp [t,hj,Switch.chirp]

theorem tone_spect (s : Assignment a) (i : Fin g) :
    (spect T g r).scalar (fun ξ => tone T s (ξ i)) = Sites.put i (payload T s) := by
  rw [spect,scalar_site _ i (tone T s)]
  exact congrArg (Sites.put i) (tone_chart T s)
end RowBatch
end
end Sharp.Abel

-- Sharp.CRowSize
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {X I : Type} {m : ℕ}

variable {σ : ℕ}
variable {ζ : ℂ}
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {q b r : ℕ}

namespace RowBatch
open Sharp.Abel.Schedule
variable {s : Step I X} {g : ℕ}
open Sharp.Abel.Switch
variable [AddCommGroup X] (T : Tone X)
variable {W : Type} [Fintype W] [DecidableEq W] {a t : ℕ}

def window (g t r b : ℕ) := g*(1+t+r*(1+2*b))
def sizeH (g t r b m : ℕ) := window g t r b + g*(r*(m+m))
omit [DecidableEq X] [AddCommGroup X] in
theorem tape_size (ca : Fintype.card X ≤ 2^b) (a r : ℕ) :
    Fintype.card (Tape a r X) ≤ 2^(a*(r*(2*b))) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  rw [mul_comm a,pow_mul,mul_comm r,pow_mul,two_mul,pow_add]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul ca ca) _) _
omit [DecidableEq I] [DecidableEq W] [AddCommGroup X] [DecidableEq X] in
theorem dimension (ha : a ≤ g) (hw : Fintype.card W ≤ 2^a)
    (hi : Fintype.card I ≤ 2^t) (ca : Fintype.card X ≤ 2^b) :
    Fintype.card (W × (Fin a → I × Bits r)) * Fintype.card (Tape a r X) ≤ 2^window g t r b := by
  have h : Fintype.card (Fin a → I × Bits r) ≤ 2^((t+r)*a) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hi) _
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul (Nat.mul_le_mul hw h) (tape_size ca a r)).trans
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold window
  rw [show a+(t+r)*a+a*(r*(2*b))=a*(1+t+r*(1+2*b)) by ring]
  exact Nat.mul_le_mul_right _ ha

theorem bounds_uv (ha : a ≤ g) (ca : Fintype.card X ≤ 2^b) (c : CBound ζ T.matrix m)
    (big : sizeH g t r b m ≤ σ) :
    CBound ζ (spect T a r).U σ ∧ CBound ζ (spect T a r).V σ := by
  have h : CBound ζ (spect T a r).U (a*(r*(m+m))) := by
    have q := CBound.tensor (I:=Fin a) (fun _ =>
      CBound.tensor (I:=Fin r) (fun _ => c.kron c))
    rw [Fintype.card_fin,Fintype.card_fin] at q
    exact q
  have s : Fintype.card (Tape a r X) ≤ 2^(window g t r b) := by
    apply (tape_size ca a r).trans
    apply Nat.pow_le_pow_right (by decide)
    unfold window
    exact Nat.mul_le_mul ha ((Nat.mul_le_mul_left r (Nat.le_add_left _ _)).trans
      (Nat.le_add_left _ _))
  have k : window g t r b + a*(r*(m+m)) ≤ σ :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _).trans big
  exact ⟨h.grow (by omega),fun i j => ((CWeak.inv_nat s).mul (h (-i) j)).mono k⟩
end RowBatch
end
end Sharp.Abel
