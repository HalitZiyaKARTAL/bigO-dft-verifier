import Submission.CostCalculus
import Submission.JointRate
import Submission.WeightedAdjacencyClosed
import Submission.WorkModulus

section

namespace Pro8.CliffordCNOT
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1200000
universe U V

abbrev matrix (cl : Paint) := a (ary cl)

variable {mode : Bool} {cl : Paint} {ι : Type U} {b : Bench mode ι}
  {n y t : ι → ℕ} {f g x : ι → Plane}








end
end Pro8.CliffordCNOT

end

section

namespace Pro8.CliffordCNOT
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1800000
universe U


variable {ι : Type U} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {n : ι → ℕ} {fee : ι → Tape ℂ → ℕ} {g x z : ι → Plane}



def Signed (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → ℕ)
    (fee : ι → Tape ℂ → ℕ) :=
  ∃ (code : Code mode r (p w (ary cl)) (ary cl)) (d : ℕ), ∀ (i : ι) (f : WeightedAdjacency.Line),
    (code.run (bank.use i) (n i,Tape.tab (2^n i) f)).OK
      (Tape.tab (2^n i) (adj (n i) signed f)) (fee i (Tape.tab (2^n i) f)+1)
      (bank.cap d i)






end
end Pro8.CliffordCNOT

end

section

namespace Pro8.CliffordCNOT
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1800000
universe U
abbrev Row := WeightedAdjacency.Line


variable {ι : Type U} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {n : ι → ℕ} {fee : ι → Tape ℂ → ℕ}


def cat (n y t : ℕ) := y*2^n+t

theorem cat_lt {n b y t : ℕ} (hy : y<b) (ht : t<2^n) :
    cat n y t < b*2^n :=
  (Nat.add_lt_add_left ht (y*2^n)).trans_le
    (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hy)

theorem low {n t j : ℕ} (ht : t<2^n) (hj : j<n) (y : ℕ) :
    WeightedAdjacency.flip (cat n y t) j = cat n y (WeightedAdjacency.flip t j) := by
  have h := Nat.mod_add_div (cat n y t ^^^ 2^j) (2^n)
  have lt : 2^j<2^n := Nat.pow_lt_pow_right (by decide) hj
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,cat,DigitArith.mod_join ht,DigitArith.div_join ht,
    Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,Nat.xor_zero,Nat.add_comm,Nat.mul_comm (2^n)] at h
  exact h.symm

theorem high {n t : ℕ} (ht : t<2^n) (j y : ℕ) :
    WeightedAdjacency.flip (cat n y t) (n+j) = cat n (WeightedAdjacency.flip y j) t := by
  have h := Nat.mod_add_div (cat n y t ^^^ 2^(n+j)) (2^n)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,cat,DigitArith.mod_join ht,DigitArith.div_join ht,
    pow_add,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.xor_zero,
    Nat.add_comm,Nat.mul_comm (2^n)] at h
  rw [WeightedAdjacency.flip,pow_add]
  exact h.symm








end
end Pro8.CliffordCNOT

end

section

namespace Pro8.Slab
open Finset OAI.PowerSaving Pro8.WeightedAdjacency Pro8.CliffordCNOT
noncomputable section
set_option maxHeartbeats 1500000
universe u

def rows (k n : ℕ) := 2^(k-n)
def atCell (a n r t : ℕ) := cat a (cat n (r/2^a) t) (r%2^a)
def row (a n j : ℕ) := cat a (j/2^a/2^n) (j%2^a)
def col (a n j : ℕ) := (j/2^a)%2^n
def slice (a n : ℕ) (f : Row) (r t : ℕ) := f (atCell a n r t)
def answer (a n : ℕ) (f : Row) (r : ℕ) := adj n signed (slice a n f r)

variable {a n k r t j : ℕ}

theorem shape (fit : a+n≤k) :
    rows k n = 2^(k-n-a)*2^a ∧ 2^k = 2^(k-n-a)*2^n*2^a := by
  constructor
  · rw [rows,←pow_add,show k-n-a+a=k-n by omega]
  · rw [←pow_add,←pow_add,show k-n-a+n+a=k by omega]

theorem cell_lt (fit : a+n≤k) (hr : r<rows k n) (ht : t<2^n) : atCell a n r t < 2^k := by
  rw [(shape fit).1] at hr
  exact (cat_lt (cat_lt (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a) |>.mpr hr) ht)
    (Nat.mod_lt _ (Nat.two_pow_pos _))).trans_eq (shape fit).2.symm

theorem row_lt (fit : a+n≤k) (hj : j<2^k) : row a n j < rows k n := by
  have bound : j/2^a/2^n<2^(k-n-a) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact hj.trans_eq (shape fit).2
  exact (cat_lt bound (Nat.mod_lt _ (Nat.two_pow_pos a))).trans_eq (shape fit).1.symm

theorem col_lt (a n j : ℕ) : col a n j < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rebuild (a j : ℕ) : cat a (j/2^a) (j%2^a) = j := by
  rw [cat,Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]

theorem cat_div (ht : t<2^a) (j : ℕ) : cat a j t / 2^a = j := DigitArith.div_join ht
theorem cat_mod (ht : t<2^a) (j : ℕ) : cat a j t % 2^a = t := DigitArith.mod_join ht

theorem cell_eq (a n j : ℕ) : atCell a n (row a n j) (col a n j) = j := by
  have h := Nat.mod_lt j (Nat.two_pow_pos a)
  rw [atCell,row,col,cat_div h,cat_mod h,rebuild,rebuild]

theorem trunc (j n x : ℕ) (hj : j<n) : signed (x%2^n) j = signed x j := by
  unfold signed
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [Nat.testBit_mod_two_pow,(mem_range.mp hi).trans hj]

theorem move (a n r t : ℕ) (ht : t<2^n) (j : ℕ) (hj : j<n) :
    WeightedAdjacency.flip (atCell a n r t) (a+j) =
      atCell a n r (WeightedAdjacency.flip t j) ∧
      signed (atCell a n r t/2^a) j = signed t j := by
  constructor
  · rw [atCell,high (Nat.mod_lt _ (Nat.two_pow_pos _)),low ht hj]; rfl
  · rw [atCell,cat_div (Nat.mod_lt _ (Nat.two_pow_pos _)),←trunc j n _ hj,
      cat,DigitArith.mod_join ht]

variable {I : Type u} [Fintype I]
def slab (a : ℕ) (q : I ≃ Fin n) := ∑ j, JordanWigner.generator a (q j).val

theorem on_cell (a r : ℕ) (q : I ≃ Fin n) (f : Row) (ht : t<2^n) :
    slab a q f (atCell a n r t) = answer a n f r t := by
  change JordanWigner.eval f (atCell a n r t) (slab a q) = _
  rw [slab,q.sum_comp (fun j => JordanWigner.generator a j.val),map_sum,answer,adj,
    ←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have h := move a n r t ht j.val j.isLt
  change JordanWigner.generator a j.val f (atCell a n r t) = _
  rw [JordanWigner.apply,h.1,h.2]; rfl

theorem restore (a : ℕ) (q : I ≃ Fin n) (f : Row) (j : ℕ) :
    answer a n f (row a n j) (col a n j) = slab a q f j := by
  rw [←on_cell a _ q f (col_lt ..),cell_eq]

end
end Pro8.Slab

end

section

namespace Pro8.Orbit
open Finset WeightedAdjacency JordanWigner Slab
noncomputable section
set_option maxHeartbeats 2200000

abbrev Move := ℕ × ℂ
structure Frame (a n k : ℕ) where
  g : ℕ → Op
  step : ℕ → ℕ → Move
  fit : a+n≤k
  laws : Laws n g
  apply : ∀ j, j<n → ∀ f y, y<2^k → g j f y = (step j y).2 * f (step j y).1
  bound : ∀ j, j<n → ∀ y, y<2^k → (step j y).1 < 2^k
  pivot : ∀ j, j<n → ∀ y, y<2^k →
    col a n (step j y).1 = WeightedAdjacency.flip (col a n y) j

def walk (p : ℕ → ℕ → Move) : ℕ → ℕ → ℕ → Move
  | 0,_,y => (y,1)
  | d+1,x,y => if x.testBit d then
      let z := walk p d x (p d y).1
      (z.1,(p d y).2*z.2)
    else walk p d x y

variable {a n k d x y t r : ℕ}

theorem decompose (x d : ℕ) :
    x % 2^(d+1) = (if x.testBit d then 2^d else 0) ^^^ (x % 2^d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_trichotomy j d with h | h | h
  · split <;> simp [Nat.testBit_mod_two_pow,Nat.testBit_xor,
      h,h.ne',show j<d+1 by omega]
  · subst j
    cases e : x.testBit d <;> simp [Nat.testBit_mod_two_pow,Nat.testBit_xor,e]
  · split <;> simp [Nat.testBit_mod_two_pow,Nat.testBit_xor,
      h.not_gt,h.ne,show ¬ (j < d+1) by omega]

theorem onto {g : ℕ → Op} (laws : Laws n g) (x : ℕ) (hd : d≤n) :
    Function.Surjective (word g d x) := by
  induction d with
  | zero => exact fun f => ⟨f,rfl⟩
  | succ d ih =>
    rw [word]
    split
    · intro f
      obtain ⟨z,hz⟩ := ih (by omega) (g d f)
      exact ⟨z,by rw [Module.End.mul_apply,hz,←Module.End.mul_apply,laws.unit d hd,
        Module.End.one_apply]⟩
    · exact ih (by omega)

namespace Frame
variable (F : Frame a n k)

theorem path (x : ℕ) (hd : d≤n) (hy : y<2^k) :
    (walk F.step d x y).1 < 2^k ∧
    col a n (walk F.step d x y).1 = col a n y ^^^ (x%2^d) ∧
    ∀ f, word F.g d x f y = (walk F.step d x y).2 * f (walk F.step d x y).1 := by
  induction d generalizing y with
  | zero => simp [word,walk,hy,Nat.mod_one]
  | succ d ih =>
    rw [walk,word,decompose]
    split
    · obtain ⟨ok,piv,run⟩ := ih (by omega) (F.bound d hd y hy)
      refine ⟨ok,?_,fun f => ?_⟩
      · exact piv.trans (by rw [F.pivot d hd y hy,WeightedAdjacency.flip,Nat.xor_assoc])
      · rw [Module.End.mul_apply,F.apply d hd _ y hy,run,mul_assoc]
    · simp only [Nat.zero_xor]
      exact ih (by omega) hy

theorem nonzero (x : ℕ) (hy : y<2^k) : (walk F.step n x y).2 ≠ 0 := by
  obtain ⟨f,hf⟩ := onto F.laws x (le_refl n) (fun _ => 1)
  have h := (F.path x le_rfl hy).2.2 f
  rw [hf] at h
  exact fun e => one_ne_zero (h.trans (by rw [e,zero_mul]))

theorem one_to_one (x : ℕ) {z : ℕ} (hy : y<2^k) (hz : z<2^k)
    (eq : (walk F.step n x y).1 = (walk F.step n x z).1) : y = z := by
  by_contra ne
  obtain ⟨f,hf⟩ := onto F.laws x (le_refl n) (fun i => if y=i then 1 else 0)
  have u := (F.path x le_rfl hy).2.2 f
  have v := (F.path x le_rfl hz).2.2 f
  simp only [hf,ite_true,eq] at u
  simp only [hf,ne,ite_false] at v
  rw [(mul_eq_zero.mp v.symm).resolve_left (F.nonzero x hz),mul_zero] at u
  exact one_ne_zero u

end Frame
end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset WeightedAdjacency JordanWigner Slab
noncomputable section
set_option maxHeartbeats 2100000
variable {a n k d x y t r : ℕ}

theorem seed_col (a n r : ℕ) : col a n (atCell a n r 0) = 0 := by
  rw [col,atCell,cat_div (Nat.mod_lt _ (Nat.two_pow_pos _)),cat_mod (Nat.two_pow_pos _)]

theorem seed_row (a n r : ℕ) : row a n (atCell a n r 0) = r := by
  have h := Nat.mod_lt r (Nat.two_pow_pos a)
  rw [row,atCell,cat_mod h,cat_div h,cat_div (Nat.two_pow_pos _),rebuild]

namespace Frame
variable (F : Frame a n k)

def coord (r t : ℕ) := walk F.step n t (atCell a n r 0)
def entry (j : ℕ) := F.coord (j/2^n) (j%2^n)

include F in
theorem seed_lt (hr : r<rows k n) : atCell a n r 0 < 2^k :=
  cell_lt F.fit hr (Nat.two_pow_pos _)

include F in
theorem row_ok {j : ℕ} (hj : j<2^k) : j/2^n < rows k n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),rows,←pow_add,Nat.sub_add_cancel
    ((Nat.le_add_left ..).trans F.fit)]
  exact hj

theorem legal (hr : r<rows k n) (t : ℕ) :
    (F.coord r t).1 < 2^k ∧ (F.coord r t).2 ≠ 0 :=
  ⟨(F.path t le_rfl (F.seed_lt hr)).1,F.nonzero t (F.seed_lt hr)⟩

theorem real_pivot (hr : r<rows k n) (ht : t<2^n) :
    col a n (F.coord r t).1 = t := by
  rw [coord,(F.path t le_rfl (F.seed_lt hr)).2.1,seed_col,Nat.zero_xor,Nat.mod_eq_of_lt ht]

theorem unique {j z : ℕ} (hj : j<2^k) (hz : z<2^k)
    (eq : (F.entry j).1 = (F.entry z).1) : j=z := by
  have h := F.row_ok hj
  have h' := F.row_ok hz
  have m := Nat.mod_lt j (Nat.two_pow_pos n)
  have m' := Nat.mod_lt z (Nat.two_pow_pos n)
  have same := (F.real_pivot h m).symm.trans
    ((congrArg (col a n) eq).trans (F.real_pivot h' m'))
  rw [entry,entry,same] at eq
  have e := congrArg (row a n) (F.one_to_one _ (F.seed_lt h) (F.seed_lt h') eq)
  rw [seed_row,seed_row] at e
  exact (rebuild n j).symm.trans ((congrArg₂ (CliffordCNOT.cat n) e same).trans (rebuild n z))

theorem covers {y : ℕ} (hy : y<2^k) : ∃ j, j<2^k ∧ (F.entry j).1=y := by
  let p (j : Fin (2^k)) : Fin (2^k) := ⟨(F.entry j.val).1,(F.legal (F.row_ok j.isLt) _).1⟩
  have inj : Function.Injective p := fun i j h =>
    Fin.ext (F.unique i.isLt j.isLt (congrArg Fin.val h))
  obtain ⟨j,hj⟩ := (Finite.surjective_of_injective inj) ⟨y,hy⟩
  exact ⟨j.val,j.isLt,congrArg Fin.val hj⟩

def Frozen (gain : ℕ → Line) :=
  ∀ i, i<n → ∀ j, j<n → ∀ y, y<2^k → gain j (F.step i y).1 = gain j y

def weights (gain : ℕ → Line) (r : ℕ) : Line := fun j => gain j (atCell a n r 0)
def action (gain : ℕ → Line) : Op := ∑ j ∈ range n, ChargedChart.diag (gain j) * F.g j
def pull (f : Line) (r t : ℕ) := (F.coord r t).2 * f (F.coord r t).1

variable {gain : ℕ → Line}

theorem frozen_path (stable : F.Frozen gain) {j : ℕ} (hj : j<n)
    (t : ℕ) (hd : d≤n) (hy : y<2^k) : gain j (walk F.step d t y).1 = gain j y := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    rw [walk]
    split
    · exact (ih (by omega) (F.bound d hd _ hy)).trans (stable d hd j hj y hy)
    · exact ih (by omega) hy

theorem edge (hr : r<rows k n) (t : ℕ) {j : ℕ} (hj : j<n) (f : Line) :
    F.pull (F.g j f) r t = signed t j * F.pull f r (WeightedAdjacency.flip t j) := by
  have h := congrArg (fun p : Op => p f (atCell a n r 0))
    (shift F.laws t hj (le_refl n))
  change word F.g n t (F.g j f) (atCell a n r 0) =
    signed t j * word F.g n (WeightedAdjacency.flip t j) f (atCell a n r 0) at h
  rw [(F.path t le_rfl (F.seed_lt hr)).2.2,
    (F.path (WeightedAdjacency.flip t j) le_rfl (F.seed_lt hr)).2.2] at h
  exact h

theorem basis (stable : F.Frozen gain) (hr : r<rows k n) (f : Line) (t : ℕ) :
    weighted n signed (weights (a := a) (n := n) gain r) (F.pull f r) t =
      F.pull (F.action gain f) r t := by
  let z := F.coord r t
  change _ = z.2 * JordanWigner.eval f z.1 (F.action gain)
  rw [action,map_sum,mul_sum,weighted]
  refine sum_congr rfl fun j hj => ?_
  have inside := mem_range.mp hj
  have fixed : gain j z.1 = weights (a := a) (n := n) gain r j :=
    F.frozen_path stable inside t le_rfl (F.seed_lt hr)
  change _ = z.2 * (gain j z.1 * F.g j f z.1)
  rw [fixed,mul_left_comm z.2,←F.edge hr t inside]
  rfl

end Frame
end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset WeightedAdjacency JordanWigner Slab
noncomputable section
set_option maxHeartbeats 1800000
abbrev Cell := Move × ℂ

def append (p : Cell) (q : Move) : Cell := ((q.1,p.2*(p.1.2*q.2)),-p.2)

theorem equal_moves {p q : Move} (h : q.2 ≠ 0)
    (same : ∀ f : Line, p.2*f p.1=q.2*f q.1) : p=q := by
  have e : p.2=q.2 := by simpa using same (fun _ => 1)
  have f := same fun z => (z:ℂ)
  rw [e] at f
  exact Prod.ext (Nat.cast_injective (mul_left_cancel₀ h f)) e

theorem sign_step (d x : ℕ) (hx : x<2^(d+1)) :
    signed x (d+1) = if x/2^d=0 then signed x d else -signed x d := by
  have b : x/2^d<2 := by rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul hx
  rw [signed,signed,sum_range_succ,pow_add,Nat.testBit_eq_decide_div_mod_eq,
    Nat.mod_eq_of_lt b]
  rcases (show ∀ z:ℕ, z<2 → z=0 ∨ z=1 by omega) _ b with e | e <;> simp [e]

theorem trunc_sign (d x : ℕ) : signed (x%2^d) d = signed x d := by
  unfold signed
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [Nat.testBit_mod_two_pow,mem_range.mp hi]

theorem trunc_walk (p : ℕ → ℕ → Move) (d x y : ℕ) :
    walk p d (x%2^d) y = walk p d x y := by
  suffices ∀ m, m≤d → ∀ z, walk p m (x%2^d) z = walk p m x z from this d le_rfl y
  intro m
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro le z
    rw [walk,walk,Nat.testBit_mod_two_pow,decide_eq_true (show m<d from le),Bool.true_and]
    split <;> simp only [ih (by omega)]

namespace Frame
variable {a n k d x y : ℕ} (F : Frame a n k)

def cell (y d x : ℕ) : Cell := (walk F.step d x y,signed x d)

theorem double (hd : d<n) (hy : y<2^k) (hx : x<2^(d+1)) :
    F.cell y (d+1) x =
      let p := F.cell y d (x%2^d)
      if x/2^d=0 then p else append p (F.step d p.1.1) := by
  have bit : x.testBit d = decide (x/2^d≠0) := by
    have b : x/2^d<2 := by rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul hx
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt b]
    exact decide_eq_decide.mpr ((show ∀ z:ℕ, z<2 → (z=1 ↔ z≠0) by omega) _ b)
  have low : F.cell y d (x%2^d) = F.cell y d x := by rw [cell,cell,trunc_walk,trunc_sign]
  rw [low]
  by_cases e : x/2^d=0
  · simp [e,cell,walk,bit,sign_step d x hx]
  · simp only [e,ite_false]
    refine Prod.ext ?_ ((sign_step d x hx).trans (ite_eq_right e))
    have old := F.path x hd.le hy
    have nz : (walk F.step (d+1) x y).2≠0 := by
      obtain ⟨f,hf⟩ := onto F.laws x (show d+1≤n from hd) (fun _ => 1)
      have ok := (F.path x hd hy).2.2 f
      rw [hf] at ok
      exact fun z => one_ne_zero (ok.trans (by rw [z,zero_mul]))
    refine (equal_moves nz ?_).symm
    intro f
    have h := congrArg (fun z : Op => z f y) (pass F.laws x (le_refl d) hd)
    change word F.g d x (F.g d f) y = signed x d * ((F.g d * word F.g d x) f y) at h
    rw [old.2.2,F.apply d hd f _ old.1] at h
    have sq : signed x d * signed x d = 1 := by
      rw [←sq,signed,←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    simp only [append,cell]
    rw [mul_assoc,mul_assoc,h,←(F.path x hd hy).2.2,word,bit,ite_eq_left (by simp [e]),
      ←mul_assoc,sq,one_mul]

end Frame
end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Slab
noncomputable section
set_option maxHeartbeats 2300000
universe u v

abbrev moveTy := p w sc
abbrev cellTy := p moveTy sc
abbrev Query {ι : Type u} (n k : ι → ℕ) :=
  {j : ι × ℕ × ℕ // j.2.1<n j.1 ∧ j.2.2<2^k j.1}

def Lookup {mode : Bool} {ι : Type u} (b : Bench mode ι) (n k : ι → ℕ)
    (t : Ty) (v : ι → ℕ → ℕ → t.T) :=
  Can mode (fun j : Query n k => b.size j.1.1) (p b.tray (p w w)) t
    (fun j => (b.env j.1.1,j.1.2)) (fun j => v j.1.1 j.1.2.1 j.1.2.2) (fun _ => 0)

variable {mode : Bool} {ι : Type u} {κ : Type v}
  {b : Bench mode ι} {d : Bench mode κ} {m n k : ι → ℕ}
  {F : ∀ i, Frame (m i) (n i) (k i)} {φ : κ → ι} {j y : κ → ℕ}

theorem Lookup.get {t : Ty} {v : ι → ℕ → ℕ → t.T} (h : Lookup b n k t v)
    (read : d.FreeReads b φ) (hj : d.FreeWord j) (hy : d.FreeWord y)
    (hj' : ∀ i, j i<n (φ i)) (hy' : ∀ i, y i<2^k (φ i)) :
    d.Moves (fun _ => 0) t (fun i => v (φ i) (j i) (y i)) := by
  let f (i : κ) : Query n k := ⟨(φ i,j i,y i),hj' i,hy' i⟩
  have input := read.prep.pair (hj.toMoves.pair hy.toMoves)
  exact (input.pipe ((Can.reindex h f).ambient read.covers)).mono fun _ => le_rfl

def Frame.chart {m n k : ℕ} (F : Frame m n k) (y d : ℕ) :=
  Tape.tab (2^d) (F.cell y d)

theorem build (hw : Small b.size fun i => 2^k i)
    (primitive : Lookup b n k moveTy fun i => (F i).step)
    (read : d.FreeReads b φ) (hn : d.FreeWord fun i => n (φ i))
    (hy : d.FreeWord y) (bound : ∀ i, y i<2^k (φ i)) :
    d.Moves (fun i => 2^n (φ i)) (a cellTy)
      (fun i => (F (φ i)).chart (y i) (n (φ i))) := by
  let count i := n (φ i)
  let acc (i : κ) := (F (φ i)).chart (y i)
  let C := d.climbs count (a cellTy) acc
  let E := FreeReads.climbs (t := a cellTy) d count acc
  have init : d.Moves (fun _ => 0) (a cellTy) (fun i => acc i 0) := by
    have x : d.Moves (fun _ => 1) (a cellTy)
        (fun i => Tape.tab 1 fun _ => ((y i,1),1)) :=
      arrayNow (t := cellTy) (.wc 1) (fun i _ => ((y i,1),1))
        ((hy.toMoves.transfer (FreeReads.scan d fun _ => 1)).pair Can.one |>.pair Can.one)
    exact (x.weaken (Dom.const _ 1)).congr fun _ =>
      tape_congr_sized fun _ _ => by simp [Frame.cell,walk,signed]
  refine geometricLoop (t := a cellTy) 2 (by decide) acc hn init ?_
  have token := tokenNow (t := a cellTy) d count acc
  have full : Small d.size (fun i => 2^k (φ i)) := (hw.reindex φ).trans read.covers
  have size : Small C.size (fun t => 2^t.j) :=
    (full.reindex During.i).mono fun t => Nat.pow_le_pow_right (by decide)
      (t.hj.le.trans ((Nat.le_add_left ..).trans (F (φ t.i)).fit))
  have old : C.FreeWord (fun t => 2^t.j) := ⟨(Can.len token size).toPoly _,size⟩
  have next : C.FreeWord (fun t => 2^(t.j+1)) :=
    (old.mul (.wc 2)).congr fun _ => (pow_succ ..).symm
  let width (t : During count) := 2^(t.j+1)
  let D := C.scan width
  let A := FreeReads.scan C width
  have dir : C.FreeWord During.j := climbIndex (t := a cellTy) hn acc
  have x : D.FreeWord During.j := scanIndex next
  have prior := old.transfer A
  let get (z : During width) := (F (φ z.i.i)).cell (y z.i.i) z.i.j (z.j%2^z.i.j)
  have previous : D.Moves (fun _ => 0) cellTy get :=
    Can.pick (t := cellTy) (n := fun z : During width => 2^z.i.j)
      (fun z => (F (φ z.i.i)).cell (y z.i.i) z.i.j)
      (token.transfer A) (x.residue prior).toMoves fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have ok (z : During width) : (get z).1.1 < 2^k (φ z.i.i) :=
    ((F (φ z.i.i)).path _ z.i.hj.le (bound z.i.i)).1
  have addr : D.FreeWord (fun z => (get z).1.1) :=
    ⟨previous.fst.fst.toPoly _,(full.reindex (fun z : During width => z.i.i)).mono
      fun z => (ok z).le⟩
  have q := primitive.get ((A.next E).next read) (dir.transfer A) addr (fun z => z.i.hj) ok
  have upper := (q.fst.pair (previous.snd.mul (previous.fst.snd.mul q.snd))).pair
    (Can.zero.sub previous.snd)
  have cell := (x.div prior).toMoves.branch previous upper
  exact arrayNow (t := cellTy) next (fun t => (F (φ t.i)).cell (y t.i) (t.j+1))
    (cell.congr fun z => by
      rw [(F (φ z.i.i)).double z.i.hj (bound z.i.i) z.hj]
      simp only [append,zero_sub,get])

end
end Pro8.Orbit

end

section

namespace Pro8.Slab
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
noncomputable section
set_option maxHeartbeats 1800000
universe u v

theorem volume_eq {n k : ℕ} (h : n≤k) : rows k n * 2^n = 2^k := by
  rw [rows,←pow_add,Nat.sub_add_cancel h]

theorem rows_le (k n : ℕ) : rows k n ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

def strides (a n : ℕ) := (2^a,2^n)
def cost (a k n : ℕ) (f : Row) (price : Tape ℂ → ℕ) :=
  ∑ r ∈ range (rows k n), price (Tape.tab (2^n) (slice a n f r))

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k n a j : ι → ℕ} {f : ι → Row} {b : Bench mode ι}
  {s : Ty} {u : ι → s.T} {fee : ι → Tape ℂ → ℕ} {I : ι → Type v}

theorem setup (fit : ∀ i, a i+n i≤k i) (hw : Small b.size fun i => 2^k i)
    (ha : b.FreeWord a) (hn : b.FreeWord n) :
    b.Moves (fun i => 2^k i) (p w w) (fun i => strides (a i) (n i)) := by
  have power {v : ι → ℕ} (hv : b.FreeWord v) (le : ∀ i, v i ≤ k i) :
      b.Moves (fun i => 2^k i) w (fun i => 2^v i) :=
    Can.wTwo hv.toMoves.anyCost hv.small
      (hw.mono fun i => Nat.pow_le_pow_right (by decide) (le i))
      (Dom.of_le fun i => (le i).trans Nat.lt_two_pow_self.le)
  exact (power ha fun i => (Nat.le_add_right ..).trans (fit i)).pair
    (power hn fun i => (Nat.le_add_left ..).trans (fit i))

theorem gather (fit : ∀ i, a i+n i≤k i)
    (L : b.FreeWord fun i => 2^a i) (D : b.FreeWord fun i => 2^n i)
    (hj : b.FreeWord j) (hj' : ∀ i, j i<rows (k i) (n i))
    (hf : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i))) :
    b.Moves (fun i => 2^n i) (ary cl)
      (fun i => Tape.tab (2^n i) (slice (a i) (n i) (f i) (j i))) := by
  let E := FreeReads.scan b (fun i => 2^n i)
  have u := ((hj.div L).mul D).transfer E
  have v := ((u.add (scanIndex D)).mul (L.transfer E)).add ((hj.residue L).transfer E)
  refine arrayNow (t := c cl) D (fun i => slice (a i) (n i) (f i) (j i)) ?_
  exact Can.pick (t := c cl) (n := fun t => 2^k t.i) (fun t => f t.i)
    (hf.transfer E) v.toMoves fun t => cell_lt (fit t.i) (hj' t.i) t.hj

def Performs (mode : Bool) (cl : Paint) (bank : Bank r ι) (n : ι → ℕ)
    (task : ι → Row → Row) (fee : ι → Tape ℂ → ℕ) :=
  ∃ (code : Code mode r (p w (ary cl)) (ary cl)) (d : ℕ), ∀ (i : ι) (f : Row),
    (code.run (bank.use i) (n i,Tape.tab (2^n i) f)).OK
      (Tape.tab (2^n i) (task i f)) (fee i (Tape.tab (2^n i) f)+1)
      (bank.cap d i)

def collected (g : Row → Row) (a k n : ℕ) (f : Row) :=
  Tape.tab (rows k n) fun r => Tape.tab (2^n) (g (slice a n f r))

variable {task : ι → Row → Row} {dest : ι → Row}

theorem rackTask (fit : ∀ i, a i+n i≤k i) (hw : Small bank.B fun i => 2^k i)
    (h : Performs mode cl bank n task fee) (hn : (ctx mode bank u).FreeWord n)
    (L : (ctx mode bank u).FreeWord fun i => 2^a i)
    (D : (ctx mode bank u).FreeWord fun i => 2^n i)
    (hf : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i))) :
    Able mode bank s (matrix cl) u (fun i => collected (task i) (a i) (k i) (n i) (f i))
      (fun i => 2*2^k i) (fun i => cost (a i) (k i) (n i) (f i) (fee i)) := by
  let b := ctx mode bank u
  let R i := rows (k i) (n i)
  let E := FreeReads.scan (ctx mode bank u) R
  let F := bank.comap (During.i (n := R))
  have N : b.FreeWord (fun i => 2^k i) := ⟨(Can.len hf hw).toPoly _,hw⟩
  have len : b.FreeWord R := (N.div D).congr fun i => by
    rw [←volume_eq ((Nat.le_add_left ..).trans (fit i)),Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have LL := L.transfer E
  have DD := D.transfer E
  have tab := gather (b := b.scan R) (a := fun e : During R => a e.i) (k := fun e => k e.i)
    (n := fun e => n e.i) (f := fun e => f e.i) (fun e => fit e.i)
    LL DD (scanIndex len) (fun e => e.hj) (hf.transfer E)
  have req := Able.of_can (b := F) ((hn.toMoves.transfer E).anyCost.pair tab)
  let x i y := slice (a i) (n i) (f i) y
  let price i y := fee i (Tape.tab (2^n i) (x i y))
  obtain ⟨code,d,h⟩ := h
  have run : Able mode F (p w (ary cl)) (ary cl)
      (fun e => (n e.i,Tape.tab (2^n e.i) (x e.i e.j)))
      (fun e => Tape.tab (2^n e.i) (task e.i (x e.i e.j)))
      (fun _ => 0) (fun e => price e.i e.j) :=
    ⟨code,1,d,fun e => (h e.i (x e.i e.j)).mono (by simp [price,Nat.add_comm]) le_rfl⟩
  have done := Able.tab (t := ary cl)
    (v := fun i y => Tape.tab (2^n i) (task i (x i y)))
    (Wb := fun i _ => 2^n i+0) (Zb := fun i y => 0 + price i y)
    (Able.of_can (b := bank) len.toMoves) (req.comp run) len.small
  refine done.mono (fun i => ?_) fun _ => by simp [cost,price,x,R]
  simp only [zero_add,add_zero,sum_const,card_range,smul_eq_mul,R,
    volume_eq ((Nat.le_add_left ..).trans (fit i))]
  have := rows_le (k i) (n i)
  omega

theorem putTask
    (eq : ∀ i t, task i (slice (a i) (n i) (f i) (row (a i) (n i) t)) (col (a i) (n i) t) = dest i t)
    (fit : ∀ i, a i+n i≤k i)
    (N : b.FreeWord fun i => 2^k i) (L : b.FreeWord fun i => 2^a i)
    (D : b.FreeWord fun i => 2^n i)
    (hf : b.Moves (fun _ => 0) (matrix cl) (fun i => collected (task i) (a i) (k i) (n i) (f i))) :
    b.Moves (fun i => 2^k i) (ary cl)
      (fun i => Tape.tab (2^k i) (dest i)) := by
  let E := FreeReads.scan b (fun i => 2^k i)
  have j := scanIndex N
  have lo := L.transfer E
  have mid := D.transfer E
  have z := j.div lo
  have ix := ((z.div mid).mul lo).add (j.residue lo)
  have read := Can.pick (t := ary cl) (n := fun t : During (fun i => 2^k i) => rows (k t.i) (n t.i))
    (fun t y => Tape.tab (2^n t.i) (task t.i (slice (a t.i) (n t.i) (f t.i) y)))
    (hf.transfer E) ix.toMoves fun t => row_lt (fit t.i) t.hj
  have out := Can.pick (t := c cl) (n := fun t : During (fun i => 2^k i) => 2^n t.i)
    (fun t => task t.i (slice (a t.i) (n t.i) (f t.i) (row (a t.i) (n t.i) t.j)))
    read (z.residue mid).toMoves fun t => col_lt (a t.i) (n t.i) t.j
  exact arrayNow (t := c cl) N (fun i => dest i)
    (out.congr fun t => eq t.i t.j)


variable [∀ i, Fintype (I i)]


end
end Pro8.Slab

end

section

namespace Pro8.Slab
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.CliffordCNOT
noncomputable section
set_option maxHeartbeats 2000000
universe u v
variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k n a : ι → ℕ} {f : ι → Row} {s : Ty} {u : ι → s.T} {charge : ι → Tape ℂ → ℕ}
  {I : ι → Type v} [∀ i, Fintype (I i)] {hdr : Ty} {head : ι → hdr.T} {fee : ι → ℕ}

theorem runTask {task : ι → Row → Row} {dest : ι → Row}
    (eq : ∀ i t, task i (slice (a i) (n i) (f i) (row (a i) (n i) t)) (col (a i) (n i) t) = dest i t)
    (fit : ∀ i, a i+n i≤k i)
    (hw : Small bank.B fun i => 2^k i)
    (ha : (ctx mode bank u).FreeWord a) (hn : (ctx mode bank u).FreeWord n)
    (hf : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i)))
    (h : Performs mode cl bank n task charge) :
    Able mode bank s (ary cl) u
      (fun i => Tape.tab (2^k i) (dest i))
      (fun i => 4*2^k i) (fun i => cost (a i) (k i) (n i) (f i) (charge i)) := by
  let b := ctx mode bank u
  let v i := strides (a i) (n i)
  let w' i := collected (task i) (a i) (k i) (n i) (f i)
  let E := FreeReads.extend (t := p w w) b v
  let d := b.extend (p w w) v
  let F := FreeReads.extend (t := matrix cl) d w'
  have N : b.FreeWord fun i => 2^k i := ⟨(Can.len hf hw).toPoly _,hw⟩
  have read : d.Moves (fun _ => 0) (p w w) v := newestMoves (t := p w w) b v
  have L : d.FreeWord (fun i => 2^a i) :=
    ⟨read.fst.toPoly _,hw.mono fun i => Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right ..).trans (fit i))⟩
  have D : d.FreeWord (fun i => 2^n i) :=
    ⟨read.snd.toPoly _,hw.mono fun i => Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left ..).trans (fit i))⟩
  have start := Able.of_can (b := bank) (setup fit hw ha hn)
  have work := rackTask (task := task) (s := p s (p w w)) (u := fun i => (u i,v i)) (f := f)
    fit hw h (hn.transfer E) L D (hf.transfer E)
  have finish := putTask (task := task) (b := d.extend (matrix cl) w') (f := f) eq fit
    (N.transfer (F.next E)) (L.transfer F) (D.transfer F) (newestMoves (t := matrix cl) d w')
  exact (start.save (work.save (Able.of_can finish))).mono (fun _ => by omega)
    fun _ => by simp

theorem run (q : ∀ i, I i ≃ Fin (n i)) (fit : ∀ i, a i+n i≤k i)
    (hw : Small bank.B fun i => 2^k i)
    (ha : (ctx mode bank u).FreeWord a) (hn : (ctx mode bank u).FreeWord n)
    (hf : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^k i) (f i)))
    (h : Signed mode cl bank n charge) :
    Able mode bank s (ary cl) u
      (fun i => Tape.tab (2^k i) (slab (a i) (q i) (f i)))
      (fun i => 4*2^k i) (fun i => cost (a i) (k i) (n i) (f i) (charge i)) :=
  runTask (task := fun i => adj (n i) signed) (f := f)
    (fun i t => restore (a i) (q i) (f i) t) fit hw ha hn hf h

theorem signed (q : ∀ i, I i ≃ Fin (n i)) (fit : ∀ i, a i+n i≤k i)
    (hw : Small bank.B fun i => 2^k i)
    (ha : (JointSelector.antimix mode bank head).FreeWord a)
    (hn : (JointSelector.antimix mode bank head).FreeWord n)
    (h : Signed mode cl bank n (fun i _ => fee i)) :
    MixedLifts.Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => slab (a i) (q i)) (fun i => 4*2^k i) (fun i => rows (k i) (n i)*fee i) := by
  let F := bank.comap (Prod.fst : ι × Row → ι)
  let src (t : ι × Row) := (head t.1,Tape.tab (2^k t.1) t.2)
  let b := ctx (s := p hdr (ary cl)) mode F src
  have E : b.FreeReads (JointSelector.antimix mode bank head) Prod.fst :=
    ⟨Can.first, Small.self _⟩
  have apply : Signed mode cl F (fun t => n t.1) (fun t _ => fee t.1) := by
    obtain ⟨code,d,ok⟩ := h
    exact ⟨code,d,fun t => ok t.1⟩
  have chosen := run (bank := F) (s := p hdr (ary cl)) (u := src)
    (I := fun t => I t.1) (f := Prod.snd) (a := fun t => a t.1) (k := fun t => k t.1)
    (fun t => q t.1) (fun t => fit t.1) (hw.reindex Prod.fst)
    (ha.transfer E) (hn.transfer E) Can.second apply
  exact chosen.mono (fun _ => le_rfl) fun _ => by simp [cost]


end
end Pro8.Slab

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open OAI.PowerSaving.DirectDriver Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1700000
universe u

abbrev Vec := WeightedAdjacency.Line
def requestRow (n : ℕ) (v x : Vec) := encode (n,v,x,fun _ => 0)
def charge (n : ℕ) (v x : Vec) (fee : Tape ℂ → ℕ) (j : ℕ) :=
  fee (Tape.tab (2^n) (input n v x j))
def feeRow (n : ℕ) (v x : Vec) (fee : Tape ℂ → ℕ) :=
  ∑ j ∈ range 4, charge n v x fee j

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {n : ι → ℕ} {fee : ι → Tape ℂ → ℕ}

theorem kernel (hw : Small bank.B (fun i => 2^n i))
    (h : CliffordCNOT.Signed mode cl bank n fee) (v x : ι → Vec) :
    Able mode bank (sourceTy cl) (ary cl)
      (fun i => requestRow (n i) (v i) (x i))
      (fun i => Tape.tab (2^n i) (weighted (n i) signed (v i) (x i)))
      (fun i => 6*2^n i + 4) (fun i => feeRow (n i) (v i) (x i) (fee i)) := by
  obtain ⟨code,d,ok⟩ := h
  let b : Bank (ports cl w) ι :=
    ⟨bank.B,bank.ext,fun i u => (Bill.one u).pass (code.run (bank.use i))⟩
  let pay i j := 1 + (charge (n i) (v i) (x i) (fee i) j + 1)
  have valid (i : ι) (j : ℕ) (_ : j<4) :
      (b.use i (request (hdr := w) (n i) (n i) (v i) (x i) j)).OK
        (response (n i) signed (v i) (x i) j) (pay i j) (b.cap d i) :=
    (Bill.one_ok _ _).pass (f := code.run (bank.use i))
      (ok i (input (n i) (v i) (x i) j))
  have go := weighted_paid (mode := mode) (bank := b) (s := sourceTy cl)
    (u := fun i => requestRow (n i) (v i) (x i)) (head := n) (n := n) (v := v) (x := x)
    (y := fun _ _ => 0) (e := fun _ => signed)
    ⟨Can.first.toPoly _,hw.mono fun _ => Nat.lt_two_pow_self.le⟩ hw Can.first
    Can.second.fst Can.second.snd.fst Can.second.snd.snd pay d valid
  let adapter : Code mode r (p w (ary cl)) (ary cl) := .comp (.atom .id) code
  obtain ⟨body,C,e,hbody⟩ := go.snd
  refine ⟨inlinePort adapter body,C+8,e,fun i => ?_⟩
  rw [inlinePort_run adapter (bank.use i) (b.use i) (fun _ => rfl)]
  have hb := hbody i
  simp only [result,zero_add,pay,sum_add_distrib,sum_const,card_range,smul_eq_mul] at hb
  refine hb.mono ?_ le_rfl
  simp only [Nat.add_mul,feeRow]
  omega

end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Slab
noncomputable section
set_option maxHeartbeats 2400000
universe u v

abbrev rowTy (cl : Paint) := p (a cellTy) (ary cl)
namespace Frame
variable {m n k : ℕ} (F : Frame m n k)
def lane (gain : ℕ → Vec) (x : Vec) (r : ℕ) :=
  (F.chart (atCell m n r 0) n, Tape.tab (2^n)
    (weighted n signed (weights (a := m) (n := n) gain r) (F.pull x r)))
def invoice (gain : ℕ → Vec) (x : Vec) (r : ℕ) (fee : Tape ℂ → ℕ) :=
  feeRow n (weights (a := m) (n := n) gain r) (F.pull x r) fee
end Frame

variable {mode : Bool} {cl : Paint} {ι : Type u} {κ : Type v} {r : Port}
  {b : Bench mode ι} {d : Bench mode κ} {m n k : ι → ℕ}
  {F : ∀ i, Frame (m i) (n i) (k i)} {gain : ι → ℕ → Vec}
  {φ : κ → ι} {row : κ → ℕ} {x : κ → Vec}

theorem prepare
    (scalar : Lookup b n k sc gain) (read : d.FreeReads b φ)
    (hn : d.FreeWord fun i => n (φ i))
    (D : d.FreeWord fun i => 2^n (φ i))
    (seed : d.FreeWord fun i => atCell (m (φ i)) (n (φ i)) (row i) 0)
    (hr : ∀ i, row i < rows (k (φ i)) (n (φ i)))
    (hx : d.Moves (fun _ => 0) (ary cl) fun i => Tape.tab (2^k (φ i)) (x i))
    (chart : d.Moves (fun _ => 0) (a cellTy) fun i =>
      (F (φ i)).chart (atCell (m (φ i)) (n (φ i)) (row i) 0) (n (φ i))) :
    d.Moves (fun i => 2^n (φ i)) (sourceTy cl)
      (fun i => requestRow (n (φ i)) (Frame.weights (a := m (φ i)) (n := n (φ i))
        (gain (φ i)) (row i)) ((F (φ i)).pull (x i) (row i))) := by
  let width i := n (φ i)
  let N i := 2^width i
  let A := FreeReads.scan d width
  let E := FreeReads.scan d N
  have val := scalar.get (A.next read) (scanIndex hn) (seed.transfer A) (fun z => z.hj)
    (fun z => (F (φ z.i)).seed_lt (hr z.i))
  have wts := arrayNow (t := sc) hn
    (fun i => Frame.weights (a := m (φ i)) (n := n (φ i)) (gain (φ i)) (row i)) val
  have token := Can.pick (t := cellTy) (n := fun z : During N => N z.i)
    (fun z => (F (φ z.i)).cell (atCell (m (φ z.i)) (n (φ z.i)) (row z.i) 0) (width z.i))
    (chart.transfer E) (scanIndex D).toMoves fun z => z.hj
  have sample := Can.pick (t := c cl) (n := fun z : During N => 2^k (φ z.i))
    (fun z => x z.i) (hx.transfer E) token.fst.fst
    fun z => ((F (φ z.i)).legal (hr z.i) z.j).1
  have data := arrayNow (t := c cl) D (fun i => (F (φ i)).pull (x i) (row i))
    (token.fst.snd.mul sample)
  have blank := arrayNow (t := c cl) D (fun _ _ => 0) Can.zero
  exact hn.toMoves.anyCost.pair
    ((wts.mono fun _ => Nat.lt_two_pow_self.le).pair (data.pair blank))

variable {bank : Bank r κ} {s : Ty} {u : κ → s.T} {fee : κ → Tape ℂ → ℕ}

theorem one_row (hw : Small b.size fun i => 2^k i)
    (primitive : Lookup b n k moveTy fun i => (F i).step)
    (scalar : Lookup b n k sc gain)
    (read : (ctx mode bank u).FreeReads b φ)
    (hn : (ctx mode bank u).FreeWord fun i => n (φ i))
    (D : (ctx mode bank u).FreeWord fun i => 2^n (φ i))
    (L : (ctx mode bank u).FreeWord fun i => 2^m (φ i))
    (index : (ctx mode bank u).FreeWord row)
    (hr : ∀ i, row i < rows (k (φ i)) (n (φ i)))
    (hx : (ctx mode bank u).Moves (fun _ => 0) (ary cl) fun i => Tape.tab (2^k (φ i)) (x i))
    (run : CliffordCNOT.Signed mode cl bank (fun i => n (φ i)) fee) :
    Able mode bank s (rowTy cl) u
      (fun i => (F (φ i)).lane (gain (φ i)) (x i) (row i))
      (fun i => 8*2^n (φ i)+4) (fun i => (F (φ i)).invoice (gain (φ i)) (x i) (row i) (fee i)) := by
  let base := ctx mode bank u
  let y i := atCell (m (φ i)) (n (φ i)) (row i) 0
  have seed : base.FreeWord y :=
    ((((index.div L).mul D).add (.wc 0)).mul L).add (index.residue L)
  let table i := (F (φ i)).chart (y i) (n (φ i))
  let C := base.extend (a cellTy) table
  let E := FreeReads.extend (t := a cellTy) base table
  have make := Able.of_can (b := bank) (build hw primitive read hn seed
    (fun i => (F (φ i)).seed_lt (hr i)))
  have saved : C.Moves (fun _ => 0) (a cellTy) table := newestMoves (t := a cellTy) base table
  have req := prepare (d := C) (F := F) (x := x) (row := row) scalar (E.next read)
    (hn.transfer E) (D.transfer E) (seed.transfer E) hr (hx.transfer E) saved
  have act := kernel D.small run
    (fun i => Frame.weights (a := m (φ i)) (n := n (φ i)) (gain (φ i)) (row i))
    (fun i => (F (φ i)).pull (x i) (row i))
  have whole := (Able.of_can (b := bank) saved).fork ((Able.of_can req).comp act)
  exact (make.save whole).mono (fun _ => by simp only [id_eq]; omega) fun _ => by simp [Frame.invoice]

end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Slab
noncomputable section
set_option maxHeartbeats 2400000
universe u
namespace Frame
variable {m n k : ℕ} (F : Frame m n k) (gain : ℕ → Vec) (x : Vec)

def board := Tape.tab (rows k n) (F.lane gain x)
def answer (r : ℕ) :=
  weighted n signed (weights (a := m) (n := n) gain r) (F.pull x r)
def write (j : ℕ) := ((F.entry j).1,(F.entry j).2⁻¹ * F.answer gain x (j/2^n) (j%2^n))

theorem emit (stable : F.Frozen gain) (blank : ℂ) :
    Tape.sow (2^k) (2^k) blank (F.write gain x) = Tape.tab (2^k) (F.action gain x) := by
  refine Tape.ext_look (Tape.len_sow ..) blank fun i hi => ?_
  rw [Tape.len_sow] at hi
  obtain ⟨j,hj,eq⟩ := F.covers hi
  have last : ∀ z, j<z → z<2^k → (F.write gain x z).1 ≠ i :=
    fun z hz hz' u => hz.ne (F.unique hj hz' (eq.trans u.symm))
  rw [Tape.look_tab,ite_eq_left hi,Tape.sow_look_written (f := F.write gain x) hi hj eq last]
  have legal : (F.entry j).2 ≠ 0 := (F.legal (F.row_ok hj) (j%2^n)).2
  rw [write,answer,F.basis stable (F.row_ok hj)]
  change (F.entry j).2⁻¹ * ((F.entry j).2 * (F.action gain x) (F.entry j).1) = _
  rw [inv_mul_cancel_left₀ legal,eq]

end Frame

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {m n k : ι → ℕ} {F : ∀ i, Frame (m i) (n i) (k i)} {gain : ι → ℕ → Vec}
  {x : ι → Vec}

theorem scatter (N : b.FreeWord fun i => 2^k i) (D : b.FreeWord fun i => 2^n i)
    (stable : ∀ i, (F i).Frozen (gain i))
    (board : b.Moves (fun _ => 0) (a (rowTy cl)) fun i => (F i).board (gain i) (x i)) :
    b.Moves (fun i => 2^k i) (ary cl)
      (fun i => Tape.tab (2^k i) ((F i).action (gain i) (x i))) := by
  let size i := 2^k i
  let E := FreeReads.scan b size
  have j := scanIndex N
  have step := D.transfer E
  have r := j.div step
  have t := j.residue step
  let slot (z : During size) := z.j/2^n z.i
  have read := Can.pick (t := rowTy cl) (n := fun z : During size => rows (k z.i) (n z.i))
    (fun z => (F z.i).lane (gain z.i) (x z.i))
    (board.transfer E) r.toMoves fun z => (F z.i).row_ok z.hj
  have token := Can.pick (t := cellTy) (n := fun z : During size => 2^n z.i)
    (fun z => (F z.i).cell (atCell (m z.i) (n z.i) (slot z) 0) (n z.i))
    read.fst t.toMoves fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have val := Can.pick (t := c cl) (n := fun z : During size => 2^n z.i)
    (fun z => (F z.i).answer (gain z.i) (x z.i) (slot z))
    read.snd t.toMoves fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  have inverse := token.fst.snd.inv fun z =>
    ((F z.i).legal ((F z.i).row_ok z.hj) (z.j%2^n z.i)).2
  have out := token.fst.fst.pair (inverse.mul val)
  exact (scatterNow (t := c cl) N (fun i => (F i).write (gain i) (x i)) out).congr
    fun i => (F i).emit (gain i) (x i) (stable i) _

end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency Pro8.Slab
noncomputable section
set_option maxHeartbeats 2600000
universe u v

def Frame.total {m n k : ℕ} (F : Frame m n k) (gain : ℕ → Vec) (x : Vec) (fee : Tape ℂ → ℕ) :=
  ∑ j ∈ range (rows k n), F.invoice gain x j fee

variable {mode : Bool} {cl : Paint} {ι : Type u} {κ : Type v} {r : Port}
  {b : Bench mode ι} {m n k : ι → ℕ}
  {F : ∀ i, Frame (m i) (n i) (k i)} {gain : ι → ℕ → Vec}
  {φ : κ → ι} {x : κ → Vec} {bank : Bank r κ} {s : Ty} {u : κ → s.T}
  {fee : κ → Tape ℂ → ℕ}

theorem rack (hw : Small b.size fun i => 2^k i)
    (primitive : Lookup b n k moveTy fun i => (F i).step)
    (scalar : Lookup b n k sc gain)
    (read : (ctx mode bank u).FreeReads b φ)
    (hn : (ctx mode bank u).FreeWord fun i => n (φ i))
    (D : (ctx mode bank u).FreeWord fun i => 2^n (φ i))
    (L : (ctx mode bank u).FreeWord fun i => 2^m (φ i))
    (hx : (ctx mode bank u).Moves (fun _ => 0) (ary cl) fun i => Tape.tab (2^k (φ i)) (x i))
    (h : CliffordCNOT.Signed mode cl bank (fun i => n (φ i)) fee) :
    Able mode bank s (a (rowTy cl)) u (fun i => (F (φ i)).board (gain (φ i)) (x i))
      (fun i => 13*2^k (φ i)) (fun i => (F (φ i)).total (gain (φ i)) (x i) (fee i)) := by
  let C := ctx mode bank u
  let R i := rows (k (φ i)) (n (φ i))
  let E := FreeReads.scan C R
  let K := bank.comap (During.i (n := R))
  have size := (hw.reindex φ).trans read.covers
  have N : C.FreeWord (fun i => 2^k (φ i)) := ⟨(Can.len hx size).toPoly _,size⟩
  have fit i := (Nat.le_add_left ..).trans (F (φ i)).fit
  have num : C.FreeWord R := (N.div D).congr fun i => by
    rw [←volume_eq (fit i),Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have sig : CliffordCNOT.Signed mode cl K (fun z => n (φ z.i)) (fun z => fee z.i) := by
    obtain ⟨c,d,ok⟩ := h
    exact ⟨c,d,fun z => ok z.i⟩
  have hd := D.transfer E
  have hl := L.transfer E
  have act := one_row (cl := cl) (bank := K) (s := p s w) (u := fun z => (u z.i,z.j))
    (x := fun z : During R => x z.i) hw primitive scalar (E.next read)
    (hn.transfer E) hd hl (scanIndex num) (fun z => z.hj) (hx.transfer E) sig
  have done := Able.tab (t := rowTy cl)
    (v := fun i => (F (φ i)).lane (gain (φ i)) (x i))
    (Wb := fun i _ => 8*2^n (φ i)+4)
    (Zb := fun i j => (F (φ i)).invoice (gain (φ i)) (x i) j (fee i))
    (Able.of_can (b := bank) num.toMoves) act num.small
  refine done.mono (fun i => ?_) fun _ => by simp [Frame.total,R]
  simp only [R,sum_const,card_range,smul_eq_mul,Nat.mul_add,
    Nat.mul_left_comm (rows (k (φ i)) (n (φ i))) 8,volume_eq (fit i)]
  have := rows_le (k (φ i)) (n (φ i))
  omega

theorem paid (hw : Small b.size fun i => 2^k i)
    (primitive : Lookup b n k moveTy fun i => (F i).step)
    (scalar : Lookup b n k sc gain)
    (stable : ∀ i, (F i).Frozen (gain i))
    (read : (ctx mode bank u).FreeReads b φ)
    (hm : (ctx mode bank u).FreeWord fun i => m (φ i))
    (hn : (ctx mode bank u).FreeWord fun i => n (φ i))
    (hx : (ctx mode bank u).Moves (fun _ => 0) (ary cl) fun i => Tape.tab (2^k (φ i)) (x i))
    (h : CliffordCNOT.Signed mode cl bank (fun i => n (φ i)) fee) :
    Able mode bank s (ary cl) u
      (fun i => Tape.tab (2^k (φ i)) ((F (φ i)).action (gain (φ i)) (x i)))
      (fun i => 15*2^k (φ i)) (fun i => (F (φ i)).total (gain (φ i)) (x i) (fee i)) := by
  let C := ctx mode bank u
  let v i := strides (m (φ i)) (n (φ i))
  let data i := (F (φ i)).board (gain (φ i)) (x i)
  let E := FreeReads.extend (t := p w w) C v
  let c := C.extend (p w w) v
  let J := FreeReads.extend (t := a (rowTy cl)) c data
  have size := (hw.reindex φ).trans read.covers
  have N : C.FreeWord (fun i => 2^k (φ i)) := ⟨(Can.len hx size).toPoly _,size⟩
  have saved : c.Moves (fun _ => 0) (p w w) v := newestMoves (t := p w w) C v
  have L : c.FreeWord (fun i => 2^m (φ i)) :=
    ⟨saved.fst.toPoly _,size.mono fun i => Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right ..).trans (F (φ i)).fit)⟩
  have D : c.FreeWord (fun i => 2^n (φ i)) :=
    ⟨saved.snd.toPoly _,size.mono fun i => Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left ..).trans (F (φ i)).fit)⟩
  have start := Able.of_can (b := bank)
    (Slab.setup (k := fun i => k (φ i)) (fun i => (F (φ i)).fit) size hm hn)
  have fill := rack (bank := bank) (s := p s (p w w)) (u := fun i => (u i,v i))
    (x := x) hw primitive scalar (E.next read) (hn.transfer E) D L (hx.transfer E) h
  have out := scatter (b := c.extend (a (rowTy cl)) data) (F := fun i => F (φ i))
    (x := x) (gain := fun i => gain (φ i)) (N.transfer (J.next E)) (D.transfer J)
    (fun i => stable (φ i)) (newestMoves (t := a (rowTy cl)) c data)
  exact (start.save (fill.save (Able.of_can out))).mono
    (fun _ => by simp only [id_eq]; omega) fun _ => by simp

end
end Pro8.Orbit

end

section

namespace Pro8.Orbit
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 2100000
universe u

theorem Frame.constant {m n k : ℕ} (F : Frame m n k) (gain : ℕ → Vec) (x : Vec) (q : ℕ) :
    F.total gain x (fun _ => q) = 4 * Slab.rows k n * q := by
  simp only [total,invoice,feeRow,charge,sum_const,card_range,smul_eq_mul]
  ring

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {m n k : ι → ℕ} {F : ∀ i, Frame (m i) (n i) (k i)} {gain : ι → ℕ → Vec}
  {hdr : Ty} {head : ι → hdr.T} {price : ι → ℕ}

theorem execute (hw : Small bank.B fun i => 2^k i)
    (hm : (ctx mode bank head).FreeWord m) (hn : (ctx mode bank head).FreeWord n)
    (primitive : Lookup (ctx mode bank head) n k moveTy fun i => (F i).step)
    (scalar : Lookup (ctx mode bank head) n k sc gain)
    (stable : ∀ i, (F i).Frozen (gain i))
    (h : CliffordCNOT.Signed mode cl bank n (fun i _ => price i)) :
    MixedLifts.Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => (F i).action (gain i)) (fun i => 15*2^k i)
      (fun i => 4*Slab.rows (k i) (n i)*price i) := by
  let K := bank.comap (Prod.fst : ι × Vec → ι)
  let src (t : ι × Vec) := (head t.1,Tape.tab (2^k t.1) t.2)
  let b := ctx (s := p hdr (ary cl)) mode K src
  have E : b.FreeReads (ctx mode bank head) Prod.fst := ⟨Can.first, Small.self _⟩
  have solver : CliffordCNOT.Signed mode cl K (fun t => n t.1) (fun t _ => price t.1) := by
    obtain ⟨code,d,ok⟩ := h
    exact ⟨code,d,fun t => ok t.1⟩
  have act := paid (bank := K) (s := p hdr (ary cl)) (u := src) (x := Prod.snd)
    hw primitive scalar stable E (hm.transfer E) (hn.transfer E) Can.second solver
  exact act.mono (fun _ => le_rfl) fun _ => by simp [Frame.constant]


end
end Pro8.Orbit

end

section

namespace Pro8.PackedTags
open Finset Pro8.ListCode64 Pro8.ChargedChart Pro8.Orbit
noncomputable section
set_option maxHeartbeats 1700000

variable {a k d y j t : ℕ}

def numbering (a : ℕ) : Index a ≃ Fin (width a) :=
  Equiv.ofBijective (fun i => ⟨place i,place_lt i⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · exact fun _ _ h => place_inj (congrArg Fin.val h)
    · simp [width,Index,Fintype.card_fin]
      exact (Fintype.card_fin _).symm)

def effect (a k j t : ℕ) : Move :=
  if h : j<width a then ChargedChart.walk ((numbering a).symm ⟨j,h⟩) t k else (t,1)






end
end Pro8.PackedTags

end

section

namespace Pro8.SpinBlock
open Finset OAI.PowerSaving Pro8.WeightedAdjacency Pro8.Orbit
noncomputable section
set_option maxHeartbeats 1900000

structure Shape where
  k : ℕ
  m : ℕ
  d : ℕ
  pos : 0<d
  fit : m*d + m ≤ k

namespace Shape
variable (s : Shape)



variable {i j : ℕ}










end Shape
end
end Pro8.SpinBlock

end

section

namespace Pro8.SpinBlock
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1700000
universe u v

abbrev toolsTy := p (a w) (a sc)
def tools (k : ℕ) : toolsTy.T :=
  (Tape.tab (k+1) (fun i => 2^i),Tape.tab (2^k) (fun x => signed x k))

theorem sign_lsb (k x : ℕ) : signed x (k+1) =
    if x%2 = 0 then signed (x/2) k else -signed (x/2) k := by
  have next (j : ℕ) : x.testBit (j+1) = (x/2).testBit j := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,pow_succ',
      Nat.div_div_eq_div_mul]
  rw [signed,signed,sum_range_succ',pow_add]
  simp only [next]
  have lo : x.testBit 0 = decide (x/2^0%2=1) := Nat.testBit_eq_decide_div_mod_eq
  rw [pow_zero,Nat.div_one] at lo
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h|h <;> simp [lo,h]

theorem sign_window {j k : ℕ} (hj : j≤k) (x : ℕ) :
    signed (x%2^j) k = signed x j := by
  induction k, hj using Nat.le_induction with
  | base => exact Orbit.trunc_sign j x
  | succ k h ih =>
    have lt := (Nat.mod_lt x (Nat.two_pow_pos j)).trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [Orbit.sign_step k _ (lt.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))),
      Nat.div_eq_of_lt lt,ite_eq_left rfl,ih]

theorem numeral_work (k : ℕ) : k+1+(∑ j ∈ range (k+1),j) ≤ 2*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

variable {mode : Bool} {ι : Type u} {κ : Type v} {b : Bench mode ι}
  {k x j : ι → ℕ} {d : Bench mode κ} {φ : κ → ι}

theorem prepare (hk : b.FreeWord k) (hw : Small b.size (fun i => 2^k i)) :
    b.Moves (fun i => 2^k i) toolsTy (fun i => tools (k i)) := by
  have phase := doublingTable (t := sc) (f := fun (_ : ι) j r => signed r j)
    (E := fun _ y => y) (O := fun _ y => -y) hk hw
    (Can.one.congr fun _ => by simp [signed]) (fun _ _ _ _ u => u)
    (fun _ _ _ _ u => (Can.zero.sub u).congr fun _ => zero_sub _) (fun _ j r => sign_lsb j r)
  have len := hk.add (.wc 1)
  have j := scanIndex len
  have small : Small (b.scan (fun i => k i+1)).size (fun t => 2^t.j) :=
    (hw.reindex During.i).mono fun t => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ t.hj)
  have row := Can.wTwo (W := During.j) j.toMoves.anyCost j.small small (Dom.self _)
  have y := arrayM (t := w) (u := fun _ j => j) len (fun _ j => 2^j) row
  exact (y.weaken ⟨2,fun i => by have := numeral_work (k i); dsimp; omega⟩).pair phase

structure Ready (b : Bench mode ι) (k : ι → ℕ) : Prop where
  hw : Small b.size (fun i => 2^k i)
  data : b.Moves (fun _ => 0) toolsTy (fun i => tools (k i))

namespace Ready
variable (q : Ready b k)
include q

theorem transfer (read : d.FreeReads b φ) : Ready d (fun t => k (φ t)) :=
  ⟨(q.hw.reindex φ).trans read.covers,q.data.transfer read⟩

theorem power (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) : b.FreeWord (fun i => 2^j i) :=
  ⟨(Can.pick (t := w) (n := fun i => k i+1) (fun _ l => 2^l)
    q.data.fst hj.toMoves fun i => Nat.lt_succ_of_le (lt i)).toPoly _,
    q.hw.mono fun i => Nat.pow_le_pow_right (by decide) (lt i)⟩

theorem phase (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.Moves (fun _ => 0) sc (fun i => signed (x i) (j i)) := by
  have ix := hx.residue (q.power hj lt)
  have h := Can.pick (t := sc) (n := fun i => 2^k i) (fun i z => signed z (k i))
    q.data.snd ix.toMoves fun i =>
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (lt i))
  exact h.congr fun i => sign_window (lt i) _

theorem flip (hx : b.FreeWord x) (hj : b.FreeWord j) (lt : ∀ i, j i≤k i) :
    b.FreeWord (fun i => WeightedAdjacency.flip (x i) (j i)) := by
  have p := q.power hj lt
  have hi := hx.div p
  have t := (WordIn.wc 1).sub (hi.residue (.wc 2))
  exact ((hx.residue p).add (p.mul (t.add ((WordIn.wc 2).mul (hi.div (.wc 2)))))).congr
    fun _ => changed_eq ..

end Ready
end
end Pro8.SpinBlock

end

section


namespace Pro8.Shear
open Finset Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1600000

def chi (f x y : ℕ) : ℂ :=
  ∏ i ∈ range f, if x.testBit i && y.testBit i then (-1 : ℂ) else 1


theorem chi_swap (f x y : ℕ) : chi f x y = chi f y x := by
  simp [chi,Bool.and_comm]

theorem chi_xor (f x y z : ℕ) : chi f x (y ^^^ z) = chi f x y * chi f x z := by
  rw [chi,chi,chi,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> simp

theorem chi_unit (f x y : ℕ) : chi f x y * chi f x y = 1 := by
  rw [←chi_xor,Nat.xor_self]
  simp [chi]



def cap (f : ℕ) := 2^(2*f)










end
end Pro8.Shear

end

section


namespace Pro8.Shear
noncomputable section
set_option maxHeartbeats 1600000

def field (n a x : ℕ) := x/2^a%2^n
def update (a v x : ℕ) := x ^^^ (v*2^a)

variable {a b v n m H x : ℕ}
theorem field_lt (n a x : ℕ) : field n a x < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem change_twice (a v x : ℕ) : update a v (update a v x) = x := by
  simp [update,Nat.xor_assoc]
theorem change_commute (a b v w x : ℕ) :
    update a v (update b w x) = update b w (update a v x) := by
  simp only [update,Nat.xor_assoc,Nat.xor_comm (w*2^b) (v*2^a)]

theorem change_here (hv : v<2^n) (a x : ℕ) :
    field n a (update a v x) = field n a x ^^^ v := by
  rw [field,update,Nat.xor_div_two_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hv,field]

theorem mask_below (hv : v<2^n) (ha : a+n≤b) : v*2^a < 2^b :=
  (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos a)).trans_le
    (by rw [←pow_add,add_comm]; exact Nat.pow_le_pow_right (by decide) ha)
theorem change_high (hv : v<2^n) (ha : a+n≤b) (x : ℕ) :
    update a v x/2^b = x/2^b := by
  rw [update,Nat.xor_div_two_pow,Nat.div_eq_of_lt (mask_below hv ha),Nat.xor_zero]
theorem change_low (ha : b≤a) (v x : ℕ) :
    update a v x%2^b = x%2^b := by
  rw [update,Nat.xor_mod_two_pow,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 ha) _),Nat.xor_zero]

theorem change_other (hv : v<2^n) (sep : a+n≤b ∨ b+m≤a) (x : ℕ) :
    field m b (update a v x) = field m b x := by
  rcases sep with h|h
  · rw [field,change_high hv h,field]
  · obtain ⟨z,hz⟩ := dvd_mul_of_dvd_right (pow_dvd_pow 2 h) v
    rw [field,update,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,hz,pow_add,
      Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),Nat.xor_zero,field]

theorem change_lt (hx : x<2^H) (hv : v<2^n) (fit : a+n≤H) :
    update a v x < 2^H := Nat.xor_lt_two_pow hx (mask_below hv fit)

theorem change_formula (hv : v<2^n) (a x : ℕ) :
    update a v x = x%2^a + 2^a*((field n a x ^^^ v) + 2^n*(x/2^a/2^n)) := by
  have h := (Nat.mod_add_div (update a v x) (2^a)).symm
  rw [change_low (le_refl a),update,Nat.xor_div_two_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h
  have h' := (Nat.mod_add_div ((x/2^a) ^^^ v) (2^n)).symm
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_eq_of_lt hv,Nat.div_eq_of_lt hv,
    Nat.xor_zero] at h'
  rw [update,h,h']
  rfl


end
end Pro8.Shear

end

section


namespace Pro8.Bare
open Finset Pro8.JointSelector Pro8.Shear
noncomputable section
set_option maxHeartbeats 700000

variable {f j u v : ℕ}

theorem xor_sum (hu : u < 2^f) (g : ℕ → ℂ) :
    ∑ x ∈ range (2^f), g (x ^^^ u) = ∑ x ∈ range (2^f), g x := by
  have p (x : ℕ) (hx : x ∈ range (2^f)) : x ^^^ u ∈ range (2^f) :=
    mem_range.mpr (Nat.xor_lt_two_pow (mem_range.mp hx) hu)
  exact sum_nbij' (fun x => x ^^^ u) (fun x => x ^^^ u) p p
    (fun x _ => by simp [Nat.xor_assoc]) (fun x _ => by simp [Nat.xor_assoc]) (fun _ _ => rfl)

theorem sum_chi (hu : u < 2^f) :
    ∑ x ∈ range (2^f), chi f u x = if u = 0 then (2:ℂ)^f else 0 := by
  by_cases h : u=0
  · simp [h,chi]
  have p : ∃ i, i < f ∧ u.testBit i = true := by
    by_contra! z
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < f
    · simpa using z i hi
    · simp [Nat.testBit_lt_two_pow (hu.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
  obtain ⟨i,hi,hit⟩ := p
  have b : chi f u (2^i) = -1 := by
    rw [chi,prod_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [hit]
    · intro j _ e
      simp [e.symm]
  have e := xor_sum (Nat.pow_lt_pow_right (by decide : 1<2) hi) (chi f u)
  simp only [chi_xor, b, mul_neg, mul_one, sum_neg_distrib] at e
  rw [ite_eq_right h]
  have z : (2:ℂ) * ∑ x ∈ range (2^f), chi f u x = 0 := by
    rw [two_mul]
    exact (congrArg (fun a => a + ∑ x ∈ range (2^f), chi f u x) e.symm).trans (neg_add_cancel _)
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem orthogonal (hu : u < 2^f) (hv : v < 2^f) :
    ∑ x ∈ range (2^f), chi f u x * chi f v x =
      if u=v then (2:ℂ)^f else 0 := by
  have p (x : ℕ) : chi f u x * chi f v x = chi f (u ^^^ v) x := by
    rw [chi_swap f u,chi_swap f v,←chi_xor,chi_swap]
  have e : u ^^^ v = 0 ↔ u=v := by
    constructor
    · intro h
      calc u = (u ^^^ v) ^^^ v := by simp [Nat.xor_assoc]
           _ = v := by rw [h,Nat.zero_xor]
    · rintro rfl
      exact Nat.xor_self _
  simp only [p,sum_chi (Nat.xor_lt_two_pow hu hv),e]

theorem change_join (j u v t : ℕ) :
    update j u (update j v t) = update j (u ^^^ v) t := by
  simp only [update,Nat.xor_assoc,←Nat.shiftLeft_eq]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases h : k≥j <;> simp [h,Bool.xor_comm]

def shift (j u : ℕ) : Op where
  toFun x t := x (update j u t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spectral (f j u : ℕ) : Op :=
  ((2:ℂ)^f)⁻¹ • ∑ v ∈ range (2^f), chi f u v • shift j v

def K (f j : ℕ) : Op :=
  ∑ u ∈ range (2^f), shift j u * spectral f (j+f) u

def T (m f : ℕ) := ∑ i ∈ range m, K f (2*f*i)

theorem spectral_apply (f j u : ℕ) (x : Line) (t : ℕ) :
    spectral f j u x t =
      ((2:ℂ)^f)⁻¹ * ∑ v ∈ range (2^f), chi f u v * x (update j v t) := by
  simp only [spectral,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

theorem K_spectral (f j : ℕ) (x : Line) (t : ℕ) :
    K f j x t = ∑ u ∈ range (2^f), spectral f (j+f) u x (update j u t) := by
  simp only [K,LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply]
  rfl

theorem K_apply (f j : ℕ) (x : Line) (t : ℕ) :
    K f j x t = ((2:ℂ)^f)⁻¹ * ∑ u ∈ range (2^f), ∑ v ∈ range (2^f),
      chi f u v * x (update (j+f) v (update j u t)) := by
  simp only [K_spectral,spectral_apply,←mul_sum]

theorem spectral_shift (hv : v < 2^f) (j u : ℕ) (x : Line) (t : ℕ) :
    spectral f j u x (update j v t) = chi f u v * spectral f j u x t := by
  rw [spectral_apply,spectral_apply,←xor_sum hv (fun a => chi f u a * x (update j a t)),
    mul_left_comm (chi f u v),mul_sum _ _ (chi f u v)]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [change_join,chi_xor,←mul_assoc,mul_left_comm (chi f u v) (chi f u a),chi_unit,mul_one]

theorem spectral_return (f j : ℕ) (x : Line) (t : ℕ) :
    ∑ u ∈ range (2^f), spectral f j u x t = x t := by
  simp only [spectral_apply,←mul_sum]
  rw [sum_comm]
  have p (v : ℕ) (hv : v ∈ range (2^f)) :
      ∑ u ∈ range (2^f), chi f u v * x (update j v t) =
        (if v=0 then (2:ℂ)^f else 0) * x (update j v t) := by
    rw [←sum_mul,←sum_chi (mem_range.mp hv)]
    exact congrArg (fun a => a * _) (sum_congr rfl fun _ _ => chi_swap ..)
  rw [sum_congr rfl p,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.two_pow_pos _))]
  · simp [update]
  · intro v _ h
    simp [h]

theorem spectral_K (hu : u<2^f) (j : ℕ) (x : Line) (t : ℕ) :
    spectral f (j+f) u (K f j x) t = spectral f (j+f) u x (update j u t) := by
  rw [spectral_apply]
  simp only [K_spectral,mul_sum _ _ (chi f u _)]
  rw [sum_comm]
  have p (a : ℕ) (ha : a ∈ range (2^f)) :
      ∑ v ∈ range (2^f), chi f u v *
        spectral f (j+f) a x (update j a (update (j+f) v t)) =
      (if u=a then (2:ℂ)^f else 0) * spectral f (j+f) a x (update j a t) := by
    rw [←orthogonal hu (mem_range.mp ha),sum_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [change_commute,spectral_shift (mem_range.mp hv),mul_assoc]
  rw [sum_congr rfl p,sum_eq_single_of_mem u (mem_range.mpr hu)]
  · simp
  · intro v _ h
    simp [h.symm]

theorem K_square (f j : ℕ) : K f j * K f j = 1 := by
  apply LinearMap.ext
  intro x
  funext t
  rw [Module.End.mul_apply,K_spectral,Module.End.one_apply,←spectral_return f (j+f) x t]
  refine sum_congr rfl fun u hu => ?_
  rw [spectral_K (mem_range.mp hu),change_twice]

theorem K_shift (f j k u : ℕ) : Commute (K f j) (shift k u) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext t
  change K f j (shift k u x) t = K f j x (update k u t)
  rw [K_apply,K_apply]
  refine congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  change _ * x (update k u _) = _
  rw [change_commute k (j+f),change_commute k j]

theorem K_commute (f j k : ℕ) : Commute (K f j) (K f k) := by
  rw [show K f k = ∑ u ∈ range (2^f), shift k u * spectral f (k+f) u from rfl]
  refine Commute.sum_right _ _ _ fun u _ => (K_shift ..).mul_right ?_
  unfold spectral
  have scale {A B : Op} (z : ℂ) (h : Commute A B) : Commute A (z • B) := by
    unfold Commute SemiconjBy
    rw [mul_smul_comm,smul_mul_assoc,h.eq]
  refine scale _ (Commute.sum_right _ _ _ fun v _ => ?_)
  exact scale _ (K_shift ..)


end
end Pro8.Bare

end

section


namespace Pro8.Bare
open Finset Pro8.JointSelector
noncomputable section

def weighted (m f : ℕ) (lam : ℕ → ℕ → ℂ) : Op :=
  ∑ i ∈ range m, ChargedChart.diag (lam i) * K f (2*f*i)

def masks (a k i t : ℕ) := Shear.chi a (Shear.field a (k-a) t) (i+1)

def masked (a k f : ℕ) := weighted (ListCode64.queries a) f (masks a k)


end
end Pro8.Bare

end

section

section
namespace OAI.PowerSaving.WHT
open Finset Complex WeightTable AxisTensor
noncomputable section

def walshLine (k : ℕ) (x : Line) : Line := fun j =>
  ∑ l ∈ range (2^k), (∏ t ∈ range k, if j.testBit t && l.testBit t then (-1 : ℂ) else 1) * x l

lemma sign_digit (j l t : ℕ) : (if j.testBit t && l.testBit t then (-1 : ℂ) else 1) =
    (if j / 2^t % 2 = 0 then 1 - I else 1 + I) * rippleEntry (j / 2^t % 2) (l / 2^t % 2) *
      (if l / 2^t % 2 = 0 then 1 else I) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (j / 2^t) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (l / 2^t) with c | c <;>
    simp only [a, c, rippleEntry, Binary.ca, Binary.cb] <;> norm_num <;> ring_nf <;> simp [I_sq] <;> ring

lemma walsh_eq (k : ℕ) (x : Line) (j : ℕ) :
    walshLine k x j = digitWeight (1 - I) (1 + I) k j * blockRipple k (fun l => digitWeight 1 I k l * x l) j := by
  simp only [walshLine, blockRipple, idxApply, blockRippleMat_prod, digitWeight, mul_sum, sign_digit, prod_mul_distrib]
  exact sum_congr rfl fun l _ => by ring

end
end OAI.PowerSaving.WHT
end

end

section


namespace Pro8.Slab
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.Shear Pro8.WeightedAdjacency Pro8.CliffordCNOT
open Pro8.JointSelector (Op)
noncomputable section
set_option maxHeartbeats 900000
universe u

def H (f j : ℕ) : Op :=
  ∑ v ∈ range (2^f), ChargedChart.diag
    (fun t => chi f (field f j t) (field f j t ^^^ v)) * Bare.shift j v

theorem H_delta (f j : ℕ) (x : Row) (t : ℕ) :
    H f j x t = ∑ v ∈ range (2^f),
      chi f (field f j t) (field f j t ^^^ v) * x (update j v t) := by
  simp only [H,LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply,
    ChargedChart.diag_apply]
  rfl

theorem H_apply (f j : ℕ) (x : Row) (t : ℕ) :
    H f j x t = ∑ v ∈ range (2^f),
      chi f (field f j t) v * x (update j (field f j t ^^^ v) t) := by
  rw [H_delta,←Bare.xor_sum (field_lt f j t)
    (fun v => chi f (field f j t) (field f j t ^^^ v) * x (update j v t))]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.xor_comm v (field f j t),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem same_index {f j t v : ℕ} (hv : v<2^f) :
    atCell j f (row j f t) v = update j (field f j t ^^^ v) t := by
  have w := Nat.mod_lt t (Nat.two_pow_pos j)
  rw [change_formula (Nat.xor_lt_two_pow (field_lt f j t) hv),←Nat.xor_assoc,
    Nat.xor_self,Nat.zero_xor,atCell,row,cat_div w,cat_mod w,cat,cat]
  ring

theorem H_row (f j : ℕ) (x : Row) (t : ℕ) :
    WHT.walshLine f (slice j f x (row j f t)) (col j f t) = H f j x t := by
  rw [WHT.walshLine,H_apply]
  refine sum_congr rfl fun v hv => ?_
  rw [slice,same_index (mem_range.mp hv)]
  rfl

theorem field_change {f j t v : ℕ} (hv : v<2^f) :
    field f j (update j (field f j t ^^^ v) t) = v := by
  rw [change_here (Nat.xor_lt_two_pow (field_lt f j t) hv),
    ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem H_square (f j : ℕ) : H f j * H f j = ((2:ℂ)^f) • (1:Op) := by
  apply LinearMap.ext
  intro x
  funext t
  rw [Module.End.mul_apply,H_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    Module.End.one_apply]
  have step (v : ℕ) (hv : v ∈ range (2^f)) :
      H f j x (update j (field f j t ^^^ v) t) =
        ∑ u ∈ range (2^f), chi f v u * x (update j (field f j t ^^^ u) t) := by
    rw [H_apply,field_change (mem_range.mp hv)]
    refine sum_congr rfl fun u _ => ?_
    rw [Bare.change_join,Nat.xor_comm (v ^^^ u),Nat.xor_assoc,←Nat.xor_assoc v,
      Nat.xor_self,Nat.zero_xor]
  rw [sum_congr rfl (fun v hv => congrArg (chi f (field f j t) v * ·) (step v hv))]
  simp only [mul_sum]
  rw [sum_comm]
  have e (u : ℕ) (hu : u ∈ range (2^f)) :
      ∑ v ∈ range (2^f), chi f (field f j t) v *
        (chi f v u * x (update j (field f j t ^^^ u) t)) =
      (if field f j t=u then (2:ℂ)^f else 0) * x (update j (field f j t ^^^ u) t) := by
    rw [←Bare.orthogonal (field_lt ..) (mem_range.mp hu),sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [chi_swap f v u,mul_assoc]
  rw [sum_congr rfl e,sum_eq_single_of_mem (field f j t) (mem_range.mpr (field_lt ..))]
  · simp [update]
  · intro u _ h
    simp [h.symm]

variable {ι : Type u} {mode : Bool} {cl : Paint} {r : Port} {bank : Bank r ι}
  {k n a : ι → ℕ} {hdr : Ty} {head : ι → hdr.T} {fee : ι → ℕ}

def Walsh (mode : Bool) (cl : Paint) (bank : Bank r ι) (n fee : ι → ℕ) :=
  Performs mode cl bank n (fun i => WHT.walshLine (n i)) (fun i _ => fee i)

theorem walsh (fit : ∀ i, a i+n i≤k i) (hw : Small bank.B fun i => 2^k i)
    (ha : (JointSelector.antimix mode bank head).FreeWord a)
    (hn : (JointSelector.antimix mode bank head).FreeWord n)
    (h : Walsh mode cl bank n fee) :
    MixedLifts.Executes mode cl bank (fun i => 2^k i) (hdr := hdr) head
      (fun i => H (n i) (a i)) (fun i => 4*2^k i) (fun i => rows (k i) (n i)*fee i) := by
  let F := bank.comap (Prod.fst : ι × Row → ι)
  let src (t : ι × Row) := (head t.1,Tape.tab (2^k t.1) t.2)
  let b := ctx (s := p hdr (ary cl)) mode F src
  have E : b.FreeReads (JointSelector.antimix mode bank head) Prod.fst :=
    ⟨Can.first, Small.self _⟩
  have apply : Walsh mode cl F (fun t => n t.1) (fun t => fee t.1) := by
    obtain ⟨code,d,ok⟩ := h
    exact ⟨code,d,fun t => ok t.1⟩
  have chosen := runTask (bank := F) (s := p hdr (ary cl)) (u := src)
    (task := fun t => WHT.walshLine (n t.1)) (dest := fun t => H (n t.1) (a t.1) t.2)
    (f := Prod.snd) (a := fun t => a t.1) (k := fun t => k t.1)
    (n := fun t => n t.1) (charge := fun t _ => fee t.1)
    (fun _ _ => H_row ..) (fun t => fit t.1) (hw.reindex Prod.fst)
    (ha.transfer E) (hn.transfer E) Can.second apply
  exact chosen.mono (fun _ => le_rfl) fun _ => by simp [cost]

end
end Pro8.Slab

end

section


namespace Pro9.B10.Sparse
open Finset Pro8 Pro8.Shear Pro8.Slab Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 720000

variable {n f j u : ℕ}

theorem project (hu : u<2^f) (fit : j+f ≤ n) (t : ℕ) :
    chi n (field n 0 t) (u*2^j) = chi f (field f j t) u := by
  let v (i : ℕ) := if (field n 0 t).testBit i && (u*2^j).testBit i then (-1:ℂ) else 1
  have low : ∏ i∈range j,v i = 1 := by
    refine prod_eq_one fun i hi => ?_
    have h := mem_range.mp hi
    simp [v,←Nat.shiftLeft_eq,Nat.testBit_shiftLeft,show ¬(i≥j) by omega]
  have high : ∏ i∈range (n-(j+f)),v (j+f+i) = 1 := by
    refine prod_eq_one fun i _ => ?_
    have h := Nat.testBit_lt_two_pow
      (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega : f≤j+f+i-j)))
    simp [v,←Nat.shiftLeft_eq,Nat.testBit_shiftLeft,h]
  change (∏ i∈range n,v i) = _
  rw [show range n = range (j+f+(n-(j+f))) by rw [Nat.add_sub_of_le fit],
    prod_range_add,prod_range_add,low,high,one_mul,mul_one]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  simp [v,field,←Nat.shiftLeft_eq,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,show j+i<n by omega,h,Nat.add_comm i j]

theorem shift_read (hu : u<2^f) (fit : j+f ≤ n) (x : Line) (t : ℕ) :
    H n 0 (Bare.shift j u x) t = chi f (field f j t) u * H n 0 x t := by
  have hu' := mask_below hu fit
  rw [H_delta,H_delta,←Bare.xor_sum hu' (fun v => chi n (field n 0 t)
    (field n 0 t ^^^ v) * Bare.shift j u x (update 0 v t)),mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have undo : Bare.shift j u x (update 0 (v ^^^ (u*2^j)) t) = x (update 0 v t) := by
    change x (update j u (update 0 (v ^^^ (u*2^j)) t)) = _
    simp [update,Nat.xor_assoc]
  rw [undo,←Nat.xor_assoc,chi_xor,project hu fit]
  ring

theorem spectral_read (hu : u<2^f) (fit : j+f ≤ n) (x : Line) (t : ℕ) :
    H n 0 (Bare.spectral f j u x) t =
      if u=field f j t then H n 0 x t else 0 := by
  simp only [Bare.spectral,LinearMap.smul_apply,LinearMap.sum_apply,
    map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  have read (v : ℕ) (hv : v∈range (2^f)) :
      chi f u v * H n 0 (Bare.shift j v x) t =
      chi f u v * chi f (field f j t) v * H n 0 x t := by
    rw [shift_read (mem_range.mp hv) fit,mul_assoc]
  rw [sum_congr rfl read,←sum_mul,Bare.orthogonal hu (field_lt ..)]
  by_cases h : u=field f j t
  · simp [h]
  · simp [h]

def frequency (f j t : ℕ) := chi f (field f j t) (field f (j+f) t)

theorem K_read (fit : j+2*f ≤ n) (x : Line) (t : ℕ) :
    H n 0 (Bare.K f j x) t = frequency f j t * H n 0 x t := by
  simp only [Bare.K,LinearMap.sum_apply,map_sum,Finset.sum_apply,Module.End.mul_apply]
  have aux (u : ℕ) (hu : u∈range (2^f)) :
      H n 0 (Bare.shift j u (Bare.spectral f (j+f) u x)) t =
      chi f (field f j t) u * (if u=field f (j+f) t then H n 0 x t else 0) := by
    rw [shift_read (mem_range.mp hu) (by omega),spectral_read (mem_range.mp hu) (by omega)]
  rw [sum_congr rfl aux,sum_eq_single_of_mem (field f (j+f) t) (mem_range.mpr (field_lt ..))]
  · simp [frequency]
  · intro u _ h
    simp [h]

def eigen (m f : ℕ) (lam : ℕ → ℕ → ℂ) (t : ℕ) :=
  ∑ i∈range m,lam i t * frequency f (2*f*i) t

theorem weighted_read {m : ℕ} (fit : 2*f*m≤n) (lam : ℕ → ℕ → ℂ)
    (outside : ∀ i<m,∀ t v,v<2^n → lam i (update 0 v t)=lam i t)
    (x : Line) (t : ℕ) :
    H n 0 (Bare.weighted m f lam x) t = eigen m f lam t * H n 0 x t := by
  simp only [Bare.weighted,LinearMap.sum_apply,map_sum,Finset.sum_apply,Module.End.mul_apply,
    eigen,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have sub : 2*f*i+2*f ≤ n := by
    rw [←Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ hi').trans fit
  rw [mul_assoc (lam i t),←K_read sub x t,H_delta,H_delta,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [ChargedChart.diag_apply,outside i hi' t v (mem_range.mp hv)]
  ring

theorem masks_fixed {a k : ℕ} (fit : n+a≤k) (i t v : ℕ) (hv : v<2^n) :
    Bare.masks a k i (update 0 v t) = Bare.masks a k i t := by
  rw [Bare.masks,Bare.masks,change_other hv (Or.inl (by omega))]


end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000

def negs {I : Type} [Fintype I] (v : I → ℂ) := univ.filter fun i => v i = -1

theorem pm {z : ℂ} (h : z*z=1) : z=1 ∨ z= -1 :=
  eq_or_eq_neg_of_sq_eq_sq z 1 (by rw [sq,h,one_pow])

theorem signed_sum {I : Type} [Fintype I] (v : I → ℂ) (hv : ∀ i,v i * v i=1) :
    ∑ i,v i = (Fintype.card I:ℂ) - 2*(negs v).card := by
  have e (i : I) : v i = 1 - 2*(if v i = -1 then (1:ℂ) else 0) := by
    rcases pm (hv i) with h|h <;> norm_num [h]
  rw [sum_congr rfl (fun i _ => e i),sum_sub_distrib,←mul_sum,←sum_filter]
  simp [negs]

theorem signed_product {I : Type} [Fintype I] (v : I → ℂ) (hv : ∀ i,v i * v i=1) :
    ∏ i,v i = (-1:ℂ)^(negs v).card := by
  have e (i : I) : v i = if v i = -1 then -1 else 1 := by
    rcases pm (hv i) with h|h <;> norm_num [h]
  rw [prod_congr rfl (fun i _ => e i),←prod_filter,prod_const]
  rfl

theorem panel_size (d : ℕ) : queries d+1 = Wd d := by
  have hp := Nat.two_pow_pos d
  unfold queries Wd
  omega

theorem count_even {c : ℕ} (h : ∃ k, c = 2*k) : (-1:ℂ)^c=1 := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul]
  norm_num

abbrev Label (d : ℕ) := Fin (queries d)
abbrev Row (d : ℕ) := Fin (Wd d)
abbrev Key (d : ℕ) := Fin (2^Wd d)

def epsilon (d : ℕ) (i : Row d) (j : Label d) := chi (d+3) i.val (j.val+1)
def letter (d : ℕ) (k : Key d) (j : Label d) : ℂ :=
  if (digit 1 k.val j.val).val = 1 then -1 else 1
def entry (d : ℕ) (k : Key d) (i : Row d) (j : Label d) :=
  epsilon d i j * letter d k j
def parity (d : ℕ) (k : Key d) := ∏ j,letter d k j
def score (d : ℕ) (k : Key d) (i : Row d) := ∑ j,entry d k i j
def negatives (d : ℕ) (k : Key d) (i : Row d) := (negs (entry d k i)).card

theorem row_lt {d : ℕ} (i : Row d) : i.val<2^(d+3) :=
  i.isLt.trans_eq (width_pow d)
theorem label_lt {d : ℕ} (j : Label d) : j.val+1<2^(d+3) := by
  rw [←width_pow,←panel_size]
  exact Nat.succ_lt_succ j.isLt

theorem product_epsilon (d : ℕ) (i : Row d) :
    ∏ j, epsilon d i j = 1 := by
  let f (j : ℕ) := chi (d+3) i.val j
  let m := queries d
  have s := Pro8.Bare.sum_chi (row_lt i)
  have sum : ∑ j : Fin (m+1), f j.val =
      if i.val=0 then (Wd d:ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range,show m+1=2^(d+3) from
      (panel_size d).trans (width_pow d),show (Wd d:ℂ)=2^(d+3) by exact_mod_cast width_pow d]
    simpa [f] using s
  let c := (negs (fun j : Fin (m+1) => f j.val)).card
  have id : (Wd d:ℂ) - 2*c = if i.val=0 then (Wd d:ℂ) else 0 := by
    have eq := signed_sum (fun j : Fin (m+1) => f j.val) (fun _ => chi_unit ..)
    rw [Fintype.card_fin] at eq
    change ∑ j : Fin (m+1), f j.val = ((m+1:ℕ):ℂ) - 2*c at eq
    rw [show ((m+1:ℕ):ℂ)=(Wd d:ℂ) by exact_mod_cast panel_size d] at eq
    exact eq.symm.trans sum
  have even : ∃ k,c=2*k := by
    by_cases h : i.val=0
    · rw [ite_eq_left h] at id
      have h0 : (2:ℂ)*c=0 := sub_eq_self.mp id
      have eq : 2*c=0 := by exact_mod_cast h0
      exact ⟨0,by omega⟩
    · rw [ite_eq_right h] at id
      have h1 : Wd d=2*c := by exact_mod_cast sub_eq_zero.mp id
      unfold Wd at h1
      exact ⟨2*2^d,by omega⟩
  have prod : ∏ j : Fin (m+1), f j.val = 1 :=
    (signed_product _ (fun _ => chi_unit ..)).trans (count_even even)
  rw [Fin.prod_univ_succ,Fin.val_zero,show f 0=1 by simp [f,chi],one_mul] at prod
  exact prod

theorem letter_sq (d : ℕ) (k : Key d) (j : Label d) :
    letter d k j * letter d k j=1 := by unfold letter;split <;> simp

theorem entry_sq (d : ℕ) (k : Key d) (i : Row d) (j : Label d) :
    entry d k i j * entry d k i j=1 := by
  rw [entry,mul_mul_mul_comm,letter_sq,epsilon,chi_unit,mul_one]

theorem score_eq (d : ℕ) (k : Key d) (i : Row d) :
    score d k i = (queries d:ℂ) - 2*negatives d k i := by
  simpa [score,negatives,Label] using signed_sum (entry d k i) (entry_sq d k i)

theorem product_entry (d : ℕ) (k : Key d) (i : Row d) :
    (-1:ℂ)^negatives d k i=parity d k := by
  rw [negatives,←signed_product _ (entry_sq d k i)]
  simp only [entry,prod_mul_distrib,product_epsilon,one_mul,parity]

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000

theorem orthogonal (d : ℕ) (j l : Label d) :
    ∑ i,epsilon d i j*epsilon d i l = if j=l then (Wd d:ℂ) else 0 := by
  let v (t : ℕ) := chi (d+3) (j.val+1) t * chi (d+3) (l.val+1) t
  have lhs : ∑ i,epsilon d i j*epsilon d i l = ∑ i : Fin (Wd d), v i.val := by
    refine sum_congr rfl fun i _ => ?_
    rw [epsilon,epsilon,chi_swap,chi_swap _ i.val]
  have tags : j.val+1=l.val+1 ↔ j=l := by simp [Fin.ext_iff]
  rw [lhs,Fin.sum_univ_eq_sum_range,width_pow]
  simpa only [v,tags,Nat.cast_pow,Nat.cast_ofNat] using (Pro8.Bare.orthogonal (label_lt j) (label_lt l))

theorem entry_pair (d : ℕ) (k : Key d) (j l : Label d) :
    ∑ i,entry d k i j*entry d k i l = if j=l then (Wd d:ℂ) else 0 := by
  simp only [entry,mul_mul_mul_comm (epsilon d _ j) (letter d k j),←sum_mul,orthogonal]
  by_cases h : j=l
  · simp [h,letter_sq]
  · simp [h]

theorem score_moment (d : ℕ) (k : Key d) :
    ∑ i,(score d k i)^2 = (queries d:ℂ)*Wd d := by
  calc
    _ = ∑ i : Row d, ∑ j : Label d, ∑ l : Label d, entry d k i j*entry d k i l := by
      simp only [score,sq,sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j : Label d, ∑ l : Label d, ∑ i : Row d, entry d k i j*entry d k i l := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [entry_pair,Label]

def signedScore (d : ℕ) (k : Key d) (i : Row d) : ℤ :=
  (queries d:ℤ) - 2*negatives d k i

theorem integer_moment (d : ℕ) (k : Key d) :
    ∑ i,(signedScore d k i)^2 = (queries d:ℤ)*Wd d := by
  apply Int.cast_injective (α:=ℂ)
  push_cast
  simpa only [score_eq,signedScore,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    using score_moment d k

def onRoot (d : ℕ) (k : Key d) (i : Row d) : Prop :=
  ∃ j : Fin (span d),span d + 2*negatives d k i = Wd d + 2*j.val

def errors (d : ℕ) (k : Key d) := univ.filter fun i => ¬onRoot d k i

theorem away_large (d : ℕ) (k : Key d) (i : Row d) (h : i∈errors d k) :
    (span d : ℤ)^2 ≤ (signedScore d k i)^2 := by
  have off := (mem_filter.mp h).2
  have size := panel_size d
  have even : ∃ j, span d + 2*negatives d k i = 2*j :=
    ⟨128*2^((d+3+1)/2)+negatives d k i,by unfold span;ring⟩
  have even' : ∃ j, Wd d = 2*j := ⟨4*2^d,by unfold Wd;ring⟩
  obtain ⟨x,hx⟩ := even
  obtain ⟨y,hy⟩ := even'
  unfold signedScore
  have cases : x<y ∨ y+span d ≤ x := by
    by_contra! e
    exact off ⟨⟨x-y,by omega⟩,by simp only;omega⟩
  rcases cases with t|t
  · have pos : (span d:ℤ) ≤ queries d - 2*(negatives d k i:ℤ) := by omega
    nlinarith
  · have neg : (span d:ℤ) ≤ -(queries d - 2*(negatives d k i:ℤ)) := by omega
    nlinarith

theorem errors_small (d : ℕ) (k : Key d) :
    65536*(errors d k).card ≤ Wd d := by
  have e : ((errors d k).card:ℤ)*(span d:ℤ)^2 ≤ (queries d:ℤ)*Wd d := by
    rw [←integer_moment]
    calc
      _ = ∑ _i∈errors d k,(span d:ℤ)^2 := by simp
      _ ≤ ∑ i∈errors d k,(signedScore d k i)^2 :=
        sum_le_sum (fun i hi => away_large d k i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have bound : (errors d k).card * span d^2 ≤ queries d*Wd d := by exact_mod_cast e
  have hp : 0<Wd d := by unfold Wd;positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (errors d k).card*(65536*Wd d) := by ring
    _ ≤ (errors d k).card * span d^2 := Nat.mul_le_mul_left _ (span_margin d)
    _ ≤ queries d*Wd d := bound
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le ..)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 620000

def encodeMask {W : ℕ} (S : Finset (Fin W)) : Fin (2^W) :=
  ⟨Nat.findGreatest (fun z => mask W z=S) (2^W-1),
    (Nat.findGreatest_le _).trans_lt (Nat.sub_lt (Nat.two_pow_pos W) (by decide))⟩

theorem mask_encode {W : ℕ} (S : Finset (Fin W)) : mask W (encodeMask S).val=S := by
  obtain ⟨z,hz,h⟩ := exists_mask S
  exact Nat.findGreatest_spec (P:=fun r => mask W r=S) (Nat.le_sub_one_of_lt hz) h

def pv (d : ℕ) (k : Key d) (i : Row d) := predict (span d) (score d k i)
def qv (d : ℕ) (k : Key d) (i : Row d) := residue (span d) (score d k i)

theorem root_iff (d : ℕ) (k : Key d) (i : Row d) (j : ℕ) :
    score d k i = root (span d) j ↔
    span d + 2*negatives d k i = Wd d + 2*j := by
  rw [score_eq,root]
  have size : (queries d:ℂ)+1=Wd d := by exact_mod_cast panel_size d
  constructor
  · intro h
    have e : (span d:ℂ)+2*negatives d k i=Wd d+2*j := by linear_combination -h + size
    exact_mod_cast e
  · intro e
    have h : (span d:ℂ)+2*negatives d k i=Wd d+2*j := by exact_mod_cast e
    linear_combination size - h

theorem matched {d : ℕ} (k : Key d) (i : Row d) (h : onRoot d k i) :
    pv d k i = parity d k ∧ qv d k i=0 := by
  obtain ⟨j,p⟩ := h
  have e := (root_iff _ _ _ _).mpr p
  rw [pv,qv,e,predict_at j.isLt,residue_at j.isLt,←product_entry d k i]
  refine ⟨?_,rfl⟩
  have m : span d / 2 + negatives d k i = Wd d/2 + j.val := by
    unfold span Wd at *
    omega
  have a := count_even (c:=span d/2) ⟨64*2^((d+3+1)/2),by unfold span;omega⟩
  have b := count_even (c:=Wd d/2) ⟨2*2^d,by unfold Wd;omega⟩
  have eq := congrArg (fun n => (-1:ℂ)^n) m
  simp only [pow_add,a,b,one_mul] at eq
  exact eq.symm

theorem unmatched {d : ℕ} (k : Key d) (i : Row d) (h : ¬onRoot d k i) :
    qv d k i≠0 :=
  residue_away (fun j hj e => h ⟨⟨j,hj⟩,(root_iff _ _ _ _).mp e⟩)

def adjust (d : ℕ) (k : Key d) (i : Row d) :=
  if onRoot d k i then 0 else (parity d k-pv d k i)/(qv d k i*qv d k i)

def profile (d : ℕ) (k : Key d) : Profile d :=
  ⟨encodeMask (errors d k),adjust d k⟩

theorem profile_support (d : ℕ) (k : Key d) :
    (profile d k).support = errors d k := mask_encode _

theorem scalar_identity (d : ℕ) (k : Key d) (i : Row d) :
    pv d k i + qv d k i * adjust d k i * qv d k i = parity d k := by
  by_cases h : onRoot d k i
  · simp [adjust,h,(matched k i h).1]
  · have nz := unmatched k i h
    rw [adjust,ite_eq_right h,mul_comm (qv d k i),mul_assoc,div_mul_cancel₀ _
      (mul_ne_zero nz nz),add_sub_cancel]

theorem profile_repair (d : ℕ) (k : Key d) (x : Row d → ℂ) :
    pv d k*x + qv d k*scatter (graph d)
      ((profile d k).apply (check (graph d) (qv d k*x))) = parity d k • x := by
  have zero : ∀ i∉errors d k,qv d k i=0 := by
    intro i hi
    exact (matched k i (by simpa [errors] using hi)).2
  rw [Profile.apply,profile_support]
  exact repair d (errors d k) (errors_small d k) _ _ _ _ x _ zero zero (scalar_identity d k)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
universe u

def common (a x y : ℕ) := univ.filter fun j : Fin a =>
  x.testBit j.val=true ∧ y.testBit j.val=true

theorem chi_common (a x y : ℕ) : chi a x y = (-1:ℂ)^(common a x y).card := by
  rw [chi,←Fin.prod_univ_eq_prod_range]
  simp only [Bool.and_eq_true,←prod_filter,prod_const,common]

theorem letter_eq (d : ℕ) (k : Key d) (j : Label d) :
    letter d k j = (-1:ℂ)^(digit 1 k.val j.val).val := by
  have h : (digit 1 k.val j.val).val < 2 := (digit 1 k.val j.val).isLt
  rcases (show (digit 1 k.val j.val).val=0 ∨ (digit 1 k.val j.val).val=1 by omega) with h|h <;>
    simp [letter,h]

theorem minus_one_iff (n : ℕ) : (-1:ℂ)^n = -1 ↔ n%2=1 := by
  rw [neg_one_pow_eq_pow_mod_two n]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [h]

theorem negative_iff (d : ℕ) (k : Key d) (r : Row d) (j : Label d) :
    entry d k r j = -1 ↔ ((common (d+3) r.val (j.val+1)).card +
      (digit 1 k.val j.val).val)%2=1 := by
  rw [entry,epsilon,chi_common,letter_eq,←pow_add,minus_one_iff]

variable {mode : Bool} {ι κ : Type u} {b : Bench mode ι} {z : Bench mode κ}
  {f : κ → ι} {d a x y n : ι → ℕ}

structure Size (b : Bench mode ι) (d : ι → ℕ) : Prop where
  exponent : b.PolyWord d
  width : b.PolyWord (fun i => Wd (d i))
  keys : Small b.size (fun i => 2^Wd (d i))

theorem boot_frame (mode : Bool) : Size (boot mode) id :=
  ⟨(boot_size mode).1,(boot_size mode).2.2,cap_mask⟩

theorem Size.up (c : Size b d) (e : z.PolyReads b f) :
    Size z (fun k => d (f k)) :=
  ⟨draw e c.exponent,draw e c.width,(c.keys.reindex f).trans e.size⟩

theorem Size.labels (c : Size b d) : b.PolyWord (fun i => queries (d i)) :=
  c.width.sub (.wc 1)
theorem Size.rank (c : Size b d) : b.PolyWord (fun i => d i+3) :=
  c.exponent.add (.wc 3)
theorem Size.power (c : Size b d) : b.PolyWord (fun i => 2^Wd (d i)) :=
  c.width.twoPow c.width.small c.keys
theorem Size.depth (c : Size b d) : b.PolyWord (fun i => span (d i)) := by
  have v := (c.rank.add (.wc 1)).div (.wc 2)
  have lim : Small b.size (fun i => 2^((d i+3+1)/2)) :=
    c.width.small.mono fun i => by rw [width_pow];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (WordIn.wc 256).mul (v.twoPow v.small lim)

theorem digitM (hx : b.PolyWord x) (hn : b.PolyWord n)
    (lim : Small b.size (fun i => 2^n i)) :
    b.PolyWord (fun i => (digit 1 (x i) (n i)).val) :=
  ((hx.div (hn.twoPow hn.small lim)).residue (.wc 2)).congr fun _ => by simp [digit]

theorem testM (hx : b.PolyWord x) (hn : b.PolyWord n)
    (lim : Small b.size (fun i => 2^n i)) :
    b.Decides (fun i => (x i).testBit (n i)=true) :=
  (Decides.eq (digitM hx hn lim) (.wc 1)).of_iff fun _ => by
    simp [Nat.testBit_eq_decide_div_mod_eq,digit]

theorem commonM (ha : b.PolyWord a) (hx : b.PolyWord x) (hy : b.PolyWord y)
    (lim : Small b.size (fun i => 2^a i)) :
    b.PolyWord (fun i => (common (a i) (x i) (y i)).card) := by
  have e := PolyReads.scan b a
  have index := scanIndex ha
  have bound : Small (b.scan a).size (fun i => 2^i.j) := (lim.reindex During.i).mono
    fun i => Nat.pow_le_pow_right (by decide) i.hj.le
  have both := (testM (draw e hx) index bound).both (testM (draw e hy) index bound)
  exact countP ha (fun i => common (a i) (x i) (y i))
    (both.of_iff fun _ => by simp [common,ix])

variable {k : ∀ i, Key (d i)} {r : ∀ i, Row (d i)}

theorem Size.negative (c : Size b d) (hk : b.PolyWord (fun i => (k i).val))
    (hr : b.PolyWord (fun i => (r i).val)) : b.PolyWord (fun i => negatives (d i) (k i) (r i)) := by
  let m i := queries (d i)
  have e := PolyReads.scan b m
  have index := scanIndex c.labels
  have lim : Small b.size (fun i => 2^(d i+3)) := c.width.small.mono
    fun i => (width_pow _).symm.le
  have dot := commonM (draw e c.rank) (draw e hr) (index.add (.wc 1)) (lim.reindex During.i)
  have lim' : Small (b.scan m).size (fun j => 2^j.j) := (c.keys.reindex During.i).mono
    fun j => Nat.pow_le_pow_right (by decide) (j.hj.le.trans (Nat.sub_le ..))
  have sign := digitM (draw e hk) index lim'
  have test := Decides.eq ((dot.add sign).residue (.wc 2)) (.wc 1)
  exact countP c.labels (fun i => negs (entry (d i) (k i) (r i)))
    (test.of_iff fun _ => by simp [negs,negative_iff,ix])

theorem Size.good (c : Size b d) (hk : b.PolyWord (fun i => (k i).val))
    (hr : b.PolyWord (fun i => (r i).val)) : b.Decides (fun i => onRoot (d i) (k i) (r i)) := by
  have count := c.negative (k:=k) (r:=r) hk hr
  have e := PolyReads.scan b (fun i => span (d i))
  exact anyP c.depth (fun i j => span (d i) + 2*negatives (d i) (k i) (r i) =
      Wd (d i)+2*j.val)
    (Decides.eq (draw e (c.depth.add ((WordIn.wc 2).mul count)))
      ((draw e c.width).add ((WordIn.wc 2).mul (scanIndex c.depth))))

theorem Size.badRows (c : Size b d) (hk : b.PolyWord (fun i => (k i).val)) :
    ReadSet b (fun i => errors (d i) (k i)) := by
  constructor
  intro κ z f e j hj
  exact ((c.up e).good (k:=fun t => k (f t)) (r:=j) (draw e hk) hj).neg.of_iff
    fun _ => by simp [errors]

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
universe u
variable {mode : Bool} {ι : Type u} {b : Bench mode ι}
  {n d L : ι → ℕ} {s : ι → ℂ}

theorem equalSet {S T : ∀ i, Finset (Fin (n i))} (hn : b.PolyWord n)
    (hs : ReadSet b S) (ht : ReadSet b T) : b.Decides (fun i => S i = T i) := by
  have e := PolyReads.scan b n
  have test (U : ∀ i, Finset (Fin (n i))) (h : ReadSet b U) :=
    iteN (h.mem e ix (scanIndex hn)) (.wc 1) (.wc 0)
  let diff (i : ι) (j : Fin (n i)) := ¬(j∈S i ↔ j∈T i)
  have both := (Decides.eq (test S hs) (test T ht)).neg
  have bad := anyP hn diff (both.of_iff fun i => by
    unfold diff
    by_cases h : ix i∈S i.i <;> by_cases g : ix i∈T i.i <;> simp [h,g])
  exact bad.neg.of_iff (fun _ => by simp [diff,Finset.ext_iff])

theorem ReadSet.encode {S : ∀ i, Finset (Fin (n i))} (hs : ReadSet b S) (hn : b.PolyWord n)
    (lim : Small b.size (fun i => 2^n i)) : b.PolyWord (fun i => (encodeMask (S i)).val) := by
  have count := (hn.twoPow hn.small lim).sub (.wc 1)
  have e := PolyReads.scan b (fun i => 2^n i-1)
  have maskRead := readMask (W:=fun j => n j.i) ((scanIndex count).add (.wc 1))
    (lim.reindex During.i)
  exact lastP count (fun i z => mask (n i) z=S i)
    (equalSet (draw e hn) maskRead (hs.transfer e))

theorem numeral (hn : b.PolyWord n) : b.Computes sc (fun i => (n i:ℂ)) := by
  let x (_ : ι) (j : ℕ) : ℂ := j
  exact loop (t:=sc) hn x
    (PolyCan.zero.cong (fun _ => rfl) (fun _ => Nat.cast_zero.symm))
    (((PolyMoves.token (t:=sc) b n b.size x).add PolyCan.one).cong
      (fun _ => rfl) (fun _ => (Nat.cast_succ _).symm))

theorem alternate (hn : b.PolyWord n) : b.Computes sc (fun i => (-1:ℂ)^n i) := by
  let x (_ : ι) (j : ℕ) := (-1:ℂ)^j
  exact loop (t:=sc) hn x
    (PolyCan.one.cong (fun _ => rfl) (fun _ => (pow_zero _).symm))
    ((PolyCan.sub PolyCan.zero (PolyMoves.token (t:=sc) b n b.size x)).cong
      (fun _ => rfl) (fun _ => by simp [x,pow_succ]))

theorem gainM (hl : b.PolyWord L) (hn : b.PolyWord n) (hs : b.Computes sc s) :
    b.Computes sc (fun i => gain (L i) (n i) (s i)) := by
  have one : b.Computes sc (fun _ => 1) := PolyCan.one
  have j := numeral hn
  have num := hs.add ((((one.add one).mul j).add one).sub (numeral hl))
  have den := (j.add one).inv fun i => by exact_mod_cast Nat.succ_ne_zero (n i)
  exact (num.mul den).cong (fun _ => rfl) fun _ => by simp [gain,div_eq_mul_inv,one_add_one_eq_two]

theorem termM (hl : b.PolyWord L) (hn : b.PolyWord n) (hs : b.Computes sc s) :
    b.Computes sc (fun i => term (L i) (s i) (n i)) := by
  let x (i : ι) := term (L i) (s i)
  have e := PolyReads.climbs (t:=sc) b n x
  have step := gainM (draw e hl) (climbIndex (t:=sc) hn x) (Bench.pull e hs)
  exact loop (t:=sc) hn x PolyCan.one (step.mul (PolyMoves.token (t:=sc) b n b.size x))

theorem predictM (hl : b.PolyWord L) (hs : b.Computes sc s) :
    b.Computes sc (fun i => predict (L i) (s i)) := by
  let x (i : ι) (j : ℕ) := ∑ a∈range j,term (L i) (s i) a
  have e := PolyReads.climbs (t:=sc) b L x
  have step := termM (draw e hl) (climbIndex (t:=sc) hl x) (Bench.pull e hs)
  exact loop (t:=sc) hl x (PolyCan.zero.cong (fun _ => rfl) (fun _ => by simp [x]))
    (((PolyMoves.token (t:=sc) b L b.size x).add step).cong (fun _ => rfl)
      (fun _ => by simp [x,sum_range_succ]))

variable {k : ∀ i, Key (d i)} {r : ∀ i, Row (d i)}

theorem Size.adjustM (c : Size b d) (hk : b.PolyWord (fun i => (k i).val))
    (hr : b.PolyWord (fun i => (r i).val)) :
    b.Computes sc (fun i => adjust (d i) (k i) (r i)) := by
  have count := c.negative (k:=k) (r:=r) hk hr
  have z := (alternate count).cong (fun _ => rfl) (fun i => product_entry (d i) (k i) (r i))
  have two : b.Computes sc (fun _ => (2:ℂ)) :=
    (PolyCan.add PolyCan.one PolyCan.one).cong (fun _ => rfl) (fun _ => by norm_num)
  have scorePaid : b.Computes sc (fun i => score (d i) (k i) (r i)) :=
    ((numeral c.labels).sub (two.mul (numeral count))).cong
      (fun _ => rfl) (fun _ => (score_eq ..).symm)
  have p := predictM c.depth scorePaid
  have q := termM c.depth c.depth scorePaid
  let good i := onRoot (d i) (k i) (r i)
  have e := restricted b (fun i => ¬good i)
  have fd := Bench.pull e (q.mul q)
  have inv := fd.inv fun i => mul_ne_zero (unmatched _ _ i.property) (unmatched _ _ i.property)
  have corr := ((Bench.pull e (z.sub p)).mul inv)
  unfold adjust
  simp only [div_eq_mul_inv]
  exact branchM (c.good (k:=k) (r:=r) hk hr) PolyCan.zero corr

theorem Size.profileM (c : Size b d) (hk : b.PolyWord (fun i => (k i).val)) :
    b.Computes Profile.ty (fun i => (profile (d i) (k i)).data) := by
  have key := (c.badRows (k:=k) hk).encode c.width c.keys
  have e := PolyReads.scan b (fun i => Wd (d i))
  have cells := (c.up e).adjustM (k:=fun t : During (fun i => Wd (d i)) => k t.i) (r:=ix) (draw e hk) (scanIndex c.width)
  exact key.dry.pair (makeShelf (t:=sc) c.width (fun i => adjust (d i) (k i)) cells)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 110000
universe u

def lamp (f x y : ℕ) := (common f x y).card % 2
def lamps (f : ℕ) :=
  shelf fun x : Fin (2^f) => shelf fun y : Fin (2^f) => lamp f x.val y.val
def catalog (d : ℕ) := profiles (profile d)
abbrev stockTy := p bookTy (p (a Profile.ty) (p w (p w grid)))
def stock (d f : ℕ) : T stockTy := (book d,catalog d,span d,2^f,lamps f)

abbrev Params := ℕ × ℕ
def capacity (t : Params) := 2^(bits t.1 + t.2)
def factory (mode : Bool) : Bench mode Params := ⟨capacity,p w w,id⟩

theorem itemCost (mode : Bool) :
    (factory mode).PolyWord Prod.snd ∧ (factory mode).PolyWord (fun t => 2^t.2) := by
  have bound : Small capacity (fun t => 2^t.2) := (Small.self _).mono fun _ =>
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have f : (factory mode).PolyWord Prod.snd :=
    ⟨PolyCan.second,bound.mono fun _ => Nat.lt_two_pow_self.le⟩
  exact ⟨f,f.twoPow f.small bound⟩

theorem catalogM {mode : Bool} {ι : Type u} {b : Bench mode ι} {d : ι → ℕ}
    (c : Size b d) : b.Computes (a Profile.ty) (fun i => catalog (d i)) := by
  let n i := 2^Wd (d i)
  have ep := PolyReads.scan b n
  let get (t : During n) : Key (d t.i) := ⟨t.j,t.hj⟩
  have data := (c.up ep).profileM (k:=get) (scanIndex c.power)
  exact makeShelf (t:=Profile.ty) c.power (fun i j => (profile (d i) j).data) data

theorem stockM (mode : Bool) :
    (factory mode).Computes stockTy (fun t => stock t.1 t.2) := by
  let b := factory mode
  have lift : b.PolyReads (boot mode) Prod.fst :=
    ⟨PolyCan.first,(Small.self capacity).mono fun _ =>
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)⟩
  have c := (boot_frame mode).up lift
  have cards := catalogM c
  have f := (itemCost mode).1
  have size := (itemCost mode).2
  have e := PolyReads.scan b (fun t => 2^t.2)
  have next := draw e size
  have e' := PolyReads.scan (b.scan (fun t => 2^t.2)) (fun t => 2^t.i.2)
  have on := commonM (draw (e'.next e) f) (draw e' (scanIndex size)) (scanIndex next)
    ((size.small.reindex (fun j : During (fun t : During (fun x : Params => 2^x.2) => 2^t.i.2) => j.i.i)).trans (e'.next e).size)
  have table : b.Computes grid (fun t => lamps t.2) := by
    refine makeShelf (t:=a w) size
      (fun t x => shelf fun y : Fin (2^t.2) => lamp t.2 x.val y.val) ?_
    exact makeShelf (t:=w) next (fun t y => lamp t.i.2 t.j y.val)
      (on.residue (.wc 2)).dry
  exact (Bench.pull lift (book_paid mode)).pair
    (cards.pair (c.depth.dry.pair (size.dry.pair table)))

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k d f : ι → ℕ}

theorem capacity_bound {k D d f : ℕ} (h : D*(bits d+f+2) ≤ k) :
    (capacity (d,f)+2)^D ≤ 2^k := by
  have raw : capacity (d,f) + 2 ≤ 2^(bits d+f+2) := by
    have hp := Nat.two_pow_pos (bits d+f)
    change 2^(bits d+f)+2 ≤ _
    rw [pow_add _ _ 2,show (2:ℕ)^2=4 by decide]
    omega
  refine (Nat.pow_le_pow_left raw D).trans ?_
  rw [←pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) h

theorem stockCost (mode : Bool) :
    ∃ D : ℕ, 1≤D ∧ ∀ {ι : Type u} (b : Bench mode ι) (k d f : ι → ℕ),
      b.FreeWord d → b.FreeWord f → Small b.size (fun i => 2^k i) →
      (∀ i, D*(bits (d i)+f i+2) ≤ k i) →
      b.Moves (fun i => 2^k i) stockTy (fun i => stock (d i) (f i)) := by
  obtain ⟨D,h⟩ := stockM mode
  refine ⟨D+1,by omega,?_⟩
  intro ι b k d f hd hf hs hk
  have lim (i : ι) : bits (d i)+f i ≤ k i := by
    have p := hk i
    rw [Nat.succ_mul] at p
    omega
  have e : b.FreeReads (factory mode) (fun i => (d i,f i)) :=
    ⟨hd.toMoves.pair hf.toMoves,hs.mono fun i => Nat.pow_le_pow_right (by decide) (lim i)⟩
  exact Can.mono (Moves.transfer (q:=factory mode) h e)
    (fun i => capacity_bound (by have p := hk i;rw [Nat.succ_mul] at p;omega))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Pro8.Shear
noncomputable section
set_option maxHeartbeats 560000

def pack (m : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => x (m-(t+1)) + 2*pack m x t

theorem pack_lt (m : ℕ) {x : ℕ → ℕ} (hx : ∀ i,x i<2) (t : ℕ) :
    pack m x t < 2^t := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [pack,pow_succ]
    have := hx (m-(t+1))
    omega

theorem pack_digit {m : ℕ} {x : ℕ → ℕ} (hx : ∀ i,x i<2)
    {t : ℕ} (ht : t≤m) (i : ℕ) (hi : i<t) :
    (digit 1 (pack m x t) i).val = x (m-t+i) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [pack]
    cases i with
    | zero =>
      simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx _)]
    | succ i =>
      rw [show m-(t+1)+(i+1)=m-t+i by omega,←ih (by omega) i (by omega)]
      simp only [digit,one_mul,pow_succ',←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt (hx _),zero_add]

def localBit (f t i : ℕ) :=
  lamp f (field f (2*f*i) t) (field f (2*f*i+f) t)

theorem bit_lt (f t i : ℕ) : localBit f t i<2 := Nat.mod_lt _ (by decide)

def pattern (d f t : ℕ) : Key d :=
  ⟨pack (queries d) (localBit f t) (queries d),
    (pack_lt _ (bit_lt f t) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))⟩

theorem pattern_at (d f t : ℕ) (j : Label d) :
    letter d (pattern d f t) j = frequency f (2*f*j.val) t := by
  rw [letter_eq,pattern]
  simp only [pack_digit (bit_lt f t) le_rfl j.val j.isLt,Nat.sub_self,zero_add]
  rw [frequency,chi_common,neg_one_pow_eq_pow_mod_two (R:=ℂ)
    (common f (field f (2*f*j.val) t) (field f (2*f*j.val+f) t)).card]
  rfl

def panel (d f U : ℕ) (i : Fin U) := profile d (pattern d f i.val)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Pro8.Shear OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 550000
universe u

def privateBits (d f : ℕ) := 2*f*queries d
def U (d f : ℕ) := 2^privateBits d f
def stride (d f j : ℕ) := 2^(2*f*(queries d-j))
def cursor (d f x j : ℕ) := (stride d f j,pack (queries d) (localBit f x) j)

theorem stride_step {d f j : ℕ} (h : j < queries d) :
    stride d f j / (2^f*2^f) = stride d f (j+1) := by
  have e : 2*f*(queries d-j)=2*f*(queries d-(j+1))+(f+f) := by
    rw [show queries d-j=queries d-(j+1)+1 by omega,Nat.mul_succ,two_mul]
  rw [stride,e,pow_add,pow_add,Nat.mul_div_cancel _ (by positivity)]
  rfl

theorem stride_le (d f j : ℕ) : stride d f j ≤ U d f :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le ..))

variable {mode : Bool} {ι κ : Type u} {b : Bench mode ι} {z : Bench mode κ}
  {φ : κ → ι} {d f x j : ι → ℕ}

structure Stocked (b : Bench mode ι) (d f : ι → ℕ) : Prop where
  ready : Ready b d
  keys : Small b.size (fun i => 2^Wd (d i))
  available : Now b (a Profile.ty) (fun i => catalog (d i))
  steps : b.FreeWord (fun i => span (d i))
  radix : b.FreeWord (fun i => 2^f i)
  lamps : Now b grid (fun i => Sparse.lamps (f i))

theorem Stocked.up (q : Stocked b d f) (e : z.FreeReads b φ) :
    Stocked z (fun k => d (φ k)) (fun k => f (φ k)) :=
  ⟨q.ready.up e,(q.keys.reindex φ).trans e.covers,q.available.transfer e,
    q.steps.transfer e,q.radix.transfer e,q.lamps.transfer e⟩

theorem Stocked.count (q : Stocked b d f) : b.FreeWord (fun i => queries (d i)) :=
  q.ready.loaded.width.sub (.wc 1)

theorem Stocked.bit (q : Stocked b d f) (hx : b.FreeWord x)
    (hs : b.FreeWord (fun i => 2^(2*f i*j i))) :
    b.FreeWord (fun i => localBit (f i) (x i) (j i)) := by
  let l (i : ι) : Fin (2^f i) := ⟨field (f i) (2*f i*j i) (x i),field_lt ..⟩
  let r (i : ι) : Fin (2^f i) := ⟨field (f i) (2*f i*j i+f i) (x i),field_lt ..⟩
  have hl : b.FreeWord (fun i => (l i).val) := (hx.div hs).residue q.radix
  have hr : b.FreeWord (fun i => (r i).val) :=
    ((hx.div (hs.mul q.radix)).residue q.radix).congr fun i => by simp [r,field,pow_add]
  have row := atNow (t:=a w) (x:=fun i : ι => fun v : Fin (2^f i) =>
    shelf fun t : Fin (2^f i) => lamp (f i) v.val t.val) q.lamps l hl
  have cell := atNow (t:=w) (x:=fun i : ι => fun t : Fin (2^f i) =>
    lamp (f i) (l i).val t.val) row r hr
  exact ⟨cell.toPoly _,(Small.const _ 2).mono fun _ => (bit_lt ..).le⟩

theorem Stocked.scan (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i)))
    (hx : b.FreeWord x) :
    b.Moves (fun i => queries (d i)) w (fun i => (pattern (d i) (f i) (x i)).val) := by
  let m (i : ι) := queries (d i)
  let v (i : ι) (j : ℕ) : T (p w w) := cursor (d i) (f i) (x i) j
  let c := b.climbs m (p w w) v
  have e := FreeReads.climbs (t:=p w w) b m v
  have tab := q.up e
  have old : Now c (p w w) (fun t => v t.i t.j) := tokenNow (t:=p w w) b m v
  have a : c.FreeWord (fun t => stride (d t.i) (f t.i) t.j) :=
    ⟨(Can.fst old).toPoly _,(hu.small.reindex During.i).mono fun _ => stride_le ..⟩
  have packed : c.FreeWord (fun t => (v t.i t.j).2) := by
    refine ⟨(Can.snd old).toPoly _,tab.keys.mono ?_⟩
    intro t
    exact (pack_lt _ (bit_lt _ _) _).le.trans (Nat.pow_le_pow_right (by decide)
      (t.hj.le.trans (Nat.sub_le ..)))
  have next := (a.div (tab.radix.mul tab.radix)).congr fun t =>
    stride_step (d:=d t.i) (f:=f t.i) t.hj
  have bit := tab.bit (j:=fun t : During m => m t.i-(t.j+1)) (hx.transfer e) next
  have step : Now c (p w w) (fun t => v t.i (t.j+1)) :=
    Can.pair next.toMoves (bit.add ((WordIn.wc 2).mul packed)).toMoves
  have start : Now b (p w w) (fun i => v i 0) := Can.pair hu.toMoves (Can.wc 0)
  exact (Can.snd (repeatM (t:=p w w) (u:=fun _ _ => 0) q.count v start step)).mono
    (by simp)

theorem Stocked.pick (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i)))
    (hx : b.FreeWord x) :
    b.Moves (fun i => queries (d i)) Profile.ty
      (fun i => (profile (d i) (pattern (d i) (f i) (x i))).data) := by
  have key := q.scan hu hx
  let v i := pattern (d i) (f i) (x i)
  have e := FreeReads.extend (t:=w) b (fun i => (v i).val)
  have h : (b.extend w (fun i => (v i).val)).FreeWord (fun i => (v i).val) :=
    ⟨PolyCan.second,q.keys.mono fun i => (v i).isLt.le⟩
  exact Can.bind key (Can.anyCost (atNow (t:=Profile.ty) (x:=fun i : ι => fun k =>
    (profile (d i) k).data) (q.available.transfer e) v h))

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 640000
universe u

def spectators (d f k : ℕ) := 2^(k-(d+3)-privateBits d f)
abbrev headerTy := p w boardTy
def header (d f k : ℕ) : T headerTy :=
  (span d,board d (spectators d f k) (U d f) (panel d f (U d f)))

structure Fit (D d f k : ℕ) : Prop where
  one : 1≤D
  room : privateBits d f + (d+3) ≤ k
  setup : D*(bits d+f+2)≤k

variable {D : ℕ}

namespace Fit
variable {d f k : ℕ} (h : Fit D d f k)
include h

theorem exactVolume : volume d (spectators d f k) (U d f) = 2^k := by
  have := h.room
  rw [volume,width_pow,spectators,U,←pow_add,←pow_add]
  congr 1
  omega

theorem panelVolume : U d f*Wd d ≤ 2^k := by
  rw [width_pow,U,←pow_add]
  exact Nat.pow_le_pow_right (by decide) h.room

theorem limits : bits d+f+2≤k := (Nat.le_mul_of_pos_left _ h.one).trans h.setup

theorem keyBound : 2^Wd d ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) ((width_small d).trans (by have := h.limits;omega))

theorem fieldBound : 2^f ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (by have := h.limits;omega)

theorem privateBound : U d f ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (by have := h.room;omega)

theorem spectatorBound : spectators d f k ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (by have := h.room;omega)

theorem spanBound : span d ≤ (2^k+2)^9 := by
  have lt : (d+3+1)/2 ≤ k := by have := h.room;omega
  have step : 2^((d+3+1)/2) ≤ 2^k + 2 :=
    (Nat.pow_le_pow_right (by decide) lt).trans (Nat.le_add_right _ _)
  rw [span,pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_left 2 (2^k)) 8) step

end Fit

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {d f k : ι → ℕ}

theorem readStock (data : Now b stockTy (fun i => stock (d i) (f i)))
    (size : Small b.size (fun i => 2^k i)) (fit : ∀ i,Fit D (d i) (f i) (k i)) :
    Stocked b d f := by
  have keys := size.mono (fun i => (fit i).keyBound)
  have steps := (Small.poly (fun i => 2^k i) 9).trans size
  exact ⟨readBook (d:=d) (Can.fst data) (keys.mono fun _ => Nat.lt_two_pow_self.le),keys,
    Can.fst (Can.snd data),⟨(Can.fst (Can.snd (Can.snd data))).toPoly _,
      steps.mono fun i => (fit i).spanBound⟩,
    ⟨(Can.fst (Can.snd (Can.snd (Can.snd data)))).toPoly _,
      size.mono fun i => (fit i).fieldBound⟩,Can.snd (Can.snd (Can.snd (Can.snd data)))⟩

theorem selected (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i)))
    (fit : ∀ i,Fit D (d i) (f i) (k i)) :
    b.Moves (fun i => 2^k i) (a Profile.ty)
      (fun i => profiles (panel (d i) (f i) (U (d i) (f i)))) := by
  have e := FreeReads.scan b (fun i => U (d i) (f i))
  have cut := (q.up e).pick (hu.transfer e) (scanIndex hu)
  refine Can.mono (arrayFin (t:=Profile.ty) hu
    (fun i j => (panel (d i) (f i) (U (d i) (f i)) j).data)
    (fun i _ => queries (d i)) cut) ?_
  intro i
  rw [sum_const,card_fin,smul_eq_mul,add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,panel_size]
  exact (fit i).panelVolume

theorem readHeader (data : Now b headerTy (fun i => header (d i) (f i) (k i)))
    (size : Small b.size (fun i => 2^k i)) (fit : ∀ i,Fit D (d i) (f i) (k i)) :
    b.FreeWord (fun i => span (d i)) ∧
      Board b d (fun i => spectators (d i) (f i) (k i)) (fun i => U (d i) (f i))
        (fun i => panel (d i) (f i) (U (d i) (f i))) :=
  ⟨⟨(Can.fst data).toPoly _,((Small.poly _ 9).trans size).mono fun i => (fit i).spanBound⟩,
    readBoard (d:=d) (P:=fun i : ι => panel (d i) (f i) (U (d i) (f i))) (Can.snd data)
      (size.mono fun i => (fit i).spectatorBound) (size.mono fun i => (fit i).privateBound)
      (size.mono fun i => (fit i).keyBound)⟩

theorem setupWith (mode : Bool) (aux : Ty) (extra : ℕ → ℕ → T aux)
    (make : ∀ {ι : Type u} {b : Bench mode ι} {d f : ι → ℕ},
      Stocked b d f → b.FreeWord (fun i => U (d i) (f i)) →
      b.Moves (fun i => U (d i) (f i)*Wd (d i)) aux (fun i => extra (d i) (f i))) :
    ∃ D : ℕ, 1≤D ∧ ∀ {ι : Type u} (b : Bench mode ι) (d f k : ι → ℕ),
      b.FreeWord d → b.FreeWord f → b.FreeWord k → Small b.size (fun i => 2^k i) →
      (∀ i,Fit D (d i) (f i) (k i)) →
      b.Moves (fun i => 2^k i) (p headerTy aux)
        (fun i => (header (d i) (f i) (k i),extra (d i) (f i))) := by
  obtain ⟨D,one,build⟩ := stockCost.{u} mode
  refine ⟨D,one,?_⟩
  intro ι b d f k hd hf hk hs fit
  have base := build b k d f hd hf hs (fun i => (fit i).setup)
  let b' := b.extend stockTy (fun i => stock (d i) (f i))
  have e := FreeReads.extend (t:=stockTy) b (fun i => stock (d i) (f i))
  have data : Now b' stockTy (fun i => stock (d i) (f i)) := Can.second
  have q := readStock (d:=d) (f:=f) data hs fit
  have power {n : ι → ℕ} (h : b'.FreeWord n) (le : ∀ i, n i ≤ k i) :
      b'.Moves (fun i => 2^k i) w (fun i => 2^n i) :=
    Can.wTwo h.toMoves.anyCost h.small
      (hs.mono fun i => Nat.pow_le_pow_right (by decide) (le i))
      (Dom.of_le fun i => (le i).trans Nat.lt_two_pow_self.le)
  have height : b'.FreeWord (fun i => privateBits (d i) (f i)) :=
    ((WordIn.wc 2).mul (hf.transfer e)).mul q.count
  let v (i : ι) : T (p w w) :=
    (spectators (d i) (f i) (k i),U (d i) (f i))
  have hi := power height fun i => (Nat.le_add_right ..).trans (fit i).room
  have lo := power (((hk.transfer e).sub ((hd.transfer e).add (.wc 3))).sub height)
    (fun _ => by simp;omega)
  have store : b'.Moves (fun i => 2^k i) (p w w) v := lo.pair hi
  let c := b'.extend (p w w) v
  have e' := FreeReads.extend (t:=p w w) b' v
  have hu : c.FreeWord (fun i => U (d i) (f i)) :=
    ⟨Can.second.snd.toPoly _,hs.mono fun i => (fit i).privateBound⟩
  have ready := selected (q.up e') hu fit
  have tagLen : Now c w (fun i => span (d i)) := (q.steps.transfer e').toMoves
  have rep : Now c w (fun i => spectators (d i) (f i) (k i)) := Can.second.fst
  have bk : Now c bookTy (fun i => book (d i)) := Can.fst (data.transfer e')
  have more := Can.mono (make (q.up e') hu) (fun i => (fit i).panelVolume)
  have pre : c.Moves (fun i => 2^k i) headerTy
      (fun i => header (d i) (f i) (k i)) :=
    tagLen.anyCost.pair (bk.anyCost.pair (rep.anyCost.pair (hu.toMoves.anyCost.pair ready)))
  exact Can.bind base (Can.bind store (Can.pair pre more))


end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 940000
universe u

def pencil (d f k : ℕ) := Pro8.Bare.masked (d+3) k f
def child (d f : ℕ) := Pro8.Slab.H (privateBits d f) 0
def compressor (d f k : ℕ) :=
  correction (spectators d f k) (panel d f (U d f)) (child d f) (child d f)
def joint (d f k : ℕ) :=
  correctedOp (span d) (pencil d f k) (compressor d f k) ((U d f:ℂ)⁻¹)
def batches (d f k : ℕ) := 2*2^d*spectators d f k
def invoice (d f k tw rw : ℕ) := 2^k +
  (2*Paid.work (span d) (2^k) tw + (12*(d+4)*2^k+batches d f k*rw) + U d f + 2^k)
def tariff (d f k tf rf : ℕ) := 2*span d*tf + batches d f k*rf

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr aux : Ty} {head : ι → T hdr} {extra : ι → T aux}
  {N C F G : ι → ℕ} {A : ι → Op}

theorem keepHeader (x : ι → T aux)
    (op : Executes mode cl bank N (hdr:=hdr) head A C F) :
    Executes mode cl bank N (hdr:=p hdr aux) (fun i => (head i,x i)) A C F := by
  exact Able.mono (op.header (hdr:=p hdr aux) (head:=fun i => (head i,x i))
    (U:=fun _ => 0) Can.first) (fun _ => by simp) (fun _ => le_rfl)

theorem makeHeader (build : (antimix mode bank head).Moves G aux extra)
    (op : Executes mode cl bank N (hdr:=p hdr aux) (fun i => (head i,extra i)) A C F) :
    Executes mode cl bank N (hdr:=hdr) head A (fun i => G i+C i) F := by
  exact op.header (hdr:=hdr) (head:=head) (Can.id.pair build)

variable {D : ℕ} {d f k tw rw tf rf : ι → ℕ}

theorem runPrepared (size : Small bank.B (fun i => 2^k i))
    (fit : ∀ i,Fit D (d i) (f i) (k i))
    (data : Now (antimix mode bank head) headerTy (fun i => header (d i) (f i) (k i)))
    (ht : Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => pencil (d i) (f i) (k i)) tw tf)
    (hr : Executes mode cl bank (fun i => U (d i) (f i)) (hdr:=hdr) head
      (fun i => child (d i) (f i)) rw rf) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => joint (d i) (f i) (k i))
      (fun i => 2*Paid.work (span (d i)) (2^k i) (tw i) +
        (12*(d i+4)*2^k i+batches (d i) (f i) (k i)*rw i) + U (d i) (f i) + 2^k i)
      (fun i => tariff (d i) (f i) (k i) (tf i) (rf i)) := by
  obtain ⟨depth,ready⟩ := readHeader (d:=d) (f:=f) (k:=k) data size fit
  have rep := equal_rows ready (fun _ => Nat.two_pow_pos _) hr
  have len := ready.privateSize
  have coeff := (FreeWord.numeralM len).inv fun i => by
    exact_mod_cast (Nat.two_pow_pos (privateBits (d i) (f i))).ne'
  simp only [(fit _).exactVolume] at rep
  exact Paid.corrected size depth coeff ht rep


end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear Pro8.Slab Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 700000

theorem adr {W V : ℕ} (i : Fin W) (j : Fin V) :
    (address i j).val = j.val + V*i.val := rfl

theorem address_div {W V : ℕ} (i : Fin W) (j : Fin V) :
    (address i j).divNat=i ∧ (address i j).modNat=j := by
  have h := finProdFinEquiv.symm_apply_apply (i,j)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem at_all {R U : ℕ} (j : Fin (R*U)) : address j.divNat j.modNat = j :=
  finProdFinEquiv.apply_symm_apply j

theorem H_at (n : ℕ) (x : Line) (r : ℕ) (j : Fin (2^n)) :
    H n 0 x (j.val+2^n*r) = ∑ v : Fin (2^n),chi n j.val v.val * x (v.val+2^n*r) := by
  have f : field n 0 (j.val+2^n*r) = j.val := by
    simp [field,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  rw [H_apply,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun v _ => ?_
  rw [←same_index v.isLt,f]
  have line : row 0 n (j.val+2^n*r)=r := by
    simp [Nat.mod_one,row,Pro8.CliffordCNOT.cat,Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt j.isLt]
  rw [line]
  simp [Nat.mod_one,atCell,Pro8.CliffordCNOT.cat,mul_comm,add_comm]

theorem H_low (n : ℕ) (x : Line) (j : Fin (2^n)) :
    H n 0 x j.val = ∑ v : Fin (2^n),chi n j.val v.val*x v.val := by
  simpa using H_at n x 0 j


variable {W B R n : ℕ}

theorem acted_H (x : Tile (R*2^n) W) (r : Fin W) (s : Fin R) (j : Fin (2^n)) :
    acted (H n 0) x (address s j) r =
      ∑ v : Fin (2^n),chi n j.val v.val * x (address s v) r := by
  rw [acted_at,H_low]
  exact sum_congr rfl fun _ _ => by rw [lane_at]

theorem acted_twice (x : Tile (R*2^n) W) :
    acted (H n 0) (acted (H n 0) x) = ((2:ℂ)^n) • x := by
  funext p i
  rw [←at_all p,acted_H]
  let z := lane x (address i p.divNat)
  have eq : ∑ v : Fin (2^n),
      chi n p.modNat.val v.val * acted (H n 0) x (address p.divNat v) i =
      (H n 0 * H n 0) z p.modNat.val := by
    rw [Module.End.mul_apply,H_low]
    exact sum_congr rfl fun _ _ => by rw [acted_at]
  rw [eq,H_square,LinearMap.smul_apply,Module.End.one_apply,Pi.smul_apply]
  simp only [z,lane_at,Pi.smul_apply]

theorem nested (i : Fin W) (s : Fin R) (j : Fin (2^n)) :
    (address i (address s j)).val = j.val+2^n*(address i s).val := by
  simp only [adr];ring

theorem H_columns (x : Line) :
    columns (R*2^n) W (H n 0 x) = acted (H n 0) (columns (R*2^n) W x) := by
  funext p i
  rw [←at_all p,acted_H]
  simp only [columns,nested,H_at]

theorem unflatten {V W : ℕ} (x : Tile V W) : columns V W (flatten x)=x := by
  funext j i
  exact flat_at _ _ _

theorem H_check (g : Wire W B) (x : Tile (R*2^n) W) :
    acted (H n 0) (fun p => check g (x p)) = fun p => check g (acted (H n 0) x p) := by
  funext p i
  rw [←at_all p,acted_H]
  simp only [check,push,ite_true,acted_H,mul_sum]
  exact sum_comm

theorem H_scatter (g : Wire W B) (x : Tile (R*2^n) B) :
    acted (H n 0) (fun p => scatter g (x p)) = fun p => scatter g (acted (H n 0) x p) := by
  funext p i
  rw [←at_all p,acted_H]
  simp only [scatter,pull,ite_true,acted_H,mul_sum]
  exact sum_comm

theorem H_compressor (d f k : ℕ) (x : Line) (p : Fin (spectators d f k * U d f)) :
    columns (spectators d f k * U d f) (Wd d) (child d f (compressor d f k x)) p =
      ((2:ℂ)^privateBits d f) • scatter (graph d)
        ((panel d f (U d f) p.modNat).apply (check (graph d)
          (columns (spectators d f k * U d f) (Wd d) (child d f x) p))) := by
  unfold compressor correction
  simp only [child,U,LinearMap.coe_mk,AddHom.coe_mk,passage,H_columns,unflatten]
  unfold inward outward
  rw [H_scatter,acted_twice,H_check]
  funext i
  simp only [Pi.smul_apply,scatter,pull,ite_true,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => rfl

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear Pro8.Slab Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 1000000

theorem field_low {n a f : ℕ} (fit : a+f≤n) (t : ℕ) :
    field f a (t%2^n) = field f a t := by
  simp only [field,←Nat.mod_mul_right_div_self,←pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit)]

theorem frequency_low {n j f : ℕ} (fit : j+2*f≤n) (t : ℕ) :
    frequency f j (t%2^n) = frequency f j t := by
  rw [frequency,frequency,field_low (by omega),field_low (by omega)]

theorem newton_read (L : ℕ) (T H : Op) (s : ℂ) (t : ℕ)
    (eig : ∀ x,H (T x) t = s * H x t) (x : Line) (j : ℕ) :
    H (newton L T j x) t = term L s j * H x t := by
  induction j with
  | zero => simp [newton,term]
  | succ j ih =>
    rw [newton_apply,map_smul,map_add,map_smul,Pi.smul_apply,Pi.add_apply,
      Pi.smul_apply,eig,ih,term,gain,div_eq_mul_inv]
    simp only [smul_eq_mul]
    ring

theorem predict_read (L : ℕ) (T H : Op) (s : ℂ) (t : ℕ)
    (eig : ∀ x,H (T x) t = s * H x t) (x : Line) :
    H (predictOp L T x) t = predict L s * H x t := by
  simp only [predictOp,sumOp,LinearMap.sum_apply,map_sum,Finset.sum_apply,
    newton_read L T H s t eig,predict,sum_mul]

def base (d f k : ℕ) := spectators d f k * U d f
abbrev Slot (d f k : ℕ) := Fin (spectators d f k * U d f)
def rowView (d f k : ℕ) (x : Line) (p : Slot d f k) :=
  columns (base d f k) (Wd d) (child d f x) p

variable {d f k : ℕ}

theorem top_field (fit : privateBits d f + (d+3) ≤ k)
    (i : Row d) (p : Slot d f k) :
    field (d+3) (k-(d+3)) (address i p).val = i.val := by
  have len : spectators d f k * U d f = 2^(k-(d+3)) := by
    rw [spectators,U,←pow_add]
    congr 1
    omega
  have hp := p.isLt.trans_eq len
  rw [field,adr]
  have eq : (spectators d f k*U d f)*i.val = 2^(k-(d+3))*i.val := congrArg (·*i.val) len
  rw [eq,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hp,zero_add,
    Nat.mod_eq_of_lt (row_lt i)]

theorem private_index (i : Row d) (p : Slot d f k) :
    (address i p).val % U d f = p.modNat.val := by
  rw [adr,mul_assoc,mul_left_comm]
  exact Nat.add_mul_mod_self_left .. 

theorem eigen_score (fit : privateBits d f + (d+3) ≤ k)
    (i : Row d) (p : Slot d f k) :
    eigen (queries d) f (Pro8.Bare.masks (d+3) k) (address i p).val =
      score d (pattern d f p.modNat.val) i := by
  rw [eigen,←Fin.sum_univ_eq_sum_range,score]
  refine sum_congr rfl fun j _ => ?_
  have sub : 2*f*j.val+2*f ≤ privateBits d f := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ j.isLt
  rw [entry,epsilon,Pro8.Bare.masks,top_field fit,pattern_at,
    ←frequency_low sub (address i p).val,←private_index i p]
  rfl

theorem pencil_read (fit : privateBits d f + (d+3) ≤ k)
    (i : Row d) (p : Slot d f k) (x : Line) :
    child d f (pencil d f k x) (address i p).val =
      score d (pattern d f p.modNat.val) i * child d f x (address i p).val := by
  have e : Pro8.ListCode64.queries (d+3)=queries d := by
    rw [Pro8.ListCode64.queries,queries,width_pow]
  rw [pencil,child,Pro8.Bare.masked,e,weighted_read (n:=privateBits d f) le_rfl _
    (fun z _ => masks_fixed fit z),eigen_score fit]

theorem predict_view (fit : privateBits d f + (d+3) ≤ k) (p : Slot d f k) (x : Line) :
    rowView d f k (predictOp (span d) (pencil d f k) x) p =
      pv d (pattern d f p.modNat.val) * rowView d f k x p := by
  funext i
  exact predict_read _ _ _ _ _ (pencil_read fit i p) x

theorem residue_view (fit : privateBits d f + (d+3) ≤ k) (p : Slot d f k) (x : Line) :
    rowView d f k (residueOp (span d) (pencil d f k) x) p =
      qv d (pattern d f p.modNat.val) * rowView d f k x p := by
  funext i
  exact newton_read (span d) _ _ _ _ (pencil_read fit i p) x (span d)

theorem joint_read (fit : privateBits d f + (d+3) ≤ k) (p : Slot d f k) (x : Line) :
    rowView d f k (joint d f k x) p =
      parity d (pattern d f p.modNat.val) • rowView d f k x p := by
  let l := pattern d f p.modNat.val
  let Q := residueOp (span d) (pencil d f k)
  let P := predictOp (span d) (pencil d f k)
  let C := compressor d f k
  have split : rowView d f k (joint d f k x) p =
      rowView d f k (P x) p + ((U d f:ℂ)⁻¹) • rowView d f k (Q (C (Q x))) p := by
    funext i
    simp only [rowView,columns,joint,correctedOp,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.mul_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,P,Q,C]
  have lift : rowView d f k (C (Q x)) p =
      (U d f:ℂ) • scatter (graph d)
        ((profile d l).apply (check (graph d) (rowView d f k (Q x) p))) := by
    rw [show (U d f:ℂ)=(2:ℂ)^privateBits d f by simp [U]]
    exact H_compressor d f k (Q x) p
  have nz : (U d f:ℂ)≠0 := by exact_mod_cast (Nat.two_pow_pos (privateBits d f)).ne'
  rw [split,predict_view fit,residue_view fit,lift,residue_view fit,
    mul_smul_comm,inv_smul_smul₀ nz]
  exact profile_repair d l (rowView d f k x p)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse.Rails
open Finset Pro8.Shear
noncomputable section
set_option maxHeartbeats 670000

def low (f t : ℕ) := t%2^f
def rest (f t : ℕ) := t/2^f
def join (f u v : ℕ) := u+2^f*v
def tail (f t : ℕ) := rest f (rest f t)
def high (f t : ℕ) := low f (rest f t)

def swap (f : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,t => join f (high f t) (join f (low f t) (swap f m (tail f t)))

def wave (f : ℕ) : ℕ → ℕ → ℂ
  | 0,_ => 1
  | m+1,t => chi f (low f t) (high f t) * wave f m (tail f t)

theorem low_lt (f t : ℕ) : low f t < 2^f := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem high_lt (f t : ℕ) : high f t < 2^f := low_lt ..

theorem joined {f x : ℕ} (h : x<2^f) (y : ℕ) :
    low f (join f x y)=x ∧ rest f (join f x y)=y := by
  simp [low,rest,join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos f),Nat.div_eq_of_lt h]

theorem join_lt {f n x y : ℕ} (hx : x<2^f) (hy : y<2^n) : join f x y<2^(f+n) := by
  rw [join,pow_add,Nat.add_comm]
  exact (Nat.add_lt_add_left hx _).trans_le
    (by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ hy)

theorem width (f m : ℕ) : 2*f*(m+1)=f+(f+2*f*m) := by ring

theorem swap_lt (f m t : ℕ) : swap f m t < 2^(2*f*m) := by
  induction m generalizing t with
  | zero => simp [swap]
  | succ m ih =>
    rw [swap,width]
    exact join_lt (high_lt ..) (join_lt (low_lt ..) (ih _))

theorem apart (f m t : ℕ) :
    low f (swap f (m+1) t) = high f t ∧
    high f (swap f (m+1) t) = low f t ∧
    tail f (swap f (m+1) t) = swap f m (tail f t) := by
  rw [swap]
  exact ⟨(joined (high_lt ..) _).1,
    by rw [high, (joined (high_lt ..) _).2,(joined (low_lt ..) _).1],
    by rw [tail, (joined (high_lt ..) _).2,(joined (low_lt ..) _).2]⟩

theorem tail_lt (f m t : ℕ) (ht : t<2^(2*f*(m+1))) : tail f t<2^(2*f*m) := by
  rw [width,pow_add,pow_add] at ht
  unfold tail rest
  apply Nat.div_lt_of_lt_mul
  apply Nat.div_lt_of_lt_mul
  exact ht

theorem swap_twice (f m t : ℕ) (ht : t<2^(2*f*m)) : swap f m (swap f m t)=t := by
  induction m generalizing t with
  | zero => simp [swap] at *;omega
  | succ m ih =>
    rw [swap,(apart f m t).2.1,(apart f m t).1,(apart f m t).2.2,
      ih _ (tail_lt f m t ht)]
    unfold join high tail low rest
    rw [Nat.mod_add_div,Nat.mod_add_div]

theorem wave_swap (f m t : ℕ) : wave f m (swap f m t) = wave f m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [wave,(apart f m t).1,(apart f m t).2.1,(apart f m t).2.2,ih,chi_swap,wave]

theorem wave_sq (f m t : ℕ) : wave f m t * wave f m t=1 := by
  induction m generalizing t with
  | zero => simp [wave]
  | succ m ih => rw [wave,mul_mul_mul_comm,chi_unit,ih,one_mul]

theorem wave_zero (f m : ℕ) : wave f m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wave,low,high,tail,rest,chi,ih]

theorem chi_split (f n x y : ℕ) :
    chi (f+n) x y = chi f (low f x) (low f y) * chi n (rest f x) (rest f y) := by
  rw [chi,prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp [low,Nat.testBit_mod_two_pow,mem_range.mp hi]
  · refine prod_congr rfl fun i _ => ?_
    simp [rest,Nat.testBit_div_two_pow,Nat.add_comm i f]

theorem polar (f m x y : ℕ) :
    wave f m (x ^^^ y) = wave f m x * wave f m y * chi (2*f*m) (swap f m x) y := by
  induction m generalizing x y with
  | zero => simp [wave,chi]
  | succ m ih =>
    have h1 : low f (x ^^^ y) = low f x ^^^ low f y := Nat.xor_mod_two_pow
    have h2 : high f (x ^^^ y) = high f x ^^^ high f y := by
      simp only [high,low,rest,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
    have h3 : tail f (x ^^^ y) = tail f x ^^^ tail f y := by
      simp only [tail,rest,Nat.xor_div_two_pow]
    rw [wave,h1,h2,h3,ih,wave,wave,width,chi_split,chi_split,
      (apart f m x).1]
    change _ = _ * (chi f (high f x) (low f y) *
      (chi f (high f (swap f (m+1) x)) (high f y) *
      chi (2*f*m) (tail f (swap f (m+1) x)) (tail f y)))
    rw [(apart f m x).2.1,(apart f m x).2.2,chi_xor,
      chi_swap _ (_ ^^^ _),chi_swap _ (_ ^^^ _),chi_xor,chi_xor,
      chi_swap _ (high f x) (low f x),chi_swap _ (high f y) (low f y),
      chi_swap _ (high f y) (low f x)]
    ring

theorem field_tail (f a t : ℕ) :
    field f (2*f+a) t = field f a (tail f t) := by
  rw [field,field,tail,rest,rest,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    pow_add,two_mul,pow_add,mul_assoc]

theorem wave_product (f m t : ℕ) :
    wave f m t = ∏ i∈range m,frequency f (2*f*i) t := by
  induction m generalizing t with
  | zero => simp [wave]
  | succ m ih =>
    rw [prod_range_succ',wave,ih,mul_comm]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [frequency,frequency,Nat.mul_succ,add_comm (2*f*i) (2*f),add_assoc,field_tail,field_tail]
    · simp [frequency,field,high,low,rest]

theorem wave_pattern (d f t : ℕ) :
    wave f (queries d) t = parity d (pattern d f t) := by
  rw [wave_product,←Fin.prod_univ_eq_prod_range,parity]
  exact prod_congr rfl fun _ _ => (pattern_at ..).symm

end
end Pro9.B10.Sparse.Rails

end

section


namespace Pro9.B10.Sparse.Rails
open Finset Pro8.Shear Pro8.Slab Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 800000

def mass (f m : ℕ) := ∑ i : Fin (2^(2*f*m)),wave f m i.val

theorem spectrum (f m : ℕ) (j : Fin (2^(2*f*m))) :
    ∑ v : Fin (2^(2*f*m)),chi (2*f*m) j.val v.val * wave f m v.val =
      wave f m j.val * mass f m := by
  let u := swap f m j.val
  have hs : mass f m = ∑ v : Fin (2^(2*f*m)), wave f m (u ^^^ v.val) := by
    rw [mass,Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range (fun v => wave f m (u ^^^ v)),
      ←Pro8.Bare.xor_sum (swap_lt f m j.val) (wave f m)]
    exact sum_congr rfl fun _ _ => by rw [Nat.xor_comm]
  rw [hs,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [polar,wave_swap,swap_twice _ _ _ j.isLt]
  have t := wave_sq f m j.val
  calc
    _ = (wave f m j.val * wave f m j.val) *
        (chi (2*f*m) j.val v.val * wave f m v.val) := by rw [t,one_mul]
    _ = _ := by ring

theorem mass_square (f m : ℕ) :
    mass f m * mass f m = (2:ℂ)^(2*f*m) := by
  let n := 2*f*m
  let z : Fin (2^n) := ⟨0,Nat.two_pow_pos _⟩
  have h : (H n 0 * H n 0) (wave f m) z.val = (2:ℂ)^n := by
    rw [H_square,LinearMap.smul_apply,Pi.smul_apply,Module.End.one_apply,smul_eq_mul]
    exact (congrArg ((2:ℂ)^n * ·) (wave_zero f m)).trans (mul_one _)
  have eq : (H n 0 * H n 0) (wave f m) z.val = mass f m * mass f m := by
    rw [Module.End.mul_apply,H_low]
    calc
      _ = ∑ v : Fin (2^n), wave f m v.val * mass f m := by
        refine sum_congr rfl fun v _ => ?_
        rw [H_low,spectrum]
        simp [z,chi]
      _ = _ := by rw [←sum_mul];rfl
  exact eq.symm.trans h

theorem twisted (f m : ℕ) (x : Fin (2^(2*f*m)) → ℂ) (j : Fin (2^(2*f*m))) :
    ∑ v : Fin (2^(2*f*m)), chi (2*f*m) (swap f m j.val) v.val *
      (wave f m v.val *
        ∑ u : Fin (2^(2*f*m)),chi (2*f*m) v.val u.val * (wave f m u.val * x u)) =
    (mass f m * wave f m j.val) *
      ∑ u : Fin (2^(2*f*m)),chi (2*f*m) j.val u.val * x u := by
  let n := 2*f*m
  let q := swap f m j.val
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let z : Fin (2^n) := ⟨q ^^^ u.val,Nat.xor_lt_two_pow (swap_lt ..) u.isLt⟩
  calc
    _ = (∑ v : Fin (2^n),chi n z.val v.val * wave f m v.val) * (wave f m u.val * x u) := by
      rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      dsimp only [n,z,q]
      rw [chi_swap _ (_ ^^^ _) _,chi_xor,chi_swap _ _ (swap f m j.val)]
      ring
    _ = _ := by
      rw [spectrum]
      dsimp only [z,q]
      rw [polar,wave_swap,swap_twice _ _ _ j.isLt]
      calc
        _ = (wave f m u.val * wave f m u.val) *
            (mass f m * wave f m j.val * (chi (2*f*m) j.val u.val * x u)) := by ring
        _ = _ := by rw [wave_sq,one_mul]

end
end Pro9.B10.Sparse.Rails

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear Pro8.Slab Pro8.JointSelector Rails
noncomputable section
set_option maxHeartbeats 850000

def pre (d f : ℕ) (x : Line) : Line :=
  fun t => wave f (queries d) (t%U d f) * x t
def source (d f t : ℕ) :=
  swap f (queries d) (t%U d f) + U d f*(t/U d f)
def post (d f : ℕ) (x : Line) : Line := fun t =>
  (mass f (queries d) * wave f (queries d) (t%U d f)) * x (source d f t)

variable {d f k D : ℕ}

theorem gridVolume (fit : Fit D d f k) :
    (Wd d * spectators d f k) * U d f = 2^k := by
  rw [mul_assoc]
  exact fit.exactVolume

theorem high_lt (fit : Fit D d f k) {t : ℕ} (ht : t<2^k) :
    t/U d f < Wd d * spectators d f k := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  exact ht.trans_eq (gridVolume fit).symm

theorem source_lt (fit : Fit D d f k) {t : ℕ} (ht : t<2^k) :
    source d f t < 2^k := by
  let r : Fin (Wd d * spectators d f k) := ⟨t/U d f, high_lt fit ht⟩
  let j : Fin (U d f) := ⟨_,swap_lt f (queries d) (t % U d f)⟩
  exact (address r j).isLt.trans_eq (gridVolume fit)

theorem joint_lane (fit : Fit D d f k) (x : Line)
    (r : Fin (Wd d * spectators d f k)) (j : Fin (U d f)) :
    child d f (joint d f k x) (j.val+U d f*r.val) =
    wave f (queries d) j.val * child d f x (j.val+U d f*r.val) := by
  have h := congrFun (joint_read fit.room (address r.modNat j) x) r.divNat
  have pos : (address r.divNat (address r.modNat j)).val = j.val+U d f*r.val := by
    calc
      _ = j.val+U d f*(address r.divNat r.modNat).val := by simp only [adr];ring
      _ = _ := by rw [at_all]
  simp only [rowView,columns,Pi.smul_apply,smul_eq_mul,
    (address_div r.modNat j).2] at h
  rw [wave_pattern,←pos]
  exact h

theorem child_at (d f : ℕ) (x : Line) (r : ℕ) (j : Fin (U d f)) :
    child d f x (j.val+U d f*r) = ∑ v : Fin (U d f),
      chi (privateBits d f) j.val v.val*x (v.val+U d f*r) :=
  H_at _ _ _ _

theorem raw_join (fit : Fit D d f k) (x : Line)
    (r : Fin (Wd d * spectators d f k)) (j : Fin (U d f)) :
    ((2:ℂ)^privateBits d f) *
        joint d f k (pre d f x) (swap f (queries d) j.val+U d f*r.val) =
      (mass f (queries d) * wave f (queries d) j.val) *
        child d f x (j.val+U d f*r.val) := by
  let n := privateBits d f
  let m := queries d
  let q : Fin (U d f) := ⟨swap f m j.val,swap_lt ..⟩
  let y := joint d f k (pre d f x)
  have twice : (child d f * child d f) y (q.val+U d f*r.val) =
      ((2:ℂ)^n)*y (q.val+U d f*r.val) := by
    rw [child,H_square,LinearMap.smul_apply,Module.End.one_apply,Pi.smul_apply,smul_eq_mul]
  rw [←twice,Module.End.mul_apply]
  have left : child d f (child d f y) (q.val+U d f*r.val) =
      ∑ v : Fin (U d f),chi n q.val v.val *
        (wave f m v.val * ∑ u : Fin (U d f),chi n v.val u.val *
          (wave f m u.val * x (u.val+U d f*r.val))) := by
    rw [child_at]
    refine sum_congr rfl fun v _ => ?_
    have step := joint_lane fit (pre d f x) r v
    unfold y
    rw [step,child_at]
    congr 2
    refine sum_congr rfl fun u _ => ?_
    simp only [pre,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt,m,n]
  exact left.trans ((twisted f m (fun u => x (u.val+U d f*r.val)) j).trans
    (congrArg (_ * ·) (H_at n x r.val j).symm))

theorem reduce_lane (fit : Fit D d f k) (x : Line)
    (r : Fin (Wd d * spectators d f k)) (j : Fin (U d f)) :
    post d f (joint d f k (pre d f x)) (j.val+U d f*r.val) =
      child d f x (j.val+U d f*r.val) := by
  have hp : 0 < U d f := Nat.two_pow_pos _
  rw [post,source,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt j.isLt,zero_add]
  have h := raw_join fit x r j
  let z := mass f (queries d) * wave f (queries d) j.val
  have eq : z*z=(2:ℂ)^privateBits d f := by
    rw [show z=mass f (queries d) * wave f (queries d) j.val from rfl,
      mul_mul_mul_comm,wave_sq,mul_one,mass_square]
    rfl
  have nz : z≠0 := left_ne_zero_of_mul
    (eq.trans_ne (pow_ne_zero _ (by norm_num : (2:ℂ)≠0)))
  apply mul_left_cancel₀ nz
  rw [←mul_assoc,eq]
  exact h

theorem plain (fit : Fit D d f k) (x : Line) (t : ℕ) (ht : t<2^k) :
    post d f (joint d f k (pre d f x)) t = child d f x t := by
  let r : Fin (Wd d*spectators d f k) := ⟨_,high_lt fit ht⟩
  let j : Fin (U d f) := ⟨_,Nat.mod_lt t (Nat.two_pow_pos _)⟩
  simpa only [r,j,Nat.mod_add_div] using reduce_lane fit x r j

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Pro8.Shear Rails OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 770000
universe u

abbrev railTy := a (p w sc)
def rail (d f j : ℕ) := shelf fun t : Fin (U d f) =>
  (swap f j t.val,wave f j t.val)

variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {d f j x : ι → ℕ}

theorem Stocked.signNow (q : Stocked b d f) (hx : b.FreeWord x) :
    Now b sc (fun i => chi (f i) (low (f i) (x i)) (high (f i) (x i))) := by
  have stride : b.FreeWord (fun i => 2^(2*f i*0)) :=
    (WordIn.wc 1).congr fun _ => by simp
  have a := q.bit (j:=fun _ => 0) hx stride
  refine (Can.branch a.toMoves Can.one (Can.sub Can.zero Can.one)).congr ?_
  intro i
  rw [chi_common,neg_one_pow_eq_pow_mod_two]
  have h : localBit (f i) (x i) 0 =
      (common (f i) (low (f i) (x i)) (high (f i) (x i))).card%2 := by
    simp [localBit,lamp,field,low,high,rest]
  rw [←h]
  rcases (show localBit (f i) (x i) 0=0 ∨ localBit (f i) (x i) 0=1 by
    have := bit_lt (f i) (x i) 0;omega) with h|h <;> simp [h]

theorem nextRail (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i)))
    (hj : ∀ i,j i<queries (d i)) (ht : Now b railTy (fun i => rail (d i) (f i) (j i)))
    (hx : b.FreeWord x) (bound : ∀ i,x i < U (d i) (f i)) :
    Now b (p w sc) (fun i => (swap (f i) (j i+1) (x i),wave (f i) (j i+1) (x i))) := by
  let r (i : ι) : Fin (U (d i) (f i)) := ⟨tail (f i) (x i),
    lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.div_le_self ..)) (bound i)⟩
  have a := hx.residue q.radix
  have b' := (hx.div q.radix).residue q.radix
  have idx : b.FreeWord (fun i => (r i).val) := (hx.div q.radix).div q.radix
  have pair := atNow (t:=p w sc) (x:=fun i : ι => fun t : Fin (U (d i) (f i)) =>
    (swap (f i) (j i) t.val,wave (f i) (j i) t.val)) ht r idx
  have w0 : b.FreeWord (fun i => swap (f i) (j i) (r i).val) :=
    ⟨(Can.fst pair).toPoly _,hu.small.mono fun i =>
      (swap_lt ..).le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (hj i).le))⟩
  have word := b'.add (q.radix.mul (a.add (q.radix.mul w0)))
  exact Can.pair word.toMoves ((q.signNow hx).mul (Can.snd pair))

theorem Stocked.railM (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i))) :
    b.Moves (fun i => U (d i) (f i)*Wd (d i)) railTy
      (fun i => rail (d i) (f i) (queries (d i))) := by
  let m i := queries (d i)
  let n i := U (d i) (f i)
  let v (i : ι) (t : ℕ) := rail (d i) (f i) t
  have zero : b.Moves n railTy (fun i => v i 0) :=
    fastArray (t:=p w sc) hu (fun _ _ => (0,1)) (Can.pair (Can.wc 0) Can.one)
  have e := FreeReads.climbs (t:=railTy) b m v
  let c := b.climbs m railTy v
  have e' := FreeReads.scan c (fun t => n t.i)
  have both := e'.next e
  have prev : Now c railTy (fun t => v t.i t.j) := tokenNow (t:=railTy) b m v
  let D := During (fun t : During m => n t.i)
  have step : c.Moves (fun t => n t.i) railTy (fun t => v t.i (t.j+1)) := by
    refine fastArray (t:=p w sc) (hu.transfer e)
      (fun t j => (swap (f t.i) (t.j+1) j.val,wave (f t.i) (t.j+1) j.val)) ?_
    exact nextRail (j:=fun t : D => t.i.j) (q.up both) (hu.transfer both)
      (fun t => t.i.hj) (prev.transfer e') (scanIndex (hu.transfer e)) (fun t => t.hj)
  have run := Can.loop (t:=railTy) (uB:=fun i _ => n i) (v:=v) q.count.toMoves
    zero step q.count.small
  refine run.weaken ⟨2,?_⟩
  intro i
  have hp : 1≤n i := Nat.two_pow_pos _
  have small := Nat.le_mul_of_pos_right (m i) hp
  simp only [Nat.zero_add,sum_const,card_range,smul_eq_mul]
  change n i + m i + m i*n i + 1 ≤ 2*(n i*Wd (d i)+1)
  have large : n i*Wd (d i)=m i*n i+n i := by
    rw [←panel_size];unfold m;ring
  omega

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open Finset Rails OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector (Op)
noncomputable section
set_option maxHeartbeats 750000
universe u

def railFinal (d f : ℕ) := rail d f (queries d)
abbrev normalTy := p railTy sc
def normal (d f : ℕ) : T normalTy := (railFinal d f,mass f (queries d))

variable {mode : Bool} {cl : Paint} {ι κ : Type u} {b : Bench mode ι} {z : Bench mode κ}
  {φ : κ → ι} {d f k t : ι → ℕ}

theorem railRow (data : Now b railTy (fun i => railFinal (d i) (f i)))
    (j : ∀ i, Fin (U (d i) (f i))) (hj : b.FreeWord (fun i => (j i).val)) :
    Now b (p w sc) (fun i => (swap (f i) (queries (d i)) (j i).val,
      wave (f i) (queries (d i)) (j i).val)) :=
  atNow (t:=p w sc)
    (x:=fun i : ι => fun r : Fin (U (d i) (f i)) =>
      (swap (f i) (queries (d i)) r.val,wave (f i) (queries (d i)) r.val)) data j hj

theorem massM (hu : b.FreeWord (fun i => U (d i) (f i)))
    (data : Now b railTy (fun i => railFinal (d i) (f i))) :
    b.Moves (fun i => U (d i) (f i)) sc (fun i => mass (f i) (queries (d i))) := by
  have e := FreeReads.scan b (fun i => U (d i) (f i))
  have row := railRow (d:=fun j : During (fun i => U (d i) (f i)) => d j.i)
    (f:=fun j => f j.i) (data.transfer e) ix (scanIndex hu)
  exact accum (cl:=.scalar) hu
    (fun i j => wave (f i) (queries (d i)) j.val) (Can.snd row)

theorem Stocked.normalM (q : Stocked b d f) (hu : b.FreeWord (fun i => U (d i) (f i))) :
    b.Moves (fun i => U (d i) (f i)*Wd (d i)) normalTy (fun i => normal (d i) (f i)) := by
  let v i := railFinal (d i) (f i)
  let m := b.extend railTy v
  have e := FreeReads.extend (t:=railTy) b v
  have data : Now m railTy v := Can.second
  have extra := massM (d:=d) (f:=f) (hu.transfer e) data
  have bound (i : ι) : U (d i) (f i) ≤ U (d i) (f i)*Wd (d i) :=
    Nat.le_mul_of_pos_right _ (by unfold Wd;positivity)
  exact Can.bind (q.railM hu) (Can.pair data.anyCost (Can.mono extra bound))

structure Normal (b : Bench mode ι) (d f : ι → ℕ) : Prop where
  size : b.FreeWord (fun i => U (d i) (f i))
  info : Now b normalTy (fun i => normal (d i) (f i))

theorem Normal.up (h : Normal b d f) (e : z.FreeReads b φ) :
    Normal z (fun j => d (φ j)) (fun j => f (φ j)) :=
  ⟨h.size.transfer e,h.info.transfer e⟩

theorem Normal.localRow (h : Normal b d f) (ht : b.FreeWord t) :
    Now b (p w sc) (fun i =>
      (swap (f i) (queries (d i)) (t i%U (d i) (f i)),
       wave (f i) (queries (d i)) (t i%U (d i) (f i)))) :=
  railRow (d:=d) (f:=f) (Can.fst h.info)
    (fun i => ⟨_,Nat.mod_lt (t i) (Nat.two_pow_pos _)⟩) (ht.residue h.size)

theorem Normal.address (h : Normal b d f) (ht : b.FreeWord t) :
    b.FreeWord (fun i => source (d i) (f i) (t i)) := by
  have offset : b.FreeWord (fun i => swap (f i) (queries (d i)) (t i%U (d i) (f i))) :=
    ⟨(Can.fst (h.localRow ht)).toPoly _,h.size.small.mono fun i => (swap_lt ..).le⟩
  exact offset.add (h.size.mul (ht.div h.size))

variable {v : ι → Pro8.JointSelector.Line}

theorem Normal.preM (h : Normal b d f) (size : Small b.size (fun i => 2^k i))
    (data : Now b (vec cl) (fun i => Tape.tab (2^k i) (v i))) :
    b.Moves (fun i => 2^k i) (vec cl)
      (fun i => Tape.tab (2^k i) (pre (d i) (f i) (v i))) := by
  have len : b.FreeWord (fun i => 2^k i) := ⟨(Can.len data size).toPoly _,size⟩
  have e := FreeReads.scan b (fun i => 2^k i)
  have pos := scanIndex len
  have x := Can.pick (t:=c cl) (n:=fun j => 2^k j.i) (fun j => v j.i)
    (data.transfer e) pos.toMoves (fun j => j.hj)
  have phase := Can.snd ((h.up e).localRow pos)
  exact arrayNow (t:=c cl) len (fun i => pre (d i) (f i) (v i)) (Can.mul phase x)

theorem Normal.postM {D : ℕ} (h : Normal b d f) (size : Small b.size (fun i => 2^k i))
    (fit : ∀ i, Fit D (d i) (f i) (k i))
    (data : Now b (vec cl) (fun i => Tape.tab (2^k i) (v i))) :
    b.Moves (fun i => 2^k i) (vec cl)
      (fun i => Tape.tab (2^k i) (post (d i) (f i) (v i))) := by
  have len : b.FreeWord (fun i => 2^k i) := ⟨(Can.len data size).toPoly _,size⟩
  have e := FreeReads.scan b (fun i => 2^k i)
  have pos := scanIndex len
  have tags := h.up e
  have x := Can.pick (t:=c cl) (n:=fun j => 2^k j.i) (fun j => v j.i)
    (data.transfer e) (tags.address pos).toMoves (fun j => source_lt (fit j.i) j.hj)
  have phase := Can.snd (tags.localRow pos)
  have scale := Can.snd tags.info
  exact arrayNow (t:=c cl) len (fun i => post (d i) (f i) (v i))
    (Can.mul (Can.mul scale phase) x)

end
end Pro9.B10.Sparse

end

section


namespace Pro9.B10.Sparse
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 950000
universe u

variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → T hdr} {d f k cost fee : ι → ℕ} {D : ℕ}

theorem normalized (size : Small bank.B (fun i => 2^k i))
    (fit : ∀ i, Fit D (d i) (f i) (k i))
    (data : Normal (antimix mode bank head) d f)
    (op : Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => joint (d i) (f i) (k i)) cost fee) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
      (fun i => child (d i) (f i))
      (fun i => 2^k i+cost i+2^k i) fee := by
  let I := ι × Pro8.JointSelector.Line
  let φ (j : I) := j.1
  let B := bank.comap φ
  let h (j : I) := head j.1
  let b := antimix (s:=hdr) mode B h
  let n (j : I) := 2^k j.1
  let y (j : I) := pre (d j.1) (f j.1) j.2
  let z (j : I) := joint (d j.1) (f j.1) (k j.1) (y j)
  let a (j : I) := Tape.tab (n j) j.2
  let c (j : I) := Tape.tab (n j) (y j)
  let v (j : I) := Tape.tab (n j) (z j)
  let last (j : I) := Tape.tab (n j) (post (d j.1) (f j.1) (z j))
  have up := data.up (FreeReads.along (antimix mode bank head) φ)
  have first : Pass mode B (hdr:=hdr) h (vec cl) (vec cl) a c n (fun _ => 0) :=
    Able.of_can ((up.up (FreeReads.extend (t:=vec cl) b a)).preM
      (v:=Prod.snd) (k:=fun j : I => k j.1) (cl:=cl) (size.reindex φ) Can.second)
  have mid : Pass mode B (hdr:=hdr) h (vec cl) (vec cl) c v
      (fun j => cost j.1) (fun j => fee j.1) := op.atInput y
  have done : Pass mode B (hdr:=hdr) h (vec cl) (vec cl) v last n (fun _ => 0) :=
    Able.of_can ((up.up (FreeReads.extend (t:=vec cl) b v)).postM
      (v:=z) (k:=fun j : I => k j.1) (cl:=cl) (size.reindex φ) (fun j => fit j.1) Can.second)
  have composed := (first.next mid).next done
  have result (j : I) : last j = Tape.tab (n j) (child (d j.1) (f j.1) j.2) := by
    unfold last Tape.tab
    congr 1
    funext t
    exact plain (fit j.1) j.2 t.val t.isLt
  exact Able.mono (Able.cong composed (fun _ => rfl) result)
    (fun _ => le_rfl) (fun _ => by simp)

abbrev fullTy := p headerTy normalTy
def full (d f k : ℕ) : T fullTy := (header d f k,normal d f)

theorem privateWalsh (mode : Bool) :
    ∃ D : ℕ, 1≤D ∧ ∀ {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
      {hdr : Ty} {head : ι → T hdr} {d f k tw rw tf rf : ι → ℕ},
      (antimix mode bank head).FreeWord d → (antimix mode bank head).FreeWord f →
      (antimix mode bank head).FreeWord k → Small bank.B (fun i => 2^k i) →
      (∀ i,Fit D (d i) (f i) (k i)) →
      Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
        (fun i => pencil (d i) (f i) (k i)) tw tf →
      Executes mode cl bank (fun i => U (d i) (f i)) (hdr:=hdr) head
        (fun i => child (d i) (f i)) rw rf →
      Executes mode cl bank (fun i => 2^k i) (hdr:=hdr) head
        (fun i => child (d i) (f i))
        (fun i => invoice (d i) (f i) (k i) (tw i) (rw i))
        (fun i => tariff (d i) (f i) (k i) (tf i) (rf i)) := by
  obtain ⟨D,one,build⟩ := setupWith.{u} mode normalTy normal (fun q hu => q.normalM hu)
  refine ⟨D,one,?_⟩
  intro ι cl r bank hdr head d f k tw rw tf rf hd hf hk hs fit ht hr
  let x i := full (d i) (f i) (k i)
  let h i := (head i,x i)
  let b := antimix (s:=p hdr fullTy) mode bank h
  have data : Now b headerTy (fun i => header (d i) (f i) (k i)) := Can.second.fst
  have ready := (readHeader (d:=d) (f:=f) (k:=k) data hs fit).2
  have q : Normal b d f := ⟨ready.privateSize,Can.second.snd⟩
  have ht' := keepHeader (aux:=fullTy) x ht
  have hr' := keepHeader (aux:=fullTy) x hr
  have run := runPrepared (hdr:=p hdr fullTy) (head:=h) hs fit data ht' hr'
  have core := normalized (hdr:=p hdr fullTy) (head:=h) hs fit q run
  have all := makeHeader (aux:=fullTy) (head:=head) (extra:=x) (build _ d f k hd hf hk hs fit) core
  refine Able.weaken all ⟨3,?_⟩ (fun _ => le_rfl)
  intro t
  simp only [invoice]
  omega

end
end Pro9.B10.Sparse

end
