import Submission.Sharp.PGlyph
import Submission.Sharp.PBulk
import Submission.Sharp.PPowered
import Submission.Sharp.UniformSetRoll
import Submission.Sharp.UniformFees

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # The parity support of a product of stamped involutions -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 350000
open Sharp.Abel

set_option synthInstance.maxSize 1100

namespace Team
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {i j : I}

variable {d : ℕ} {A : Abel.Sq X}

export Sharp.Uniform.Team (hits support support_le)
omit [Fintype I] in
theorem site_product (F : Fin d → Finset I) (A : Abel.Sq X) (i : I) :
    (List.ofFn fun j => if i ∈ F j then A else 1).prod = A^(hits F i) := by
  induction d with
  | zero => simp [hits]
  | succ d ih =>
    rw [List.ofFn_succ,List.prod_cons,hits,Fin.sum_univ_succ,ih (fun j => F j.succ),pow_add]
    by_cases e : i ∈ F 0 <;> simp [hits,e]

theorem mod_two (sq : A*A = 1) (d : ℕ) :
    A^d = if d%2 = 1 then A else 1 := by
  conv_lhs => rw [← Nat.mod_add_div d 2,pow_add,pow_mul,pow_two,sq,one_pow,mul_one]
  rcases Nat.mod_two_eq_zero_or_one d with h|h <;> simp [h]

theorem stamped_product (sq : A*A = 1) (F : Fin d → Finset I) :
    (List.ofFn fun j => Abel.RowBatch.stamped (F j) A).prod =
      Abel.RowBatch.stamped (support F) A := by
  unfold Abel.RowBatch.stamped
  rw [List.ofFn_eq_map,Abel.tensor_list (fun j i => if i ∈ F j then A else 1)]
  apply congrArg Abel.tensor
  funext i
  rw [← List.ofFn_eq_map,site_product,mod_two sq]
  simp [support]
end Team
end
end Sharp.Uniform.Zed

/-! # Evaluation of a rational control recipe on complex commuting involutions -/
namespace Sharp.Uniform.Recipe
open Finset
open scoped Kronecker
open Sharp.Abel (cx)
open Sharp.Uniform.Zed (Token)
open Sharp.Schedule.Sweep (Low)
open Sharp.Abel.Schedule.Sweep (direction twist twist_direction)
noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 2400
variable {m : ℕ} {I C J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype C] [DecidableEq C]

def zValue (r : Recipe m I C J) (w : Token) (k : Fin m) :=
  ∑ u, cx (r.P k u) ⊗ₖ Abel.RowBatch.stamped (r.A k u) w.A

def zProduct (r : Recipe m I C J) (w : Token) := Zed.Bands.full (r.zValue w)

structure ZExact (r : Recipe m I C J) (w : Token) : Prop where
  square : ∀ i, r.zValue w i * r.zValue w i = 1
  commute : ∀ i j, r.zValue w i * r.zValue w j = r.zValue w j * r.zValue w i

theorem letter_cast (l : Bool) (H : ℕ) (i : Fin m) :
    cx (Schedule.Sweep.letter l H i) = Abel.Schedule.Sweep.letter l H i := by
  have h (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℚ):ℂ) = if p then 1 else 0 := by split <;> simp
  ext a b
  cases l <;> simp only [Abel.cx_apply,Schedule.Sweep.letter,Abel.Schedule.Sweep.letter,
    Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply,
    Schedule.Sweep.atom, Abel.Schedule.Sweep.atom, Matrix.of_apply]
  all_goals exact h _

theorem zEvaluate {r : Recipe m I C J} {w : Token} (h : r.ZExact w)
    (H : ℕ) (l : Bool) :
    let e := (Equiv.prodAssoc (Low m H) C (Zed.Paper I w)).symm
    (∑ u : Fin m × J, cx (r.key H l u) ⊗ₖ Abel.RowBatch.stamped (r.A u.1 u.2) w.A).submatrix e e =
      twist (r.zValue w) (direction l m H) := by
  dsimp only
  rw [twist_direction h.square h.commute]
  ext ⟨p,t,x⟩ ⟨q,u,y⟩
  simp only [Matrix.submatrix_apply,Fintype.sum_prod_type,Matrix.sum_apply,key,
    Abel.cx_kron,letter_cast,Matrix.kronecker_apply,Equiv.prodAssoc_symm_apply,zValue,mul_sum,mul_assoc]
end
end Sharp.Uniform.Recipe

-- Sharp.PDigit
namespace Sharp.Uniform.Recipe
open Sharp.Abel (cx word)
open Sharp.Uniform.Zed (Token)
open Sharp.Uniform.Zed.Team
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 2400
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K g k d : ℕ} {w : Token} {r : Recipe m I C J}

@[simp] theorem cx_zero {X Y : Type} : cx (0 : Matrix X Y ℚ) = 0 := by
  ext; simp
omit [Fintype C] in
theorem zRead_sum (r : Recipe m I C J) (e : J ≃ Fin K) (u : ℕ) (w : Token) :
    (∑ x, cx (r.coeff e u x) ⊗ₖ Abel.RowBatch.stamped (r.bits e u x) w.A) =
      Zed.Team.get (r.zValue w) u := by
  by_cases a : u<m
  · rw [Fin.sum_univ_castSucc]
    simp only [coeff,bits,a,dite_true,Fin.val_castSucc,Fin.isLt,Fin.val_last,
      lt_self_iff_false,dite_false,cx_zero,Matrix.zero_kronecker,add_zero,Zed.Team.get]
    exact Equiv.sum_comp e.symm (fun j => cx (r.P ⟨u,a⟩ j) ⊗ₖ Abel.RowBatch.stamped (r.A ⟨u,a⟩ j) w.A)
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [coeff,bits,a,Zed.Team.get,Abel.RowBatch.stamped,Abel.tensor_one]
  intro x _ ne
  have nz : x.val ≠ 0 := fun h => ne (Fin.ext h)
  simp [coeff,a,nz]

theorem zRead_word (r : Recipe m I C J) (w : Token) (i : Fin g) (l : List (Fin k)) (le : l.length ≤ d) :
    (List.ofFn fun u : Fin d => Zed.Team.get (r.zValue w) (address m i l u.val)).prod =
      word (rows (r.zValue w) g k i) l := by
  rw [← Zed.Team.padded _ _ le]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext u
  unfold address
  split
  · rfl
  · simp [Zed.Team.get]
end
end Sharp.Uniform.Recipe

-- Sharp.PExpand
namespace Sharp.Uniform.Recipe
open Sharp.Abel (cx)
open Sharp.Uniform.Zed (Token)
open Sharp.Uniform.Zed.Team
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 2400
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype J]
    {m K d : ℕ} {w : Token} {r : Recipe m I C J}

theorem cx_prod (A : Fin d → Matrix C C ℚ) :
    (List.ofFn (fun i => cx (A i))).prod = cx (List.ofFn A).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Abel.cx_mul]
    exact congrArg (cx (A 0) * ·) (ih fun i => A i.succ)

theorem zExpansion (r : Recipe m I C J) (e : J ≃ Fin K) (a : Fin d → ℕ) (w : Token) :
    (∑ x : Digits d K, cx (r.mat e a x) ⊗ₖ Abel.RowBatch.stamped (r.area e a x) w.A) =
      (List.ofFn fun u => Zed.Team.get (r.zValue w) (a u)).prod := by
  let A (i : Fin d) (x : Fin (K+1)) :=
    cx (r.coeff e (a i) x) ⊗ₖ Abel.RowBatch.stamped (r.bits e (a i) x) w.A
  have h := sum_product A
  have e1 (x : Digits d K) :
      (List.ofFn fun u => A u (x u)).prod =
        cx (r.mat e a x) ⊗ₖ Abel.RowBatch.stamped (r.area e a x) w.A := by
    unfold A mat area
    rw [kron_prod,stamped_product w.square,cx_prod]
  simp_rw [e1] at h
  unfold A at h
  simp_rw [zRead_sum] at h
  exact h
end
end Sharp.Uniform.Recipe

-- Sharp.PRoll
namespace Sharp.Uniform.Recipe
open Sharp.Abel (cx word)
open Sharp.Uniform.Zed (Token)
open Sharp.Uniform.Zed.Team
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 2400
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Fintype J] {m K g k d L : ℕ} {w : Token}
    {r : Recipe m I C J} {s : Slot k L} {f : Finset (Fin g)}
variable {t : ℕ}
variable (e : J ≃ Fin K) (s : Slot k L) (d : ℕ) (f : Finset (Fin g)) (o : f ≃ Fin t)

abbrev zAssoc (C I : Type) (w : Token) := Equiv.prodAssoc (Fiber s f) C (Zed.Paper I w)

theorem zRoll_value (r : Recipe m I C J) (w : Token) (val : s.Valid d) (i : Fin t) :
    (r.roll e s d f o).zValue w i =
      (localOp s (rows (r.zValue w) g k) f (o.symm i)).submatrix
        (zAssoc s f C I w) (zAssoc s f C I w) := by
  rw [local_eq]
  have eq (u : Fin s.n) :
      word (rows (r.zValue w) g k (o.symm i).val) (s.w u) =
        ∑ x : Digits d K,
        cx (r.mat e (location s m d (o.symm i).val u) x) ⊗ₖ
          Abel.RowBatch.stamped (r.area e (location s m d (o.symm i).val u) x) w.A := by
    rw [zExpansion]
    exact (r.zRead_word w _ _ (val.length u)).symm
  simp_rw [eq]
  ext ⟨⟨p,u⟩,x⟩ ⟨⟨q,v⟩,y⟩
  simp only [zValue,Menu,roll,Abel.cx_kron,Matrix.submatrix_apply,Matrix.sum_apply,Fintype.sum_prod_type,zAssoc,
    Matrix.kronecker_apply,Equiv.prodAssoc_apply,mul_sum,mul_assoc]

theorem zWord_assoc {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : T → Abel.Sq X) (e : Y ≃ X) (w : List T) :
    word (fun i => (A i).submatrix e e) w = (word A w).submatrix e e := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    change (A i).submatrix e e * word _ w = (A i * word A w).submatrix e e
    rw [ih,Matrix.submatrix_mul_equiv]
variable (p : r.ZExact w)

include p in
theorem ZExact.padded_sq (u : ℕ) : Zed.Team.get (r.zValue w) u * Zed.Team.get (r.zValue w) u = 1 := by
  unfold Zed.Team.get
  split
  · exact p.square _
  rw [one_mul]
include p in
theorem ZExact.padded_comm (u v : ℕ) :
    Commute (Zed.Team.get (r.zValue w) u) (Zed.Team.get (r.zValue w) v) := by
  unfold Zed.Team.get
  split_ifs <;> first | exact p.commute .. | exact Commute.one_left _ | exact Commute.one_right _
include p in
theorem zRoll_product (val : s.Valid d) :
    (r.roll e s d f o).zProduct w =
      (pin (mask s) f (field s (rows (r.zValue w) g k))).submatrix
        (zAssoc s f C I w) (zAssoc s f C I w) := by
  rw [pin_field (V:=rows (r.zValue w) g k) s (fun i j u v => p.padded_comm _ _) f o,zProduct,Zed.Bands.full]
  rw [funext (zRoll_value e s d f o r w val)]
  exact zWord_assoc _ _ _
include p in
theorem zRoll_exact (val : s.Valid d)
    (sq : ∀ i, (s.cstep (rows (r.zValue w) g k i)).R * (s.cstep (rows (r.zValue w) g k i)).R = 1) :
    (r.roll e s d f o).ZExact w := by
  constructor
  · intro i
    rw [zRoll_value e s d f o r w val,Matrix.submatrix_mul_equiv,
      local_square s f (o.symm i) (sq _),Matrix.submatrix_one_equiv]
  intro i j
  have comm (a b u v) :
      Commute (rows (r.zValue w) g k a u) (rows (r.zValue w) g k b v) := p.padded_comm _ _
  rw [zRoll_value e s d f o r w val,zRoll_value e s d f o r w val,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    (local_comm s comm f (o.symm i) (o.symm j)).eq]
end
end Sharp.Uniform.Recipe

/-! # A uniformly addressed collection of concurrent short schedules -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 360000
open Sharp.Uniform.Zed.Team

set_option synthInstance.maxSize 2400
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {m g : ι → ℕ} {w : ι → Token} {I J C : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)] {j : Space b J}
    {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {t : Space b T}
    {u : ι → ℕ}

variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

structure Round (b : Bench mode ι) (A : ∀ i, Tile (R i*R i)) (g : ι → ℕ) (B : ℕ) : Prop where
  frame : Bands.Frame b g
  width : b.PolyWord R
  cap : Small b.size fun i => (A i).size ^ g i
  known : Tile.Known b A
  valid : ∀ i, (A i).Valid B
  ink : ∀ i j, ((A i).stage j).Inked

namespace Round
variable (l : Round b A g B)

include l in
theorem via (e : c.PolyReads b f) : Round c (fun i => A (f i)) (fun i => g (f i)) B :=
  ⟨l.frame.via e,draw e l.width,(l.cap.reindex _).trans e.size,
    ⟨draw e l.known.size,draw e l.known.len,fun v => l.known.stage (v.next e)⟩,
    fun _ => l.valid _,fun _ => l.ink _⟩

abbrev keys := Space.fin l.known.len
abbrev pads := l.frame.index.arr (Space.fin l.known.size) l.cap
include l in
theorem press {u : ∀ i, Fin (A i).len} (v : b.PolyWord fun i => (u i).val) :
    Press b (fun i => (A i).stage (u i)) g :=
  ⟨l.frame,l.known.size,l.width.mul l.width,l.cap,
    fun e => l.known.stage e _ (draw e v)⟩
include l in
theorem stage : Press l.keys.scan (fun i => (A i.1).stage i.2) (fun i => g i.1) :=
  (l.via l.keys.base).press (u:=Sigma.snd) l.keys.token

theorem pads_pos (i : ι) : 0 < l.pads.n i := Nat.pow_pos (l.valid i).pos
include l in
omit [(i : ι) → DecidableEq (J i)] [∀ (i : ι), Nonempty (C i)] in
theorem square (good : ∀ i, (r i).ZExact (w i)) (i : ι) (j : Fin (A i).len)
    (v : Fin (g i)) :
    let Q := ((A i).stage j).cstep (rows ((r i).zValue (w i)) (g i) (R i*R i) v)
    Q.R*Q.R = 1 :=
  ((l.valid i).complex _ (fun _ => (good i).padded_sq _)
    (fun _ _ => ((good i).padded_comm _ _).eq)).1 j
include l in
omit [(i : ι) → DecidableEq (J i)] [∀ (i : ι), Nonempty (C i)] in
theorem game (good : ∀ i, (r i).ZExact (w i)) (fit : ∀ i, m i ≤ g i*(R i*R i)) (i : ι) :
    (List.ofFn fun v => layer ((A i).stage v)
      (rows ((r i).zValue (w i)) (g i) (R i*R i))).prod =
    (1 : Abel.Sq (Pad (g i) (A i).size)) ⊗ₖ (r i).zProduct (w i) := by
  let V := rows ((r i).zValue (w i)) (g i) (R i*R i)
  have e := Team.play (V:=V) (fun _ _ _ _ => (good i).padded_comm _ _) (A i)
    (fun j => ((l.valid i).complex (V j) (fun _ => (good i).padded_sq _)
      (fun _ _ => ((good i).padded_comm _ _).eq)).2)
  unfold V at e
  rw [Team.join _ (fit i)] at e
  exact e
end Round
end
end Sharp.Uniform.Zed
