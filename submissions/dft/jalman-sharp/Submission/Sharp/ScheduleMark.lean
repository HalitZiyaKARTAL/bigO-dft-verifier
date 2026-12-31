import Submission.Sharp.ClockProduct
import Submission.Sharp.RatePad
import Submission.Sharp.RamFormat
import Submission.Sharp.ClockCut

set_option autoImplicit false

/-! # Interfaces for the short product schedule and the polynomial sweep -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]

namespace Schedule
open Clock
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- A stage consists of an active involution and a monomial control operation.
On inactive labels the involution acts as the identity. -/
structure Step (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] where
  active : Finset I
  R : Matrix (active × X) (active × X) ℚ
  mono : Matrix I I ℚ

def Step.inside (s : Step I X) : Matrix (I × X) (I × X) ℚ :=
  Matrix.of fun a b =>
    if u : a.1 ∈ s.active then
      if v : b.1 ∈ s.active then s.R (⟨a.1,u⟩,a.2) (⟨b.1,v⟩,b.2) else 0
    else if a = b then 1 else 0

def Step.eval (s : Step I X) : Matrix (I × X) (I × X) ℚ := (s.mono ⊗ₖ 1) * s.inside

def Step.Valid {k : ℕ} (s : Step I X) (V : Fin k → Matrix X X ℚ) (p : ℕ) : Prop :=
  Sparse s.mono 1 ∧ s.R * s.R = 1 ∧
    ∃ (n : ℕ) (P : Fin n → Matrix s.active s.active ℚ) (w : Fin n → List (Fin k)),
      n ≤ 2^p ∧ (∀ i, Sparse (P i) 1) ∧ (∀ i, (w i).length ≤ p) ∧
      s.R = ∑ i, P i ⊗ₖ word V (w i)

def poly (A : Matrix X X ℚ) (d : ℕ) (c : ℕ → ℚ) : Matrix X X ℚ :=
  ∑ j ∈ range (d+1), c j • A^j
end Schedule
end
end Sharp

/-! # A constant bound on the coefficients of the short schedule -/
namespace Sharp.Schedule
open Finset
open Clock (word)
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Matrix X X ℚ}

variable {I : Type} [Fintype I] [DecidableEq I]

def Step.ValidBounded {k : ℕ} (s : Step I X) (V : Fin k → Matrix X X ℚ) (p : ℕ) : Prop :=
  Sparse s.mono 1 ∧ (∀ i j, Ram.bounded 2 (s.mono i j)) ∧ s.R * s.R = 1 ∧
    ∃ (n : ℕ) (P : Fin n → Matrix s.active s.active ℚ) (w : Fin n → List (Fin k)),
      n ≤ 2^p ∧ (∀ i, Sparse (P i) 1) ∧ (∀ i j l, Ram.bounded 2 (P i j l)) ∧
      (∀ i, (w i).length ≤ p) ∧
      s.R = ∑ i, P i ⊗ₖ word V (w i)

def ShortBounded : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin (r*r) → Matrix X X ℚ),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : List (Step I X)),
      0 < Fintype.card I ∧ Fintype.card I ≤ 2^(C*r*r) ∧
      s.length ≤ 2^(C*(r.log2+1)^2) ∧
      (s.map fun z => Real.sqrt (z.active.card : ℝ)).sum ≤ C * Real.sqrt (Fintype.card I) ∧
      (∀ z ∈ s, z.ValidBounded V (C*r)) ∧
      (s.map Step.eval).prod = (1 : Matrix I I ℚ) ⊗ₖ word V (List.finRange (r*r))

theorem Step.ValidBounded.valid {s : Step I X} {p : ℕ} (h : s.ValidBounded V p) :
    s.Valid V p := by
  obtain ⟨u,_,v,n,P,w,a,b,_,c,e⟩ := h
  exact ⟨u,v,n,P,w,a,b,c,e⟩
end
end Sharp.Schedule

/-! # Signed partial permutations stay signed under composition -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {k : ℕ}

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {A : Matrix I J ℚ} {B : Matrix J K ℚ}

def Sign (x : ℚ) := x = 0 ∨ x = 1 ∨ x = -1

theorem Sign.mul {x y : ℚ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp [Sign]

theorem Sign.neg {x : ℚ} (a : Sign x) : Sign (-x) := by
  rcases a with rfl|rfl|rfl <;> simp [Sign]

theorem Sign.bounded {x : ℚ} (a : Sign x) : Ram.bounded 2 x := by
  rcases a with rfl|rfl|rfl <;> unfold Ram.bounded <;> decide

structure Signed (A : Matrix I J ℚ) : Prop where
  thin : Sparse A 1
  val : ∀ i j, Sign (A i j)

namespace Signed

theorem bounded (a : Signed A) : ∀ i j, Ram.bounded 2 (A i j) :=
  fun i j => (a.val i j).bounded

theorem one [DecidableEq I] : Signed (1 : Mat I) := by
  refine ⟨Sparse.one,fun i j => ?_⟩
  by_cases e : i=j <;> simp [Sign,Matrix.one_apply,e]

theorem neg (a : Signed A) : Signed (-A) := by
  refine ⟨?_,fun i j => (a.val i j).neg⟩
  simpa [Sparse] using a.thin

theorem transpose (a : Signed A) : Signed A.transpose :=
  ⟨a.thin.transpose,fun i j => a.val j i⟩

theorem mul (a : Signed A) (b : Signed B) : Signed (A*B) := by
  refine ⟨by simpa using a.thin.mul b.thin,fun i k => ?_⟩
  rw [Matrix.mul_apply]
  by_cases z : ∀ j, A i j = 0
  · simp [z,Sign]
  obtain ⟨j,u⟩ := not_forall.mp z
  rw [sum_eq_single j]
  · exact (a.val i j).mul (b.val j k)
  · intro l _ ne
    have e : A i l = 0 := by
      by_contra nz
      exact ne (a.thin.rows.single _ _ _ nz u)
    rw [e,zero_mul]
  simp
end Signed
end
end Sharp.Schedule

/-! # Weighted records of a family of paths
Each record is a partial permutation of the controls and a word on the
input involutions. Its integer cost also budgets the number of records. -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}

structure Arc (L : Type) [Fintype L] (k : ℕ) where
  op : Mat L
  trace : List (Fin k)
  cost : ℕ
  thin : Signed op
  le : trace.length ≤ cost

abbrev Paths (L : Type) [Fintype L] (k : ℕ) := List (Arc L k)

def Arc.eval (V : Fin k → Mat X) (a : Arc L k) := a.op ⊗ₖ word V a.trace

def Arc.join (a b : Arc L k) : Arc L k :=
  ⟨a.op * b.op, a.trace ++ b.trace, a.cost + b.cost,
    a.thin.mul b.thin, by rw [List.length_append]; exact Nat.add_le_add a.le b.le⟩

namespace Paths

def eval (V : Fin k → Mat X) (a : Paths L k) : Mat (L × X) := (a.map (Arc.eval V)).sum

def mass (a : Paths L k) : ℝ := (a.map fun t => ((1:ℝ)/2)^t.cost).sum

def join (a b : Paths L k) : Paths L k := a.flatMap fun t => b.map (Arc.join t)
omit [DecidableEq L] in
theorem eval_arc (V : Fin k → Mat X) (a b : Arc L k) :
    (a.join b).eval V = a.eval V * b.eval V := by
  simp only [Arc.eval,Arc.join,word,List.map_append,List.prod_append,
    Matrix.mul_kronecker_mul]
omit [DecidableEq L] in
@[simp] theorem eval_nil (V : Fin k → Mat X) : eval V ([] : Paths L k) = 0 := rfl
omit [DecidableEq L] in
@[simp] theorem eval_cons (V : Fin k → Mat X) (t : Arc L k) (a : Paths L k) :
    eval V (t::a) = t.eval V + eval V a := by
  simp [eval]
omit [DecidableEq L] in
@[simp] theorem eval_append (V : Fin k → Mat X) (a b : Paths L k) :
    eval V (a++b) = eval V a + eval V b := by simp [eval]
omit [DecidableEq L] in
theorem eval_join (V : Fin k → Mat X) (a b : Paths L k) :
    eval V (join a b) = eval V a * eval V b := by
  have aux (t : Arc L k) (w : Paths L k) :
      eval V (w.map (Arc.join t)) = t.eval V * eval V w := by
    induction w with
    | nil => simp
    | cons u w ih => simp only [List.map_cons,eval_cons,eval_arc,ih,Matrix.mul_add]
  induction a with
  | nil => simp [join]
  | cons t a ih =>
    rw [show join (t::a) b = b.map (Arc.join t) ++ join a b by simp [join],
      eval_append,aux,ih,eval_cons,Matrix.add_mul]
omit [DecidableEq L] in
@[simp] theorem mass_nil : mass ([] : Paths L k) = 0 := rfl
omit [DecidableEq L] in
@[simp] theorem mass_cons (t : Arc L k) (a : Paths L k) :
    mass (t::a) = ((1:ℝ)/2)^t.cost + mass a := by simp [mass]
omit [DecidableEq L] in
@[simp] theorem mass_append (a b : Paths L k) :
    mass (a++b) = mass a + mass b := by simp [mass]
omit [DecidableEq L] in
theorem mass_nonneg (a : Paths L k) : 0 ≤ mass a := by
  induction a with
  | nil => simp
  | cons t a ih => rw [mass_cons]; positivity
omit [DecidableEq L] in
theorem mass_join (a b : Paths L k) : mass (join a b) = mass a * mass b := by
  have aux (t : Arc L k) (w : Paths L k) :
      mass (w.map (Arc.join t)) = ((1:ℝ)/2)^t.cost * mass w := by
    induction w with
    | nil => simp
    | cons u w ih =>
      simp only [List.map_cons,mass_cons,Arc.join,ih,mul_add,pow_add]
  induction a with
  | nil => simp [join]
  | cons t a ih =>
    rw [show join (t::a) b = b.map (Arc.join t) ++ join a b by simp [join],
      mass_append,aux,ih,mass_cons,add_mul]

def Each (a : Paths L k) (r : L → L → ℕ → Prop) :=
  ∀ t ∈ a, ∀ y x, t.op y x ≠ 0 → r y x t.cost

def Bound (a : Paths L k) (d : ℝ) := Each a (fun _ _ p => (p:ℝ) ≤ d)
variable {a b : Paths L k} {r s t : L → L → ℕ → Prop} {p q : ℝ}

omit [DecidableEq L] in
theorem Each.nil : Each ([] : Paths L k) r := by simp [Each]
omit [DecidableEq L] in
theorem Each.imp (ha : Each a r) (h : ∀ y x i, r y x i → s y x i) : Each a s :=
  fun u hu y x hz => h _ _ _ (ha u hu y x hz)
omit [DecidableEq L] in
theorem Each.join (ha : Each a r) (hb : Each b s)
    (h : ∀ y z x i j, r y z i → s z x j → t y x (i+j)) : Each (join a b) t := by
  intro u hu y x ne
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  change (v.op * w.op) y x ≠ 0 at ne
  rw [Matrix.mul_apply] at ne
  obtain ⟨z,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ‹∀ y z x i j, r y z i → s z x j → t y x (i+j)› _ _ _ _ _
    (ha v hv y z (left_ne_zero_of_mul nz)) (hb w hw z x (right_ne_zero_of_mul nz))
omit [DecidableEq L] in
theorem Bound.nil : Bound ([] : Paths L k) p := Each.nil
omit [DecidableEq L] in
theorem Bound.mono (ha : Bound a p) (le : p ≤ q) : Bound a q :=
  Each.imp ha (fun _ _ _ e => le_trans e le)
omit [DecidableEq L] in
theorem Bound.join (ha : Bound a p) (hb : Bound b q) : Bound (join a b) (p+q) :=
  Each.join ha hb (fun _ _ _ i j hi hj => by simp only [Nat.cast_add]; exact add_le_add hi hj)
end Paths
end
end Sharp.Schedule

/-! # Compositional elimination of the unmarked positions
A port is one set of retained labels in the original transfer. A network
stores only the terms between two successive retained positions. -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}

def mask (S : Finset L) : Mat L := Matrix.diagonal fun i => if i ∈ S then 1 else 0

def cut (X : Type) [DecidableEq X] (S : Finset L) : Mat (L × X) :=
  mask S ⊗ₖ (1 : Mat X)

structure Port (L : Type) [Fintype L] where
  live : Finset L
  rent : ℝ
  nonneg : 0 ≤ rent
  le : rent ≤ 1
  rare : (live.card:ℝ) ≤ Fintype.card L * rent^4

structure Net (L : Type) [Fintype L] (k : ℕ) where
  n : ℕ
  port : Fin n → Port L
  direct : Paths L k
  pre : Fin n → Paths L k
  post : Fin n → Paths L k
  edge : Fin n → Fin n → Paths L k
  order : ∀ i j, i ≤ j → edge i j = []
  mass : Paths.mass direct ≤ 1
  preMass : ∀ i, Paths.mass (pre i) ≤ 1
  postMass : ∀ i, Paths.mass (post i) ≤ 1
  edgeMass : ∀ i j, Paths.mass (edge i j) ≤ 1

namespace Net
open Paths

def load (P : Net L k) := ∑ i, (P.port i).rent

def val (P : Net L k) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X)) :=
  eval V P.direct + ∑ j, eval V (P.post j) * W j

def ReadyAt (P : Net L k) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X)) :=
  ∀ i, W i = cut X (P.port i).live *
    (eval V (P.pre i) + ∑ j, eval V (P.edge i j) * W j)

def Solves (P : Net L k) (V : Fin k → Mat X) (A : Mat (L × X)) :=
  ∃ W, P.ReadyAt V W ∧ P.val V W = A

structure Radius (P : Net L k) (d : ℝ) : Prop where
  direct : Bound P.direct d
  pre : ∀ i, Bound (P.pre i) d
  post : ∀ i, Bound (P.post i) d
  edge : ∀ i j, Bound (P.edge i j) (d+d)
variable {P Q : Net L k} {d e a b : ℝ}

omit [DecidableEq L] in
theorem Radius.mono (r : P.Radius d) (le : d ≤ e) : P.Radius e :=
  ⟨r.direct.mono le,fun i => (r.pre i).mono le,fun i => (r.post i).mono le,
    fun i j => (r.edge i j).mono (add_le_add le le)⟩

def merge {α : Type} {n m : ℕ} (f : Fin n → α) (g : Fin m → α) : Fin (n+m) → α :=
  Fin.addCases (motive:=fun _ => α) f g

@[simp] theorem merge_l {α : Type} {n m : ℕ} (f : Fin n → α) (g : Fin m → α) (i : Fin n) :
    merge f g (i.castAdd m) = f i := Fin.addCases_left ..

@[simp] theorem merge_r {α : Type} {n m : ℕ} (f : Fin n → α) (g : Fin m → α) (i : Fin m) :
    merge f g (i.natAdd n) = g i := Fin.addCases_right ..

private theorem mass_mul (ha : a ≤ 1) (hb : 0 ≤ b) (hc : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hc

def seq (P Q : Net L k) : Net L k where
  n := P.n+Q.n
  port := merge P.port Q.port
  direct := join Q.direct P.direct
  pre := merge P.pre (fun i => join (Q.pre i) P.direct)
  post := merge (fun i => join Q.direct (P.post i)) Q.post
  edge := merge (fun i => merge (P.edge i) (fun _ => []))
    (fun i => merge (fun j => join (Q.pre i) (P.post j)) (Q.edge i))
  order := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [merge_l,merge_r,Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] <;>
      intro le
    · exact P.order _ _ le
    · trivial
    · omega
    · exact Q.order _ _ (Nat.le_of_add_le_add_left le)
  mass := by
    rw [mass_join]
    exact mass_mul Q.mass (mass_nonneg _) P.mass
  preMass := by
    intro i
    induction i using Fin.addCases <;> simp only [merge_l,merge_r]
    · exact P.preMass _
    · rw [mass_join]
      exact mass_mul (Q.preMass _) (mass_nonneg _) P.mass
  postMass := by
    intro i
    induction i using Fin.addCases <;> simp only [merge_l,merge_r]
    · rw [mass_join]
      exact mass_mul Q.mass (mass_nonneg _) (P.postMass _)
    · exact Q.postMass _
  edgeMass := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [merge_l,merge_r]
    · exact P.edgeMass _ _
    · simp
    · rw [mass_join]
      exact mass_mul (Q.preMass _) (mass_nonneg _) (P.postMass _)
    · exact Q.edgeMass _ _
omit [DecidableEq L] in
@[simp] theorem seq_load (P Q : Net L k) : (P.seq Q).load = P.load + Q.load := by
  change (∑ i : Fin (P.n+Q.n), (merge P.port Q.port i).rent) = _
  rw [Fin.sum_univ_add]
  simp only [load,merge_l,merge_r]
omit [DecidableEq L] in
theorem Radius.seq (p : P.Radius d) (q : Q.Radius e)
    (ha : Bound P.direct a) (hb : Bound Q.direct b)
    {r : ℝ} (pr : d ≤ r) (qr : e ≤ r)
    (left : d+b ≤ r) (right : e+a ≤ r) (ab : b+a ≤ r) : (P.seq Q).Radius r := by
  refine ⟨(hb.join ha).mono ab,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases <;> simp only [Net.seq,merge_l,merge_r]
    · exact (p.pre _).mono pr
    · exact ((q.pre _).join ha).mono right
  · intro i
    induction i using Fin.addCases <;> simp only [Net.seq,merge_l,merge_r]
    · exact (hb.join (p.post _)).mono ((add_comm ..).le.trans left)
    · exact (q.post _).mono qr
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Net.seq,merge_l,merge_r]
  · exact ((p.mono pr).edge _ _)
  · exact Bound.nil
  · exact ((q.pre _).join (p.post _)).mono (add_le_add qr pr)
  · exact ((q.mono qr).edge _ _)
end Net
end
end Sharp.Schedule

/-! # Composition and optional branches of the port equations -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}

namespace Net
open Paths
variable {P Q : Net L k} {A B : Mat (L × X)} {d e a b : ℝ}

theorem Solves.seq (p : P.Solves V A) (q : Q.Solves V B) :
    (P.seq Q).Solves V (B*A) := by
  obtain ⟨W,hw,hA⟩ := p
  obtain ⟨Z,hz,hB⟩ := q
  refine ⟨merge W (fun j => Z j * A),?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      dsimp +instances only [Net.seq]
      rw [Fin.sum_univ_add (a:=P.n) (b:=Q.n)]
      simpa only [merge_l,merge_r,eval_nil,Matrix.zero_mul,sum_const_zero,add_zero]
        using hw i
    | right i =>
      dsimp +instances only [Net.seq]
      rw [Fin.sum_univ_add (a:=P.n) (b:=Q.n)]
      simp only [merge_l,merge_r,eval_join]
      have mid : eval V (Q.pre i) * eval V P.direct +
          ∑ j, eval V (Q.pre i) * eval V (P.post j) * W j =
          eval V (Q.pre i) * A := by
        rw [← hA,val,Matrix.mul_add,Matrix.mul_sum]
        simp only [Matrix.mul_assoc]
      rw [← add_assoc,mid,hz i,Matrix.mul_assoc,Matrix.add_mul,Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
  · rw [← hB]
    unfold val
    conv_lhs => rhs; dsimp +instances only [Net.seq]; rw [Fin.sum_univ_add (a:=P.n) (b:=Q.n)]
    simp only [Net.seq,merge_l,merge_r,eval_join]
    have mid : eval V Q.direct * eval V P.direct +
        ∑ j, eval V Q.direct * eval V (P.post j) * W j = eval V Q.direct * A := by
      rw [← hA,val,Matrix.mul_add,Matrix.mul_sum]
      simp only [Matrix.mul_assoc]
    rw [← add_assoc,mid,Matrix.add_mul,Matrix.sum_mul]
    simp only [Matrix.mul_assoc]

def atom (t : Arc L k) : Net L k where
  n := 0
  port := Fin.elim0
  direct := [t]
  pre := Fin.elim0
  post := Fin.elim0
  edge := Fin.elim0
  order := fun i => Fin.elim0 i
  mass := by
    simp only [mass_cons,mass_nil,add_zero]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  preMass := fun i => Fin.elim0 i
  postMass := fun i => Fin.elim0 i
  edgeMass := fun i => Fin.elim0 i

theorem atom_solves (V : Fin k → Mat X) (t : Arc L k) : (atom t).Solves V (t.eval V) := by
  refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
  simp +instances [val,atom]
omit [DecidableEq L] in
theorem atom_radius (t : Arc L k) (le : (t.cost:ℝ) ≤ d) : (atom t).Radius d := by
  refine ⟨?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  intro u hu _ _ _
  have e : u=t := by simpa [atom] using hu
  exact e.symm ▸ le
omit [DecidableEq L] in
@[simp] theorem atom_load (t : Arc L k) : (atom t).load = 0 := by simp +instances [atom,load]

def plus (t : Arc L k) (P : Net L k) (cost : 1 ≤ t.cost) (lean : Paths.mass P.direct ≤ 1/2) :
    Net L k where
  n := P.n
  port := P.port
  direct := t::P.direct
  pre := P.pre
  post := P.post
  edge := P.edge
  order := P.order
  mass := by
    have u := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 1) cost
    rw [pow_one] at u
    rw [mass_cons]
    linarith
  preMass := P.preMass
  postMass := P.postMass
  edgeMass := P.edgeMass

theorem Solves.plus (p : P.Solves V A) (t : Arc L k) (cost : 1 ≤ t.cost)
    (lean : Paths.mass P.direct ≤ 1/2) : (Net.plus t P cost lean).Solves V (t.eval V + A) := by
  obtain ⟨W,h,e⟩ := p
  refine ⟨W,h,?_⟩
  rw [← e]
  change eval V (t::P.direct) + _ = _ + (eval V P.direct + _)
  rw [eval_cons,add_assoc]
  rfl
omit [DecidableEq L] in
theorem Radius.plus (p : P.Radius d) (t : Arc L k) (cost : 1 ≤ t.cost)
    (lean : Paths.mass P.direct ≤ 1/2) (le : (t.cost:ℝ) ≤ d) : (Net.plus t P cost lean).Radius d := by
  refine ⟨?_,p.pre,p.post,p.edge⟩
  intro u hu y x nz
  rcases List.mem_cons.mp hu with rfl|mem
  · exact le
  exact p.direct _ mem y x nz
end Net
end
end Sharp.Schedule

/-! # Two tests at the ends of a network
Retained labels become a port. All other labels pass through for free. -/
namespace Sharp.Schedule
open Finset Clock
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}

omit [Fintype L] in
theorem mask_entry (S : Finset L) (x y : L) :
    mask S x y = if x = y ∧ x ∈ S then 1 else 0 := by
  simp [mask,Matrix.diagonal_apply,ite_and]

theorem diag_sparse (d : L → ℚ) : Sparse (Matrix.diagonal d) 1 := by
  constructor <;> intro i <;> apply card_le_one.mpr <;> intro j hj k hk <;>
    simp [Matrix.diagonal_apply] at hj hk <;> grind

def emptyArc (L : Type) [Fintype L] [DecidableEq L] (k : ℕ) : Arc L k :=
  ⟨1,[],0,Signed.one,le_rfl⟩

def passArc (s : Port L) (k : ℕ) : Arc L k :=
  ⟨mask s.liveᶜ,[],0,⟨diag_sparse _,by
    intro i j
    rw [mask_entry]
    split <;> simp [Sign]⟩,le_rfl⟩

namespace Net
open Paths
variable {P : Net L k} {A : Mat (L × X)} {d e : ℝ}

def mark (s : Port L) (k : ℕ) : Net L k where
  n := 1
  port := fun _ => s
  direct := [passArc s k]
  pre := fun _ => [emptyArc L k]
  post := fun _ => [emptyArc L k]
  edge := fun _ _ => []
  order := fun _ _ _ => rfl
  mass := by simp [passArc]
  preMass := by simp [emptyArc]
  postMass := by simp [emptyArc]
  edgeMass := by simp

def bracket (P : Net L k) (s : Port L) := ((mark s k).seq P).seq (mark s k)

theorem mark_solves (V : Fin k → Mat X) (s : Port L) : (mark s k).Solves V (1 : Mat (L × X)) := by
  refine ⟨fun _ => cut X s.live,?_,?_⟩
  · intro i
    simp +instances [mark,emptyArc,Arc.eval,word]
  have e : mask s.liveᶜ + mask s.live = 1 := by
    ext p q
    by_cases h : p=q
    · subst q
      by_cases t : p ∈ s.live <;> simp [mask_entry,t]
    · simp [mask_entry,h]
  simp +instances [val,mark,emptyArc,passArc,Arc.eval,word,cut]
  rw [← Matrix.add_kronecker,e,Matrix.one_kronecker_one]

theorem Solves.bracket (p : P.Solves V A) (s : Port L) : (P.bracket s).Solves V A := by
  simpa [Net.bracket] using ((mark_solves V s).seq p).seq (mark_solves V s)

@[simp] theorem mark_load (s : Port L) (k : ℕ) : (mark s k).load = s.rent := by
  simp +instances [mark,load]

@[simp] theorem bracket_load (P : Net L k) (s : Port L) :
    (P.bracket s).load = s.rent + P.load + s.rent := by simp [bracket]

theorem mark_radius (s : Port L) (k : ℕ) : (mark s k).Radius 0 := by
  constructor
  · simp [Paths.Bound,Paths.Each,mark,passArc]
  · intro i; simp [Paths.Bound,Paths.Each,mark,emptyArc]
  · intro i; simp [Paths.Bound,Paths.Each,mark,emptyArc]
  · exact fun _ _ => Bound.nil

theorem Radius.bracket (p : P.Radius d) (h : 0 ≤ d) (s : Port L) : (P.bracket s).Radius d := by
  have q := mark_radius s k
  have u := q.seq p q.direct p.direct h le_rfl (zero_add _).le (add_zero _).le (add_zero _).le
  exact u.seq q u.direct q.direct le_rfl h (add_zero _).le (zero_add _).le (zero_add _).le

theorem bracket_each {r : L → L → ℕ → Prop} {s : Port L}
    (h : ∀ t ∈ P.direct, ∀ y x, t.op y x ≠ 0 → y ∉ s.live → x ∉ s.live → r y x t.cost) :
    Each (P.bracket s).direct r := by
  intro t ht y x nz
  change t ∈ join [passArc s k] (join P.direct [passArc s k]) at ht
  obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
  have eu : u = passArc s k := List.mem_singleton.mp hu
  subst u
  obtain ⟨q,hq,hjj⟩ := List.mem_flatMap.mp hv'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hjj
  have ej : j = passArc s k := List.mem_singleton.mp hj
  subst j
  change (mask s.liveᶜ * (q.op * mask s.liveᶜ)) y x ≠ 0 at nz
  rw [mask,Matrix.diagonal_mul,Matrix.mul_diagonal] at nz
  have ey : y ∉ s.live := fun m => nz (by simp [m])
  have ex : x ∉ s.live := fun m => nz (by simp [m])
  have non : q.op y x ≠ 0 := fun m => nz (by simp [m])
  simpa [Arc.join,passArc] using h q hq y x non ey ex
end Net
end
end Sharp.Schedule
