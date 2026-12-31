import Submission.Sharp.ScheduleCell

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Connections between two registers -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {m p : ℕ}

namespace Cell
variable {s t : Cell L I} {S : Finset I}

omit [Fintype L] in
theorem mask_in (h : s.face ⊆ S) : mask S * s.put = s.put := by
  ext i j
  rw [mask,Matrix.diagonal_mul]
  by_cases a : s.put i j = 0
  · simp [a]
  simp [h (s.here a)]
omit [Fintype L] in
theorem mask_off (h : Disjoint s.face S) : mask S * s.put = 0 := by
  ext i j
  rw [mask,Matrix.diagonal_mul]
  by_cases a : s.put i j = 0
  · simp [a]
  have v : i ∉ S := fun g => disjoint_left.mp h (s.here a) g
  simp [v]
omit [Fintype L] in
theorem cut_save (h : s.face ⊆ S) : cut X S * s.save X = s.save X := by
  change rect X (mask S) * rect X s.put = _
  rw [← rect_mul,mask_in h]
  rfl
omit [Fintype L] in
theorem read_cut (h : s.face ⊆ S) : s.read X * cut X S = s.read X := by
  have e : s.get * mask S = s.get := by
    simpa only [mask,get,Matrix.transpose_mul,Matrix.diagonal_transpose] using
      congrArg Matrix.transpose (mask_in h)
  change rect X s.get * rect X (mask S) = _
  rw [← rect_mul,e]
  rfl
omit [Fintype L] in
theorem save_off (h : Disjoint s.face S) : cut X S * s.save X = 0 := by
  change rect X (mask S) * rect X s.put = _
  rw [← rect_mul,mask_off h,rect_zero]
omit [Fintype L] in
theorem read_off (h : Disjoint s.face S) : s.read X * cut X S = 0 := by
  have e : s.get * mask S = 0 := by
    simpa only [mask,get,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.transpose_zero] using
      congrArg Matrix.transpose (mask_off h)
  change rect X s.get * rect X (mask S) = _
  rw [← rect_mul,e,rect_zero]

def wire (s t : Cell L I) (A : Mat (L × X)) := s.save X * A * t.read X

theorem wire_formula (s t : Cell L I) {A : Mat (L × X)} (u : Formula V A m p) :
    Formula V (s.wire t A) m p := (u.left s.signed).right t.signed.transpose

theorem wire_support (a : s.face ⊆ S) (b : t.face ⊆ S) (A : Mat (L × X)) :
    Supported S (s.wire t A) := by
  constructor
  · rw [wire,← Matrix.mul_assoc,← Matrix.mul_assoc,cut_save a]
  rw [wire,Matrix.mul_assoc _ (t.read X),read_cut b]

theorem wire_incoming (h : Disjoint s.face t.face) (A : Mat (L × X)) :
    cut X s.face * s.wire t A = s.wire t A ∧ s.wire t A * cut X s.face = 0 := by
  constructor
  · rw [wire,← Matrix.mul_assoc,← Matrix.mul_assoc,cut_save (Subset.refl _)]
  rw [wire,Matrix.mul_assoc _ (t.read X),read_off h.symm,Matrix.mul_zero]

theorem wire_outgoing (h : Disjoint s.face t.face) (A : Mat (L × X)) :
    cut X t.face * s.wire t A = 0 ∧ s.wire t A * cut X t.face = s.wire t A := by
  constructor
  · rw [wire,← Matrix.mul_assoc,← Matrix.mul_assoc,save_off h,Matrix.zero_mul,Matrix.zero_mul]
  rw [wire,Matrix.mul_assoc _ (t.read X),read_cut (Subset.refl _)]

theorem wire_apply (s t : Cell L I) (A : Mat (L × X)) (B : Matrix (I × X) (L × X) ℚ) :
    s.wire t A * B = s.save X * A * (t.read X * B) := Matrix.mul_assoc _ _ _

theorem wire_zero {r : Cell L I} (s : Cell L I) (h : Disjoint t.face r.face) (A : Mat (L × X)) :
    s.wire t A * r.save X = 0 := by
  rw [wire_apply,read_away h,Matrix.mul_zero]
end Cell
end
end Sharp.Schedule

/-! # Grouping connections owned by one register -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {m n p q : ℕ} {A B : Mat (I × X)}

structure Patch (V : Fin k → Mat X) (S T : Finset I) (into : Bool) (A : Mat (I × X))
    (m p : ℕ) : Prop where
  support : Supported T A
  bound : Formula V A m p
  left : cut X S * A = if into then A else 0
  right : A * cut X S = if into then 0 else A

namespace Patch
variable {S T : Finset I} {into : Bool} {s t : Cell L I} {M : Mat (L × X)}

theorem incoming (h : Disjoint s.face t.face) (l : s.face ⊆ T) (r : t.face ⊆ T)
    (f : Formula V M m p) : Patch V s.face T true (s.wire t M) m p :=
  ⟨Cell.wire_support l r M,Cell.wire_formula _ _ f,
    (Cell.wire_incoming h M).1,(Cell.wire_incoming h M).2⟩

theorem outgoing (h : Disjoint s.face t.face) (l : s.face ⊆ T) (r : t.face ⊆ T)
    (f : Formula V M m p) : Patch V t.face T false (s.wire t M) m p :=
  ⟨Cell.wire_support l r M,Cell.wire_formula _ _ f,
    (Cell.wire_outgoing h M).1,(Cell.wire_outgoing h M).2⟩

theorem add (u : Patch V S T into A m p) (v : Patch V S T into B n p) :
    Patch V S T into (A+B) (m+n) p := by
  refine ⟨u.support.add v.support,u.bound.add v.bound,?_,?_⟩
  · rw [mul_add,u.left,v.left]
    cases into <;> simp
  rw [add_mul,u.right,v.right]
  cases into <;> simp

theorem sum {J : Type} {g : J → Mat (I × X)} (s : Finset J)
    (h : ∀ i ∈ s, Patch V S T into (g i) m p) :
    Patch V S T into (∑ i ∈ s, g i) (s.card*m) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨⟨mul_zero _,zero_mul _⟩,Formula.zero _ _ _,by simp,by simp⟩
  | @insert i s u ih =>
    rw [sum_insert u,card_insert_of_notMem u,add_mul,one_mul,add_comm _ m]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem moves (u : Patch V S T into A m p) (sub : S ⊆ T) (l : 1+m ≤ 2^q) (pq : p ≤ q) :
    Moves V q (1+A) (1-A) 1 (Real.sqrt T.card) := by
  have c : Crossing S A := by
    cases into
    · exact Or.inr ⟨u.left,u.right⟩
    exact Or.inl ⟨u.left,u.right⟩
  exact c.moves sub u.support u.bound l pq
end Patch
end
end Sharp.Schedule

/-! # Assignment of live labels to physical registers
Each port can afford to interact with all ports of at most its weight.
The fourth power bound in the port data controls the square root cost. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {P : Net L k}

namespace Port
omit [DecidableEq L] in
theorem smaller (s : Port L) : (s.live.card:ℝ) ≤ Fintype.card L * s.rent := by
  have e := pow_le_pow_of_le_one s.nonneg s.le (by norm_num : 1 ≤ 4)
  rw [pow_one] at e
  exact s.rare.trans (mul_le_mul_of_nonneg_left e (by positivity))
omit [DecidableEq L] in
theorem cubic (s t : Port L) (h : s.rent ≤ t.rent) :
    (s.live.card:ℝ) ≤ Fintype.card L * t.rent^2 * s.rent := by
  have e := pow_le_pow_of_le_one s.nonneg s.le (by norm_num : 3 ≤ 4)
  have v : s.rent^2 ≤ t.rent^2 := pow_le_pow_left₀ s.nonneg h _
  have u : s.rent^4 ≤ t.rent^2 * s.rent := e.trans (mul_le_mul_of_nonneg_right v s.nonneg)
  rw [mul_assoc]
  exact s.rare.trans (mul_le_mul_of_nonneg_left u (by positivity))
end Port

omit [DecidableEq L] in
theorem Net.fit (h : P.load ≤ 1) : (∑ i, (P.port i).live.card) ≤ Fintype.card L := by
  have e : (∑ i, ((P.port i).live.card:ℝ)) ≤ Fintype.card L * P.load := by
    rw [Net.load,mul_sum]
    exact sum_le_sum fun i _ => (P.port i).smaller
  exact_mod_cast e.trans (mul_le_of_le_one_right (by positivity) h)

structure Frame (P : Net L k) (I : Type) where
  src : Cell L I
  dst : Cell L I
  work : Fin P.n → Cell L I
  src_full : src.live = univ
  dst_full : dst.live = univ
  work_live : ∀ i, (work i).live = (P.port i).live
  src_dst : Disjoint src.face dst.face
  src_work : ∀ i, Disjoint src.face (work i).face
  dst_work : ∀ i, Disjoint dst.face (work i).face
  separate : ∀ i j, i ≠ j → Disjoint (work i).face (work j).face

namespace Frame

def light (P : Net L k) (i : Fin P.n) :=
  univ.filter fun j => (P.port j).rent ≤ (P.port i).rent

def active (F : Frame P I) (i : Fin P.n) :=
  (light P i).biUnion fun j => (F.work j).face
variable (F : Frame P I)

omit [Fintype I] [DecidableEq L] in
theorem cover {i j : Fin P.n} (h : (P.port j).rent ≤ (P.port i).rent) :
    (F.work j).face ⊆ F.active i :=
  fun _ u => mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,u⟩
omit [Fintype I] [DecidableEq L] in
theorem owns (i : Fin P.n) : (F.work i).face ⊆ F.active i := F.cover le_rfl
omit [Fintype I] [DecidableEq L] in
theorem capacity (load : P.load ≤ 1) (i : Fin P.n) :
    ((F.active i).card:ℝ) ≤ Fintype.card L * (P.port i).rent^2 := by
  let c := (Fintype.card L:ℝ)*(P.port i).rent^2
  have pos : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ j ∈ light P i, ((F.work j).face.card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=light P i) (t:=fun j => (F.work j).face))
    _ ≤ ∑ j ∈ light P i, c * (P.port j).rent := by
      apply sum_le_sum
      intro j hj
      rw [Cell.size,F.work_live]
      exact (P.port j).cubic (P.port i) (mem_filter.mp hj).2
    _ = c * ∑ j ∈ light P i, (P.port j).rent := (mul_sum ..).symm
    _ ≤ c * P.load := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (P.port j).nonneg)) pos
    _ ≤ c := mul_le_of_le_one_right pos load
omit [Fintype I] [DecidableEq L] in
theorem weight (load : P.load ≤ 1) (i : Fin P.n) :
    Real.sqrt (F.active i).card ≤ Real.sqrt (Fintype.card L) * (P.port i).rent := by
  have e := Real.sqrt_le_sqrt (F.capacity load i)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (P.port i).nonneg] at e
  exact e
omit [Fintype I] [DecidableEq L] in
theorem total_weight (load : P.load ≤ 1) :
    (∑ i, Real.sqrt (F.active i).card) ≤ Real.sqrt (Fintype.card L) := by
  calc
    _ ≤ ∑ i, Real.sqrt (Fintype.card L) * (P.port i).rent :=
      sum_le_sum fun i _ => F.weight load i
    _ = Real.sqrt (Fintype.card L) * P.load := (mul_sum ..).symm
    _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) load
end Frame
end
end Sharp.Schedule

/-! # Stages of the forward sweep
Each edge is scheduled at its heavier endpoint. At equal weights the
target receives the edge. All receipts precede sends at a given port. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {p q : ℕ} {P : Net L k}

structure Plan (P : Net L k) (p q : ℕ) : Prop where
  radius : P.Radius ((p:ℝ)/2)
  room : 1+(1+P.n)*2^p ≤ 2^q
  len : p ≤ q

namespace Plan
omit [DecidableEq L] in
theorem local_room (u : Plan P p q) {s : Finset (Fin P.n)} :
    1+s.card*2^p ≤ 2^q := by
  have e : s.card ≤ 1+P.n := by
    have v := card_le_univ s
    rw [Fintype.card_fin] at v
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _).trans u.room
omit [DecidableEq L] in
theorem start (u : Plan P p q) (V : Fin k → Mat X) (i : Fin P.n) :
    Formula V ((P.pre i).eval V) (2^p) p :=
  Paths.formula V ((u.radius.pre i).mono (by linarith)) (P.preMass i)
omit [DecidableEq L] in
theorem finish (u : Plan P p q) (V : Fin k → Mat X) (i : Fin P.n) :
    Formula V ((P.post i).eval V) (2^p) p :=
  Paths.formula V ((u.radius.post i).mono (by linarith)) (P.postMass i)
omit [DecidableEq L] in
theorem direct (u : Plan P p q) (V : Fin k → Mat X) :
    Formula V (P.direct.eval V) (2^p) p :=
  Paths.formula V (u.radius.direct.mono (by linarith)) P.mass
omit [DecidableEq L] in
theorem step (u : Plan P p q) (V : Fin k → Mat X) (i j : Fin P.n) :
    Formula V ((P.edge i j).eval V) (2^p) p :=
  Paths.formula V ((u.radius.edge i j).mono (by linarith)) (P.edgeMass i j)
end Plan

namespace Frame

def received (P : Net L k) (i : Fin P.n) :=
  univ.filter fun j => j < i ∧ (P.port j).rent ≤ (P.port i).rent

def sent (P : Net L k) (i : Fin P.n) :=
  univ.filter fun j => i < j ∧ (P.port j).rent < (P.port i).rent
variable (F : Frame P I) (V : Fin k → Mat X)

def seed := ∑ i, (F.work i).wire F.src ((P.pre i).eval V)

def collect :=
  F.dst.wire F.src (P.direct.eval V) +
  ∑ i, F.dst.wire (F.work i) ((P.post i).eval V)

def receive (i : Fin P.n) :=
  ∑ j ∈ received P i, (F.work i).wire (F.work j) ((P.edge i j).eval V)

def send (i : Fin P.n) :=
  ∑ j ∈ sent P i, (F.work j).wire (F.work i) ((P.edge j i).eval V)

theorem cost_seed (h : Plan P p q) :
    Moves V q (1+F.seed V) (1-F.seed V) 1 (Real.sqrt (Fintype.card I)) := by
  have z := Patch.sum univ (fun i _ =>
    Patch.outgoing (F.src_work i).symm (subset_univ _) (subset_univ _) (h.start V i))
  rw [← card_univ]
  exact z.moves (subset_univ _) h.local_room h.len

theorem cost_collect (h : Plan P p q) :
    Moves V q (1+F.collect V) (1-F.collect V) 1 (Real.sqrt (Fintype.card I)) := by
  have y := Patch.incoming F.src_dst.symm (subset_univ _) (subset_univ _) (h.direct V)
  have z := Patch.sum univ (fun i _ =>
    Patch.incoming (F.dst_work i) (subset_univ _) (subset_univ _) (h.finish V i))
  have u : 1+(2^p+(univ : Finset (Fin P.n)).card*2^p) ≤ 2^q := by
    rw [card_univ,Fintype.card_fin]
    simpa [add_mul] using h.room
  rw [← card_univ]
  exact (y.add z).moves (subset_univ _) u h.len

theorem cost_receive (h : Plan P p q) (i : Fin P.n) :
    Moves V q (1+F.receive V i) (1-F.receive V i) 1 (Real.sqrt (F.active i).card) := by
  have z := Patch.sum (received P i) (fun j hj =>
    Patch.incoming (F.separate i j (mem_filter.mp hj).2.1.ne') (F.owns i)
      (F.cover (mem_filter.mp hj).2.2) (h.step V i j))
  exact z.moves (F.owns i) h.local_room h.len

theorem cost_send (h : Plan P p q) (i : Fin P.n) :
    Moves V q (1+F.send V i) (1-F.send V i) 1 (Real.sqrt (F.active i).card) := by
  have z := Patch.sum (sent P i) (fun j hj =>
    Patch.outgoing (F.separate j i (mem_filter.mp hj).2.1.ne')
      (F.cover (mem_filter.mp hj).2.2.le) (F.owns i) (h.step V j i))
  exact z.moves (F.owns i) h.local_room h.len
end Frame
end
end Sharp.Schedule

/-! # An invariant for the triangular equations
Even times receive into a port. Odd times scatter its value to later ports.
A port is complete immediately after its receiving time. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {P : Net L k}

namespace Frame
variable (F : Frame P I) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X))

def beat (P : Net L k) (i j : Fin P.n) :=
  if (P.port j).rent ≤ (P.port i).rent then 2*i.val else 2*j.val+1

def row (P : Net L k) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X))
    (t : ℕ) (i : Fin P.n) :=
  (P.pre i).eval V + ∑ j, if beat P i j < t then (P.edge i j).eval V * W j else 0

def state (t : ℕ) := F.src.save X + ∑ i, (F.work i).save X * row P V W t i

def transfer (i j : Fin P.n) :=
  (F.work i).save X * (P.edge i j).eval V * W j

theorem state_read (t : ℕ) (i : Fin P.n) :
    (F.work i).read X * F.state V W t =
      cut X (P.port i).live * row P V W t i := by
  rw [state,Matrix.mul_add,Cell.read_away (F.src_work i).symm,zero_add,Matrix.mul_sum,
    sum_eq_single i]
  · rw [← Matrix.mul_assoc,Cell.read_save,F.work_live]
  · intro j _ ne
    rw [← Matrix.mul_assoc,Cell.read_away (F.separate _ _ ne.symm),Matrix.zero_mul]
  simp

theorem state_src (t : ℕ) : F.src.read X * F.state V W t = 1 := by
  rw [state,Matrix.mul_add,F.src.full F.src_full,Matrix.mul_sum,sum_eq_zero,add_zero]
  intro i _
  rw [← Matrix.mul_assoc,Cell.read_away (F.src_work i),Matrix.zero_mul]
omit [DecidableEq L] in
theorem on_time {i j : Fin P.n} (e : j < i) : beat P i j ≤ 2*i.val := by
  unfold beat
  split <;> omega

theorem complete (ready : P.ReadyAt V W) {i : Fin P.n} {t : ℕ} (past : 2*i.val < t) :
    (F.work i).read X * F.state V W t = W i := by
  rw [F.state_read,ready i]
  congr 2
  unfold row
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases u : j < i
  · simp [lt_of_le_of_lt (on_time u) past]
  simp [P.order i j (not_lt.mp u)]
omit [DecidableEq L] in
theorem row_next (P : Net L k) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X))
    (t : ℕ) (i : Fin P.n) :
    row P V W (t+1) i = row P V W t i +
      ∑ j, if beat P i j = t then (P.edge i j).eval V * W j else 0 := by
  rw [row,row,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (beat P i j) t with a|a|a
  · simp [a,a.ne,Nat.lt_succ_of_lt a]
  · simp [a]
  simp [a.ne',not_lt.mpr a.le,not_lt.mpr (Nat.succ_le_of_lt a)]
omit [Fintype I] in
theorem state_next (t : ℕ) :
    F.state V W (t+1) = F.state V W t +
      ∑ i, ∑ j, if beat P i j = t then F.transfer V W i j else 0 := by
  rw [state,state,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [row_next,Matrix.mul_add,Matrix.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  split
  · rw [transfer,Matrix.mul_assoc]
  rw [Matrix.mul_zero]

theorem start : (1+F.seed V) * F.src.save X = F.state V W 0 := by
  rw [Matrix.add_mul,Matrix.one_mul,seed,state,Matrix.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Cell.wire_apply,F.src.full F.src_full,Matrix.mul_one]
  simp [row]

theorem untouched : (1+F.seed V) * F.dst.save X = F.dst.save X := by
  rw [Matrix.add_mul,Matrix.one_mul,seed,Matrix.sum_mul,sum_eq_zero,add_zero]
  exact fun _ _ => Cell.wire_zero _ F.src_dst _
end Frame
end
end Sharp.Schedule

/-! # Verifying the two stages at a port -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {P : Net L k}

namespace Frame
variable (F : Frame P I) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X))

omit [DecidableEq L] in
theorem even (P : Net L k) (i j l : Fin P.n) :
    beat P j l = 2*i.val ↔ j=i ∧ (P.port l).rent ≤ (P.port j).rent := by
  unfold beat
  split <;> rename_i h <;> simp [h,Fin.ext_iff]
  omega
omit [DecidableEq L] in
theorem odd (P : Net L k) (i j l : Fin P.n) :
    beat P j l = 2*i.val+1 ↔ l=i ∧ (P.port j).rent < (P.port l).rent := by
  unfold beat
  split <;> rename_i h
  · simp [not_lt.mpr h]; omega
  simp [lt_of_not_ge h,Fin.ext_iff]
omit [Fintype I] in
theorem receive_delta (i : Fin P.n) :
    F.state V W (2*i.val+1) = F.state V W (2*i.val) +
      ∑ j ∈ received P i, F.transfer V W i j := by
  rw [state_next,sum_eq_single i]
  · congr 1
    rw [received,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases e : j < i
    · simp [even,e]
    simp [e,transfer,P.order i j (not_lt.mp e)]
  · intro j _ ne
    simp [even,ne]
  simp
omit [Fintype I] in
theorem send_delta (i : Fin P.n) :
    F.state V W (2*i.val+1+1) = F.state V W (2*i.val+1) +
      ∑ j ∈ sent P i, F.transfer V W j i := by
  rw [state_next,sum_comm,sum_eq_single i]
  · congr 1
    rw [sent,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases e : i < j
    · simp [odd,e]
    simp [e,transfer,P.order j i (not_lt.mp e)]
  · intro j _ ne
    simp [odd,ne]
  simp

theorem receive_step (ready : P.ReadyAt V W) (i : Fin P.n) :
    (1+F.receive V i)*F.state V W (2*i.val) = F.state V W (2*i.val+1) := by
  rw [Matrix.add_mul,Matrix.one_mul,F.receive_delta,receive,Matrix.sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have e : j < i := (mem_filter.mp hj).2.1
  rw [Cell.wire_apply,F.complete V W ready (by omega : 2*j.val < 2*i.val)]
  rfl

theorem send_step (ready : P.ReadyAt V W) (i : Fin P.n) :
    (1+F.send V i)*F.state V W (2*i.val+1) = F.state V W (2*i.val+1+1) := by
  rw [Matrix.add_mul,Matrix.one_mul,F.send_delta,send,Matrix.sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Cell.wire_apply,F.complete V W ready (Nat.lt_succ_self _)]
  rfl

theorem receive_dst (i : Fin P.n) :
    (1+F.receive V i) * F.dst.save X = F.dst.save X := by
  rw [Matrix.add_mul,Matrix.one_mul,receive,Matrix.sum_mul,sum_eq_zero,add_zero]
  exact fun _ _ => Cell.wire_zero _ (F.dst_work _).symm _

theorem send_dst (i : Fin P.n) :
    (1+F.send V i) * F.dst.save X = F.dst.save X := by
  rw [Matrix.add_mul,Matrix.one_mul,send,Matrix.sum_mul,sum_eq_zero,add_zero]
  exact fun _ _ => Cell.wire_zero _ (F.dst_work _).symm _
end Frame
end
end Sharp.Schedule

/-! # Evaluation with a reversible prefix -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {p q : ℕ} {P : Net L k}

namespace Frame
variable (F : Frame P I) (V : Fin k → Mat X) (W : Fin P.n → Mat (L × X))

def visits (t : ℕ) := ∑ i ∈ univ.filter (fun i : Fin P.n => i.val < t),
  Real.sqrt (F.active i).card
omit [Fintype I] [DecidableEq L] in
theorem visits_zero : F.visits 0 = 0 := by simp [visits]
omit [Fintype I] [DecidableEq L] in
theorem visits_next (i : Fin P.n) :
    F.visits (i.val+1) = Real.sqrt (F.active i).card + F.visits i.val := by
  have e : univ.filter (fun j : Fin P.n => j.val < i.val+1) =
      insert i (univ.filter (fun j : Fin P.n => j.val < i.val)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [visits,e,sum_insert (by simp)]
  rfl
omit [Fintype I] [DecidableEq L] in
theorem visits_end (h : P.load ≤ 1) :
    F.visits P.n ≤ Real.sqrt (Fintype.card L) := by
  have e : univ.filter (fun j : Fin P.n => j.val < P.n) = univ := by ext; simp
  unfold visits
  rw [e]
  exact F.total_weight h

theorem advance (plan : Plan P p q) (ready : P.ReadyAt V W) (t : ℕ) (le : t ≤ P.n) :
    ∃ A B : Mat (I × X),
      Moves V q A B (1+2*t) (Real.sqrt (Fintype.card I) + 2*F.visits t) ∧
      A * F.src.save X = F.state V W (2*t) ∧ A * F.dst.save X = F.dst.save X := by
  induction t with
  | zero =>
    rw [mul_zero,add_zero,F.visits_zero,mul_zero,add_zero]
    exact ⟨_,_,F.cost_seed V plan,F.start V W,F.untouched V⟩
  | succ t ih =>
    let i : Fin P.n := ⟨t,le⟩
    obtain ⟨A,B,h,u,v⟩ := ih (Nat.le_of_succ_le le)
    have g := (F.cost_send V plan i).mul ((F.cost_receive V plan i).mul h)
    have e : F.visits (t+1) = Real.sqrt (F.active i).card + F.visits t := F.visits_next i
    refine ⟨_,_,g.weaken (by omega) (by rw [e]; linarith),?_,?_⟩
    · change _ = F.state V W (2*(i.val+1))
      rw [Matrix.mul_assoc,Matrix.mul_assoc,u,F.receive_step V W ready i,F.send_step V W ready i]
      congr 1
    rw [Matrix.mul_assoc,Matrix.mul_assoc,v,F.receive_dst,F.send_dst]

theorem sweep (plan : Plan P p q) (load : P.load ≤ 1) (ready : P.ReadyAt V W) :
    ∃ A B : Mat (I × X),
      Moves V q A B (1+2*P.n) (Real.sqrt (Fintype.card I) + 2*Real.sqrt (Fintype.card L)) ∧
      A * F.src.save X = F.state V W (2*P.n) ∧ A * F.dst.save X = F.dst.save X := by
  obtain ⟨A,B,h,u,v⟩ := F.advance V W plan ready P.n le_rfl
  exact ⟨A,B,h.weaken le_rfl (by linarith only [F.visits_end load]),u,v⟩
end Frame
end
end Sharp.Schedule
