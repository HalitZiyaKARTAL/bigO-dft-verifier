import Submission.Sharp.ScheduleAdvance
import Submission.Sharp.ScheduleStart

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Reading the output and restoring the scratch registers -/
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

def reader :=
  P.direct.eval V * F.src.read X +
  ∑ i, (P.post i).eval V * (F.work i).read X
omit [Fintype I] in
theorem collector : F.collect V = F.dst.save X * F.reader V := by
  rw [reader,Matrix.mul_add,Matrix.mul_sum,collect]
  simp only [Cell.wire,Matrix.mul_assoc]

theorem reader_dst : F.reader V * F.dst.save X = 0 := by
  rw [reader,Matrix.add_mul,Matrix.mul_assoc,Cell.read_away F.src_dst,Matrix.mul_zero,
    zero_add,Matrix.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_assoc,Cell.read_away (F.dst_work i).symm,Matrix.mul_zero]

theorem reader_ready (ready : P.ReadyAt V W) :
    F.reader V * F.state V W (2*P.n) = P.val V W := by
  rw [reader,Matrix.add_mul,Matrix.mul_assoc,F.state_src,Matrix.mul_one,
    Matrix.sum_mul,Net.val]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc,F.complete V W ready (by omega : 2*i.val < 2*P.n)]

theorem readout (plan : Plan P p q) (load : P.load ≤ 1)
    {T : Mat (L × X)} (solves : P.Solves V T) :
    ∃ G : Mat (I × X),
      Cost V q (1+G) (3+4*P.n) (3*Real.sqrt (Fintype.card I) + 4*Real.sqrt (Fintype.card L)) ∧
      Cost V q (1-G) (3+4*P.n) (3*Real.sqrt (Fintype.card I) + 4*Real.sqrt (Fintype.card L)) ∧
      G*G=0 ∧ cut X F.src.face * G = 0 ∧ G*cut X F.src.face = F.dst.wire F.src T := by
  obtain ⟨W,ready,e⟩ := solves
  obtain ⟨A,B,h,u,v⟩ := F.sweep V W plan load ready
  have r : B * F.dst.save X = F.dst.save X := by
    calc
      _ = B * (A * F.dst.save X) := by rw [v]
      _ = _ := by rw [← Matrix.mul_assoc,h.left,Matrix.one_mul]
  let G := F.dst.save X * F.reader V * A
  have id : B * F.collect V * A = G := by
    rw [F.collector,← Matrix.mul_assoc,r]
  have plus : B * (1+F.collect V) * A = 1+G := by
    rw [mul_add,mul_one,add_mul,h.left,id]
  have minus : B * (1-F.collect V) * A = 1-G := by
    rw [mul_sub,mul_one,sub_mul,h.left,id]
  have w := F.cost_collect V plan
  refine ⟨G,?_,?_,?_,?_,?_⟩
  · rw [← plus]
    exact ((h.reverse.mul w.forward).mul h.forward).weaken (by omega) (by linarith)
  · rw [← minus]
    exact ((h.reverse.mul w.reverse).mul h.forward).weaken (by omega) (by linarith)
  · dsimp only [G]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A,← Matrix.mul_assoc A,v,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (F.reader V) (F.dst.save X),
      F.reader_dst,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  · dsimp only [G]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Cell.save_off F.src_dst.symm,Matrix.zero_mul,
      Matrix.zero_mul]
  dsimp only [G]
  rw [← F.src.save_read,← Matrix.mul_assoc,Matrix.mul_assoc _ A,u,Matrix.mul_assoc _ (F.reader V),
    F.reader_ready V W ready,e]
  rfl
end Frame
end
end Sharp.Schedule

/-! # Removing dependencies on the initial scratch contents
Double the input, run the inverse update, halve the input, and run the
forward update. The only remaining term transfers the primary input. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {I : Type} [Fintype I] [DecidableEq I] {p q : ℕ} {P : Net L k}

def factor (S : Finset I) (a : ℚ) : Mat I :=
  Matrix.diagonal fun i => if i ∈ S then a else 1

theorem factor_cost (S : Finset I) (a : ℚ) (h : Ram.bounded 2 a) :
    Cost V q (rect X (factor S a)) 1 0 := by
  apply Cost.mono (diag_sparse _)
  intro i j
  by_cases e : i=j
  · subst j
    by_cases u : i ∈ S
    · simpa [factor,u] using h
    simpa [factor,u] using Sign.bounded (x:=1) (by simp [Sign])
  simpa [factor,e] using Sign.bounded (x:=0) (by simp [Sign])
omit [Fintype I] [Fintype X] in
theorem doubling (S : Finset I) : rect X (factor S 2) = 1 + cut X S := by
  have e : factor S 2 = 1 + mask S := by
    ext i j
    by_cases u : i=j
    · subst j; by_cases v : i ∈ S <;> norm_num [factor,mask_entry,v]
    simp [factor,u,mask_entry]
  rw [e,rect_add,rect_one]
  rfl

theorem halve_double (S : Finset I) : rect X (factor S (1/2)) * (1+cut X S) = 1 := by
  rw [← doubling,← rect_mul]
  have e : factor S (1/2) * factor S 2 = 1 := by
    rw [factor,factor,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases u : i=j
    · subst j; by_cases v : i ∈ S <;> norm_num [v]
    simp [u]
  rw [e,rect_one]

theorem isolate {R : Type} [Ring R] {G Q L : R} (sq : G*G=0) (off : Q*G=0)
    (inv : L*(1+Q)=1) : (1+G) * (L * ((1-G) * (1+Q))) = 1-G*Q := by
  have e : L*G=G := by
    calc
      _ = L*((1+Q)*G) := by rw [add_mul,one_mul,off,add_zero]
      _ = G := by rw [← mul_assoc,inv,one_mul]
  rw [sub_mul,one_mul,mul_sub,inv,← mul_assoc L G,e,add_mul,one_mul,mul_sub,mul_one,
    ← mul_assoc G G,sq,zero_mul,sub_zero,mul_add,mul_one]
  abel

theorem Frame.extract (F : Frame P I) (V : Fin k → Mat X) (plan : Plan P p q)
    (load : P.load ≤ 1) {T : Mat (L × X)} (solves : P.Solves V T) :
    Cost V q (1-F.dst.wire F.src T) (8+8*P.n)
      (6*Real.sqrt (Fintype.card I) + 8*Real.sqrt (Fintype.card L)) := by
  obtain ⟨G,pos,neg,sq,off,c⟩ := F.readout V plan load solves
  have d : Cost V q (rect X (factor F.src.face 2)) 1 0 :=
    factor_cost _ _ (by unfold Ram.bounded; decide)
  have h : Cost V q (rect X (factor F.src.face (1/2))) 1 0 :=
    factor_cost _ _ (by norm_num [Ram.bounded])
  rw [doubling] at d
  have u := pos.mul (h.mul (neg.mul d))
  rw [isolate sq off (halve_double _),c] at u
  exact u.weaken (by omega) (by linarith)
end
end Sharp.Schedule

/-! # Four full blocks
Two blocks form an input and output pair. While that pair is used, the
other bank supplies all the temporary labels. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {p q : ℕ} {P : Net L k}

abbrev Blocks (L : Type) := Bool × Bool × L

def slot (L : Type) [Fintype L] (a b : Bool) : Cell L (Blocks L) where
  live := univ
  pos := ⟨fun j => (a,b,j.val),fun _ _ e => Subtype.ext (Prod.mk.inj (Prod.mk.inj e).2).2⟩
omit [DecidableEq L] in
theorem slot_mem {a b : Bool} {x : Blocks L} (h : x ∈ (slot L a b).face) :
    x.1 = a ∧ x.2.1 = b := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact ⟨rfl,rfl⟩
omit [DecidableEq L] in
theorem slots_away (L : Type) [Fintype L] (b c : Bool) :
    Disjoint (slot L false b).face (slot L true c).face := by
  refine disjoint_left.mpr fun _ x y => ?_
  exact Bool.noConfusion ((slot_mem x).1.symm.trans (slot_mem y).1)
omit [DecidableEq L] in
theorem labels (h : P.load ≤ 1) : Nonempty ((Σ i, (P.port i).live) ↪ L) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_sigma] using Net.fit h

namespace Net
variable (P : Net L k) (b : Bool) (f : (Σ i, (P.port i).live) ↪ L)

def place (i : Fin P.n) : Cell L (Blocks L) where
  live := (P.port i).live
  pos := ⟨fun x => (false,!b,f ⟨i,x⟩),by
    intro x y e
    exact Sigma.mk.inj_iff.mp (f.injective (Prod.mk.inj (Prod.mk.inj e).2).2) |>.2 |> eq_of_heq⟩
omit [DecidableEq L] in
theorem place_away (a : Bool) (i : Fin P.n) :
    Disjoint (slot L a b).face (P.place b f i).face := by
  refine disjoint_left.mpr fun _ x y => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp y
  have e : (!b) = b := (slot_mem x).2
  cases b <;> contradiction
omit [DecidableEq L] in
theorem places (i j : Fin P.n) (ne : i ≠ j) :
    Disjoint (P.place b f i).face (P.place b f j).face := by
  refine disjoint_left.mpr fun _ x y => ?_
  obtain ⟨u,_,rfl⟩ := mem_map.mp x
  obtain ⟨v,_,w⟩ := mem_map.mp y
  have e := f.injective (Prod.mk.inj (Prod.mk.inj w.symm).2).2
  exact ne (congrArg Sigma.fst e)

def slots : Frame P (Blocks L) where
  src := slot L false b
  dst := slot L true b
  work := P.place b f
  src_full := rfl
  dst_full := rfl
  work_live _ := rfl
  src_dst := slots_away L b b
  src_work := P.place_away b f false
  dst_work := P.place_away b f true
  separate := P.places b f
end Net

def pairWire (b : Bool) (T : Mat (L × X)) := (slot L true b).wire (slot L false b) T

theorem pair_cost (b : Bool) (plan : Plan P p q) (load : P.load ≤ 1)
    {T : Mat (L × X)} (solves : P.Solves V T) :
    Cost V q (1-pairWire b T) (8+8*P.n)
      (6*Real.sqrt (Fintype.card (Blocks L)) + 8*Real.sqrt (Fintype.card L)) := by
  obtain ⟨f⟩ := labels load
  exact (P.slots b f).extract V plan load solves
end
end Sharp.Schedule

/-! # Combining the two disjoint pairs -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {p q : ℕ} {P : Net L k}

theorem slot_put (a b : Bool) (x : Blocks L) (j : L) :
    (slot L a b).put x j = if x = (a,b,j) then 1 else 0 := by
  rw [Cell.write _ (show j ∈ (slot L a b).live from mem_univ _)]
  rfl

def shift (L : Type) [Fintype L] [DecidableEq L] (b : Bool) :=
  (slot L true b).put * (slot L false b).get

def up (L : Type) [Fintype L] [DecidableEq L] := shift L false + shift L true

theorem shift_apply (b : Bool) (x : Blocks L) (a c : Bool) (j : L) :
    shift L b x (a,c,j) = if a=false ∧ c=b ∧ x=(true,b,j) then 1 else 0 := by
  rw [shift,Matrix.mul_apply,sum_eq_single j]
  · by_cases u : a=false <;> by_cases v : c=b <;> simp [Cell.get,slot_put,u,v]
  · intro i _ ne
    simp [Cell.get,slot_put,ne.symm]
  simp

theorem up_apply (x y : Blocks L) :
    up L x y = if x.1=true ∧ y.1=false ∧ x.2=y.2 then 1 else 0 := by
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨c,d,j⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [up,shift_apply]

theorem pairWire_kron (b : Bool) (R : Mat X) :
    pairWire b ((1 : Mat L) ⊗ₖ R) = shift L b ⊗ₖ R := by
  simp only [pairWire,Cell.wire,Cell.save,Cell.read,rect,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  rfl

theorem pairWire_zero (a b : Bool) (T : Mat (L × X)) : pairWire a T * pairWire b T = 0 := by
  change (slot L true a).wire (slot L false a) T *
    ((slot L true b).save X * T * (slot L false b).read X) = 0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    Cell.wire_zero _ (slots_away _ a b),Matrix.zero_mul,Matrix.zero_mul]

theorem pairWire_product (R : Mat X) :
    (1-pairWire false ((1 : Mat L) ⊗ₖ R)) * (1-pairWire true ((1 : Mat L) ⊗ₖ R)) =
      1-(up L ⊗ₖ R) := by
  rw [sub_mul,one_mul,mul_sub,mul_one,pairWire_zero,sub_zero,pairWire_kron,pairWire_kron,
    up,Matrix.add_kronecker]
  abel

theorem up_cost (plan : Plan P p q) (load : P.load ≤ 1) {R : Mat X}
    (solves : P.Solves V ((1 : Mat L) ⊗ₖ R)) :
    Cost V q (1-(up L ⊗ₖ R)) (16+16*P.n)
      (12*Real.sqrt (Fintype.card (Blocks L)) + 16*Real.sqrt (Fintype.card L)) := by
  rw [← pairWire_product]
  exact ((pair_cost false plan load solves).mul (pair_cost true plan load solves)).weaken
    (by omega) (by linarith)
end
end Sharp.Schedule

/-! # Recovering all four copies by three signed turns -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] {k : ℕ}

def turn (L : Type) [DecidableEq L] : Mat (Blocks L) :=
  Matrix.of fun x y => if (!x.1,x.2) = y then (if x.1 then -1 else 1) else 0

def low (L : Type) [DecidableEq L] : Mat (Blocks L) :=
  Matrix.diagonal fun x => if x.1 then 0 else -1

theorem turn_signed (L : Type) [Fintype L] [DecidableEq L] : Signed (turn L) := by
  refine ⟨⟨width.of_single ?_,width.of_single ?_⟩,?_⟩
  · intro i j k a b
    have e : (!i.1,i.2) = j := by by_contra no; simp [turn,no] at a
    have f : (!i.1,i.2) = k := by by_contra no; simp [turn,no] at b
    exact e.symm.trans f
  · intro i j k a b
    have e : (!j.1,j.2) = i := by by_contra no; simp [turn,no] at a
    have f : (!k.1,k.2) = i := by by_contra no; simp [turn,no] at b
    simpa [Prod.ext_iff] using e.trans f.symm
  intro i j
  rw [turn,Matrix.of_apply]
  split
  · split <;> simp [Sign]
  exact Or.inl rfl

theorem turn_action (A : Mat (Blocks L)) (x y : Blocks L) :
    (turn L * A) x y = (if x.1 then -1 else 1) * A (!x.1,x.2) y := by
  simp [Matrix.mul_apply,turn,ite_mul]

theorem turn_up (L : Type) [Fintype L] [DecidableEq L] : -(turn L * up L) = low L := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.neg_apply,turn_action,up_apply]
  cases a <;> cases b <;> by_cases u : x=y <;> simp [u,low]

theorem turn_square (L : Type) [Fintype L] [DecidableEq L] : turn L * turn L = -1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [turn_action]
  cases a <;> cases b <;> by_cases u : x=y <;> simp [u,turn]

theorem low_square (L : Type) [Fintype L] [DecidableEq L] : low L * low L = -low L := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [low,Matrix.diagonal_mul_diagonal]
  cases a <;> cases b <;> by_cases u : x=y <;> simp [u]

theorem turn_cross (L : Type) [Fintype L] [DecidableEq L] :
    turn L * low L + low L * turn L = -turn L := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [low,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases a <;> cases b <;> by_cases u : x=y <;> simp [u,turn]

theorem turn_id (L : Type) [Fintype L] [DecidableEq L] {R : Mat X} (sq : R*R=1) :
    (rect X (turn L) * (1-(up L ⊗ₖ R)))^3 = (1 : Mat (Blocks L)) ⊗ₖ R := by
  have e : rect X (turn L) * (1-(up L ⊗ₖ R)) =
      control X (turn L) + control X (low L) * datum (Blocks L) R := by
    have g : up L ⊗ₖ R = control X (up L) * datum (Blocks L) R := by
      change _ = (up L ⊗ₖ (1 : Mat X)) * ((1 : Mat (Blocks L)) ⊗ₖ R)
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    change control X (turn L) * _ = _
    rw [g,mul_sub,mul_one,← mul_assoc,← map_mul,← turn_up,map_neg,neg_mul,sub_eq_add_neg]
  rw [e]
  change _ = datum (Blocks L) R
  refine triple_product ?_ ?_ ?_ (across _ _).symm (across _ _).symm ?_
  · rw [← map_mul,turn_square,map_neg,map_one]
  · rw [← map_mul,low_square,map_neg]
  · rw [← map_mul,← map_mul,← map_add,turn_cross,map_neg]
  rw [← map_mul,sq,map_one]
end
end Sharp.Schedule

/-! # Realizing a light network by a reversible short schedule -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {k : ℕ} {V : Fin k → Mat X}
variable {p q : ℕ} {P : Net L k}

theorem word_square {V : Fin k → Mat X} (sq : ∀ i, V i * V i = 1)
    (comm : ∀ i j, V i * V j = V j * V i) :
    word V (List.finRange k) * word V (List.finRange k) = 1 := by
  have h : Together V := fun i j => comm i j
  have e : word V (List.finRange k) = pack V (List.finRange k).toFinset :=
    (h.list _ (List.nodup_finRange _)).symm
  rw [e,h.square sq]
omit [DecidableEq L] in
theorem block_card (L : Type) [Fintype L] : Fintype.card (Blocks L) = 4*Fintype.card L := by
  simp only [Blocks,Fintype.card_prod,Fintype.card_bool]
  ring

theorem Net.execute (plan : Plan P p q) (load : P.load ≤ 1) {R : Mat X}
    (solves : P.Solves V ((1 : Mat L) ⊗ₖ R)) (sq : R*R=1) :
    Cost V q ((1 : Mat (Blocks L)) ⊗ₖ R) (51+48*P.n)
      (84*Real.sqrt (Fintype.card (Blocks L))) := by
  have z : Cost V q (rect X (turn L)) 1 0 := Cost.signed (turn_signed L)
  have w := (z.mul (up_cost plan load solves)).cube
  rw [turn_id L sq] at w
  have b : Fintype.card L ≤ Fintype.card (Blocks L) := by rw [block_card]; omega
  have h := Real.sqrt_le_sqrt (show (Fintype.card L:ℝ) ≤ Fintype.card (Blocks L) from
    by exact_mod_cast b)
  exact w.weaken (by omega) (by linarith only [h])
end
end Sharp.Schedule

/-! # Converting the network bounds into the target parameter -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section

namespace Start
variable {r n : ℕ}

def height (r : ℕ) := Nat.clog 1024 (r*r)
def magnitude (r : ℕ) := 1024 ^ height r
def allowance (r : ℕ) := 1000000000000*r
def constant : ℕ := 2000000000000

theorem covers (r : ℕ) : r*r ≤ magnitude r := Nat.le_pow_clog (by decide) _

theorem padding (hr : 1 ≤ r) : magnitude r ≤ 1024*(r*r) := by
  unfold magnitude
  by_cases a : r=1
  · subst r
    norm_num [height]
  have g := Nat.pow_pred_clog_lt_self (b:=1024) (by decide) (x:=r*r) (by nlinarith [show 2 ≤ r from by omega])
  change 1024^(height r).pred < r*r at g
  cases e : height r with
  | zero => rw [pow_zero]; nlinarith
  | succ t =>
    rw [e,Nat.pred_succ] at g
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ g.le

theorem height_le (r : ℕ) : height r ≤ 2*(r.log2+1) := by
  apply Nat.clog_le_of_le_pow
  have g : r ≤ 1024^(r.log2+1) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_left (by decide) _)
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul g g

theorem sqrt_bound (hr : 1 ≤ r) : Real.sqrt (magnitude r) ≤ 32*(r:ℝ) := by
  have e : (magnitude r:ℝ) ≤ (32*(r:ℝ))^2 := by
    rw [show (32*(r:ℝ))^2 = 1024*(r*r) by ring]
    exact_mod_cast padding hr
  exact (Real.sqrt_le_sqrt e).trans (Real.sqrt_sq (by positivity)).le

theorem count (r : ℕ) :
    3*stock (0+2*height r+1) ≤ 2^(62*(r.log2+1)) := by
  calc
    _ ≤ 2^2*(2^10)^(0+2*height r+1+1) := Nat.mul_le_mul_right _ (show 3 ≤ 2^2 from by decide)
    _ = 2^(2+10*(0+2*height r+1+1)) := by rw [pow_add 2 2,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have e := height_le r; omega)

theorem level_le (hr : 1 ≤ r) : r.log2+1 ≤ r :=
  (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self

theorem room (hr : 1 ≤ r) (h : n ≤ 2^(62*(r.log2+1))) :
    1+(1+n)*2^(allowance r) ≤ 2^(constant*r) := by
  have e : 1 ≤ 2^(allowance r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have c : 1 ≤ 2^(62*(r.log2+1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (2+n)*2^(allowance r) := by rw [add_mul,add_mul]; omega
    _ ≤ (2^2*2^(62*(r.log2+1)))*2^(allowance r) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2^(2+62*(r.log2+1)+allowance r) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      unfold allowance constant
      have v := level_le hr
      omega)

theorem length (h : n ≤ 2^(62*(r.log2+1))) :
    51+48*n ≤ 2^(constant*(r.log2+1)^2) := by
  have c : 1 ≤ 2^(62*(r.log2+1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ 2^7*2^(62*(r.log2+1)) := by omega
    _ = 2^(7+62*(r.log2+1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold constant; nlinarith)

theorem radius (hr : 1 ≤ r) :
    passExtra 0 (magnitude r) 0 + 3*passCost 0 (magnitude r) 0 ≤ (allowance r:ℝ)/2 := by
  unfold passExtra passCost span allowance
  push_cast
  simp only [zero_add,mul_one]
  linarith only [sqrt_bound hr,Nat.cast_nonneg (α:=ℝ) r]

theorem control_count (hr : 1 ≤ r) :
    Fintype.card (Blocks (Labels (magnitude r))) ≤ 2^(constant*r*r) := by
  rw [block_card]
  simp only [Labels,Fintype.card_finset,Bits,Fintype.card_sum,Fintype.card_fin]
  rw [show (4:ℕ)=2^2 from rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold constant
  nlinarith only [padding hr,hr]
end Start
end
end Sharp.Schedule

/-! # The bounded short product schedule -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

open Start

theorem shortBounded : ShortBounded := by
  refine ⟨constant,by unfold constant; decide,?_⟩
  intro r hr X _ _ V sq comm
  obtain ⟨P,s,d,l,n⟩ := Start.network sq comm (height r) (covers r)
  have z := n.trans (count r)
  have plan : Plan P (allowance r) (constant*r) :=
    ⟨d.mono (radius hr),room hr z,by unfold allowance constant; omega⟩
  have tiny : 3*fee 0 ≤ 1 := by norm_num [fee,rent]
  have w := Net.execute plan (l.trans tiny) s (word_square sq comm)
  obtain ⟨a,b,c,v,e⟩ := w
  let I := Blocks (Labels (magnitude r))
  have large : (84:ℝ) ≤ constant := by unfold constant; norm_num
  have pos : 0 < Fintype.card I := by
    rw [block_card]
    simp only [Labels,Fintype.card_finset]
    positivity
  exact ⟨I,inferInstance,inferInstance,a,pos,control_count hr,b.trans (Start.length z),
    c.trans (mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg _)),v,e⟩
end
end Sharp.Schedule
