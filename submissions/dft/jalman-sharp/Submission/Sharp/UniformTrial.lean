import Submission.Sharp.RamBatch
import Submission.Sharp.RamSearch
import Submission.Sharp.Sizes
import Submission.PilotAdjacency

set_option autoImplicit false

/-! # Indexed linear programs for the width reduction

An instruction produces an array. It is either a two-input scalar gate,
a Walsh transform on a smaller width, or an ordinary cube adjacency
operation. The input of each instruction is obtained by arbitrary wiring
of existing arrays. This section is the purely algebraic semantics. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Pro9.B10.Q64
open Compact (volume)
noncomputable section
set_option maxHeartbeats 600000

inductive Head where
  | linear (a b : ℂ)
  | walsh (k : ℕ)
  | cube (k : ℕ)

namespace Head

def inputs : Head → ℕ
  | linear .. => 2
  | walsh k | cube k => 2^k

def outputs : Head → ℕ
  | linear .. => 1
  | walsh k | cube k => 2^k

def price : Head → ℕ
  | linear .. => 1
  | walsh k => volume k
  | cube k => (Y k)^46 * 2^k

def Within (m : ℕ) : Head → Prop
  | walsh k => k ≤ m
  | _ => True

def act (h : Head) (v : ℕ → ℂ) : ℕ → ℂ :=
  match h with
  | linear a b => fun _ => a * v 0 + b * v 1
  | walsh k => WHT.walshLine k v
  | cube k => fun r => Venue.S (fun i => v (r ^^^ 2^i)) k

theorem outputs_le (h : Head) : h.outputs ≤ h.price := by
  cases h with
  | linear => exact le_rfl
  | walsh k => exact Ram.volume_ge k
  | cube k => exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (ypos _))

theorem pos (h : Head) : 0 < h.price := by
  refine lt_of_lt_of_le ?_ h.outputs_le
  cases h <;> simp [outputs]

theorem inputs_le (h : Head) : h.inputs ≤ 2 * h.price := by
  cases h with
  | linear => simp [inputs,price]
  | walsh k => exact (Ram.volume_ge _).trans (Nat.le_mul_of_pos_left _ (by decide))
  | cube k => exact (outputs_le (cube k)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem act_congr (h : Head) {x y : ℕ → ℂ}
    (e : ∀ i, i < h.inputs → x i = y i) {r : ℕ} (hr : r < h.outputs) :
    h.act x r = h.act y r := by
  cases h with
  | linear a b =>
    change ∀ i, i < 2 → x i = y i at e
    rw [act,act,e 0 (by decide),e 1 (by decide)]
  | walsh k =>
    change Venue.S (fun i => Pro8.Shear.chi k r i * x i) (2^k) =
      Venue.S (fun i => Pro8.Shear.chi k r i * y i) (2^k)
    exact Venue.S_congr fun i hi => congrArg _ (e i hi)
  | cube k =>
    exact Venue.S_congr (f:=fun i => x (r ^^^ 2^i)) (g:=fun i => y (r ^^^ 2^i))
      fun i hi => e _ (Nat.xor_lt_two_pow hr (Nat.pow_lt_pow_right (by decide) hi))
end Head

inductive Ref (X : Type) where
  | blank
  | input (x : X)
  | out (stage line : ℕ)
variable {X Y : Type}

def Ref.live (k : ℕ) : Ref X → Prop
  | .out i _ => i < k
  | _ => True

theorem Ref.mono {a b : ℕ} {x : Ref X} (h : x.live a) (hab : a ≤ b) : x.live b := by
  cases x with
  | out i r => exact lt_of_lt_of_le h hab
  | _ => trivial

structure Box (X : Type) where
  head : Head
  src : ℕ → Ref X

def Box.eval (z : Box X) (v : Ref X → ℂ) (r : ℕ) : ℂ :=
  if r < z.head.outputs then z.head.act (v ∘ z.src) r else 0

def Box.write (z : Box X) (v : Ref X → ℂ) (k : ℕ) : Ref X → ℂ
  | .out i r => if i = k then z.eval v r else v (.out i r)
  | y => v y

theorem Box.write_old {z : Box X} {v : Ref X → ℂ} {k : ℕ} {x : Ref X} (h : x.live k) :
    z.write v k x = v x := by
  cases x with
  | out i r => exact ite_eq_right (Nat.ne_of_lt h)
  | _ => rfl

structure Plan (X Y : Type) where
  length : ℕ
  box : ℕ → Box X
  read : Y → Ref X
  edges : ∀ t, t < length → ∀ r, ((box t).src r).live t
  ends : ∀ y, (read y).live length

namespace Plan
variable (q : Plan X Y)

def value (v : X → ℂ) : ℕ → Ref X → ℂ
  | 0, .input x => v x
  | 0, _ => 0
  | k+1, x => (q.box k).write (value v k) k x

def eval (v : X → ℂ) (y : Y) := q.value v q.length (q.read y)

def price := ∑ t ∈ Finset.range q.length, (q.box t).head.price

def Within (k : ℕ) : Prop := ∀ t, t < q.length → (q.box t).head.Within k

theorem fee {t : ℕ} (ht : t < q.length) : (q.box t).head.price ≤ q.price :=
  Finset.single_le_sum (f:=fun i => (q.box i).head.price)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)

theorem count : q.length ≤ q.price := by
  calc
    _ = ∑ _ ∈ Finset.range q.length, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Head.pos _

@[simp] theorem initial (v : X → ℂ) (x : X) (k : ℕ) :
    q.value v k (.input x) = v x := by
  induction k with
  | zero => rfl
  | succ k h => exact h

@[simp] theorem blank (v : X → ℂ) (k : ℕ) :
    q.value v k .blank = 0 := by
  induction k with
  | zero => rfl
  | succ k h => exact h

theorem keep (v : X → ℂ) {i j : ℕ} (h : i ≤ j) {x : Ref X} (hx : x.live i) :
    q.value v j x = q.value v i x := by
  induction h with
  | refl => rfl
  | step h ih =>
    rw [value,Box.write_old (Ref.mono hx h),ih]

theorem result (v : X → ℂ) {t j : ℕ} (h : t < j) (r : ℕ) :
    q.value v j (.out t r) = (q.box t).eval (q.value v t) r := by
  rw [keep q v (show t+1 ≤ j from h) (show Ref.live (X:=X) (t+1) (.out t r)
    from Nat.lt_succ_self t),value,Box.write,ite_eq_left rfl]
end Plan
end
end Sharp.Uniform

/-! # Simultaneous applications of ordinary cube adjacency

The closed RAM program for the ordinary adjacency from PR 450 is
applied to each column. Both changes of storage order are charged.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench Pro9.B10.Q64
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows)
noncomputable section
set_option maxHeartbeats 950000

def action (h : Head) (X : Grid) : Grid := fun i j => h.act (fun t => X t j) i

def flip (X : Grid) : Grid := fun i j => X j i
variable {mode : Bool} {cl : Paint} {ι : Type} {b : Bench mode ι}
    {k n P : ι → ℕ} {X : ι → Grid}

theorem transpose (hn : b.FreeWord n) (hp : b.FreeWord P)
    (x : b.Now (tableTy cl) fun i => rows (n i) (P i) (X i)) :
    b.Moves (fun i => P i * (n i + 1)) (tableTy cl)
      (fun i => rows (P i) (n i) (flip (X i))) := by
  let f := FreeReads.scan b P
  let j (z : During P) := n z.i
  let g := FreeReads.scan (b.scan P) j
  have hs : (b.scan P).FreeWord j := hn.transfer f
  have col : (b.scan P).Moves j (wireTy cl)
      (fun z => Tape.tab (j z) (flip (X z.i) z.j)) := by
    refine arrayNow (t:=c cl) hs (fun z => flip (X z.i) z.j) ?_
    have row := Can.pick (t:=wireTy cl) (n:=fun z : During j => n z.i.i)
      (fun z i => Tape.tab (P z.i.i) (X z.i.i i)) (x.transfer (g.next f))
      Can.second During.hj
    exact Can.pick (t:=c cl) (n:=fun z : During j => P z.i.i)
      (fun z => X z.i.i z.j) row ((scanIndex hp).transfer g).toMoves (fun z => z.i.hj)
  refine (arrayM (t:=wireTy cl) (u:=fun i _ => n i) hp
    (fun i j => Tape.tab (n i) (flip (X i) j)) col).mono ?_
  intro i
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

private theorem one (h : b.FreeWord k) (cap : Small b.size fun i => 2^k i)
    {u : ι → ℕ → ℂ}
    (x : b.Now (wireTy cl) fun i => Tape.tab (2^k i) (u i)) :
    b.Moves (fun i => (Head.cube (k i)).price) (wireTy cl)
      (fun i => Tape.tab (2^k i) ((Head.cube (k i)).act (u i))) := by
  let J (i : ι) := ((k i,0),u i)
  have r := (Fixed.PilotAdjacency.ordinaryFirst mode cl).reindex J
  have input := (h.toMoves.pair (Can.wc 0)).pair x
  have out := input.anyCost.then_do (r.ambient cap)
  refine (out.mono (W':=fun i => (Head.cube (k i)).price) (fun i => le_of_eq (Nat.mul_comm (2^k i) ((Y (k i))^46)))).congr ?_
  intro i
  exact congrArg (Tape.tab (2^k i)) (funext fun t =>
    Fixed.PilotAdjacency.cube_apply (k i) (u i) t)

theorem cube (hk : b.FreeWord k) (hn : b.FreeWord n) (hp : b.FreeWord P)
    (e : ∀ i, n i = 2^k i)
    (x : b.Now (tableTy cl) fun i => rows (n i) (P i) (X i)) :
    b.Moves (fun i => (Head.cube (k i)).price * (P i+1)) (tableTy cl)
      (fun i => rows (n i) (P i) (action (.cube (k i)) (X i))) := by
  have eq : n = fun i => 2^k i := funext e
  subst n
  let a i := 2^k i
  let W i := (Head.cube (k i)).price
  let cost i := W i * (P i + 1)
  have lo (i : ι) : a i ≤ W i := Head.outputs_le (.cube (k i))
  have hi (i : ι) : 1 ≤ W i := Head.pos (.cube (k i))
  have pass := transpose hn hp x
  have charge : Dom cost (fun i => P i * (a i + 1)) := by
    refine ⟨2,fun i => ?_⟩
    have q := Nat.mul_le_mul_left (P i) (Nat.add_le_add (lo i) (hi i))
    rw [Nat.mul_add _ (W i),Nat.mul_comm (P i) (W i)] at q
    unfold cost
    dsimp only
    rw [Nat.mul_succ (W i)]
    omega
  let y i := rows (P i) (a i) (flip (X i))
  let t := b.extend (tableTy cl) y
  let f := FreeReads.extend (t:=tableTy cl) b y
  have p : t.FreeWord P := hp.transfer f
  have width : t.FreeWord k := hk.transfer f
  let g := FreeReads.scan t P
  let u (z : During P) := flip (X z.i) z.j
  have old := Can.pick (t:=wireTy cl) (n:=fun z : During P => P z.i)
    (fun z j => Tape.tab (a z.i) (flip (X z.i) j))
    ((newestMoves (W:=0) (t:=tableTy cl) b y).transfer g) Can.second During.hj
  have applied := one (u:=u) (width.transfer g)
    (hn.small.reindex (During.i (n:=P))) old
  let Z i := action (.cube (k i)) (X i)
  let z i := rows (P i) (a i) (flip (Z i))
  have cols : t.Moves cost (tableTy cl) z := by
    refine (arrayM (t:=wireTy cl) (u:=fun i _ => W i) p
      (fun i j => Tape.tab (a i) (flip (Z i) j)) applied).weaken ?_
    refine ⟨2,fun i => ?_⟩
    dsimp only
    rw [Bill.constant,Nat.mul_comm (P i)]
    have q := Nat.le_mul_of_pos_left (P i) (hi i)
    unfold cost
    rw [Nat.mul_succ (W i)]
    omega
  let g := FreeReads.extend (t:=tableTy cl) t z
  have back := transpose (X:=fun i => flip (Z i)) (p.transfer g)
    ((hn.transfer f).transfer g) (newestMoves (t:=tableTy cl) t z)
  exact (pass.weaken charge).bind (cols.bind
    (back.mono fun i => Nat.mul_le_mul_right _ (lo i)))
end
end Sharp.Uniform

/-! # The table of materialized outputs

Each entry of the outer tape is a table of wires. Entry zero is the
input table. Entry `i+1` holds the wires emitted by instruction `i`.
Looking up a missing row supplies zero on every column.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Walsh.BatchGates (tableTy)
open Sharp.Ram (Grid rows Table)
noncomputable section
set_option maxHeartbeats 750000

abbrev Memory := Tape Table
abbrev memoryTy (cl : Paint) := a (tableTy cl)
abbrev addressTy := p w w
abbrev Address := ℕ × ℕ

def Ref.address {n : ℕ} : Ref (Fin n) → Address
  | .blank => (0,n)
  | .input x => (0,x)
  | .out i r => (i+1,r)

def lookup (T : Memory) (r : Address) (j : ℕ) : ℂ :=
  (((T.look r.1 (Tape.empty _)).look r.2 (Tape.empty _)).look j 0)

def put (T : Memory) (A : Table) : Memory :=
  Tape.tab (T.len+1) fun i => if i < T.len then T.look i (Tape.empty _) else A

def cropped (n : ℕ) (X : Grid) (r j : ℕ) := if r < n then X r j else 0
variable {n l : ℕ}

namespace Plan
variable (q : Plan (Fin n) (Fin l)) (P : ℕ) (X : Grid)

def values (t : ℕ) (x : Ref (Fin n)) (j : ℕ) := q.value (fun r => X r j) t x
def args (t : ℕ) : Grid := fun r => q.values X t ((q.box t).src r)
def fresh (t : ℕ) := rows (q.box t).head.outputs P (action (q.box t).head (q.args X t))
def state : ℕ → Memory
  | 0 => Tape.tab 1 fun _ => rows n P X
  | i+1 => put (state i) (q.fresh P X i)

@[simp] theorem state_len (t : ℕ) : (q.state P X t).len = t+1 := by
  induction t with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

private theorem read_rows (d : ℕ) (Y : Grid) (r j : ℕ) (h : j < P) :
    ((rows d P Y).look r (Tape.empty _)).look j 0 = cropped d Y r j := by
  unfold rows cropped
  rw [Tape.look_tab]
  split
  next => exact (Tape.look_tab ..).trans (ite_eq_left h)
  next => simp [Tape.empty,Tape.look]

theorem fetch (t : ℕ) (r : Ref (Fin n)) (j : ℕ) (hj : j < P) :
    lookup (q.state P X t) r.address j = q.values X t r j := by
  induction t with
  | zero =>
    cases r with
    | blank =>
      rw [lookup,state,Ref.address,Tape.look_tab]
      simp [read_rows P _ _ _ _ hj,cropped,values]
    | input x =>
      rw [lookup,state,Ref.address,Tape.look_tab]
      simp [read_rows P _ _ _ _ hj,cropped,values]
    | out i b =>
      rw [lookup,state,Ref.address,Tape.look_tab]
      simp [values,value,Tape.empty,Tape.look]
  | succ i ih =>
    rw [lookup,state,put,q.state_len,Tape.look_tab]
    by_cases old : r.address.1 < i+1
    · have live : r.live i := by
        cases r with
        | out t b => exact Nat.lt_of_succ_lt_succ old
        | _ => trivial
      rw [ite_eq_left (Nat.lt_succ_of_lt old),ite_eq_left old]
      rw [values,keep _ _ (Nat.le_succ i) live]
      exact ih
    · cases r with
      | blank => exact False.elim (old (Nat.succ_pos _))
      | input x => exact False.elim (old (Nat.succ_pos _))
      | out t b =>
        change ¬ (t+1 < i+1) at old
        by_cases e : t=i
        · subst t
          rw [Ref.address,ite_eq_left (Nat.lt_succ_self (i+1)),ite_eq_right old]
          rw [fresh,read_rows P _ _ _ _ hj,values,value,Box.write,ite_eq_left rfl]
          rfl
        · rw [Ref.address,ite_eq_right (by dsimp;omega),values,value,Box.write,ite_eq_right e]
          rw [lookup,Ref.address] at ih
          have out : ¬ (t+1 < (q.state P X i).len) := by rw [state_len]; exact old
          have miss : (q.state P X i).look (t+1) (Tape.empty _) = Tape.empty _ := by rw [Tape.look,dite_eq_right out]
          dsimp only at ih
          rw [miss] at ih
          exact ih
end Plan
end
end Sharp.Uniform

/-! # Reading arbitrary older output wires and retaining a new table -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows Table)
noncomputable section
set_option maxHeartbeats 700000
variable {mode : Bool} {cl : Paint} {ι : Type} {b : Bench mode ι}
    {P n : ι → ℕ} {X : ι → Grid} {src : ι → ℕ → Address} {T : ι → Memory}

theorem gather (hp : b.FreeWord P) (sn : Small b.size n)
    (h : b.Now (memoryTy cl) T)
    (map : b.Now (a addressTy) fun i => Tape.tab (n i) (src i))
    (eq : ∀ i r, r < n i → ∀ j, j < P i → lookup (T i) (src i r) j = X i r j) :
    b.Moves (fun i => n i*(P i+1)) (tableTy cl) (fun i => rows (n i) (P i) (X i)) := by
  have hn : b.FreeWord n := ⟨(map.len sn).toPoly _, sn⟩
  let f := FreeReads.scan b n
  let j (z : During n) := P z.i
  let g := FreeReads.scan (b.scan n) j
  have hs : (b.scan n).FreeWord j := hp.transfer f
  have wire := Can.pick (t:=addressTy) (n:=fun z : During n => n z.i)
    (fun z => src z.i) (map.transfer f) Can.second During.hj
  have entry : (b.scan n).Now (wireTy cl)
      (fun z => ((T z.i).look (src z.i z.j).1 (Tape.empty _)).look
        (src z.i z.j).2 (Tape.empty _)) :=
    ((h.transfer f).look wire.fst).look wire.snd
  have line : (b.scan n).Moves j (wireTy cl) (fun z => Tape.tab (j z) (X z.i z.j)) := by
    refine arrayNow (t:=c cl) hs (fun z => X z.i z.j) ?_
    exact ((entry.transfer g).look Can.second).congr
      (fun z => eq _ _ z.i.hj _ z.hj)
  refine (arrayM (t:=wireTy cl) (u:=fun i _ => P i) hn
    (fun i r => Tape.tab (P i) (X i r)) line).mono ?_
  intro i
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

theorem putMoves {W : ι → ℕ} {Y : ι → Table}
    (h : b.Now (memoryTy cl) T) (s : Small b.size fun i => (T i).len)
    (y : b.Moves W (tableTy cl) Y)
    (l : ∀ i, (T i).len+1 ≤ W i) :
    b.Moves W (memoryTy cl) (fun i => put (T i) (Y i)) := by
  let f := FreeReads.extend (t:=tableTy cl) b Y
  have x := h.transfer f
  have t : (b.extend (tableTy cl) Y).FreeWord (fun i => (T i).len) :=
    ⟨(x.len s).toPoly _,s⟩
  let count := fun i => (T i).len + 1
  have u : (b.extend (tableTy cl) Y).FreeWord count := t.add (.wc 1)
  let g := FreeReads.scan (b.extend (tableTy cl) Y) count
  refine y.bind ((arrayNow (t:=tableTy cl) u
    (fun i j => if j < (T i).len then (T i).look j (Tape.empty _) else Y i) ?_).mono l)
  have idx := scanIndex u
  have test := idx.toMoves.wlt (t.transfer g).toMoves
  have read := (x.transfer g).look idx.toMoves
  have newest := (newestMoves (W:=0) (t:=tableTy cl) b Y).transfer g
  refine (test.branch newest read).congr ?_
  intro z
  simp only [Ty.pad]
  split <;> simp_all
end
end Sharp.Uniform

/-! # Reading an instruction header and dispatching a whole batch -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows Runs Request)
noncomputable section
set_option maxHeartbeats 170000

abbrev headerTy := p (p w w) (p w (p sc sc))
def Head.header : Head → (ℕ × ℕ) × ℕ × ℂ × ℂ
  | .linear u v => ((0,0), 0, u, v)
  | .walsh k => ((1,0), k, 0, 0)
  | .cube k => ((1,1), k, 0, 0)

def permitted (ok : ℕ → ℕ → Prop) (P : ℕ) : Head → Prop
  | .walsh k => 0 < P ∧ ok k P
  | _ => True

abbrev invokeTy (cl : Paint) := p w (p headerTy (tableTy cl))

def Invoke {ι : Type} (mode : Bool) (cl : Paint) (h : ι → Head) (P : ι → ℕ) (X : ι → Grid) :=
  Can mode (fun i => (h i).price * (P i+1)) (invokeTy cl) (tableTy cl)
    (fun i => (P i,(h i).header,rows (h i).inputs (P i) (X i)))
    (fun i => rows (h i).outputs (P i) (action (h i) (X i)))
    (fun i => (h i).price * (P i+1))

namespace Invoke
variable {ι : Type} {mode : Bool} {cl : Paint} {ok : ℕ → ℕ → Prop}
variable (mode : Bool) (cl : Paint) (P : ι → ℕ) (X : ι → Grid)

theorem linear (c d : ι → ℂ) :
    Invoke mode cl (fun i => .linear (c i) (d i)) P X := by
  let h i := Head.linear (c i) (d i)
  let w i := (h i).price * (P i+1)
  let b : Bench mode ι := ⟨w,invokeTy cl,
    fun i => (P i,(h i).header,rows 2 (P i) (X i))⟩
  have hp : b.FreeWord P := ⟨Can.first, (Small.self _).mono fun i => by
    change P i ≤ 1 * (P i+1)
    omega⟩
  have x : b.Now (tableTy cl) (fun i => rows 2 (P i) (X i)) := Can.second.snd
  have first := Can.pick (t:=wireTy cl) (n:=fun _ : ι => 2)
    (fun i r => Tape.tab (P i) (X i r)) x (Can.wc 0) (fun _ => by decide)
  have second := Can.pick (t:=wireTy cl) (n:=fun _ : ι => 2)
    (fun i r => Tape.tab (P i) (X i r)) x (Can.wc 1) (fun _ => by decide)
  have add : b.Moves P (wireTy cl) (fun i => Tape.tab (P i) (action (h i) (X i) 0)) :=
    Walsh.BatchGates.linearWire (u:=fun i => X i 0) (v:=fun i => X i 1)
      (a₁:=c) (a₂:=d) hp.toMoves hp.small first second Can.second.fst.snd.snd.fst
        Can.second.fst.snd.snd.snd
  have one : b.FreeWord (fun _ => 1) := WordIn.wc 1
  refine (arrayM (t:=wireTy cl) (u:=fun i _ => P i) one
    (fun i _ => Tape.tab (P i) (action (h i) (X i) 0))
    (add.transfer (.scan _ _))).mono ?_
  intro i
  change 1 + Bill.total (fun _ => P i) 1 ≤ 1*(P i+1)
  simp [Bill.constant,add_comm]

theorem cube (k : ι → ℕ) :
    Invoke mode cl (fun i => .cube (k i)) P X := by
  let h i := Head.cube (k i)
  let w i := (h i).price * (P i+1)
  let b : Bench mode ι := ⟨w,invokeTy cl,
    fun i => (P i,(h i).header,rows (2^k i) (P i) (X i))⟩
  have pn : Small b.size (fun i => 2^k i) := (Small.self _).mono fun i =>
    (h i).outputs_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hp : b.FreeWord P := ⟨Can.first, (Small.self _).mono fun i =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (h i).pos)⟩
  have hs : b.FreeWord k := ⟨Can.second.fst.snd.fst,pn.mono fun _ => Nat.lt_two_pow_self.le⟩
  have x : b.Now (tableTy cl) (fun i => rows (2^k i) (P i) (X i)) := Can.second.snd
  have hn : b.FreeWord (fun i => 2^k i) := ⟨(x.len pn).toPoly _,pn⟩
  exact Uniform.cube hs hn hp (fun _ => rfl) x
variable {mode cl}

theorem walsh (r : Runs mode cl ok) (k : ι → ℕ) (h : ∀ i, 0 < P i ∧ ok (k i) (P i)) :
    Invoke mode cl (fun i => .walsh (k i)) P X := by
  let f (i : ι) : Request ok := ⟨k i,P i,X i,(h i).1,(h i).2⟩
  exact ((Can.first.pair (Can.second.fst.snd.fst.pair Can.second.snd)).anyCost).then_do
    (Can.reindex r f)

theorem large (r : Runs mode cl ok) (H : ι → Head) (h : ∀ i, permitted ok (P i) (H i))
    (active : ∀ i, (H i).header.1.1 ≠ 0) : Invoke mode cl H P X := by
  unfold Invoke
  refine Can.testz Can.second.fst.fst.snd ?_ ?_
  · let J := {i : ι // (H i).header.1.2 = 0}
    let k (j : J) := (H j.val).header.2.1
    have e : (fun j : J => H j.val) = fun j => .walsh (k j) := by
      funext j
      have e := active j.val
      have t := j.property
      dsimp only [k]
      cases e0 : H j.val <;> simp_all [Head.header]
    change Invoke mode cl (fun j : J => H j.val) _ _
    rw [e]
    refine walsh _ _ r k ?_
    intro j
    have eq := congrFun e j
    simpa only [eq,permitted] using h j.val
  · let J := {i : ι // (H i).header.1.2 ≠ 0}
    let k (j : J) := (H j.val).header.2.1
    have e : (fun j : J => H j.val) = fun j => .cube (k j) := by
      funext j
      have t := j.property
      dsimp only [k]
      cases e0 : H j.val <;> simp_all [Head.header]
    change Invoke mode cl (fun j : J => H j.val) _ _
    rw [e]
    exact cube ..

theorem run (r : Runs mode cl ok) (H : ι → Head) (h : ∀ i, permitted ok (P i) (H i)) :
    Invoke mode cl H P X := by
  unfold Invoke
  refine Can.testz Can.second.fst.fst.fst ?_ ?_
  · let J := {i : ι // (H i).header.1.1 = 0}
    have e : (fun j : J => H j.val) = fun j =>
        .linear (H j.val).header.2.2.1 (H j.val).header.2.2.2 := by
      funext j
      have t := j.property
      cases e0 : H j.val <;> simp_all [Head.header]
    change Invoke mode cl (fun j : J => H j.val) _ _
    rw [e]
    exact linear ..
  · exact large _ _ r _ (fun j => h j.val) (fun j => j.property)
end Invoke
end
end Sharp.Uniform

/-! # Costed execution of a prepared array program

The program reads a table of instructions once. While processing one
instruction its inputs are gathered from the old state and the whole
new output array is computed on every column. Retaining this array
copies only pointers, even if the array itself has many entries.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Walsh.BatchGates (tableTy)
open Sharp.Ram (Grid rows Runs)
noncomputable section
set_option maxHeartbeats 900000

abbrev boxTy := p headerTy (a addressTy)
abbrev codeTy := p (a boxTy) (a addressTy)
abbrev inputTy (cl : Paint) := p w (p codeTy (tableTy cl))

def Box.code {n : ℕ} (z : Box (Fin n)) : boxTy.Cell :=
  (z.head.header,Tape.tab z.head.inputs (fun j => (z.src j).address))

def Plan.outputRefs {n l : ℕ} (q : Plan (Fin n) (Fin l)) (i : ℕ) :=
  if h : i < l then (q.read ⟨i,h⟩).address else (0,n)

def Plan.code {n l : ℕ} (q : Plan (Fin n) (Fin l)) : codeTy.Cell :=
  (Tape.tab q.length (fun i => (q.box i).code), Tape.tab l q.outputRefs)

def Plan.output {n l : ℕ} (q : Plan (Fin n) (Fin l)) (X : Grid) : Grid :=
  fun i j => if h : i < l then q.eval (fun r => X r j) ⟨i,h⟩ else 0

structure Trial (ok : ℕ → ℕ → Prop) where
  n : ℕ
  l : ℕ
  q : Plan (Fin n) (Fin l)
  P : ℕ
  X : Grid
  paid : q.price ≤ P
  can : ∀ t, t < q.length → permitted ok P (q.box t).head

namespace Trial
variable {mode : Bool} {cl : Paint} {ok : ℕ → ℕ → Prop}
variable (z : Trial ok)

def input := (z.P,z.q.code,rows z.n z.P z.X)
def output := rows z.l z.P (z.q.output z.X)
def work := (z.q.price+z.l+1)*(z.P+1)
def count := z.q.length
def register (i : ℕ) := z.q.state z.P z.X i
def step (i : ℕ) := (z.q.box i).head.price*(z.P+1)
def bench (mode : Bool) (cl : Paint) : Bench mode (Trial ok) := ⟨work,inputTy cl,input⟩

theorem low : z.q.price * (z.P+1) ≤ z.work :=
  Nat.mul_le_mul_right _ (by omega)
theorem smallP : Small (work (ok:=ok)) P := (Small.self _).mono fun z =>
  (Nat.le_succ z.P).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
theorem smallCount : Small (work (ok:=ok)) count :=
  smallP.mono fun z => z.q.count.trans z.paid
theorem smallL : Small (work (ok:=ok)) l := (Small.self _).mono fun z =>
  (Nat.le_add_left _ z.q.price).trans ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem initial (mode : Bool) (cl : Paint) :
    (bench (ok:=ok) mode cl).Now (memoryTy cl) (fun z => z.register 0) := by
  let b := bench (ok:=ok) mode cl
  have x : b.Now (tableTy cl) (fun z => rows z.n z.P z.X) := Can.second.snd
  have one : b.FreeWord (fun _ => 1) := WordIn.wc 1
  exact (arrayNow (t:=tableTy cl) one (fun z _ => rows z.n z.P z.X)
    (x.transfer (.scan b _))).weaken (Dom.const _ _)

abbrev Frame (ok : ℕ → ℕ → Prop) := During (count (ok:=ok))

theorem do_step (r : Runs mode cl ok) :
    ((bench mode cl).climbs count (memoryTy cl) (register (ok:=ok))).Moves
      (fun z => z.i.step z.j) (memoryTy cl) (fun z => z.i.register (z.j+1)) := by
  let b := bench (ok:=ok) mode cl
  let t := b.climbs count (memoryTy cl) register
  let H (z : Frame ok) := (z.i.q.box z.j).head
  let W (z : Frame ok) := z.i.step z.j
  let X (z : Frame ok) := z.i.q.args z.i.X z.j
  have len (z : Frame ok) : z.j+1 ≤ z.i.P := z.hj.trans_le (z.i.q.count.trans z.i.paid)
  have price (z : Frame ok) : (H z).price ≤ z.i.q.price := z.i.q.fee z.hj
  have hp : t.FreeWord (fun z => z.i.P) := ⟨Can.first.fst,smallP.reindex During.i⟩
  have inputs : Small t.size (fun z => (H z).inputs) :=
    (hp.small.mul (.const _ 2)).mono fun z => ((H z).inputs_le.trans
      (Nat.mul_le_mul_left _ ((price z).trans z.i.paid))).trans_eq (Nat.mul_comm ..)
  have cap : Small t.size W := (Small.self _).mono fun z =>
    (Nat.mul_le_mul_right _ (price z)).trans z.i.low
  have old : t.Now (memoryTy cl) (fun z => z.i.register z.j) := Can.second.snd
  have row := Can.pick (t:=boxTy) (n:=fun z : Frame ok => z.i.q.length)
    (fun z i => (z.i.q.box i).code) (show t.Now (a boxTy)
      (fun z => z.i.q.code.1) from Can.first.snd.fst.fst) Can.second.fst During.hj
  have fetch := gather (src:=fun z j => ((z.i.q.box z.j).src j).address)
    (X:=X) hp inputs old row.snd (fun z j _ l hl => z.i.q.fetch _ _ _ _ _ hl)
  have arg : t.Moves W (invokeTy cl)
      (fun z => (z.i.P,(H z).header,rows (H z).inputs z.i.P (X z))) := by
    have charge : Dom W (fun z => (H z).inputs * (z.i.P+1)) := by
      refine ⟨2,fun z => ?_⟩
      have g := Nat.mul_le_mul_right (z.i.P+1) (H z).inputs_le
      rw [Nat.mul_assoc] at g
      change (H z).inputs * (z.i.P+1)+1 ≤ 2*((H z).price * (z.i.P+1)+1)
      omega
    exact hp.toMoves.anyCost.pair (row.fst.anyCost.pair (fetch.weaken charge))
  have output : t.Moves W (tableTy cl) (fun z => z.i.q.fresh z.i.P z.i.X z.j) :=
    arg.then_do ((Invoke.run _ X r H (fun z => z.i.can z.j z.hj)).ambient cap)
  have sz : Small t.size (fun z => (z.i.register z.j).len) :=
    hp.small.mono fun z => by rw [register,Plan.state_len]; exact len z
  refine putMoves old sz output ?_
  intro z
  change (z.i.register z.j).len + 1 ≤ W z
  rw [register,Plan.state_len]
  exact (Nat.succ_le_succ (len z)).trans (Nat.le_mul_of_pos_left _ (H z).pos)

theorem invoice : Bill.total z.step z.count = z.q.price * (z.P+1) := by
  have b (m : ℕ) : Bill.total z.step m = ∑ i ∈ Finset.range m, z.step i := by
    induction m with
    | zero => simp [Bill.Prefix.start]
    | succ i ih => rw [Bill.Prefix.step,ih,Finset.sum_range_succ]
  rw [b,Plan.price,Finset.sum_mul]
  rfl

theorem solve (r : Runs mode cl ok) :
    (bench mode cl).Moves (work (ok:=ok)) (memoryTy cl) (fun z => z.register z.count) := by
  have seq : (bench mode cl).Now (a boxTy) (fun z : Trial ok => z.q.code.1) :=
    Can.second.fst.fst
  have n : (bench mode cl).FreeWord (count (ok:=ok)) :=
    ⟨(seq.len smallCount).toPoly _, smallCount⟩
  refine (repeatM (t:=memoryTy cl) (u:=step) n register (initial mode cl) (do_step r)).weaken ?_
  refine ⟨2, fun z => ?_⟩
  dsimp only
  rw [invoice]
  have a : z.count ≤ z.work := (z.q.count.trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans z.low
  have := z.low
  omega

theorem run (r : Runs mode cl ok) :
    Can mode (work (ok:=ok)) (inputTy cl) (tableTy cl) input output work := by
  let b := bench (ok:=ok) mode cl
  let u (z : Trial ok) := z.register z.count
  let t := b.extend (memoryTy cl) u
  have hp : t.FreeWord P := ⟨Can.first.fst,smallP⟩
  have now : t.Now (memoryTy cl) u := Can.second
  have refs : t.Now (a addressTy) (fun z => Tape.tab z.l z.q.outputRefs) :=
    Can.first.snd.fst.snd
  have grab := gather (X:=fun z => z.q.output z.X) hp smallL now refs
    (fun z i hi j hj => by
      rw [Plan.outputRefs,dite_eq_left hi,Plan.output,dite_eq_left hi]
      exact z.q.fetch _ _ _ _ _ hj)
  refine (solve r).bind (grab.mono ?_)
  intro z
  exact Nat.mul_le_mul_right _ (show z.l ≤ z.q.price+z.l+1 by omega)
end Trial
end
end Sharp.Uniform
