import Submission.Sharp.RamWords
import Submission.BatchRows

/-! # Uniform Walsh calls on rows of simultaneous inputs

A request carries the width and column count along with all input wires.
The cost includes a charge for every row, even at a single column.
-/
set_option autoImplicit false
namespace Pro9.B10.Q64.Compact
/-- Charge each entry one plus the integer square root of the width.
    The extra unit covers rounding and makes even width zero positive. -/
def volume (h : Nat) := 2^h * (h.sqrt + 1)
end Pro9.B10.Q64.Compact

namespace Sharp.Ram
open OAI.PowerSaving RAM Bench Ty
open Pro9.B10.Q64.Compact (volume)
open Walsh.BatchGates (tableTy wireTy)

noncomputable section

abbrev Grid := ℕ → ℕ → ℂ

def applyWalsh (m : ℕ) (X : Grid) : Grid :=
  fun r j => WHT.walshLine m (fun k => X k j) r

def rows (n P : ℕ) (X : Grid) := Tape.tab n (fun r => Tape.tab P (X r))

abbrev Table := Tape (Tape ℂ)

def sample (x : Table) : Grid :=
  fun i j => (x.look i (Tape.empty _)).look j 0

theorem volume_ge (m : ℕ) : 2^m ≤ volume m :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem volume_pos (m : ℕ) : 0 < volume m :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos m) (volume_ge m)

/-- A batch carries independent columns with a shared natural-number header. -/
structure Request (ok : ℕ → ℕ → Prop) where
  m : ℕ
  P : ℕ
  X : Grid
  pos : 0 < P
  fits : ok m P

namespace Request
variable {ok : ℕ → ℕ → Prop}

def cost (q : Request ok) := volume q.m * (q.P+1)

def input (q : Request ok) := (q.P, q.m, rows (2^q.m) q.P q.X)
def output (q : Request ok) := rows (2^q.m) q.P (applyWalsh q.m q.X)

theorem vol (q : Request ok) : volume q.m ≤ q.cost :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem width (q : Request ok) : 2^q.m ≤ q.cost := (volume_ge q.m).trans q.vol

theorem lanes (q : Request ok) : q.P ≤ q.cost :=
  (Nat.le_succ q.P).trans (Nat.le_mul_of_pos_left _ (volume_pos _))

theorem smallWidth : Small (cost (ok:=ok)) (fun q => 2^q.m) :=
  (Small.self _).mono width

theorem smallLanes : Small (cost (ok:=ok)) P :=
  (Small.self _).mono lanes

end Request

abbrev inTy (cl : Paint) := p w (p w (tableTy cl))

def Runs (mode : Bool) (cl : Paint) (ok : ℕ → ℕ → Prop) : Prop :=
  Can mode (Request.cost (ok:=ok)) (inTy cl) (tableTy cl)
    Request.input Request.output Request.cost

/-! ## Packing and unpacking consecutive blocks -/
variable {mode : Bool} {cl : Paint} {ι : Type} {b : Bench mode ι}
    {n P L : ι → ℕ}

def blocks (n : ℕ) (X : ℕ → ℂ) : Grid := fun r j => X (r+n*j)

theorem pack (hn : b.FreeWord n) (hp : b.FreeWord P) (size : ∀ k, L k = n k * P k)
    (X : ι → ℕ → ℂ) (read : b.Now (wireTy cl) fun k => Tape.tab (L k) (X k)) :
    b.Moves (fun k => n k*(P k+1)) (tableTy cl)
      (fun k => rows (n k) (P k) (blocks (n k) (X k))) := by
  let s := FreeReads.scan b n
  let p' (z : During n) := P z.i
  let t := FreeReads.scan (b.scan n) p'
  have len : (b.scan n).FreeWord p' := hp.transfer s
  have one : (b.scan n).Moves p' (wireTy cl) (fun z =>
      Tape.tab (p' z) (blocks (n z.i) (X z.i) z.j)) := by
    refine arrayNow (t:=c cl) len (fun z => blocks (n z.i) (X z.i) z.j) ?_
    have root := read.transfer (t.next s)
    have addr := ((scanIndex hn).transfer t).add
      ((hn.transfer (t.next s)).mul (scanIndex len))
    refine Can.pick (t:=c cl) (n:=fun z : During p' => L z.i.i)
      (fun z => X z.i.i) root addr.toMoves ?_
    intro z
    rw [size]
    have a : z.j < P z.i.i := z.hj
    have c := Nat.mul_le_mul_left (n z.i.i) a
    rw [Nat.mul_succ] at c
    have := z.i.hj
    omega
  refine (arrayM (t:=wireTy cl) (u:=fun k _ => P k) hn
    (fun k i => Tape.tab (P k) (blocks (n k) (X k) i)) one).mono ?_
  intro k
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

theorem unpack (hl : b.FreeWord L) (hp : b.FreeWord P) (pos : ∀ k, 0 < P k)
    (size : ∀ k, L k = n k * P k) (X : ι → Grid)
    (read : b.Now (tableTy cl) fun k => rows (n k) (P k) (X k)) :
    b.Moves L (wireTy cl)
      (fun k => Tape.tab (L k) (fun i => X k (i/P k) (i%P k))) := by
  refine arrayNow (t:=c cl) hl (fun k i => X k (i/P k) (i%P k)) ?_
  let a := FreeReads.scan b L
  have r := (scanIndex hl).div (hp.transfer a)
  have j := (scanIndex hl).residue (hp.transfer a)
  have inside (z : During L) : z.j / P z.i < n z.i :=
    (Nat.div_lt_iff_lt_mul (pos _)).mpr ((size _).symm ▸ z.hj)
  have row := Can.pick (t:=wireTy cl) (n:=fun z : During L => n z.i)
    (fun z i => Tape.tab (P z.i) (X z.i i)) (read.transfer a) r.toMoves inside
  exact Can.pick (t:=c cl) (n:=fun z : During L => P z.i)
    (fun z => X z.i (z.j/P z.i)) row j.toMoves (fun z => Nat.mod_lt _ (pos _))

end
end Sharp.Ram
