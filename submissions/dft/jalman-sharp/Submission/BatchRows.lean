prelude
import Submission.GroupPrefix

/-!
# Batched linear operations on row-major arrays

These programs use the RAM and tape interface from Halit Ziya KARTAL's
Logception3 (PR 450). Each wire is a row with one entry per column.
-/

namespace Walsh.BatchGates
open OAI.PowerSaving RAM Ty

abbrev wireTy (cl : Paint) := a (c cl)
abbrev tableTy (cl : Paint) := a (wireTy cl)

variable [F : Scalar]
variable {ι : Type} {mode : Bool} {cl : Paint} {B : ι → Nat}
  {t : Ty} {x : ι → t.Cell}

/-- Form one whole wire using two already accessible wires and scalars. -/
theorem linearWire {P : ι → Nat} {u v : ι → Nat → F.A} {a₁ a₂ : ι → F.A}
    (count : Can mode B t w x P (fun _ => 0)) (small : Small B P)
    (left : Can mode B t (wireTy cl) x (fun i => Tape.tab (P i) (u i)) (fun _ => 0))
    (right : Can mode B t (wireTy cl) x (fun i => Tape.tab (P i) (v i)) (fun _ => 0))
    (a : Can mode B t sc x a₁ (fun _ => 0)) (b : Can mode B t sc x a₂ (fun _ => 0)) :
    Can mode B t (wireTy cl) x (fun i => Tape.tab (P i)
      fun j => F.add (F.mul (a₁ i) (u i j)) (F.mul (a₂ i) (v i j))) P := by
  refine Can.mono (Can.tab (t := c cl) (uB := fun _ _ => 0) count ?_ small) ?_
  · let project := During.i (n := P)
    have read : Can mode (fun d : During P => B d.i) (p t w) t
        (fun d => (x d.i, d.j)) (fun d => x d.i) (fun _ => 0) := Can.first
    have l := Can.pick (t := c cl) (n := fun d : During P => P d.i) (fun d => u d.i)
      (read.then_do (left.reindex project)) Can.second During.hj
    have r := Can.pick (t := c cl) (n := fun d : During P => P d.i) (fun d => v d.i)
      (read.then_do (right.reindex project)) Can.second During.hj
    exact ((read.then_do (a.reindex project)).mul l).add ((read.then_do (b.reindex project)).mul r)
  · intro i
    simp

end Walsh.BatchGates

namespace Pro9.B10.Q64.BatchChild
open OAI.PowerSaving RAM Bench Ty
universe u

variable [F : Venue] {ι : Type u} {m : Bool} {b : Bench m ι}
  {n P : ι → Nat} {cl : Paint}

/-- Row-major array with n rows and P columns. -/
def rows (n P : Nat) (X : Nat → Nat → F.K) :=
  Tape.tab n (fun r => Tape.tab P (X r))

/-- Read each source entry with two bounded lookups, then tabulate the
new rows. The first P units cover the outer array even when n is zero. -/
theorem transpose (hn : b.FreeWord n) (hp : b.FreeWord P)
    (X : ι → Nat → Nat → F.K)
    (hx : b.Now (a (bundle cl)) (fun i => rows (n i) (P i) (X i))) :
    b.Moves (fun i => P i + P i * n i) (a (bundle cl))
      (fun i => rows (P i) (n i) (fun j r => X i r j)) := by
  let fs := FreeReads.scan b P
  let hs := hn.transfer fs
  have cell : (b.scan P).Moves (fun d => n d.i) (bundle cl)
      (fun d => Tape.tab (n d.i) (fun r => X d.i r d.j)) := by
    refine arrayNow (t := c cl) hs (fun d r => X d.i r d.j) ?_
    have row := scanNow (t := bundle cl) (n := fun d : During P => n d.i)
      (x := fun d r => Tape.tab (P d.i) (X d.i r)) (hx.transfer fs)
    exact Can.pick (ι := During (fun d : During P => n d.i)) (t := c cl) (n := fun d => P d.i.i)
      (fun d => X d.i.i d.j) row Can.first.snd (fun d => d.i.hj)
  exact (arrayM (t := bundle cl) (u := fun i _ => n i) hp
    (fun i j => Tape.tab (n i) (fun r => X i r j)) cell).mono fun i => by
      rw [Bill.constant]
      exact Nat.le_refl _
end Pro9.B10.Q64.BatchChild
