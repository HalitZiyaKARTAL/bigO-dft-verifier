import Submission.Sharp.UniformTrial

set_option autoImplicit false

set_option maxHeartbeats 650000

/-! # Uniform fallback at finitely many widths

The finite cutoff is part of the program. The number of columns can
still be arbitrary, and all permutations are charged.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows Request Runs inTy volume_ge)
noncomputable section

theorem small (K : ℕ) (mode : Bool) (cl : Paint) :
    Runs mode cl (fun m _ => m < K) := by
  let I := Request (fun m _ => m < K)
  let work : I → ℕ := Request.cost
  let n : I → ℕ := fun z => 2^z.m
  let P : I → ℕ := Request.P
  let m : I → ℕ := Request.m
  let X : I → Grid := Request.X
  let b : Bench mode I := ⟨work,inTy cl,Request.input⟩
  have program : Can mode (fun i : I × Line => work i.1) (p w (wireTy cl))
      (wireTy cl) (fun i => (m i.1,Tape.tab (n i.1) i.2))
      (fun i => Tape.tab (n i.1) (WHT.walshLine (m i.1) i.2)) 0 := by
    refine FiniteRows.run (bank:=Bank.closed work) (W:=0)
      WHT.walshLine (k:=m) (L:=K) (fun z => (show m z < K from z.fits).le) ?_
    intro i j _
    exact FiniteRows.sum (fun r hr => FiniteRows.chi _ _ _ (FiniteRows.read hr))
  have hm : b.FreeWord m :=
    ⟨Can.second.fst,Request.smallWidth.mono fun _ => Nat.lt_two_pow_self.le⟩
  have hp : b.FreeWord P := ⟨Can.first, Request.smallLanes⟩
  have grid : b.Now (tableTy cl) (fun z => rows (n z) (P z) (X z)) := Can.second.snd
  have hn : b.FreeWord n := ⟨(grid.len Request.smallWidth).toPoly _,Request.smallWidth⟩
  let col i j r := X i r j
  let A i := rows (P i) (n i) (col i)
  let q := b.extend (tableTy cl) A
  let e := FreeReads.extend b (t:=tableTy cl) A
  have first := BatchChild.transpose hn hp X grid
  have line : (q.scan P).Now (wireTy cl) (fun z => Tape.tab (n z.i)
      (WHT.walshLine (m z.i) (col z.i z.j))) := by
    have input := scanNow (t:=wireTy cl) (n:=P) (x:=fun i j => Tape.tab (n i) (col i j))
      (newestMoves (t:=tableTy cl) b A)
    exact ((hm.transfer ((FreeReads.scan q P).next e)).toMoves.pair input).then_do
      (Can.reindex program (fun z : During P => (z.i,col z.i z.j)))
  let Y i j := WHT.walshLine (m i) (col i j)
  let B i := rows (P i) (n i) (Y i)
  have calls : q.Moves P (tableTy cl) B :=
    arrayNow (t:=wireTy cl) (hp.transfer e) (fun i j => Tape.tab (n i) (Y i j)) line
  let f := (FreeReads.extend q (t:=tableTy cl) B).next e
  have last := BatchChild.transpose (hp.transfer f) (hn.transfer f) Y
    (newestMoves (t:=tableTy cl) q B)
  refine (first.save (calls.save last)).weaken ⟨5,?_⟩
  intro i
  change P i + P i*n i + (P i + (n i+n i*P i)) + 1 ≤ 5*(work i+1)
  have width : n i ≤ work i := i.width
  have lanes : P i ≤ work i := i.lanes
  have area : n i * P i ≤ work i := Nat.mul_le_mul (volume_ge (m i)) (Nat.le_succ _)
  rw [Nat.mul_comm (P i)]
  omega
end
end Sharp.Uniform

/-! # Regrouping columns for an instruction array

One instruction array may implement any positive number of independent
copies of the same map. The number of supplied columns need not be a
multiple of the number of copies. In the partially occupied block, all
missing columns read as zero. -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows Table sample)
noncomputable section
variable {ι : Type} {mode : Bool} {cl : Paint} {b : Bench mode ι}
  {n J P : ι → ℕ} {x : ι → Table}

def regroup (J : ℕ) (x : Table) : Grid :=
  fun i j => sample x (i / J) (i%J + J*j)

def separate (J : ℕ) (x : Table) : Grid :=
  fun i j => sample x (j%J + J*i) (j / J)

theorem merge (hn : b.FreeWord n) (hJ : b.FreeWord J) (hP : b.FreeWord P)
    (hx : b.Now (tableTy cl) x) :
    b.Moves (fun i => n i * (P i+1)) (tableTy cl)
      (fun i => rows (n i) (P i) (regroup (J i) (x i))) := by
  let a := FreeReads.scan b n
  let L (z : During n) := P z.i
  let d := FreeReads.scan (b.scan n) L
  have width : (b.scan n).FreeWord L := hP.transfer a
  have row : (b.scan n).Now (wireTy cl) (fun z => (x z.i).look (z.j / J z.i) (Tape.empty _)) :=
    (hx.transfer a).look ((scanIndex hn).div (hJ.transfer a)).toMoves
  have offset := (scanIndex hn).residue (hJ.transfer a)
  have index := (offset.transfer d).add ((hJ.transfer (d.next a)).mul (scanIndex width))
  have cells : (b.scan n).Moves L (wireTy cl)
      (fun z => Tape.tab (L z) (regroup (J z.i) (x z.i) z.j)) :=
    arrayNow (t:=c cl) width (fun z => regroup (J z.i) (x z.i) z.j)
      ((row.transfer d).look index.toMoves)
  refine (arrayM (t:=wireTy cl) (u:=fun k _ => P k) hn
    (fun k i => Tape.tab (P k) (regroup (J k) (x k) i)) cells).mono ?_
  intro k
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

theorem splitBack (hn : b.FreeWord n) (hJ : b.FreeWord J) (hP : b.FreeWord P)
    (hx : b.Now (tableTy cl) x) :
    b.Moves (fun i => n i * (P i+1)) (tableTy cl)
      (fun i => rows (n i) (P i) (separate (J i) (x i))) := by
  let a := FreeReads.scan b n
  let L (z : During n) := P z.i
  let d := FreeReads.scan (b.scan n) L
  have width : (b.scan n).FreeWord L := hP.transfer a
  have offset := (hJ.transfer a).mul (scanIndex hn)
  have ix := scanIndex width
  have size := hJ.transfer (d.next a)
  have addr := (ix.residue size).add (offset.transfer d)
  have row : ((b.scan n).scan L).Now (wireTy cl) (fun z =>
      (x z.i.i).look (z.j%J z.i.i + J z.i.i*z.i.j) (Tape.empty _)) :=
    (hx.transfer (d.next a)).look addr.toMoves
  have cells : (b.scan n).Moves L (wireTy cl)
      (fun z => Tape.tab (L z) (separate (J z.i) (x z.i) z.j)) :=
    arrayNow (t:=c cl) width (fun z => separate (J z.i) (x z.i) z.j)
      (row.look (ix.div size).toMoves)
  refine (arrayM (t:=wireTy cl) (u:=fun k _ => P k) hn
    (fun k i => Tape.tab (P k) (separate (J k) (x k) i)) cells).mono ?_
  intro k
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

theorem sample_rows {n P i j : ℕ} (X : Grid) (hi : i < n) (hj : j < P) :
    sample (rows n P X) i j = X i j := by
  simp only [sample,rows,Tape.look_tab,ite_eq_left hi,ite_eq_left hj]

theorem joint {J n t i : ℕ} (ht : t < J) (hi : i < n) : t + J*i < n*J := by
  have h := Nat.mul_le_mul_left J hi
  rw [Nat.mul_succ,Nat.mul_comm J n] at h
  omega

theorem rows_ext {n P : ℕ} {X Y : Grid} (h : ∀ i, i < n → ∀ j, j < P → X i j = Y i j) :
    rows n P X = rows n P Y := by
  simp only [rows,Tape.tab]
  congr 1
  funext i
  congr 1
  funext j
  exact h _ i.isLt _ j.isLt
end
end Sharp.Uniform
