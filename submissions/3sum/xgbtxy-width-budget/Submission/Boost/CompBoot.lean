/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompSim
import Submission.Boost.CompRep

namespace Boost.RAM
open EndStatement

variable {B W pc κ n k : ℕ} {P : List Instr} {m : Memory W}

def initial (B : ℕ) (u : Input κ) : State where
  mem := fun j => ((u.n : ℤ) :: List.ofFn u.x).getD j 0
  reg := fun r => if r = 0 then 1 else 0
  hp := B+1

theorem initial_good (u : Input κ) (hB : u.n ≤ B) : Good u.n (fun _ => False) (initial B u) := by
  refine ⟨Nat.succ_pos _,rfl,?_,fun _ h => h.elim⟩
  intro a ha
  change B+1 ≤ a at ha
  cases a with
  | zero => omega
  | succ j =>
    change ((u.n : ℤ) :: List.ofFn u.x).getD (j+1) 0 = 0
    rw [List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_neg (by omega)]; rfl

theorem initial_rep (u : Input κ) (B : ℕ) :
    Rep B (fun _ => False) (initial B u) ((initial B u).reg 0) u.env := by
  change Rep _ _ _ ((1 : ℕ) : ℤ) _
  refine .arr (by change 1+B ≤ B+1; omega) (fun _ _ h => h.elim) ?_
  intro j _
  change Rep _ _ _ (((u.n : ℤ) :: List.ofFn u.x).getD (1+j) 0)
    (if h : j < u.n then .num (u.x ⟨j,h⟩) else .num 0)
  rw [Nat.add_comm 1,List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> exact .num _

def power : ℕ → List Instr
  | 0 => []
  | k+1 => [.mul (-3) (-3) (-4)] ++ power k

@[simp] theorem power_length (k) : (power k).length = k := by
  induction k <;> simp_all [power]

theorem power_run (a : At P pc (power k)) (hm : m (-4) = BitVec.ofInt W n) (x : ℕ) :
    Steps P pc (wr m (-3) (BitVec.ofInt W x)) (pc+k)
      (wr m (-3) (BitVec.ofInt W (x*n^k : ℕ))) k := by
  induction k generalizing pc x with
  | zero => simp only [Nat.pow_zero,Nat.mul_one]; exact Steps.refl ..
  | succ k ih =>
    rw [power] at a
    have h : Steps P pc (wr m (-3) (BitVec.ofInt W x)) (pc+1)
        (wr m (-3) (BitVec.ofInt W (x*n : ℕ))) 1 := by
      apply Steps.one; intro fuel
      rw [exec,a.left.get,Int.natCast_mul, BitVec.ofInt_mul]
      change exec P fuel (pc+1) (wr (wr m (-3) _) (-3) (BitVec.ofInt W x * m (-4))) = _
      rw [hm]
      congr 1
      funext j; by_cases hj : j = -3 <;> simp [wr,hj]
    have h' := h.trans (ih a.right (x*n))
    rw [Nat.pow_succ', ← Nat.mul_assoc, show pc+(k+1) = pc+1+k by omega]
    exact h'.mono (by omega)

def boot (k : ℕ) : List Instr :=
  [.one (-5)] ++ ([.sub (-1) (-2) (-5)] ++ ([.add (-4) 0 (-5)] ++
  ([.add (-4) (-4) (-5)] ++ ([.one (-3)] ++ (power k ++ [.add (-4) (-3) (-5)])))))

@[simp] theorem boot_length (k : ℕ) : (boot k).length = k+6 := by
  simp [boot]

def raw (W : ℕ) (u : Input κ) := loadWords W ((u.n : ℤ) :: List.ofFn u.x)

def seed (W : ℕ) (u : Input κ) := wr (wr (raw W u) (-5) 1) (-1) (BitVec.ofInt W (-1))

def baseMem (W : ℕ) (u : Input κ) := wr (seed W u) (-4) (BitVec.ofInt W (u.n+2 : ℕ))

theorem seed_run (u : Input κ) (W : ℕ) (a : At P 0 (boot k)) :
    Steps P 0 (raw W u) 5 (wr (baseMem W u) (-3) (BitVec.ofInt W (1:ℕ))) 5 := by
  unfold boot at a
  have h1 : Steps P 0 (raw W u) 1 (wr (raw W u) (-5) 1) 1 := by
    apply Steps.one; intro fuel; rw [exec,a.left.get]; rfl
  have h2 : Steps P 1 (wr (raw W u) (-5) 1) 2 (seed W u) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 1 .reject = _ := a.right.left.get
    rw [exec,ha]
    change exec P fuel 2 (wr _ (-1) (0#W - 1#W)) = _
    have he : 0#W - 1#W = BitVec.ofInt W (-1) := (of_sub W 0 1).symm
    rw [he]; rfl
  have h3 : Steps P 2 (seed W u) 3 (wr (seed W u) (-4) (BitVec.ofInt W (u.n+1 : ℕ))) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 2 .reject = _ := a.right.right.left.get
    rw [exec,ha,Int.natCast_add,BitVec.ofInt_add]; rfl
  have h4 : Steps P 3 (wr (seed W u) (-4) (BitVec.ofInt W (u.n+1 : ℕ))) 4 (baseMem W u) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 3 .reject = _ := a.right.right.right.left.get
    rw [exec,ha]
    change exec P fuel 4 (wr (wr (seed W u) (-4) _) (-4)
      (BitVec.ofInt W (u.n+1 : ℕ) + BitVec.ofInt W (1:ℕ))) = _
    rw [← BitVec.ofInt_add, ← Int.natCast_add]
    congr 1; funext j; by_cases hj : j = -4 <;> simp [baseMem,wr,hj]
    congr 1
  have h5 : Steps P 4 (baseMem W u) 5 (wr (baseMem W u) (-3) (BitVec.ofInt W (1:ℕ))) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 4 .reject = _ := a.right.right.right.right.left.get
    rw [exec,ha]; rfl
  exact (((h1.trans h2).trans h3).trans h4).trans h5

theorem boot_run (u : Input κ) (W : ℕ) (a : At P 0 (boot k)) :
    Steps P 0 (raw W u) (boot k).length (pack ((u.n+2)^k) W (initial ((u.n+2)^k) u)) (k+6) := by
  have start := seed_run u W a
  rw [boot_length]
  unfold boot at a
  have h := a.right.right.right.right.right
  have hp := power_run (pc := 5) (m := baseMem W u) (n := u.n+2) h.left rfl 1
  rw [Nat.one_mul] at hp
  have hend := h.right.get
  simp only [power_length, List.length_singleton] at hend
  let B := (u.n+2)^k
  have last : Steps P (5+k) (wr (baseMem W u) (-3) (BitVec.ofInt W B)) (k+6)
      (pack B W (initial B u)) 1 := by
    apply Steps.one; intro fuel
    rw [exec,hend]
    change exec P fuel (5+k+1) (wr (wr (baseMem W u) (-3) (BitVec.ofInt W B)) (-4)
      (BitVec.ofInt W B + BitVec.ofInt W (1:ℕ))) = _
    rw [← BitVec.ofInt_add, ← Int.natCast_add, show 5+k+1 = k+6 by omega]
    congr 1; funext addr
    match addr with
    | .ofNat j => simp [wr,baseMem,seed,raw,loadWords,pack,initial]
    | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc 4 | .negSucc (_ + 5) => rfl
  exact ((start.trans hp).trans last).mono (by omega)

end Boost.RAM
