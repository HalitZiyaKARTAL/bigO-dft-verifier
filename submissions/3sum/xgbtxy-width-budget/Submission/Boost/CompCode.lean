/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompIR

namespace Boost.RAM
open EndStatement

abbrev Memory (W : ℕ) := ℤ → BitVec W

def rr (r : ℕ) : ℤ := .negSucc (r + 4)

def pack (B W : ℕ) (s : State) : Memory W
  | .ofNat i => BitVec.ofInt W (s.mem i)
  | .negSucc 0 => BitVec.ofInt W (-1)
  | .negSucc 1 => 0
  | .negSucc 2 => BitVec.ofInt W B
  | .negSucc 3 => BitVec.ofInt W s.hp
  | .negSucc (r + 4) => BitVec.ofInt W (s.reg r)

def wr {W : ℕ} (m : Memory W) (addr : ℤ) (v : BitVec W) : Memory W :=
  fun x => if x = addr then v else m x

variable {B W t u pc mid dst : ℕ} {s v z : State} {P L R : List Instr} {m m' m'' : Memory W}

@[simp] theorem pack_reg (B W) (s : State) (j) :
    pack B W s (rr j) = BitVec.ofInt W (s.reg j) := rfl

theorem pack_put (B W) (s : State) (r x) :
    pack B W (s.put r x) = wr (pack B W s) (rr r) (BitVec.ofInt W x) := by
  funext addr
  match addr with
  | .ofNat _ | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 => rfl
  | .negSucc (j + 4) => by_cases hj : j = r <;> simp [pack, wr, State.put, rr, hj]

theorem pack_write (B W) (s : State) (a x) :
    pack B W (s.write a x) = wr (pack B W s) a (BitVec.ofInt W x) := by
  funext addr
  match addr with
  | .ofNat i => by_cases hi : i = a <;> simp [pack, wr, State.write, hi]; omega
  | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc (_ + 4) => rfl

theorem pack_bump (B W) (s : State) :
    pack B W (s.bump B) = wr (pack B W s) (-4) (BitVec.ofInt W (s.hp + B : ℕ)) := by
  funext addr
  match addr with
  | .ofNat _ | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc (_ + 4) => rfl

theorem signed {x : ℤ} (hw : 0 < W) (hx : x.natAbs < 2^(W-1)) :
    (BitVec.ofInt W x).toInt = x := by
  have hh : ((x.natAbs : ℕ) : ℤ) < 2^(W-1) := by exact_mod_cast hx
  apply BitVec.toInt_ofInt_eq_self hw <;> omega

theorem of_sub (W : ℕ) (x y : ℤ) :
    BitVec.ofInt W (x - y) = BitVec.ofInt W x - BitVec.ofInt W y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

def At (P : List Instr) (pc : ℕ) (L : List Instr) : Prop :=
  ∃ pre post, pre.length = pc ∧ P = pre ++ (L ++ post)

theorem At.left (a : At P pc (L ++ R)) : At P pc L := by
  obtain ⟨pre,post,rfl,rfl⟩ := a
  exact ⟨pre,R ++ post,rfl,by rw [List.append_assoc L]⟩

theorem At.right (a : At P pc (L ++ R)) : At P (pc + L.length) R := by
  obtain ⟨pre,post,rfl,rfl⟩ := a
  exact ⟨pre ++ L,post,List.length_append,by simp [List.append_assoc]⟩

theorem At.get {i : Instr} (a : At P pc [i]) : P.getD pc .reject = i := by
  obtain ⟨pre,post,rfl,rfl⟩ := a
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

def Steps (P : List Instr) (pc : ℕ) (m : Memory W) (dst : ℕ) (m' : Memory W) (t : ℕ) : Prop :=
  ∃ c ≤ t, ∀ fuel, exec P (c + fuel) pc m = exec P fuel dst m'

theorem Steps.refl (P pc) (m : Memory W) : Steps P pc m pc m 0 :=
  ⟨0,le_refl _,by simp⟩

theorem Steps.trans (a : Steps P pc m mid m' t) (b : Steps P mid m' dst m'' u) :
    Steps P pc m dst m'' (t+u) := by
  obtain ⟨c,hc,ac⟩ := a
  obtain ⟨d,hd,bd⟩ := b
  exact ⟨c+d,Nat.add_le_add hc hd,fun f => by rw [Nat.add_assoc, ac, bd]⟩

theorem Steps.mono (a : Steps P pc m dst m' t) (h : t ≤ u) : Steps P pc m dst m' u := by
  obtain ⟨c,hc,ac⟩ := a
  exact ⟨c,hc.trans h,ac⟩

theorem Steps.one (h : ∀ fuel, exec P (fuel+1) pc m = exec P fuel dst m') :
    Steps P pc m dst m' 1 := ⟨1,le_refl _,fun f => by rw [Nat.add_comm]; exact h f⟩

theorem Steps.jump {j : ℤ} (a : At P pc [.bltz j dst]) (h : (m j).toInt < 0) :
    Steps P pc m dst m 1 := by
  apply Steps.one; intro fuel; rw [exec, a.get]; simp only [if_pos h]

theorem Steps.pass {j : ℤ} (a : At P pc [.bltz j dst]) (h : ¬ (m j).toInt < 0) :
    Steps P pc m (pc+1) m 1 := by
  apply Steps.one; intro fuel; rw [exec, a.get]; simp only [if_neg h]

def Cmd.span : Cmd → ℕ
  | .skip => 0
  | .alloc _ => 2
  | .seq p q => p.span + q.span
  | .cond _ p q => 1 + q.span + 1 + p.span
  | .loop _ p => 1 + 1 + p.span + 1
  | _ => 1

def Cmd.code : Cmd → ℕ → List Instr
  | .skip, _ => []
  | .one r, _ => [.one (rr r)]
  | .mov r j, _ => [.add (rr r) (rr j) (-2)]
  | .size r, _ => [.load (rr r) (-2)]
  | .bin .plus r j k, _ => [.add (rr r) (rr j) (rr k)]
  | .bin .minus r j k, _ => [.sub (rr r) (rr j) (rr k)]
  | .bin .times r j k, _ => [.mul (rr r) (rr j) (rr k)]
  | .load r j, _ => [.load (rr r) (rr j)]
  | .store j k, _ => [.store (rr j) (rr k)]
  | .alloc r, _ => [.add (rr r) (-4) (-2)] ++ [.add (-4) (-4) (-3)]
  | .seq p q, pc => p.code pc ++ q.code (pc + p.span)
  | .cond j p q, pc => [.bltz (rr j) (pc + 1 + q.span + 1)] ++
      (q.code (pc + 1) ++ ([.bltz (-1) (pc + 1 + q.span + 1 + p.span)] ++
        p.code (pc + 1 + q.span + 1)))
  | .loop j p, pc => [.bltz (rr j) (pc + 1 + 1)] ++
      ([.bltz (-1) (pc + 1 + 1 + p.span + 1)] ++
        (p.code (pc + 1 + 1) ++ [.bltz (-1) pc]))

@[simp] theorem Cmd.length (p : Cmd) (pc) : (p.code pc).length = p.span := by
  induction p generalizing pc with
  | bin op => cases op <;> rfl
  | _ => simp_all [code, span] <;> omega

end Boost.RAM
