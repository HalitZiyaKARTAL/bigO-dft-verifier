/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Machine

namespace Boost.RAM

structure State where
  reg : ℕ → ℤ
  mem : ℕ → ℤ
  hp : ℕ

def State.put (s : State) (r : ℕ) (v : ℤ) : State :=
  {s with reg := fun j => if j = r then v else s.reg j}

def State.write (s : State) (a : ℕ) (v : ℤ) : State :=
  {s with mem := fun j => if j = a then v else s.mem j}

def State.bump (s : State) (B : ℕ) : State := {s with hp := s.hp + B}

inductive Cmd where
  | skip
  | one (r : ℕ)
  | mov (r j : ℕ)
  | size (r : ℕ)
  | bin (op : Arith) (r j k : ℕ)
  | load (r j : ℕ)
  | store (j k : ℕ)
  | alloc (r : ℕ)
  | seq (p q : Cmd)
  | cond (j : ℕ) (p q : Cmd)
  | loop (j : ℕ) (p : Cmd)

infixr:60 " ;;ₘ " => Cmd.seq

inductive Runs (B : ℕ) : Cmd → State → State → ℕ → Prop where
  | skip (s) : Runs B .skip s s 0
  | one (s : State) (r) : Runs B (.one r) s (s.put r 1) 1
  | mov (s : State) (r j) : Runs B (.mov r j) s (s.put r (s.reg j)) 1
  | size (s : State) (r) : Runs B (.size r) s (s.put r (s.mem 0)) 1
  | bin (s : State) (op : Arith) (r j k) :
      Runs B (.bin op r j k) s (s.put r (op.eval (s.reg j) (s.reg k))) 1
  | load {s : State} (r j) {a : ℕ} (ha : s.reg j = a) (hb : a < s.hp) :
      Runs B (.load r j) s (s.put r (s.mem a)) 1
  | store {s : State} (j k) {a : ℕ} (ha : s.reg j = a) (hb : a < s.hp) :
      Runs B (.store j k) s (s.write a (s.reg k)) 1
  | alloc (s : State) (r) : Runs B (.alloc r) s ((s.put r s.hp).bump B) 2
  | seq {s v u t w p q} (a : Runs B p s v t) (b : Runs B q v u w) :
      Runs B (p ;;ₘ q) s u (t + w)
  | yes {s : State} {u t p} (j q) (h : (s.reg j).natAbs ≤ B) (hn : s.reg j < 0)
      (a : Runs B p s u t) : Runs B (.cond j p q) s u (t + 2)
  | no {s : State} {u t q} (j p) (h : (s.reg j).natAbs ≤ B) (hn : ¬ s.reg j < 0)
      (a : Runs B q s u t) : Runs B (.cond j p q) s u (t + 2)
  | stop (s : State) (j p) (h : (s.reg j).natAbs ≤ B) (hn : ¬ s.reg j < 0) :
      Runs B (.loop j p) s s 2
  | more {s : State} {v u t w p} (j) (h : (s.reg j).natAbs ≤ B) (hn : s.reg j < 0)
      (a : Runs B p s v t) (b : Runs B (.loop j p) v u w) : Runs B (.loop j p) s u (t + 2 + w)
  | mono {s u p t w} (a : Runs B p s u t) (h : t ≤ w) : Runs B p s u w

variable {B t : ℕ} {s u : State} {p : Cmd}

theorem Runs.space (a : Runs B p s u t) : u.hp ≤ s.hp + t * B := by
  induction a <;> try simp only [State.bump, State.put, State.write, Nat.add_mul, Nat.zero_mul,
    Nat.one_mul, Nat.two_mul] at *
  all_goals try omega
  rename_i h _
  have := Nat.mul_le_mul_right B h
  omega

end Boost.RAM
