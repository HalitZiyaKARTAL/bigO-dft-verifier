/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.EndStatement
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin

noncomputable section
namespace Boost

inductive Val where
  | num : ℤ → Val
  | arr : (ℕ → Val) → Val

def Val.nat (x : ℕ) : Val := .num x
def Val.pair (x y : Val) : Val := .arr fun j => if j = 0 then x else if j = 1 then y else .num 0
def Val.tab {k : ℕ} (f : Fin k → Val) : Val := .arr fun j => if h : j < k then f ⟨j,h⟩ else .num 0
def Val.hist {k : ℕ} (key : Fin k → ℕ) (weight : Fin k → ℤ) : Val :=
  .arr fun j => .num (∑ a, if key a = j then weight a else 0)

variable {I : Type}

def Poly (n f : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, f i ≤ (n i + 2)^k
def Slow (n f : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, f i ≤ ((n i).log2 + 2)^k
def Within (n t s : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, t i ≤ (s i + 1) * ((n i).log2 + 2)^k
abbrev Idx (len : I → ℕ) := Σ i, Fin (len i)

inductive Arith where
  | plus | minus | times

def Arith.eval : Arith → ℤ → ℤ → ℤ
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)

inductive Can : {I : Type} → (I → ℕ) → (I → Val) → (I → ℕ) → (I → Val) → Prop where
  | weaken {I J : Type} {n t : I → ℕ} {e f : I → Val} (p : J → I)
      (h : Can n e t f) : Can (n ∘ p) (e ∘ p) (t ∘ p) (f ∘ p)
  | mono {I : Type} {n t s : I → ℕ} {e f : I → Val}
      (h : Can n e t f) (b : Within n t s) : Can n e s f
  | id {I : Type} {n : I → ℕ} {e : I → Val} : Can n e 0 e
  | const {I : Type} {n : I → ℕ} {e : I → Val} (c : ℤ) : Can n e 0 (fun _ => .num c)
  | size {I : Type} {n : I → ℕ} {e : I → Val} : Can n e 0 (fun i => .nat (n i))
  | logSize {I : Type} {n : I → ℕ} {e : I → Val} : Can n e 0 (fun i => .nat (n i).log2)
  | arith {I : Type} {n : I → ℕ} (op : Arith) (a b : I → ℤ) :
      Can n (fun i => .pair (.num (a i)) (.num (b i))) 0 (fun i => .num (op.eval (a i) (b i)))
  | read {I : Type} {n : I → ℕ} (a : I → ℕ → Val) (j : I → ℕ) (hj : Poly n j) :
      Can n (fun i => .pair (.arr (a i)) (.nat (j i))) 0 (fun i => a i (j i))
  | fst {I : Type} {n : I → ℕ} (a b : I → Val) : Can n (fun i => .pair (a i) (b i)) 0 a
  | snd {I : Type} {n : I → ℕ} (a b : I → Val) : Can n (fun i => .pair (a i) (b i)) 0 b
  | pair {I : Type} {n t s : I → ℕ} {e f g : I → Val}
      (hf : Can n e t f) (hg : Can n e s g) : Can n e (t+s) (fun i => .pair (f i) (g i))
  | comp {I : Type} {n t s : I → ℕ} {e f g : I → Val}
      (hf : Can n e t f) (hg : Can n f s g) : Can n e (t+s) g
  | branch {I : Type} {n t : I → ℕ} {e f : I → Val} (a : I → ℤ)
      (ha : Poly n (fun i => (a i).natAbs))
      (yes : Can (fun i : {i // a i < 0} => n i) (fun i => e i) (fun i => t i) (fun i => f i))
      (no : Can (fun i : {i // ¬a i < 0} => n i) (fun i => e i) (fun i => t i) (fun i => f i)) :
      Can n (fun i => .pair (.num (a i)) (e i)) t f
  | tab {I : Type} {n len : I → ℕ} {e : I → Val} (hl : Poly n len)
      (f : ∀ i, Fin (len i) → Val) (t : Idx len → ℕ)
      (body : Can (n ∘ Sigma.fst) (fun j : Idx len => .pair (e j.1) (.nat j.2.val)) t
         (fun j => f j.1 j.2)) :
      Can n (fun i => .pair (e i) (.nat (len i)))
        (fun i => ∑ j : Fin (len i), (t ⟨i,j⟩ + 1)) (fun i => .tab (f i))
  | hist {I : Type} {n len : I → ℕ} {e : I → Val} (hl : Poly n len)
      (key : ∀ i, Fin (len i) → ℕ) (weight : ∀ i, Fin (len i) → ℤ) (t : Idx len → ℕ)
      (hk : Poly (n ∘ Sigma.fst) (fun j : Idx len => key j.1 j.2))
      (body : Can (n ∘ Sigma.fst) (fun j : Idx len => .pair (e j.1) (.nat j.2.val)) t
         (fun j => .pair (.nat (key j.1 j.2)) (.num (weight j.1 j.2)))) :
      Can n (fun i => .pair (e i) (.nat (len i)))
        (fun i => ∑ j : Fin (len i), (t ⟨i,j⟩ + 1)) (fun i => .hist (key i) (weight i))
  | iter {I : Type} {n len : I → ℕ} {e : I → Val} (hl : Poly n len)
      (f : I → ℕ → Val) (t : Idx len → ℕ)
      (body : Can (n ∘ Sigma.fst) (fun j : Idx len => .pair (.pair (e j.1) (.nat j.2.val)) (f j.1 j.2.val)) t
         (fun j => f j.1 (j.2.val + 1))) :
      Can n (fun i => .pair (.pair (e i) (.nat (len i))) (f i 0))
        (fun i => ∑ j : Fin (len i), (t ⟨i,j⟩ + 1)) (fun i => f i (len i))

structure Input (κ : ℕ) where
  n : ℕ
  x : Fin n → ℤ
  mag : ∀ i, (x i).natAbs ≤ n^κ

def Input.env {κ : ℕ} (u : Input κ) : Val := .tab (fun i => .num (u.x i))
def Input.yes {κ : ℕ} (u : Input κ) : Prop := EndStatement.ThreeSum.yes u.x
open scoped Classical in
def Input.out {κ : ℕ} (u : Input κ) : Val := .num (if u.yes then 1 else 0)

end Boost
