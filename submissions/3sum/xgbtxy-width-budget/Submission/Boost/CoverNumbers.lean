/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverTypes

noncomputable section
namespace Boost.Cone

namespace Bits

structure Box where
  lo : ℕ
  hi : ℕ
  shift : ℕ

def Box.holds (b : Box) (x : ℕ) := b.lo * 2^b.shift ≤ x ∧ x ≤ b.hi * 2^b.shift

def raw (x : ℕ) : Box := ⟨x,x,0⟩

theorem raw_holds (x : ℕ) : (raw x).holds x := by simp [raw, Box.holds]

def times (a b : Box) : Box :=
  let lo := a.lo * b.lo
  let hi := a.hi * b.hi
  let cut := hi.log2 - 64
  if cut = 0 then ⟨lo,hi,a.shift+b.shift⟩
  else ⟨lo / 2^cut, hi / 2^cut + 1, cut + (a.shift+b.shift)⟩

theorem times_holds {a b : Box} {x y : ℕ} (ha : a.holds x) (hb : b.holds y) :
    (times a b).holds (x*y) := by
  have hl := Nat.mul_le_mul ha.1 hb.1
  have hu := Nat.mul_le_mul ha.2 hb.2
  rw [mul_mul_mul_comm a.lo, ← pow_add] at hl
  rw [mul_mul_mul_comm a.hi, ← pow_add] at hu
  dsimp [times]
  split
  · exact ⟨hl,hu⟩
  · let k := (a.hi*b.hi).log2 - 64
    have hu' := Nat.le_of_lt (Nat.lt_mul_div_succ (a.hi*b.hi) (by positivity : 0 < 2^k))
    rw [mul_comm (2^k)] at hu'
    constructor
    · dsimp
      rw [pow_add, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hl
    · dsimp
      rw [pow_add, ← mul_assoc]
      exact hu.trans (Nat.mul_le_mul_right _ hu')

def power (x : ℕ) : ℕ → ℕ → Box
  | 0, e => raw (x^e)
  | k+1, e =>
    let b := power x k (e/2)
    times (raw (x^(e%2))) (times b b)

theorem power_holds (x k e : ℕ) : (power x k e).holds (x^e) := by
  induction k generalizing e with
  | zero => exact raw_holds _
  | succ k ih =>
    have he : x^e = x^(e%2)*(x^(e/2)*x^(e/2)) := by
      rw [← pow_add, ← pow_add, ← two_mul, Nat.mod_add_div]
    rw [he, power]
    exact times_holds (raw_holds (x^(e%2))) (times_holds (ih (e/2)) (ih (e/2)))

def pow (x e : ℕ) := power x 30 e

theorem pow_holds (x e : ℕ) : (pow x e).holds (x^e) := power_holds _ _ _

def combine : List (ℕ × ℕ) → Box
  | [] => raw 1
  | (x,e) :: tail => times (pow x e) (combine tail)

theorem combine_holds (l : List (ℕ × ℕ)) :
    (combine l).holds (l.map (fun q => q.1 ^ q.2)).prod := by
  induction l with
  | nil => exact raw_holds _
  | cons q l ih => exact times_holds (pow_holds _ _) ih

def prod (x e : Letter → ℕ) := combine (List.ofFn (fun i => (x i, e i)))

theorem prod_holds (x e : Letter → ℕ) : (prod x e).holds (∏ i, x i ^ e i) := by
  have hh := combine_holds (List.ofFn (fun i => (x i, e i)))
  rw [List.map_ofFn, List.prod_ofFn] at hh
  exact hh

def check (a b : Box) : Prop :=
  a.hi * 2^(a.shift-b.shift) ≤ b.lo * 2^(b.shift-a.shift)

instance (a b : Box) : Decidable (check a b) := inferInstanceAs (Decidable (_ ≤ (_ : ℕ)))

theorem le_of_check {a b : Box} {x y : ℕ} (hx : a.holds x) (hy : b.holds y)
    (h : check a b) : x ≤ y := by
  have hh := Nat.mul_le_mul_right (2^min a.shift b.shift) h
  have ha : a.shift - b.shift + min a.shift b.shift = a.shift := by omega
  have hb : b.shift - a.shift + min a.shift b.shift = b.shift := by omega
  rw [mul_assoc, mul_assoc b.lo, ← pow_add, ← pow_add, ha, hb] at hh
  exact hx.2.trans (hh.trans hy.1)

end Bits

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def edgeMult (z : Letter) := counts z / splits z

theorem source_numeric :
    120000000 ^ 120000000 ≤ 2^(1379020 * 120) * (∏ i, ends i ^ ends i) := by
  apply Bits.le_of_check (Bits.pow_holds _ _)
    (Bits.times_holds (Bits.pow_holds _ _) (Bits.prod_holds ends ends))
  decide +kernel

theorem output_numeric :
    120000000 ^ 120000000 ≤ 2^(2194674 * 120) * (∏ i, counts i ^ counts i) := by
  apply Bits.le_of_check (Bits.pow_holds _ _)
    (Bits.times_holds (Bits.pow_holds _ _) (Bits.prod_holds counts counts))
  decide +kernel

theorem splits_numeric : (∏ i, splits i ^ counts i) ≤ 2^(555584 * 120) := by
  apply Bits.le_of_check (Bits.prod_holds splits counts) (Bits.pow_holds _ _)
  decide +kernel

theorem edges_numeric : 2^(2750256 * 120) * (∏ i, edgeMult i ^ counts i) ≤
    120000000 ^ 120000000 := by
  apply Bits.le_of_check (Bits.times_holds (Bits.pow_holds _ _) (Bits.prod_holds edgeMult counts))
    (Bits.pow_holds _ _)
  decide +kernel

theorem pure_numeric : (∏ i, ends i ^ ends i) ≤
    2^(1372000 * 120) * (∏ i, edgeMult i ^ counts i) := by
  apply Bits.le_of_check (Bits.prod_holds ends ends)
    (Bits.times_holds (Bits.pow_holds _ _) (Bits.prod_holds edgeMult counts))
  decide +kernel

def mixedCost (z : Letter) : ℕ := if z = 0 then 256 else if z.val ≤ 3 then 128 else 1

theorem mixed_numeric :
    270 ^ 120000000 ≤ 2^(1320000 * 120) * (∏ i, mixedCost i ^ counts i) := by
  apply Bits.le_of_check (Bits.pow_holds _ _)
    (Bits.times_holds (Bits.pow_holds _ _) (Bits.prod_holds mixedCost counts))
  decide +kernel

end Boost.Cone
