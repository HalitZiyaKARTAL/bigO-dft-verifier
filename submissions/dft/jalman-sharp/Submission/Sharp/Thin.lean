import Submission.Sharp.StarCount

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Sparse maps at the price of ordinary adjacency -/
namespace Sharp
open Finset
noncomputable section

namespace Stars
open Function Cluster Sites
variable {X : Type} [Fintype X] [DecidableEq X] {k d : ℕ}

open scoped Classical
variable [Nonempty X]

def extra (k u : ℕ) := (k+3+(k+u))*k
omit [DecidableEq X] in
theorem label_cap {u : ℕ} (L : Alphabet k d)
    (hi : 2^d ≤ 8*k) (sz : Fintype.card X ≤ 2^u) :
    Fintype.card (L.Label X) ≤ 2^extra k u := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have emb : Injective (fun l : L.Label X => L.port 0 (l,x)) :=
    fun _ _ eq => congrArg Prod.fst (L.port_injective (.inl rfl) eq)
  apply (Fintype.card_le_of_injective _ emb).trans
  rw [Alphabet.volume,extra,pow_mul,pow_add,pow_add,pow_add]
  have small : 2^d ≤ 2^k * 2^3 :=
    hi.trans (by rw [mul_comm];exact Nat.mul_le_mul_right 8 Nat.lt_two_pow_self.le)
  exact Nat.pow_le_pow_left (Nat.mul_le_mul small (Nat.mul_le_mul_left _ sz)) _
end Stars
end
end Sharp

/-! # Degree reduction of arbitrary sparse matrices to ordinary adjacency -/
namespace Sharp
open Finset
noncomputable section
open Cluster

theorem Stars.extra_bound (t u : ℕ) :
    2^extra (2*t+1) u ≤ tower 7 (t+u+2) := by
  let w := t+u+2
  have r : t ≤ tower 0 w := by rw [tower_zero];omega
  have z : 2*t+1 ≤ tower 2 w := by
    have a := tower.add r r
    rw [← two_mul] at a
    exact tower.add a (tower.const 1 w)
  have v : u ≤ tower 2 w := (show u ≤ w by omega).trans (tower.input ..)
  have c : 3 ≤ tower 2 w := by
    have q : w+w ≤ tower 2 w := tower.add (tower.input 1 w) (tower.input 1 w)
    omega
  have sq : extra (2*t+1) u ≤ tower 6 w :=
    tower.mul (tower.add (tower.add z c) (tower.add z v))
      (z.trans (tower.depth _ (show 2 ≤ 4 by decide)))
  exact Nat.pow_le_pow_right (by decide) sq

set_option exponentiation.threshold 1120 in
theorem Stars.degree_bound {t : ℕ} (ht : 2 ≤ t) :
    (2*t+1)*(2*t+1) ≤ t^1120 := by
  have s : 2*t+1 ≤ t^3 := by
    calc
      _ ≤ 4*t := by omega
      _ ≤ t^2*t := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  apply (Nat.mul_le_mul s s).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)
end
end Sharp

/-! # The sparse price for the short clock -/
namespace Sharp
open Finset
noncomputable section
open Cluster

namespace Thin
variable {d t m : ℕ}

theorem bits (n : ℕ) (hd : 1 ≤ d) (hn : n = (2*2^d+1)*(2*2^d+1)) :
    1 ≤ 2 * Nat.clog 2 (n+1) ∧ 2*Nat.clog 2 (n+1) ≤ 14*d := by
  have x : 2 ≤ 2^d := Nat.le_self_pow (by omega) _
  have ss : 2*2^d+1 ≤ (2^d)^3 := by
    calc
      _ ≤ 4*2^d := by omega
      _ ≤ (2^d)^2 * 2^d := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have y : n ≤ 2^(d*6) := by
    rw [hn,pow_mul,show 6 = 3+3 by decide,pow_add]
    exact Nat.mul_le_mul ss ss
  have z : n+1 ≤ 2^(d*7) := by
    rw [show d*7 = d*6 + d by omega,pow_add]
    have u := Nat.two_pow_pos (d*6)
    nlinarith
  have u := Nat.clog_le_of_le_pow z
  have p : 0 < Nat.clog 2 (n+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [pow_zero];nlinarith)
  omega

theorem bounds (m : ℕ) : 2^(3*m) ≤ tower 3 (m+2) := by
  have u := tower.input 1 (m+2)
  have v := tower.add (tower.input 0 (m+2)) (tower.input 0 (m+2))
  exact Nat.pow_le_pow_right (by decide) (le_trans
    (show 3*m ≤ (m+2)+(m+2)+(m+2) by omega)
    (tower.add v u))

theorem aux {e : ℕ} (hd : d ≤ m) (hl : t ≤ 14*d) :
    2^Stars.extra (2*2^d+1) (3*m) * tower e (t+2) ≤ tower (e+13) (m+2) := by
  have q : 2^d ≤ tower 3 (m+2) :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d ≤ 3*m)).trans (bounds _)
  have w : 3*m+2 ≤ tower 2 (m+2) := by
    have u := tower.input 1 (m+2)
    have v := tower.add (tower.input 0 (m+2)) (tower.input 0 (m+2))
    exact le_trans (by omega : 3*m+2 ≤ (m+2)+(m+2)+(m+2)) (tower.add v u)
  have a : 2^d+(3*m)+2 ≤ tower 4 (m+2) := by
    rw [add_assoc]
    exact tower.add q (w.trans (tower.depth _ (by decide)))
  have b : t+2 ≤ tower 4 (m+2) := by
    have u : 2*(m+2) ≤ tower 1 (m+2) := by rw [two_mul]; exact tower.twice _
    have v : 4*(m+2) ≤ tower 2 (m+2) := (by linarith : 4*(m+2) ≤ 2*(m+2)+2*(m+2)).trans (tower.add u u)
    have z : 8*(m+2) ≤ tower 3 (m+2) := (by linarith : 8*(m+2) ≤ 4*(m+2)+4*(m+2)).trans (tower.add v v)
    exact (by omega : t+2 ≤ 8*(m+2)+8*(m+2)).trans (tower.add z z)
  have x := (Stars.extra_bound (2^d) (3*m)).trans (tower.apply a 7)
  have y := tower.apply b e
  exact (tower.mul' x y).trans (tower.depth _ (by omega))
end Thin
end
end Sharp
