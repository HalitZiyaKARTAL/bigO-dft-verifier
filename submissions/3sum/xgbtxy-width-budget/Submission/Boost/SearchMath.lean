/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairSelect
import Submission.Boost.Pull
import Submission.Boost.Menu

noncomputable section
open scoped Classical
open ThreeSum.LightPairSearch
namespace Boost.Search

variable {l n d j m g s k : ℕ} {D : Domain}

def holds (f : Fin k → Prop) (a : ℕ) : Prop := ∃ h : a < k, f ⟨a,h⟩

theorem holds_fin (f : Fin k → Prop) (a : Fin k) : holds f a.val ↔ f a :=
  ⟨fun ⟨_,ha⟩ => ha, fun ha => ⟨a.isLt, ha⟩⟩

def select (hk : 0 < k) (f : Fin k → Prop) : Fin k :=
  ⟨first (holds f) k - 1,by have := first_le (holds f) k; omega⟩

theorem select_spec (hk : 0 < k) {f : Fin k → Prop} (h : ∃ a, f a) : f (select hk f) := by
  obtain ⟨a,ha⟩ := h
  apply (holds_fin _ _).mp
  obtain ⟨hz,hs⟩ := first_spec (holds f) k
  change holds f (first (holds f) k - 1)
  cases he : first (holds f) k with
  | zero => exact (hz.mp he a.val a.isLt ((holds_fin f a).mpr ha)).elim
  | succ r => exact (hs r he).2.1

theorem geometric (p b A : ℕ) (f : ℕ → ℕ) (h0 : f 0 ≤ A)
    (h : ∀ j, p * f (j+1) ≤ b * f j) (s : ℕ) : p^s * f s ≤ b^s * A := by
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    calc
      _ = p^s * (p * f (s+1)) := by rw [pow_succ,mul_assoc]
      _ ≤ p^s * (b * f s) := Nat.mul_le_mul_left _ (h s)
      _ = b * (p^s * f s) := mul_left_comm ..
      _ ≤ b * (b^s * A) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ',mul_assoc]

variable (C : Cover l D) [Fact C.p.Prime]

def scale (m : ℕ) := 8*C.maps*2^(2194680*l)*2^(555584*l*m)

def good (T : Trial n d) (G : Rows C.p j d) (M : Menu C.p m d) (a : Fin M.len) : Prop :=
  C.p * collisions T (step G (M.row a)) ≤ 8 * collisions T G ∧
  C.p^(2*m) * potential C T (step G (M.row a)) m ≤ scale C m * potential C T G m

def advance (T : Trial n d) (G : Rows C.p j d) (M : Menu C.p m d) : Rows C.p (j+1) d :=
  step G (M.row (select M.pos (good C T G M)))

def rows (T : Trial n d) (M : Menu C.p m d) : (j : ℕ) → Rows C.p j d
  | 0 => Fin.elim0
  | j+1 => advance C T (rows T M j) M

theorem rows_spec (T : Trial n d) (M : Menu C.p m d) (hm : 0 < m) (hp : 2*g < C.p)
    (hdet : (2*m).factorial*g^(2*m) < C.p) (hb : T.Bounded g) (hs : Safe C m g n d s) :
    potential C T (rows C T M s) m = 0 ∧ collisions T (rows C T M s) * n ≤ meter l s := by
  have h (j : ℕ) : C.p * collisions T (rows C T M (j+1)) ≤ 8 * collisions T (rows C T M j) ∧
      C.p^(2*m) * potential C T (rows C T M (j+1)) m ≤ scale C m * potential C T (rows C T M j) m := by
    exact select_spec M.pos (f := good C T (rows C T M j) M)
      (exists_good_step C T _ M hm hb hp hdet)
  constructor
  · have hbound := geometric (C.p^(2*m)) (scale C m) _ (fun j => potential C T (rows C T M j) m)
      (potential_initial C T _ m g hb) (fun j => (h j).2) s
    have hlt := hbound.trans_lt hs.2.1
    by_contra hn
    exact hlt.not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  · have hbound := geometric C.p 8 _ (fun j => collisions T (rows C T M j))
      (collisions_initial T _) (fun j => (h j).1) s
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos C.prime.pos : 0 < C.p^s)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right n hbound).trans hs.2.2

end Boost.Search
