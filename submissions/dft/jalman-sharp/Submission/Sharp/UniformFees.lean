import Submission.Sharp.UniformParity

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # The average number of active control coordinates -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 200000

namespace Team
variable {k L g : ℕ}

theorem mark (s : Slot k L) (i : Fin g) :
    (∑ x : Pad g L, if x i ∈ s.active then 1 else 0) * L =
       Fintype.card (Pad g L) * s.active.card := by
  let e := Equiv.piSplitAt i (fun _ => Fin L)
  unfold Pad
  rw [Fintype.sum_equiv e (fun x => if x i ∈ s.active then 1 else (0:ℕ))
    (fun v => if v.1 ∈ s.active then 1 else 0) (fun _ => rfl),
    Fintype.card_congr e, Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  change (∑ x : Fin L, ∑ _ : ({ j // j ≠ i } → Fin L),
    if x ∈ s.active then 1 else 0) * _ = _
  simp only [sum_const,card_univ,smul_eq_mul]
  rw [← mul_sum,sum_boole]
  simp
  ring

theorem first (s : Slot k L) (g : ℕ) :
    (∑ x : Pad g L, (mask s x).card) * L =
      Fintype.card (Pad g L) * g * s.active.card := by
  have e (x : Pad g L) :
      (mask s x).card = ∑ i, if x i ∈ s.active then 1 else 0 := by
    simp [mask,sum_boole]
  simp_rw [e]
  rw [sum_comm,sum_mul]
  simp_rw [mark]
  simp
  ring

theorem avg (s : Slot k L) (g : ℕ) :
    (∑ x : Pad g L, ((mask s x).card.sqrt:ℝ)) * Real.sqrt (L) ≤
    (Fintype.card (Pad g L) : ℝ) * (g.sqrt+1) * Real.sqrt s.active.card := by
  have e : (∑ x : Pad g L, ((mask s x).card:ℝ)) * L =
      (Fintype.card (Pad g L) : ℝ) * g * s.active.card := by
    exact_mod_cast first s g
  calc
    _ ≤ (∑ x : Pad g L, Real.sqrt ((mask s x).card : ℝ)) * Real.sqrt (L) := by
      gcongr
      exact Real.nat_sqrt_le_real_sqrt
    _ ≤ (Real.sqrt (Fintype.card (Pad g L)) *
        Real.sqrt (∑ x : Pad g L, ((mask s x).card:ℝ))) * Real.sqrt (L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      simpa using Real.sum_sqrt_mul_sqrt_le (f:=fun _ : Pad g L => 1)
        (g:=fun x => ((mask s x).card:ℝ)) univ (by intros; norm_num) (by intros;positivity)
    _ = (Fintype.card (Pad g L) : ℝ) * Real.sqrt g * Real.sqrt s.active.card := by
      rw [mul_assoc,← Real.sqrt_mul' _ (by positivity),e,Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity),← mul_assoc,← mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := by gcongr; exact RowBatch.rounded _
end Team
end
end Sharp.Uniform

/-! # Amortized stage prices in the presence of integer rounding -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 220000

namespace Team
variable {k L g r C h : ℕ}

theorem avg_total {a : Tile (r*r)} (v : a.Valid C) (g : ℕ) :
    (∑ j, ∑ u : Pad g a.size, (mask (a.stage j) u).card.sqrt) ≤
      Fintype.card (Pad g a.size) * (g.sqrt+1) * C := by
  have pos := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr v.pos)
  let N := Fintype.card (Pad g a.size)
  have e : (∑ j, ∑ u : Pad g a.size, ((mask (a.stage j) u).card.sqrt : ℝ)) *
      Real.sqrt a.size ≤ N * ((g.sqrt:ℝ)+1) * C * Real.sqrt a.size := by
    rw [sum_mul]
    apply (sum_le_sum (fun j _ => avg (a.stage j) g)).trans
    rw [← mul_sum,mul_assoc _ (C : ℝ)]
    exact mul_le_mul_of_nonneg_left v.active (by positivity)
  exact_mod_cast le_of_mul_le_mul_right e pos

def fee (p u h z : ℕ) := (z.sqrt*p + u)/h

def due (s : Slot k L) (g p u h : ℕ) :=
  (∑ y : Pad g L, fee p u h (mask s y).card) / Fintype.card (Pad g L) + 1

theorem due_le (s : Slot k L) (g p u h : ℕ) (pos : 0 < L) :
    ∑ y : Pad g L, fee p u h (mask s y).card ≤ due s g p u h * Fintype.card (Pad g L) := by
  have a : 0 < Fintype.card (Pad g L) := by simp [Pad,Nat.pow_pos pos]
  exact ((Nat.div_lt_iff_lt_mul a).mp (Nat.lt_succ_self _)).le

theorem upper (s : Slot k L) (g p u h : ℕ) :
    (1 + due s g p u h) * Fintype.card (Pad g L) * h ≤
      (∑ y : Pad g L, (mask s y).card.sqrt) * p + Fintype.card (Pad g L)*(u+2*h) := by
  let v (y : Pad g L) := fee p u h (mask s y).card
  let N := Fintype.card (Pad g L)
  have e : (∑ y, v y)/N*N*h ≤ (∑ y : Pad g L, (mask s y).card.sqrt)*p + N*u := by
    apply (Nat.mul_le_mul_right h (Nat.div_mul_le_self _ N)).trans
    rw [sum_mul,sum_mul]
    calc
      _ ≤ ∑ y : Pad g L, ((mask s y).card.sqrt*p+u) :=
        sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
      _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  unfold due
  dsimp [N,v] at e
  linarith only [e]

theorem account {a : Tile (r*r)} (v : a.Valid C) (g p u h : ℕ) :
    (∑ j, (1 + due (a.stage j) g p u h))*h ≤ C*(g.sqrt+1)*p + a.len*(u+2*h) := by
  let N := Fintype.card (Pad g a.size)
  have pos : 0 < N := by simp [N,Nat.pow_pos v.pos]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [mul_right_comm _ h N,sum_mul,sum_mul]
  apply (sum_le_sum fun j _ => upper (a.stage j) g p u h).trans
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,← sum_mul]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (avg_total v g)) _).trans_eq (by ring)
end Team
end
end Sharp.Uniform

/-! # Combining two rounded reductions without a logarithmic loss -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 195000

namespace Panel
open Team
variable {B L r m V W : ℕ}

def groups (r m : ℕ) := m/(r*r)+1

theorem fits (hr : 0 < r) (m : ℕ) : m ≤ groups r m * (r*r) :=
  ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hr hr)).mp (Nat.lt_succ_self _)).le

theorem root (r m : ℕ) : ((groups r m).sqrt+1)*r ≤ m.sqrt + 2*r := by
  let g := groups r m
  have e : ((g.sqrt - 1)*r) ≤ m.sqrt := by
    apply Nat.le_sqrt.mpr
    have p := Nat.sqrt_le g
    have s : (g.sqrt-1)*(g.sqrt-1) ≤ m/(r*r) := by
      have h : (g.sqrt-1)*(g.sqrt-1) < g := by
        by_cases z : g.sqrt=0
        · rw [z]; simp [g,groups]
        have t := Nat.mul_lt_mul_of_pos_right
          (show g.sqrt-1 < g.sqrt by omega) (show 0 < g.sqrt by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (t.trans_le p)
      exact Nat.le_of_lt_succ h
    rw [mul_mul_mul_comm]
    exact (Nat.mul_le_mul_right _ s).trans (Nat.div_mul_le_self _ _)
  apply (Nat.mul_le_mul_right r (show g.sqrt+1 ≤ (g.sqrt-1)+2 by omega)).trans
  rw [add_mul]
  exact Nat.add_le_add_right e _

def slope (B V : ℕ) := 2*B*V
def offset (B L r V : ℕ) := 10*B*L*r*V

theorem inner (b : 1 ≤ B) (s : 1 ≤ L) (v : 1 ≤ V) (hr : 0 < r)
    (m : ℕ) {j : ℕ} (l : j ≤ L) :
    2*(B*((groups r m).sqrt+1)*V + j*(V+2*1)) ≤
      fee (slope B V) (offset B L r V) r m * 1 := by
  rw [fee,mul_one,mul_one,Nat.le_div_iff_mul_le hr]
  have t := Nat.mul_le_mul_left (B*V) (root r m)
  have a := Nat.mul_le_mul_right (r*V) (Nat.le_mul_of_pos_right B s)
  have y := Nat.mul_le_mul_right (r*V) (l.trans (Nat.le_mul_of_pos_left L b))
  have z := Nat.mul_le_mul_left (j*r) v
  unfold slope offset
  linarith only [t,a,y,z]

theorem outer (b : 1 ≤ B) (s : 1 ≤ L) (v : 1 ≤ V) (hr : 0 < r)
    {j : ℕ} (l : j ≤ L) (fit : L*L*(r*r) ≤ m.sqrt) (cost : 36*B*B*m.sqrt*V ≤ W*(r*r)) :
    2*(B*((groups r m).sqrt+1)*slope B V + j*(offset B L r V+2*r)) ≤ W*r := by
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [mul_assoc W]
  apply le_trans _ cost
  have base := (Nat.le_mul_of_pos_left (r*r) (Nat.mul_pos s s)).trans fit
  have e := Nat.mul_le_mul_left (B*B*V)
    ((root r m).trans (show m.sqrt+2*r ≤ 3*m.sqrt by
      have h := (Nat.le_mul_of_pos_left r hr).trans base
      omega))
  have q : j*L*(r*r) ≤ m.sqrt := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L l)).trans fit
  have a := Nat.mul_le_mul_right V
    (Nat.mul_le_mul (Nat.le_mul_of_pos_left B b) q)
  have w := (Nat.mul_le_mul_right (r*r) (Nat.le_mul_of_pos_right j s)).trans q
  have y := (Nat.le_mul_of_pos_left _ (Nat.mul_pos b b)).trans (Nat.mul_le_mul_left (B*B) w)
  have z := y.trans (Nat.le_mul_of_pos_right _ v)
  unfold slope offset
  linarith only [e,a,z]
end Panel
end
end Sharp.Uniform
