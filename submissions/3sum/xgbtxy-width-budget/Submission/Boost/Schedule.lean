/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Solve
import Submission.Boost.LiftCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter
namespace Boost
namespace Schedule

def steps (l n : ℕ) : ℕ := n.log2 / (1097334*l) + 1

theorem short (l : ℕ) : Short id (steps l) := by
  refine ⟨1, fun n => ?_⟩
  rw [one_mul, id_eq, steps]
  exact Nat.add_le_add (Nat.div_le_self ..) (by decide)

theorem fast (κ l : ℕ) : FastN (Input.n (κ := κ)) Input.env (steps l ∘ Input.n) :=
  (FastN.logSize.div (.const (1097334*l)) (Short.logSize _).poly (.const _)).add (.const 1)

variable {κ b l m n s : ℕ}

theorem log_lt (hl : 0 < l) (n : ℕ) : n.log2 < 1097334*l*steps l n :=
  Nat.lt_mul_div_succ n.log2 (by positivity)

theorem input_lt (hl : 0 < l) (n : ℕ) : n < 2^(1097334*l*steps l n) := by
  have hn : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  exact hn.trans_le (Nat.pow_le_pow_right (by decide) (log_lt hl n))

theorem dim_le (hb : 1097334*κ + 10 ≤ b) (hl : 0 < l) (n : ℕ) :
    Lift.dim κ b n ≤ l * steps l n + 4 := by
  have hlog := Nat.mul_le_mul_left κ (log_lt hl n).le
  have hbase := Nat.mul_le_mul_right (l * steps l n + 1) hb
  have hdiv : (κ * (n.log2 + 2) + 2) / b ≤ l * steps l n + 1 := by
    apply Nat.div_le_of_le_mul
    linarith only [hlog, hbase, Nat.zero_le κ, Nat.zero_le (l * steps l n)]
  unfold Lift.dim Lift.width
  omega

theorem dim_power (hb : 1097334*κ + 10 ≤ b) (hl : 10 ≤ l) (n : ℕ) :
    Lift.dim κ b n ^ 2 ≤ 2^(l*steps l n) := by
  have aux (t : ℕ) (ht : 10 ≤ t) : (t+4)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ 2 t]; nlinarith
  have hpos : 10 ≤ l * steps l n := hl.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (Nat.pow_le_pow_left (dim_le hb (by omega) n) 2).trans (aux _ hpos)

theorem potential_bits (hm : 4000000 ≤ m) (hl : 0 < l) (hs : 0 < s) :
    (3+l+2194680*l+555584*l*m)*s +
      (1097334*l*s*(2*m+1) + l*s*m + l*2) < 1375127*l*(2*m)*s := by
  have h₁ : s ≤ l*s := Nat.le_mul_of_pos_left s hl
  have h₂ : l ≤ l*s := Nat.le_mul_of_pos_right l hs
  have h₃ := Nat.mul_le_mul_left (l*s) hm
  linarith only [h₁, h₂, h₃, Nat.mul_pos hl hs]

theorem cleanup_bits (hl : 0 < l) (hs : 0 < s) :
    3*s + (1 + 1097334*l*s*2) + 1097334*l*s ≤ 1375127*l*s + 2106643*l*s := by
  have h₁ : s ≤ l*s := Nat.le_mul_of_pos_left s hl
  linarith only [h₁, Nat.mul_pos hl hs]

variable {D : Domain} (C : Cover l D)

theorem potential {d f : ℕ} (hl : 0 < l) (hs : 0 < s) (hm : 4000000 ≤ m)
    (hn : n ≤ 2^(1097334*l*s)) (hd : d^2 ≤ 2^(l*s)) (hf : f ≤ 2^l) :
    (8*C.maps*2^(2194680*l)*2^(555584*l*m))^s * (n^(2*m+1)*d^(2*m)*f^2) <
      (C.p^(2*m))^s := by
  calc
    _ ≤ (2^3*2^l*2^(2194680*l)*2^(555584*l*m))^s *
        ((2^(1097334*l*s))^(2*m+1)*(2^(l*s))^m*(2^l)^2) := by
          rw [show (8:ℕ) = 2^3 by decide, pow_mul d 2 m]
          have := C.maps_le
          gcongr
    _ < ((2^(1375127*l))^(2*m))^s := by
          simp only [← pow_mul, ← pow_add]
          exact Nat.pow_lt_pow_right Nat.one_lt_two (potential_bits hm hl hs)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left C.prime_lb _) _

theorem cleanup (hl : 0 < l) (hs : 0 < s) (hn : n ≤ 2^(1097334*l*s)) :
    8^s * (2*n^2) * n ≤ C.p^s * meter l s := by
  calc
    _ ≤ (2^3)^s * (2^1*(2^(1097334*l*s))^2) * 2^(1097334*l*s) := by
          rw [show (8:ℕ) = 2^3 by decide, pow_one]
          gcongr
    _ ≤ (2^(1375127*l))^s * 2^(2106643*l*s) := by
          simp only [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (cleanup_bits hl hs)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left C.prime_lb _)

theorem safe (hb : 1097334*κ + 10 ≤ b) (hl : 10 ≤ l) (hm : 4000000 ≤ m)
    (hf : (2*m).factorial*(2^b)^(2*m) ≤ 2^l) (n : ℕ) :
    Safe C m (2^b) n (Lift.dim κ b n) (steps l n) := by
  have hs : 0 < steps l n := Nat.succ_pos _
  have hp : 0 < l := by omega
  have hn := input_lt hp n
  exact ⟨hn, potential C hp hs hm hn.le (dim_power hb hl n) hf, cleanup C hp hs hn.le⟩

theorem log_budget (l n : ℕ) : 2^(1097334*(l*(n.log2 / (1097334*l)))) ≤ n+2 := by
  rw [← mul_assoc]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le ..)).trans
  by_cases hn : n = 0
  · subst n
    decide
  · exact (Nat.log2_self_le hn).trans (Nat.le_add_right ..)

theorem power_budget {t : ℕ} (h : 2^(1097334*t) ≤ n+2) :
    (2:ℝ)^(2106644*t) ≤ ((n:ℝ)+2)^((2106644:ℝ)/1097334) := by
  have h' : (2:ℝ)^(1097334*t) ≤ (n:ℝ)+2 := by exact_mod_cast h
  apply le_trans _ (Real.rpow_le_rpow (by positivity) h' (by positivity : (0:ℝ) ≤ 2106644/1097334))
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem cost (hb : 1097334*κ + 10 ≤ b) (hl : 0 < l) (n : ℕ) :
    ((2^(Lift.dim κ b n)*meter l (steps l n) : ℕ):ℝ) ≤
      ((2^(2106644*l+4) : ℕ):ℝ) * ((n:ℝ)+2)^((2106644:ℝ)/1097334) := by
  have he : Lift.dim κ b n + 2106643*l*steps l n ≤
      (2106644*l+4) + 2106644*(l*(n.log2 / (1097334*l))) := by
    have hd := dim_le hb hl n
    unfold steps at hd ⊢
    linarith only [hd]
  unfold meter
  rw [← pow_add]
  apply le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  rw [pow_add, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using power_budget (log_budget l n)

theorem choose (hb : 1097334*κ + 10 ≤ b) (hm : 4000000 ≤ m) :
    ∀ᶠ l in atTop, ∀ (D : Domain) (C : Cover l D),
      0 < b ∧ 0 < m ∧ 4*2^b < C.p ∧ (2*m).factorial*(2^b)^(2*m) < C.p ∧
      Short id (steps l) ∧ FastN (Input.n (κ := κ)) Input.env (steps l ∘ Input.n) ∧
      (∀ n, Safe C m (2^b) n (Lift.dim κ b n) (steps l n)) ∧
      ∃ a : ℝ, 0 ≤ a ∧ a < ((191979/100000:ℚ):ℝ) ∧ ∃ K : ℕ, ∀ n : ℕ,
        ((2^(Lift.dim κ b n)*meter l (steps l n) : ℕ):ℝ) ≤ K * ((n:ℝ)+2)^a := by
  filter_upwards [eventually_ge_atTop (10:ℕ), eventually_ge_atTop (4*2^b : ℕ),
    eventually_ge_atTop ((2*m).factorial*(2^b)^(2*m))] with l hl hg hf
  intro D C
  have hp : l < C.p := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide) (show l ≤ 1375127*l by omega)).trans C.prime_lb)
  exact ⟨by omega, by omega, hg.trans_lt hp, hf.trans_lt hp, short l, fast κ l,
    safe C hb hl hm (hf.trans Nat.lt_two_pow_self.le),
    2106644/1097334, by norm_num, by norm_num, 2^(2106644*l+4), cost hb (by omega)⟩

end Schedule

theorem schedule_exists (κ : ℕ) :
    ∀ᶠ l in Filter.atTop, ∀ (D : Domain) (C : Cover l D),
      ∃ b m : ℕ, ∃ s : ℕ → ℕ, 0 < b ∧ 0 < m ∧ 4*2^b < C.p ∧
      (2*m).factorial*(2^b)^(2*m) < C.p ∧ Short id s ∧
      FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n) ∧
      (∀ n, Safe C m (2^b) n (Lift.dim κ b n) (s n)) ∧
      ∃ a : ℝ, 0 ≤ a ∧ a < ((191979/100000:ℚ):ℝ) ∧ ∃ K : ℕ, ∀ n : ℕ,
        ((2^(Lift.dim κ b n)*meter l (s n) : ℕ):ℝ) ≤ K * ((n:ℝ)+2)^a := by
  filter_upwards [Schedule.choose (κ := κ) (b := 1097334*κ+10) le_rfl
    (m := 4000000) le_rfl] with l hl
  exact fun D C => ⟨1097334*κ+10, 4000000, Schedule.steps l, hl D C⟩

end Boost

#print axioms Boost.schedule_exists
