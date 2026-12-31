import Submission.Sharp.PowerPanel
import Submission.Sharp.ClockBase
import Submission.Sharp.ClusterCoarse

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Iterating logarithmic reduction without changing the chosen saving ratio -/
namespace Sharp
open Finset
noncomputable section

open Filter
variable {t b a : ℕ}
variable {L : ℕ}

theorem saving (_ha : 1 ≤ a) (_hl : 1 ≤ L) (t b : ℕ) :
    L*(b+t/(a*L)+1) ≤ L*(b+1) + t/a := by
  rw [← Nat.div_div_eq_div_mul]
  linarith only [Nat.mul_div_le (t/a) L]
end
end Sharp

/-! # Two logarithmic width reductions eliminate one exponential from the bounds -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

open Filter
variable {p q e P u k : ℕ}
variable {h w : ℕ → ℕ}

theorem tower.increment (e m n : ℕ) : tower e m + n ≤ tower e (m+n) := by
  induction n with
  | zero => simp
  | succ n ih => exact lt_of_le_of_lt ih (tower.strict e (Nat.lt_succ_self _))

theorem two_logs (p : Poly Nat.log2 w) (top : Tendsto w atTop atTop) (k : ℕ) :
    ∀ᶠ m in atTop, big k (w (w m)) ≤ m.log2 := by
  have q := p.log_of_pow.chain ((p.bigOf k).pull top)
  obtain ⟨j,h⟩ := q
  filter_upwards [h,logTop.eventually (under_log j)] with m e u
  exact e.trans u

def level (e P m : ℕ) := tower e (big P m)

theorem level.one (e P m : ℕ) : 1 ≤ level e P m :=
  (big_pos _ _).trans (tower.input ..)
end
end Sharp

/-! # An exact batch with arbitrarily small recursive coefficient -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {e C D P u s c : ℕ}

open Panel Panel.Long

theorem Fit.budget {R : Panel C m} (fit : Fit R c P D) :
    big P R.w + R.bits c ≤ big (P+1) m := by
  have pd := depth_pos C c
  have u := R.hm
  have s : R.bits c + R.w ≤ m := by
    apply (Nat.pow_le_pow_iff_left (show depth C c ≠ 0 from by omega)).mp
    exact fit.size.trans (Nat.pow_le_pow_right u (Nat.sub_le ..))
  have mid : m+1 ≤ big P m * (m+1) := Nat.le_mul_of_pos_left _ (big_pos ..)
  have endp : big (P+1) m = big P m * (m+1) + big P m := by unfold big; ring
  rw [endp]
  have e := big_mono (le_refl P) fit.smaller.le
  omega
end
end Sharp

/-! # A fixed number of power reductions brings the batch below the width -/
namespace Sharp
open Finset
noncomputable section

variable {n m : ℕ}

open Filter
variable {e D : ℕ}
variable {h : ℕ → ℕ}
open Panel

namespace Ladder
variable {d T : ℕ}

theorem fit (hd : 1 ≤ D) (le : D ≤ d) (pos : 1 ≤ T)
    (bound : m ≤ T^(d+1)) (h : n^D ≤ m^(D-1)) :
    n ≤ T^d := by
  apply (Nat.pow_le_pow_iff_left (show D ≠ 0 by omega)).mp
  apply (h.trans (Nat.pow_le_pow_left bound _)).trans
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right pos
  have e : (d+1)*(D-1+1) = (d+1)*D := by rw [Nat.sub_add_cancel hd]
  linarith only [e,le]
end Ladder
end
end Sharp

/-! # A single exact Walsh transform in square-root logarithmic overhead -/
namespace Sharp
open Finset
noncomputable section

variable {m : ℕ}

open Filter
variable {p t b v : ℕ}

theorem half_price (m b : ℕ) (hm : 1 ≤ m) :
    let t := 8*(b+1)
    let v := (m/2).sqrt*(b+t/8)
    2*v+2*v+2 ≤ m.sqrt*t := by
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide)]
  have le := Nat.sqrt_le_sqrt (Nat.div_le_self m 2)
  have p : 1 ≤ m.sqrt := Nat.sqrt_pos.mpr hm
  linarith only [Nat.mul_le_mul_right b le,le,p]
end
end Sharp
