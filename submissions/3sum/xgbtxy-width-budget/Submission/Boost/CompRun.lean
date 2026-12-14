/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompBoot
import Submission.Boost.CompCan

namespace Boost.RAM
open EndStatement

variable {B W pc κ n d k t : ℕ} {P : List Instr} {z : State} {p : Cmd}

def finish (pc : ℕ) : List Instr :=
  [.sub (-5) (-2) (-5)] ++ ([.bltz (-5) (pc+3)] ++ ([.reject] ++ [.accept]))

theorem finish_run (a : At P pc (finish pc)) (hw : 0 < W)
    (h : (z.reg 0).natAbs < 2^(W-1)) (B t : ℕ) :
    ∃ m, exec P (t+3) pc (pack B W z) = some (decide (0 < z.reg 0),m) := by
  unfold finish at a
  have start := a.left.get
  have cond := a.right.left.get
  have reject := a.right.right.left.get
  have accept := a.right.right.right.get
  simp only [List.length_singleton] at cond reject accept
  let m := wr (pack B W z) (-5) (BitVec.ofInt W (0 - z.reg 0))
  have hm : (m (-5)).toInt = 0 - z.reg 0 := by
    change (BitVec.ofInt W (0 - z.reg 0)).toInt = _
    exact signed hw (by simpa using h)
  refine ⟨m,?_⟩
  rw [exec,start]
  change exec P (t+2) (pc+1) (wr (pack B W z) (-5) (BitVec.ofInt W 0 - BitVec.ofInt W (z.reg 0))) = _
  rw [← of_sub]
  rw [exec,cond]
  change exec P (t+1) (if (m (-5)).toInt < 0 then pc+3 else pc+1+1) m = _
  rw [hm]
  by_cases hn : 0 < z.reg 0
  · rw [if_pos (by omega),exec,accept,decide_eq_true hn]
  · rw [if_neg (by omega),exec,reject,decide_eq_false hn]

def program (d : ℕ) (p : Cmd) :=
  boot (d+1) ++ (p.code (boot (d+1)).length ++ finish ((boot (d+1)).length+p.span))

def block (n d : ℕ) := (n+2)^(d+1)

def duration (d k n t : ℕ) := d+1+6 + fuel n t k + 3

theorem block_gt (n d : ℕ) : (n+2)^d < block n d := by
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem block_size (n d : ℕ) : n+2 ≤ block n d := by
  have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ d+1 by omega)
  rwa [Nat.pow_one] at h

theorem program_correct (u : Input κ) (hw : 0 < W)
    (eval : Eval (block u.n d) u.n 0 u.env u.out p (fuel u.n t k))
    (T : ℕ) (ht : duration d k u.n t ≤ T)
    (hs : block u.n d + 1 + T * block u.n d ≤ 2^(W-1)) :
    ThreeSum.SolvedBy u.x (program d p) W T := by
  let B := block u.n d
  have hb : u.n+2 ≤ B := block_size _ _
  have h0 : At (program d p) 0 (program d p) := ⟨[],[],rfl,by simp⟩
  unfold program at h0
  have ha := h0.left
  have hp := h0.right.left
  have hf := h0.right.right
  rw [Nat.zero_add] at hp
  rw [Nat.zero_add,Cmd.length] at hf
  have start := boot_run u W ha
  obtain ⟨z,run,_,out⟩ := eval (initial_good u (by omega)) (initial_rep u B)
  unfold duration at ht
  change B + 1 + T * B ≤ _ at hs
  have hw' : 1 < (2:ℕ)^(W-1) := by omega
  have mid := run.sim hw (show B < _ by omega) hw' (room hs (by omega)) hp
  obtain ⟨c,hc,he⟩ := start.trans mid
  classical
  have hx : z.reg 0 = if u.yes then 1 else 0 := out.num_eq
  have small : (z.reg 0).natAbs < 2^(W-1) := by rw [hx]; split <;> omega
  have hiff : decide (0 < z.reg 0) = true ↔ u.yes := by
    rw [decide_eq_true_eq,hx]; by_cases h : u.yes <;> simp [h]
  have htime : c + (T-c-3 + 3) = T := by omega
  obtain ⟨m,hm⟩ := finish_run hf hw small B (T-c-3)
  refine ⟨_,m,?_,hiff,True.intro⟩
  rw [← htime]
  exact (he _).trans hm

end Boost.RAM
