/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompLoop

namespace Boost.RAM

variable {B n r j : ℕ} {s v : State} {e : Val}

def Cmd.logInit (r : ℕ) : Cmd :=
  .size (r+3) ;;ₘ .one (r+2) ;;ₘ .bin .plus (r+3) (r+3) (r+2) ;;ₘ
  .bin .minus r r r ;;ₘ .bin .plus (r+1) (r+2) (r+2) ;;ₘ .bin .minus (r+4) (r+1) (r+3)

def Cmd.logBody (r : ℕ) : Cmd :=
  .bin .plus r r (r+2) ;;ₘ .bin .plus (r+1) (r+1) (r+1) ;;ₘ .bin .minus (r+4) (r+1) (r+3)

def Cmd.logSize (r : ℕ) := .logInit r ;;ₘ Cmd.loop (r+4) (.logBody r)

structure LogInv (s : State) (r n j : ℕ) (v : State) : Prop where
  frame : Frame r s v
  counter : v.reg r = j
  power : v.reg (r+1) = ↑(2^(j+1) : ℕ)
  one : v.reg (r+2) = 1
  limit : v.reg (r+3) = (n:ℤ)+1
  test : v.reg (r+4) = ↑(2^(j+1) : ℕ) - ((n:ℤ)+1)

theorem log_init (r B : ℕ) (h : s.mem 0 = n) :
    ∃ v, Runs B (.logInit r) s v 6 ∧ LogInv s r n 0 v := by
  refine ⟨_,(Runs.size s _).seq ((Runs.one _ _).seq ((Runs.bin _ _ _ _ _).seq
    ((Runs.bin _ _ _ _ _).seq ((Runs.bin _ _ _ _ _).seq (Runs.bin _ _ _ _ _))))),
    ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact (((((Frame.put s _ (by omega : r ≤ r+3)).set _ (by omega)).set _ (by omega)).set _
      (le_refl _)).set _ (by omega)).set _ (by omega)
  all_goals simp [State.put,Arith.eval,h]

theorem log_step (B : ℕ) (h : LogInv s r n j v) :
    ∃ z, Runs B (.logBody r) v z 3 ∧ LogInv s r n (j+1) z := by
  refine ⟨_,(Runs.bin v _ _ _ _).seq ((Runs.bin _ _ _ _ _).seq (.bin _ _ _ _ _)),
    ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact ((h.frame.set _ (le_refl _)).set _ (by omega)).set _ (by omega)
  all_goals simp [State.put,Arith.eval,h.counter,h.power,h.one,h.limit, Nat.pow_succ] <;> omega

theorem log_check (hb : 2*(n+1) ≤ B) (hj : j ≤ n.log2) (h : LogInv s r n j v) :
    (v.reg (r+4)).natAbs ≤ B ∧ (v.reg (r+4) < 0 ↔ j < n.log2) := by
  rw [h.test, Nat.log2_eq_log_two] at *
  have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (Nat.pow_log_le_add_one 2 n)
  constructor
  · rw [Nat.pow_succ]; omega
  · by_cases hn : n = 0
    · subst n; simp at hj; subst j; decide
    · rw [← Nat.succ_le_iff,Nat.le_log_iff_pow_le (by decide) hn]; omega

theorem Eval.logSize (hb : 2*(n+1) ≤ B) :
    Eval B n r e (.nat n.log2) (.logSize r) (6 + (n.log2 * 5 + 2)) := by
  intro s H hs _
  obtain ⟨v,a,hv⟩ := log_init r B hs.size
  obtain ⟨z,b,hz⟩ := loop_run (s := v) (len := n.log2) (fun _ => 3) (LogInv s r n)
    (fun _ hi _ h => log_check hb hi h) (fun _ _ h => log_step B h) hv
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b
  refine ⟨z,a.seq b,hz.frame,?_⟩
  rw [hz.counter]; exact .num _

end Boost.RAM
