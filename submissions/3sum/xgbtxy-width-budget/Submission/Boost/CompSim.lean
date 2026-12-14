/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompCode

namespace Boost.RAM
open EndStatement

variable {B W t u pc : ℕ} {p q : Cmd} {s v z : State} {P : List Instr}

theorem sign_reg (hw : 0 < W) (hb : B < 2^(W-1)) {j : ℕ} (h : (s.reg j).natAbs ≤ B) :
    (pack B W s (rr j)).toInt = s.reg j := signed hw (h.trans_lt hb)

theorem sign_neg (hw : 0 < W) (hone : 1 < (2:ℕ)^(W-1)) (B) (s : State) :
    (pack B W s (-1)).toInt < 0 := by
  change (BitVec.ofInt W (-1)).toInt < 0
  rw [signed (x := -1) hw (by simpa using hone)]; decide

theorem room {a b c d : ℕ} (h : a + b * B ≤ c) (h' : d ≤ b) : a + d * B ≤ c :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h') _) h

theorem room' {a b c d e : ℕ} (h : a + b * B ≤ c) (h' : e + d ≤ b) {v : ℕ}
    (hv : v ≤ a + e * B) : v + d * B ≤ c := by
  have hh := room h h'
  rw [Nat.add_mul] at hh
  omega

theorem Runs.sim (a : Runs B p s z t) (hw : 0 < W) (hb : B < 2^(W-1))
    (hone : 1 < (2:ℕ)^(W-1)) (hsp : s.hp + t * B ≤ 2^(W-1)) (atp : At P pc (p.code pc)) :
    Steps P pc (pack B W s) (pc + p.span) (pack B W z) t := by
  induction a generalizing pc with
  | skip => exact Steps.refl _ _ _
  | one s r =>
    apply Steps.one; intro fuel
    rw [exec, atp.get, pack_put]; rfl
  | mov s r j =>
    apply Steps.one; intro fuel
    rw [exec, atp.get, pack_put]
    change exec P fuel (pc+1) (wr _ _ (_ + 0#W)) = _
    rw [BitVec.add_zero]; rfl
  | size s r =>
    apply Steps.one; intro fuel
    rw [exec, atp.get, pack_put]
    change exec P fuel (pc+1) (wr _ _ (pack B W s (0#W).toInt)) = _
    rw [BitVec.toInt_zero]; rfl
  | bin s op r j k =>
    apply Steps.one; intro fuel
    cases op <;> rw [exec, atp.get, pack_put] <;>
      simp only [Arith.eval, BitVec.ofInt_add, of_sub, BitVec.ofInt_mul] <;> rfl
  | @load s r j addr ha h =>
    have he : (pack B W s (rr j)).toInt = addr := by
      rw [pack_reg, ha, signed hw (by omega)]
    apply Steps.one; intro fuel
    rw [exec, atp.get, pack_put]; simp only [he]; rfl
  | @store s j k addr ha h =>
    have he : (pack B W s (rr j)).toInt = addr := by
      rw [pack_reg, ha, signed hw (by omega)]
    apply Steps.one; intro fuel
    rw [exec, atp.get, pack_write]; simp only [he]; rfl
  | alloc s r =>
    rw [Cmd.code] at atp
    have step : Steps P pc (pack B W s) (pc+1) (pack B W (s.put r s.hp)) 1 := by
      apply Steps.one; intro fuel
      rw [exec, atp.left.get, pack_put]
      change exec P fuel (pc+1) (wr _ _ (_ + 0#W)) = _
      rw [BitVec.add_zero]; rfl
    refine step.trans (t := 1) (u := 1) ?_
    apply Steps.one; intro fuel
    have hr := atp.right.get
    rw [List.length_singleton] at hr
    rw [exec, hr, pack_bump, Int.natCast_add, BitVec.ofInt_add]; rfl
  | @seq s v z t u p q a b iha ihb =>
    rw [Cmd.code] at atp
    have hq := atp.right
    rw [Cmd.length] at hq
    rw [Cmd.span, ← Nat.add_assoc]
    exact (iha (room hsp (by omega)) atp.left).trans
      (ihb (room' hsp (le_refl _) a.space) hq)
  | @yes s z t p j q h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Steps.jump atp.left (show (pack B W s (rr j)).toInt < 0 by
      rw [sign_reg hw hb h]; exact hn)
    have hp := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp
    have hh := hj.trans (ih (room hsp (by omega)) hp)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | @no s z t q j p h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Steps.pass atp.left (show ¬ (pack B W s (rr j)).toInt < 0 by
      rw [sign_reg hw hb h]; exact hn)
    have hq := atp.right.left
    have he := atp.right.right.left
    simp only [List.length_singleton, Cmd.length] at hq he
    have hh := (hj.trans (ih (room hsp (by omega)) hq)).trans (Steps.jump he (sign_neg hw hone B z))
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | stop s j p h hn =>
    rw [Cmd.code] at atp
    have hj := Steps.pass atp.left (show ¬ (pack B W s (rr j)).toInt < 0 by
      rw [sign_reg hw hb h]; exact hn)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hj.trans (Steps.jump atp.right.left (sign_neg hw hone B s))
  | @more s v z t u p j h hn a b iha ihb =>
    have tail := ihb (room' hsp (by omega) a.space) atp
    rw [Cmd.code] at atp
    have hj := Steps.jump atp.left (show (pack B W s (rr j)).toInt < 0 by
      rw [sign_reg hw hb h]; exact hn)
    have hp := atp.right.right.left
    have he := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp he
    have hh := (hj.trans (iha (room hsp (by omega)) hp)).trans (Steps.jump he (sign_neg hw hone B v))
    exact (hh.trans tail).mono (by omega)
  | mono _ h ih => exact (ih (room hsp h) atp).mono h

end Boost.RAM
