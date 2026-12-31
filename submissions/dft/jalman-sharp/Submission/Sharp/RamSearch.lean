import Submission.CostCalculus
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

/-! # Bounded search in the verifier RAM

The loop records one plus the largest successful index, or zero if
there has been none. This implements both bounded universal quantification
and witness extraction without a scalar equality test.
-/
namespace Sharp.Ram
open OAI.PowerSaving RAM Bench Ty

noncomputable section
open Classical

def lastHit (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | j+1 => if P j then j+1 else lastHit P j

theorem lastHit_le (P : ℕ → Prop) (n : ℕ) : lastHit P n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [lastHit]; split <;> omega

theorem lastHit_zero (P : ℕ → Prop) (n : ℕ) :
    lastHit P n = 0 ↔ ∀ j, j < n → ¬ P j := by
  induction n with
  | zero => simp [lastHit]
  | succ n ih =>
    rw [lastHit]
    by_cases h : P n
    · simp only [h, ite_true]
      exact iff_of_false (Nat.succ_ne_zero _) (fun h' => h' n (Nat.lt_succ_self _) h)
    · rw [ite_eq_right h, ih]
      exact ⟨fun a j hj => if e : j = n then e.symm ▸ h else a j (by omega),
        fun a j hj => a j (Nat.lt_succ_of_lt hj)⟩

theorem lastHit_spec {P : ℕ → Prop} {n : ℕ} (h : ∃ j < n, P j) :
    P (lastHit P n - 1) := by
  induction n with
  | zero => obtain ⟨_,hj,_⟩ := h; omega
  | succ n ih =>
    rw [lastHit]
    split
    · exact ‹P n›
    · rename_i hn
      obtain ⟨j,hj,hP⟩ := h
      have h' : j ≠ n := by intro e; exact hn (e ▸ hP)
      exact ih ⟨j,by omega,hP⟩
variable [Scalar] {mode : Bool} {ι : Type} {b : Bench mode ι} {n u : ι → ℕ}

theorem polyPow (hu : b.PolyWord u) (hn : b.PolyWord n) (pos : ∀ i, 0 < u i)
    (size : Small b.size (fun i => u i ^ n i)) :
    b.PolyWord (fun i => u i ^ n i) := by
  let state i j := u i ^ j
  refine ⟨loop (t:=w) hn state (Can.wc 1) ?_, size⟩
  let d := b.climbs n w state
  have v : d.PolyWord (fun j => state j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b n b.size state, (size.reindex During.i).mono fun j =>
      Nat.pow_le_pow_right (pos j.i) (Nat.le_of_lt j.hj)⟩
  exact (v.mul (hu.transfer (.climbs (t:=w) b n state))).dry.congr fun _ => (Nat.pow_succ ..).symm

theorem polyLast {P : ι → ℕ → Prop} (hn : b.PolyWord n)
    (check : (b.scan n).Decides fun d => P d.i d.j) :
    b.PolyWord fun i => lastHit (P i) (n i) := by
  let state i j := lastHit (P i) j
  refine ⟨loop (t:=w) hn state (Can.wc 0) ?_,hn.small.mono (fun _ => lastHit_le ..)⟩
  let d := b.climbs n w state
  have v : d.PolyWord (fun j => state j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b n b.size state, (hn.small.reindex During.i).mono fun j =>
      Nat.le_trans (lastHit_le ..) (Nat.le_of_lt j.hj)⟩
  have reads : d.FreeReads (b.scan n) id :=
    ⟨Can.first.pair Can.second.fst, Small.self _⟩
  have decide : d.Decides (fun j => P j.i j.j) := by
    obtain ⟨x,hx,eqn⟩ := check
    exact ⟨x, hx.transfer reads, eqn⟩
  have index : d.PolyWord During.j := climbIndex (t:=w) hn state
  exact (iteN decide (index.add (.wc 1)) v).dry.congr fun _ => by simp only [state,lastHit]

theorem polyAll {P : ι → ℕ → Prop} (hn : b.PolyWord n)
    (check : (b.scan n).Decides fun d => P d.i d.j) :
    b.Decides fun i => ∀ j, j < n i → P i j := by
  have a := polyLast (P:=fun i j => ¬ P i j) hn check.neg
  exact (Decides.eq a (.wc 0)).of_iff fun i => by simp [lastHit_zero]
end
end Sharp.Ram
