/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompPair
import Mathlib.Algebra.BigOperators.Fin

namespace Boost.RAM

variable {B n r j len test : ℕ} {p : Cmd} {H : Holes} {s v z origin : State} {e : Val}

theorem loop_run (cost : Fin len → ℕ) (Inv : ℕ → State → Prop)
    (check : ∀ i, i ≤ len → ∀ s, Inv i s → (s.reg test).natAbs ≤ B ∧ (s.reg test < 0 ↔ i < len))
    (step : ∀ i : Fin len, ∀ s, Inv i.val s → ∃ v, Runs B p s v (cost i) ∧ Inv (i.val+1) v)
    (hi : Inv 0 s) :
    ∃ z, Runs B (.loop test p) s z ((∑ i, (cost i + 2)) + 2) ∧ Inv len z := by
  induction len generalizing s Inv with
  | zero =>
    obtain ⟨h,h'⟩ := check 0 le_rfl s hi
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add]
    exact ⟨s,.stop s test _ h (mt h'.mp (by omega)),hi⟩
  | succ k ih =>
    obtain ⟨h,h'⟩ := check 0 (by omega) s hi
    obtain ⟨v,hv,iv⟩ := step 0 s hi
    obtain ⟨z,hz,iz⟩ := ih (s := v) (fun i => cost i.succ) (fun j => Inv (j+1))
      (fun j hj s hs => by simpa using check (j+1) (by omega) s hs)
      (fun i => step i.succ) iv
    rw [Fin.sum_univ_succ, Nat.add_assoc]
    exact ⟨z,.more test h (h'.mpr (by omega)) hv hz,iz⟩

structure Ctx (B n r len : ℕ) (H : Holes) (origin : State) (e : Val) (s : State) : Prop where
  good : Good n H s
  frame : Frame r origin s
  env : Rep B H s (s.reg (r+1)) e
  limit : s.reg (r+2) = len

theorem Ctx.next {k : ℕ} (c : Ctx B n r len H origin e s) (f : Frame k s v) (hk : r+2 < k) :
    Ctx B n r len H origin e v :=
  ⟨c.good.next f, c.frame.trans (f.lower (by omega)), c.env.keep f (by omega),
    (f.reg _ hk).trans c.limit⟩

def Cmd.testInit (r : ℕ) : Cmd :=
  .bin .minus (r+3) (r+3) (r+3) ;;ₘ .bin .minus (r+4) (r+3) (r+2)

def Cmd.testNext (r : ℕ) : Cmd :=
  .one (r+4) ;;ₘ .bin .plus (r+3) (r+3) (r+4) ;;ₘ .bin .minus (r+4) (r+3) (r+2)

theorem init_test (B) (hl : s.reg (r+2) = len) :
    ∃ z, Runs B (.testInit r) s z 2 ∧ Frame (r+3) s z ∧
      z.reg (r+3) = 0 ∧ z.reg (r+4) = 0 - (len : ℤ) := by
  refine ⟨_,(Runs.bin s _ _ _ _).seq (.bin _ _ _ _ _),
    (Frame.put s _ (le_refl _)).set _ (by omega),?_,?_⟩
  · rw [put_other _ _ _ (by omega),put_self]; exact Int.sub_self _
  · rw [put_self,put_self,put_other _ _ _ (by omega),hl]
    simp only [Arith.eval,Int.sub_self]

theorem next_test (B) (hl : s.reg (r+2) = len) (hi : s.reg (r+3) = j) :
    ∃ z, Runs B (.testNext r) s z 3 ∧ Frame (r+3) s z ∧
      z.reg (r+3) = ↑(j+1 : ℕ) ∧ z.reg (r+4) = ↑(j+1 : ℕ) - (len : ℤ) := by
  refine ⟨_,(Runs.one s _).seq ((Runs.bin _ _ _ _ _).seq (.bin _ _ _ _ _)),
    ((Frame.put s _ (by omega : r+3 ≤ r+4)).set _ (le_refl _)).set _ (by omega),?_,?_⟩
  · rw [put_other _ _ _ (by omega),put_self,put_self,put_other _ _ _ (by omega),hi,Int.natCast_add]; rfl
  · rw [put_self,put_self,put_self,put_other _ _ _ (by omega),put_other _ _ _ (by omega),
      put_other _ _ _ (by omega),hl,hi,Int.natCast_add]; rfl

def Cmd.count (r : ℕ) (p : Cmd) : Cmd :=
  .testInit r ;;ₘ .loop (r+4) (p ;;ₘ .testNext r)

def countCost (cost : Fin len → ℕ) := 2 + ((∑ i, (cost i + 3 + 2)) + 2)

theorem count_run (hl : len ≤ B) (cost : Fin len → ℕ) (Acc : ℕ → State → Prop)
    (stable : ∀ i s v, Acc i s → Frame (r+3) s v → Acc i v)
    (step : ∀ i : Fin len, ∀ s, Ctx B n r len H origin e s → Acc i.val s → s.reg (r+3) = i.val →
      ∃ v, Runs B p s v (cost i) ∧ Ctx B n r len H origin e v ∧ Acc (i.val+1) v ∧ v.reg (r+3) = i.val)
    (cs : Ctx B n r len H origin e s) (hs : Acc 0 s) :
    ∃ z, Runs B (.count r p) s z (countCost cost) ∧ Ctx B n r len H origin e z ∧ Acc len z := by
  let Inv := fun i : ℕ => fun v : State => Ctx B n r len H origin e v ∧ Acc i v ∧
    v.reg (r+3) = i ∧ v.reg (r+4) = (i:ℤ) - len
  have check : ∀ i, i ≤ len → ∀ v, Inv i v →
      (v.reg (r+4)).natAbs ≤ B ∧ (v.reg (r+4) < 0 ↔ i < len) := by
    intro i hi v hv
    rw [hv.2.2.2]; omega
  have step' : ∀ i : Fin len, ∀ v, Inv i.val v →
      ∃ z, Runs B (p ;;ₘ .testNext r) v z (cost i + 3) ∧ Inv (i.val+1) z := by
    rintro i v ⟨cv,hv,hidx,_⟩
    obtain ⟨w,a,cw,hw,iw⟩ := step i v cv hv hidx
    obtain ⟨z,b,fr,hz,hz'⟩ := next_test B cw.limit iw
    exact ⟨z,a.seq b,cw.next fr (by omega),stable _ _ _ hw fr,hz,hz'⟩
  obtain ⟨v,run,fv,hv,hv'⟩ := init_test B cs.limit
  obtain ⟨z,b,cz,hz,_⟩ := loop_run (s := v) (fun i => cost i+3) Inv check step'
    ⟨cs.next fv (by omega),stable 0 _ _ hs fv,hv,hv'⟩
  exact ⟨z,run.seq b,cz,hz⟩

end Boost.RAM
