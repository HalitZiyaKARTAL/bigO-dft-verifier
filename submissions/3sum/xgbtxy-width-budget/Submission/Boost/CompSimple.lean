/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompPair

namespace Boost.RAM

variable {B n r j t u : ℕ} {H : Holes} {s : State} {e f : Val} {p q : Cmd}

theorem Eval.skip : Eval B n r e e .skip 0 :=
  fun {_ _} _ h => ⟨_,.skip _,Frame.refl _ _,h⟩

theorem Eval.size : Eval B n r e (.nat n) (.size r) 1 := by
  intro s H hs _
  refine ⟨_,.size s r,Frame.put _ _ (le_refl _),?_⟩
  rw [put_self, hs.size]; exact .num _

theorem Eval.zero : Eval B n r e (.num 0) (.bin .minus r r r) 1 := by
  intro s H _ _
  refine ⟨_,.bin s _ _ _ _,Frame.put _ _ (le_refl _),?_⟩
  simp only [put_self, Arith.eval, Int.sub_self]; exact .num _

theorem Eval.shift (op : Arith) (x : ℤ) : Eval B n r (.num x) (.num (op.eval x 1))
    (.one (r+1) ;;ₘ .bin op r r (r+1)) 2 := by
  intro s H _ he
  refine ⟨_,(Runs.one s _).seq (.bin _ _ _ _ _),
    (Frame.put s _ (by omega : r ≤ r+1)).set _ (le_refl _),?_⟩
  rw [put_self,put_self,put_other _ _ _ (by omega),he.num_eq]; exact .num _

theorem const_run (r : ℕ) (c : ℤ) : ∃ p t, ∀ B n e, Eval B n r e (.num c) p t := by
  induction c using Int.induction_on with
  | zero => exact ⟨_,_,fun _ _ _ => Eval.zero⟩
  | succ i ih =>
    obtain ⟨p,t,h⟩ := ih
    exact ⟨_,_,fun B n e => Eval.seq (h B n e) (Eval.shift .plus _)⟩
  | pred i ih =>
    obtain ⟨p,t,h⟩ := ih
    exact ⟨_,_,fun B n e => Eval.seq (h B n e) (Eval.shift .minus _)⟩

theorem Eval.fst (hb : 1 < B) : Eval B n r (.pair e f) e (.unpack r r (r+1) (r+2)) 4 := by
  intro s H _ he
  obtain ⟨z,run,fr,hz,_⟩ := unpack_run hb he (i := r) (j := r+1) (k := r+2)
    (le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨z,run,fr,hz⟩

theorem Eval.snd (hb : 1 < B) : Eval B n r (.pair e f) f (.unpack r (r+1) r (r+2)) 4 := by
  intro s H _ he
  obtain ⟨z,run,fr,_,hz⟩ := unpack_run hb he (i := r+1) (j := r) (k := r+2)
    (by omega) (le_refl _) (by omega) (by omega) (by omega) (by omega)
  exact ⟨z,run,fr,hz⟩

theorem Eval.arith (hb : 1 < B) (op : Arith) (a b : ℤ) :
    Eval B n r (.pair (.num a) (.num b)) (.num (op.eval a b))
      (.unpack r r (r+1) (r+2) ;;ₘ .bin op r r (r+1)) 5 := by
  intro s H _ he
  obtain ⟨z,run,fr,hx,hy⟩ := unpack_run hb he (i := r) (j := r+1) (k := r+2)
    (le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,run.seq (.bin z op _ _ _), fr.set _ (le_refl _),?_⟩
  rw [put_self,hx.num_eq,hy.num_eq]; exact .num _

theorem Eval.read (hb : 1 < B) (a : ℕ → Val) (hj : j < B) :
    Eval B n r (.pair (.arr a) (.nat j)) (a j)
      (.unpack r r (r+1) (r+2) ;;ₘ .bin .plus r r (r+1) ;;ₘ .load r r) 6 := by
  intro s H _ he
  obtain ⟨z,run,fr,hx,hy⟩ := unpack_run hb he (i := r) (j := r+1) (k := r+2)
    (le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨base,hbase,hle,hitems⟩ := hx.array
  let v := z.put r (Arith.plus.eval (z.reg r) (z.reg (r+1)))
  have hv : v.reg r = ↑(base+j : ℕ) := by
    dsimp only [v]; rw [put_self,Arith.eval,hbase,hy.num_eq,Int.natCast_add]
  have hfv : Frame r z v := Frame.put _ _ (le_refl _)
  refine ⟨_,run.seq ((Runs.bin z .plus r r (r+1)).seq
    (.load r r hv (show base+j < z.hp by omega))),fr.trans (hfv.set _ (le_refl _)),?_⟩
  rw [put_self]
  exact (hitems j hj).next (hfv.set _ (le_refl _))

theorem Eval.branch (hb : 1 < B) (a : ℤ) (ha : a.natAbs ≤ B)
    (hp : a < 0 → Eval B n r e f p t) (hq : ¬a < 0 → Eval B n r e f q t) :
    Eval B n r (.pair (.num a) e) f
      (.unpack r (r+1) r (r+2) ;;ₘ .cond (r+1) p q) (4 + (t + 2)) := by
  intro s H hs he
  obtain ⟨z,run,fr,hx,hy⟩ := unpack_run hb he (i := r+1) (j := r) (k := r+2)
    (by omega) (le_refl _) (by omega) (by omega) (by omega) (by omega)
  have bound : (z.reg (r+1)).natAbs ≤ B := hx.num_eq.symm ▸ ha
  by_cases hn : a < 0
  · obtain ⟨v,b,fv,hv⟩ := hp hn (hs.next fr) hy
    exact ⟨v,run.seq (.yes _ _ bound (by rwa [hx.num_eq]) b),fr.trans fv,hv⟩
  · obtain ⟨v,b,fv,hv⟩ := hq hn (hs.next fr) hy
    exact ⟨v,run.seq (.no _ _ bound (by rwa [hx.num_eq]) b),fr.trans fv,hv⟩

end Boost.RAM
