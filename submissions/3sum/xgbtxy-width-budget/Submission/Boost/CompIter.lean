/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompLoop

namespace Boost.RAM

variable {B n r len : ℕ} {p : Cmd} {H : Holes} {s origin : State} {e : Val}
  {cost : Fin len → ℕ} {f : ℕ → Val}

def Cmd.iterBody (r : ℕ) (p : Cmd) :=
  .make (r+5) (r+1) (r+3) ;;ₘ .make (r+6) (r+5) r ;;ₘ p ;;ₘ .mov r (r+6)

def Cmd.iter (r : ℕ) (p : Cmd) :=
  .unpack r (r+1) r (r+2) ;;ₘ .unpack (r+1) (r+1) (r+2) (r+3) ;;ₘ
    .count r (.iterBody r p)

theorem Ctx.arg (c : Ctx B n r len H origin e s) (hb : 1 < B) {i : ℕ} (hi : s.reg (r+3) = i) :
    ∃ v, Runs B (.make (r+5) (r+1) (r+3)) s v 6 ∧ Frame (r+5) s v ∧
      Rep B H v (v.reg (r+5)) (.pair e (.nat i)) := by
  apply make_run hb c.good (by omega) (by omega) c.env
  rw [hi]; exact .num _

theorem iter_step (hb : 1 < B) (i : Fin len)
    (body : Eval B n (r+6) (.pair (.pair e (.nat i.val)) (f i.val)) (f (i.val+1)) p (cost i))
    (c : Ctx B n r len H origin e s) (h : Rep B H s (s.reg r) (f i.val)) (hi : s.reg (r+3) = i.val) :
    ∃ z, Runs B (.iterBody r p) s z (6 + (6 + (cost i + 1))) ∧ Ctx B n r len H origin e z ∧
      Rep B H z (z.reg r) (f (i.val+1)) ∧ z.reg (r+3) = i.val := by
  obtain ⟨v,a,fa,hv⟩ := c.arg hb hi
  obtain ⟨w,b,fb,hw⟩ := make_run hb (c.good.next fa) (r := r+6) (by omega) (by omega)
    hv (h.keep fa (by omega))
  obtain ⟨x,l,fl,hx⟩ := body ((c.good.next fa).next fb) hw
  have fx := fa.trans ((fb.trans fl).lower (by omega))
  let z := x.put r (x.reg (r+6))
  have fz : Frame r x z := Frame.put _ _ (le_refl _)
  have cx := c.next fx (by omega)
  refine ⟨z,a.seq (b.seq (l.seq (.mov x _ _))),
    ⟨cx.good.next fz,cx.frame.trans fz,?_,?_⟩,?_,?_⟩
  · dsimp only [z]; rw [put_other _ _ _ (by omega)]; exact cx.env.next fz
  · dsimp only [z]; rw [put_other _ _ _ (by omega),cx.limit]
  · dsimp only [z]; rw [put_self]; exact hx.next fz
  · dsimp only [z]; rw [put_other _ _ _ (by omega),fx.reg _ (by omega),hi]

def iterCost (cost : Fin len → ℕ) := 4 + (4 + countCost (fun i => 6 + (6 + (cost i + 1))))

theorem Eval.iter (hb : 1 < B) (hl : len ≤ B)
    (body : ∀ i : Fin len, Eval B n (r+6) (.pair (.pair e (.nat i.val)) (f i.val))
      (f (i.val+1)) p (cost i)) :
    Eval B n r (.pair (.pair e (.nat len)) (f 0)) (f len) (.iter r p) (iterCost cost) := by
  intro s H hs he
  obtain ⟨v,a,fa,hv,hinit⟩ := unpack_run hb he (i := r+1) (j := r) (k := r+2)
    (by omega) (le_refl _) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w,b,fb,hw,hlim⟩ := unpack_run hb hv (i := r+1) (j := r+2) (k := r+3)
    (le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cw : Ctx B n r len H s e w :=
    ⟨(hs.next fa).next fb,fa.trans (fb.lower (by omega)),hw,hlim.num_eq⟩
  obtain ⟨z,l,cz,hz⟩ := count_run (p := .iterBody r p) hl (fun i => 6 + (6 + (cost i + 1)))
    (fun i v => Rep B H v (v.reg r) (f i)) (fun _ _ _ h fr => h.keep fr (by omega))
    (fun i _ c h hi => iter_step (f := f) (cost := cost) hb i (body i) c h hi)
    cw (hinit.keep fb (by omega))
  exact ⟨z,a.seq (b.seq l),cz.frame,hz⟩

end Boost.RAM
