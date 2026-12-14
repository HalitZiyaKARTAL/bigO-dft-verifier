/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompRep

namespace Boost.RAM

variable {B n r i j k src t u : ℕ} {H : Holes} {s : State} {e f g : Val} {p q : Cmd}

def Cmd.unpack (src i j k : ℕ) : Cmd :=
  .one k ;;ₘ .bin .plus k src k ;;ₘ .load i src ;;ₘ .load j k

theorem unpack_run (hb : 1 < B) (h : Rep B H s (s.reg src) (.pair e f))
    (hi : r ≤ i) (hj : r ≤ j) (hk : r ≤ k) (hs : src ≠ k) (hik : i ≠ k) (hij : i ≠ j) :
    ∃ z, Runs B (.unpack src i j k) s z 4 ∧ Frame r s z ∧
      Rep B H z (z.reg i) e ∧ Rep B H z (z.reg j) f := by
  obtain ⟨a,ha,hle,hx,hy⟩ := h.unpair hb
  let v := (s.put k 1).put k (Arith.plus.eval ((s.put k 1).reg src) ((s.put k 1).reg k))
  have hv : v.reg src = a := by simp [v,put_other _ _ _ hs, ha]
  have hv' : v.reg k = ↑(a+1 : ℕ) := by simp [v, Arith.eval, put_other _ _ _ hs, ha]
  let z := (v.put i (v.mem a)).put j (v.mem (a+1))
  have hz : Frame r s z := (((Frame.put s 1 hk).set _ hk).set _ hi).set _ hj
  refine ⟨z, (Runs.one s k).seq ((Runs.bin _ .plus k src k).seq
    ((Runs.load i src hv (show a < s.hp by omega)).seq
      (Runs.load j k (a := a+1) (by rw [put_other _ _ _ hik.symm, hv']) hle))),hz,?_,?_⟩
  · dsimp only [z]; rw [put_other _ _ _ hij, put_self]; exact hx.next hz
  · dsimp only [z]; rw [put_self]; exact hy.next hz

def Cmd.make (r i j : ℕ) : Cmd :=
  .alloc r ;;ₘ .store r i ;;ₘ .one (r+1) ;;ₘ .bin .plus (r+1) r (r+1) ;;ₘ .store (r+1) j

theorem make_run (hb : 1 < B) (hs : Good n H s) (hi : i < r) (hj : j < r)
    (he : Rep B H s (s.reg i) e) (hf : Rep B H s (s.reg j) f) :
    ∃ z, Runs B (.make r i j) s z 6 ∧ Frame r s z ∧ Rep B H z (z.reg r) (.pair e f) := by
  let a := s.hp
  let v := (s.put r a).bump B
  have hv : Frame r s v := Frame.alloc _ _ (le_refl _)
  have hp : v.reg r = a := put_self ..
  let w := v.write a (v.reg i)
  have hw : Frame r s w := hv.store _ (le_refl _) (by change a < a+B; omega)
  let y := w.put (r+1) 1
  let u := y.put (r+1) (Arith.plus.eval (y.reg r) (y.reg (r+1)))
  have hu : Frame r s u := (hw.set _ (by omega : r ≤ r+1)).set _ (by omega : r ≤ r+1)
  have hpr : u.reg r = a := by
    dsimp only [u,y]; rw [put_other _ _ _ (by omega),put_other _ _ _ (by omega)]; exact hp
  have hpr' : u.reg (r+1) = ↑(a+1 : ℕ) := by
    dsimp only [u,y]; rw [put_self, put_self, put_other _ _ _ (by omega)]
    change v.reg r + 1 = _; rw [hp,Int.natCast_add]; rfl
  have haddr : a+1 < u.hp := by change a+1 < a+B; omega
  let z := u.write (a+1) (u.reg j)
  have hz : Frame r s z := hu.store _ (Nat.le_succ _) haddr
  refine ⟨z,(Runs.alloc s r).seq ((Runs.store r i hp (show a < a+B by omega)).seq
    ((Runs.one w (r+1)).seq ((Runs.bin y .plus (r+1) r (r+1)).seq
      (Runs.store (r+1) j hpr' haddr)))),hz,?_⟩
  change Rep B H z (u.reg r) _
  rw [hpr]
  refine .arr (le_refl _) (fun l _ hh => ?_) ?_
  · have := hs.below _ hh; dsimp [a] at this; omega
  intro l hl
  change Rep B H z (if a+l = a+1 then u.reg j else if a+l = a then v.reg i else s.mem (a+l)) _
  split
  · next h => have : l = 1 := by omega
              subst l; rw [hu.reg j hj]; exact hf.next hz
  · next h =>
    split
    · next h0 => have : l = 0 := by omega
                 subst l; rw [hv.reg i hi]; exact he.next hz
    · next h0 =>
      have h1 : l ≠ 1 := by omega
      have h2 : l ≠ 0 := by omega
      simp only [hs.free _ (show s.hp ≤ a+l from Nat.le_add_right _ _), if_neg h1, if_neg h2]
      exact .num 0

theorem mov_run (B : ℕ) (s : State) (r i : ℕ) :
    ∃ z, Runs B (.mov r i) s z 1 ∧ Frame r s z ∧ z.reg r = s.reg i :=
  ⟨_,.mov s r i,Frame.put _ _ (le_refl _),put_self ..⟩

theorem Eval.mov (h : Rep B H s (s.reg i) e) (r) :
    ∃ z, Runs B (.mov r i) s z 1 ∧ Frame r s z ∧ Rep B H z (z.reg r) e := by
  obtain ⟨z,run,fr,he⟩ := mov_run B s r i
  exact ⟨z,run,fr,he.symm ▸ h.next fr⟩

def Cmd.pair (r : ℕ) (p q : Cmd) : Cmd :=
  .mov (r+1) r ;;ₘ p ;;ₘ .mov (r+2) r ;;ₘ q ;;ₘ
    .make (r+3) (r+1) (r+2) ;;ₘ .mov r (r+3)

theorem Eval.pair (hb : 1 < B) (hp : Eval B n (r+1) e f p t) (hq : Eval B n (r+2) e g q u) :
    Eval B n r e (.pair f g) (.pair r p q) (1 + (t + (1 + (u + (6 + 1))))) := by
  intro s H hs he
  obtain ⟨v,a,fa,hv⟩ := Eval.mov he (r+1)
  obtain ⟨w,b,fb,hw⟩ := hp (hs.next fa) hv
  have fw := fa.trans fb
  obtain ⟨x,c,fc,hx⟩ := Eval.mov (he.keep fw (by omega)) (r+2)
  obtain ⟨y,d,fd,hy⟩ := hq ((hs.next fw).next fc) hx
  have fy := fc.trans fd
  obtain ⟨z,l,fl,hz⟩ := make_run hb ((hs.next fw).next fy) (r := r+3)
    (by omega) (by omega) (hw.keep fy (by omega)) hy
  obtain ⟨out,m,fm,ho⟩ := Eval.mov hz r
  exact ⟨out,a.seq (b.seq (c.seq (d.seq (l.seq m)))),
    ((fw.lower (by omega)).trans ((fy.lower (by omega)).trans ((fl.lower (by omega)).trans fm))),ho⟩

end Boost.RAM
