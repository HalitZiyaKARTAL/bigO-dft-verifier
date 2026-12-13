/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompCost
import Submission.Boost.CompLog
import Submission.Boost.CompSimple

namespace Boost.RAM

variable {I : Type} {n t : I → ℕ} {e f : I → Val}

def Realizes (n : I → ℕ) (e : I → Val) (t : I → ℕ) (f : I → Val) : Prop :=
  ∀ r, ∃ p d k, ∀ i B, (n i + 2)^d < B → Eval B (n i) r (e i) (f i) p (fuel (n i) (t i) k)

theorem realizes (h : Can n e t f) : Realizes n e t f := by
  induction h with
  | weaken p _ ih =>
    intro r
    obtain ⟨c,d,k,hc⟩ := ih r
    exact ⟨c,d,k,fun i B hb => hc (p i) B hb⟩
  | @mono I n t s e f _ b ih =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ih r
    obtain ⟨l,hl⟩ := b
    exact ⟨p,d,l+k+5,fun i B hb => Eval.mono (hp i B hb) (fuel_mono (l := l) (hl i) k)⟩
  | id =>
    exact fun _ => ⟨.skip,0,0,fun _ _ _ => Eval.mono Eval.skip (Nat.zero_le _)⟩
  | const c =>
    intro r
    obtain ⟨p,t,hp⟩ := const_run r c
    exact ⟨p,0,t,fun _ _ _ => Eval.mono (hp _ _ _) (fuel_const _ _)⟩
  | size =>
    exact fun r => ⟨.size r,0,1,fun _ _ _ => Eval.mono Eval.size (fuel_const _ _)⟩
  | @logSize I n e =>
    intro r
    refine ⟨.logSize r,2,1+5,?_⟩
    intro i B hb s H hs he
    apply Eval.mono (Eval.logSize (gap_log hb)) _ hs he
    apply le_trans _ (fuel_bump (n i) 0 1)
    simp only [fuel,Nat.pow_one,Nat.zero_add,Nat.one_mul]; omega
  | arith op a b =>
    exact fun r => ⟨.unpack r r (r+1) (r+2) ;;ₘ .bin op r r (r+1),0,5,
      fun i _ hb => Eval.mono (Eval.arith (gap_one hb) op (a i) (b i)) (fuel_const _ _)⟩
  | read a j hj =>
    obtain ⟨d,hd⟩ := hj
    exact fun r => ⟨.unpack r r (r+1) (r+2) ;;ₘ .bin .plus r r (r+1) ;;ₘ .load r r,d,6,
      fun i _ hb => Eval.mono (Eval.read (gap_one hb) (a i) ((hd i).trans_lt hb)) (fuel_const _ _)⟩
  | fst =>
    exact fun r => ⟨.unpack r r (r+1) (r+2),0,4,
      fun _ _ hb => Eval.mono (Eval.fst (gap_one hb)) (fuel_const _ _)⟩
  | snd =>
    exact fun r => ⟨.unpack r (r+1) r (r+2),0,4,
      fun _ _ hb => Eval.mono (Eval.snd (gap_one hb)) (fuel_const _ _)⟩
  | @pair I n t s e f g _ _ ihf ihg =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ihf (r+1)
    obtain ⟨q,m,l,hq⟩ := ihg (r+2)
    refine ⟨.pair r p q,d+m,k+l+5,?_⟩
    intro i B hb v H hv he
    apply Eval.mono (Eval.pair (gap_one hb) (hp i B (gap hb (by omega)))
      (hq i B (gap hb (by omega)))) _ hv he
    change _ ≤ fuel (n i) (t i + s i) (k+l+5)
    have := fuel_seq (n i) (t i) (s i) k l
    omega
  | @comp I n t s e f g _ _ ihf ihg =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ihf r
    obtain ⟨q,m,l,hq⟩ := ihg r
    refine ⟨p ;;ₘ q,d+m,k+l+5,?_⟩
    intro i B hb v H hv he
    apply Eval.mono (Eval.seq (hp i B (gap hb (by omega))) (hq i B (gap hb (by omega)))) _ hv he
    exact le_trans (Nat.le_add_right _ 9) (fuel_seq _ _ _ _ _)
  | @branch I n t e f a ha _ _ ihy ihn =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ihy r
    obtain ⟨q,m,l,hq⟩ := ihn r
    obtain ⟨c,hc⟩ := ha
    refine ⟨.unpack r (r+1) r (r+2) ;;ₘ .cond (r+1) p q,d+m+c,k+l+5,?_⟩
    intro i B hb v H hv he
    have htest : (a i).natAbs ≤ B := (hc i).trans (gap hb (by omega)).le
    apply Eval.mono (Eval.branch (gap_one hb) (a i) htest (t := fuel (n i) (t i) (k+l))
      (fun h => Eval.mono (hp ⟨i,h⟩ B (gap hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        (fuel_le (le_refl _) (Nat.le_add_right _ _)))
      (fun h => Eval.mono (hq ⟨i,h⟩ B (gap hb (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
        (fuel_le (le_refl _) (Nat.le_add_left _ _)))) _ hv he
    have := fuel_ge (n i) (t i) (k+l)
    exact le_trans (by omega) (fuel_bump _ _ _)
  | @tab I n len e hl f t _ ih =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ih (r+5)
    obtain ⟨m,hm⟩ := hl
    refine ⟨.build r p (.tabPatch r),d+m,k+5,?_⟩
    intro i B hb v H hv he
    have hlen := ((hm i).trans_lt (gap hb (by omega))).le
    exact Eval.mono (Eval.tab (val := f i) (cost := fun j => fuel (n i) (t ⟨i,j⟩) k)
      (gap_one hb) hlen (fun j => hp ⟨i,j⟩ B (gap hb (by omega))))
      (fuel_build _ _ (fun j => t ⟨i,j⟩) (by decide)) hv he
  | @hist I n len e hl key weight t hk _ ih =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ih (r+5)
    obtain ⟨m,hm⟩ := hl
    obtain ⟨c,hc⟩ := hk
    refine ⟨.build r p (.histPatch r),d+m+c,k+5,?_⟩
    intro i B hb v H hv he
    have hlen := ((hm i).trans_lt (gap hb (by omega))).le
    have hkey : ∀ j, key i j < B := fun j => (hc ⟨i,j⟩).trans_lt (gap hb (by omega))
    exact Eval.mono (Eval.hist (weight := weight i) (cost := fun j => fuel (n i) (t ⟨i,j⟩) k)
      (gap_one hb) hlen hkey (fun j => hp ⟨i,j⟩ B (gap hb (by omega))))
      (fuel_build _ _ (fun j => t ⟨i,j⟩) (by decide)) hv he
  | @iter I n len e hl f t _ ih =>
    intro r
    obtain ⟨p,d,k,hp⟩ := ih (r+6)
    obtain ⟨m,hm⟩ := hl
    refine ⟨.iter r p,d+m,k+5,?_⟩
    intro i B hb v H hv he
    have hlen := ((hm i).trans_lt (gap hb (by omega))).le
    exact Eval.mono (Eval.iter (f := f i) (cost := fun j => fuel (n i) (t ⟨i,j⟩) k)
      (gap_one hb) hlen (fun j => hp ⟨i,j⟩ B (gap hb (by omega))))
      (fuel_iter _ _ (fun j => t ⟨i,j⟩)) hv he

end Boost.RAM
