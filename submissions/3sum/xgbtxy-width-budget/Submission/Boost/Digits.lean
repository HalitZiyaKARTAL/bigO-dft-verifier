/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DigitsMath
import Submission.Boost.Fast

noncomputable section
open scoped Classical
namespace Boost
open Digits

variable {I : Type} {n len a b j : I → ℕ} {e : I → Val} {x y : I → ℤ}

theorem FastN.logSize : FastN n e (fun i => (n i).log2) := Can.logSize

theorem FastN.pow (ha : FastN n e a) (hb : FastN n e b) (sb : Slow n b) :
    FastN n e (fun i => a i ^ b i) := by
  refine Fast.iter (fun i k => .nat (a i ^ k)) hb sb ?_ ?_
  · simpa using (FastN.const (n := n) (e := e) 1)
  · simp only [pow_succ]
    exact FastN.mul (Can.snd _ _) (Fast.comp (Can.fst _ _) (Fast.extend ha b))

namespace Digits

theorem cap_fast (k : ℕ) : FastN n e (fun i => cap (n i) k) :=
  (FastN.const (k+1)).mul (FastN.logSize.add (.const 2))

theorem div_step_fast (ha : FastN n e a) (hb : FastN n e b) (hj : FastN n e j)
    (pa : Poly n a) (pb : Poly n b) (sj : Short n j)
    (ht : FastN n e (fun i => trunc (a i / b i) (j i+1))) :
    FastN n e (fun i => trunc (a i / b i) (j i)) := by
  have pt : Poly n (fun i => trunc (a i / b i) (j i+1)) :=
    pa.mono fun _ => (trunc_le ..).trans (Nat.div_le_self ..)
  have hu := ht.add ((FastN.const 2).pow hj sj.slow)
  have pu := pt.add (sj.pow 2)
  have hpos := (FastN.const 0).lt hb (.const 0) pb
  have hle := (hu.mul hb).le ha (pu.mul pb) pa
  exact ((hpos.and hle).iteN hu ht).congr fun i => congrArg Val.nat (div_step _ _ _).symm

theorem div_loop (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b)
    (hl : FastN n e len) (sl : Short n len) (hbound : ∀ i, a i < 2^len i) :
    FastN n e (fun i => a i / b i) := by
  let stage (i : I) (k : ℕ) := trunc (a i / b i) (len i - k)
  have hinit : FastN n e (fun i => stage i 0) := by
    apply (FastN.const 0).congr
    intro i
    simp [stage, trunc, Nat.div_eq_of_lt ((Nat.div_le_self (a i) (b i)).trans_lt (hbound i))]
  suffices hh : FastN n e (fun i => stage i (len i)) by simpa [stage, trunc] using hh
  refine Fast.iter (fun i k => .nat (stage i k)) hl sl.slow hinit ?_
  let pos (z : Idx len) := len z.1 - (z.2.val+1)
  have sp : Short (n ∘ Sigma.fst) pos := (sl.comp Sigma.fst).mono fun z => Nat.sub_le _ _
  have hp : FastN (n ∘ Sigma.fst) (ext e len) pos :=
    FastN.sub (Fast.extend hl len) (FastN.idx.add (.const 1))
      (sl.poly.comp Sigma.fst) (sl.index.poly.add (.const 1))
  refine div_step_fast (Fast.comp (Can.fst _ _) (Fast.extend ha len))
    (Fast.comp (Can.fst _ _) (Fast.extend hb len)) (Fast.comp (Can.fst _ _) hp)
    (pa.comp Sigma.fst) (pb.comp Sigma.fst) sp ?_
  apply (Can.snd _ _).congr
  intro z
  have hz : pos z + 1 = len z.1 - z.2.val := by unfold pos; have := z.2.isLt; omega
  exact congrArg (fun k => Val.nat (trunc (a z.1 / b z.1) k)) hz.symm

end Digits

theorem FastN.div (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastN n e (fun i => a i / b i) := by
  obtain ⟨k, hk⟩ := pa
  exact div_loop ha hb ⟨k, hk⟩ pb (cap_fast k) (cap_short n k) fun i => lt_cap_pow (hk i)

theorem FastN.mod (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastN n e (fun i => a i % b i) := by
  have hd := ha.div hb pa pb
  have pd : Poly n (fun i => a i / b i) := pa.mono fun _ => Nat.div_le_self ..
  exact (ha.sub (hd.mul hb) pa (pd.mul pb)).congr fun _ => congrArg Val.nat (Nat.mod_eq_sub_div_mul ..).symm

theorem FastZ.natAbs (hx : FastZ n e x) (px : Poly n (fun i => (x i).natAbs)) :
    FastN n e (fun i => (x i).natAbs) := by
  exact ((hx.lt_zero px).iteZ ((FastZ.const 0).sub hx) hx).congr fun _ =>
    congrArg Val.num (abs_eq _).symm

theorem FastZ.div (hx : FastZ n e x) (hy : FastZ n e y)
    (px : Poly n (fun i => (x i).natAbs)) (py : Poly n (fun i => (y i).natAbs)) :
    FastZ n e (fun i => x i / y i) := by
  have ha := hx.natAbs px
  have hb := hy.natAbs py
  have hc := ha.sub (.const 1) px (.const 1)
  have hd := hc.div hb (px.mono fun _ => Nat.sub_le _ _) py
  have hq : FastZ n e (fun i => divAbs (x i) (y i).natAbs) :=
    (hb.eq (.const 0) py (.const 0)).iteZ (.const 0)
      ((hx.lt_zero px).iteZ ((FastZ.const 0).sub (hd.cast.add (.const 1))) (ha.div hb px py).cast)
  exact ((hy.lt_zero py).iteZ ((FastZ.const 0).sub hq) hq).congr fun _ =>
    congrArg Val.num (ediv_eq _ _).symm

theorem Digits.min_loop (sa : Short n a) (test : I → ℕ → Prop) [∀ i, DecidablePred (test i)]
    (step : ∀ i k, min (k+1) (a i) = if test i k then k+1 else min k (a i))
    (ht : ∀ len : I → ℕ, Short n len → FastP (n ∘ Sigma.fst) (ext e len)
      (fun z => test z.1 z.2.val)) : FastN n e a := by
  obtain ⟨k, hk⟩ := sa
  let len := fun i => cap (n i) k
  have sl := cap_short n k
  have hle (i : I) : a i ≤ len i :=
    (hk i).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
  suffices hh : FastN n e (fun i => min (len i) (a i)) by simpa [min_eq_right (hle _)] using hh
  refine Fast.iter (fun i m => .nat (min m (a i))) (cap_fast k) sl.slow ?_ ?_
  · simpa using (FastN.const (n := n) (e := e) 0)
  · have hs : FastN (n ∘ Sigma.fst) (ext e len) (fun z => z.2.val + 1) :=
      FastN.idx.add (.const 1)
    have hp := ht len sl
    simp only [step]
    exact FastP.iteN (Fast.comp (Can.fst _ _) hp) (Fast.comp (Can.fst _ _) hs) (Can.snd _ _)

theorem FastN.log (ha : FastN n e a) (pa : Poly n a) (base : ℕ) (hb : 1 < base) :
    FastN n e (fun i => Nat.log base (a i)) := by
  refine min_loop (pa.log base hb) (fun i k => base^(k+1) ≤ a i)
    (fun i k => log_step base hb (a i) k) ?_
  intro len sl
  have hs := sl.index.add (.const 1)
  exact ((FastN.const base).pow (FastN.idx.add (.const 1)) hs.slow).le
    (Fast.extend ha len) (hs.pow base) (pa.comp Sigma.fst)

theorem FastN.log2 (ha : FastN n e a) (pa : Poly n a) :
    FastN n e (fun i => (a i).log2) := by
  simpa only [Nat.log2_eq_log_two] using ha.log pa 2 Nat.one_lt_two

theorem FastN.clog (ha : FastN n e a) (pa : Poly n a) (base : ℕ) (hb : 1 < base) :
    FastN n e (fun i => Nat.clog base (a i)) := by
  refine min_loop (pa.clog base hb) (fun i k => base^k < a i)
    (fun i k => clog_step base hb (a i) k) ?_
  intro len sl
  exact ((FastN.const base).pow FastN.idx sl.index.slow).lt
    (Fast.extend ha len) (sl.index.pow base) (pa.comp Sigma.fst)

end Boost
