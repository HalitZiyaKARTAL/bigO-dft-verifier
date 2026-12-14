/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Algebra

noncomputable section
open scoped Classical
namespace Boost

variable {I J : Type} {n len t : I → ℕ} {e u v : I → Val}

theorem Can.congr (h : Can n e t u) (eqn : ∀ i, u i = v i) : Can n e t v :=
  funext eqn ▸ h

theorem Fast.read {arr : I → ℕ → Val} {j : I → ℕ}
    (ha : Fast n e (fun i => .arr (arr i))) (hj : FastN n e j) (pj : Poly n j) :
    Fast n e (fun i => arr i (j i)) :=
  Fast.comp (Fast.pair ha hj) (Can.read arr j pj)

theorem Fast.get {f : ∀ i, Fin (len i) → Val}
    (ha : Fast n e (fun i => .tab (f i))) (j : ∀ i, Fin (len i))
    (hj : FastN n e (fun i => (j i).val)) (pl : Poly n len) :
    Fast n e (fun i => f i (j i)) := by
  unfold Val.tab at ha
  apply (Fast.read ha hj (pl.mono fun i => (j i).isLt.le)).congr
  intro i
  simp [(j i).isLt]

theorem Fast.tab (hl : FastN n e len) (sl : Slow n len) (f : ∀ i, Fin (len i) → Val)
    (body : Fast (n ∘ Sigma.fst) (ext e len) (fun j => f j.1 j.2)) :
    Fast n e (fun i => .tab (f i)) := by
  apply (Can.comp (Fast.pair Can.id hl) (Can.tab sl.poly f 0 body)).fast
  simpa using sl

theorem Fast.iter (f : I → ℕ → Val) (hl : FastN n e len) (sl : Slow n len)
    (init : Fast n e (fun i => f i 0))
    (body : Fast (n ∘ Sigma.fst) (fun j : Idx len => .pair (ext e len j) (f j.1 j.2.val))
      (fun j => f j.1 (j.2.val+1))) : Fast n e (fun i => f i (len i)) := by
  apply (Can.comp (Fast.pair (Fast.pair Can.id hl) init) (Can.iter sl.poly f 0 body)).fast
  simpa using sl

variable {x y : I → ℤ} {a b : I → ℕ} {p q : I → Prop}

theorem FastZ.const (c : ℤ) : FastZ n e (fun _ => c) := Can.const c
theorem FastN.const (c : ℕ) : FastN n e (fun _ => c) := Can.const c
theorem FastZ.add (hx : FastZ n e x) (hy : FastZ n e y) : FastZ n e (fun i => x i + y i) :=
  Fast.comp (Fast.pair hx hy) (Can.arith .plus x y)
theorem FastZ.sub (hx : FastZ n e x) (hy : FastZ n e y) : FastZ n e (fun i => x i - y i) :=
  Fast.comp (Fast.pair hx hy) (Can.arith .minus x y)
theorem FastZ.mul (hx : FastZ n e x) (hy : FastZ n e y) : FastZ n e (fun i => x i * y i) :=
  Fast.comp (Fast.pair hx hy) (Can.arith .times x y)
theorem FastZ.neg (hx : FastZ n e x) : FastZ n e (fun i => -x i) := by
  simpa using (FastZ.const 0).sub hx
theorem FastN.cast (ha : FastN n e a) : FastZ n e (fun i => (a i : ℤ)) := ha
theorem FastN.add (ha : FastN n e a) (hb : FastN n e b) : FastN n e (fun i => a i + b i) := by
  apply (FastZ.add ha.cast hb.cast).congr
  intro i
  simp [Val.nat]
theorem FastN.mul (ha : FastN n e a) (hb : FastN n e b) : FastN n e (fun i => a i * b i) := by
  apply (FastZ.mul ha.cast hb.cast).congr
  intro i
  simp [Val.nat]

theorem FastZ.lt_zero (hx : FastZ n e x) (px : Poly n (fun i => (x i).natAbs)) :
    FastP n e (fun i => x i < 0) := by
  apply Fast.comp (Fast.pair hx Can.id)
  apply Can.branch x px
  · apply (Can.const 1).congr
    intro i
    simp [i.property]
  · apply (Can.const 0).congr
    intro i
    simp [i.property]

theorem Can.cond (hp : FastP n e p)
    (hy : Can (fun i : {i // p i} => n i) (fun i => e i) (fun i => t i) (fun i => u i))
    (hn : Can (fun i : {i // ¬ p i} => n i) (fun i => e i) (fun i => t i) (fun i => u i)) :
    Can n e t u := by
  let x (i : I) : ℤ := -(if p i then 1 else 0)
  have hx : FastZ n e x := FastZ.neg hp
  have px : Poly n (fun i => (x i).natAbs) := (Poly.const 1).mono fun i => by simp [x]; split <;> simp
  have hiff (i : I) : x i < 0 ↔ p i := by simp [x]; split <;> simp_all
  apply (Can.comp (Fast.pair hx Can.id) (Can.branch (t := t) (f := u) x px ?_ ?_)).le (by simp)
  · exact hy.weaken fun i : {i // x i < 0} => ⟨i.val, (hiff i.val).mp i.property⟩
  · exact hn.weaken fun i : {i // ¬x i < 0} => ⟨i.val, mt (hiff i.val).mpr i.property⟩

theorem FastP.ite [DecidablePred p] (hp : FastP n e p) (hu : Fast n e u) (hv : Fast n e v) :
    Fast n e (fun i => if p i then u i else v i) := by
  apply Can.cond hp
  · apply (hu.pull Subtype.val).congr
    intro i
    exact (if_pos i.property).symm
  · apply (hv.pull Subtype.val).congr
    intro i
    exact (if_neg i.property).symm

theorem FastP.iteN [DecidablePred p] (hp : FastP n e p) (ha : FastN n e a) (hb : FastN n e b) :
    FastN n e (fun i => if p i then a i else b i) := by
  apply (hp.ite ha hb).congr
  intro i
  by_cases h : p i <;> simp [h]

theorem FastP.iteZ [DecidablePred p] (hp : FastP n e p) (hx : FastZ n e x) (hy : FastZ n e y) :
    FastZ n e (fun i => if p i then x i else y i) := by
  apply (hp.ite hx hy).congr
  intro i
  by_cases h : p i <;> simp [h]

theorem FastP.not (hp : FastP n e p) : FastP n e (fun i => ¬p i) := by
  apply ((FastZ.const 1).sub hp).congr
  intro i
  by_cases h : p i <;> simp [h]

theorem FastP.and (hp : FastP n e p) (hq : FastP n e q) : FastP n e (fun i => p i ∧ q i) := by
  apply (FastZ.mul hp hq).congr
  intro i
  by_cases h : p i <;> simp [h]

theorem FastP.or (hp : FastP n e p) (hq : FastP n e q) : FastP n e (fun i => p i ∨ q i) := by
  simpa only [not_and_or, not_not] using (hp.not.and hq.not).not

theorem FastZ.lt (hx : FastZ n e x) (hy : FastZ n e y)
    (px : Poly n (fun i => (x i).natAbs)) (py : Poly n (fun i => (y i).natAbs)) :
    FastP n e (fun i => x i < y i) := by
  simpa only [sub_neg] using (hx.sub hy).lt_zero ((px.add py).mono (by intro i; omega))

theorem FastZ.le (hx : FastZ n e x) (hy : FastZ n e y)
    (px : Poly n (fun i => (x i).natAbs)) (py : Poly n (fun i => (y i).natAbs)) :
    FastP n e (fun i => x i ≤ y i) := by
  simpa only [not_lt] using (hy.lt hx py px).not

theorem FastZ.eq (hx : FastZ n e x) (hy : FastZ n e y)
    (px : Poly n (fun i => (x i).natAbs)) (py : Poly n (fun i => (y i).natAbs)) :
    FastP n e (fun i => x i = y i) := by
  simpa only [le_antisymm_iff.symm] using (hx.le hy px py).and (hy.le hx py px)

theorem FastN.lt (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastP n e (fun i => a i < b i) := by
  simpa only [Int.ofNat_lt] using ha.cast.lt hb.cast pa pb

theorem FastN.le (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastP n e (fun i => a i ≤ b i) := by
  simpa only [not_lt] using (hb.lt ha pb pa).not

theorem FastN.eq (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastP n e (fun i => a i = b i) := by
  simpa only [le_antisymm_iff.symm] using (ha.le hb pa pb).and (hb.le ha pb pa)

theorem FastN.sub (ha : FastN n e a) (hb : FastN n e b) (pa : Poly n a) (pb : Poly n b) :
    FastN n e (fun i => a i - b i) := by
  apply ((hb.le ha pb pa).iteZ (ha.cast.sub hb.cast) (.const 0)).congr
  intro i
  simp only [Val.nat]
  congr 1
  split <;> omega

end Boost
