/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.LiftMath
import Submission.Boost.TensorLoop

noncomputable section
open scoped Classical
namespace Boost.Lift
open ThreeSum TernarySignedDigits TernarySignedReduction TernarySignedLayout TernaryCarryCode

variable {I : Type} {e : I → Val} {n a s j q d : I → ℕ} {κ b : ℕ}

theorem width_short (κ b : ℕ) (n : I → ℕ) : Short n (fun i => width κ b (n i)) := by
  have hs := ((Short.logSize n).add (.const 2)).mul κ |>.add (.const 2)
  exact (hs.add (.const 1)).mono fun _ => Nat.add_le_add_right (Nat.div_le_self ..) _

theorem width_fast (κ b : ℕ) : FastN n e (fun i => width κ b (n i)) := by
  have hs := ((Short.logSize n).add (.const 2)).mul κ |>.add (.const 2)
  have hf := ((FastN.const (n := n) (e := e) κ).mul (FastN.logSize.add (.const 2))).add (.const 2)
  exact (hf.div (.const b) hs.poly (.const b)).add (.const 1)

theorem dim_short (κ b : ℕ) (n : I → ℕ) : Short n (fun i => dim κ b (n i)) :=
  (width_short κ b n).add (.const 2)

theorem dim_fast (κ b : ℕ) : FastN n e (fun i => dim κ b (n i)) :=
  (width_fast κ b).add (.const 2)

theorem colors_short (n : I → ℕ) : Short n (fun i => colors (n i)) :=
  ((Short.logSize n).add (.const 1)).mul 2

theorem colors_fast : FastN n e (fun i => colors (n i)) :=
  (FastN.const 2).mul (FastN.logSize.add (.const 1))

theorem digit_fast (base : ℕ) (fa : FastN n e a) (pa : Poly n a) (fj : FastN n e j)
    (sj : Short n j) : FastN n e (fun i => digit base (a i) (j i)) := by
  have hd := fa.div ((FastN.const base).pow fj sj.slow) pa (sj.pow base)
  exact hd.mod (.const base) (pa.mono fun _ => Nat.div_le_self ..) (.const _)

theorem side_fast (fs : FastN n e s) (ss : Short n s) (fa : FastN n e a) (pa : Poly n a) :
    FastP n e (fun i => side (s i) (a i)) := by
  have fj := fs.div (.const 2) ss.poly (.const 2)
  have sj := ss.mono (g := fun i => s i / 2) fun _ => Nat.div_le_self ..
  exact (digit_fast 2 fa pa fj sj).eq (fs.mod (.const 2) ss.poly (.const 2))
    ((Poly.const 2).mono fun _ => (digit_lt (by decide) _ _).le) (ss.poly.mono fun _ => Nat.mod_le ..)

theorem carry_value (J q j : ℕ) : carryAt (carryFromCode J q) j =
    if j < J then (digit 2 q j : ℤ) else 0 := by
  unfold carryAt carryFromCode
  split_ifs <;> first | rfl | omega

theorem carry_fast (fq : FastN n e q) (pq : Poly n q) (fd : FastN n e d) (pd : Poly n d)
    (fj : FastN n e j) (sj : Short n j) :
    FastZ n e (fun i => carryAt (carryFromCode (d i) (q i)) (j i)) := by
  simp only [carry_value]
  exact (fj.lt fd sj.poly pd).iteZ (digit_fast 2 fq pq fj sj).cast (.const 0)

theorem mode_poly (g : ℕ) {v : ∀ i, Fin (d i) → ℤ} (sd : Short n d)
    (hv : ∀ i j, (v i j).natAbs ≤ g) : Poly n (fun i => (mode g (v i)).natAbs) :=
  (sd.poly.mul ((Poly.const g).mul (sd.pow (4*g+1)))).mono fun i => mode_bound (hv i)

theorem mode_fast (g : ℕ) {v : ∀ i, Fin (d i) → ℤ} (fd : FastN n e d) (sd : Short n d)
    (fv : FastZ (n ∘ Sigma.fst) (ext e d) (fun z => v z.1 z.2)) :
    FastZ n e (fun i => mode g (v i)) := by
  have fp := (FastN.const (e := ext e d) (4*g+1)).pow FastN.idx sd.index.slow
  have h := fv.mul fp.cast
  simp only [Nat.cast_pow] at h
  exact (Can.sum sd.poly fd (fun i k => v i k * ((4*g+1 : ℕ) : ℤ)^k.val) h).fast sd.slow

variable {u : I → Input κ} {idx : ∀ i, Fin (u i).n}

abbrev size (u : I → Input κ) (i : I) := (u i).n
abbrev access (u : I → Input κ) (e : I → Val) := Fast (size u) e (fun i => (u i).env)

theorem input_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val)) :
    FastZ (size u) e (fun i => (u i).x (idx i)) :=
  Fast.get (f := fun i k => .num ((u i).x k)) fu idx fi (Poly.self _)

theorem shiftOne_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val)) :
    FastN (size u) e (fun i => shiftOne ((u i).n^κ) ((u i).x (idx i))) := by
  have hp := (FastN.pow (n := size u) (e := e) (a := size u) Can.size (.const κ) (.const κ)).cast
  apply ((input_fast fu fi).add hp).congr
  intro i
  exact congrArg Val.num (shiftOne_cast (input_abs (u i) (idx i))).symm

theorem shiftTwo_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val)) :
    FastN (size u) e (fun i => shiftTwo ((u i).n^κ) (-(u i).x (idx i))) := by
  have hp := (FastN.pow (n := size u) (e := e) (a := size u) Can.size (.const κ) (.const κ)).cast
  apply ((input_fast fu fi).neg.add ((FastZ.const 2).mul hp)).congr
  intro i
  have hx : |-(u i).x (idx i)| ≤ (((u i).n^κ : ℕ) : ℤ) := by rw [abs_neg]; exact input_abs _ _
  exact congrArg Val.num (shiftTwo_cast hx).symm

theorem shiftOne_poly (idx : ∀ i, Fin (u i).n) :
    Poly (size u) (fun i => shiftOne ((u i).n^κ) ((u i).x (idx i))) := by
  apply ((Poly.const 2).mul ((Poly.self (size u)).pow κ)).mono
  intro i
  have hh := (u i).mag (idx i)
  unfold shiftOne size
  omega

theorem shiftTwo_poly (idx : ∀ i, Fin (u i).n) :
    Poly (size u) (fun i => shiftTwo ((u i).n^κ) (-(u i).x (idx i))) := by
  apply ((Poly.const 3).mul ((Poly.self (size u)).pow κ)).mono
  intro i
  have hh := (u i).mag (idx i)
  unfold shiftTwo size
  omega

variable {coord : ∀ i, Fin (dim κ b (u i).n)}

theorem left_value (u : Input κ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    left b u i j = if j.val < width κ b u.n then -(digit (2^b) (shiftOne (u.n^κ) (u.x i)) j.val : ℤ)
      else if j.val = width κ b u.n then 1 else 0 := by
  unfold left flatten feature
  split_ifs <;> rfl

theorem right_value (u : Input κ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    right b u i j = if j.val < width κ b u.n then (digit (2^b) (shiftTwo (u.n^κ) (-u.x i)) j.val : ℤ)
      else if j.val = width κ b u.n then 0 else 1 := by
  unfold right flatten feature
  split_ifs <;> rfl

theorem target_value (u : Input κ) (q : ℕ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    target b u q i j = if j.val < width κ b u.n then
      (digit (2^b) (shiftOne (u.n^κ) (u.x i)) j.val : ℤ) -
        (((2^b : ℕ) : ℤ)*carryAt (carryFromCode (width κ b u.n) q) (j.val+1) -
          carryAt (carryFromCode (width κ b u.n) q) j.val) else 1 := by
  unfold target flatten feature
  split_ifs <;> rfl

theorem left_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val))
    (fj : FastN (size u) e (fun i => (coord i).val)) :
    FastZ (size u) e (fun i => left b (u i) (idx i) (coord i)) := by
  have sj := (dim_short κ b (size u)).mono (g := fun i => (coord i).val) fun i => (coord i).isLt.le
  have pw := (width_short κ b (size u)).poly
  simp only [left_value]
  exact (fj.lt (width_fast κ b) sj.poly pw).iteZ
    (digit_fast (2^b) (shiftOne_fast fu fi) (shiftOne_poly idx) fj sj).cast.neg
    ((fj.eq (width_fast κ b) sj.poly pw).iteZ (.const 1) (.const 0))

theorem right_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val))
    (fj : FastN (size u) e (fun i => (coord i).val)) :
    FastZ (size u) e (fun i => right b (u i) (idx i) (coord i)) := by
  have sj := (dim_short κ b (size u)).mono (g := fun i => (coord i).val) fun i => (coord i).isLt.le
  have pw := (width_short κ b (size u)).poly
  simp only [right_value]
  exact (fj.lt (width_fast κ b) sj.poly pw).iteZ
    (digit_fast (2^b) (shiftTwo_fast fu fi) (shiftTwo_poly idx) fj sj).cast
    ((fj.eq (width_fast κ b) sj.poly pw).iteZ (.const 0) (.const 1))

theorem target_fast (fu : access u e) (fi : FastN (size u) e (fun i => (idx i).val))
    (fj : FastN (size u) e (fun i => (coord i).val)) (fq : FastN (size u) e q) (pq : Poly (size u) q) :
    FastZ (size u) e (fun i => target b (u i) (q i) (idx i) (coord i)) := by
  have sj := (dim_short κ b (size u)).mono (g := fun i => (coord i).val) fun i => (coord i).isLt.le
  have pw := (width_short κ b (size u)).poly
  have hc := carry_fast fq pq (width_fast κ b) pw fj sj
  have hn := carry_fast fq pq (width_fast κ b) pw (fj.add (.const 1)) (sj.add (.const 1))
  have hd := digit_fast (2^b) (shiftOne_fast fu fi) (shiftOne_poly idx) fj sj
  simp only [target_value]
  exact (fj.lt (width_fast κ b) sj.poly pw).iteZ
    (hd.cast.sub (((FastN.const (2^b)).cast.mul hn).sub hc)) (.const 1)

end Boost.Lift
