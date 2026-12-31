import Submission.Sharp.CClosurePeel

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-! # Power-scale choice for the fast and the exact steps -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C n r g q z : ℕ} {exact : Bool}
open Sharp.Dyadic
variable {D B : ℕ}

/-- Exponent large enough to pay for the exponential sparse reduction. -/
def powerD (C : ℕ) := (C * ratio C + 1)*2 + 1

theorem pd (C : ℕ) : 2 ≤ powerD C := by unfold powerD;omega

theorem power_price (C : ℕ) :
    ∀ᶠ r in atTop, fee false C r ^ 2 ≤ (2^r)^(powerD C-1) := by
  have h := ((((pgrid C (Poly.self id)).add (Poly.const id 1)).pow C).mul
    (Poly.const id 2)).exp_le
  filter_upwards [h] with r a
  unfold powerD
  rw [Nat.add_sub_cancel,pow_mul]
  apply Nat.pow_le_pow_left
  have l : (2:ℕ)^(C*grid C r)+1 ≤ 2*2^(C*grid C r) := by
    have : 1 ≤ 2^(C*grid C r) := Nat.one_le_pow _ _ (by decide)
    omega
  apply (Nat.mul_le_mul_left _ l).trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ a).trans
  unfold grid
  rw [←mul_assoc C,←pow_mul,←pow_add,mul_add,mul_one,mul_comm (C*ratio C)]
  exact le_of_eq (by rw [add_comm])

theorem lower_tile (p : 1 ≤ n) (d : 2 ≤ D) :
    (scale D n)^(D-1) ≤ n/scale D n := by
  apply (Nat.le_div_iff_mul_le (hscale ..)).mpr
  rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ D)]
  exact low p D

theorem group_tile (p : 1 ≤ n) (d : 2 ≤ D) :
    scale D n ≤ n/scale D n :=
  (Nat.le_self_pow (by omega : D-1 ≠ 0) _).trans (lower_tile p d)

/-- All child widths and the dense correction fit inside this size. -/
def window (C D n : ℕ) := ratio C ^ 2 * (n/scale D n)

theorem window_large (p : 1 ≤ n) (d : 2 ≤ D) (C : ℕ) : scale D n ≤ window C D n :=
  (group_tile p d).trans (Nat.le_mul_of_pos_left _ (pow_pos (ratio_pos _) _))

theorem window_small (C : ℕ) (d : 1 ≤ D) :
    ∀ᶠ n in atTop, window C D n ≤ n := by
  filter_upwards [(scale_top d).eventually (eventually_ge_atTop (ratio C ^ 2))] with n p
  exact (Nat.mul_le_mul_right _ p).trans (Nat.mul_div_le ..)

theorem power_window (C : ℕ) (d : 1 ≤ D) :
    ∀ᶠ n in atTop, (window C D n)^(2*D) ≤ n^(2*D-1) := by
  let p := ratio C ^ 2 * 2^D
  filter_upwards [(scale_top d).eventually (eventually_ge_atTop (p^(2*D))),
    eventually_ge_atTop 1] with n u pos
  apply droot d pos _ u
  apply Nat.le_of_mul_le_mul_right _ (hscale D n)
  unfold window p
  rw [mul_assoc _ (n / _),mul_assoc _ (_^(D-1)),←pow_succ,Nat.sub_add_cancel d]
  apply (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans
  apply (Nat.mul_le_mul_left _ (high d n)).trans
  rw [roof,mul_pow,mul_assoc]

theorem polyIndex (d : 1 ≤ D) : Poly (index D) Nat.log2 := by
  apply (((Poly.self (index D)).add (Poly.const _ 1)).mul (Poly.const _ D)).mono
  exact Eventually.of_forall fun n => (log_lt d n).le

theorem pwindowlog (C B : ℕ) (d : 1 ≤ D) :
    Poly (index D) (fun n => logarithm B (window C D n)) :=
  ((polyIndex d).bigOf B).mono ((window_small C d).mono fun _ h => mlog B h)

theorem quick_params (C B : ℕ) (exact : Bool) :
    ∀ᶠ n in atTop,
      Fit false exact C n (index (powerD C) n) (scale (powerD C) n)
        (logarithm B (window C (powerD C) n)) := by
  let D := powerD C
  have d : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (pd C)
  have e := index_top d
  have y := paux C exact (Poly.self _) (pwindowlog C B d)
  have g : Poly Nat.log2 (index D) :=
    (Poly.self _).mono (Eventually.of_forall fun _ => Nat.div_le_self ..)
  have u := tail_bound C e y (Poly.const (index D) 1)
  filter_upwards [e.eventually (eventually_ge_atTop 1),log_below D d,(pgrid C g).small,
    e.eventually (pneeded C).exp_le,e.eventually (power_price C),u,
    eventually_ge_atTop 1] with n p l q m z a live
  have auxCost : aux exact C (index D n) (logarithm B (window C D n)) ^ 2 ≤ scale D n := by
    apply le_trans _ (show tailCost exact C (index D n) (logarithm B (window C D n))^2 ≤
      scale D n by simpa only [mul_one,scale,D] using a)
    apply Nat.pow_le_pow_left
    exact (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)).trans
      (Nat.le_mul_of_pos_left _ (by unfold loss;positivity))
  exact ⟨fun _ => rfl,p,l,q,hscale ..,Nat.pow_le_pow_right (by decide) (by omega),
    m.trans (group_tile live (pd C)),z.trans (lower_tile live (pd C)),
    auxCost.trans (group_tile live (pd C)),by simpa only [mul_one,scale,D] using a⟩
end
end Sharp.Abel.Product.Plan

/-! # A fixed-denominator ladder for sublinear storage -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C n r g H t z : ℕ} {exact : Bool}
open Sharp.Dyadic
variable {J D B d b A : ℕ}

def slope (C r : ℕ) := rounds (grid C r)+1 + (C+1) + 1 + C*r*r + r*r

def slack (J d n : ℕ) := (roof J n)^d

theorem mslack (J d : ℕ) : Monotone (slack J d) := by
  intro u v a
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (log_mono a)))

theorem pslack (J d : ℕ) : Poly id (slack J d) := by
  apply (((Poly.const id 2).mul (Poly.self id)).pow d).mono
  filter_upwards [eventually_ge_atTop 1] with n h
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_le_self n.log2 J)).trans (Nat.log2_self_le (Nat.ne_of_gt h)))

theorem slack_high (p : 1 ≤ J) (h : J ≤ d) (n : ℕ) : n ≤ slack J d n :=
  (high p n).trans (Nat.pow_le_pow_right (hroof ..) h)

theorem slopePoly (C D : ℕ) : Poly Nat.log2 (fun n => slope C (index D n)) := by
  have a : Poly Nat.log2 (index D) :=
    (Poly.self _).mono (Eventually.of_forall fun _ => Nat.div_le_self ..)
  have c := Poly.const Nat.log2
  exact (((((prounds (pgrid C a)).add (c 1)).add (c (C+1))).add (c 1)).add
    (((c C).mul a).mul a)).add (a.mul a)

theorem fee_base (C r : ℕ) : 2^(C*grid C r) ≤ fee false C r ^ 2 := by
  apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact (Nat.le_add_right _ 1).trans (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (Nat.succ_pos _)))

theorem fast_storage (f : Fit false exact C n r g H)
    (sz : (ratio C)^2*(n/g) ≤ z) (a : g ≤ z)
    (bnd : Shared.width (grid C r) b 0 ≤ (ratio C)^2*(n/g)) :
    storage false C (grid C r) r g b z ≤ slope C r * z := by
  have e := (fee_base C r).trans (f.cost.trans ((Nat.le_mul_of_pos_left _
    (pow_pos (ratio_pos C) 2)).trans sz))
  have v : reserveBits C (grid C r) b ≤ (C+1)*z := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bnd.trans sz)) e
  simp only [storage,sparseBits,Bool.false_eq_true,↓reduceIte,add_zero,slope,add_mul]
  linarith only [v,a,Nat.mul_le_mul_left (C*r*r) a,Nat.mul_le_mul_right (r*r) a]

theorem denPower (d : 1 ≤ D) (win : t^(2*D) ≤ n^(2*D-1)) :
    t^(4*D) ≤ n^(4*D-2) := by
  rw [show 4*D = (2*D)*2 by omega,show (2*D)*2-2 = (2*D-1)*2 by omega,
    pow_mul t,pow_mul n]
  exact Nat.pow_le_pow_left win _

theorem forward (p : 2 ≤ J) (h : J ≤ d) (tn : t ≤ n) (win : t^J ≤ n^(J-2)) :
    t^d ≤ n^(d-2) := by
  rw [show d-2 = J-2 + (d-J) by omega,pow_add]
  apply le_trans _ (Nat.mul_le_mul win (Nat.pow_le_pow_left tn (d-J)))
  rw [←pow_add,Nat.add_sub_of_le h]

theorem next_slack (p : 2 ≤ J) (h : J ≤ d) (v : 1 ≤ t)
    (tn : t ≤ n) (win : t^J ≤ n^(J-2)) (cost : A^J*(2^J)^d ≤ n) :
    A*slack J d t ≤ slack J (d-1) n := by
  have bound : (slack J d t)^J ≤ (2^J)^d*n^(d-2) := by
    unfold slack roof
    rw [←pow_mul,mul_comm d,pow_mul,mul_pow,mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (low v J) _).trans (forward p h tn win))
  apply (Nat.pow_le_pow_iff_left (by omega : J ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ cost).trans
  rw [←pow_succ',show d-2+1 = d-1 by omega]
  apply (Nat.pow_le_pow_left (high (by omega : 1 ≤ J) n) _).trans
  unfold slack
  rw [←pow_mul,←pow_mul,mul_comm J]

theorem narrow (C B : ℕ) (exact : Bool) (h : 4*powerD C ≤ d) :
    ∃ A, ∀ᶠ n in atTop,
      Next false exact C (slack (4*powerD C) d) (logarithm B)
        (slack (4*powerD C) (d-1)) (if exact then fun _ => 1 else logarithm A) n := by
  let D := powerD C
  let J := 4*D
  have d₂ : 2 ≤ D := pd C
  have d₁ : 1 ≤ D := by omega
  have j₁ : 1 ≤ J := by unfold J;omega
  have j₂ : 2 ≤ J := by unfold J;omega
  have y := (Poly.self Nat.log2).mono (w:=index D) (Eventually.of_forall fun _ => Nat.div_le_self ..)
  obtain ⟨A,a⟩ := (Poly.const Nat.log2 1).add
    (((prounds (pgrid C y)).add (Poly.const Nat.log2 1)).mul (pLog B))
  have c := (((slopePoly C D).pow J).mul (Poly.const Nat.log2 ((2^J)^d))).small
  refine ⟨A,?_⟩
  filter_upwards [quick_params C B exact,window_small C d₁,power_window C d₁,
    eventually_ge_atTop 1,a,c] with n f tn b live l cost
  let t := window C D n
  have g := window_large live d₂ C
  have s := slack_high j₁ h t
  refine ⟨index D n,scale D n,t,f,tn,le_rfl,?_,?_⟩
  · intro w hw
    exact (fast_storage f s (g.trans s) hw).trans
      (next_slack j₂ h ((hscale ..).trans g) tn (denPower d₁ b) cost)
  · split
    · exact le_rfl
    · apply le_trans _ l
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (mlog B tn)) _
end
end Sharp.Abel.Product.Plan
