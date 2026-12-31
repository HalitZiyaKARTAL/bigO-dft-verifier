import Submission.Sharp.CClosureBase

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-! # Shared parameter constraints for both compression regimes -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C M n r g H t q i z : ℕ} {coarse exact : Bool}

/-- Set all grid dimensions in proportion to the splitting parameter. -/
def ratio (C : ℕ) := 4*(C+1)
def grid (C r : ℕ) := ratio C*r
def remCap (C r : ℕ) := 4*r*r*(r*r)*count (grid C r) 0
def needed (C r : ℕ) := 1 + (r+1)^4 * (remCap C r+1)
def fee (coarse : Bool) (C r : ℕ) :=
  (grid C r+1)^C*(sparsePrice coarse C (grid C r)+1)
def aux (exact : Bool) (C r H : ℕ) :=
  if exact then length (grid C r) H else 1
def loss (C r : ℕ) := 2^(C*(r.log2+1)^2)
def tailCost (exact : Bool) (C r H : ℕ) :=
  loss C r * (aux exact C r H * (r+1)^2)

/-- Quantitative conditions needed by the one-step cost calculation. -/
structure Fit (coarse exact : Bool) (C n r g H : ℕ) : Prop where
  compatible : exact = true → coarse = false
  pos : 1 ≤ r
  lg : (2*n.log2.log2)^2 ≤ r
  small : grid C r ≤ n
  group : 1 ≤ g
  groupLimit : g ≤ 2^(2*r)
  room : needed C r ≤ n/g
  cost : fee coarse C r ^ 2 ≤ n/g
  correction : aux exact C r H ^ 2 ≤ n/g
  tail : tailCost exact C r H ^ 2 ≤ g

theorem ratio_pos (C : ℕ) : 1 ≤ ratio C := by unfold ratio; omega

theorem grid_ge (C r : ℕ) : r ≤ grid C r :=
  Nat.le_mul_of_pos_left r (ratio_pos C)

theorem count_eq (q : ℕ) : count q 0 = digit^(rounds q) := by
  simp [count_rule,rounds]

theorem count_pos (hq : 1 ≤ q) (i : ℕ) : 1 ≤ count q i := by
  rw [count_rule]
  split
  · exact Nat.one_le_pow _ _ (by unfold digit; positivity)
  · exact hq

theorem count_le (q i : ℕ) : count q i ≤ count q 0 := by
  rw [count_eq]
  rw [count_rule]
  split
  · exact Nat.pow_le_pow_right (by unfold digit; positivity) (Nat.sub_le _ _)
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ digit by decide) _)

theorem width_le (q i : ℕ) {b d : ℕ} (h : b ≤ d) :
    Shared.width q b i ≤ Shared.width q d 0 :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (count_le _ _) h)

theorem width_ge (p : 1 ≤ q) {b : ℕ} (h : 1 ≤ b) (i : ℕ) : q ≤ Shared.width q b i :=
  (Nat.le_mul_of_pos_right q p).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (count_pos p i) h))

theorem aux_pos (exact : Bool) (C r H : ℕ) : 1 ≤ aux exact C r H := by
  unfold aux length
  split <;> omega

namespace Fit
variable (f : Fit coarse exact C n r g H)

include f

theorem lg_le : n.log2.log2 ≤ r := by nlinarith only [f.lg]

theorem qpos : 1 ≤ grid C r := f.pos.trans (grid_ge ..)

theorem cbound : C ≤ grid C r :=
  (show C ≤ ratio C by unfold ratio; omega).trans (Nat.le_mul_of_pos_right _ f.pos)

theorem rbound : r ≤ n := (grid_ge ..).trans f.small

theorem live : 1 ≤ n := f.pos.trans f.rbound

theorem tile : 1 ≤ n/g := le_trans (Nat.le_add_right 1 _) f.room

theorem gbound : g ≤ n := by
  simpa using (Nat.le_div_iff_mul_le f.group).mp f.tile

theorem reserve : g*2^(2*C*r) ≤ 2^(grid C r) := by
  apply (Nat.mul_le_mul_right _ f.groupLimit).trans
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold grid ratio
  nlinarith only [Nat.zero_le r,Nat.zero_le (C*r)]

theorem cyclic (h : M ≤ n.log2.log2) : order M ≤ 2^(grid C r/4) := by
  apply (Nat.factorial_le_pow (2*M)).trans
  apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
  rw [←pow_mul,←pow_two]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)
  apply f.lg.trans
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  unfold grid ratio
  nlinarith only [Nat.zero_le (C*r)]

theorem copies_pos : 0 < copies (grid C r) r g := by
  have := f.group
  have := f.pos
  have := count_pos f.qpos 0
  unfold copies
  positivity
omit f in
theorem rem_bound (C g : ℕ) (h : M ≤ r) :
    M * (copies (grid C r) r g * (2*M)) ≤ g * remCap C r := by
  apply (Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))).trans
  unfold copies remCap
  exact le_of_eq (by ring)

theorem rem_lt : g * remCap C r < n := by
  have p : remCap C r < n/g :=
    lt_of_lt_of_le (by
      unfold needed
      have : remCap C r+1 ≤ (r+1)^4*(remCap C r+1) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) f.room
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left p f.group) (Nat.mul_div_le ..)

theorem divide (v : Profile M) (hv : bits v = n) (h : M ≤ r) :
    ∃ u w : Profile M, v = copies (grid C r) r g • u + w ∧
    1 ≤ bits u ∧ bits w ≤ g * remCap C r ∧
    Shared.width (grid C r) (2*bits u) 0 ≤ (ratio C)^2*(n/g) := by
  obtain ⟨u,w,d,b⟩ := Product.split v _ f.copies_pos
  rw [d,bits_add,bits_scale] at hv
  have hw := b.trans (rem_bound C g h)
  refine ⟨u,w,d,?_,hw,?_⟩
  · by_contra! z
    rw [show bits u = 0 by omega,mul_zero,zero_add] at hv
    exact (Nat.not_le_of_gt f.rem_lt) (hv ▸ hw)
  have a : r*r*(count (grid C r) 0 * (2*bits u)) ≤ n/g := by
    apply (Nat.le_div_iff_mul_le f.group).mpr
    calc
      _ = copies (grid C r) r g * bits u := by unfold copies; ring
      _ ≤ n := by omega
  apply le_trans _ (Nat.mul_le_mul_left (ratio C ^ 2) a)
  unfold Shared.width grid
  exact le_of_eq (by ring)
end Fit
end
end Sharp.Abel.Product.Plan

/-! # One-step charging, including the correction path and discarded axes -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C M n r g H t q L : ℕ} {coarse exact : Bool}
variable {b A p y slow R U T K w : ℕ}

def unitRate (C L : ℕ) := C*(L+C)*ratio C+1
def headRate (C K : ℕ) :=
  C*(2*C*C*(K+1)) + 2*C*(C*(K+1)+(2*K+3)+1)
def fullRate (C L : ℕ) := 4*headRate C (unitRate C L) + C*2 + 1

theorem volume (h : 1 ≤ g) (v : 1 ≤ t) (a : g*t ≤ n) :
    (g.sqrt+1)*(t.sqrt+1) ≤ 4*(n.sqrt+1) := by
  have g1 := Nat.sqrt_pos.mpr h
  have t1 := Nat.sqrt_pos.mpr v
  have u : g.sqrt*t.sqrt ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [←pow_two, mul_pow]
    exact (Nat.mul_le_mul (Nat.sqrt_le' _) (Nat.sqrt_le' _)).trans a
  apply (Nat.mul_le_mul (show g.sqrt+1 ≤ 2*g.sqrt by omega)
    (show t.sqrt+1 ≤ 2*t.sqrt by omega)).trans
  linarith only [u]

theorem priceOf (h : Shared.width q b 0 ≤ (ratio C)^2*t)
    (a : (q+1)^C*(A+1) ≤ t.sqrt) :
    Shared.rate C q b L A ≤ (C*L*ratio C+1)*(t.sqrt+1) := by
  have e : (Shared.width q b 0).sqrt + 1 ≤ ratio C * (t.sqrt+1) := by
    apply Nat.sqrt_lt.mpr
    rw [←pow_two,mul_pow]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _)
      (pow_pos (ratio_pos _) _))
  unfold Shared.rate
  linarith only [Nat.mul_le_mul_left (C*L) e,a]

theorem uprice (pos : 1 ≤ T) (hp : 1 ≤ U)
    (a : y ≤ K*T) (b : slow ≤ U*(K*T)) :
    R*(y + slow + 3) ≤ R*U*((2*K+3)*T) := by
  rw [mul_assoc R]
  apply Nat.mul_le_mul_left
  have v := Nat.le_mul_of_pos_left (K*T) hp
  have w := Nat.mul_pos hp pos
  linarith only [v,w,b,a]

theorem charge
    (main : p ≤ (K+1)*T) (tail : y ≤ R*((2*K+3)*T))
    (hR : 1 ≤ R) (hT : 1 ≤ T) (sm : A*R ≤ g.sqrt)
    (vol : (g.sqrt+1)*T ≤ 4*(n.sqrt+1))
    (rem : M^2*(w.sqrt+1) ≤ 2*(n.sqrt+1)) :
    C*(g.sqrt+1)*(2*C*C*p) + A*(2*C*(C*p+y+1)) + C*M^2*(w.sqrt+1) ≤
      (4*headRate C K+C*2+1)*(n.sqrt+1) := by
  have ma : C*(g.sqrt+1)*(2*C*C*p) ≤ C*(2*C*C*(K+1)) * (4*(n.sqrt+1)) := by
    apply le_trans _ (Nat.mul_le_mul_left _ vol)
    linarith only [Nat.mul_le_mul_left (C*(g.sqrt+1)*(2*C*C)) main]
  have mx : C*p+y+1 ≤ R*((C*(K+1)+(2*K+3)+1)*T) := by
    have e := main.trans (Nat.le_mul_of_pos_left _ hR)
    linarith only [Nat.mul_le_mul_left C e,tail,Nat.mul_pos hR hT]
  have ta : A*(2*C*(C*p+y+1)) ≤ 2*C*(C*(K+1)+(2*K+3)+1) * (4*(n.sqrt+1)) := by
    apply le_trans _ (Nat.mul_le_mul_left _ vol)
    apply (Nat.mul_le_mul_left A (Nat.mul_le_mul_left (2*C) mx)).trans
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right T
      (sm.trans (Nat.le_add_right _ 1))))
    exact le_of_eq (by ring)
  unfold headRate
  linarith only [ma,ta,Nat.mul_le_mul_left C rem,Nat.zero_le n.sqrt]

namespace Fit
variable (f : Fit coarse exact C n r g H)

include f

theorem leftover (m : M ≤ r) (a : w ≤ g*remCap C r) :
    M^2*(w.sqrt+1) ≤ 2*(n.sqrt+1) := by
  have k : (M^2)^2*(w+1) ≤ n := by
    apply le_trans _ (Nat.mul_div_le n g)
    apply le_trans _ (Nat.mul_le_mul_left g f.room)
    unfold needed
    have e : w+1 ≤ g*(remCap C r+1) := by
      rw [mul_add,mul_one]
      have := f.group
      omega
    rw [←pow_mul]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (m.trans (Nat.le_add_right _ 1)) _) e).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have h : M^2*w.sqrt ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [←pow_two,mul_pow]
    exact (Nat.mul_le_mul_left _ ((Nat.sqrt_le' _).trans (Nat.le_add_right ..))).trans k
  have d : M^2 ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [←pow_two]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans k
  linarith only [h,d]

theorem billRate (L : ℕ) (m : M ≤ r) (a : w ≤ g * remCap C r)
    (h : Shared.width (grid C r) b 0 ≤ (ratio C)^2*(n/g)) :
    work coarse exact C M (grid C r) r g b L H w ≤ fullRate C L*(n.sqrt+1) := by
  let q := grid C r
  let T := (n/g).sqrt+1
  let K := unitRate C L
  let R := aux exact C r H * (r+1)^2
  have ph : 1 ≤ T := Nat.succ_pos _
  have pr : 1 ≤ (r+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have mk : 1 ≤ R := Nat.mul_pos (aux_pos ..) pr
  have fc : fee coarse C r ≤ (n/g).sqrt := Nat.le_sqrt.mpr (by rw [←pow_two];exact f.cost)
  have fa : aux exact C r H ≤ T :=
    (Nat.le_sqrt.mpr (by rw [←pow_two];exact f.correction)).trans (Nat.le_add_right ..)
  have y : Shared.rate C q b L (sparsePrice coarse C q) ≤ K*T := by
    apply (priceOf (L:=L) h fc).trans
    unfold K unitRate
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _)
  have p := Nat.add_le_add y fa
  rw [←Nat.succ_mul] at p
  apply charge (K:=K) (T:=T) (R:=R) p _ mk ph
    (Nat.le_sqrt.mpr (by rw [←pow_two];exact f.tail))
    (volume f.group f.tile (Nat.mul_div_le ..)) (f.leftover m a)
  split
  · rename_i ex
    have hc := f.compatible ex
    have sl : Shared.rate C q b (C*M^2) (2^(C*q)) ≤ (r+1)^2*(K*T) := by
      rw [hc] at fc
      apply (priceOf (L:=C*M^2) h fc).trans
      rw [←mul_assoc _ K T]
      apply Nat.mul_le_mul_right
      unfold K unitRate
      have c : C*M^2 ≤ (r+1)^2*(L+C) := by
        rw [mul_comm C]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.le_add_left ..)
      linarith only [Nat.mul_le_mul_left (C*ratio C) c,pr]
    simpa only [R,aux,ex,ite_true] using uprice (R:=length q H) ph pr y sl
  · exact Nat.zero_le _
end Fit
end
end Sharp.Abel.Product.Plan

/-! # Closing a single reduction against an eventual cost bound -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C M n r g t i j L τ : ℕ} {coarse exact : Bool}
variable {Z Y U V : ℕ → ℕ} {e k : ℕ}

theorem logsm (j : ℕ) : Monotone (Cyclic.logs j) := by
  induction j with
  | zero => exact fun _ _ a => a
  | succ j ih => exact fun _ _ a => ih (log_mono a)

theorem logsle (j m : ℕ) : Cyclic.logs j m ≤ m := by
  induction j generalizing m with
  | zero => exact le_rfl
  | succ j ih => exact (ih _).trans (Nat.log2_le_self _)

/-- The exponent controlling coefficient heights can be chosen independently
of the amount of storage allotted to the batch and its flag. -/
def Saves (Z Y : ℕ → ℕ) : Prop :=
  ∃ L j τ : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (v : Profile M),
    bits v = n → 2 ≤ M → M ≤ Cyclic.logs j n →
    Bill v (L*(n.sqrt+1)) (Z n) (Y n) (tower τ (n+2))

def Capped (Z : ℕ → ℕ) : Prop :=
  ∃ k, ∀ᶠ n : ℕ in atTop, Z n ≤ tower k (n+2)

theorem capped_poly (a : Poly id Z) : Capped Z :=
  ⟨1,a.exp_le.mono fun _ h => h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩

/-- The child profiles can be rounded up to any common envelope `t`. -/
def Next (coarse exact : Bool) (C : ℕ) (Z Y U V : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ r g t : ℕ, Fit coarse exact C n r g (Y t) ∧ t ≤ n ∧ (ratio C)^2*(n/g) ≤ t ∧
    (∀ b, Shared.width (grid C r) b 0 ≤ (ratio C)^2*(n/g) →
      storage coarse C (grid C r) r g b (Z t) ≤ U n) ∧
    (if exact then 1 else length (grid C r) (Y t)) ≤ V n

namespace Saves

theorem mono (a : Saves Z Y) (h : ∀ᶠ n : ℕ in atTop, Z n ≤ U n ∧ Y n ≤ V n) :
    Saves U V := by
  obtain ⟨L,j,τ,p,b⟩ := a
  refine ⟨L,j,τ,p,?_⟩
  filter_upwards [h,b] with n hv e
  exact fun M v d hm l => (e M v d hm l).mono le_rfl hv.1 hv.2

theorem shrink (a : Saves Z Y) (s : Step C)
    (mz : Monotone Z) (my : Monotone Y) (cz : Capped Z) (cy : Capped Y)
    (h : ∀ᶠ n in atTop, Next coarse exact C Z Y U V n) :
    Saves U V := by
  obtain ⟨L,j,τ,p,b⟩ := a
  obtain ⟨e,ez⟩ := cz
  obtain ⟨k,ky⟩ := cy
  obtain ⟨n₀,ht⟩ := eventually_atTop.mp b
  let R := τ+e+k
  refine ⟨fullRate C L,j+2,R+9+C,by unfold fullRate;omega,?_⟩
  filter_upwards [h,ez,ky,(logTop.comp logTop).eventually (eventually_ge_atTop n₀),
    eventually_ge_atTop L] with n avail zn yn ln lc
  obtain ⟨r,g,t,f,tn,tg,zu,yv⟩ := avail
  intro M v nv lm sm
  have l : M ≤ n.log2.log2 := sm.trans (logsle j _)
  have m := l.trans f.lg_le
  obtain ⟨u,w,d,pu,wide,sz⟩ := f.divide v nv m
  have recs : ∀ i ≤ rounds (grid C r),
      Bill (child u (grid C r) i) (L*((bits (child u (grid C r) i)).sqrt+1))
        (Z t) (Y t) (tower τ (t+2)) := by
    intro i _
    let a := bits (child u (grid C r) i)
    have lo : n.log2.log2 ≤ a := by
      unfold a
      rw [child_bits]
      exact f.lg_le.trans ((grid_ge ..).trans (width_ge f.qpos pu _))
    have hi : a ≤ t := by
      unfold a
      rw [child_bits]
      exact (width_le _ _ (show bits u ≤ 2*bits u by omega)).trans (sz.trans tg)
    have x := ht a (ln.trans lo) M _ rfl lm (sm.trans (logsm j lo))
    exact (x.mono le_rfl (mz hi) (my hi)).grow (tower.mono _ (Nat.add_le_add_right hi 2))
  have bill := s M v u w _ _ _ L _ _ _ _ _ lm pu f.pos f.group p f.cbound f.reserve
    (f.cyclic l) f.compatible d recs
  rw [nv] at bill
  apply (bill.mono (f.billRate L m wide sz) (zu _ sz) yv).grow
  have hn : n ≤ tower R (n+2) := (Nat.le_add_right _ _).trans (tower.input ..)
  have hm : M ≤ tower R (n+2) := m.trans (f.rbound.trans hn)
  have b₁ := tower.add hn hm
  have b₂ := tower.add b₁ (le_trans (f.small.trans hn) (tower.depth _ (Nat.le_add_right R 1)))
  have b₃ := tower.add b₂ (le_trans (f.rbound.trans hn) (tower.depth _ (by omega : R ≤ R+2)))
  have b₄ := tower.add b₃ (le_trans (f.gbound.trans hn) (tower.depth _ (by omega : R ≤ R+3)))
  have b₅ := tower.add b₄ (le_trans (lc.trans hn) (tower.depth _ (by omega : R ≤ R+4)))
  have b₆ := tower.add b₅ (le_trans ((mz tn).trans zn) (tower.depth _ (by unfold R;omega : e ≤ R+5)))
  have b₇ := tower.add b₆ (le_trans ((my tn).trans yn) (tower.depth _ (by unfold R;omega : k ≤ R+6)))
  have b₈ := tower.add b₇ (tower.both (by unfold R;omega : τ ≤ R+7) (Nat.add_le_add_right tn 2))
  have b₉ := tower.add b₈ (le_trans (Nat.le_add_left 2 n) (tower.input ..))
  exact tower.apply b₉ C
end Saves
end
end Sharp.Abel.Product.Plan

/-! # Polynomial and subexponential terms in the parameter choices -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C n g H t q z : ℕ} {exact : Bool}
variable {X Y R Q B : ℕ → ℕ} {D : ℕ}

theorem pgrid (C : ℕ) (a : Poly X R) : Poly X (fun n => grid C (R n)) :=
  (Poly.const X (ratio C)).mul a

theorem prounds (a : Poly X Q) : Poly X (fun n => rounds (Q n)) :=
  a.log.add (Poly.const X 1)

theorem pcount (a : Poly X Q) : Poly X (fun n => count (Q n) 0) := by
  apply (((Poly.const X 2).mul (a.add (Poly.const X 1))).pow 32).mono
  refine Eventually.of_forall fun n => ?_
  rw [count_eq,digit,←pow_mul,mul_comm,rounds,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ']
  apply Nat.mul_le_mul_left
  by_cases z : Q n = 0
  · simp [z]
  exact (Nat.log2_self_le z).trans (Nat.le_add_right ..)

theorem pneeded (C : ℕ) : Poly id (needed C) := by
  have a := Poly.self id
  have b := Poly.const id
  have p := (((((b 4).mul a).mul a).mul (a.mul a)).mul (pcount (pgrid C a)))
  exact (b 1).add (((a.add (b 1)).pow 4).mul (p.add (b 1)))

theorem pfee (C : ℕ) : Poly id (fee true C) := by
  have a := pgrid C (Poly.self id)
  have b := Poly.const id
  exact ((a.add (b 1)).pow C).mul (((((b C).mul a).add (b 1)).pow C).add (b 1))

theorem paux (C : ℕ) (exact : Bool) (a : Poly X R) (b : Poly X Y) :
    Poly X (fun n => aux exact C (R n) (Y n)) := by
  cases exact
  · exact Poly.const X 1
  · exact (Poly.const X 1).add (((prounds (pgrid C a)).add (Poly.const X 1)).mul b)

theorem little (e : Tendsto R atTop atTop) (a : Poly (fun n => (R n).log2) X) :
    ∀ᶠ n in atTop, X n ≤ R n := by
  obtain ⟨k,b⟩ := a
  exact (b.and (e.eventually (under_log k))).mono fun _ h => h.1.trans h.2

theorem log_below (D : ℕ) (p : 1 ≤ D) :
    ∀ᶠ n in atTop, (2*n.log2.log2)^2 ≤ Dyadic.index D n := by
  let X := fun n : ℕ => n.log2.log2
  have a := (((Poly.const X 2).mul (Poly.self X)).pow 2).mul (Poly.const X D)
  exact (little logTop a).mono fun _ h => (Nat.le_div_iff_mul_le p).mpr h

theorem loss_bound (C : ℕ) (a : Poly R Y) (e : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, (loss C (R n) * Y n)^2 ≤ 2^(R n) := by
  let X := fun n => (R n).log2
  have h := (Poly.const X C).mul (((Poly.self X).add (Poly.const X 1)).pow 2)
  have v := (h.add (a.log_of_pow.add (Poly.const X 1))).mul (Poly.const X 2)
  filter_upwards [little e v] with n sm
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Nat.lt_log2_self.le) _).trans
  unfold loss
  rw [←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) sm

theorem tail_bound (C : ℕ) (e : Tendsto R atTop atTop)
    (a : Poly R (fun n => aux exact C (R n) (Y n))) (b : Poly R B) :
    ∀ᶠ n in atTop, tailCost exact C (R n) (Y n)^2 * (B n) ≤ 2^(R n) := by
  have v := (a.mul (((Poly.self R).add (Poly.const R 1)).pow 2)).mul b
  filter_upwards [loss_bound C v e] with n u
  unfold tailCost
  rw [←mul_assoc, mul_pow] at u
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans u

theorem tile_enough (p : 1 ≤ g) (h : g ≤ n/t) (d : 1 ≤ t) : t ≤ n/g :=
  (Nat.le_div_iff_mul_le p).mpr ((mul_comm t g).le.trans ((Nat.le_div_iff_mul_le d).mp h))

theorem tile_below (p : 1 ≤ n/t) (d : 1 ≤ t) : n/(n/t) ≤ 2*t := by
  have e : n < (n/t+1)*t := by rw [mul_comm];exact Nat.lt_mul_div_succ _ d
  have h := e.trans_le (Nat.mul_le_mul_right t (show n/t+1 ≤ 2*(n/t) by omega))
  rw [mul_assoc, mul_left_comm] at h
  exact le_of_lt ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm _ (n/t)]))

theorem slow_params (C : ℕ) :
    ∃ P, ∀ᶠ n : ℕ in atTop, ∀ H, Fit true false C n n.log2 (n / big P n.log2) H ∧
      n / (n / big P n.log2) ≤ 2*big P n.log2 := by
  obtain ⟨P,a⟩ := (pneeded C).add ((pfee C).pow 2)
  refine ⟨P,?_⟩
  have k := tail_bound C (Y:=fun _ => 0) (exact:=false) logTop
    (Poly.const Nat.log2 1) ((Poly.self Nat.log2).bigOf P)
  filter_upwards [logTop.eventually a,k,log_below 1 le_rfl,logTop.eventually (eventually_ge_atTop 1),
    (pgrid C (Poly.self Nat.log2)).small,under_log P] with n ha hk l p q v
  intro H
  have t := big_pos P n.log2
  have gp : 1 ≤ n / big P n.log2 := (Nat.le_div_iff_mul_le t).mpr (by simpa)
  have tile := tile_enough gp le_rfl t
  refine ⟨⟨by simp,p,?_,q,gp,?_,?_,?_,?_,?_⟩,tile_below gp t⟩
  · simpa [Dyadic.index] using l
  · exact (Nat.div_le_self ..).trans (Nat.lt_log2_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (Nat.le_add_right ..).trans (ha.trans tile)
  · exact (Nat.le_add_left ..).trans (ha.trans tile)
  · exact (show 1^2 ≤ big P n.log2 by simpa using t).trans tile
  · exact (Nat.le_div_iff_mul_le t).mpr (hk.trans (Nat.log2_self_le
      (by have := t.trans v; omega)))
end
end Sharp.Abel.Product.Plan

/-! # A coarse step replaces child sizes by a polynomial in the logarithm -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C n g H t q j z : ℕ} {exact : Bool}
variable {b A P k e : ℕ} {Z Y : ℕ → ℕ}

def coarseReserve (C n : ℕ) := C*n + n^(C*ratio C)
def coarsePrivate (C n : ℕ) := n*(1+C*n*n+n*n*(1+2*n))
def coarseSparse (C n : ℕ) :=
  (n^(C*ratio C)+(coarseReserve C n + coarsePrivate C n)+2)^C
def overhead (C n : ℕ) :=
  (rounds n+1) + coarseSparse C n + coarseReserve C n + n + C*n*n*n + n*(n*n)

theorem pOverhead (C : ℕ) : Poly id (overhead C) := by
  have x := Poly.self id
  have v := Poly.const id
  have pc := ((v C).mul x).mul x
  have pr := ((v C).mul x).add (x.pow (C*ratio C))
  have pp := x.mul (((v 1).add pc).add ((x.mul x).mul ((v 1).add ((v 2).mul x))))
  have ps := (((x.pow (C*ratio C)).add (pr.add pp)).add (v 2)).pow C
  exact ((((((prounds x).add (v 1)).add ps).add pr).add x).add (pc.mul x)).add
    (x.mul (x.mul x))

theorem coarse_storage (h : Fit true false C n n.log2 g H)
    (w : Shared.width (grid C n.log2) b 0 ≤ n) (z : ℕ) :
    storage true C (grid C n.log2) n.log2 g b z ≤ overhead C n * (z+1) := by
  let q := grid C n.log2
  have p : 2^(C*q) ≤ n^(C*ratio C) := by
    unfold q grid
    rw [←mul_assoc,mul_comm _ n.log2,pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt h.live)) _
  have a : reserveBits C q b ≤ coarseReserve C n := Nat.add_le_add (Nat.mul_le_mul_left C w) p
  have u : count q 0*b ≤ n := (Nat.le_mul_of_pos_left _ (Nat.mul_pos h.qpos h.qpos)).trans w
  have l := h.rbound
  have s := h.gbound
  have d : privateBits C q n.log2 g b ≤ coarsePrivate C n := by
    unfold privateBits coarsePrivate
    gcongr
  have e : sparseBits true C q n.log2 g b ≤ coarseSparse C n :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add p (Nat.add_le_add a d)) _) _
  have f : rounds q+1 ≤ rounds n+1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (log_mono h.small) _) _
  have v : C*n.log2*n.log2*g ≤ C*n*n*n := by gcongr
  have x : g*(n.log2*n.log2) ≤ n*(n*n) := by gcongr
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right z f) e) a) s) v) x).trans
  unfold overhead
  rw [mul_add, mul_one]
  have t : (rounds n+1)*z ≤
      (rounds n+1+coarseSparse C n+coarseReserve C n+n+C*n*n*n+n*(n*n))*z :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Envelope functions are chosen monotone so a single child bound works for all calls. -/
def logarithm (k n : ℕ) := big k n.log2
def push (A P : ℕ) (Z : ℕ → ℕ) (n : ℕ) := big A n*(Z (logarithm P n)+1)

theorem mlog (k : ℕ) : Monotone (logarithm k) := fun _ _ h => big_mono le_rfl (log_mono h)
theorem mBig (k : ℕ) : Monotone (big k) := fun _ _ h => big_mono le_rfl h
theorem pLog (k : ℕ) : Poly Nat.log2 (logarithm k) := (Poly.self Nat.log2).bigOf k

theorem mpush (A P : ℕ) (a : Monotone Z) : Monotone (push A P Z) := fun _ _ h =>
  Nat.mul_le_mul (mBig A h) (Nat.add_le_add_right (a (mlog P h)) 1)

theorem cpush (A P : ℕ) (a : Monotone Z) (b : Capped Z) : Capped (push A P Z) := by
  obtain ⟨k,v⟩ := b
  refine ⟨max 1 (k+1)+2,?_⟩
  filter_upwards [grow A,under_log P,v] with n ga lp h
  have c : 1 ≤ tower k (n+2) := (show 1 ≤ n+2 by omega).trans (tower.input ..)
  exact tower.mul' (h:=1) (ga.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    (tower.add ((a lp).trans h) c)

theorem coarse_choices (C : ℕ) :
    ∃ A P : ℕ, 1 ≤ P ∧ ∀ (Z Y : ℕ → ℕ),
    ∀ᶠ n in atTop, Next true false C Z Y (push A P Z)
      (fun n => logarithm A n * (Y (logarithm P n)+1)) n := by
  obtain ⟨k,v⟩ := slow_params C
  obtain ⟨P,p⟩ := ((Poly.const Nat.log2 (ratio C ^ 2)).mul
    ((Poly.const Nat.log2 2).mul (pLog k)))
  obtain ⟨A,a⟩ := pOverhead C
  obtain ⟨B,b⟩ := (prounds (pgrid C (Poly.self Nat.log2))).add (Poly.const Nat.log2 1)
  refine ⟨A+B,P+1,Nat.succ_pos _,?_⟩
  intro Z Y
  filter_upwards [v,p,a,b,under_log (P+1)] with n h u m l t
  let g := n / big k n.log2
  obtain ⟨f,j⟩ := h (Y (logarithm (P+1) n))
  have e : (ratio C)^2*(n/g) ≤ logarithm (P+1) n :=
    (Nat.mul_le_mul_left _ j).trans (u.trans (big_mono (Nat.le_add_right ..) le_rfl))
  refine ⟨n.log2,g,logarithm (P+1) n,f,t,e,?_,?_⟩
  · intro w hw
    exact (coarse_storage f (hw.trans (e.trans t)) _).trans (Nat.mul_le_mul_right _
      (m.trans (big_mono (Nat.le_add_right ..) le_rfl)))
  · have d := l.trans (big_mono (Nat.le_add_left B A) le_rfl)
    apply le_trans _ (Nat.mul_le_mul_right _ d)
    simp only [Bool.false_eq_true,↓reduceIte,length,mul_add,mul_one]
    omega
end
end Sharp.Abel.Product.Plan

/-! # Removing the initial storage tower by paired logarithmic steps -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
variable {C M n L : ℕ} {exact : Bool}
variable {d k A P : ℕ} {Z Y : ℕ → ℕ}

def towers (d k n : ℕ) := tower d (big k n)

theorem mtowers (d k : ℕ) : Monotone (towers d k) := fun _ _ h => tower.mono d (mBig k h)

theorem ctowers (d k : ℕ) : Capped (towers d k) := by
  refine ⟨1+d,?_⟩
  filter_upwards [grow k] with n p
  exact tower.apply (h:=1) (p.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))) d

theorem tower_gap (d k n : ℕ) : tower d n + k ≤ tower d (n+k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (tower.strict d (Nat.lt_succ_self _)))

theorem tower_absorb (d : ℕ) (a : Poly id Z) :
    ∃ k, ∀ᶠ n in atTop, Z n * (tower d n + 1) ≤ towers d k n := by
  cases d with
  | zero => exact a.mul ((Poly.self id).add (Poly.const id 1))
  | succ d =>
    obtain ⟨k,p⟩ := (Poly.self id).add (a.mul (Poly.const id 2))
    refine ⟨k,?_⟩
    filter_upwards [p] with n h
    apply le_trans _ (tower.mono _ h)
    simp only [id_eq,tower_succ]
    have u : 1 ≤ 2^tower d n := Nat.one_le_pow _ _ (by decide)
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (tower_gap d (Z n*2) n))
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_left _ (@Nat.lt_two_pow_self (Z n*2)).le)
    linarith only [Nat.mul_le_mul_left (Z n) u]

theorem double_log (k P : ℕ) :
    ∀ᶠ n in atTop, big k (logarithm P (logarithm P n)) ≤ n.log2 :=
  little logTop ((((pLog P).log_of_pow).bigOf P).bigOf k)

theorem push_twice (d k A P : ℕ) :
    ∃ D, ∀ᶠ n in atTop,
      push A P (push A P (towers (d+1) k)) n ≤ towers d D n := by
  have f := ((Poly.self id).bigOf A).mul (((pLog P).from_log.bigOf A).add (Poly.const id 1))
  obtain ⟨D,p⟩ := tower_absorb d f
  refine ⟨D,?_⟩
  filter_upwards [p,double_log k P,eventually_ge_atTop 1] with n h l live
  have e : towers (d+1) k (logarithm P (logarithm P n)) ≤ tower d n := by
    unfold towers
    rw [add_comm d,← tower.comp]
    exact tower.mono _ ((Nat.pow_le_pow_right (by decide) l).trans
      (Nat.log2_self_le (Nat.ne_of_gt live)))
  apply le_trans _ h
  unfold push
  simp only [id_eq]
  rw [mul_assoc (big A n)]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right e 1)) (Nat.le_add_left ..)

def Coarse (C A P : ℕ) : Prop :=
  ∀ Z Y, ∀ᶠ n in atTop, Next true false C Z Y (push A P Z)
    (fun n => logarithm A n * (Y (logarithm P n)+1)) n

theorem Saves.coarseStep (a : Saves Z Y) (s : Step C) (c : Coarse C A P)
    (mz : Monotone Z) (my : Monotone Y) (cz : Capped Z) (cy : Capped Y) :
    Saves (push A P Z) (push A P Y) := by
  apply (a.shrink s mz my cz cy (c Z Y)).mono
  exact Eventually.of_forall fun n => ⟨le_rfl,
    Nat.mul_le_mul_right _ (big_mono le_rfl (Nat.log2_le_self _))⟩

theorem Saves.peel (a : Saves (towers (d+1) k) (towers (d+1) k))
    (s : Step C) (c : Coarse C A P) :
    ∃ D, Saves (towers d D) (towers d D) := by
  have m := mtowers (d+1) k
  have v := ctowers (d+1) k
  have b := a.coarseStep s c m m v v
  have h := b.coarseStep s c (mpush _ _ m) (mpush _ _ m) (cpush _ _ m v) (cpush _ _ m v)
  obtain ⟨D,p⟩ := push_twice d k A P
  exact ⟨D,h.mono (p.and p)⟩

theorem Saves.peelAll (a : Saves (towers d k) (towers d k))
    (s : Step C) (c : Coarse C A P) : ∃ D, Saves (big D) (big D) := by
  induction d generalizing k with
  | zero => exact ⟨k,a⟩
  | succ d ih =>
    obtain ⟨u,b⟩ := a.peel s c
    exact ih b

theorem first (a : Initial) : ∃ d, Saves (towers d 1) (towers d 1) := by
  obtain ⟨L,d,n₀,p,h⟩ := a
  refine ⟨d,L,1,d,p,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro M v d m l
  subst n
  simpa only [towers,big,pow_one] using h M v m hn l

theorem polynomial (a : Initial) (s : Step C) :
    ∃ D B, Saves (big D) (logarithm B) := by
  obtain ⟨A,P,_,c⟩ := coarse_choices C
  obtain ⟨d,b⟩ := first a
  obtain ⟨k,h⟩ := b.peelAll s c
  have f := (Poly.self id).bigOf k
  have e := h.shrink s (mBig k) (mBig k) (capped_poly f) (capped_poly f) (c _ _)
  have v := ((pLog P).bigOf k).add (Poly.const Nat.log2 1)
  obtain ⟨D,u⟩ := ((Poly.self id).bigOf A).mul v.from_log
  obtain ⟨B,l⟩ := (pLog A).mul v
  exact ⟨D,B,e.mono (u.and l)⟩
end
end Sharp.Abel.Product.Plan
