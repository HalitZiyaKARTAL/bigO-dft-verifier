import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Submission.M29
import Submission.M32
import Submission.M4
import Submission.M5
import Submission.M6
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 1: the cost formula, split into its counts

`ActionReplay.replayActionCosts` is the closed cost formula that the kernel-checked price
certificate controls (through `PriceTreeReplay.actionBudgetExcess`). Its building blocks
(`tableCost`, `readShellCost`, `omega`, ...) are `private` in `ActionReplay`. This file restates
them as public definitions with identical bodies. `mixCosts_eq` and `actionBudgetExcess_eq`
prove that the restatement agrees, by `rfl`.

`mixRates` names the three *counts* inside the three costs. They are what the combinatorics
must realize:

| field   | meaning (log on the `D = 2^H` scale, per unit of private mass)            | formula                              |
|---------|----------------------------------------------------------------------------|--------------------------------------|
| `table` | marginal-table volume relative to the bank, plus replication: `R+A`        | `B(c,d)-B(1,d)-B(c,1-v)-2(v-x)+B(c-d,p)` `+ B(p,w)-C` |
| `route` | routed owner groups per query: `Q`                                         | `Σ_i B(s_i,r_i+u_i(s_i-r_i)) - C + 2x` |
| `group` | keys per owner group: `z`                                                  | `B(c-1+x+w,w)`                       |
| `W`     | tile rank exponent `Ω(a,1,k)+ξ`                                            |                                      |

The costs are then `[table+(W-k-1)z, route+(W-k-a)z, k z]` (`mixCosts_rates`, by `rfl`).

The
error is `1.6e-6, 9e-5, 5e-5, 5e-6` for `R`, `A`, `z`, `Q` at `H = 2·10^6`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate

noncomputable section

/-- `ActionReplay.omega`: Uznański's curve value of the shape `(a,1,k)`. -/
def mixOmega (a k : ℚ) : ℚ :=
  let large := max a (max 1 k)
  let small := min a (min 1 k)
  let middle := a+1+k-large-small
  large+middle+(max 0 ((large+middle)*small-large*middle))^2/(4*large*middle*small)

def mixDot (a b : List ℚ) : ℚ := ((a.zip b).map fun (x,y) => x*y).sum

def mixProfileDot (shells : List (ℚ × ℚ)) (a : ℚ × ℚ → ℚ) (profile : List ℝ) : ℝ :=
  (shells.zipWith (fun shell r => (a shell : ℝ) * r) profile).sum

def mixMaskDot (mask : List ℚ) (profile : List ℝ) : ℝ :=
  (mask.zipWith (fun (m : ℚ) r => (m : ℝ)*r) profile).sum

def mixAffinePrivateSum (sizes : List ℚ) (profile values : List ℝ) : ℝ :=
  (sizes.zipWith (fun (n : ℚ) x => (n : ℝ)*x) values).sum -
    (profile.zipWith (· * ·) values).sum

/-- Relative marginal-table volume `R` (prefix histories, outside words, lost labels). -/
def mixTableCost (c v d : ℚ) (x : ℝ) : ℝ :=
  binomialEntropy c d - binomialEntropy 1 d - binomialEntropy c (1-(v : ℝ)) -
    2*((v : ℝ)-x) + binomialEntropy ((c : ℝ)-d) (1-(d : ℝ)-x)

/-- Routed owners contributed by one shell. -/
def mixReadShellCost (n u mask : ℚ) (r : ℝ) : ℝ :=
  (mask : ℝ) * (binomialEntropy (n : ℝ) (r + (u : ℝ) * ((n : ℝ) - r)) -
    ((n : ℝ) - r) * binomialEntropy 1 (u : ℝ) + 2*r)

def mixShellCost : (ℚ × ℚ) × (ℚ × ℚ) → ℝ → ℝ
  | ((n, _),(u,m)), r => mixReadShellCost n u m r

/-- The counts inside the three costs of one action at one profile. -/
structure MixRates where
  table : ℝ
  route : ℝ
  group : ℝ
  W : ℚ

/-- The counts of an action, with exactly the `let`s of `replayActionCosts`. -/
def mixRates (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) : MixRates :=
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let rates := mask.zip u
  let d := (sizes.take depth).sum
  let P := mixAffinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
  let U := mixAffinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
  let H := mixAffinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
  let x := mixProfileDot rates Prod.fst profile
  let w := (mixDot sizes u : ℝ) - mixProfileDot rates Prod.snd profile
  let Z := binomialEntropy ((c : ℝ)-1+x+w) w
  let shells := (sizes.zip reference).zip (u.zip mask)
  ⟨mixTableCost c v d (mixMaskDot mask profile) + (binomialEntropy P U-H),
    (shells.zipWith mixShellCost profile).sum, Z, mixOmega a k + xi⟩

/-- The three costs from the counts. -/
def mixCosts (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) : List ℝ :=
  let r := mixRates sizes reference c v depth owners a k xi profile
  [r.table + ((r.W-k-1 : ℚ) : ℝ)*r.group, r.route + ((r.W-k-a : ℚ) : ℝ)*r.group, (k : ℝ)*r.group]


/-- The counts of a menu action at a profile, for a replay geometry. -/
def actionRates (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (profile : List ℝ) : MixRates :=
  mixRates g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi profile

/-- The budget excess of the certificate, restated. -/
def mixExcess (budgets : List ℚ) (costs : List ℝ) (i : Fin 3) : ℝ :=
  ((costs.zip budgets).map fun (cost,budget) => cost-((1*budget : ℚ) : ℝ))[i.val]?.getD 0

/-- `actionBudgetExcess` is `mixExcess` of `mixCosts`. -/
theorem actionBudgetExcess_eq (g : PriceTreeReplay.Geometry) (profile : List ℝ)
    (act : PriceTreeReplay.Action) (i : Fin 3) :
    PriceTreeReplay.actionBudgetExcess g profile act i =
      mixExcess g.budgets (mixCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi profile) i := rfl

/-- With three budgets, the excess is cost minus budget, coordinate by coordinate. -/
theorem mixExcess_three (b₀ b₁ b₂ : ℚ) (c₀ c₁ c₂ : ℝ) :
    mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 0 = c₀-b₀ ∧ mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 1 = c₁-b₁ ∧
      mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 2 = c₂-b₂ := by
  simp [mixExcess]

/-! ## The concrete certificate data

The composition theorem is stated for any accepted geometry whose budgets are the saved
budgets of the high stage; `GeneratedReflection.Main` supplies `concrete_price_check` for
`geometry` / `node_root`, whose budgets are these (`v = 501554029466289/6250000000000000`
is `8024864471460624/10^17` in lowest terms, the reference `59827039/20000000` is
`299135195/10^8`). -/

/-- The budget list of the saved high stage. -/
def savedMixBudgets : List ℚ :=
  PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease

end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The full rectangular curve on spectral angles

`rectangular_angle_size_bound` (in `FoldedTrial`) gives the output-linear branch
`a+b` of Uznański's rectangular exponent curve. This file adds the middle branch,
`a+b+((a+b)c-ab)^2/(4abc)`, and combines both into one bound for every positive
shape. The middle branch is Wolstenholme's inequality (`rectangular_wolstenholme`)
with weights chosen so that the pairwise products are the shape exponents.

Source: P. Uznański, *Rectangular matrix multiplication from polynomial products*,
arXiv:2610.10494v2, the weighted angular estimate behind Theorem 1.1.
-/

namespace APSPResearch

/-- Uznański's rectangular exponent curve for a shape `(a,b,c)`, read with `c` as
the smallest coordinate: the output-linear value `a+b` below the threshold
`c ≤ ab/(a+b)`, and the angular value above it. -/
noncomputable def rectangularCurve (a b c : ℝ) : ℝ :=
  a+b+(max 0 ((a+b)*c-a*b))^2/(4*a*b*c)

/-- Middle branch: for every positive shape and every admissible triple of spectral
angles, the weighted squared cosines are bounded by the angular value. -/
theorem rectangular_angle_middle_bound (a b c A B C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    a*Real.cos A^2 + b*Real.cos B^2 + c*Real.cos C^2 ≤
      a+b+((a+b)*c-a*b)^2/(4*a*b*c) := by
  let t := (Real.pi/2)/(A+B+C)
  have hsum' : 0 < A+B+C := (half_pos Real.pi_pos).trans_le hsum
  have ht : 0 ≤ t := div_nonneg (half_pos Real.pi_pos).le hsum'.le
  have ht' : t ≤ 1 := (div_le_one hsum').2 hsum
  have he : 2*(t*A)+2*(t*B)+2*(t*C) = Real.pi := by
    calc
      _ = 2*(t*(A+B+C)) := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hsum'.ne']; ring
  have hmono (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Real.pi/2) :
      Real.cos D^2 ≤ Real.cos (t*D)^2 := by
    have hle : t*D ≤ D := mul_le_of_le_one_left hD ht'
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht hD)
      (by linarith [Real.pi_pos]) hle
    have hnon := Real.cos_nonneg_of_mem_Icc (show D ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hD'⟩)
    exact pow_le_pow_left₀ hnon hcos _
  -- Weights with `v*w = a`, `w*u = b`, `u*v = c`.
  set u := Real.sqrt (b*c/a) with hu
  have hbca : 0 < b*c/a := by positivity
  have hupos : 0 < u := Real.sqrt_pos.2 hbca
  have hu2 : u^2 = b*c/a := Real.sq_sqrt hbca.le
  have hangle := rectangular_wolstenholme _ _ _ u (c/u) (b/u) he
  have hdouble (D : ℝ) : Real.cos (2*D) = 2*Real.cos D^2-1 := by
    rw [Real.cos_two_mul]
  simp only [hdouble] at hangle
  have hvw : c/u*(b/u) = a := by
    rw [div_mul_div_comm, ← pow_two, hu2]; field_simp
  have hwu : b/u*u = b := div_mul_cancel₀ _ hupos.ne'
  have huv : u*(c/u) = c := mul_div_cancel₀ _ hupos.ne'
  have hv2 : (c/u)^2 = c*a/b := by rw [div_pow, hu2]; field_simp
  have hw2 : (b/u)^2 = a*b/c := by rw [div_pow, hu2]; field_simp
  rw [hvw, hwu, huv, hu2, hv2, hw2] at hangle
  have hshifted : a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2 + c*Real.cos (t*C)^2 ≤
      a+b+((a+b)*c-a*b)^2/(4*a*b*c) := by
    have hid : a+b+((a+b)*c-a*b)^2/(4*a*b*c) =
        (a+b+c)/2 + (b*c/a + c*a/b + a*b/c)/4 := by
      field_simp; ring
    rw [hid]; linarith
  calc
    _ ≤ a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2 + c*Real.cos (t*C)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmono A hA hA') ha.le)
        (mul_le_mul_of_nonneg_left (hmono B hB hB') hb.le))
        (mul_le_mul_of_nonneg_left (hmono C hC hC') hc.le)
    _ ≤ _ := hshifted

/-- Both branches together: every positive shape is bounded by the curve. -/
theorem rectangular_angle_curve_bound (a b c A B C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    a*Real.cos A^2 + b*Real.cos B^2 + c*Real.cos C^2 ≤ rectangularCurve a b c := by
  unfold rectangularCurve
  rcases le_total ((a+b)*c-a*b) 0 with hle | hge
  · rw [max_eq_left hle]
    have hthr : c ≤ a*b/(a+b) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    simpa using rectangular_angle_size_bound a b c A B C ha.le hb.le (by positivity) hthr
      hA hB hC hA' hB' hC' hsum
  · rw [max_eq_right hge]
    exact rectangular_angle_middle_bound a b c A B C ha hb hc hA hB hC hA' hB' hC' hsum

theorem le_rectangularCurve (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b ≤ rectangularCurve a b c := by
  unfold rectangularCurve
  have : 0 ≤ (max 0 ((a+b)*c-a*b))^2/(4*a*b*c) := by positivity
  linarith

/-- The curve bound in the parameters of a pairwise-constrained spectral point,
for any positive shape. -/
theorem selector_parameter_curve_bound (x y z p q r ab ac ba bc ca cb : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : ∀ t > 0, p/(1+ab*t) + q*t/(t+ba) ≤ 1)
    (hAC : ∀ t > 0, p/(1+ac*t) + r*t/(t+ca) ≤ 1)
    (hBC : ∀ t > 0, q/(1+bc*t) + r*t/(t+cb) ≤ 1) :
    x*p + y*q + z*r ≤ rectangularCurve x y z := by
  let angle (s : ℝ) := Real.arccos (Real.sqrt s)
  have hrange (s : ℝ) : angle s ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)⟩
  have hcos (s : ℝ) (hs : s ∈ Set.Icc 0 1) : Real.cos (angle s)^2 = s := by
    have hu : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
    rw [show angle s = Real.arccos (Real.sqrt s) by rfl,
      Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)) hu,
      Real.sq_sqrt hs.1]
  have hP := hcos p hp
  have hQ := hcos q hq
  have hR := hcos r hr
  have hsum : Real.pi/2 ≤ angle p + angle q + angle r :=
    rectangular_angles_of_offsets _ _ _ ab ac ba bc ca cb
      (hrange p).1 (hrange q).1 (hrange r).1 hab hac hba hbc hca hcb
      hbudgetA hbudgetB hbudgetC
      (rectangular_pair_angle_bound _ _ ab ba (hrange p).1 (hrange p).2
        (hrange q).1 (hrange q).2 hab hba (by simpa only [hP, hQ] using hAB))
      (rectangular_pair_angle_bound _ _ ac ca (hrange p).1 (hrange p).2
        (hrange r).1 (hrange r).2 hac hca (by simpa only [hP, hR] using hAC))
      (rectangular_pair_angle_bound _ _ bc cb (hrange q).1 (hrange q).2
        (hrange r).1 (hrange r).2 hbc hcb (by simpa only [hQ, hR] using hBC))
  have h := rectangular_angle_curve_bound x y z (angle p) (angle q) (angle r) hx hy hz
    (hrange p).1 (hrange q).1 (hrange r).1 (hrange p).2 (hrange q).2 (hrange r).2 hsum
  rwa [hP, hQ, hR] at h

/-- Every normalized complex tensor character obeys the full rectangular curve on
the selector shape with sorted exponents `x ≥ y ≥ z > 0`. -/
theorem convolutionCharacter_selector_curve (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (x y z : ℝ) (hz : 0 < z) (hzy : z ≤ y) (hyx : y ≤ x) :
    x*(Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2) +
      y*(Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) +
      z*(Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) ≤
      rectangularCurve x y z := by
  set p := Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2
  set q := Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  set r := Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  have hp : p ∈ Set.Icc 0 1 := χ.dotParameter_mem_Icc hunit
  have hq : q ∈ Set.Icc 0 1 := χ.swapFirst.dotParameter_mem_Icc hunit
  have hr : r ∈ Set.Icc 0 1 := χ.swapLast.swapFirst.dotParameter_mem_Icc hunit
  have hy : 0 < y := hz.trans_le hzy
  have hx : 0 < x := hy.trans_le hyx
  have hbase := le_rectangularCurve x y z hx hy hz
  rcases eq_or_lt_of_le hp.1 with hp₀ | hpPos
  · rw [← hp₀]; nlinarith only [hq.2, hr.2, hbase, hzy, hyx, hy, hz]
  rcases eq_or_lt_of_le hq.1 with hq₀ | hqPos
  · rw [← hq₀]; nlinarith only [hp.2, hr.2, hbase, hzy, hyx, hx, hz]
  rcases eq_or_lt_of_le hr.1 with hr₀ | hrPos
  · rw [← hr₀]; nlinarith only [hp.2, hq.2, hbase, hx, hy]
  obtain ⟨L,ab,ac,_,hab,hac,hA,huAB,huAC,hiAB,hiAC⟩ :=
    convolutionCharacterProfile_affine χ hunit p hpPos rfl
  obtain ⟨M,ba,bc,_,hba,hbc,hB,huBA,huBC,hiBA,hiBC⟩ :=
    convolutionCharacterProfile_affine χ.swapFirst hunit q hqPos rfl
  obtain ⟨N,ca,cb,_,hca,hcb,hC,huCA,huCB,hiCA,hiCB⟩ :=
    convolutionCharacterProfile_affine χ.swapLast.swapFirst hunit r hrPos rfl
  have braid :
      convolutionCharacterPoweredProfile χ.swapFirst.swapLast.swapFirst r =
        convolutionCharacterPoweredProfile χ.swapLast.swapFirst.swapLast r := rfl
  apply selector_parameter_curve_bound x y z p q r ab ac ba bc ca cb hx hy hz hp hq hr
    hab hac hba hbc hca hcb hA hB hC
  · exact convolutionCharacterProfile_ratio_of_bounds χ hunit p q ab ba L M hpPos hqPos
      hab hba huAB huBA hiAB hiBA
  · exact convolutionCharacterProfile_ratio_of_bounds χ.swapLast hunit p r ac ca L N hpPos hrPos
      hac hca huAC huCA hiAC hiCA
  · refine convolutionCharacterProfile_ratio_of_bounds χ.swapFirst.swapLast hunit
      q r bc cb M N hqPos hrPos hbc hcb huBC ?_ hiBC ?_
    · simpa only [braid] using huCB
    · simpa only [braid] using hiCB

/-- Selector values for any sorted natural shape whose curve value is at most `d`. -/
theorem convolutionCharacter_selector_value_curve (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (n a b c d : ℕ) (hn : 0 < n) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hd : rectangularCurve a b c ≤ d) :
    χ.value (finiteSelectorTensor ℂ (n^a) (n^b) (n^c)) ≤ (n : ℝ)^d := by
  have hle := convolutionCharacter_selector_curve χ hunit a b c (by exact_mod_cast hc)
    (by exact_mod_cast hcb) (by exact_mod_cast hba)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [χ.selector_value hunit _ _ _ (pow_pos hn _) (pow_pos hn _) (pow_pos hn _)]
  push_cast
  simp only [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
  exact Real.rpow_le_rpow_of_exponent_le hn₁ (hle.trans hd)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open AsymptoticSpectrumDuality

/-- The restriction order satisfies the hypotheses of abstract spectral duality. -/
def tensorStrassenPreorder (K : Type) [Field K] : StrassenPreorder (FiniteTensorClass K) where
  rel := (· ≤ ·)
  refl := le_refl
  trans := fun _ _ _ => le_trans
  zero_le := FiniteTensorClass.zero_le_all
  nat_compat n m := (FiniteTensorClass.natCast_order_iff n m).symm
  add_mono _ _ _ h := FiniteTensorClass.add_mono h le_rfl
  mul_mono _ _ _ h := FiniteTensorClass.mul_mono h le_rfl
  archimedean a b hb := by
    obtain ⟨r,hr⟩ := FiniteTensorClass.exists_le_natCast a
    refine ⟨r,hr.trans ?_⟩
    simpa only [mul_one] using
      FiniteTensorClass.mul_mono (le_refl (r : FiniteTensorClass K))
        (FiniteTensorClass.one_le_of_ne_zero b hb)

theorem finiteTensorAsymptoticRank_le_of_spectral {K X Y Z : Type} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K)
    (N : ℕ) {x : X} {y : Y} {z : Z} (hne : T x y z ≠ 0)
    (hbound : ∀ f : FiniteTensorClass K →+* ℝ, Monotone f →
      f (FiniteTensor.ofCoefficients T).toClass ≤ N) :
    finiteTensorAsymptoticRank T ≤ N := by
  let p := tensorStrassenPreorder K
  let a := (FiniteTensor.ofCoefficients T).toClass
  have hasymp : AsympRel p a (N : FiniteTensorClass K) := by
    apply spectral_implies_asymp p
    intro q hpq hqmax
    let s := spectralPointOfMaximal q hqmax
    let f : FiniteTensorClass K →+* ℝ := {
      toFun := s.toFun
      map_one' := s.map_one
      map_mul' := s.map_mul
      map_zero' := s.map_zero
      map_add' := s.map_add }
    have hf : Monotone f := fun u v h => s.monotone u v (hpq u v h)
    change f a ≤ f (N : FiniteTensorClass K)
    rw [map_natCast]
    exact hbound f hf
  obtain ⟨b,hb,ht⟩ := (AsympRel_iff_tendsto p a _).1 hasymp
  have hlim : Filter.Tendsto (fun k : ℕ => (N : ℝ) * (b k : ℝ) ^ (1 / (k : ℝ)))
      Filter.atTop (nhds (N : ℝ)) := by
    simpa only [mul_one] using ht.const_mul (N : ℝ)
  apply le_of_tendsto_of_tendsto (finiteTensorRank_root_tendsto hne) hlim
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  have he := hb k hk
  change a^k ≤ ((N : FiniteTensorClass K)^k)*(b k : FiniteTensorClass K) at he
  rw [← Nat.cast_pow, ← Nat.cast_mul] at he
  have hr := finiteTensorRank_min ((FiniteTensorClass.mk_pow_le_natCast_iff T k _).1 he)
  have hr' : (finiteTensorRank (finiteTensorPower T k) : ℝ) ≤ (N : ℝ)^k * (b k : ℝ) :=
    by exact_mod_cast hr
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg _) hr' (by positivity : 0 ≤ 1/(k : ℝ))
  rw [Real.mul_rpow (by positivity : 0 ≤ (N : ℝ)^k) (Nat.cast_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hk'.ne',
    Real.rpow_one] at hroot
  exact hroot

theorem convolutionSelector_asymptoticRanks (n : ℕ) (hn : 0 < n) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℂ (n^110) (n^11) (n^10)) ≤ (n^121 : ℕ) ∧
    finiteTensorAsymptoticRank (finiteSelectorTensor ℂ (n^100) (n^10) (n^9)) ≤ (n^110 : ℕ) := by
  have hnz (a b c : ℕ) :
      finiteSelectorTensor ℂ (n^a) (n^b) (n^c)
        (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
        (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩)
        (⟨0,pow_pos hn _⟩,⟨0,pow_pos hn _⟩) ≠ 0 := by
    simp [finiteSelectorTensor]
  constructor
  · apply finiteTensorAsymptoticRank_le_of_spectral _ _ (hnz 110 11 10)
    intro f hf
    simpa only [FiniteTensorCharacter.ofSemiringHom, Nat.cast_pow] using (convolutionCharacter_selector_values
      (FiniteTensorCharacter.ofSemiringHom f hf)
      (FiniteTensorCharacter.ofSemiringHom_normalized f hf) n hn).1
  · apply finiteTensorAsymptoticRank_le_of_spectral _ _ (hnz 100 10 9)
    intro f hf
    simpa only [FiniteTensorCharacter.ofSemiringHom, Nat.cast_pow] using (convolutionCharacter_selector_values
      (FiniteTensorCharacter.ofSemiringHom f hf)
      (FiniteTensorCharacter.ofSemiringHom_normalized f hf) n hn).2

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A rank-one term over a finite extension expands into at most the square of
the field degree many rational terms after applying a scalar projection. -/
theorem finiteTensorRankLE_descend {E X Y Z : Type} [Field E] [Algebra ℚ E] [Module.Finite ℚ E]
    (T : X → Y → Z → ℚ) (r : ℕ)
    (h : FiniteTensorRankLE (fun x y z => algebraMap ℚ E (T x y z)) r) :
    FiniteTensorRankLE T (r * Module.finrank ℚ E * Module.finrank ℚ E) := by
  classical
  obtain ⟨A,B,C,hr⟩ := (finiteTensorRankLE_iff _ _).1 h
  obtain ⟨proj,hproj⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : E) ≠ 0)
  let d := Module.finrank ℚ E
  let basis := Module.finBasis ℚ E
  let e : Fin (r*d*d) ≃ Fin r × Fin d × Fin d :=
    Fintype.equivOfCardEq (by simp [Nat.mul_assoc])
  have hexpand (a b c : E) :
      proj (a*b*c) =
        ∑ i, ∑ j, basis.repr a i * basis.repr b j * proj (basis i * basis j * c) := by
    nth_rw 1 [← basis.sum_repr a, ← basis.sum_repr b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => basis.repr (A (e t).1 x) (e t).2.1,
      fun t y => basis.repr (B (e t).1 y) (e t).2.2,
      fun t z => proj (basis (e t).2.1 * basis (e t).2.2 * C (e t).1 z), ?_⟩
  intro x y z
  have hproj_rat (q : ℚ) : proj (algebraMap ℚ E q) = q := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hproj, smul_eq_mul, mul_one]
  have hh := congrArg proj (hr x y z)
  rw [hproj_rat, map_sum] at hh
  rw [hh]
  let term (t : Fin r × Fin d × Fin d) :=
    basis.repr (A t.1 x) t.2.1 * basis.repr (B t.1 y) t.2.2 *
      proj (basis t.2.1 * basis t.2.2 * C t.1 z)
  change _ = ∑ t, term (e t)
  rw [Equiv.sum_comp e term, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  simpa [term,Fintype.sum_prod_type] using hexpand (A t x) (B t y) (C t z)

theorem finiteTensorPower_map {K E X Y Z : Type} [CommSemiring K] [CommSemiring E]
    (f : K →+* E) (T : X → Y → Z → K) (n : ℕ) :
    (fun x y z => f (finiteTensorPower T n x y z)) =
      finiteTensorPower (fun x y z => f (T x y z)) n := by
  funext x y z
  exact map_prod f _ _

theorem finiteTensorAsymptoticRank_rat_le_complex {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → ℚ) :
    finiteTensorAsymptoticRank T ≤
      finiteTensorAsymptoticRank (fun x y z => algebraMap ℚ ℂ (T x y z)) := by
  by_contra! h
  obtain ⟨R,hC,hQ⟩ := exists_between h
  have hR : 0 < R := (finiteTensorAsymptoticRank_nonneg _).trans_lt hC
  obtain ⟨n,r,hn,hr,hrR⟩ := (finiteTensorAsymptoticRank_lt_iff _ R hR).1 hC
  have hrC : FiniteTensorRankLE (fun x y z =>
      algebraMap ℚ ℂ (finiteTensorPower T n x y z)) r := by
    rwa [finiteTensorPower_map]
  obtain ⟨E,fE,algE,finE,hrE⟩ := finiteTensorRankLE_exists_numberField _ _ hrC
  let : Field E := fE
  let : Algebra ℚ E := algE
  let : Module.Finite ℚ E := finE
  let d := Module.finrank ℚ E
  let S := fun x y z => algebraMap ℚ E (T x y z)
  have hr' : FiniteTensorRankLE (finiteTensorPower S n) r := by
    rw [finiteTensorPower_map] at hrE
    exact hrE
  have hRpow : 0 < R^n := pow_pos hR _
  have hlim : Filter.Tendsto (fun m : ℕ => ((d : ℝ)*(d : ℝ))*((r : ℝ)/R^n)^m)
      Filter.atTop (nhds 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Nat.cast_nonneg r) hRpow.le) ((div_lt_one hRpow).2 hrR)
    simpa only [mul_zero] using ht.const_mul ((d : ℝ)*(d : ℝ))
  obtain ⟨m,hm,hsmall⟩ :=
    ((Filter.eventually_gt_atTop (0 : ℕ)).and (hlim.eventually (eventually_lt_nhds zero_lt_one))).exists
  let U := (FiniteTensor.ofCoefficients S).toClass
  have hU : U^n ≤ (r : FiniteTensorClass E) :=
    (FiniteTensorClass.mk_pow_le_natCast_iff S n r).2 hr'
  have hUm := (tensorStrassenPreorder E).pow_mono m hU
  change (U^n)^m ≤ (r : FiniteTensorClass E)^m at hUm
  rw [← pow_mul, ← Nat.cast_pow] at hUm
  have hE := (FiniteTensorClass.mk_pow_le_natCast_iff S (n*m) (r^m)).1 hUm
  have hEE : FiniteTensorRankLE (fun x y z =>
      algebraMap ℚ E (finiteTensorPower T (n*m) x y z)) (r^m) := by
    rwa [finiteTensorPower_map]
  have hQrank := finiteTensorRankLE_descend _ _ hEE
  have hsmall' : (↑(r^m*d*d) : ℝ) < R^(n*m) := by
    rw [div_pow, ← pow_mul, ← mul_div_assoc] at hsmall
    have hh := (div_lt_iff₀ (pow_pos hR (n*m))).1 hsmall
    push_cast
    simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using hh
  exact (not_lt_of_ge hQ.le)
    ((finiteTensorAsymptoticRank_lt_iff T R hR).2
      ⟨n*m,r^m*d*d,Nat.mul_pos hn hm,hQrank,hsmall'⟩)

theorem convolutionSelector_asymptoticRanks_rat (n : ℕ) (hn : 0 < n) :
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^110) (n^11) (n^10)) ≤ (n^121 : ℕ) ∧
    finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (n^100) (n^10) (n^9)) ≤ (n^110 : ℕ) := by
  have he (a b c : ℕ) :
      (fun x y z => algebraMap ℚ ℂ (finiteSelectorTensor ℚ a b c x y z)) =
        finiteSelectorTensor ℂ a b c := by
    funext x y z
    simp [finiteSelectorTensor,apply_ite]
  constructor
  · have h := finiteTensorAsymptoticRank_rat_le_complex
      (finiteSelectorTensor ℚ (n^110) (n^11) (n^10))
    rw [he] at h
    exact h.trans (convolutionSelector_asymptoticRanks n hn).1
  · have h := finiteTensorAsymptoticRank_rat_le_complex
      (finiteSelectorTensor ℚ (n^100) (n^10) (n^9))
    rw [he] at h
    exact h.trans (convolutionSelector_asymptoticRanks n hn).2

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A fixed integer formula for multiplication, with a common positive scale. -/
structure ScaledIntegerSelectorFormula (i k j r : ℕ) where
  formula : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r)
  scale : ℤ
  scale_pos : 0 < scale
  coeff : ∀ i₁ j₁ (p : Fin i × Fin k) (q : Fin k × Fin j),
    (∑ t, formula.outputWeight (i₁,j₁) t * formula.leftWeight t p * formula.rightWeight t q) =
      if p.1 = i₁ ∧ q.2 = j₁ ∧ p.2 = q.1 then scale else 0


noncomputable def ScaledIntegerSelectorFormula.ofRational {i k j r : ℕ}
    (f : RectangularBilinearFormula ℚ (Fin i) (Fin k) (Fin j) (Fin r))
    (hf : ∀ i₁ j₁ (p : Fin i × Fin k) (q : Fin k × Fin j),
      (∑ t, f.outputWeight (i₁,j₁) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i₁ ∧ q.2 = j₁ ∧ p.2 = q.1 then 1 else 0) :
    ScaledIntegerSelectorFormula i k j r := by
  let DL := alignedCommonDenominator (Function.uncurry f.leftWeight)
  let DR := alignedCommonDenominator (Function.uncurry f.rightWeight)
  let DO := alignedCommonDenominator (Function.uncurry f.outputWeight)
  refine ⟨f.clearDenominators DL DR DO, (DL : ℤ)*DR*DO, ?_, ?_⟩
  · exact mul_pos (mul_pos
      (by exact_mod_cast alignedCommonDenominator_pos (Function.uncurry f.leftWeight))
      (by exact_mod_cast alignedCommonDenominator_pos (Function.uncurry f.rightWeight)))
      (by exact_mod_cast alignedCommonDenominator_pos (Function.uncurry f.outputWeight))
  · exact f.clearDenominators_coeff DL DR DO
      (fun t p => alignedCommonDenominator_dvd (Function.uncurry f.leftWeight) (t,p))
      (fun t q => alignedCommonDenominator_dvd (Function.uncurry f.rightWeight) (t,q))
      (fun p t => alignedCommonDenominator_dvd (Function.uncurry f.outputWeight) (p,t)) hf

theorem finiteSelectorTensor_rank_swap_input_dimensions {K : Type} [CommSemiring K]
    (a b c r : ℕ) (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    FiniteTensorRankLE (finiteSelectorTensor K a c b) r := by
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t x => A t x.swap, C, B, ?_⟩
  intro x y z
  simpa [finiteSelectorTensor, and_comm, and_left_comm, eq_comm, mul_comm, mul_left_comm, mul_assoc]
    using h x.swap z y

theorem finiteSelectorTensor_rank_pad {K : Type} [CommSemiring K]
    (a b c r s : ℕ) (hrs : r ≤ s) (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    FiniteTensorRankLE (finiteSelectorTensor K a b c) s :=
  (FiniteTensor.le_diagonal_iff _ _).1
    (((FiniteTensor.le_diagonal_iff (FiniteTensor.ofCoefficients (finiteSelectorTensor K a b c)) r).2 h).trans
      (FiniteTensor.diagonal_mono hrs))

/-- Extract a fixed rational selector at a positive power and provision
enough rank slots to cover all three sides of the scalar work bound. -/
theorem finiteSelectorTensor_padded_rank {a b c : ℕ} (R : ℝ)
    (hR : 0 < R)
    (hrank : finiteTensorAsymptoticRank (finiteSelectorTensor ℚ a b c) < R)
    (hab : (a : ℝ)*b < R) (hac : (a : ℝ)*c < R) (hbc : (b : ℝ)*c < R) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) < R^n ∧ a^n*b^n ≤ r ∧ a^n*c^n ≤ r ∧ b^n*c^n ≤ r ∧
      FiniteTensorRankLE (finiteSelectorTensor ℚ (a^n) (b^n) (c^n)) r := by
  obtain ⟨n,s,hn,hs,hsR⟩ := (finiteTensorAsymptoticRank_lt_iff _ R hR).1 hrank
  let r := max s (max (a^n*b^n) (max (a^n*c^n) (b^n*c^n)))
  have hp (u v : ℕ) (h : (u : ℝ)*v < R) : (↑(u^n*v^n) : ℝ) < R^n := by
    push_cast
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h (by positivity) hn.ne'
  refine ⟨n,r,hn,?_,?_,?_,?_,finiteSelectorTensor_rank_pad _ _ _ _ _ (le_max_left _ _)
    (finiteSelectorTensor_power_rank a b c n s hs)⟩
  · simp only [r,Nat.cast_max,max_lt_iff]
    exact ⟨hsR,hp a b hab,hp a c hac,hp b c hbc⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem fixedIntegerSelectors_of_rank {a b c w : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hab : a+b ≤ w) (hac : a+c ≤ w) (hbc : b+c ≤ w)
    (h : finiteTensorAsymptoticRank (finiteSelectorTensor ℚ (2^a) (2^b) (2^c)) ≤ (2 : ℝ)^w) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) < (2 : ℝ)^((w+ε)*n) ∧
      (2^a)^n*(2^b)^n ≤ r ∧ (2^a)^n*(2^c)^n ≤ r ∧ (2^b)^n*(2^c)^n ≤ r ∧
      Nonempty (ScaledIntegerSelectorFormula ((2^b)^n) ((2^c)^n) ((2^a)^n) r) ∧
      Nonempty (ScaledIntegerSelectorFormula ((2^c)^n) ((2^b)^n) ((2^a)^n) r) := by
  let R := (2 : ℝ)^((w : ℝ)+ε)
  have hR : 0 < R := by dsimp [R]; positivity
  have hw : (2 : ℝ)^w < R := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hp (x y : ℕ) (hxy : x+y ≤ w) : (↑(2^x : ℕ) : ℝ)*(2^y : ℕ) < R := by
    push_cast
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hxy).trans_lt hw
  obtain ⟨n,r,hn,hr,hab',hac',hbc',hF⟩ := finiteSelectorTensor_padded_rank R hR
    (h.trans_lt hw) (hp a b hab) (hp a c hac) (hp b c hbc)
  have hr' : (r : ℝ) < (2 : ℝ)^((w+ε)*n) := by
    change (r : ℝ) < ((2 : ℝ)^((w : ℝ)+ε))^n at hr
    rwa [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
  obtain ⟨F,hFc⟩ := finiteSelectorTensor_formula _ _ _ _ hF
  obtain ⟨G,hGc⟩ := finiteSelectorTensor_formula _ _ _ _
    (finiteSelectorTensor_rank_swap_input_dimensions _ _ _ _ hF)
  exact ⟨n,r,hn,hr',hab',hac',hbc',⟨ScaledIntegerSelectorFormula.ofRational F hFc⟩,
    ⟨ScaledIntegerSelectorFormula.ofRational G hGc⟩⟩

set_option maxHeartbeats 1000000 in
theorem lowIntegerSelector_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) ≤ (↑((2^10)^n : ℕ) : ℝ)^(121/10+ε) ∧
      (2^11)^n*(2^10)^n ≤ r ∧ (2^10)^n*(2^110)^n ≤ r ∧ (2^11)^n*(2^110)^n ≤ r ∧
      Nonempty (ScaledIntegerSelectorFormula ((2^11)^n) ((2^10)^n) ((2^110)^n) r) := by
  have h := (convolutionSelector_asymptoticRanks_rat 2 (by decide)).1
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  obtain ⟨n,r,hn,hr,hab,hac,hbc,hF,_⟩ :=
    fixedIntegerSelectors_of_rank (a := 110) (b := 11) (c := 10) (w := 121) (10*ε) (by positivity) (by decide) (by decide)
      (by decide) h
  refine ⟨n,r,hn,?_,hbc,by simpa only [mul_comm] using hac,
    by simpa only [mul_comm] using hab,hF⟩
  apply hr.le.trans_eq
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring


/-- Evaluate a selector on a zero-padded tile and return just its original
rows and columns. The digit reindexing is the explicit base-radix equivalence. -/
def ScaledIntegerSelectorFormula.paddedTile {i k j r rows inner cols : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (n : ℕ)
    (hrows : rows ≤ i^n) (hcols : cols ≤ j^n)
    (A : Matrix (Fin rows) (Fin inner) ℤ) (B : Matrix (Fin inner) (Fin cols) ℤ) :
    Matrix (Fin rows) (Fin cols) ℤ :=
  let left : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ := fun u z =>
    if hu : (finFunctionFinEquiv u).val < rows then
      if hz : (finFunctionFinEquiv z).val < inner then
        A ⟨_,hu⟩ ⟨_,hz⟩
      else 0
    else 0
  let right : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ := fun z v =>
    if hv : (finFunctionFinEquiv v).val < cols then
      if hz : (finFunctionFinEquiv z).val < inner then
        B ⟨_,hz⟩ ⟨_,hv⟩
      else 0
    else 0
  let output := F.formula.evalPowerArray n left right
  let scalePower := F.scale^n
  fun u v =>
    output (finFunctionFinEquiv.symm (Fin.castLE hrows u))
      (finFunctionFinEquiv.symm (Fin.castLE hcols v)) / scalePower


/-- Assemble independently evaluated row/column tiles into the requested matrix. -/
def ScaledIntegerSelectorFormula.tiledProduct {i k j r rows inner cols : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (n height width : ℕ)
    (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n)
    (A : Matrix (Fin rows) (Fin inner) ℤ) (B : Matrix (Fin inner) (Fin cols) ℤ) :
    Matrix (Fin rows) (Fin cols) ℤ :=
  let tiles := alignedRectangularTiles height width (F.paddedTile n hrows hcols) A B
  fun u v => ((tiles.get (alignedTileIndex height hh u)).get (alignedTileIndex width hw v))
    ⟨u.val % height,Nat.mod_lt _ hh⟩ ⟨v.val % width,Nat.mod_lt _ hw⟩


/-- The charged scalar work for the tiled products, using the same tile counts as
the executable evaluator. This charge includes exact division for every
materialized output. -/
def tiledSelectorScalarWork (i k j r n rows cols height width : ℕ) : ℕ :=
  (rows ⌈/⌉ height) * (cols ⌈/⌉ width) * alignedIntegerPowerScalarWork i k j r n






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Arithmetic operations in a tensor transform, with explicitly assigned
scratch addresses. An input label denotes one read from the source matrix. -/
inductive SelectorTraceOp (I : Type) where
  | read (dst : ℕ) (src : I)
  | copy (dst src : ℕ)
  | clear (dst : ℕ)
  | madd (dst src : ℕ) (weight : ℤ)
  | mul (dst left right : ℕ)

namespace SelectorTraceOp

variable {I : Type}

def dst : SelectorTraceOp I → ℕ
  | .read d _ | .copy d _ | .clear d | .madd d _ _ | .mul d _ _ => d

def step (input : I → ℤ) (mem : ℕ → ℤ) : SelectorTraceOp I → (ℕ → ℤ)
  | .read d s => Function.update mem d (input s)
  | .copy d s => Function.update mem d (mem s)
  | .clear d => Function.update mem d 0
  | .madd d s c => Function.update mem d (mem d + c * mem s)
  | .mul d s t => Function.update mem d (mem s * mem t)

def run (input : I → ℤ) (ops : List (SelectorTraceOp I)) (mem : ℕ → ℤ) : ℕ → ℤ :=
  ops.foldl (step input) mem

theorem step_other (op : SelectorTraceOp I) (input : I → ℤ) (mem : ℕ → ℤ) {x : ℕ}
    (hx : x ≠ op.dst) : step input mem op x = mem x := by
  cases op <;> simp_all [step, dst, Function.update_of_ne]

@[simp] theorem run_nil (input : I → ℤ) (mem : ℕ → ℤ) :
    run input [] mem = mem := rfl

@[simp] theorem run_cons (input : I → ℤ) (op : SelectorTraceOp I) (ops : List (SelectorTraceOp I))
    (mem : ℕ → ℤ) : run input (op :: ops) mem = run input ops (step input mem op) := rfl

@[simp] theorem run_append (input : I → ℤ) (left right : List (SelectorTraceOp I)) (mem : ℕ → ℤ) :
    run input (left ++ right) mem = run input right (run input left mem) :=
  List.foldl_append

theorem run_other (input : I → ℤ) (ops : List (SelectorTraceOp I)) (mem : ℕ → ℤ) (x : ℕ)
    (hx : ∀ op ∈ ops, x ≠ op.dst) : run input ops mem x = mem x := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons, ih _ (fun q hq => hx q (by simp [hq]))]
    exact step_other op input mem (hx op (by simp))

theorem run_blocks_preserve (input : I → ℤ) {n : ℕ} (blocks : Fin n → List (SelectorTraceOp I))
    (mem : ℕ → ℤ) (x : ℕ)
    (h : ∀ j m, run input (blocks j) m x = m x) :
    run input (List.ofFn blocks).flatten mem x = mem x := by
  induction n generalizing mem with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append, ih _ _ (fun j => h j.succ)]
    exact h 0 mem

theorem run_blocks_at (input : I → ℤ) {n : ℕ} (blocks : Fin n → List (SelectorTraceOp I))
    (selected : Fin n) (mem : ℕ → ℤ) (x : ℕ) (value : ℤ)
    (Good : (ℕ → ℤ) → Prop) (hinit : Good mem)
    (hkeep : ∀ j m, Good m → Good (run input (blocks j) m))
    (hvalue : ∀ m, Good m → run input (blocks selected) m x = value)
    (hother : ∀ j, j ≠ selected → ∀ m, run input (blocks j) m x = m x) :
    run input (List.ofFn blocks).flatten mem x = value := by
  induction n generalizing mem with
  | zero => exact selected.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append]
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ selected
    · rw [run_blocks_preserve _ _ _ _ (fun j => hother j.succ (Fin.succ_ne_zero _))]
      exact hvalue _ hinit
    · exact ih (fun j => blocks j.succ) k _ (hkeep 0 _ hinit) (fun j => hkeep j.succ) hvalue
        (fun j h => hother j.succ (fun e => h (Fin.succ_injective _ e)))

/-- Replace reads of a named external input by copies from scratch addresses. -/
def readsAsCopies : SelectorTraceOp ℕ → SelectorTraceOp I
  | .read d s => .copy d s
  | .copy d s => .copy d s
  | .clear d => .clear d
  | .madd d s w => .madd d s w
  | .mul d s t => .mul d s t


end SelectorTraceOp

/-- One destination and its input addresses specify the instructions of a
single dot product. -/
def selectorTraceDot {I : Type} (dest : ℕ) {n : ℕ} (source : Fin n → ℕ)
    (weight : Fin n → ℤ) : List (SelectorTraceOp I) :=
  .clear dest :: List.ofFn fun j => .madd dest (source j) (weight j)

theorem selectorTraceDot_dst {I : Type} (dest : ℕ) {n : ℕ} (source : Fin n → ℕ)
    (weight : Fin n → ℤ) (op : SelectorTraceOp I)
    (hop : op ∈ selectorTraceDot dest source weight) : op.dst = dest := by
  simp only [selectorTraceDot, List.mem_cons, List.mem_ofFn] at hop
  rcases hop with rfl | ⟨j, rfl⟩ <;> rfl

private theorem selectorTraceAccum_run {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hsrc : ∀ j, source j ≠ dest) :
    SelectorTraceOp.run input (List.ofFn fun j => .madd dest (source j) (weight j)) m dest =
      m dest + ∑ j, weight j * m (source j) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, SelectorTraceOp.run_cons, ih _ _ _ (fun j => hsrc j.succ)]
    simp [SelectorTraceOp.step, Fin.sum_univ_succ, Function.update_of_ne, hsrc, add_assoc]

theorem selectorTraceDot_run {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hsrc : ∀ j, source j ≠ dest) :
    SelectorTraceOp.run input (selectorTraceDot dest source weight) m dest =
      ∑ j, weight j * m (source j) := by
  rw [selectorTraceDot, SelectorTraceOp.run_cons, selectorTraceAccum_run _ _ _ _ _ hsrc]
  simp [SelectorTraceOp.step, Function.update_of_ne, hsrc]

theorem selectorTraceDot_run_other {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest x : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hx : x ≠ dest) :
    SelectorTraceOp.run input (selectorTraceDot dest source weight) m x = m x :=
  SelectorTraceOp.run_other _ _ _ _ fun _ hop => (selectorTraceDot_dst _ _ _ _ hop) ▸ hx

/-- Scratch is sliced into disjoint child transforms, followed by one
contiguous output range for the current transform. -/
def selectorTraceSpace (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b * selectorTraceSpace a b n + a^(n+1)

def selectorTraceOffset (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * selectorTraceSpace a b n

def selectorTraceAddress (a b n base : ℕ) (index : Fin (a^n)) : ℕ :=
  base + selectorTraceOffset a b n + index.val

theorem selectorTraceAddress_mem (a b n base : ℕ) (i : Fin (a^n)) :
    base ≤ selectorTraceAddress a b n base i ∧
      selectorTraceAddress a b n base i < base+selectorTraceSpace a b n := by
  have h := i.isLt
  cases n <;> simp only [selectorTraceAddress, selectorTraceSpace, selectorTraceOffset, pow_zero] at *
  all_goals omega

def selectorTraceChildBase (a b n base : ℕ) (digit : Fin b) : ℕ :=
  base+digit.val*selectorTraceSpace a b n

theorem selectorTraceChildBase_end (a b n base : ℕ) (digit : Fin b) :
    selectorTraceChildBase a b n base digit + selectorTraceSpace a b n ≤
      base+b*selectorTraceSpace a b n := by
  unfold selectorTraceChildBase
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt digit.isLt)) _

theorem selectorTraceChildBase_disjoint (a b n base : ℕ) (d e : Fin b) (hde : d ≠ e)
    (x : ℕ) (hx₁ : selectorTraceChildBase a b n base d ≤ x)
    (hx₂ : x < selectorTraceChildBase a b n base d + selectorTraceSpace a b n) :
    x < selectorTraceChildBase a b n base e ∨
      selectorTraceChildBase a b n base e + selectorTraceSpace a b n ≤ x := by
  have hne : d.val ≠ e.val := fun h => hde (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    apply hx₂.trans_le
    unfold selectorTraceChildBase
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  · right
    apply le_trans _ hx₁
    unfold selectorTraceChildBase
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def selectorTraceNodeDot {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ) (n base : ℕ)
    (index : Fin (a^(n+1))) : List (SelectorTraceOp I) :=
  let out := finFunctionFinEquiv.symm index
  selectorTraceDot (selectorTraceAddress a b (n+1) base index)
    (fun digit => selectorTraceAddress a b n (selectorTraceChildBase a b n base digit)
      (finFunctionFinEquiv (Fin.tail out)))
    (weight (out 0))

/-- Unroll the staged evaluation into reads, accumulator resets, and
multiply-adds. Each child stage is evaluated once and its outputs are reused. -/
def selectorTraceCode {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    (n base : ℕ) → ((Fin n → Fin b) → I) → List (SelectorTraceOp I)
  | 0, base, index => [.read base (index Fin.elim0)]
  | n+1, base, index =>
    (List.ofFn fun digit => selectorTraceCode weight n (selectorTraceChildBase a b n base digit)
      (fun tail => index (Fin.cons digit tail))).flatten ++
      (List.ofFn (selectorTraceNodeDot weight n base)).flatten

theorem selectorTraceCode_dst_mem {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (op : SelectorTraceOp I)
    (hop : op ∈ selectorTraceCode weight n base index) :
    base ≤ op.dst ∧ op.dst < base + selectorTraceSpace a b n := by
  induction n generalizing base with
  | zero =>
    have he : op = .read base (index Fin.elim0) := by simpa [selectorTraceCode] using hop
    subst op
    simp [SelectorTraceOp.dst, selectorTraceSpace]
  | succ n ih =>
    simp only [selectorTraceCode, List.mem_append, List.mem_flatten, List.mem_ofFn,
      exists_exists_eq_and] at hop
    rcases hop with ⟨digit, hdigit⟩ | ⟨out, hout⟩
    · have hh := ih _ _ hdigit
      refine ⟨(Nat.le_add_right _ _).trans hh.1, hh.2.trans_le ?_⟩
      exact (selectorTraceChildBase_end _ _ _ _ _).trans (by simp [selectorTraceSpace])
    · have hd := selectorTraceDot_dst _ _ _ _ hout
      rw [hd]
      exact selectorTraceAddress_mem a b _ base out


theorem selectorTraceCode_run_outside {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (input : I → ℤ) (mem : ℕ → ℤ) (x : ℕ)
    (hx : x < base ∨ base+selectorTraceSpace a b n ≤ x) :
    SelectorTraceOp.run input (selectorTraceCode weight n base index) mem x = mem x := by
  apply SelectorTraceOp.run_other
  intro op hop he
  obtain ⟨hl,hr⟩ := selectorTraceCode_dst_mem weight n base index op hop
  omega

/-- Running the explicit trace returns the staged transform at its output
addresses, regardless of the initial contents of scratch memory. -/
theorem selectorTraceCode_run {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (input : I → ℤ) (mem : ℕ → ℤ)
    (out : Fin n → Fin a) :
    SelectorTraceOp.run input (selectorTraceCode weight n base index) mem
      (selectorTraceAddress a b n base (finFunctionFinEquiv out)) =
      alignedTensorLinearPower weight n (input ∘ index) out := by
  induction n generalizing base mem with
  | zero =>
    simp [selectorTraceCode, selectorTraceAddress, selectorTraceOffset,
      alignedTensorLinearPower, SelectorTraceOp.step]
  | succ n ih =>
    let blocks (d : Fin b) := selectorTraceCode weight n (selectorTraceChildBase a b n base d)
      (fun tail => index (Fin.cons d tail))
    let addr (i : Fin (a^(n+1))) := selectorTraceAddress a b (n+1) base i
    let source (d : Fin b) := selectorTraceAddress a b n (selectorTraceChildBase a b n base d)
      (finFunctionFinEquiv (Fin.tail out))
    let answer (d : Fin b) := alignedTensorLinearPower weight n
      (fun tail => input (index (Fin.cons d tail))) (Fin.tail out)
    let Good (m : ℕ → ℤ) := ∀ d, m (source d) = answer d
    let state := SelectorTraceOp.run input (List.ofFn blocks).flatten mem
    have hbefore : Good state := by
      intro digit
      apply SelectorTraceOp.run_blocks_at input blocks digit _ _ _ (fun _ => True) trivial
      · intro _ _ _
        trivial
      · intro m _
        exact ih _ _ m (Fin.tail out)
      · intro d hd m
        apply selectorTraceCode_run_outside
        have h := selectorTraceAddress_mem a b n (selectorTraceChildBase a b n base digit)
          (finFunctionFinEquiv (Fin.tail out))
        exact selectorTraceChildBase_disjoint _ _ _ _ _ _ (Ne.symm hd) _ h.1 h.2
    have hordered (d : Fin b) (i : Fin (a^(n+1))) : source d < addr i := by
      apply (selectorTraceAddress_mem a b n (selectorTraceChildBase a b n base d)
        (finFunctionFinEquiv (Fin.tail out))).2.trans_le
      exact (selectorTraceChildBase_end _ _ _ _ _).trans (Nat.le_add_right _ _)
    rw [selectorTraceCode, SelectorTraceOp.run_append]
    change SelectorTraceOp.run input (List.ofFn (selectorTraceNodeDot weight n base)).flatten
      state (addr (finFunctionFinEquiv out)) = _
    apply SelectorTraceOp.run_blocks_at input _ (finFunctionFinEquiv out) _ _ _ Good
    · exact hbefore
    · intro i m hm d
      exact (selectorTraceDot_run_other input m (addr i) (source d) _ _
        (ne_of_lt (hordered d i))).trans (hm d)
    · intro m hm
      have hd := selectorTraceDot_run input m (addr (finFunctionFinEquiv out)) source
        (weight (out 0)) (fun d => ne_of_lt (hordered d _))
      change ∀ d, m (source d) = answer d at hm
      simp only [hm] at hd
      simpa only [selectorTraceNodeDot, Equiv.symm_apply_apply, alignedTensorLinearPower,
        Function.comp_apply] using hd
    · intro i hi m
      apply selectorTraceDot_run_other
      intro he
      apply hi
      symm
      apply Fin.ext
      dsimp [addr, selectorTraceAddress] at he
      omega



private def selectorTracePairProducts {I : Type} {n : ℕ} (dest : ℕ)
    (left right : Fin n → ℕ) : List (SelectorTraceOp I) :=
  (List.ofFn fun i => [SelectorTraceOp.mul (dest+i.val) (left i) (right i)]).flatten


/-- Layout of the two input transforms, scalar products, and output transform. -/
structure SelectorTraceLayout where
  left : ℕ
  right : ℕ
  products : ℕ
  output : ℕ

def selectorTraceLayout (l r rank n base : ℕ) : SelectorTraceLayout :=
  let right := base+selectorTraceSpace rank l n
  let products := right+selectorTraceSpace rank r n
  ⟨base, right, products, products+rank^n⟩

/-- A bilinear tensor trace reads the original operands, materializes both
transforms and their scalar products, and transforms the saved products into
the outputs. -/
def selectorBilinearTraceCode {l r o rank : ℕ}
    (left : Fin rank → Fin l → ℤ) (right : Fin rank → Fin r → ℤ)
    (output : Fin o → Fin rank → ℤ) (n base : ℕ) :
    List (SelectorTraceOp ((Fin n → Fin l) ⊕ (Fin n → Fin r))) :=
  let layout := selectorTraceLayout l r rank n base
  selectorTraceCode left n layout.left Sum.inl ++
  selectorTraceCode right n layout.right Sum.inr ++
  selectorTracePairProducts layout.products (selectorTraceAddress rank l n layout.left)
    (selectorTraceAddress rank r n layout.right) ++
  (selectorTraceCode output n layout.output
    (fun w => layout.products+(finFunctionFinEquiv w).val)).map SelectorTraceOp.readsAsCopies



/-- The concrete selector trace using the same product index encodings as
the array evaluator. -/
def RectangularBilinearFormula.selectorTrace {i k j r : ℕ}
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r)) (n base : ℕ) :
    List (SelectorTraceOp ((Fin n → Fin (i*k)) ⊕ (Fin n → Fin (k*j)))) :=
  selectorBilinearTraceCode
    (fun t p => f.leftWeight t (finProdFinEquiv.symm p))
    (fun t q => f.rightWeight t (finProdFinEquiv.symm q))
    (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) n base

def selectorTraceReadMatrices {i k j n : ℕ}
    (A : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ)
    (B : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ) :
    ((Fin n → Fin (i*k)) ⊕ (Fin n → Fin (k*j))) → ℤ :=
  Sum.elim
    (fun p => A (fun s => (finProdFinEquiv.symm (p s)).1) (fun s => (finProdFinEquiv.symm (p s)).2))
    (fun q => B (fun s => (finProdFinEquiv.symm (q s)).1) (fun s => (finProdFinEquiv.symm (q s)).2))

def selectorTraceMatrixOutput {i k j r : ℕ} (n base : ℕ) (row : Fin n → Fin i) (col : Fin n → Fin j) :
    ℕ :=
  selectorTraceAddress (i*j) r n (selectorTraceLayout (i*k) (k*j) r n base).output
    (finFunctionFinEquiv (fun s => finProdFinEquiv (row s,col s)))




/-- Read-only addresses and the one multiply-add temporary used during
translation to the word RAM. -/
structure SelectorTraceRAMLayout (I : Type) where
  input : I → ℕ
  coefficient : ℤ → ℕ
  zero : ℕ
  scratch : ℕ

namespace SelectorTraceRAMLayout

variable {I : Type}

def block (layout : SelectorTraceRAMLayout I) : SelectorTraceOp I → List EndStatement.Instr
  | .read d s => [.add d (layout.input s) layout.zero]
  | .copy d s => [.add d s layout.zero]
  | .clear d => [.sub d d d]
  | .madd d s c => [.mul layout.scratch (layout.coefficient c) s, .add d d layout.scratch]
  | .mul d s t => [.mul d s t]

def program (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I)) :
    List EndStatement.Instr :=
  (ops.map layout.block).flatten

def blockStep {w : ℕ} (layout : SelectorTraceRAMLayout I) (m : ℤ → BitVec w) :
    SelectorTraceOp I → ℤ → BitVec w
  | .read d s => Function.update m (d : ℤ) (m (layout.input s) + m layout.zero)
  | .copy d s => Function.update m (d : ℤ) (m s + m layout.zero)
  | .clear d => Function.update m (d : ℤ) 0
  | .madd d s c =>
    let m' := Function.update m (layout.scratch : ℤ) (m (layout.coefficient c) * m s)
    Function.update m' (d : ℤ) (m' d + m' layout.scratch)
  | .mul d s t => Function.update m (d : ℤ) (m s * m t)

def blockRun {w : ℕ} (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I))
    (m : ℤ → BitVec w) : ℤ → BitVec w :=
  ops.foldl layout.blockStep m

private def isArithmetic : EndStatement.Instr → Prop
  | .add .. | .sub .. | .mul .. => True
  | _ => False

private def arithmeticStep {w : ℕ} (m : ℤ → BitVec w) : EndStatement.Instr → ℤ → BitVec w
  | .add d s t => Function.update m d (m s + m t)
  | .sub d s t => Function.update m d (m s - m t)
  | .mul d s t => Function.update m d (m s * m t)
  | _ => m







end SelectorTraceRAMLayout

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

namespace SelectorTraceOp

/-- Addresses read from the writable part of memory. Input and coefficient
addresses are supplied separately by the RAM layout. -/
def sources {I : Type} : SelectorTraceOp I → List ℕ
  | .read .. | .clear .. => []
  | .copy _ s | .madd _ s _ => [s]
  | .mul _ s t => [s,t]

end SelectorTraceOp

namespace SelectorTraceRAMLayout

variable {I : Type}

def ReadOnly (layout : SelectorTraceRAMLayout I) (x : ℕ) : Prop :=
  x = layout.zero ∨ x ∈ Set.range layout.input ∨ x ∈ Set.range layout.coefficient

/-- The temporary cannot alias a live value, and no trace instruction can
overwrite a supplied input or a supplied constant. -/
structure Safe (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I)) : Prop where
  readOnly_scratch : ∀ a, layout.ReadOnly a → a ≠ layout.scratch
  dst_readOnly : ∀ op ∈ ops, ¬layout.ReadOnly op.dst
  dst_scratch : ∀ op ∈ ops, op.dst ≠ layout.scratch
  src_scratch : ∀ op ∈ ops, ∀ s ∈ op.sources, s ≠ layout.scratch


/-- Only those inputs and coefficients that occur in this particular trace
must already be available in the read-only region. -/
structure Supplied {w : ℕ} (layout : SelectorTraceRAMLayout I)
    (ops : List (SelectorTraceOp I)) (input : I → ℤ) (m : ℤ → BitVec w) : Prop where
  zero : m layout.zero = 0
  read : ∀ d s, .read d s ∈ ops → m (layout.input s) = BitVec.ofInt w (input s)
  coefficient : ∀ d s c, .madd d s c ∈ ops → m (layout.coefficient c) = BitVec.ofInt w c







end SelectorTraceRAMLayout




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Operations in the serialized selector trace. One record supplies a
destination, two sources, and one flag for each operation. -/
inductive SelectorRecordOp
  | add | sub | mul
  deriving DecidableEq

structure SelectorRecord where
  op : SelectorRecordOp
  dst : ℤ
  left : ℤ
  right : ℤ

namespace SelectorRecord

def flag (r : SelectorRecord) (op : SelectorRecordOp) : ℤ :=
  if r.op = op then 1 else 0

def encode (r : SelectorRecord) : List ℤ :=
  [r.dst, r.left, r.right, r.flag .add, r.flag .sub, r.flag .mul]

def ofInstr : EndStatement.Instr → Option SelectorRecord
  | .add d l r => some ⟨.add,d,l,r⟩
  | .sub d l r => some ⟨.sub,d,l,r⟩
  | .mul d l r => some ⟨.mul,d,l,r⟩
  | _ => none

def apply {w : ℕ} (mem : ℤ → BitVec w) (r : SelectorRecord) : ℤ → BitVec w :=
  Function.update mem r.dst
    (match r.op with
     | .add => mem r.left + mem r.right
     | .sub => mem r.left - mem r.right
     | .mul => mem r.left * mem r.right)

def Fits (r : SelectorRecord) (w : ℕ) : Prop :=
  12 ≤ r.dst ∧ r.dst < (2 : ℤ)^(w-1) ∧
  12 ≤ r.left ∧ r.left < (2 : ℤ)^(w-1) ∧
  12 ≤ r.right ∧ r.right < (2 : ℤ)^(w-1)

/-- The record occupies six initialized consecutive words. -/
def Loaded {w : ℕ} (r : SelectorRecord) (m : ℤ → BitVec w) (p : ℤ) : Prop :=
  m p = BitVec.ofInt w r.dst ∧
  m (p+1) = BitVec.ofInt w r.left ∧
  m (p+2) = BitVec.ofInt w r.right ∧
  m (p+3) = BitVec.ofInt w (r.flag .add) ∧
  m (p+4) = BitVec.ofInt w (r.flag .sub) ∧
  m (p+5) = BitVec.ofInt w (r.flag .mul)

end SelectorRecord

private def selectorStraightStep {w : ℕ} (m : ℤ → BitVec w) :
    EndStatement.Instr → ℤ → BitVec w
  | .add d l r => Function.update m d (m l+m r)
  | .sub d l r => Function.update m d (m l-m r)
  | .mul d l r => Function.update m d (m l*m r)
  | .load d s => Function.update m d (m (m s).toInt)
  | .store d s => Function.update m (m d).toInt (m s)
  | _ => m

private def selectorStraight : EndStatement.Instr → Prop
  | .add .. | .sub .. | .mul .. | .load .. | .store .. => True
  | _ => False

private theorem selectorProgram_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD, List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

private theorem selectorStraight_continue {w : ℕ} (before code after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) (h : ∀ op ∈ code, selectorStraight op) :
    EndStatement.exec (before ++ code ++ after) (t+code.length) before.length m =
      EndStatement.exec (before ++ code ++ after) t (before.length+code.length)
        (code.foldl selectorStraightStep m) := by
  induction code generalizing before m with
  | nil => simp
  | cons op code ih =>
    let P := before ++ (op :: code) ++ after
    have hop : P.getD before.length .reject = op := by
      simp [P, List.getD, List.append_assoc]
    change EndStatement.exec P (t+(op::code).length) before.length m =
      EndStatement.exec P t (before.length+(op::code).length) ((op::code).foldl selectorStraightStep m)
    have hfirst : EndStatement.exec P (t+(op::code).length) before.length m =
        EndStatement.exec P (t+code.length) (before.length+1) (selectorStraightStep m op) := by
      have ho := h op List.mem_cons_self
      cases op <;> simp only [selectorStraight] at ho
      all_goals
        simp only [List.length_cons, ← Nat.add_assoc, EndStatement.exec, hop, selectorStraightStep]
        congr 1
        funext x
        rw [Function.update_apply]
    rw [hfirst]
    have hnext := ih (before ++ [op]) (selectorStraightStep m op) (fun q hq => h q (by simp [hq]))
    simpa [P, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hnext

private def selectorReadField (r : ℤ) : List EndStatement.Instr := [.load r 0, .add 0 0 1]

private def selectorRecordFields : List EndStatement.Instr :=
  selectorReadField 4 ++ selectorReadField 5 ++ selectorReadField 6 ++
    selectorReadField 7 ++ selectorReadField 8 ++ selectorReadField 9

private def selectorRecordALU : List EndStatement.Instr :=
  [.load 5 5, .load 6 6,
   .add 10 5 6, .mul 10 10 7,
   .sub 11 5 6, .mul 11 11 8, .add 10 10 11,
   .mul 11 5 6, .mul 11 11 9, .add 10 10 11, .store 4 10]

/-- Fixed branchless body for one record. Registers 0 and 1 hold the
record cursor and the unit constant. Registers 4 through 11 are temporary. -/
def selectorInterpreterBody : List EndStatement.Instr :=
  selectorRecordFields ++ selectorRecordALU

theorem selectorInterpreterBody_length : selectorInterpreterBody.length = 23 := by decide

private theorem selectorReadField_fold {w : ℕ} (m : ℤ → BitVec w) (p d : ℤ)
    (hd₀ : d ≠ 0) (hd₁ : d ≠ 1) (hw : 0 < w)
    (hp : 0 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) :
    (selectorReadField d).foldl selectorStraightStep m =
      Function.update (Function.update m d (m p)) 0 (BitVec.ofInt w (p+1)) := by
  have hdecode : (m 0).toInt = p := by
    have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
    rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  simp only [selectorReadField, List.foldl_cons, List.foldl_nil, selectorStraightStep, hdecode]
  rw [Function.update_of_ne (Ne.symm hd₀), Function.update_of_ne (Ne.symm hd₁), hptr, hone]
  rw [BitVec.ofInt_add]
  rfl

private def selectorRecordReadState {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m 4 (BitVec.ofInt w r.dst)) 5 (BitVec.ofInt w r.left))
    6 (BitVec.ofInt w r.right)) 7 (BitVec.ofInt w (r.flag .add)))
    8 (BitVec.ofInt w (r.flag .sub))) 9 (BitVec.ofInt w (r.flag .mul))) 0 (BitVec.ofInt w (p+6))

private theorem selectorRecordFields_fold {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p) :
    selectorRecordFields.foldl selectorStraightStep m = selectorRecordReadState r p m := by
  rcases hload with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp only [selectorRecordFields, List.foldl_append]
  have hstep (q : ℤ) (j : ℤ → BitVec w) (d : ℤ) (hq : p ≤ q) (hq' : q ≤ p+5)
      (hd₀ : d ≠ 0) (hd₁ : d ≠ 1) (hj : j 0 = BitVec.ofInt w q) (hj₁ : j 1 = 1) :=
    selectorReadField_fold j q d hd₀ hd₁ hw (by omega) (by omega) hj hj₁
  rw [hstep p m 4 (by omega) (by omega) (by decide) (by decide) hptr hone, h₀]
  rw [hstep (p+1) _ 5 (by omega) (by omega) (by decide) (by decide) (by simp)
    (by simpa using hone)]
  rw [hstep (p+2) _ 6 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+3) _ 7 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+4) _ 8 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+5) _ 9 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  funext x
  by_cases hx : x = 0
  · subst x
    simp [selectorRecordReadState]
    congr 1; omega
  · simp (disch := omega) only [selectorRecordReadState, Function.update_of_ne, h₁,h₂,h₃,h₄,h₅]
    simp only [Function.update_apply, hx, ite_false]

private theorem selectorALU_agrees {w : ℕ} (r : SelectorRecord) (m : ℤ → BitVec w)
    (hw : 0 < w) (hf : r.Fits w)
    (hd : m 4 = BitVec.ofInt w r.dst)
    (hl : m 5 = BitVec.ofInt w r.left)
    (hr : m 6 = BitVec.ofInt w r.right)
    (hAdd : m 7 = BitVec.ofInt w (r.flag .add))
    (hSub : m 8 = BitVec.ofInt w (r.flag .sub))
    (hMul : m 9 = BitVec.ofInt w (r.flag .mul))
    (x : ℤ) (hx : x < 4 ∨ 12 ≤ x) :
    selectorRecordALU.foldl selectorStraightStep m x = r.apply m x := by
  rcases hf with ⟨hd₀,hd₁,hl₀,hl₁,hr₀,hr₁⟩
  have hdecode (a : ℤ) (ha : 12 ≤ a) (ha' : a < (2 : ℤ)^(w-1)) :
      (BitVec.ofInt w a).toInt = a := by
    have hh : 0 ≤ (2 : ℤ)^(w-1) := by positivity
    exact BitVec.toInt_ofInt_eq_self hw (by omega) ha'
  have hD : (m 4).toInt = r.dst := hd ▸ hdecode _ hd₀ hd₁
  have hL : (m 5).toInt = r.left := hl ▸ hdecode _ hl₀ hl₁
  have hR : (m 6).toInt = r.right := hr ▸ hdecode _ hr₀ hr₁
  by_cases hd' : x = r.dst
  · subst x
    cases hop : r.op <;>
      simp (disch := omega) [selectorRecordALU, selectorStraightStep, Function.update_of_ne,
        hD, hL, hR, hAdd, hSub, hMul, SelectorRecord.apply, SelectorRecord.flag, hop]
  · simp (disch := omega) only [selectorRecordALU, selectorStraightStep, List.foldl_cons,
      List.foldl_nil, Function.update_of_ne, Function.update_self, hD, SelectorRecord.apply]

private def selectorInterpreterStep {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorInterpreterBody.foldl selectorStraightStep m

theorem selectorInterpreterStep_spec {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hf : r.Fits w)
    (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p) :
    let result := selectorInterpreterStep m
    result 0 = BitVec.ofInt w (p+6) ∧ result 1 = 1 ∧
    result 2 = m 2 ∧ result 3 = m 3 ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → result x = r.apply m x := by
  let fields := selectorRecordReadState r p m
  have h₄ : fields 4 = BitVec.ofInt w r.dst := by simp [fields,selectorRecordReadState]
  have h₅ : fields 5 = BitVec.ofInt w r.left := by simp [fields,selectorRecordReadState]
  have h₆ : fields 6 = BitVec.ofInt w r.right := by simp [fields,selectorRecordReadState]
  have h₇ : fields 7 = BitVec.ofInt w (r.flag .add) := by simp [fields,selectorRecordReadState]
  have h₈ : fields 8 = BitVec.ofInt w (r.flag .sub) := by simp [fields,selectorRecordReadState]
  have h₉ : fields 9 = BitVec.ofInt w (r.flag .mul) := by simp [fields,selectorRecordReadState]
  have hdata (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : fields x = m x := by
    simp (disch := omega) only [fields,selectorRecordReadState,Function.update_of_ne]
  have hr₀ : 12 ≤ r.dst := hf.1
  dsimp only
  simp only [selectorInterpreterStep, selectorInterpreterBody, List.foldl_append]
  rw [selectorRecordFields_fold r p m hw hp hp' hptr hone hload]
  change _ ∧ _ ∧ _ ∧ _ ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → selectorRecordALU.foldl selectorStraightStep fields x = r.apply m x
  have hh (x : ℤ) (hx : x < 4 ∨ 12 ≤ x) :=
    selectorALU_agrees r fields hw hf h₄ h₅ h₆ h₇ h₈ h₉ x hx
  refine ⟨(hh 0 (Or.inl (by decide))).trans ?_,
    (hh 1 (Or.inl (by decide))).trans ?_,
    (hh 2 (Or.inl (by decide))).trans ?_,
    (hh 3 (Or.inl (by decide))).trans ?_, ?_⟩
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState, Function.update_self]
  · simpa (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState] using hone
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState]
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState]
  · intro x hx
    rw [hh x (hx.imp (by omega) id)]
    simp only [SelectorRecord.apply, Function.update_apply, hdata x hx,
      hdata r.left (Or.inr hf.2.2.1), hdata r.right (Or.inr hf.2.2.2.2.1)]

theorem selectorInterpreterBody_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) :
    let P := before ++ selectorInterpreterBody ++ after
    EndStatement.exec P (t+23) before.length m =
      EndStatement.exec P t (before.length+23) (selectorInterpreterStep m) := by
  simpa only [selectorInterpreterStep, selectorInterpreterBody_length] using
    selectorStraight_continue before selectorInterpreterBody after t m (by
      intro op hop
      simp [selectorInterpreterBody, selectorRecordFields, selectorReadField,
        selectorRecordALU] at hop
      aesop (add simp selectorStraight))

/-- One fixed program interprets a runtime number of serialized records.
Register 2 starts at minus the count, and register 3 provides a negative
word for unconditional jumps. -/
def selectorInterpreter (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 2 (entry+2), .bltz 3 (entry+27)] ++ selectorInterpreterBody ++
    [.add 2 2 1, .bltz 3 entry]

theorem selectorInterpreter_length (entry : ℕ) : (selectorInterpreter entry).length = 27 := by
  simp [selectorInterpreter, selectorInterpreterBody_length]

def selectorInterpreterTick {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  let s := selectorInterpreterStep m
  Function.update s 2 (s 2+s 1)

set_option maxHeartbeats 600000 in
private theorem selectorInterpreter_step_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : (m 2).toInt < 0) (hj : ((selectorInterpreterStep m) 3).toInt < 0) :
    let P := before ++ selectorInterpreter before.length ++ after
    EndStatement.exec P (t+26) before.length m =
      EndStatement.exec P t before.length (selectorInterpreterTick m) := by
  let entry := before.length
  let P := before ++ selectorInterpreter entry ++ after
  let pre := before ++ [EndStatement.Instr.bltz 2 (entry+2), .bltz 3 (entry+27)]
  let post := [EndStatement.Instr.add 2 2 1, .bltz 3 entry] ++ after
  have heq : pre ++ selectorInterpreterBody ++ post = P := by
    simp [pre,post,P,selectorInterpreter,List.append_assoc]
  have hpre : pre.length = entry+2 := by simp [pre,entry]
  have h₀ : P.getD entry .reject = .bltz 2 (entry+2) := by
    change (before ++ selectorInterpreter entry ++ after).getD (before.length+0) .reject = _
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD]
  have h₂₅ : P.getD (entry+25) .reject = .add 2 2 1 := by
    rw [show entry+25 = before.length+25 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD, selectorInterpreterBody_length]
  have h₂₆ : P.getD (entry+26) .reject = .bltz 3 entry := by
    rw [show entry+26 = before.length+26 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD, selectorInterpreterBody_length]
  change EndStatement.exec P (t+26) entry m =
    EndStatement.exec P t entry (selectorInterpreterTick m)
  clear_value P
  calc
    _ = EndStatement.exec P (t+25) (entry+2) m := by
      rw [show t+26 = (t+25)+1 by omega, EndStatement.exec, h₀]
      change EndStatement.exec P (t+25) (if (m 2).toInt < 0 then entry+2 else entry+1) m = _
      rw [if_pos hc]
    _ = EndStatement.exec P (t+2) (entry+25) (selectorInterpreterStep m) := by
      have hh := selectorInterpreterBody_continue pre post (t+2) m
      simpa only [heq,hpre,Nat.add_assoc] using hh
    _ = _ := by
      let s := selectorInterpreterStep m
      have hjs : (s 3).toInt < 0 := hj
      have hmem : (fun x : ℤ => if x = 2 then s 2+s 1 else s x) = selectorInterpreterTick m := by
        funext x
        simp only [selectorInterpreterTick, s, Function.update_apply]
      rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, h₂₅]
      change EndStatement.exec P (t+1) (entry+26) (fun x => if x = 2 then s 2+s 1 else s x) = _
      rw [EndStatement.exec, h₂₆]
      simp only [Int.reduceEq, ite_false]
      rw [if_pos hjs, hmem]

private theorem selectorInterpreter_stop_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 2).toInt) (hj : (m 3).toInt < 0) :
    let P := before ++ selectorInterpreter before.length ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+27) m := by
  let entry := before.length
  let P := before ++ selectorInterpreter entry ++ after
  have h₀ : P.getD entry .reject = .bltz 2 (entry+2) := by
    change (before ++ selectorInterpreter entry ++ after).getD (before.length+0) .reject = _
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter,List.getD]
  have h₁ : P.getD (entry+1) .reject = .bltz 3 (entry+27) := by
    rw [show entry+1 = before.length+1 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter,List.getD]
  change EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+27) m
  clear_value P
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, h₀]
  change EndStatement.exec P (t+1) (if (m 2).toInt < 0 then entry+2 else entry+1) m = _
  rw [if_neg (not_lt.mpr hc), EndStatement.exec, h₁]
  change EndStatement.exec P t (if (m 3).toInt < 0 then entry+27 else (entry+1)+1) m = _
  rw [if_pos hj]

def selectorRecordsLoaded {w : ℕ} (m : ℤ → BitVec w) (start : ℤ)
    (records : List SelectorRecord) : Prop :=
  ∀ i : Fin records.length, (records.get i).Loaded m (start+6*(i.val : ℤ))

private theorem selectorRecordsFold_congr {w : ℕ} (records : List SelectorRecord)
    (m m' : ℤ → BitVec w) (hm : ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → m x = m' x)
    (hfit : ∀ r ∈ records, r.Fits w) (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) :
    records.foldl SelectorRecord.apply m x = records.foldl SelectorRecord.apply m' x := by
  induction records generalizing m m' with
  | nil => exact hm x hx
  | cons r rs ih =>
    apply ih _ _ _ (fun s hs => hfit s (by simp [hs]))
    intro z hz
    have hf := hfit r List.mem_cons_self
    simp only [SelectorRecord.apply, Function.update_apply, hm z hz,
      hm r.left (Or.inr hf.2.2.1), hm r.right (Or.inr hf.2.2.2.2.1)]

/-- The fixed interpreter executes a supplied record stream and resumes
the enclosing program after exactly 26 steps per record plus two dispatch
steps. The record stream is immutable and the result agrees with the fold
of its arithmetic operations on all data addresses. -/
theorem selectorInterpreter_continue {w : ℕ} (before after : List EndStatement.Instr)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (p : ℤ) (t : ℕ) (hw : 0 < w)
    (hp : 12 ≤ p) (hend : p+6*(records.length : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hcount : m 2 = BitVec.ofInt w (-(records.length : ℤ))) (hjump : (m 3).toInt < 0)
    (hfit : ∀ r ∈ records, r.Fits w) (hloaded : selectorRecordsLoaded m p records)
    (hdisjoint : ∀ r ∈ records, ¬(p ≤ r.dst ∧ r.dst < p+6*(records.length : ℤ))) :
    let P := before ++ selectorInterpreter before.length ++ after
    let result := (selectorInterpreterTick^[records.length]) m
    (EndStatement.exec P (t+(26*records.length+2)) before.length m =
      EndStatement.exec P t (before.length+27) result) ∧
    result 0 = BitVec.ofInt w (p+6*(records.length : ℤ)) ∧ result 2 = 0 ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → result x = records.foldl SelectorRecord.apply m x := by
  induction records generalizing p m with
  | nil =>
    have hc : m 2 = 0 := by simpa using hcount
    have hcs : 0 ≤ (m 2).toInt := by simp [hc]
    simpa only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, zero_add,
      Function.iterate_zero_apply, List.foldl_nil] using
      (show _ ∧ m 0 = BitVec.ofInt w p ∧ m 2 = 0 ∧ ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → m x = m x from
        ⟨selectorInterpreter_stop_continue before after m t hcs hjump,hptr,hc,fun _ _ => rfl⟩)
  | cons r rs ih =>
    let n := rs.length
    have hEnd : p+6*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hend
    have hcnt : m 2 = BitVec.ofInt w (-((n : ℤ)+1)) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hcount
    have hcs : (m 2).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    have hf := hfit r List.mem_cons_self
    have hload : r.Loaded m p := by
      simpa [selectorRecordsLoaded] using hloaded ⟨0,Nat.succ_pos _⟩
    let next := selectorInterpreterTick m
    obtain ⟨hnext₀,hnext₁,hnext₂,hnext₃,hdata⟩ :=
      selectorInterpreterStep_spec r p m hw hf hp (by omega) hptr hone hload
    have hn (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : next x = r.apply m x := by
      simpa (disch := omega) only [next,selectorInterpreterTick,Function.update_of_ne] using hdata x hx
    have hptr' : next 0 = BitVec.ofInt w (p+6) := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (0 : ℤ) ≠ 2)] using hnext₀
    have hone' : next 1 = 1 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (1 : ℤ) ≠ 2)] using hnext₁
    have hcount' : next 2 = BitVec.ofInt w (-(rs.length : ℤ)) := by
      simp only [next,selectorInterpreterTick,Function.update_self,hnext₂,hnext₁,hcnt]
      change BitVec.ofInt w (-((n : ℤ)+1)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      simp only [n]
      omega
    have hjs : ((selectorInterpreterStep m) 3).toInt < 0 := by rwa [hnext₃]
    have hjump' : (next 3).toInt < 0 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (3 : ℤ) ≠ 2)] using hjs
    have hloaded' : selectorRecordsLoaded next (p+6) rs := by
      intro i
      let q := p+6+6*(i.val : ℤ)
      have hh : (rs.get i).Loaded m q := by
        have hi := hloaded i.succ
        change (rs.get i).Loaded m (p+6*((i.succ).val : ℤ)) at hi
        have he : p+6*((i.succ).val : ℤ) = q := by simp [q]; omega
        rwa [he] at hi
      have hframe (x : ℤ) (hx₁ : q ≤ x) (hx₂ : x < q+6) : next x = m x := by
        have hi := i.isLt
        have hi' : (i.val : ℤ) < n := by exact_mod_cast hi
        rw [hn x (by dsimp [q] at hx₁; omega)]
        apply Function.update_of_ne
        intro he
        have hm := hdisjoint r List.mem_cons_self
        simp only [List.length_cons,Nat.cast_succ] at hm
        dsimp [q,n] at *
        omega
      simpa (disch := omega) only [SelectorRecord.Loaded, hframe] using hh
    have hf' (r' : SelectorRecord) (hr' : r' ∈ rs) : r'.Fits w := hfit r' (by simp [hr'])
    have hdisjoint' (r' : SelectorRecord) (hr' : r' ∈ rs) :
        ¬(p+6 ≤ r'.dst ∧ r'.dst < (p+6)+6*(rs.length : ℤ)) := by
      have h := hdisjoint r' (by simp [hr'])
      simp only [List.length_cons,Nat.cast_succ] at h
      omega
    obtain ⟨hexec,hendptr,hendcount,hfinal⟩ :=
      ih next (p+6) (by omega) (by dsimp [n] at hEnd; omega)
        hptr' hone' hcount' hjump' hf' hloaded' hdisjoint'
    simp only [List.length_cons, Function.iterate_succ_apply]
    refine ⟨?_,?_,hendcount,?_⟩
    · rw [show t+(26*(rs.length+1)+2) = (t+(26*rs.length+2))+26 by omega]
      exact (selectorInterpreter_step_continue before after m _ hcs hjs).trans hexec
    · rw [hendptr]
      congr 1
      push_cast
      omega
    · intro x hx
      exact (hfinal x hx).trans (selectorRecordsFold_congr rs next (r.apply m) hn hf' x hx)

/-- Serialize the arithmetic subset of raw compiled selector instructions. -/
def selectorProgramRecords {I : Type} (layout : SelectorTraceRAMLayout I)
    (ops : List (SelectorTraceOp I)) : List SelectorRecord :=
  (layout.program ops).filterMap SelectorRecord.ofInstr



def selectorRecordsWords (records : List SelectorRecord) : List ℤ :=
  (records.map SelectorRecord.encode).flatten


theorem selectorRecordsLoaded_of_words {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (records : List SelectorRecord)
    (hwords : ∀ j (hj : j < (selectorRecordsWords records).length),
      m (p+(j : ℤ)) = BitVec.ofInt w (selectorRecordsWords records)[j]) :
    selectorRecordsLoaded m p records := by
  induction records generalizing p with
  | nil => intro i; exact i.elim0
  | cons r rs ih =>
    have hwhole : ∀ j (hj : j < (r.encode ++ selectorRecordsWords rs).length),
        m (p+(j : ℤ)) = BitVec.ofInt w (r.encode ++ selectorRecordsWords rs)[j] :=
      fun j hj => hwords j hj
    have hsize : r.encode.length = 6 := rfl
    intro i
    obtain rfl | ⟨k,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · change r.Loaded m (p+6*((0 : ℕ) : ℤ))
      simp only [Nat.cast_zero,mul_zero,add_zero]
      have hfirst (j : ℕ) (hj : j < 6) :
          m (p+(j : ℤ)) = BitVec.ofInt w (r.encode[j]'(by simpa [SelectorRecord.encode] using hj)) := by
        have hb : j < (r.encode ++ selectorRecordsWords rs).length := by
          rw [List.length_append,hsize]
          omega
        have hs := hwhole j hb
        rw [List.getElem_append_left (as := r.encode) (by rwa [hsize])] at hs
        exact hs
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · simpa [SelectorRecord.encode] using hfirst 0 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 1 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 2 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 3 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 4 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 5 (by decide)
    · have hh : selectorRecordsLoaded m (p+6) rs := by
        apply ih
        intro j hj
        have hb : 6+j < (r.encode ++ selectorRecordsWords rs).length := by
          rw [List.length_append,hsize]
          omega
        have hs := hwhole (6+j) hb
        rw [List.getElem_append_right (as := r.encode) (by rw [hsize]; omega)] at hs
        simpa only [hsize, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_ofNat, Int.add_assoc] using hs
      have h := hh k
      have he : p+6*((k.succ).val : ℤ) = p+6+6*(k.val : ℤ) := by simp; omega
      change (rs.get k).Loaded m (p+6*((k.succ).val : ℤ))
      rwa [he]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-! The fixed emitter uses cell zero as a runtime destination cursor, cell
one as the unit, and the following cells for the live record fields. A
field is written by indirect store, so no instruction depends on the arena
address or on the tensor depth. -/

private def selectorEmitField (src : ℤ) : List EndStatement.Instr :=
  [.store 0 src, .add 0 0 1]

def selectorEmitFields (registers : List ℤ) : List EndStatement.Instr :=
  (registers.map selectorEmitField).flatten


private theorem selectorEmit_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private def selectorEmitFieldStep {w : ℕ} (m : ℤ → BitVec w) (src : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update m (m 0).toInt (m src)) 0 (m 0+m 1)

private theorem selectorEmitFieldStep_eq {w : ℕ} (m : ℤ → BitVec w) (src p : ℤ)
    (hw : 0 < w) (hp : 12 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) :
    selectorEmitFieldStep m src =
      Function.update (Function.update m p (m src)) 0 (BitVec.ofInt w (p+1)) := by
  have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hd : (m 0).toInt = p := by rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  rw [selectorEmitFieldStep,hd,hptr,hone,BitVec.ofInt_add]
  rfl

private theorem selectorEmitField_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (src p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) :
    let P := before ++ selectorEmitField src ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) (selectorEmitFieldStep m src) := by
  let P := before ++ selectorEmitField src ++ after
  let entry := before.length
  have h₀ : P.getD entry .reject = .store 0 src := by
    change P.getD (before.length+0) .reject = _
    unfold P
    rw [selectorEmit_lookup _ _ _ _ (by simp [selectorEmitField])]
    rfl
  have h₁ : P.getD (entry+1) .reject = .add 0 0 1 := by
    unfold P entry
    rw [selectorEmit_lookup _ _ _ _ (by simp [selectorEmitField])]
    rfl
  have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hd : (m 0).toInt = p := by rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  change EndStatement.exec P (t+2) entry m =
    EndStatement.exec P t (entry+2) (selectorEmitFieldStep m src)
  clear_value P
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec,h₀]
  change EndStatement.exec P (t+1) (entry+1)
    (fun x => if x = (m 0).toInt then m src else m x) = _
  rw [EndStatement.exec,h₁]
  change EndStatement.exec P t (entry+2)
    (fun x => if x = 0 then
      (if (0 : ℤ) = (m 0).toInt then m src else m 0) +
        (if (1 : ℤ) = (m 0).toInt then m src else m 1)
      else if x = (m 0).toInt then m src else m x) = _
  simp only [hd, if_neg (by omega : (0 : ℤ) ≠ p),
    if_neg (by omega : (1 : ℤ) ≠ p), selectorEmitFieldStep]
  congr 1
  funext x
  simp only [Function.update_apply]

def selectorEmitFieldsState {w : ℕ} (m : ℤ → BitVec w) (registers : List ℤ) : ℤ → BitVec w :=
  registers.foldl selectorEmitFieldStep m

/-- Emit the values of a fixed set of source registers starting at the
runtime cursor. No data outside the written interval changes, except the
cursor itself. -/
theorem selectorEmitFields_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (registers : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+(registers.length : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregisters : ∀ r ∈ registers, 1 ≤ r ∧ r < 12) :
    let code := selectorEmitFields registers
    let P := before ++ code ++ after
    let result := selectorEmitFieldsState m registers
    (EndStatement.exec P (t+2*registers.length) before.length m =
      EndStatement.exec P t (before.length+2*registers.length) result) ∧
    result 0 = BitVec.ofInt w (p+(registers.length : ℤ)) ∧
    (∀ i : Fin registers.length, result (p+(i.val : ℤ)) = m (registers.get i)) ∧
    (∀ x : ℤ, x ≠ 0 → (x < p ∨ p+(registers.length : ℤ) ≤ x) → result x = m x) := by
  induction registers generalizing m p before with
  | nil => exact ⟨rfl, by simpa [selectorEmitFieldsState] using hptr, fun i => i.elim0, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    have hEnd : p+((rs.length : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [List.length_cons,Nat.cast_succ] using hend
    let m' := selectorEmitFieldStep m r
    have hm' : m' = Function.update (Function.update m p (m r)) 0 (BitVec.ofInt w (p+1)) :=
      selectorEmitFieldStep_eq m r p hw hp (by omega) hptr hone
    have hptr' : m' 0 = BitVec.ofInt w (p+1) := by rw [hm',Function.update_self]
    have hframe (x : ℤ) (hx₀ : x ≠ 0) (hx : x ≠ p) : m' x = m x := by
      rw [hm',Function.update_of_ne hx₀,Function.update_of_ne hx]
    have hone' : m' 1 = 1 := by
      rw [hframe _ (by decide) (by omega),hone]
    have hr (q : ℤ) (hq : q ∈ rs) : 1 ≤ q ∧ q < 12 := hregisters _ (by simp [hq])
    let pre := before ++ selectorEmitField r
    have hpref : pre.length = before.length+2 := by simp [pre,selectorEmitField]
    obtain ⟨hexec,hcursor,hdata,houtside⟩ :=
      ih pre m' (p+1) (by omega) (by omega) hptr' hone' hr
    let P := before ++ selectorEmitFields (r::rs) ++ after
    let next := selectorEmitFieldsState m' rs
    change (EndStatement.exec P _ before.length m = EndStatement.exec P t _ next) ∧
      next 0 = _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · have hh := selectorEmitField_continue before (selectorEmitFields rs ++ after)
        m r p (t+2*rs.length) hw hp (by omega) hptr
      have hP : before ++ selectorEmitField r ++ (selectorEmitFields rs ++ after) = P := by
        simp [P,selectorEmitFields,List.append_assoc]
      have hP' : pre ++ selectorEmitFields rs ++ after = P := by
        simp [P,pre,selectorEmitFields,List.append_assoc]
      have hh' : EndStatement.exec P (t+2*(r::rs).length) before.length m =
          EndStatement.exec P (t+2*rs.length) pre.length m' := by
        rw [show t+2*(r::rs).length = (t+2*rs.length)+2 by simp; omega, hpref]
        exact hP ▸ hh
      rw [hh']
      have hexec' := hP' ▸ hexec
      have hpc : pre.length+2*rs.length = before.length+2*(r::rs).length := by
        rw [hpref]; simp; omega
      rwa [hpc] at hexec'
    · change selectorEmitFieldsState m' rs 0 = _
      rw [hcursor]
      congr 1
      simp only [List.length_cons,Nat.cast_succ]
      omega
    · intro i
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
      · change selectorEmitFieldsState m' rs (p+0) = m r
        rw [add_zero,houtside p (by omega) (Or.inl (by omega)),hm']
        rw [Function.update_of_ne (by omega : p ≠ 0),Function.update_self]
      · have he : p+((j.succ).val : ℤ) = p+1+(j.val : ℤ) := by simp; omega
        change selectorEmitFieldsState m' rs (p+((j.succ).val : ℤ)) = m (rs.get j)
        rw [he,hdata]
        have hh := hr (rs.get j) (List.get_mem rs j)
        exact hframe _ (by omega) (by omega)
    · intro x hx₀ hx
      have hx' : x < p+1 ∨ p+1+(rs.length : ℤ) ≤ x := by
        simp only [List.length_cons,Nat.cast_succ] at hx
        omega
      have hne : x ≠ p := by
        simp only [List.length_cons,Nat.cast_succ] at hx
        omega
      exact (houtside x hx₀ hx').trans (hframe x hx₀ hne)

private theorem selectorEmitFields_loaded {w : ℕ} (registers : List ℤ)
    (records : List SelectorRecord) (m result : ℤ → BitVec w) (p : ℤ)
    (hdata : ∀ i : Fin registers.length, result (p+(i.val : ℤ)) = m (registers.get i))
    (hencode : registers.map m = (selectorRecordsWords records).map (BitVec.ofInt w)) :
    selectorRecordsLoaded result p records := by
  apply selectorRecordsLoaded_of_words
  intro j hj
  have he : registers.length = (selectorRecordsWords records).length := by
    simpa only [List.length_map] using congrArg List.length hencode
  have hj' : j < registers.length := he ▸ hj
  have hgot := congrArg (fun xs : List (BitVec w) => xs[j]?) hencode
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at hgot
  exact (hdata ⟨j,hj'⟩).trans hgot

/-- Accumulator reset from register 8. The flag words come from the unit
in register 1 and zero in register 2. -/
def selectorEmitDotClear : List EndStatement.Instr :=
  selectorEmitFields [8,8,8,2,1,2]

/-- Emit the records for one multiply-add. Registers 5, 6, 7 and 8
hold the temporary, coefficient, source, and accumulator addresses. -/
private def selectorEmitDotTermRegisters : List ℤ :=
  [5,6,7,2,2,1, 8,8,5,1,2,2]

def selectorEmitDotTerm : List EndStatement.Instr :=
  selectorEmitFields selectorEmitDotTermRegisters

def selectorClearRecord (dst : ℤ) : SelectorRecord := ⟨.sub,dst,dst,dst⟩

def selectorMaddRecords (temp coef src dst : ℤ) : List SelectorRecord :=
  [⟨.mul,temp,coef,src⟩, ⟨.add,dst,dst,temp⟩]

theorem selectorEmitDotClear_length : selectorEmitDotClear.length = 12 := by decide

theorem selectorEmitDotTerm_length : selectorEmitDotTerm.length = 24 := by decide

theorem selectorEmitDotClear_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p d : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hd : m 8 = BitVec.ofInt w d) :
    let P := before ++ selectorEmitDotClear ++ after
    ∃ result, EndStatement.exec P (t+12) before.length m =
        EndStatement.exec P t (before.length+12) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorClearRecord d).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+6 ≤ x) → result x = m x := by
  let registers : List ℤ := [8,8,8,2,1,2]
  obtain ⟨hexec,hcursor,hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  have hloaded := selectorEmitFields_loaded registers [selectorClearRecord d] _
    (selectorEmitFieldsState m registers) p hdata (by
      simp [registers,selectorClearRecord,selectorRecordsWords,SelectorRecord.encode,
        SelectorRecord.flag,hd,hone,hzero])
  have h := hloaded (0 : Fin 1)
  exact ⟨_,hexec,hcursor,by simpa using h,hframe⟩

theorem selectorEmitDotTerm_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p temp coef src dst : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst) :
    let P := before ++ selectorEmitDotTerm ++ after
    let result := selectorEmitFieldsState m selectorEmitDotTermRegisters
    EndStatement.exec P (t+24) before.length m =
      EndStatement.exec P t (before.length+24) result ∧
    result 0 = BitVec.ofInt w (p+12) ∧
    selectorRecordsLoaded result p (selectorMaddRecords temp coef src dst) ∧
    ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let registers : List ℤ := [5,6,7,2,2,1, 8,8,5,1,2,2]
  obtain ⟨hexec,hcursor,hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  have hloaded := selectorEmitFields_loaded registers (selectorMaddRecords temp coef src dst) _
    (selectorEmitFieldsState m registers) p hdata (by
      simp [registers,selectorMaddRecords,selectorRecordsWords,SelectorRecord.encode,
        SelectorRecord.flag,htemp,hcoef,hsrc,hdst,hone,hzero])
  exact ⟨hexec,hcursor,hloaded,hframe⟩

private theorem selectorEmitAdd_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (d l r : ℤ)
    (h : P.getD pc .reject = .add d l r) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (pc+1) (Function.update m d (m l+m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P fuel (pc+1) (fun x => if x = d then m l+m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorEmitJump_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (reg : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz reg target) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (if (m reg).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

private def selectorEmitTermControl (entry : ℕ) : List EndStatement.Instr :=
  [.add 6 6 1, .add 7 7 9, .add 3 3 1, .bltz 4 entry]

/-- One runtime loop advances the coefficient and source pointers after
each emitted multiply-add. The child stride is in cell 9, and cell 3
starts at minus the number of children. -/
def selectorEmitDotLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 3 (entry+2), .bltz 4 (entry+30)] ++ selectorEmitDotTerm ++ selectorEmitTermControl entry

theorem selectorEmitDotLoop_length (entry : ℕ) : (selectorEmitDotLoop entry).length = 30 := by
  simp [selectorEmitDotLoop,selectorEmitDotTerm_length,selectorEmitTermControl]

private def selectorEmitDotAdvance {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update m 6 (m 6+m 1)) 7 (m 7+m 9)) 3 (m 3+m 1)

private def selectorEmitDotTick {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorEmitDotAdvance (selectorEmitFieldsState m selectorEmitDotTermRegisters)

private theorem selectorEmitDotLoop_step {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p temp coef src dst : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hc : (m 3).toInt < 0) (hj : (m 4).toInt < 0) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    EndStatement.exec P (t+29) entry m =
      EndStatement.exec P t entry (selectorEmitDotTick m) := by
  let entry := before.length
  let P := before ++ selectorEmitDotLoop entry ++ after
  let pre := before ++ [EndStatement.Instr.bltz 3 (entry+2), .bltz 4 (entry+30)]
  let post := selectorEmitTermControl entry ++ after
  let s := selectorEmitFieldsState m selectorEmitDotTermRegisters
  have hpre : pre.length = entry+2 := by simp [pre,entry]
  have hP : pre ++ selectorEmitDotTerm ++ post = P := by
    simp [P,pre,post,selectorEmitDotLoop,List.append_assoc]
  have hlookup (i : ℕ) (hi : i < 30) :
      P.getD (entry+i) .reject = (selectorEmitDotLoop entry).getD i .reject :=
    selectorEmit_lookup before _ after i (selectorEmitDotLoop_length entry ▸ hi)
  have h₀ : P.getD entry .reject = .bltz 3 (entry+2) := (hlookup 0 (by decide)).trans rfl
  have h₂₆ : P.getD (entry+26) .reject = .add 6 6 1 := (hlookup 26 (by decide)).trans rfl
  have h₂₇ : P.getD (entry+27) .reject = .add 7 7 9 := (hlookup 27 (by decide)).trans rfl
  have h₂₈ : P.getD (entry+28) .reject = .add 3 3 1 := (hlookup 28 (by decide)).trans rfl
  have h₂₉ : P.getD (entry+29) .reject = .bltz 4 entry := (hlookup 29 (by decide)).trans rfl
  obtain ⟨hexec,_,_,hframe⟩ := selectorEmitDotTerm_continue pre post
    m p temp coef src dst (t+4) hw hp hend hptr hone hzero htemp hcoef hsrc hdst
  change EndStatement.exec P (t+29) entry m =
    EndStatement.exec P t entry (selectorEmitDotTick m)
  clear_value P
  calc
    _ = EndStatement.exec P (t+28) (entry+2) m := by
      have h := selectorEmitJump_at P entry (t+28) m 3 (entry+2) h₀
      simpa only [hc,ite_true] using h
    _ = EndStatement.exec P (t+4) (entry+26) s := by
      simpa only [hP,hpre,Nat.add_assoc] using hexec
    _ = _ := by
      let s₁ := Function.update s 6 (s 6+s 1)
      let s₂ := Function.update s₁ 7 (s₁ 7+s₁ 9)
      let s₃ := Function.update s₂ 3 (s₂ 3+s₂ 1)
      have hshift : s₃ = selectorEmitDotTick m := by
        simp [s₁,s₂,s₃,selectorEmitDotTick,selectorEmitDotAdvance,s]
      have hjs : (s₃ 4).toInt < 0 := by
        simp only [s₃,s₂,s₁,Function.update_of_ne (by decide : (4 : ℤ) ≠ 3),
          Function.update_of_ne (by decide : (4 : ℤ) ≠ 7),
          Function.update_of_ne (by decide : (4 : ℤ) ≠ 6)]
        change (selectorEmitFieldsState m selectorEmitDotTermRegisters 4).toInt < 0
        rwa [hframe 4 (by decide) (Or.inl (by omega))]
      have h₁ := selectorEmitAdd_at P (entry+26) (t+3) s 6 6 1 h₂₆
      have h₂ := selectorEmitAdd_at P (entry+27) (t+2) s₁ 7 7 9 h₂₇
      have h₃ := selectorEmitAdd_at P (entry+28) (t+1) s₂ 3 3 1 h₂₈
      have h₄ := selectorEmitJump_at P (entry+29) t s₃ 4 entry h₂₉
      rw [if_pos hjs] at h₄
      exact h₁.trans (h₂.trans (h₃.trans (hshift ▸ h₄)))

private theorem selectorEmitDotLoop_stop {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 3).toInt) (hj : (m 4).toInt < 0) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+30) m := by
  let entry := before.length
  let P := before ++ selectorEmitDotLoop entry ++ after
  have h₀ : P.getD entry .reject = .bltz 3 (entry+2) :=
    (selectorEmit_lookup before (selectorEmitDotLoop entry) after 0 (by simp [selectorEmitDotLoop_length])).trans rfl
  have h₁ : P.getD (entry+1) .reject = .bltz 4 (entry+30) :=
    (selectorEmit_lookup before (selectorEmitDotLoop entry) after 1 (by simp [selectorEmitDotLoop_length])).trans rfl
  change EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+30) m
  clear_value P
  have ha := selectorEmitJump_at P entry (t+1) m 3 (entry+2) h₀
  have hb := selectorEmitJump_at P (entry+1) t m 4 (entry+30) h₁
  rw [if_neg (not_lt.mpr hc)] at ha
  rw [if_pos hj] at hb
  exact ha.trans hb

private theorem selectorRecordsLoaded_transfer {w : ℕ} {m m' : ℤ → BitVec w}
    (p : ℤ) (records : List SelectorRecord)
    (h : selectorRecordsLoaded m p records)
    (he : ∀ x, p ≤ x → x < p+6*(records.length : ℤ) → m' x = m x) :
    selectorRecordsLoaded m' p records := by
  intro i
  have hi : (i.val : ℤ) < (records.length : ℤ) := by exact_mod_cast i.isLt
  have hh := h i
  simpa (disch := omega) only [SelectorRecord.Loaded, he] using hh

/-- The fixed emitter visits a runtime number of equal-stride child
outputs, generating a pair of arithmetic records for each child. The
result specifies the exact record addresses and the cells preserved. -/
theorem selectorEmitDotLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n : ℕ) (p temp coef src dst stride : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12*(n : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hcnt : m 3 = BitVec.ofInt w (-(n : ℤ))) (hjump : (m 4).toInt < 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hstride : m 9 = BitVec.ofInt w stride) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    let result := (selectorEmitDotTick^[n]) m
    (EndStatement.exec P (t+(29*n+2)) entry m = EndStatement.exec P t (entry+30) result) ∧
    result 0 = BitVec.ofInt w (p+12*(n : ℤ)) ∧ result 3 = 0 ∧
    (∀ i : Fin n, selectorRecordsLoaded result (p+12*(i.val : ℤ))
      (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
    (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 →
      (x < p ∨ p+12*(n : ℤ) ≤ x) → result x = m x) := by
  induction n generalizing m p coef src with
  | zero =>
    have hz : m 3 = 0 := by simpa using hcnt
    have hcs : 0 ≤ (m 3).toInt := by simp [hz]
    simpa only [mul_zero,zero_add,add_zero,Nat.cast_zero,Function.iterate_zero_apply] using
      (show _ ∧ m 0 = BitVec.ofInt w p ∧ m 3 = 0 ∧
          (∀ i : Fin 0, selectorRecordsLoaded m (p+12*(i.val : ℤ))
            (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
          (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → (x < p ∨ p ≤ x) → m x = m x) from
        ⟨selectorEmitDotLoop_stop before after m t hcs hjump, hptr, hz,
          fun i => i.elim0, fun _ _ _ _ _ _ => rfl⟩)
  | succ n ih =>
    have hEnd : p+12*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [Nat.cast_succ] using hend
    have hb : p+12 < (2 : ℤ)^(w-1) := by omega
    have hcs : (m 3).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by simp only [Nat.cast_succ]; omega) (by omega)]
      omega
    let s := selectorEmitFieldsState m selectorEmitDotTermRegisters
    let next := selectorEmitDotTick m
    obtain ⟨_,hsPtr,hTerms,hFrame⟩ := selectorEmitDotTerm_continue before after m
      p temp coef src dst t hw hp hb hptr hone hzero htemp hcoef hsrc hdst
    have hReg (a : ℤ) (ha : 1 ≤ a) (ha' : a < 12) : s a = m a :=
      hFrame a (by omega) (Or.inl (by omega))
    have hnext (a : ℤ) (ha₃ : a ≠ 3) (ha₆ : a ≠ 6) (ha₇ : a ≠ 7) : next a = s a := by
      simp only [next,selectorEmitDotTick,selectorEmitDotAdvance,s,
        Function.update_of_ne ha₃, Function.update_of_ne ha₆, Function.update_of_ne ha₇]
    have hPtr' : next 0 = BitVec.ofInt w (p+12) :=
      (hnext _ (by decide) (by decide) (by decide)).trans hsPtr
    have hkeep (a : ℤ) (ha : 1 ≤ a) (ha' : a < 12)
        (ha₃ : a ≠ 3) (ha₆ : a ≠ 6) (ha₇ : a ≠ 7) : next a = m a :=
      (hnext _ ha₃ ha₆ ha₇).trans (hReg _ ha ha')
    have hone' : next 1 = 1 := (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
    have hzero' : next 2 = 0 := (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
    have hj' : (next 4).toInt < 0 := by
      rwa [hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    have ht' : next 5 = BitVec.ofInt w temp :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans htemp
    have hd' : next 8 = BitVec.ofInt w dst :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdst
    have hs' : next 9 = BitVec.ofInt w stride :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstride
    have hcoef' : next 6 = BitVec.ofInt w (coef+1) := by
      change s 6+s 1 = _
      rw [hReg 6 (by decide) (by decide),hReg 1 (by decide) (by decide),hcoef,hone,BitVec.ofInt_add]
      rfl
    have hsrc' : next 7 = BitVec.ofInt w (src+stride) := by
      change s 7+s 9 = _
      rw [hReg 7 (by decide) (by decide),hReg 9 (by decide) (by decide),hsrc,hstride,BitVec.ofInt_add]
    have hcnt' : next 3 = BitVec.ofInt w (-(n : ℤ)) := by
      change s 3+s 1 = _
      rw [hReg 3 (by decide) (by decide),hReg 1 (by decide) (by decide),hcnt,hone]
      change BitVec.ofInt w (-(↑(n+1) : ℤ)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      push_cast
      omega
    obtain ⟨hexec,hendPtr,hendCnt,hrecord,hframe⟩ :=
      ih next (p+12) (coef+1) (src+stride) (by omega) (by omega)
        hPtr' hone' hzero' hcnt' hj' ht' hcoef' hsrc' hd' hs'
    simp only [Function.iterate_succ_apply]
    refine ⟨?_,?_,hendCnt,?_,?_⟩
    · rw [show t+(29*(n+1)+2) = (t+(29*n+2))+29 by omega]
      exact (selectorEmitDotLoop_step before after m p temp coef src dst _ hw hp hb hptr hone hzero
        htemp hcoef hsrc hdst hcs hjump).trans hexec
    · rw [hendPtr]
      congr 1
      push_cast
      omega
    · intro i
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simp only [Fin.val_zero,Nat.cast_zero,Int.zero_mul,Int.mul_zero,add_zero]
        apply selectorRecordsLoaded_transfer _ _ hTerms
        intro x hx₁ hx₂
        have hxu : x < p+12 := by simpa [selectorMaddRecords] using hx₂
        have hx : 12 ≤ x := hp.trans hx₁
        exact (hframe x (by omega) (by omega) (by omega) (by omega) (Or.inl hxu)).trans
          (hnext _ (by omega) (by omega) (by omega))
      · have hj₁ : p+12*((j.succ).val : ℤ) = p+12+12*(j.val : ℤ) := by simp; omega
        have hj₂ : coef+((j.succ).val : ℤ) = coef+1+(j.val : ℤ) := by simp; omega
        have hj₃ : src+((j.succ).val : ℤ)*stride = src+stride+(j.val : ℤ)*stride := by
          simp
          ring
        rw [hj₁,hj₂,hj₃]
        exact hrecord j
    · intro x hx₀ hx₃ hx₆ hx₇ hx
      have hxt : x < p+12 ∨ p+12+12*(n : ℤ) ≤ x := by
        simp only [Nat.cast_succ] at hx
        omega
      have hxb : x < p ∨ p+12 ≤ x := by
        simp only [Nat.cast_succ] at hx
        omega
      exact (hframe x hx₀ hx₃ hx₆ hx₇ hxt).trans
        ((hnext x hx₃ hx₆ hx₇).trans (hFrame x hx₀ hxb))

/-- The complete node-dot emitter starts with the accumulator reset, then
emits the runtime number of multiply-adds. -/
def selectorEmitDotProgram (entry : ℕ) : List EndStatement.Instr :=
  selectorEmitDotClear ++ selectorEmitDotLoop (entry+12)

theorem selectorEmitDotProgram_length (entry : ℕ) : (selectorEmitDotProgram entry).length = 42 := by
  simp [selectorEmitDotProgram,selectorEmitDotClear_length,selectorEmitDotLoop_length]

theorem selectorEmitDotProgram_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n : ℕ) (p temp coef src dst stride : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6+12*(n : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hcnt : m 3 = BitVec.ofInt w (-(n : ℤ))) (hjump : (m 4).toInt < 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hstride : m 9 = BitVec.ofInt w stride) :
    let entry := before.length
    let P := before ++ selectorEmitDotProgram entry ++ after
    ∃ result, EndStatement.exec P (t+(29*n+14)) entry m =
        EndStatement.exec P t (entry+42) result ∧
      result 0 = BitVec.ofInt w (p+6+12*(n : ℤ)) ∧ result 3 = 0 ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin n, selectorRecordsLoaded result (p+6+12*(i.val : ℤ))
        (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
      (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 →
        (x < p ∨ p+6+12*(n : ℤ) ≤ x) → result x = m x) := by
  let entry := before.length
  let pre := before ++ selectorEmitDotClear
  let P := before ++ selectorEmitDotProgram entry ++ after
  have hp' : p+6 < (2 : ℤ)^(w-1) := by omega
  have hpre : pre.length = entry+12 := by simp [pre,entry,selectorEmitDotClear_length]
  obtain ⟨s,hexec,hptr',hclear,hframe⟩ :=
    selectorEmitDotClear_continue before (selectorEmitDotLoop pre.length ++ after)
      m p dst (t+(29*n+2)) hw hp hp' hptr hone hzero hdst
  have hm (x : ℤ) (hx : 1 ≤ x) (hx' : x < 12) : s x = m x :=
    hframe _ (by omega) (Or.inl (by omega))
  have hj' : (s 4).toInt < 0 := by rwa [hm _ (by decide) (by decide)]
  obtain ⟨hloop,hcursor,hstop,hterms,hfinal⟩ := selectorEmitDotLoop_continue pre after
    s n (p+6) temp coef src dst stride t hw (by omega) hend hptr'
    ((hm _ (by decide) (by decide)).trans hone)
    ((hm _ (by decide) (by decide)).trans hzero)
    ((hm _ (by decide) (by decide)).trans hcnt) hj'
    ((hm _ (by decide) (by decide)).trans htemp)
    ((hm _ (by decide) (by decide)).trans hcoef)
    ((hm _ (by decide) (by decide)).trans hsrc)
    ((hm _ (by decide) (by decide)).trans hdst)
    ((hm _ (by decide) (by decide)).trans hstride)
  have hP₁ : before ++ selectorEmitDotClear ++ (selectorEmitDotLoop pre.length ++ after) = P := by
    simp [P,hpre,selectorEmitDotProgram,List.append_assoc]
  have hP₂ : pre ++ selectorEmitDotLoop pre.length ++ after = P := by
    simp [P,pre,hpre,selectorEmitDotProgram,List.append_assoc,entry]
  let result := (selectorEmitDotTick^[n]) s
  change ∃ out, EndStatement.exec P (t+(29*n+14)) entry m =
    EndStatement.exec P t (entry+42) out ∧ _ 
  refine ⟨result,?_,hcursor,hstop,?_,hterms,?_⟩
  · have hFirst : EndStatement.exec P (t+(29*n+14)) entry m =
        EndStatement.exec P (t+(29*n+2)) pre.length s := by
      rw [show t+(29*n+14) = (t+(29*n+2))+12 by omega, hpre]
      exact hP₁ ▸ hexec
    have hLast : EndStatement.exec P (t+(29*n+2)) pre.length s =
        EndStatement.exec P t (pre.length+30) result := hP₂ ▸ hloop
    exact hFirst.trans (by simpa only [hpre,Nat.add_assoc] using hLast)
  · have hclearFrame (x : ℤ) (hx₀ : p ≤ x) (hx₁ : x < p+6) : result x = s x :=
      hfinal x (by omega) (by omega) (by omega) (by omega) (Or.inl hx₁)
    simpa (disch := omega) only [SelectorRecord.Loaded,hclearFrame] using hclear
  · intro x hx₀ hx₃ hx₆ hx₇ hx
    exact (hfinal x hx₀ hx₃ hx₆ hx₇ (by omega)).trans (hframe x hx₀ (by omega))

/-- For a chosen output word, its child entries lie along the stride used
by the runtime emitter. The starting address is the tail rank in the
first child, and the stride is a whole reserved child region. -/
theorem selectorTraceNodeDot_source_stride (a b n base : ℕ) (tail : Fin (a^n)) (digit : Fin b) :
    selectorTraceAddress a b n (selectorTraceChildBase a b n base digit) tail =
      selectorTraceAddress a b n base tail+digit.val*selectorTraceSpace a b n := by
  unfold selectorTraceAddress selectorTraceChildBase
  omega

theorem selectorTraceNodeDot_arithmetic_sources {I : Type} {a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (n base : ℕ) (index : Fin (a^(n+1))) :
    let out := finFunctionFinEquiv.symm index
    let first := selectorTraceAddress a b n base (finFunctionFinEquiv (Fin.tail out))
    selectorTraceNodeDot (I := I) weight n base index =
      selectorTraceDot (selectorTraceAddress a b (n+1) base index)
        (fun digit => first+digit.val*selectorTraceSpace a b n) (weight (out 0)) := by
  dsimp only [selectorTraceNodeDot]
  congr 1
  funext digit
  exact selectorTraceNodeDot_source_stride _ _ _ _ _ digit

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem selectorRadix_cons {b n : ℕ} (digit : Fin b) (tail : Fin n → Fin b) :
    (finFunctionFinEquiv (Fin.cons digit tail)).val =
      digit.val+b*(finFunctionFinEquiv tail).val := by
  rw [finFunctionFinEquiv_apply,Fin.sum_univ_succ,finFunctionFinEquiv_apply]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,
    pow_succ', ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- The next output in numeric order increments its low digit and carries
into its tail rank only when the low digit wraps. -/
def selectorNextRank (a head tail : ℕ) : ℕ × ℕ :=
  if head+1 < a then (head+1,tail) else (0,tail+1)

theorem selectorNextRank_correct (a head tail i : ℕ)
    (hh : head < a) (hi : i = head+a*tail) :
    (selectorNextRank a head tail).1 < a ∧
      i+1 = (selectorNextRank a head tail).1+a*(selectorNextRank a head tail).2 := by
  unfold selectorNextRank
  split <;> rename_i h
  · exact ⟨h, by change i+1 = head+1+a*tail; omega⟩
  · simp only [Nat.mul_succ,zero_add]
    have hae : head+1 = a := by omega
    exact ⟨by omega, by omega⟩

theorem selectorRank_head_tail {a n : ℕ} (index : Fin (a^(n+1))) (head tail : ℕ)
    (hh : head < a) (hi : index.val = head+a*tail) :
    (finFunctionFinEquiv.symm index 0).val = head ∧
      (finFunctionFinEquiv (Fin.tail (finFunctionFinEquiv.symm index))).val = tail := by
  let out := finFunctionFinEquiv.symm index
  have hout : Fin.cons (out 0) (Fin.tail out) = out := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  have h := selectorRadix_cons (out 0) (Fin.tail out)
  rw [hout,show finFunctionFinEquiv out = index from Equiv.apply_symm_apply _ _] at h
  have hhead' := congrArg (fun v : ℕ => v % a) h
  have hhead := congrArg (fun v : ℕ => v % a) hi
  have htail' := congrArg (fun v : ℕ => v / a) h
  have htail := congrArg (fun v : ℕ => v / a) hi
  have ha : 0 < a := by omega
  have ho := (out 0).isLt
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho] at hhead'
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh] at hhead
  simp only [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt ho,zero_add] at htail'
  simp only [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt hh,zero_add] at htail
  exact ⟨hhead'.symm.trans hhead, htail'.symm.trans htail⟩

/-- The input is a strided array indexed in the same low-digit-first radix
order used for the output array. -/
def selectorNumericTrace {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) : List (SelectorTraceOp ℕ) :=
  selectorTraceCode weight n base (fun word => inputBase+inputStride*(finFunctionFinEquiv word).val)

private theorem selectorNumericTrace_zero {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) :
    selectorNumericTrace weight 0 base inputBase inputStride = [.read base inputBase] := by
  simp [selectorNumericTrace,selectorTraceCode]

private def selectorChildRecipe {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) (digit : Fin b) : List (SelectorTraceOp ℕ) :=
  selectorNumericTrace weight n (selectorTraceChildBase a b n base digit)
    (inputBase+inputStride*digit.val) (inputStride*b)

private theorem selectorNumericTrace_succ {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) :
    selectorNumericTrace weight (n+1) base inputBase inputStride =
      (List.ofFn (selectorChildRecipe weight n base inputBase inputStride)).flatten ++
        (List.ofFn (selectorTraceNodeDot weight n base)).flatten := by
  unfold selectorNumericTrace
  rw [selectorTraceCode]
  congr 2
  congr 1
  funext digit
  unfold selectorChildRecipe selectorNumericTrace
  congr 1
  funext tail
  rw [selectorRadix_cons]
  ring

private def selectorNumericNodeDot {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : Fin (a^(n+1))) (head : Fin a) (tail : ℕ) :
    List (SelectorTraceOp ℕ) :=
  selectorTraceDot (selectorTraceAddress a b (n+1) base index)
    (fun digit => base+selectorTraceOffset a b n+tail+digit.val*selectorTraceSpace a b n)
    (weight head)

private theorem selectorNumericNodeDot_eq {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : Fin (a^(n+1))) (head : Fin a) (tail : ℕ)
    (hi : index.val = head.val+a*tail) :
    selectorNumericNodeDot weight n base index head tail = selectorTraceNodeDot weight n base index := by
  obtain ⟨hHead,hTail⟩ := selectorRank_head_tail index head.val tail head.isLt hi
  rw [selectorTraceNodeDot_arithmetic_sources]
  have h : finFunctionFinEquiv.symm index 0 = head := Fin.ext hHead
  simp only [selectorNumericNodeDot,selectorTraceAddress,h,hTail]

/-- A traversal task records only scalar counters and addresses, independent
of the input matrices. Parent continuations stay on the explicit stack. -/
inductive SelectorBuildTask
  | visit (depth base inputBase inputStride : ℕ)
  | children (childDepth base inputBase inputStride nextDigit : ℕ)
  | outputs (childDepth base nextIndex head tail : ℕ)

namespace SelectorBuildTask

def Valid (a : ℕ) : SelectorBuildTask → Prop
  | .visit .. | .children .. => True
  | .outputs _ _ index head tail => head < a ∧ index = head+a*tail

private def reference {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    SelectorBuildTask → List (SelectorTraceOp ℕ)
  | .visit n base ib stride => selectorNumericTrace weight n base ib stride
  | .children n base ib stride d =>
    ((List.ofFn (selectorChildRecipe weight n base ib stride)).drop d).flatten
  | .outputs n base i _ _ =>
    ((List.ofFn (selectorTraceNodeDot weight n base)).drop i).flatten

def step {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    SelectorBuildTask → List (SelectorTraceOp ℕ) × List SelectorBuildTask
  | .visit 0 base ib _ => ([.read base ib], [])
  | .visit (n+1) base ib stride =>
    ([], [.children n base ib stride 0, .outputs n base 0 0 0])
  | .children n base ib stride d =>
    if hd : d < b then
      ([], [.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b),
        .children n base ib stride (d+1)])
    else ([], [])
  | .outputs n base index head tail =>
    if hi : index < a^(n+1) then
      if hh : head < a then
        let next := selectorNextRank a head tail
        (selectorNumericNodeDot weight n base ⟨index,hi⟩ ⟨head,hh⟩ tail,
          [.outputs n base (index+1) next.1 next.2])
      else ([], [])
    else ([], [])

def visitFuel (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*(visitFuel a b n+1)+a^(n+1)+3

def fuel (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit n .. => visitFuel a b n
  | .children n _ _ _ d => (b-d)*(visitFuel a b n+1)+1
  | .outputs n _ idx _ _ => a^(n+1)-idx+1

theorem step_preserves_valid {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (task : SelectorBuildTask) (h : task.Valid a) :
    ∀ q ∈ (task.step weight).2, q.Valid a := by
  cases task with
  | visit n base ib stride =>
    cases n <;> simp [step,Valid,ha]
  | children n base ib stride d =>
    simp only [step]
    split <;> simp [Valid]
  | outputs n base idx head tail =>
    rcases h with ⟨hh,hi⟩
    simp only [step,dif_pos hh]
    split <;> simp [Valid,selectorNextRank_correct a head tail idx hh hi]

private theorem step_reference {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    task.reference weight = (task.step weight).1 ++
      ((task.step weight).2.map (reference weight)).flatten := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => exact selectorNumericTrace_zero weight _ _ _
    | succ n =>
      rw [reference,selectorNumericTrace_succ]
      simp [step,reference]
  | children n base ib stride d =>
    by_cases hd : d < b
    · rw [reference, List.drop_eq_getElem_cons (by simpa using hd)]
      simp [step, hd, reference,selectorChildRecipe]
    · have hdrop : (List.ofFn (selectorChildRecipe weight n base ib stride)).length ≤ d := by
        simpa using not_lt.mp hd
      rw [reference,List.drop_eq_nil_of_le hdrop]
      simp [step,hd]
  | outputs n base idx head tail =>
    rcases h with ⟨hh,hi⟩
    by_cases hidx : idx < a^(n+1)
    · rw [reference,List.drop_eq_getElem_cons (by simpa using hidx)]
      simp [step,hidx,hh,reference,selectorNumericNodeDot_eq weight n base ⟨idx,hidx⟩ ⟨head,hh⟩ tail hi]
    · have hdrop : (List.ofFn (selectorTraceNodeDot (I := ℕ) weight n base)).length ≤ idx := by
        simpa using not_lt.mp hidx
      rw [reference,List.drop_eq_nil_of_le hdrop]
      simp [step,hidx]

theorem step_fuel {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    ((task.step weight).2.map (fuel a b)).sum+1 = task.fuel a b := by
  cases task with
  | visit n base ib stride =>
    cases n <;> (simp [step,fuel,visitFuel]; try omega)
  | children n base ib stride d =>
    by_cases hd : d < b
    · simp [step,hd,fuel]
      have he : b-d = (b-(d+1))+1 := by omega
      rw [he,Nat.add_mul]
      omega
    · simp [step,hd,fuel,Nat.sub_eq_zero_of_le (not_lt.mp hd)]
  | outputs n base idx head tail =>
    have hh : head < a := h.1
    by_cases hidx : idx < a^(n+1)
    · simp [step,hidx,hh,fuel]
      omega
    · simp [step,hidx,fuel,Nat.sub_eq_zero_of_le (not_lt.mp hidx)]

/-- Execute the stack traversal with a finite fuel. Each step expands at
most two tasks and emits only the records for its current node/output. -/
def run {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    ℕ → List SelectorBuildTask → List (SelectorTraceOp ℕ) × List SelectorBuildTask
  | 0, tasks => ([],tasks)
  | _+1, [] => ([],[])
  | count+1, task::rest =>
    let next := task.step weight
    let result := run weight count (next.2++rest)
    (next.1++result.1,result.2)

theorem run_eq_reference {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (tasks : List SelectorBuildTask) (budget : ℕ)
    (h : ∀ task ∈ tasks, task.Valid a)
    (hbudget : (tasks.map (fuel a b)).sum ≤ budget) :
    run weight budget tasks = ((tasks.map (reference weight)).flatten,[]) := by
  induction budget generalizing tasks with
  | zero =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      have hpos := step_fuel weight task (h task (by simp))
      simp only [List.map_cons,List.sum_cons] at hbudget
      omega
  | succ budget ih =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      let next := task.step weight
      have ht := h task List.mem_cons_self
      have hv : ∀ q ∈ next.2++rest, q.Valid a := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact step_preserves_valid weight ha task ht q hq
        · exact h _ (List.mem_cons_of_mem _ hq)
      have hb : ((next.2++rest).map (fuel a b)).sum ≤ budget := by
        have he := step_fuel weight task ht
        simp only [List.map_append,List.sum_append]
        simp only [List.map_cons,List.sum_cons] at hbudget
        change (next.2.map (fuel a b)).sum+1 = task.fuel a b at he
        omega
      have hr := ih _ hv hb
      rw [run]
      change (next.1++(run weight budget (next.2++rest)).1,(run weight budget (next.2++rest)).2) = _
      rw [hr]
      simp only [List.map_append,List.flatten_append,List.map_cons,List.flatten_cons]
      rw [← List.append_assoc,← step_reference weight task ht]

end SelectorBuildTask

/-- One numerical transform schedule is generated from a single initial
task. The caller supplies no trace, no tree of nodes, and no output index
table. -/
def selectorBuildSchedule {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) : List (SelectorTraceOp ℕ) :=
  (SelectorBuildTask.run weight (SelectorBuildTask.visitFuel a b n)
    [.visit n base inputBase inputStride]).1

theorem selectorBuildSchedule_eq {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (n base inputBase inputStride : ℕ) :
    selectorBuildSchedule weight n base inputBase inputStride =
      selectorNumericTrace weight n base inputBase inputStride := by
  have h := SelectorBuildTask.run_eq_reference weight ha
    [.visit n base inputBase inputStride] (SelectorBuildTask.visitFuel a b n)
    (by simp [SelectorBuildTask.Valid]) (by simp [SelectorBuildTask.fuel])
  unfold selectorBuildSchedule
  rw [h]
  simp [SelectorBuildTask.reference]

theorem selectorBuildSchedule_run {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (n base inputBase inputStride : ℕ) (input mem : ℕ → ℤ) (out : Fin n → Fin a) :
    SelectorTraceOp.run input (selectorBuildSchedule weight n base inputBase inputStride) mem
      (selectorTraceAddress a b n base (finFunctionFinEquiv out)) =
      alignedTensorLinearPower weight n
        (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out := by
  rw [selectorBuildSchedule_eq weight ha]
  exact selectorTraceCode_run weight n base _ input mem out

/-- The complete stack driver takes at most a linear factor in the depth
times the largest tensor-side size. This counts traversal steps separately
from the emitted dot-product records. -/
theorem SelectorBuildTask.visitFuel_le (a b r n : ℕ) (hr : 0 < r) (ha : a ≤ r) (hb : b ≤ r) :
    visitFuel a b n ≤ 5*(n+1)*r^n := by
  induction n with
  | zero => simp [visitFuel]
  | succ n ih =>
    rw [visitFuel,Nat.mul_add,Nat.mul_one]
    have hmain : b*visitFuel a b n ≤ 5*(n+1)*r^(n+1) := by
      calc
        _ ≤ b*(5*(n+1)*r^n) := Nat.mul_le_mul_left _ ih
        _ ≤ r*(5*(n+1)*r^n) := Nat.mul_le_mul_right _ hb
        _ = _ := by rw [pow_succ']; ac_rfl
    have hrpow : 0 < r^(n+1) := pow_pos hr _
    have hb' : b ≤ r^(n+1) := hb.trans (by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right _ (pow_pos hr _))
    have ha' : a^(n+1) ≤ r^(n+1) := Nat.pow_le_pow_left ha _
    have h3 : 3 ≤ 3*r^(n+1) := by simpa using Nat.mul_le_mul_left 3 hrpow
    calc
      _ ≤ 5*(n+1)*r^(n+1) + r^(n+1) + r^(n+1) + 3*r^(n+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmain hb') ha') h3
      _ = _ := by ring



/-- Emit a leaf input transfer. Registers 7 and 8 supply the input and
scratch addresses and register 10 contains the address of a supplied zero
cell. Registers 1 and 2 are the flag constants. -/
def selectorEmitLeaf : List EndStatement.Instr := selectorEmitFields [8,7,10,1,2,2]

def selectorLeafRecord (dst src zero : ℤ) : SelectorRecord := ⟨.add,dst,src,zero⟩

theorem selectorEmitLeaf_length : selectorEmitLeaf.length = 12 := by decide

theorem selectorEmitLeaf_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hdst : m 8 = BitVec.ofInt w dst) (hsrc : m 7 = BitVec.ofInt w src)
    (hz : m 10 = BitVec.ofInt w zero) :
    let P := before ++ selectorEmitLeaf ++ after
    ∃ result, EndStatement.exec P (t+12) before.length m =
        EndStatement.exec P t (before.length+12) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+6 ≤ x) → result x = m x := by
  let registers : List ℤ := [8,7,10,1,2,2]
  obtain ⟨he,hp',hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  refine ⟨_,he,hp',⟨?_,?_,?_,?_,?_,?_⟩,hframe⟩
  · simpa [registers,selectorLeafRecord,hdst] using hdata ⟨0,by decide⟩
  · simpa [registers,selectorLeafRecord,hsrc] using hdata ⟨1,by decide⟩
  · simpa [registers,selectorLeafRecord,hz] using hdata ⟨2,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hone] using hdata ⟨3,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hzero] using hdata ⟨4,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hzero] using hdata ⟨5,by decide⟩

theorem selectorLeafRecord_correct {w : ℕ} (m : ℤ → BitVec w) (dst src zero : ℤ)
    (hz : m zero = 0) :
    (selectorLeafRecord dst src zero).apply m = Function.update m dst (m src) := by
  simp [selectorLeafRecord,SelectorRecord.apply,hz]

/-- The fixed output-rank carry uses registers 10 and 11 for the low digit
and tail, 12 for low digit minus radix, and 14 for the full output rank.
Cell 13 stores minus the radix. -/
def selectorRankCarry (entry : ℕ) : List EndStatement.Instr :=
  [.add 14 14 1, .add 10 10 1, .add 12 12 1, .bltz 12 (entry+7),
    .add 10 2 2, .add 12 13 2, .add 11 11 1]

private theorem selectorCarryAdd_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (d l r : ℤ)
    (h : P.getD pc .reject = .add d l r) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (pc+1) (Function.update m d (m l+m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P fuel (pc+1) (fun x => if x = d then m l+m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorCarryJump_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (reg : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz reg target) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (if (m reg).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

theorem selectorRankCarry_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a head tail idx t : ℕ)
    (hw : 0 < w) (hh : head < a) (ha : (a : ℤ) ≤ (2 : ℤ)^(w-1))
    (hone : m 1 = 1) (hzero : m 2 = 0)
    (hhead : m 10 = BitVec.ofInt w head) (htail : m 11 = BitVec.ofInt w tail)
    (hgap : m 12 = BitVec.ofInt w ((head : ℤ)-a))
    (hreset : m 13 = BitVec.ofInt w (-(a : ℤ)))
    (hidx : m 14 = BitVec.ofInt w idx) :
    let entry := before.length
    let P := before ++ selectorRankCarry entry ++ after
    let steps := if head+1 < a then 4 else 7
    let rank := selectorNextRank a head tail
    ∃ result, EndStatement.exec P (t+steps) entry m =
        EndStatement.exec P t (entry+7) result ∧
      result 10 = BitVec.ofInt w rank.1 ∧ result 11 = BitVec.ofInt w rank.2 ∧
      result 12 = BitVec.ofInt w ((rank.1 : ℤ)-a) ∧
      result 14 = BitVec.ofInt w ((idx : ℤ)+1) ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 14 → result x = m x := by
  let entry := before.length
  let P := before ++ selectorRankCarry entry ++ after
  let s₁ := Function.update m 14 (m 14+m 1)
  let s₂ := Function.update s₁ 10 (s₁ 10+s₁ 1)
  let s₃ := Function.update s₂ 12 (s₂ 12+s₂ 1)
  let s₄ := Function.update s₃ 10 (s₃ 2+s₃ 2)
  let s₅ := Function.update s₄ 12 (s₄ 13+s₄ 2)
  let s₆ := Function.update s₅ 11 (s₅ 11+s₅ 1)
  have hlookup (j : ℕ) (hj : j < 7) :
      P.getD (entry+j) .reject = (selectorRankCarry entry).getD j .reject := by
    simp only [P,entry,List.getD,List.append_assoc,
      List.getElem?_append_right (by omega : before.length ≤ before.length+j),
      Nat.add_sub_cancel_left,List.getElem?_append_left (show j < (selectorRankCarry before.length).length from hj)]
  have h₀ : P.getD entry .reject = .add 14 14 1 := (hlookup 0 (by decide)).trans rfl
  have h₁ : P.getD (entry+1) .reject = .add 10 10 1 := (hlookup 1 (by decide)).trans rfl
  have h₂ : P.getD (entry+2) .reject = .add 12 12 1 := (hlookup 2 (by decide)).trans rfl
  have h₃ : P.getD (entry+3) .reject = .bltz 12 (entry+7) := (hlookup 3 (by decide)).trans rfl
  have h₄ : P.getD (entry+4) .reject = .add 10 2 2 := (hlookup 4 (by decide)).trans rfl
  have h₅ : P.getD (entry+5) .reject = .add 12 13 2 := (hlookup 5 (by decide)).trans rfl
  have h₆ : P.getD (entry+6) .reject = .add 11 11 1 := (hlookup 6 (by decide)).trans rfl
  have hgap' : s₃ 12 = BitVec.ofInt w ((head : ℤ)+1-a) := by
    simp [s₃,s₂,s₁,hgap,hone, BitVec.ofInt_add, show (head : ℤ)+1-a = ((head : ℤ)-a)+1 by omega]
  have hcurrent : (s₃ 12).toInt = ((head : ℤ)+1-a) := by
    rw [hgap',BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hcursor : s₃ 14 = BitVec.ofInt w ((idx : ℤ)+1) := by
    simp [s₃,s₂,s₁,hidx,hone,BitVec.ofInt_add]
  have hpre (t' : ℕ) :
      EndStatement.exec P (t'+3) entry m = EndStatement.exec P t' (entry+3) s₃ :=
    (selectorCarryAdd_at P entry (t'+2) m 14 14 1 h₀).trans
      ((selectorCarryAdd_at P (entry+1) (t'+1) s₁ 10 10 1 h₁).trans
        (selectorCarryAdd_at P (entry+2) t' s₂ 12 12 1 h₂))
  change ∃ result, EndStatement.exec P _ entry m = EndStatement.exec P t (entry+7) result ∧ _
  by_cases hwrap : head+1 < a
  · simp only [selectorNextRank,hwrap,ite_true]
    have hn : (s₃ 12).toInt < 0 := by rw [hcurrent]; omega
    have hj := selectorCarryJump_at P (entry+3) t s₃ 12 (entry+7) h₃
    rw [if_pos hn] at hj
    refine ⟨s₃,(hpre (t+1)).trans hj,?_,?_,?_,hcursor,?_⟩
    · simp [s₃,s₂,s₁,hhead,hone,Nat.cast_add,BitVec.ofInt_add]
    · simpa [s₃,s₂,s₁] using htail
    · simpa only [Nat.cast_add,Nat.cast_one] using hgap'
    · intro x hx₁ hx₂ hx₃ hx₄
      simp [s₃,s₂,s₁, Function.update_of_ne, hx₁,hx₃,hx₄]
  · simp only [selectorNextRank,hwrap,ite_false]
    have hn : ¬(s₃ 12).toInt < 0 := by rw [hcurrent]; omega
    have hj := selectorCarryJump_at P (entry+3) (t+3) s₃ 12 (entry+7) h₃
    rw [if_neg hn] at hj
    have hpost : EndStatement.exec P (t+3) (entry+4) s₃ = EndStatement.exec P t (entry+7) s₆ :=
      (selectorCarryAdd_at P (entry+4) (t+2) s₃ 10 2 2 h₄).trans
        ((selectorCarryAdd_at P (entry+5) (t+1) s₄ 12 13 2 h₅).trans
          (selectorCarryAdd_at P (entry+6) t s₅ 11 11 1 h₆))
    refine ⟨s₆,(hpre (t+4)).trans (hj.trans hpost),?_,?_,?_,?_,?_⟩
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,hzero]
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,htail,hone,Nat.cast_add,BitVec.ofInt_add]
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,hreset,hzero]
    · simpa [s₆,s₅,s₄] using hcursor
    · intro x hx₁ hx₂ hx₃ hx₄
      simp [s₆,s₅,s₄,s₃,s₂,s₁,Function.update_of_ne,hx₁,hx₂,hx₃,hx₄]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Six scalar cells encode a traversal continuation. Its depth, bases and
counter positions agree with the virtual traversal parameters. -/
def SelectorBuildTask.words : SelectorBuildTask → List ℕ
  | .visit n base ib stride => [0,n,base,ib,stride,0]
  | .children n base ib stride d => [1,n,base,ib,stride,d]
  | .outputs n base index head tail => [2,n,base,index,head,tail]

@[simp] theorem SelectorBuildTask.words_length (task : SelectorBuildTask) :
    task.words.length = 6 := by cases task <;> rfl


def selectorStackPush (src : ℤ) : List EndStatement.Instr :=
  [.store 20 src, .add 20 20 1]

def selectorStackPop (dst : ℤ) : List EndStatement.Instr :=
  [.sub 20 20 1, .load dst 20]

private theorem selectorStack_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

/-- Cell 20 is the cursor above the stack. Each store advances the cursor by
one cell and leaves the remaining memory available to other arenas. -/
theorem selectorStackPush_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (src p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 ≤ p) (hend : p+1 < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPush src ++ after
    let next := Function.update (Function.update m p (m src)) 20 (BitVec.ofInt w (p+1))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) next := by
  let P := before ++ selectorStackPush src ++ after
  let e := before.length
  have hi₀ : P.getD e .reject = .store 20 src :=
    (selectorStack_lookup before (selectorStackPush src) after 0 (by simp [selectorStackPush])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .add 20 20 1 :=
    (selectorStack_lookup before (selectorStackPush src) after 1 (by simp [selectorStackPush])).trans rfl
  have hpow : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hp' : (m 20).toInt = p := by rw [hptr,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  change EndStatement.exec P (t+2) e m = _
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, hi₀]
  change EndStatement.exec P (t+1) (e+1) (fun x => if x = (m 20).toInt then m src else m x) = _
  rw [EndStatement.exec, hi₁]
  change EndStatement.exec P t (e+2) (fun x => if x = 20 then
      (if (20 : ℤ) = (m 20).toInt then m src else m 20) +
      (if (1 : ℤ) = (m 20).toInt then m src else m 1)
    else if x = (m 20).toInt then m src else m x) = _
  simp only [hp',if_neg (by omega : (20:ℤ) ≠ p),
    if_neg (by omega : (1:ℤ) ≠ p)]
  have hinc : m 20 + m 1 = BitVec.ofInt w (p+1) := by
    rw [hptr,hone,BitVec.ofInt_add]
    rfl
  rw [hinc]
  congr 1
  funext x
  rw [Function.update_apply, Function.update_apply]

/-- Pop one word from immediately below the cursor into a caller register. -/
theorem selectorStackPop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (dst p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 < p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPop dst ++ after
    let next := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) dst (m (p-1))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) next := by
  let P := before ++ selectorStackPop dst ++ after
  let e := before.length
  have hi₀ : P.getD e .reject = .sub 20 20 1 :=
    (selectorStack_lookup before (selectorStackPop dst) after 0 (by simp [selectorStackPop])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .load dst 20 :=
    (selectorStack_lookup before (selectorStackPop dst) after 1 (by simp [selectorStackPop])).trans rfl
  have hpow : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hdec : m 20 - m 1 = BitVec.ofInt w (p-1) := by
    rw [hptr,hone,BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
    rfl
  let mid := Function.update m 20 (BitVec.ofInt w (p-1))
  have haddr : (mid 20).toInt = p-1 := by
    dsimp only [mid]
    rw [Function.update_self, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hslot : mid (p-1) = m (p-1) := Function.update_of_ne (by omega) _ _
  change EndStatement.exec P (t+2) e m = _
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, hi₀]
  change EndStatement.exec P (t+1) (e+1) (fun x => if x = 20 then m 20 - m 1 else m x) = _
  rw [hdec]
  simp only [← Function.update_apply (f := m) (a' := 20) (b := BitVec.ofInt w (p-1))]
  change EndStatement.exec P (t+1) (e+1) mid = _
  rw [EndStatement.exec,hi₁]
  change EndStatement.exec P t (e+2) (fun x => if x = dst then mid (mid 20).toInt else mid x) = _
  rw [haddr,hslot]
  congr 1
  funext x
  rw [Function.update_apply]

/-- A fresh child visit releases one unit of pending-stack capacity.
Expanding a visit into its two continuations releases one as well. -/
def SelectorBuildTask.stackRank : SelectorBuildTask → ℕ
  | .visit n .. => 2*n
  | .children n .. | .outputs n .. => 2*n+1

def selectorStackBudget (limit : ℕ) : List SelectorBuildTask → Prop
  | [] => True
  | task::rest => task.stackRank+rest.length ≤ limit ∧ selectorStackBudget limit rest

theorem selectorStackBudget_length {limit : ℕ} {tasks : List SelectorBuildTask}
    (h : selectorStackBudget limit tasks) : tasks.length ≤ limit+1 := by
  cases tasks with
  | nil => simp
  | cons task rest =>
    have ht := h.1
    simp only [List.length_cons]
    omega

theorem selectorStackBudget_step {a b limit : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (h : selectorStackBudget limit (task::rest)) :
    selectorStackBudget limit ((task.step weight).2 ++ rest) := by
  have hrank := h.1
  have hrest := h.2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => exact hrest
    | succ n =>
      simp only [SelectorBuildTask.stackRank] at hrank
      simp only [SelectorBuildTask.step,List.cons_append,List.nil_append,
        selectorStackBudget,SelectorBuildTask.stackRank,List.length_cons]
      exact ⟨by omega, by omega, hrest⟩
  | children n base ib stride digit =>
    simp only [SelectorBuildTask.step]
    split
    · simp only [SelectorBuildTask.stackRank] at hrank
      simp only [List.cons_append,List.nil_append,selectorStackBudget,
        SelectorBuildTask.stackRank,List.length_cons]
      exact ⟨by omega,hrank,hrest⟩
    · exact hrest
  | outputs n base i head tail =>
    simp only [SelectorBuildTask.step]
    split
    · split
      · exact ⟨hrank,hrest⟩
      · exact hrest
    · exact hrest

theorem selectorStackBudget_start (n base inputBase inputStride : ℕ) :
    selectorStackBudget (2*n) [.visit n base inputBase inputStride] := by
  simp [selectorStackBudget,SelectorBuildTask.stackRank]



def selectorStackDispatch (visit children : ℕ) : List EndStatement.Instr :=
  [.sub 28 22 1, .bltz 28 visit, .sub 28 28 1, .bltz 28 children]

private theorem selectorDispatchSub_at {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (d l r : ℤ) (h : P.getD pc .reject = .sub d l r) :
    EndStatement.exec P (t+1) pc m =
      EndStatement.exec P t (pc+1) (Function.update m d (m l-m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P t (pc+1) (fun x => if x = d then m l-m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorDispatchBranch_at {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (d : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz d target) :
    EndStatement.exec P (t+1) pc m =
      EndStatement.exec P t (if (m d).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

private theorem selectorStackSub_one {w : ℕ} (z : ℤ) :
    BitVec.ofInt w z - 1 = BitVec.ofInt w (z-1) := by
  rw [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  rfl

/-- Two sign tests distinguish visit, child and output continuations.
The fall-through address is the output handler. The only clobbered
register is 28. -/
theorem selectorStackDispatch_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (tag : Fin 3) (visit children t : ℕ)
    (hw : 3 ≤ w) (htag : m 22 = BitVec.ofInt w tag.val) (hone : m 1 = 1) :
    let P := before ++ selectorStackDispatch visit children ++ after
    let target := if tag.val = 0 then visit else if tag.val = 1 then children else before.length+4
    let steps := if tag.val = 0 then 2 else 4
    ∃ next, EndStatement.exec P (t+steps) before.length m = EndStatement.exec P t target next ∧
      ∀ x : ℤ, x ≠ 28 → next x = m x := by
  let P := before ++ selectorStackDispatch visit children ++ after
  let e := before.length
  let m₁ := Function.update m 28 (m 22-m 1)
  let m₂ := Function.update m₁ 28 (m₁ 28-m₁ 1)
  have hi₀ : P.getD e .reject = .sub 28 22 1 :=
    (selectorStack_lookup before _ after 0 (by simp [selectorStackDispatch])).trans rfl
  have hi₁ : P.getD (e+1) .reject = .bltz 28 visit :=
    (selectorStack_lookup before _ after 1 (by simp [selectorStackDispatch])).trans rfl
  have hi₂ : P.getD (e+2) .reject = .sub 28 28 1 :=
    (selectorStack_lookup before _ after 2 (by simp [selectorStackDispatch])).trans rfl
  have hi₃ : P.getD (e+3) .reject = .bltz 28 children :=
    (selectorStack_lookup before _ after 3 (by simp [selectorStackDispatch])).trans rfl
  have hpowNat := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ w-1 by omega)
  have hpow : (4 : ℤ) ≤ (2 : ℤ)^(w-1) := by exact_mod_cast hpowNat
  have ht := tag.isLt
  have hm₁ : m₁ 28 = BitVec.ofInt w ((tag.val : ℤ)-1) := by
    dsimp only [m₁]
    rw [Function.update_self,htag,hone,selectorStackSub_one]
  have hm₂ : m₂ 28 = BitVec.ofInt w ((tag.val : ℤ)-2) := by
    dsimp only [m₂]
    rw [Function.update_self,hm₁,show m₁ 1 = 1 by simp [m₁,hone],selectorStackSub_one,
      show (tag.val : ℤ)-1-1 = (tag.val : ℤ)-2 by omega]
  have hval₁ : (m₁ 28).toInt = (tag.val : ℤ)-1 := by
    rw [hm₁,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hval₂ : (m₂ 28).toInt = (tag.val : ℤ)-2 := by
    rw [hm₂,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  by_cases ht₀ : tag.val = 0
  · simp only [ht₀,ite_true]
    refine ⟨m₁,?_,fun x hx => Function.update_of_ne hx _ _⟩
    have hj := selectorDispatchBranch_at P (e+1) t m₁ 28 visit hi₁
    rw [if_pos (by rw [hval₁]; omega)] at hj
    exact (selectorDispatchSub_at P e (t+1) m 28 22 1 hi₀).trans hj
  · simp only [ht₀,ite_false]
    refine ⟨m₂,?_,?_⟩
    · have hj := selectorDispatchBranch_at P (e+1) (t+2) m₁ 28 visit hi₁
      rw [if_neg (by rw [hval₁]; omega)] at hj
      have hk := selectorDispatchBranch_at P (e+3) t m₂ 28 children hi₃
      simp only [hval₂,show ((tag.val : ℤ)-2 < 0) ↔ tag.val = 1 by omega] at hk
      exact (selectorDispatchSub_at P e (t+3) m 28 22 1 hi₀).trans
        (hj.trans ((selectorDispatchSub_at P (e+2) (t+1) m₁ 28 28 1 hi₂).trans hk))
    · intro x hx
      simp [m₂,m₁,Function.update_of_ne hx]


def selectorTraversalPending {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    ℕ → List SelectorBuildTask → List SelectorBuildTask
  | 0, tasks => tasks
  | _+1, [] => []
  | k+1, task::rest => selectorTraversalPending weight k ((task.step weight).2 ++ rest)




def selectorStackPushWords (regs : List ℤ) : List EndStatement.Instr :=
  regs.flatMap selectorStackPush

def selectorStackPopWords (regs : List ℤ) : List EndStatement.Instr :=
  regs.flatMap selectorStackPop

@[simp] theorem selectorStackPushWords_length (regs : List ℤ) :
    (selectorStackPushWords regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp [selectorStackPushWords,selectorStackPush,List.flatMap_cons,Nat.mul_succ,
      show (rs.flatMap selectorStackPush).length = 2*rs.length from ih, Nat.add_comm]
    omega

@[simp] theorem selectorStackPopWords_length (regs : List ℤ) :
    (selectorStackPopWords regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp [selectorStackPopWords,selectorStackPop,List.flatMap_cons,Nat.mul_succ,
      show (rs.flatMap selectorStackPop).length = 2*rs.length from ih, Nat.add_comm]
    omega

def selectorPushWordsState {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r::rs =>
    selectorPushWordsState (Function.update (Function.update m p (m r)) 20
      (BitVec.ofInt w (p+1))) (p+1) rs

def selectorPopWordsState {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) : List ℤ → ℤ → BitVec w
  | [] => m
  | r::rs =>
    selectorPopWordsState (Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r
      (m (p-1))) (p-1) rs

theorem selectorStackPushWords_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21 ≤ p) (hend : p+regs.length < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let P := before ++ selectorStackPushWords regs ++ after
    let next := selectorPushWordsState m p regs
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) next ∧
    next 20 = BitVec.ofInt w (p+regs.length) ∧
    (∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → next x = m x) := by
  induction regs generalizing before m p with
  | nil => exact ⟨rfl, by simpa [selectorPushWordsState] using hptr, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    let mid := Function.update (Function.update m p (m r)) 20 (BitVec.ofInt w (p+1))
    have hcast : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hcast] at hend
    have h := selectorStackPush_continue before (selectorStackPushWords rs ++ after)
      m r p (t+2*rs.length) hw hp (by omega) hptr hone
    have hmid : mid 20 = BitVec.ofInt w (p+1) := Function.update_self ..
    have hstay (x : ℤ) (h₁ : x ≠ 20) (h₂ : x ≠ p) : mid x = m x := by
      simp only [mid,Function.update_of_ne h₁,Function.update_of_ne h₂]
    obtain ⟨hr,hptr',hframe⟩ :=
      ih (before ++ selectorStackPush r) mid (p+1) (by omega) (by omega) hmid
        ((hstay 1 (by decide) (by omega)).trans hone)
    change _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simpa [selectorStackPushWords,List.flatMap_cons,selectorPushWordsState,List.append_assoc,
        Nat.mul_succ, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,selectorStackPush] using
        h.trans (show EndStatement.exec _ _ (before.length+2) mid = _ from
          by simpa [List.append_assoc,Nat.add_assoc,selectorStackPush,selectorStackPushWords,mid] using hr)
    · simpa [selectorPushWordsState, hcast, add_assoc,add_left_comm,add_comm] using hptr'
    · intro x hx ho
      rw [hcast] at ho
      change selectorPushWordsState mid (p+1) rs x = _
      rw [hframe x hx (by omega),hstay x hx (by omega)]

theorem selectorStackPopWords_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (regs : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 21+regs.length ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1) :
    let P := before ++ selectorStackPopWords regs ++ after
    let next := selectorPopWordsState m p regs
    EndStatement.exec P (t+2*regs.length) before.length m =
      EndStatement.exec P t (before.length+2*regs.length) next ∧
    next 20 = BitVec.ofInt w (p-regs.length) ∧
    (∀ x : ℤ, x ≠ 20 → x ∉ regs → next x = m x) := by
  induction regs generalizing before m p with
  | nil => exact ⟨rfl, by simpa [selectorPopWordsState] using hptr, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    have hcast : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hcast] at hp
    have h := selectorStackPop_continue before (selectorStackPopWords rs ++ after)
      m r p (t+2*rs.length) hw (by omega) hend hptr hone
    have hmid : mid 20 = BitVec.ofInt w (p-1) := by
      simp [mid,Function.update_of_ne (Ne.symm (hregs r List.mem_cons_self).1)]
    have hstay (x : ℤ) (h₁ : x ≠ 20) (h₂ : x ≠ r) : mid x = m x := by
      simp only [mid,Function.update_of_ne h₁,Function.update_of_ne h₂]
    obtain ⟨hr,hptr',hframe⟩ :=
      ih (before ++ selectorStackPop r) mid (p-1) (by omega) (by omega) hmid
        ((hstay 1 (by decide) (Ne.symm (hregs r List.mem_cons_self).2)).trans hone)
        (fun x hx => hregs x (List.mem_cons_of_mem _ hx))
    change _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simpa [selectorStackPopWords,List.flatMap_cons,selectorPopWordsState,List.append_assoc,
        Nat.mul_succ, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,selectorStackPop] using
        h.trans (show EndStatement.exec _ _ (before.length+2) mid = _ from
          by simpa [List.append_assoc,Nat.add_assoc,selectorStackPop,selectorStackPopWords,mid] using hr)
    · have he : p-1-(rs.length:ℤ) = p-((r::rs).length:ℤ) := by rw [hcast]; omega
      simpa only [selectorPopWordsState,he] using hptr'
    · intro x hx ho
      change selectorPopWordsState mid (p-1) rs x = _
      rw [hframe x hx (by simp_all),hstay x hx (by simp_all)]


def selectorStackTaskRegs : List ℤ := [22,23,24,25,26,27]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Arithmetic on fixed registers used to prepare emitter and stack fields. -/
inductive SelectorRegisterOp
  | add (dst left right : ℤ)
  | mul (dst left right : ℤ)
  | sub (dst left right : ℤ)
  | load (dst address : ℤ)

namespace SelectorRegisterOp

def instr : SelectorRegisterOp → EndStatement.Instr
  | .add d l r => .add d l r
  | .mul d l r => .mul d l r
  | .sub d l r => .sub d l r
  | .load d r => .load d r

def apply {w : ℕ} (m : ℤ → BitVec w) : SelectorRegisterOp → ℤ → BitVec w
  | .add d l r => Function.update m d (m l+m r)
  | .mul d l r => Function.update m d (m l*m r)
  | .sub d l r => Function.update m d (m l-m r)
  | .load d r => Function.update m d (m (m r).toInt)

theorem run_continue {w : ℕ} (pre post : List EndStatement.Instr)
    (ops : List SelectorRegisterOp) (m : ℤ → BitVec w) (t : ℕ) :
    let P := pre ++ ops.map instr ++ post
    EndStatement.exec P (t+ops.length) pre.length m =
      EndStatement.exec P t (pre.length+ops.length) (ops.foldl apply m) := by
  induction ops generalizing pre m with
  | nil => simp
  | cons op ops ih =>
    let P := pre ++ (op::ops).map instr ++ post
    have hlookup : P.getD pre.length .reject = op.instr := by
      simp [P,List.getD,List.append_assoc]
    change EndStatement.exec P (t+(op::ops).length) pre.length m =
      EndStatement.exec P t (pre.length+(op::ops).length) ((op::ops).foldl apply m)
    have hfirst : EndStatement.exec P (t+(op::ops).length) pre.length m =
        EndStatement.exec P (t+ops.length) (pre.length+1) (op.apply m) := by
      cases op
      all_goals
        simp only [List.length_cons,← Nat.add_assoc,EndStatement.exec,hlookup,instr,apply]
        congr 1
        funext x
        rw [Function.update_apply]
    rw [hfirst]
    simpa [P,List.append_assoc, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih (pre++[op.instr]) (op.apply m)

end SelectorRegisterOp

/-- The leaf handler takes base and input addresses directly from the visit frame. -/
def selectorPrepareLeaf : List SelectorRegisterOp := [.add 8 24 2, .add 7 25 2, .add 10 35 2]

theorem selectorPrepareLeaf_regs {w : ℕ} (m : ℤ → BitVec w) (hzero : m 2 = 0) :
    let q := selectorPrepareLeaf.foldl SelectorRegisterOp.apply m
    q 8 = m 24 ∧ q 7 = m 25 ∧ q 10 = m 35 ∧
    (∀ x : ℤ, x ≠ 8 → x ≠ 7 → x ≠ 10 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hzero]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareLeaf,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

/-- Read the depth-indexed space and offset from a two-column table, with
registers 31 and 32 holding the table bases. -/
def selectorPrepareDepth : List SelectorRegisterOp :=
  [.add 28 31 23, .load 29 28, .add 28 32 23, .load 30 28]

theorem selectorPrepareDepth_regs {w : ℕ} (a b n : ℕ) (spaceTable offsetTable : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w)
    (hs : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (ho : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hn : m 23 = BitVec.ofInt w n)
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n)) :
    let q := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
    q 29 = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    q 30 = BitVec.ofInt w (selectorTraceOffset a b n) ∧
    (∀ x : ℤ, x ≠ 28 → x ≠ 29 → x ≠ 30 → q x = m x) := by
  have hp : 0 ≤ (2:ℤ)^(w-1) := by positivity
  have eSpace : (BitVec.ofInt w spaceTable + BitVec.ofInt w n).toInt = spaceTable+n := by
    rw [← BitVec.ofInt_add, BitVec.toInt_ofInt_eq_self hw (by omega) hs.2]
  have eOffset : (BitVec.ofInt w offsetTable + BitVec.ofInt w n).toInt = offsetTable+n := by
    rw [← BitVec.ofInt_add, BitVec.toInt_ofInt_eq_self hw (by omega) ho.2]
  have hSafeS : spaceTable+n ≠ 28 := by
    omega
  have hSafeO : offsetTable+n ≠ 28 ∧ offsetTable+n ≠ 29 := by
    omega
  change _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,-BitVec.ofInt_natCast,-BitVec.toInt_add,
      hst,hn,eSpace,hSafeS,hspace]
  · simp [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,-BitVec.ofInt_natCast,-BitVec.toInt_add,
      hst,hot,hn,eOffset,hSafeO.1,hSafeO.2,hoffset]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareDepth,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

/-- Child frame arithmetic leaves the parent continuation registers live
and computes the visit payload in registers 36 through 38. -/
def selectorPrepareChild : List SelectorRegisterOp :=
  [.mul 36 27 29, .add 36 24 36, .mul 37 26 27, .add 37 25 37, .mul 38 26 33]

/-- Dot fields for the first child, destination and coefficient row. -/
def selectorPrepareOutput : List SelectorRegisterOp :=
  [.sub 3 2 33, .mul 6 26 33, .add 6 34 6, .add 7 24 30, .add 7 7 27,
    .mul 8 33 29, .add 8 24 8, .add 8 8 25, .add 9 29 2]


theorem selectorPrepareChild_regs {w : ℕ} (m : ℤ → BitVec w)
    (a b n base ib stride d : ℕ) (hd : d < b)
    (hbase : m 24 = BitVec.ofInt w base) (hib : m 25 = BitVec.ofInt w ib)
    (hstride : m 26 = BitVec.ofInt w stride) (hdigit : m 27 = BitVec.ofInt w d)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n)) (hb : m 33 = BitVec.ofInt w b) :
    let q := selectorPrepareChild.foldl SelectorRegisterOp.apply m
    q 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) ∧
    q 37 = BitVec.ofInt w (ib+stride*d : ℕ) ∧ q 38 = BitVec.ofInt w (stride*b : ℕ) ∧
    (∀ x : ℤ, x ≠ 36 → x ≠ 37 → x ≠ 38 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hbase,hdigit,hspace,
      selectorTraceChildBase, -BitVec.ofInt_natCast,← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hib,hstride,hdigit,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  · simp [selectorPrepareChild,SelectorRegisterOp.apply,hstride,hb,
      -BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · intro x hx₁ hx₂ hx₃
    simp [selectorPrepareChild,SelectorRegisterOp.apply,hx₁,hx₂,hx₃]

theorem selectorPrepareOutput_regs {w : ℕ} (m : ℤ → BitVec w)
    (a b n base index head tail : ℕ) (coeff : ℤ) (hi : index < a^(n+1))
    (hzero : m 2 = 0) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m 30 = BitVec.ofInt w (selectorTraceOffset a b n))
    (hb : m 33 = BitVec.ofInt w b) (hcoeff : m 34 = BitVec.ofInt w coeff) :
    let q := selectorPrepareOutput.foldl SelectorRegisterOp.apply m
    q 3 = BitVec.ofInt w (-(b:ℤ)) ∧ q 6 = BitVec.ofInt w (coeff+head*b) ∧
    q 7 = BitVec.ofInt w (base+selectorTraceOffset a b n+tail : ℕ) ∧
    q 8 = BitVec.ofInt w (selectorTraceAddress a b (n+1) base ⟨index,hi⟩) ∧
    q 9 = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    (∀ x : ℤ, x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → q x = m x) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hzero,hb,BitVec.ofInt_neg]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hhead,hb,hcoeff,
      ← BitVec.ofInt_mul, -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hbase,hoffset,htail,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hspace,hb,hbase,hindex,
      selectorTraceAddress,selectorTraceOffset, ← BitVec.ofInt_mul, -BitVec.ofInt_natCast,← BitVec.ofInt_add]
  · simp [selectorPrepareOutput,SelectorRegisterOp.apply,hspace,hzero]
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅
    simp [selectorPrepareOutput,SelectorRegisterOp.apply,hx₁,hx₂,hx₃,hx₄,hx₅]


def selectorVisitLeafHandler : List EndStatement.Instr :=
  selectorPrepareLeaf.map SelectorRegisterOp.instr ++ selectorEmitLeaf

theorem selectorVisitLeafHandler_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    let P := before ++ selectorVisitLeafHandler ++ after
    ∃ result, EndStatement.exec P (t+15) before.length m =
        EndStatement.exec P t (before.length+15) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  let mid := selectorPrepareLeaf.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareLeaf.map SelectorRegisterOp.instr
  obtain ⟨hd,hs,hz',hframe⟩ := selectorPrepareLeaf_regs m hzero
  have hmid (x : ℤ) (hx : x ≠ 8) (hy : x ≠ 7) (hz : x ≠ 10) :
      mid x = m x := hframe x hx hy hz
  obtain ⟨result,he,hptr',hloaded,hf⟩ :=
    selectorEmitLeaf_continue pre after mid p dst src zero t hw hp hend
      ((hmid 0 (by decide) (by decide) (by decide)).trans hptr)
      ((hmid 1 (by decide) (by decide) (by decide)).trans hone)
      ((hmid 2 (by decide) (by decide) (by decide)).trans hzero)
      (hd.trans hdst) (hs.trans hsrc) (hz'.trans hz)
  refine ⟨result,?_,hptr',hloaded,?_⟩
  · let P := before ++ selectorVisitLeafHandler ++ after
    have hpre : pre.length = before.length+3 := by simp [pre,selectorPrepareLeaf]
    have hrun : EndStatement.exec P (t+15) before.length m =
        EndStatement.exec P (t+12) pre.length mid := by
      simpa [P,selectorVisitLeafHandler,List.append_assoc,hpre,mid,
        show selectorPrepareLeaf.length = 3 from rfl] using
        SelectorRegisterOp.run_continue before (selectorEmitLeaf ++ after) selectorPrepareLeaf m (t+12)
    have he' : EndStatement.exec P (t+12) pre.length mid =
        EndStatement.exec P t (before.length+15) result := by
      simpa [P,selectorVisitLeafHandler,pre,List.append_assoc,Nat.add_assoc,
        show selectorPrepareLeaf.length = 3 from rfl] using he
    exact hrun.trans he'
  · intro x h0 h7 h8 h10 hout
    exact (hf x h0 hout).trans (hframe x h8 h7 h10)

def selectorOutputHandler (entry : ℕ) : List EndStatement.Instr :=
  selectorPrepareOutput.map SelectorRegisterOp.instr ++ selectorEmitDotProgram (entry+9)

theorem selectorOutputHandler_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base index head tail : ℕ) (p temp coeff : ℤ) (t : ℕ)
    (hi : index < a^(n+1))
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (hbase : m 24 = BitVec.ofInt w base) (hindex : m 25 = BitVec.ofInt w index)
    (hhead : m 26 = BitVec.ofInt w head) (htail : m 27 = BitVec.ofInt w tail)
    (hspace : m 29 = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m 30 = BitVec.ofInt w (selectorTraceOffset a b n))
    (hb : m 33 = BitVec.ofInt w b) (hcoeff : m 34 = BitVec.ofInt w coeff) :
    let P := before ++ selectorOutputHandler before.length ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ result, EndStatement.exec P (t+(29*b+23)) before.length m =
        EndStatement.exec P t (before.length+51) result ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val)
          (src+i.val*selectorTraceSpace a b n) dst)) ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x := by
  let mid := selectorPrepareOutput.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareOutput.map SelectorRegisterOp.instr
  have hpre : pre.length = before.length+9 := by simp [pre,selectorPrepareOutput]
  obtain ⟨hcnt,hrow,hsrc,hdst,hstride,hframe⟩ :=
    selectorPrepareOutput_regs m a b n base index head tail coeff hi
      hzero hbase hindex hhead htail hspace hoffset hb hcoeff
  have hmid (x : ℤ) (hx : x ≠ 3) (hy : x ≠ 6) (hz : x ≠ 7)
      (hx' : x ≠ 8) (hy' : x ≠ 9) : mid x = m x := hframe x hx hy hz hx' hy'
  obtain ⟨result,he,hptr',hstop,hclear,hterms,hf⟩ :=
    selectorEmitDotProgram_continue pre after mid b p temp (coeff+head*b)
      (base+selectorTraceOffset a b n+tail : ℕ) (selectorTraceAddress a b (n+1) base ⟨index,hi⟩)
      (selectorTraceSpace a b n) t hw hp hend
      ((hmid 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
      ((hmid 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((hmid 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
      hcnt (by rw [hmid 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hjump)
      ((hmid 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans htemp)
      hrow hsrc hdst hstride
  refine ⟨result,?_,hptr',hclear,hterms,?_⟩
  · let P := before ++ selectorOutputHandler before.length ++ after
    have hrun : EndStatement.exec P (t+(29*b+23)) before.length m =
        EndStatement.exec P (t+(29*b+14)) pre.length mid := by
      simpa [P,selectorOutputHandler,List.append_assoc,Nat.add_assoc,hpre,mid,
        show selectorPrepareOutput.length = 9 from rfl] using
        SelectorRegisterOp.run_continue before (selectorEmitDotProgram (before.length+9) ++ after)
          selectorPrepareOutput m (t+(29*b+14))
    have he' : EndStatement.exec P (t+(29*b+14)) pre.length mid =
        EndStatement.exec P t (before.length+51) result := by
      rw [hpre] at he ⊢
      simpa [P,selectorOutputHandler,pre,List.append_assoc,Nat.add_assoc,
        show selectorPrepareOutput.length = 9 from rfl] using he
    exact hrun.trans he'
  · intro x h0 h3 h6 h7 h8 h9 hout
    exact (hf x h0 h3 h6 h7 hout).trans (hframe x h3 h6 h7 h8 h9)


def selectorTaskGuard (left right : ℤ) (yes : ℕ) : List EndStatement.Instr :=
  [.sub 28 left right, .bltz 28 yes]

/-- The same checked signed comparison serves the depth, digit and output
bounds. The signed-fit premise applies only to the difference. -/
theorem selectorTaskGuard_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (left right l r : ℤ) (yes t : ℕ)
    (hw : 0 < w) (hlo : -((2:ℤ)^(w-1)) ≤ l-r) (hhi : l-r < (2:ℤ)^(w-1))
    (hl : m left = BitVec.ofInt w l) (hr : m right = BitVec.ofInt w r) :
    let P := before ++ selectorTaskGuard left right yes ++ after
    let next := Function.update m 28 (BitVec.ofInt w (l-r))
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (if l < r then yes else before.length+2) next := by
  let pre := before ++ [EndStatement.Instr.sub 28 left right]
  let P := before ++ selectorTaskGuard left right yes ++ after
  let next := Function.update m 28 (BitVec.ofInt w (l-r))
  have hv : m left-m right = BitVec.ofInt w (l-r) := by
    rw [hl,hr,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
  have hfirst : EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P (t+1) pre.length next := by
    simpa [pre,P,next,selectorTaskGuard,SelectorRegisterOp.instr,SelectorRegisterOp.apply,hv,
      List.append_assoc] using
      SelectorRegisterOp.run_continue before (.bltz 28 yes :: after) [.sub 28 left right] m (t+1)
  have hat : P.getD pre.length .reject = .bltz 28 yes := by
    have hp : P = pre ++ .bltz 28 yes :: after := by simp [P,pre,selectorTaskGuard,List.append_assoc]
    simp [hp,List.getD]
  have hd : (next 28).toInt = l-r := by
    dsimp only [next]
    rw [Function.update_self,BitVec.toInt_ofInt_eq_self hw hlo hhi]
  change EndStatement.exec P (t+2) before.length m = _
  rw [hfirst,EndStatement.exec,hat]
  change EndStatement.exec P t (if (next 28).toInt < 0 then yes else pre.length+1) next = _
  rw [hd]
  simp [sub_neg,pre,Nat.add_assoc,P,next,List.append_assoc]

def selectorPrepareCarry : List SelectorRegisterOp :=
  [.add 10 26 2, .add 11 27 2, .sub 12 26 39, .sub 13 2 39, .add 14 25 2]

theorem selectorPrepareCarry_regs {w : ℕ} (m : ℤ → BitVec w) (a index head tail : ℕ)
    (hzero : m 2 = 0) (ha : m 39 = BitVec.ofInt w a)
    (hidx : m 25 = BitVec.ofInt w index) (hh : m 26 = BitVec.ofInt w head)
    (ht : m 27 = BitVec.ofInt w tail) :
    let q := selectorPrepareCarry.foldl SelectorRegisterOp.apply m
    q 10 = BitVec.ofInt w head ∧ q 11 = BitVec.ofInt w tail ∧
    q 12 = BitVec.ofInt w ((head:ℤ)-a) ∧ q 13 = BitVec.ofInt w (-(a:ℤ)) ∧
    q 14 = BitVec.ofInt w index ∧
    ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → q x = m x := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hh,hzero]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,ht,hzero]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hh,ha,-BitVec.ofInt_natCast,
      BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_neg,BitVec.ofInt_add]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hzero,ha,BitVec.ofInt_neg]
  · simp [selectorPrepareCarry,SelectorRegisterOp.apply,hidx,hzero]
  · intro x h₁ h₂ h₃ h₄ h₅
    simp [selectorPrepareCarry,SelectorRegisterOp.apply,h₁,h₂,h₃,h₄,h₅]

def selectorCommitCarry : List SelectorRegisterOp := [.add 25 14 2, .add 26 10 2, .add 27 11 2]

theorem selectorCommitCarry_regs {w : ℕ} (m : ℤ → BitVec w) (hzero : m 2 = 0) :
    let q := selectorCommitCarry.foldl SelectorRegisterOp.apply m
    q 25 = m 14 ∧ q 26 = m 10 ∧ q 27 = m 11 ∧
    ∀ x : ℤ, x ≠ 25 → x ≠ 26 → x ≠ 27 → q x = m x := by
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · simp [selectorCommitCarry,SelectorRegisterOp.apply,hzero]
  · intro x h₁ h₂ h₃
    simp [selectorCommitCarry,SelectorRegisterOp.apply,h₁,h₂,h₃]


def selectorOutputAdvance (entry : ℕ) : List EndStatement.Instr :=
  selectorPrepareCarry.map SelectorRegisterOp.instr ++ selectorRankCarry (entry+5) ++
    selectorCommitCarry.map SelectorRegisterOp.instr

/-- Advance the output continuation in its stack registers, with a fixed
sequence of code and an input-dependent sign branch. -/
theorem selectorOutputAdvance_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a index head tail t : ℕ)
    (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hhead : head < a)
    (hone : m 1 = 1) (hzero : m 2 = 0) (ha : m 39 = BitVec.ofInt w a)
    (hidx : m 25 = BitVec.ofInt w index) (hh : m 26 = BitVec.ofInt w head)
    (ht : m 27 = BitVec.ofInt w tail) :
    let P := before ++ selectorOutputAdvance before.length ++ after
    let steps := if head+1 < a then 4 else 7
    let rank := selectorNextRank a head tail
    ∃ result, EndStatement.exec P (t+(8+steps)) before.length m =
        EndStatement.exec P t (before.length+15) result ∧
      result 25 = BitVec.ofInt w ((index:ℤ)+1) ∧ result 26 = BitVec.ofInt w rank.1 ∧
      result 27 = BitVec.ofInt w rank.2 ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        x ≠ 25 → x ≠ 26 → x ≠ 27 → result x = m x := by
  let mid := selectorPrepareCarry.foldl SelectorRegisterOp.apply m
  let pre := before ++ selectorPrepareCarry.map SelectorRegisterOp.instr
  let post := selectorCommitCarry.map SelectorRegisterOp.instr ++ after
  let pre' := pre ++ selectorRankCarry pre.length
  let P := before ++ selectorOutputAdvance before.length ++ after
  let steps := if head+1 < a then 4 else 7
  have hpre : pre.length = before.length+5 := by simp [pre,selectorPrepareCarry]
  have hpre' : pre'.length = before.length+12 := by simp [pre',hpre,selectorRankCarry]
  obtain ⟨rh,rt,rg,rr,ri,hframe⟩ := selectorPrepareCarry_regs m a index head tail hzero ha hidx hh ht
  have hkeep (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) : mid x = m x := hframe x hx₁ hx₂ hx₃ hx₄ hx₅
  obtain ⟨s,he,sh,st,_,si,hf⟩ :=
    selectorRankCarry_continue pre post mid a head tail index (t+3) hw hhead ha'
      ((hkeep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((hkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
      rh rt rg rr ri
  have szero : s 2 = 0 := (hf 2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
  obtain ⟨ci,ch,ct,hcf⟩ := selectorCommitCarry_regs s szero
  let result := selectorCommitCarry.foldl SelectorRegisterOp.apply s
  refine ⟨result,?_,ci.trans si,ch.trans sh,ct.trans st,?_⟩
  · have hrun : EndStatement.exec P (t+(8+steps)) before.length m =
        EndStatement.exec P (t+3+steps) pre.length mid := by
      have h := SelectorRegisterOp.run_continue before (selectorRankCarry (before.length+5) ++ post)
        selectorPrepareCarry m (t+3+steps)
      have htime : t+3+steps+5 = t+(8+steps) := by omega
      simpa [P,hpre,post,selectorOutputAdvance,List.append_assoc,mid,htime,
        show selectorPrepareCarry.length = 5 from rfl] using h
    have hcarry : EndStatement.exec P (t+3+steps) pre.length mid =
        EndStatement.exec P (t+3) pre'.length s := by
      have hprog : pre ++ selectorRankCarry pre.length ++ post = P := by
        simp [P,pre,post,hpre,selectorOutputAdvance,List.append_assoc]
      have hpc : pre.length+7 = pre'.length := by rw [hpre,hpre']
      simpa only [hprog,hpc,steps] using he
    have hfinish : EndStatement.exec P (t+3) pre'.length s =
        EndStatement.exec P t (before.length+15) result := by
      have hprog : pre' ++ selectorCommitCarry.map SelectorRegisterOp.instr ++ after = P := by
        simp [P,pre',pre,hpre,selectorOutputAdvance,List.append_assoc]
      simpa [hprog,hpre',Nat.add_assoc,result,show selectorCommitCarry.length = 3 from rfl] using
        SelectorRegisterOp.run_continue pre' after selectorCommitCarry s t
    exact hrun.trans (hcarry.trans hfinish)
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
    exact (hcf x hx₆ hx₇ hx₈).trans ((hf x hx₁ hx₂ hx₃ hx₅).trans
      (hframe x hx₁ hx₂ hx₃ hx₄ hx₅))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private def selectorDriverBranch (target : ℕ) : List EndStatement.Instr :=
  [.bltz 4 target]

private def selectorDriverRegs (ops : List SelectorRegisterOp) : List EndStatement.Instr :=
  ops.map SelectorRegisterOp.instr

private def selectorPowerOps : List SelectorRegisterOp := [.add 28 42 23, .load 43 28]

private def selectorDriverPowerRead : List EndStatement.Instr :=
  selectorDriverRegs selectorPowerOps

private def selectorEnterRegs : List ℤ := [41,23,24,2,2,2,1,23,24,25,26,2]

private def selectorEnterOps : List SelectorRegisterOp := [.sub 23 23 1]

private def selectorDriverEnter : List EndStatement.Instr :=
  selectorDriverRegs selectorEnterOps ++ selectorStackPushWords selectorEnterRegs

private def selectorChildRegs : List ℤ := [22,23,24,25,26,27,2,23,36,37,38,2]

private def selectorChildOps : List SelectorRegisterOp :=
  selectorPrepareDepth ++ selectorPrepareChild ++ [.add 27 27 1]

private def selectorDriverChild : List EndStatement.Instr :=
  selectorDriverRegs selectorChildOps ++ selectorStackPushWords selectorChildRegs

private def selectorDriverOutputLive (entry : ℕ) : List EndStatement.Instr :=
  [selectorDriverRegs selectorPrepareDepth, selectorOutputHandler (entry+28),
   selectorOutputAdvance (entry+79), selectorStackPushWords selectorStackTaskRegs,
   selectorDriverBranch entry].flatten

private def selectorDriverOutputCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorDriverPowerRead, selectorTaskGuard 25 43 (entry+24), selectorDriverBranch entry,
   selectorDriverOutputLive entry].flatten

private def selectorDriverVisitCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 23 1 (entry+135), selectorDriverEnter, selectorDriverBranch entry,
   selectorVisitLeafHandler, selectorDriverBranch entry].flatten

private def selectorDriverChildCode (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 27 33 (entry+154), selectorDriverBranch entry,
   selectorDriverChild, selectorDriverBranch entry].flatten

private def selectorDriverHandlers (entry : ℕ) : List EndStatement.Instr :=
  selectorDriverOutputCode entry ++ selectorDriverVisitCode entry ++ selectorDriverChildCode entry

private def selectorDriverBody (entry : ℕ) : List EndStatement.Instr :=
  selectorStackPopWords selectorStackTaskRegs.reverse ++ selectorStackDispatch (entry+107) (entry+151) ++
    selectorDriverHandlers entry

/-- Main fixed loop for the selector transformation.
The constant in register 4 is negative, registers 1 and 2 are one and zero,
and register 41 holds the output-task tag two. Register 21 contains the
stack base and register 42 contains the base of the output-count table,
with row n holding the number of outputs at depth n+1. -/
def selectorTraversalDriver (entry : ℕ) : List EndStatement.Instr :=
  selectorTaskGuard 21 20 (entry+3) ++ selectorDriverBranch (entry+189) ++ selectorDriverBody entry

theorem selectorTraversalDriver_length (entry : ℕ) :
    (selectorTraversalDriver entry).length = 189 := by
  simp only [selectorTraversalDriver,selectorDriverBody,selectorDriverHandlers,selectorDriverOutputCode,selectorDriverOutputLive,selectorDriverVisitCode,selectorDriverChildCode,selectorDriverBranch,selectorDriverRegs,selectorDriverPowerRead,selectorPowerOps,
    selectorDriverEnter,selectorDriverChild,selectorEnterRegs,selectorEnterOps,selectorChildRegs,selectorChildOps,selectorPrepareDepth,selectorPrepareChild,
    selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,selectorStackDispatch,
    selectorTaskGuard,selectorStackTaskRegs,selectorOutputHandler,selectorPrepareOutput,
    selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,
    selectorEmitDotProgram_length,List.flatten_cons,List.flatten_nil,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_reverse,selectorStackPushWords_length,selectorStackPopWords_length]

private theorem selectorPopWordsState_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have hr : x ≠ r := fun h => hn (List.mem_cons.mpr (Or.inl h))
    have hs : x ∉ rs := fun h => hn (List.mem_cons_of_mem r h)
    rw [selectorPopWordsState,ih _ _ hs,Function.update_of_ne hr,Function.update_of_ne hx]

/-- Reverse position order is used by a pop. No stack address can alias
the register being written or the pointer. -/
theorem selectorPopWordsState_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 44 ∧ r ≠ 20) (hp : 44+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr : r < 44 := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorPopWordsState_frame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
      exact Function.update_self ..
    · rw [hlen] at hp
      change selectorPopWordsState mid (p-1) rs (rs.get j) = m _
      rw [ih mid (p-1) j hn'.2 hreg' (by omega)]
      have hj : (j.val:ℤ) < rs.length := by exact_mod_cast j.isLt
      have hv : mid (p-1-1-↑j.val) = m (p-1-1-↑j.val) := by
        simp only [mid,Function.update_of_ne (by omega : p-1-1-↑j.val ≠ r),
          Function.update_of_ne (by omega : p-1-1-↑j.val ≠ 20)]
      rw [hv]
      congr 1
      change p-1-1-(j.val:ℤ) = p-1-((j.val+1:ℕ):ℤ)
      push_cast
      omega


private theorem selectorPushWordsState_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (h : x < p ∨ p+regs.length ≤ x) :
    selectorPushWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    rw [hlen] at h
    rw [selectorPushWordsState, ih _ _ (by omega), Function.update_of_ne hx,
      Function.update_of_ne (by omega : x ≠ p)]

/-- Push stores the original contents of every source register in increasing
position order. The register bank lies below the entire stack interval. -/
theorem selectorPushWordsState_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length)
    (hreg : ∀ r ∈ regs, r < 44 ∧ r ≠ 20) (hp : 44 ≤ p) :
    selectorPushWordsState m p regs (p+j.val) = m (regs.get j) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    let mid := Function.update (Function.update m p (m r)) 20 (BitVec.ofInt w (p+1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPushWordsState mid (p+1) rs (p+0) = m r
      rw [add_zero,selectorPushWordsState_frame mid _ p rs (by omega) (Or.inl (by omega))]
      exact (Function.update_of_ne (by omega : p ≠ 20) ..).trans (Function.update_self ..)
    · have he : p+((j.val+1:ℕ):ℤ) = (p+1)+(j.val:ℤ) := by push_cast; omega
      change selectorPushWordsState mid (p+1) rs (p+((j.val+1:ℕ):ℤ)) = m (rs.get j)
      rw [he,ih mid (p+1) j hreg' (by omega)]
      obtain ⟨hr,hr'⟩ := hreg' _ (List.get_mem rs j)
      simp only [mid,Function.update_of_ne hr',Function.update_of_ne (by omega : rs.get j ≠ p)]


/-- Empty stack termination takes three instructions and changes only the
comparison scratch register. -/
theorem selectorTraversalDriver_empty {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hbase : m 21 = BitVec.ofInt w p) (hptr : m 20 = BitVec.ofInt w p)
    (hjump : (m 4).toInt < 0) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) (Function.update m 28 0) := by
  let P := before ++ selectorTraversalDriver before.length ++ after
  let pre := before ++ selectorTaskGuard 21 20 (before.length+3)
  let mid := Function.update m 28 (0 : BitVec w)
  have hpre : pre.length = before.length+2 := by simp [pre,selectorTaskGuard]
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hguard : EndStatement.exec P (t+3) before.length m = EndStatement.exec P (t+1) pre.length mid := by
    simpa [P,selectorTraversalDriver,List.append_assoc,mid,hpre] using
      selectorTaskGuard_continue before
        (selectorDriverBranch (before.length+189) ++ selectorDriverBody before.length ++ after)
        m 21 20 p p (before.length+3) (t+1) hw (by rw [sub_self]; omega)
        (by rwa [sub_self]) hbase hptr
  have hat : P.getD pre.length .reject = .bltz 4 (before.length+189) := by
    have hp : P = pre ++ .bltz 4 (before.length+189) :: (selectorDriverBody before.length ++ after) := by
      simp [P,pre,selectorTraversalDriver,selectorDriverBranch,List.append_assoc]
    simp [hp,List.getD]
  have hmid : (mid 4).toInt < 0 := by
    simpa [mid] using hjump
  change EndStatement.exec P (t+3) before.length m = _
  rw [hguard,EndStatement.exec,hat]
  change EndStatement.exec P t (if (mid 4).toInt < 0 then before.length+189 else pre.length+1) mid = _
  simp only [hmid,ite_true]
  rfl


/-- A live dispatch pops a record, retaining the popped fields in the task
registers and jumping to the corresponding fixed handler. -/
theorem selectorTraversalDriver_fetch {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (s p : ℤ) (tag : Fin 3) (t : ℕ)
    (hw : 3 ≤ w) (hbase : 44 ≤ s) (hdepth : s+6 ≤ p)
    (hfit : p < (2:ℤ)^(w-1)) (h₁ : m 1 = 1)
    (hs : m 21 = BitVec.ofInt w s) (hp : m 20 = BitVec.ofInt w p)
    (htag : m (p-6) = BitVec.ofInt w tag.val) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let target := if tag.val = 0 then before.length+107
      else if tag.val = 1 then before.length+151 else before.length+19
    let cost := if tag.val = 0 then 16 else 18
    ∃ next, EndStatement.exec P (t+cost) before.length m = EndStatement.exec P t target next ∧
      next 20 = BitVec.ofInt w (p-6) ∧
      (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let flags := selectorTaskGuard 21 20 (e+3) ++ selectorDriverBranch (e+189)
  let regs := selectorStackTaskRegs.reverse
  let pop := selectorStackPopWords regs
  let dispatch := selectorStackDispatch (e+107) (e+151)
  let prePop := before ++ flags
  let preDispatch := prePop ++ pop
  let post := selectorDriverHandlers e ++ after
  let cost := if tag.val = 0 then 2 else 4
  let mid := Function.update m 28 (BitVec.ofInt w (s-p))
  let popped := selectorPopWordsState mid p regs
  have he₁ : prePop.length = e+3 := by simp [prePop,flags,e,selectorTaskGuard,selectorDriverBranch]
  have hlen : regs.length = 6 := rfl
  have he₂ : preDispatch.length = e+15 := by
    simp [preDispatch,pop,hlen,he₁,Nat.add_assoc]
  have hregs (r : ℤ) (hr : r ∈ regs) : 22 ≤ r ∧ r < 28 := by
    simp [regs,selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hfirst : EndStatement.exec P (t+cost+14) e m =
      EndStatement.exec P (t+cost+12) prePop.length mid := by
    have hsgn : s < p := by omega
    have h := selectorTaskGuard_continue before
      (selectorDriverBranch (e+189) ++ selectorDriverBody e ++ after)
      m 21 20 s p (e+3) (t+cost+12) (by omega) (by omega) (by omega) hs hp
    simpa [P,selectorTraversalDriver,List.append_assoc,mid,he₁,hsgn,e,Nat.add_assoc] using h
  obtain ⟨hpop,hptr,hframe⟩ := selectorStackPopWords_continue prePop (dispatch ++ post)
    mid regs p (t+cost) (by omega) (by rw [hlen]; omega) hfit
    (by simpa [mid] using hp) (by simpa [mid] using h₁)
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
  have hP₂ : prePop ++ pop ++ (dispatch ++ post) = P := by
    simp [P,prePop,pop,dispatch,post,flags,selectorTraversalDriver,selectorDriverBody,List.append_assoc,regs]
  have hpop' : EndStatement.exec P (t+cost+12) prePop.length mid =
      EndStatement.exec P (t+cost) preDispatch.length popped := by
    simpa [hP₂,pop,hlen,preDispatch,popped,he₁,he₂,Nat.add_assoc] using hpop
  have hdata (j : Fin 6) : popped (22+j.val) = m (p-6+j.val) := by
    have hnodup : regs.Nodup := by decide
    have hreg (r : ℤ) (hr : r ∈ regs) : r < 44 ∧ r ≠ 20 := by
      have h := hregs r hr
      omega
    have hh : 44+(regs.length:ℤ) ≤ p := by rw [hlen]; omega
    let k : Fin regs.length := ⟨5-j.val, by rw [hlen]; omega⟩
    have hr : regs.get k = (22:ℤ)+j.val := by fin_cases j <;> rfl
    have hk : (k.val:ℤ) = 5-j.val := by
      have hle : j.val ≤ 5 := by omega
      dsimp [k]
      exact Int.ofNat_sub hle
    have hi : p-1-(k.val:ℤ) = p-6+j.val := by rw [hk]; omega
    have hx : p-6+(j.val:ℤ) ≠ 28 := by omega
    simpa only [popped,hr,hi,mid,Function.update_of_ne hx] using
      selectorPopWordsState_data mid p regs k hnodup hreg hh
  have htag' : popped 22 = BitVec.ofInt w tag.val := by
    have h : popped 22 = m (p-6) := by simpa using hdata ⟨0,by decide⟩
    exact h.trans htag
  have h₁' : popped 1 = 1 := (hframe 1 (by decide) (fun hr => by have h := hregs 1 hr; omega)).trans
    (by simpa [mid] using h₁)
  obtain ⟨next,hexec,hnext⟩ := selectorStackDispatch_continue preDispatch post popped tag
    (e+107) (e+151) t hw htag' h₁'
  have hP₃ : preDispatch ++ dispatch ++ post = P := by
    simp [preDispatch,List.append_assoc] at hP₂ ⊢
    exact hP₂
  refine ⟨next,?_,?_,?_,?_⟩
  · have hfinal : EndStatement.exec P (t+cost) preDispatch.length popped =
        EndStatement.exec P t (if tag.val = 0 then e+107 else if tag.val = 1 then e+151 else e+19) next := by
      simpa [hP₃,dispatch,cost,he₂,Nat.add_assoc] using hexec
    have hc : cost+14 = (if tag.val = 0 then 16 else 18) := by
      simp [cost]; split <;> rfl
    simpa only [Nat.add_assoc,hc] using hfirst.trans (hpop'.trans hfinal)
  · rw [hnext 20 (by decide)]
    simpa [hlen] using hptr
  · intro j
    have hj : (j.val : ℤ) < 6 := by exact_mod_cast j.isLt
    exact (hnext _ (by omega)).trans (hdata j)
  · intro x hx₁ hx₂ hx₃
    exact (hnext x hx₂).trans ((hframe x hx₁ (fun h => by have hh := hregs x h; omega)).trans
      (Function.update_of_ne hx₂ _ _))


private theorem selectorDriverBranch_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (target t : ℕ) (hj : (m 4).toInt < 0) :
    let P := before ++ selectorDriverBranch target ++ after
    EndStatement.exec P (t+1) before.length m = EndStatement.exec P t target m := by
  let P := before ++ selectorDriverBranch target ++ after
  have hat : P.getD before.length .reject = .bltz 4 target := by
    simp [P,selectorDriverBranch,List.append_assoc,List.getD]
  change EndStatement.exec P (t+1) before.length m = EndStatement.exec P t target m
  rw [EndStatement.exec,hat]
  change EndStatement.exec P t (if (m 4).toInt < 0 then target else before.length+1) m = _
  rw [if_pos hj]

private def selectorPushPayload {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (payload : List ℕ) : Prop :=
  ∀ j : Fin payload.length, m (p+j.val) = BitVec.ofInt w (payload.get j)

private theorem selectorDriverPush_jump {w : ℕ} (before after : List EndStatement.Instr)
    (ops : List SelectorRegisterOp) (regs : List ℤ) (m : ℤ → BitVec w)
    (p : ℤ) (payload : List ℕ) (target t : ℕ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+regs.length < (2:ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, r < 44 ∧ r ≠ 20)
    (hdata : regs.map (ops.foldl SelectorRegisterOp.apply m) = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)))
    (hptr : (ops.foldl SelectorRegisterOp.apply m) 20 = BitVec.ofInt w p)
    (hone : (ops.foldl SelectorRegisterOp.apply m) 1 = 1)
    (hjump : ((ops.foldl SelectorRegisterOp.apply m) 4).toInt < 0) :
    let P := before ++ selectorDriverRegs ops ++ selectorStackPushWords regs ++ selectorDriverBranch target ++ after
    let result := selectorPushWordsState (ops.foldl SelectorRegisterOp.apply m) p regs
    EndStatement.exec P (t+(ops.length+2*regs.length+1)) before.length m =
      EndStatement.exec P t target result ∧
    result 20 = BitVec.ofInt w (p+regs.length) ∧ selectorPushPayload result p payload ∧
    ∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → result x = (ops.foldl SelectorRegisterOp.apply m) x := by
  let mid := ops.foldl SelectorRegisterOp.apply m
  let P := before ++ selectorDriverRegs ops ++ selectorStackPushWords regs ++ selectorDriverBranch target ++ after
  let pre := before ++ selectorDriverRegs ops
  let pre' := pre ++ selectorStackPushWords regs
  let result := selectorPushWordsState mid p regs
  have he : pre.length = before.length+ops.length := by simp [pre,selectorDriverRegs]
  have he' : pre'.length = pre.length+2*regs.length := by simp [pre']
  have hfirst : EndStatement.exec P (t+(ops.length+2*regs.length+1)) before.length m =
      EndStatement.exec P (t+1+2*regs.length) pre.length mid := by
    have h := SelectorRegisterOp.run_continue before
      (selectorStackPushWords regs ++ selectorDriverBranch target ++ after)
      ops m (t+1+2*regs.length)
    have htime : t+1+2*regs.length+ops.length = t+(ops.length+2*regs.length+1) := by omega
    simpa [P,List.append_assoc,selectorDriverRegs,he,mid,htime] using h
  obtain ⟨hpush,hptr',hframe⟩ := selectorStackPushWords_continue pre
    (selectorDriverBranch target ++ after) mid regs p (t+1) hw (by omega) hend hptr hone
  have hpush' : EndStatement.exec P (t+1+2*regs.length) pre.length mid =
      EndStatement.exec P (t+1) pre'.length result := by
    simpa [P,pre,List.append_assoc,he',result] using hpush
  have hj' : (result 4).toInt < 0 := by change (selectorPushWordsState mid p regs 4).toInt < 0; rw [hframe 4 (by decide) (Or.inl (by omega))]; exact hjump
  have hfinish : EndStatement.exec P (t+1) pre'.length result = EndStatement.exec P t target result := by
    simpa [P,pre',pre,List.append_assoc] using selectorDriverBranch_continue pre' after result target t hj'
  refine ⟨hfirst.trans (hpush'.trans hfinish),hptr',?_,hframe⟩
  intro j
  have hh := congrArg List.length hdata
  simp only [List.length_map] at hh
  have hk : j.val < regs.length := by rw [hh]; exact j.isLt
  let k : Fin regs.length := ⟨j.val, hk⟩
  have hslot := selectorPushWordsState_data mid p regs k hregs hp
  have hval := congrArg (fun l : List (BitVec w) => l[j.val]?) hdata
  have hj := j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
    Option.map_some,Option.some.injEq] at hval
  exact hslot.trans hval


/-- The internal visit replaces a visit at depth n+1 by two continuation
frames. The output continuation is stored first, below the child traversal. -/
theorem selectorDriverEnter_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n base ib stride target t : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    let P := before ++ selectorDriverEnter ++ selectorDriverBranch target ++ after
    let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
    ∃ result, EndStatement.exec P (t+26) before.length m = EndStatement.exec P t target result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let mid := selectorEnterOps.foldl SelectorRegisterOp.apply m
  have hmid (x : ℤ) (hx : x ≠ 23) : mid x = m x := by
    simp [mid,selectorEnterOps,SelectorRegisterOp.apply,hx]
  have hn' : mid 23 = BitVec.ofInt w n := by
    change m 23 - m 1 = _
    rw [hn,h₁,Nat.cast_add,Nat.cast_one,BitVec.ofInt_add]
    change BitVec.ofInt w n + 1 - 1 = _
    rw [BitVec.add_sub_cancel]
  let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
  have hdata : selectorEnterRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorEnterRegs,payload,SelectorBuildTask.words,hn',hmid,h₁,h₂,hbase,hib,hstride,htag]
  have hregs (r : ℤ) (hr : r ∈ selectorEnterRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorEnterRegs] at hr
    rcases hr with h|h|h|h|h|h|h <;> omega
  obtain ⟨he,hptr',hfields,hf⟩ := selectorDriverPush_jump before after selectorEnterOps
    selectorEnterRegs m p payload target t hw hp (by simpa [selectorEnterRegs] using hend)
    hregs hdata ((hmid 20 (by decide)).trans hptr) ((hmid 1 (by decide)).trans h₁)
    (by change (mid 4).toInt < 0; rwa [hmid 4 (by decide)])
  refine ⟨_,?_,?_,hfields,?_⟩
  · simpa [selectorDriverEnter,selectorEnterOps,selectorEnterRegs] using he
  · simpa [selectorEnterRegs] using hptr'
  · intro x h20 h23 hout
    exact (hf x h20 (by simpa [selectorEnterRegs] using hout)).trans (hmid x h23)

/-- The child handler pushes the incremented sibling counter below the
recursive visit. Both recursive input coordinates are computed in the RAM. -/
theorem selectorDriverChild_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base ib stride d target t : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let P := before ++ selectorDriverChild ++ selectorDriverBranch target ++ after
    let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
    ∃ result, EndStatement.exec P (t+35) before.length m = EndStatement.exec P t target result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  let depth := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  let child := selectorPrepareChild.foldl SelectorRegisterOp.apply depth
  let mid := selectorChildOps.foldl SelectorRegisterOp.apply m
  obtain ⟨hs',_,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hdepth (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : depth x = m x :=
    hf x h28 h29 h30
  obtain ⟨hcb,hci,hcs,hcf⟩ := selectorPrepareChild_regs depth a b n base ib stride d hd
    ((hdepth 24 (by decide) (by decide) (by decide)).trans hbase)
    ((hdepth 25 (by decide) (by decide) (by decide)).trans hib)
    ((hdepth 26 (by decide) (by decide) (by decide)).trans hstride)
    ((hdepth 27 (by decide) (by decide) (by decide)).trans hdigit) hs'
    ((hdepth 33 (by decide) (by decide) (by decide)).trans hb)
  have hchild (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : child x = m x :=
    (hcf x h36 h37 h38).trans (hdepth x h28 h29 h30)
  have hmid : mid = Function.update child 27 (child 27+child 1) := by
    simp [mid,child,depth,selectorChildOps,List.foldl_append,SelectorRegisterOp.apply]
  have hkeep (x : ℤ) (h27 : x ≠ 27) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : mid x = m x := by
    rw [hmid,Function.update_of_ne h27,hchild x h28 h29 h30 h36 h37 h38]
  have hd' : mid 27 = BitVec.ofInt w (d+1:ℕ) := by
    rw [hmid,Function.update_self,hchild 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hchild 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdigit,h₁,Nat.cast_add,BitVec.ofInt_add]
    rfl
  let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
  have hdata : selectorChildRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have hw₃₆ : mid 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) := by
      rw [hmid,Function.update_of_ne (by decide : (36:ℤ) ≠ 27)]; exact hcb
    have hw₃₇ : mid 37 = BitVec.ofInt w (ib+stride*d:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (37:ℤ) ≠ 27)]; exact hci
    have hw₃₈ : mid 38 = BitVec.ofInt w (stride*b:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (38:ℤ) ≠ 27)]; exact hcs
    simp [selectorChildRegs,payload,SelectorBuildTask.words,hd',hw₃₆,hw₃₇,hw₃₈,hkeep,
      htag,hn,hbase,hib,hstride,h₂]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorChildRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorChildRegs] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨he,hptr',hfields,hf'⟩ := selectorDriverPush_jump before after selectorChildOps
    selectorChildRegs m p payload target t hw hp (by simpa [selectorChildRegs] using hend)
    hregs hdata
    ((hkeep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
    ((hkeep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁)
    (by change (mid 4).toInt < 0; rwa [hkeep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  refine ⟨_,?_,?_,hfields,?_⟩
  · simpa [selectorDriverChild,selectorChildOps,selectorChildRegs,selectorPrepareDepth,selectorPrepareChild] using he
  · simpa [selectorChildRegs] using hptr'
  · intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
    exact (hf' x h20 (by simpa [selectorChildRegs] using hout)).trans (hkeep x h27 h28 h29 h30 h36 h37 h38)


private def selectorDriverBeforeVisit (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 21 20 (entry+3), selectorDriverBranch (entry+189),
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (entry+107) (entry+151),
   selectorDriverOutputCode entry].flatten

private theorem selectorDriverBeforeVisit_length (entry : ℕ) :
    (selectorDriverBeforeVisit entry).length = 107 := by
  simp only [selectorDriverBeforeVisit,selectorDriverOutputCode,selectorDriverOutputLive,
    selectorDriverBranch,selectorDriverRegs,selectorDriverPowerRead,selectorPowerOps,selectorPrepareDepth,
    selectorStackDispatch,selectorTaskGuard,selectorStackTaskRegs,selectorOutputHandler,
    selectorPrepareOutput,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,
    selectorCommitCarry,selectorEmitDotProgram_length,List.flatten_cons,List.flatten_nil,
    List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_reverse,
    selectorStackPushWords_length,selectorStackPopWords_length]

private theorem selectorDriverVisitCode_length (entry : ℕ) :
    (selectorDriverVisitCode entry).length = 44 := by
  simp only [selectorDriverVisitCode,selectorTaskGuard,selectorDriverEnter,selectorDriverRegs,
    selectorEnterOps,selectorEnterRegs,selectorDriverBranch,selectorVisitLeafHandler,
    selectorPrepareLeaf,selectorEmitLeaf_length,List.flatten_cons,List.flatten_nil,List.length_append,
    List.length_map,List.length_cons,List.length_nil,selectorStackPushWords_length]

private theorem selectorDriver_at_visit (entry : ℕ) :
    selectorTraversalDriver entry =
      selectorDriverBeforeVisit entry ++ selectorDriverVisitCode entry ++ selectorDriverChildCode entry := by
  simp only [selectorTraversalDriver,selectorDriverBeforeVisit,selectorDriverBody,selectorDriverHandlers,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

private theorem selectorDriver_at_child (entry : ℕ) :
    selectorTraversalDriver entry =
      (selectorDriverBeforeVisit entry ++ selectorDriverVisitCode entry) ++ selectorDriverChildCode entry :=
  selectorDriver_at_visit entry

/-- A live internal visit at the driver's actual PC takes 28 instructions
including the depth test and return jump. -/
theorem selectorTraversalDriver_enter {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n base ib stride t : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
    ∃ result, EndStatement.exec P (t+28) (e+107) m = EndStatement.exec P t e result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → x ≠ 28 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeVisit e
  let pre' := pre ++ selectorTaskGuard 23 1 (e+135)
  let post := selectorVisitLeafHandler ++ selectorDriverBranch e ++ selectorDriverChildCode e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w (n:ℤ))
  have hpre : pre.length = e+107 := by simp [pre,e,selectorDriverBeforeVisit_length]
  have hpre' : pre'.length = pre.length+2 := by simp [pre',selectorTaskGuard]
  have hprog : pre ++ selectorTaskGuard 23 1 (e+135) ++
      (selectorDriverEnter ++ selectorDriverBranch e ++ post) = P := by
    simp only [P,selectorDriver_at_visit,pre,post,selectorDriverVisitCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+28) (e+107) m =
      EndStatement.exec P (t+26) pre'.length mid := by
    have h₁' : m 1 = BitVec.ofInt w 1 := h₁
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have hne : ¬((n:ℤ)+1 < 1) := by omega
    have hn' : m 23 = BitVec.ofInt w ((n:ℤ)+1) := by exact_mod_cast hn
    have h := selectorTaskGuard_continue pre (selectorDriverEnter ++ selectorDriverBranch e ++ post)
      m 23 1 ((n:ℤ)+1) 1 (e+135) (t+26) hw (by omega) (by omega) hn' h₁'
    have hp' : pre ++ (selectorTaskGuard 23 1 (e+135) ++
        (selectorDriverEnter ++ (selectorDriverBranch e ++ post))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,hne,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorDriverEnter_continue pre' post mid n base ib stride e t p hw hp hend
      ((hkeep 20 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
      ((hkeep 2 (by decide)).trans h₂) (by rwa [hkeep 4 (by decide)])
      ((hkeep 41 (by decide)).trans htag) ((hkeep 23 (by decide)).trans hn)
      ((hkeep 24 (by decide)).trans hbase) ((hkeep 25 (by decide)).trans hib)
      ((hkeep 26 (by decide)).trans hstride)
  have hprog' : pre' ++ selectorDriverEnter ++ selectorDriverBranch e ++ post = P := by
    simpa only [pre',List.append_assoc] using hprog
  refine ⟨result,hguard.trans (by simpa only [hprog'] using he),hptr',hdata,?_⟩
  intro x h20 h23 h28 hout
  exact (hf x h20 h23 hout).trans (hkeep x h28)


/-- A routed child at the actual driver PC pays the signed digit test and
then performs the two-frame transition before returning to the loop head. -/
theorem selectorTraversalDriver_child {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base ib stride d t : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
    ∃ result, EndStatement.exec P (t+37) (e+151) m = EndStatement.exec P t e result ∧
      result 20 = BitVec.ofInt w (p+12) ∧ selectorPushPayload result p payload ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ (selectorDriverBeforeVisit e ++ selectorDriverVisitCode e)
  let pre' := pre ++ selectorTaskGuard 27 33 (e+154) ++ selectorDriverBranch e
  let mid := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))
  have hpre : pre.length = e+151 := by
    simp [pre,e,selectorDriverBeforeVisit_length,selectorDriverVisitCode_length]
  have hpre' : pre'.length = e+154 := by simp [pre',hpre,selectorTaskGuard,selectorDriverBranch,Nat.add_assoc]
  have hprog : pre ++ selectorTaskGuard 27 33 (e+154) ++
      (selectorDriverBranch e ++ selectorDriverChild ++ selectorDriverBranch e ++ after) = P := by
    simp only [P,selectorDriver_at_child,pre,selectorDriverChildCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+37) (e+151) m =
      EndStatement.exec P (t+35) pre'.length mid := by
    have hlt : (d:ℤ) < b := by exact_mod_cast hd
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre
      (selectorDriverBranch e ++ selectorDriverChild ++ selectorDriverBranch e ++ after)
      m 27 33 d b (e+154) (t+35) hw (by omega) (by omega) hdigit hb
    have hp' : pre ++ (selectorTaskGuard 27 33 (e+154) ++
        (selectorDriverBranch e ++ (selectorDriverChild ++ (selectorDriverBranch e ++ after)))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,hlt,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorDriverChild_continue pre' after mid a b n base ib stride d e t p spaceTable offsetTable
      hw hp hend hd hsp hof ((hkeep 31 (by decide)).trans hst) ((hkeep 32 (by decide)).trans hot)
      ((hkeep _ (by omega)).trans hspace) ((hkeep _ (by omega)).trans hoffset)
      ((hkeep 20 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
      ((hkeep 2 (by decide)).trans h₂) (by rwa [hkeep 4 (by decide)])
      ((hkeep 22 (by decide)).trans htag) ((hkeep 33 (by decide)).trans hb) ((hkeep 23 (by decide)).trans hn)
      ((hkeep 24 (by decide)).trans hbase) ((hkeep 25 (by decide)).trans hib)
      ((hkeep 26 (by decide)).trans hstride) ((hkeep 27 (by decide)).trans hdigit)
  have hprog' : pre' ++ selectorDriverChild ++ selectorDriverBranch e ++ after = P := by
    simpa only [pre',List.append_assoc] using hprog
  refine ⟨result,hguard.trans (by simpa only [hprog'] using he),hptr',hdata,?_⟩
  intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
  exact (hf x h20 h27 h28 h29 h30 h36 h37 h38 hout).trans (hkeep x h28)


/-- A leaf at depth zero makes the actual loop's forward jump to the
fixed leaf emitter, writes one record, and returns to the loop head. -/
theorem selectorTraversalDriver_leaf {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (hn : m 23 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    ∃ result, EndStatement.exec P (t+18) (e+107) m = EndStatement.exec P t e result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → x ≠ 28 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeVisit e
  let gap := selectorTaskGuard 23 1 (e+135) ++ selectorDriverEnter ++ selectorDriverBranch e
  let pre' := pre ++ gap
  let pre'' := pre' ++ selectorVisitLeafHandler
  let post := selectorDriverChildCode e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w (-1))
  have hpre : pre.length = e+107 := by simp [pre,e,selectorDriverBeforeVisit_length]
  have hgap : gap.length = 28 := by
    simp [gap,selectorTaskGuard,selectorDriverEnter,selectorDriverRegs,selectorEnterOps,
      selectorEnterRegs,selectorDriverBranch]
  have hpre' : pre'.length = e+135 := by simp [pre',hgap,hpre,Nat.add_assoc]
  have hleafLen : selectorVisitLeafHandler.length = 15 := by
    simp [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length]
  have hpre'' : pre''.length = pre'.length+15 := by simp [pre'',hleafLen]
  have hprog : pre ++ selectorTaskGuard 23 1 (e+135) ++
      (selectorDriverEnter ++ selectorDriverBranch e ++ selectorVisitLeafHandler ++ selectorDriverBranch e ++ post) = P := by
    simp only [P,selectorDriver_at_visit,pre,post,selectorDriverVisitCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+18) (e+107) m =
      EndStatement.exec P (t+16) pre'.length mid := by
    have h₁' : m 1 = BitVec.ofInt w 1 := h₁
    have hn' : m 23 = BitVec.ofInt w 0 := hn
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre
      (selectorDriverEnter ++ selectorDriverBranch e ++ selectorVisitLeafHandler ++ selectorDriverBranch e ++ post)
      m 23 1 0 1 (e+135) (t+16) hw (by omega) (by omega) hn' h₁'
    have hp' : pre ++ (selectorTaskGuard 23 1 (e+135) ++
        (selectorDriverEnter ++ (selectorDriverBranch e ++ (selectorVisitLeafHandler ++
          (selectorDriverBranch e ++ post))))) = P := by
      simpa only [List.append_assoc] using hprog
    simpa [hp',hpre,hpre',mid,Nat.add_assoc] using h
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,he,hptr',hdata,hf⟩ :=
    selectorVisitLeafHandler_continue pre' (selectorDriverBranch e ++ post) mid p dst src zero
      (t+1) hw hp hend ((hkeep 0 (by decide)).trans hptr)
      ((hkeep 1 (by decide)).trans h₁) ((hkeep 2 (by decide)).trans h₂)
      ((hkeep 24 (by decide)).trans hdst) ((hkeep 25 (by decide)).trans hsrc)
      ((hkeep 35 (by decide)).trans hz)
  have hprog' : pre' ++ selectorVisitLeafHandler ++ (selectorDriverBranch e ++ post) = P := by
    simpa only [pre',gap,List.append_assoc] using hprog
  have hleaf : EndStatement.exec P (t+16) pre'.length mid = EndStatement.exec P (t+1) pre''.length result := by
    simpa only [hprog',hpre'',Nat.add_assoc] using he
  have hj' : (result 4).toInt < 0 := by
    rw [hf 4 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),hkeep 4 (by decide)]
    exact hjump
  have hfinish : EndStatement.exec P (t+1) pre''.length result = EndStatement.exec P t e result := by
    have hp' : pre'' ++ selectorDriverBranch e ++ post = P := by
      simpa [pre'',List.append_assoc] using hprog'
    simpa only [hp'] using selectorDriverBranch_continue pre'' post result e t hj'
  refine ⟨result,hguard.trans (hleaf.trans hfinish),hptr',hdata,?_⟩
  intro x hx₁ hx₂ hx₃ hx₄ hx₅ hout
  exact (hf x hx₁ hx₂ hx₃ hx₄ hout).trans (hkeep x hx₅)

/-- An exhausted child continuation uses three instructions and allocates
no replacement frame. -/
theorem selectorTraversalDriver_endChildren {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (b d t : ℕ) (hw : 0 < w)
    (hd : b ≤ d) (hfit : (d:ℤ)-b < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hdigit : m 27 = BitVec.ofInt w d) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    EndStatement.exec P (t+3) (e+151) m =
      EndStatement.exec P t e (Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ (selectorDriverBeforeVisit e ++ selectorDriverVisitCode e)
  let pre' := pre ++ selectorTaskGuard 27 33 (e+154)
  let post := selectorDriverChild ++ selectorDriverBranch e ++ after
  let mid := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))
  have hpre : pre.length = e+151 := by
    simp [pre,e,selectorDriverBeforeVisit_length,selectorDriverVisitCode_length]
  have hpre' : pre'.length = pre.length+2 := by simp [pre',selectorTaskGuard]
  have hprog : pre ++ (selectorTaskGuard 27 33 (e+154) ++ (selectorDriverBranch e ++ post)) = P := by
    simp only [P,selectorDriver_at_child,pre,post,selectorDriverChildCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hguard : EndStatement.exec P (t+3) (e+151) m =
      EndStatement.exec P (t+1) pre'.length mid := by
    have hlt : ¬((d:ℤ) < b) := by omega
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h := selectorTaskGuard_continue pre (selectorDriverBranch e ++ post)
      m 27 33 d b (e+154) (t+1) hw (by omega) hfit hdigit hb
    have hp' : pre ++ (selectorTaskGuard 27 33 (e+154) ++ (selectorDriverBranch e ++ post)) = P := hprog
    simpa [hp',hpre,hpre',mid,hlt] using h
  have hprog' : pre' ++ selectorDriverBranch e ++ post = P := by
    simpa only [pre',List.append_assoc] using hprog
  have hj' : (mid 4).toInt < 0 := by simpa [mid] using hjump
  exact hguard.trans (by simpa only [hprog'] using selectorDriverBranch_continue pre' post mid e t hj')


private def selectorDriverBeforeOutput (entry : ℕ) : List EndStatement.Instr :=
  [selectorTaskGuard 21 20 (entry+3), selectorDriverBranch (entry+189),
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (entry+107) (entry+151)].flatten

private theorem selectorDriverBeforeOutput_length (entry : ℕ) :
    (selectorDriverBeforeOutput entry).length = 19 := by
  simp only [selectorDriverBeforeOutput,selectorTaskGuard,selectorDriverBranch,selectorStackDispatch,
    selectorStackTaskRegs,List.flatten_cons,List.flatten_nil,List.length_append,List.length_cons,List.length_nil,
    List.length_reverse,selectorStackPopWords_length]

private theorem selectorDriver_at_output (entry : ℕ) :
    selectorTraversalDriver entry = selectorDriverBeforeOutput entry ++ selectorDriverOutputCode entry ++
      selectorDriverVisitCode entry ++ selectorDriverChildCode entry := by
  simp only [selectorTraversalDriver,selectorDriverBeforeOutput,selectorDriverBody,selectorDriverHandlers,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

/-- Read the output count from the depth-indexed power table, then either
reach the live output handler or return directly to the loop head. -/
theorem selectorTraversalDriver_outputGate {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a n index t : ℕ) (powTable : ℤ)
    (hw : 0 < w) (hpf : 43 < powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hn : m 23 = BitVec.ofInt w n)
    (hindex : m 25 = BitVec.ofInt w index) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ)) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 4 else 5
    let next := Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
      28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
    EndStatement.exec P (t+cost) (e+19) m = EndStatement.exec P t target next := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeOutput e
  let ppre := pre ++ selectorDriverPowerRead
  let ppost := selectorDriverVisitCode e ++ selectorDriverChildCode e ++ after
  let qpost := selectorDriverBranch e ++ selectorDriverOutputLive e ++ ppost
  let pre' := ppre ++ selectorTaskGuard 25 43 (e+24)
  let mid := selectorPowerOps.foldl SelectorRegisterOp.apply m
  let nxt := Function.update mid 28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hpre : pre.length = e+19 := by simp [pre,e,selectorDriverBeforeOutput_length]
  have hppre : ppre.length = e+21 := by simp [ppre,hpre,selectorDriverPowerRead,selectorDriverRegs,selectorPowerOps]
  have hpre' : pre'.length = e+23 := by simp [pre',hppre,selectorTaskGuard]
  have hprog : pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost)) = P := by
    simp only [P,selectorDriver_at_output,pre,qpost,ppost,selectorDriverOutputCode,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have hp₂ : ppre ++ (selectorTaskGuard 25 43 (e+24) ++ qpost) = P := by
    simpa only [ppre,List.append_assoc] using hprog
  have hd : (m 42 + m 23).toInt = powTable+n := by
    have hp : (0:ℤ) ≤ 2^(w-1) := by positivity
    rw [hpt,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hpf.2]
  have hm : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
      (BitVec.ofInt w (a^(n+1):ℕ)) := by
    have hm' : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
        ((Function.update m 28 (m 42+m 23)) ((m 42+m 23).toInt)) := rfl
    rw [hm',hd,Function.update_of_ne (by omega : powTable+n ≠ 28),hpow]
  have hnxt : nxt = Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
      28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) := by
    dsimp only [nxt]
    rw [hm]
    funext x
    by_cases hx : x = 28 <;> by_cases hx' : x = 43 <;> simp [hx,hx']
  have h43 : mid 43 = BitVec.ofInt w (a^(n+1):ℕ) := by rw [hm,Function.update_self]
  have hmid (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 43) : mid x = m x := by
    rw [hm,Function.update_of_ne hy,Function.update_of_ne hx]
  have hread (k : ℕ) : EndStatement.exec P (k+2) (e+19) m = EndStatement.exec P k ppre.length mid := by
    have h : EndStatement.exec
        (pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost))) (k+2)
        pre.length m = EndStatement.exec
        (pre ++ (selectorDriverPowerRead ++ (selectorTaskGuard 25 43 (e+24) ++ qpost))) k
        (pre.length+2) mid := by
      simpa [selectorDriverPowerRead,selectorDriverRegs,selectorPowerOps,mid,List.append_assoc] using
        SelectorRegisterOp.run_continue pre (selectorTaskGuard 25 43 (e+24) ++ qpost) selectorPowerOps m k
    simpa [hprog,hpre,hppre] using h
  have hguard (k : ℕ) : EndStatement.exec P (k+2) ppre.length mid =
      EndStatement.exec P k (if index < a^(n+1) then e+24 else pre'.length) nxt := by
    have h := selectorTaskGuard_continue ppre qpost mid 25 43 index (a^(n+1):ℕ) (e+24) k hw
      hlo hhi ((hmid 25 (by decide) (by decide)).trans hindex) h43
    have hcast : ((index:ℤ) < (a^(n+1):ℕ)) ↔ index < a^(n+1) := by exact_mod_cast Iff.rfl
    have hp₂' : ppre ++ selectorTaskGuard 25 43 (e+24) ++ qpost = P := by
      simpa only [List.append_assoc] using hp₂
    simpa only [hp₂',hppre,hpre',hcast,nxt,Nat.add_assoc] using h
  change EndStatement.exec P (t+(if index < a^(n+1) then 4 else 5)) (e+19) m =
    EndStatement.exec P t (if index < a^(n+1) then e+24 else e) _
  rw [← hnxt]
  by_cases h : index < a^(n+1)
  · simpa [h,Nat.add_assoc] using (hread (t+2)).trans (hguard t)
  · have hp' : pre' ++ (selectorDriverBranch e ++ (selectorDriverOutputLive e ++ ppost)) = P := by
      simpa only [pre',qpost,List.append_assoc] using hp₂
    have hj' : (nxt 4).toInt < 0 := by
      rw [hnxt,Function.update_of_ne (by decide : (4:ℤ) ≠ 28),
        Function.update_of_ne (by decide : (4:ℤ) ≠ 43)]
      exact hjump
    have hjump' : EndStatement.exec P (t+1) pre'.length nxt = EndStatement.exec P t e nxt := by
      simpa [hp',List.append_assoc] using
        selectorDriverBranch_continue pre' (selectorDriverOutputLive e ++ ppost) nxt e t hj'
    have hg : EndStatement.exec P (t+3) ppre.length mid = EndStatement.exec P (t+1) pre'.length nxt := by
      simpa [h,Nat.add_assoc] using hguard (t+1)
    simpa [h,Nat.add_assoc] using (hread (t+3)).trans (hg.trans hjump')


private theorem selectorLoaded_transfer {w : ℕ} {m m' : ℤ → BitVec w}
    {r : SelectorRecord} {p : ℤ} (h : r.Loaded m p)
    (hf : ∀ x : ℤ, p ≤ x → x < p+6 → m' x = m x) : r.Loaded m' p := by
  unfold SelectorRecord.Loaded at h ⊢
  rw [hf p (by omega) (by omega),hf (p+1) (by omega) (by omega),
    hf (p+2) (by omega) (by omega),hf (p+3) (by omega) (by omega),
    hf (p+4) (by omega) (by omega),hf (p+5) (by omega) (by omega)]
  exact h

/-- The fixed live output arm emits a complete dot and pushes exactly the
next requested radix index. The stack is below the emitted records. -/
theorem selectorTraversalDriver_outputLive {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a b n base index head tail t : ℕ)
    (p stack temp coeff spaceTable offsetTable : ℤ)
    (hi : index < a^(n+1)) (hh : head < a) (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1))
    (hstack : 44 ≤ stack) (hsep : stack+6 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hrp : m 0 = BitVec.ofInt w p) (hsptr : m 20 = BitVec.ofInt w stack)
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (htag : m 22 = 2) (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail) (hb : m 33 = BitVec.ofInt w b)
    (hcoeff : m 34 = BitVec.ofInt w coeff) (ha : m 39 = BitVec.ofInt w a) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    let rank := selectorNextRank a head tail
    let advance := if head+1 < a then 12 else 15
    ∃ result, EndStatement.exec P (t+(29*b+40+advance)) (e+24) m = EndStatement.exec P t e result ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧ result 20 = BitVec.ofInt w (stack+6) ∧
      selectorPushPayload result stack (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) → (x < stack ∨ stack+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x) := by
  let e := before.length
  let P := before ++ selectorTraversalDriver e ++ after
  let pre := before ++ selectorDriverBeforeOutput e ++ selectorDriverPowerRead ++
    selectorTaskGuard 25 43 (e+24) ++ selectorDriverBranch e
  let preDot := pre ++ selectorDriverRegs selectorPrepareDepth
  let preAdvance := preDot ++ selectorOutputHandler (e+28)
  let prePush := preAdvance ++ selectorOutputAdvance (e+79)
  let post := selectorDriverVisitCode e ++ selectorDriverChildCode e ++ after
  let postPush := selectorStackPushWords selectorStackTaskRegs ++ selectorDriverBranch e ++ post
  let advance := if head+1 < a then 12 else 15
  let rank := selectorNextRank a head tail
  let payload := (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words
  let setup := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  have hp : 44 ≤ p := by omega
  have hpre : pre.length = e+24 := by
    simp [pre,e,selectorDriverBeforeOutput_length,selectorDriverPowerRead,selectorDriverRegs,
      selectorPowerOps,selectorTaskGuard,selectorDriverBranch]
  have hdot : preDot.length = e+28 := by simp [preDot,hpre,selectorDriverRegs,selectorPrepareDepth]
  have hadvance : preAdvance.length = e+79 := by
    simp [preAdvance,hdot,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,Nat.add_assoc]
  have hpush : prePush.length = e+94 := by
    simp [prePush,hadvance,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,Nat.add_assoc]
  have hprog : pre ++ (selectorDriverRegs selectorPrepareDepth ++
      (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush))) = P := by
    simp only [P,selectorDriver_at_output,pre,post,postPush,selectorDriverOutputCode,selectorDriverOutputLive,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have hprogDot : preDot ++ selectorOutputHandler preDot.length ++
      (selectorOutputAdvance (e+79) ++ postPush) = P := by
    simpa only [preDot,hdot,List.append_assoc] using hprog
  have hprogAdvance : preAdvance ++ selectorOutputAdvance preAdvance.length ++ postPush = P := by
    rw [hadvance]
    simpa only [preAdvance,preDot,List.append_assoc] using hprog
  have hprogPush : prePush ++ selectorStackPushWords selectorStackTaskRegs ++ selectorDriverBranch e ++ post = P := by
    simpa only [prePush,preAdvance,preDot,postPush,List.append_assoc] using hprog
  obtain ⟨hs,ho,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hsetup (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 29) (hz : x ≠ 30) : setup x = m x := hf x hx hy hz
  let afterDot := t+13+advance
  let afterSetup := afterDot+(29*b+23)
  have hprepare : EndStatement.exec P (afterSetup+4) (e+24) m =
      EndStatement.exec P afterSetup preDot.length setup := by
    have h := SelectorRegisterOp.run_continue pre
      (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush))
      selectorPrepareDepth m afterSetup
    have hs' : selectorPrepareDepth.length = 4 := rfl
    have hPg : pre ++ selectorPrepareDepth.map SelectorRegisterOp.instr ++
        (selectorOutputHandler (e+28) ++ (selectorOutputAdvance (e+79) ++ postPush)) = P := by
      simpa only [selectorDriverRegs,List.append_assoc] using hprog
    simpa only [hPg,hpre,hs',hdot,setup] using h
  obtain ⟨dot,hde,hrp',hc,hm,hdframe⟩ :=
    selectorOutputHandler_continue preDot (selectorOutputAdvance (e+79) ++ postPush) setup
      a b n base index head tail p temp coeff afterDot hi hw (by omega) hend
      ((hsetup 0 (by decide) (by decide) (by decide)).trans hrp)
      ((hsetup 1 (by decide) (by decide) (by decide)).trans h₁)
      ((hsetup 2 (by decide) (by decide) (by decide)).trans h₂)
      (by rwa [hsetup 4 (by decide) (by decide) (by decide)])
      ((hsetup 5 (by decide) (by decide) (by decide)).trans htemp)
      ((hsetup 24 (by decide) (by decide) (by decide)).trans hbase)
      ((hsetup 25 (by decide) (by decide) (by decide)).trans hindex)
      ((hsetup 26 (by decide) (by decide) (by decide)).trans hhead)
      ((hsetup 27 (by decide) (by decide) (by decide)).trans htail) hs ho
      ((hsetup 33 (by decide) (by decide) (by decide)).trans hb)
      ((hsetup 34 (by decide) (by decide) (by decide)).trans hcoeff)
  have hdotrun : EndStatement.exec P afterSetup preDot.length setup =
      EndStatement.exec P afterDot preAdvance.length dot := by
    rw [hprogDot] at hde
    simpa only [afterSetup,hdot,hadvance] using hde
  have hsmall (x : ℤ) (hx : x < 44) (h0 : x ≠ 0) (h3 : x ≠ 3) (h6 : x ≠ 6) (h7 : x ≠ 7)
      (h8 : x ≠ 8) (h9 : x ≠ 9) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : dot x = m x :=
    (hdframe x h0 h3 h6 h7 h8 h9 (Or.inl (by omega))).trans (hsetup x h28 h29 h30)
  have m1 : dot 1 = 1 := (hsmall 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁
  have m2 : dot 2 = 0 := (hsmall 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₂
  have m4 : (dot 4).toInt < 0 := by
    rw [hsmall 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hjump
  have m39 : dot 39 = BitVec.ofInt w a := (hsmall 39 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha
  obtain ⟨carried,hca,hidx,hhead',htail',hcframe⟩ :=
    selectorOutputAdvance_continue preAdvance postPush dot a index head tail (t+13)
      hw ha' hh m1 m2 m39
      ((hsmall 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hindex)
      ((hsmall 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hhead)
      ((hsmall 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans htail)
  have hcarryrun : EndStatement.exec P afterDot preAdvance.length dot =
      EndStatement.exec P (t+13) prePush.length carried := by
    have ha'' : 8+(if head+1 < a then 4 else 7) = advance := by simp [advance]; split <;> rfl
    rw [hprogAdvance] at hca
    simpa only [afterDot,hadvance,hpush,ha'',Nat.add_assoc] using hca
  have hcarried (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) (hx₆ : x ≠ 25) (hx₇ : x ≠ 26) (hx₈ : x ≠ 27) :
      carried x = dot x := hcframe x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
  have hfixed (x : ℤ) (hx : x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24) : carried x = m x := by
    rcases hx with h|h|h|h <;> subst x <;>
      (rw [hcarried _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact hsmall _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
  have hfields : selectorStackTaskRegs.map carried = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorStackTaskRegs,payload,SelectorBuildTask.words,hidx,hhead',htail',rank,
      hfixed 22 (by decide),hfixed 23 (by decide),hfixed 24 (by decide),htag,hn,hbase]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorStackTaskRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hc1 : carried 1 = 1 := (hcarried 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans m1
  have hc4 : (carried 4).toInt < 0 := by
    rw [hcarried 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact m4
  have hcsp : carried 20 = BitVec.ofInt w stack := (hfixed 20 (by decide)).trans hsptr
  obtain ⟨hpe,hps,hpayload,hpframe⟩ := selectorDriverPush_jump prePush post [] selectorStackTaskRegs
    carried stack payload e t hw hstack (by simp [selectorStackTaskRegs]; omega)
    hregs hfields hcsp hc1 hc4
  let result := selectorPushWordsState carried stack selectorStackTaskRegs
  have hpushrun : EndStatement.exec P (t+13) prePush.length carried = EndStatement.exec P t e result := by
    have hpg : prePush ++ (selectorStackPushWords selectorStackTaskRegs ++
        (selectorDriverBranch e ++ post)) = P := by
      simpa only [List.append_assoc] using hprogPush
    have he' : prePush ++ selectorDriverRegs [] ++ selectorStackPushWords selectorStackTaskRegs ++
        selectorDriverBranch e ++ post = P := by
      simpa only [selectorDriverRegs,List.map_nil,List.append_nil,List.append_assoc] using hpg
    rw [he'] at hpe
    simpa [selectorStackTaskRegs,result] using hpe
  have hrecord (x : ℤ) (hx : p ≤ x) : result x = dot x := by
    exact (hpframe x (by omega) (Or.inr (by simp [selectorStackTaskRegs]; omega))).trans
      (hcarried x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrp'' : result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) := by
    change selectorPushWordsState (List.foldl SelectorRegisterOp.apply carried []) stack selectorStackTaskRegs 0 = _
    rw [hpframe 0 (by decide) (Or.inl (by omega)),List.foldl_nil,hcarried 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hrp'
  refine ⟨result,?_,hrp'',by simpa [selectorStackTaskRegs,result] using hps,hpayload,?_,?_,?_⟩
  · have htime : afterSetup+4 = t+(29*b+40+advance) := by dsimp [afterSetup,afterDot]; omega
    have hcost : advance = (if head+1 < a then 12 else 15) := rfl
    simpa only [htime,hcost] using hprepare.trans (hdotrun.trans (hcarryrun.trans hpushrun))
  · exact selectorLoaded_transfer hc (fun x hx _ => hrecord x hx)
  · intro i j
    exact selectorLoaded_transfer (hm i j) (fun x hx _ => hrecord x (by
      have hi : (0:ℤ) ≤ i.val := by positivity
      have hj : (0:ℤ) ≤ j.val := by positivity
      omega))
  · intro x hx hs' hr
    have hx' : x ≠ 0 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧
        x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 20 ∧
        x ≠ 25 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hpframe x (by omega) (by simpa [selectorStackTaskRegs] using hs')).trans
      ((hcarried x (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans
        ((hdframe x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr).trans
          (hsetup x (by omega) (by omega) (by omega))))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Physical stack order starts with the bottom continuation. -/
def selectorStackWords (tasks : List SelectorBuildTask) : List ℕ :=
  tasks.reverse.flatMap SelectorBuildTask.words

@[simp] theorem selectorStackWords_cons (task : SelectorBuildTask) (rest : List SelectorBuildTask) :
    selectorStackWords (task::rest) = selectorStackWords rest ++ task.words := by
  simp [selectorStackWords,List.reverse_cons,List.flatMap_append]

@[simp] theorem selectorStackWords_length (tasks : List SelectorBuildTask) :
    (selectorStackWords tasks).length = 6*tasks.length := by
  induction tasks with
  | nil => rfl
  | cons task tasks ih => simp [ih,Nat.mul_succ]

/-- Serialized stack contents over a contiguous memory region. -/
def SelectorStackData {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (words : List ℕ) : Prop :=
  ∀ i : Fin words.length, m (p+i.val) = BitVec.ofInt w (words.get i)

theorem selectorStackData_append {w : ℕ} (m : ℤ → BitVec w)
    (p : ℤ) (xs ys : List ℕ) :
    SelectorStackData m p (xs++ys) ↔
      SelectorStackData m p xs ∧ SelectorStackData m (p+xs.length) ys := by
  have htotal : (xs++ys).length = xs.length+ys.length := List.length_append
  constructor
  · intro h
    constructor
    · intro i
      have hi : i.val < (xs++ys).length := by rw [htotal]; omega
      have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left i.isLt
      exact (h ⟨i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget)
    · intro i
      have hi : xs.length+i.val < (xs++ys).length := by rw [htotal]; omega
      have hc : p+((xs.length+i.val:ℕ):ℤ) = p+(xs.length:ℤ)+i.val := by push_cast; omega
      have hget : (xs++ys)[xs.length+i.val] = ys[i.val] := by
        rw [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val)]
        simp
      have hs := (h ⟨xs.length+i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget)
      change m (p+((xs.length+i.val:ℕ):ℤ)) = _ at hs
      rw [hc] at hs
      exact hs
  · rintro ⟨h₁,h₂⟩ i
    by_cases hi : i.val < xs.length
    · have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left hi
      exact (h₁ ⟨i.val,hi⟩).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget.symm)
    · have h'i : i.val < xs.length+ys.length := by simpa only [htotal] using i.isLt
      let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
      have hget : (xs++ys)[i.val] = ys[j.val] := List.getElem_append_right (by omega)
      have hc : p+xs.length+(j.val:ℤ) = p+i.val := by
        have hj : (j.val:ℤ) = (i.val:ℤ)-xs.length := Int.ofNat_sub (by omega)
        rw [hj]
        omega
      have hval := (h₂ j).trans (congrArg (fun v : ℕ => BitVec.ofInt w (v:ℤ)) hget.symm)
      rwa [← hc]

def SelectorStackLoaded {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (tasks : List SelectorBuildTask) : Prop :=
  m 20 = BitVec.ofInt w (p+6*(tasks.length:ℤ)) ∧ SelectorStackData m p (selectorStackWords tasks)

theorem selectorStackLoaded_split {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (h : SelectorStackLoaded m p (task::rest)) :
    m 20 = BitVec.ofInt w (p+6*(rest.length:ℤ)+6) ∧
      SelectorStackData m p (selectorStackWords rest) ∧
      SelectorStackData m (p+6*(rest.length:ℤ)) task.words := by
  obtain ⟨hp,hd⟩ := h
  rw [selectorStackWords_cons,selectorStackData_append,selectorStackWords_length] at hd
  have he : p+6*((task::rest).length:ℤ) = p+6*(rest.length:ℤ)+6 := by simp; omega
  rw [he] at hp
  exact ⟨hp,hd.1,by simpa using hd.2⟩

/-- Keep the older stack cells and place a suffix of replacement frames
above them in physical order. -/
theorem selectorStackLoaded_replace {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (fresh rest : List SelectorBuildTask)
    (hptr : m 20 = BitVec.ofInt w (p+6*(rest.length:ℤ)+6*(fresh.length:ℤ)))
    (hrest : SelectorStackData m p (selectorStackWords rest))
    (hnew : SelectorStackData m (p+6*(rest.length:ℤ)) (selectorStackWords fresh)) :
    SelectorStackLoaded m p (fresh++rest) := by
  have he : p+6*((fresh++rest).length:ℤ) = p+6*(rest.length:ℤ)+6*(fresh.length:ℤ) := by simp; omega
  have hw : selectorStackWords (fresh++rest) = selectorStackWords rest ++ selectorStackWords fresh := by
    simp [selectorStackWords,List.reverse_append,List.flatMap_append]
  refine ⟨by rwa [he],?_⟩
  rw [hw,selectorStackData_append,selectorStackWords_length]
  exact ⟨hrest,by simpa using hnew⟩

def selectorTraversalRunCost {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (stepCost : SelectorBuildTask → ℕ) : ℕ → List SelectorBuildTask → ℕ
  | 0, _ => 3
  | _+1, [] => 3
  | budget+1, task::rest => stepCost task +
      selectorTraversalRunCost weight stepCost budget ((task.step weight).2++rest)

theorem selectorTraversalRunCost_le {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (stepCost : SelectorBuildTask → ℕ) (maxStep budget : ℕ)
    (hcost : ∀ task, stepCost task ≤ maxStep) (tasks : List SelectorBuildTask) :
    selectorTraversalRunCost weight stepCost budget tasks ≤ maxStep*budget+3 := by
  induction budget generalizing tasks with
  | zero => simp [selectorTraversalRunCost]
  | succ budget ih =>
    cases tasks with
    | nil => simp [selectorTraversalRunCost]
    | cons task rest =>
      have h := ih ((task.step weight).2++rest)
      have h' := hcost task
      simp only [selectorTraversalRunCost,Nat.mul_succ]
      omega

def selectorTraversalEmission {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ)
    (emit : SelectorBuildTask → List O) : ℕ → List SelectorBuildTask → List O
  | 0, _ => []
  | _+1, [] => []
  | budget+1, task::rest => emit task ++
      selectorTraversalEmission weight emit budget ((task.step weight).2++rest)


/-- Compose deterministic per-task continuations at a statically computed
fuel. Local memory witnesses can depend on the continuation budget. -/
theorem selectorTraversalLoop_continue {w a b : ℕ} {O : Type}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (State : List SelectorBuildTask → List O → (ℤ → BitVec w) → Prop)
    (emit : SelectorBuildTask → List O) (stepCost : SelectorBuildTask → ℕ)
    (hstep : ∀ task rest emitted m, State (task::rest) emitted m → ∀ t,
      ∃ next, State ((task.step weight).2++rest) (emitted++emit task) next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+stepCost task) before.length m = EndStatement.exec
            (before ++ selectorTraversalDriver before.length ++ after) t before.length next)
    (hexit : ∀ emitted m, State [] emitted m → ∀ t,
      ∃ next, State [] emitted next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) (t+3) before.length m =
          EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next)
    (budget : ℕ) (tasks : List SelectorBuildTask) (emitted : List O)
    (m : ℤ → BitVec w) (hstart : State tasks emitted m)
    (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) (t : ℕ) :
    ∃ next, State [] (emitted++selectorTraversalEmission weight emit budget tasks) next ∧
      EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
        (t+selectorTraversalRunCost weight stepCost budget tasks) before.length m = EndStatement.exec
          (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next := by
  induction budget generalizing tasks emitted m with
  | zero =>
    have hnil : tasks = [] := hfin
    subst tasks
    obtain ⟨next,hs,he⟩ := hexit emitted m hstart t
    exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
  | succ budget ih =>
    cases tasks with
    | nil =>
      obtain ⟨next,hs,he⟩ := hexit emitted m hstart t
      exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
    | cons task rest =>
      let remaining := selectorTraversalRunCost weight stepCost budget ((task.step weight).2++rest)
      obtain ⟨mid,hmid,he⟩ := hstep task rest emitted m hstart (t+remaining)
      obtain ⟨next,hstate,hend⟩ := ih _ _ _ hmid hfin
      refine ⟨next,?_,?_⟩
      · simpa [selectorTraversalEmission,List.append_assoc] using hstate
      · simpa only [selectorTraversalRunCost,remaining,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          he.trans hend

def SelectorBuildTask.tag : SelectorBuildTask → Fin 3
  | .visit .. => 0
  | .children .. => 1
  | .outputs .. => 2

def SelectorBuildTask.handler (task : SelectorBuildTask) (entry : ℕ) : ℕ :=
  match task with
  | .visit .. => entry+107
  | .children .. => entry+151
  | .outputs .. => entry+19

def SelectorBuildTask.fetchCost : SelectorBuildTask → ℕ
  | .visit .. => 16
  | .children .. | .outputs .. => 18

/-- The raw driver consumes one represented task and preserves the
representation of the remaining stack. -/
theorem selectorTraversalDriver_fetch_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (t : ℕ) (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hstack : SelectorStackLoaded m stack (task::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+task.fetchCost) before.length m =
        EndStatement.exec P t (task.handler before.length) next ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 task.words ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  obtain ⟨hp,hr,ht⟩ := selectorStackLoaded_split m stack task rest hstack
  let addr := stack+6*(rest.length:ℤ)
  have htag : m (addr+6-6) = BitVec.ofInt w task.tag.val := by
    have h := ht ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩
    have he : task.words.get ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩ = task.tag.val := by
      cases task <;> rfl
    rw [he] at h
    simpa [addr] using h
  obtain ⟨next,he,hp',hdata,hframe⟩ := selectorTraversalDriver_fetch before after m stack
    (addr+6) task.tag t hw hbase (by dsimp [addr]; omega) hfit h₁ hs hp htag
  refine ⟨next,?_,⟨?_,?_⟩,?_,hframe⟩
  · cases task <;> simpa [SelectorBuildTask.tag,SelectorBuildTask.fetchCost,SelectorBuildTask.handler] using he
  · simpa [addr] using hp'
  · intro i
    have hx : 44 ≤ stack+(i.val:ℤ) := by omega
    exact (hframe _ (by omega) (by omega) (Or.inr (by omega))).trans (hr i)
  · intro i
    let j : Fin 6 := i.cast task.words_length
    have hv := hdata j
    have hw' := ht i
    have haddr : addr+6-6+(j.val:ℤ) = stack+6*(rest.length:ℤ)+i.val := by simp [addr,j]
    rw [haddr] at hv
    simpa [j] using hv.trans hw'


/-- Exact cost of a task, including fetch and its actual return jump. -/
def selectorTraversalStepCost (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit 0 .. => 34
  | .visit (_+1) .. => 44
  | .children _ _ _ _ digit => if digit < b then 55 else 21
  | .outputs n _ index head _ =>
    if index < a^(n+1) then 29*b+62+(if head+1 < a then 12 else 15) else 23

theorem selectorTraversalStepCost_le (a b : ℕ) (task : SelectorBuildTask) :
    selectorTraversalStepCost a b task ≤ 29*b+77 := by
  cases task with
  | visit n _ _ _ => cases n <;> simp [selectorTraversalStepCost]
  | children _ _ _ _ _ => simp only [selectorTraversalStepCost]; split <;> omega
  | outputs _ _ _ _ _ => simp only [selectorTraversalStepCost]; split <;> (try split) <;> omega

theorem selectorTraversalDriver_empty_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (t : ℕ)
    (hw : 0 < w) (hs : m 21 = BitVec.ofInt w stack) (hjump : (m 4).toInt < 0)
    (hstack : SelectorStackLoaded m stack []) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let next := Function.update m 28 0
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) next ∧ SelectorStackLoaded next stack [] := by
  have hp : m 20 = BitVec.ofInt w stack := by simpa using hstack.1
  refine ⟨selectorTraversalDriver_empty before after m stack t hw hs hp hjump,?_,?_⟩
  · simpa using hp
  · intro i
    exact i.elim0


theorem selectorStackData_transport {w : ℕ} {m m' : ℤ → BitVec w} (p : ℤ) (words : List ℕ)
    (h : SelectorStackData m p words) (hf : ∀ x : ℤ, p ≤ x → x < p+words.length → m' x = m x) :
    SelectorStackData m' p words := by
  intro j
  have hj : (j.val:ℤ) < words.length := by exact_mod_cast j.isLt
  exact (hf (p+j.val) (by omega) (by omega)).trans (h j)

theorem selectorTraversalDriver_enter_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack : ℤ) (n base ib stride t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hstack : SelectorStackLoaded m stack (.visit (n+1) base ib stride::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
    ∃ next, EndStatement.exec P (t+44) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit (n+1) base ib stride
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+28) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have ht : mid 41 = 2 := (hframe 41 (by decide) (by decide) (Or.inr (by decide))).trans htag
  have hd23 : mid 23 = BitVec.ofInt w (n+1:ℕ) := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := selectorTraversalDriver_enter before after mid
    n base ib stride t p (by omega) (by dsimp [p]; omega) hfit hnfit
    hm.1 hm1 hm2 hj ht hd23 hd24 hd25 hd26
  let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    change SelectorStackData next p ((SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words)
    exact hpayload
  refine ⟨next,?_,?_,?_⟩
  · exact hf.trans he
  · apply selectorStackLoaded_replace next stack fresh rest
    · exact hptr
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by dsimp [p]; omega)).trans
      (hframe x (by omega) (by omega) h.2.2.2)


theorem selectorTraversalDriver_child_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack spaceTable offsetTable : ℤ) (n base ib stride digit t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hdigit : digit < b) (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
    ∃ next, EndStatement.exec P (t+55) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+37) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm31 : mid 31 = BitVec.ofInt w spaceTable :=
    (hframe 31 (by decide) (by decide) (Or.inr (by decide))).trans hst
  have hm32 : mid 32 = BitVec.ofInt w offsetTable :=
    (hframe 32 (by decide) (by decide) (Or.inr (by decide))).trans hot
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd22 : mid 22 = 1 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := selectorTraversalDriver_child before after mid
    a b n base ib stride digit t p spaceTable offsetTable (by omega) (by dsimp [p]; omega)
    hfit hdigit hbfit ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩ hm31 hm32
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hspace)
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hoffset)
    hm.1 hm1 hm2 hj hd22 hm33 hd23 hd24 hd25 hd26 hd27
  let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
  have hfresh : fresh = [.visit n (selectorTraceChildBase a b n base ⟨digit,hdigit⟩)
        (ib+stride*digit) (stride*b), .children n base ib stride (digit+1)] := by
    simp [fresh,SelectorBuildTask.step,hdigit]
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    rw [hfresh]
    exact hpayload
  refine ⟨next,hf.trans he,?_,?_⟩
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 36 ∧ x ≠ 37 ∧ x ≠ 38 ∧
        (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by dsimp [p]; omega)).trans (hframe x (by omega) (by omega) h.2.2.2.2.2.2.2.2)


theorem selectorTraversalDriver_leaf_loaded {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack p zero : ℤ) (base ib stride t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hp : m 0 = BitVec.ofInt w p) (hz : m 35 = BitVec.ofInt w zero)
    (hstack : SelectorStackLoaded m stack (.visit 0 base ib stride::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+34) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack rest ∧
      next 0 = BitVec.ofInt w (p+6) ∧
      (selectorLeafRecord base ib zero).Loaded next p ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < p ∨ p+6 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit 0 base ib stride
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+18) hw hbase (by omega) h₁ hs hstack
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm0 : mid 0 = BitVec.ofInt w p := (hframe 0 (by decide) (by decide) (Or.inl (by decide))).trans hp
  have hm35 : mid 35 = BitVec.ofInt w zero := (hframe 35 (by decide) (by decide) (Or.inr (by decide))).trans hz
  have hd23 : mid 23 = 0 := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hrec,hend'⟩ := selectorTraversalDriver_leaf before after mid p base ib zero t
    (by omega) (by omega) hend hm0 hm1 hm2 hj hd23 hd24 hd25 hm35
  refine ⟨next,hf.trans he,⟨?_,?_⟩,hptr,hrec,?_⟩
  · rw [hend' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl hxh
    rw [selectorStackWords_length] at hxh
    have hxp : x < p := by push_cast at hxh; omega
    exact hend' x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hxp)
  · intro x hx ho
    have h : x ≠ 0 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 10 ∧ x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend' x (by omega) (by omega) (by omega) (by omega) (by omega) ho).trans
      (hframe x (by omega) (by omega) h.2.2.2.2.2.2)

theorem selectorTraversalDriver_endChildren_loaded {w a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (stack : ℤ) (n base ib stride digit t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hdigit : b ≤ digit) (hdfit : (digit:ℤ)-b < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+21) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.children n base ib stride digit).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+3) hw hbase hfit h₁ hs hstack
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  have he := selectorTraversalDriver_endChildren before after mid b digit t (by omega) hdigit hdfit hj hm33 hd27
  let next := Function.update mid 28 (BitVec.ofInt w ((digit:ℤ)-b))
  have hn : ¬digit < b := by omega
  refine ⟨next,hf.trans he,?_,?_⟩
  · simp only [SelectorBuildTask.step,hn]
    refine ⟨hm.1,?_⟩
    apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact Function.update_of_ne (by omega) _ _
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (Function.update_of_ne hx'.2.1 _ _).trans (hframe x hx'.1 hx'.2.1 hx'.2.2)


/-- Fetch an output task and test its numeric bound using the runtime power
table. The task fields remain available in the output handler registers. -/
theorem selectorTraversalDriver_outputGate_loaded {w a : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let e := before.length
    let P := before ++ selectorTraversalDriver e ++ after
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 22 else 23
    ∃ next, EndStatement.exec P (t+cost) e m = EndStatement.exec P t target next ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 (SelectorBuildTask.outputs n base index head tail).words ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let gateCost := if index < a^(n+1) then 4 else 5
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_fetch_loaded before after m stack
    task rest (t+gateCost) hw hbase hfit h₁ hs hstack
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm42 : mid 42 = BitVec.ofInt w powTable :=
    (hframe 42 (by decide) (by decide) (Or.inr (by decide))).trans hpt
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have he := selectorTraversalDriver_outputGate before after mid a n index t powTable
    (by omega) ⟨by omega,hpf.2⟩ hlo hhi hj hd23 hd25 hm42
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hpow)
  let next := Function.update (Function.update mid 43 (BitVec.ofInt w (a^(n+1):ℕ)))
    28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hn (x : ℤ) (h28 : x ≠ 28) (h43 : x ≠ 43) : next x = mid x := by
    simp [next,h28,h43]
  refine ⟨next,?_,⟨?_,?_⟩,?_,?_⟩
  · have hcost : gateCost+task.fetchCost = (if index < a^(n+1) then 22 else 23) := by
      simp [gateCost,task,SelectorBuildTask.fetchCost]; split <;> rfl
    change EndStatement.exec _ (t+(if index < a^(n+1) then 22 else 23)) before.length m = _
    rw [← hcost,← Nat.add_assoc]
    exact hf.trans he
  · rw [hn 20 (by decide) (by decide)]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact hn x (by omega) (by omega)
  · intro i
    have hi : (i.val:ℤ) < 6 := by
      have hh : i.val < 6 := by simpa only [SelectorBuildTask.words_length] using i.isLt
      exact_mod_cast hh
    exact (hn _ (by omega) (by omega)).trans (hd i)
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ x ≠ 43 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hn x hx'.2.1 hx'.2.2.1).trans (hframe x hx'.1 hx'.2.1 hx'.2.2.2)


theorem selectorTraversalDriver_outputLive_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack p temp coeff powTable spaceTable offsetTable : ℤ)
    (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p)
    (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hi : index < a^(n+1)) (hh : head < a)
    (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hpowfit : (a^(n+1):ℕ) ≤ (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hpt : m 42 = BitVec.ofInt w powTable) (hst : m 31 = BitVec.ofInt w spaceTable)
    (hot : m 32 = BitVec.ofInt w offsetTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hrp : m 0 = BitVec.ofInt w p) (htemp : m 5 = BitVec.ofInt w temp)
    (hc : m 34 = BitVec.ofInt w coeff) (hb : m 33 = BitVec.ofInt w b) (ha : m 39 = BitVec.ofInt w a)
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let task := SelectorBuildTask.outputs n base index head tail
    let P := before ++ selectorTraversalDriver before.length ++ after
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ next, EndStatement.exec P (t+selectorTraversalStepCost a b task) before.length m =
        EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack ((task.step weight).2++rest) ∧
      next 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded next p ∧
      (∀ i : Fin b, selectorRecordsLoaded next (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let advance := if head+1 < a then 12 else 15
  let post := t+(29*b+40+advance)
  let pStack := stack+6*(rest.length:ℤ)
  have hlt : (index:ℤ) < (a^(n+1):ℕ) := by exact_mod_cast hi
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  obtain ⟨mid,hf,hm,hd,hframe⟩ := selectorTraversalDriver_outputGate_loaded before after m
    stack powTable n base index head tail post rest hw hbase (by omega) hpf
    (by omega) (by omega) h₁ hs hjump hpt hpow hstack
  have hj : (mid 4).toInt < 0 := by rw [hframe 4 (Or.inr (by decide))]; exact hjump
  have hd22 : mid 22 = 2 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w head := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w tail := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hpr,hs',hdata,hclear,hterms,hfr⟩ :=
    selectorTraversalDriver_outputLive before after mid a b n base index head tail t p pStack temp
      coeff spaceTable offsetTable hi hh (by omega) ha' (by dsimp [pStack]; omega) hfit hend
      ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩
      ((hframe 31 (Or.inr (by decide))).trans hst) ((hframe 32 (Or.inr (by decide))).trans hot)
      ((hframe _ (Or.inl (Or.inr hsp.1))).trans hspace) ((hframe _ (Or.inl (Or.inr hof.1))).trans hoffset)
      ((hframe 0 (Or.inr (by decide))).trans hrp) hm.1
      ((hframe 1 (Or.inr (by decide))).trans h₁) ((hframe 2 (Or.inr (by decide))).trans h₂) hj
      ((hframe 5 (Or.inr (by decide))).trans htemp) hd22 hd23 hd24 hd25 hd26 hd27
      ((hframe 33 (Or.inr (by decide))).trans hb) ((hframe 34 (Or.inr (by decide))).trans hc)
      ((hframe 39 (Or.inr (by decide))).trans ha)
  let fresh := (task.step weight).2
  have hfresh : fresh = [.outputs n base (index+1)
      (selectorNextRank a head tail).1 (selectorNextRank a head tail).2] := by
    simp [fresh,task,SelectorBuildTask.step,hi,hh]
  refine ⟨next,?_,?_,hpr,hclear,hterms,?_⟩
  · let P := before ++ selectorTraversalDriver before.length ++ after
    have hm' : EndStatement.exec P (post+22) before.length m =
        EndStatement.exec P post (before.length+24) mid := by simpa [hi,P] using hf
    have hex := hm'.trans he
    have htime : post+22 = t+selectorTraversalStepCost a b task := by
      simp [post,task,selectorTraversalStepCost,hi,← show (if head+1 < a then 12 else 15) = advance from rfl]
      omega
    rw [htime] at hex
    exact hex
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      have hxp : x < pStack := by dsimp [pStack]; push_cast at hxh; omega
      exact hfr x (Or.inl (by omega)) (Or.inl hxp) (Or.inl (by dsimp [pStack] at hxp; omega))
    · rw [hfresh]
      exact hdata
  · intro x hx hstack' hp'
    have hx' : (x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42] := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    exact (hfr x hx (by dsimp [pStack]; omega) hp').trans (hframe x hx')


theorem selectorTraversalDriver_endOutputs_loaded {w a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail t : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hindex : a^(n+1) ≤ index) (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, EndStatement.exec P (t+23) before.length m = EndStatement.exec P t before.length next ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.outputs n base index head tail).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hini : ((a^(n+1):ℕ):ℤ) ≤ index := by exact_mod_cast hindex
  obtain ⟨next,he,hs',_,hf⟩ := selectorTraversalDriver_outputGate_loaded before after m
    stack powTable n base index head tail t rest hw hbase hfit hpf (by omega) hhi h₁ hs hjump hpt hpow hstack
  have hn : ¬index < a^(n+1) := by omega
  refine ⟨next,by simpa [hn] using he,?_,hf⟩
  simpa [SelectorBuildTask.step,hn] using hs'

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Addresses used for table lookup and signed loop guards stay within
the initial depth and the corresponding radix counters. -/
def SelectorBuildTask.bounded (a b depth : ℕ) : SelectorBuildTask → Prop
  | .visit n .. => n ≤ depth
  | .children n _ _ _ d => n < depth ∧ d ≤ b
  | .outputs n _ index _ _ => n < depth ∧ index ≤ a^(n+1)

theorem SelectorBuildTask.step_bounded {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (depth : ℕ) (task : SelectorBuildTask) (ht : task.bounded a b depth) :
    ∀ next ∈ (task.step weight).2, next.bounded a b depth := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => simp [SelectorBuildTask.step]
    | succ n =>
      have h : n < depth := ht
      simp [SelectorBuildTask.step,SelectorBuildTask.bounded,h]
  | children n base ib stride d =>
    have hn : n < depth := ht.1
    by_cases hd : d < b
    · have h₁ : n ≤ depth := by omega
      have h₂ : d+1 ≤ b := hd
      simp [SelectorBuildTask.step,hd,SelectorBuildTask.bounded,h₁,hn,h₂]
    · simp [SelectorBuildTask.step,hd]
  | outputs n base i head tail =>
    by_cases hi : i < a^(n+1)
    · by_cases hh : head < a
      · have hn : n < depth := ht.1
        have h' : i+1 ≤ a^(n+1) := hi
        simp [SelectorBuildTask.step,hi,hh,SelectorBuildTask.bounded,hn,h']
      · simp [SelectorBuildTask.step,hi,hh]
    · simp [SelectorBuildTask.step,hi]

theorem selectorTraversalRemainingFuel_cons {a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (ht : task.Valid a) :
    ((((task.step weight).2++rest).map (SelectorBuildTask.fuel a b)).sum)+1 =
      (((task::rest).map (SelectorBuildTask.fuel a b)).sum) := by
  have h := SelectorBuildTask.step_fuel weight task ht
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

/-- A record reserve of one full dot per pending virtual task covers each
execution branch. This intentionally charges non-emitting cases as well. -/
theorem selectorTraversalRecordReserve_step {cap p count next limit : ℤ}
    (hsize : count ≤ cap) (hbudget : p+cap*(next+1) < limit) :
    p+count+cap*next < limit := by
  rw [mul_add,mul_one] at hbudget
  omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Explicit coefficient cells allow repeated coefficient values at
different row positions. -/
def selectorPositionalMaddRecords {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) : List SelectorRecord :=
  (List.ofFn fun j => selectorMaddRecords temp (coefficient j) (source j) dest).flatten

def selectorPositionalDotRecords {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) : List SelectorRecord :=
  selectorClearRecord dest :: selectorPositionalMaddRecords temp dest source coefficient

theorem selectorPositionalMaddRecords_length {n : ℕ} (temp : ℤ) (dest : ℕ)
    (source : Fin n → ℕ) (coefficient : Fin n → ℤ) :
    (selectorPositionalMaddRecords temp dest source coefficient).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons,List.length_append]
    change 2+(selectorPositionalMaddRecords temp dest (fun j => source j.succ)
      (fun j => coefficient j.succ)).length = _
    rw [ih]
    omega

private theorem selectorMaddRecordPair_eval {w : ℕ} (m : ℤ → BitVec w) (temp coef : ℤ)
    (dest src : ℕ) (ht : (dest:ℤ) ≠ temp) :
    (selectorMaddRecords temp coef src dest).foldl (fun state r => r.apply state) m =
      Function.update (Function.update m temp (m coef*m src)) dest (m dest+m coef*m src) := by
  simp [selectorMaddRecords,SelectorRecord.apply,Function.update_of_ne ht]

private theorem selectorPositionalMaddRecords_run {w n : ℕ} {I : Type}
    (input : I → ℤ) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ) (weight : Fin n → ℤ)
    (ht : (dest:ℤ) ≠ temp) (hs : ∀ j, (source j:ℤ) ≠ temp)
    (hc : ∀ j, coefficient j ≠ temp ∧ coefficient j ≠ dest)
    (hw : ∀ j, m (coefficient j) = BitVec.ofInt w (weight j))
    (hmem : ∀ x : ℕ, (x:ℤ) ≠ temp → m x = BitVec.ofInt w (mem x)) :
    ∀ x : ℕ, (x:ℤ) ≠ temp →
      (selectorPositionalMaddRecords temp dest source coefficient).foldl
        (fun state r => r.apply state) m x =
      BitVec.ofInt w
        (SelectorTraceOp.run input (List.ofFn fun j => .madd dest (source j) (weight j)) mem x) := by
  induction n generalizing m mem with
  | zero => exact hmem
  | succ n ih =>
    intro x hx
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons,List.foldl_append,
      SelectorTraceOp.run_cons]
    rw [selectorMaddRecordPair_eval m temp (coefficient 0) dest (source 0) ht]
    let m' := Function.update (Function.update m temp (m (coefficient 0)*m (source 0))) dest
      (m dest+m (coefficient 0)*m (source 0))
    let mem' := SelectorTraceOp.step input mem (.madd dest (source 0) (weight 0))
    have hm' (y : ℕ) (hy : (y:ℤ) ≠ temp) : m' y = BitVec.ofInt w (mem' y) := by
      by_cases h : y = dest
      · subst y
        dsimp only [m']
        rw [Function.update_self,hmem dest ht,hw 0,hmem _ (hs 0)]
        simp [mem',SelectorTraceOp.step,BitVec.ofInt_add,BitVec.ofInt_mul]
      · have h' : (y:ℤ) ≠ dest := by exact_mod_cast h
        simp [m',mem',SelectorTraceOp.step,Function.update_of_ne h',Function.update_of_ne hy,
          Function.update_of_ne h,hmem y hy]
    have hcoeff' (j : Fin n) : m' (coefficient j.succ) = BitVec.ofInt w (weight j.succ) := by
      rw [show m' (coefficient j.succ) = m (coefficient j.succ) from by
        simp only [m',Function.update_of_ne (hc j.succ).1,Function.update_of_ne (hc j.succ).2]]
      exact hw j.succ
    exact ih m' mem' (fun j => source j.succ) (fun j => coefficient j.succ) (fun j => weight j.succ)
      (fun j => hs j.succ) (fun j => hc j.succ) hcoeff' hm' x hx

/-- Running the positional records simulates the same dot product in
word arithmetic. Repeated coefficients need only carry the same value. -/
theorem selectorPositionalDotRecords_run {w n : ℕ} {I : Type}
    (input : I → ℤ) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ) (weight : Fin n → ℤ)
    (ht : (dest:ℤ) ≠ temp) (hs : ∀ j, (source j:ℤ) ≠ temp)
    (hc : ∀ j, coefficient j ≠ temp ∧ coefficient j ≠ dest)
    (hw : ∀ j, m (coefficient j) = BitVec.ofInt w (weight j))
    (hmem : ∀ x : ℕ, (x:ℤ) ≠ temp → m x = BitVec.ofInt w (mem x)) :
    ∀ x : ℕ, (x:ℤ) ≠ temp →
      (selectorPositionalDotRecords temp dest source coefficient).foldl
        (fun state r => r.apply state) m x =
      BitVec.ofInt w (SelectorTraceOp.run input (selectorTraceDot dest source weight) mem x) := by
  let m' := Function.update m (dest:ℤ) 0
  let mem' := Function.update mem dest 0
  have hclear : (selectorClearRecord (dest:ℤ)).apply m = m' := by
    simp [selectorClearRecord,SelectorRecord.apply,m']
  have hm' (x : ℕ) (hx : (x:ℤ) ≠ temp) : m' x = BitVec.ofInt w (mem' x) := by
    by_cases h : x = dest
    · subst x
      simp [m',mem']
    · have h' : (x:ℤ) ≠ dest := by exact_mod_cast h
      rw [show m' x = m x from Function.update_of_ne h' _ _,
        show mem' x = mem x from Function.update_of_ne h _ _,hmem x hx]
  have hc' (j : Fin n) : m' (coefficient j) = BitVec.ofInt w (weight j) :=
    (Function.update_of_ne (hc j).2 _ _).trans (hw j)
  intro x hx
  simp only [selectorPositionalDotRecords,List.foldl_cons,selectorTraceDot,SelectorTraceOp.run_cons,hclear]
  exact selectorPositionalMaddRecords_run input m' mem' temp dest source coefficient weight
    ht hs hc hc' hm' x hx


theorem selectorRecordsLoaded_append {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (xs ys : List SelectorRecord) (hx : selectorRecordsLoaded m p xs)
    (hy : selectorRecordsLoaded m (p+6*(xs.length:ℤ)) ys) :
    selectorRecordsLoaded m p (xs++ys) := by
  intro i
  by_cases hi : i.val < xs.length
  · have hget : (xs++ys)[i.val] = xs[i.val] := List.getElem_append_left hi
    change (xs++ys)[i.val].Loaded m _
    rw [hget]
    exact hx ⟨i.val,hi⟩
  · have ht : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    have hget : (xs++ys)[i.val] = ys[j.val] := List.getElem_append_right (by omega)
    have hj : (j.val:ℤ) = (i.val:ℤ)-xs.length := Int.ofNat_sub (by omega)
    have he : p+6*(xs.length:ℤ)+6*(j.val:ℤ) = p+6*(i.val:ℤ) := by rw [hj]; omega
    have hf := hy j
    rw [he] at hf
    change (xs++ys)[i.val].Loaded m _
    rw [hget]
    exact hf

private theorem selectorPositionalMaddRecords_loaded {w n : ℕ} (m : ℤ → BitVec w)
    (p temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ)
    (h : ∀ i : Fin n, selectorRecordsLoaded m (p+12*(i.val:ℤ))
      (selectorMaddRecords temp (coefficient i) (source i) dest)) :
    selectorRecordsLoaded m p (selectorPositionalMaddRecords temp dest source coefficient) := by
  induction n generalizing p with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [selectorPositionalMaddRecords,List.ofFn_succ,List.flatten_cons]
    apply selectorRecordsLoaded_append
    · simpa using h 0
    · have hlen : (selectorMaddRecords temp (coefficient 0) (source 0) dest).length = 2 := rfl
      rw [hlen]
      have h' (i : Fin n) : selectorRecordsLoaded m (p+12+12*(i.val:ℤ))
          (selectorMaddRecords temp (coefficient i.succ) (source i.succ) dest) := by
        have he : p+12*((i.succ).val:ℤ) = p+12+12*(i.val:ℤ) := by simp; omega
        simpa only [he] using h i.succ
      exact ih (p+12) (fun j => source j.succ) (fun j => coefficient j.succ) h'

/-- Convert the separate reset and term contracts of the raw emitter to
the contiguous record sequence expected by the fixed interpreter. -/
theorem selectorPositionalDotRecords_loaded {w n : ℕ} (m : ℤ → BitVec w)
    (p temp : ℤ) (dest : ℕ) (source : Fin n → ℕ) (coefficient : Fin n → ℤ)
    (hc : (selectorClearRecord dest).Loaded m p)
    (ht : ∀ i : Fin n, selectorRecordsLoaded m (p+6+12*(i.val:ℤ))
      (selectorMaddRecords temp (coefficient i) (source i) dest)) :
    selectorRecordsLoaded m p (selectorPositionalDotRecords temp dest source coefficient) := by
  change selectorRecordsLoaded m p ([selectorClearRecord dest] ++
    selectorPositionalMaddRecords temp dest source coefficient)
  apply selectorRecordsLoaded_append
  · intro i
    fin_cases i
    change (selectorClearRecord (dest:ℤ)).Loaded m (p+6*(0:ℤ))
    simpa only [mul_zero,add_zero] using hc
  · exact selectorPositionalMaddRecords_loaded m (p+6) temp dest source coefficient ht

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Fixed parameters and disjoint arenas for the record generator.
The three depth tables occupy initialized memory below the stack. -/
structure SelectorGeneratorConfig (w a b : ℕ) where
  depth : ℕ
  stack : ℤ
  records : ℤ
  temp : ℤ
  zero : ℤ
  coefficient : ℤ
  power : ℤ
  space : ℤ
  offset : ℤ
  wordWidth : 3 ≤ w
  positive : 0 < a
  baseFit : (b:ℤ) ≤ (2:ℤ)^(w-1)
  powerFit : (a^depth:ℕ) ≤ (2:ℤ)^(w-1)
  depthFit : (depth:ℤ) < (2:ℤ)^(w-1)
  stackLow : 44 ≤ stack
  stackHigh : stack+6*(2*(depth:ℤ)+1) ≤ records
  powerAddress : ∀ n : ℕ, n < depth → 44 ≤ power+n ∧ power+n < stack
  spaceAddress : ∀ n : ℕ, n < depth → 44 ≤ space+n ∧ space+n < stack
  offsetAddress : ∀ n : ℕ, n < depth → 44 ≤ offset+n ∧ offset+n < stack

namespace SelectorGeneratorConfig

variable {w a b : ℕ}

def fixed (c : SelectorGeneratorConfig w a b) : List (ℤ × ℤ) :=
  [(1,1),(2,0),(4,-1),(5,c.temp),(21,c.stack),(31,c.space),(32,c.offset),
   (33,b),(34,c.coefficient),(35,c.zero),(39,a),(41,2),(42,c.power)]

def Registers (c : SelectorGeneratorConfig w a b) (m : ℤ → BitVec w) : Prop :=
  ∀ x v : ℤ, (x,v) ∈ c.fixed → m x = BitVec.ofInt w v

def Tables (c : SelectorGeneratorConfig w a b) (m : ℤ → BitVec w) : Prop :=
  ∀ n : ℕ, n < c.depth →
    m (c.power+n) = BitVec.ofInt w (a^(n+1):ℕ) ∧
    m (c.space+n) = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    m (c.offset+n) = BitVec.ofInt w (selectorTraceOffset a b n)

def dot (c : SelectorGeneratorConfig w a b) (n base index head tail : ℕ)
    (hi : index < a^(n+1)) : List SelectorRecord :=
  selectorPositionalDotRecords c.temp (selectorTraceAddress a b (n+1) base ⟨index,hi⟩)
    (fun j : Fin b => base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n)
    (fun j => c.coefficient+head*b+j.val)

def emit (c : SelectorGeneratorConfig w a b) : SelectorBuildTask → List SelectorRecord
  | .visit 0 base ib _ => [selectorLeafRecord base ib c.zero]
  | .outputs n base index head tail =>
    if h : index < a^(n+1) then c.dot n base index head tail h else []
  | _ => []

@[simp] theorem dot_length (c : SelectorGeneratorConfig w a b) (n base index head tail : ℕ)
    (hi : index < a^(n+1)) : (c.dot n base index head tail hi).length = 1+2*b := by
  simp [dot,selectorPositionalDotRecords,selectorPositionalMaddRecords_length,Nat.add_comm]

theorem emit_length_le (c : SelectorGeneratorConfig w a b) (task : SelectorBuildTask) :
    (c.emit task).length ≤ 1+2*b := by
  cases task with
  | visit n base ib stride => cases n <;> simp [emit]
  | children n base ib stride digit => simp [emit]
  | outputs n base index head tail => simp only [emit]; split <;> simp

def cursor (c : SelectorGeneratorConfig w a b) (records : List SelectorRecord) : ℤ :=
  c.records+6*(records.length:ℤ)

def pending (a b : ℕ) (tasks : List SelectorBuildTask) : ℕ :=
  (tasks.map (SelectorBuildTask.fuel a b)).sum

structure State (c : SelectorGeneratorConfig w a b)
    (tasks : List SelectorBuildTask) (records : List SelectorRecord) (m : ℤ → BitVec w) : Prop where
  stack : SelectorStackLoaded m c.stack tasks
  stackBudget : selectorStackBudget (2*c.depth) tasks
  valid : ∀ task ∈ tasks, task.Valid a
  bounded : ∀ task ∈ tasks, task.bounded a b c.depth
  registers : c.Registers m
  tables : c.Tables m
  cursor : m 0 = BitVec.ofInt w (c.cursor records)
  loaded : selectorRecordsLoaded m c.records records
  reserve : c.cursor records+6*(1+2*(b:ℤ))*pending a b tasks < (2:ℤ)^(w-1)

private theorem wordLimit_pos (w : ℕ) : (0:ℤ) < 2^(w-1) := by
  positivity

private theorem leftFit (c : SelectorGeneratorConfig w a b) :
    (a:ℤ) ≤ (2:ℤ)^(w-1) ∨ c.depth = 0 := by
  by_cases n : c.depth = 0
  · exact Or.inr n
  · left
    have hp := Nat.pow_le_pow_right c.positive (show 1 ≤ c.depth by omega)
    have ha : a ≤ a^c.depth := by simpa using hp
    exact (by exact_mod_cast ha : (a:ℤ) ≤ (a^c.depth:ℕ)).trans c.powerFit

private theorem liveFit (c : SelectorGeneratorConfig w a b) (n : ℕ) (hn : n < c.depth) :
    ((a^(n+1):ℕ):ℤ) ≤ (2:ℤ)^(w-1) := by
  have hp := Nat.pow_le_pow_right c.positive (show n+1 ≤ c.depth by omega)
  exact (by exact_mod_cast hp : ((a^(n+1):ℕ):ℤ) ≤ (a^c.depth:ℕ)).trans c.powerFit

private theorem stable_register {c : SelectorGeneratorConfig w a b} {x v : ℤ}
    (hx : (x,v) ∈ c.fixed) : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) := by
  simp [fixed] at hx
  simp
  aesop

private theorem loaded_frame {m m' : ℤ → BitVec w} (p : ℤ) (rs : List SelectorRecord)
    (h : selectorRecordsLoaded m p rs)
    (hf : ∀ x : ℤ, p ≤ x → x < p+6*(rs.length:ℤ) → m' x = m x) :
    selectorRecordsLoaded m' p rs := by
  intro i
  have hi : (i.val:ℤ) < rs.length := by exact_mod_cast i.isLt
  have q := h i
  unfold SelectorRecord.Loaded at q ⊢
  rw [hf (p+6*i.val) (by omega) (by omega),
    hf (p+6*i.val+1) (by omega) (by omega), hf (p+6*i.val+2) (by omega) (by omega),
    hf (p+6*i.val+3) (by omega) (by omega), hf (p+6*i.val+4) (by omega) (by omega),
    hf (p+6*i.val+5) (by omega) (by omega)]
  exact q

private theorem State.next {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord}
    {m m' : ℤ → BitVec w} (weight : Fin a → Fin b → ℤ)
    (h : c.State (task::rest) records m)
    (hstack : SelectorStackLoaded m' c.stack ((task.step weight).2++rest))
    (hcursor : m' 0 = BitVec.ofInt w (c.cursor records+6*((c.emit task).length:ℤ)))
    (hloaded : selectorRecordsLoaded m' (c.cursor records) (c.emit task))
    (hframe : ∀ x : ℤ, (x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) → x < c.cursor records → m' x = m x) :
    c.State ((task.step weight).2++rest) (records++c.emit task) m' := by
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hp : c.records ≤ c.cursor records := le_add_of_nonneg_right (by positivity)
  have hs : c.stack ≤ c.records := by have hh := c.stackHigh; omega
  have hcursor' : c.cursor (records++c.emit task) = c.cursor records+6*((c.emit task).length:ℤ) := by
    simp [SelectorGeneratorConfig.cursor]
    ring
  refine ⟨hstack,selectorStackBudget_step weight task rest h.stackBudget,?_,?_,?_,?_,by rwa [hcursor'],?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact SelectorBuildTask.step_preserves_valid weight c.positive task hvalid q hq
    · exact h.valid q (List.mem_cons_of_mem _ hq)
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact task.step_bounded weight c.depth hbounded q hq
    · exact h.bounded q (List.mem_cons_of_mem _ hq)
  · intro x v hx
    have hx' := stable_register hx
    have hsmall : x < c.cursor records := by
      simp at hx'
      rcases hx' with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> have hlow := c.stackLow <;> omega
    exact (hframe x (Or.inl hx') hsmall).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp',hs',ho'⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    exact ⟨(hframe _ (Or.inr ⟨hpa.1,Or.inl hpa.2⟩) (by omega)).trans hp',
      (hframe _ (Or.inr ⟨hsa.1,Or.inl hsa.2⟩) (by omega)).trans hs',
      (hframe _ (Or.inr ⟨hoa.1,Or.inl hoa.2⟩) (by omega)).trans ho'⟩
  · apply selectorRecordsLoaded_append
    · exact loaded_frame c.records records h.loaded fun x hx hxc =>
        hframe x (Or.inr ⟨by have hlow := c.stackLow; omega,Or.inr hx⟩) hxc
    · exact hloaded
  · have hz := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hz' : (pending a b (task::rest):ℤ) = (pending a b ((task.step weight).2++rest):ℤ)+1 := by
      unfold pending
      exact_mod_cast hz.symm
    have hf := h.reserve
    rw [hz'] at hf
    rw [hcursor']
    apply selectorTraversalRecordReserve_step _ hf
    have hl := c.emit_length_le task
    have hl' : ((c.emit task).length:ℤ) ≤ 1+2*(b:ℤ) := by exact_mod_cast hl
    omega


theorem step {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord} {m : ℤ → BitVec w}
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr)
    (h : c.State (task::rest) records m) (t : ℕ) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, c.State ((task.step weight).2++rest) (records++c.emit task) next ∧
      EndStatement.exec P (t+selectorTraversalStepCost a b task) before.length m =
        EndStatement.exec P t before.length next ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ c.cursor records+6*(1+2*(b:ℤ)) ≤ x) → next x = m x) := by
  let p := c.cursor records
  let Q := (2:ℤ)^(w-1)
  have hpos : 0 < Q := wordLimit_pos w
  have hp : c.records ≤ p := le_add_of_nonneg_right (by positivity)
  have hl := c.stackLow
  have hh := c.stackHigh
  have hw := c.wordWidth
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hr := h.registers
  have h1 : m 1 = 1 := hr 1 1 (by simp [fixed])
  have h2 : m 2 = 0 := hr 2 0 (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    rw [hr 4 (-1) (by simp [fixed]),BitVec.toInt_ofInt_eq_self (by omega)
      (show -Q ≤ -1 by omega) (show -1 < Q by omega)]
    decide
  have hs : m 21 = BitVec.ofInt w c.stack := hr 21 _ (by simp [fixed])
  have hb : m 33 = BitVec.ofInt w b := hr 33 _ (by simp [fixed])
  have hpow : m 42 = BitVec.ofInt w c.power := hr 42 _ (by simp [fixed])
  have hspace : m 31 = BitVec.ofInt w c.space := hr 31 _ (by simp [fixed])
  have hoffset : m 32 = BitVec.ofInt w c.offset := hr 32 _ (by simp [fixed])
  have hc : m 34 = BitVec.ofInt w c.coefficient := hr 34 _ (by simp [fixed])
  have ha : m 39 = BitVec.ofInt w a := hr 39 _ (by simp [fixed])
  have htemp : m 5 = BitVec.ofInt w c.temp := hr 5 _ (by simp [fixed])
  have hzero : m 35 = BitVec.ofInt w c.zero := hr 35 _ (by simp [fixed])
  have htag : m 41 = 2 := hr 41 2 (by simp [fixed])
  have hcharge : p+6+12*(b:ℤ) < Q := by
    have hr := h.reserve
    have he := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hn : 1 ≤ pending a b (task::rest) := by rw [pending,← he]; omega
    have hn' : 1 ≤ (pending a b (task::rest):ℤ) := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 6*(1+2*(b:ℤ)))
    simp only [mul_one] at hm
    change p+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) < Q at hr
    omega
  have hstackEnd : c.stack+6*(rest.length:ℤ)+6 ≤ c.records := by
    have hs' := selectorStackBudget_length h.stackBudget
    have hlen : ((task::rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hlen
    omega
  have htop : c.stack+6*(rest.length:ℤ)+6 < Q := by omega
  have hnextEnd : c.stack+6*(rest.length:ℤ)+6*((task.step weight).2.length:ℤ) ≤ c.records := by
    have hs' := selectorStackBudget_length (selectorStackBudget_step weight task rest h.stackBudget)
    have hlen : (((task.step weight).2++rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_append,Nat.cast_add] at hlen
    omega
  have hf (x : ℤ)
      (hx : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) :
      ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) ∧
      (x < c.stack ∨ c.records ≤ x) := by
    rcases hx with hx|⟨hx,hx'⟩
    · refine ⟨Or.inr hx,Or.inl ?_⟩
      simp at hx
      rcases hx with he|he|he|he|he|he|he|he|he|he|he|he|he <;> omega
    · exact ⟨Or.inl (Or.inr hx),hx'⟩
  have hfn (x : ℤ)
      (hx : (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) :
      (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) :=
    hx.imp id (List.mem_cons_of_mem _)
  have hno (next : ℤ → BitVec w) (hemit : c.emit task = [])
      (hstack' : SelectorStackLoaded next c.stack ((task.step weight).2++rest))
      (hfr : ∀ x, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) →
        (x < c.stack ∨ c.records ≤ x) → next x = m x) :
      c.State ((task.step weight).2++rest) (records++c.emit task) next := by
    apply h.next weight hstack'
    · rw [hemit]
      have hh0 := hfr 0 (Or.inr (by decide)) (Or.inl (by omega))
      simpa [hh0] using h.cursor
    · rw [hemit]
      intro i
      exact i.elim0
    · intro x hx _
      exact hfr x (hfn x (hf x hx).1) (hf x hx).2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      obtain ⟨next,he,hstack',hptr',hrec,hfr⟩ := selectorTraversalDriver_leaf_loaded before after m
        c.stack p c.zero base ib stride t rest hw hl (by omega) (by omega) h1 h2 hs hj h.cursor hzero h.stack
      refine ⟨next,?_,he,fun x hx hx' => ?_⟩
      swap
      · exact hfr x (Or.inl hx) (by rcases hx' with h | h <;> [left; right] <;> omega)
      apply h.next weight hstack'
      · exact hptr'
      · intro j
        fin_cases j
        change (selectorLeafRecord (base:ℤ) (ib:ℤ) c.zero).Loaded next (p+6*(0:ℤ))
        simpa only [mul_zero,add_zero] using hrec
      · intro x hx hxp
        exact hfr x (hf x hx).1 (Or.inl hxp)
    | succ n =>
      have hn : (n:ℤ) < Q := by
        have hnd : n < c.depth := hbounded
        have hnd' : (n:ℤ) < c.depth := by exact_mod_cast hnd
        exact hnd'.trans c.depthFit
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_enter_loaded weight before after m
        c.stack n base ib stride t rest hw hl (by omega) hn h1 h2 hs hj htag h.stack
      refine ⟨next,hno next rfl hstack' ?_,he,fun x hx hx' => hfr x (Or.inl hx) (by omega)⟩
      intro x hx hx'
      exact hfr x hx (by omega)
  | children n base ib stride digit =>
    obtain ⟨hn,hd⟩ := hbounded
    by_cases hlt : digit < b
    · obtain ⟨_,hst,hot⟩ := h.tables n hn
      have hsa := c.spaceAddress n hn
      have hoa := c.offsetAddress n hn
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := by
        simpa [SelectorBuildTask.step,hlt] using hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_child_loaded weight before after m
        c.stack c.space c.offset n base ib stride digit t rest hw hl (by omega) hlt c.baseFit
        ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩ hspace hoffset hst hot h1 h2 hs hj hb h.stack
      refine ⟨next,hno next rfl hstack' ?_,?_,fun x hx hx' => hfr x (Or.inl hx) (by omega)⟩
      · intro x hx hx'
        exact hfr x hx (by omega)
      · simpa [selectorTraversalStepCost,hlt] using he
    · have heq : digit = b := by omega
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_endChildren_loaded weight before after m
        c.stack n base ib stride digit t rest hw hl htop (by omega) (by rw [heq]; omega) h1 hs hj hb h.stack
      refine ⟨next,hno next rfl hstack' (fun x hx _ => hfr x hx),?_,fun x hx _ => hfr x (Or.inl hx)⟩
      simpa [selectorTraversalStepCost,hlt] using he
  | outputs n base index head tail =>
    obtain ⟨hn,hi⟩ := hbounded
    obtain ⟨hpt,hst,hot⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    by_cases hlt : index < a^(n+1)
    · have hhead : head < a := hvalid.1
      have hafit : (a:ℤ) ≤ Q := (c.leftFit).resolve_right (by omega)
      obtain ⟨next,he,hstack',hptr',hreset,hterms,hfr⟩ :=
        selectorTraversalDriver_outputLive_loaded weight before after m c.stack p c.temp c.coefficient
          c.power c.space c.offset n base index head tail t rest hw hl (by omega) hcharge
          hlt hhead hafit (c.liveFit n hn) ⟨hpa.1,by omega⟩ ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩
          hpow hspace hoffset hpt hst hot h1 h2 hs hj h.cursor htemp hc hb ha h.stack
      refine ⟨next,?_,he,fun x hx hx' => hfr x (Or.inl hx) (by omega) (by omega)⟩
      apply h.next weight hstack'
      · have hemit : (c.emit (.outputs n base index head tail)).length = 1+2*b := by
          simp [emit,hlt]
        rw [hemit]
        push_cast
        (convert hptr' using 2; ring)
      · simp only [emit,dif_pos hlt,dot]
        apply selectorPositionalDotRecords_loaded _ _ _ _ _ _ hreset
        intro j
        have hsrc : ((base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ):ℤ) =
            ((base+selectorTraceOffset a b n+tail:ℕ):ℤ)+j.val*selectorTraceSpace a b n := by
          push_cast
          ring
        simpa only [hsrc] using hterms j
      · intro x hx hxp
        exact hfr x (hf x hx).1 (by have h := (hf x hx).2; omega) (Or.inl hxp)
    · have heq : index = a^(n+1) := by omega
      obtain ⟨next,he,hstack',hfr⟩ := selectorTraversalDriver_endOutputs_loaded weight before after m
        c.stack c.power n base index head tail t rest hw hl htop ⟨hpa.1,by omega⟩
        (by omega) (by rw [heq]; omega) h1 hs hj hpow hpt h.stack
      refine ⟨next,hno next (by simp [emit,hlt]) hstack' (fun x hx _ => hfr x hx),?_,fun x hx _ => hfr x (Or.inl hx)⟩
      simpa [selectorTraversalStepCost,hlt] using he


private theorem finish {c : SelectorGeneratorConfig w a b} (before after : List EndStatement.Instr)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (h : c.State [] records m) (t : ℕ) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    ∃ next, c.State [] records next ∧ EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+189) next ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → next x = m x) := by
  let next := Function.update m 28 (0:BitVec w)
  have hw := c.wordWidth
  have hs : m 21 = BitVec.ofInt w c.stack := h.registers 21 _ (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := wordLimit_pos w
    rw [h.registers 4 (-1) (by simp [fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  obtain ⟨he,hstack⟩ := selectorTraversalDriver_empty_loaded before after m c.stack t (by omega) hs hj h.stack
  refine ⟨next,⟨hstack,h.stackBudget,h.valid,h.bounded,?_,?_,?_,?_,h.reserve⟩,he,
    fun x hx => Function.update_of_ne (by omega) _ _⟩
  · intro x v hx
    have hh := stable_register hx
    have hn : x ≠ 28 := by
      simp at hh
      rcases hh with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;> omega
    exact (Function.update_of_ne hn _ _).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp,hsp,ho⟩ := h.tables n hn
    have hpa := (c.powerAddress n hn).1
    have hsa := (c.spaceAddress n hn).1
    have hoa := (c.offsetAddress n hn).1
    exact ⟨(Function.update_of_ne (by omega) _ _).trans hp,
      (Function.update_of_ne (by omega) _ _).trans hsp,
      (Function.update_of_ne (by omega) _ _).trans ho⟩
  · exact (Function.update_of_ne (by decide : (0:ℤ) ≠ 28) _ _).trans h.cursor
  · apply loaded_frame c.records records h.loaded
    intro x hx _
    have hr := c.stackHigh
    have hl := c.stackLow
    exact Function.update_of_ne (by omega) _ _

def initialTasks (c : SelectorGeneratorConfig w a b) (base inputBase inputStride : ℕ) :
    List SelectorBuildTask := [.visit c.depth base inputBase inputStride]

def generatedRecords (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : List SelectorRecord :=
  selectorTraversalEmission weight c.emit (SelectorBuildTask.visitFuel a b c.depth)
    (c.initialTasks base inputBase inputStride)

def generatorFuel (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : ℕ :=
  selectorTraversalRunCost weight (selectorTraversalStepCost a b) (SelectorBuildTask.visitFuel a b c.depth)
    (c.initialTasks base inputBase inputStride)

theorem generatorFuel_le (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) :
    c.generatorFuel weight base inputBase inputStride ≤
      (29*b+77)*SelectorBuildTask.visitFuel a b c.depth+3 :=
  selectorTraversalRunCost_le weight _ _ _ (selectorTraversalStepCost_le a b) _

/-- A fixed 189-instruction program generates the complete positional record
stream. The input memory contains the three depth tables and one initial
stack frame. Record memory need not be initialized. -/
theorem generate (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ)
    (hstack : SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride))
    (hregs : c.Registers m) (htab : c.Tables m)
    (hcursor : m 0 = BitVec.ofInt w c.records)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1)) :
    let P := before ++ selectorTraversalDriver before.length ++ after
    let rs := c.generatedRecords weight base inputBase inputStride
    ∃ next, EndStatement.exec P (t+c.generatorFuel weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+189) next ∧
      c.State [] rs next ∧ (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ x) →
        next x = m x) := by
  let tasks := c.initialTasks base inputBase inputStride
  let fuel := SelectorBuildTask.visitFuel a b c.depth
  have hvalid : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,initialTasks,SelectorBuildTask.Valid]
  have hbound : ∀ task ∈ tasks, task.bounded a b c.depth := by
    simp [tasks,initialTasks,SelectorBuildTask.bounded]
  have hm : c.State tasks [] m := by
    refine ⟨hstack,selectorStackBudget_start c.depth base inputBase inputStride,hvalid,hbound,hregs,htab,?_,?_,?_⟩
    · simpa [cursor] using hcursor
    · intro i
      exact i.elim0
    · simpa [tasks,initialTasks,pending,cursor,SelectorBuildTask.fuel] using hreserve
  have hp : pending a b tasks ≤ fuel := by
    simp [tasks,initialTasks,pending,fuel,SelectorBuildTask.fuel]
  have hr := SelectorBuildTask.run_eq_reference weight c.positive tasks fuel hvalid hp
  have hf : (SelectorBuildTask.run weight fuel tasks).2 = [] := by
    rw [hr]
  let cap : ℤ := c.records+6*(1+2*(b:ℤ))*fuel
  let reserve (ts : List SelectorBuildTask) (rs : List SelectorRecord) : ℤ :=
    c.cursor rs+6*(1+2*(b:ℤ))*pending a b ts
  let S (tasks : List SelectorBuildTask) (rs : List SelectorRecord) (state : ℤ → BitVec w) :=
    c.State tasks rs state ∧ reserve tasks rs ≤ cap ∧
      (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨ cap ≤ x) → state x = m x)
  have hStep (task : SelectorBuildTask) (rest : List SelectorBuildTask) (rs : List SelectorRecord)
      (state : ℤ → BitVec w) (h : S (task::rest) rs state) (t : ℕ) :
      ∃ next, S ((task.step weight).2++rest) (rs++c.emit task) next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+selectorTraversalStepCost a b task) before.length state =
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t before.length next := by
    obtain ⟨next,hs,he,hf⟩ := step weight before after h.1 t
    have hvalid := h.1.valid task List.mem_cons_self
    have hPending : (pending a b (task::rest) : ℤ) =
        (pending a b ((task.step weight).2++rest) : ℤ)+1 := by
      unfold pending
      exact_mod_cast (selectorTraversalRemainingFuel_cons weight task rest hvalid).symm
    have hEmit : ((c.emit task).length : ℤ) ≤ 1+2*(b:ℤ) := by
      exact_mod_cast c.emit_length_le task
    have hCost : 0 ≤ 6*(1+2*(b:ℤ)) := by positivity
    have hCap := h.2.1
    change c.cursor rs+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) ≤ cap at hCap
    rw [hPending,mul_add,mul_one] at hCap
    have hRemaining : 0 ≤ 6*(1+2*(b:ℤ))*(pending a b ((task.step weight).2++rest):ℤ) := by
      positivity
    refine ⟨next,⟨hs,?_,?_⟩,he⟩
    · have hCursor : c.cursor (rs++c.emit task) = c.cursor rs+6*((c.emit task).length:ℤ) := by
        simp [cursor]
        ring
      change c.cursor (rs++c.emit task)+6*(1+2*(b:ℤ))*(pending a b ((task.step weight).2++rest):ℤ) ≤ cap
      rw [hCursor]
      omega
    · intro x hx hx'
      exact (hf x hx (hx'.imp id (by intro h; omega))).trans (h.2.2 x hx hx')
  have hExit (rs : List SelectorRecord) (state : ℤ → BitVec w) (h : S [] rs state) (t : ℕ) :
      ∃ next, S [] rs next ∧
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after)
          (t+3) before.length state =
        EndStatement.exec (before ++ selectorTraversalDriver before.length ++ after) t (before.length+189) next := by
    obtain ⟨next,hs,he,hf⟩ := finish before after rs state h.1 t
    refine ⟨next,⟨hs,h.2.1,?_⟩,he⟩
    intro x hx hx'
    exact (hf x hx).trans (h.2.2 x hx hx')
  have hStartReserve : reserve tasks [] ≤ cap := by
    simpa [reserve,cap,cursor] using mul_le_mul_of_nonneg_left
      (show (pending a b tasks : ℤ) ≤ fuel by exact_mod_cast hp)
      (show 0 ≤ (6*(1+2*(b:ℤ))) by positivity)
  obtain ⟨next,hs,he⟩ := selectorTraversalLoop_continue weight before after S c.emit
    (selectorTraversalStepCost a b) hStep hExit fuel tasks [] m ⟨hm,hStartReserve,fun _ _ _ => rfl⟩ hf t
  exact ⟨next,he,by simpa [generatedRecords,tasks,fuel] using hs.1,hs.2.2⟩

/-- The number of emitted records depends only on depth and the radices.
Its recurrence uses the same powers as the output-count table. -/
def recordCount (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*recordCount a b n+(1+2*b)*a^(n+1)

def taskRecordCount (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit n .. => recordCount a b n
  | .children n _ _ _ d => (b-d)*recordCount a b n
  | .outputs n _ index _ _ => (a^(n+1)-index)*(1+2*b)

private theorem stepRecordCount (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    (c.emit task).length+(((task.step weight).2.map (taskRecordCount a b)).sum) =
      taskRecordCount a b task := by
  cases task with
  | visit n base ib stride =>
    cases n <;> simp [SelectorBuildTask.step,emit,taskRecordCount,recordCount,Nat.mul_comm]
  | children n base ib stride d =>
    by_cases hd : d < b
    · have he : b-d = (b-(d+1))+1 := by omega
      simp [SelectorBuildTask.step,emit,hd,taskRecordCount]
      rw [he,Nat.add_mul,one_mul]
      omega
    · simp [SelectorBuildTask.step,emit,hd,taskRecordCount,Nat.sub_eq_zero_of_le (not_lt.mp hd)]
  | outputs n base index head tail =>
    have hh : head < a := h.1
    by_cases hi : index < a^(n+1)
    · have he : a^(n+1)-index = (a^(n+1)-(index+1))+1 := by omega
      simp [SelectorBuildTask.step,emit,hi,hh,taskRecordCount]
      rw [he,Nat.add_mul,one_mul]
      omega
    · simp [SelectorBuildTask.step,emit,hi,taskRecordCount,Nat.sub_eq_zero_of_le (not_lt.mp hi)]

private theorem emissionRecordCount (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a) (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) :
    (selectorTraversalEmission weight c.emit budget tasks).length = (tasks.map (taskRecordCount a b)).sum := by
  induction budget generalizing tasks with
  | zero =>
    have he : tasks = [] := hfin
    subst tasks
    rfl
  | succ n ih =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      let next := (task.step weight).2++rest
      have ht := hv task List.mem_cons_self
      have hv' : ∀ q ∈ next, q.Valid a := by
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact SelectorBuildTask.step_preserves_valid weight c.positive task ht q hq
        · exact hv q (List.mem_cons_of_mem _ hq)
      have hc := stepRecordCount c weight task ht
      have h := ih next hv' hfin
      simp only [selectorTraversalEmission,List.length_append,List.map_cons,List.sum_cons]
      rw [h]
      simp only [next,List.map_append,List.sum_append]
      omega

theorem generatedRecords_length (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) :
    (c.generatedRecords weight base inputBase inputStride).length = recordCount a b c.depth := by
  let task := c.initialTasks base inputBase inputStride
  have ht : ∀ q ∈ task, q.Valid a := by simp [task,initialTasks,SelectorBuildTask.Valid]
  have hf := SelectorBuildTask.run_eq_reference weight c.positive task
    (SelectorBuildTask.visitFuel a b c.depth) ht (by rfl)
  have he := emissionRecordCount c weight (SelectorBuildTask.visitFuel a b c.depth) task ht (by rw [hf])
  exact he

end SelectorGeneratorConfig

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

namespace SelectorGeneratorConfig

variable {w a b : ℕ}

/-- Input addresses and constant cells live outside the output scratch
arena. The scratch arena includes the one-word product temporary. -/
structure RecordInputs (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (input : ℕ → ℤ) (weight : Fin a → Fin b → ℤ)
    (m : ℤ → BitVec w) : Prop where
  zero : m c.zero = 0
  input : ∀ i, readable i → m i = BitVec.ofInt w (input i)
  coefficient : ∀ i : Fin a, ∀ j : Fin b,
    m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)

structure RecordArena (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : Prop where
  temp : scratch c.temp
  zero : ¬scratch c.zero
  input : ∀ i, readable i → ¬scratch i
  coefficient : ∀ i : Fin a, ∀ j : Fin b, ¬scratch (c.coefficient+i.val*b+j.val)

def TaskSafe (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : SelectorBuildTask → Prop
  | .visit 0 base ib _ => scratch base ∧ readable ib
  | .outputs n base index head tail =>
    ∀ hi : index < a^(n+1), head < a ∧
      scratch (selectorTraceAddress a b (n+1) base ⟨index,hi⟩) ∧
      (selectorTraceAddress a b (n+1) base ⟨index,hi⟩ : ℤ) ≠ c.temp ∧
      ∀ j : Fin b, (base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ) ≠ c.temp
  | _ => True

def SafeFor (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) : ℕ → List SelectorBuildTask → Prop
  | 0, _ => True
  | _+1, [] => True
  | n+1, task::rest => c.TaskSafe readable scratch task ∧
    c.SafeFor weight readable scratch n ((task.step weight).2++rest)

private theorem taskWrites (c : SelectorGeneratorConfig w a b)
    (readable : ℕ → Prop) (scratch : ℤ → Prop) (hArena : c.RecordArena readable scratch)
    (task : SelectorBuildTask) (hSafe : c.TaskSafe readable scratch task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) : scratch r.dst := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have he : r = selectorLeafRecord base ib c.zero := by simpa [emit] using hr
      subst r
      exact hSafe.1
    | succ => simp [emit] at hr
  | children => simp [emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · simp only [emit,dif_pos hi,dot,selectorPositionalDotRecords,List.mem_cons] at hr
      obtain ⟨_,hd,_,_⟩ := hSafe hi
      rcases hr with hr|hr
      · subst r
        exact hd
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨i,rfl⟩,hr⟩ := hr
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with h|h <;> subst r
        · exact hArena.temp
        · exact hd
    · simp [emit,hi] at hr

private theorem selectorRecordFold_preserve (m : ℤ → BitVec w) (records : List SelectorRecord)
    (x : ℤ) (hframe : ∀ r ∈ records, x ≠ r.dst) :
    records.foldl SelectorRecord.apply m x = m x := by
  induction records generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih (r.apply m) (fun r hr => hframe r (List.mem_cons_of_mem _ hr))]
    exact Function.update_of_ne (hframe r List.mem_cons_self) _ _

private theorem stepSound (c : SelectorGeneratorConfig w a b) (input : ℕ → ℤ)
    (weight : Fin a → Fin b → ℤ) (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch) (m : ℤ → BitVec w) (mem : ℕ → ℤ)
    (task : SelectorBuildTask) (hSafe : c.TaskSafe readable scratch task)
    (hInput : c.RecordInputs readable input weight m)
    (hMem : ∀ x : ℕ, (x:ℤ) ≠ c.temp → m x = BitVec.ofInt w (mem x)) :
    let records := c.emit task
    let ops := (task.step weight).1
    let out := records.foldl SelectorRecord.apply m
    c.RecordInputs readable input weight out ∧
      ∀ x : ℕ, (x:ℤ) ≠ c.temp → out x = BitVec.ofInt w (SelectorTraceOp.run input ops mem x) := by
  have hframe (x : ℤ) (hx : ¬scratch x) : (c.emit task).foldl SelectorRecord.apply m x = m x :=
    selectorRecordFold_preserve m (c.emit task) x (fun r hr he => hx (he ▸ c.taskWrites readable scratch hArena task hSafe r hr))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (hframe c.zero hArena.zero).trans hInput.zero
  · intro i hi
    exact (hframe i (hArena.input i hi)).trans (hInput.input i hi)
  · intro i j
    exact (hframe _ (hArena.coefficient i j)).trans (hInput.coefficient i j)
  · intro x hx
    cases task with
    | visit n base ib stride =>
      cases n with
      | zero =>
        change (selectorLeafRecord (base:ℤ) ib c.zero).apply m x =
          BitVec.ofInt w (Function.update mem base (input ib) x)
        rw [selectorLeafRecord_correct m base ib c.zero hInput.zero]
        by_cases he : x = base
        · subst x
          rw [Function.update_self,Function.update_self]
          exact hInput.input ib hSafe.2
        · have he' : (x:ℤ) ≠ base := by exact_mod_cast he
          rw [Function.update_of_ne he',Function.update_of_ne he]
          exact hMem x hx
      | succ => exact hMem x hx
    | children n base ib stride digit =>
      by_cases hd : digit < b <;> simpa [emit,SelectorBuildTask.step,hd] using hMem x hx
    | outputs n base index head tail =>
      by_cases hi : index < a^(n+1)
      · obtain ⟨hh,hd,hdt,hs⟩ := hSafe hi
        let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
        let src (j : Fin b) := base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n
        let coeff (j : Fin b) := c.coefficient+head*b+j.val
        have hc (j : Fin b) : coeff j ≠ c.temp ∧ coeff j ≠ dest := by
          have hn : ¬scratch (coeff j) := hArena.coefficient ⟨head,hh⟩ j
          exact ⟨fun he => hn (he.symm ▸ hArena.temp),fun he => hn (he.symm ▸ hd)⟩
        have hRun := selectorPositionalDotRecords_run input m mem c.temp dest src coeff (weight ⟨head,hh⟩)
          hdt hs hc (hInput.coefficient ⟨head,hh⟩) hMem x hx
        simp only [emit,SelectorBuildTask.step,dif_pos hi,dif_pos hh,dot]
        exact hRun
      · simpa [emit,SelectorBuildTask.step,hi] using hMem x hx

/-- The positional stream and the corresponding selector trace have the
same mathematical action, modulo the machine word size. -/
theorem emission_sound (c : SelectorGeneratorConfig w a b) (input : ℕ → ℤ)
    (weight : Fin a → Fin b → ℤ) (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (budget : ℕ) (tasks : List SelectorBuildTask) (hSafe : c.SafeFor weight readable scratch budget tasks)
    (m : ℤ → BitVec w) (mem : ℕ → ℤ) (hInput : c.RecordInputs readable input weight m)
    (hMem : ∀ x : ℕ, (x:ℤ) ≠ c.temp → m x = BitVec.ofInt w (mem x)) :
    let records := selectorTraversalEmission weight c.emit budget tasks
    let ops := (SelectorBuildTask.run weight budget tasks).1
    let out := records.foldl SelectorRecord.apply m
    c.RecordInputs readable input weight out ∧
      ∀ x : ℕ, (x:ℤ) ≠ c.temp → out x = BitVec.ofInt w (SelectorTraceOp.run input ops mem x) := by
  induction budget generalizing tasks m mem with
  | zero => exact ⟨hInput,hMem⟩
  | succ budget ih =>
    cases tasks with
    | nil => exact ⟨hInput,hMem⟩
    | cons task rest =>
      obtain ⟨ht,hs⟩ := hSafe
      obtain ⟨hr,hv⟩ := c.stepSound input weight readable scratch hArena m mem task ht hInput hMem
      simpa only [selectorTraversalEmission,List.foldl_append,SelectorBuildTask.run,SelectorTraceOp.run_append] using
        ih ((task.step weight).2++rest) hs _ _ hr hv

end SelectorGeneratorConfig

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private def selectorEvaluatorInit : List SelectorRegisterOp :=
  [.add 0 44 2, .add 3 4 2, .add 2 45 2]

/-- Fixed combined record generator and interpreter. The caller places the
record base and negative record count in cells 44 and 45. -/
def selectorPreparedEvaluator (entry : ℕ) : List EndStatement.Instr :=
  selectorTraversalDriver entry ++ selectorEvaluatorInit.map SelectorRegisterOp.instr ++
    selectorInterpreter (entry+192)

theorem selectorPreparedEvaluator_length (entry : ℕ) : (selectorPreparedEvaluator entry).length = 219 := by
  simp [selectorPreparedEvaluator,selectorTraversalDriver_length,selectorEvaluatorInit,selectorInterpreter_length]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private def selectorDepthStores : List EndStatement.Instr :=
  [.store 11 6, .store 12 7, .store 13 8]

private def selectorDepthAdvance : List SelectorRegisterOp :=
  [.mul 8 33 7, .add 7 8 6, .mul 9 33 9, .mul 15 14 6, .add 9 9 15,
   .mul 6 6 39, .add 10 10 1, .add 11 11 1, .add 12 12 1, .add 13 13 1]

private def selectorInitJump (reg : ℤ) (target : ℕ) : List EndStatement.Instr :=
  [.bltz reg target]

/-- At row j, write the three depth table values, then advance the recurrence
and the negative row counter. The loop has fixed code for arbitrary depth. -/
def selectorDepthInitLoop (entry : ℕ) : List EndStatement.Instr :=
  [selectorInitJump 10 (entry+2), selectorInitJump 4 (entry+16), selectorDepthStores,
    selectorDepthAdvance.map SelectorRegisterOp.instr, selectorInitJump 4 entry].flatten

@[simp] theorem selectorDepthInitLoop_length (entry : ℕ) : (selectorDepthInitLoop entry).length = 16 := by
  rfl

private theorem selectorInitJump_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (reg : ℤ) (target t : ℕ) :
    EndStatement.exec (before ++ selectorInitJump reg target ++ after) (t+1) before.length m =
      EndStatement.exec (before ++ selectorInitJump reg target ++ after) t
        (if (m reg).toInt < 0 then target else before.length+1) m := by
  let P := before ++ selectorInitJump reg target ++ after
  have h : P.getD before.length .reject = .bltz reg target := by
    simp [P,selectorInitJump,List.append_assoc,List.getD]
  change EndStatement.exec P _ _ _ = _
  rw [EndStatement.exec,h]

private theorem selectorInitStore_at {w : ℕ} (P : List EndStatement.Instr)
    (m : ℤ → BitVec w) (i t : ℕ) (dst src : ℤ)
    (h : P.getD i .reject = .store dst src) :
    EndStatement.exec P (t+1) i m =
      EndStatement.exec P t (i+1) (Function.update m (m dst).toInt (m src)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P t (i+1) (fun x => if x = (m dst).toInt then m src else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorInit_lookup (before body after : List EndStatement.Instr)
    (i : ℕ) (hi : i < body.length) :
    (before ++ body ++ after).getD (before.length+i) .reject = body.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private def selectorDepthStored {w : ℕ} (m : ℤ → BitVec w) (p s o : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update m p (m 6)) s (m 7)) o (m 8)

private theorem selectorDepthStores_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p s o : ℤ) (t : ℕ) (hlo : 44 ≤ p ∧ 44 ≤ s ∧ 44 ≤ o)
    (hp : (m 11).toInt = p) (hs : (m 12).toInt = s) (ho : (m 13).toInt = o) :
    let P := before ++ selectorDepthStores ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+3) (selectorDepthStored m p s o) := by
  let P := before ++ selectorDepthStores ++ after
  let e := before.length
  let m₁ := Function.update m p (m 6)
  let m₂ := Function.update m₁ s (m 7)
  have h₀ : P.getD e .reject = .store 11 6 :=
    (selectorInit_lookup before selectorDepthStores after 0 (by decide)).trans rfl
  have h₁ : P.getD (e+1) .reject = .store 12 7 :=
    (selectorInit_lookup before selectorDepthStores after 1 (by decide)).trans rfl
  have h₂ : P.getD (e+2) .reject = .store 13 8 :=
    (selectorInit_lookup before selectorDepthStores after 2 (by decide)).trans rfl
  have hFirst : EndStatement.exec P (t+3) e m = EndStatement.exec P (t+2) (e+1) m₁ := by
    simpa [m₁,hp] using selectorInitStore_at P m e (t+2) 11 6 h₀
  have hSecond : EndStatement.exec P (t+2) (e+1) m₁ = EndStatement.exec P (t+1) (e+2) m₂ := by
    have hf (x : ℤ) (hx : x < 44) : m₁ x = m x := Function.update_of_ne (by omega) _ _
    simpa [m₂,hf 12 (by decide),hf 7 (by decide),hs] using selectorInitStore_at P m₁ (e+1) (t+1) 12 7 h₁
  have hThird : EndStatement.exec P (t+1) (e+2) m₂ =
      EndStatement.exec P t (e+3) (selectorDepthStored m p s o) := by
    have hf (x : ℤ) (hx : x < 44) : m₂ x = m x := by
      rw [show m₂ x = m₁ x from Function.update_of_ne (by omega) _ _]
      exact Function.update_of_ne (by omega) _ _
    simpa only [hf 13 (by decide),hf 8 (by decide),ho,selectorDepthStored,m₂,m₁,Nat.add_assoc] using
      selectorInitStore_at P m₂ (e+2) t 13 8 h₂
  exact hFirst.trans (hSecond.trans hThird)

private structure SelectorDepthState {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (j : ℕ) (m : ℤ → BitVec w) : Prop where
  pow : m 6 = BitVec.ofInt w (a^(j+1):ℕ)
  space : m 7 = BitVec.ofInt w (selectorTraceSpace a b j)
  offset : m 8 = BitVec.ofInt w (selectorTraceOffset a b j)
  count : m 9 = BitVec.ofInt w (SelectorGeneratorConfig.recordCount a b j)
  counter : m 10 = BitVec.ofInt w ((j:ℤ)-c.depth)
  powerPtr : m 11 = BitVec.ofInt w (c.power+j)
  spacePtr : m 12 = BitVec.ofInt w (c.space+j)
  offsetPtr : m 13 = BitVec.ofInt w (c.offset+j)
  band : m 14 = BitVec.ofInt w (1+2*(b:ℤ))
  unit : m 1 = 1
  negative : (m 4).toInt < 0
  left : m 39 = BitVec.ofInt w a
  right : m 33 = BitVec.ofInt w b

private theorem SelectorDepthState.frame {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m m' : ℤ → BitVec w} (h : SelectorDepthState c j m)
    (hf : ∀ x : ℤ, x < 44 → m' x = m x) : SelectorDepthState c j m' := by
  constructor
  · exact (hf 6 (by decide)).trans h.pow
  · exact (hf 7 (by decide)).trans h.space
  · exact (hf 8 (by decide)).trans h.offset
  · exact (hf 9 (by decide)).trans h.count
  · exact (hf 10 (by decide)).trans h.counter
  · exact (hf 11 (by decide)).trans h.powerPtr
  · exact (hf 12 (by decide)).trans h.spacePtr
  · exact (hf 13 (by decide)).trans h.offsetPtr
  · exact (hf 14 (by decide)).trans h.band
  · exact (hf 1 (by decide)).trans h.unit
  · rw [hf 4 (by decide)]; exact h.negative
  · exact (hf 39 (by decide)).trans h.left
  · exact (hf 33 (by decide)).trans h.right

private theorem selectorDepthAdvance_frame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (hx : x < 6 ∨ 14 ≤ x ∧ x ≠ 15) :
    selectorDepthAdvance.foldl SelectorRegisterOp.apply m x = m x := by
  simp [selectorDepthAdvance,SelectorRegisterOp.apply,Function.update_of_ne
    (show x ≠ 6 by omega),Function.update_of_ne (show x ≠ 7 by omega),
    Function.update_of_ne (show x ≠ 8 by omega),Function.update_of_ne (show x ≠ 9 by omega),
    Function.update_of_ne (show x ≠ 10 by omega),Function.update_of_ne (show x ≠ 11 by omega),
    Function.update_of_ne (show x ≠ 12 by omega),Function.update_of_ne (show x ≠ 13 by omega),
    Function.update_of_ne (show x ≠ 15 by omega)]

private theorem SelectorDepthState.advance {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m : ℤ → BitVec w} (h : SelectorDepthState c j m) :
    SelectorDepthState c (j+1) (selectorDepthAdvance.foldl SelectorRegisterOp.apply m) := by
  have ha : a^(j+2) = a^(j+1)*a := pow_succ _ _
  have hi : (j:ℤ)+1-c.depth = ((j:ℤ)-c.depth)+1 := by ring
  have hCount : ((SelectorGeneratorConfig.recordCount a b (j+1):ℕ):ℤ) =
      b*(SelectorGeneratorConfig.recordCount a b j:ℕ)+(1+2*(b:ℤ))*(a^(j+1):ℕ) := by
    simp only [SelectorGeneratorConfig.recordCount,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.pow,h.left,ha,
      -BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.space,h.right,h.pow,
      selectorTraceSpace,-BitVec.ofInt_natCast,← BitVec.ofInt_mul,← BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.space,h.right,
      selectorTraceOffset,-BitVec.ofInt_natCast,← BitVec.ofInt_mul]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.count,h.right,h.band,h.pow,
      hCount,-BitVec.ofInt_natCast,← BitVec.ofInt_mul,← BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.counter,h.unit,hi,
      BitVec.ofInt_add]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.powerPtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.spacePtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · simp [selectorDepthAdvance,SelectorRegisterOp.apply,h.offsetPtr,h.unit,
      Nat.cast_add,BitVec.ofInt_add,BitVec.add_assoc]
  · exact (selectorDepthAdvance_frame m 14 (by decide)).trans h.band
  · exact (selectorDepthAdvance_frame m 1 (by decide)).trans h.unit
  · rw [selectorDepthAdvance_frame m 4 (by decide)]; exact h.negative
  · exact (selectorDepthAdvance_frame m 39 (by decide)).trans h.left
  · exact (selectorDepthAdvance_frame m 33 (by decide)).trans h.right


/-- The initialization requires a separate column for each depth-table
value, leaving cells 44 and 45 for the evaluator. -/
structure SelectorDepthTableLayout {w a b : ℕ} (c : SelectorGeneratorConfig w a b) : Prop where
  powerLow : 46 ≤ c.power
  spaceStart : c.power+c.depth ≤ c.space
  offsetStart : c.space+c.depth ≤ c.offset
  stackStart : c.offset+c.depth ≤ c.stack

private theorem SelectorDepthState.counter_toInt {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {j : ℕ} {m : ℤ → BitVec w} (h : SelectorDepthState c j m) (hj : j ≤ c.depth) :
    (m 10).toInt = (j:ℤ)-c.depth := by
  have hp : (0:ℤ) < 2^(w-1) := by positivity
  have hfit := c.depthFit
  have hpos := c.wordWidth
  rw [h.counter,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]

private theorem selectorDepthInitLoop_step {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (j t : ℕ) (hj : j < c.depth)
    (hfit : c.stack ≤ (2:ℤ)^(w-1)) (hstate : SelectorDepthState c j m) :
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    ∃ next, EndStatement.exec P (t+15) e m = EndStatement.exec P t e next ∧
      SelectorDepthState c (j+1) next ∧
      next (c.power+j) = BitVec.ofInt w (a^(j+1):ℕ) ∧
      next (c.space+j) = BitVec.ofInt w (selectorTraceSpace a b j) ∧
      next (c.offset+j) = BitVec.ofInt w (selectorTraceOffset a b j) ∧
      ∀ x : ℤ, (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) →
        x ≠ c.power+j → x ≠ c.space+j → x ≠ c.offset+j → next x = m x := by
  let e := before.length
  let P := before ++ selectorDepthInitLoop e ++ after
  let pre := before ++ selectorInitJump 10 (e+2) ++ selectorInitJump 4 (e+16)
  let pre' := pre ++ selectorDepthStores
  let pre'' := pre' ++ selectorDepthAdvance.map SelectorRegisterOp.instr
  let post := selectorInitJump 4 e ++ after
  let stored := selectorDepthStored m (c.power+j) (c.space+j) (c.offset+j)
  let next := selectorDepthAdvance.foldl SelectorRegisterOp.apply stored
  have head : pre.length = e+2 := by simp [pre,e,selectorInitJump]
  have hslen : pre'.length = e+5 := by simp [pre',head,selectorDepthStores,Nat.add_assoc]
  have halen : pre''.length = e+15 := by simp [pre'',hslen,selectorDepthAdvance,Nat.add_assoc]
  have hp := c.powerAddress j hj
  have hs := c.spaceAddress j hj
  have ho := c.offsetAddress j hj
  have hword := c.wordWidth
  have hpow : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
  have hp' : (m 11).toInt = c.power+j := by
    rw [hstate.powerPtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hs' : (m 12).toInt = c.space+j := by
    rw [hstate.spacePtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have ho' : (m 13).toInt = c.offset+j := by
    rw [hstate.offsetPtr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
  have hgate : (m 10).toInt < 0 := by rw [hstate.counter_toInt (by omega)]; omega
  have hpf : before ++ selectorInitJump 10 (e+2) ++
      (selectorInitJump 4 (e+16) ++ selectorDepthStores ++
      selectorDepthAdvance.map SelectorRegisterOp.instr ++ post) = P := by
    simp only [P,selectorDepthInitLoop,post,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have hfirst : EndStatement.exec P (t+15) e m = EndStatement.exec P (t+14) pre.length m := by
    have h := selectorInitJump_continue before
      (selectorInitJump 4 (e+16) ++ selectorDepthStores ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++ post)
      m 10 (e+2) (t+14)
    rw [hpf,if_pos hgate] at h
    simpa only [head] using h
  have hstore : EndStatement.exec P (t+14) pre.length m = EndStatement.exec P (t+11) pre'.length stored := by
    have hcode : pre ++ selectorDepthStores ++ (selectorDepthAdvance.map SelectorRegisterOp.instr ++ post) = P := by
      simpa only [pre,List.append_assoc] using hpf
    have h := selectorDepthStores_continue pre (selectorDepthAdvance.map SelectorRegisterOp.instr ++ post)
      m (c.power+j) (c.space+j) (c.offset+j) (t+11) ⟨hp.1,hs.1,ho.1⟩ hp' hs' ho'
    rw [hcode] at h
    simpa only [head,hslen,stored] using h
  have hAdvance : EndStatement.exec P (t+11) pre'.length stored = EndStatement.exec P (t+1) pre''.length next := by
    have hcode : pre' ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++ post = P := by
      simpa only [pre',pre,List.append_assoc] using hpf
    have h := SelectorRegisterOp.run_continue pre' post selectorDepthAdvance stored (t+1)
    simp only [hcode,show selectorDepthAdvance.length = 10 from rfl] at h
    simpa only [hslen,halen,next] using h
  have hStoredSmall (x : ℤ) (hx : x < 44) : stored x = m x := by
    simp only [stored,selectorDepthStored,
      Function.update_of_ne (by omega : x ≠ c.power+j),
      Function.update_of_ne (by omega : x ≠ c.space+j),
      Function.update_of_ne (by omega : x ≠ c.offset+j)]
  have hNext := (hstate.frame hStoredSmall).advance
  have hlast : EndStatement.exec P (t+1) pre''.length next = EndStatement.exec P t e next := by
    have hcode : pre'' ++ selectorInitJump 4 e ++ after = P := by
      simpa only [pre'',pre',pre,post,List.append_assoc] using hpf
    have h := selectorInitJump_continue pre'' after next 4 e t
    rw [hcode,if_pos hNext.negative] at h
    exact h
  have hps := layout.spaceStart
  have hso := layout.offsetStart
  refine ⟨next,hfirst.trans (hstore.trans (hAdvance.trans hlast)),hNext,?_,?_,?_,?_⟩
  · rw [show next (c.power+j) = stored (c.power+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.pow,Function.update_of_ne
      (by omega : c.power+j ≠ c.space+j),Function.update_of_ne (by omega : c.power+j ≠ c.offset+j)]
  · rw [show next (c.space+j) = stored (c.space+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.space,Function.update_of_ne (by omega : c.space+j ≠ c.offset+j)]
  · rw [show next (c.offset+j) = stored (c.offset+j) from
      selectorDepthAdvance_frame _ _ (by omega)]
    simp [stored,selectorDepthStored,hstate.offset]
  · intro x hx hx₁ hx₂ hx₃
    exact (selectorDepthAdvance_frame stored x hx).trans
      (by simp [stored,selectorDepthStored,Function.update_of_ne hx₁,Function.update_of_ne hx₂,
        Function.update_of_ne hx₃])


private def SelectorDepthPrefix {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (j : ℕ) (m : ℤ → BitVec w) : Prop :=
  ∀ n : ℕ, n < j →
    m (c.power+n) = BitVec.ofInt w (a^(n+1):ℕ) ∧
    m (c.space+n) = BitVec.ofInt w (selectorTraceSpace a b n) ∧
    m (c.offset+n) = BitVec.ofInt w (selectorTraceOffset a b n)

private theorem selectorDepthInitLoop_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (j left t : ℕ) (hj : j+left = c.depth)
    (hfit : c.stack ≤ (2:ℤ)^(w-1)) (hstate : SelectorDepthState c j m)
    (hprefix : SelectorDepthPrefix c j m) :
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    ∃ next, EndStatement.exec P (t+(15*left+2)) e m = EndStatement.exec P t (e+16) next ∧
      SelectorDepthState c c.depth next ∧ c.Tables next ∧
      ∀ x : ℤ, (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) →
        (x < c.power ∨ c.offset+c.depth ≤ x) → next x = m x := by
  induction left generalizing j m with
  | zero =>
    have he : j = c.depth := by omega
    subst j
    let e := before.length
    let P := before ++ selectorDepthInitLoop e ++ after
    let pre := before ++ selectorInitJump 10 (e+2)
    let post := selectorDepthStores ++ selectorDepthAdvance.map SelectorRegisterOp.instr ++
      selectorInitJump 4 e ++ after
    have hpre : pre.length = e+1 := by simp [pre,e,selectorInitJump]
    have hcode : pre ++ selectorInitJump 4 (e+16) ++ post = P := by
      simp only [P,selectorDepthInitLoop,pre,post,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    have hc : ¬(m 10).toInt < 0 := by rw [hstate.counter_toInt (by omega),sub_self]; omega
    have h₁ := selectorInitJump_continue before (selectorInitJump 4 (e+16) ++ post) m 10 (e+2) (t+1)
    have hc' : before ++ selectorInitJump 10 (e+2) ++ (selectorInitJump 4 (e+16) ++ post) = P := by
      simpa only [pre,List.append_assoc] using hcode
    rw [hc',if_neg hc] at h₁
    have h₂ := selectorInitJump_continue pre post m 4 (e+16) t
    rw [hcode,if_pos hstate.negative,hpre] at h₂
    exact ⟨m,h₁.trans h₂,hstate,hprefix,fun _ _ _ => rfl⟩
  | succ left ih =>
    have hlt : j < c.depth := by omega
    have hps := layout.spaceStart
    have hso := layout.offsetStart
    obtain ⟨mid,he,hmid,hp,hs,ho,hf⟩ :=
      selectorDepthInitLoop_step c layout before after m j (t+(15*left+2)) hlt hfit hstate
    have hprefix' : SelectorDepthPrefix c (j+1) mid := by
      intro n hn
      by_cases he : n = j
      · subst n
        exact ⟨hp,hs,ho⟩
      · have hnj : n < j := by omega
        have hp' := (c.powerAddress n (by omega)).1
        have hs' := (c.spaceAddress n (by omega)).1
        have ho' := (c.offsetAddress n (by omega)).1
        obtain ⟨hp',hs',ho'⟩ : mid (c.power+n) = m (c.power+n) ∧
            mid (c.space+n) = m (c.space+n) ∧ mid (c.offset+n) = m (c.offset+n) := by
          exact ⟨hf _ (by omega) (by omega) (by omega) (by omega),
            hf _ (by omega) (by omega) (by omega) (by omega),
            hf _ (by omega) (by omega) (by omega) (by omega)⟩
        obtain ⟨h₁,h₂,h₃⟩ := hprefix n hnj
        exact ⟨hp'.trans h₁,hs'.trans h₂,ho'.trans h₃⟩
    obtain ⟨next,he',hn,ht,hf'⟩ := ih mid (j+1) (by omega) hmid hprefix'
    refine ⟨next,?_,hn,ht,?_⟩
    · have htime : t+(15*left+2)+15 = t+(15*(left+1)+2) := by rw [Nat.mul_succ]; omega
      simpa only [htime] using he.trans he'
    · intro x hx ho'
      exact (hf' x hx ho').trans (hf x hx (by omega) (by omega) (by omega))


/-- Scalar inputs are in fixed argument registers. The initialized counters,
stack, depth-table columns and record stream need not be supplied. -/
structure SelectorInitArguments {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (m : ℤ → BitVec w) (base inputBase inputStride : ℕ) : Prop where
  temporary : m 5 = BitVec.ofInt w c.temp
  base : m 16 = BitVec.ofInt w base
  inputBase : m 17 = BitVec.ofInt w inputBase
  inputStride : m 18 = BitVec.ofInt w inputStride
  depth : m 19 = BitVec.ofInt w c.depth
  stack : m 21 = BitVec.ofInt w c.stack
  space : m 31 = BitVec.ofInt w c.space
  offset : m 32 = BitVec.ofInt w c.offset
  right : m 33 = BitVec.ofInt w b
  coefficient : m 34 = BitVec.ofInt w c.coefficient
  zeroCell : m 35 = BitVec.ofInt w c.zero
  left : m 39 = BitVec.ofInt w a
  power : m 42 = BitVec.ofInt w c.power
  record : m 44 = BitVec.ofInt w c.records

private def selectorInitSeedOps : List SelectorRegisterOp :=
  [.sub 2 1 1, .sub 4 2 1, .add 41 1 1, .add 6 39 2, .add 7 1 2, .add 8 2 2,
   .add 9 1 2, .sub 10 2 19, .add 11 42 2, .add 12 31 2, .add 13 32 2, .add 14 33 33,
   .add 14 14 1, .add 20 21 2, .add 0 44 2]

private def selectorInitSeed : List EndStatement.Instr :=
  .one 1 :: selectorInitSeedOps.map SelectorRegisterOp.instr

private def selectorInitSeedState {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorInitSeedOps.foldl SelectorRegisterOp.apply (Function.update m 1 1)

private theorem selectorInitSeed_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) :
    let P := before ++ selectorInitSeed ++ after
    EndStatement.exec P (t+16) before.length m =
      EndStatement.exec P t (before.length+16) (selectorInitSeedState m) := by
  let e := before.length
  let P := before ++ selectorInitSeed ++ after
  let m' := Function.update m 1 (1:BitVec w)
  let pre := before ++ [EndStatement.Instr.one 1]
  have hcode : pre ++ selectorInitSeedOps.map SelectorRegisterOp.instr ++ after = P := by
    simp [pre,P,selectorInitSeed,List.append_assoc]
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hat : P.getD e .reject = .one 1 := by
    simp [P,e,selectorInitSeed,List.append_assoc,List.getD]
  have hfirst : EndStatement.exec P (t+16) e m = EndStatement.exec P (t+15) pre.length m' := by
    rw [show t+16 = (t+15)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+15) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show m' x = _ from Function.update_apply ..]
  have hlast : EndStatement.exec P (t+15) pre.length m' =
      EndStatement.exec P t (e+16) (selectorInitSeedState m) := by
    have h := SelectorRegisterOp.run_continue pre after selectorInitSeedOps m' t
    rw [hcode] at h
    simpa only [show selectorInitSeedOps.length = 15 from rfl,hpre,m',selectorInitSeedState,Nat.add_assoc] using h
  exact hfirst.trans hlast

private theorem selectorInitSeed_frame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (hx : x ∉ ([0,1,2,4,6,7,8,9,10,11,12,13,14,20,41] : List ℤ)) :
    selectorInitSeedState m x = m x := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hx
  obtain ⟨h0,h1,h2,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h20,h41⟩ := hx
  simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,
    h0,h1,h2,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h20,h41]

private theorem selectorInitSeed_regs {w a b base ib stride : ℕ} {c : SelectorGeneratorConfig w a b}
    (m : ℤ → BitVec w) (args : SelectorInitArguments c m base ib stride) :
    let next := selectorInitSeedState m
    SelectorDepthState c 0 next ∧ c.Registers next ∧
      next 20 = BitVec.ofInt w c.stack ∧ next 0 = BitVec.ofInt w c.records := by
  let next := selectorInitSeedState m
  have h0 : next 0 = BitVec.ofInt w c.records := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.record]
  have h1 : next 1 = 1 := by simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
  have h2 : next 2 = 0 := by simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
  have h4 : next 4 = BitVec.ofInt w (-1) := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,BitVec.ofInt_neg]
  have h20 : next 20 = BitVec.ofInt w c.stack := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.stack]
  have h41 : next 41 = BitVec.ofInt w 2 := by
    simp [next,selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply]
    change BitVec.ofInt w 1 + BitVec.ofInt w 1 = BitVec.ofInt w 2
    rw [← BitVec.ofInt_add]
    rfl
  have hneg : (next 4).toInt < 0 := by
    have hp : (0:ℤ) < 2^(w-1) := by positivity
    have hw := c.wordWidth
    rw [h4,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hleft : next 39 = BitVec.ofInt w a := (selectorInitSeed_frame m 39 (by decide)).trans args.left
  have hright : next 33 = BitVec.ofInt w b := (selectorInitSeed_frame m 33 (by decide)).trans args.right
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h1,hneg,hleft,hright⟩,?_,h20,h0⟩
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.left]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,selectorTraceSpace]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,selectorTraceOffset]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,SelectorGeneratorConfig.recordCount]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.depth,BitVec.ofInt_neg]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.power]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.space]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.offset]
  · simp [selectorInitSeedState,selectorInitSeedOps,SelectorRegisterOp.apply,args.right,
      -BitVec.ofInt_natCast,← BitVec.ofInt_add, two_mul,add_comm]
    change BitVec.ofInt w ((b:ℤ)+b)+BitVec.ofInt w 1 = _
    rw [← BitVec.ofInt_add]
  · intro x v hx
    simp only [SelectorGeneratorConfig.fixed,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hx
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h1
    · exact h2
    · exact h4
    · exact (selectorInitSeed_frame m 5 (by decide)).trans args.temporary
    · exact (selectorInitSeed_frame m 21 (by decide)).trans args.stack
    · exact (selectorInitSeed_frame m 31 (by decide)).trans args.space
    · exact (selectorInitSeed_frame m 32 (by decide)).trans args.offset
    · exact hright
    · exact (selectorInitSeed_frame m 34 (by decide)).trans args.coefficient
    · exact (selectorInitSeed_frame m 35 (by decide)).trans args.zeroCell
    · exact hleft
    · exact h41
    · exact (selectorInitSeed_frame m 42 (by decide)).trans args.power


private def selectorInitCountOps : List SelectorRegisterOp := [.sub 45 2 9]

private def selectorInitInitialRegs : List ℤ := [2,19,16,17,18,2]

private def selectorInitFinish : List EndStatement.Instr :=
  selectorInitCountOps.map SelectorRegisterOp.instr ++ [.store 35 2] ++
    selectorStackPushWords selectorInitInitialRegs

private theorem selectorInitFinish_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t base ib stride : ℕ)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < (2:ℤ)^(w-1))
    (hstack : c.stack+6 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w c.stack) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hzaddr : m 35 = BitVec.ofInt w c.zero)
    (hcount : m 9 = BitVec.ofInt w (SelectorGeneratorConfig.recordCount a b c.depth))
    (hn : m 19 = BitVec.ofInt w c.depth) (hb : m 16 = BitVec.ofInt w base)
    (hi : m 17 = BitVec.ofInt w ib) (hs : m 18 = BitVec.ofInt w stride)
    (hdisjoint : c.zero < c.stack) :
    let P := before ++ selectorInitFinish ++ after
    ∃ next, EndStatement.exec P (t+14) before.length m = EndStatement.exec P t (before.length+14) next ∧
      SelectorStackLoaded next c.stack (c.initialTasks base ib stride) ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)) ∧
      next c.zero = 0 ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 45 → x ≠ c.zero → (x < c.stack ∨ c.stack+6 ≤ x) → next x = m x := by
  let e := before.length
  let P := before ++ selectorInitFinish ++ after
  let pre := before ++ selectorInitCountOps.map SelectorRegisterOp.instr
  let pre' := pre ++ [EndStatement.Instr.store 35 2]
  let post := selectorStackPushWords selectorInitInitialRegs ++ after
  let mid := selectorInitCountOps.foldl SelectorRegisterOp.apply m
  let ready := Function.update mid c.zero (0:BitVec w)
  let result := selectorPushWordsState ready c.stack selectorInitInitialRegs
  have hlow := c.stackLow
  have hw := c.wordWidth
  have hpre : pre.length = e+1 := by simp [pre,e,selectorInitCountOps]
  have hpre' : pre'.length = e+2 := by simp [pre',hpre,Nat.add_assoc]
  have hprog : pre ++ [EndStatement.Instr.store 35 2] ++ post = P := by
    simp [P,selectorInitFinish,pre,post,List.append_assoc]
  have hm (x : ℤ) (hx : x ≠ 45) : mid x = m x := by
    simp [mid,selectorInitCountOps,SelectorRegisterOp.apply,hx]
  have hr (x : ℤ) (hx : x ≠ 45) (hx' : x ≠ c.zero) : ready x = m x := by
    exact (Function.update_of_ne hx' _ _).trans (hm x hx)
  have hraw := SelectorRegisterOp.run_continue before (.store 35 2::post) selectorInitCountOps m (t+13)
  have hfirst : EndStatement.exec P (t+14) e m = EndStatement.exec P (t+13) pre.length mid := by
    have hcode : before ++ selectorInitCountOps.map SelectorRegisterOp.instr ++
        (.store 35 2::post) = P := by
      simpa only [pre,List.append_assoc,List.singleton_append] using hprog
    rw [hcode] at hraw
    simpa only [show selectorInitCountOps.length = 1 from rfl,hpre,mid,Nat.add_assoc] using hraw
  have hzeroAddr : (mid 35).toInt = c.zero := by
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    rw [hm 35 (by decide),hzaddr,BitVec.toInt_ofInt_eq_self (by omega) (by omega) hzeroHi]
  have hat : P.getD pre.length .reject = .store 35 2 := by
    rw [← hprog]
    simp [List.getD,List.append_assoc]
  have hsecond : EndStatement.exec P (t+13) pre.length mid =
      EndStatement.exec P (t+12) pre'.length ready := by
    have hh := selectorInitStore_at P mid pre.length (t+12) 35 2 hat
    rw [hzeroAddr,hm 2 (by decide),hzero] at hh
    simpa only [ready,hpre,hpre',Nat.add_assoc] using hh
  obtain ⟨he,hptr',hframe⟩ := selectorStackPushWords_continue pre' after ready
    selectorInitInitialRegs c.stack t (by omega) (by omega) (by simpa [selectorInitInitialRegs] using hstack)
    ((hr 20 (by decide) (by omega)).trans hptr) ((hr 1 (by decide) (by omega)).trans hone)
  have hend : EndStatement.exec P (t+12) pre'.length ready =
      EndStatement.exec P t (e+14) result := by
    have hcode : pre' ++ selectorStackPushWords selectorInitInitialRegs ++ after = P := by
      simpa only [pre',post,List.append_assoc] using hprog
    rw [hcode] at he
    simpa [hpre',selectorInitInitialRegs,result,Nat.add_assoc] using he
  have hframe' (x : ℤ) (hx : x ≠ 20) (ho : x < c.stack ∨ c.stack+6 ≤ x) : result x = ready x :=
    hframe x hx (by simpa [selectorInitInitialRegs] using ho)
  refine ⟨result,hfirst.trans (hsecond.trans hend),⟨?_,?_⟩,?_,?_,?_⟩
  · simpa [SelectorGeneratorConfig.initialTasks,selectorInitInitialRegs,result] using hptr'
  · let task := SelectorBuildTask.visit c.depth base ib stride
    change SelectorStackData result c.stack task.words
    have hdata : selectorInitInitialRegs.map ready = task.words.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
      simp [selectorInitInitialRegs,task,SelectorBuildTask.words,hzero,hn,hb,hi,hs,
        hr 2 (by decide) (by omega),hr 19 (by decide) (by omega),hr 16 (by decide) (by omega),
        hr 17 (by decide) (by omega),hr 18 (by decide) (by omega)]
    have hregs (r : ℤ) (h : r ∈ selectorInitInitialRegs) : r < 44 ∧ r ≠ 20 := by
      simp [selectorInitInitialRegs] at h
      rcases h with h|h|h|h|h <;> omega
    intro i
    have hlen : selectorInitInitialRegs.length = task.words.length := by simp [selectorInitInitialRegs]
    have hj : i.val < selectorInitInitialRegs.length := by rw [hlen]; exact i.isLt
    let j : Fin selectorInitInitialRegs.length := ⟨i.val,hj⟩
    have hval := congrArg (fun l : List (BitVec w) => l[i.val]?) hdata
    have hi := i.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.map_some,Option.some.injEq] at hval
    exact (selectorPushWordsState_data ready c.stack selectorInitInitialRegs j hregs hlow).trans hval
  · have hh : 45 < c.stack := by omega
    rw [hframe' 45 (by decide) (Or.inl hh)]
    change ready 45 = _
    rw [show ready 45 = mid 45 from Function.update_of_ne (by omega) _ _]
    simp [mid,selectorInitCountOps,SelectorRegisterOp.apply,hzero,hcount,BitVec.ofInt_neg]
  · rw [hframe' c.zero (by omega) (Or.inl hdisjoint)]
    exact Function.update_self ..
  · intro x hx hy hz hstack
    exact (hframe' x hx hstack).trans (hr x hy hz)


/-- Fixed setup block for one transform. The number of executed loop
iterations is the depth in argument register 19. -/
def selectorTransformInit (entry : ℕ) : List EndStatement.Instr :=
  [selectorInitSeed,selectorDepthInitLoop (entry+16),selectorInitFinish].flatten

theorem selectorTransformInit_length (entry : ℕ) :
    (selectorTransformInit entry).length = 46 := by
  simp [selectorTransformInit,selectorInitSeed,selectorInitSeedOps,selectorInitFinish,
    selectorInitCountOps,selectorInitInitialRegs]

private theorem selectorFixedRegister_range {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {x v : ℤ} (hx : (x,v) ∈ c.fixed) :
    (x < 6 ∨ 14 ≤ x ∧ x ≠ 15) ∧ x < 44 ∧ x ≠ 20 := by
  simp [SelectorGeneratorConfig.fixed] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

/-- From raw scalar argument registers, initialize the stack, configuration
registers, depth tables, negative record count, and zero data cell. -/
theorem selectorTransformInit_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (layout : SelectorDepthTableLayout c) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ)
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hstack : c.stack+6 < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power) :
    let e := before.length
    let P := before ++ selectorTransformInit e ++ after
    ∃ next,
      EndStatement.exec P (t+(15*c.depth+32)) e m = EndStatement.exec P t (e+46) next ∧
      SelectorStackLoaded next c.stack (c.initialTasks base inputBase inputStride) ∧
      c.Registers next ∧ c.Tables next ∧ next 0 = BitVec.ofInt w c.records ∧
      next 44 = BitVec.ofInt w c.records ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)) ∧
      next c.zero = 0 ∧
      ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → (x < c.power ∨ c.offset+c.depth ≤ x) →
        (x < c.stack ∨ c.stack+6 ≤ x) → x ≠ c.zero → next x = m x := by
  let e := before.length
  let P := before ++ selectorTransformInit e ++ after
  let pre := before ++ selectorInitSeed
  let pre' := pre ++ selectorDepthInitLoop (e+16)
  let post := selectorInitFinish ++ after
  let seed := selectorInitSeedState m
  have hpre : pre.length = e+16 := by simp [pre,e,selectorInitSeed,selectorInitSeedOps]
  have hpre' : pre'.length = e+32 := by simp [pre',hpre,Nat.add_assoc]
  have hprog : pre ++ selectorDepthInitLoop pre.length ++ post = P := by
    rw [hpre]
    simp [P,pre,post,selectorTransformInit,List.append_assoc]
  have hseed : EndStatement.exec P (t+(15*c.depth+32)) e m =
      EndStatement.exec P (t+14+(15*c.depth+2)) pre.length seed := by
    have hh := selectorInitSeed_continue before (selectorDepthInitLoop (e+16) ++ post)
      (t+14+(15*c.depth+2)) m
    have hcode : before ++ selectorInitSeed ++ (selectorDepthInitLoop (e+16) ++ post) = P := by
      simpa only [pre,hpre,List.append_assoc] using hprog
    rw [hcode] at hh
    have htime : t+14+(15*c.depth+2)+16 = t+(15*c.depth+32) := by omega
    simpa only [htime,hpre,seed] using hh
  obtain ⟨hseedState,hseedRegs,hseedStack,hseedCursor⟩ := selectorInitSeed_regs m args
  obtain ⟨mid,hloop,hfinal,hTables,hframe⟩ := selectorDepthInitLoop_continue c layout pre post seed
    0 c.depth (t+14) (by simp) (by omega) hseedState (by simp [SelectorDepthPrefix])
  have hLoop : EndStatement.exec P (t+14+(15*c.depth+2)) pre.length seed =
      EndStatement.exec P (t+14) pre'.length mid := by
    rw [hprog] at hloop
    simpa only [hpre,hpre',Nat.add_assoc] using hloop
  have hMidRegs : c.Registers mid := by
    intro x v hx
    obtain ⟨hStable,hSmall,_⟩ := selectorFixedRegister_range hx
    have hp := layout.powerLow
    exact (hframe x hStable (Or.inl (by omega))).trans (hseedRegs x v hx)
  have hSmall (x : ℤ) (hx : x < 46) (hs : x < 6 ∨ 14 ≤ x ∧ x ≠ 15)
      (he : x ∉ ([0,1,2,4,6,7,8,9,10,11,12,13,14,20,41] : List ℤ)) : mid x = m x := by
    have hp := layout.powerLow
    exact (hframe x hs (Or.inl (by omega))).trans (selectorInitSeed_frame m x he)
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStack := layout.stackStart
  have hzStack : c.zero < c.stack := by omega
  have hpc : mid 20 = BitVec.ofInt w c.stack := (hframe 20 (by decide) (Or.inl (by omega))).trans hseedStack
  have hz : mid 2 = 0 := hMidRegs 2 0 (by simp [SelectorGeneratorConfig.fixed])
  obtain ⟨next,hend,hLoaded,hCount,hZero,hEndFrame⟩ :=
    selectorInitFinish_continue c pre' after mid t base inputBase inputStride hzero.1
      (by omega) hstack hpc hfinal.unit hz (hMidRegs 35 _ (by simp [SelectorGeneratorConfig.fixed]))
      hfinal.count
      ((hSmall 19 (by decide) (by decide) (by decide)).trans args.depth)
      ((hSmall 16 (by decide) (by decide) (by decide)).trans args.base)
      ((hSmall 17 (by decide) (by decide) (by decide)).trans args.inputBase)
      ((hSmall 18 (by decide) (by decide) (by decide)).trans args.inputStride) hzStack
  have hEnd : EndStatement.exec P (t+14) pre'.length mid =
      EndStatement.exec P t (e+46) next := by
    have hcode : pre' ++ selectorInitFinish ++ after = P := by
      simpa only [pre',post,hpre,List.append_assoc] using hprog
    rw [hcode] at hend
    simpa only [hpre',Nat.add_assoc] using hend
  refine ⟨next,hseed.trans (hLoop.trans hEnd),hLoaded,?_,?_,?_,?_,hCount,hZero,?_⟩
  · intro x v hx
    obtain ⟨_,hLow,hp⟩ := selectorFixedRegister_range hx
    exact (hEndFrame x hp (by omega) (by omega) (Or.inl (by omega))).trans (hMidRegs x v hx)
  · intro n hn
    have hp' := c.powerAddress n hn
    have hs' := c.spaceAddress n hn
    have ho' := c.offsetAddress n hn
    have hAddr (x : ℤ) (hx : c.power ≤ x) (hy : x < c.stack) : next x = mid x :=
      hEndFrame x (by omega) (by omega) (by omega) (Or.inl hy)
    obtain ⟨hp'',hs'',ho''⟩ := hTables n hn
    exact ⟨(hAddr _ (by omega) hp'.2).trans hp'',(hAddr _ (by omega) hs'.2).trans hs'',
      (hAddr _ (by omega) ho'.2).trans ho''⟩
  · exact (hEndFrame 0 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans
      ((hframe 0 (by decide) (Or.inl (by omega))).trans hseedCursor)
  · exact (hEndFrame 44 (by decide) (by decide) (by omega) (Or.inl (by omega))).trans
      ((hSmall 44 (by decide) (by decide) (by decide)).trans args.record)
  · intro x hx htbl hstack' hz
    exact (hEndFrame x (by omega) (by omega) hz hstack').trans
      ((hframe x (by omega) htbl).trans (selectorInitSeed_frame m x (by simp; omega)))


/-- Complete fixed transform code with table and stack initialization. -/
def selectorTransformEvaluator (entry : ℕ) : List EndStatement.Instr :=
  selectorTransformInit entry ++ selectorPreparedEvaluator (entry+46)

theorem selectorTransformEvaluator_length (entry : ℕ) :
    (selectorTransformEvaluator entry).length = 265 := by
  simp [selectorTransformEvaluator,selectorTransformInit_length,selectorPreparedEvaluator_length]

def selectorTransformFuel {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) : ℕ :=
  15*c.depth+32+c.generatorFuel weight base inputBase inputStride+
    26*SelectorGeneratorConfig.recordCount a b c.depth+5

theorem selectorTransformFuel_le {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ) :
    selectorTransformFuel c weight base inputBase inputStride ≤
      15*c.depth+40+(29*b+77)*SelectorBuildTask.visitFuel a b c.depth+
        26*SelectorGeneratorConfig.recordCount a b c.depth := by
  have h := c.generatorFuel_le weight base inputBase inputStride
  unfold selectorTransformFuel
  omega

/-- Input and coefficient data are below the stack and outside the
initialization table columns and the zero cell. -/
def SelectorTransformDataCell {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (x : ℤ) : Prop :=
  46 ≤ x ∧ x < c.stack ∧ (x < c.power ∨ c.offset+c.depth ≤ x) ∧ x ≠ c.zero


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The largest input address of a nonempty radix array with this stride. -/
def selectorInputLimit (b depth base stride : ℕ) : ℕ :=
  base+stride*(b^depth-1)

private def SelectorWorkWithin (a b workLo workHi depth base : ℕ) : Prop :=
  workLo ≤ base ∧ base+selectorTraceSpace a b depth ≤ workHi

private def SelectorInputWithin (b inputLo inputHi depth base stride : ℕ) : Prop :=
  inputLo ≤ base ∧ selectorInputLimit b depth base stride < inputHi

def SelectorTaskFootprint (a b workLo workHi inputLo inputHi : ℕ) : SelectorBuildTask → Prop
  | .visit n base ib stride => SelectorWorkWithin a b workLo workHi n base ∧
      SelectorInputWithin b inputLo inputHi n ib stride
  | .children n base ib stride _ => SelectorWorkWithin a b workLo workHi (n+1) base ∧
      SelectorInputWithin b inputLo inputHi (n+1) ib stride
  | .outputs n base _ _ _ => SelectorWorkWithin a b workLo workHi (n+1) base

private theorem selectorInputLimit_child (b n ib stride : ℕ) (digit : Fin b) :
    selectorInputLimit b n (ib+stride*digit.val) (stride*b) ≤ selectorInputLimit b (n+1) ib stride := by
  have hb : 0 < b := Nat.zero_lt_of_lt digit.isLt
  have hb' : 1 ≤ b^n := Nat.one_le_pow _ _ hb
  have hSub : b^n = (b^n-1)+1 := by omega
  have hPower : b^(n+1) = b*(b^n-1)+b := by
    rw [pow_succ']
    calc
      b*b^n = b*((b^n-1)+1) := congrArg (b*·) hSub
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have hDigit : digit.val+b*(b^n-1) ≤ b^(n+1)-1 := by
    rw [hPower]
    have h := digit.isLt
    omega
  unfold selectorInputLimit
  have hEquation : ib+stride*digit.val+stride*b*(b^n-1) = ib+stride*(digit.val+b*(b^n-1)) := by ring
  rw [hEquation]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left stride hDigit) ib

theorem selectorTaskFootprint_step {a b workLo workHi inputLo inputHi : ℕ}
    (weight : Fin a → Fin b → ℤ) (task : SelectorBuildTask)
    (h : SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    ∀ next ∈ (task.step weight).2, SelectorTaskFootprint a b workLo workHi inputLo inputHi next := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => simp [SelectorBuildTask.step]
    | succ n =>
      intro x hx
      simp only [SelectorBuildTask.step,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl
      · exact h
      · exact h.1
  | children n base ib stride d =>
    intro x hx
    by_cases hd : d < b
    · simp only [SelectorBuildTask.step,dif_pos hd,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl|rfl
      · have hw := h.1
        have hi := h.2
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
        · exact hw.1.trans (Nat.le_add_right _ _)
        · have hEnd := selectorTraceChildBase_end a b n base ⟨d,hd⟩
          have hAll := hw.2
          simp only [selectorTraceSpace] at hAll
          omega
        · exact hi.1.trans (Nat.le_add_right _ _)
        · exact (selectorInputLimit_child b n ib stride ⟨d,hd⟩).trans_lt hi.2
      · exact h
    · simp [SelectorBuildTask.step,hd] at hx
  | outputs n base index head tail =>
    intro x hx
    by_cases hi : index < a^(n+1)
    · by_cases hh : head < a
      · simp only [SelectorBuildTask.step,dif_pos hi,dif_pos hh,List.mem_cons,
          List.mem_nil_iff,or_false] at hx
        subst x
        exact h
      · simp [SelectorBuildTask.step,hi,hh] at hx
    · simp [SelectorBuildTask.step,hi] at hx

private theorem selectorOutputSourceWithin {a b workLo workHi n base index head tail : ℕ}
    (hi : index < a^(n+1)) (hh : head < a) (he : index = head+a*tail)
    (hw : SelectorWorkWithin a b workLo workHi (n+1) base) (d : Fin b) :
    workLo ≤ base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n ∧
      base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n < workHi := by
  have hr := selectorRank_head_tail (n := n) ⟨index,hi⟩ head tail hh he
  have ht : tail < a^n := by rw [← hr.2]; exact Fin.isLt _
  let child := selectorTraceChildBase a b n base d
  let addr := selectorTraceAddress a b n child ⟨tail,ht⟩
  have heq : addr = base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n := by
    simp [addr,child,selectorTraceAddress,selectorTraceChildBase]
    ring
  rw [← heq]
  have hv := selectorTraceAddress_mem a b n child ⟨tail,ht⟩
  refine ⟨hw.1.trans ((Nat.le_add_right _ _).trans hv.1),?_⟩
  have hEnd := selectorTraceChildBase_end a b n base d
  have hAll := hw.2
  simp only [selectorTraceSpace] at hAll
  exact hv.2.trans_le (hEnd.trans (by omega))

private theorem selectorOutputDestWithin {a b workLo workHi n base index : ℕ}
    (hi : index < a^(n+1)) (hw : SelectorWorkWithin a b workLo workHi (n+1) base) :
    let dst := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    workLo ≤ dst ∧ dst < workHi := by
  have hf := selectorTraceAddress_mem a b (n+1) base ⟨index,hi⟩
  exact ⟨hw.1.trans hf.1,hf.2.trans_le hw.2⟩

def selectorInterval (lo hi : ℕ) (x : ℕ) : Prop := lo ≤ x ∧ x < hi

def selectorTransformScratch (temp : ℤ) (lo hi : ℕ) (x : ℤ) : Prop :=
  x = temp ∨ (lo:ℤ) ≤ x ∧ x < hi

private theorem selectorFootprint_taskSafe {w a b workLo workHi inputLo inputHi : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (htemp : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi))
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    c.TaskSafe (selectorInterval inputLo inputHi) (selectorTransformScratch c.temp workLo workHi) task := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      refine ⟨Or.inr ⟨by exact_mod_cast hw.1.1,?_⟩,hw.2.1,?_⟩
      · have hh := hw.1.2
        simp [selectorTraceSpace] at hh
        exact_mod_cast hh
      · have hh := hw.2.2
        simpa [selectorInputLimit] using hh
    | succ => trivial
  | children => trivial
  | outputs n base index head tail =>
    intro hi
    have hd := selectorOutputDestWithin (b := b) hi hw
    have hDst : (workLo:ℤ) ≤ selectorTraceAddress a b (n+1) base ⟨index,hi⟩ ∧
        (selectorTraceAddress a b (n+1) base ⟨index,hi⟩:ℤ) < workHi :=
      ⟨by exact_mod_cast hd.1,by exact_mod_cast hd.2⟩
    refine ⟨hv.1,Or.inr hDst,fun h => htemp (h ▸ hDst),?_⟩
    intro d he
    have hs := selectorOutputSourceWithin hi hv.1 hv.2 hw d
    have hs' : (workLo:ℤ) ≤ (base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n:ℕ) ∧
        ((base+selectorTraceOffset a b n+tail+d.val*selectorTraceSpace a b n:ℕ):ℤ) < workHi :=
      ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩
    exact htemp (he ▸ hs')

theorem selectorFootprint_safeFor {w a b workLo workHi inputLo inputHi : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (htemp : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi))
    (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b workLo workHi inputLo inputHi task) :
    c.SafeFor weight (selectorInterval inputLo inputHi) (selectorTransformScratch c.temp workLo workHi) budget tasks := by
  induction budget generalizing tasks with
  | zero => trivial
  | succ n ih =>
    cases tasks with
    | nil => trivial
    | cons task rest =>
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      refine ⟨selectorFootprint_taskSafe c htemp task hv' hw',ih _ ?_ ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
        · exact hv q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact selectorTaskFootprint_step weight task hw' q hq
        · exact hw q (List.mem_cons_of_mem _ hq)


/-- Contiguous read and work ranges discharge the dynamic trace address
hypotheses. Input and coefficient cells are protected during setup. -/
structure SelectorTransformFootprint {w a b : ℕ} (c : SelectorGeneratorConfig w a b) where
  inputLo : ℕ
  inputHi : ℕ
  workLo : ℕ
  workHi : ℕ
  workLow : 12 ≤ workLo
  workEnd : (workHi:ℤ) ≤ c.records
  temporaryLow : 12 ≤ c.temp
  temporaryEnd : c.temp < c.records
  temporaryOutside : ¬((workLo:ℤ) ≤ c.temp ∧ c.temp < workHi)
  zeroOutside : ¬selectorTransformScratch c.temp workLo workHi c.zero
  inputOutside : ∀ i, selectorInterval inputLo inputHi i →
    ¬selectorTransformScratch c.temp workLo workHi i
  coefficientOutside : ∀ i : Fin a, ∀ j : Fin b,
    ¬selectorTransformScratch c.temp workLo workHi (c.coefficient+i.val*b+j.val)
  inputCells : ∀ i, selectorInterval inputLo inputHi i → SelectorTransformDataCell c i
  coefficientCells : ∀ i : Fin a, ∀ j : Fin b,
    SelectorTransformDataCell c (c.coefficient+i.val*b+j.val)

namespace SelectorTransformFootprint

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

def readable (fp : SelectorTransformFootprint c) : ℕ → Prop :=
  selectorInterval fp.inputLo fp.inputHi

def scratch (fp : SelectorTransformFootprint c) : ℤ → Prop :=
  selectorTransformScratch c.temp fp.workLo fp.workHi

theorem arena (fp : SelectorTransformFootprint c) : c.RecordArena fp.readable fp.scratch where
  temp := Or.inl rfl
  zero := fp.zeroOutside
  input := fp.inputOutside
  coefficient := fp.coefficientOutside

private theorem task_record_fits (fp : SelectorTransformFootprint c)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack)
    (hrecord : c.records < (2:ℤ)^(w-1))
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) : r.Fits w ∧ r.dst < c.records := by
  let limit := (2:ℤ)^(w-1)
  have hstack := c.stackHigh
  have hWork (x : ℕ) (hl : fp.workLo ≤ x) (hh : x < fp.workHi) :
      12 ≤ (x:ℤ) ∧ (x:ℤ) < limit ∧ (x:ℤ) < c.records := by
    have hlo := fp.workLow
    have hend := fp.workEnd
    have hne : (x:ℤ) < fp.workHi := by exact_mod_cast hh
    have hl' : (fp.workLo:ℤ) ≤ x := by exact_mod_cast hl
    exact ⟨by exact_mod_cast (hlo.trans hl),by omega,by omega⟩
  have htemp : 12 ≤ c.temp ∧ c.temp < limit ∧ c.temp < c.records :=
    ⟨fp.temporaryLow,fp.temporaryEnd.trans hrecord,fp.temporaryEnd⟩
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have hr' : r = selectorLeafRecord base ib c.zero := by simpa [SelectorGeneratorConfig.emit] using hr
      subst r
      have hb : base < fp.workHi := by
        have h := hw.1.2
        simp [selectorTraceSpace] at h
        omega
      have hd := hWork base hw.1.1 hb
      have hread : fp.readable ib := ⟨hw.2.1,by simpa [selectorInputLimit] using hw.2.2⟩
      have hSrc := fp.inputCells ib hread
      change (12 ≤ (base:ℤ) ∧ (base:ℤ) < limit ∧ 12 ≤ (ib:ℤ) ∧ (ib:ℤ) < limit ∧
        12 ≤ c.zero ∧ c.zero < limit) ∧ (base:ℤ) < c.records
      exact ⟨⟨hd.1,hd.2.1,by have h := hSrc.1; omega,by have h := hSrc.2.1; omega,
        by omega,by omega⟩,hd.2.2⟩
    | succ => simp [SelectorGeneratorConfig.emit] at hr
  | children => simp [SelectorGeneratorConfig.emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
      have hDest := selectorOutputDestWithin (b := b) hi hw
      have hd := hWork dest hDest.1 hDest.2
      simp only [SelectorGeneratorConfig.emit,dif_pos hi,SelectorGeneratorConfig.dot,
        selectorPositionalDotRecords,List.mem_cons] at hr
      rcases hr with hr|hr
      · subst r
        exact ⟨⟨hd.1,hd.2.1,hd.1,hd.2.1,hd.1,hd.2.1⟩,hd.2.2⟩
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨j,rfl⟩,hr⟩ := hr
        have hh : head < a := hv.1
        have hSrc := selectorOutputSourceWithin hi hh hv.2 hw j
        have hs := hWork _ hSrc.1 hSrc.2
        have hc := fp.coefficientCells ⟨head,hh⟩ j
        have hc₁ : 12 ≤ c.coefficient+head*b+j.val := by have h := hc.1; exact le_trans (by decide) h
        have hc₂ : c.coefficient+head*b+j.val < limit := by
          have h : c.coefficient+head*b+j.val < c.stack := hc.2.1
          omega
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with hr|hr
        · subst r
          exact ⟨⟨htemp.1,htemp.2.1,hc₁,hc₂,hs.1,hs.2.1⟩,htemp.2.2⟩
        · subst r
          exact ⟨⟨hd.1,hd.2.1,hd.1,hd.2.1,htemp.1,htemp.2.1⟩,hd.2.2⟩
    · simp [SelectorGeneratorConfig.emit,hi] at hr

theorem emission_records_fit (fp : SelectorTransformFootprint c)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack) (hrecord : c.records < (2:ℤ)^(w-1))
    (weight : Fin a → Fin b → ℤ) (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task) :
    ∀ r ∈ selectorTraversalEmission weight c.emit budget tasks, r.Fits w ∧ r.dst < c.records := by
  induction budget generalizing tasks with
  | zero => simp [selectorTraversalEmission]
  | succ n ih =>
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      intro r hr
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      simp only [selectorTraversalEmission,List.mem_append] at hr
      rcases hr with hr|hr
      · exact fp.task_record_fits hzeroLo hzeroHi hrecord task hv' hw' r hr
      · apply ih _ ?_ ?_ r hr
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
          · exact hv q (List.mem_cons_of_mem _ hq)
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact selectorTaskFootprint_step weight task hw' q hq
          · exact hw q (List.mem_cons_of_mem _ hq)

end SelectorTransformFootprint


theorem SelectorTransformFootprint.initial_admissible {w a b : ℕ}
    {c : SelectorGeneratorConfig w a b} (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ)
    (hzeroLo : 46 ≤ c.zero) (hzeroHi : c.zero < c.stack) (hrecord : c.records < (2:ℤ)^(w-1))
    (hwork : fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi)
    (hinput : fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi) :
    c.SafeFor weight fp.readable fp.scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride) ∧
    (∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w ∧ r.dst < c.records) ∧
    (∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) := by
  let tasks := c.initialTasks base inputBase inputStride
  let budget := SelectorBuildTask.visitFuel a b c.depth
  have hv : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  have hf : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task := by
    intro task ht
    have he : task = .visit c.depth base inputBase inputStride := by
      simpa [tasks,SelectorGeneratorConfig.initialTasks] using ht
    subst task
    exact ⟨hwork,hinput⟩
  have hFit := fp.emission_records_fit hzeroLo hzeroHi hrecord weight budget tasks hv hf
  have hSafe := selectorFootprint_safeFor c weight fp.temporaryOutside budget tasks hv hf
  refine ⟨hSafe,hFit,?_⟩
  intro out
  let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
  have h := selectorTraceAddress_mem a b c.depth base (finFunctionFinEquiv out)
  have hd : fp.workLo ≤ dst := hwork.1.trans h.1
  have hd' : dst < fp.workHi := h.2.trans_le hwork.2
  refine ⟨fp.workLow.trans hd,?_⟩
  intro he
  apply fp.temporaryOutside
  have hl : (fp.workLo:ℤ) ≤ dst := by exact_mod_cast hd
  have hh : (dst:ℤ) < fp.workHi := by exact_mod_cast hd'
  exact he ▸ ⟨hl,hh⟩




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The ABI words stored in a descriptor, in increasing address order. -/
def SelectorGeneratorConfig.descriptor {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : List ℤ :=
  [c.temp,base,inputBase,inputStride,c.depth,c.stack,c.space,c.offset,b,c.coefficient,c.zero,a,c.power,c.records]

@[simp] theorem selectorDescriptor_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : (c.descriptor base inputBase inputStride).length = 14 := rfl

def selectorDescriptorRegisters : List ℤ := [44,42,39,35,34,33,32,31,21,19,18,17,16,5]

private theorem selectorDescriptorPop_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have h : x ≠ r ∧ x ∉ rs := by simpa using hn
    rw [selectorPopWordsState,ih _ _ h.2,Function.update_of_ne h.1,Function.update_of_ne hx]

private theorem selectorDescriptorPop_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 46 ∧ r ≠ 20) (hp : 46+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorDescriptorPop_frame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
      exact Function.update_self ..
    · rw [hlen] at hp
      change selectorPopWordsState mid (p-1) rs (rs.get j) = m _
      rw [ih mid (p-1) j hn'.2 hreg' (by omega)]
      have hj : (j.val:ℤ) < rs.length := by exact_mod_cast j.isLt
      have hv : mid (p-1-1-↑j.val) = m (p-1-1-↑j.val) := by
        simp only [mid,Function.update_of_ne (by omega : p-1-1-↑j.val ≠ r),
          Function.update_of_ne (by omega : p-1-1-↑j.val ≠ 20)]
      rw [hv]
      congr 1
      change p-1-1-(j.val:ℤ) = p-1-((j.val+1:ℕ):ℤ)
      push_cast
      omega

def selectorLoadDescriptor : List EndStatement.Instr :=
  .one 1 :: selectorStackPopWords selectorDescriptorRegisters

theorem selectorLoadDescriptor_length : selectorLoadDescriptor.length = 29 := by
  simp [selectorLoadDescriptor,selectorDescriptorRegisters]

/-- Load an immutable descriptor through its past-the-end pointer in cell
20. The fixed loader executes 29 instructions, then the transform can
reuse that cell for its own stack cursor. -/
theorem selectorLoadDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p : ℤ) (base inputBase inputStride t : ℕ)
    (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1)) (hptr : m 20 = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base inputBase inputStride)[i.val]) :
    let P := before ++ selectorLoadDescriptor ++ after
    ∃ next, EndStatement.exec P (t+29) before.length m = EndStatement.exec P t (before.length+29) next ∧
      SelectorInitArguments c next base inputBase inputStride ∧
      next 20 = BitVec.ofInt w p ∧
      ∀ x : ℤ, x ≠ 1 → x ≠ 20 → x ∉ selectorDescriptorRegisters → next x = m x := by
  let e := before.length
  let P := before ++ selectorLoadDescriptor ++ after
  let regs := selectorDescriptorRegisters
  let mid := Function.update m 1 (1:BitVec w)
  let pre := before ++ [EndStatement.Instr.one 1]
  let next := selectorPopWordsState mid (p+14) regs
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hFirst : EndStatement.exec P (t+29) e m = EndStatement.exec P (t+28) pre.length mid := by
    have hat : P.getD e .reject = .one 1 := by
      simp [P,e,selectorLoadDescriptor,List.append_assoc,List.getD]
    rw [show t+29 = (t+28)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+28) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show mid x = _ from Function.update_apply ..]
  have hregs (r : ℤ) (hr : r ∈ regs) : r < 46 ∧ r ≠ 20 ∧ r ≠ 1 := by
    simp [regs,selectorDescriptorRegisters] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hlen : regs.length = 14 := rfl
  have hnodup : regs.Nodup := by decide
  obtain ⟨he,hptr',hframe⟩ := selectorStackPopWords_continue pre after mid regs (p+14) t
    (by have h := c.wordWidth; omega) (by rw [hlen]; omega) hend
    ((Function.update_of_ne (by decide : (20:ℤ) ≠ 1) _ _).trans hptr) (Function.update_self ..)
    (fun r hr => (hregs r hr).2)
  have hSecond : EndStatement.exec P (t+28) pre.length mid = EndStatement.exec P t (e+29) next := by
    have hcode : pre ++ selectorStackPopWords regs ++ after = P := by
      simp [P,pre,regs,selectorLoadDescriptor,List.append_assoc]
    rw [hcode] at he
    simpa only [hlen,hpre,Nat.add_assoc,next] using he
  have hSlot (j : Fin regs.length) : next (regs.get j) =
      BitVec.ofInt w (c.descriptor base inputBase inputStride)[13-j.val] := by
    have hj : j.val < 14 := by exact j.isLt
    let i : Fin 14 := ⟨13-j.val,by omega⟩
    have he : p+14-1-(j.val:ℤ) = p+i.val := by
      have he' : (i.val:ℤ) = 13-j.val := Int.ofNat_sub (by omega)
      rw [he']
      omega
    have hx : p+(i.val:ℤ) ≠ 1 := by omega
    have hd := selectorDescriptorPop_data mid (p+14) regs j hnodup
      (fun r hr => ⟨(hregs r hr).1,(hregs r hr).2.1⟩) (by rw [hlen]; omega)
    rw [he,show mid (p+i.val) = m (p+i.val) from Function.update_of_ne hx _ _] at hd
    exact hd.trans (hdesc i)
  refine ⟨next,hFirst.trans hSecond,?_,?_,?_⟩
  · exact ⟨hSlot ⟨13,by rw [hlen]; decide⟩,hSlot ⟨12,by rw [hlen]; decide⟩,hSlot ⟨11,by rw [hlen]; decide⟩,hSlot ⟨10,by rw [hlen]; decide⟩,hSlot ⟨9,by rw [hlen]; decide⟩,hSlot ⟨8,by rw [hlen]; decide⟩,hSlot ⟨7,by rw [hlen]; decide⟩,hSlot ⟨6,by rw [hlen]; decide⟩,hSlot ⟨5,by rw [hlen]; decide⟩,
      hSlot ⟨4,by rw [hlen]; decide⟩,hSlot ⟨3,by rw [hlen]; decide⟩,hSlot ⟨2,by rw [hlen]; decide⟩,hSlot ⟨1,by rw [hlen]; decide⟩,hSlot ⟨0,by rw [hlen]; decide⟩⟩
  · simpa [hlen,next] using hptr'
  · intro x hx h20 hxr
    exact (hframe x h20 hxr).trans (Function.update_of_ne hx _ _)

/-- Descriptor words in increasing address order are the ID cursor, value
cursor, accumulator base, negative count, jump flag, and one. -/
def selectorScatterLoadRegisters : List ℤ := [19,15,14,12,11,10]

def selectorScatterLoadDescriptor : List EndStatement.Instr :=
  selectorStackPopWords selectorScatterLoadRegisters

theorem selectorScatterLoadDescriptor_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p ids values base : ℤ) (count t : ℕ) (hw : 0 < w)
    (hp : 46 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w (p+6)) (hone : m 1 = 1)
    (h0 : m p = BitVec.ofInt w ids) (h1 : m (p+1) = BitVec.ofInt w values)
    (h2 : m (p+2) = BitVec.ofInt w base) (h3 : m (p+3) = BitVec.ofInt w (-(count : ℤ)))
    (h4 : m (p+4) = BitVec.ofInt w (-1)) (h5 : m (p+5) = BitVec.ofInt w 1) :
    let P := before ++ selectorScatterLoadDescriptor ++ after
    ∃ next, EndStatement.exec P (t+12) before.length m =
      EndStatement.exec P t (before.length+12) next ∧
      next 10 = BitVec.ofInt w ids ∧ next 11 = BitVec.ofInt w values ∧
      next 12 = BitVec.ofInt w base ∧ next 14 = BitVec.ofInt w (-(count : ℤ)) ∧
      next 15 = BitVec.ofInt w (-1) ∧ next 19 = BitVec.ofInt w 1 ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z = m z := by
  let regs := selectorScatterLoadRegisters
  have hr (r : ℤ) (hm : r ∈ regs) : 0 ≤ r ∧ r < 46 ∧ r ≠ 20 := by
    simp [regs,selectorScatterLoadRegisters] at hm
    rcases hm with h|h|h|h|h|h <;> omega
  obtain ⟨he,_,hf⟩ := selectorStackPopWords_continue before after m regs (p+6) t
    hw (by change 21+6 ≤ p+6; omega) hend hptr hone (fun r hm => by
      simp [regs,selectorScatterLoadRegisters] at hm
      rcases hm with h|h|h|h|h|h <;> omega)
  have hSlot (j : Fin 6) :
      selectorPopWordsState m (p+6) regs (regs.get ⟨j.val,j.isLt⟩) =
        m (p+5-j.val) := by
    have hs := selectorDescriptorPop_data m (p+6) regs ⟨j.val,j.isLt⟩
      (by decide) (fun r h => (hr r h).2) (by change 46+6 ≤ p+6; omega)
    rw [show p+6-1 = p+5 by omega] at hs
    exact hs
  have hS0 := hSlot ⟨5,by decide⟩
  have hS1 := hSlot ⟨4,by decide⟩
  have hS2 := hSlot ⟨3,by decide⟩
  have hS3 := hSlot ⟨2,by decide⟩
  have hS4 := hSlot ⟨1,by decide⟩
  have hS5 := hSlot ⟨0,by decide⟩
  rw [show p+5-(5:ℕ) = p by omega,h0] at hS0
  rw [show p+5-(4:ℕ) = p+1 by omega,h1] at hS1
  rw [show p+5-(3:ℕ) = p+2 by omega,h2] at hS2
  rw [show p+5-(2:ℕ) = p+3 by omega,h3] at hS3
  rw [show p+5-(1:ℕ) = p+4 by omega,h4] at hS4
  rw [show p+5-(0:ℕ) = p+5 by omega,h5] at hS5
  exact ⟨_,he,hS0,hS1,hS2,hS3,hS4,hS5,fun z hz =>
    hf z (by omega) (fun hm => by have hh := hr z hm; omega)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

private def preservedEvaluatorInit : List SelectorRegisterOp :=
  [.add 0 44 2, .add 3 4 2, .add 2 45 2]

private theorem preservedEvaluatorInit_regs {w : ℕ} (m : ℤ → BitVec w) (hz : m 2 = 0) :
    let next := preservedEvaluatorInit.foldl SelectorRegisterOp.apply m
    next 0 = m 44 ∧ next 3 = m 4 ∧ next 2 = m 45 ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 2 → x ≠ 3 → next x = m x := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · simp [preservedEvaluatorInit,SelectorRegisterOp.apply,hz]
  · intro x h0 h2 h3
    simp [preservedEvaluatorInit,SelectorRegisterOp.apply,h0,h2,h3]

theorem selectorPreparedEvaluator_continue_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (hSafe : c.SafeFor weight readable scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride))
    (hstack : SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride))
    (hregs : c.Registers m) (htab : c.Tables m) (hInput : c.RecordInputs readable input weight m)
    (hcursor : m 0 = BitVec.ofInt w c.records)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hxtra : 45 < c.stack) (hrstart : m 44 = BitVec.ofInt w c.records)
    (hrcount : m 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)))
    (hzd : 44 ≤ c.zero ∧ c.zero < c.stack)
    (hid : ∀ i, readable i → 44 ≤ (i:ℤ) ∧ (i:ℤ) < c.stack)
    (hcd : ∀ i : Fin a, ∀ j : Fin b,
      44 ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < c.stack)
    (hfit : ∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w)
    (hdisjoint : ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      ¬(c.records ≤ r.dst ∧ r.dst < c.records+6*((c.generatedRecords weight base inputBase inputStride).length:ℤ)))
    (hout : ∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) :
    let P := before ++ selectorPreparedEvaluator before.length ++ after
    let count := SelectorGeneratorConfig.recordCount a b c.depth
    let fuel := c.generatorFuel weight base inputBase inputStride+26*count+5
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+219) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, 44 ≤ x → (x : ℤ) < c.stack → (x : ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 44 ≤ x →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.temp → base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  let e := before.length
  let P := before ++ selectorPreparedEvaluator e ++ after
  let pre := before ++ selectorTraversalDriver e
  let pre' := pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr
  let post := selectorInterpreter (e+192) ++ after
  let rs := c.generatedRecords weight base inputBase inputStride
  let Count := SelectorGeneratorConfig.recordCount a b c.depth
  let gen := c.generatorFuel weight base inputBase inputStride
  let iters := 26*rs.length+2
  have hp : pre.length = e+189 := by simp [pre,e,selectorTraversalDriver_length]
  have hp' : pre'.length = e+192 := by simp [pre',hp,preservedEvaluatorInit,Nat.add_assoc]
  have hLen : rs.length = Count := c.generatedRecords_length weight base inputBase inputStride
  have hw := c.wordWidth
  have hlow := c.stackLow
  have hhigh := c.stackHigh
  obtain ⟨generated,he,hs,hframe⟩ :=
    c.generate weight before (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post)
      m base inputBase inputStride (t+iters+3) hstack hregs htab hcursor hreserve
  have hgen : EndStatement.exec P (t+iters+3+gen) e m =
      EndStatement.exec P (t+iters+3) pre.length generated := by
    have hcode : before ++ selectorTraversalDriver e ++
        (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post) = P := by
      change before ++ selectorTraversalDriver e ++
        (preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post) =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [post,List.append_assoc]
    rw [hcode] at he
    simpa [pre,hp,e,gen,List.append_assoc] using he
  let ready := preservedEvaluatorInit.foldl SelectorRegisterOp.apply generated
  have hz : generated 2 = 0 := hs.registers 2 0 (by simp [SelectorGeneratorConfig.fixed])
  obtain ⟨h0,h3,h2,hf⟩ := preservedEvaluatorInit_regs generated hz
  have h0' : ready 0 = BitVec.ofInt w c.records := h0.trans ((hframe 44 (by decide) (Or.inl (by omega))).trans hrstart)
  have h2' : ready 2 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    rw [hLen]
    exact h2.trans ((hframe 45 (by decide) (Or.inl hxtra)).trans hrcount)
  have h1' : ready 1 = 1 := (hf 1 (by decide) (by decide) (by decide)).trans
    (hs.registers 1 1 (by simp [SelectorGeneratorConfig.fixed]))
  have h3' : (ready 3).toInt < 0 := by
    have hpos : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
    change ((preservedEvaluatorInit.foldl SelectorRegisterOp.apply generated) 3).toInt < 0
    rw [h3,hs.registers 4 (-1) (by simp [SelectorGeneratorConfig.fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hinit : EndStatement.exec P (t+iters+3) pre.length generated =
      EndStatement.exec P (t+iters) pre'.length ready := by
    have hcode : pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post = P := by
      change pre ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++ post =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [pre,post,List.append_assoc]
    have hh := SelectorRegisterOp.run_continue pre post preservedEvaluatorInit generated (t+iters)
    rw [hcode] at hh
    simpa only [show preservedEvaluatorInit.length = 3 from rfl,ready, hp,hp'] using hh
  have hReadyFrame (x : ℤ) (hx : 44 ≤ x) (hs : x < c.stack) : ready x = m x :=
    (hf x (by omega) (by omega) (by omega)).trans (hframe x (Or.inr hx) (Or.inl hs))
  have hinput' : c.RecordInputs readable input weight ready := by
    exact ⟨(hReadyFrame _ hzd.1 hzd.2).trans hInput.zero,
      fun i hi => (hReadyFrame _ (hid i hi).1 (hid i hi).2).trans (hInput.input i hi),
      fun i j => (hReadyFrame _ (hcd i j).1 (hcd i j).2).trans (hInput.coefficient i j)⟩
  have hstream : selectorRecordsLoaded ready c.records rs := by
    intro i
    have haddr : 44 ≤ c.records+6*(i.val:ℤ) := by omega
    have h := hs.loaded i
    unfold SelectorRecord.Loaded at h ⊢
    rw [show ready (c.records+6*i.val) = generated (c.records+6*i.val) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+1) = generated (c.records+6*i.val+1) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+2) = generated (c.records+6*i.val+2) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+3) = generated (c.records+6*i.val+3) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+4) = generated (c.records+6*i.val+4) from
        hf _ (by omega) (by omega) (by omega),
      show ready (c.records+6*i.val+5) = generated (c.records+6*i.val+5) from
        hf _ (by omega) (by omega) (by omega)]
    exact h
  have hend : c.records+6*(rs.length:ℤ) < (2:ℤ)^(w-1) := by
    simpa [SelectorGeneratorConfig.cursor,SelectorGeneratorConfig.pending] using hs.reserve
  obtain ⟨hint,_,_,hfold⟩ := selectorInterpreter_continue pre' after rs ready c.records t
    (by omega) (by omega) hend h0' h1' h2' h3' hfit hstream hdisjoint
  let result := (selectorInterpreterTick^[rs.length]) ready
  have hint' : EndStatement.exec P (t+iters) pre'.length ready =
      EndStatement.exec P t (e+219) result := by
    have hcode : pre' ++ selectorInterpreter pre'.length ++ after = P := by
      rw [hp']
      change pre' ++ selectorInterpreter (e+192) ++ after =
        before ++ (selectorTraversalDriver e ++ preservedEvaluatorInit.map SelectorRegisterOp.instr ++
          selectorInterpreter (e+192)) ++ after
      simp [pre',pre,List.append_assoc]
    rw [hcode] at hint
    simpa only [iters,hp',result,Nat.add_assoc] using hint
  have hresult (x : ℕ) (hx : 12 ≤ x) (htemp : (x : ℤ) ≠ c.temp) :
      result x = BitVec.ofInt w (SelectorTraceOp.run input
        (selectorBuildSchedule weight c.depth base inputBase inputStride) (fun z : ℕ => (ready z).toInt) x) := by
    have hMem (y : ℕ) (_ : (y : ℤ) ≠ c.temp) : ready y = BitVec.ofInt w (ready y).toInt :=
      BitVec.ofInt_toInt.symm
    obtain ⟨_,hr⟩ := c.emission_sound input weight readable scratch hArena
      (SelectorBuildTask.visitFuel a b c.depth) (c.initialTasks base inputBase inputStride)
      hSafe ready (fun z : ℕ => (ready z).toInt) hinput' hMem
    exact (hfold x (Or.inr (by exact_mod_cast hx))).trans (hr x htemp)
  refine ⟨result,?_,?_,?_,?_,?_⟩
  · have hFuel : t+iters+3+gen = t+(gen+26*Count+5) := by
      dsimp only [iters]
      rw [hLen]
      omega
    rw [hFuel] at hgen
    exact hgen.trans (hinit.trans hint')
  · intro out
    let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
    have hlow' : 12 ≤ (dst:ℤ) := by exact_mod_cast (hout out).1
    have htemp := (hout out).2
    rw [hresult dst (hout out).1 htemp]
    exact congrArg (BitVec.ofInt w) (selectorBuildSchedule_run weight c.positive c.depth base
      inputBase inputStride input (fun z : ℕ => (ready z).toInt) out)
  · intro x hx hstack' htemp houtside
    rw [hresult x (by omega) htemp, selectorBuildSchedule_eq weight c.positive,
      selectorNumericTrace, selectorTraceCode_run_outside _ _ _ _ _ _ _ houtside, BitVec.ofInt_toInt]
    exact hReadyFrame _ (by exact_mod_cast hx) hstack'

  · intro x hx
    have hRecords (records : List SelectorRecord) (mem : ℤ → BitVec w)
        (hfit : ∀ r ∈ records, r.Fits w) : records.foldl SelectorRecord.apply mem x = mem x := by
      induction records generalizing mem with
      | nil => rfl
      | cons r rs ih =>
        have hDst := (hfit r List.mem_cons_self).1
        rw [List.foldl_cons, ih _ (fun r hr => hfit r (List.mem_cons_of_mem _ hr))]
        exact Function.update_of_ne (by omega) _ _
    exact (hfold x (Or.inl hx)).trans ((hRecords rs ready hfit).trans
      ((hf x (by omega) (by omega) (by omega)).trans (hframe x (Or.inl hx) (Or.inl (by omega)))))
  · intro x hx hcap htemp houtside
    rw [hresult x (by omega) htemp,selectorBuildSchedule_eq weight c.positive,
      selectorNumericTrace,selectorTraceCode_run_outside _ _ _ _ _ _ _ (Or.inr houtside),
      BitVec.ofInt_toInt]
    exact (hf x (by omega) (by omega) (by omega)).trans
      (hframe x (Or.inr (by omega)) (Or.inr hcap))

theorem selectorTransformEvaluator_continue_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (layout : SelectorDepthTableLayout c)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (hSafe : c.SafeFor weight readable scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride))
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power)
    (hid : ∀ i, readable i → SelectorTransformDataCell c i)
    (hin : ∀ i, readable i → m i = BitVec.ofInt w (input i))
    (hcd : ∀ i : Fin a, ∀ j : Fin b,
      SelectorTransformDataCell c (c.coefficient+i.val*b+j.val))
    (hcoeff : ∀ i : Fin a, ∀ j : Fin b,
      m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j))
    (hfit : ∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w)
    (hdisjoint : ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      ¬(c.records ≤ r.dst ∧ r.dst < c.records+6*((c.generatedRecords weight base inputBase inputStride).length:ℤ)))
    (hout : ∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp) :
    let P := before ++ selectorTransformEvaluator before.length ++ after
    ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+265) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, SelectorTransformDataCell c x → (x : ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 46 ≤ x → c.offset+c.depth ≤ (x : ℤ) → c.stack+6 ≤ (x : ℤ) →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.zero → (x : ℤ) ≠ c.temp →
        base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  let e := before.length
  let P := before ++ selectorTransformEvaluator e ++ after
  let pre := before ++ selectorTransformInit e
  let post := selectorPreparedEvaluator (e+46) ++ after
  let remain := c.generatorFuel weight base inputBase inputStride+
    26*SelectorGeneratorConfig.recordCount a b c.depth+5
  have hpre : pre.length = e+46 := by simp [pre,e,selectorTransformInit_length]
  have hStackEnd := c.stackHigh
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStack := layout.stackStart
  have hzStack : c.zero < c.stack := by omega
  have hr : c.records < (2:ℤ)^(w-1) := by
    have hp : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
    omega
  obtain ⟨mid,hi,hStack',hRegs,hTables,hCursor,hBase,hCount,hZero,hFrame⟩ :=
    selectorTransformInit_continue c layout before post m base inputBase inputStride
      (t+remain) args (by omega) hzero
  have hcode : before ++ selectorTransformInit e ++ post = P := by
    simp [P,post,selectorTransformEvaluator,List.append_assoc]
  have hfirst : EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) e m =
      EndStatement.exec P (t+remain) pre.length mid := by
    have htime : t+remain+(15*c.depth+32) = t+selectorTransformFuel c weight base inputBase inputStride := by
      unfold remain selectorTransformFuel
      omega
    change EndStatement.exec (before ++ selectorTransformInit e ++ post) _ e m =
      EndStatement.exec (before ++ selectorTransformInit e ++ post) _ (e+46) mid at hi
    rw [hcode] at hi
    simpa only [hpre,htime] using hi
  have hread (i : ℕ) (hi : readable i) : mid i = BitVec.ofInt w (input i) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hid i hi
    exact (hFrame i (Or.inr h₁) h₃ (Or.inl h₂) h₄).trans (hin i hi)
  have hc (i : Fin a) (j : Fin b) : mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hcd i j
    exact (hFrame _ (Or.inr h₁) h₃ (Or.inl h₂) h₄).trans (hcoeff i j)
  have hInput : c.RecordInputs readable input weight mid := ⟨hZero,hread,hc⟩
  obtain ⟨next,he,ho,hEvalFrame,hNegEval,hEvalSuffix⟩ := selectorPreparedEvaluator_continue_frame c weight pre after mid
    base inputBase inputStride t input readable scratch hArena hSafe hStack' hRegs hTables hInput hCursor
    hreserve (by omega) hBase hCount ⟨by omega,hzStack⟩
    (fun i hi => ⟨by have h := (hid i hi).1; omega,(hid i hi).2.1⟩)
    (fun i j => ⟨by have h := (hcd i j).1; omega,(hcd i j).2.1⟩)
    hfit hdisjoint hout
  have hcode' : pre ++ selectorPreparedEvaluator pre.length ++ after = P := by
    rw [hpre]
    simp [P,pre,selectorTransformEvaluator,List.append_assoc]
  have hlast : EndStatement.exec P (t+remain) pre.length mid = EndStatement.exec P t (e+265) next := by
    rw [hcode'] at he
    simpa only [remain,hpre,Nat.add_assoc] using he
  refine ⟨next,hfirst.trans hlast,ho,?_,?_,?_⟩
  · intro x hdata htemp hregion
    obtain ⟨h46,hstack,hcols,hzero'⟩ := hdata
    exact (hEvalFrame x (by exact_mod_cast (show (44 : ℤ) ≤ x by omega)) hstack htemp hregion).trans
      (hFrame x (Or.inr h46) hcols (Or.inl hstack) hzero')
  · intro x hx
    exact (hNegEval x hx).trans (hFrame x (Or.inl hx) (Or.inl (by omega))
      (Or.inl (by omega)) (by omega))
  · intro x hlo hOffset hStack hCap hZero hTemp hWork
    exact (hEvalSuffix x (by omega) hCap hTemp hWork).trans
      (hFrame x (Or.inr (by omega)) (Or.inr hOffset) (Or.inr hStack) hZero)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem selectorTransformEvaluator_footprint_frame {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (tableLayout : SelectorDepthTableLayout c)
    (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (args : SelectorInitArguments c m base inputBase inputStride)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hzero : 46 ≤ c.zero ∧ c.zero < c.power)
    (hwork : fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi)
    (hinput : fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi)
    (hin : ∀ i, fp.readable i → m i = BitVec.ofInt w (input i))
    (hcoeff : ∀ i : Fin a, ∀ j : Fin b,
      m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) :
    let P := before ++ selectorTransformEvaluator before.length ++ after
    ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base inputBase inputStride) before.length m =
        EndStatement.exec P t (before.length+265) next ∧
      (∀ out : Fin c.depth → Fin a,
        next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)) =
          BitVec.ofInt w (alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out)) ∧
      (∀ x : ℕ, SelectorTransformDataCell c x → (x:ℤ) ≠ c.temp →
        (x < base ∨ base+selectorTraceSpace a b c.depth ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, 46 ≤ x → c.offset+c.depth ≤ (x : ℤ) → c.stack+6 ≤ (x : ℤ) →
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) →
        (x : ℤ) ≠ c.zero → (x : ℤ) ≠ c.temp →
        base+selectorTraceSpace a b c.depth ≤ x → next x = m x) := by
  have hr : c.records < (2:ℤ)^(w-1) := by
    have hnonneg : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
    omega
  have hzs : c.zero < c.stack := by
    have h₁ := tableLayout.spaceStart
    have h₂ := tableLayout.offsetStart
    have h₃ := tableLayout.stackStart
    omega
  obtain ⟨hSafe,hrecord,hout⟩ := fp.initial_admissible weight base inputBase inputStride hzero.1 hzs hr hwork hinput
  exact selectorTransformEvaluator_continue_frame c tableLayout weight before after m
    base inputBase inputStride t input fp.readable fp.scratch fp.arena hSafe args hreserve hzero
    fp.inputCells hin fp.coefficientCells hcoeff (fun r hr => (hrecord r hr).1)
    (fun r hr h => (not_le.mpr (hrecord r hr).2) h.1) hout


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- One tile's static metadata is 51 consecutive words. Each transform
descriptor is preceded by its own past-the-end pointer. -/
structure SelectorTileMetadataLayout where
  start : ℕ

namespace SelectorTileMetadataLayout

def leftPointer (p : SelectorTileMetadataLayout) : ℕ := p.start
def leftDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+1
def rightPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+15
def rightDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+16
def products (p : SelectorTileMetadataLayout) : ℕ := p.start+30
def outputPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+36
def outputDescriptor (p : SelectorTileMetadataLayout) : ℕ := p.start+37
def limit (p : SelectorTileMetadataLayout) : ℕ := p.start+51


/-- Metadata for distinct rows of a batch never overlaps. -/
def atRow (base row : ℕ) : SelectorTileMetadataLayout := ⟨base+51*row⟩



end SelectorTileMetadataLayout

def SelectorGeneratorConfig.descriptorWithPointer {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) : List ℤ :=
  (p+15)::c.descriptor base inputBase stride

@[simp] theorem selectorDescriptorWithPointer_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) :
    (c.descriptorWithPointer p base inputBase stride).length = 15 := rfl

def selectorProductDescriptorWords (left right output len : ℕ) : List ℤ :=
  [left,right,output,-(len:ℤ),1,-1]

@[simp] theorem selectorProductDescriptorWords_length (left right output len : ℕ) :
    (selectorProductDescriptorWords left right output len).length = 6 := rfl

/-- Data contract for a contiguous metadata fragment. -/
def SelectorMetadataLoaded {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (values : List ℤ) : Prop :=
  ∀ i : Fin values.length, m (p+i.val) = BitVec.ofInt w (values.get i)

theorem selectorMetadataLoaded_split {w : ℕ} (m : ℤ → BitVec w)
    (p : ℤ) (left right : List ℤ) (h : SelectorMetadataLoaded m p (left++right)) :
    SelectorMetadataLoaded m p left ∧ SelectorMetadataLoaded m (p+left.length) right := by
  constructor
  · intro i
    have hi : i.val < (left++right).length := by simp; omega
    have hget : (left++right)[i.val] = left[i.val] := List.getElem_append_left i.isLt
    exact (h ⟨i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
  · intro i
    have hi : left.length+i.val < (left++right).length := by simp
    have hget : (left++right)[left.length+i.val] = right[i.val] := by
      rw [List.getElem_append_right (by omega : left.length ≤ left.length+i.val)]
      simp
    have h' := (h ⟨left.length+i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
    change m (p+((left.length+i.val:ℕ):ℤ)) = _ at h'
    simpa [Nat.cast_add,add_assoc] using h'

theorem selectorMetadataLoaded_transport {w : ℕ} {m m' : ℤ → BitVec w}
    {p : ℤ} {values : List ℤ} (h : SelectorMetadataLoaded m p values)
    (hf : ∀ x : ℤ, p ≤ x → x < p+values.length → m' x = m x) :
    SelectorMetadataLoaded m' p values := by
  intro i
  have hi : (i.val:ℤ) < values.length := by exact_mod_cast i.isLt
  exact (hf _ (by omega) (by omega)).trans (h i)

private def selectorTileDescriptorPrep : List SelectorRegisterOp :=
  [.add 3 1 1, .add 3 3 3, .add 3 3 3, .add 3 3 3, .sub 3 3 1,
    .add 3 20 3, .add 0 44 2]

private def selectorTileDescriptorSources : List ℤ :=
  [3,5,16,17,18,19,21,31,32,33,34,35,39,42,0]

/-- Emit one transform descriptor and its pointer from the scalar ABI.
Register 20 is the metadata cursor. -/
def selectorWriteTransformDescriptor : List EndStatement.Instr :=
  selectorTileDescriptorPrep.map SelectorRegisterOp.instr ++ selectorStackPushWords selectorTileDescriptorSources





private def selectorTileProductPrep : List SelectorRegisterOp := [.sub 3 2 19, .sub 4 2 1]

private def selectorTileProductSources : List ℤ := [16,17,18,3,1,4]

/-- Emit the pointwise descriptor from cells 16–19 and the metadata cursor. -/
def selectorWriteProductDescriptor : List EndStatement.Instr :=
  selectorTileProductPrep.map SelectorRegisterOp.instr ++ selectorStackPushWords selectorTileProductSources



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- The row-major address of a matrix entry encoded by paired tensor digits. -/
def selectorTensorRowMajor {a b n : ℕ} (word : Fin n → Fin (a*b)) : ℕ :=
  (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)).val * b^n +
    (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)).val

theorem selectorTensorRowMajor_lt {a b n : ℕ} (word : Fin n → Fin (a*b)) :
    selectorTensorRowMajor word < (a*b)^n := by
  rw [mul_pow]
  unfold selectorTensorRowMajor
  let row : Fin (a^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)
  let col : Fin (b^n) := finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)
  change row.val*b^n+col.val < a^n*b^n
  have h := Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at h
  have hc := col.isLt
  omega

/-- Positive absolute-address map consumed directly by the verified operand
packer. The row-major source remains live until the copy completes. -/
def selectorTensorOperandSource (a b n src j : ℕ) : ℕ :=
  if h : j < (a*b)^n then
    src+selectorTensorRowMajor (finFunctionFinEquiv.symm ⟨j,h⟩)+1
  else 0

theorem selectorTensorOperandSource_at {a b n : ℕ} (src : ℕ) (word : Fin n → Fin (a*b)) :
    selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val =
      src+selectorTensorRowMajor word+1 := by
  unfold selectorTensorOperandSource
  rw [dif_pos (finFunctionFinEquiv word).isLt]
  have hw : (⟨(finFunctionFinEquiv word).val,(finFunctionFinEquiv word).isLt⟩ :
      Fin ((a*b)^n)) = finFunctionFinEquiv word := rfl
  rw [hw,Equiv.symm_apply_apply]

/-- Reuse the existing executable tile loader to copy a compact row-major
operand into exactly the paired-radix order required by the selector arena. -/
theorem selectorPackTensorOperand_meets {lim : Limits} {P : Program}
    {d entry a b n table src dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorPackTileOperandBody)
    (hMap : ∀ j < (a*b)^n, μ (table+j) = (selectorTensorOperandSource a b n src j : ℤ))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hApartMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hApartSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [(a*b)^n,table,dst] μ (45*((a*b)^n)+20) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        μ (src+selectorTensorRowMajor word)) ∧ SameOutside μ out dst ((a*b)^n) := by
  let map := selectorTensorOperandSource a b n src
  have hMapAt (j : ℕ) (hj : j < (a*b)^n) :
      map j = src+selectorTensorRowMajor (finFunctionFinEquiv.symm ⟨j,hj⟩)+1 := by
    simp [map,selectorTensorOperandSource,hj]
  have hBound (j : ℕ) (hj : j < (a*b)^n) : map j ≤ lim.space := by
    rw [hMapAt j hj]
    have ht := selectorTensorRowMajor_lt (finFunctionFinEquiv.symm ⟨j,hj⟩ :
      Fin n → Fin (a*b))
    omega
  have hRead (j : ℕ) (hj : j < (a*b)^n) : |μ (map j-1)| ≤ lim.word := by
    rw [hMapAt j hj,Nat.add_sub_cancel]
    exact hWord _ (selectorTensorRowMajor_lt _)
  have hSep (j : ℕ) (hj : j < (a*b)^n) : map j-1 < dst ∨ dst+(a*b)^n ≤ map j-1 := by
    rw [hMapAt j hj,Nat.add_sub_cancel]
    have ht := selectorTensorRowMajor_lt (finFunctionFinEquiv.symm ⟨j,hj⟩ :
      Fin n → Fin (a*b))
    unfold Apart at hApartSrc
    omega
  exact (selectorPackTileOperand_meets map hentry hMap hBound (fun j hj _ => hRead j hj)
    hTable hDst hApartMap (fun j hj _ => hSep j hj) hw hone).mono le_rfl (by
      rintro _ out ⟨hValues,hFrame⟩
      refine ⟨?_,hFrame⟩
      intro word
      have hv := hValues (finFunctionFinEquiv word).val (finFunctionFinEquiv word).isLt
      change out (dst+(finFunctionFinEquiv word).val) =
        (if selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val = 0 then 0
          else μ (selectorTensorOperandSource a b n src (finFunctionFinEquiv word).val-1)) at hv
      rw [selectorTensorOperandSource_at] at hv
      simpa only [Nat.succ_ne_zero,Nat.add_sub_cancel,ite_false] using hv)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The scan starts at the least nonnegative solution and advances by the
modulus. Its length can be computed without inspecting candidate digits. -/
def oracleSparseDigitCount (side p seed : ℕ) : ℕ :=
  if seed < side then (side-1-seed)/p+1 else 0

def oracleSparseDigit (p seed j : ℕ) : ℕ := seed+p*j






/-- Generate the first BC support digit directly from a physical cached
residue. Both inputs are reduced, so one conditional addition suffices. -/
def oracleSparseLeftSeedBody : Stmt :=
  .set 3 (v 1 -' M (v 0)) ;;
  .ite (v 3 <' k 0) (.set 0 (v 3 +' v 2)) (.set 0 (v 3))


/-- Emit only actual support positions, in increasing order. The loop needs
neither a precomputed length nor a table indexed by rejected digits. -/
def oracleSparseDigitEmitStep : Stmt :=
  .store (v 0 +' v 6) (v 1 +' v 5) ;;
  .set 5 (v 5 +' v 3) ;;
  .set 6 (v 6 +' k 1)

def oracleSparseDigitEmitBody : Stmt :=
  .set 5 (v 2) ;;
  .set 6 (k 0) ;;
  .while (v 5 <' v 4) oracleSparseDigitEmitStep ;;
  .set 0 (v 6)

def oracleSparseDigitEmitTime (side p seed : ℕ) : ℕ :=
  40*oracleSparseDigitCount side p seed+30


/-- Materialize one BC row support directly from the cached matrix cell.
The output consists of the packed outer ranks of its nonzero entries. -/
def oracleSparseLeftSupportBody (pSeed pEmit : ℕ) : Stmt :=
  .call pSeed [v 0,v 1,v 2] 6 ;;
  .call pEmit [v 3,v 4,v 6,v 2,v 5] 0


end APSPResearch

end
