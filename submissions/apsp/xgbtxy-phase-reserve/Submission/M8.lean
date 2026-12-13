import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.PiLex
import Mathlib.Tactic
import Submission.M32
import Submission.M35
import Submission.M4
import Submission.M5
import Submission.M7

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The least positive block size whose denominator power reaches the
numerator power. The subtraction implements ceiling using a floor root. -/
def rationalPowerBlockSize (n numerator denominator : ℕ) : ℕ :=
  Nat.nthRoot denominator (n^numerator - 1) + 1

theorem rationalPowerBlockSize_rounding (n numerator denominator : ℕ)
    (hn : 0 < n) (hd : 0 < denominator) :
    let s := rationalPowerBlockSize n numerator denominator
    (n : ℝ)^((numerator : ℝ)/denominator) ≤ s ∧
      (s : ℝ) < (n : ℝ)^((numerator : ℝ)/denominator) + 1 := by
  dsimp only
  let r := Nat.nthRoot denominator (n^numerator - 1)
  have hp : 0 < n^numerator := Nat.pow_pos hn
  have h₁ : n^numerator ≤ (r+1)^denominator := by
    have hh := Nat.lt_pow_nthRoot_add_one hd.ne' (n^numerator - 1)
    change n^numerator - 1 < (r+1)^denominator at hh
    omega
  have h₂ : r^denominator < n^numerator := by
    have hh := Nat.pow_nthRoot_le (n := denominator) (a := n^numerator - 1) (.inl hd.ne')
    change r^denominator ≤ n^numerator - 1 at hh
    omega
  let x := (n : ℝ)^((numerator : ℝ)/denominator)
  have hpow : x^denominator = (n : ℝ)^numerator := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
    exact Real.rpow_natCast _ _
  have hd' : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hx : 0 ≤ x := by positivity
  have up : x ≤ ((r+1 : ℕ) : ℝ) := by
    apply (Real.rpow_le_rpow_iff hx (by positivity) hd').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    exact_mod_cast h₁
  have low : (r : ℝ) < x := by
    apply (Real.rpow_lt_rpow_iff (by positivity) hx hd').mp
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow]
    exact_mod_cast h₂
  exact ⟨up, by simpa [rationalPowerBlockSize, r] using add_lt_add_right low 1⟩

theorem rationalPowerBlockSize_bounds (n numerator denominator : ℕ)
    (hn : 0 < n) (hd : 0 < denominator) (hnd : numerator ≤ denominator) :
    1 ≤ rationalPowerBlockSize n numerator denominator ∧
      rationalPowerBlockSize n numerator denominator ≤ n := by
  constructor
  · exact Nat.succ_pos _
  · apply Nat.le_of_lt_succ
    have hquot : (numerator : ℝ)/denominator ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast hd)).2
      simpa using (show (numerator : ℝ) ≤ denominator by exact_mod_cast hnd)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ)^((numerator : ℝ)/denominator) ≤ n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hquot
    exact_mod_cast (rationalPowerBlockSize_rounding n numerator denominator hn hd).2.trans_le
      (add_le_add_left hp 1)

/-- The dyadic interval starts at the first power of two meeting the
fixed cutoff, the gap bit-length guard, and the contraction scale. -/
def foldedPrimePoolStart (cutoff gapBits blockSize rounds : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (max cutoff (max (8*gapBits)
    (4*gapBits*rationalPowerBlockSize (4*blockSize) 1 rounds)))

theorem foldedPrimePoolStart_bounds (cutoff gapBits blockSize rounds : ℕ)
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds) :
    let root := rationalPowerBlockSize (4*blockSize) 1 rounds
    let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
    let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
    4*blockSize ≤ root^rounds ∧ guard ≤ P ∧ P < 2*guard := by
  dsimp only
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hguard : 1 < guard := lt_of_lt_of_le (by omega : 1 < cutoff) (le_max_left _ _)
  refine ⟨?_, Nat.le_pow_clog (by decide) guard, ?_⟩
  · change 4*blockSize ≤ root^rounds
    have h : 4*blockSize - 1 < root^rounds := by
      simpa [root, rationalPowerBlockSize] using
        Nat.lt_pow_nthRoot_add_one hrounds.ne' (4*blockSize-1)
    omega
  · change 2 ^ Nat.clog 2 guard < 2*guard
    have hpos : 0 < Nat.clog 2 guard := by
      exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using hguard)
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hguard
    have hs : Nat.clog 2 guard = Nat.clog 2 guard - 1 + 1 := by omega
    calc
      2 ^ Nat.clog 2 guard = 2 ^ (Nat.clog 2 guard - 1) * 2 :=
        (congrArg (fun j : ℕ => 2^j) hs).trans (pow_succ 2 _)
      _ < 2*guard := by
        rw [Nat.mul_comm 2 guard]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [Nat.pred_eq_sub_one] using hlt) (by decide)

/-- The pool interval length contributes only the exponent `b / rounds`
apart from the fixed cutoff and the gap bit length. -/
theorem foldedPrimePoolStart_le_scale (cutoff gapBits blockSize rounds n : ℕ) (b : ℝ)
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds)
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hsize : (blockSize : ℝ) ≤ 2 * (n : ℝ)^b) :
    (foldedPrimePoolStart cutoff gapBits blockSize rounds : ℝ) ≤
      2 * cutoff + 72 * gapBits * (n : ℝ)^(b/rounds) := by
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let scale := (n : ℝ)^(b/rounds)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0 : ℝ) < rounds := by exact_mod_cast hrounds
  have hr1 : (1 : ℝ) ≤ rounds := by exact_mod_cast hrounds
  have hη : 0 ≤ (1 : ℝ)/rounds := by positivity
  have hη1 : (1 : ℝ)/rounds ≤ 1 := (div_le_one hr).2 hr1
  have hscale : 1 ≤ scale := Real.one_le_rpow hn' (div_nonneg hb hr.le)
  have hroot := (rationalPowerBlockSize_rounding (4*blockSize) 1 rounds
    (by omega) hrounds).2
  simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hroot
  change (root : ℝ) < (4*(blockSize : ℝ))^((1 : ℝ)/rounds) + 1 at hroot
  have hbase : (4 : ℝ)*blockSize ≤ 8*(n : ℝ)^b := by linarith
  have hp := Real.rpow_le_rpow (by positivity) hbase hη
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), mul_one_div] at hp
  have h8 : (8 : ℝ)^((1 : ℝ)/rounds) ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hη1
  have hroot' : (root : ℝ) ≤ 9*scale := by
    have h := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ scale)
    change _ ≤ _ * scale at hp
    linarith only [hroot, hp, h, hscale]
  have hrounded := (foldedPrimePoolStart_bounds cutoff gapBits blockSize rounds
    hcutoff hblock hrounds).2.2.le
  change foldedPrimePoolStart cutoff gapBits blockSize rounds ≤
    2 * max cutoff (max (8*gapBits) (4*gapBits*root)) at hrounded
  have hg : (0 : ℝ) ≤ gapBits := by positivity
  have hmax : (max cutoff (max (8*gapBits) (4*gapBits*root)) : ℝ) ≤
      cutoff + 36*gapBits*scale := by
    refine max_le (le_add_of_nonneg_right (by positivity)) (max_le ?_ ?_)
    · have h := mul_le_mul_of_nonneg_left hscale hg
      linarith only [h, hg, Nat.cast_nonneg (α := ℝ) cutoff]
    · have h := mul_le_mul_of_nonneg_left hroot' hg
      nlinarith only [h, Nat.cast_nonneg (α := ℝ) cutoff]
  have hc : (foldedPrimePoolStart cutoff gapBits blockSize rounds : ℝ) ≤
      2 * (max cutoff (max (8*gapBits) (4*gapBits*root)) : ℝ) := by exact_mod_cast hrounded
  change _ ≤ 2 * cutoff + 72 * gapBits * scale
  linarith only [hc, hmax]

/-- The list produced by upstream `sieve_meets` at `2P-1` followed by
`poolFilter_meets` at threshold `P`, in the host's deterministic order. -/
def foldedPrimePoolList (P : ℕ) : List ℕ :=
  ((Nat.primesLE (2*P-1)).sort (· ≤ ·)).filter fun q => decide (P ≤ q)

theorem mem_foldedPrimePoolList {P p : ℕ} (hP : 0 < P) :
    p ∈ foldedPrimePoolList P ↔ p.Prime ∧ P ≤ p ∧ p < 2*P := by
  simp only [foldedPrimePoolList, List.mem_filter, Finset.mem_sort, Nat.mem_primesLE,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨hu, hp⟩, hl⟩ => ⟨hp, hl, by omega⟩,
    fun ⟨hp, hl, hu⟩ => ⟨⟨by omega, hp⟩, hl⟩⟩


/-- The imported dyadic density bound gives a fixed constant for the remaining
pool, provided the fixed number of used primes fits in half the original pool. -/
theorem remainingDyadicDensity :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : ℕ), 2 ≤ P → ∀ (pool used : Finset ℕ),
      (∀ p, Nat.Prime p → P ≤ p → p < 2*P → p ∈ pool) →
      2*used.card ≤ pool.card →
      c * ((P : ℝ) / Real.log P) ≤ ((pool \ used).card : ℝ) := by
  obtain ⟨c, hc, density⟩ := Nat.exists_forall_mul_div_log_le_card_primes
  refine ⟨c/2, by positivity, ?_⟩
  intro P hP pool used contains hsize
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlog₂ : Real.log (2*(P : ℝ)) ≤ 2*Real.log P := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp]
  have full := density (2*(P : ℝ)) (by linarith) pool (by
    intro p hprime hlo hhi
    apply contains p hprime
    · exact_mod_cast (show (P : ℝ) ≤ p by linarith)
    · exact_mod_cast hhi)
  have hratio : (P : ℝ)/Real.log P ≤ (2*(P : ℝ))/Real.log (2*(P : ℝ)) := by
    apply (div_le_div_iff₀ hlog (Real.log_pos (by linarith))).2
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ (show (0 : ℝ) ≤ P by positivity)]
  have rest : (pool.card : ℝ) ≤ 2*((pool \ used).card : ℝ) := by
    exact_mod_cast remainingPrimePool_half pool used used.card le_rfl hsize
  have main := (mul_le_mul_of_nonneg_left hratio hc.le).trans (full.trans rest)
  linarith

/-- A fixed cutoff makes the actual sieve pool large enough to remove
one prime per round while retaining at least half the pool. -/
theorem foldedPrimePool_cutoff (rounds : ℕ) :
    ∃ cutoff : ℕ, 2 ≤ cutoff ∧ ∀ P : ℕ, cutoff ≤ P →
      2*rounds+1 ≤ (foldedPrimePoolList P).toFinset.card := by
  obtain ⟨c, hc, density⟩ := remainingDyadicDensity
  let k : ℝ := (2*rounds+1 : ℕ)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (div_pos hc hk))
  refine ⟨max 2 ⌈T⌉₊, le_max_left _ _, ?_⟩
  intro P hP
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP2
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hTP : T ≤ (P : ℝ) := (Nat.le_ceil T).trans
    (by exact_mod_cast (le_max_right 2 ⌈T⌉₊).trans hP)
  have hz := hT (P : ℝ) hTP
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlog.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P)] at hz
  have hkle : k ≤ c * ((P : ℝ)/Real.log P) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog).2
    have hh := mul_le_mul_of_nonneg_left hz hk.le
    have he : k * (c/k) = c := by field_simp
    rwa [← mul_assoc, he] at hh
  have hden := density P hP2 (foldedPrimePoolList P).toFinset ∅
    (fun p prime hlo hhi => List.mem_toFinset.mpr
      ((mem_foldedPrimePoolList (P := P) (by omega)).mpr ⟨prime, hlo, hhi⟩)) (by simp)
  simp only [Finset.sdiff_empty] at hden
  have h := hkle.trans hden
  change (↑(2*rounds+1 : ℕ) : ℝ) ≤ _ at h
  exact_mod_cast h

/-- The cutoff's defining power inequality controls the survival probability
once the pool has the dyadic lower bound. -/
theorem primeSurvivalRatio (P U cutoff M : ℕ) (c : ℝ)
    (hP : 2 ≤ P) (hc : 0 < c)
    (power : P^cutoff ≤ U) (density : c * ((P : ℝ)/Real.log P) ≤ M) :
    (cutoff : ℝ)/M ≤ Real.log U/(c*P) := by
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have logpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hm : (0 : ℝ) < M := (mul_pos hc (div_pos (by positivity) logpos)).trans_le density
  have powerR : (P : ℝ)^cutoff ≤ (U : ℝ) := by exact_mod_cast power
  have cutoffLog := Real.log_le_log (by positivity : 0 < (P : ℝ)^cutoff) powerR
  rw [Real.log_pow] at cutoffLog
  have density' : c*P ≤ (M : ℝ)*Real.log P := by
    apply (div_le_iff₀ logpos).1
    simpa [mul_div_assoc] using density
  apply (div_le_div_iff₀ hm (mul_pos hc (by positivity))).2
  calc
    _ ≤ (cutoff : ℝ)*((M : ℝ)*Real.log P) :=
      mul_le_mul_of_nonneg_left density' (by positivity)
    _ = (M : ℝ)*((cutoff : ℝ)*Real.log P) := by ring
    _ ≤ (M : ℝ)*Real.log U := mul_le_mul_of_nonneg_left cutoffLog hm.le
    _ = _ := mul_comm _ _

/-- A dyadic pool with enough unused primes supplies both the per-gap trial
cutoff and its ratio bound with the computable cutoff `Nat.log P U`. -/
theorem dyadicTrialBounds :
    ∃ c : ℝ, 0 < c ∧ ∀ (P U : ℕ), 2 ≤ P → 0 < U →
      ∀ (pool used : Finset ℕ),
      (∀ p, Nat.Prime p → P ≤ p → p < 2*P → p ∈ pool) →
      (∀ p ∈ pool, p.Prime ∧ P ≤ p) →
      2*used.card ≤ pool.card →
      let remaining := pool \ used
      ((Nat.log P U : ℕ) : ℝ)/remaining.card ≤ Real.log U/(c*P) ∧
      ∀ (gap : ℤ) (m : ℕ), gap ≠ 0 → gap.natAbs ≤ U →
        (remaining.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ Nat.log P U := by
  obtain ⟨c, hc, density⟩ := remainingDyadicDensity
  refine ⟨c, hc, ?_⟩
  intro P U hP hU pool used contains hpool hsize
  constructor
  · exact primeSurvivalRatio P U _ _ c hP hc (Nat.pow_log_le_self P hU.ne')
      (density P hP pool used contains hsize)
  · intro gap m hg hb
    exact trialPrimeCard_le gap hg _ m P U _ (by omega) hb
      (Nat.lt_pow_succ_log_self (by omega) U)
      (fun p hp => (hpool p (Finset.mem_sdiff.mp hp).1).1)
      (fun p hp => (hpool p (Finset.mem_sdiff.mp hp).1).2)

/-- Supply the concrete remaining sieve pool to the trial classifier. A
fixed inflation of the gap bit length can absorb the density constant. -/
theorem foldedPrimePool_trialBounds (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, 2 ≤ cutoff ∧
      ∀ (U gapBits blockSize : ℕ), 0 < U →
        Real.log U ≤ 4*c*gapBits →
        ∀ used : Finset ℕ, used.card ≤ rounds →
        let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
        let root := rationalPowerBlockSize (4*blockSize) 1 rounds
        let remaining := (foldedPrimePoolList P).toFinset \ used
        remaining.Nonempty ∧
          ((Nat.log P U : ℕ) : ℝ)/remaining.card ≤ 1/(root : ℝ) ∧
          ∀ (gap : ℤ) (m : ℕ), gap ≠ 0 → gap.natAbs ≤ U →
            (remaining.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ Nat.log P U := by
  obtain ⟨c, hc, trial⟩ := dyadicTrialBounds
  obtain ⟨cutoff, hcutoff, cardLower⟩ := foldedPrimePool_cutoff rounds
  refine ⟨c, hc, cutoff, hcutoff, ?_⟩
  intro U gapBits blockSize hU hbits used hused
  dsimp only
  let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let pool := (foldedPrimePoolList P).toFinset
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hguard : guard ≤ P := Nat.le_pow_clog (by decide) guard
  have hCP := (le_max_left cutoff (max (8*gapBits) (4*gapBits*root))).trans hguard
  have hP : 2 ≤ P := hcutoff.trans hCP
  have hrootP : 4*gapBits*root ≤ P :=
    (le_max_right (8*gapBits) _).trans ((le_max_right cutoff _).trans hguard)
  have hcard : 2*rounds+1 ≤ pool.card := cardLower P hCP
  have hhalf : 2*used.card ≤ pool.card := by omega
  have hremain := remainingPrimePool_half pool used rounds hused (by omega)
  have hne : (pool \ used).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have mem (p : ℕ) : p ∈ pool ↔ p.Prime ∧ P ≤ p ∧ p < 2*P := by
    exact List.mem_toFinset.trans (mem_foldedPrimePoolList (by omega : 0 < P))
  obtain ⟨hprob, htrial⟩ := trial P U hP hU pool used
    (fun p hp hlo hhi => (mem p).2 ⟨hp,hlo,hhi⟩)
    (fun p hp => ⟨((mem p).1 hp).1, ((mem p).1 hp).2.1⟩) hhalf
  refine ⟨hne, hprob.trans ?_, htrial⟩
  have hr : (0 : ℝ) < root := by
    exact_mod_cast (Nat.succ_pos (Nat.nthRoot rounds ((4*blockSize)^1-1)))
  have hpr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  apply (div_le_div_iff₀ (mul_pos hc hpr) hr).2
  have hs : (4 : ℝ)*gapBits*root ≤ P := by exact_mod_cast hrootP
  calc
    _ ≤ (4*c*gapBits)*(root : ℝ) := mul_le_mul_of_nonneg_right hbits hr.le
    _ = c*(4*gapBits*root) := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hs hc.le



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Phase bounds for prime products used by the full-fold host. Each selected
prime is drawn from a single dyadic pool. The number of selected factors,
including a trial certification factor, determines the affine phase rate.
-/

namespace APSPResearch

/-- A selected list, or its extension by the trial prime, has the same
two-sided modulus bound. Repeated factors do not affect this bound. -/
theorem foldedPoolProduct_bounds {P : ℕ} (hP : 0 < P) (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList P) :
    P^factors.length ≤ factors.prod ∧ factors.prod ≤ (2*P)^factors.length := by
  induction factors with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨_,hp,hu⟩ := (mem_foldedPrimePoolList hP).mp (hpool p List.mem_cons_self)
    obtain ⟨hl,hr⟩ := ih (fun q hq => hpool q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    exact ⟨by simpa only [mul_comm] using Nat.mul_le_mul hp hl,
      by simpa only [mul_comm] using Nat.mul_le_mul hu.le hr⟩

/-- There are at most P candidates in [P, 2P), before the host deletes
any selected primes. -/
theorem foldedPrimePoolList_length_le {P : ℕ} (hP : 0 < P) :
    (foldedPrimePoolList P).length ≤ P := by
  have hnd : (foldedPrimePoolList P).Nodup := (Finset.sort_nodup _ _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc
    _ ≤ (Finset.Ico P (2*P)).card := Finset.card_le_card fun p hp => by
      obtain ⟨_,hl,hu⟩ := (mem_foldedPrimePoolList hP).mp (List.mem_toFinset.mp hp)
      exact Finset.mem_Ico.mpr ⟨hl,hu⟩
    _ = P := by simp; omega

theorem foldedPrimePoolStart_scale_lower {cutoff gapBits blockSize rounds n : ℕ} {b : ℝ}
    (hblock : 0 < blockSize) (hrounds : 0 < rounds) (hgap : 1 ≤ gapBits)
    (hn : 0 < n) (hsize : (n : ℝ)^b ≤ blockSize) :
    (n : ℝ)^(b / rounds) ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds := by
  let root := rationalPowerBlockSize (4*blockSize) 1 rounds
  let guard := max cutoff (max (8*gapBits) (4*gapBits*root))
  have hP : guard ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds :=
    Nat.le_pow_clog (by decide) guard
  have hbase : (n : ℝ)^b ≤ (4*blockSize : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) blockSize]
  have h1 : (0 : ℝ) ≤ 1/rounds := by positivity
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ)^b) hbase h1
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), mul_one_div] at hp
  have hroot := (rationalPowerBlockSize_rounding (4*blockSize) 1 rounds (by omega) hrounds).1
  have hr : root ≤ 4*gapBits*root := by
    calc
      root = 1*root := (one_mul _).symm
      _ ≤ 4*gapBits*root := Nat.mul_le_mul_right root (by omega)
  have hlast : root ≤ foldedPrimePoolStart cutoff gapBits blockSize rounds :=
    ((hr.trans (le_max_right (8*gapBits) _)).trans (le_max_right cutoff _)).trans hP
  have hrootCast : (((4*blockSize : ℕ) : ℝ)^((1 : ℝ)/rounds)) ≤ (root : ℝ) := by simpa [root] using hroot
  exact hp.trans (hrootCast.trans (by exact_mod_cast hlast))

/-- Explicit affine phase bound for the actual prime product. Its polynomial
rate is b times the fraction of rounds so far. The upper prefactor isolates
the fixed cutoff and increasing gap bit length for the overhead ledger. -/
theorem foldedScheduledModulus_rate
    {cutoff gapBits blockSize rounds n : ℕ} {b : ℝ}
    (hcutoff : 2 ≤ cutoff) (hblock : 0 < blockSize) (hrounds : 0 < rounds)
    (hgap : 1 ≤ gapBits) (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hlower : (n : ℝ)^b ≤ blockSize) (hupper : (blockSize : ℝ) ≤ 2*(n : ℝ)^b)
    (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits blockSize rounds)) :
    let phase := b * factors.length / rounds
    (n : ℝ)^phase ≤ factors.prod ∧
      (factors.prod : ℝ) ≤ (4*cutoff + 144*gapBits)^factors.length * (n : ℝ)^phase := by
  dsimp only
  let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
  let scale := (n : ℝ)^(b/rounds)
  have hP : 0 < P := by dsimp [P, foldedPrimePoolStart]; positivity
  have hscale : 1 ≤ scale :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hl := foldedPrimePoolStart_scale_lower hblock hrounds hgap (by omega : 0 < n) hlower
    (cutoff := cutoff)
  have hu := foldedPrimePoolStart_le_scale cutoff gapBits blockSize rounds n b
    hcutoff hblock hrounds hn hb hupper
  have hupper' : (2*P : ℕ) ≤ (4*cutoff + 144*gapBits : ℝ)*scale := by
    have hcs := mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 4*cutoff by positivity)
    push_cast
    change (P : ℝ) ≤ 2*cutoff + 72*gapBits*scale at hu
    nlinarith only [hu, hcs]
  have hp := foldedPoolProduct_bounds hP factors hpool
  have hphase : scale^factors.length = (n : ℝ)^(b * factors.length / rounds) := by
    dsimp [scale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1
    ring
  constructor
  · rw [← hphase]
    exact (pow_le_pow_left₀ (by positivity) hl _).trans (by exact_mod_cast hp.1)
  · rw [← hphase, ← mul_pow]
    exact (by exact_mod_cast hp.2 :
      (factors.prod : ℝ) ≤ ((2*P : ℕ) : ℝ)^factors.length).trans
      (pow_le_pow_left₀ (by positivity) hupper' _)



/-- Exact constants from the 24-prefix full-fold witness. -/
def fullFoldWitnessBlock (n : ℕ) : ℕ :=
  rationalPowerBlockSize n 4460277595135337 100000000000000000

noncomputable def fullFoldWitnessBlockExponent : ℝ := (4460277595135337 : ℝ)/100000000000000000

def fullFoldWitnessPrimeRounds : ℕ := 1000000000000

/-- The final prime factor is reserved for certification. -/
def fullFoldWitnessGreedyRounds : ℕ := fullFoldWitnessPrimeRounds-1

theorem fullFoldWitnessBlock_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^fullFoldWitnessBlockExponent ≤ fullFoldWitnessBlock n ∧
      (fullFoldWitnessBlock n : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent ∧
      1 ≤ fullFoldWitnessBlock n ∧ fullFoldWitnessBlock n ≤ n := by
  have h := rationalPowerBlockSize_rounding n 4460277595135337 100000000000000000
    (by omega) (by decide)
  have hsize := rationalPowerBlockSize_bounds n 4460277595135337 100000000000000000
    (by omega) (by decide) (by decide)
  have hp : 1 ≤ (n : ℝ)^fullFoldWitnessBlockExponent :=
    Real.one_le_rpow (by exact_mod_cast hn) (by unfold fullFoldWitnessBlockExponent; positivity)
  unfold fullFoldWitnessBlock fullFoldWitnessBlockExponent at hp ⊢
  exact ⟨h.1, by linarith only [h.2, hp], hsize.1, hsize.2⟩

/-- The trial modulus and pool multiplicity at the exact certified block
exponent and prime-round count. The phase input includes the appended trial
factor, up to and including the final certification round. -/
theorem fullFoldWitnessSchedule_rate {n cutoff gapBits : ℕ}
    (hn : 1 ≤ n) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) :
    let P := foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
    let phase := fullFoldWitnessBlockExponent * factors.length / fullFoldWitnessPrimeRounds
    (n : ℝ)^phase ≤ factors.prod ∧
      (factors.prod : ℝ) ≤ (4*cutoff+144*gapBits)^factors.length * (n : ℝ)^phase ∧
      ((foldedPrimePoolList P).length : ℝ) ≤
        2*cutoff+72*gapBits * (n : ℝ)^(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  dsimp only
  obtain ⟨hl,hu,hpos,_⟩ := fullFoldWitnessBlock_bounds hn
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hr : 0 < fullFoldWitnessPrimeRounds := by decide
  obtain ⟨hp,hq⟩ := foldedScheduledModulus_rate hcutoff hpos hr hgap hn hb hl hu factors hpool
  refine ⟨hp,hq, ?_⟩
  let P := foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
  have hp0 : 0 < P := by
    unfold P foldedPrimePoolStart
    positivity
  have hcnt : ((foldedPrimePoolList P).length : ℝ) ≤ P := by
    exact_mod_cast foldedPrimePoolList_length_le hp0
  refine hcnt.trans ?_
  exact foldedPrimePoolStart_le_scale cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds
    n fullFoldWitnessBlockExponent hcutoff hpos hr hn hb hu

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators List

/-- Choose the least candidate among those attaining the minimum total count. -/
def choosePrime (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) : ℕ :=
  let best := (pool.image score).min' (h.image score)
  let tied := pool.filter fun p => score p = best
  tied.min' (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩)

theorem choosePrime_spec (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) :
    choosePrime pool score h ∈ pool ∧
    ∀ p ∈ pool, score (choosePrime pool score h) ≤ score p := by
  have chosen := Finset.min'_mem _ (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩ :
    (pool.filter fun p => score p = (pool.image score).min' (h.image score)).Nonempty)
  have parsed := Finset.mem_filter.mp chosen
  refine ⟨parsed.1, ?_⟩
  intro p hp
  have eq : score (choosePrime pool score h) = _ := parsed.2
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem score hp)


/-- Each trial produces its payload and score together. Keep the payload
of the first minimum, so the modulus update can reuse the winning counts. -/
def bestPrimeTrial {A : Type*} (trial : ℕ → A × ℕ) :
    List ℕ → Option (ℕ × (A × ℕ))
  | [] => none
  | p :: rest =>
    let previous := bestPrimeTrial trial rest
    let current := trial p
    match previous with
    | none => some (p, current)
    | some best => if current.2 ≤ best.2.2 then some (p, current) else some best


/-- Score a stored modular-count payload on the active block-major cells. -/
def scoreTrialPayload (active : List ℕ) (payload : Array ℕ) : ℕ :=
  active.foldl (fun total index => total + payload[index]?.getD 0) 0


/-- Every trial surviving a new modulus already survived the old modulus. -/
theorem trial_dvd_old {m p : ℕ} {gap : ℤ} (h : ((m*p : ℕ) : ℤ) ∣ gap) :
    (m : ℤ) ∣ gap := by
  rw [Nat.cast_mul] at h
  exact dvd_trans (dvd_mul_right (m : ℤ) (p : ℤ)) h

def falseWitnesses {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  witnesses.filter fun w => gap w ≠ 0 ∧ (m : ℤ) ∣ gap w

def totalWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  ∑ w ∈ witnesses, if (m : ℤ) ∣ gap w then (1 : ℕ) else 0

def exactWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) :=
  (witnesses.filter fun w => gap w = 0).card



theorem totalWitnessCount_split {W : Type*} (witnesses : Finset W)
    (gap : W → ℤ) (m : ℕ) :
    totalWitnessCount witnesses gap m =
      exactWitnessCount witnesses gap + (falseWitnesses witnesses gap m).card := by
  simp only [totalWitnessCount, exactWitnessCount, falseWitnesses,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : gap w = 0 <;> simp [h]

/-- At a trial product, the false count can be restricted to the old
nonzero survivors. -/
theorem trial_false_count {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m p : ℕ) :
    (falseWitnesses witnesses gap (m*p)).card =
      totalWitnessCount (falseWitnesses witnesses gap m) gap (m*p) := by
  let old := falseWitnesses witnesses gap m
  have eq : falseWitnesses witnesses gap (m*p) =
      old.filter (fun w => ((m*p : ℕ) : ℤ) ∣ gap w) := by
    ext w
    simp only [falseWitnesses, old, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hn, hd⟩
      exact ⟨⟨hw, hn, trial_dvd_old hd⟩, hd⟩
    · rintro ⟨⟨hw, hn, _⟩, hd⟩
      exact ⟨hw, hn, hd⟩
  simp only [eq, totalWitnessCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- A globally minimizing trial contracts the actual nonzero-gap mass.
The score uses total counts and can be evaluated without knowing the exact witnesses. -/
theorem minimizingPrime_contract {W : Type*} (pool : Finset ℕ)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (chosen : ℕ)
    (minimum : ∀ p ∈ pool,
      totalWitnessCount witnesses gap (m*chosen) ≤ totalWitnessCount witnesses gap (m*p)) :
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  let old := falseWitnesses witnesses gap m
  have sub : old ⊆ witnesses := fun _ hw => (Finset.mem_filter.mp hw).1
  have hz (w : W) (hw : w ∈ old) : gap w ≠ 0 := (Finset.mem_filter.mp hw).2.1
  have minimal (p : ℕ) (hp : p ∈ pool) :
      (falseWitnesses witnesses gap (m*chosen)).card ≤
        (falseWitnesses witnesses gap (m*p)).card := by
    have h := minimum p hp
    simp only [totalWitnessCount_split] at h
    omega
  have upper := modularTrialMass_bound pool old gap m P U cutoff hP next prime large
    (fun w hw => bound w (sub hw))
  change pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤ cutoff * old.card
  calc
    _ = ∑ _p ∈ pool, (falseWitnesses witnesses gap (m*chosen)).card := by simp
    _ ≤ ∑ p ∈ pool, (falseWitnesses witnesses gap (m*p)).card := Finset.sum_le_sum minimal
    _ = ∑ p ∈ pool, totalWitnessCount old gap (m*p) :=
      Finset.sum_congr rfl (fun p _ => trial_false_count witnesses gap m p)
    _ ≤ ∑ w ∈ old, if gap w = 0 then pool.card else cutoff := upper
    _ = ∑ _w ∈ old, cutoff := Finset.sum_congr rfl (fun w hw => by simp [hz w hw])
    _ = _ := by simp [Nat.mul_comm]

theorem greedyPrime_contract {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let chosen := choosePrime pool (fun p => totalWitnessCount witnesses gap (m*p)) hne
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  exact minimizingPrime_contract pool witnesses gap m P U cutoff hP next prime large bound _
    (choosePrime_spec pool (fun p => totalWitnessCount witnesses gap (m*p)) hne).2


/-- State shared by greedy rounds for one fixed active incidence list. -/
structure GreedyPayloadState where
  modulus : ℕ
  remaining : List ℕ
  payload : Array ℕ

/-- Advance the modulus and keep the payload from the winning trial. -/
def greedyPayloadStep (active : List ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Option (ℕ × GreedyPayloadState) :=
  (bestPrimeTrial (fun p =>
    let payload := read (state.modulus*p)
    (payload, scoreTrialPayload active payload)) state.remaining).map fun best =>
      (best.1, ⟨state.modulus*best.1, state.remaining.erase best.1, best.2.1⟩)


/-- Run the scheduled greedy selections before the final certification scan. -/
def runGreedyPayloadRounds (active : List ℕ) (read : ℕ → Array ℕ) :
    ℕ → GreedyPayloadState → Option GreedyPayloadState
  | 0, state => some state
  | rounds+1, state =>
    (greedyPayloadStep active read state).bind fun (_, next) =>
      runGreedyPayloadRounds active read rounds next




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Group requests by a dense selector key. Write request IDs first, then
use the verified stable counting sort to produce IDs and bucket starts. -/
def selectorRequestBucketsBody (pSort : ℕ) : Stmt :=
  pass 6 (v 0) (v 1) (v 6) ;;
  .call pSort [v 0,v 1,v 2,v 3,k 1,k 0,v 4,v 5] 0


/-- Rank a tuple of bounded fields without enumerating tuples. -/
def selectorKeyRank (radix digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => selectorKeyRank radix digit j * radix j + digit j

def selectorKeySpace (radix : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => selectorKeySpace radix j * radix j




/-- Read radices and bounded fields in order and return their dense key. -/
def selectorKeyRankBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 0) (.set 3 (v 3 *' M (v 1 +' v 4) +' M (v 2 +' v 4))) ;;
  .set 0 (v 3)


/-- Produce one dense key per request from a contiguous table of fields. -/
def selectorKeyTableBody (pRank : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pRank [v 1,v 3,v 2 +' v 5 *' v 1] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)


/-- Build dense keys and stably group the request IDs in one procedure. -/
def selectorGroupRequestsBody (pKeys pBuckets : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4] 9 ;;
  .call pBuckets [v 0,v 5,v 6,v 4,v 7,v 8] 0


/-- Call the tile driver on each nonempty bucket. Each call receives the
index of the bucket, the first request-ID address, and its length. -/
def selectorVisitBucketsBody (pTile : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0) (
    .ite (M (v 1 +' v 4) <' M (v 1 +' v 4 +' k 1))
      (.call pTile [v 3,v 4,v 2 +' M (v 1 +' v 4),
        M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4)] 5)
      .skip ;;
    .set 4 (v 4 +' k 1))

def selectorVisitBucketsTime (buckets : ℕ) (start work : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range buckets, ((if start i < start (i+1) then work i else 0) + 80)) + 10


/-- The stable sort assigns each request to exactly its key's bucket. -/
theorem selectorSortPos_in_bucket_iff (keyOf : ℕ → ℕ) {n i b : ℕ}
    (hi : i < n) :
    (cntLt keyOf b n ≤ sortPos keyOf n i ∧
      sortPos keyOf n i < cntLt keyOf (b+1) n) ↔ keyOf i = b := by
  constructor
  · rintro ⟨hlo,hup⟩
    have hselfLo : cntLt keyOf (keyOf i) n ≤ sortPos keyOf n i := by
      unfold sortPos
      omega
    have hselfUp := sortPos_lt_cntLt_succ (kf := keyOf) hi
    rcases lt_trichotomy (keyOf i) b with h | h | h
    · have := cntLt_mono_left (kf := keyOf) (show keyOf i+1 ≤ b by omega) n
      omega
    · exact h
    · have := cntLt_mono_left (kf := keyOf) (show b+1 ≤ keyOf i by omega) n
      omega
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, sortPos_lt_cntLt_succ (kf := keyOf) hi⟩





/-- Sort a populated key table, then dispatch its occupied buckets. -/
def selectorSortAndVisitBody (pBuckets pVisit : ℕ) : Stmt :=
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pVisit [v 4,v 5,v 2,v 6] 0


/-- Pack two selector fields directly from their separate RAM columns. -/
def selectorPairKeysBody : Stmt :=
  .for 5 (v 0) (
    .store (v 4 +' v 5) (M (v 1 +' v 5) *' v 3 +' M (v 2 +' v 5))) ;;
  .set 0 (k 0)





def selectorPairSortAndVisitBody (pKeys pDispatch : ℕ) : Stmt :=
  .call pKeys [v 0,v 7,v 8,v 9,v 3] 10 ;;
  .call pDispatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0


/-- Gather one occupied tile's source addresses in stable request order. -/
def selectorGatherTileReadsBody : Stmt :=
  .for 5 (v 0) (
    .store (v 3 +' v 5) (v 4 +' M (v 2 +' M (v 1 +' v 5)))) ;;
  .set 0 (k 0)


/-- Materialize a padded operand from a table of source addresses plus one.
Zero in the address table means the corresponding operand word is zero. -/
def selectorPackTileOperandBody : Stmt :=
  .for 3 (v 0) (
    .set 4 (M (v 1 +' v 3)) ;;
    .ite (k 0 <' v 4)
      (.store (v 2 +' v 3) (M (v 4 -' k 1)))
      (.store (v 2 +' v 3) (k 0))) ;;
  .set 0 (k 0)

theorem selectorPackTileOperand_meets {lim : Limits} {P : Program}
    {d entry count table dst : ℕ} {μ : ℕ → ℤ} (source : ℕ → ℕ)
    (hentry : P[entry]? = some selectorPackTileOperandBody)
    (hmap : ∀ j < count, μ (table+j) = (source j : ℤ))
    (hsource : ∀ j < count, source j ≤ lim.space)
    (hvalue : ∀ j < count, 0 < source j → |μ (source j-1)| ≤ lim.word)
    (ht : table+count ≤ lim.space) (hd : dst+count ≤ lim.space)
    (hdt : Apart dst count table count)
    (hdisjoint : ∀ j < count, 0 < source j →
      source j-1 < dst ∨ dst+count ≤ source j-1)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    let packed := fun j => if source j = 0 then 0 else μ (source j-1)
    Meets lim P entry d [count,table,dst] μ (45*count+20) fun _ mem =>
      (∀ j < count, mem (dst+j) = packed j) ∧ SameOutside μ mem dst count := by
  dsimp only
  apply Meets.of_body hentry
  unfold selectorPackTileOperandBody
  let f := fun j => if source j = 0 then 0 else μ (source j-1)
  refine Ends.next (45*count+10)
    (Ends.forScratch [4] (fun j mem => mem = wrote μ dst f j) count 35
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hr : wrote μ dst f j (table+j) = (source j : ℤ) :=
      (wrote_rest (by unfold Apart at hdt; omega)).trans (hmap j hj)
    have hbound := hsource j hj
    light_set (source j : ℤ) using hr
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hp
      have hpN : 0 < source j := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hp
      have hv := hvalue j hj hpN
      have ha : source j-1 < lim.space := by omega
      have hread : wrote μ dst f j (source j-1) = μ (source j-1) :=
        wrote_rest (by
          have hh := hdisjoint j hj hpN
          omega)
      have hcast : ((source j : ℤ)-1).toNat = source j-1 := by omega
      refine Ends.storeTo (dst+j) (f j) ?_ ?_ (by light_time)
      · exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
      · light_side [f, hpN.ne', hcast, hread]
    · intro hz
      have hzN : ¬ 0 < source j := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hz
      have hz' : source j = 0 := by omega
      refine Ends.storeTo (dst+j) (f j) ?_ (by light_side [f,hz']) (by light_time)
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := j)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := f) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Convert the aligned row and column fields into source addresses.
Either field being zero marks a padded operand entry. Positive fields
encode the row start and column offset, respectively, plus one. -/
def selectorTileOperandMapBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 1 +' v 4)) ;;
    .set 6 (M (v 2 +' v 4)) ;;
    .ite (v 5 =' k 0) (.store (v 3 +' v 4) (k 0))
      (.ite (v 6 =' k 0) (.store (v 3 +' v 4) (k 0))
        (.store (v 3 +' v 4) (v 5 +' (v 6 -' k 1))))) ;;
  .set 0 (k 0)


/-- Build the indexed source map and then gather the padded tile operand. -/
def selectorMaterializeTileOperandBody (pMap pPack : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3] 5 ;;
  .call pPack [v 0,v 3,v 4] 0


/-- Expand one compact row tag against the compact column-tag array. -/
def selectorExpandTileTagRowBody : Stmt :=
  pass 4 (v 0) (v 1) (v 3) ;;
  pass 4 (v 0) (v 2) (M (v 5 +' v 4)) ;;
  .set 0 (k 0)


/-- Expand both compact axes in row-major order. -/
def selectorExpandTileTagsBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pRow [v 1,v 4 +' v 6 *' v 1,v 5 +' v 6 *' v 1,M (v 2 +' v 6),k 0,v 3] 7) ;;
  .set 0 (k 0)


def selectorPackCompactTileBody (pExpand pMaterialize : ℕ) : Stmt :=
  .call pExpand [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .call pMaterialize [v 0 *' v 1,v 4,v 5,v 6,v 7] 0


/-- A nonzero result is one plus the last coordinate that can increase. -/
def selectorSubsetPivot (a : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if a i < n-k+i then i+1 else selectorSubsetPivot a n k i

theorem selectorSubsetPivot_spec (a : ℕ → ℕ) (n k : ℕ) :
    ∀ i, selectorSubsetPivot a n k i ≤ i ∧
      (∀ j < i, a j < n-k+j → j < selectorSubsetPivot a n k i) ∧
      (0 < selectorSubsetPivot a n k i →
        a (selectorSubsetPivot a n k i-1) < n-k+(selectorSubsetPivot a n k i-1)) := by
  intro i
  induction i with
  | zero => simp [selectorSubsetPivot]
  | succ i ih =>
    by_cases hi : a i < n-k+i
    · exact ⟨by simp [selectorSubsetPivot,hi],
        fun j hj _ => by simpa [selectorSubsetPivot,hi] using hj,
        fun _ => by simpa [selectorSubsetPivot,hi] using hi⟩
    · rw [selectorSubsetPivot,if_neg hi]
      refine ⟨ih.1.trans (Nat.le_succ _), ?_, ih.2.2⟩
      intro j hj hj'
      apply ih.2.1 j _ hj'
      by_contra! h
      have he : j = i := by omega
      exact hi (he ▸ hj')

/-- Scan only the coordinates of the current size-`k` subset. -/
def selectorSubsetPivotBody : Stmt :=
  .for 4 (v 0) (.ite (M (v 2 +' v 4) <' (v 1 -' v 0 +' v 4))
    (.set 3 (v 4 +' k 1)) .skip) ;;
  .set 0 (v 3)

theorem selectorSubsetPivot_meets {lim : Limits} {P : Program}
    {d entry k n ptr : ℕ} {μ : ℕ → ℤ} (a : ℕ → ℕ)
    (hentry : P[entry]? = some selectorSubsetPivotBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [k,n,ptr] μ (40*k+20) fun ret mem =>
      ret = (selectorSubsetPivot a n k k : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorSubsetPivotBody
  let state := fun j pivot => State.mk (frame [k,n,ptr,pivot,j]) μ
  refine Ends.next (40*k+10)
    (Ends.for (fun j σ => σ = state j (selectorSubsetPivot a n k j)) k 30
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [k,n,ptr]) 4 0, μ⟩ : State) = state 0 0
    congr 1
    funext x
    have hfr := frame_append_zeros [↑k,↑n,↑ptr] 2
    rw [Function.update_apply]
    by_cases hx : x = 4
    · subst x
      rfl
    · simpa [state,hx] using congrFun hfr.symm x
  · rintro j σ hj _ rfl
    have hval := ha j hj
    have haf := haFit j hj
    have hfit := (selectorSubsetPivot_spec a n k j).1
    refine Ends.iteLast ?_ ?_ (by light_side [state,hval]) (by light_time)
    · intro htest
      have ht : a j < n-k+j := by
        simp [state,Cond.Holds,Expr.val,hval,frame] at htest
        omega
      refine Ends.setTo ((j+1 : ℕ) : ℤ) ?_ (by light_side) (by light_time)
      simp [state,setLocal,update_frame_setLocal,selectorSubsetPivot,ht]
    · intro htest
      have ht : ¬ a j < n-k+j := by
        simp [state,Cond.Holds,Expr.val,hval,frame] at htest
        omega
      refine Ends.skip ?_
      simp [state,setLocal,update_frame_setLocal,selectorSubsetPivot,ht]
  · rintro σ _ rfl
    exact Ends.setTo (selectorSubsetPivot a n k k : ℤ) ⟨by simp [setLocal],rfl⟩
      (by have h := (selectorSubsetPivot_spec a n k k).1; light_side) (by light_time)
  · rintro j σ hj _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Reset a subset suffix to consecutive coordinates beginning at the
incremented pivot. -/
def selectorSubsetSuffixBody : Stmt :=
  pass 3 (v 0) (v 1) (v 2 +' v 3) ;;
  .set 0 (k 1)

theorem selectorSubsetSuffix_meets {lim : Limits} {P : Program}
    {d entry len ptr first : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorSubsetSuffixBody)
    (hp : ptr+len ≤ lim.space) (hfit : (first+len : ℕ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [len,ptr,first] μ (16*len+15) fun ret mem =>
      ret = 1 ∧ (∀ j < len, mem (ptr+j) = ((first+j : ℕ) : ℤ)) ∧
      SameOutside μ mem ptr len := by
  apply Meets.of_body hentry
  unfold selectorSubsetSuffixBody
  let f : ℕ → ℤ := fun j => ((first+j : ℕ) : ℤ)
  refine Ends.next (15*len+6)
    (Ends.pass (c := 3) (x := 0) (y := 1) (n := len) (dst := ptr) (e := v 2 +' v 3)
      f ?_ ?_ hw hp rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    light_side [f]
  · refine Ends.setVal 1 ⟨rfl,?_ ,?_⟩ (by light_side) (by light_time)
    · exact fun j hj => wrote_done (μ := μ) (dst := ptr) (f := f) hj
    · exact sameOutside_wrote (μ := μ) (dst := ptr) (f := f) (j := len) le_rfl

/-- Advance the subset in place, returning zero exactly at the last subset. -/
def selectorSubsetStepBody (pPivot pSuffix : ℕ) : Stmt :=
  .call pPivot [v 0,v 1,v 2] 3 ;;
  .ite (k 0 <' v 3)
    (.call pSuffix [v 0 -' v 3 +' k 1,v 2 +' (v 3 -' k 1),
      M (v 2 +' (v 3 -' k 1)) +' k 1] 0)
    (.set 0 (k 0))

theorem selectorSubsetStep_meets {lim : Limits} {P : Program}
    {d entry pPivot pSuffix k n ptr : ℕ} {μ : ℕ → ℤ} (a : ℕ → ℕ)
    (hentry : P[entry]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ))
    (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [k,n,ptr] μ (60*k+95) fun ret mem =>
      let p := selectorSubsetPivot a n k k
      if p = 0 then ret = 0 ∧ mem = μ else
        ret = 1 ∧
        (∀ j < k, mem (ptr+j) = ((if j < p-1 then a j else a (p-1)+1+(j-(p-1)) : ℕ) : ℤ)) ∧
        SameOutside μ mem ptr k := by
  apply Meets.of_body hentry
  unfold selectorSubsetStepBody
  refine Ends.callToThen (selectorSubsetPivot_meets a hPivot ha haFit hk hp hn hw hone)
    ?_ ?_ hdepth ?_
  · rintro _ _ ⟨rfl,rfl⟩
    let p := selectorSubsetPivot a n k k
    have hspec := selectorSubsetPivot_spec a n k k
    have hpk : p ≤ k := hspec.1
    refine Ends.iteLast ?_ ?_ (by light_side [p]) (by light_time)
    · intro hh
      have hpos : 0 < p := by simpa [p,Cond.Holds,Expr.val,frame,setLocal] using hh
      have hle : a (p-1) < n-k+(p-1) := hspec.2.2 hpos
      have hj : p-1 < k := by omega
      have ha₁ := ha (p-1) hj
      have hfit : ((a (p-1)+1+(k-(p-1)) : ℕ) : ℤ) ≤ lim.word := by omega
      have hcast : ((p : ℤ)-1).toNat = p-1 := by omega
      have haddr : ((ptr : ℤ)+((p : ℤ)-1)).toNat = ptr+(p-1) := by omega
      refine Ends.callTo (selectorSubsetSuffix_meets (len := k-(p-1)) (ptr := ptr+(p-1))
        (first := a (p-1)+1) hSuffix (by omega) hfit hw hone) ?_ ?_ hdepth ?_
      · rintro ret mem ⟨rfl,hvals,hkeep⟩
        change if p = 0 then _ else _
        rw [if_neg hpos.ne']
        dsimp only
        refine ⟨rfl,?_,?_⟩
        · intro j hj'
          by_cases hh' : j < p-1
          · rw [if_pos hh',hkeep _ (Or.inl (by omega)),ha j hj']
          · rw [if_neg hh']
            have he : ptr+j = ptr+(p-1)+(j-(p-1)) := by omega
            rw [he]
            exact hvals _ (by omega)
        · intro z hz
          exact hkeep z (by omega)
      · light_side [p,ha₁,hcast,haddr]
      · light_time
    · intro hh
      have hzero : p = 0 := by
        simp [Cond.Holds,Expr.val,frame,setLocal] at hh
        omega
      refine Ends.setTo 0 ?_ (by light_side) (by light_time)
      · change if p = 0 then _ else _
        simp [hzero,setLocal]
  · light_side
  · light_time

/-- Visit the current subset, then advance until the successor reports the end. -/
def selectorVisitSubsetsBody (pVisit pStep : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .while (k 0 <' v 4) (
    .call pVisit [v 0,v 2,v 3] 5 ;;
    .call pStep [v 0,v 1,v 2] 4) ;;
  .set 0 (k 0)

theorem selectorVisitSubsets_meets {lim : Limits} {P : Program}
    {d entry pVisit pStep k n ptr ctx total step : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (inv seen : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hpos : 0 < total) (hinit : inv 0 μ)
    (_hk : (k : ℤ) ≤ lim.word) (_hn : (n : ℤ) ≤ lim.word)
    (_hp : (ptr : ℤ) ≤ lim.word) (_hc : (ctx : ℤ) ≤ lim.word)
    (_hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : ∀ j < total, ∀ mem, inv j mem →
      Meets lim P pVisit (d+1) [k,ptr,ctx] mem (work j) fun _ out => seen j out)
    (hstep : ∀ j < total, ∀ mem, seen j mem →
      Meets lim P pStep (d+1) [k,n,ptr] mem step fun flag out =>
        flag = (if j+1 < total then 1 else 0) ∧ inv (j+1) out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      ((∑ j ∈ Finset.range total, (work j+step+40))+20) fun _ out => inv total out := by
  apply Meets.of_body hentry
  unfold selectorVisitSubsetsBody
  light_set (1 : ℤ)
  refine Ends.next ((∑ j ∈ Finset.range total, (work j+step+40))+8) ?_ ?_
  · refine (Ends.while (Q := fun σ => ∃ (scratch : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [k,n,ptr,ctx,0,scratch],mem⟩ ∧ inv total mem) (fun j σ => ∃ (scratch : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [k,n,ptr,ctx,(if j < total then 1 else 0),scratch],mem⟩ ∧ inv j mem)
      total (fun j => work j+step+36) ?_ ?_ ?_).mono ?_ ?_
    · refine ⟨0,μ,?_,hinit⟩
      rw [if_pos hpos]
      congr 1
      exact (frame_append_zeros [k,n,ptr,ctx,1] 1).symm
    · rintro j _ hj ⟨scratch,mem,rfl,hm⟩
      rw [if_pos hj]
      refine ⟨by light_side, by simp, ?_⟩
      refine Ends.callToThen (hvisit j hj mem hm) ?_ ?_ hdepth ?_
      · intro ret mid hvis
        refine Ends.callTo (hstep j hj mid hvis) ?_ ?_ hdepth ?_
        · rintro _ out ⟨rfl,hout⟩
          exact ⟨ret,out,by simp [setLocal],hout⟩
        · light_side
        · light_time
      · light_side
      · light_time
    · rintro _ ⟨scratch,mem,rfl,hm⟩
      exact ⟨by light_side, by simp, ⟨scratch,mem,by simp,hm⟩⟩
    · simp only [Cond.cost,Expr.cost,Nat.reduceAdd]
      have hs := Finset.sum_le_sum (s := Finset.range total) (fun j _ =>
        show 4+(work j+step+36) ≤ work j+step+40 by omega)
      omega
    · rintro _ ⟨scratch,mem,rfl,hm⟩
      exact Ends.setTo 0 hm (by light_side) (by light_time)
  · light_time

/-- Initialize the smallest subset before invoking the visitor loop. -/
def selectorInitVisitSubsetsBody (pInit pLoop : ℕ) : Stmt :=
  .call pInit [v 0,v 2,k 0] 4 ;;
  .call pLoop [v 0,v 1,v 2,v 3] 0

theorem selectorInitVisitSubsets_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop k n ptr ctx T : ℕ} {μ : ℕ → ℤ}
    (Q : ℤ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hp : ptr+k ≤ lim.space) (hk : (k : ℤ) ≤ lim.word)
    (_hn : (n : ℤ) ≤ lim.word) (_hc : (ctx : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hLoop : ∀ mem, (∀ i < k, mem (ptr+i) = (i : ℤ)) → SameOutside μ mem ptr k →
      Meets lim P pLoop (d+1) [k,n,ptr,ctx] mem T Q) :
    Meets lim P entry d [k,n,ptr,ctx] μ (16*k+T+45) Q := by
  apply Meets.of_body hentry
  unfold selectorInitVisitSubsetsBody
  refine Ends.callToThen (selectorSubsetSuffix_meets (len := k) (ptr := ptr) (first := 0)
    hInit hp (by simpa using hk) hw hone) ?_ ?_ hdepth ?_
  · rintro _ mem ⟨_,hcoords,hframe⟩
    refine Ends.callTo (hLoop mem (by simpa using hcoords) hframe) ?_ ?_ hdepth ?_
    · intro ret out hret
      exact hret
    · light_side
    · light_time
  · light_side
  · light_time

/-- Connect the visitor loop to its actual in-place subset successor.
The sequence hypotheses specify which subset is present at each iteration. -/
theorem selectorVisitSubsetSequence_meets {lim : Limits} {P : Program}
    {d entry pVisit pStep pPivot pSuffix k n ptr ctx total : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (subset : ℕ → ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hpos : 0 < total) (hinit : acc 0 μ)
    (hcoords : ∀ i < k, μ (ptr+i) = (subset 0 i : ℤ))
    (hfit : ∀ j < total, ∀ i < k, subset j i < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hseq : ∀ j < total, ∀ i < k,
      let p := selectorSubsetPivot (subset j) n k k
      subset (j+1) i = if p = 0 ∨ i < p-1 then subset j i else subset j (p-1)+1+(i-(p-1)))
    (hstop : ∀ j < total, selectorSubsetPivot (subset j) n k k = 0 ↔ ¬ j+1 < total)
    (hvisit : ∀ j < total, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = (subset j i : ℤ)) →
      Meets lim P pVisit (d+1) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = (subset j i : ℤ)))
    (hstable : ∀ j ≤ total, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      ((∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+20) fun _ out => acc total out := by
  let inv := fun j (mem : ℕ → ℤ) => acc j mem ∧ ∀ i < k, mem (ptr+i) = (subset j i : ℤ)
  let seen := fun j (mem : ℕ → ℤ) => acc (j+1) mem ∧ ∀ i < k, mem (ptr+i) = (subset j i : ℤ)
  refine (selectorVisitSubsets_meets work inv seen hentry hpos ⟨hinit,hcoords⟩
    (by omega) hn (by omega) hctx hone (by omega)
    (fun j hj mem hm => hvisit j hj mem hm.1 hm.2) ?_).mono le_rfl (fun _ _ h => h.1)
  intro j hj mem hm
  refine (selectorSubsetStep_meets (subset j) hstepCode hpivot hsuffix hm.2
    (hfit j hj) hk hp hn hw hone hdepth).mono le_rfl ?_
  intro ret out h
  let p := selectorSubsetPivot (subset j) n k k
  change (if p = 0 then ret = 0 ∧ out = mem else _) at h
  by_cases hz : p = 0
  · rw [if_pos hz] at h
    obtain ⟨hret,rfl⟩ := h
    refine ⟨?_,hm.1,?_⟩
    · rw [if_neg ((hstop j hj).mp hz)]
      exact hret
    · intro i hi
      rw [hseq j hj i hi]
      simpa [p,hz] using hm.2 i hi
  · rw [if_neg hz] at h
    obtain ⟨hret,hcoords',hframe⟩ := h
    have hs : j+1 < total := by
      by_contra hh
      exact hz ((hstop j hj).mpr hh)
    refine ⟨by rwa [if_pos hs],hstable (j+1) (by omega) mem out hm.1 hframe,?_⟩
    intro i hi
    rw [hseq j hj i hi]
    simpa [p,hz] using hcoords' i hi

/-- Run the checked successor and visitor starting at the first subset,
with no preinitialized coordinate table. -/
theorem selectorInitVisitSubsetSequence_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop pVisit pStep pPivot pSuffix k n ptr ctx total : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (subset : ℕ → ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hpos : 0 < total)
    (hfirst : ∀ i < k, subset 0 i = i)
    (hinitFrame : ∀ mem, SameOutside μ mem ptr k → acc 0 mem)
    (hfit : ∀ j < total, ∀ i < k, subset j i < n)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth)
    (hseq : ∀ j < total, ∀ i < k,
      let p := selectorSubsetPivot (subset j) n k k
      subset (j+1) i = if p = 0 ∨ i < p-1 then subset j i else subset j (p-1)+1+(i-(p-1)))
    (hstop : ∀ j < total, selectorSubsetPivot (subset j) n k k = 0 ↔ ¬ j+1 < total)
    (hvisit : ∀ j < total, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = (subset j i : ℤ)) →
      Meets lim P pVisit (d+2) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = (subset j i : ℤ)))
    (hstable : ∀ j ≤ total, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+(∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+65) fun _ out => acc total out := by
  have hcall := selectorInitVisitSubsets_meets (d := d)
    (T := (∑ j ∈ Finset.range total, (work j+(60*k+95)+40))+20) (fun _ out => acc total out)
    hentry hInit hp (by omega) hn hctx hw hone (by omega)
    (fun mem hcoords hframe =>
      selectorVisitSubsetSequence_meets (d := d+1) work subset acc hLoop hstepCode hpivot hsuffix
        hpos (hinitFrame mem hframe) (fun i hi => by rw [hfirst i hi]; exact hcoords i hi)
        hfit hk hp hn hctx hw hone (by omega) hseq hstop
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hvisit) hstable)
  exact hcall.mono_time (by omega)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators Matrix

/-- Completion probability for independent binary columns in a square restriction. -/
noncomputable def binaryBasisProbability (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (1/2 : ℝ)^(i+1))

private theorem binaryBasis_tail (n : ℕ) :
    3/4 + (1/4 : ℝ)*(1/2)^n ≤ ∏ i ∈ Finset.range n, (1 - (1/2 : ℝ)^(i+3)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    have hp' : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht : 0 ≤ 1-(1/2 : ℝ)^(n+3) := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Finset.prod_range_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih ht)
    rw [pow_succ (1/2 : ℝ), pow_add (1/2 : ℝ) n 3]
    norm_num
    nlinarith only [hp,hp',mul_nonneg hp (sub_nonneg.mpr hp')]

/-- The uniform lower bound used for each of the two binary restrictions. -/
theorem binaryBasisProbability_lower (n : ℕ) : (9/32 : ℝ) ≤ binaryBasisProbability n := by
  rcases n with _ | _ | n
  · norm_num [binaryBasisProbability]
  · norm_num [binaryBasisProbability, Finset.prod_range_succ]
  · unfold binaryBasisProbability
    rw [show n+1+1 = 2+n by omega, Finset.prod_range_add]
    have htail := binaryBasis_tail n
    simp only [Nat.add_comm 2] at *
    rw [show (∏ i ∈ Finset.range 2, (1-(1/2 : ℝ)^(i+1))) = 3/8 by
      norm_num [Finset.prod_range_succ]]
    simp only [show ∀ i : ℕ, i + 2 + 1 = i + 3 by omega]
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    linarith only [htail,hp]

/-- The exact fraction of square binary matrices that are invertible. -/
theorem binaryMatrix_invertible_fraction (n : ℕ) :
    (Nat.card (Matrix (Fin n) (Fin n) (ZMod 2))ˣ : ℝ) / ((2 : ℝ)^n)^n = binaryBasisProbability n := by
  rw [Matrix.card_GL_field, ZMod.card, Nat.cast_prod]
  have hden : (∏ _i : Fin n, (2 : ℝ)^n) = ((2 : ℝ)^n)^n := by simp
  rw [← hden, ← Finset.prod_div_distrib]
  unfold binaryBasisProbability
  rw [← Fin.prod_univ_eq_prod_range]
  apply Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin n))
  intro i
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by positivity : (2 : ℝ)^n ≠ 0)]
  congr 1
  have hrev : n = i.val + ((Fin.revPerm i).val+1) := by
    change n = i.val + (i.rev.val + 1)
    rw [Fin.val_rev]
    omega
  have hp : (2 : ℝ)^n = (2 : ℝ)^i.val * (2 : ℝ)^((Fin.revPerm i).val+1) :=
    (congrArg (fun t : ℕ => (2 : ℝ)^t) hrev).trans (pow_add _ _ _)
  rw [div_pow, one_pow, hp, div_mul_cancel_left₀ (by positivity : (2 : ℝ)^i.val ≠ 0)]
  rw [one_div]



/-- Splitting columns into a selected square and a free complement. -/
def binaryColumnSplit {C D : Type*} {n : ℕ} (e : Fin n ⊕ D ≃ C) :
    Matrix (Fin n) C (ZMod 2) ≃
      Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) D (ZMod 2) where
  toFun M := ⟨fun i j => M i (e (.inl j)), fun i j => M i (e (.inr j))⟩
  invFun p := fun i j => Sum.elim (p.1 i) (p.2 i) (e.symm j)
  left_inv M := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective j
    cases a <;> simp
  right_inv p := by
    apply Prod.ext <;> ext i j <;> simp

noncomputable def goodRestriction {C D : Type*} {n : ℕ} (e : Fin n ⊕ D ≃ C)
    (M : Matrix (Fin n) C (ZMod 2)) : Bool := by
  classical
  exact decide (IsUnit (binaryColumnSplit e M).1)

/-- Split the encoder's matrix-vector product into the retained coordinates
and the contribution of the fixed complementary coordinates. -/
theorem binaryColumnSplit_mulVec {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (x : Fin n → ZMod 2) (y : D → ZMod 2) :
    M *ᵥ (Sum.elim x y ∘ e.symm) =
      (binaryColumnSplit e M).1 *ᵥ x + (binaryColumnSplit e M).2 *ᵥ y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.add_apply]
  calc
    _ = ∑ j : Fin n ⊕ D, M i (e j) * Sum.elim x y j :=
      Fintype.sum_equiv e.symm _ _ (fun j => by rw [e.apply_symm_apply])
    _ = _ := Fintype.sum_sum_type _

/-- For fixed complementary coordinates, a good restriction gives a bijection
from retained bits to encoder addresses. -/
theorem goodRestriction_address_bijective {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) :
    Function.Bijective (fun x : Fin n → ZMod 2 => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
  classical
  rw [goodRestriction, decide_eq_true_eq] at h
  obtain ⟨u, hu⟩ := h
  let offset := (binaryColumnSplit e M).2 *ᵥ y
  let g := fun z => (↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (z - offset)
  have hf (x : Fin n → ZMod 2) : M *ᵥ (Sum.elim x y ∘ e.symm) = ↑u *ᵥ x + offset := by
    rw [binaryColumnSplit_mulVec, hu]
  have hleft : Function.LeftInverse g (fun x => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
    intro x
    simp only [hf]
    simp [g, Matrix.mulVec_mulVec]
  have hright : Function.RightInverse g (fun x => M *ᵥ (Sum.elim x y ∘ e.symm)) := by
    intro z
    simp only [hf]
    simp [g, Matrix.mulVec_mulVec]
  exact ⟨hleft.injective, hright.surjective⟩







/-- Reindex a locator and its complement as the two column blocks. -/
noncomputable def locatorColumns (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m}) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  classical
  let t : Finset (Fin (m+k)) := s.valᶜ
  have ht : t.card = k := by simp [t, Finset.card_compl, s.property]
  let a : Fin m ≃ (s.val : Type) := Fintype.equivOfCardEq (by simp [s.property])
  let b : Fin k ≃ (t : Type) := Fintype.equivOfCardEq (by simp [ht])
  let e : (t : Type) ≃ ((s.val : Set (Fin (m+k)))ᶜ : Set (Fin (m+k))) :=
    Equiv.subtypeEquivRight (by intro x; simp [t])
  exact (Equiv.sumCongr a (b.trans e)).trans (Equiv.Set.sumCompl (s.val : Set (Fin (m+k))))

theorem locatorColumns_selected (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m})
    (j : Fin m) : locatorColumns m k s (.inl j) ∈ s.val := by
  unfold locatorColumns
  simp only [Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inl]
  exact Subtype.property _

theorem locatorColumns_complement (m k : ℕ) (s : {s : Finset (Fin (m+k)) // s.card = m})
    (j : Fin k) : locatorColumns m k s (.inr j) ∉ s.val := by
  unfold locatorColumns
  simp only [Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inr]
  exact Subtype.property (p := fun x : Fin (m+k) => x ∈ ((s.val : Set (Fin (m+k)))ᶜ)) _


/-- Choose the first maximizing column, evaluating the supplied score once
per candidate in the list. -/
def bestColumn {V S : Type*} [LinearOrder S] (candidates : List V) (fallback : V) (score : V → S) : V :=
  (((candidates.map fun v => (v,score v)).argmax Prod.snd).map Prod.fst).getD fallback

theorem bestColumn_spec {V S : Type*} [LinearOrder S]
    (candidates : List V) (fallback : V) (score : V → S)
    (hne : candidates ≠ []) :
    bestColumn candidates fallback score ∈ candidates ∧
    ∀ v ∈ candidates, score v ≤ score (bestColumn candidates fallback score) := by
  let entries := candidates.map fun v => (v,score v)
  cases hbest : entries.argmax Prod.snd with
  | none =>
    have he := List.argmax_eq_none.mp hbest
    exact (hne (List.map_eq_nil_iff.mp he)).elim
  | some c =>
    have hc : c ∈ entries.argmax Prod.snd := by rw [hbest]; rfl
    obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.argmax_mem hc)
    have hval : bestColumn candidates fallback score = v := by
      change ((entries.argmax Prod.snd).map Prod.fst).getD fallback = v
      rw [hbest, ← he]
      rfl
    refine ⟨hval ▸ hv, fun z hz => ?_⟩
    have hle := List.le_of_mem_argmax (List.mem_map_of_mem hz) hc
    rw [hval]
    simpa only [← he] using hle

private theorem argmax_cached {V S : Type*} [LinearOrder S] (score : V → S) (xs : List V) :
    (xs.map (fun v => (v, score v))).argmax Prod.snd =
      (xs.argmax score).map (fun v => (v, score v)) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.map_cons, List.argmax_cons, ih]
    cases xs.argmax score
    · rfl
    · rename_i w
      by_cases hw : score v < score w <;> simp [hw]

theorem bestColumn_congr_order {V S T : Type*} [LinearOrder S] [LinearOrder T]
    (candidates : List V) (fallback : V) (f : V → S) (g : V → T)
    (h : ∀ a b, f a < f b ↔ g a < g b) :
    bestColumn candidates fallback f = bestColumn candidates fallback g := by
  have he : candidates.argmax f = candidates.argmax g := by
    induction candidates with
    | nil => rfl
    | cons v xs ih =>
      rw [List.argmax_cons, List.argmax_cons, ih]
      cases xs.argmax g <;> simp [h]
  unfold bestColumn
  rw [argmax_cached f candidates, argmax_cached g candidates, he]
  cases candidates.argmax g <;> rfl

/-- The reference conditional average for a finite uniform column alphabet.
Assigned columns are stored in reverse order so that adding a column is a cons. -/
def columnExpectation {V : Type*} [Fintype V] (terminal : List V → ℚ) : ℕ → List V → ℚ
  | 0, assigned => terminal assigned
  | n+1, assigned => (∑ v : V, columnExpectation terminal n (v :: assigned))/Fintype.card V



section IndependentCompletions

variable {K V : Type*} [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V]

/-- The number of possible next columns that extend a fixed independent family. -/
theorem independentNext_card {a : ℕ} (assigned : Fin a → V)
    (hi : LinearIndependent K assigned) :
    Nat.card {v : V // LinearIndependent K (Fin.cons v assigned)} =
      Fintype.card K ^ Module.finrank K V - Fintype.card K ^ a := by
  classical
  let span := Submodule.span K (Set.range assigned)
  let e : {v : V // LinearIndependent K (Fin.cons v assigned)} ≃
      (spanᶜ : Set V) :=
    Equiv.subtypeEquivRight fun v => by
      rw [linearIndependent_finCons]
      exact ⟨And.right, fun hv => ⟨hi, hv⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_compl_set,
    Module.card_eq_pow_finrank (K := K) (V := V)]
  congr 1
  have hs := Module.card_eq_pow_finrank (K := K) (V := span)
  rw [show Module.finrank K span = a by simp [span, finrank_span_eq_card hi]] at hs
  rw [← hs]
  exact Fintype.card_congr (Equiv.refl _)

/-- Count all ordered continuations that leave the extended family independent. -/
noncomputable def independentCompletionCount (K : Type*) [DivisionRing K] [Module K V] :
    (k : ℕ) → {a : ℕ} → (Fin a → V) → ℕ
  | 0, _, assigned => by
    classical
    exact if LinearIndependent K assigned then 1 else 0
  | k+1, _, assigned => ∑ v : V, independentCompletionCount K k (Fin.cons v assigned)

open Classical in
theorem independentCompletionCount_eq (k : ℕ) {a : ℕ} (assigned : Fin a → V) :
    independentCompletionCount K k assigned =
      if LinearIndependent K assigned then
        ∏ i ∈ Finset.range k, (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (a+i))
      else 0 := by
  classical
  induction k generalizing a with
  | zero => simp [independentCompletionCount]
  | succ k ih =>
    simp only [independentCompletionCount, ih]
    by_cases hi : LinearIndependent K assigned
    · rw [if_pos hi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.prod_range_succ']
      have hc := independentNext_card assigned hi
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      rw [hc, Nat.add_zero, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      congr 2
      omega
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro v _
      exact if_neg (fun h => hi (linearIndependent_finCons.mp h).1)

open Classical in
theorem columnExpectation_independent (k : ℕ) {a : ℕ} (assigned : Fin a → V) :
    columnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) k (List.ofFn assigned) =
      (independentCompletionCount K k assigned : ℚ) / (Fintype.card V : ℚ)^k := by
  classical
  induction k generalizing a with
  | zero =>
    have h : LinearIndependent K (List.ofFn assigned).get ↔ LinearIndependent K assigned := by
      rw [show (List.ofFn assigned).get = assigned ∘ Fin.cast List.length_ofFn by
        funext i; exact List.get_ofFn assigned i]
      exact linearIndependent_equiv (Fin.castOrderIso List.length_ofFn).toEquiv
    by_cases hi : LinearIndependent K assigned <;> simp [columnExpectation,
      independentCompletionCount, h, hi]
  | succ k ih =>
    simp only [columnExpectation, independentCompletionCount, Nat.cast_sum, pow_succ, ← div_div]
    apply congrArg (fun x : ℚ => x / Fintype.card V)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using ih (Fin.cons v assigned)

end IndependentCompletions

section Pivot

variable {K R : Type*} [Field K]

/-- Eliminate one coordinate using a pivot column whose entry there is one. -/
def eliminatePivot (pivot : R → K) (row : R) : (R → K) →ₗ[K] (R → K) where
  toFun v := v - v row • pivot
  map_add' u v := by
    ext i
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a v := by
    ext i
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem linearIndependent_eliminatePivot {n : ℕ} (pivot : R → K) (row : R)
    (hp : pivot row = 1) (cols : Fin n → R → K) :
    LinearIndependent K (Fin.cons pivot cols) ↔
      LinearIndependent K (eliminatePivot pivot row ∘ cols) := by
  let E := eliminatePivot pivot row
  have hE (v : R → K) : E v = v - v row • pivot := rfl
  have hzero : E pivot = 0 := by simp [hE, hp]
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    let s := ∑ j, g j • cols j
    have hs : E s = 0 := by simpa [s, map_sum, Function.comp_def] using hg
    let f : Fin (n+1) → R → K := Fin.cons pivot cols
    let c : Fin (n+1) → K := Fin.cons (-s row) g
    have hrel : ∑ j, c j • f j = 0 := by
      rw [Fin.sum_univ_succ]
      change (-s row) • pivot + s = 0
      rw [hE, sub_eq_zero] at hs
      rw [neg_smul, ← hs, neg_add_cancel]
    exact h _ hrel i.succ
  · intro h g hg i
    rw [Fin.sum_univ_succ] at hg
    change g 0 • pivot + ∑ j, g j.succ • cols j = 0 at hg
    have hg' := congrArg E hg
    simp only [map_add, map_smul, map_sum, hzero, smul_zero, zero_add, map_zero] at hg'
    have hz (j : Fin n) : g j.succ = 0 := h (fun j => g j.succ) hg' j
    refine Fin.cases ?_ hz i
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
    have := congrFun hg row
    simpa [hp] using this

end Pivot

/-- Solve a binary column system by eliminating the pivot coordinate from the
remaining columns and right-hand side, then back-substituting. -/
def binarySolve {d : ℕ} : (n : ℕ) → (Fin n → Fin d → ZMod 2) →
    (Fin d → ZMod 2) → Option (Fin n → ZMod 2)
  | 0, _, _ => some 0
  | n+1, cols, rhs => do
    let pivot := cols 0
    let row ← (List.finRange d).find? (fun i => pivot i == 1)
    let reduced := Vector.ofFn (fun j : Fin n => Vector.ofFn (eliminatePivot pivot row (cols j.succ)))
    let target := Vector.ofFn (eliminatePivot pivot row rhs)
    let tail ← binarySolve n (fun j => (reduced.get j).get) target.get
    return Fin.cons (rhs row - ∑ j : Fin n, tail j * cols j.succ row) tail

/-- Count a full row scan, each materialized elimination entry, and the
terms of the back-substitution dot product. -/
def binarySolveWithWork {d : ℕ} : (n : ℕ) → (Fin n → Fin d → ZMod 2) →
    (Fin d → ZMod 2) → Option (Fin n → ZMod 2) × ℕ
  | 0, _, _ => (some 0, 0)
  | n+1, cols, rhs =>
    let pivot := cols 0
    match (List.finRange d).find? (fun i => pivot i == 1) with
    | none => (none, d)
    | some row =>
      let reduced := Vector.ofFn (fun j : Fin n => Vector.ofFn (eliminatePivot pivot row (cols j.succ)))
      let target := Vector.ofFn (eliminatePivot pivot row rhs)
      let solved := binarySolveWithWork n (fun j => (reduced.get j).get) target.get
      (solved.1.map fun tail => Fin.cons (rhs row - ∑ j : Fin n, tail j * cols j.succ row) tail,
        solved.2 + d + d*(n+1) + (n+1))

theorem binarySolveWithWork_spec {d : ℕ} (n : ℕ) (cols : Fin n → Fin d → ZMod 2)
    (rhs : Fin d → ZMod 2) :
    (binarySolveWithWork n cols rhs).1 = binarySolve n cols rhs ∧
    (binarySolveWithWork n cols rhs).2 ≤ (d+1)*(n+1)^2 := by
  induction n generalizing rhs with
  | zero => simp [binarySolveWithWork, binarySolve]
  | succ n ih =>
    cases hp : (List.finRange d).find? (fun i => cols 0 i == 1) with
    | none =>
      simp only [binarySolveWithWork, binarySolve, hp, Bind.bind, Option.bind, true_and]
      calc
        d ≤ (d+1)*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (pow_pos (Nat.succ_pos (n+1)) 2)
    | some row =>
      simp only [binarySolveWithWork, binarySolve, hp, Bind.bind, Option.bind]
      refine ⟨?_, ?_⟩
      · rw [← (ih _ _).1]
        cases (binarySolveWithWork n _ _).1 <;> rfl
      · calc
          _ ≤ (d+1)*(n+1)^2 + (d + d*(n+1) + (n+1)) := by
            simpa only [Nat.add_assoc] using
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (ih _ _).2 d)
                (d*(n+1))) (n+1)
          _ ≤ (d+1)*(n+1)^2 + (d+1)*(n+2) := by
            apply Nat.add_le_add_left
            nlinarith
          _ ≤ _ := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by nlinarith)

theorem binarySolve_mulVec {d n : ℕ} (cols : Fin n → Fin d → ZMod 2)
    (hi : LinearIndependent (ZMod 2) cols) (x : Fin n → ZMod 2) :
    binarySolve n cols (∑ j, x j • cols j) = some x := by
  induction n with
  | zero =>
    rw [binarySolve]
    exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    cases hpick : (List.finRange d).find? (fun i => cols 0 i == 1) with
    | none =>
      exfalso
      apply hi.ne_zero 0
      funext i
      have hne : cols 0 i ≠ 1 := by
        simpa using List.find?_eq_none.mp hpick i (by simp)
      generalize cols 0 i = z at hne ⊢
      fin_cases z
      · rfl
      · exact (hne rfl).elim
    | some row =>
      have hb := List.find?_some (p := fun i => cols 0 i == 1) hpick
      have hp : cols 0 row = 1 := beq_iff_eq.mp hb
      let E := eliminatePivot (cols 0) row
      have hE : E (cols 0) = 0 := by
        change cols 0 - cols 0 row • cols 0 = 0
        simp [hp]
      have ht : LinearIndependent (ZMod 2) (E ∘ Fin.tail cols) := by
        apply (linearIndependent_eliminatePivot (cols 0) row hp _).mp
        rwa [Fin.cons_self_tail]
      have hsum : E (∑ j, x j • cols j) = ∑ j : Fin n, x j.succ • E (cols j.succ) := by
        rw [map_sum, Fin.sum_univ_succ, map_smul, hE, smul_zero, zero_add]
        simp only [map_smul]
      change E (∑ j, x j • cols j) = ∑ j : Fin n, Fin.tail x j • (E ∘ Fin.tail cols) j at hsum
      rw [binarySolve, hpick]
      have hmat {t : ℕ} {A : Type} (v : Fin t → A) : (Vector.ofFn v).get = v := by
        funext j
        simp [Vector.get]
        rfl
      simp only [Bind.bind, Option.bind]
      have hreduce : (fun j : Fin n =>
          ((Vector.ofFn fun u : Fin n => Vector.ofFn (E (cols u.succ))).get j).get) =
          E ∘ Fin.tail cols := by
        funext j
        rw [hmat, hmat]
        rfl
      rw [hreduce, hmat]
      change (do
        let tail ← binarySolve n (E ∘ Fin.tail cols) (E (∑ j, x j • cols j))
        return Fin.cons ((∑ j, x j • cols j) row - ∑ j : Fin n, tail j * cols j.succ row) tail) = some x
      rw [hsum, ih _ ht (Fin.tail x)]
      simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq]
      rw [← Fin.cons_self_tail x]
      congr 1
      simp [Fin.sum_univ_succ, Finset.sum_apply, hp, Fin.tail]

/-- Invert the address after subtracting the fixed complementary contribution. -/
def decodeBinaryAddress {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) : Option (Fin n → ZMod 2) :=
  let blocks := binaryColumnSplit e M
  binarySolve n blocks.1.col (address - blocks.2 *ᵥ y)

theorem decodeBinaryAddress_correct {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (x : Fin n → ZMod 2) :
    decodeBinaryAddress e M y (M *ᵥ (Sum.elim x y ∘ e.symm)) = some x := by
  rw [goodRestriction, decide_eq_true_eq, ← Matrix.linearIndependent_cols_iff_isUnit] at h
  dsimp only [decodeBinaryAddress]
  rw [binaryColumnSplit_mulVec, add_sub_cancel_right]
  convert binarySolve_mulVec _ h x using 2
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Count the nonzero coordinates of a binary vector. -/
def binaryWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

/-- The executable translation test decodes the shifted address and checks
the weight of the retained coordinates. -/
def binaryTranslationGood {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) (cap : ℕ)
    (shift : Fin n → ZMod 2) : Bool :=
  ((decodeBinaryAddress e M y (address + shift)).map fun x => decide (binaryWeight x ≤ cap)).getD false


/-- For every good block and fixed address, valid translations are in
bijection with the decoded vectors satisfying the test. -/
theorem binaryDecodedTranslation_card {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (address : Fin n → ZMod 2) (accept : (Fin n → ZMod 2) → Bool) :
    (Finset.univ.filter (fun shift => ((decodeBinaryAddress e M y (address + shift)).map accept).getD false = true)).card =
      (Finset.univ.filter fun x : Fin n → ZMod 2 => accept x = true).card := by
  classical
  let encode := fun x : Fin n → ZMod 2 => M *ᵥ (Sum.elim x y ∘ e.symm)
  let translate := (Equiv.ofBijective encode (goodRestriction_address_bijective e M h y)).trans
    (Equiv.subRight address)
  have htest (x : Fin n → ZMod 2) :
      ((decodeBinaryAddress e M y (address + translate x)).map accept).getD false = true ↔
        accept x = true := by
    change ((decodeBinaryAddress e M y (address + (encode x - address))).map
      accept).getD false = true ↔ _
    rw [show address + (encode x - address) = encode x by abel]
    simp [encode, decodeBinaryAddress_correct e M h y x]
  let restricted := Equiv.subtypeEquiv (p := fun x => accept x = true)
    (q := fun shift => ((decodeBinaryAddress e M y (address + shift)).map accept).getD false = true)
    translate (fun x => (htest x).symm)
  have hc := Fintype.card_congr restricted
  simpa only [Fintype.card_subtype] using hc.symm

/-- For every good block and fixed address, valid translations are in
bijection with the binary vectors in the weight cap. -/
theorem binaryTranslationGood_card {C D : Type*} [Fintype C] [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (h : goodRestriction e M = true) (y : D → ZMod 2) (address : Fin n → ZMod 2) (cap : ℕ) :
    (Finset.univ.filter (fun shift => binaryTranslationGood e M y address cap shift = true)).card =
      (Finset.univ.filter fun x : Fin n → ZMod 2 => binaryWeight x ≤ cap).card := by
  unfold binaryTranslationGood
  rw [binaryDecodedTranslation_card e M h y address]
  congr 1
  ext x
  simp

/-- Select the first translation covering the largest number of remaining requests. -/
def bestTranslation {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (requests : Finset Q) : T :=
  bestColumn candidates fallback fun t => (requests.filter fun q => accept q t = true).card

theorem bestTranslation_covers_fraction {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (requests : Finset Q) (volume : ℕ)
    (hvolume : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    let t := bestTranslation candidates fallback accept requests
    volume * requests.card ≤ Fintype.card T * (requests.filter fun q => accept q t = true).card := by
  let score (t : T) := (requests.filter fun q => accept q t = true).card
  let chosen := bestTranslation candidates fallback accept requests
  have hne : candidates ≠ [] := fun h => by simpa [h] using complete fallback
  have hmax := (bestColumn_spec candidates fallback score hne).2
  calc
    _ = ∑ _q ∈ requests, volume := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ requests, (Finset.univ.filter fun t => accept q t = true).card :=
      Finset.sum_le_sum hvolume
    _ = ∑ t : T, score t := by
      simp only [score, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _t : T, score chosen := Finset.sum_le_sum fun t _ => hmax t (complete t)
    _ = _ := by simp [score, chosen]

def translationResidual {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (requests : Finset Q) : Finset Q :=
  let selected := bestTranslation candidates fallback accept requests
  requests.filter fun q => !(accept q selected)


/-- Greedily build a translation list, stopping early when no request remains. -/
def translationCover {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) : ℕ → Finset Q → List T
  | 0, _ => []
  | rounds+1, requests =>
    if requests.card = 0 then []
    else
      let t := bestTranslation candidates fallback accept requests
      t :: translationCover candidates fallback accept rounds
        (requests.filter fun q => !(accept q t))


theorem translationCover_nodup_and_useful {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q) (hv : 0 < volume)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    let shifts := translationCover candidates fallback accept rounds requests
    shifts.Nodup ∧ ∀ t ∈ shifts, ∃ q ∈ requests, accept q t = true := by
  induction rounds generalizing requests with
  | zero => simp [translationCover]
  | succ rounds ih =>
    dsimp only
    rw [translationCover]
    split
    · simp
    · rename_i hn
      let t := bestTranslation candidates fallback accept requests
      let residual := translationResidual candidates fallback accept requests
      have hsub (q : Q) (hq : q ∈ residual) : q ∈ requests := (Finset.mem_filter.mp hq).1
      have ⟨hnd, huse⟩ := ih residual (fun q hq => hvol q (hsub q hq))
      have hscore := bestTranslation_covers_fraction candidates fallback complete accept requests volume hvol
      have hp : 0 < (requests.filter fun q => accept q t = true).card := by
        by_contra! hz
        have he : (requests.filter fun q => accept q t = true).card = 0 := by omega
        change volume * requests.card ≤ Fintype.card T * (requests.filter fun q => accept q t = true).card at hscore
        rw [he, Nat.mul_zero] at hscore
        exact (Nat.not_le_of_gt (Nat.mul_pos hv (Nat.pos_of_ne_zero hn))) hscore
      change (t :: translationCover candidates fallback accept rounds residual).Nodup ∧
        ∀ w ∈ t :: translationCover candidates fallback accept rounds residual, ∃ q ∈ requests, accept q w = true
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨q, hq, hgood⟩ := huse t hm
        have ha : (!accept q t) = true := (Finset.mem_filter.mp hq).2
        simp [hgood] at ha
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨q, hq⟩ := Finset.card_pos.mp hp
          exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
        · obtain ⟨q, hq, hg⟩ := huse w hw
          exact ⟨q, hsub q hq, hg⟩

theorem translationCover_length_le_alphabet {T Q : Type*} [Fintype T]
    (candidates : List T) (fallback : T) (complete : ∀ t, t ∈ candidates)
    (accept : Q → T → Bool) (volume rounds : ℕ) (requests : Finset Q) (hv : 0 < volume)
    (hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card) :
    (translationCover candidates fallback accept rounds requests).length ≤ Fintype.card T := by
  classical
  let shifts := translationCover candidates fallback accept rounds requests
  have hnd := (translationCover_nodup_and_useful candidates fallback complete accept volume rounds requests hv hvol).1
  calc
    shifts.length = shifts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card T := Finset.card_le_univ _

/-- Count the acceptance tests in the candidate scans and residual filter. -/
def translationCoverTests {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) : ℕ → Finset Q → ℕ
  | 0, _ => 0
  | rounds+1, requests =>
    if requests.card = 0 then 0
    else
      (candidates.length+1)*requests.card +
        translationCoverTests candidates fallback accept rounds
          (translationResidual candidates fallback accept requests)

/-- Charge the candidate scans and the selected candidate's residual
filter using the cost of each particular acceptance test. -/
def translationCoverWork {T Q : Type*} (candidates : List T) (fallback : T)
    (accept : Q → T → Bool) (cost : Q → T → ℕ) : ℕ → Finset Q → ℕ
  | 0, _ => 0
  | rounds+1, requests =>
    if requests.card = 0 then 0
    else
      (∑ q ∈ requests, ((candidates.map (cost q)).sum +
        cost q (bestTranslation candidates fallback accept requests))) +
        translationCoverWork candidates fallback accept cost rounds
          (translationResidual candidates fallback accept requests)







/-- Use one halving period for each bit of the initial request count. -/
def translationCoverRounds (alphabet volume requestBits : ℕ) : ℕ :=
  (alphabet / volume + 1) * requestBits

theorem translationCoverRounds_suffice (alphabet volume requestBits count : ℕ)
    (hv : 0 < volume) (hva : volume ≤ alphabet) (hc : count < 2^requestBits) :
    (((alphabet-volume : ℕ) : ℚ) / alphabet)^
      (translationCoverRounds alphabet volume requestBits) * count < 1 := by
  let b := alphabet / volume + 1
  let x : ℚ := volume / (alphabet : ℚ)
  have ha : (0 : ℚ) < alphabet := by exact_mod_cast hv.trans_le hva
  have hx : 0 ≤ x := by positivity
  have hxle : x ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast hva)
  have hperiod : alphabet ≤ b*volume := by
    have hmod := Nat.mod_lt alphabet hv
    have hdiv := Nat.mod_add_div alphabet volume
    dsimp [b]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (alphabet / volume)]
    omega
  have hbx : 1 ≤ (b : ℚ)*x := by
    unfold x
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ha).mpr
    rw [one_mul]
    exact_mod_cast hperiod
  have hb : (2 : ℚ) ≤ (1+x)^b :=
    (by linarith only [hbx] : (2 : ℚ) ≤ 1+(b : ℚ)*x).trans
      (one_add_mul_le_pow (by linarith only [hx]) b)
  have hprod : (1+x)*(1-x) ≤ 1 := by nlinarith only [sq_nonneg x]
  have hhalf : (1-x)^b ≤ 1/2 := by
    have hnonneg : 0 ≤ 1-x := sub_nonneg.mpr hxle
    have hprodPow := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 1+x) hnonneg) hprod b
    rw [mul_pow, one_pow] at hprodPow
    have htwo := (mul_le_mul_of_nonneg_right hb (pow_nonneg hnonneg b)).trans hprodPow
    linarith only [htwo]
  have hratio : (((alphabet-volume : ℕ) : ℚ) / alphabet) = 1-x := by
    rw [Nat.cast_sub hva, sub_div, div_self ha.ne']
  have hcount : (count : ℚ) < (2 : ℚ)^requestBits := by exact_mod_cast hc
  rw [hratio, translationCoverRounds, pow_mul]
  change ((1-x)^b)^requestBits * count < 1
  calc
    _ ≤ (1/2 : ℚ)^requestBits * count :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hxle) _) hhalf _) (by positivity)
    _ < (1/2 : ℚ)^requestBits * (2 : ℚ)^requestBits :=
      mul_lt_mul_of_pos_left hcount (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Recover the complete input vector from an address and the fixed coordinates. -/
def decodeBinaryFiber {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (address : Fin n → ZMod 2) : Option (C → ZMod 2) :=
  (decodeBinaryAddress e M y address).map fun x => Sum.elim x y ∘ e.symm


/-- Pack binary coordinates into an array index, with the first coordinate
as the most significant bit. -/
def binaryAddressIndex : (n : ℕ) → (Fin n → ZMod 2) ≃ Fin (2^n)
  | 0 => by
    change (Fin 0 → ZMod 2) ≃ Fin 1
    exact Equiv.ofUnique _ _
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) (binaryAddressIndex n)).trans
        (finProdFinEquiv.trans (Fin.castOrderIso (by rw [pow_succ, Nat.mul_comm])).toEquiv))

/-- Decode an array index directly into the unique full binary vector in its fiber. -/
def decodeBinaryFiberIndex {C D : Type*} [Fintype D] {n : ℕ}
    (e : Fin n ⊕ D ≃ C) (M : Matrix (Fin n) C (ZMod 2))
    (y : D → ZMod 2) (index : Fin (2^n)) : Option (C → ZMod 2) :=
  decodeBinaryFiber e M y ((binaryAddressIndex n).symm index)


private def binaryEliminateColumns {d : ℕ} (pivot : Fin d → ZMod 2) (row : Fin d)
    (cols : List (Fin d → ZMod 2)) : List (Fin d → ZMod 2) :=
  cols.map fun col =>
    let entries := Vector.ofFn (eliminatePivot pivot row col)
    entries.get

/-- Binary Gaussian elimination, materializing each updated column before
the next pivot search. -/
def binaryIndependent {d : ℕ} : List (Fin d → ZMod 2) → Bool
  | [] => true
  | pivot :: cols =>
    match (List.finRange d).find? (fun row => pivot row == 1) with
    | none => false
    | some row => binaryIndependent (binaryEliminateColumns pivot row cols)
termination_by cols => cols.length
decreasing_by simp [binaryEliminateColumns]

theorem binaryIndependent_correct {d : ℕ} (cols : List (Fin d → ZMod 2)) :
    binaryIndependent cols = true ↔ LinearIndependent (ZMod 2) cols.get := by
  cases cols with
  | nil =>
    simp [binaryIndependent]
  | cons pivot cols =>
    have hget : (pivot :: cols).get =
        (Fin.cons pivot cols.get : Fin (cols.length+1) → Fin d → ZMod 2) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [binaryIndependent, hget]
    split
    · rename_i hnone
      have hp : pivot = 0 := by
        funext i
        have h := List.find?_eq_none.mp hnone i (by simp)
        have hne : pivot i ≠ 1 := by simpa using h
        generalize pivot i = z at hne ⊢
        fin_cases z
        · rfl
        · exact (hne rfl).elim
      subst pivot
      simp [linearIndependent_finCons]
    · rename_i row hrow
      have hb := List.find?_some (p := fun row => pivot row == 1) hrow
      have hp : pivot row = 1 := beq_iff_eq.mp hb
      rw [binaryIndependent_correct, linearIndependent_eliminatePivot pivot row hp,
        binaryEliminateColumns]
      rw [show (cols.map (fun col => (Vector.ofFn (eliminatePivot pivot row col)).get)).get =
        (eliminatePivot pivot row ∘ cols.get) ∘ Fin.cast (List.length_map _) by
          funext i j
          simp [List.get_eq_getElem, Vector.get]
          rfl]
      exact linearIndependent_equiv (Fin.castOrderIso (List.length_map _)).toEquiv
termination_by cols.length
decreasing_by simp [binaryEliminateColumns]

/-- Instrument elimination with an upper count of pivot probes and entries
written. A pivot search can inspect at most all rows. -/
def binaryIndependentWithWork {d : ℕ} : List (Fin d → ZMod 2) → Bool × ℕ
  | [] => (true, 0)
  | pivot :: cols =>
    match (List.finRange d).find? (fun row => pivot row == 1) with
    | none => (false, d)
    | some row =>
      let result := binaryIndependentWithWork (binaryEliminateColumns pivot row cols)
      (result.1, result.2 + d*(cols.length+1))
termination_by cols => cols.length
decreasing_by simp [binaryEliminateColumns]


/-- Form the square restriction matrix from a list of retained columns. -/
def binaryRestrictionMatrix {d : ℕ} (cols : List (Fin d → ZMod 2))
    (h : cols.length = d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => cols.get (Fin.cast h.symm j) i


/-- The indexed encoder can enumerate the same retained columns in any order. -/
theorem goodRestriction_iff_retainedColumns {C D : Type*} {d : ℕ}
    (e : Fin d ⊕ D ≃ C) (M : Matrix (Fin d) C (ZMod 2))
    (cols : List (Fin d → ZMod 2)) (order : Fin d ≃ Fin cols.length)
    (hmatch : ∀ j : Fin d, M.col (e (.inl j)) = cols.get (order j)) :
    goodRestriction e M = true ↔ LinearIndependent (ZMod 2) cols.get := by
  rw [goodRestriction, decide_eq_true_eq, ← Matrix.linearIndependent_cols_iff_isUnit]
  have hcols : ((binaryColumnSplit e M).1).col = cols.get ∘ order := funext hmatch
  rw [hcols]
  exact linearIndependent_equiv order

/-- The retained indices in the order used by the selector's accumulated lists. -/
def retainedIndices {n : ℕ} (s : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter fun j => decide (j ∈ s)).reverse

@[simp] theorem mem_retainedIndices {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    j ∈ retainedIndices s ↔ j ∈ s := by
  simp [retainedIndices]

theorem retainedIndices_nodup {n : ℕ} (s : Finset (Fin n)) :
    (retainedIndices s).Nodup := by
  unfold retainedIndices
  exact List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)

private def retainedIndexEquiv {n : ℕ} (s : Finset (Fin n)) :
    Fin (retainedIndices s).length ≃ (s : Type) :=
  (List.Nodup.getEquiv (retainedIndices s) (retainedIndices_nodup s)).trans
    (Equiv.subtypeEquivRight (mem_retainedIndices s))

theorem retainedIndices_length {n : ℕ} (s : Finset (Fin n)) :
    (retainedIndices s).length = s.card := by
  simpa using Fintype.card_congr (retainedIndexEquiv s)

/-- Reading the retained indices from the full matrix gives the same test as
the encoder's indexed square block. -/
theorem goodRestriction_iff_retainedIndices {n d : ℕ} {D : Type*}
    (s : Finset (Fin n)) (e : Fin d ⊕ D ≃ Fin n)
    (hin : ∀ j, e (.inl j) ∈ s) (hout : ∀ j, e (.inr j) ∉ s)
    (M : Matrix (Fin d) (Fin n) (ZMod 2)) :
    goodRestriction e M = true ↔
      LinearIndependent (ZMod 2) ((retainedIndices s).map M.col).get := by
  classical
  let selected : Fin d ≃ (s : Type) :=
    Equiv.ofBijective (fun j => ⟨e (.inl j), hin j⟩) ⟨
      fun a b h => Sum.inl.inj (e.injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨j, hj⟩ := e.surjective x.val
        cases j with
        | inl j => exact ⟨j, Subtype.ext hj⟩
        | inr j => exact (hout j (hj ▸ x.property)).elim⟩
  let order := (selected.trans (retainedIndexEquiv s).symm).trans
    (Fin.castOrderIso (List.length_map M.col).symm).toEquiv
  apply goodRestriction_iff_retainedColumns e M _ order
  intro j
  have hindex := congrArg Subtype.val ((retainedIndexEquiv s).apply_symm_apply (selected j))
  change (retainedIndices s).get ((retainedIndexEquiv s).symm (selected j)) = e (.inl j) at hindex
  rw [← hindex]
  simp [order, List.get_eq_getElem]


/-- Sample one ambient column per mask entry and retain only selected columns. -/
def maskedColumnExpectation {V : Type*} [Fintype V] (terminal : List V → ℚ) :
    List Bool → List V → ℚ
  | [], assigned => terminal assigned
  | selected :: mask, assigned =>
    (∑ v : V, maskedColumnExpectation terminal mask (if selected then v :: assigned else assigned)) /
      Fintype.card V

theorem maskedColumnExpectation_eq {V : Type*} [Fintype V] [Nonempty V]
    (terminal : List V → ℚ) (mask : List Bool) (assigned : List V) :
    maskedColumnExpectation terminal mask assigned =
      columnExpectation terminal (mask.count true) assigned := by
  have hcard : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    cases selected
    · simp [maskedColumnExpectation, ih, hcard]
    · simp [maskedColumnExpectation, columnExpectation, ih]

open Classical in
theorem maskedColumnExpectation_independent {K V : Type*}
    [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (mask : List Bool) (assigned : List V) :
    maskedColumnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) mask assigned =
      (if LinearIndependent K assigned.get then
        (↑(∏ i ∈ Finset.range (mask.count true),
          (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ (assigned.length+i))) : ℚ)
        else 0) / (Fintype.card V : ℚ)^(mask.count true) := by
  rw [maskedColumnExpectation_eq]
  conv_lhs => rw [← List.ofFn_get assigned, columnExpectation_independent]
  rw [independentCompletionCount_eq]
  split <;> simp_all

/-- Sample both coordinates at every position, applying the two locator masks
to their respective coordinate lists. -/
def pairedColumnExpectation {U V : Type*} [Fintype U] [Fintype V]
    (terminal : List U → List V → ℚ) :
    List (Bool × Bool) → List U → List V → ℚ
  | [], lhs, rhs => terminal lhs rhs
  | selected :: mask, lhs, rhs =>
    (∑ v : U × V, pairedColumnExpectation terminal mask
      (if selected.1 then v.1 :: lhs else lhs) (if selected.2 then v.2 :: rhs else rhs)) /
      Fintype.card (U × V)

theorem pairedColumnExpectation_mul {U V : Type*} [Fintype U] [Fintype V]
    (left : List U → ℚ) (right : List V → ℚ) (mask : List (Bool × Bool))
    (lhs : List U) (rhs : List V) :
    pairedColumnExpectation (fun l r => left l * right r) mask lhs rhs =
      maskedColumnExpectation left (mask.map Prod.fst) lhs *
        maskedColumnExpectation right (mask.map Prod.snd) rhs := by
  induction mask generalizing lhs rhs with
  | nil => rfl
  | cons selected mask ih =>
    simp only [pairedColumnExpectation, ih, List.map_cons, maskedColumnExpectation,
      Fintype.card_prod, Nat.cast_mul]
    rw [div_mul_div_comm, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Number of independent completions after testing the assigned columns. -/
def independentScoreNumerator (q dimension assigned remaining : ℕ) (independent : Bool) : ℕ :=
  if independent then ∏ i ∈ Finset.range remaining, (q^dimension - q^(assigned+i)) else 0

/-- Arithmetic part of the score after testing independence of the assigned columns. -/
def independentScore (q dimension alphabet assigned remaining : ℕ) (independent : Bool) : ℚ :=
  (independentScoreNumerator q dimension assigned remaining independent : ℚ) / (alphabet : ℚ)^remaining

theorem independentScoreNumerator_le (q dimension assigned remaining : ℕ) (independent : Bool) :
    independentScoreNumerator q dimension assigned remaining independent ≤ q^(dimension*remaining) := by
  rw [pow_mul]
  unfold independentScoreNumerator
  split
  · calc
      _ ≤ ∏ _i ∈ Finset.range remaining, q^dimension :=
        Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
      _ = _ := by simp
  · exact Nat.zero_le _

open Classical in
theorem independentScore_correct {K V : Type*}
    [DivisionRing K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (mask : List Bool) (assigned : List V) (independent : Bool)
    (h : independent = true ↔ LinearIndependent K assigned.get) :
    independentScore (Fintype.card K) (Module.finrank K V) (Fintype.card V)
      assigned.length (mask.count true) independent =
    maskedColumnExpectation (fun columns : List V =>
      if LinearIndependent K columns.get then 1 else 0) mask assigned := by
  rw [maskedColumnExpectation_independent]
  simp [independentScore, independentScoreNumerator, h]

theorem independentScore_binary_product (m k a b r s E : ℕ) (left right : Bool)
    (hE : m*r+k*s ≤ E) :
    independentScore 2 m (2^m) a r left * independentScore 2 k (2^k) b s right =
      (↑(independentScoreNumerator 2 m a r left * independentScoreNumerator 2 k b s right *
        2^(E-(m*r+k*s))) : ℚ) / 2^E := by
  simp only [independentScore, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, div_mul_div_comm,
    ← pow_mul, ← pow_add]
  conv_rhs => rw [← Nat.add_sub_of_le hE, pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

section LocatorFamily

variable {I U V : Type*} [Fintype U] [Fintype V]

/-- A single ambient column updates all locators, according to their masks
at the current position. -/
def extendLocatorFamily (selected : I → Bool × Bool) (v : U × V)
    (assigned : I → List U × List V) (i : I) : List U × List V :=
  ((if (selected i).1 then v.1 :: (assigned i).1 else (assigned i).1),
    (if (selected i).2 then v.2 :: (assigned i).2 else (assigned i).2))

def locatorFamilyExpectation (family : Finset I) (terminal : List U → List V → ℚ)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) : ℚ :=
  ∑ i ∈ family, pairedColumnExpectation terminal (mask.map fun m => m i)
    (assigned i).1 (assigned i).2

theorem locatorFamilyExpectation_step (family : Finset I)
    (terminal : List U → List V → ℚ) (selected : I → Bool × Bool)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyExpectation family terminal (selected :: mask) assigned =
      (∑ v : U × V, locatorFamilyExpectation family terminal mask
        (extendLocatorFamily selected v assigned)) / Fintype.card (U × V) := by
  simp only [locatorFamilyExpectation, List.map_cons, pairedColumnExpectation,
    extendLocatorFamily, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Greedy column selection for a family of locator masks with a supplied scorer. -/
def chooseLocatorColumns {S : Type*} [LinearOrder S] (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S) :
    List (I → Bool × Bool) → (I → List U × List V) → List (U × V) × (I → List U × List V)
  | [], assigned => ([], assigned)
  | selected :: mask, assigned =>
    let v := bestColumn candidates fallback (fun v => score mask (extendLocatorFamily selected v assigned))
    let result := chooseLocatorColumns candidates fallback score mask (extendLocatorFamily selected v assigned)
    (v :: result.1, result.2)

/-- Log the number of evaluated scores at each round, using the same cached
scores for choosing the next column. -/
def chooseLocatorColumnsWithTrace {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S) :
    List (I → Bool × Bool) → (I → List U × List V) →
      (List (U × V) × (I → List U × List V)) × List ℕ
  | [], assigned => (([], assigned), [])
  | selected :: mask, assigned =>
    let entries := candidates.map fun v => (v, score mask (extendLocatorFamily selected v assigned))
    let v := ((entries.argmax Prod.snd).map Prod.fst).getD fallback
    let result := chooseLocatorColumnsWithTrace candidates fallback score mask
      (extendLocatorFamily selected v assigned)
    ((v :: result.1.1, result.1.2), entries.length :: result.2)



/-- Read the selected columns in chronological order into the two restrictions
for each locator. The stored restriction lists have reverse chronological order. -/
def replayLocatorColumns {I U V : Type*} (mask : List (I → Bool × Bool))
    (columns : List (U × V)) (assigned : I → List U × List V) :
    I → List U × List V :=
  (mask.zip columns).foldl (fun state (selected, v) => extendLocatorFamily selected v state) assigned


omit [Fintype U] [Fintype V] in
theorem replayLocatorColumns_indexed {J : Type*} (indices : List J)
    (selected : J → I → Bool × Bool) (column : J → U × V)
    (assigned : I → List U × List V) (i : I) :
    replayLocatorColumns (indices.map selected) (indices.map column) assigned i =
      ((((indices.filter fun j => (selected j i).1).reverse).map fun j => (column j).1) ++
        (assigned i).1,
       (((indices.filter fun j => (selected j i).2).reverse).map fun j => (column j).2) ++
        (assigned i).2) := by
  induction indices generalizing assigned with
  | nil => rfl
  | cons j indices ih =>
    change replayLocatorColumns (indices.map selected) (indices.map column)
      (extendLocatorFamily (selected j) (column j) assigned) i = _
    rw [ih]
    cases hl : (selected j i).1 <;> cases hr : (selected j i).2 <;>
      simp [extendLocatorFamily, hl, hr]

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumns_length {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumns candidates fallback score mask assigned).1.length = mask.length := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih => simp [chooseLocatorColumns, ih]

omit [Fintype U] [Fintype V] in
theorem chooseLocatorColumns_replay {S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    (chooseLocatorColumns candidates fallback score mask assigned).2 =
      replayLocatorColumns mask (chooseLocatorColumns candidates fallback score mask assigned).1 assigned := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    simpa only [chooseLocatorColumns, replayLocatorColumns, List.zip_cons_cons, List.foldl_cons]
      using ih (extendLocatorFamily selected
        (bestColumn candidates fallback (fun v => score mask (extendLocatorFamily selected v assigned)))
        assigned)


theorem chooseLocatorColumns_preserves (family : Finset I) (terminal : List U → List V → ℚ)
    (candidates : List (U × V)) (fallback : U × V) (complete : ∀ v, v ∈ candidates)
    (score : List (I → Bool × Bool) → (I → List U × List V) → ℚ)
    (correct : ∀ mask assigned, score mask assigned = locatorFamilyExpectation family terminal mask assigned)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyExpectation family terminal mask assigned ≤
      ∑ i ∈ family, terminal
        ((chooseLocatorColumns candidates fallback score mask assigned).2 i).1
        ((chooseLocatorColumns candidates fallback score mask assigned).2 i).2 := by
  let _ : Nonempty (U × V) := ⟨fallback⟩
  have hcard : (0 : ℚ) < Fintype.card (U × V) := by exact_mod_cast Fintype.card_pos
  have hne : candidates ≠ [] := fun he => by simpa [he] using complete fallback
  induction mask generalizing assigned with
  | nil => simp [locatorFamilyExpectation, pairedColumnExpectation, chooseLocatorColumns]
  | cons selected mask ih =>
    let value (v : U × V) := score mask (extendLocatorFamily selected v assigned)
    let column := bestColumn candidates fallback value
    have hmax := (bestColumn_spec candidates fallback value hne).2
    rw [locatorFamilyExpectation_step]
    refine le_trans ?_ (ih (extendLocatorFamily selected column assigned))
    simp only [← correct]
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ _v : U × V, value column := Finset.sum_le_sum fun v _ => hmax v (complete v)
      _ = _ := by simp [value, mul_comm]

/-- Sum the factored completion scores, using one independence test per side
of each locator. -/
def locatorFamilyScore (family : Finset I) (q leftDim rightDim : ℕ)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) : ℚ :=
  ∑ i ∈ family,
    independentScore q leftDim (Fintype.card U) (assigned i).1.length
      ((mask.map fun m => (m i).1).count true) (leftTest (assigned i).1) *
    independentScore q rightDim (Fintype.card V) (assigned i).2.length
      ((mask.map fun m => (m i).2).count true) (rightTest (assigned i).2)

variable {K : Type*} [DivisionRing K] [Fintype K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

open Classical in
theorem locatorFamilyScore_correct (family : Finset I)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (leftCorrect : ∀ cols, leftTest cols = true ↔ LinearIndependent K cols.get)
    (rightCorrect : ∀ cols, rightTest cols = true ↔ LinearIndependent K cols.get)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    locatorFamilyScore family (Fintype.card K) (Module.finrank K U) (Module.finrank K V)
      leftTest rightTest mask assigned =
    locatorFamilyExpectation family (fun l r =>
      (if LinearIndependent K l.get then 1 else 0) *
      (if LinearIndependent K r.get then 1 else 0)) mask assigned := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pairedColumnExpectation_mul, List.map_map, List.map_map]
  rw [independentScore_correct _ _ _ (leftCorrect _),
      independentScore_correct _ _ _ (rightCorrect _)]
  rfl

open Classical in
theorem chooseLocatorColumns_goodCount (family : Finset I)
    (candidates : List (U × V)) (fallback : U × V) (complete : ∀ v, v ∈ candidates)
    (leftTest : List U → Bool) (rightTest : List V → Bool)
    (leftCorrect : ∀ cols, leftTest cols = true ↔ LinearIndependent K cols.get)
    (rightCorrect : ∀ cols, rightTest cols = true ↔ LinearIndependent K cols.get)
    (q leftDim rightDim : ℕ) (hq : q = Fintype.card K)
    (hl : leftDim = Module.finrank K U) (hr : rightDim = Module.finrank K V)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V) :
    let score := locatorFamilyScore family q leftDim rightDim leftTest rightTest
    let final := (chooseLocatorColumns candidates fallback score mask assigned).2
    score mask assigned ≤ ((family.filter fun i =>
      LinearIndependent K (final i).1.get ∧ LinearIndependent K (final i).2.get).card : ℚ) := by
  subst q leftDim rightDim
  dsimp only
  rw [locatorFamilyScore_correct family leftTest rightTest leftCorrect rightCorrect]
  refine (chooseLocatorColumns_preserves family _ candidates fallback complete _
    (locatorFamilyScore_correct family leftTest rightTest leftCorrect rightCorrect)
    mask assigned).trans_eq ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

end LocatorFamily

/-- Integer score for comparing candidates at the same selection round. -/
def binaryLocatorFamilyNumerator {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) : ℕ :=
  ∑ i ∈ family,
    let r := (mask.map fun f => (f i).1).count true
    let s := (mask.map fun f => (f i).2).count true
    (independentScoreNumerator 2 m (assigned i).1.length r (binaryIndependent (assigned i).1) *
      independentScoreNumerator 2 k (assigned i).2.length s (binaryIndependent (assigned i).2)) <<<
      ((m+k)*mask.length-(m*r+k*s))

/-- An upper count for the two elimination tests in each locator contribution. -/
def binaryLocatorFamilyEliminationWork {I : Type*} {m k : ℕ} (family : Finset I)
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) : ℕ :=
  ∑ i ∈ family, ((binaryIndependentWithWork (assigned i).1).2 +
    (binaryIndependentWithWork (assigned i).2).2)




/-- Charge both elimination tests for each candidate, then continue with
the column chosen by the integer scorer. -/
def binaryLocatorEliminationWork {I : Type*} {m k : ℕ} (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2))) :
    List (I → Bool × Bool) → (I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) → ℕ
  | [], _ => 0
  | selected :: mask, assigned =>
    let extend := fun v => extendLocatorFamily selected v assigned
    let v := bestColumn candidates (0, 0) (fun c => binaryLocatorFamilyNumerator m k family mask (extend c))
    binaryLocatorEliminationWork family candidates mask (extend v) +
      (candidates.map fun c => binaryLocatorFamilyEliminationWork family (extend c)).sum


/-- All candidates at a round share a dyadic denominator, with a bounded numerator. -/
theorem binaryLocatorFamilyScore_dyadic {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    let E := (m+k)*mask.length
    let numerator := binaryLocatorFamilyNumerator m k family mask assigned
    numerator ≤ family.card * 2^E ∧
      locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask assigned =
        (numerator : ℚ) / 2^E := by
  simp only [binaryLocatorFamilyNumerator, Nat.shiftLeft_eq]
  let E := (m+k)*mask.length
  let r (i : I) := ((mask.map fun f => (f i).1).count true)
  let s (i : I) := ((mask.map fun f => (f i).2).count true)
  let a (i : I) := independentScoreNumerator 2 m (assigned i).1.length (r i) (binaryIndependent (assigned i).1)
  let b (i : I) := independentScoreNumerator 2 k (assigned i).2.length (s i) (binaryIndependent (assigned i).2)
  let num (i : I) := a i * b i * 2^(E-(m*r i+k*s i))
  have hE (i : I) : m*r i+k*s i ≤ E := by
    have hleft : r i ≤ mask.length := by simpa [r] using List.count_le_length (a := true) (l := mask.map fun f => (f i).1)
    have hright : s i ≤ mask.length := by simpa [s] using List.count_le_length (a := true) (l := mask.map fun f => (f i).2)
    unfold E
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hleft) (Nat.mul_le_mul_left _ hright)
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ family, num i) ≤ family.card * 2^E
    calc
      _ ≤ ∑ _i ∈ family, 2^E := by
        apply Finset.sum_le_sum
        intro i _
        have ha : a i ≤ 2^(m*r i) := independentScoreNumerator_le _ _ _ _ _
        have hb : b i ≤ 2^(k*s i) := independentScoreNumerator_le _ _ _ _ _
        calc
          num i ≤ (2^(m*r i)*2^(k*s i))*2^(E-(m*r i+k*s i)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
          _ = 2^E := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le (hE i)]
      _ = _ := by simp [E]
  · change locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask assigned =
      (↑(∑ i ∈ family, num i) : ℚ) / 2^E
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact independentScore_binary_product m k _ _ (r i) (s i) E _ _ (hE i)

theorem binaryLocatorFamilyNumerator_le_iff {I : Type*} (m k : ℕ) (family : Finset I)
    (mask : List (I → Bool × Bool))
    (a b : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    binaryLocatorFamilyNumerator m k family mask a ≤ binaryLocatorFamilyNumerator m k family mask b ↔
      locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask a ≤
        locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask b := by
  rw [(binaryLocatorFamilyScore_dyadic m k family mask a).2,
    (binaryLocatorFamilyScore_dyadic m k family mask b).2,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem chooseLocatorColumns_binaryNumerator {I : Type*} (m k : ℕ) (family : Finset I)
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (mask : List (I → Bool × Bool))
    (assigned : I → List (Fin m → ZMod 2) × List (Fin k → ZMod 2)) :
    chooseLocatorColumns candidates (0, 0) (binaryLocatorFamilyNumerator m k family) mask assigned =
      chooseLocatorColumns candidates (0, 0)
        (locatorFamilyScore family 2 m k binaryIndependent binaryIndependent) mask assigned := by
  induction mask generalizing assigned with
  | nil => rfl
  | cons selected mask ih =>
    have hbest := bestColumn_congr_order candidates (0, 0)
      (fun v => binaryLocatorFamilyNumerator m k family mask (extendLocatorFamily selected v assigned))
      (fun v => locatorFamilyScore family 2 m k binaryIndependent binaryIndependent mask
        (extendLocatorFamily selected v assigned)) (by
        intro a b
        simpa only [not_le] using
          (binaryLocatorFamilyNumerator_le_iff m k family mask
            (extendLocatorFamily selected b assigned) (extendLocatorFamily selected a assigned)).not)
    simp only [chooseLocatorColumns, hbest, ih]

/-- Every ambient position contributes to the left restriction or its complement. -/
def binaryLocatorMasks {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) :
    List (I → Bool × Bool) :=
  (List.finRange n).map fun j i => (decide (j ∈ subset i), decide (j ∈ (subset i)ᶜ))

theorem binaryLocatorMasks_counts {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) (i : I) :
    ((binaryLocatorMasks subset).map fun f => (f i).1).count true = (subset i).card ∧
    ((binaryLocatorMasks subset).map fun f => (f i).2).count true = ((subset i)ᶜ).card := by
  constructor
  · simpa [binaryLocatorMasks, List.count, List.countP_eq_length_filter, retainedIndices,
      List.filter_map, Function.comp_def] using retainedIndices_length (subset i)
  · simpa [binaryLocatorMasks, List.count, List.countP_eq_length_filter, retainedIndices,
      List.filter_map, Function.comp_def] using retainedIndices_length (subset i)ᶜ


private theorem binaryInitialScore_lower (d : ℕ) :
    (9/32 : ℚ) ≤ independentScore 2 d (2^d) 0 d true := by
  have hcard : Nat.card (Matrix (Fin d) (Fin d) (ZMod 2))ˣ =
      ∏ i ∈ Finset.range d, (2^d - 2^i) := by
    rw [Matrix.card_GL_field, ZMod.card]
    exact Fin.prod_univ_eq_prod_range (fun i => 2^d - 2^i) d
  have hprob := binaryBasisProbability_lower d
  rw [← binaryMatrix_invertible_fraction, hcard] at hprob
  apply Rat.cast_le (K := ℝ) |>.mp
  change ((9/32 : ℚ) : ℝ) ≤ _
  push_cast
  exact (show (9/32 : ℝ) ≤ (independentScore 2 d (2^d) 0 d true : ℝ) by
    simpa [independentScore, independentScoreNumerator] using hprob)


private abbrev BinaryLocator (m k : ℕ) :=
  {s : Finset (Fin (m+k)) // s.card = m}

/-- The concrete encoder orders the selected positions and their complement
by the same reverse enumeration used by the selector. -/
def binaryLocatorIndex (m k : ℕ) (s : BinaryLocator m k) :
    Fin m ⊕ Fin k ≃ Fin (m+k) := by
  have hl : (retainedIndices s.val).length = m := (retainedIndices_length _).trans s.property
  have hr : (retainedIndices s.valᶜ).length = k := (retainedIndices_length _).trans (by
    simp [Finset.card_compl, s.property])
  let left := (Fin.castOrderIso hl.symm).toEquiv.trans (retainedIndexEquiv s.val)
  let right := (Fin.castOrderIso hr.symm).toEquiv.trans (retainedIndexEquiv s.valᶜ)
  let complement : (s.valᶜ : Finset (Fin (m+k))) ≃ {j : Fin (m+k) // j ∉ s.val} :=
    Equiv.subtypeEquivRight (fun j => Finset.mem_compl)
  exact (Equiv.sumCongr left (right.trans complement)).trans (Equiv.sumCompl (· ∈ s.val))

theorem binaryLocatorIndex_left (m k : ℕ) (s : BinaryLocator m k) (j : Fin m) :
    binaryLocatorIndex m k s (.inl j) ∈ s.val := by
  exact Subtype.property (p := fun j : Fin (m+k) => j ∈ s.val) _

theorem binaryLocatorIndex_right (m k : ℕ) (s : BinaryLocator m k) (j : Fin k) :
    binaryLocatorIndex m k s (.inr j) ∉ s.val := by
  exact Subtype.property (p := fun j : Fin (m+k) => j ∉ s.val) _



/-- Assemble the greedy output columns into the two rectangular encoder matrices. -/
def chooseBinaryLocatorMatrices (m k : ℕ) (family : Finset (BinaryLocator m k))
    (candidates : List ((Fin m → ZMod 2) × (Fin k → ZMod 2))) :
    Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2) :=
  let mask := binaryLocatorMasks (fun s : BinaryLocator m k => s.val)
  let score := binaryLocatorFamilyNumerator m k family
  let chosen := (chooseLocatorColumns candidates (0, 0) score mask (fun _ => ([], []))).1
  have hlen : chosen.length = m+k := by
    rw [chooseLocatorColumns_length]
    simp [mask, binaryLocatorMasks]
  let get := fun j : Fin (m+k) => chosen.get (Fin.cast hlen.symm j)
  (fun i j => (get j).1 i, fun i j => (get j).2 i)


/-- Enumerate binary column vectors by their leading coordinate. -/
def binaryColumnCandidates : (d : ℕ) → List (Fin d → ZMod 2)
  | 0 => [0]
  | d+1 =>
    let tail := binaryColumnCandidates d
    (tail.map (Fin.cons 0)) ++ (tail.map (Fin.cons 1))


theorem mem_binaryColumnCandidates (d : ℕ) (v : Fin d → ZMod 2) :
    v ∈ binaryColumnCandidates d := by
  induction d with
  | zero =>
    simp only [binaryColumnCandidates, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ d ih =>
    have htail := ih (Fin.tail v)
    have hbit : v 0 = 0 ∨ v 0 = 1 := by
      generalize v 0 = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [← Fin.cons_self_tail v]
    rcases hbit with h | h <;> rw [h]
    · exact List.mem_append_left _ (List.mem_map_of_mem htail)
    · exact List.mem_append_right _ (List.mem_map_of_mem htail)

/-- Select only the left matrix, with a singleton alphabet and empty mask
on the unused side. -/
def singleBinaryLocatorColumns {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) :
    List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) ×
      (I → List (Fin d → ZMod 2) × List (Fin 0 → ZMod 2)) :=
  chooseLocatorColumns ((binaryColumnCandidates d).map fun v => (v, 0)) (0, 0)
    (binaryLocatorFamilyNumerator d 0 family)
    (mask.map fun m i => (m i, false)) (fun _ => ([], []))

open Classical in
theorem singleBinaryLocatorColumns_goodCount {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) (hsize : ∀ i ∈ family, (mask.map fun m => m i).count true = d) :
    let result := singleBinaryLocatorColumns d family mask
    (9/32 : ℚ)*family.card ≤ ((family.filter fun i =>
      LinearIndependent (ZMod 2) (result.2 i).1.get).card : ℚ) := by
  let candidates : List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) :=
    (binaryColumnCandidates d).map fun v => (v, 0)
  let paired := mask.map fun m i => (m i, false)
  have hcomplete (v : (Fin d → ZMod 2) × (Fin 0 → ZMod 2)) : v ∈ candidates := by
    exact List.mem_map.mpr ⟨v.1, mem_binaryColumnCandidates d v.1,
      Prod.ext rfl (Subsingleton.elim _ _)⟩
  have h := chooseLocatorColumns_goodCount family candidates (0, 0) hcomplete
    binaryIndependent binaryIndependent binaryIndependent_correct binaryIndependent_correct
    2 d 0 (by simp) (by simp [Module.finrank_fintype_fun_eq_card])
    (by simp [Module.finrank_fintype_fun_eq_card]) paired (fun _ => ([], []))
  dsimp only at h
  have hstart : (9/32 : ℚ)*family.card ≤
      locatorFamilyScore family 2 d 0 (binaryIndependent (d := d)) (binaryIndependent (d := 0)) paired
        (fun _ => ([], [])) := by
    unfold locatorFamilyScore
    rw [show (9/32 : ℚ)*family.card = ∑ _i ∈ family, (9/32 : ℚ) by simp [mul_comm]]
    apply Finset.sum_le_sum
    intro i hi
    simp only [paired, List.map_map, Function.comp_def, hsize i hi, List.length_nil,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, binaryIndependent]
    have hz : (mask.map fun _ => false).count true = 0 := by simp [List.count_replicate]
    rw [hz]
    simpa [independentScore, independentScoreNumerator] using binaryInitialScore_lower d
  have he := chooseLocatorColumns_binaryNumerator d 0 family candidates paired (fun _ => ([], []))
  change (9/32 : ℚ)*family.card ≤ ((family.filter fun i =>
    LinearIndependent (ZMod 2)
      ((chooseLocatorColumns candidates (0, 0) (binaryLocatorFamilyNumerator d 0 family)
        paired (fun _ => ([], []))).2 i).1.get).card : ℚ)
  rw [he]
  refine (hstart.trans h).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm, hl, _⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm, hl⟩

theorem singleBinaryLocatorColumns_length {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) :
    (singleBinaryLocatorColumns d family mask).1.length = mask.length := by
  unfold singleBinaryLocatorColumns
  rw [chooseLocatorColumns_length, List.length_map]


/-- Charge the elimination work of a single pass with a singleton unused factor. -/
def singleBinaryLocatorEliminationWork {I : Type*} (d : ℕ) (family : Finset I)
    (mask : List (I → Bool)) : ℕ :=
  binaryLocatorEliminationWork family ((binaryColumnCandidates d).map fun v =>
    (v, (0 : Fin 0 → ZMod 2))) (mask.map fun f i => (f i, false)) (fun _ => ([], []))


private def singleBinaryMask {I : Type*} {n : ℕ} (subset : I → Finset (Fin n)) :
    List (I → Bool) :=
  (List.finRange n).map fun j i => decide (j ∈ subset i)

def singleBinaryLocatorMatrix {I : Type*} {n : ℕ} (d : ℕ) (family : Finset I)
    (subset : I → Finset (Fin n)) : Matrix (Fin d) (Fin n) (ZMod 2) :=
  let cols := (singleBinaryLocatorColumns d family (singleBinaryMask subset)).1
  have hlen : cols.length = n := by rw [singleBinaryLocatorColumns_length]; simp [singleBinaryMask]
  fun i j => (cols.get (Fin.cast hlen.symm j)).1 i

open Classical in
theorem singleBinaryLocatorMatrix_goodCount {I : Type*} {n : ℕ} (d : ℕ) (family : Finset I)
    (subset : I → Finset (Fin n)) (hsize : ∀ i ∈ family, (subset i).card = d) :
    let M := singleBinaryLocatorMatrix d family subset
    (9/32 : ℚ)*family.card ≤ ((family.filter fun i => LinearIndependent (ZMod 2)
      ((retainedIndices (subset i)).map M.col).get).card : ℚ) := by
  let mask := singleBinaryMask subset
  let res := singleBinaryLocatorColumns d family mask
  let M := singleBinaryLocatorMatrix d family subset
  have hlen : res.1.length = n := (singleBinaryLocatorColumns_length d family mask).trans (by
    simp [mask, singleBinaryMask])
  let col := fun j : Fin n => res.1.get (Fin.cast hlen.symm j)
  have hcols : List.ofFn col = res.1 := by
    apply List.ext_get
    · simpa using hlen.symm
    · intro i hi hj
      rw [List.get_ofFn]
      rfl
  have hstate (i : I) : (res.2 i).1 = (retainedIndices (subset i)).map M.col := by
    have hreplay : res.2 = replayLocatorColumns (mask.map fun f i => (f i, false)) res.1
        (fun _ => ([], [])) := by
      unfold res singleBinaryLocatorColumns
      exact chooseLocatorColumns_replay _ _ _ _ _
    rw [hreplay, ← hcols, List.ofFn_eq_map]
    simp only [mask, singleBinaryMask, List.map_map]
    rw [replayLocatorColumns_indexed]
    simp [retainedIndices]
    intro j _
    rfl
  have hdensity := singleBinaryLocatorColumns_goodCount d family mask (fun i hi => by
    simpa only [binaryLocatorMasks, mask, singleBinaryMask, List.map_map, Function.comp_def, Prod.fst]
      using (binaryLocatorMasks_counts subset i).1.trans (hsize i hi))
  dsimp only at hdensity ⊢
  refine hdensity.trans_eq ?_
  apply congrArg (fun s : Finset I => (s.card : ℚ))
  apply Finset.filter_congr
  intro i _
  exact Eq.to_iff (congrArg (fun xs : List (Fin d → ZMod 2) =>
    LinearIndependent (ZMod 2) xs.get) (hstate i))

/-- Size of the binary Hamming ball used for the translation radius. -/
def binaryBallVolume (n cap : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n → ZMod 2 => binaryWeight v ≤ cap).card

/-- Binary vectors are represented uniquely by their support sets. -/
def binarySupportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun j => x j ≠ 0
  invFun s j := if j ∈ s then 1 else 0
  left_inv x := by
    funext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x j = z
    fin_cases z
    · change (if (0 : ZMod 2) ≠ 0 then 1 else 0) = (0 : ZMod 2)
      simp
    · change (if (1 : ZMod 2) ≠ 0 then 1 else 0) = (1 : ZMod 2)
      simp
  right_inv s := by
    ext j
    by_cases h : j ∈ s <;> simp [h]

theorem binaryBallVolume_eq_sum_choose (n cap : ℕ) :
    binaryBallVolume n cap = ∑ j ∈ Finset.range (cap+1), n.choose j := by
  let sets := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ cap)
  have hm : ((Finset.univ.filter fun v => binaryWeight v ≤ cap).map
      (binarySupportEquiv n).toEmbedding) = sets := by
    ext s
    obtain ⟨v,rfl⟩ := (binarySupportEquiv n).surjective s
    simp [sets, binaryWeight, binarySupportEquiv]
  have hcard : binaryBallVolume n cap = sets.card := by
    rw [← hm, Finset.card_map]
    rfl
  rw [hcard, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (cap+1)) (fun s hs => by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (sets.filter fun s => s.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp [sets, Finset.mem_powersetCard, and_iff_right_of_imp (fun h : s.card = j => h ▸ hle)]
  rw [he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem binaryBallVolume_pos (n cap : ℕ) : 0 < binaryBallVolume n cap := by
  apply Finset.card_pos.mpr
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [binaryWeight]



/-- Below half weight, the largest binomial coefficient controls the
whole ball up to its number of shells. -/
theorem binaryBallVolume_entropy_upper (n cap : ℕ) (hcap : cap ≤ n / 2) :
    (binaryBallVolume n cap : ℝ) ≤ ((cap : ℝ)+1) * Real.exp (selectionEntropy n cap) := by
  rw [binaryBallVolume_eq_sum_choose]
  have hmono (c : ℕ) (hc : c ≤ n / 2) (j : ℕ) (hj : j ≤ c) :
      n.choose j ≤ n.choose c := by
    induction c with
    | zero => rw [Nat.eq_zero_of_le_zero hj]
    | succ c ih =>
      by_cases he : j = c+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hsum : (∑ j ∈ Finset.range (cap+1), n.choose j) ≤ (cap+1)*n.choose cap := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (cap+1), n.choose cap :=
        Finset.sum_le_sum fun j hj => hmono cap hcap j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp
  have hchoose : (n.choose cap : ℝ) ≤
      Real.exp (selectionEntropy n cap) := by
    have hpos : (0 : ℝ) < n.choose cap := by exact_mod_cast Nat.choose_pos (by omega)
    have hel := (log_choose_entropy_bounds n cap (by omega)).2
    simpa only [Real.exp_log hpos, selectionEntropy] using Real.exp_le_exp.mpr hel
  exact (by exact_mod_cast hsum :
    ((∑ j ∈ Finset.range (cap+1), n.choose j : ℕ) : ℝ) ≤
      ((cap : ℝ)+1) * n.choose cap).trans (mul_le_mul_of_nonneg_left hchoose (by positivity))



/-- Construct the shared binary translation list for all requests of one shape. -/
def binaryTranslationCover {Q : Type*} (n cap requestBits : ℕ) (requests : Finset Q)
    (accept : Q → (Fin n → ZMod 2) → Bool) : List (Fin n → ZMod 2) :=
  translationCover (binaryColumnCandidates n) 0 accept
    (translationCoverRounds (2^n) (binaryBallVolume n cap) requestBits) requests



/-- Assign each request to one shift in the shared list, breaking ties by position. -/
def routeTranslation {T Q : Type*} (shifts : List T) (accept : Q → T → Bool) (q : Q) :
    Option ℕ :=
  shifts.findIdx? (accept q)

/-- Evaluate the first accepted shift and accumulate the work of the
tests actually performed, including those that fail. -/
def routeTranslationWithWork {T : Type*} (test : T → Bool × ℕ) : List T → Option ℕ × ℕ
  | [] => (none, 0)
  | t :: ts =>
    let tested := test t
    if tested.1 then (some 0, tested.2)
    else
      let next := routeTranslationWithWork test ts
      (next.1.map (· + 1), tested.2 + next.2)

theorem routeTranslationWithWork_spec {T : Type*} (test : T → Bool × ℕ) (shifts : List T)
    (bound : ℕ) (hbound : ∀ t ∈ shifts, (test t).2 ≤ bound) :
    (routeTranslationWithWork test shifts).1 = shifts.findIdx? (fun t => (test t).1) ∧
      (routeTranslationWithWork test shifts).2 ≤ shifts.length * bound := by
  induction shifts with
  | nil => simp [routeTranslationWithWork]
  | cons t ts ih =>
    obtain ⟨hresult, hwork⟩ := ih (fun u hu => hbound u (List.mem_cons_of_mem t hu))
    have ht := hbound t List.mem_cons_self
    rw [routeTranslationWithWork, List.findIdx?_cons]
    dsimp only
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> simp only [hresult, true_and]
    · omega
    · omega

/-- Reading only the assigned pair of translation positions preserves each
middle contribution when the translated products are summed. -/
theorem sum_routedTranslationPair {T U Q R : Type*} [AddCommMonoid R]
    (left : List T) (right : List U) (acceptL : Q → T → Bool) (acceptR : Q → U → Bool)
    (requests : Finset Q) (value : Q → R)
    (hL : ∀ q ∈ requests, ∃ t ∈ left, acceptL q t = true)
    (hR : ∀ q ∈ requests, ∃ t ∈ right, acceptR q t = true) :
    (∑ i : Fin left.length, ∑ j : Fin right.length, ∑ q ∈ requests,
      if routeTranslation left acceptL q = some i.val ∧ routeTranslation right acceptR q = some j.val
      then value q else 0) = ∑ q ∈ requests, value q := by
  classical
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin right.length))) (t := requests)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hl := List.findIdx?_eq_some_of_exists (by
    obtain ⟨t, ht, ha⟩ := hL q hq
    exact ⟨t, ht, ha⟩ : ∃ t, t ∈ left ∧ acceptL q t)
  have hr := List.findIdx?_eq_some_of_exists (by
    obtain ⟨t, ht, ha⟩ := hR q hq
    exact ⟨t, ht, ha⟩ : ∃ t, t ∈ right ∧ acceptR q t)
  let i₀ : Fin left.length := ⟨_, (List.findIdx?_eq_some_iff_findIdx_eq.mp hl).1⟩
  let j₀ : Fin right.length := ⟨_, (List.findIdx?_eq_some_iff_findIdx_eq.mp hr).1⟩
  change (∑ i : Fin left.length, ∑ j : Fin right.length,
    if routeTranslation left acceptL q = some i.val ∧ routeTranslation right acceptR q = some j.val
    then value q else 0) = value q
  simp only [routeTranslation, hl, hr, Option.some.injEq]
  change (∑ i : Fin left.length, ∑ j : Fin right.length,
    if i₀.val = i.val ∧ j₀.val = j.val then value q else 0) = value q
  simp [Fin.val_inj, ite_and]



/-- The complete ambient alphabet for the two encoder matrices. -/
def binaryColumnPairCandidates (m k : ℕ) :
    List ((Fin m → ZMod 2) × (Fin k → ZMod 2)) :=
  (binaryColumnCandidates m).product (binaryColumnCandidates k)





/-- Select the left encoder, then select the right encoder on the locators
retained by the left pass. -/
def deterministicBinaryLocatorMatrices (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2) :=
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  let right := singleBinaryLocatorMatrix k survivors (fun s => s.valᶜ)
  (left, right)

open Classical in
theorem deterministicBinaryLocatorMatrices_goodCount (m k : ℕ)
    (family : Finset (BinaryLocator m k)) :
    let matrices := deterministicBinaryLocatorMatrices m k family
    (81/1024 : ℚ) * family.card ≤ ((family.filter fun s =>
      goodRestriction (locatorColumns m k s) matrices.1 &&
        goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2).card : ℚ) := by
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  let right := singleBinaryLocatorMatrix k survivors (fun s => s.valᶜ)
  let good := survivors.filter fun s => LinearIndependent (ZMod 2)
    ((retainedIndices s.valᶜ).map right.col).get
  have hleft : (9/32 : ℚ)*family.card ≤ survivors.card := by
    simpa only [survivors, binaryIndependent_correct] using
      singleBinaryLocatorMatrix_goodCount m family Subtype.val (fun s _ => s.property)
  have hright : (9/32 : ℚ)*survivors.card ≤ good.card :=
    singleBinaryLocatorMatrix_goodCount k survivors (fun s => s.valᶜ) (fun s _ => by
      simp [Finset.card_compl, s.property])
  have hdensity : (81/1024 : ℚ)*family.card ≤ good.card := by
    calc
      _ = (9/32 : ℚ)*((9/32 : ℚ)*family.card) := by ring
      _ ≤ (9/32 : ℚ)*survivors.card := mul_le_mul_of_nonneg_left hleft (by norm_num)
      _ ≤ _ := hright
  refine hdensity.trans_eq ?_
  apply congrArg (fun s : Finset (BinaryLocator m k) => (s.card : ℚ))
  change good = family.filter (fun s =>
    (goodRestriction (locatorColumns m k s) left &&
      goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) right) = true)
  unfold good survivors
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro s _
  simp only [Bool.and_eq_true, binaryIndependent_correct]
  rw [goodRestriction_iff_retainedIndices s.val _ (locatorColumns_selected m k s)
    (locatorColumns_complement m k s)]
  rw [goodRestriction_iff_retainedIndices s.valᶜ _]
  · intro j
    simpa using locatorColumns_complement m k s j
  · intro j
    simpa using locatorColumns_selected m k s j

def twoPassBinaryLocatorEliminationWork (m k : ℕ) (family : Finset (BinaryLocator m k)) : ℕ :=
  let left := singleBinaryLocatorMatrix m family Subtype.val
  let survivors := family.filter fun s =>
    binaryIndependent ((retainedIndices s.val).map left.col) = true
  singleBinaryLocatorEliminationWork m family (singleBinaryMask Subtype.val) +
    singleBinaryLocatorEliminationWork k survivors (singleBinaryMask fun s => s.valᶜ)


abbrev BinaryLocatorMatrixPair (m k : ℕ) :=
  Matrix (Fin m) (Fin (m+k)) (ZMod 2) × Matrix (Fin k) (Fin (m+k)) (ZMod 2)

def binaryLocatorGood {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) : Bool :=
  binaryIndependent ((retainedIndices s.val).map matrices.1.col) &&
    binaryIndependent ((retainedIndices s.valᶜ).map matrices.2.col)

theorem binaryLocatorGood_iff_index {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) (e : Fin m ⊕ Fin k ≃ Fin (m+k))
    (hl : ∀ j, e (.inl j) ∈ s.val) (hr : ∀ j, e (.inr j) ∉ s.val) :
    binaryLocatorGood matrices s = true ↔
    (goodRestriction e matrices.1 &&
      goodRestriction ((Equiv.sumComm _ _).trans e) matrices.2) = true := by
  simp only [binaryLocatorGood, Bool.and_eq_true, binaryIndependent_correct]
  rw [goodRestriction_iff_retainedIndices s.val _ hl hr]
  rw [goodRestriction_iff_retainedIndices s.valᶜ _]
  · intro j
    simpa using hr j
  · intro j
    simpa using hl j

theorem binaryLocatorGood_iff {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (s : BinaryLocator m k) : binaryLocatorGood matrices s = true ↔
    (goodRestriction (locatorColumns m k s) matrices.1 &&
      goodRestriction ((Equiv.sumComm _ _).trans (locatorColumns m k s)) matrices.2) = true :=
  binaryLocatorGood_iff_index matrices s _ (locatorColumns_selected m k s)
    (locatorColumns_complement m k s)

/-- Keep only the locators whose two retained lists do not both pass elimination. -/
def binaryLocatorResidual (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    Finset (BinaryLocator m k) :=
  family.filter fun s => !binaryLocatorGood (deterministicBinaryLocatorMatrices m k family) s




/-- Build the matrix pairs for the covering rounds. Each pair is reused to
compute the family passed to the next round. -/
def binaryLocatorCover (m k : ℕ) :
    ℕ → Finset (BinaryLocator m k) → List (BinaryLocatorMatrixPair m k)
  | 0, _ => []
  | rounds+1, family =>
    let matrices := deterministicBinaryLocatorMatrices m k family
    let residual := family.filter fun s => !binaryLocatorGood matrices s
    matrices :: binaryLocatorCover m k rounds residual





/-- Pick the first usable encoder pair for a locator. -/
def routeBinaryLocator {m k : ℕ} (pairs : List (BinaryLocatorMatrixPair m k))
    (s : BinaryLocator m k) : Option (BinaryLocatorMatrixPair m k) :=
  pairs.find? (fun pair => binaryLocatorGood pair s)



/-- A complete cover with a round count determined by the ambient dimension. -/
def completeBinaryLocatorCover (m k : ℕ) (family : Finset (BinaryLocator m k)) :
    List (BinaryLocatorMatrixPair m k) :=
  binaryLocatorCover m k (16*(m+k+1)) family


/-- Record the route as a position in the precomputed cover. -/
def routeBinaryLocatorIndex {m k : ℕ} (pairs : List (BinaryLocatorMatrixPair m k))
    (s : BinaryLocator m k) : Option ℕ :=
  pairs.findIdx? fun pair => binaryLocatorGood pair s


/-- A block route stores one local cover index per block. -/
abbrev BinaryBlockRoute {I : Type*} (m k : I → ℕ)
    (families : ∀ i, Finset (BinaryLocator (m i) (k i))) :=
  ∀ i, Fin (completeBinaryLocatorCover (m i) (k i) (families i)).length




/-- Pick a local pair from each precomputed cover. Outside the covered family,
the missing local pair is represented by a zero block. -/
def routedBinaryBlocks {I : Type*} (m k : I → ℕ)
    (covers : ∀ i, List (BinaryLocatorMatrixPair (m i) (k i)))
    (sites : ∀ i, BinaryLocator (m i) (k i)) (i : I) :
    BinaryLocatorMatrixPair (m i) (k i) :=
  (routeBinaryLocator (covers i) (sites i)).getD (0, 0)




/-- Total locator incidences across the families processed by the cover. -/
def binaryLocatorCoverVolume (m k : ℕ) : ℕ → Finset (BinaryLocator m k) → ℕ
  | 0, _ => 0
  | rounds+1, family =>
    family.card + binaryLocatorCoverVolume m k rounds (binaryLocatorResidual m k family)


/-- Sum the two-pass elimination charge over the residual families of the cover. -/
def binaryLocatorCoverEliminationWork (m k : ℕ) : ℕ → Finset (BinaryLocator m k) → ℕ
  | 0, _ => 0
  | rounds+1, family =>
    twoPassBinaryLocatorEliminationWork m k family +
      binaryLocatorCoverEliminationWork m k rounds (binaryLocatorResidual m k family)


/-- Add to the assigned columns one column at a time using an exact score evaluator. -/
def chooseColumns {V : Type*} (candidates : List V) (fallback : V)
    (potential : ℕ → List V → ℚ) : ℕ → List V → List V
  | 0, assigned => assigned
  | n+1, assigned =>
    let v := bestColumn candidates fallback (fun v => potential n (v :: assigned))
    chooseColumns candidates fallback potential n (v :: assigned)




end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Replace the chosen prime by the last live entry and return the new length.
The order of the remaining pool is immaterial to the argmin specification. -/
def primeEraseBody : Stmt :=
  .store (v 0 +' v 1) (M (v 0 +' v 2)) ;;
  .set 0 (v 2)

theorem primeErase_meets {lim : Limits} {P : Program} {d entry base chosen last : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word) :
    Meets lim P entry d [base, chosen, last] μ 20 fun ret μ' =>
      ret = (last : ℤ) ∧
      (∀ i < last, μ' (base+i) = if i = chosen then (pool last : ℤ) else pool i) ∧
      SameOutside μ μ' base (last+1) := by
  apply Meets.of_body hentry
  have hlast := hpool last (by omega)
  unfold primeEraseBody
  refine Ends.storeToThen (base+chosen) (pool last : ℤ) ?_ ?_ ?_
  · refine Ends.setTo (last : ℤ) ⟨by simp, ?_, ?_⟩ ?_ ?_
    · intro i hi
      change Function.update μ (base+chosen) (pool last : ℤ) (base+i) = _
      by_cases heq : i = chosen
      · subst i
        simp
      · rw [Function.update_of_ne (by omega), if_neg heq]
        exact hpool i (by omega)
    · intro i hi
      change Function.update μ (base+chosen) (pool last : ℤ) i = μ i
      unfold Outside at hi
      rw [Function.update_of_ne (by omega)]
    · light_side
    · light_time
  · light_side [hlast]
  · light_time

/-- Swapping into the deleted slot removes exactly the chosen value from
a pool with distinct entries. -/
theorem primeErase_mem {pool : ℕ → ℕ} {chosen last p : ℕ}
    (hchosen : chosen ≤ last)
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j) :
    (∃ i < last, (if i = chosen then pool last else pool i) = p) ↔
      (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  constructor
  · rintro ⟨i, hi, hp⟩
    split at hp
    · refine ⟨⟨last, le_rfl, hp⟩, fun heq => ?_⟩
      have := hdistinct last le_rfl chosen hchosen (hp.trans heq)
      omega
    · rename_i hne
      exact ⟨⟨i, hi.le, hp⟩, fun heq => hne (hdistinct i hi.le chosen hchosen (hp.trans heq))⟩
  · rintro ⟨⟨i, hi, hp⟩, hne⟩
    have hic : i ≠ chosen := fun h => hne (hp.symm.trans (congrArg pool h))
    by_cases hilast : i = last
    · subst i
      exact ⟨chosen, by omega, by simpa using hp⟩
    · exact ⟨i, by omega, by simpa [hic] using hp⟩

/-- Deletion preserves the distinctness invariant for the next host round. -/
theorem primeErase_distinct {pool : ℕ → ℕ} {chosen last : ℕ}
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j) :
    ∀ i < last, ∀ j < last,
      (if i = chosen then pool last else pool i) =
        (if j = chosen then pool last else pool j) → i = j := by
  intro i hi j hj h
  by_cases hic : i = chosen <;> by_cases hjc : j = chosen
  · exact hic.trans hjc.symm
  · simp only [hic, hjc, ite_true, ite_false] at h
    have := hdistinct last le_rfl j hj.le h
    omega
  · simp only [hic, hjc, ite_true, ite_false] at h
    have := hdistinct i hi.le last le_rfl h
    omega
  · simp only [hic, hjc, ite_false] at h
    exact hdistinct i hi.le j hj.le h

/-- The machine procedure realizes removal on the live set and supplies
the invariant for a subsequent call. Stale cells outside the new live
prefix are excluded by its returned length. -/
theorem primeErase_livePool_meets {lim : Limits} {P : Program} {d entry base chosen last : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word) :
    Meets lim P entry d [base, chosen, last] μ 20 fun ret μ' =>
      ret = (last : ℤ) ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  refine (primeErase_meets hentry hpool hchosen hspace hword hvalue).mono le_rfl ?_
  rintro ret μ' ⟨hret, hread, hframe⟩
  refine ⟨hret, hframe, (fun i => if i = chosen then pool last else pool i), ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = chosen <;> simpa [h] using hread i hi
  · exact primeErase_distinct hdistinct
  · intro p
    exact primeErase_mem hchosen hdistinct

/-- Save the selected prime's contribution before its slot is overwritten.
The caller tracks the shortened pool length. -/
def primeSelectBody (pErase : ℕ) : Stmt :=
  .set 4 (v 3 *' M (v 0 +' v 1)) ;;
  .call pErase [v 0, v 1, v 2] 5 ;;
  .set 0 (v 4)

theorem primeSelect_meets {lim : Limits} {P : Program}
    {d entry pErase base chosen last modulus : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word) (hprime : (pool chosen : ℤ) ≤ lim.word)
    (hprod : (modulus : ℤ) * pool chosen ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [base, chosen, last, modulus] μ 60 fun ret μ' =>
      ret = (modulus : ℤ) * pool chosen ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeSelectBody
  have hchosenval := hpool chosen hchosen
  have hnonneg : (0 : ℤ) ≤ (modulus : ℤ) * pool chosen := by positivity
  refine Ends.setToThen ((modulus : ℤ) * pool chosen) ?_ ?_ ?_
  · refine Ends.callToThen
      (primeErase_livePool_meets (d := d+1) herase hpool hdistinct hchosen hspace hword hvalue)
      ?_ ?_ hdepth ?_
    · rintro ret μ' ⟨rfl, hframe, hlive⟩
      exact Ends.setTo (x := 0) ((modulus : ℤ) * pool chosen)
        ⟨by simp, hframe, hlive⟩ (by light_side) (by light_time)
    · light_side
    · light_time
  · light_side [hchosenval]
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

def SelectorSubsetValid (n k : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i < k, a i < n) ∧ ∀ i j, i < j → j < k → a i < a j

def SelectorSubsetLexLT (k : ℕ) (a b : ℕ → ℕ) : Prop :=
  ∃ j < k, a j < b j ∧ ∀ i < j, a i = b i

def selectorSubsetNext (a : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ :=
  fun j =>
    let i := selectorSubsetPivot a n k k - 1
    if j < i then a j else a i + 1 + (j - i)

theorem SelectorSubsetValid.gap {n k a} (h : SelectorSubsetValid n k a)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) : a i + (j - i) ≤ a j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hprev := ih hi (by omega)
      have hinc := h.2 j (j + 1) (by omega) hj
      omega
    · have : i = j + 1 := by omega
      subst i
      simp

theorem SelectorSubsetValid.cap {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) {j : ℕ} (hj : j < k) : a j ≤ n - k + j := by
  have hlast := h.1 (k - 1) (by omega)
  have hgap := h.gap (i := j) (j := k - 1) (by omega) (by omega)
  omega

theorem SelectorSubsetValid.floor {n k a} (h : SelectorSubsetValid n k a)
    {j : ℕ} (hj : j < k) : j ≤ a j := by
  have hg := h.gap (i := 0) (j := j) (by omega) hj
  omega

theorem selectorSubsetPivot_eq_zero_iff {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) : selectorSubsetPivot a n k k = 0 ↔
      ∀ j < k, a j = n - k + j := by
  obtain ⟨hp, hlast, hsmall⟩ := selectorSubsetPivot_spec a n k k
  constructor
  · intro hz j hj
    have hc := h.cap hkn hj
    by_contra hne
    have hlt : a j < n - k + j := by omega
    have := hlast j hj hlt
    omega
  · intro hmax
    by_contra hne
    have hpos : 0 < selectorSubsetPivot a n k k := by omega
    have he := hmax (selectorSubsetPivot a n k k - 1) (by omega)
    have := hsmall hpos
    omega

theorem selectorSubsetNext_valid {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) (hp : 0 < selectorSubsetPivot a n k k) :
    SelectorSubsetValid n k (selectorSubsetNext a n k) := by
  obtain ⟨hpk, _, hsmall⟩ := selectorSubsetPivot_spec a n k k
  let i := selectorSubsetPivot a n k k - 1
  have hik : i < k := by dsimp [i]; omega
  have hsmall' : a i < n - k + i := hsmall hp
  change SelectorSubsetValid n k (fun j => if j < i then a j else a i + 1 + (j - i))
  constructor
  · intro j hj
    change (if j < i then a j else a i + 1 + (j - i)) < n
    split
    · exact h.1 j hj
    · omega
  · intro j l hjl hl
    by_cases hli : l < i
    · simpa [if_pos hli, if_pos (show j < i by omega)] using h.2 j l hjl hl
    · by_cases hji : j < i
      · have hji' := h.2 j i hji hik
        simp only [if_pos hji, if_neg hli]
        omega
      · simp only [if_neg hji, if_neg hli]
        omega

theorem selectorSubsetNext_lt {n k a}
    (hp : 0 < selectorSubsetPivot a n k k) :
    SelectorSubsetLexLT k a (selectorSubsetNext a n k) := by
  obtain ⟨hpk, _, _⟩ := selectorSubsetPivot_spec a n k k
  let i := selectorSubsetPivot a n k k - 1
  have hik : i < k := by dsimp [i]; omega
  refine ⟨i, hik, ?_, ?_⟩
  · change a i < (if i < i then a i else a i + 1 + (i - i))
    simp
  · intro j hj
    change a j = (if j < i then a j else a i + 1 + (j - i))
    simp [hj]

theorem selectorSubsetNext_immediate {n k a b}
    (hb : SelectorSubsetValid n k b) (hkn : k ≤ n)
    (hp : 0 < selectorSubsetPivot a n k k)
    (hab : SelectorSubsetLexLT k a b) :
    ¬ SelectorSubsetLexLT k b (selectorSubsetNext a n k) := by
  obtain ⟨_, hlast, _⟩ := selectorSubsetPivot_spec a n k k
  obtain ⟨j, hjk, hjlt, hjpre⟩ := hab
  let i := selectorSubsetPivot a n k k - 1
  have hji : j ≤ i := by
    have hc := hb.cap hkn hjk
    have hlt := hlast j hjk (by omega : a j < n - k + j)
    dsimp [i]
    omega
  intro hbn
  obtain ⟨l, hlk, hllt, hlpre⟩ := hbn
  change b l < (if l < i then a l else a i + 1 + (l - i)) at hllt
  change ∀ x < l, b x = (if x < i then a x else a i + 1 + (x - i)) at hlpre
  by_cases hjlt' : j < i
  · by_cases hlj : l < j
    · rw [if_pos (show l < i by omega), ← hjpre l hlj] at hllt
      omega
    · by_cases heq : l = j
      · subst l
        rw [if_pos hjlt'] at hllt
        omega
      · have he := hlpre j (by omega)
        rw [if_pos hjlt'] at he
        omega
  · have heq : j = i := by omega
    by_cases hli : l < i
    · rw [if_pos hli, ← hjpre l (by omega)] at hllt
      omega
    · subst j
      have hgap := hb.gap (i := i) (j := l) (by omega) hlk
      rw [if_neg hli] at hllt
      omega


/-- Increasing, fixed-length subsets, ordered lexicographically by their entries. -/
def SelectorSubset (n k : ℕ) :=
  { a : Lex (Fin k → Fin n) // StrictMono (ofLex a) }
noncomputable instance (n k : ℕ) : LinearOrder (SelectorSubset n k) :=
  inferInstanceAs (LinearOrder { a : Lex (Fin k → Fin n) // StrictMono (ofLex a) })

instance {n k : ℕ} : Finite (SelectorSubset n k) :=
  Finite.of_injective (fun a => ofLex a.val) (fun _ _ h => Subtype.ext (congrArg toLex h))

noncomputable instance {n k : ℕ} : Fintype (SelectorSubset n k) := Fintype.ofFinite _

def SelectorSubset.coords {n k : ℕ} (a : SelectorSubset n k) (i : ℕ) : ℕ :=
  if hi : i < k then (ofLex a.val ⟨i, hi⟩).val else 0

theorem SelectorSubset.coords_valid {n k : ℕ} (a : SelectorSubset n k) :
    SelectorSubsetValid n k a.coords := by
  constructor
  · intro i hi
    simp [coords, hi]
  · intro i j hij hj
    have hi : i < k := hij.trans hj
    simpa [coords, hi, hj] using a.prop (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)

def SelectorSubset.ofCoords {n k : ℕ} {a : ℕ → ℕ} (h : SelectorSubsetValid n k a) :
    SelectorSubset n k :=
  ⟨toLex (fun i => ⟨a i, h.1 i i.isLt⟩), fun i j hij => h.2 i j hij j.isLt⟩

theorem SelectorSubset.ofCoords_coords {n k : ℕ} {a : ℕ → ℕ}
    (h : SelectorSubsetValid n k a) {i : ℕ} (hi : i < k) :
    (ofCoords h).coords i = a i := by simp [coords, hi, ofCoords]

theorem SelectorSubset.lt_iff_coords {n k : ℕ} {a b : SelectorSubset n k} :
    a < b ↔ SelectorSubsetLexLT k a.coords b.coords := by
  change Pi.Lex (· < ·) (· < ·) (ofLex a.val) (ofLex b.val) ↔ _
  constructor
  · rintro ⟨i, hpre, hi⟩
    refine ⟨i.val, i.isLt, ?_, ?_⟩
    · simpa [coords, i.isLt] using hi
    · intro j hj
      have hjk : j < k := hj.trans i.isLt
      simpa [coords, hjk] using congrArg Fin.val (hpre ⟨j, hjk⟩ hj)
  · rintro ⟨i, hik, hi, hpre⟩
    refine ⟨⟨i, hik⟩, ?_, ?_⟩
    · intro j hj
      apply Fin.ext
      simpa [coords, j.isLt] using hpre j.val hj
    · simpa [coords, hik] using hi

def SelectorSubset.embeddingEquiv (n k : ℕ) : SelectorSubset n k ≃ (Fin k ↪o Fin n) where
  toFun a := OrderEmbedding.ofStrictMono (ofLex a.val) a.prop
  invFun a := ⟨toLex a, a.strictMono⟩
  left_inv _ := rfl
  right_inv a := by ext i; rfl

theorem SelectorSubset.card (n k : ℕ) : Fintype.card (SelectorSubset n k) = n.choose k := by
  classical
  refine (Fintype.card_congr ((embeddingEquiv n k).trans Set.powersetCard.ofFinEmbEquiv)).trans ?_
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

noncomputable def SelectorSubset.enumerate (n k : ℕ) :
    Fin (n.choose k) ≃o SelectorSubset n k := by
  classical
  refine ((Finset.univ : Finset (SelectorSubset n k)).orderIsoOfFin (by simp [card])).trans ?_
  exact { toEquiv := ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
          map_rel_iff' := Iff.rfl }


theorem SelectorSubset.initial_rank {n k : ℕ} (hkn : k ≤ n) :
    ((enumerate n k).symm (ofCoords (a := id) (by
      exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩))).val = 0 := by
  let a := ofCoords (a := id) (by
    exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩)
  let r := (enumerate n k).symm a
  change r.val = 0
  by_contra h
  have hz : 0 < n.choose k := by have := r.isLt; omega
  let z : Fin (n.choose k) := ⟨0, hz⟩
  have hza : enumerate n k z < a := by
    rw [← (enumerate n k).apply_symm_apply a]
    exact (enumerate n k).strictMono (show z < r from Nat.pos_of_ne_zero h)
  obtain ⟨j, hj, hlt, _⟩ := lt_iff_coords.mp hza
  have hf := (enumerate n k z).coords_valid.floor hj
  have he : a.coords j = j := ofCoords_coords _ hj
  omega

theorem SelectorSubset.pivot_zero_iff_last {n k : ℕ} (a : SelectorSubset n k)
    (hkn : k ≤ n) :
    selectorSubsetPivot a.coords n k k = 0 ↔
      ((enumerate n k).symm a).val + 1 = n.choose k := by
  let r := (enumerate n k).symm a
  have hr : r.val < n.choose k := r.isLt
  change selectorSubsetPivot a.coords n k k = 0 ↔ r.val + 1 = n.choose k
  constructor
  · intro hp
    by_contra he
    let s : Fin (n.choose k) := ⟨r.val + 1, by omega⟩
    have hlt := (enumerate n k).strictMono (show r < s from Nat.lt_succ_self _)
    have ha : enumerate n k r = a := (enumerate n k).apply_symm_apply a
    rw [ha] at hlt
    obtain ⟨j, hj, hlt, _⟩ := lt_iff_coords.mp hlt
    have hmax := (selectorSubsetPivot_eq_zero_iff a.coords_valid hkn).mp hp j hj
    have hcap := (enumerate n k s).coords_valid.cap hkn hj
    omega
  · intro he
    by_contra hp
    have hp' : 0 < selectorSubsetPivot a.coords n k k := Nat.pos_of_ne_zero hp
    let b := ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp')
    have hlt : a < b := by
      obtain ⟨j, hj, hlt, hpre⟩ := selectorSubsetNext_lt hp'
      apply lt_iff_coords.mpr
      refine ⟨j, hj, ?_, fun i hi => ?_⟩
      · simpa only [b, ofCoords_coords _ hj] using hlt
      · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi
    have hlarge := (enumerate n k).symm.strictMono hlt
    have hbound := ((enumerate n k).symm b).isLt
    change r.val < ((enumerate n k).symm b).val at hlarge
    omega

theorem SelectorSubset.next_rank {n k : ℕ} (a : SelectorSubset n k) (hkn : k ≤ n)
    (hp : 0 < selectorSubsetPivot a.coords n k k) :
    ((enumerate n k).symm (ofCoords
      (selectorSubsetNext_valid a.coords_valid hkn hp))).val =
      ((enumerate n k).symm a).val + 1 := by
  let b := ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp)
  let r := (enumerate n k).symm a
  let s := (enumerate n k).symm b
  have hr : enumerate n k r = a := (enumerate n k).apply_symm_apply a
  have hs : enumerate n k s = b := (enumerate n k).apply_symm_apply b
  have hlt : a < b := by
    obtain ⟨j, hj, hlt, hpre⟩ := selectorSubsetNext_lt hp
    apply lt_iff_coords.mpr
    refine ⟨j, hj, ?_, fun i hi => ?_⟩
    · simpa only [b, ofCoords_coords _ hj] using hlt
    · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi
  have hrs : r.val < s.val := (enumerate n k).symm.strictMono hlt
  change s.val = r.val + 1
  by_contra he
  have hsbound : s.val < n.choose k := s.isLt
  let t : Fin (n.choose k) := ⟨r.val + 1, by omega⟩
  have hrt : r < t := Nat.lt_succ_self _
  have hts : t < s := by change r.val + 1 < s.val; omega
  let c := enumerate n k t
  have hac : a < c := hr ▸ (enumerate n k).strictMono hrt
  have hcb : c < b := hs ▸ (enumerate n k).strictMono hts
  have hnext := selectorSubsetNext_immediate c.coords_valid hkn hp (lt_iff_coords.mp hac)
  apply hnext
  obtain ⟨j, hj, hlt, hpre⟩ := lt_iff_coords.mp hcb
  refine ⟨j, hj, ?_, fun i hi => ?_⟩
  · simpa only [b, ofCoords_coords _ hj] using hlt
  · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi


/-- The terminal index repeats the final subset, so a stop leaves the table intact. -/
noncomputable def selectorSubsetSequence {n k : ℕ} (hkn : k ≤ n) (j : ℕ) :
    SelectorSubset n k :=
  SelectorSubset.enumerate n k
    ⟨min j (n.choose k - 1), by have := Nat.choose_pos hkn; omega⟩

theorem selectorSubsetSequence_rank {n k : ℕ} (hkn : k ≤ n) (j : ℕ) :
    ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val =
      min j (n.choose k - 1) := by
  simp [selectorSubsetSequence]

theorem selectorSubsetSequence_first {n k : ℕ} (hkn : k ≤ n) :
    ∀ i < k, (selectorSubsetSequence hkn 0).coords i = i := by
  let a := SelectorSubset.ofCoords (a := id) (by
    exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩)
  have he : selectorSubsetSequence hkn 0 = a := by
    apply (SelectorSubset.enumerate n k).symm.injective
    apply Fin.ext
    rw [selectorSubsetSequence_rank, Nat.zero_min]
    exact (SelectorSubset.initial_rank hkn).symm
  intro i hi
  rw [he]
  exact SelectorSubset.ofCoords_coords _ hi

theorem selectorSubsetSequence_stop {n k : ℕ} (hkn : k ≤ n) {j : ℕ}
    (hj : j < n.choose k) :
    selectorSubsetPivot (selectorSubsetSequence hkn j).coords n k k = 0 ↔
      ¬ j + 1 < n.choose k := by
  rw [SelectorSubset.pivot_zero_iff_last _ hkn, selectorSubsetSequence_rank]
  omega

theorem selectorSubsetSequence_step {n k : ℕ} (hkn : k ≤ n) {j : ℕ}
    (hj : j < n.choose k) {i : ℕ} (hi : i < k) :
    let a := (selectorSubsetSequence hkn j).coords
    let p := selectorSubsetPivot a n k k
    (selectorSubsetSequence hkn (j+1)).coords i =
      if p = 0 ∨ i < p-1 then a i else a (p-1)+1+(i-(p-1)) := by
  let a := selectorSubsetSequence hkn j
  let p := selectorSubsetPivot a.coords n k k
  change (selectorSubsetSequence hkn (j+1)).coords i =
    if p = 0 ∨ i < p-1 then a.coords i else a.coords (p-1)+1+(i-(p-1))
  by_cases hp : p = 0
  · have hlast := (selectorSubsetSequence_stop hkn hj).mp hp
    have he : selectorSubsetSequence hkn (j+1) = a := by
      apply (SelectorSubset.enumerate n k).symm.injective
      apply Fin.ext
      change ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn (j+1))).val =
        ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val
      rw [selectorSubsetSequence_rank, selectorSubsetSequence_rank]
      omega
    simp [he, hp]
  · have hp' : 0 < p := Nat.pos_of_ne_zero hp
    have hnext : j + 1 < n.choose k := by
      by_contra hh
      exact hp ((selectorSubsetSequence_stop hkn hj).mpr hh)
    let b := SelectorSubset.ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp')
    have he : selectorSubsetSequence hkn (j+1) = b := by
      apply (SelectorSubset.enumerate n k).symm.injective
      apply Fin.ext
      rw [selectorSubsetSequence_rank, show ((SelectorSubset.enumerate n k).symm b).val =
        ((SelectorSubset.enumerate n k).symm a).val + 1 from a.next_rank hkn hp']
      change min (j+1) (n.choose k-1) =
        ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val + 1
      rw [selectorSubsetSequence_rank]
      omega
    rw [he, show b.coords i = selectorSubsetNext a.coords n k i from
      SelectorSubset.ofCoords_coords _ hi]
    simp [selectorSubsetNext, ← show p = selectorSubsetPivot a.coords n k k from rfl, hp]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Visit every size-`k` subset exactly once in lexicographic order.
All enumeration state is maintained by the fixed in-place RAM routine. -/
theorem selectorVisitAllSubsets_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop pVisit pStep pPivot pSuffix k n ptr ctx : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hinitFrame : ∀ mem, SameOutside μ mem ptr k → acc 0 mem)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth)
    (hvisit : ∀ j < n.choose k, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)) →
      Meets lim P pVisit (d+2) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)))
    (hstable : ∀ j ≤ n.choose k, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+(∑ j ∈ Finset.range (n.choose k), (work j+(60*k+95)+40))+65) fun _ out => acc (n.choose k) out := by
  exact selectorInitVisitSubsetSequence_meets work ((fun j => (selectorSubsetSequence hk j).coords)) acc
    hentry hInit hLoop hstepCode hpivot hsuffix (Nat.choose_pos hk)
    (selectorSubsetSequence_first hk) hinitFrame
    (fun j _ i hi => (selectorSubsetSequence hk j).coords_valid.1 i hi)
    hk hp hn hctx hw hone hdepth
    (fun _ hj _ hi => selectorSubsetSequence_step hk hj hi)
    (fun _ hj => selectorSubsetSequence_stop hk hj) hvisit hstable

/-- An outer subset visitor runs the inner visitor using three dimensions
loaded from a shared context. The outer coordinates remain available to
the inner callback through that context. -/
def selectorVisitNestedSubsetsBody (pInner : ℕ) : Stmt :=
  .call pInner [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),v 2] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- A compact positive-tag stream extended with zero tags to fill its tile axis. -/
def selectorPaddedTag (tags : List ℤ) (i : ℕ) : ℕ :=
  if h : i < tags.length then tags[i].toNat else 0


/-- Clear the unused suffix of a tag stream. Arguments are axis capacity,
live-count address, and tag-array base. -/
def selectorPadTagStreamBody : Stmt :=
  .set 3 (M (v 1)) ;;
  .set 4 (v 0 -' v 3) ;;
  .set 5 (v 2 +' v 3) ;;
  pass 6 (v 4) (v 5) (k 0) ;;
  .set 0 (k 0)



/-- Tile packer from two variable-length positive streams. Arguments are
capacities, cursor addresses, stream bases, and compact packer buffers. -/
def selectorPackTagStreamsBody (pPad pCompact : ℕ) : Stmt :=
  .call pPad [v 0,v 2,v 4] 10 ;;
  .call pPad [v 1,v 3,v 5] 10 ;;
  .call pCompact [v 0,v 1,v 4,v 5,v 6,v 7,v 8,v 9] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Invert one stable bucket to original source IDs. The value stored
for each source is its consecutive rank within the occupied group. -/
def selectorLowGroupedBucketRanksBody : Stmt :=
  .for 4 (v 3) (.store (v 0 +' M (v 2 +' v 4)) (v 4)) ;;
  .set 0 (k 0)

def selectorLowGroupedBucketRanksTime (count : ℕ) : ℕ := 35*count+20


/-- This is the order of the already sorted bucket, including the
stable order of repeated group keys. -/
def selectorLowGroupedRankOf (key : ℕ → ℕ) (n i : ℕ) : ℕ :=
  sortPos key n i - cntLt key (key i) n



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Count one cyclic window in an unpadded raw axis. Every slot wraps
at most once because both the starting position and width fit. -/
def selectorLowCyclicCountBody : Stmt :=
  .for 6 (v 2)
    (.ite (v 3 +' v 6 <' v 1)
      (.set 7 (v 3 +' v 6)) (.set 7 (v 3 +' v 6 -' v 1)) ;;
      .ite (M (v 0 +' v 7) =' v 4) (.set 5 (v 5 +' k 1)) .skip ;;
      .set 7 (k 0)) ;;
  .set 0 (v 5)

def selectorLowCyclicCountTime (width : ℕ) : ℕ := 90*width+30

def selectorLowCyclicPrefixCount (len start width : ℕ) (word : ℕ → ℕ) (symbol : ℕ) : ℕ :=
  ((Finset.range width).filter (fun j => word ((start+j)%len) = symbol)).card



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Read the starts in increasing order. Once a first good start has
been found, the remaining outer iterations leave the result unchanged. -/
def selectorLowCyclicFirstBody (pCount : ℕ) : Stmt :=
  .set 5 (v 1) ;;
  .for 6 (v 1)
    (.ite (v 5 =' v 1)
      (.call pCount [v 0,v 1,v 2,v 6,v 3] 7 ;;
        .ite (v 4 <' v 7) .skip (.set 5 (v 6)) ;;
        .set 7 (k 0))
      .skip) ;;
  .set 0 (v 5)

def selectorLowCyclicFirstTime (len width : ℕ) : ℕ :=
  len*(selectorLowCyclicCountTime width+110)+50

/-- The prefix scan's sentinel is the physical axis length. -/
def selectorLowFirstWithin (len cap : ℕ) (count : ℕ → ℕ) : ℕ → ℕ
  | 0 => len
  | j+1 => if selectorLowFirstWithin len cap count j = len ∧ count j ≤ cap
      then j else selectorLowFirstWithin len cap count j



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the depth-first subset order (pure)

`l2weaSubs W lo m` lists the size-`m` subsets of `[lo, W)` as increasing lists, in the order
of a depth-first visit (first element first). `l2weaDfs W act lo m f` is the list of values the
native visitor writes: `f·∏_{y ∈ s} act y` for every listed subset `s`.

* `l2weaDfs_eq`: the values are the products over the listed subsets;
* `l2weaSubs_length`: there are `C(W-lo, m)` of them;
* `l2weaSubs_enum`: the `t`-th listed subset of `[0, W)` is the `t`-th subset of
  `SelectorSubset.enumerate W m` (lexicographic rank);
* `l2weaTime_le`: the visit time `l2weaTime` is `O(C(N+1, m))`.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-- The size-`m` subsets of `[lo, W)`, as increasing lists, in depth-first order. -/
def l2weaSubs (W : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | lo, m+1 => (List.range (W-m-lo)).flatMap fun i => (l2weaSubs W (lo+i+1) m).map ((lo+i) :: ·)

/-- The values written by the depth-first visitor from flag `f`. -/
def l2weaDfs (W : ℕ) (act : ℕ → ℤ) : ℕ → ℕ → ℤ → List ℤ
  | _, 0, f => [f]
  | lo, m+1, f => (List.range (W-m-lo)).flatMap fun i => l2weaDfs W act (lo+i+1) m (f*act (lo+i))

theorem l2weaDfs_eq (W : ℕ) (act : ℕ → ℤ) (m : ℕ) :
    ∀ lo f, l2weaDfs W act lo m f = (l2weaSubs W lo m).map fun s => f*(s.map act).prod := by
  induction m with
  | zero => intro lo f; simp [l2weaDfs, l2weaSubs]
  | succ m ih =>
    intro lo f
    simp only [l2weaDfs, l2weaSubs, List.map_flatMap, List.map_map]
    congr 1
    funext i
    rw [ih]
    congr 1
    funext s
    simp [mul_assoc]

theorem l2wea_sum_range_choose (N m : ℕ) :
    ∑ i ∈ range (N-m), (N-i-1).choose m = N.choose (m+1) := by
  rcases Nat.lt_or_ge N (m+1) with h|h
  · rw [show N-m = 0 by omega, Nat.choose_eq_zero_of_lt h]; simp
  · have e : ∑ i ∈ range (N-m), (N-i-1).choose m = ∑ z ∈ Icc m (N-1), z.choose m := by
      refine Finset.sum_nbij' (fun i => N-i-1) (fun z => N-1-z) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro z hz; simp only [mem_Icc] at hz; simp only [mem_range]; omega
      · intro i hi; simp only [mem_range] at hi; omega
      · intro z hz; simp only [mem_Icc] at hz; omega
      · intro i _; rfl
    rw [e, Nat.sum_Icc_choose, show N-1+1 = N by omega]

theorem l2wea_flatMap_length {α : Type*} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp

theorem l2weaSubs_length (W m : ℕ) : ∀ lo, (l2weaSubs W lo m).length = (W-lo).choose m := by
  induction m with
  | zero => intro lo; simp [l2weaSubs]
  | succ m ih =>
    intro lo
    simp only [l2weaSubs]
    rw [l2wea_flatMap_length]
    simp only [List.length_map, ih]
    have e : W-m-lo = (W-lo)-m := by omega
    rw [e, ← l2wea_sum_range_choose (W-lo) m]
    exact Finset.sum_congr rfl fun i _ => by congr 1; omega

theorem l2weaDfs_length (W : ℕ) (act : ℕ → ℤ) (lo m : ℕ) (f : ℤ) :
    (l2weaDfs W act lo m f).length = (W-lo).choose m := by
  rw [l2weaDfs_eq, List.length_map, l2weaSubs_length]

/-! ## Shape of the listed subsets -/

theorem l2weaSubs_mem (W m : ℕ) : ∀ lo, ∀ s ∈ l2weaSubs W lo m,
    s.length = m ∧ s.Pairwise (· < ·) ∧ ∀ y ∈ s, lo ≤ y ∧ y < W := by
  induction m with
  | zero => intro lo s hs; simp [l2weaSubs] at hs; subst hs; simp
  | succ m ih =>
    intro lo s hs
    simp only [l2weaSubs, List.mem_flatMap, List.mem_range, List.mem_map] at hs
    obtain ⟨i, hi, s', hs', rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := ih _ s' hs'
    refine ⟨by simp [h1], List.pairwise_cons.mpr ⟨fun y hy => by have := h3 y hy; omega, h2⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · have := h3 y hy; omega

/-- The lexicographic order of increasing lists of length `m`, through their coordinates. -/
def l2weaLex (m : ℕ) (s s' : List ℕ) : Prop :=
  SelectorSubsetLexLT m (fun i => s.getD i 0) (fun i => s'.getD i 0)

theorem l2weaLex_cons_lt {m a b : ℕ} {s s' : List ℕ} (h : a < b) :
    l2weaLex (m+1) (a :: s) (b :: s') :=
  ⟨0, by omega, by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem l2weaLex_cons_eq {m a : ℕ} {s s' : List ℕ} (h : l2weaLex m s s') :
    l2weaLex (m+1) (a :: s) (a :: s') := by
  obtain ⟨p, hp, hlt, hpre⟩ := h
  refine ⟨p+1, by omega, by simpa using hlt, fun i hi => ?_⟩
  rcases i with _|i
  · simp
  · simpa using hpre i (by omega)

theorem l2weaSubs_sorted (W m : ℕ) : ∀ lo, (l2weaSubs W lo m).Pairwise (l2weaLex m) := by
  induction m with
  | zero => intro lo; simp [l2weaSubs]
  | succ m ih =>
    intro lo
    simp only [l2weaSubs]
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact (List.pairwise_map).mpr ((ih _).imp fun h => l2weaLex_cons_eq h)
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro i j _ _ hij s hs s' hs'
      simp only [List.mem_map] at hs hs'
      obtain ⟨u, -, rfl⟩ := hs
      obtain ⟨u', -, rfl⟩ := hs'
      exact l2weaLex_cons_lt (by omega)

/-! ## The listed order is the lexicographic enumeration -/

theorem l2weaSubs_valid {W m : ℕ} {s : List ℕ} (hs : s ∈ l2weaSubs W 0 m) :
    SelectorSubsetValid W m (fun i => s.getD i 0) := by
  obtain ⟨h1, h2, h3⟩ := l2weaSubs_mem W m 0 s hs
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · show s.getD i 0 < W
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (h3 _ (List.getElem_mem _)).2
  · show s.getD i 0 < s.getD j 0
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp h2 i j (by omega) (by omega) hij

/-- The `t`-th listed subset as a `SelectorSubset`. -/
def l2weaSubAt (W m : ℕ) (t : Fin (W.choose m)) : SelectorSubset W m :=
  SelectorSubset.ofCoords (l2weaSubs_valid (s := (l2weaSubs W 0 m)[t.val]'(by
    rw [l2weaSubs_length, Nat.sub_zero]; exact t.isLt)) (List.getElem_mem _))

theorem l2weaSubAt_strictMono (W m : ℕ) : StrictMono (l2weaSubAt W m) := by
  intro t t' htt'
  have hl := l2weaSubs_length W m 0
  rw [Nat.sub_zero] at hl
  have hp := List.pairwise_iff_getElem.mp (l2weaSubs_sorted W m 0) t.val t'.val
    (by rw [hl]; exact t.isLt) (by rw [hl]; exact t'.isLt) htt'
  apply SelectorSubset.lt_iff_coords.mpr
  obtain ⟨p, hpm, hlt, hpre⟩ := hp
  refine ⟨p, hpm, ?_, fun i hi => ?_⟩
  · simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ hpm]; exact hlt
  · simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ (hi.trans hpm)]; exact hpre i hi

theorem l2weaSubAt_eq (W m : ℕ) : l2weaSubAt W m = SelectorSubset.enumerate W m := by
  classical
  have hc : (Finset.univ : Finset (SelectorSubset W m)).card = W.choose m := by
    simp [SelectorSubset.card]
  have h1 := Finset.orderEmbOfFin_unique hc (f := l2weaSubAt W m) (fun _ => Finset.mem_univ _)
    (l2weaSubAt_strictMono W m)
  funext t
  rw [h1]
  have h2 : ∀ g : Fin (W.choose m) ≃o SelectorSubset W m, g = SelectorSubset.enumerate W m →
      (Finset.univ.orderEmbOfFin hc) t = g t := by
    intro g hg
    have h3 := Finset.orderEmbOfFin_unique hc (f := g) (fun _ => Finset.mem_univ _) g.strictMono
    rw [h3]
  exact h2 _ rfl

/-- (rank) The `t`-th listed subset has the coordinates of the `t`-th lexicographic subset. -/
theorem l2weaSubs_enum {W m : ℕ} (t : Fin (W.choose m)) {i : ℕ} (hi : i < m) :
    ((l2weaSubs W 0 m)[t.val]'(by rw [l2weaSubs_length, Nat.sub_zero]; exact t.isLt)).getD i 0 =
      (SelectorSubset.enumerate W m t).coords i := by
  rw [← l2weaSubAt_eq]
  simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ hi]

/-! ## Time of the visitor -/

/-- The time of the visit of size `m` with `N = W-lo` positions left: `a` for a leaf, and `b`
plus `c` per child for an inner node. -/
def l2weaTime (a b c : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => a
  | N, m+1 => b+∑ i ∈ range (N-m), (c+l2weaTime a b c (N-i-1) m)

theorem l2weaTime_le (a b c : ℕ) (m : ℕ) :
    ∀ N, m ≤ N+1 → l2weaTime a b c N m+c ≤ (a+b+c)*(N+1).choose m := by
  induction m with
  | zero => intro N _; simp [l2weaTime]
  | succ m ih =>
    intro N hN
    simp only [l2weaTime]
    have hs : ∑ i ∈ range (N-m), (c+l2weaTime a b c (N-i-1) m) ≤
        ∑ i ∈ range (N-m), (a+b+c)*(N-i).choose m := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [mem_range] at hi
      have := ih (N-i-1) (by omega)
      rw [show N-i-1+1 = N-i by omega] at this
      omega
    have e2 := l2wea_sum_range_choose (N+1) m
    rw [show N+1-m = (N-m)+1 by omega, Finset.sum_range_succ,
      show N+1-(N-m)-1 = m by omega, Nat.choose_self] at e2
    have e3 : ∑ i ∈ range (N-m), (N+1-i-1).choose m = ∑ i ∈ range (N-m), (N-i).choose m :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    rw [e3] at e2
    have he : ∑ i ∈ range (N-m), (a+b+c)*(N-i).choose m = (a+b+c)*((N+1).choose (m+1)-1) := by
      rw [← Finset.mul_sum]; congr 1; omega
    have hC : 1 ≤ (N+1).choose (m+1) := Nat.choose_pos (by omega)
    have hm : (a+b+c)*((N+1).choose (m+1)-1)+(a+b+c) = (a+b+c)*(N+1).choose (m+1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

end Frontier
end APSPResearch

end
