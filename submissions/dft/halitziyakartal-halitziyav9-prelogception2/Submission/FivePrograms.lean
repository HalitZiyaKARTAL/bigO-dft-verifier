import Submission.Q64Invoice
import Submission.DFTPrograms
import Submission.JointRate
import Submission.SparseWalsh

section
namespace OAI.PowerSaving.Timing
open RAM Bench Modulus AxisTensor ReelKit Filter Asymptotics Real
noncomputable section
theorem groupDepth_batchOrder_eventually : ∀ᶠ n : ℕ in atTop,
    (groupDepth (batchOrder n):ℝ) ≤ 100000000000 * logLogN n := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop 1] with n hn hx hy
  have h := dyadic_order_lim n (batchOrder n) 5000000 (by norm_num) hx hy
    (batchOrder_pow_lim n n hn le_rfl (by omega) hx)
  unfold groupDepth
  push_cast
  norm_num at h ⊢
  linarith
end
end OAI.PowerSaving.Timing

end

section


namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open OAI.PowerSaving.WHT OAI.PowerSaving.WeightTable AxisTensor ReelKit Modulus
open Ty Finset Complex
noncomputable section
universe U
set_option maxHeartbeats 900000

def Runs (bill : ℕ → ℕ) : Prop :=
  ∀ (cl : Paint) (mode : Bool),
    Can mode (fun i : ℕ × Line => 2^i.1) (simIn cl) (bundle cl)
      (fun i => (i.1,I,Tape.tab (2^i.1) i.2))
      (fun i => Tape.tab (2^i.1) (walshLine i.1 i.2)) (fun i => bill i.1)

private lemma cancel {a b c d : ℂ} (ha : a*c=1) (hb : b*d=1) (k i : ℕ) :
    digitWeight a b k i * digitWeight c d k i = 1 := by
  unfold digitWeight
  rw [← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> assumption

private lemma phases (k : ℕ) (x : Line) (j : ℕ) :
    digitWeight Binary.ca Binary.cb k j *
      walshLine k (fun i => digitWeight 1 (-I) k i*x i) j = blockRipple k x j := by
  rw [walsh_eq,←mul_assoc,cancel (show Binary.ca*(1-I)=1 by
    unfold Binary.ca; ring_nf; simp [I_sq]; ring)
    (show Binary.cb*(1+I)=1 by unfold Binary.cb; ring_nf; simp [I_sq]; ring),one_mul]
  refine congrArg (fun y => blockRipple k y j) (funext fun i => ?_)
  rw [←mul_assoc,cancel (by simp) (by simp),one_mul]

variable {rate : ℕ → ℕ} {mode : Bool} {ι : Type U} {b : Bench mode ι}

theorem tables (run : Runs (fun k => 2^k * rate k)) (pos : ∀ k, 0 < rate k)
    (mono : Monotone rate) : b.RateTableEngine (fun _ => rate) := by
  refine ⟨fun _ => pos,?_⟩
  intro κ q f _ cl k l n y hw hkl hn hk hi hy
  have len : n = fun i => 2^k i := funext hw
  subst n
  let x i j := digitWeight 1 (-I) (k i) j * y i j
  let W i := 2^k i * rate (l i)
  have dom : Dom W (fun i => 2^k i) :=
    Dom.of_le fun i => Nat.le_mul_of_pos_right _ (pos _)
  have pre : q.Tables W cl (fun i => 2^k i) x :=
    tab_mul hn dom ((weightTable (fun _ => digitWeight 1 (-I))
      (fun _ => prod_range_zero _) (fun _ => digitWeight_bit _ _)
      Can.one hi.neg hk hn.small).weaken dom) (hy.weaken dom)
  have body : q.Tables W cl (fun i => 2^k i) (fun i => walshLine (k i) (x i)) :=
    (hk.toMoves.anyCost.pair (hi.anyCost.pair pre)).then_do
      (((run cl mode).reindex (fun i => (k i,x i))).ambient hn.small |>.mono
        fun i => Nat.mul_le_mul_left _ (mono (hkl i)))
  have a : q.Moves (fun _ => 0) sc (fun _ => Binary.ca) :=
    ((Can.rat (1/2)).mul (Can.one.add hi)).congr fun _ => by
      simp only [Binary.ca]; push_cast; ring
  have c : q.Moves (fun _ => 0) sc (fun _ => Binary.cb) :=
    ((Can.rat (1/2)).mul (Can.one.sub hi)).congr fun _ => by
      simp only [Binary.cb]; push_cast; ring
  have endPhase := weightTable (fun _ => digitWeight Binary.ca Binary.cb)
    (fun _ => prod_range_zero _) (fun _ => digitWeight_bit _ _) a c hk hn.small
  exact (tab_mul hn dom (endPhase.weaken dom) body).congr fun i =>
    congrArg (Tape.tab _) (funext (phases (k i) (y i)))

def charge (rate : ℕ → ℕ) (n : ℕ) :=
  if 2^batchOrder n ≤ n then
    max (batchFrequencyFee rate n false) (batchFrequencyFee rate n true)
  else 0

def method (rate : ℕ → ℕ) : FourierMethod :=
  { batchMethod with axisCost := fun _ => charge rate }

theorem charge_le (mono : Monotone rate) {n : ℕ} (hn : 0<n) :
    charge rate n ≤
      let M := largeModulusAxes n
      let P := extent (paddedBatchAxes n) M.l
      M.vol + P + outerPackedDepth M.l (batchOrder n)*(P*rate (groupCount M.l)) := by
  unfold charge
  split
  · rename_i h
    exact max_le (batchFrequencyFee_le_outer mono hn h false)
      (batchFrequencyFee_le_outer mono hn h true)
  · exact Nat.zero_le _

private theorem covers (rate : ℕ → ℕ) {n : ℕ} (h : IsBatchLargeLen n) (r : Bool) :
    batchFrequencyFee rate n r ≤ (method rate).axisCost 0 n := by
  simp only [method, charge, ite_eq_left (show 2^batchOrder n ≤ n from h)]
  cases r
  · exact le_max_left ..
  · exact le_max_right ..

private theorem frequency (run : Runs (fun k => 2^k * rate k)) (pos : ∀ k, 0<rate k)
    (mono : Monotone rate) {n S N : ι → ℕ} {cl : Paint} {x : ι → Line}
    (h : b.ChirpCtx (method rate) n S N) (ret : Bool)
    (hx : b.MethodMoves (method rate) 0 n (a (c cl)) (fun i => Tape.tab (N i) (x i))) :
    b.MethodMoves (method rate) 0 n (a (c cl))
      (fun i => Tape.tab (N i) (Spectral.freq (N i) (Spectral.signedRoot ret (N i)) (x i))) := by
  let V i : T (a (c cl)) := Tape.tab (N i) (x i)
  have F := FreeReads.extend (t:=a (c cl)) b V
  refine hx.bind ?_
  have H : (b.extend _ V).ChirpCtx (method rate) n S N := h.transfer F
  have input := newestMoves (W:=fun _ => 0) (t:=a (c cl)) b V
  exact batchFrequencyOfTables (zE:=0) H (fun _ => rfl) H.port H.rootP
    (tables run pos mono) (fun i => covers rate (H.port i)) ret input

theorem kernel (run : Runs (fun k => 2^k * rate k)) (pos : ∀ k, 0<rate k)
    (mono : Monotone rate) : FourierKernel.{U} (method rate) mode 0 where
  volumeWord h := h.largeModulusAxes_in.volL
  cutoffWord h := h.batchLargeLen_word
  chirpRoot h := h.dims.batchRootTwoN h.port h.rootP
  frequency h := frequency run pos mono h

theorem preparation (pos : ∀ k, 0<rate k) (mono : Monotone rate)
    (poly : Small id rate) : (method rate).Preparation 0 where
  order h g :=
    let ⟨d,hd⟩ := h.batchWorkModulus_moves g
    ⟨d,hd.weaken (Dom.of_le fun i => methodBudget_left (method:=method rate) _ d)⟩
  small N hn d := by
    let g i := groupCount (largeModulusAxes (N i)).l
    have hg : Small N g := ((Small.const _ 4).mul (Small.self N)).mono fun i =>
      ((Nat.div_le_self _ 2).trans (largeAxes_logSpec _ (hn i)).count).trans
        (axisBudget_le _ (hn i))
    have hr : Small N (fun i => rate (g i)) := (poly.reindex g).trans hg
    refine ((batchBudget_small (zE:=0) zero_le_one N hn d).mul hr).mono fun i => ?_
    have H : charge rate (N i) ≤ batchAxisCost 0 (N i) * rate (g i) := by
      apply (charge_le mono (hn i)).trans
      simp only [batchAxisCost, add_mul]
      apply Nat.add_le_add
      · exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (pos _)) (Nat.le_mul_of_pos_right _ (pos _))
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul (outerPackedDepth_le _ _)
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (envelope_positive 0 _)))
    simp only [batchBudget, FourierMethod.budget, method, FourierMethod.large, batchMethod,
      Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ (pos _)) H) (Nat.le_mul_of_pos_right _ (pos _)))
      (Nat.le_mul_of_pos_right _ (pos _))

end
end Pro9.B10.LineWalsh

end

section

namespace Pro9.Rate
open Filter Asymptotics OAI.PowerSaving OAI.PowerSaving.Timing
noncomputable section

def powerFive (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (logN n) * (logLogN n)^5

def sharp (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (logN n) * (logLogN n)^(5/2:ℝ) *
    Real.exp (Real.sqrt (Real.log (logLogN n)))

theorem sharp_to_power (e : ℝ) (he : 0<e) :
    sharp =O[atTop] (fun n : ℕ =>
      (n:ℝ)*Real.sqrt (logN n)*(logLogN n)^(5/2+e:ℝ)) := by
  apply IsBigO.of_bound 1
  have gt := Real.tendsto_log_atTop.comp logLogN_tendsto
  filter_upwards [logLogN_tendsto.eventually_gt_atTop 0,
    gt.eventually_ge_atTop ((1/e)^2)] with n hy h
  have a : 1/e ≤ Real.sqrt (Real.log (logLogN n)) := by
    rw [← Real.sqrt_sq (show 0≤1/e by positivity)]
    exact Real.sqrt_le_sqrt h
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp a)
    (Real.sqrt_nonneg (Real.log (logLogN n)))
  have c : Real.sqrt (Real.log (logLogN n)) ≤ Real.log (logLogN n)*e := by
    have hn : 0 ≤ Real.log (logLogN n) := (sq_nonneg _).trans h
    nlinarith [congrArg (fun t : ℝ => t*e) (Real.sq_sqrt hn)]
  unfold sharp
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,
    Real.rpow_add hy,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos hy]
  exact Real.exp_le_exp.mpr c

theorem sharp_to_five : sharp =O[atTop] powerFive := by
  have h := sharp_to_power (5/2) (by norm_num)
  rw [show (5/2+5/2:ℝ)=(5:ℕ) by norm_num] at h
  simp only [Real.rpow_natCast] at h
  exact h

def score (C : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (logN n) * Real.exp (C * Real.sqrt (logLogN n))

theorem powerFive_to_score {C : ℝ} (hC : 0 < C) :
    powerFive =O[atTop] score C := by
  have growth := log_pow_le_rpow logLogN_tendsto 1 (p := 1 / 2)
    (c := C / 5) (by norm_num) (by positivity)
  apply IsBigO.of_bound 1
  filter_upwards [growth, logLogN_tendsto.eventually_gt_atTop 0] with n h hy
  rw [pow_one, ← Real.sqrt_eq_rpow] at h
  unfold powerFive score
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_log (show 0 < (logLogN n)^5 by positivity), Real.log_pow,
    Real.exp_le_exp]
  push_cast
  linarith



end
end Pro9.Rate

end

section

namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Modulus Timing Filter Asymptotics Real Pro9.Rate
noncomputable section
set_option maxHeartbeats 1200000

abbrev price := Q64.W

theorem positive : ∀ k, 0 < price k := Q64.wpos
theorem increasing : Monotone price := Q64.wmono

theorem words : Small id price := by
  have m := (Small.self (id : ℕ → ℕ)).add (Small.const _ 1)
  refine ((m.mul (m.pow 9)).add (Small.const _ 1)).mono fun k => ?_
  exact Nat.add_le_add_right ((Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left _
    ((Q64.rate_old (Q64.ypos k)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_le_self 2 k) 1) 9)))) _

open Q64 (W Y logK wsize)
lemma grouped_price {n : ℕ} (hX : 1 ≤ logN n) (hY : 1 ≤ logLogN n)
    (big : 41 ≤ Real.log (logLogN n))
    (count : (((largeModulusAxes n).l:ℝ)+1)*logLogN n ≤ 20*logN n) :
    (price (groupCount (largeModulusAxes n).l):ℝ) ≤
      (40*42^2) * Real.sqrt (logN n) * logLogN n ^ (3/2:ℝ) *
        Real.exp (Real.sqrt (Real.log (logLogN n))) := by
  let g := groupCount (largeModulusAxes n).l
  have hx : 0 < logN n := one_pos.trans_le hX
  have hy : 0 < logLogN n := one_pos.trans_le hY
  have hp : 0 < (g:ℝ)+1 := by positivity
  have le : (g:ℝ)+1 ≤ ((largeModulusAxes n).l:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self (largeModulusAxes n).l 2) 1
  have vol := (mul_le_mul_of_nonneg_right le hy.le).trans count
  have small := (le_mul_of_one_le_right hp.le hY).trans vol
  have hh := Real.log_le_log hp small
  rw [Real.log_mul (by norm_num : (20:ℝ)≠0) hx.ne'] at hh
  have lp : 2^logK g ≤ g+1 := by
    by_cases e : g=0
    · simp [logK,e]
    exact (Nat.pow_log_le_self _ e).trans (Nat.le_succ _)
  have lg := Real.log_le_log (by positivity : 0 < (2:ℝ)^logK g)
    (show (2:ℝ)^logK g ≤ (g:ℝ)+1 by exact_mod_cast lp)
  rw [Real.log_pow] at lg
  have upper : (Y g:ℝ) ≤ 42*logLogN n := by
    unfold Y
    push_cast
    change _ ≤ _ + logLogN n at hh
    nlinarith [log2_min,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)]
  have u : (W g:ℝ)^2 ≤ 4*(((g:ℝ)+1)*(Q64.rateSq (Y g):ℝ)) := by
    exact_mod_cast (wsize g).2
  let z := logK (Y g)
  have h2 : (2:ℝ)^z ≤ 42*logLogN n :=
    (show (2:ℝ)^z ≤ (Y g:ℝ) by exact_mod_cast Nat.pow_log_le_self _ (Q64.ypos g).ne').trans upper
  have l2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by norm_num) hy.ne'] at l2
  have t : 0 ≤ Real.log (logLogN n) := Real.log_nonneg hY
  have lin : (z:ℝ) ≤ 3*Real.log (logLogN n) := by
    nlinarith [log2_min, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<42)]
  have lift : (Q64.bonus (Y g):ℝ) ≤ 2*Real.sqrt (Real.log (logLogN n)) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,Real.sq_sqrt t]
    exact (show (Q64.bonus (Y g):ℝ)^2 ≤ z by exact_mod_cast Nat.sqrt_le' z).trans (by linarith)
  have debt : (2:ℝ)^Q64.bonus (Y g) ≤ Real.exp (Real.sqrt (Real.log (logLogN n)))^2 := by
    rw [←Real.exp_log (show 0<(2:ℝ)^Q64.bonus (Y g) by positivity),Real.log_pow,
      pow_two,← Real.exp_add,Real.exp_le_exp]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have a : (logLogN n ^ (3/2:ℝ))^2 = logLogN n ^ 3 := by
    rw [← Real.rpow_mul_natCast hy.le]
    norm_num
  change (W g:ℝ) ≤ _
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,mul_pow,a,Real.sq_sqrt hx.le]
  unfold Q64.rateSq at u
  push_cast at u
  apply u.trans
  calc
    _ ≤ 4*(((g:ℝ)+1)*((42*logLogN n)^4*Real.exp (Real.sqrt (Real.log (logLogN n)))^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) upper _) debt (by positivity)
          (by positivity)) (by positivity)) (by positivity)
    _ = 4*42^4*(((g:ℝ)+1)*logLogN n)*logLogN n^3*Real.exp (Real.sqrt (Real.log (logLogN n)))^2 := by ring
    _ ≤ 4*42^4*(20*logN n)*logLogN n^3*Real.exp (Real.sqrt (Real.log (logLogN n)))^2 := by gcongr
    _ = (4*42^4*20)*(logN n)*logLogN n^3*Real.exp (Real.sqrt (Real.log (logLogN n)))^2 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma length_target {n : ℕ} (hx : 1 ≤ logN n) (hy : 1 ≤ logLogN n) :
    (n:ℝ) ≤ sharp n :=
  ((le_mul_of_one_le_right (Nat.cast_nonneg n) (Real.one_le_sqrt.mpr hx)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hy (by norm_num)))).trans
      (le_mul_of_one_le_right (by have := zero_le_one.trans hy; positivity)
        (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)))

def factor : ℝ := 41 + 100000000000 * 37 * (40*42^2)

theorem charge_tail :
    ∀ᶠ n : ℕ in atTop, (charge price n:ℝ) ≤ factor * sharp n := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop 1, batch_axis_count,
    paddedBatch_volume_eventually, groupDepth_batchOrder_eventually,
    (Real.tendsto_log_atTop.comp logLogN_tendsto).eventually_ge_atTop 41]
    with n hn hx hy count padded depth big
  let M := largeModulusAxes n
  let P := extent (paddedBatchAxes n) M.l
  let D := outerPackedDepth M.l (batchOrder n)
  let g := groupCount M.l
  have h : (charge price n:ℝ) ≤ (M.vol:ℝ)+P+D*((P:ℝ)*price g) := by
    exact_mod_cast charge_le increasing hn
  have hvol : (M.vol:ℝ) ≤ 4*(n:ℝ) := by
    exact_mod_cast (largeAxes_logSpec n hn).upper.le
  have hdepth : (D:ℝ) ≤ 100000000000 * logLogN n := by
    exact (show (D:ℝ) ≤ (groupDepth (batchOrder n):ℝ) by
      exact_mod_cast outerPackedDepth_le _ _).trans depth
  have hrate := grouped_price hx hy big count
  have hy0 : 0 ≤ logLogN n := zero_le_one.trans hy
  have main : (D:ℝ)*((P:ℝ)*price g) ≤
      (100000000000 * logLogN n) * ((37*(n:ℝ))*
        ((40*42^2)*Real.sqrt (logN n)*logLogN n^(3/2:ℝ)*
          Real.exp (Real.sqrt (Real.log (logLogN n))))) :=
    mul_le_mul hdepth (mul_le_mul padded hrate (Nat.cast_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have first : (M.vol:ℝ)+P ≤ 41*sharp n := by
    change (P:ℝ) ≤ _ at padded
    linarith [length_target hx hy]
  apply h.trans
  apply (add_le_add first main).trans
  unfold factor sharp
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.rpow_add_one (one_pos.trans_le hy).ne']
  exact le_of_eq (by ring)

private theorem padded {n N : ℕ} (h : n ≤ N ∧ N ≤ 2*n)
    (hn : 0 < n) (hx : 1 ≤ logN n) (hy : 1 ≤ logLogN n) :
    sharp N ≤ (128 * Real.exp 1) * sharp n := by
  have logStep {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hu : y ≤ 2*x)
      (hl : 1 ≤ Real.log x) :
      Real.log x ≤ Real.log y ∧ Real.log y ≤ 2*Real.log x := by
    have k := Real.log_le_log (hx.trans_le hxy) hu
    rw [Real.log_mul (by norm_num) hx.ne'] at k
    exact ⟨Real.log_le_log hx hxy,
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have hw : (N:ℝ) ≤ 2*n := by exact_mod_cast h.2
  have hx0 : 0 < logN n := one_pos.trans_le hx
  have px := logStep (by exact_mod_cast hn : 0<(n:ℝ)) (by exact_mod_cast h.1) hw hx
  have py := logStep hx0 px.1 px.2 hy
  have hroot : Real.sqrt (logN N) ≤ 2 * Real.sqrt (logN n) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2),← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hxN : logN N ≤ 2*logN n := px.2
    linarith
  have hy' : 0 ≤ logLogN N := (zero_le_one.trans hy).trans py.1
  have hy0 : 0 ≤ logLogN n := zero_le_one.trans hy
  have w : (logLogN N)^(5/2:ℝ) ≤ 32*(logLogN n)^(5/2:ℝ) := by
    apply (Real.rpow_le_rpow hy' py.2 (by norm_num : (0:ℝ)≤5/2)).trans
    rw [Real.mul_rpow (by norm_num) hy0]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (5/2:ℝ) ≤ (5:ℕ))).trans (by rw [Real.rpow_natCast]; norm_num)
  have l : 0 ≤ Real.log (logLogN n) := Real.log_nonneg hy
  have t : 0 ≤ Real.log (logLogN N) := Real.log_nonneg (hy.trans py.1)
  have z := Real.log_le_log (show 0<logLogN N from one_pos.trans_le (hy.trans py.1)) py.2
  rw [Real.log_mul (by norm_num) (one_pos.trans_le hy).ne'] at z
  have b : Real.exp (Real.sqrt (Real.log (logLogN N))) ≤
      Real.exp 1*Real.exp (Real.sqrt (Real.log (logLogN n))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.sqrt_nonneg (Real.log (logLogN n)), Real.sq_sqrt l, Real.sq_sqrt t,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold sharp
  calc
    _ ≤ (2*(n:ℝ))*(2*Real.sqrt (logN n))*(32*(logLogN n)^(5/2:ℝ))*
        (Real.exp 1*Real.exp (Real.sqrt (Real.log (logLogN n)))) :=
      mul_le_mul (mul_le_mul (mul_le_mul hw hroot (by positivity) (by positivity))
        w (by positivity) (by positivity)) b (by positivity) (by positivity)
    _ = _ := by ring

theorem total {N : ℕ → ℕ} (h : ∀ n, n ≤ N n ∧ N n ≤ 2*n) (a b : CostWitness) :
    (fun n => ((method price).total 0 a b N n:ℝ)) =O[atTop] sharp := by
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (h n).1) tendsto_id
  have len : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ sharp n := by
    filter_upwards [logN_tendsto.eventually_ge_atTop 1,logLogN_tendsto.eventually_ge_atTop 1]
      with n hx hy using length_target hx hy
  have axis : ∀ᶠ n : ℕ in atTop, ((method price).axisCost 0 (N n):ℝ) ≤
      (factor*(128*Real.exp 1))*sharp n := by
    filter_upwards [grow.eventually charge_tail,eventually_gt_atTop (0:ℕ),
      logN_tendsto.eventually_ge_atTop 1,logLogN_tendsto.eventually_ge_atTop 1]
      with n H hn hx hy
    simp only [method]
    rw [mul_assoc factor]
    exact H.trans (mul_le_mul_of_nonneg_left (padded (h n) hn hx hy)
      (by unfold factor; positivity))
  simp only [FourierMethod.total, FourierMethod.stage]
  exact twoStageCost_isBigO (B:=fun d n => (method price).budget 0 d (N n))
    (methodBudget_isBigO_of_axis (method:=method price) (z:=0) h (batchLargeLen_eventually h) len axis) a b

end
end Pro9.B10.LineWalsh

end

section


namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open Modulus Timing Filter Asymptotics Real Pro9.Rate Finset
noncomputable section
set_option maxHeartbeats 400000

theorem old_saving (s : ℝ) (hs : s < 1/2) :
    powerFive =O[atTop] (fun n : ℕ => (n:ℝ) * (logN n)^(1-s)) := by
  apply IsBigO.of_bound 1
  have h := log_pow_le_rpow logN_tendsto 5 (p:=1-s-1/2) (c:=1) (by linarith) one_pos
  filter_upwards [h,logN_tendsto.eventually_gt_atTop 0,
    logLogN_tendsto.eventually_gt_atTop 0] with n hb hx hy
  rw [one_mul] at hb
  unfold powerFive
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,
    Real.sqrt_eq_rpow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.le (1/2))).trans
  rw [← Real.rpow_add hx,add_sub_cancel]

def Bounds (W : ℕ → ℕ) : Prop :=
  ((fun n => (W n:ℝ)) =O[atTop] powerFive) ∧
  (∀ C : ℝ, 0<C → (fun n => (W n:ℝ)) =O[atTop] score C) ∧
  (∀ s : ℝ, s < 1/2 → (fun n => (W n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ) * (logN n)^(1-s)))

theorem bounds {N : ℕ → ℕ} (h : ∀ n, n ≤ N n ∧ N n ≤ 2*n) (a b : CostWitness) :
    Bounds ((method price).total 0 a b N) :=
  let base := (total h a b).trans sharp_to_five
  ⟨base,fun _ hc => base.trans (powerFive_to_score hc),
    fun s hs => base.trans (old_saving s hs)⟩

theorem programs (engine : Runs Q64.walshBill) :
    (∃ order solver a b,
      DFTProgram order solver ((method price).total 0 a b id) ∧
      Bounds ((method price).total 0 a b id) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order solver a b,
      ConvProgram order solver ((method price).total 0 a b convLen) ∧
      Bounds ((method price).total 0 a b convLen) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n)) := by
  have prep := preparation positive increasing words
  constructor
  · obtain ⟨o,s,a,b,h,e⟩ := (kernel engine positive increasing).dftProgram prep
    exact ⟨o,s,a,b,h,bounds (N:=id) (fun n => ⟨le_rfl,by change n ≤ 2*n; omega⟩) a b,e⟩
  · obtain ⟨o,s,a,b,h,e⟩ := (kernel engine positive increasing).convolutionProgram prep
    exact ⟨o,s,a,b,h,bounds (N:=convLen) (fun n => by unfold convLen; omega) a b,e⟩

theorem without_i {bill : ℕ → ℕ}
    (h : ∀ (cl : Paint) (mode : Bool),
      Can mode (fun i : ℕ × Line => 2^i.1) (Ty.p Ty.w (bundle cl)) (bundle cl)
        (fun i => (i.1,Tape.tab (2^i.1) i.2))
        (fun i => Tape.tab (2^i.1) (WHT.walshLine i.1 i.2)) (fun i => bill i.1)) :
    Runs bill := fun cl mode => (Can.first.pair Can.second.snd).then_do (h cl mode)

end
end Pro9.B10.LineWalsh

end
