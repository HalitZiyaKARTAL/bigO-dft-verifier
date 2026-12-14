import Mathlib.Data.Nat.BitIndices
import Submission.M30
import Submission.M38
import Submission.M4
import Submission.M5
import Submission.M6
import Submission.M66
import Submission.M69
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M77

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 1: the rates of an action as finite sums

For a well-formed action (`depth+|owners| = |sizes|`), `actionRates g act (List.ofFn r)` is the
record of `Fin`-indexed sums `rateT`, `rateR`, `rateZ` below (`actionRates_ofFn`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

theorem zipWith_sum_getD {α β M : Type*} [AddCommMonoid M] (f : α → β → M) (l1 : List α) (l2 : List β) (n : ℕ)
    (h1 : l1.length = n) (h2 : l2.length = n) (a0 : α) (b0 : β) :
    (List.zipWith f l1 l2).sum = ∑ i : Fin n, f (l1.getD i a0) (l2.getD i b0) := by
  have e : List.zipWith f l1 l2 = List.ofFn fun i : Fin n => f (l1.getD i a0) (l2.getD i b0) := by
    apply List.ext_getElem
    · simp [h1, h2]
    · intro i hi1 hi2
      simp only [List.length_zipWith, h1, h2, min_self] at hi1
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by rw [h1]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [h2]; exact hi1)]
  rw [e, List.sum_ofFn]

theorem map_zip_sum_getD {α β M : Type*} [AddCommMonoid M] (f : α × β → M) (l1 : List α) (l2 : List β) (n : ℕ)
    (h1 : l1.length = n) (h2 : l2.length = n) (a0 : α) (b0 : β) :
    ((l1.zip l2).map f).sum = ∑ i : Fin n, f (l1.getD i a0, l2.getD i b0) := by
  have e : (l1.zip l2).map f = List.ofFn fun i : Fin n => f (l1.getD i a0, l2.getD i b0) := by
    apply List.ext_getElem
    · simp [h1, h2]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_zip, h1, h2, min_self] at hi1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by rw [h1]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [h2]; exact hi1)]
  rw [e, List.sum_ofFn]

section
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

/-- Owner rate of shell `d` (`0` on erased shells). -/
def rU (d : ℕ) : ℚ := (List.replicate act.depth (0:ℚ) ++ act.owners).getD d 0
/-- Visibility mask of shell `d`. -/
def rM (d : ℕ) : ℚ :=
  (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)).getD d 0
/-- Size fraction of shell `d`. -/
def rS (d : ℕ) : ℚ := g.sizes.getD d 0

variable (r : Fin g.sizes.length → ℝ)

def rateX : ℝ := ∑ d : Fin g.sizes.length, (rM act d : ℝ)*r d
def rateW : ℝ := ∑ d : Fin g.sizes.length, (rU act d : ℝ)*((rS g d : ℝ)-r d)
def rateP : ℝ := ∑ d : Fin g.sizes.length, (rM act d : ℝ)*((rS g d : ℝ)-r d)
def rateH : ℝ := ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*binomialEntropy 1 (rU act d)
def rateZ : ℝ := binomialEntropy ((g.c : ℝ)-1+rateX g act r+rateW g act r) (rateW g act r)
def rateT : ℝ := mixTableCost g.c g.v (g.sizes.take act.depth).sum (rateX g act r)+
  (binomialEntropy (rateP g act r) (rateW g act r)-rateH g act r)
def rateR : ℝ := ∑ d : Fin g.sizes.length, mixReadShellCost (rS g d) (rU act d) (rM act d) (r d)

theorem actionRates_ofFn (hlen : act.depth+act.owners.length = g.sizes.length) :
    actionRates g act (List.ofFn r) =
      ⟨rateT g act r, rateR g act r, rateZ g act r, mixOmega act.a act.k+g.xi⟩ := by
  have lu : (List.replicate act.depth (0:ℚ) ++ act.owners).length = g.sizes.length := by
    simp [hlen]
  have lm : (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).length =
      g.sizes.length := by simp [hlen]
  have lz : ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners)).length = g.sizes.length := by simp [lu, lm]
  have lr : (List.ofFn r).length = g.sizes.length := List.length_ofFn
  have gz : ∀ d : ℕ, d < g.sizes.length → ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners)).getD d
      (0,0) = (rM act d, rU act d) := by
    intro d hd
    rw [List.getD_eq_getElem _ _ (by rw [lz]; exact hd), List.getElem_zip]
    simp only [rM, rU]
    rw [List.getD_eq_getElem _ _ (by rw [lm]; exact hd), List.getD_eq_getElem _ _ (by rw [lu]; exact hd)]
  have gr : ∀ d : Fin g.sizes.length, (List.ofFn r).getD d 0 = r d := by
    intro d
    rw [List.getD_eq_getElem _ _ (by rw [lr]; exact d.isLt), List.getElem_ofFn]
  have ls : g.sizes.length = g.sizes.length := rfl
  have gs : ∀ d : Fin g.sizes.length, g.sizes.getD d 0 = rS g d := fun _ => rfl
  have gm : ∀ d : Fin g.sizes.length,
      (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).getD d 0 = rM act d :=
    fun _ => rfl
  have gu : ∀ d : Fin g.sizes.length,
      (List.replicate act.depth (0:ℚ) ++ act.owners).getD d 0 = rU act d := fun _ => rfl
  -- the pieces
  have hx : mixMaskDot (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ))
      (List.ofFn r) = rateX g act r := by
    unfold mixMaskDot rateX
    rw [zipWith_sum_getD _ _ _ _ lm lr 0 0]
    exact Finset.sum_congr rfl fun d _ => by rw [gm d, gr d]
  have hpd : ∀ a : ℚ × ℚ → ℚ, mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length (1:ℚ)).zip (List.replicate act.depth (0:ℚ) ++ act.owners)) a
      (List.ofFn r) = ∑ d : Fin g.sizes.length, (a (rM act d, rU act d) : ℝ)*r d := by
    intro a
    unfold mixProfileDot
    rw [zipWith_sum_getD _ _ _ _ lz lr (0,0) 0]
    exact Finset.sum_congr rfl fun d _ => by rw [gz d d.isLt, gr d]
  have hdot : ((mixDot g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) =
      ∑ d : Fin g.sizes.length, (rS g d : ℝ)*(rU act d : ℝ) := by
    have : mixDot g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) =
        ∑ d : Fin g.sizes.length, rS g d*rU act d := by
      unfold mixDot
      rw [map_zip_sum_getD _ _ _ _ ls lu 0 0]
      exact Finset.sum_congr rfl fun d _ => by rw [gs d, gu d]
    rw [this]; push_cast; rfl
  have haff : ∀ f : ℚ × ℚ → ℝ, mixAffinePrivateSum g.sizes (List.ofFn r)
      (List.map f ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)).zip
        (List.replicate act.depth (0:ℚ) ++ act.owners))) =
      ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*f (rM act d, rU act d) := by
    intro f
    have lmap : (List.map f ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
        (List.replicate act.depth 0 ++ act.owners))).length = g.sizes.length := by
      rw [List.length_map, lz]
    unfold mixAffinePrivateSum
    rw [zipWith_sum_getD _ _ _ _ ls lmap 0 (f (0,0)),
      zipWith_sum_getD _ _ _ _ lr lmap 0 (f (0,0)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [List.getD_map, gz d d.isLt, gr d, gs d]
    ring
  have hroute : (List.zipWith mixShellCost ((g.sizes.zip g.sizes).zip
      ((List.replicate act.depth (0:ℚ) ++ act.owners).zip
        (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)))) (List.ofFn r)).sum =
      rateR g act r := by
    have l2 : ((g.sizes.zip g.sizes).zip ((List.replicate act.depth (0:ℚ) ++ act.owners).zip
        (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)))).length =
        g.sizes.length := by simp only [List.length_zip, lu, lm, min_self]
    rw [zipWith_sum_getD _ _ _ _ l2 lr ((0,0),(0,0)) 0]
    unfold rateR
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [gr d, List.getD_eq_getElem _ _ (by rw [l2]; exact d.isLt)]
    simp only [List.getElem_zip]
    rw [← List.getD_eq_getElem _ (0:ℚ), ← List.getD_eq_getElem _ (0:ℚ),
      ← List.getD_eq_getElem _ (0:ℚ)]
    rfl
  unfold actionRates mixRates
  simp only []
  rw [hx, hpd, hpd, hroute, haff, haff, haff, hdot]
  dsimp only
  have eW : ∑ d : Fin g.sizes.length, (rS g d : ℝ)*(rU act d : ℝ) -
      ∑ d : Fin g.sizes.length, (rU act d : ℝ)*r d = rateW g act r := by
    unfold rateW; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have eU : ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*(rU act d : ℝ) = rateW g act r := by
    unfold rateW; exact Finset.sum_congr rfl fun d _ => by ring
  have eP : ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*(rM act d : ℝ) = rateP g act r := by
    unfold rateP; exact Finset.sum_congr rfl fun d _ => by ring
  rw [eW, eU, eP]
  rfl

theorem rM_eq (hlen : act.depth+act.owners.length = g.sizes.length) (d : ℕ) (hd : d < g.sizes.length) :
    rM act d = if act.depth ≤ d then 1 else 0 := by
  unfold rM
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_replicate]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

theorem rU_eq (d : ℕ) :
    rU act d = if act.depth ≤ d then act.owners.getD (d-act.depth) 0 else 0 := by
  unfold rU
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_replicate]
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

theorem rU_bounds (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (d : ℕ) : 0 ≤ rU act d ∧ rU act d ≤ 1 := by
  rw [rU_eq]
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases h : act.owners[d-act.depth]? with
    | none => simp
    | some u => simpa using hu u (List.mem_of_getElem? h)
  · simp

theorem rM_bounds (d : ℕ) : 0 ≤ rM act d ∧ rM act d ≤ 1 := by
  unfold rM
  rw [List.getD_eq_getElem?_getD]
  cases h : (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ))[d]? with
  | none => simp
  | some u =>
    have := List.mem_of_getElem? h
    simp only [List.mem_append, List.mem_replicate] at this
    rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

theorem rS_eq (d : Fin g.sizes.length) : rS g d = g.sizes.get d := by
  unfold rS; rw [List.getD_eq_getElem _ _ d.isLt]; rfl

end

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 2: Jensen for the action rates

On the box `0 ≤ r_d ≤ σ_d`, the rates `rateZ`, `rateT`, `rateR` are concave: a weighted mean
of rates is at most the rate of the weighted mean profile (`rateZ_jensen` etc.).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

section
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

/-- The weighted mean profile. -/
def avgP {I : Type*} [Fintype I] (w : I → ℝ) (x : I → Fin g.sizes.length → ℝ) :
    Fin g.sizes.length → ℝ := fun d => ∑ i, w i*x i d

/-- The box of profiles. -/
def InBox (r : Fin g.sizes.length → ℝ) : Prop := ∀ d, 0 ≤ r d ∧ r d ≤ (rS g d : ℝ)

variable {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (x : I → Fin g.sizes.length → ℝ)

include hw1 in
/-- Weighted means commute with affine forms. -/
theorem wsum_affine (a : ℝ) (b : Fin g.sizes.length → ℝ) :
    ∑ i, w i*(a+∑ d : Fin g.sizes.length, b d*x i d) = a+∑ d : Fin g.sizes.length, b d*avgP g w x d := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, avgP,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring

include hw1 in
theorem rateX_avg : rateX g act (avgP g w x) = ∑ i, w i*rateX g act (x i) := by
  have := wsum_affine g w hw1 x 0 (fun d => (rM act d : ℝ))
  simp only [zero_add] at this
  unfold rateX; rw [← this]

include hw1 in
theorem rateW_avg : rateW g act (avgP g w x) = ∑ i, w i*rateW g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rU act d : ℝ)*(rS g d : ℝ)) (fun d => -(rU act d : ℝ))
  unfold rateW
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, (rU act d : ℝ)*((rS g d : ℝ)-y d) =
      (∑ d : Fin g.sizes.length, (rU act d : ℝ)*(rS g d : ℝ))+∑ d : Fin g.sizes.length, -(rU act d : ℝ)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

include hw1 in
theorem rateP_avg : rateP g act (avgP g w x) = ∑ i, w i*rateP g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ)) (fun d => -(rM act d : ℝ))
  unfold rateP
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, (rM act d : ℝ)*((rS g d : ℝ)-y d) =
      (∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ))+∑ d : Fin g.sizes.length, -(rM act d : ℝ)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

include hw1 in
theorem rateH_avg : rateH g act (avgP g w x) = ∑ i, w i*rateH g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rS g d : ℝ)*binomialEntropy 1 (rU act d))
    (fun d => -binomialEntropy 1 (rU act d))
  unfold rateH
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-y d)*binomialEntropy 1 (rU act d) =
      (∑ d : Fin g.sizes.length, (rS g d : ℝ)*binomialEntropy 1 (rU act d))+∑ d : Fin g.sizes.length, -binomialEntropy 1 (rU act d)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

theorem take_sum_eq_q (k : ℕ) : (g.sizes.take k).sum =
    ∑ d : Fin g.sizes.length, if d.val < k then rS g d else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < g.sizes.length
    · rw [List.sum_take_succ _ _ hk, ih]
      have e : g.sizes[k] = ∑ d : Fin g.sizes.length, if d = ⟨k, hk⟩ then rS g d else 0 := by
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, rS]
        rw [List.getD_eq_getElem _ _ hk]
      rw [e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.val < k
      · have : d ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        simp [h1, Nat.lt_succ_of_lt h1, this]
      · by_cases h2 : d.val = k
        · have : d = ⟨k, hk⟩ := Fin.ext h2
          simp [h1, h2, this]
        · have : d ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h])
          have h3 : ¬ d.val < k+1 := by omega
          simp [h1, h3, this]
    · rw [List.take_of_length_le (show g.sizes.length ≤ k+1 by omega)]
      rw [List.take_of_length_le (show g.sizes.length ≤ k by omega)] at ih
      rw [ih]
      exact Finset.sum_congr rfl fun d _ => by
        have : d.val < k := by omega
        have : d.val < k+1 := by omega
        simp [*]

/-- Sizes of the erased prefix and of the visible shells. -/
theorem take_sum_eq (k : ℕ) : (((g.sizes.take k).sum : ℚ) : ℝ) =
    ∑ d : Fin g.sizes.length, if d.val < k then (rS g d : ℝ) else 0 := by
  rw [take_sum_eq_q]; push_cast
  exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

theorem one_sub_take (hs : g.sizes.sum = 1) (hlen : act.depth+act.owners.length = g.sizes.length) :
    1-(((g.sizes.take act.depth).sum : ℚ) : ℝ) = ∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ) := by
  have h1 : (1:ℝ) = ∑ d : Fin g.sizes.length, (rS g d : ℝ) := by
    have := take_sum_eq g g.sizes.length
    rw [List.take_length, hs] at this
    push_cast at this
    rw [this]; exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]
  rw [h1, take_sum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [rM_eq g act hlen d d.isLt]
  split_ifs <;> first | omega | (push_cast; ring)

theorem rU_le_rM (hlen : act.depth+act.owners.length = g.sizes.length)
    (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (d : Fin g.sizes.length) : rU act d ≤ rM act d := by
  rw [rM_eq g act hlen d d.isLt]
  have := (rU_bounds act hu d).2
  rw [rU_eq] at this ⊢
  split_ifs at this ⊢ <;> simp_all

section dom
variable (hlen : act.depth+act.owners.length = g.sizes.length)
  (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) {r : Fin g.sizes.length → ℝ} (hr : InBox g r)
include hlen hu hr

theorem rateX_nonneg : 0 ≤ rateX g act r :=
  Finset.sum_nonneg fun d _ => mul_nonneg (by exact_mod_cast (rM_bounds act d).1) (hr d).1

theorem rateW_nonneg : 0 ≤ rateW g act r :=
  Finset.sum_nonneg fun d _ => mul_nonneg (by exact_mod_cast (rU_bounds act hu d).1)
    (sub_nonneg.2 (hr d).2)

theorem rateW_le_P : rateW g act r ≤ rateP g act r :=
  Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast rU_le_rM g act hlen hu d) (sub_nonneg.2 (hr d).2)

end dom

variable (hlen : act.depth+act.owners.length = g.sizes.length)
  (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (hc : 1 ≤ g.c) (hs : g.sizes.sum = 1)
  (hbox : ∀ i, InBox g (x i))

include hw hw1 hlen hu hc hbox in
theorem rateZ_jensen : ∑ i, w i*rateZ g act (x i) ≤ rateZ g act (avgP g w x) := by
  unfold rateZ
  rw [rateX_avg g act w hw1 x, rateW_avg g act w hw1 x]
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  have := binomialEntropy_weighted_sum_le w
    (fun i => (g.c : ℝ)-1+rateX g act (x i)+rateW g act (x i)) (fun i => rateW g act (x i)) hw hw1
    (fun i => rateW_nonneg g act hlen hu (hbox i))
    (fun i => by linarith [rateX_nonneg g act hlen hu (hbox i)])
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1,
    one_mul]

include hw hw1 hlen hu hc hs hbox in
theorem rateT_jensen : ∑ i, w i*rateT g act (x i) ≤ rateT g act (avgP g w x) := by
  unfold rateT mixTableCost
  rw [rateX_avg g act w hw1 x, rateW_avg g act w hw1 x, rateP_avg g act w hw1 x,
    rateH_avg g act w hw1 x]
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  have hP : ∀ y, 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act y = rateP g act y := by
    intro y
    rw [one_sub_take g act hs hlen]
    unfold rateX rateP; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hk1 : ∀ i, 0 ≤ 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i) := by
    intro i; rw [hP]
    exact le_trans (rateW_nonneg g act hlen hu (hbox i)) (rateW_le_P g act hlen hu (hbox i))
  have hk2 : ∀ i, 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i) ≤
      (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ) := by
    intro i; linarith [rateX_nonneg g act hlen hu (hbox i)]
  have j1 := binomialEntropy_weighted_sum_le w
    (fun _ => (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
    (fun i => 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i)) hw hw1 hk1 hk2
  have eA : ∑ i, w i*((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ)) =
      (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
  have eB : ∑ i, w i*(1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i)) =
      1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-∑ i, w i*rateX g act (x i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [eA, eB] at j1
  have j2 := binomialEntropy_weighted_sum_le w (fun i => rateP g act (x i))
    (fun i => rateW g act (x i)) hw hw1 (fun i => rateW_nonneg g act hlen hu (hbox i))
    (fun i => rateW_le_P g act hlen hu (hbox i))
  have e2 : ∑ i, w i*(binomialEntropy g.c ((g.sizes.take act.depth).sum : ℚ)-
      binomialEntropy 1 ((g.sizes.take act.depth).sum : ℚ)-binomialEntropy g.c (1-(g.v : ℝ))-
      2*((g.v : ℝ)-rateX g act (x i))+binomialEntropy ((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
        (1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i))+
      (binomialEntropy (rateP g act (x i)) (rateW g act (x i))-rateH g act (x i))) =
      (binomialEntropy g.c ((g.sizes.take act.depth).sum : ℚ)-
      binomialEntropy 1 ((g.sizes.take act.depth).sum : ℚ)-binomialEntropy g.c (1-(g.v : ℝ))-
      2*((g.v : ℝ)-∑ i, w i*rateX g act (x i)))+
      ∑ i, w i*binomialEntropy ((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
        (1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i))+
      (∑ i, w i*binomialEntropy (rateP g act (x i)) (rateW g act (x i))-
        ∑ i, w i*rateH g act (x i)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw1, one_mul, Finset.mul_sum]
    ring
  rw [e2]
  linarith

include hw hw1 hlen hu hbox in
theorem rateR_jensen : ∑ i, w i*rateR g act (x i) ≤ rateR g act (avgP g w x) := by
  unfold rateR mixReadShellCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rM_bounds act d
  have hu' := rU_bounds act hu d
  have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
  have hu0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hu'.1
  have hu1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hu'.2
  have j := binomialEntropy_weighted_sum_le w (fun _ => (rS g d : ℝ))
    (fun i => x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)) hw hw1
    (fun i => by have := hbox i d; nlinarith)
    (fun i => by have := hbox i d; nlinarith)
  rw [← Finset.sum_mul, hw1, one_mul] at j
  have e : ∑ i, w i*(x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)) =
      avgP g w x d+(rU act d : ℝ)*((rS g d : ℝ)-avgP g w x d) := by
    calc ∑ i, w i*(x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))
        = ∑ i, ((1-(rU act d : ℝ))*(w i*x i d)+((rU act d : ℝ)*(rS g d : ℝ))*w i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (1-(rU act d : ℝ))*∑ i, w i*x i d+((rU act d : ℝ)*(rS g d : ℝ))*∑ i, w i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hw1]; unfold avgP; ring
  rw [e] at j
  have e2 : ∑ i, w i*((rM act d : ℝ)*(binomialEntropy (rS g d : ℝ)
      (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))-((rS g d : ℝ)-x i d)*binomialEntropy 1 (rU act d)+
      2*x i d)) = (rM act d : ℝ)*(∑ i, w i*binomialEntropy (rS g d : ℝ)
      (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))-((rS g d : ℝ)-avgP g w x d)*binomialEntropy 1 (rU act d)+
      2*avgP g w x d) := by
    calc _ = ∑ i, ((rM act d : ℝ)*(w i*binomialEntropy (rS g d : ℝ)
            (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)))+
          ((rM act d : ℝ)*binomialEntropy 1 (rU act d)+2*(rM act d : ℝ))*(w i*x i d)-
          ((rM act d : ℝ)*(rS g d : ℝ)*binomialEntropy 1 (rU act d))*w i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (rM act d : ℝ)*∑ i, w i*binomialEntropy (rS g d : ℝ)
            (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))+
          ((rM act d : ℝ)*binomialEntropy 1 (rU act d)+2*(rM act d : ℝ))*∑ i, w i*x i d-
          ((rM act d : ℝ)*(rS g d : ℝ)*binomialEntropy 1 (rU act d))*∑ i, w i := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = _ := by rw [hw1]; unfold avgP; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by linarith) hm0

end

section cont
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

theorem rateX_cont : Continuous (rateX g act) := by
  unfold rateX; fun_prop
theorem rateW_cont : Continuous (rateW g act) := by
  unfold rateW; fun_prop
theorem rateP_cont : Continuous (rateP g act) := by
  unfold rateP; fun_prop
theorem rateH_cont : Continuous (rateH g act) := by
  unfold rateH; fun_prop

theorem rateZ_cont : Continuous (rateZ g act) := by
  unfold rateZ
  exact continuous_binomialEntropy_comp
    ((continuous_const.add (rateX_cont g act)).add (rateW_cont g act)) (rateW_cont g act)

theorem rateT_cont : Continuous (rateT g act) := by
  unfold rateT mixTableCost
  refine Continuous.add ?_ (((continuous_binomialEntropy_comp (rateP_cont g act)
    (rateW_cont g act))).sub (rateH_cont g act))
  refine Continuous.add ?_ (continuous_binomialEntropy_comp continuous_const
    (continuous_const.sub (rateX_cont g act)))
  exact continuous_const.sub (continuous_const.mul (continuous_const.sub (rateX_cont g act)))

theorem rateR_cont : Continuous (rateR g act) := by
  unfold rateR mixReadShellCost
  refine continuous_finsetSum _ fun d _ => continuous_const.mul ?_
  refine Continuous.add (Continuous.sub (continuous_binomialEntropy_comp continuous_const ?_) ?_) ?_
  · exact (continuous_apply d).add (continuous_const.mul (continuous_const.sub (continuous_apply d)))
  · exact (continuous_const.sub (continuous_apply d)).mul continuous_const
  · exact continuous_const.mul (continuous_apply d)

end cont

end
end APSPResearch.Frontier

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 3: one unit

A unit `U` matching the geometry `g` (`sizes t = ⌊cum_t·h⌋`, `|n-c·h| ≤ 2`), an action, and a
profile `ρ ≤ shellSize`. Its counts are at most `2^(h·(rate(r̃)+η))`, where `r̃ d = min(ρ_d/h, σ_d)`
is the clamped normalized profile.

Part 1: geometry deviations (`shell_dev`, `prefix_dev`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- Uniform continuity of the binomial entropy on a box. -/
theorem bE_uc (R η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R →
    |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η := by
  obtain ⟨δ, hδ, h⟩ := uc_box (fun p : Fin 2 → ℝ => binomialEntropy (p 0) (p 1))
    (continuous_binomialEntropy_comp (continuous_apply 0) (continuous_apply 1)) R η hη
  refine ⟨δ, hδ, fun a b a' b' ha hb ha' hb' h1 h2 => ?_⟩
  have := h ![a, b] ![a', b'] (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
    (fun i => by fin_cases i <;> simpa)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith [le_abs_self (binomialEntropy a b-binomialEntropy a' b')]

section geo
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)

/-- Index of a unit shell among the geometry's shells. -/
def shI (d : Fin (U.L+1)) : Fin g.sizes.length := Fin.cast hL d

include hnn in
theorem cum_nonneg (t : ℕ) : (0:ℝ) ≤ (((g.sizes.take t).sum : ℚ) : ℝ) := by
  rw [take_sum_eq]
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs
  · rw [rS_eq]; exact_mod_cast hnn d
  · rfl


theorem cum_succ (d : Fin g.sizes.length) : (((g.sizes.take (d.val+1)).sum : ℚ) : ℝ) =
    (((g.sizes.take d.val).sum : ℚ) : ℝ)+(rS g d : ℝ) := by
  rw [List.sum_take_succ _ _ d.isLt, rS_eq]; push_cast; rfl

include hs in
theorem cum_full : (((g.sizes.take g.sizes.length).sum : ℚ) : ℝ) = 1 := by
  rw [List.take_length, hs]; simp

theorem floor_dev (x : ℝ) (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ)-x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]

include hsz hnn in
theorem prefix_dev (t : ℕ) (ht : t ≤ U.L) :
    |(U.sizes t : ℝ)-(((g.sizes.take t).sum : ℚ) : ℝ)*U.h| ≤ 1 := by
  rw [hsz t ht]
  exact floor_dev _ (mul_nonneg (cum_nonneg g hnn t) (Nat.cast_nonneg _))

include hsz hs hnn in
theorem shell_dev (d : Fin (U.L+1)) :
    |(U.shellSize d : ℝ)-(rS g (shI g U hL d) : ℝ)*U.h| ≤ 1 := by
  have hσ := cum_succ g (shI g U hL d)
  simp only [shI, Fin.val_cast] at hσ
  unfold UnitSpec.shellSize
  split_ifs with h
  · have hm : U.sizes d.val ≤ U.sizes (d.val+1) := U.hmono (Nat.le_succ _)
    rw [Nat.cast_sub hm, hsz _ (by omega), hsz _ (by omega)]
    have a1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn (d.val+1)) (Nat.cast_nonneg U.h))
    have a2 := Nat.lt_floor_add_one ((((g.sizes.take (d.val+1)).sum : ℚ) : ℝ)*U.h)
    have b1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn d.val) (Nat.cast_nonneg U.h))
    have b2 := Nat.lt_floor_add_one ((((g.sizes.take d.val).sum : ℚ) : ℝ)*U.h)
    have hv : ((shI g U hL d : Fin g.sizes.length) : ℕ) = d.val := rfl
    rw [hv, hσ]
    rw [hσ] at a1 a2
    rw [abs_le]; constructor <;> linarith
  · have hdL : d.val = U.L := by omega
    have hm : U.sizes U.L ≤ U.h := U.hsize
    rw [Nat.cast_sub hm, hsz _ le_rfl]
    have hfull := cum_full g hs
    rw [← hL] at hfull
    have e : (((g.sizes.take (U.L+1)).sum : ℚ) : ℝ) = (((g.sizes.take U.L).sum : ℚ) : ℝ)+
        (rS g (shI g U hL d) : ℝ) := by rw [← hdL]; exact hσ
    rw [hfull] at e
    have b1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn U.L) (Nat.cast_nonneg U.h))
    have b2 := Nat.lt_floor_add_one ((((g.sizes.take U.L).sum : ℚ) : ℝ)*U.h)
    have : (rS g (shI g U hL d) : ℝ) = 1-(((g.sizes.take U.L).sum : ℚ) : ℝ) := by linarith
    rw [this, abs_le]; constructor <;> nlinarith

end geo

section act
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d)

include hL hdep in
theorem uact_j : (unitActOf U ρ act).j = act.depth := by
  show min act.depth U.L = act.depth
  exact min_eq_left (by omega)

include hL hdep hu hρ in
theorem uact_w_dev (d : Fin (U.L+1)) :
    |((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d)| ≤ 1 := by
  have hj : min act.depth U.L = act.depth := min_eq_left (by omega)
  show |((if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0 : ℕ) : ℝ)-_| ≤ 1
  rw [hj, rU_eq]
  split_ifs with h
  · set q := act.owners.getD (d.val-act.depth) 0 with hq
    have hq01 : 0 ≤ q ∧ q ≤ 1 := by
      have := rU_bounds act hu d.val
      rw [rU_eq, if_pos h] at this; exact this
    set m := U.shellSize d-ρ d with hm
    have hqm : ⌊q*(m : ℚ)⌋₊ ≤ m := by
      have : q*(m : ℚ) ≤ m := by nlinarith [hq01.2, (Nat.cast_nonneg m : (0:ℚ) ≤ m)]
      exact_mod_cast (Nat.floor_le_floor this).trans (by simp)
    rw [min_eq_left hqm]
    have hmr : ((U.shellSize d : ℝ)-ρ d) = (m : ℝ) := by rw [hm, Nat.cast_sub (hρ d)]
    rw [hmr]
    have h0 : (0:ℚ) ≤ q*m := mul_nonneg hq01.1 (Nat.cast_nonneg _)
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one (q*(m : ℚ))
    have f1' : ((⌊q*(m : ℚ)⌋₊ : ℚ) : ℝ) ≤ ((q*m : ℚ) : ℝ) := by exact_mod_cast f1
    have f2' : ((q*m : ℚ) : ℝ) < ((⌊q*(m : ℚ)⌋₊ : ℚ) : ℝ)+1 := by exact_mod_cast f2
    push_cast at f1' f2' ⊢
    rw [abs_le]; constructor <;> linarith
  · simp

/-- The clamped normalized profile. -/
def rtP (d : Fin g.sizes.length) : ℝ :=
  min ((ρ (Fin.cast hL.symm d) : ℝ)/U.h) (rS g d)

theorem rtP_box (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) : InBox g (rtP g U hL ρ) := by
  intro d
  refine ⟨le_min (by positivity) ?_, min_le_right _ _⟩
  rw [rS_eq]; exact_mod_cast hnn d

end act

theorem sum_rS (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1) :
    ∑ d : Fin g.sizes.length, (rS g d : ℝ) = 1 := by
  have := take_sum_eq g g.sizes.length
  rw [List.take_length, hs] at this
  push_cast at this
  rw [this]; exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]

section dev
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d) (hpos : 0 < U.h)

theorem sum_shI (F : Fin g.sizes.length → ℝ) :
    ∑ d', F d' = ∑ d : Fin (U.L+1), F (shI g U hL d) :=
  (Fintype.sum_equiv (finCongr hL) _ _ fun _ => rfl).symm

include hsz hs hnn hpos in
theorem dev_s (d : Fin (U.L+1)) :
    |(U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ)| ≤ 1/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have := shell_dev g U hL hsz hs hnn d
  rw [show (U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ) =
    ((U.shellSize d : ℝ)-(rS g (shI g U hL d) : ℝ)*U.h)/U.h by field_simp, abs_div,
    abs_of_pos hh]
  exact div_le_div_of_nonneg_right this hh.le

include hsz hs hnn hρ hpos in
theorem dev_r (d : Fin (U.L+1)) :
    |(ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)| ≤ 1/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hs' := dev_s g U hL hsz hs hnn hpos d
  have hρ' : (ρ d : ℝ)/U.h ≤ (U.shellSize d : ℝ)/U.h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hρ d) hh.le
  have e : (ρ (Fin.cast hL.symm (shI g U hL d)) : ℝ) = ρ d := rfl
  unfold rtP; rw [e]
  rcases le_total ((ρ d : ℝ)/U.h) (rS g (shI g U hL d)) with h | h
  · rw [min_eq_left h, sub_self, abs_zero]; positivity
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    rw [abs_le] at hs'; linarith [hs'.2]

include hsz hs hnn hρ hL hdep hu hpos in
theorem dev_w (d : Fin (U.L+1)) :
    |((unitActOf U ρ act).w d : ℝ)/U.h-(rU act d : ℝ)*((rS g (shI g U hL d) : ℝ)-
      rtP g U hL ρ (shI g U hL d))| ≤ 3/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have h1 := uact_w_dev g U hL act hdep hu ρ hρ d
  have h2 := dev_s g U hL hsz hs hnn hpos d
  have h3 := dev_r g U hL hsz hs hnn ρ hρ hpos d
  have hub := rU_bounds act hu d
  have hu0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hub.1
  have hu1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hub.2
  have e1 : ((unitActOf U ρ act).w d : ℝ)/U.h-(rU act d : ℝ)*((rS g (shI g U hL d) : ℝ)-
      rtP g U hL ρ (shI g U hL d)) =
      (((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d))/U.h+
      (rU act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
        ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))) := by field_simp; ring
  rw [e1]
  have a1 : |(((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d))/U.h| ≤
      1/U.h := by
    rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right h1 hh.le
  have a2 : |(rU act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
      ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)))| ≤ 2/U.h := by
    rw [abs_mul, abs_of_nonneg hu0]
    have := abs_sub _ _ |>.trans (add_le_add h2 h3)
    have : |((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
      ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
      refine (abs_sub _ _).trans ?_; rw [show (2:ℝ)/U.h = 1/U.h+1/U.h by ring]
      exact add_le_add h2 h3
    calc (rU act d : ℝ)*_ ≤ 1*(2/U.h) := mul_le_mul hu1 this (abs_nonneg _) zero_le_one
      _ = 2/U.h := one_mul _
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (1:ℝ)/U.h+2/U.h := add_le_add a1 a2
    _ = (3:ℝ)/U.h := by ring

include hsz hs hnn hρ hL hdep hu hpos in
theorem devW : |((unitActOf U ρ act).wsum : ℝ)/U.h-rateW g act (rtP g U hL ρ)| ≤
    3*(U.L+1)/U.h := by
  unfold rateW UnitAct.wsum
  rw [sum_shI g U hL, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; rfl

/-- The key count of `unitSys_keys_le`. -/
def keyN : ℕ := (U.n-U.h)+∑ d : Fin (U.L+1),
  if (unitActOf U ρ act).j ≤ d.val then ρ d+(unitActOf U ρ act).w d else 0

include hL hdep hlen in
theorem keyN_cast : (keyN U act ρ : ℝ) = ((U.n-U.h : ℕ) : ℝ)+∑ d : Fin (U.L+1),
    ((rM act d : ℝ)*ρ d+((unitActOf U ρ act).w d : ℝ)) := by
  unfold keyN
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [uact_j g U hL act hdep ρ, rM_eq g act hlen d (by omega)]
  split_ifs with h
  · push_cast; ring
  · have := (unitActOf U ρ act).hw d (by rw [uact_j g U hL act hdep ρ]; omega)
    rw [this]; simp

include hsz hs hnn hρ hL hdep hu hpos hlen in
theorem devN (K : ℝ) (hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K) :
    |(keyN U act ρ : ℝ)/U.h-((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+
      rateW g act (rtP g U hL ρ))| ≤ (4*(U.L+1)+K)/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  rw [keyN_cast g U hL act hlen hdep ρ, Nat.cast_sub U.hh]
  have eX : rateX g act (rtP g U hL ρ) = ∑ d : Fin (U.L+1), (rM act d : ℝ)*rtP g U hL ρ (shI g U hL d) := by
    unfold rateX; rw [sum_shI g U hL]; rfl
  have hX : |(∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ)| ≤ (U.L+1)/U.h := by
    rw [eX, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d : Fin (U.L+1), |(rM act d : ℝ)*ρ d/U.h-(rM act d : ℝ)*rtP g U hL ρ (shI g U hL d)| ≤
        1/U.h := by
      intro d
      have hm := rM_bounds act d
      have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
      have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
      rw [show (rM act d : ℝ)*ρ d/U.h-(rM act d : ℝ)*rtP g U hL ρ (shI g U hL d) =
        (rM act d : ℝ)*((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)) by ring, abs_mul, abs_of_nonneg hm0]
      calc (rM act d : ℝ)*_ ≤ 1*(1/U.h) :=
            mul_le_mul hm1 (dev_r g U hL hsz hs hnn ρ hρ hpos d) (abs_nonneg _) zero_le_one
        _ = 1/U.h := one_mul _
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hN : |((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1)| ≤ K/U.h := by
    rw [show ((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1) = ((U.n : ℝ)-(g.c : ℝ)*U.h)/U.h by field_simp; ring,
      abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hn hh.le
  have hWs : (((unitActOf U ρ act).wsum : ℕ) : ℝ) = ∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ) := by
    unfold UnitAct.wsum; push_cast; rfl
  rw [hWs] at hW
  have e : ((U.n : ℝ)-U.h+∑ d : Fin (U.L+1), ((rM act d : ℝ)*ρ d+((unitActOf U ρ act).w d : ℝ)))/U.h-
      ((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+rateW g act (rtP g U hL ρ)) =
      (((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1))+
      ((∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ))+
      ((∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ))/U.h-rateW g act (rtP g U hL ρ)) := by
    rw [Finset.sum_add_distrib]; field_simp; ring
  rw [e]
  calc _ ≤ |((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1)|+
        |(∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ)|+
        |(∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ))/U.h-rateW g act (rtP g U hL ρ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K/U.h+(U.L+1)/U.h+3*(U.L+1)/U.h := add_le_add (add_le_add hN hX) hW
    _ = (4*(U.L+1)+K)/U.h := by ring

include hL hdep hlen in
theorem wsum_le_keyN : (unitActOf U ρ act).wsum ≤ keyN U act ρ := by
  unfold keyN UnitAct.wsum
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h
  · omega
  · rw [(unitActOf U ρ act).hw d (by omega)]

include hL hdep hlen in
/-- Keys of one unit group: `≤ 2·2^E(keyN, wsum)`. -/
theorem unit_keys_le (S : (unitActOf U ρ act).Sample) (hshape : (unitActOf U ρ act).Shaped ρ S)
    (gg : (unitActOf U ρ act).Grp S) :
    (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
      2*(2:ℝ)^(binomialEntropy (keyN U act ρ) (unitActOf U ρ act).wsum) := by
  have hC1 : 1 ≤ (keyN U act ρ).choose (unitActOf U ρ act).wsum :=
    Nat.choose_pos (wsum_le_keyN g U hL act hlen hdep ρ)
  have hC := choose_le_two_rpow (keyN U act ρ) (unitActOf U ρ act).wsum
  have hk : ((unitActOf U ρ act).unitSys ρ S).keys gg ≤
      1+(keyN U act ρ).choose (unitActOf U ρ act).wsum := by
    rcases gg with _ | ⟨p, ω, hω⟩
    · have he : IsEmpty {κ : UnitAct.RawKey U // (unitActOf U ρ act).FitsG ρ S none κ} :=
        ⟨fun x => x.2⟩
      show Fintype.card (Option {κ : UnitAct.RawKey U // (unitActOf U ρ act).FitsG ρ S none κ}) ≤ _
      rw [Fintype.card_option, Fintype.card_eq_zero]; omega
    · exact UnitAct.unitSys_keys_le_done _ ρ S hshape p ω (List.mem_toFinset.1 hω)
  have : (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
      1+((keyN U act ρ).choose (unitActOf U ρ act).wsum : ℝ) := by exact_mod_cast hk
  have h1 : (1:ℝ) ≤ ((keyN U act ρ).choose (unitActOf U ρ act).wsum : ℝ) := by exact_mod_cast hC1
  linarith

/-- Homogeneity at the unit scale. -/
theorem bE_scale (h : ℕ) (hpos : 0 < h) (N K : ℝ) :
    binomialEntropy N K = h*binomialEntropy (N/h) (K/h) := by
  have hh : (0:ℝ) < h := by exact_mod_cast hpos
  rw [← bE_homog _ _ _ hh, mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne']

theorem bE_one_mul (t u : ℝ) (ht : 0 ≤ t) : binomialEntropy t (u*t) = t*binomialEntropy 1 u := by
  rcases ht.lt_or_eq with ht | ht
  · rw [show u*t = t*u by ring, ← bE_homog t 1 u ht, mul_one]
  · subst ht; simp [binomialEntropy]

theorem shellSize_le (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold UnitSpec.shellSize
  split_ifs with h
  · have := U.hmono (show d.val+1 ≤ U.L by omega)
    have := U.hsize; omega
  · omega

include hsz hs hnn hρ hL hdep hu hpos in
/-- One visible shell of the route exponent. -/
theorem shell_route_dev (η1 δ : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 →
      |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hδ : 4/(U.h : ℝ) ≤ δ) (hδ1 : δ ≤ 1) (d : Fin (U.L+1)) :
    binomialEntropy (U.shellSize d) (((ρ d+(unitActOf U ρ act).w d : ℕ) : ℝ))-
      binomialEntropy (U.shellSize d-ρ d : ℕ) ((unitActOf U ρ act).w d)+2*ρ d ≤
    U.h*(binomialEntropy (rS g (shI g U hL d)) (rtP g U hL ρ (shI g U hL d)+(rU act d : ℝ)*
        ((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)))-
      ((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d))*binomialEntropy 1 (rU act d)+
      2*rtP g U hL ρ (shI g U hL d)+2*η1)+2 := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hbox := rtP_box g U hL ρ hnn (shI g U hL d)
  have hσ1 : ((rS g (shI g U hL d) : ℚ) : ℝ) ≤ 1 := by
    have := sum_rS g hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin g.sizes.length => ((rS g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast hnn i) (Finset.mem_univ _)
  have hub := rU_bounds act hu d
  have hu0 : (0:ℝ) ≤ ((rU act d : ℚ) : ℝ) := by exact_mod_cast hub.1
  have hu1 : ((rU act d : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hub.2
  have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
  have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
  have dw := abs_le.1 (dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d)
  have h1h : (1:ℝ)/U.h ≤ δ/4 := by
    rw [div_le_iff₀ hh] at hδ; rw [div_le_iff₀ hh]; linarith
  have h3h : (3:ℝ)/U.h = 3*(1/U.h) := by ring
  rw [h3h] at dw
  have hpr : ρ d ≤ U.shellSize d := hρ d
  have hsub : (((U.shellSize d-ρ d : ℕ) : ℝ))/U.h = (U.shellSize d : ℝ)/U.h-(ρ d : ℝ)/U.h := by
    rw [Nat.cast_sub hpr, sub_div]
  have hadd : (((ρ d+(unitActOf U ρ act).w d : ℕ) : ℝ))/U.h =
      (ρ d : ℝ)/U.h+((unitActOf U ρ act).w d : ℝ)/U.h := by push_cast; rw [add_div]
  set σ : ℝ := ((rS g (shI g U hL d) : ℚ) : ℝ)
  set r : ℝ := rtP g U hL ρ (shI g U hL d)
  set u : ℝ := ((rU act d : ℚ) : ℝ)
  set x : ℝ := (U.shellSize d : ℝ)/U.h
  set y : ℝ := (ρ d : ℝ)/U.h
  set z : ℝ := ((unitActOf U ρ act).w d : ℝ)/U.h
  set ε : ℝ := 1/U.h
  have hp0 : 0 ≤ u*(σ-r) := mul_nonneg hu0 (by linarith [hbox.2])
  have hp1 : u*(σ-r) ≤ σ-r := by nlinarith [hbox.2]
  have hr0 := hbox.1
  have hr1 := hbox.2
  have e1 := huc x (y+z) σ (r+u*(σ-r))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have e2 := huc (σ-r) (u*(σ-r)) (x-y) z
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [bE_one_mul _ _ (sub_nonneg.2 hr1)] at e2
  rw [bE_scale U.h hpos (U.shellSize d : ℝ), bE_scale U.h hpos (((U.shellSize d-ρ d : ℕ) : ℝ)),
    hsub, hadd]
  have hρh : (ρ d : ℝ) = U.h*y := by simp only [y]; field_simp
  have hε : (U.h : ℝ)*ε = 1 := by simp only [ε]; field_simp
  rw [hρh]
  have m1 := mul_le_mul_of_nonneg_left e1 hh.le
  have m2 := mul_le_mul_of_nonneg_left e2 hh.le
  have m3 := mul_le_mul_of_nonneg_left dr.2 hh.le
  nlinarith

end dev

theorem rateX_le_one (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hs : g.sizes.sum = 1) {r : Fin g.sizes.length → ℝ} (hr : InBox g r) : rateX g act r ≤ 1 := by
  rw [← sum_rS g hs]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rM_bounds act d
  have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
  have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
  nlinarith [hr d]

theorem rateW_le_one (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hs : g.sizes.sum = 1) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) {r : Fin g.sizes.length → ℝ}
    (hr : InBox g r) : rateW g act r ≤ 1 := by
  rw [← sum_rS g hs]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rU_bounds act hu d
  have hm1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
  have hm0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hm.1
  nlinarith [hr d]

/-- **Unit keys at rate `Z`.** -/
theorem unit_keys_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), (unitActOf U ρ act).Shaped ρ S →
      ∀ gg, (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
        (2:ℝ)^((U.h : ℝ)*(rateZ g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc ((g.c : ℝ)+2) (η/2) (by linarith)
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  refine ⟨max (⌈(4*(g.sizes.length : ℝ)+K)/δ⌉₊+1) (⌈2/η⌉₊+1), ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hshape gg
  have hN1 := le_of_max_le_left hN
  have hN2 := le_of_max_le_right hN
  have hpos : 0 < U.h := by omega
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hLr : ((U.L : ℝ)+1) = g.sizes.length := by exact_mod_cast hL
  have hK : (4*((U.L : ℝ)+1)+K)/U.h ≤ δ := by
    rw [hLr, div_le_iff₀ hh]
    have a := Nat.le_ceil ((4*(g.sizes.length : ℝ)+K)/δ)
    have b : ((⌈(4*(g.sizes.length : ℝ)+K)/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a
    nlinarith
  have hW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  have hNd := devN g U hL hsz hs hnn act hlen hdep hu ρ hρ hpos K hn
  have hbox := rtP_box g U hL ρ hnn
  have hX0 := rateX_nonneg g act hlen hu hbox
  have hW0 := rateW_nonneg g act hlen hu hbox
  have hX1 := rateX_le_one g act hs hbox
  have hW1 := rateW_le_one g act hs hu hbox
  have hK' : 3*((U.L : ℝ)+1)/U.h ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hh.le) hK
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ0' : δ ≤ δ0 := min_le_left _ _
  have i1 := abs_le.1 (hNd.trans hK)
  have i2 := abs_le.1 (hW.trans hK')
  have hE := huc ((keyN U act ρ : ℝ)/U.h) (((unitActOf U ρ act).wsum : ℝ)/U.h)
    ((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+rateW g act (rtP g U hL ρ)) (rateW g act (rtP g U hL ρ))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    ((hNd.trans hK).trans hδ0') ((hW.trans hK').trans hδ0')
  have h2 : (2:ℝ) ≤ (2:ℝ)^((U.h : ℝ)*(η/2)) := by
    have a := Nat.le_ceil (2/η)
    have b : ((⌈2/η⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN2
    have : (1:ℝ) ≤ (U.h : ℝ)*(η/2) := by
      rw [div_le_iff₀ hη] at a; nlinarith
    calc (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two this
  have hk := unit_keys_le g U hL act hlen hdep ρ S hshape gg
  rw [bE_scale U.h hpos] at hk
  calc (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ)
      ≤ 2*(2:ℝ)^((U.h : ℝ)*binomialEntropy ((keyN U act ρ : ℝ)/U.h)
          (((unitActOf U ρ act).wsum : ℝ)/U.h)) := hk
    _ ≤ (2:ℝ)^((U.h : ℝ)*(η/2))*(2:ℝ)^((U.h : ℝ)*(rateZ g act (rtP g U hL ρ)+η/2)) := by
        refine mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
          (by positivity)
        unfold rateZ
        exact mul_le_mul_of_nonneg_left hE hh.le
    _ = _ := by rw [← Real.rpow_add two_pos]; ring_nf

theorem poly_absorb (A a : ℝ) (ha : 0 ≤ a) (K : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → A*(a*m+4)^K ≤ (2:ℝ)^(γ*m) := by
  have hb : 0 < γ*Real.log 2 := mul_pos hγ (Real.log_pos one_lt_two)
  have ho := (isLittleO_pow_exp_pos_mul_atTop K hb).def
    (show (0:ℝ) < 1/(abs A*(a+4)^K+1) by positivity)
  obtain ⟨b, hb'⟩ := Filter.eventually_atTop.1 ho
  refine ⟨⌈max b 1⌉₊, fun m hm => ?_⟩
  have hm' : max b 1 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hm1 : (1:ℝ) ≤ m := (le_max_right _ _).trans hm'
  have h1 := hb' m ((le_max_left _ _).trans hm')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)] at h1
  have h2 : (a*m+4)^K ≤ (a+4)^K*(m : ℝ)^K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) K
  have h3 : (2:ℝ)^(γ*m) = Real.exp (γ*Real.log 2*m) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  rw [h3]
  have hP : 0 ≤ (a*m+4)^K := by positivity
  calc A*(a*m+4)^K ≤ abs A*((a+4)^K*(m : ℝ)^K) := mul_le_mul (le_abs_self A) h2 hP (abs_nonneg A)
    _ = (abs A*(a+4)^K)*(m : ℝ)^K := by ring
    _ ≤ (abs A*(a+4)^K+1)*(1/(abs A*(a+4)^K+1)*Real.exp (γ*Real.log 2*m)) := by
        apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = Real.exp (γ*Real.log 2*m) := by field_simp

theorem choose_le_choose_add (a b c : ℕ) : a.choose b ≤ (a+c).choose (b+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show a+(c+1) = (a+c)+1 by ring, show b+(c+1) = (b+c)+1 by ring, Nat.choose_succ_succ]
    omega

section ratio
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
  (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d)
include hfeas

theorem elig_pos : 0 < A.eligCount ρ := by
  unfold UnitAct.eligCount
  refine Nat.mul_pos (Finset.prod_pos fun d _ => ?_) (by positivity)
  split_ifs with h
  · exact Nat.choose_pos (by have := hfeas d h; omega)
  · exact one_pos

theorem elig_le_compat : A.eligCount ρ ≤ A.compatCount ρ := by
  unfold UnitAct.eligCount UnitAct.compatCount
  refine Nat.mul_le_mul (Finset.prod_le_prod' fun d _ => ?_) (Nat.pow_le_pow_right (by norm_num) ?_)
  · split_ifs with h
    · have := choose_le_choose_add (U.shellSize d-ρ d) (A.w d) (ρ d)
      rwa [Nat.sub_add_cancel (by have := hfeas d h; omega), add_comm (A.w d)] at this
    · rfl
  · unfold UnitAct.wsum
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with h
    · omega
    · rw [A.hw d (by omega)]

theorem compat_div_elig : (A.compatCount ρ : ℝ)/A.eligCount ρ ≤
    ∏ d : Fin (U.L+1), (if A.j ≤ d.val then (((U.shellSize d-ρ d : ℕ) : ℝ)+1)*
      (2:ℝ)^(binomialEntropy (U.shellSize d) (ρ d+A.w d : ℕ)-
        binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d) else 1) := by
  unfold UnitAct.eligCount UnitAct.compatCount UnitAct.wsum
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun d _ => by positivity) fun d _ => ?_
  split_ifs with h
  · have hf := hfeas d h
    have hc := choose_le_two_rpow (U.shellSize d) (ρ d+A.w d)
    rw [Nat.cast_add] at hc
    have he := two_rpow_le_choose (U.shellSize d-ρ d) (A.w d) (by omega)
    have hep : (0:ℝ) < ((U.shellSize d-ρ d).choose (A.w d) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_iff₀ (by positivity)]
    set C1 : ℝ := (((U.shellSize d).choose (ρ d+A.w d) : ℕ) : ℝ)
    set C2 : ℝ := (((U.shellSize d-ρ d).choose (A.w d) : ℕ) : ℝ)
    set P : ℝ := (2:ℝ)^(binomialEntropy (U.shellSize d) ((ρ d : ℝ)+(A.w d : ℝ)))
    set Q : ℝ := (2:ℝ)^(binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d))
    set F : ℝ := (4:ℝ)^(ρ d)
    set G : ℝ := (4:ℝ)^(A.w d)
    have hQ : 0 < Q := by positivity
    have e2 : (2:ℝ)^(2*(ρ d : ℝ)) = F := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    have hexp : (2:ℝ)^(binomialEntropy (U.shellSize d) ((ρ d : ℝ)+(A.w d : ℝ))-
        binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d) = P/Q*F := by
      rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, e2]
    rw [hexp, pow_add]
    have key : 1 ≤ ((((U.shellSize d-ρ d : ℕ) : ℝ)+1)*C2)/Q := (one_le_div hQ).2 he
    have hP0 : 0 ≤ P := by positivity
    calc C1*(F*G) ≤ P*(F*G) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ P*(F*G)*(((((U.shellSize d-ρ d : ℕ) : ℝ)+1)*C2)/Q) :=
          le_mul_of_one_le_right (by positivity) key
      _ = _ := by field_simp
  · rw [A.hw d (by omega)]; simp

end ratio

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 3b: volume and route of one unit

`vol_comb`: the key volume of a sampled unit system is at most
`8Λ(n+2)^j(h+1)^(L+2)·2^Φ`, where `Φ` is the entropy exponent of
`catalog · C(n-s_j, pout)4^(n-s_j-pout) · C(pout, W)/Π C(s_d-ρ_d, w_d)`.
`words_card_ge`: words with `k` private sites number at least `C(n,k)4^(n-k)`.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- A word from its ordinary sites and their letters. -/
def mkW {n : ℕ} (M : Finset (Fin n)) (g : {i // i ∈ M} → Bool × Bool) : Word n :=
  fun i => if h : i ∈ M then some (g ⟨i, h⟩) else none

theorem privSet_mkW {n : ℕ} (M : Finset (Fin n)) (g : {i // i ∈ M} → Bool × Bool) :
    privSet (mkW M g) = Mᶜ := by
  ext i; by_cases hi : i ∈ M <;> simp [privSet, mkW, hi]

theorem words_card_ge (n k : ℕ) (hk : k ≤ n) :
    n.choose k*4^(n-k) ≤ (Finset.univ.filter fun w : Word n => (privSet w).card = k).card := by
  let T := (Finset.powersetCard (n-k) (Finset.univ : Finset (Fin n))).sigma
    fun M => (Finset.univ : Finset ({i // i ∈ M} → Bool × Bool))
  have hT : T.card = n.choose k*4^(n-k) := by
    rw [Finset.card_sigma]
    have : ∀ M ∈ Finset.powersetCard (n-k) (Finset.univ : Finset (Fin n)),
        (Finset.univ : Finset ({i // i ∈ M} → Bool × Bool)).card = 4^(n-k) := by
      intro M hM
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.1 hM).2]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.choose_symm hk]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun x => mkW x.1 x.2) ?_ ?_
  · intro x hx
    have hM := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [privSet_mkW, Finset.card_compl, hM, Fintype.card_fin]; omega
  · rintro ⟨M, g⟩ _ ⟨M', g'⟩ _ he
    have he' : ∀ i, mkW M g i = mkW M' g' i := fun i => congrFun he i
    have hMM : M = M' := by
      ext i
      have := he' i
      by_cases h : i ∈ M <;> by_cases h' : i ∈ M' <;> simp_all [mkW]
    subst hMM
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨i, hi⟩
    have := he' i
    simpa [mkW, hi] using this

section comb
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

/-- Erased-shell entropy sum of the owner choices. -/
def hSum : ℝ := ∑ d : Fin (U.L+1),
  if A.j ≤ d.val then binomialEntropy ((U.shellSize d-ρ d : ℕ) : ℝ) (A.w d) else 0

theorem shell_prod_le (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (2:ℝ)^(hSum A ρ) ≤ ((U.h : ℝ)+1)^(U.L+1)*
      ((∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1 : ℕ) : ℝ) := by
  unfold hSum
  rw [Real.rpow_sum_of_pos two_pos, Nat.cast_prod]
  have : ((U.h : ℝ)+1)^(U.L+1) = ∏ _d : Fin (U.L+1), ((U.h : ℝ)+1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun d _ => by positivity) fun d _ => ?_
  split_ifs with h
  · have hf := hfeas d h
    have he := two_rpow_le_choose (U.shellSize d-ρ d) (A.w d) (by omega)
    have hs := shellSize_le U d
    have h1 : (((U.shellSize d-ρ d : ℕ) : ℝ)+1) ≤ (U.h : ℝ)+1 := by
      have : U.shellSize d-ρ d ≤ U.h := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    calc _ ≤ _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · simp

theorem elig_le_above (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1) ≤
      (A.pout ρ).choose A.wsum := by
  have := prod_choose_le_choose_sum Finset.univ
    (fun d : Fin (U.L+1) => if A.j ≤ d.val then U.shellSize d-ρ d else 0) A.w
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun d _ => ?_)) this
  split_ifs with h
  · rfl
  · rw [A.hw d (by omega)]; rfl

/-- The volume exponent. -/
def volExp : ℝ :=
  binomialEntropy U.n (U.sizes A.j)-binomialEntropy U.h (U.sizes A.j)+
    binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ)+2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)+
    binomialEntropy (A.pout ρ) A.wsum-hSum A ρ

theorem vol_comb (S : A.Sample) (hok : SampleOK A ρ S) (hρ : ∀ d, ρ d ≤ U.shellSize d)
    (hj : U.sizes A.j ≤ U.h) (hjL : A.j ≤ U.L)
    (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤
      8*UnitAct.listFactor U*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*(2:ℝ)^(volExp A ρ) := by
  set Λ : ℝ := (UnitAct.listFactor U : ℝ) with hΛ
  have hΛ1 : (1:ℝ) ≤ Λ := by
    simp only [hΛ, UnitAct.listFactor]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  set el' : ℕ := ∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1
  have hel'0 : 0 < el' := Finset.prod_pos fun d _ => by
    split_ifs with h
    · exact Nat.choose_pos (by have := hfeas d h; omega)
    · exact one_pos
  have hel'le := elig_le_above A ρ hfeas
  have hel : (A.eligCount ρ : ℝ) = el'*4^A.wsum := by
    unfold UnitAct.eligCount; simp only [el']; push_cast; rfl
  have hab : (A.aboveCount ρ : ℝ) = (A.pout ρ).choose A.wsum*4^A.wsum := by
    unfold UnitAct.aboveCount; push_cast; rfl
  have hel'r : (0:ℝ) < el' := by exact_mod_cast hel'0
  have h4 : (0:ℝ) < 4^A.wsum := by positivity
  set q : ℝ := ((A.pout ρ).choose A.wsum : ℝ)/el' with hq
  have hratio : (A.aboveCount ρ : ℝ)/A.eligCount ρ = q := by
    rw [hel, hab, hq]; field_simp
  have hq1 : 1 ≤ q := by
    rw [hq, one_le_div hel'r]; exact_mod_cast hel'le
  -- copies
  set Cm : ℕ := ⌊Λ*(q+1)⌋₊
  have hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cm := fun p κ =>
    Nat.le_floor (by have := hok.2.2.1 p κ; rw [hratio] at this; exact this)
  have hCm : (Cm : ℝ) ≤ Λ*(q+1) := Nat.floor_le (by positivity)
  have hvol := UnitAct.unitSys_volume_le_done A ρ S hok.2.1 hρ Cm hcopy
  have hvol' : (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤
      2*(U.catalog A.j).length*(((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ)*
        4^(U.n-U.sizes A.j-A.pout ρ))*Cm+1 := by
    have h2 := (Nat.cast_le (α := ℝ)).2 hvol
    push_cast at h2
    refine le_trans (le_of_eq ?_) h2
    exact (Nat.cast_sum _ _).symm
  -- catalog
  have hcat := UnitSpec.catalog_length_le_done U A.j hj
  set r1 : ℝ := (U.n.choose (U.sizes A.j) : ℝ)/U.h.choose (U.sizes A.j) with hr1
  have hCh : (0:ℝ) < U.h.choose (U.sizes A.j) := by exact_mod_cast Nat.choose_pos hj
  have hr1_1 : 1 ≤ r1 := by
    rw [hr1, one_le_div hCh]; exact_mod_cast Nat.choose_le_choose _ U.hh
  set B : ℝ := ((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ)*4^(U.n-U.sizes A.j-A.pout ρ) with hB
  have hpout : A.pout ρ ≤ U.n-U.sizes A.j := by
    have h1 : A.pout ρ ≤ ∑ d : Fin (U.L+1), (if A.j ≤ d.val then U.shellSize d else 0) :=
      Finset.sum_le_sum fun d _ => by split_ifs <;> omega
    rw [UnitSpec.sum_shellSize U A.j hjL] at h1
    have := U.hh; omega
  have hB1 : 1 ≤ B := by
    have : (1:ℝ) ≤ ((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hpout
    have : (1:ℝ) ≤ 4^(U.n-U.sizes A.j-A.pout ρ) := one_le_pow₀ (by norm_num)
    nlinarith
  have hn2 : (1:ℝ) ≤ ((U.n : ℝ)+2)^A.j := one_le_pow₀ (by linarith [(Nat.cast_nonneg U.n : (0:ℝ) ≤ U.n)])
  set R : ℝ := ((U.n : ℝ)+2)^A.j*r1*B*(4*Λ)*q with hR
  have hR1 : 1 ≤ R := by
    have a1 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1 := one_le_mul_of_one_le_of_one_le hn2 hr1_1
    have a2 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1*B := one_le_mul_of_one_le_of_one_le a1 hB1
    have a3 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1*B*(4*Λ) := one_le_mul_of_one_le_of_one_le a2 (by linarith)
    exact one_le_mul_of_one_le_of_one_le a3 hq1
  have hsum2R : (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤ 2*R := by
    have hcat' : ((U.catalog A.j).length : ℝ) ≤ ((U.n : ℝ)+2)^A.j*r1 := hcat
    have hCm' : (Cm : ℝ) ≤ 2*Λ*q := by nlinarith
    have hB0 : 0 ≤ B := by linarith
    have : 2*((U.catalog A.j).length : ℝ)*B*Cm ≤ R := by
      calc 2*((U.catalog A.j).length : ℝ)*B*Cm ≤ 2*(((U.n : ℝ)+2)^A.j*r1)*B*(2*Λ*q) := by
            gcongr
        _ = R := by rw [hR]; ring
    linarith
  -- entropy bounds of each factor
  have e1 : r1 ≤ (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*((U.h : ℝ)+1)/
      (2:ℝ)^(binomialEntropy U.h (U.sizes A.j)) := by
    have a := choose_le_two_rpow U.n (U.sizes A.j)
    have b := two_rpow_le_choose U.h (U.sizes A.j) hj
    rw [hr1, div_le_div_iff₀ hCh (by positivity)]
    calc (U.n.choose (U.sizes A.j) : ℝ)*(2:ℝ)^(binomialEntropy U.h (U.sizes A.j))
        ≤ (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*(((U.h : ℝ)+1)*U.h.choose (U.sizes A.j)) :=
          mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by ring
  have e2 : B ≤ (2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
      (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)) := by
    rw [hB, Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (choose_le_two_rpow _ _) (by positivity)
  have e3 : q ≤ (2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*((U.h : ℝ)+1)^(U.L+1)/
      (2:ℝ)^(hSum A ρ) := by
    have a := choose_le_two_rpow (A.pout ρ) A.wsum
    have b := shell_prod_le A ρ hfeas
    rw [hq, div_le_div_iff₀ hel'r (by positivity)]
    calc ((A.pout ρ).choose A.wsum : ℝ)*(2:ℝ)^(hSum A ρ)
        ≤ (2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*(((U.h : ℝ)+1)^(U.L+1)*el') :=
          mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by ring
  have hnL : ((U.n : ℝ)+2)^A.j ≤ ((U.n : ℝ)+2)^U.L :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg U.n : (0:ℝ) ≤ U.n)]) hjL
  have hexp : (2:ℝ)^(volExp A ρ) = (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))/
      (2:ℝ)^(binomialEntropy U.h (U.sizes A.j))*
      ((2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
      (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)))*
      ((2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)/(2:ℝ)^(hSum A ρ)) := by
    unfold volExp
    rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_sub two_pos]
    ring
  have hr10 : 0 ≤ r1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  calc _ ≤ 2*R := hsum2R
    _ = 8*Λ*((U.n : ℝ)+2)^A.j*r1*B*q := by rw [hR]; ring
    _ ≤ 8*Λ*((U.n : ℝ)+2)^U.L*((2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*((U.h : ℝ)+1)/
          (2:ℝ)^(binomialEntropy U.h (U.sizes A.j)))*
        ((2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
          (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)))*
        ((2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*((U.h : ℝ)+1)^(U.L+1)/(2:ℝ)^(hSum A ρ)) := by
        gcongr
    _ = _ := by rw [hexp, pow_succ ((U.h : ℝ)+1) (U.L+1)]; ring

end comb

section rcomb
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

/-- The route exponent. -/
def rSum : ℝ := ∑ d : Fin (U.L+1), if A.j ≤ d.val then
  binomialEntropy (U.shellSize d) (ρ d+A.w d : ℕ)-
    binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d else 0

theorem route_comb (S : A.Sample) (hok : SampleOK A ρ S)
    (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) (q : Word U.n) :
    (((A.unitSys ρ S).route q).card : ℝ) ≤
      2*UnitAct.listFactor U*((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ) := by
  have hel := elig_pos A ρ hfeas
  have hel' : (0:ℝ) < A.eligCount ρ := by exact_mod_cast hel
  have hc1 : 1 ≤ (A.compatCount ρ : ℝ)/A.eligCount ρ := by
    rw [one_le_div hel']; exact_mod_cast elig_le_compat A ρ hfeas
  have hprod : (A.compatCount ρ : ℝ)/A.eligCount ρ ≤ ((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ) := by
    refine (compat_div_elig A ρ hfeas).trans ?_
    unfold rSum
    rw [Real.rpow_sum_of_pos two_pos]
    have : ((U.h : ℝ)+1)^(U.L+1) = ∏ _d : Fin (U.L+1), ((U.h : ℝ)+1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun d _ => by split_ifs <;> positivity) fun d _ => ?_
    split_ifs with h
    · have hf := hfeas d h
      have hs := shellSize_le U d
      have h1 : (((U.shellSize d-ρ d : ℕ) : ℝ)+1) ≤ (U.h : ℝ)+1 := by
        have : U.shellSize d-ρ d ≤ U.h := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · simp
  have hΛ : (0:ℝ) ≤ UnitAct.listFactor U := by positivity
  rcases hp : A.prefixIdx q with _ | p
  · have : (A.unitSys ρ S).route q = ∅ := by
      unfold APSPResearch.Mix.UnitAct.unitSys; simp only [hp]
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have h1 : (((A.unitSys ρ S).route q).card : ℝ) ≤ A.routeCount ρ S p q := by
      exact_mod_cast UnitAct.unitSys_route_card A ρ S q p hp
    have h2 := hok.2.2.2 p q hp
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (UnitAct.listFactor U : ℝ)*(2*((A.compatCount ρ : ℝ)/A.eligCount ρ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hΛ
      _ ≤ (UnitAct.listFactor U : ℝ)*(2*(((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ))) := by gcongr
      _ = _ := by ring

end rcomb


private theorem urr_pow_comb (Y : ℝ) (G : ℕ) :
    2*Y^(G+7)*Y^G*(4:ℝ)^G = 2*(4:ℝ)^G*Y^(2*G+7) := by ring

private theorem urr_fin (V LF H X Ph W T Tg : ℝ)
    (hLF : 0 ≤ LF) (hH : 0 ≤ H) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hvc : V ≤ 2*LF*H*X) (hX : X ≤ T*W)
    (hpoly : 2*LF*H*W ≤ Ph) (hPT : Ph*T ≤ Tg) : V ≤ Tg := by
  have h2 : 0 ≤ 2*LF*H := by positivity
  have s1 : 2*LF*H*X ≤ 2*LF*H*(T*W) := mul_le_mul_of_nonneg_left hX h2
  have s2 : 2*LF*H*(T*W) = (2*LF*H*W)*T := by ring
  have s3 : (2*LF*H*W)*T ≤ Ph*T := mul_le_mul_of_nonneg_right hpoly hT
  linarith

/-- **Unit route at rate `R`.** -/
theorem unit_route_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), SampleOK (unitActOf U ρ act) ρ S →
      ∀ q, (((unitActOf U ρ act).unitSys ρ S).route q).card ≤
        (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  set G := g.sizes.length with hG
  have hG0 : (0:ℝ) < G := by
    have : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · exfalso; rw [hG, List.length_eq_zero_iff] at h; rw [h] at hs; simp at hs
      · exact h
    exact_mod_cast this
  set η1 := η/(4*G) with hη1
  have hη1p : 0 < η1 := by positivity
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc 3 η1 hη1p
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  obtain ⟨Np, hNp⟩ := poly_absorb (2*4^G) ((g.c : ℝ)+K+2) (by linarith) (2*G+7) (η/2) (by positivity)
  refine ⟨max (max (⌈4/δ⌉₊+1) Np) 1, ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hok q
  have hN1 : ⌈4/δ⌉₊+1 ≤ U.h := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN2 : Np ≤ U.h := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hpos : 0 < U.h := le_of_max_le_right hN
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hδh : 4/(U.h : ℝ) ≤ δ := by
    rw [div_le_iff₀ hh]
    have a := Nat.le_ceil (4/δ)
    have b : ((⌈4/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a; nlinarith
  have huc' : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 → |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ →
      binomialEntropy a b ≤ binomialEntropy a' b'+η1 := fun a b a' b' h1 h2 h3 h4 h5 h6 =>
    huc a b a' b' h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _))
  have hfeas := unitActOf_feasible U ρ act hρ
  have hrc := route_comb (unitActOf U ρ act) ρ S hok hfeas q
  -- the exponent
  have hj := uact_j g U hL act hdep ρ
  have hLr : ((U.L : ℝ)+1) = G := by rw [hG]; exact_mod_cast hL
  have hR : rSum (unitActOf U ρ act) ρ ≤ U.h*(rateR g act (rtP g U hL ρ)+2*G*η1)+2*G := by
    unfold rSum rateR
    rw [sum_shI g U hL]
    have : ∀ d : Fin (U.L+1), (if (unitActOf U ρ act).j ≤ d.val then
        binomialEntropy (U.shellSize d) (ρ d+(unitActOf U ρ act).w d : ℕ)-
          binomialEntropy (U.shellSize d-ρ d : ℕ) ((unitActOf U ρ act).w d)+2*ρ d else 0) ≤
        U.h*(mixReadShellCost (rS g (shI g U hL d)) (rU act (shI g U hL d)) (rM act (shI g U hL d))
          (rtP g U hL ρ (shI g U hL d))+2*η1)+2 := by
      intro d
      have hv : (shI g U hL d).val = d.val := rfl
      rw [hv, rM_eq g act hlen d (by omega)]
      unfold mixReadShellCost
      rw [hj]
      split_ifs with h
      · have := shell_route_dev g U hL hsz hs hnn act hdep hu ρ hρ hpos η1 δ huc' hδh
          (min_le_right _ _) d
        rw [hv] at this
        push_cast; push_cast at this; linarith
      · push_cast; nlinarith
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; rw [hLr]; ring
  -- the polynomial
  have hh1' : (1:ℝ) ≤ U.h := by exact_mod_cast hpos
  have hKh : K ≤ K*U.h := by have := mul_le_mul_of_nonneg_left hh1' hK0; linarith
  have hKh0 : 0 ≤ K*U.h := mul_nonneg hK0 hh.le
  have hch : (U.h : ℝ) ≤ (g.c : ℝ)*U.h := by
    have := mul_le_mul_of_nonneg_right hc' hh.le; linarith
  have hn' : (U.n : ℝ)+2 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith [(abs_le.1 hn).2]
  have hh1 : (U.h : ℝ)+1 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hX : (1:ℝ) ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hpoly : 2*(UnitAct.listFactor U : ℝ)*((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(2*(G : ℝ)) ≤
      (2:ℝ)^((η/2)*U.h) := by
    refine le_trans ?_ (hNp U.h hN2)
    have e4 : (2:ℝ)^(2*(G : ℝ)) = 4^G := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    rw [e4]
    have hΛ : (UnitAct.listFactor U : ℝ) ≤ (((g.c : ℝ)+K+2)*U.h+4)^(G+7) := by
      unfold UnitAct.listFactor; push_cast
      calc ((U.n : ℝ)+2)^(U.L+8) ≤ (((g.c : ℝ)+K+2)*U.h+4)^(U.L+8) :=
            pow_le_pow_left₀ (by positivity) hn' _
        _ = _ := by rw [hG, ← hL]
    have hH : ((U.h : ℝ)+1)^(U.L+1) ≤ (((g.c : ℝ)+K+2)*U.h+4)^G := by
      rw [hG, ← hL]; exact pow_le_pow_left₀ (by positivity) hh1 _
    calc 2*(UnitAct.listFactor U : ℝ)*((U.h : ℝ)+1)^(U.L+1)*4^G
        ≤ 2*(((g.c : ℝ)+K+2)*U.h+4)^(G+7)*(((g.c : ℝ)+K+2)*U.h+4)^G*4^G := by gcongr
      _ = 2*4^G*(((g.c : ℝ)+K+2)*U.h+4)^(2*G+7) := urr_pow_comb _ G
  have e2 : (2:ℝ)^(rSum (unitActOf U ρ act) ρ) ≤
      (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η/2))*(2:ℝ)^(2*(G : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (hR.trans (le_of_eq ?_))
    rw [hη1]; field_simp; ring
  have hPT : (2:ℝ)^((η/2)*U.h)*(2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η/2)) ≤
      (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq ?_)
    ring
  exact urr_fin _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    hrc e2 hpoly hPT

theorem bE_one_zero : binomialEntropy 1 0 = 0 := by simp [binomialEntropy]

section vdev
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d) (hpos : 0 < U.h)

include hsz hs hnn hρ hL hdep hlen hpos in
theorem devP : |((unitActOf U ρ act).pout ρ : ℝ)/U.h-rateP g act (rtP g U hL ρ)| ≤
    2*(U.L+1)/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have e1 : ((unitActOf U ρ act).pout ρ : ℝ) =
      ∑ d : Fin (U.L+1), (rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d) := by
    unfold UnitAct.pout; push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hj, rM_eq g act hlen d (by omega)]
    split_ifs with h
    · rw [Nat.cast_sub (hρ d)]; simp
    · simp
  have e2 : rateP g act (rtP g U hL ρ) = ∑ d : Fin (U.L+1),
      (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)) := by
    unfold rateP; rw [sum_shI g U hL]; rfl
  rw [e1, e2, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d : Fin (U.L+1), |(rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d)/U.h-
      (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
    intro d
    have hm := rM_bounds act d
    have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
    have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
    have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
    have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
    rw [show (rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d)/U.h-
        (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)) =
        (rM act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
          ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))) by field_simp; ring, abs_mul,
      abs_of_nonneg hm0]
    have : |((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
        ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
      rw [abs_le, show (2:ℝ)/U.h = 1/U.h+1/U.h by ring]; constructor <;> linarith
    calc _ ≤ (1:ℝ)*(2/U.h) := mul_le_mul hm1 this (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

include hsz hs hnn hρ hL hdep hu hpos in
theorem shell_H_dev (η1 δ : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 →
      |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hη1 : 0 ≤ η1) (hδ : 4/(U.h : ℝ) ≤ δ) (hδ1 : δ ≤ 1) (d : Fin (U.L+1)) :
    -(if (unitActOf U ρ act).j ≤ d.val then
        binomialEntropy ((U.shellSize d-ρ d : ℕ) : ℝ) ((unitActOf U ρ act).w d) else 0) ≤
      U.h*(-(((rS g (shI g U hL d) : ℚ) : ℝ)-rtP g U hL ρ (shI g U hL d))*
        binomialEntropy 1 ((rU act d : ℚ) : ℝ)+η1) := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have hbox := rtP_box g U hL ρ hnn (shI g U hL d)
  have hσ1 : ((rS g (shI g U hL d) : ℚ) : ℝ) ≤ 1 := by
    have := sum_rS g hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin g.sizes.length => ((rS g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast hnn i) (Finset.mem_univ _)
  rw [hj]
  split_ifs with h
  · have hub := rU_bounds act hu d
    have hu0 : (0:ℝ) ≤ ((rU act d : ℚ) : ℝ) := by exact_mod_cast hub.1
    have hu1 : ((rU act d : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hub.2
    have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
    have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
    have dw := abs_le.1 (dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d)
    have h1h : (1:ℝ)/U.h ≤ δ/4 := by
      rw [div_le_iff₀ hh] at hδ; rw [div_le_iff₀ hh]; linarith
    have h3h : (3:ℝ)/U.h = 3*(1/U.h) := by ring
    rw [h3h] at dw
    have hpr : ρ d ≤ U.shellSize d := hρ d
    have hsub : (((U.shellSize d-ρ d : ℕ) : ℝ))/U.h = (U.shellSize d : ℝ)/U.h-(ρ d : ℝ)/U.h := by
      rw [Nat.cast_sub hpr, sub_div]
    rw [bE_scale U.h hpos (((U.shellSize d-ρ d : ℕ) : ℝ)), hsub]
    set σ : ℝ := ((rS g (shI g U hL d) : ℚ) : ℝ)
    set r : ℝ := rtP g U hL ρ (shI g U hL d)
    set u : ℝ := ((rU act d : ℚ) : ℝ)
    set x : ℝ := (U.shellSize d : ℝ)/U.h
    set y : ℝ := (ρ d : ℝ)/U.h
    set z : ℝ := ((unitActOf U ρ act).w d : ℝ)/U.h
    set ε : ℝ := 1/U.h
    have hp0 : 0 ≤ u*(σ-r) := mul_nonneg hu0 (by linarith [hbox.2])
    have hp1 : u*(σ-r) ≤ σ-r := by nlinarith [hbox.2]
    have hr0 := hbox.1
    have hr1 := hbox.2
    have e2 := huc (σ-r) (u*(σ-r)) (x-y) z
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [bE_one_mul _ _ (sub_nonneg.2 hr1)] at e2
    have m2 := mul_le_mul_of_nonneg_left e2 hh.le
    nlinarith
  · have : rU act d = 0 := by rw [rU_eq, if_neg (by omega)]
    rw [this, Rat.cast_zero, bE_one_zero]
    simp only [neg_zero, mul_zero, zero_add]
    exact mul_nonneg hh.le hη1

theorem div_dev {N t K h : ℝ} (hh : 0 < h) (hd : |N-t*h| ≤ K) : |N/h-t| ≤ K/h := by
  rw [show N/h-t = (N-t*h)/h by field_simp, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right hd hh.le

theorem wsum_le_pout {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) :
    (unitActOf U ρ act).wsum ≤ (unitActOf U ρ act).pout ρ := by
  have hf := unitActOf_feasible U ρ act hρ
  unfold UnitAct.wsum UnitAct.pout
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h
  · have := hf d h; omega
  · rw [(unitActOf U ρ act).hw d (by omega)]

set_option maxHeartbeats 1600000 in
include hsz hs hnn hρ hL hdep hu hpos hlen in
theorem volExp_le (η1 δ R : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R →
      |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hη1 : 0 ≤ η1) (hR : (g.c : ℝ)+|(g.v : ℝ)|+3 ≤ R) (hc : (1:ℝ) ≤ g.c)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hδ : (3*((U.L : ℝ)+1)+8+K)/U.h ≤ δ) (hδ1 : δ ≤ 1)
    (hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K) (k : ℕ) (hk : |(k : ℝ)-(1-(g.v : ℝ))*U.h| ≤ 8) :
    volExp (unitActOf U ρ act) ρ-binomialEntropy U.n k-2*((U.n : ℝ)-k) ≤
      U.h*(rateT g act (rtP g U hL ρ)+((U.L : ℝ)+6)*η1)+2*(9+2*((U.L : ℝ)+1)) := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have hjL : act.depth ≤ U.L := by omega
  have hL0 : (0:ℝ) ≤ U.L := Nat.cast_nonneg _
  -- shells
  have hHs : -hSum (unitActOf U ρ act) ρ ≤
      U.h*(-rateH g act (rtP g U hL ρ)+((U.L : ℝ)+1)*η1) := by
    have hR3 : (3:ℝ) ≤ R := by linarith [abs_nonneg (g.v : ℝ)]
    have h4 : 4/(U.h : ℝ) ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hh.le) hδ
    have := fun d => shell_H_dev g U hL hsz hs hnn act hdep hu ρ hρ hpos η1 δ
      (fun a b a' b' h1 h2 h3 h4 h5 h6 => huc a b a' b' (h1.trans hR3) (h2.trans hR3)
        (h3.trans hR3) (h4.trans hR3) h5 h6) hη1 h4 hδ1 d
    unfold hSum rateH
    rw [sum_shI g U hL, ← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_neg_distrib]
    push_cast
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun d _ => by rw [neg_mul]; rfl
  -- quantities
  have hbox := rtP_box g U hL ρ hnn
  have hX0 := rateX_nonneg g act hlen hu hbox
  have hW0 := rateW_nonneg g act hlen hu hbox
  have hWP := rateW_le_P g act hlen hu hbox
  have hP : rateP g act (rtP g U hL ρ) =
      1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (rtP g U hL ρ) := by
    rw [one_sub_take g act hs hlen]
    unfold rateP rateX
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hdd0 := cum_nonneg g hnn act.depth
  -- naturals
  have hsj : U.sizes act.depth ≤ U.h := (U.hmono hjL).trans U.hsize
  have hpo : (unitActOf U ρ act).pout ρ ≤ U.h-U.sizes act.depth := by
    have h1 : (unitActOf U ρ act).pout ρ ≤
        ∑ d : Fin (U.L+1), (if (unitActOf U ρ act).j ≤ d.val then U.shellSize d else 0) :=
      Finset.sum_le_sum fun d _ => by split_ifs <;> omega
    rw [UnitSpec.sum_shellSize U _ (by rw [hj]; exact hjL), hj] at h1
    exact h1
  have hwp := wsum_le_pout ρ act hρ
  have hhn := U.hh
  -- deviations
  have dn := div_dev hh hn
  have dj := div_dev hh (prefix_dev g U hsz hnn act.depth hjL)
  have dP := devP g U hL hsz hs hnn act hlen hdep ρ hρ hpos
  have dW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  have dk := div_dev hh hk
  -- scale
  have s1 : binomialEntropy U.n (U.sizes (unitActOf U ρ act).j) =
      U.h*binomialEntropy ((U.n : ℝ)/U.h) ((U.sizes act.depth : ℝ)/U.h) := by
    rw [hj]; exact bE_scale U.h hpos _ _
  have s2 : binomialEntropy U.h (U.sizes (unitActOf U ρ act).j) =
      U.h*binomialEntropy 1 ((U.sizes act.depth : ℝ)/U.h) := by
    rw [hj, bE_scale U.h hpos, div_self hh.ne']
  have s3 : binomialEntropy ((U.n-U.sizes (unitActOf U ρ act).j : ℕ) : ℝ) ((unitActOf U ρ act).pout ρ) =
      U.h*binomialEntropy ((U.n : ℝ)/U.h-(U.sizes act.depth : ℝ)/U.h)
        (((unitActOf U ρ act).pout ρ : ℝ)/U.h) := by
    rw [hj, bE_scale U.h hpos, Nat.cast_sub (by omega), sub_div]
  have s4 : binomialEntropy ((unitActOf U ρ act).pout ρ) (unitActOf U ρ act).wsum =
      U.h*binomialEntropy (((unitActOf U ρ act).pout ρ : ℝ)/U.h)
        (((unitActOf U ρ act).wsum : ℝ)/U.h) := bE_scale U.h hpos _ _
  have s5 : binomialEntropy U.n k = U.h*binomialEntropy ((U.n : ℝ)/U.h) ((k : ℝ)/U.h) :=
    bE_scale U.h hpos _ _
  have s6 : (((U.n-U.sizes (unitActOf U ρ act).j-(unitActOf U ρ act).pout ρ : ℕ)) : ℝ) =
      (U.n : ℝ)-U.sizes act.depth-(unitActOf U ρ act).pout ρ := by
    rw [hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  unfold volExp
  rw [s1, s2, s3, s4, s5, s6]
  -- name everything
  set c : ℝ := ((g.c : ℚ) : ℝ) with hcdef
  set v : ℝ := ((g.v : ℚ) : ℝ) with hvdef
  set dd : ℝ := (((g.sizes.take act.depth).sum : ℚ) : ℝ) with hdddef
  set X := rateX g act (rtP g U hL ρ) with hXdef
  set W := rateW g act (rtP g U hL ρ) with hWdef
  set P := rateP g act (rtP g U hL ρ) with hPdef
  set H := rateH g act (rtP g U hL ρ) with hHdef
  set ε : ℝ := 1/U.h with hεdef
  have hhε : (U.h : ℝ)*ε = 1 := by rw [hεdef]; field_simp
  have hε0 : 0 < ε := by positivity
  have hεδ : (3*((U.L : ℝ)+1)+8+K)*ε ≤ δ := by
    rw [hεdef, mul_one_div]; exact hδ
  have hLε : 0 ≤ (U.L : ℝ)*ε := mul_nonneg hL0 hε0.le
  have hKε : 0 ≤ K*ε := mul_nonneg hK0 hε0.le
  have hε1 : ε ≤ δ/11 := by linarith
  set a1 : ℝ := (U.n : ℝ)/U.h with ha1
  set a2 : ℝ := (U.sizes act.depth : ℝ)/U.h with ha2
  set a3 : ℝ := ((unitActOf U ρ act).pout ρ : ℝ)/U.h with ha3
  set a4 : ℝ := ((unitActOf U ρ act).wsum : ℝ)/U.h with ha4
  set a5 : ℝ := (k : ℝ)/U.h with ha5
  have e1 : (U.n : ℝ) = U.h*a1 := by rw [ha1]; field_simp
  have e2 : (U.sizes act.depth : ℝ) = U.h*a2 := by rw [ha2]; field_simp
  have e3 : ((unitActOf U ρ act).pout ρ : ℝ) = U.h*a3 := by rw [ha3]; field_simp
  have e5 : (k : ℝ) = U.h*a5 := by rw [ha5]; field_simp
  rw [e1, e2, e3, e5]
  -- the deviations in ε
  have dn' := abs_le.1 (show |a1-c| ≤ K*ε by rw [hεdef]; linarith [dn, show K/U.h = K*(1/U.h) by ring])
  have dj' := abs_le.1 (show |a2-dd| ≤ ε by rw [hεdef]; exact dj)
  have dP' := abs_le.1 (show |a3-P| ≤ 2*((U.L : ℝ)+1)*ε by
    rw [hεdef, mul_one_div]; exact dP)
  have dW' := abs_le.1 (show |a4-W| ≤ 3*((U.L : ℝ)+1)*ε by
    rw [hεdef, mul_one_div]; exact dW)
  have dk' := abs_le.1 (show |a5-(1-v)| ≤ 8*ε by
    rw [hεdef, mul_one_div]; exact dk)
  -- ranges
  have ha20 : 0 ≤ a2 := by positivity
  have ha21 : a2 ≤ 1 := by rw [ha2, div_le_one hh]; exact_mod_cast hsj
  have ha30 : 0 ≤ a3 := by positivity
  have ha31 : a3 ≤ 1-a2 := by
    have : ((unitActOf U ρ act).pout ρ : ℝ) ≤ ((U.h-U.sizes act.depth : ℕ) : ℝ) := by exact_mod_cast hpo
    rw [Nat.cast_sub hsj] at this
    rw [ha3, ha2, div_le_iff₀ hh, sub_mul, div_mul_cancel₀ _ hh.ne', one_mul]; linarith
  have ha40 : 0 ≤ a4 := by positivity
  have ha43 : a4 ≤ a3 := by
    rw [ha4, ha3]; exact div_le_div_of_nonneg_right (by exact_mod_cast hwp) hh.le
  have ha50 : 0 ≤ a5 := by positivity
  have hv1 := neg_abs_le v
  have hv2 := le_abs_self v
  have hXP : X ≤ 1-dd := by linarith
  -- uniform continuity
  have hb : ∀ x : ℝ, -R ≤ x → x ≤ R → |x| ≤ R := fun x h1 h2 => abs_le.2 ⟨h1, h2⟩
  have t1 := huc a1 a2 c dd (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t2 := huc 1 dd 1 a2 (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t3 := huc (a1-a2) a3 (c-dd) P (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t4 := huc a3 a4 P W (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t5 := huc c (1-v) a1 a5 (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have m1 := mul_le_mul_of_nonneg_left t1 hh.le
  have m2 := mul_le_mul_of_nonneg_left t2 hh.le
  have m3 := mul_le_mul_of_nonneg_left t3 hh.le
  have m4 := mul_le_mul_of_nonneg_left t4 hh.le
  have m5 := mul_le_mul_of_nonneg_left t5 hh.le
  have hlin : U.h*a5-U.h*a2-U.h*a3 ≤ U.h*(X-v)+(9+2*((U.L : ℝ)+1)) := by
    have : a5-a2-a3 ≤ (X-v)+(9+2*((U.L : ℝ)+1))*ε := by linarith
    have := mul_le_mul_of_nonneg_left this hh.le
    have hLhε : (U.h : ℝ)*((U.L : ℝ)*ε) = U.L := by rw [mul_left_comm, hhε, mul_one]
    linarith
  unfold rateT mixTableCost
  rw [← hcdef, ← hvdef, ← hdddef, ← hXdef, ← hHdef, ← hPdef, ← hWdef]
  have hPe : (1:ℝ)-dd-X = P := by linarith
  rw [hPe]
  linarith

end vdev


private theorem uvr_pow_comb (Y : ℝ) (G : ℕ) :
    8*Y^(G+7)*Y^G*Y^(G+1)*Y*(4:ℝ)^(9+2*G) = 8*(4:ℝ)^(9+2*G)*Y^(3*G+9) := by ring

private theorem uvr_fin (V LF A B N1 C Q4 E1 E2 T W Ph Tf Tg X : ℝ)
    (hLF : 0 ≤ LF) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN1 : 0 ≤ N1) (hC : 0 ≤ C) (hQ : 0 ≤ Q4)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hvc : V ≤ 8*LF*A*B*X) (hX : X ≤ E1*E2*T*W) (hE1le : E1 ≤ N1*C) (hE2e : E2 = Q4)
    (hpoly : 8*LF*A*B*N1*W ≤ Ph) (hPT : Ph*T = Tf) (hTf : Tf ≤ Tg) :
    V ≤ (C*Q4)*Tg := by
  have h8 : 0 ≤ 8*LF*A*B := by positivity
  subst hE2e
  have s1 : 8*LF*A*B*X ≤ 8*LF*A*B*((N1*C)*E2*T*W) :=
    mul_le_mul_of_nonneg_left (hX.trans (by gcongr)) h8
  have s2 : 8*LF*A*B*((N1*C)*E2*T*W) = (8*LF*A*B*N1*W)*((C*E2)*T) := by ring
  have s3 : (8*LF*A*B*N1*W)*((C*E2)*T) ≤ Ph*((C*E2)*T) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  have s4 : Ph*((C*E2)*T) = (C*E2)*Tf := by rw [← hPT]; ring
  have s5 : (C*E2)*Tf ≤ (C*E2)*Tg := mul_le_mul_of_nonneg_left hTf (by positivity)
  linarith

/-- **Unit volume at rate `T`,** against the base words with `k ≈ (1-v)h` private sites. -/
theorem unit_vol_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), SampleOK (unitActOf U ρ act) ρ S →
      ∀ k : ℕ, k ≤ U.n → |(k : ℝ)-(1-(g.v : ℝ))*U.h| ≤ 8 →
      (∑ gg, (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ)) ≤
        ((U.n.choose k : ℝ)*4^(U.n-k))*(2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  set G := g.sizes.length with hG
  have hG0 : (0:ℝ) < G := by
    have : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · exfalso; rw [hG, List.length_eq_zero_iff] at h; rw [h] at hs; simp at hs
      · exact h
    exact_mod_cast this
  set η1 := η/(4*((G : ℝ)+5)) with hη1
  have hη1p : 0 < η1 := by positivity
  set R : ℝ := (g.c : ℝ)+|(g.v : ℝ)|+3 with hR
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc R η1 hη1p
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  obtain ⟨Np, hNp⟩ := poly_absorb (8*4^(9+2*G)) ((g.c : ℝ)+K+2) (by linarith) (3*G+9) (η/2) (by positivity)
  refine ⟨max (max (⌈(3*(G : ℝ)+8+K)/δ⌉₊+1) Np) 1, ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hok k hkn hk
  have hN1 : ⌈(3*(G : ℝ)+8+K)/δ⌉₊+1 ≤ U.h := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN2 : Np ≤ U.h := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hpos : 0 < U.h := le_of_max_le_right hN
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hLr : ((U.L : ℝ)+1) = G := by rw [hG]; exact_mod_cast hL
  have hδh : (3*((U.L : ℝ)+1)+8+K)/U.h ≤ δ := by
    rw [hLr, div_le_iff₀ hh]
    have a := Nat.le_ceil ((3*(G : ℝ)+8+K)/δ)
    have b : ((⌈(3*(G : ℝ)+8+K)/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a; nlinarith
  have huc' : ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R → |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ →
      binomialEntropy a b ≤ binomialEntropy a' b'+η1 := fun a b a' b' h1 h2 h3 h4 h5 h6 =>
    huc a b a' b' h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _))
  have hj := uact_j g U hL act hdep ρ
  have hjL : (unitActOf U ρ act).j ≤ U.L := by rw [hj]; omega
  have hsj : U.sizes (unitActOf U ρ act).j ≤ U.h := (U.hmono hjL).trans U.hsize
  have hvc := vol_comb (unitActOf U ρ act) ρ S hok hρ hsj hjL (unitActOf_feasible U ρ act hρ)
  have hve := volExp_le g U hL hsz hs hnn act hlen hdep hu ρ hρ hpos η1 δ R huc' hη1p.le le_rfl hc'
    K hK0 hδh (min_le_right _ _) hn k hk
  rw [hLr] at hve
  -- the base share
  have hb1 := two_rpow_le_choose U.n k hkn
  have hb2 : (2:ℝ)^(2*((U.n : ℝ)-k)) = 4^(U.n-k) := by
    rw [← Nat.cast_sub hkn, Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num,
      Real.rpow_natCast]
  have hexp : (2:ℝ)^(volExp (unitActOf U ρ act) ρ) ≤
      (2:ℝ)^(binomialEntropy U.n k)*(2:ℝ)^(2*((U.n : ℝ)-k))*
        (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+((G : ℝ)+5)*η1))*(2:ℝ)^(2*(9+2*(G : ℝ))) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (U.L : ℝ)+6 = G+5 := by linarith
    rw [this] at hve; linarith
  have hGη : ((G : ℝ)+5)*η1 = η/4 := by rw [hη1]; field_simp
  rw [hGη] at hexp
  -- polynomial
  have hh1' : (1:ℝ) ≤ U.h := by exact_mod_cast hpos
  have hKh : K ≤ K*U.h := by have := mul_le_mul_of_nonneg_left hh1' hK0; linarith
  have hKh0 : 0 ≤ K*U.h := mul_nonneg hK0 hh.le
  have hch : (U.h : ℝ) ≤ (g.c : ℝ)*U.h := by
    have := mul_le_mul_of_nonneg_right hc' hh.le; linarith
  have hn' : (U.n : ℝ)+2 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith [(abs_le.1 hn).2]
  have hh1 : (U.h : ℝ)+1 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hX : (1:ℝ) ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  set Y : ℝ := ((g.c : ℝ)+K+2)*U.h+4 with hY
  have hpoly : 8*(UnitAct.listFactor U : ℝ)*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*((U.n : ℝ)+1)*
      (2:ℝ)^(2*(9+2*(G : ℝ))) ≤ (2:ℝ)^((η/2)*U.h) := by
    refine le_trans ?_ (hNp U.h hN2)
    have e4 : (2:ℝ)^(2*(9+2*(G : ℝ))) = 4^(9+2*G) := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num]
      exact_mod_cast Real.rpow_natCast 4 (9+2*G)
    rw [e4]
    have hLG : U.L+1 = G := by rw [hG]; exact hL
    have h1 : (UnitAct.listFactor U : ℝ) ≤ Y^(G+7) := by
      unfold UnitAct.listFactor; push_cast
      calc ((U.n : ℝ)+2)^(U.L+8) ≤ Y^(U.L+8) := pow_le_pow_left₀ (by positivity) hn' _
        _ = _ := by congr 1; omega
    have h2 : ((U.n : ℝ)+2)^U.L ≤ Y^G :=
      (pow_le_pow_left₀ (by positivity) hn' _).trans (pow_le_pow_right₀ hX (by omega))
    have h3 : ((U.h : ℝ)+1)^(U.L+2) ≤ Y^(G+1) := by
      calc ((U.h : ℝ)+1)^(U.L+2) ≤ Y^(U.L+2) := pow_le_pow_left₀ (by positivity) hh1 _
        _ = _ := by congr 1; omega
    have h4 : (U.n : ℝ)+1 ≤ Y := by linarith
    calc 8*(UnitAct.listFactor U : ℝ)*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*((U.n : ℝ)+1)*4^(9+2*G)
        ≤ 8*Y^(G+7)*Y^G*Y^(G+1)*Y*4^(9+2*G) := by gcongr
      _ = 8*4^(9+2*G)*Y^(3*G+9) := uvr_pow_comb Y G
  have hexpT : (η/2)*U.h + (U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η/4) =
      (U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4) := by ring
  have hPT : (2:ℝ)^((η/2)*U.h) * (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η/4)) =
      (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4)) := by
    rw [← Real.rpow_add two_pos, hexpT]
  have hTf : (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4)) ≤
      (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η)) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left (show 3*η/4 ≤ η by linarith) hh.le
    nlinarith
  exact uvr_fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hvc hexp hb1 hb2 hpoly hPT hTf
end
end APSPResearch.Frontier



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 4: aggregation over the units of a class

`agg`: for a finite family of concave (Jensen on the box) continuous rate functions `Φ a`, the
`h`-weighted sum of the unit rates `Σ_f h_f Φ_{sel f}(x_f)` is at most
`(Σ_f h_f)·(Σ_a λ_a ψ_a + 2η)`, where `λ_a` is the fraction of units with action `a` and `ψ_a`
dominates `Φ_a` at the mean profile `mean_a` of the near-profiles `y_f`, once all `h_f` are large
and within `1` of each other.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
noncomputable section

/-- Weighted and plain means of nearby points are close. -/
theorem avg_close {F : ℕ} (A : Finset (Fin F)) (hA : A.Nonempty) (h : Fin F → ℕ) (δ : ℝ)
    (hN : ∀ f, (2:ℝ)/h f ≤ δ) (hpos : ∀ f, 0 < h f) (hh1 : ∀ f f', h f ≤ h f'+1)
    (x y : Fin F → ℝ) (hx : ∀ f, |x f| ≤ 1) (hxy : ∀ f, |x f-y f| ≤ 1/h f) :
    |(∑ f ∈ A, (h f : ℝ)/(∑ f' ∈ A, (h f' : ℝ))*x f)-(∑ f ∈ A, y f)/A.card| ≤ δ := by
  set H := ∑ f' ∈ A, (h f' : ℝ) with hH
  have hcard : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hhp : ∀ f, (0:ℝ) < h f := fun f => by exact_mod_cast hpos f
  have hHp : 0 < H := Finset.sum_pos (fun f _ => hhp f) hA
  have hδ2 : ∀ f, (1:ℝ)/h f ≤ δ/2 := fun f => by
    have := hN f; rw [div_le_iff₀ (hhp f)] at this ⊢; linarith
  have h1 : ∀ f, 1 ≤ δ/2*h f := fun f => by
    have := hδ2 f; rw [div_le_iff₀ (hhp f)] at this; linarith
  have hAH : (A.card : ℝ) ≤ δ/2*H := by
    rw [hH, Finset.mul_sum]
    calc (A.card : ℝ) = ∑ f ∈ A, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun f _ => h1 f
  have hw : ∀ f ∈ A, |(h f : ℝ)/H-1/A.card| ≤ 1/H := by
    intro f _
    have e : (h f : ℝ)/H-1/A.card = ((h f : ℝ)*A.card-H)/(H*A.card) := by field_simp
    have hs : |(h f : ℝ)*A.card-H| ≤ A.card := by
      have : (h f : ℝ)*A.card-H = ∑ f' ∈ A, ((h f : ℝ)-h f') := by
        rw [Finset.sum_sub_distrib, hH]; simp [mul_comm]
      rw [this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f' ∈ A, |(h f : ℝ)-h f'| ≤ ∑ f' ∈ A, (1:ℝ) := Finset.sum_le_sum fun f' _ => by
            have a1 : (h f : ℝ) ≤ h f'+1 := by exact_mod_cast hh1 f f'
            have a2 : (h f' : ℝ) ≤ h f+1 := by exact_mod_cast hh1 f' f
            exact abs_le.2 ⟨by linarith, by linarith⟩
        _ = A.card := by simp
    rw [e, abs_div, abs_of_pos (mul_pos hHp hcard), div_le_div_iff₀ (mul_pos hHp hcard) hHp]
    have := mul_le_mul_of_nonneg_right hs hHp.le
    linarith
  have e : (∑ f ∈ A, (h f : ℝ)/H*x f)-(∑ f ∈ A, y f)/A.card =
      (∑ f ∈ A, ((h f : ℝ)/H-1/A.card)*x f)+(∑ f ∈ A, (x f-y f))/A.card := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    field_simp; ring
  rw [e]
  have b1 : |∑ f ∈ A, ((h f : ℝ)/H-1/A.card)*x f| ≤ δ/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ A, |((h f : ℝ)/H-1/A.card)*x f| ≤ ∑ f ∈ A, 1/H := Finset.sum_le_sum fun f hf => by
          rw [abs_mul]
          calc _ ≤ 1/H*1 := mul_le_mul (hw f hf) (hx f) (abs_nonneg _) (by positivity)
            _ = 1/H := mul_one _
      _ = A.card/H := by simp [div_eq_mul_inv]
      _ ≤ δ/2 := by rw [div_le_iff₀ hHp]; exact hAH
  have b2 : |(∑ f ∈ A, (x f-y f))/A.card| ≤ δ/2 := by
    rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ A, |x f-y f| ≤ ∑ f ∈ A, δ/2 := Finset.sum_le_sum fun f _ => (hxy f).trans (hδ2 f)
      _ = δ/2*A.card := by simp [mul_comm]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ δ/2+δ/2 := add_le_add b1 b2
    _ = δ := by ring

/-- **Aggregation.** -/
theorem agg (g : PriceTreeReplay.Geometry) (hσ : ∀ d : Fin g.sizes.length, (rS g d : ℝ) ≤ 1)
    {α : Type} [Fintype α] [DecidableEq α]
    (Φ : α → (Fin g.sizes.length → ℝ) → ℝ) (hcont : ∀ a, Continuous (Φ a))
    (hjen : ∀ a (F : ℕ) (w : Fin F → ℝ) (x : Fin F → Fin g.sizes.length → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i, InBox g (x i)) → ∑ i, w i*Φ a (x i) ≤ Φ a (avgP g w x))
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (F : ℕ) (h : Fin F → ℕ) (sel : Fin F → α) (x y : Fin F → Fin g.sizes.length → ℝ)
      (ψ : α → ℝ), (∀ f, N ≤ h f) → (∀ f f', h f ≤ h f'+1) → (∀ f, InBox g (x f)) →
      (∀ f d, |x f d-y f d| ≤ 1/h f) →
      (∀ a, Φ a (fun d => (∑ f ∈ Finset.univ.filter (fun f => sel f = a), y f d)/
          (Finset.univ.filter (fun f => sel f = a)).card) ≤ ψ a) →
      (∀ a, |ψ a| ≤ |Φ a (fun d => (∑ f ∈ Finset.univ.filter (fun f => sel f = a), y f d)/
          (Finset.univ.filter (fun f => sel f = a)).card)|) →
      ∑ f, (h f : ℝ)*Φ (sel f) (x f) ≤
        (∑ f, (h f : ℝ))*(∑ a, ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F*ψ a+2*η) := by
  -- a bound on the rates near the box
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, ∀ a m, (∀ d, |m d| ≤ 2) → |Φ a m| ≤ B := by
    have : ∀ a, ∃ B : ℝ, ∀ m ∈ Metric.closedBall (0 : Fin g.sizes.length → ℝ) 2, ‖Φ a m‖ ≤ B :=
      fun a => (isCompact_closedBall _ _).exists_bound_of_continuousOn (hcont a).continuousOn
    choose Bf hBf using this
    refine ⟨∑ a, |Bf a|, fun a m hm => ?_⟩
    have hm' : m ∈ Metric.closedBall (0 : Fin g.sizes.length → ℝ) 2 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro d; rw [Real.norm_eq_abs]; exact hm d
    have := hBf a m hm'
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |Bf a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
  -- a common modulus of continuity
  obtain ⟨δ, hδp, huc⟩ : ∃ δ > 0, ∀ a (x y : Fin g.sizes.length → ℝ), (∀ i, |x i| ≤ 2) →
      (∀ i, |y i| ≤ 2) → (∀ i, |x i-y i| ≤ δ) → |Φ a x-Φ a y| ≤ η := by
    have := fun a => uc_box (Φ a) (hcont a) 2 η hη
    choose δf hδf hδ using this
    by_cases hne : Nonempty α
    · obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ δf Finset.univ_nonempty
      exact ⟨δf a0, hδf a0, fun a x y hx hy hxy =>
        hδ a x y hx hy fun i => (hxy i).trans (ha0 a (Finset.mem_univ _))⟩
    · exact ⟨1, one_pos, fun a => (hne ⟨a⟩).elim⟩
  refine ⟨max (⌈2/δ⌉₊+1) (⌈|B|/η⌉₊+1), ?_⟩
  intro F h sel x y ψ hN hh1 hbox hxy hψ hψB
  have hpos : ∀ f, 0 < h f := fun f => by have := le_of_max_le_left (hN f); omega
  have hhp : ∀ f, (0:ℝ) < h f := fun f => by exact_mod_cast hpos f
  have hN1 : ∀ f, (2:ℝ)/h f ≤ δ := fun f => by
    have a := Nat.le_ceil (2/δ)
    have b : ((⌈2/δ⌉₊ : ℕ) : ℝ)+1 ≤ h f := by exact_mod_cast le_of_max_le_left (hN f)
    rw [div_le_iff₀ (hhp f)]; rw [div_le_iff₀ hδp] at a; nlinarith
  have hN2 : ∀ f, |B| ≤ η*h f := fun f => by
    have a := Nat.le_ceil (|B|/η)
    have b : ((⌈|B|/η⌉₊ : ℕ) : ℝ)+1 ≤ h f := by exact_mod_cast le_of_max_le_right (hN f)
    rw [div_le_iff₀ hη] at a; nlinarith
  have hx1 : ∀ f d, |x f d| ≤ 1 := fun f d =>
    abs_le.2 ⟨by linarith [(hbox f d).1], (hbox f d).2.trans (hσ d)⟩
  have hy2 : ∀ f d, |y f d| ≤ 2 := fun f d => by
    have a := abs_le.1 (hxy f d)
    have b : (1:ℝ)/h f ≤ 1 := by rw [div_le_one (hhp f)]; exact_mod_cast hpos f
    have c := abs_le.1 (hx1 f d)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set M := ∑ f, (h f : ℝ) with hM
  -- per action
  have hact : ∀ a, ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)*Φ a (x f) ≤
      (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*(ψ a+η) := by
    intro a
    set A := Finset.univ.filter (fun f => sel f = a) with hA
    rcases A.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    set H := ∑ f ∈ A, (h f : ℝ) with hH
    have hHp : 0 < H := Finset.sum_pos (fun f _ => hhp f) hne
    set w : Fin F → ℝ := fun f => if sel f = a then (h f : ℝ)/H else 0 with hw
    have hw0 : ∀ f, 0 ≤ w f := fun f => by
      simp only [hw]; split_ifs
      · exact div_nonneg (hhp f).le hHp.le
      · exact le_rfl
    have hwA : ∀ (φ : Fin F → ℝ), ∑ f, w f*φ f = ∑ f ∈ A, (h f : ℝ)/H*φ f := by
      intro φ
      rw [hA, Finset.sum_filter]
      exact Finset.sum_congr rfl fun f _ => by simp only [hw]; split_ifs <;> simp
    have hw1 : ∑ f, w f = 1 := by
      have := hwA (fun _ => 1)
      simp only [mul_one] at this
      rw [this, ← Finset.sum_div, ← hH, div_self hHp.ne']
    have hj := hjen a F w x hw0 hw1 hbox
    rw [hwA] at hj
    have hclose : ∀ d, |avgP g w x d-(fun d => (∑ f ∈ A, y f d)/A.card) d| ≤ δ := by
      intro d
      have := avg_close A hne h δ hN1 hpos hh1 (fun f => x f d) (fun f => y f d) (fun f => hx1 f d)
        (fun f => hxy f d)
      unfold avgP
      rw [hwA (fun f => x f d)]
      exact this
    have hmean : ∀ d, |(fun d => (∑ f ∈ A, y f d)/A.card) d| ≤ 2 := by
      intro d
      have hc : (0:ℝ) < A.card := by exact_mod_cast hne.card_pos
      show |(∑ f ∈ A, y f d)/A.card| ≤ 2
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f ∈ A, |y f d| ≤ ∑ f ∈ A, (2:ℝ) := Finset.sum_le_sum fun f _ => hy2 f d
        _ = 2*A.card := by simp [mul_comm]
    have havg : ∀ d, |avgP g w x d| ≤ 2 := by
      intro d
      have := hclose d
      have m := hmean d
      unfold avgP
      rw [hwA (fun f => x f d)]
      have : |∑ f ∈ A, (h f : ℝ)/H*x f d| ≤ 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ f ∈ A, |(h f : ℝ)/H*x f d| ≤ ∑ f ∈ A, (h f : ℝ)/H := Finset.sum_le_sum fun f _ => by
              rw [abs_mul, abs_of_nonneg (div_nonneg (hhp f).le hHp.le)]
              calc _ ≤ (h f : ℝ)/H*1 := mul_le_mul_of_nonneg_left (hx1 f d)
                    (div_nonneg (hhp f).le hHp.le)
                _ = _ := mul_one _
          _ = 1 := by rw [← Finset.sum_div, ← hH, div_self hHp.ne']
      linarith
    have hu := huc a _ _ havg hmean hclose
    have h1 : Φ a (avgP g w x) ≤ ψ a+η := by
      have := (abs_le.1 hu).2; have := hψ a; linarith
    have : ∑ f ∈ A, (h f : ℝ)*Φ a (x f) = H*∑ f ∈ A, (h f : ℝ)/H*Φ a (x f) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (hj.trans h1) hHp.le
  -- sum over actions
  have hsplit : ∑ f, (h f : ℝ)*Φ (sel f) (x f) =
      ∑ a, ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)*Φ a (x f) := by
    rw [← Finset.sum_fiberwise Finset.univ sel]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.1 hf).2]
  rw [hsplit]
  refine (Finset.sum_le_sum fun a _ => hact a).trans ?_
  rcases Nat.eq_zero_or_pos F with hF | hF
  · subst hF; simp [hM]
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  -- H_a against M λ_a
  have hdev : ∀ a, |(∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))-
      M*((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F| ≤
      (Finset.univ.filter (fun f => sel f = a)).card := by
    intro a
    have e : (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))-
        M*((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F =
        ∑ f ∈ Finset.univ.filter (fun f => sel f = a), ((h f : ℝ)-M/F) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ f, |(h f : ℝ)-M/F| ≤ 1 := by
      intro f
      have e2 : (h f : ℝ)-M/F = (∑ f', ((h f : ℝ)-h f'))/F := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hM]; field_simp
      rw [e2, abs_div, abs_of_pos hFr, div_le_one hFr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f', |(h f : ℝ)-h f'| ≤ ∑ _f' : Fin F, (1:ℝ) := Finset.sum_le_sum fun f' _ => by
            have a1 : (h f : ℝ) ≤ h f'+1 := by exact_mod_cast hh1 f f'
            have a2 : (h f' : ℝ) ≤ h f+1 := by exact_mod_cast hh1 f' f
            exact abs_le.2 ⟨by linarith, by linarith⟩
        _ = F := by simp
    calc _ ≤ ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (1:ℝ) :=
          Finset.sum_le_sum fun f _ => this f
      _ = _ := by simp
  have hψb : ∀ a, |ψ a| ≤ |B| := fun a => (hψB a).trans ((hBd a _ fun d => by
    by_cases hne : (Finset.univ.filter (fun f => sel f = a)).Nonempty
    · have hc : (0:ℝ) < (Finset.univ.filter (fun f => sel f = a)).card := by
        exact_mod_cast hne.card_pos
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (2:ℝ) :=
            Finset.sum_le_sum fun f _ => hy2 f d
        _ = _ := by simp [mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp).trans (le_abs_self B))
  have hterm : ∀ a, (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*(ψ a+η) ≤
      M*(((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F*ψ a)+
      ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)*|B|+
      (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*η := by
    intro a
    have d := hdev a
    have p := hψb a
    set Ha := ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)
    set ca : ℝ := ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)
    have hca : 0 ≤ ca := Nat.cast_nonneg _
    have : (Ha-M*ca/F)*ψ a ≤ ca*|B| := by
      calc (Ha-M*ca/F)*ψ a ≤ |(Ha-M*ca/F)*ψ a| := le_abs_self _
        _ = |Ha-M*ca/F| * |ψ a| := abs_mul _ _
        _ ≤ ca*|B| := mul_le_mul d p (abs_nonneg _) hca
    have e : M*(ca/F*ψ a) = M*ca/F*ψ a := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (le_refl η) (show (0:ℝ) ≤ Ha from
      Finset.sum_nonneg fun f _ => (hhp f).le)
    linarith
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hfib : ∑ a, (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)) = M :=
    Finset.sum_fiberwise Finset.univ sel _
  have hcard : ∑ a, ((Finset.univ.filter (fun f => sel f = a)).card : ℝ) = F := by
    have := Finset.sum_fiberwise Finset.univ sel (fun _ => (1:ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hfib, hcard]
  have hFB : (F : ℝ)*|B| ≤ M*η := by
    rw [hM, Finset.sum_mul]
    calc (F : ℝ)*|B| = ∑ _f : Fin F, |B| := by simp
      _ ≤ _ := Finset.sum_le_sum fun f _ => by rw [mul_comm]; exact hN2 f
  linarith

end
end APSPResearch.Frontier

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`

A valid class is the product of its unit systems. Per unit, `unit_keys_rate`, `unit_vol_rate`
and `unit_route_rate` bound keys, volume and route at the rates of the clamped unit profile
`r̃_f`. `agg` sums them over units (h-weighted Jensen per action, then uniform continuity to
the mean profile). The base count is at least the product of the unit base shares for an
integer split `Σ k_f = mass - anchor` with `k_f ≈ (1-v)h_f` (`split_exists`, `baseCount_ge`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- An integer split of `T ≤ Σ h` proportional to `h`. -/
theorem split_exists {F : ℕ} (h : Fin F → ℕ) (T : ℕ) (hT : T ≤ ∑ f, h f) (hM : 0 < ∑ f, h f) :
    ∃ k : Fin F → ℕ, ∑ f, k f = T ∧ ∀ f, k f ≤ h f ∧
      |(k f : ℝ)-(T : ℝ)*h f/((∑ f, h f : ℕ) : ℝ)| < 1 := by
  set M := ∑ f, h f with hMdef
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set P : ℕ → ℕ := fun i => ∑ f : Fin F, if f.val < i then h f else 0 with hPdef
  set K : ℕ → ℕ := fun i => ⌊(T : ℝ)*P i/M⌋₊ with hKdef
  have hPmono : Monotone P := fun i j hij => Finset.sum_le_sum fun f _ => by
    split_ifs <;> omega
  have hKmono : Monotone K := fun i j hij => by
    simp only [hKdef]
    refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hMr.le)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hPmono hij) (Nat.cast_nonneg _)
  have hPsucc : ∀ f : Fin F, P (f.val+1) = P f.val+h f := by
    intro f
    simp only [hPdef]
    have : ∀ f' : Fin F, (if f'.val < f.val+1 then h f' else 0) =
        (if f'.val < f.val then h f' else 0)+(if f' = f then h f' else 0) := by
      intro f'
      by_cases h1 : f' = f
      · subst h1; simp
      · have : f'.val ≠ f.val := fun e => h1 (Fin.ext e)
        rw [if_neg h1]
        split_ifs <;> omega
    rw [Finset.sum_congr rfl fun f' _ => this f', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hPF : P F = M := Finset.sum_congr rfl fun f _ => by rw [if_pos f.isLt]
  have hP0 : P 0 = 0 := by simp [hPdef]
  have hKF : K F = T := by
    simp only [hKdef]; rw [hPF, mul_div_assoc, div_self hMr.ne', mul_one, Nat.floor_natCast]
  have hK0 : K 0 = 0 := by simp [hKdef, hP0]
  have hKle : ∀ i, (K i : ℝ) ≤ (T : ℝ)*P i/M := fun i => Nat.floor_le (by positivity)
  have hKgt : ∀ i, (T : ℝ)*P i/M-1 < K i := fun i => by
    have := Nat.lt_floor_add_one ((T : ℝ)*P i/M); linarith
  refine ⟨fun f => K (f.val+1)-K f.val, ?_, fun f => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => K (i+1)-K i) F, Finset.sum_range_tsub hKmono, hKF, hK0]
    rfl
  · have hc : ((K (f.val+1)-K f.val : ℕ) : ℝ) = (K (f.val+1) : ℝ)-K f.val :=
      Nat.cast_sub (hKmono (Nat.le_succ _))
    have hx : (T : ℝ)*P (f.val+1)/M-(T : ℝ)*P f.val/M = (T : ℝ)*h f/M := by
      rw [hPsucc]; push_cast; ring
    have a1 := hKle (f.val+1)
    have a2 := hKgt f.val
    have a3 := hKle f.val
    have a4 := hKgt (f.val+1)
    have hd : |(((K (f.val+1)-K f.val : ℕ)) : ℝ)-(T : ℝ)*h f/M| < 1 := by
      rw [hc, abs_lt]; constructor <;> linarith
    refine ⟨?_, hd⟩
    have hTh : (T : ℝ)*h f/M ≤ h f := by
      rw [div_le_iff₀ hMr, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (Nat.cast_nonneg _)
    have : ((K (f.val+1)-K f.val : ℕ) : ℝ) < h f+1 := by linarith [(abs_lt.1 hd).2]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- The base words are at least the product of the unit base shares. -/
theorem baseCount_ge {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (k : Fin F → ℕ)
    (hk : ∑ f, k f = fam.mass-anchor) (hkn : ∀ f, k f ≤ (fam.U f).n) :
    (∏ f, ((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)) ≤ fam.baseCount anchor := by
  have h1 : ∀ f, (fam.U f).n.choose (k f)*4^((fam.U f).n-k f) ≤
      Fintype.card {w : Word (fam.U f).n // (privSet w).card = k f} := fun f => by
    rw [Fintype.card_subtype]
    convert words_card_ge _ _ (hkn f)
  have h2 : Fintype.card (∀ f, {w : Word (fam.U f).n // (privSet w).card = k f}) ≤
      fam.baseCount anchor := by
    unfold UnitFam.baseCount
    refine Fintype.card_le_of_injective (fun b => ⟨fun f => (b f).1, ?_⟩) ?_
    · simp only [(b _).2]; exact hk
    · intro b b' he
      funext f
      exact Subtype.ext (congrFun (congrArg Subtype.val he) f)
  rw [Fintype.card_pi] at h2
  have : (∏ f, ((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)) ≤
      ((∏ f, Fintype.card {w : Word (fam.U f).n // (privSet w).card = k f} : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_le_prod (fun f _ => by positivity) fun f _ => by exact_mod_cast h1 f
  exact this.trans (by exact_mod_cast h2)

theorem prod_two_rpow_le {F : ℕ} (a : Fin F → ℝ) (b : Fin F → ℝ) (hb : ∀ f, 0 ≤ b f)
    (h : ∀ f, b f ≤ (2:ℝ)^(a f)) : ∏ f, b f ≤ (2:ℝ)^(∑ f, a f) := by
  rw [Real.rpow_sum_of_pos two_pos]
  exact Finset.prod_le_prod (fun f _ => hb f) fun f _ => h f

theorem abs_max_zero_le (t : ℝ) : |max 0 t| ≤ |t| := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left h, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right h]

theorem h2Mix_classCounts_done : stub_pi% @h2Mix_classCounts.stmt := by
  intro C ε hε F hF
  have hσ : ∀ d : Fin C.g.sizes.length, ((rS C.g d : ℚ) : ℝ) ≤ 1 := by
    intro d
    have := sum_rS C.g C.hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin C.g.sizes.length => ((rS C.g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast C.nonneg i) (Finset.mem_univ _)
  set η := ε/3 with hη
  have hηp : 0 < η := by positivity
  have hva := C.hvalid
  have hsh := C.hshape
  obtain ⟨Nk, hNk⟩ := unit_keys_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨Nr, hNr⟩ := unit_route_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨Nv, hNv⟩ := unit_vol_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨NZ, hNZ⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateZ C.g a.action)
    (fun a => rateZ_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateZ_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hc := C.hc) (hbox := hbox)) η hηp
  obtain ⟨NT, hNT⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateT C.g a.action)
    (fun a => rateT_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateT_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hc := C.hc) (hs := C.hs) (hbox := hbox)) η hηp
  obtain ⟨NR, hNR⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateR C.g a.action)
    (fun a => rateR_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateR_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hbox := hbox)) η hηp
  refine ⟨max (max (max Nk Nr) (max Nv NZ)) (max (max NT NR) 1), ?_⟩
  intro fam anchor hN hUM sel smp hsmp c hvc
  obtain ⟨hLm, hszm, hanc, hnm, hhm⟩ := hUM
  have hc0 : (0:ℝ) ≤ (C.g.c : ℝ) := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc)
  have hNf : ∀ f, Nk ≤ (fam.U f).h ∧ Nr ≤ (fam.U f).h ∧ Nv ≤ (fam.U f).h ∧ NZ ≤ (fam.U f).h ∧
      NT ≤ (fam.U f).h ∧ NR ≤ (fam.U f).h ∧ 1 ≤ (fam.U f).h := fun f => by
    have := hN f; omega
  have hLf : ∀ f, (fam.U f).L+1 = C.g.sizes.length := fun f => by rw [fam.hL f]; exact hLm
  have hszf : ∀ f, ∀ t ≤ (fam.U f).L,
      (fam.U f).sizes t = ⌊(((C.g.sizes.take t).sum : ℚ) : ℝ)*(fam.U f).h⌋₊ :=
    fun f t ht => hszm f t (by rw [← fam.hL f]; exact ht)
  have hpos : ∀ f, 0 < (fam.U f).h := fun f => (hNf f).2.2.2.2.2.2
  have hhp : ∀ f, (0:ℝ) < (fam.U f).h := fun f => by exact_mod_cast hpos f
  -- the profiles
  set x : Fin F → Fin C.g.sizes.length → ℝ := fun f => rtP C.g (fam.U f) (hLf f) (fam.clsρ c f)
    with hxdef
  set y : Fin F → Fin C.g.sizes.length → ℝ :=
    fun f d => (((c f (Fin.cast hLm.symm d) : ℕ)) : ℝ)/(fam.U f).h with hydef
  have hbox : ∀ f, InBox C.g (x f) := fun f => rtP_box C.g (fam.U f) (hLf f) _ C.nonneg
  have hxy : ∀ f d, |x f d-y f d| ≤ 1/(fam.U f).h := by
    intro f d
    have := dev_r C.g (fam.U f) (hLf f) (hszf f) C.hs C.nonneg (fam.clsρ c f) (hvc.2 f) (hpos f)
      (Fin.cast (hLf f).symm d)
    rw [abs_sub_comm]; exact this
  set mean : PriceTreeReplay.MenuAction C.g C.tree → Fin C.g.sizes.length → ℝ := fun a d =>
    (∑ f ∈ Finset.univ.filter (fun f => sel c f = a), y f d)/
      (Finset.univ.filter (fun f => sel c f = a)).card with hmean
  have hmp : ∀ a, actionRates C.g a.action (meanProf fam (sel c) c a) =
      ⟨rateT C.g a.action (mean a), rateR C.g a.action (mean a), rateZ C.g a.action (mean a),
        mixOmega a.action.a a.action.k+C.g.xi⟩ := by
    intro a
    unfold meanProf
    rw [List.ofFn_congr hLm]
    exact actionRates_ofFn C.g a.action _ (hva a).2
  have hRZ : (classRate C fam (sel c) c).Z =
      ∑ a, partWeight (sel c) a*max 0 (rateZ C.g a.action (mean a)) := by
    simp only [classRate, mixZBar, hmp]
  have hRT : (classRate C fam (sel c) c).table =
      ∑ a, partWeight (sel c) a*rateT C.g a.action (mean a) := by
    simp only [classRate, hmp]
  have hRR : (classRate C fam (sel c) c).route =
      ∑ a, partWeight (sel c) a*rateR C.g a.action (mean a) := by
    simp only [classRate, hmp]
  have hpw : ∀ a, partWeight (sel c) a =
      ((Finset.univ.filter (fun f => sel c f = a)).card : ℝ)/F := fun a => rfl
  simp only [hpw] at hRZ hRT hRR
  have aZ := hNZ F (fun f => (fam.U f).h) (sel c) x y (fun a => max 0 (rateZ C.g a.action (mean a)))
    (fun f => (hNf f).2.2.2.1) hhm hbox hxy (fun a => le_max_right _ _)
    (fun a => abs_max_zero_le _)
  have aT := hNT F (fun f => (fam.U f).h) (sel c) x y (fun a => rateT C.g a.action (mean a))
    (fun f => (hNf f).2.2.2.2.1) hhm hbox hxy (fun a => le_rfl) (fun a => le_rfl)
  have aR := hNR F (fun f => (fam.U f).h) (sel c) x y (fun a => rateR C.g a.action (mean a))
    (fun f => (hNf f).2.2.2.2.2.1) hhm hbox hxy (fun a => le_rfl) (fun a => le_rfl)
  set M : ℝ := ∑ f, ((fam.U f).h : ℝ) with hM
  have hMm : (fam.mass : ℝ) = M := by unfold UnitFam.mass; push_cast; rfl
  have hDm : ∀ t : ℝ, ((2:ℝ)^fam.mass)^t = (2:ℝ)^(M*t) := by
    intro t; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hMm]
  have hexp : ∀ (r : Fin F → ℝ) (A : ℝ), (∑ f, ((fam.U f).h : ℝ)*r f) ≤ M*(A+2*η) →
      (∑ f, ((fam.U f).h : ℝ)*(r f+η)) ≤ M*(A+ε) := by
    intro r A h
    have e : (∑ f, ((fam.U f).h : ℝ)*(r f+η)) = (∑ f, ((fam.U f).h : ℝ)*r f)+M*η := by
      rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [e]
    have : M*ε = M*(3*η) := by rw [hη]; ring
    nlinarith
  have hS : fam.classSys anchor (selPolicy C sel) smp c =
      MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)) := by
    unfold UnitFam.classSys; exact if_pos hvc
  unfold ClassCounts
  dsimp only
  rw [hS, hRZ, hRT, hRR, hDm, hDm, hDm]
  have hkeys : ∀ gp, ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
      (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).keys gp : ℝ) =
      ∏ f, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).keys (gp f) : ℝ) := by
    intro gp
    unfold MixSys.keys; rw [← Nat.cast_prod]; congr 1
    exact @Fintype.card_pi _ (fun f => ((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f)
      (smp c f)).K (gp f)) _ _ (fun f => MixSys.fK _ (gp f))
  refine ⟨fun gp => ?_, ?_, fun q => ?_⟩
  · -- keys
    rw [hkeys]
    refine (prod_two_rpow_le (fun f => ((fam.U f).h : ℝ)*(rateZ C.g (sel c f).action (x f)+η)) _
      (fun _ => by positivity) fun f => hNk (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action
        (hva _).2 (hva _).1 (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).1 (smp c f)
        (hsmp c hvc f).2.1 (gp f)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aZ)
  · -- volume
    have hanc_le : anchor ≤ fam.mass := by
      rw [← hvc.1]; unfold UnitFam.mass
      refine Finset.sum_le_sum fun f _ => ?_
      have := UnitSpec.sum_shellSize (fam.U f) 0 (Nat.zero_le _)
      simp only [Nat.zero_le, if_true, (fam.U f).hzero, Nat.sub_zero] at this
      rw [← this]; exact Finset.sum_le_sum fun d _ => hvc.2 f d
    have hMpos : 0 < ∑ f, (fam.U f).h :=
      Finset.sum_pos (fun f _ => hpos f) ⟨⟨0, hF⟩, Finset.mem_univ _⟩
    obtain ⟨k, hksum, hk⟩ := split_exists (fun f => (fam.U f).h) (fam.mass-anchor)
      (Nat.sub_le _ _) hMpos
    have hkn : ∀ f, k f ≤ (fam.U f).n := fun f => (hk f).1.trans (fam.U f).hh
    have hMr : (0:ℝ) < M := by rw [← hMm]; exact_mod_cast hMpos
    have hkdev : ∀ f, |(k f : ℝ)-(1-(C.g.v : ℝ))*(fam.U f).h| ≤ 8 := by
      intro f
      have h1 := (hk f).2
      have hcast : ((∑ f, (fam.U f).h : ℕ) : ℝ) = M := by rw [← hMm]; rfl
      have hT : ((fam.mass-anchor : ℕ) : ℝ) = M-anchor := by rw [Nat.cast_sub hanc_le, hMm]
      rw [hcast, hT] at h1
      have hhM : ((fam.U f).h : ℝ) ≤ M := Finset.single_le_sum (f := fun f => ((fam.U f).h : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ f)
      have hanc' := hanc
      rw [hMm] at hanc'
      have e : (M-anchor)*(fam.U f).h/M-(1-(C.g.v : ℝ))*(fam.U f).h =
          (fam.U f).h/M*((C.g.v : ℝ)*M-anchor) := by field_simp; ring
      have h2 : |((fam.U f).h : ℝ)/M*((C.g.v : ℝ)*M-anchor)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : ((fam.U f).h : ℝ)/M ≤ 1 := (div_le_one hMr).2 hhM
        have h3 : |(C.g.v : ℝ)*M-anchor| ≤ 2 := by rw [abs_sub_comm]; exact hanc'
        calc ((fam.U f).h : ℝ)/M*|(C.g.v : ℝ)*M-anchor| ≤ 1*2 :=
              mul_le_mul this h3 (abs_nonneg _) zero_le_one
          _ = 2 := one_mul _
      have := abs_sub_le (k f : ℝ) ((M-anchor)*(fam.U f).h/M) ((1-(C.g.v : ℝ))*(fam.U f).h)
      rw [e] at this; linarith
    have hsum : (∑ gp, ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).keys gp : ℝ)) =
        ∏ f, ∑ gg, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).keys gg : ℝ) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun gp _ => hkeys gp
    rw [hsum]
    calc _ ≤ ∏ f, ((((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f))*
          (2:ℝ)^(((fam.U f).h : ℝ)*(rateT C.g (sel c f).action (x f)+η))) :=
          Finset.prod_le_prod (fun f _ => Finset.sum_nonneg fun _ _ => by positivity) fun f _ =>
            hNv (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action (hva _).2 (hva _).1
              (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).2.2.1 (smp c f) (hsmp c hvc f) (k f)
              (hkn f) (hkdev f)
      _ = (∏ f, (((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)))*
          (2:ℝ)^(∑ f, ((fam.U f).h : ℝ)*(rateT C.g (sel c f).action (x f)+η)) := by
          rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos two_pos]
      _ ≤ _ := by
          refine mul_le_mul (baseCount_ge fam anchor k hksum hkn)
            (Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aT)) (by positivity)
            (by positivity)
  · -- route
    have hr : ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).route q).card =
        ∏ f, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).route (q f)).card :=
      Fintype.card_piFinset _
    rw [hr]; push_cast
    refine (prod_two_rpow_le (fun f => ((fam.U f).h : ℝ)*(rateR C.g (sel c f).action (x f)+η)) _
      (fun _ => by positivity) fun f => hNr (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action
        (hva _).2 (hva _).1 (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).2.1 (smp c f)
        (hsmp c hvc f) (q f)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aR)

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, part b2': sub-skeleton of `frontierH2Q3_owner`

## Native stages

Every record repeats the earlier pointers, so each stage reaches everything it reads.

| part | stage | size |
|---|---|---|
| `frontierH2Q3O_shells` | `H2ADicted' → H2Q3OCat`. For every `(τ,f,t ≤ L)`, the nested catalog `buildNestedMaskCatalog` of the unit (from the unit spec table). For every request: the unit words (partition rows plus query letters), the full path, the shell of every unit site, and the prefix index at every depth. Record `[fr,rd,cat,sh,pre]`. | L |
| `frontierH2Q3O_policy` | `H2Q3OCat → H2Q3OPol`. Enumerate the valid classes per partition (`ValidCls`: shell-wise counts summing to `anchor`). Write the computable policy (a fixed quota table on a ρ-net, then `chooseAssignment`) and the computable entry rule (a decidable rational domination test with margin `ε`). Record `+[pol]`. | M (native) + L (math) |
| `frontierH2Q3O_samples` | `H2Q3OPol → H2Q3OSmp`. For every `(τ, valid c, f, prefix)`, the fixed-point sampler `smpFix`. It is correct and `SampleOK` on every valid class for every input. The clock needs `h2Q3MargConst C ≤ ε·F`. Record `+[smp]`.
| `frontierH2Q3O_owners` | `H2Q3OSmp → H2Q3ORoutes`. For every request: enumerate its route (valid classes × routed sampled words per unit × its tag), number the groups by first appearance, write the group records with their descriptors `[τ,cls,(p_f,ω_f)_f]` and key lists, and the route list. For every anchor (`C(h,a)·4^a` per request): its owner (first eligible sampled word per unit) and key slot. Record `+[ng,grp,rOff,aOff]`. | XL |
| `frontierH2Q3O_marg` | `H2Q3ORoutes → H2Q3OMarg`. The marginal tables, by pre-aggregation to unit coordinates, padding to the class profile and per-unit Kronecker maps with outputs restricted to fitting keys (see the cost note below), then the copy of every group's keys for every column of the tag. Writes `[tag,entry,keys,valPtr]` records. Record `[fr,rd,ng,grp',rOff,aOff]`. Clock linear in `h2Q3MargWork`. | XL |

## Math parts

  Its parts are:
  * `h2Mix_menu_dec` (M), a copy of `h2Mix_menu_done` with ε, U and σ exported;
  * `h2Mix_policy_big` (M), a copy of `h2Mix_policy_done` with `m ≤ F`;
  * `h2Mix_pack_dec` (M), a copy of `h2Mix_pack_done` with `entC`.
* `h2Q3O_margCost` (L): `h2Q3MargWork ≤ KM·(h2Env+1)` on the regular set (see the cost note).
  **Proved** as `h2Q3O_margCost_done`.
* `h2Q3O_owned` (S/M): from `H2Q3OMarg` to `H2MOwned'`. The owner facts are
  `h2Mix_owner_correct`. The inventory is `H2MOwnerCost` at the stage's `sel`, `smp`
  and `entC`, after raising the menu threshold (`H2MMenu.withN`).
* Inside the stages: the policy rule is good (`h2Mix_policy`, computable variant); the entry rule
  dominates (`h2Mix_menu`, decidable variant); greedy samples are `SampleOK`
  (`unitSample_exists`, greedy variant).

**Cost risk (marg): resolved.** The certificate's `table` count is `R+A` (`mixRates`): the
marginal-table *volume* (prefix histories × outside words × erased-shell counts, relative to the
bank), plus replication `A = B(p,w)−C ≥ 0`. It pays neither of the two naive marginals.
* (a) Brute-force completions per group cost `Σ_g keys·(lost labels)·cols`.
* (b) One marginal per prefix, read off the bank, costs `bank·#prefixes`, that is `Dm^{R+lost}`
  relative to the bank. It overshoots `R+A` by the same lost-label factor.
* For each `(τ, valid class c)`, pre-aggregate the bank into unit coordinates and pad it to the
  full Cartesian array at the class profile (`h2Q3MargIn`). Bank slices themselves are not
  Cartesian, because caps are per site group.
* Apply the per-unit zero-one maps `word ↦ (prefix, rawKey)` one unit at a time, in increasing
  order of output/input ratio, with outputs restricted to keys that fit sampled words
  (`h2Q3MargOut`). By `h2Q3_sorted_prefix_sum_le`, every intermediate
  volume is at most `max(in, out)`.
* Each step costs the current volume times `|catalog_f|`, so the whole pass costs
  `(Σ_f|Pre_f|+1)·max(in,out)` per slice (`h2Q3MargWork`).
* The groups then copy their keys out of these tables (`(F+1)·Σ_g keys·cols`).
`in ≤ baseCount ≤ D.count` (the bank, paid in a2), and `tags·out ≤ Σ` over the class's groups
of keys (`MixSys.pi`), which the inventory bounds. The evaluation factor is
`2^{O(n_f)} = Dm^{O(c/F)}`, so it needs `h2Q3MargConst C ≤ ε·F` and `≤ σ_e·F`.
`W ≥ k+1` is not an issue: the menu's `hs`, `hZ` and `hStart` give
`U+B ≤ startup`. The math is the part `h2Q3O_margCost` (L). The marg stage
is stated with this clock: `S.K ≤ K₀·(KM+1)`, where `KM` bounds `h2Q3MargWork`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Codes -/

/-- Base-5 code of a unit word. -/
def h2Q3WordCode {n : ℕ} (w : Mix.Word n) : ℕ := ∑ j : Fin n, h2QLetter (w j)*5^j.val

/-- Bitmask of a set of unit positions. -/
def h2Q3Mask {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ j ∈ s, 2^j.val

/-- Fixed-width (`L+2`) words of a history: its mask, then levels `0..L` (padded with `∅`). -/
def h2Q3HistWords {n : ℕ} (L : ℕ) (h : Mix.Hist n) : List ℤ :=
  (h2Q3Mask h.1 : ℤ) :: (List.range (L+1)).map fun t => (h2Q3Mask (h.2.getD t ∅) : ℤ)

/-- Mixed-radix code of an incidence class. -/
def h2Q3ClsCode {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  ∑ f : Fin F, ∑ d : Fin (fam.L+1), (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val)

/-- Number of class codes. -/
def h2Q3NC {F : ℕ} (fam : Mix.UnitFam F) : ℕ := (fam.nmax+1)^(F*(fam.L+1))

/-- Prefix index of a unit word at depth `t` (`-1` if none). -/
def h2Q3Prefix (U : Mix.UnitSpec) (t : ℕ) (q : Mix.Word U.n) : ℤ :=
  match U.fullPath q with
  | none => -1
  | some p => match (U.catalog t).finIdxOf? (Mix.histTrunc U.L t p) with
    | none => -1
    | some k => (k.val : ℤ)

/-- Words of a raw key: the code of its outside word and of its erased counts. -/
def h2Q3RawKeyWords (U : Mix.UnitSpec) (κ : Mix.UnitAct.RawKey U) : List ℤ :=
  [(h2Q3WordCode κ.1 : ℤ), ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ)]

/-! ## b2-internal formats -/

/-- The unit catalogs at `cat`: per `(τ,f,t ≤ L)` a pointer and a length, the histories in
fixed-width words. -/
def H2Q3OCatAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (cat fr : ℕ) : Prop :=
  cat+T*F*(L+1)*2 ≤ fr ∧ oracleLightDenseSpan live cat (T*F*(L+1)*2) ∧
  ∀ (τ : Fin T) (f : Fin F) (t : Fin (L+1)), ∃ ptr : ℕ,
    Seg mem (cat+((τ.val*F+f.val)*(L+1)+t.val)*2)
      [(ptr : ℤ),((((G.fam τ).U f).catalog t.val).length : ℤ)] ∧
    Seg mem ptr ((((G.fam τ).U f).catalog t.val).flatMap (h2Q3HistWords L)) ∧
    ptr+(L+2)*(((G.fam τ).U f).catalog t.val).length ≤ fr ∧
    oracleLightDenseSpan live ptr ((L+2)*(((G.fam τ).U f).catalog t.val).length)

/-- Shells and prefixes per request. The unit-local site `j` of unit `f` (picked partition)
holds its shell index at `sh+(z·F+f)·nmax+j`. The prefix index at depth `t` is at
`pre+(z·F+f)·(L+1)+t`. -/
def H2Q3OShellAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (sh pre fr : ℕ) : Prop :=
  sh+h2QReqs x hp*F*nmax ≤ fr ∧ oracleLightDenseSpan live sh (h2QReqs x hp*F*nmax) ∧
  pre+h2QReqs x hp*F*(L+1) ≤ fr ∧ oracleLightDenseSpan live pre (h2QReqs x hp*F*(L+1)) ∧
  ∀ (z : Fin (h2QReqs x hp)) (f : Fin F),
    let τ := G.pick (D.query z)
    (∀ (j : Fin ((G.fam τ).U f).n) (d : Fin (((G.fam τ).U f).L+1)),
      j ∈ ((G.fam τ).U f).shell (G.qword τ (D.query z) f) d ↔
        mem (sh+(z.val*F+f.val)*nmax+j.val) = (d.val : ℤ)) ∧
    ∀ t : Fin (L+1), mem (pre+(z.val*F+f.val)*(L+1)+t.val) =
      h2Q3Prefix ((G.fam τ).U f) t.val (G.qword τ (D.query z) f)

/-- The policy and entry tables at `pol` (`[NC,polTab,entTab]`): for every valid class, the menu
action of every unit (two words) and the menu entry. -/
def H2Q3OPolAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (NC pol fr : ℕ) : Prop :=
  ∃ polTab entTab : ℕ, Seg mem pol [(NC : ℤ),(polTab : ℤ),(entTab : ℤ)] ∧
    oracleLightDenseSpan live pol 3 ∧ pol+3 ≤ fr ∧ (∀ τ, h2Q3NC (G.fam τ) ≤ NC) ∧
    polTab+T*NC*F*2 ≤ fr ∧ oracleLightDenseSpan live polTab (T*NC*F*2) ∧
    entTab+T*NC ≤ fr ∧ oracleLightDenseSpan live entTab (T*NC) ∧
    ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      mem (entTab+τ.val*NC+h2Q3ClsCode (G.fam τ) c) = (entC τ c : ℤ) ∧
      ∀ f : Fin F, Seg mem (polTab+((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)]

/-- The cost facts of the policy and the entries (regular set, threshold `Nb`). -/
def H2Q3OPolGood (C : MixCert) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T)
    (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) : Prop :=
  h2Regular Nb (foldedScratchOracleTask.pars x) → ∀ τ c, (G.fam τ).ValidCls D.anchor c →
    PolicyGood C (G.fam τ) (sel τ c) c ε ∧ ∃ h : entC τ c < M.entries.length,
      Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)

/-- The samples at `smp`: per `(τ, valid c, f)` a base pointer, per prefix `p` a pointer and a
length of its sampled unit words (codes). -/
def H2Q3OSmpAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (mem : ℕ → ℤ) (live : Set ℤ) (NC smpTab fr : ℕ) : Prop :=
  smpTab+T*NC*F ≤ fr ∧ oracleLightDenseSpan live smpTab (T*NC*F) ∧
  ∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F, ∃ base : ℕ,
    mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) = (base : ℤ) ∧
    let A := (G.fam τ).uact (selPolicy C (sel τ)) c f
    base+2*(((G.fam τ).U f).catalog A.j).length ≤ fr ∧
    oracleLightDenseSpan live base (2*(((G.fam τ).U f).catalog A.j).length) ∧
    ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (base+2*p.val) [(ptr : ℤ),((smp τ c f p).length : ℤ)] ∧
      Seg mem ptr ((smp τ c f p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧
      ptr+(smp τ c f p).length ≤ fr ∧ oracleLightDenseSpan live ptr (smp τ c f p).length

/-- The samples' facts: correct for every input, the list-length cap `5^n+25^n` for every input
(`h2q3s7_smpFix_length`; the b2 stages that scan a sample list, `owners` and `marg`, need it for
their every-input clocks), and the full spec on the regular set. -/
def H2Q3OSmpGood (C : MixCert) (Nb : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) : Prop :=
  (∀ τ, (G.fam τ).SmpCorrect D.anchor (selPolicy C (sel τ)) (smp τ)) ∧
  (∀ τ c f p, (smp τ c f p).length ≤ 5^((G.fam τ).U f).n+5^((G.fam τ).U f).n*5^((G.fam τ).U f).n) ∧
  (h2Regular Nb (foldedScratchOracleTask.pars x) →
    ∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ))

open Classical in
/-- The entry map of groups from the per-class entries (cf. `entryFn`). Invalid classes (junk
groups of `MixSys.empty`) take entry `0`, so `entC` is only read on valid classes. -/
def h2Q3EntryFn (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    (ownerSys C G sel smp hreq).G → ℕ :=
  fun g =>
    let τ : Fin T := g.1.1
    let c : (G.fam τ).Cls := g.1.2.1
    if (G.fam τ).ValidCls D.anchor c then entC τ c else 0

/-- The explicit owner of the stage data. -/
def h2Q3Owner (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    H2MOwner D :=
  toOwner (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC) (fun g => g.2.val)

/-- Every class system has a key in every group. -/
theorem h2Q3_classSys_K_nonempty {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (g : (fam.classSys anchor pol smp c).G) :
    Nonempty ((fam.classSys anchor pol smp c).K g) := by
  revert g
  unfold Mix.UnitFam.classSys
  have key : ∀ (P : Prop) {_ : Decidable P} (S₁ S₂ : Mix.MixSys fam.UW fam.UW), (∀ g, Nonempty (S₁.K g)) →
      (∀ g, Nonempty (S₂.K g)) → ∀ g, Nonempty ((if P then S₁ else S₂).K g) := by
    intro P _ S₁ S₂ h₁ h₂
    by_cases h : P
    · rw [if_pos h]; exact h₁
    · rw [if_neg h]; exact h₂
  exact key _ _ _ (fun _ => ⟨fun _ => none⟩) (fun _ => ⟨()⟩)

/-- Every group of the explicit owner has a key (`K` is a product of options, or
`Unit` for an invalid class), on every input. -/
theorem h2Q3Owner_keys_pos (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    0 < (h2Q3Owner C G sel smp hreq entC).keys g := by
  unfold H2MOwner.keys
  apply @Fintype.card_pos_iff _ ((h2Q3Owner C G sel smp hreq entC).finK g) |>.2
  set g' := (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g
  exact h2Q3_classSys_K_nonempty _ _ _ _ g'.1.2.1 g'.1.2.2

/-- The owner of `h2Q3Owner` depends on the request only through its query and tag. -/
theorem h2Q3Owner_query (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    H2MOwnerQuery (h2Q3Owner C G sel smp hreq entC) := by
  intro z z' β hq hr
  have ht : (⟨D.request z, hreq z⟩ : Fin D.tags) = ⟨D.request z', hreq z'⟩ := Fin.ext hr
  change Fintype.equivFin _ ((Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).owner z β, (⟨D.request z, hreq z⟩ : Fin D.tags)) =
    Fintype.equivFin _ ((Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).owner z' β, (⟨D.request z', hreq z'⟩ : Fin D.tags))
  rw [ht]
  congr 2
  have key : ∀ q q' : D.I → Option (Bool × Bool), q = q' →
      (⟨G.pick q, ((G.fam (G.pick q)).globalSys D.anchor (selPolicy C (sel (G.pick q)))
        (smp (G.pick q))).owner (G.qword (G.pick q) q) (G.bw (G.pick q) β)⟩ :
        Σ τ, (partSys C G sel smp τ).G) =
      ⟨G.pick q', ((G.fam (G.pick q')).globalSys D.anchor (selPolicy C (sel (G.pick q')))
        (smp (G.pick q'))).owner (G.qword (G.pick q') q') (G.bw (G.pick q') β)⟩ := by
    rintro q _ rfl; rfl
  exact key _ _ hq

open Classical in
/-- The descriptor of group `g` at `descPtr` and its key list at `keyPtr` (key slot `t` holds
`2F` words, the raw keys per unit). The descriptor `[τ, cls, (p_f, ω_f)_f]` determines the copied
bases and the keys through the unit definitions `KeyFits` and `rawKey`. The slots hold pairwise
distinct word lists, and the slot of a copied base holds its raw keys, so slot `t` is the key of
`β` iff `β`'s raw-key words are the words of slot `t`. Slots no copied base reaches (a unit
component `none`, written `[-1, 0]`, or an unrealized combination) get the value `0` in marg.
Every descriptor word `ω_f` is a **sampled** word of its prefix (`ω_f ∈ smp τ c f p_f`), which
marg's value lemma `h2Q3M_value` needs (routed groups only have sampled words, `h2Q3NRte`). -/
def H2Q3ODescOK (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (g : Fin O.groups) (slot : O.K g ≃ Fin (O.keys g)) (mem : ℕ → ℤ)
    (descPtr keyPtr : ℕ) : Prop :=
  ∃ (τ : Fin T) (c : (G.fam τ).Cls) (_ : (G.fam τ).ValidCls D.anchor c)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre)
    (ω : ∀ f, Mix.Word ((G.fam τ).U f).n),
    Seg mem descPtr ([(τ.val : ℤ),(h2Q3ClsCode (G.fam τ) c : ℤ)] ++
      (List.finRange F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    (∀ f, ω f ∈ smp τ c f (p f)) ∧
    (∀ β, O.copied g β ↔ ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
      ((G.fam τ).clsρ c f) (p f) (ω f)
      (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) ∧
    (∀ β β', O.copied g β → O.copied g β' → (O.key g β = O.key g β' ↔
      ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f) =
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β' f))) ∧
    (∀ t t' : Fin (O.keys g), (∀ i < 2*F, mem (keyPtr+t.val*(2*F)+i) = mem (keyPtr+t'.val*(2*F)+i)) →
      t = t') ∧
    (∀ β, O.copied g β → Seg mem (keyPtr+(slot (O.key g β)).val*(2*F))
      ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f)))) ∧
    ∀ t < O.keys g, ∀ f : Fin F, 0 ≤ mem (keyPtr+t*(2*F)+2*f.val) →
      ∃ κ, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f) κ ∧
        Seg mem (keyPtr+t*(2*F)+2*f.val) (h2Q3RawKeyWords ((G.fam τ).U f) κ)

open Classical in
/-- The routed groups before the marginals, for explicit numbering, slots and lists: records
`[tag,entry,keys,descPtr,keyPtr]`, the descriptors and key lists, the route lists and the anchor
lists (as in `H2MTabsAt'`). Every record is routed, and the records are ordered by
`(τ, code, tag)` (lexicographically), so `marg` handles each class in one run, tag by tag. -/
def H2Q3ORoutesAt' (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) {ng : ℕ} (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g))
    (descPtr keyPtr : Fin ng → ℕ) (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ) (rPtr aPtr : Fin (h2QReqs x hp) → ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (grp rOff aOff fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  letI := O.finK
  Function.Injective gs ∧
    grp+5*ng ≤ fr ∧ oracleLightDenseSpan live grp (5*ng) ∧
    rOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live rOff (2*h2QReqs x hp) ∧
    aOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live aOff (2*h2QReqs x hp) ∧
    (∀ s, Seg mem (grp+5*s.val) [(O.tag (gs s) : ℤ),(O.entry (gs s) : ℤ),(O.keys (gs s) : ℤ),
        (descPtr s : ℤ),(keyPtr s : ℤ)] ∧
      descPtr s+(2+2*F) ≤ fr ∧ oracleLightDenseSpan live (descPtr s) (2+2*F) ∧
      keyPtr s+O.keys (gs s)*(2*F) ≤ fr ∧ oracleLightDenseSpan live (keyPtr s) (O.keys (gs s)*(2*F)) ∧
      H2Q3ODescOK C G sel smp O (gs s) (slot (gs s)) mem (descPtr s) (keyPtr s)) ∧
    (∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
      Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧
      rPtr z+(rl z).length ≤ fr ∧ oracleLightDenseSpan live (rPtr z) (rl z).length ∧
      (rl z).Nodup ∧ ∀ g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g) ∧
    (∀ z, Seg mem (aOff+2*z.val) [(aPtr z : ℤ),((rl z).length : ℤ)] ∧
      aPtr z+2*(rl z).length ≤ fr ∧ oracleLightDenseSpan live (aPtr z) (2*(rl z).length) ∧
      (rl z).Pairwise (· < ·) ∧
      (0 < D.cols → ∀ s k, k ∈ sk z s ↔ ∃ β ∈ D.anchors hc z, gs s = O.owner z β ∧
        (slot (gs s) (O.key (gs s) β)).val = k) ∧
      ∀ t : Fin (rl z).length, ∃ kp : ℕ, mem (aPtr z+2*t.val) = (kp : ℤ) ∧
        mem (aPtr z+2*t.val+1) = ((sk z ((rl z).get t)).length : ℤ) ∧
        Seg mem kp ((sk z ((rl z).get t)).map fun k => (k : ℤ)) ∧
        kp+(sk z ((rl z).get t)).length ≤ fr ∧
        oracleLightDenseSpan live kp (sk z ((rl z).get t)).length) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧
    (∀ s s' : Fin ng, s ≤ s' → mem (descPtr s) < mem (descPtr s') ∨
      (mem (descPtr s) = mem (descPtr s') ∧ (mem (descPtr s+1) < mem (descPtr s'+1) ∨
        (mem (descPtr s+1) = mem (descPtr s'+1) ∧ O.tag (gs s) ≤ O.tag (gs s'))))) ∧
    (∑ z, (rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∀ z s, (sk z s).Nodup)

/-- `H2Q3ORoutesAt'` for some numbering, slots and lists. -/
def H2Q3ORoutesAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (mem : ℕ → ℤ) (live : Set ℤ) (ng grp rOff aOff fr : ℕ) : Prop :=
  ∃ (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (descPtr keyPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ),
    H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff aOff fr

/-- The base of every b2 stage: the a2 output at `rd`, the geometry constants `L`, `nmax`, and
the catalog, shell and prefix tables (below `r`). -/
def H2Q3OBase (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (L nmax rd frd cat sh pre r : ℕ) : Prop :=
  frd ≤ r ∧ H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd ∧
  (∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax) ∧
  H2Q3OCatAt G L mem live cat r ∧ H2Q3OShellAt G L nmax mem live sh pre r

/-! ## Stage predicates -/

/-- After `shells`: record `[fr,rd,cat,sh,pre]`. -/
def H2Q3OCat (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre L nmax : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ)] ∧ oracleLightDenseSpan live r 5 ∧
    r+5 ≤ fr ∧ H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r

/-- After `policy`: record `[fr,rd,cat,sh,pre,pol]`. -/
def H2Q3OPol (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol L nmax NC : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ r+6 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `samples`: record `[fr,rd,cat,sh,pre,pol,smp]`. -/
def H2Q3OSmp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol smpT L nmax NC : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ)] ∧
    oracleLightDenseSpan live r 7 ∧ r+7 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    H2Q3OSmpAt C G sel smp mem live NC smpT r ∧ H2Q3OSmpGood C Nb G sel smp ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `owners`: record `[fr,rd,cat,sh,pre,pol,smp,ng,grp,rOff,aOff]`. -/
def H2Q3ORoutes (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol smpT ng grp rOff aOff L nmax NC : ℕ) (D : H2ADict x hp)
    (hc : D.AnchorsCapped) (F T : ℕ) (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ),(ng : ℤ),
      (grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
    oracleLightDenseSpan live r 11 ∧ r+11 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    H2Q3OSmpAt C G sel smp mem live NC smpT r ∧ H2Q3OSmpGood C Nb G sel smp ∧
    H2Q3ORoutesAt C hc G sel smp (h2Q3Owner C G sel smp hreq entC) mem live ng grp rOff aOff r ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `marg`: record `[fr,rd,ng,grp',rOff,aOff]` (the `H2MOwned'` record) with the tables of
`H2MTabsAt` for the explicit owner, and the cost facts of the stage data. -/
def H2Q3OMarg (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd ng grp rOff aOff : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel)
    (hreq : ∀ z, D.request z < D.tags),
    Seg mem r [(fr : ℤ),(rd : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ frd ≤ r ∧ r+6 ≤ fr ∧
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd ∧
    H2Q3OPolGood C Nb M ε G sel entC ∧ H2Q3OSmpGood C Nb G sel smp ∧
    H2MTabsAt hc (h2Q3Owner C G sel smp hreq entC) mem live ng grp rOff aOff r

/-! ## The marginal algorithm and its work -/


/-- Padded input volume of class `c`: all unit-coordinate words with the class's private profile
`priv_f = h_f − Σ_d ρ_d(c,f)` in every unit. These form a full Cartesian product. Under shaped
samples every copied base of a class-`c` group has this profile, so the bank, pre-aggregated
into unit coordinates (`G.bw`), fits this array (zero padding elsewhere). -/
def h2Q3MargIn {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  Fintype.card {b : fam.UW // ∀ f, (Mix.privSet (b f)).card + ∑ d, fam.clsρ c f d = (fam.U f).h}

open Classical in
/-- Output volume of class `c`, restricted to the keys that fit a sampled owner word: per unit,
`Σ_{groups g_f} #{κ | FitsG g_f κ}`. -/
def h2Q3MargOut {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) : ℕ :=
  ∏ f, ∑ g : (fam.uact pol c f).Grp (smp c f),
    Fintype.card {κ : Mix.UnitAct.RawKey (fam.U f) // (fam.uact pol c f).FitsG (fam.clsρ c f) (smp c f) g κ}

/-- Evaluation factor of one pass: the number of prefixes over all units. -/
def h2Q3MargCat {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (c : fam.Cls) : ℕ :=
  ∑ f, Fintype.card (fam.uact pol c f).Pre

/-- Per-`(τ,c)` overhead of the native marg pass: `(sites+2)·Σ_f 5^{n_f}`. It pays for mapping
bank rows to unit coordinates (`O(sites)` per base), for computing raw keys (`O(n_f)`), and for
the direct-address tables of key codes (`< 5^{n_f}` per prefix). On the regular set it is
`Dm^{4|c|/F}`·polylog (`h2Q3_margW_le`); off it, `n_f ≤ sites` keeps it polynomial. -/
def h2Q3MargW {F : ℕ} (fam : Mix.UnitFam F) (sites : ℕ) : ℕ := (sites+2)*∑ f, 5^(fam.U f).n

open Classical in
/-- The work of `marg` on the regular set. For every partition `τ` and valid class `c`, run three
steps for every (tag, column), each at the overhead `h2Q3MargW`:
* pre-aggregate the bank into unit coordinates (one pass, `count`);
* pad to the class profile;
* run the Kronecker pass, at `(cat+1)·max(in,out)`.
Then copy every group's keys. -/
def h2Q3MargWork (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) : ℕ :=
  (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
    ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
      max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)*
      h2Q3MargW (G.fam τ) (h2QSites x hp)) *
    (D.tags*D.cols) +
  (F+1)*(∑ g, O.keys g)*D.cols

/-! ## Math parts -/

/-- The menu with a raised regularity threshold. -/
def H2MMenu.withN (M : H2MMenu) (N : ℕ) : H2MMenu := { M with N := N }

/-- The cost conclusion of the owner for a menu `M` (the corrected `h2Mix_owner`). The entries
are a per-class map `entC`, which b2 computes, instead of `entryOf ∘ classRate`. -/
def H2MOwnerCost (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ) : Prop :=
  ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped)
    {T : ℕ} (G : H2MGeom D hc F T), G.Sized →
    (∀ τ f, Nh ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
    H2MDictPack M.U Cp Cs (ε/4) D →
    ∀ (sel : Sel C G), (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
    ∀ (smp : SmpAll C G sel), (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
    ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
    ∀ hreq : ∀ z, D.request z < D.tags, H2MInventory M (h2Q3Owner C G sel smp hreq entC)

/-- The marg work bound `KM` above the threshold `N₀`, under the same regular-set facts as
`H2MOwnerCost`, plus the site count of the descriptor (`H2ADictNat`'s `e : D.I ≃ Fin sites`), which
bounds the number of partitions `T ≤ |I|^{F-1}`. -/
def H2Q3OMargCost (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ) (KM N₀ : ℕ) : Prop :=
  ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped),
    @Fintype.card D.I D.fin ≤ h2QSites x hp →
    ∀ {T : ℕ} (G : H2MGeom D hc F T), G.Sized →
    (∀ τ f, Nh ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
    H2MDictPack M.U Cp Cs (ε/4) D →
    ∀ (sel : Sel C G), (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
    ∀ (smp : SmpAll C G sel), (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
    ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
    ∀ hreq : ∀ z, D.request z < D.tags, h2Regular (max M.N N₀) (foldedScratchOracleTask.pars x) →
      h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) ≤
        KM*(h2Env (foldedScratchOracleTask.pars x)+1)

/-- The unit-count requirement of the marg evaluation factor. `2^{n_f} ≤ 2^{|c|+2}·Dm^{|c|/F}`
(`n_f ≤ c·h_f+2`, `h_f ≤ mass/F+1`, `Dm = 2^{mass}`) must fit `Dm^{σ/2}` and `Dm^{ε/8}`. -/
def h2Q3MargConst (C : MixCert) : ℝ := 64*(|(C.g.c : ℝ)|+1)

set_option linter.unusedVariables false in
/-- (L) The marg work fits the clock on the regular set. Proof outline:
* in: `h2Q3MargIn ≤ baseCount anchor ≤ D.count` (injection, valid class: `Σρ = anchor`), so
  `tags·cols·count ≤ Cs·reqs·p·Dm^{ε/4−G}` (pack).
* out: `classSys` is `MixSys.pi`, so `tags·h2Q3MargOut ≤ Σ_{class groups} keys`. The total is
  `Σ_g keys ≤ Σ_e Cs·reqs·p·Dm^{σ_e−G+B_e}` (`H2MInventory`), `cols ≤ Dm^U`, and
  `U+B_e ≤ startup` (`hs`, `hZ`, `hStart`).
* `cat`, `T`, `#classes` are `Dm^{o(1)}·Dm^{|c|/F}` (`catalog_length_le_done`, `Sized`,
  `UnitMatches`). `hFσ` and `hFε` absorb them into `Dm^{σ_e}` and `Dm^{ε/8}`.
* `mixSlack_groupedCost_le` (ε := 2σ_e, resp. `ε/2` with `δ = ε/8`) converts to `h2Env`. -/
def h2Q3O_margCost.stmt (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ)
    (hCost : H2MOwnerCost C Cp Cs M F Nh ε) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11)
    (hFε : h2Q3MargConst C ≤ ε*F) (hFσ : ∀ e ∈ M.entries, h2Q3MargConst C ≤ e.σ*F) (_ :
    ∃ KM N₀ : ℕ, H2Q3OMargCost C Cp Cs M F Nh ε KM N₀) :
    Prop := True

/-- Every valid class of a good policy has a dominating menu entry (what the policy stage's
entry search needs). -/
def H2MMenuDom (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) : Prop :=
  ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree)
    (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam sel c ε →
    ∃ i : Fin M.entries.length, Dominates ε M.U M.rate (M.entries.get i) (classRate C fam sel c)

/-- **Robust domination** (what the policy stage's native entry rule needs). Every valid class of
a policy that is good at `ε/2` has a menu entry that dominates, at margin `ε`, every rate whose
`Z`, `table` and `route` are within `κ` of the class rate (`Dominates` reads only these three).
The plain `H2MMenuDom` is not enough: the class rate is transcendental (binomial entropies), and a
native rule can only read it off a finite grid of normalized profiles (or an approximation), so
the chosen entry must dominate a whole neighbourhood. -/
def H2MMenuDomR (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls),
    (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam sel c (ε/2) →
    ∃ i : Fin M.entries.length, ∀ r : ClassRate,
      |r.Z-(classRate C fam sel c).Z| ≤ κ → |r.table-(classRate C fam sel c).table| ≤ κ →
      |r.route-(classRate C fam sel c).route| ≤ κ → Dominates ε M.U M.rate (M.entries.get i) r

/-- Good policies exist on every matching family (what the policy stage computes). -/
def H2MPolExists (C : MixCert) (F Nh : ℕ) (ε : ℝ) : Prop :=
  ∀ (fam : Mix.UnitFam F) (anchor : ℕ), (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor →
    ∃ sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree,
      ∀ c, fam.ValidCls anchor c → PolicyGood C fam (sel c) c ε

/-- The menu's column exponent `menuCap = (1−b)/(2b) − 1/10^11` is rational. -/
theorem h2Q3_menuCap_rat : ∃ q : ℚ, menuCap = q :=
  ⟨(1-4460277595135337/10^17)/(2*(4460277595135337/10^17))-1/10^11, by
    unfold menuCap fullFoldWitnessBlockExponent; push_cast; norm_num⟩


set_option linter.unusedVariables false in
/-- (M) `h2Mix_menu_dec` plus robust domination (`H2MMenuDomR`) for the same menu.
* choose the threshold `Nm` for goodness `ε/2` (`menuKappa_small` at `ε/(2(2+ξ+k_max))`), so
  `menu_class_concrete` gives `route+S2 ≤ Bq+3ε/2`, `table+S1 ≤ Bt+3ε/2`, `S3 ≤ Bk+3ε/2`;
* take the entry of index `⌈(Z+2ε+κ)N⌉` (instead of `⌈(Z+2ε)N⌉`) with `κ := ε-1/N > 0`
  (`N > 1/ε`), so `menu_dom_core` runs with `ν = κ+1/N ≤ ε`;
* the table and route conclusions of `menu_dom_core` keep slack `σ-(2Z_max+11)ε ≥ 8·10^{-12} ≥ κ`,
  and `route+2ε+κ ≤ Bq+4ε` from the `3ε/2` bound. -/
def h2Mix_menu_decR.stmt (C : MixCert) (Cp Cs : ℝ) (hCp : 0 < Cp) (hCs : 0 < Cs) (_ :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10^12 ∧ ∃ (M : H2MMenu) (Nm : ℕ),
      0 < M.entries.length ∧ M.rate = savedHighSparseReadBudget+4*ε ∧
      (∀ e ∈ M.entries, e.base.Cs = Cs) ∧ 0 ≤ M.U ∧ (∃ q : ℚ, M.U = q) ∧
      (∃ σ0 : ℝ, 0 < σ0 ∧ ∀ e ∈ M.entries, σ0 ≤ e.σ) ∧ H2MMenuDomR C M ε Nm) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) `h2Mix_policy_done` with `m ≤ F`. -/
def h2Mix_policy_big.stmt (C : MixCert) (ε : ℝ) (hε : 0 < ε) (m : ℕ) (_ :
    ∃ F : ℕ, m ≤ F ∧ 0 < F ∧ ∃ N0 : ℕ, ∀ (fam : Mix.UnitFam F) (anchor : ℕ),
      (∀ f, N0 ≤ (fam.U f).h) → UnitMatches C fam anchor →
      ∃ sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree,
        ∀ c, fam.ValidCls anchor c → PolicyGood C fam (sel c) c ε) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) `h2Mix_pack_done` for the per-class entry map `entC` (through
`h2Q3EntryFn`) in place of `entryOf ∘ classRate`. The proof reads the entry of a group only
through domination of its valid class. -/
def h2Mix_pack_dec.stmt (C : MixCert) (Cp Cs ε : ℝ) (hε : 0 < ε) (M : H2MMenu) (F : ℕ) (hF : 0 < F)
    (hlen : 0 < M.entries.length) (hrate : M.rate = savedHighSparseReadBudget+4*ε)
    (hCsE : ∀ e ∈ M.entries, e.base.Cs = Cs) (_ :
    ∃ N2 : ℕ, ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
      (hc : D.AnchorsCapped) {T : ℕ} (G : H2MGeom D hc F T) (hreq : ∀ z, D.request z < D.tags),
      G.Sized → (∀ τ f, N2 ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
      H2MDictPack M.U Cp Cs (ε/4) D →
      ∀ (sel : Sel C G) (smp : SmpAll C G sel),
      (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
      (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
      (∀ τ c, (G.fam τ).ValidCls D.anchor c →
        ClassCounts C (G.fam τ) D.anchor (sel τ) (smp τ) c ε) →
      ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
        ∃ h : entC τ c < M.entries.length,
          Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
      H2MInventory M (h2Q3Owner C G sel smp hreq entC)) :
    Prop := True



/-! ## The native stages -/

set_option linter.unusedVariables false in
/-- Catalogs per unit and depth;
shells and prefixes per request. The regular-set clock pays the greedy catalogs
(`≤ 9(n+2)·8^n` tests per parent, `MaskCatalog.localMaskStepCap`) and, per request and unit, a
scan of the catalogs (`≤ (L+2)²(n+2)^L·2^n` words): `2^{O(n_f)} = Dm^{O(|c|/F)}`, which must fit
`Dm^{1/(5·10^11)}` over the requests (`h2q3nic_absorb`). So, as for `samples`, the unit count
must be large: `h2Q3MargConst C ≤ ε·F` with `ε ≤ 10^{-11}`. -/
def frontierH2Q3O_shells.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) (_ :
    Nonempty (H2QStage (H2ADicted' C Q ps) (H2Q3OCat C Q ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- The computable policy
and entry rule: per class, the cell of its normalized profile `c f d / h_f` on a fixed grid, then
two constant tables (`H2MPolExists` at `ε/2` and `H2MMenuDomR` at a representative of the cell,
uniform continuity of the budget excesses and of the rates).
The regular-set facts need large instances, **and** the a2 facts: `Q.N ≤ Nb` (the geometry only
matches the certificate on the regular set of `Q.N`). -/
def frontierH2Q3O_policy.stmt (C : MixCert) (ps : PlanStage) (M : H2MMenu) (ε : ℝ) (F Nh : ℕ)
    (Cp Cs : ℝ) (hCost : H2MOwnerCost C Cp Cs M F Nh ε) (hDomR : H2MMenuDomR C M ε Nh)
    (hPolE : H2MPolExists C F Nh (ε/2)) (hε : 0 < ε) (_ :
    ∃ N₀ : ℕ, ∀ (Q : H2MDictReq) (Nb : ℕ), Q.F = F → Q.Nh = Nh → N₀ ≤ Nb → Q.N ≤ Nb →
      Nonempty (H2QStage (H2Q3OCat C Q ps) (H2Q3OPol C Q Nb M ε ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- The fixed-point sampler
`smpFix` for every `(τ, valid c, f, prefix)`. It is correct and `SampleOK` on every valid class
for every input (`smpFix_ok`, feasibility from `ValidCls`). The clock needs `F` large: the
sampler enumerates `5^{n_f}` unit words, and `2^{O(n_f)} = Dm^{O(|c|/F)}` must fit
`Dm^{ε/4}` (`h2Q3MargConst C ≤ ε·F`, the same constant as marg). -/
def frontierH2Q3O_samples.stmt (C : MixCert) (ps : PlanStage) (M : H2MMenu) (ε : ℝ) (F : ℕ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*F) (_ :
    ∃ N₀ : ℕ, ∀ (Q : H2MDictReq) (Nb : ℕ), Q.F = F → N₀ ≤ Nb →
      Nonempty (H2QStage (H2Q3OPol C Q Nb M ε ps) (H2Q3OSmp C Q Nb M ε ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (owners, native XL) Routes, group records with descriptors and key lists, anchor owners and
key slots.

`H2Q3ORoutesAt` includes the incidence bound `Σ z, |rl z| ≤ polyBound 64 32 [n]` on every input
(`marg` passes it on to `H2MTabsAt'`, which c1 needs off the regular set). Discharge it from
this stage's own clock and space bounds: the route lists are written by the stage.

The regular-set clock (selection work `Σ_g rows g·keys g·(Λ+1)·poly(sites)`, `h2Q3_rowKeyArea`)
needs the inventory of the explicit owner, so the stage takes the owner cost `hCost` (with
`Q.U = M.U`, `Q.η = ε/4`) and the unit-count bound `hFε`, `ε ≤ 10^{-11}` (sample lists are
`≤ 2·25^{n_f} ≤ Dm^{ε/8}`), exactly as `marg`. -/
def frontierH2Q3O_owners.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hCost : H2MOwnerCost C Q.Cp Q.Cs M Q.F Q.Nh ε) (hU : Q.U = M.U)
    (hη : Q.η = ε/4) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) (_ :
    Nonempty (H2QStage (H2Q3OSmp C Q Nb M ε ps) (H2Q3ORoutes C Q Nb M ε ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (marg, native XL) The compressed operands of every routed group. For every `(τ, valid c)`:
* pre-aggregate the bank into unit coordinates and pad it to the class profile;
* run the per-unit Kronecker pass in increasing ratio order, with outputs restricted to the
  keys that fit sampled words;
* copy the keys of every group.
Correct for every input: slices are taken by the words' own profiles, and off the regular set
there may be several. On the regular set (stage threshold `≥ max Q.N (max Nb (max M.N N₀))`) the
time is at most `K₀·(h2Q3MargWork + h2Env + 1)`, so `S.K ≤ K₀·(KM+1)`. -/
def frontierH2Q3O_marg.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) (_ :
    ∃ K₀ : ℕ, ∀ KM N₀ : ℕ, H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀ →
      Q.U = M.U → Q.η = ε/4 →
      ∃ S : H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps), S.K ≤ K₀*(KM+1)) :
    Prop := True

/-! ## Composition -/


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Pure layer (this file, generic in the candidate type):
* `runFix_delta_iff`: the greedy test only reads the terms whose set contains the candidate.
* `runCnt`: the counter form of `runFix` (per set: hit flag / count of included members and
  count of undecided members), proved equal to `runFix`.
* `smpFix_correct_all`: `SmpCorrect` for every input (needs `hex`, see report).
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- Only the sets containing `x` change when `x` is added. -/
theorem runFix_delta_iff {α : Type} (K b : ℕ) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (x : α) :
    Greedy.phiHat K b covers caps (x :: S) rest ≤ Greedy.phiHat K b covers caps S rest ↔
      ((covers.filter fun c => c x).map (fun c => if (x :: S).any c then 0
          else Greedy.covHat K b (rest.countP c))).sum +
        ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b ((x :: S).countP a.1)
          (rest.countP a.1) a.2).sum ≤
      ((covers.filter fun c => c x).map (fun c => if S.any c then 0
          else Greedy.covHat K b (rest.countP c))).sum +
        ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b (S.countP a.1)
          (rest.countP a.1) a.2).sum := by
  have key : ∀ {β : Type} (l : List β) (p : β → Bool) (f g : β → ℕ),
      (∀ y ∈ l, p y = false → f y = g y) →
      (l.map f).sum + ((l.filter p).map g).sum = (l.map g).sum + ((l.filter p).map f).sum := by
    intro β l p f g h
    induction l with
    | nil => simp
    | cons y l ih =>
      have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      by_cases hy : p y = true
      · simp [List.filter_cons, hy] at *
        omega
      · have hy' : p y = false := by simpa using hy
        have := h y (List.mem_cons_self ..) hy'
        simp [List.filter_cons, hy'] at *
        omega
  unfold Greedy.phiHat
  have hc := key covers (fun c => c x)
    (fun c => if (x :: S).any c then 0 else Greedy.covHat K b (rest.countP c))
    (fun c => if S.any c then 0 else Greedy.covHat K b (rest.countP c)) (by
      intro c _ hc
      simp [List.any_cons, hc])
  have hk := key caps (fun a => a.1 x)
    (fun a => Greedy.capHat K b ((x :: S).countP a.1) (rest.countP a.1) a.2)
    (fun a => Greedy.capHat K b (S.countP a.1) (rest.countP a.1) a.2) (by
      intro a _ ha
      simp [List.countP_cons, ha])
  omega

/-- The counter state of a pass: per cover set the hit flag, per cap the included count; the
undecided counts are the `rest` counts, kept as running tables. -/
structure GreedyCnt (nc nk : ℕ) where
  hit : Fin nc → Bool
  covRem : Fin nc → ℕ
  capX : Fin nk → ℕ
  capRem : Fin nk → ℕ


/-! ## Native part list (each a `Nonempty (H2QStage _ _)` or an `IEnds` lemma, to be stated when
the first is proved):
* P1 `smpWords`   : base-5 word decode/encode, `h2Q3WordCode`, the loop over all `5^n` words.
* P2 `smpUnit`    : native evaluators of `ShapedW`, `Inc`, `prefixIdx`, `rawKey`, `Eligible`,
                    `KeyFits`, `RouteOK` from the catalog/prefix tables (read-only).
* P3 `smpNum`     : native `mulUp`, `shrUp`, `covHat`, `powF`, `capHat` on O(n)-bit words with
                    the word-bound proof (`10n+6` bits, `K ≤ 5^n`); correct vs the pure defs.
* P4 `smpCount`   : the counter tables (cover/cap membership, remaining counts) per prefix.
* P5 `smpGreedy`  : the greedy loop (delta test) and its spec `= runFix`.
* P6 `smpComplete`: the completion pass `= complete`.
* P7 `smpDriver`  : loops over `(τ, valid c, f, p)`, writes `smpTab`, base/ptr/len records.
* P8 `smpAssemble`: the `H2QStage` (`need`, `K`, `g`, polynomial bound; `SmpAt` and `SmpGood`
                    from `smpFix_ok`, the regular-set threshold `N₀`). -/
def samplesParts : Unit := ()

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `samples`: formats, part specifications and linking

The samples stage `H2Q3OPol → H2Q3OSmp` computes the fixed-point sampler `UnitAct.smpFix` of
every `(τ, valid class c, unit f)` and every prefix `p`. Its sub-skeleton consists of:
* this file: the memory formats, the specifications of the native procedures, and the linking
  structure `H2Q3SPart`;

## Data flow of one unit `(U, A, ρ)`

`A = (G.fam τ).uact (selPolicy C (sel τ)) c f` and `ρ = (G.fam τ).clsρ c f`.
1. `ctx` (P7a): the unit context `[n,h,L,j,catJ,|cat j|,catL,|cat L|,K,tK,tR] ++ ρ ++ w ++ sizes`
   at `u`. `K = rateK`, `tK` and `tR` come from `consts` (P3b).
2. `wiTab` (P2a): the word table, indexed by word code. Per word `q` it holds
   `[prefixIdx q (−1 if none), fullPath? flag, shell masks 0..L]`.
3. For every prefix `p`, in a workspace at `s`:
   * `sets` (P4): candidates, cover pairs, route caps and the counters at `S = []`,
     `rest = cands`;
   * `greedy` (P5): the pass `runFix`;
   * `complete` (P6): cover completion.
   The accepted words are kept in chronological order, so the array is the reversed list.
4. `unitRun` (P7b) copies each finished array, reversed, to the output. The result is exactly
   `(smpFix ρ p).map code`.

Words are passed as base-5 codes `h2Q3WordCode`. Loops run in `allWords` order (`h2Q3RankCode`,
P1), because `runFix` and `complete` depend on the candidate order.

## Linking

Each part is an `H2Q3SPart`:
* a relocatable library `lib A` of fixed length, whose callees are found through the address
  record `A`;
* entry offsets for the procedures it owns;
* a specification `Give A P`, under the specifications `Need A P` of its callees.
The assembly places the libraries one after another and fills `A`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Pure layer -/

/-- The samples the stage computes: the fixed-point sampler of every class and unit. -/
def h2Q3Smp (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) : SmpAll C G sel :=
  fun τ c f => ((G.fam τ).uact (selPolicy C (sel τ)) c f).smpFix ((G.fam τ).clsρ c f)

/-- The code of the `k`-th word of `allWords n`. -/
def h2Q3RankCode (n k : ℕ) : ℕ := h2Q3WordCode ((allWords n).getD k fun _ => none)

/-- The class of a class code (mixed radix `nmax+1`, digit `f(L+1)+d`). -/
def h2Q3ClsOf {F : ℕ} (fam : Mix.UnitFam F) (code : ℕ) : fam.Cls :=
  fun f d => ⟨(code/(fam.nmax+1)^(f.val*(fam.L+1)+d.val)) % (fam.nmax+1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Cover pairs of prefix `p`: the incidences `(q, b)` of prefix `p`, in `coverList` order. -/
def h2Q3SCovPairs {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    List (Word U.n × Word U.n) :=
  (allWords U.n).flatMap fun q => (allWords U.n).filterMap fun b =>
    if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none

/-- The cover set of a cover pair. -/
def h2Q3SCovSet {U : UnitSpec} (A : UnitAct U) (p : A.Pre) (qb : Word U.n × Word U.n) :
    Word U.n → Bool :=
  fun ω => decide (A.Eligible p qb.1 (A.rawKey p qb.2).1 ω)

/-- The queries of prefix `p` (route caps), in `capList` order. -/
def h2Q3SRoutes {U : UnitSpec} (A : UnitAct U) (p : A.Pre) : List (Word U.n) :=
  (allWords U.n).filter fun q => decide (A.prefixIdx q = some p)

/-- The key cap set of key word `k`. -/
def h2Q3SKeySet {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (k : Word U.n) : Word U.n → Bool :=
  fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ))

/-- The route cap set of query `q`. -/
def h2Q3SRteSet {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (q : Word U.n) : Word U.n → Bool :=
  fun ω => decide (A.RouteOK ρ p q ω)

/-- The cover list is the cover sets of the cover pairs. -/
theorem h2Q3S_coverList_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    A.coverList ρ p = (h2Q3SCovPairs A ρ p).map (h2Q3SCovSet A p) := by
  unfold UnitAct.coverList h2Q3SCovPairs
  rw [List.map_flatMap]
  congr 1
  funext q
  rw [List.map_filterMap]
  congr 1
  funext b
  split_ifs <;> rfl

/-- The cap list is the key caps, then the route caps. -/
theorem h2Q3S_capList_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    A.capList ρ p = (allWords U.n).map (fun k => (h2Q3SKeySet A ρ p k, A.tK ρ)) ++
      (h2Q3SRoutes A p).map (fun q => (h2Q3SRteSet A ρ p q, A.tR ρ)) := by
  unfold UnitAct.capList h2Q3SRoutes
  congr 1
  induction allWords U.n with
  | nil => rfl
  | cons q l ih =>
    by_cases h : A.prefixIdx q = some p
    · simp [h, ih]; rfl
    · simp [h, ih]

/-! ## Sizes -/

/-- Total catalog length of a unit over all depths `t ≤ L`. -/
def h2Q3SCatS (U : UnitSpec) : ℕ := ∑ t ∈ Finset.range (U.L+1), (U.catalog t).length

/-- Work of one unit (all prefixes): `(catalogs+1)·(n+1)²(L+2)·625^n`. One factor `n+1` pays for
the `fixBits U = 10n+6`-bit arithmetic of the greedy pass. -/
def h2Q3SUW (U : UnitSpec) : ℕ := (h2Q3SCatS U+1)*(U.n+1)^2*(U.L+2)*625^U.n

/-- Cells of one prefix workspace. -/
def h2Q3SWsCells (n : ℕ) : ℕ := 16+16*25^n

/-- Width of the unit context. -/
def h2Q3SCtxW (L : ℕ) : ℕ := 11+3*(L+1)

/-- Cells of one unit run (outputs, word table, workspaces). -/
def h2Q3SCellsU (U : UnitSpec) : ℕ := (h2Q3SCatS U+2)*(U.L+4)*(64+16*25^U.n)

/-- Word bound of one unit: codes `5^n`, masks `2^n`, fixed point `2^{10n+6}·K`, thresholds
`(n+2)^{L+8}·8^n`. -/
def h2Q3SUnitWord (n L : ℕ) : ℕ := (n+2)^(L+8)*2^(14*n+10)

/-- A bound on the owner rates and the mixture count of the menu of `C`:
`1+|decodedMenu|+|sizes|+Σ_b (1+Σ_{u ∈ owners b} (|num u|+den u))`.
It depends only on `C`, so it is a constant. The context (`ctx`, P7a) stores numerators and
denominators of owner rates and computes `w = ⌊u·(s-ρ)⌋`. The class spec asks
`OwnW·UnitWord ≤ word`, so these products cannot overflow. -/
def h2Q3SOwnW (C : MixCert) : ℕ :=
  1+(PriceTreeReplay.decodedMenu C.g C.tree).length+C.g.sizes.length+
    ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
      (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum)

theorem h2Q3SOwnW_pos (C : MixCert) : 1 ≤ h2Q3SOwnW C := by
  unfold h2Q3SOwnW; omega


/-- The number of menu mixtures is below `OwnW`. -/
theorem h2Q3SOwnW_menu (C : MixCert) :
    (PriceTreeReplay.decodedMenu C.g C.tree).length < h2Q3SOwnW C := by
  unfold h2Q3SOwnW; omega

/-- Every owner rate of a menu action has `|num|+den < OwnW`. -/
theorem h2Q3SOwnW_bound (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) (u : ℚ)
    (hu : u ∈ b.action.owners) : u.num.natAbs+u.den < h2Q3SOwnW C := by
  unfold h2Q3SOwnW
  have h1 : u.num.natAbs+u.den ≤ (b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩)
  have h2 : 1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum ≤
      ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
        (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) :=
    Finset.single_le_sum (f := fun b : PriceTreeReplay.MenuAction C.g C.tree =>
      1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
  omega

/-- The actions of every menu mixture number fewer than `OwnW`. -/
theorem h2Q3SOwnW_idx (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) :
    ((PriceTreeReplay.decodedMenu C.g C.tree).get b.1).length < h2Q3SOwnW C := by
  unfold h2Q3SOwnW
  have h1 : ((PriceTreeReplay.decodedMenu C.g C.tree).get b.1).length ≤
      Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) := by
    rw [show Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) = _ from Fintype.card_sigma]
    have := Finset.single_le_sum (f := fun a : Fin (PriceTreeReplay.decodedMenu C.g C.tree).length =>
      Fintype.card (Fin ((PriceTreeReplay.decodedMenu C.g C.tree).get a).length))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b.1)
    simpa using this
  have h2 : Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) ≤
      ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
        (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) := by
    rw [Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  omega

/-- The work of the samples stage: the unit-count table, then for every class code of every
partition and every unit, decoding and validity, the context and the unit run. -/
def h2Q3SmpWork {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ) : ℕ :=
  (T+1)*(h2QSites x hp+1)*(F+1) +
    NC*∑ τ, ∑ f, ((F+1)*(((G.fam τ).U f).L+2) + (((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3 +
      h2Q3SUW ((G.fam τ).U f))

/-- The cells of the samples stage: record, globals, unit-count table and `smpTab`, then per
unit the context, the consts scratch and the unit run. -/
def h2Q3SmpCells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ) : ℕ :=
  32+(T+1)*(F+1)+T*NC*F +
    NC*∑ τ, ∑ f, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L+
      (((G.fam τ).U f).n+((G.fam τ).U f).L+8))

/-! ## Memory formats -/

/-- The cells `[a, a+l)` lie in `[lo, hi)` and are live. -/
def H2Q3SIn (live : Set ℤ) (lo hi a l : ℕ) : Prop :=
  lo ≤ a ∧ a+l ≤ hi ∧ oracleLightDenseSpan live a l

/-- The words of a unit context. -/
def h2Q3SCtxWords (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (catJ catL K tK tR : ℕ) : List ℤ :=
  [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
    ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
  List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
  List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))

/-- A unit context at `u` with the given `K, tK, tR` slots. The context and the catalogs of
depth `j` and `L` (fixed width `L+2`, `h2Q3HistWords`) lie below `top` and are live. The
catalogs avoid the slots `[u+8, u+11)` that `consts` writes (in the driver they lie in the
globals, below the context). -/
def H2Q3SCtxRaw (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (K tK tR : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top : ℕ) : Prop :=
  ∃ catJ catL : ℕ, Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR) ∧
    H2Q3SIn live 0 top u (h2Q3SCtxW U.L) ∧
    Seg mem catJ ((U.catalog A.j).flatMap (h2Q3HistWords U.L)) ∧
    H2Q3SIn live 0 top catJ ((U.L+2)*(U.catalog A.j).length) ∧
    (catJ+(U.L+2)*(U.catalog A.j).length ≤ u+8 ∨ u+11 ≤ catJ) ∧
    Seg mem catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)) ∧
    H2Q3SIn live 0 top catL ((U.L+2)*(U.catalog U.L).length) ∧
    (catL+(U.L+2)*(U.catalog U.L).length ≤ u+8 ∨ u+11 ≤ catL)

/-- The full unit context: `K = rateK`, `tK`, `tR`. -/
def H2Q3SCtxAt (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (u top : ℕ) : Prop :=
  H2Q3SCtxRaw U A ρ (A.rateK ρ) (A.tK ρ) (A.tR ρ) mem live u top

/-- The word-table entry of `q`: prefix index (`-1` if none), the `fullPath` flag, the shell
masks. -/
def h2Q3SWiWords (U : UnitSpec) (A : UnitAct U) (q : Word U.n) : List ℤ :=
  (match A.prefixIdx q with
    | none => -1
    | some p => (p.val : ℤ)) ::
  (if (U.fullPath q).isSome then 1 else 0) ::
  List.ofFn (fun d : Fin (U.L+1) => (h2Q3Mask (U.shell q d) : ℤ))

/-- The word table at `wi`, indexed by word code, width `L+3`. -/
def H2Q3SWiAt (U : UnitSpec) (A : UnitAct U) (mem : ℕ → ℤ) (live : Set ℤ) (wi : ℕ) : Prop :=
  ∀ q : Word U.n, Seg mem (wi+h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
    oracleLightDenseSpan live (wi+h2Q3WordCode q*(U.L+3)) (U.L+3)

/-- The code of a word as a memory word. -/
abbrev h2Q3SC {n : ℕ} (w : Word n) : ℤ := (h2Q3WordCode w : ℤ)

/-- **The prefix workspace** at `s` in greedy state `(S, rest)` with accepted array `acc`.
Header `[candP,|cands|,covP,|pairs|,rteP,|routes|,hitP,crP,kxP,krP,rxP,rrP,accP,|acc|]`, then:
* the candidates and the cover pairs (two codes each);
* the routes;
* per cover set the hit flag `S.any` and the count left in `rest`;
* per key cap and per route cap the counts in `S` and in `rest`;
* the accepted array `acc`, with room for `|cands|+|pairs|` words.
The blocks lie in this order and are pairwise disjoint (the increasing chain of pointers), all
in `[s, s+h2Q3SWsCells n)`: `14 + 7·5^n + 5·25^n ≤ 16+16·25^n` words. -/
def H2Q3SWsAt {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (S rest acc : List (Word U.n)) (mem : ℕ → ℤ) (live : Set ℤ) (s : ℕ) : Prop :=
  ∃ candP covP rteP hitP crP kxP krP rxP rrP accP : ℕ,
    Seg mem s [(candP : ℤ),((A.cands ρ p).length : ℤ),(covP : ℤ),((h2Q3SCovPairs A ρ p).length : ℤ),
      (rteP : ℤ),((h2Q3SRoutes A p).length : ℤ),(hitP : ℤ),(crP : ℤ),(kxP : ℤ),(krP : ℤ),
      (rxP : ℤ),(rrP : ℤ),(accP : ℤ),(acc.length : ℤ)] ∧
    H2Q3SIn live s (s+h2Q3SWsCells U.n) s 14 ∧
    s+14 ≤ candP ∧ candP+(A.cands ρ p).length ≤ covP ∧
    covP+2*(h2Q3SCovPairs A ρ p).length ≤ rteP ∧ rteP+(h2Q3SRoutes A p).length ≤ hitP ∧
    hitP+(h2Q3SCovPairs A ρ p).length ≤ crP ∧ crP+(h2Q3SCovPairs A ρ p).length ≤ kxP ∧
    kxP+5^U.n ≤ krP ∧ krP+5^U.n ≤ rxP ∧ rxP+(h2Q3SRoutes A p).length ≤ rrP ∧
    rrP+(h2Q3SRoutes A p).length ≤ accP ∧
    Seg mem candP ((A.cands ρ p).map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) candP (A.cands ρ p).length ∧
    Seg mem covP ((h2Q3SCovPairs A ρ p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) covP (2*(h2Q3SCovPairs A ρ p).length) ∧
    Seg mem rteP ((h2Q3SRoutes A p).map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rteP (h2Q3SRoutes A p).length ∧
    Seg mem hitP ((h2Q3SCovPairs A ρ p).map fun qb => if S.any (h2Q3SCovSet A p qb) then 1 else 0) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) hitP (h2Q3SCovPairs A ρ p).length ∧
    Seg mem crP ((h2Q3SCovPairs A ρ p).map fun qb => ((rest.countP (h2Q3SCovSet A p qb) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) crP (h2Q3SCovPairs A ρ p).length ∧
    Seg mem kxP ((allWords U.n).map fun k => ((S.countP (h2Q3SKeySet A ρ p k) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) kxP (5^U.n) ∧
    Seg mem krP ((allWords U.n).map fun k => ((rest.countP (h2Q3SKeySet A ρ p k) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) krP (5^U.n) ∧
    Seg mem rxP ((h2Q3SRoutes A p).map fun q => ((S.countP (h2Q3SRteSet A ρ p q) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rxP (h2Q3SRoutes A p).length ∧
    Seg mem rrP ((h2Q3SRoutes A p).map fun q => ((rest.countP (h2Q3SRteSet A ρ p q) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rrP (h2Q3SRoutes A p).length ∧
    Seg mem accP (acc.map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) accP acc.length ∧
    accP+(A.cands ρ p).length+(h2Q3SCovPairs A ρ p).length ≤ s+h2Q3SWsCells U.n

/-- Only the accepted array of the workspace at `s` (after completion). -/
def H2Q3SAccAt (n : ℕ) (acc : List (Word n)) (mem : ℕ → ℤ) (live : Set ℤ) (s : ℕ) : Prop :=
  ∃ accP : ℕ, mem (s+12) = (accP : ℤ) ∧ mem (s+13) = (acc.length : ℤ) ∧
    oracleLightDenseSpan live s 14 ∧ Seg mem accP (acc.map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells n) accP acc.length

/-- The output of a unit run in `[o, o')`: the base block `[ptr_p, len_p]` of every prefix at
`o+2p`, and the word codes of every list. -/
def H2Q3SOutAt {U : UnitSpec} (A : UnitAct U) (S : A.Sample) (mem : ℕ → ℤ) (live : Set ℤ)
    (o o' : ℕ) : Prop :=
  o+2*(U.catalog A.j).length ≤ o' ∧ oracleLightDenseSpan live o (2*(U.catalog A.j).length) ∧
  ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (o+2*p.val) [(ptr : ℤ),((S p).length : ℤ)] ∧
    Seg mem ptr ((S p).map h2Q3SC) ∧ H2Q3SIn live o o' ptr (S p).length

/-- **The stage globals** at `g` (built by the driver):
`[T,F,L,nmax,NC,unitTab,nTab,cat,polTab,anchor]`, with
* the unit specs `[h, sizes 0..L]` per `(τ,f)`;
* the unit sizes `n` per `(τ,f)`;
* the catalogs (`H2Q3OCatAt`);
* the policy table of `H2Q3OPolAt`.
Everything lies below `top` and is live. -/
def H2Q3SGlobAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (g top : ℕ) : Prop :=
  ∃ L nmax unitTab nTab cat polTab : ℕ,
    Seg mem g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),(nTab : ℤ),(cat : ℤ),
      (polTab : ℤ),(D.anchor : ℤ)] ∧ H2Q3SIn live 0 top g 10 ∧
    (∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax) ∧ NC = (nmax+1)^(F*(L+1)) ∧
    (∀ (τ : Fin T) (f : Fin F), Seg mem (unitTab+(τ.val*F+f.val)*(L+2))
      ((((G.fam τ).U f).h : ℤ) :: (List.range (L+1)).map fun t => ((((G.fam τ).U f).sizes t : ℕ) : ℤ))) ∧
    H2Q3SIn live 0 top unitTab (T*F*(L+2)) ∧
    (∀ (τ : Fin T) (f : Fin F), mem (nTab+τ.val*F+f.val) = (((G.fam τ).U f).n : ℤ)) ∧
    H2Q3SIn live 0 top nTab (T*F) ∧
    H2Q3OCatAt G L mem live cat top ∧
    (∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
      Seg mem (polTab+((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)]) ∧
    H2Q3SIn live 0 top polTab (T*NC*F*2)

/-! ## Limits -/

/-- The profile and the owner additions are at most `n` (so `ρ d + w d` and `Σ w` fit a word).
For a valid class, `ρ d ≤ shellSize d ≤ n` and `ρ d + w d ≤ shellSize d` (`unitActOf_feasible`). -/
def H2Q3SBnd (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) : Prop :=
  ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n

/-- The limits of a unit-level procedure called at depth `d` that nests `dd` levels. -/
def H2Q3SUnitLim (U : UnitSpec) (lim : Limits) (d dd : ℕ) : Prop :=
  Std lim ∧ d+dd ≤ lim.depth ∧ ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word

/-! ## Linking -/

/-- Entry addresses of the samples procedures. -/
structure H2Q3SAddr where
  rank : ℕ
  wiTab : ℕ
  shaped : ℕ
  inc : ℕ
  elig : ℕ
  keyFits : ℕ
  route : ℕ
  covHat : ℕ
  capHat : ℕ
  consts : ℕ
  sets : ℕ
  greedy : ℕ
  complete : ℕ
  valid : ℕ
  ctx : ℕ
  unitRun : ℕ
  driver : ℕ

/-- A relocatable part: its library (fixed length `len`) reads callee addresses from `A`. It owns
the `m` addresses `own A i`, which sit at `base + ent i`, and it meets `Give` once its callees
meet `Need`. -/
structure H2Q3SPart (m : ℕ) (own : H2Q3SAddr → Fin m → ℕ)
    (Need Give : H2Q3SAddr → Program → Prop) where
  lib : H2Q3SAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3SAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications of the procedures -/

/-- (P1) `rank(n, k)`: the code of the `k`-th word of `allWords n`. Pure. -/
def H2Q3SRankSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n k : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), Std lim → d+2 ≤ lim.depth →
    (((5^(n+1) : ℕ) : ℤ) ≤ lim.word) → k < 5^n →
    IMeets lim P A.rank d [(n : ℤ),(k : ℤ)] μ r (c*(n+1))
      (fun ret μ' r' => ret = (h2Q3RankCode n k : ℤ) ∧ μ' = μ ∧ r ⊆ r')

/-- (P2a) `wiTab(u, wi)`: the word table of the unit at `wi`. Writes only `[wi, wi+5^n(L+3))`. -/
def H2Q3SWiSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi : ℕ), H2Q3SUnitLim U lim d 3 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    top ≤ wi → wi+5^U.n*(U.L+3) ≤ lim.space →
    IMeets lim P A.wiTab d [(u : ℤ),(wi : ℤ)] μ r
      (c*(5^U.n*((U.catalog U.L).length+(U.catalog Ac.j).length+1)*(U.n+1)*(U.L+2)))
      (fun _ μ' r' => SameOutside μ μ' wi (5^U.n*(U.L+3)) ∧ r ⊆ r' ∧ H2Q3SWiAt U Ac μ' r' wi)

/-- (P2b) The five unit predicates on word codes, from the context and the word table (both
below `lim.space`). Pure, time `c·(n+1)(L+2)` each:
* `shaped(u,wi,p,ω)`: `ShapedW ρ p ω`;
* `inc(u,wi,q,b)`: `Inc ρ q b`;
* `elig(u,wi,p,q,b,ω)`: `Eligible p q (rawKey p b).1 ω`;
* `keyFits(u,wi,p,ω,k)`: `KeyFits ρ p ω (k, canonKey ρ)`;
* `route(u,wi,p,q,ω)`: `RouteOK ρ p q ω`. -/
def H2Q3SPredSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi : ℕ), H2Q3SUnitLim U lim d 2 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    H2Q3SWiAt U Ac μ r wi → top ≤ wi → wi+5^U.n*(U.L+3) ≤ lim.space →
    (∀ (p : Ac.Pre) (ω : Word U.n),
      IMeets lim P A.shaped d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC ω] μ r (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.ShapedW ρ p ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) ∧
    (∀ q b : Word U.n,
      IMeets lim P A.inc d [(u : ℤ),(wi : ℤ),h2Q3SC q,h2Q3SC b] μ r (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if U.Inc ρ q b then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (q b ω : Word U.n),
      IMeets lim P A.elig d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.Eligible p q (Ac.rawKey p b).1 ω then 1 else 0) ∧ μ' = μ ∧
          r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (ω k : Word U.n),
      IMeets lim P A.keyFits d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC ω,h2Q3SC k] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.KeyFits ρ p ω (k, Ac.canonKey ρ) then 1 else 0) ∧ μ' = μ ∧
          r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (q ω : Word U.n),
      IMeets lim P A.route d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC ω] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.RouteOK ρ p q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r'))

/-- (P3) The fixed-point terms. Pure, time `c·(u+1)·(b+1)`:
* `covHat(K,b,u)`: `u` steps `mulUp v (K-1) K`, each a shift-subtract division with quotient
  `< 2^(b+1)`, so `O(b)` steps (the word hypothesis covers `K·2^(b+1)`);
* `capHat(K,b,X,u,t)`: `powF` the same way, then a shift by `min(t-(X+e), b+2)`. When
  `t ≥ X+e+b+2` the shifted float is `1`, so no `2^t` is formed.
A clock independent of `b` is impossible: `covHat K b 0 = 2^b`. -/
def H2Q3SNumSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d K b u : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), Std lim → d+2 ≤ lim.depth → 1 ≤ K →
    (((2^(b+3)*(K+2)+u : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.covHat d [(K : ℤ),(b : ℤ),(u : ℤ)] μ r (c*((u+1)*(b+1)))
      (fun ret μ' r' => ret = (Greedy.covHat K b u : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    ∀ X t : ℕ, (((X+t : ℕ) : ℤ) ≤ lim.word) →
      IMeets lim P A.capHat d [(K : ℤ),(b : ℤ),(X : ℤ),(u : ℤ),(t : ℤ)] μ r (c*((u+1)*(b+1)))
        (fun ret μ' r' => ret = (Greedy.capHat K b X u t : ℤ) ∧ μ' = μ ∧ r ⊆ r')

/-- (P3b) `consts(u, sc)`: writes `K = rateK`, `tK` and `tR` into the context slots
`u+8..u+10`, from `n, L, j, ρ, w, sizes` (binomials, powers). It needs `ρ d ≤ n`, which holds for
valid classes. Writes only those slots and the scratch `[sc, sc+n+L+8)`. -/
def H2Q3SConstSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top sc K tK tR : ℕ), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxRaw U Ac ρ K tK tR μ r u top → H2Q3SBnd U Ac ρ → top ≤ sc →
    sc+(U.n+U.L+8) ≤ lim.space →
    IMeets lim P A.consts d [(u : ℤ),(sc : ℤ)] μ r (c*(U.n+U.L+2)^3)
      (fun _ μ' r' => SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧ (z < sc ∨ sc+(U.n+U.L+8) ≤ z)) μ μ' ∧
        r ⊆ r' ∧ H2Q3SCtxAt U Ac ρ μ' r' u top)

/-- (P4) `sets(u, wi, p, s)`: the workspace of prefix `p` at state `S = []`, `rest = cands`,
`acc = []`. Writes only `[s, s+h2Q3SWsCells n)`. Calls `rank` and the predicates. -/
def H2Q3SSetsSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    IMeets lim P A.sets d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)*(U.L+2)*125^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        H2Q3SWsAt Ac ρ p [] (Ac.cands ρ p) [] μ' r' s)

/-- (P5) `greedy(u, wi, p, s)`: the fixed-point pass. From the start state, the workspace ends in
state `S = R`, `rest = []` with `acc = R.reverse`, where
`R = runFix (rateK ρ) (fixBits U) (coverList ρ p) (capList ρ p) [] (cands ρ p)`. The decision is
the delta test `runFix_delta_iff` (only the sets containing the candidate) on the counters.
Writes only the workspace. Calls the predicates and the fixed-point terms, the latter at
`b = fixBits U = 10n+6` (hence the factor `(n+1)²`). -/
def H2Q3SGreedySpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    H2Q3SWsAt Ac ρ p [] (Ac.cands ρ p) [] μ r s →
    IMeets lim P A.greedy d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)^2*(U.L+2)*625^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        let R := Greedy.runFix (Ac.rateK ρ) (fixBits U) (Ac.coverList ρ p) (Ac.capList ρ p) []
          (Ac.cands ρ p)
        H2Q3SWsAt Ac ρ p R [] R.reverse μ' r' s)

/-- (P6) `complete(u, wi, p, s)`: cover completion. From state `S` (`rest = []`, `acc = S.reverse`,
`|S| ≤ |cands|`), the accepted array becomes `(complete (coverList ρ p) (cands ρ p) S).reverse`.
Writes only the workspace. Calls the predicates. -/
def H2Q3SCompleteSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre) (S : List (Word U.n)), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    S.length ≤ (Ac.cands ρ p).length → H2Q3SWsAt Ac ρ p S [] S.reverse μ r s →
    IMeets lim P A.complete d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)*(U.L+2)*125^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        H2Q3SAccAt U.n (Greedy.complete (Ac.coverList ρ p) (Ac.cands ρ p) S).reverse μ' r' s)

/-- (P7a) Class procedures on the globals at `g`:
* `valid(g,τ,code)`: is the class `h2Q3ClsOf code` valid? Pure, time `c·(F+1)(L+2)`.
* `ctx(g,τ,code,f,u,sc)`, for a valid code: the full context of unit `f` at `u`. This covers
  `j = min depth L` and `w` of the menu action from `polTab` (a menu table compiled from `C`),
  the catalog pointers from `cat`, and `consts`. Writes only `[u, u+ctxW)` and `[sc, sc+n+L+8)`.
  Time `c·((F+1)(L+2)+(n+L+2)^3)`. The owner rates of `C` have `|num|+den < h2Q3SOwnW C`
  (`h2Q3SOwnW_bound`), and the spec assumes `OwnW·UnitWord ≤ word`.
Both procedures read the class digits `h2Q3ClsOf code f d` from the driver's odometer at `dg`
(`F(L+1)` live cells below `top`): `Expr` has no division, so the digits of `code` cannot be
decoded within the clock. `code` itself is still passed, for the `polTab` index. -/
def H2Q3SClassSpec (C : MixCert) (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (g top : ℕ) (τ : Fin T) (code dg : ℕ),
    H2Q3SGlobAt C G sel NC μ r g top → top ≤ lim.space → code < NC →
    (∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ)) →
    H2Q3SIn r 0 top dg (F*((G.fam τ).L+1)) → Std lim → d+4 ≤ lim.depth →
    ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word →
    (∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
    ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.valid d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r (c*((F+1)*((G.fam τ).L+2)))
      (fun ret μ' r' => (ret = 1 ↔ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) ∧
        (ret = 0 ∨ ret = 1) ∧ μ' = μ ∧ r ⊆ r') ∧
    ((G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) →
      ∀ (f : Fin F) (u sc : ℕ), top ≤ u → u+h2Q3SCtxW (G.fam τ).L ≤ sc →
        sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ lim.space →
        IMeets lim P A.ctx d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] μ r
          (c*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3))
          (fun _ μ' r' =>
            SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (G.fam τ).L ≤ z) ∧
              (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
            H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
              ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L) ∧
            H2Q3SBnd ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
              ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f)))

/-- (P7b) `unitRun(u, o)`: for every prefix `p < |cat j|`, `sets`, `greedy` and `complete` in a
workspace, then the accepted array reversed into the output. The word table and workspaces lie
above the outputs, inside `[o, o+h2Q3SCellsU U)`. Returns `o'`, the end of the outputs, so
the outputs are `(smpFix ρ p).map code` in `[o, o')`. -/
def H2Q3SUnitRunSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top o : ℕ), H2Q3SUnitLim U lim d 4 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    top ≤ o → o+h2Q3SCellsU U ≤ lim.space →
    IMeets lim P A.unitRun d [(u : ℤ),(o : ℤ)] μ r (c*h2Q3SUW U)
      (fun ret μ' r' => ∃ o' : ℕ, ret = (o' : ℤ) ∧ o' ≤ o+h2Q3SCellsU U ∧
        SameOutside μ μ' o (h2Q3SCellsU U) ∧ r ⊆ r' ∧ H2Q3SOutAt Ac (Ac.smpFix ρ) μ' r' o o')

/-- (P7c) **The stage body** at `driver`, on the destructured precondition of `H2Q3OPol`:
1. the globals (unit counts `n` from the partition rows);
2. for every `τ` and class code `< NC`, `valid`; for a valid code and every unit, `ctx` and
   `unitRun`, and the base pointer is written into `smpTab`; for an invalid code, `0`;
3. the record `[fr',rd,cat,sh,pre,pol,smpT]` at `r'`, above all tables.
Cells below `fr` are unchanged.
Time
`c·(h2Q3SmpWork+1)`. -/
def H2Q3SDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3SAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) (rd frd cat sh pre pol L nmax NC : ℕ)
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ) (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] →
    oracleLightDenseSpan live r 6 → r+6 ≤ fr →
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r →
    H2Q3OPolAt C G sel entC mem live NC pol r → NC = (nmax+1)^(F*(L+1)) →
    Std lim → d+6 ≤ lim.depth → fr+h2Q3SmpCells G NC ≤ lim.space →
    (0 < T → ((h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word) →
    (0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' smpT : ℕ),
        t ≤ c*(h2Q3SmpWork G NC+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ fr' = r'+7 ∧ fr' ≤ fr+h2Q3SmpCells G NC ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        Seg out.mem r' [(fr' : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ)] ∧
        oracleLightDenseSpan live' r' 7 ∧
        H2Q3OBase C Q ps D hc G lim hn source plan b hb out.mem live' L nmax rd frd cat sh pre r' ∧
        H2Q3OPolAt C G sel entC out.mem live' NC pol r' ∧
        H2Q3OSmpAt C G sel (h2Q3Smp C G sel) out.mem live' NC smpT r'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `marg`: formats and procedure specifications of `fill`

The procedures and their
callees:

| part | procedure(s) | calls | size |
|---|---|---|---|
| reused P3b | `consts` (samples `H2Q3SConstSpec`) | – | (samples) |
| reused P7a | `valid`, `ctx` (samples `H2Q3SClassSpec`) | `consts` | (samples) |
| M1 | `glob(r₀, g)`: the samples globals `H2Q3SGlobAt` from the routes record | – | S |
| M2 | `bases(r₀, τ, bw)`: unit word codes of every bank row | – | M |
| M3 | `bidx(us, F, bw, bi, count, ws)`: padded class index of every bank row, or `-1` | – | M |
| M4 | `keyTab(u, sb, kt, ws)`: one unit's direct-address slot table | – | L |
| M5 | `umap(u, kt, um, ws)`: one unit's map `profile word × prefix ↦ slot` | – | M |
| M6 | `agg(bi, count, cb, st, xa, nin)`: one bank column into the padded array | – | S |
| M7 | `kpass(...)`: one unit's Kronecker step on a mixed-radix array | – | M |
| M8 | `kron(...)`: all units in increasing-ratio order, ping-pong buffers | `kpass` | M |
| M9 | `copy(...)`: one record's values for one column | – | M |
| M10 | `run(...)`: one class run of records | `bases, bidx, keyTab, umap, agg, kron, copy` | L |
| M11 | `driver`: the stage body (globals, class odometer, runs, record) | `glob, valid, ctx, run` | M |

Math parts: the value lemma `h2Q3M_value` (Kronecker sums are
the owner values), the regular-set cost `h2Q3M_cost`, the every-input caps `h2Q3M_caps`.

The unit-level procedures are generic in `(U, A, ρ, S)` and read the samples unit context
`H2Q3SCtxAt` (built by the reused `ctx`). The array procedures (`agg`, `kpass`, `kron`, `copy`)
are generic in plain memory tables.

**Algorithm of a class run** `(τ, c)` (records `s ∈ [s₀, s₁)`, sorted class-first by
`H2Q3ORoutesAt'`). Early returns (all values `0`): `cols = 0`, `count = 0`, or the padded
volume `in = Π_f din_f = 0` (then no copied base exists: the value lemma). Otherwise `bases`,
`bidx`, per unit `keyTab` and `umap`; then for every tag of the run and every column: `agg`,
`kron`, and `copy` for the run's records with that tag.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The objects of the marg stages -/

/-- The objects of `H2Q3ORoutes`, with the witnesses of `H2Q3ORoutesAt`, the record position `r₀`
and its frontier `fr₀`. -/
structure H2Q3MObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  sel : Sel C G
  entC : ∀ τ, (G.fam τ).Cls → ℕ
  smp : SmpAll C G sel
  hreq : ∀ z, D.request z < D.tags
  L : ℕ
  nmax : ℕ
  NC : ℕ
  rd : ℕ
  frd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  pol : ℕ
  smpT : ℕ
  ng : ℕ
  grp : ℕ
  rOff : ℕ
  aOff : ℕ
  gs : Fin ng → Fin (h2Q3Owner C G sel smp hreq entC).groups
  slot : ∀ g, (h2Q3Owner C G sel smp hreq entC).K g ≃ Fin ((h2Q3Owner C G sel smp hreq entC).keys g)
  descPtr : Fin ng → ℕ
  keyPtr : Fin ng → ℕ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  sk : Fin (h2QReqs x hp) → Fin ng → List ℕ
  rPtr : Fin (h2QReqs x hp) → ℕ
  aPtr : Fin (h2QReqs x hp) → ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3MObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The explicit owner. -/
abbrev O : H2MOwner o.D := h2Q3Owner C o.G o.sel o.smp o.hreq o.entC

/-- The `H2Q3ORoutes` record of the objects at `r₀`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(o.pol : ℤ),(o.smpT : ℤ),
    (o.ng : ℤ),(o.grp : ℤ),(o.rOff : ℤ),(o.aOff : ℤ)] ∧
  oracleLightDenseSpan live o.r₀ 11 ∧ o.r₀+11 ≤ o.fr₀ ∧
  H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat o.sh
    o.pre o.r₀ ∧
  H2Q3OPolAt C o.G o.sel o.entC mem live o.NC o.pol o.r₀ ∧ H2Q3OPolGood C Nb M ε o.G o.sel o.entC ∧
  H2Q3OSmpAt C o.G o.sel o.smp mem live o.NC o.smpT o.r₀ ∧ H2Q3OSmpGood C Nb o.G o.sel o.smp ∧
  H2Q3ORoutesAt' C o.hc o.G o.sel o.smp o.O o.gs o.slot o.descPtr o.keyPtr o.rl o.sk o.rPtr o.aPtr mem
    live o.grp o.rOff o.aOff o.r₀ ∧
  o.NC = (o.nmax+1)^(o.F*(o.L+1))

end H2Q3MObj

/-! ## Stage predicates -/

open Classical in
/-- After `fill`: record `[fr, r₀, grp']`. Per routed record `s`, at `grp'+4s`,
`[tag, entry, keys, valPtr]` of the group `gs s`, and at `valPtr` the compressed operand
`keys × cols` (the value conjunct of `H2MTabsAt'`, for the slots of `H2Q3ORoutesAt'`). The
operand volume is at most `polyBound h2Q3VolK h2Q3VolK [n]` on every input (from the stage's cells). -/
def H2Q3MVals (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (o : H2Q3MObj C x hp) (grp' : ℕ) (valPtr : Fin o.ng → ℕ),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ o.fr₀ ≤ r ∧
    Seg mem r [(fr : ℤ),(o.r₀ : ℤ),(grp' : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ r+3 ≤ fr ∧
    H2Q3SIn live 0 r grp' (4*o.ng) ∧
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] ∧
    ∀ s, Seg mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
        (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧
      H2Q3SIn live 0 r (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (c : Fin o.D.cols),
        mem (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val c.val)) (o.gs s) k

/-! ## Mathematical objects of the marginal pass -/

/-- The profile words of a unit: private count `h − Σ_d ρ_d`, in `allWords` order. -/
def h2Q3MProf (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) : List (Word U.n) :=
  (allWords U.n).filter fun w => (privSet w).card+∑ d, ρ d = U.h

open Classical in
/-- The output slots of a unit: pairs `(p, code γ)` of a prefix and an outside word that fits a
sampled word of `p` (with the canonical erased counts), prefix-major, `allWords` order. -/
def h2Q3MSlots (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    List (ℕ × ℕ) :=
  (List.finRange (U.catalog A.j).length).flatMap fun p =>
    ((allWords U.n).filter fun γ => ∃ ω ∈ S p, A.KeyFits ρ p ω (γ, A.canonKey ρ)).map
      fun γ => (p.val, h2Q3WordCode γ)

open Classical in
/-- The slot of word `w` in the table of prefix `p`, or `-1`. -/
def h2Q3MMap (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p : A.Pre) : ℤ :=
  if ∃ ω ∈ S p, A.KeyFits ρ p ω (A.rawKey p w) then
    (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode (A.rawKey p w).1) : ℕ) : ℤ)
  else -1

/-- The 0/1 unit matrix: `#{p | map (prof i) p = j}` (at most one prefix per slot). -/
def h2Q3MMat (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (j i : ℕ) : ℕ :=
  ((List.finRange (U.catalog A.j).length).filter fun p =>
    h2Q3MMap U A ρ S ((h2Q3MProf U ρ).getD i fun _ => none) p = (j : ℤ)).length

/-- Mixed radix (unit `0` fastest). -/
def h2Q3MRad {F : ℕ} (dims i : Fin F → ℕ) : ℕ :=
  ∑ f, i f*∏ f' ∈ Finset.univ.filter (fun f' => f' < f), dims f'

/-- The index box of `dims`. -/
abbrev h2Q3MBox {F : ℕ} (dims : Fin F → ℕ) : Finset (Fin F → ℕ) :=
  Fintype.piFinset fun f => Finset.range (dims f)

/-- Dimensions after transforming the units of `S`. -/
def h2Q3MDims {F : ℕ} (din dout : Fin F → ℕ) (S : Finset (Fin F)) : Fin F → ℕ :=
  fun f => if f ∈ S then dout f else din f

/-- The partial Kronecker product: units in `S` transformed by `A f`. -/
def h2Q3MKr {F : ℕ} (din : Fin F → ℕ) (A : Fin F → ℕ → ℕ → ℕ) (S : Finset (Fin F))
    (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) : ℤ :=
  ∑ i ∈ h2Q3MBox din, if ∀ f ∉ S, i f = k f then (∏ f ∈ S, (A f (k f) (i f) : ℤ))*x i else 0

/-- A mixed-radix array at `a`: `mem (a + rad dims k) = z k` on the box. -/
def H2Q3MArr {F : ℕ} (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (mem : ℕ → ℤ) (a : ℕ) : Prop :=
  ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k

/-- The scratch cells of one unit (binomial and power tables, digit and odometer arrays) used
by `bidx`, `keyTab` and `umap`; the callee may overwrite them freely. -/
def h2Q3MScr (n L : ℕ) : ℕ := (n+2)^2+4*(n+L+4)+16

/-! ## Per class quantities (for a family `fam`) -/

section Cls

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (c : fam.Cls)

/-- Padded input dimensions. -/
def h2Q3MDin : Fin F → ℕ := fun f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).length

/-- Output dimensions. -/
def h2Q3MDout : Fin F → ℕ := fun f =>
  (h2Q3MSlots (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)).length

/-- The unit matrices of the class. -/
def h2Q3MMats : Fin F → ℕ → ℕ → ℕ := fun f =>
  h2Q3MMat (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)

open Classical in
/-- The padded index of a base with unit words `w`, or `-1` (not of the class profile). -/
def h2Q3MBIdx (w : fam.UW) : ℤ :=
  if ∀ f, w f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f) then
    (h2Q3MRad (h2Q3MDin fam c) (fun f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).idxOf (w f)) : ℤ)
  else -1

/-- The workspace of a class run: base words and indices, unit contexts and scratch, digits,
key and map tables, the unit scratch (`h2Q3MScr`), the `bases` scratch (`Σ_f n_f = sites` cells, after
the bases table), and two ping-pong buffers of `max(in,out)` (sorted order). -/
def h2Q3MWs (count : ℕ) : ℕ :=
  count*(F+1)+(∑ f, (fam.U f).n)+F*(fam.L+1)+∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
    ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
    h2Q3MScr (fam.U f).n fam.L)+
  2*max (∏ f, h2Q3MDin fam c f) (∏ f, h2Q3MDout fam pol smp c f)+16

end Cls

open Classical in
/-- The per-class factor of `h2Q3MargWork` (without `tags·cols`). -/
def h2Q3MClassW (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (τ : Fin T) (c : (G.fam τ).Cls) : ℕ :=
  ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
    max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)*
    h2Q3MargW (G.fam τ) (h2QSites x hp)

open Classical in
/-- The fill work: the marg work (times `(L+2)^3` for the per-unit contexts), the records, the
class odometer, the globals, and the samples work (`keyTab` reads the sample lists of a class,
`Σ_f h2Q3SUW` per class; the odometer visits at most `NC` classes per `τ`). -/
def h2Q3MFillWork (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (L ng NC : ℕ) : ℕ :=
  (L+2)^3*h2Q3MargWork C G sel smp O+ng+T*NC*(F*(L+1)+1)+T*(h2QSites x hp+F+1)+1+h2Q3SmpWork G NC

open Classical in
/-- The fill cells: the record, the group records, the value tables of all groups, the globals,
and the largest class workspace (plus the `F` unit contexts and the `F(L+1)` odometer digits
below it). -/
def h2Q3MFillCells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (C : MixCert) (sel : Sel C G)
    (smp : SmpAll C G sel) (O : H2MOwner D) (ng : ℕ) : ℕ :=
  3+4*ng+(∑ g, O.keys g)*D.cols+(10+T*F)+
    Finset.univ.sup fun τ : Fin T => Finset.univ.sup fun c : (G.fam τ).Cls =>
      (h2Q3MWs (G.fam τ) (selPolicy C (sel τ)) (smp τ) c D.count+F*h2Q3SCtxW (G.fam τ).L+
        F*((G.fam τ).L+1))

/-! ## Linking -/

/-- Entry addresses of the fill procedures (`consts`, `valid`, `ctx` are the reused samples
procedures). -/
structure H2Q3MAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  glob : ℕ
  bases : ℕ
  bidx : ℕ
  keyTab : ℕ
  umap : ℕ
  agg : ℕ
  kpass : ℕ
  kron : ℕ
  copy : ℕ
  run : ℕ
  driver : ℕ

/-- The samples addresses of the reused procedures. -/
def H2Q3MAddr.toS (A : H2Q3MAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the fill library (as `H2Q3SPart`). -/
structure H2Q3MPart (m : ℕ) (own : H2Q3MAddr → Fin m → ℕ)
    (Need Give : H2Q3MAddr → Program → Prop) where
  lib : H2Q3MAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3MAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- A samples part as a fill part, at the samples addresses `A.toS`. -/
def H2Q3SPart.toM {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3MPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-! ## The environment -/

/-- The read-only inputs of every fill procedure: the routes record of `o` at `o.r₀` (all
below `o.fr₀`). Procedures write only at or above `o.fr₀`, so the environment persists. -/
def H2Q3MEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-- The unit contexts of class `c` at `us + f·ctxW` (built by the reused `ctx`). -/
def H2Q3MUnits {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (c : fam.Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (us top : ℕ) : Prop :=
  ∀ f, H2Q3SCtxAt (fam.U f) (fam.uact pol c f) (fam.clsρ c f) mem live
      (us+f.val*h2Q3SCtxW fam.L) top ∧ H2Q3SBnd (fam.U f) (fam.uact pol c f) (fam.clsρ c f)

/-- The sample lists of a unit at `sb` (the `H2Q3OSmpAt` layout). -/
def H2Q3MSmpAt (U : UnitSpec) (A : UnitAct U) (S : A.Sample) (mem : ℕ → ℤ) (live : Set ℤ)
    (sb top : ℕ) : Prop :=
  H2Q3SIn live 0 top sb (2*(U.catalog A.j).length) ∧
  ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (sb+2*p.val) [(ptr : ℤ),((S p).length : ℤ)] ∧
    Seg mem ptr ((S p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧ H2Q3SIn live 0 top ptr (S p).length

/-- The slot table of a unit at `kt` (`cat·5^n` cells). -/
def H2Q3MKeyTab (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (mem : ℕ → ℤ) (kt : ℕ) : Prop :=
  ∀ (p : A.Pre) (γ : Word U.n), mem (kt+p.val*5^U.n+h2Q3WordCode γ) =
    if (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U A ρ S then
      (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode γ) : ℕ) : ℤ) else -1

/-- The count matrix of a map table at `um` with rows of length `cat`. -/
def h2Q3MCnt (mem : ℕ → ℤ) (um cat : ℕ) (j i : ℕ) : ℕ :=
  ((List.range cat).filter fun p => mem (um+i*cat+p) = (j : ℤ)).length

/-- The value `copy` writes for key slot `t`: the slot words at `kp` (per unit the outside word
code, `-1` for a `none` component), the prefixes of the descriptor at `desc`, the slot tables
at `kt f` (row width `pw f = 5^{n_f}`), and the Kronecker output at `ya` (dims `dout`). -/
def h2Q3MCopyVal {F : ℕ} (mem : ℕ → ℤ) (desc kp : ℕ) (kt pw dout : Fin F → ℕ) (ya t : ℕ) : ℤ :=
  if ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) then
    if ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) then
      mem (ya+h2Q3MRad dout fun f => (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat)).toNat)
    else 0
  else 0

/-! ## Specifications of the procedures -/

/-- (M1) `glob(r₀, g)`: the samples globals at `g` (`10+T·F` cells: the header and the unit sizes
`n` from the partition rows; the other tables are the routes record's). -/
def H2Q3MGlobSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim →
    d+2 ≤ lim.depth → o.fr₀ ≤ g → g+(10+o.T*o.F) ≤ lim.space →
    IMeets lim P A.glob d [(o.r₀ : ℤ),(g : ℤ)] mem live (c*(o.T*(h2QSites x hp+o.F+1)+1))
      (fun _ μ' r' => SameOutside mem μ' g (10+o.T*o.F) ∧ live ⊆ r' ∧
        H2Q3SGlobAt C o.G o.sel o.NC μ' r' g (g+(10+o.T*o.F)))

/-- (M2) `bases(r₀, τ, bw)`: the unit word codes of every bank row, `count × F` at `bw`. Cost
`O((count+1)(sites+1)²)`; the `sites` cells at `bw+count*F` are scratch (the letter array). The `2^n ≤ count` mask codes are each tested against the `nG ≤ sites+1` groups
(`H2ADictNat`) in `O(n)` per group, and each row costs `O(n)`. -/
def H2Q3MBasesSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (bw : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live →
    Std lim → d+2 ≤ lim.depth → o.fr₀ ≤ bw → bw+o.D.count*o.F+h2QSites x hp ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.bases d [(o.r₀ : ℤ),(τ.val : ℤ),(bw : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^2))
      (fun _ μ' r' => SameOutside mem μ' bw (o.D.count*o.F+h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
        ∀ (β : o.D.Base) (f : Fin o.F),
          μ' (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ))

/-- (M3) `bidx(us, F, bw, bi, count, ws)`: the padded class index of every row (`h2Q3MBIdx`), from
the unit contexts at `us` and the word codes at `bw` (rows `W r`). Ranking in the profile list is
by binomial tables (`O(n_f²)` per unit) in the scratch at `ws` (the callee may overwrite
`[ws, ws+Σ scratch)`), then `O(n_f)` per row and unit. -/
def H2Q3MBidxSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls)
    (mem : ℕ → ℤ) (live : Set ℤ) (us top bw bi count ws : ℕ) (W : Fin count → fam.UW),
    Std lim → d+2 ≤ lim.depth → H2Q3MUnits fam pol cl mem live us top →
    (∀ (r : Fin count) (f : Fin F), mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ)) →
    H2Q3SIn live 0 top bw (count*F) → top ≤ bi → bi+count ≤ ws →
    ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space →
    (∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word) →
    (((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.bidx d [(us : ℤ),(F : ℤ),(bw : ℤ),(bi : ℤ),(count : ℤ),(ws : ℤ)] mem live
      (c*((count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(fam.L+1)))
      (fun _ μ' r' => SameOn (fun y => (y < bi ∨ bi+count ≤ y) ∧
          (y < ws ∨ ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (bi+count) bi count ∧
        ∀ r : Fin count, μ' (bi+r.val) = h2Q3MBIdx fam cl (W r))

/-- (M4) `keyTab(u, sb, kt, ws)`: the slot table of one unit, and returns the slot count. Per prefix:
zero the row (`5^n`), then enumerate the keys below each sampled word (`≤ 2^n` each). -/
def H2Q3MKeyTabSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top sb kt ws : ℕ), H2Q3SUnitLim U lim d 2 →
    H2Q3SCtxAt U Ac ρ mem live u top → H2Q3SBnd U Ac ρ → H2Q3MSmpAt U Ac S mem live sb top →
    top ≤ kt → kt+(U.catalog Ac.j).length*5^U.n ≤ ws → ws+h2Q3MScr U.n U.L ≤ lim.space →
    IMeets lim P A.keyTab d [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)] mem live
      (c*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n)))
      (fun ret μ' r' => ret = ((h2Q3MSlots U Ac ρ S).length : ℤ) ∧
        SameOn (fun y => (y < kt ∨ kt+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
        H2Q3MKeyTab U Ac ρ S μ' kt)

/-- (M5) `umap(u, kt, um, ws)`: the map table of one unit, `din × cat` at `um`: row `i` is the
profile word `i`, entry `p` its slot (`h2Q3MMap`). -/
def H2Q3MUmapSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top kt um ws : ℕ), H2Q3SUnitLim U lim d 2 →
    H2Q3SCtxAt U Ac ρ mem live u top → H2Q3SBnd U Ac ρ → H2Q3MKeyTab U Ac ρ S mem kt →
    H2Q3SIn live 0 top kt ((U.catalog Ac.j).length*5^U.n) → top ≤ um →
    um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ ws → ws+h2Q3MScr U.n U.L ≤ lim.space →
    IMeets lim P A.umap d [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)] mem live
      (c*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1))))
      (fun _ μ' r' => SameOn (fun y => (y < um ∨ um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
          ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length) ∧
        ∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
          μ' (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p)

/-- (M6) `agg(bi, count, cb, st, xa, nin)`: zero `[xa, xa+nin)` and add cell `cb+st·r` at the
index `bi[r]` of every row (`-1`: skipped). -/
def H2Q3MAggSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bi count cb st xa nin top : ℕ),
    Std lim → d+2 ≤ lim.depth → H2Q3SIn live 0 top bi count →
    (∀ r < count, cb+st*r < top ∧ ((cb+st*r : ℕ) : ℤ) ∈ live) →
    (∀ r < count, mem (bi+r) = -1 ∨ (0 ≤ mem (bi+r) ∧ mem (bi+r) < nin)) →
    (∑ r ∈ Finset.range count, |mem (cb+st*r)| ≤ lim.word) →
    top ≤ xa → xa+nin ≤ lim.space →
    IMeets lim P A.agg d [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)] mem live
      (c*(count+nin+1))
      (fun _ μ' r' => SameOutside mem μ' xa nin ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (xa+nin) xa nin ∧
        ∀ k < nin, μ' (xa+k) =
          ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0)

/-- (M7) `kpass(F, dp, f, m, um, cat, a, a')`: transform unit `f` of the array at `a` (dims at
`dp`) by the count matrix of the map table at `um` (below `top ≤ a'`; the input need not lie below `top`,
only be live, in range and disjoint from the output, so kron can ping-pong in both directions); the result (dims `dims[f := m]`) at `a'`.
The dims at `dp` are updated to `dims[f := m]`. -/
def H2Q3MKpassSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dims : Fin F → ℕ)
    (z : (Fin F → ℕ) → ℤ) (f : Fin F) (m dp um cat a a' top : ℕ),
    Std lim → d+2 ≤ lim.depth → (m : ℤ) ≤ lim.word →
    Seg mem dp (List.ofFn fun f => (dims f : ℤ)) →
    oracleLightDenseSpan live dp F → H2Q3SIn live 0 top um (dims f*cat) →
    (∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) → H2Q3MArr dims z mem a →
    (oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) → top ≤ a' →
    a'+∏ g, Function.update dims f m g ≤ lim.space →
    (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a') → dp+F ≤ a' →
    (∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) →
    IMeets lim P A.kpass d [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)]
      mem live (c*((∏ g, dims g)*(cat+1)+(∏ g, Function.update dims f m g)+F+1))
      (fun _ μ' r' => SameOn (fun y => (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) ∧
          (y < dp ∨ dp+F ≤ y)) mem μ' ∧ live ⊆ r' ∧
        Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) ∧
        H2Q3SIn r' 0 (a'+∏ g, Function.update dims f m g) a' (∏ g, Function.update dims f m g) ∧
        H2Q3MArr (Function.update dims f m)
          (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
          μ' a')

/-- (M8) `kron(F, dp, tp, a₁, a₂, V)`: all units, in increasing order of `dout f / din f`
(`h2Q3_sorted_prefix_sum_le` keeps every intermediate volume `≤ max(in, out) ≤ V`), ping-pong
between `a₁` (holding the input `x`, dims `din` at `dp`) and `a₂`. Unit `f`'s table descriptor
`[um_f, cat_f, dout_f]` is at `tp+3f`. Returns the buffer of the output
`h2Q3MKr din (count matrices) univ x` (dims `dout`). Every `din f ≥ 1`; the count matrices are
`0/1`. -/
def H2Q3MKronSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (din dout um cat : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (dp tp a₁ a₂ V top : ℕ),
    Std lim → d+3 ≤ lim.depth → (∀ f, 1 ≤ din f) →
    Seg mem dp (List.ofFn fun f => (din f : ℤ)) → oracleLightDenseSpan live dp F →
    (∀ f : Fin F, Seg mem (tp+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]) →
    H2Q3SIn live 0 top tp (3*F) → (∀ f, H2Q3SIn live 0 top (um f) (din f*cat f)) →
    (∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f) →
    (∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1) →
    (tp+3*F ≤ dp ∨ dp+F ≤ tp) → (∀ f, um f+din f*cat f ≤ dp ∨ dp+F ≤ um f) →
    (∀ f, um f+din f*cat f ≤ tp ∨ tp+3*F ≤ um f) →
    H2Q3MArr din x mem a₁ → max (∏ f, din f) (∏ f, dout f) ≤ V →
    H2Q3SIn live 0 (a₁+V) a₁ V → top ≤ a₁ → a₁+V ≤ a₂ → a₂+V ≤ lim.space → dp+F ≤ top →
    (∑ i ∈ h2Q3MBox din, |x i| ≤ lim.word) →
    IMeets lim P A.kron d [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)] mem live
      (c*((∑ f, cat f+F+1)*V+(F+1)^2))
      (fun ret μ' r' => (ret = a₁ ∨ ret = a₂) ∧
        SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (a₂+V) ret.toNat (∏ f, dout f) ∧
        H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x) μ'
          ret.toNat)

/-- (M9) `copy(F, desc, kp, keys, ktp, ya, dp, vp, cols, cl)`: column `cl` of one record's
values: slot `t` gets `h2Q3MCopyVal` (unit `f`'s slot table `[kt_f, 5^{n_f}]` at `ktp+2f`, the
output dims at `dp`). -/
def H2Q3MCopySpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys ktp ya dp vp cols cl top : ℕ),
    Std lim → d+2 ≤ lim.depth → (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) →
    Seg mem dp (List.ofFn fun f => (dout f : ℤ)) → ktp+2*F ≤ top → dp+F ≤ top →
    cl < cols → top ≤ vp → vp+keys*cols ≤ lim.space →
    oracleLightDenseSpan live ktp (2*F) → oracleLightDenseSpan live dp F →
    oracleLightDenseSpan live desc (2+2*F) → desc+(2+2*F) ≤ lim.space →
    (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) →
    oracleLightDenseSpan live kp (keys*(2*F)) → kp+keys*(2*F) ≤ lim.space →
    oracleLightDenseSpan live ya (∏ f, dout f) → ya+∏ f, dout f ≤ lim.space →
    (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f)) →
    (kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) → (desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc) →
    (ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) →
    IMeets lim P A.copy d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (c*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t)

/-- The bank bound of the word: `(count+1)·(|cell|+1) ≤ word` for every bank cell. -/
def H2Q3MBankWord {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (lim : Limits) : Prop :=
  ∀ t < D.tags, ∀ r < D.count, ∀ k < D.cols,
    (((D.count+1)*((mem (D.cell t r k)).natAbs+1) : ℕ) : ℤ) ≤ lim.word

open Classical in
/-- (M10) `run(r₀, s₀, s₁, us, grp', a, w)`: the class run of the records `s ∈ [s₀, s₁)`, all of
the valid class `(τ, cl)` (by their descriptors), with the unit contexts at `us`. It allocates
the value tables at increasing `valPtr s` from `a` (`Σ keys·cols` cells; returns the end), writes
the group records `[tag, entry, keys, valPtr]` at `grp'+4s`, and uses the workspace at `w`.
Values: `copy` gives the Kronecker sums (`h2Q3MCopyVal`), which are the owner values by the
value lemma `h2Q3M_value` and `H2Q3ODescOK`. Early returns: `cols = 0`, `count = 0`, `in = 0`.

How `run` supplies the hypotheses added to `copy`, `kpass`, `kron` (layout: `us` contexts and
tables below `top`, value tables `[a, w)`, workspace `[w, ...)` above, all inside `lim.space`):
* `kron`: the dims `dp`, descriptors `tp` and map tables `um f` are three disjoint workspace
  regions (allocated one after another), so the three disjointness hypotheses hold; the count
  matrices are `0/1` since a prefix has at most one slot (`h2Q3MMat`); `kpass` gets `dp+F ≤ a'`
  from `dp+F ≤ top ≤ a₁ ≤ a'`.
* `copy`: `kp`, `desc`, `ya` and the slot tables are live (written by earlier procedures or
  the record) and below `lim.space`; `ya` (the kron output buffer) and the tables are workspace,
  disjoint from the value tables `[vp, vp+keys*cols) ⊆ [a, w)`; slots are `< dout f` since they
  are `idxOf` in the slot list (`H2Q3MKeyTab`), `|mem (ya+i)| ≤ word` from the `kron` result
  bound (`H2Q3MBankWord` and the value lemma); `0 ≤ mem (desc+2+2f)` holds because the prefixes
  in the descriptor are natural numbers (the prefix descriptors of the class record). If any of
  these cannot come from the `run`
  environment, tell main. -/
def H2Q3MRunSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us top grp' a w : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim →
    d+4 ≤ lim.depth → (o.G.fam τ).ValidCls o.D.anchor cl → s₀ ≤ s₁ → s₁ ≤ o.ng →
    (∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ → mem (o.descPtr s) = (τ.val : ℤ) ∧
      mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) cl : ℤ)) →
    H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top →
    o.fr₀ ≤ grp' → grp'+4*o.ng ≤ top → top ≤ a →
    a+(∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
      o.O.keys (o.gs s)*o.D.cols) ≤ w →
    w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    (((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
    IMeets lim P A.run d [(o.r₀ : ℤ),(s₀ : ℤ),(s₁ : ℤ),(us : ℤ),(grp' : ℤ),(a : ℤ),(w : ℤ)] mem live
      (c*((o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ cl*(o.D.tags*o.D.cols)+
        ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
          ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
        ∑ f, h2Q3SUW ((o.G.fam τ).U f)))
      (fun ret μ' r' => ∃ valPtr : Fin o.ng → ℕ,
        ret = ((a+∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
          o.O.keys (o.gs s)*o.D.cols : ℕ) : ℤ) ∧
        SameOn (fun y => (y < a ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl
            o.D.count ≤ y) ∧ ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ →
            (y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y)) mem μ' ∧ live ⊆ r' ∧
        ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ →
          Seg μ' (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
            (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧ oracleLightDenseSpan r' (grp'+4*s.val) 4 ∧
          a ≤ valPtr s ∧ H2Q3SIn r' 0 (a+∑ s' ∈ Finset.univ.filter (fun s' : Fin o.ng => s₀ ≤ s'.val ∧ s'.val < s₁),
            o.O.keys (o.gs s')*o.D.cols) (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
          (∀ s' : Fin o.ng, s < s' → s'.val < s₁ →
            valPtr s+o.O.keys (o.gs s)*o.D.cols ≤ valPtr s') ∧
          ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
            μ' (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
              alignedCompressedOwnerValue o.O.copied o.O.key
                (fun β => μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k)

/-- (M11) **The stage body** at `driver`, on the routes record `o` at `r = o.r₀`, `fr = o.fr₀`:
1. `glob` (the samples globals, for the reused `valid`/`ctx`) and the group table `grp'`;
2. the class odometer over `(τ, code)` (`T·NC` steps, digits at `dg` incrementally), walking
   the class-sorted records: for the class of the next record, `ctx` for every unit, then `run`;
3. the record `[fr', r₀, grp']` at `r'`, above all tables.
Cells below `fr` are unchanged (so `o.Rec` persists). Time `c·(h2Q3MFillWork+1)`. -/
def H2Q3MDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3MObj C x hp),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+6 ≤ lim.depth →
    o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
    (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) →
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3MVals C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the ranking mathematics
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- Words of length `r` with exactly `q` nones. -/
def h2q3m3N : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | r+1, 0 => 4*h2q3m3N r 0
  | r+1, q+1 => h2q3m3N r q+4*h2q3m3N r (q+1)

def h2q3m3cnt {n : ℕ} (w : Word n) : ℕ := (privSet w).card

/-- The words with `m` nones, in `allWords` order. -/
def h2q3m3prof (n m : ℕ) : List (Word n) :=
  (allWords n).filter fun w => decide (h2q3m3cnt w = m)

theorem h2q3m3cnt_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2q3m3cnt (Fin.cons l w : Word (n+1)) = h2q3m3cnt w + if l = none then 1 else 0 := by
  unfold h2q3m3cnt privSet
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [add_comm]

theorem h2q3m3prof_succ (n m : ℕ) : h2q3m3prof (n+1) m =
    (if m = 0 then [] else (h2q3m3prof n (m-1)).map (fun w => (Fin.cons none w : Word (n+1)))) ++
    (ltrs.tail.flatMap fun l => (h2q3m3prof n m).map (fun w => (Fin.cons l w : Word (n+1)))) := by
  unfold h2q3m3prof
  rw [allWords, List.filter_flatMap]
  have e : ltrs = none :: ltrs.tail := rfl
  conv_lhs => rw [e]
  rw [List.flatMap_cons]
  congr 1
  · rw [List.filter_map]
    split_ifs with h
    · subst h
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro a _
      simp [h2q3m3cnt_cons]
    · congr 1
      apply List.filter_congr
      intro w _
      simp only [Function.comp, h2q3m3cnt_cons, ite_true, decide_eq_decide]
      omega
  · refine List.flatMap_congr fun l hl => ?_
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro w _
    have : l ≠ none := by
      intro h; subst h; simp [ltrs, List.tail] at hl
    simp [Function.comp, h2q3m3cnt_cons, this]

theorem h2q3m3prof_length : ∀ n m, (h2q3m3prof n m).length = h2q3m3N n m
  | 0, m => by
    unfold h2q3m3prof
    rcases m with _ | m <;>
    simp [allWords, h2q3m3N, h2q3m3cnt, privSet]
  | n+1, m => by
    rw [h2q3m3prof_succ]
    have hl : ((ltrs.tail.flatMap fun l => (h2q3m3prof n m).map
        (fun w => (Fin.cons l w : Word (n+1))))).length = 4*h2q3m3N n m := by
      simp [ltrs, List.length_flatMap, h2q3m3prof_length n m]
      ring
    rcases m with _ | q
    · simp [hl, h2q3m3N]
    · simp [hl, h2q3m3N, h2q3m3prof_length n q]

/-- Position of a letter in `ltrs`. -/
def h2q3m3ord (l : Ltr) : ℕ := ltrs.idxOf l

/-- The rank of a word among the words with its own none count. -/
def h2q3m3rk : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n+1, w =>
    (if w 0 = none then 0 else
      (if 1 ≤ h2q3m3cnt (Fin.tail w) then h2q3m3N n (h2q3m3cnt (Fin.tail w) - 1) else 0) +
        (h2q3m3ord (w 0) - 1)*h2q3m3N n (h2q3m3cnt (Fin.tail w))) + h2q3m3rk n (Fin.tail w)

theorem h2q3m3_cons_inj {n : ℕ} (l : Ltr) :
    Function.Injective (fun w : Word n => (Fin.cons l w : Word (n+1))) := fun a b h =>
  funext fun i => by simpa using congrFun h i.succ

theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (L : List α) (x : α) :
    (L.map f).idxOf (f x) = L.idxOf x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = x
    · subst h; simp
    · have : f a ≠ f x := fun e => h (hf e)
      simp [List.idxOf_cons, h, this, ih]

theorem h2q3m3_block {n : ℕ} (P : List (Word n)) (ls : List Ltr) (hls : ls.Nodup) (l : Ltr)
    (hl : l ∈ ls) (v : Word n) (hv : v ∈ P) :
    ((ls.flatMap fun l' => P.map (fun w => (Fin.cons l' w : Word (n+1)))).idxOf
      (Fin.cons l v : Word (n+1))) = ls.idxOf l*P.length + P.idxOf v := by
  induction ls with
  | nil => simp at hl
  | cons a t ih =>
    rw [List.flatMap_cons]
    have hinj := fun b : Ltr => h2q3m3_cons_inj (n := n) b
    by_cases h : l = a
    · subst h
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)]
      simp [idxOf_map_inj _ (hinj l)]
    · have hlt : l ∈ t := by simpa [h] using hl
      have hnm : (Fin.cons l v : Word (n+1)) ∉ P.map (fun w => (Fin.cons a w : Word (n+1))) := by
        simp only [List.mem_map, not_exists, not_and]
        intro w _ e
        have := congrFun e 0
        simp at this; exact h this.symm
      rw [List.idxOf_append_of_notMem hnm, List.length_map,
        ih (List.nodup_cons.mp hls).2 hlt]
      simp [List.idxOf_cons, h, Ne.symm h]
      ring

theorem h2q3m3_idxOf : ∀ (n : ℕ) (w : Word n),
    (h2q3m3prof n (h2q3m3cnt w)).idxOf w = h2q3m3rk n w
  | 0, w => by
    have : w = Fin.elim0 := funext fun i => i.elim0
    subst this
    simp [h2q3m3prof, allWords, h2q3m3cnt, privSet, h2q3m3rk]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have ih := h2q3m3_idxOf n v
    have hmem : v ∈ h2q3m3prof n (h2q3m3cnt v) := by
      simp [h2q3m3prof, mem_allWords]
    rw [h2q3m3cnt_cons, h2q3m3prof_succ]
    simp only [h2q3m3rk, Fin.cons_zero, Fin.tail_cons]
    by_cases hl : l = none
    · subst hl
      simp only [ite_true, add_tsub_cancel_right, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false]
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨v, hmem, rfl⟩),
        idxOf_map_inj _ (h2q3m3_cons_inj none), ih]
      simp
    · simp only [hl, ite_false, add_zero]
      have hnm : (Fin.cons l v : Word (n+1)) ∉ (if h2q3m3cnt v = 0 then [] else
          (h2q3m3prof n (h2q3m3cnt v-1)).map (fun w => (Fin.cons none w : Word (n+1)))) := by
        split_ifs
        · simp
        · simp only [List.mem_map, not_exists, not_and]
          intro w _ e
          have := congrFun e 0
          simp at this; exact hl this.symm
      rw [List.idxOf_append_of_notMem hnm,
        h2q3m3_block _ _ (by simp [ltrs]) l (by revert hl; rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]) v hmem, h2q3m3prof_length, ih]
      have ho : List.idxOf l ltrs.tail = h2q3m3ord l - 1 := by
        unfold h2q3m3ord
        revert hl; rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]
      have hlen : (if h2q3m3cnt v = 0 then ([] : List (Word (n+1))) else List.map
          (fun w => (Fin.cons none w : Word (n+1))) (h2q3m3prof n (h2q3m3cnt v - 1))).length =
          if 1 ≤ h2q3m3cnt v then h2q3m3N n (h2q3m3cnt v - 1) else 0 := by
        by_cases h0 : h2q3m3cnt v = 0
        · simp [h0]
        · rw [if_neg h0, if_pos (by omega), List.length_map, h2q3m3prof_length]
      rw [hlen, ho]; ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the greedy top-down decoder and its rank
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The digit of `rest` at weight `pw` (greedy, at most 4). -/
def h2q3m3dig (rest pw : ℕ) : ℕ :=
  if 4*pw ≤ rest then 4 else if 3*pw ≤ rest then 3 else if 2*pw ≤ rest then 2
  else if pw ≤ rest then 1 else 0

/-- Letter code to the position in `ltrs`. -/
def h2q3m3ordc (a : ℕ) : ℕ := if a = 2 then 3 else if a = 3 then 2 else a

/-- The contribution of a non-none letter of position `ordc`, with `q` nones above, `t` below. -/
def h2q3m3ctr (t q o : ℕ) : ℕ :=
  (if 1 ≤ q then h2q3m3N t (q-1) else 0)+(o-1)*h2q3m3N t q

/-- The state after `t` steps: `(rest, q, acc)`. -/
def h2q3m3st (n code : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (code, 0, 0)
  | t+1 =>
    let s := h2q3m3st n code t
    let a := h2q3m3dig s.1 (5^(n-1-t))
    (s.1-a*5^(n-1-t), if a = 0 then s.2.1+1 else s.2.1,
      if a = 0 then s.2.2 else s.2.2+h2q3m3ctr t s.2.1 (h2q3m3ordc a))

theorem h2q3m3dig_le (r pw : ℕ) : h2q3m3dig r pw ≤ 4 := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_mul (r pw : ℕ) : h2q3m3dig r pw*pw ≤ r := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_lt (r pw : ℕ) (h : r < 5*pw) : r-h2q3m3dig r pw*pw < pw := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_scale (l r pw : ℕ) (hl : l < 5) :
    h2q3m3dig (l+5*r) (5*pw) = h2q3m3dig r pw := by
  unfold h2q3m3dig
  have h1 : 4*(5*pw) ≤ l+5*r ↔ 4*pw ≤ r := by omega
  have h2 : 3*(5*pw) ≤ l+5*r ↔ 3*pw ≤ r := by omega
  have h3 : 2*(5*pw) ≤ l+5*r ↔ 2*pw ≤ r := by omega
  have h4 : 5*pw ≤ l+5*r ↔ pw ≤ r := by omega
  simp only [h1, h2, h3, h4]

theorem h2q3m3dig_small (l : ℕ) (hl : l < 5) : h2q3m3dig l 1 = l := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3st_succ_cons (n l c : ℕ) (hl : l < 5) (hc : c < 5^n) :
    ∀ t ≤ n, h2q3m3st (n+1) (l+5*c) t =
      ((h2q3m3st n c t).1*5+l, (h2q3m3st n c t).2) ∧ (h2q3m3st n c t).1 < 5^(n-t) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨by simp [h2q3m3st]; ring, by simpa [h2q3m3st] using hc⟩
  | succ t ih =>
    intro ht
    obtain ⟨e, hlt⟩ := ih (by omega)
    have hp : 5^(n-t) = 5*5^(n-1-t) := by
      rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
    have hq : n+1-1-t = (n-1-t)+1 := by omega
    simp only [h2q3m3st]
    rw [e, hq]
    rcases hS : h2q3m3st n c t with ⟨r, q, acc⟩
    rw [hS] at hlt
    simp only at hlt ⊢
    have h5 : 5^(n-1-t+1) = 5*5^(n-1-t) := by ring
    rw [h5, show r*5+l = l+5*r by ring, h2q3m3dig_scale _ _ _ hl]
    have hm := h2q3m3dig_mul r (5^(n-1-t))
    have hlt' : r < 5*5^(n-1-t) := by rw [← hp]; exact hlt
    have hd := h2q3m3dig_lt r _ hlt'
    refine ⟨?_, ?_⟩
    · have e2 : h2q3m3dig r (5^(n-1-t))*(5*5^(n-1-t)) = 5*(h2q3m3dig r (5^(n-1-t))*5^(n-1-t)) := by ring
      rw [e2]
      congr 1
      omega
    · rw [show n-(t+1) = n-1-t by omega]; exact hd

theorem h2q3m3_letter_lt (l : Ltr) : h2QLetter l < 5 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m3_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m3_ordc (l : Ltr) : h2q3m3ordc (h2QLetter l) = h2q3m3ord l := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter, h2q3m3ordc, h2q3m3ord, ltrs]

theorem h2q3m3_code_cons {n : ℕ} (l : Ltr) (v : Word n) :
    h2Q3WordCode (Fin.cons l v : Word (n+1)) = h2QLetter l+5*h2Q3WordCode v := by
  unfold h2Q3WordCode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]

theorem h2q3m3_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rw [h2q3m3_code_cons]
    have := h2q3m3_letter_lt l
    have := h2q3m3_code_lt v
    rw [pow_succ]; omega

theorem h2q3m3st_word : ∀ {n : ℕ} (w : Word n),
    h2q3m3st n (h2Q3WordCode w) n = (0, h2q3m3cnt w, h2q3m3rk n w)
  | 0, w => by simp [h2q3m3st, h2Q3WordCode, h2q3m3cnt, privSet, h2q3m3rk]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have ih := h2q3m3st_word v
    have hl := h2q3m3_letter_lt l
    obtain ⟨e, hlt⟩ := h2q3m3st_succ_cons n (h2QLetter l) (h2Q3WordCode v) hl
      (h2q3m3_code_lt v) n le_rfl
    rw [h2q3m3_code_cons]
    rw [ih] at e
    simp only [h2q3m3st, Nat.sub_self, pow_zero] at hlt ⊢
    rw [e]
    simp only [h2q3m3rk, h2q3m3cnt_cons, Fin.cons_zero, Fin.tail_cons, Nat.add_sub_cancel,
      zero_mul, zero_add, show n+1-1-n = 0 by omega, pow_zero, h2q3m3dig_small _ hl,
      Nat.sub_self, one_mul]
    rw [h2q3m3_ordc]
    by_cases hn : l = none
    · have := (h2q3m3_letter_zero l).mpr hn
      subst hn; simp [h2QLetter]
    · have := mt (h2q3m3_letter_zero l).mp hn
      simp [hn, this, h2q3m3ctr]; ring

/-- The profile list of a unit is the none-count list for `h - Σρ` (or empty). -/
theorem h2q3m3_prof_link (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) :
    h2Q3MProf U ρ = if ∑ d, ρ d ≤ U.h then h2q3m3prof U.n (U.h-∑ d, ρ d) else [] := by
  unfold h2Q3MProf h2q3m3prof
  split_ifs with h
  · apply List.filter_congr
    intro w _
    unfold h2q3m3cnt
    rw [Bool.decide_congr (by omega : (privSet w).card + ∑ d, ρ d = U.h ↔ (privSet w).card = U.h - ∑ d, ρ d)]
  · rw [List.filter_eq_nil_iff]
    intro w _
    rw [decide_eq_true_iff]
    omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): straight-line blocks with conditional sets and calls with effects

A variant of the `Sl` blocks: registers are naturals; extra steps
`cset c x e` (`if c then x := e`) and `stm1 a e` (`mem[a] := e - 1` in `ℤ`); a call has a
result, a new memory and a new live set given by functions of its arguments and the memory.
The model's live set `r` is only a lower bound of the actual one.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Register tests. -/
inductive Cn
  | lt (a b : Expr)
  | eq (a b : Expr)

def Cn.cond : Cn → Cond
  | .lt a b => .lt a b
  | .eq a b => .eq a b

def Cn.b (ρ : ℕ → ℕ) : Cn → Bool
  | .lt a b => decide (slEv ρ a < slEv ρ b)
  | .eq a b => decide (slEv ρ a = slEv ρ b)

def Cn.ok (ρ : ℕ → ℕ) (B : ℕ) : Cn → Prop
  | .lt a b => slRok ρ B a ∧ slRok ρ B b
  | .eq a b => slRok ρ B a ∧ slRok ρ B b

def Cn.cost : Cn → ℕ
  | .lt a b => a.cost+b.cost+1
  | .eq a b => a.cost+b.cost+1

inductive Sm
  | set (x : ℕ) (e : Expr)
  | ld (x : ℕ) (a : Expr)
  | st (a e : Expr)
  | stm1 (a e : Expr)
  | cset (c : Cn) (x : ℕ) (e : Expr)
  | call (p : ℕ) (args : List Expr) (x : ℕ)

def Sm.stmt : Sm → Stmt
  | .set x e => .set x e
  | .ld x a => .set x (M a)
  | .st a e => .store a e
  | .stm1 a e => .store a (e -' k 1)
  | .cset c x e => .ite c.cond (.set x e) .skip
  | .call p args x => .call p args x

theorem Cn.cond_cost (c : Cn) : c.cond.cost = c.cost := by cases c <;> rfl

def smStmt : List Sm → Stmt
  | [] => .skip
  | s :: l => s.stmt ;; smStmt l

/-- The oracles of the calls: result, memory, live set, time. -/
structure SmEnv where
  O : ℕ → List ℕ → (ℕ → ℤ) → ℕ
  Mf : ℕ → List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  Rf : ℕ → List ℕ → Set ℤ → Set ℤ
  Tc : ℕ → List ℕ → ℕ

section Sem

variable (E : SmEnv)

def Sm.step : Sm → SlSt → SlSt
  | .set x e, s => ⟨Function.update s.ρ x (slEv s.ρ e), s.μ, s.r⟩
  | .ld x a, s => ⟨Function.update s.ρ x (s.μ (slEv s.ρ a)).toNat, s.μ, s.r⟩
  | .st a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .stm1 a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) ((slEv s.ρ e : ℤ)-1),
      insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .cset c x e, s => ⟨if c.b s.ρ then Function.update s.ρ x (slEv s.ρ e) else s.ρ, s.μ, s.r⟩
  | .call p args x, s => ⟨Function.update s.ρ x (E.O p (args.map (slEv s.ρ)) s.μ),
      E.Mf p (args.map (slEv s.ρ)) s.μ, E.Rf p (args.map (slEv s.ρ)) s.r⟩

def Sm.ok (lim : Limits) (P : Program) (d B : ℕ) : Sm → SlSt → Prop
  | .set _ e, s => slRok s.ρ B e
  | .ld _ a, s => slRok s.ρ B a ∧ slEv s.ρ a < lim.space ∧ ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r ∧
      0 ≤ s.μ (slEv s.ρ a)
  | .st a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space
  | .stm1 a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space ∧ slEv s.ρ e ≤ B ∧
      1 ≤ B
  | .cset c x e, s => c.ok s.ρ B ∧ (c.b s.ρ = true → slRok s.ρ B e)
  | .call p args _, s => (∀ e ∈ args, slRok s.ρ B e) ∧ d < lim.depth ∧
      s.r ⊆ E.Rf p (args.map (slEv s.ρ)) s.r ∧ ∀ r0, s.r ⊆ r0 →
      IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0
        (E.Tc p (args.map (slEv s.ρ)))
        fun ret μ' r' => ret = ((E.O p (args.map (slEv s.ρ)) s.μ : ℕ) : ℤ) ∧
          μ' = E.Mf p (args.map (slEv s.ρ)) s.μ ∧ E.Rf p (args.map (slEv s.ρ)) s.r ⊆ r'

def Sm.cost : Sm → SlSt → ℕ
  | .set _ e, _ => e.cost+1
  | .ld _ a, _ => a.cost+2
  | .st a e, _ => a.cost+e.cost+1
  | .stm1 a e, _ => a.cost+e.cost+3
  | .cset c _ e, _ => c.cost+e.cost+2
  | .call p args _, s => (args.map Expr.cost).sum+2+E.Tc p (args.map (slEv s.ρ))

def smRun : List Sm → SlSt → SlSt
  | [], s => s
  | a :: l, s => smRun l (a.step E s)

def smOk (lim : Limits) (P : Program) (d B : ℕ) : List Sm → SlSt → Prop
  | [], _ => True
  | a :: l, s => a.ok E lim P d B s ∧ smOk lim P d B l (a.step E s)

def smCost : List Sm → SlSt → ℕ
  | [], _ => 0
  | a :: l, s => a.cost E s+smCost l (a.step E s)

end Sem

section Lemmas

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem Cn.iends_ite {σ : State} {r : Set ℤ} {ρ : ℕ → ℕ} (c : Cn) (hB : (B : ℤ) ≤ lim.word)
    (hσ : ∀ x, σ.loc x = (ρ x : ℤ)) (hc : c.ok ρ B) :
    c.cond.Safe lim σ ∧ OracleNativeConditionReads σ r c.cond ∧
      (c.cond.Holds σ ↔ c.b ρ = true) := by
  cases c with
  | lt a b =>
    have ha := slEsr (r := r) hσ hB a hc.1
    have hb := slEsr (r := r) hσ hB b hc.2
    refine ⟨⟨ha.1, hb.1⟩, ⟨ha.2.2, hb.2.2⟩, ?_⟩
    simp only [Cond.Holds, Cn.cond, Cn.b, decide_eq_true_eq, ha.2.1, hb.2.1]
    exact_mod_cast Iff.rfl
  | eq a b =>
    have ha := slEsr (r := r) hσ hB a hc.1
    have hb := slEsr (r := r) hσ hB b hc.2
    refine ⟨⟨ha.1, hb.1⟩, ⟨ha.2.2, hb.2.2⟩, ?_⟩
    simp only [Cond.Holds, Cn.cond, Cn.b, decide_eq_true_eq, ha.2.1, hb.2.1]
    exact_mod_cast Iff.rfl

theorem Sm.iends (hB : (B : ℤ) ≤ lim.word) (a : Sm) (s : SlSt) (r0 : Set ℤ) (hr : s.r ⊆ r0)
    (h : a.ok E lim P d B s) :
    IEnds lim P d a.stmt s.σ r0 (a.cost E s) fun σ' r' =>
      σ' = (a.step E s).σ ∧ (a.step E s).r ⊆ r' := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  cases a with
  | set x e =>
    have he := slEsr (r := r0) hσ hB e h
    refine IEnds.set he.1 he.2.2 (by simp [Sm.cost]) ?_
    rw [he.2.1]
    refine ⟨?_, hr⟩
    simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x _
  | ld x a =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have hreg := slRok_reg _ _ a h1
    refine IEnds.set (e := M a) ⟨ha.1, ?_⟩ ?_ (by simp [Sm.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h2⟩
    · exact ⟨ha.2.2, by rw [ha.2.1]; exact hr h3⟩
    · have hv : (M a).val s.σ = s.μ (slEv s.ρ a) := by
        simp only [Expr.val, ha.2.1, Int.toNat_natCast]; rfl
      rw [hv]
      refine ⟨?_, hr⟩
      simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases hy : y = x
      · subst hy; simp [Function.update_apply]; omega
      · simp [Function.update_apply, hy]
  | st a e =>
    obtain ⟨h1, h2, h3⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have he := slEsr (r := r0) hσ hB e h2
    refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 (by simp [Sm.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, he.2.1, Int.toNat_natCast]
      exact ⟨rfl, Set.insert_subset_insert hr⟩
  | stm1 a e =>
    obtain ⟨h1, h2, h3, h3', h4⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have he := slEsr (r := r0) hσ hB e h2
    have hb : (slEv s.ρ e : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h3') hB
    have h1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4) hB
    have hk : ESR lim s.σ r0 (k 1) 1 := by simpa using ESR.const (lim := lim) (σ := s.σ) (r := r0) (n := 1) h1'
    have hs := ESR.sub he hk (by rw [abs_le]; constructor <;> omega)
    refine IEnds.store ha.1 hs.1 ?_ ha.2.2 hs.2.2 (by simp [Sm.cost, Expr.cost]; omega) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, hs.2.1, Int.toNat_natCast]
      exact ⟨rfl, Set.insert_subset_insert hr⟩
  | cset c x e =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hs, hrd, hh⟩ := Cn.iends_ite (r := r0) c hB hσ h1
    refine IEnds.ite hs hrd (fun ht => ?_) (fun ht => ?_) (by simp only [Sm.cost, Cn.cond_cost]; omega)
    · have hcb := hh.mp ht
      have he := slEsr (r := r0) hσ hB e (h2 hcb)
      refine IEnds.set he.1 he.2.2 ?_ ?_
      · simp only [Sm.cost, Cn.cond_cost]; omega
      · rw [he.2.1]
        refine ⟨?_, hr⟩
        simp only [Sm.step, hcb, ite_true, SlSt.σ, State.mk.injEq, and_true]
        exact update_σ_loc s x _
    · have hcb : c.b s.ρ = false := by
        cases hb : c.b s.ρ
        · rfl
        · exact absurd (hh.mpr hb) ht
      refine IEnds.skip ⟨?_, hr⟩
      simp [Sm.step, hcb, SlSt.σ]
  | call p args x =>
    obtain ⟨h1, h2, -, h3⟩ := h
    refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      (T' := E.Tc p (args.map (slEv s.ρ)))
      (R := fun ret μ' r' => ret = ((E.O p (args.map (slEv s.ρ)) s.μ : ℕ) : ℤ) ∧
          μ' = E.Mf p (args.map (slEv s.ρ)) s.μ ∧ E.Rf p (args.map (slEv s.ρ)) s.r ⊆ r')
      (hp := h3 r0 hr) (fun e he => (slEsr (r := r0) hσ hB e (h1 e he)).1) ?_
      (fun e he => (slEsr (r := r0) hσ hB e (h1 e he)).2.2) h2 (by simp [Sm.cost]) ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := r0) hσ hB e (h1 e he)).2.1
    · rintro ret μ' r' ⟨rfl, rfl, hr'⟩
      refine ⟨?_, hr'⟩
      simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
      exact update_σ_loc s x _

end Lemmas

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): counting loops and sequences over the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def Sm.dest : Sm → Option ℕ
  | .set x _ => some x
  | .ld x _ => some x
  | .st _ _ => none
  | .stm1 _ _ => none
  | .cset _ x _ => some x
  | .call _ _ x => some x

section Loops

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem smIEnds (hB : (B : ℤ) ≤ lim.word) : ∀ (l : List Sm) (s : SlSt) (r0 : Set ℤ), s.r ⊆ r0 →
    smOk E lim P d B l s → IEnds lim P d (smStmt l) s.σ r0 (smCost E l s) fun σ' r' =>
      σ' = (smRun E l s).σ ∧ (smRun E l s).r ⊆ r'
  | [], s, r0, hr, _ => IEnds.skip ⟨rfl, hr⟩
  | a :: l, s, r0, hr, ⟨h1, h2⟩ => by
      refine IEnds.seq _ (Sm.iends E hB a s r0 hr h1) ?_ (by simp [smCost])
      rintro σ' r' ⟨rfl, hr'⟩
      refine (smIEnds hB l (a.step E s) r' hr' h2).mono (by simp [smCost]) ?_
      exact fun σ' r' h => h

theorem Sm.step_ρ_ne (a : Sm) (s : SlSt) {x : ℕ} (h : a.dest ≠ some x) :
    (a.step E s).ρ x = s.ρ x := by
  cases a <;> simp_all [Sm.dest, Sm.step, Function.update_apply, Ne.symm]
  split_ifs <;> simp_all [Function.update_apply, Ne.symm]

theorem smRun_ρ_ne : ∀ (l : List Sm) (s : SlSt) {x : ℕ}, (∀ a ∈ l, a.dest ≠ some x) →
    (smRun E l s).ρ x = s.ρ x
  | [], s, x, _ => rfl
  | a :: l, s, x, h => by
      rw [smRun, smRun_ρ_ne l _ (fun b hb => h b (by simp [hb])), Sm.step_ρ_ne E a s (h a (by simp))]

theorem smRun_append (l1 l2 : List Sm) (s : SlSt) :
    smRun E (l1 ++ l2) s = smRun E l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons a l ih => simp [smRun, ih]

def smIter (body : List Sm) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := smRun E body (smIter body i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem smIter_counter (body : List Sm) (i : ℕ) (s0 : SlSt) (hb : ∀ a ∈ body, a.dest ≠ some i) :
    ∀ j, (smIter E body i s0 j).ρ i = j
  | 0 => by simp [smIter]
  | j+1 => by simp [smIter]

theorem smFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sm)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i s0 j).ρ B hi ∧ slEv (smIter E body i s0 j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i s0 j)) (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (smStmt body)) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (smIter E body i s0 n).σ ∧ (smIter E body i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (smIter E body i s0 j).σ ∧ (smIter E body i s0 j).r ⊆ r) n
    (fun j => smCost E body (smIter E body i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [smIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (smIEnds E hB body _ r hr (hok j hj)).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (smRun E body (smIter E body i s0 j)).ρ i = j := by
      rw [smRun_ρ_ne E body _ hbody]; exact smIter_counter E body i s0 hbody j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [smIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (smRun E body (smIter E body i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (smIter E body i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

/-- `pre ; for ; post`. -/
theorem smProc3_iends (hB : (B : ℤ) ≤ lim.word) (pre post body : List Sm) (i : ℕ) (hi : Expr) (n : ℕ)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hpre : smOk E lim P d B pre s0)
    (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i (smRun E pre s0) j).ρ B hi ∧
      slEv (smIter E body i (smRun E pre s0) j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i (smRun E pre s0) j))
    (hpost : smOk E lim P d B post (smIter E body i (smRun E pre s0) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (smStmt pre ;; (Stmt.for i hi (smStmt body) ;; smStmt post)) s0.σ r0
      (smCost E pre s0 +
        (((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i (smRun E pre s0) j)+7))+hi.cost+5) +
        smCost E post (smIter E body i (smRun E pre s0) n)))
      fun σ' r' => σ' = (smRun E post (smIter E body i (smRun E pre s0) n)).σ ∧
        (smRun E post (smIter E body i (smRun E pre s0) n)).r ⊆ r' := by
  refine IEnds.seq _ (smIEnds E hB pre s0 r0 hr0 hpre) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (smFor_iends E hB i hi n body (smRun E pre s0) r1 hr1 hbody hhi hok hn) ?_
    (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  refine (smIEnds E hB post _ r2 hr2 hpost).mono (by omega) ?_
  exact fun _ _ h => h

end Loops

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): helpers for procedures `pre ; for ; post` over the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cells `[a, a+l)` as a set of addresses. -/
def m3cells (a l : ℕ) : Set ℤ := {z | (a : ℤ) ≤ z ∧ z < a+l}

theorem m3frame (l : List ℕ) : frame (l.map (fun z : ℕ => (z : ℤ))) = fun x => ((l.getD x 0 : ℕ) : ℤ) := by
  funext x
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[x]? <;> simp

/-- The initial state of a procedure on the arguments `l`. -/
def m3init (l : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : SlSt := ⟨fun x => l.getD x 0, μ, r⟩

theorem m3init_σ (l : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    (m3init l μ r).σ = ⟨frame (l.map (fun z : ℕ => (z : ℤ))), μ⟩ := by
  simp [m3init, SlSt.σ, m3frame]

theorem m3_ofnat_le {lim : Limits} {x : ℕ} (h : (x : ℤ) ≤ lim.word) : x ≤ lim.word.toNat := by omega

/-- The final state of `pre ; for ; post`. -/
def m3fin (E : SmEnv) (pre body post : List Sm) (i n : ℕ) (s0 : SlSt) : SlSt :=
  smRun E post (smIter E body i (smRun E pre s0) n)

/-- The cost of `pre ; for ; post`. -/
def m3cost (E : SmEnv) (pre body post : List Sm) (i : ℕ) (hi : Expr) (n : ℕ) (s0 : SlSt) : ℕ :=
  smCost E pre s0 +
    (((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i (smRun E pre s0) j)+7))+hi.cost+5) +
    smCost E post (smIter E body i (smRun E pre s0) n))

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3proc3_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre post body : List Sm) (i : ℕ) (hi : Expr)
    (n : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre ;; (Stmt.for i hi (smStmt body) ;; smStmt post)))
    (hpre : smOk E lim P d B pre (m3init vals μ r0))
    (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i (smRun E pre (m3init vals μ r0)) j).ρ B hi ∧
      slEv (smIter E body i (smRun E pre (m3init vals μ r0)) j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i (smRun E pre (m3init vals μ r0)) j))
    (hpost : smOk E lim P d B post (smIter E body i (smRun E pre (m3init vals μ r0)) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (m3cost E pre body post i hi n (m3init vals μ r0))
      fun ret μ' r' => ret = (((m3fin E pre body post i n (m3init vals μ r0)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (m3fin E pre body post i n (m3init vals μ r0)).μ ∧
        (m3fin E pre body post i n (m3init vals μ r0)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  have h := smProc3_iends E hB pre post body i hi n (m3init vals μ r0) r0 (Set.Subset.refl _) hpre
    hbody hhi hok hpost hn
  rw [m3init_σ] at h
  refine h.mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the zeroing loop `mem[a..a+len) := 0`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[a, len, j]`. -/
def h2q3m3ZeroBody : List Sm := [.st (v 0 +' v 2) (k 0)]
def h2q3m3Zero : Stmt :=
  smStmt [] ;; (Stmt.for 2 (v 1) (smStmt h2q3m3ZeroBody) ;; smStmt [])

/-- The memory after zeroing `[a, a+j)`. -/
def m3zeroMem (μ : ℕ → ℤ) (a j : ℕ) : ℕ → ℤ :=
  fun z => if a ≤ z ∧ z < a+j then 0 else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem m3zero_iter (a len : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ len, (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 0 = a ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 1 = len ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).μ = m3zeroMem μ a j ∧
      r0 ⊆ (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).r ∧
      m3cells a j ⊆ (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m3zeroMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j = s at *
    simp only [smRun, h2q3m3ZeroBody, Sm.step, slEv, Function.update_apply, h0, h1, h2]
    refine ⟨by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = a+j
      · subst hz
        simp [m3zeroMem]
      · rw [Function.update_of_ne hz, hm]; simp only [m3zeroMem]
        by_cases h3 : a ≤ z ∧ z < a+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((a+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3m3Zero_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3m3ZeroBody [] 2 (v 1) n s0 = 13*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3ZeroBody, Finset.sum_const]
  ring

theorem h2q3m3Zero_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Zero)
    (a len : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : a+len ≤ lim.space) (hsB : lim.space ≤ B)
    (hn : (len : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(len : ℤ)] μ r0 (13*len+6)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = m3zeroMem μ a len ∧ r0 ⊆ r' ∧ m3cells a len ⊆ r' := by
  have hit := m3zero_iter E a len μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3m3ZeroBody 2 (v 1) len [a, len] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3m3Zero_cost]) ?_
  · trivial
  · simp [h2q3m3ZeroBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    simp only [smOk, h2q3m3ZeroBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, and_true]
    exact ⟨⟨trivial, trivial, by omega⟩, by omega, by omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, hm, hr, hc⟩ := hit len le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-2: the good-catalog phase

The phase body runs the layout prelude `pcLayoutPre` and then calls `pcCatalogMainBody`. That
procedure fills a scratch region at `tabBase`, builds the powers table and the scan context,
runs `selectorGoodCatalogConcrete` on the loaded locator matrices, stores the count at `catBase`
and writes the stripped masks after it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The library -/

/-- The 26 procedures of the concrete scan, entry (`collect`) at `b`. -/
def pcScanLib (b : ℕ) : Program :=
  [selectorBuildGoodCatalogBody (b+1),
   selectorInitVisitSubsetsBody (b+2) (b+3),
   selectorSubsetSuffixBody,
   selectorVisitSubsetsBody (b+4) (b+5),
   selectorEmitMaskVisitBody (b+9) (b+8),
   selectorSubsetStepBody (b+6) (b+7),
   selectorSubsetPivotBody,
   selectorSubsetSuffixBody,
   selectorAppendMaskTagBody,
   selectorGoodCatalogVisitorBody (b+10),
   selectorGoodCandidateTestBody (b+11) (b+12),
   selectorGoodPrepareCandidateBody (b+13) (b+14) (b+15),
   selectorGoodRestrictionTestBody (b+16) (b+18),
   fillBody,
   walshSupportScatterBody,
   selectorGoodComplementBody,
   selectorGoodRestrictionBody (b+17),
   selectorGoodRestrictionRowBody,
   selectorGoodBinaryDeterminantBody (b+19),
   selectorGoodBinaryStageBody (b+20) (b+21) (b+24),
   selectorGoodBinaryPivotBody,
   selectorGoodBinaryMaybeSwapBody (b+22),
   selectorGoodBinarySwapBody (b+23),
   copyBody,
   selectorGoodBinaryEliminateBody (b+25),
   selectorGoodBinaryRowAddBody]

def pcScanLib_links {P : Program} {b : ℕ} (h : Installed P b (pcScanLib b)) :
    SelectorGoodCatalogScanLinks P b := by
  have c (i : ℕ) (hi : i < 26) : P[b+i]? = (pcScanLib b)[i]? := h i (by simpa [pcScanLib] using hi)
  exact
    { visit := b+1, init := b+2, loop := b+3, emit := b+4, step := b+5, pivot := b+6,
      suffix := b+7, sink := b+8, test := b+9
      collectCode := by simpa [pcScanLib] using c 0 (by omega)
      visitCode := by simpa [pcScanLib] using c 1 (by omega)
      initCode := by simpa [pcScanLib] using c 2 (by omega)
      loopCode := by simpa [pcScanLib] using c 3 (by omega)
      emitCode := by simpa [pcScanLib] using c 4 (by omega)
      stepCode := by simpa [pcScanLib] using c 5 (by omega)
      pivotCode := by simpa [pcScanLib] using c 6 (by omega)
      suffixCode := by simpa [pcScanLib] using c 7 (by omega)
      sinkCode := by simpa [pcScanLib] using c 8 (by omega)
      tester :=
        { tester := b+10, prepare := b+11, test := b+12, fill := b+13, scatter := b+14,
          complement := b+15, restrict := b+16, row := b+17, determinant := b+18,
          stage := b+19, find := b+20, chooseSwap := b+21, swap := b+22, copy := b+23,
          eliminate := b+24, addRow := b+25
          visitor := by simpa [pcScanLib] using c 9 (by omega)
          testerCode := by simpa [pcScanLib] using c 10 (by omega)
          prepareCode := by simpa [pcScanLib] using c 11 (by omega)
          fillCode := by simpa [pcScanLib] using c 13 (by omega)
          scatterCode := by simpa [pcScanLib] using c 14 (by omega)
          complementCode := by simpa [pcScanLib] using c 15 (by omega)
          testCode := by simpa [pcScanLib] using c 12 (by omega)
          restrictCode := by simpa [pcScanLib] using c 16 (by omega)
          rowCode := by simpa [pcScanLib] using c 17 (by omega)
          determinantCode := by simpa [pcScanLib] using c 18 (by omega)
          stageCode := by simpa [pcScanLib] using c 19 (by omega)
          findCode := by simpa [pcScanLib] using c 20 (by omega)
          chooseSwapCode := by simpa [pcScanLib] using c 21 (by omega)
          swapCode := by simpa [pcScanLib] using c 22 (by omega)
          copyCode := by simpa [pcScanLib] using c 23 (by omega)
          eliminateCode := by simpa [pcScanLib] using c 24 (by omega)
          addRowCode := by simpa [pcScanLib] using c 25 (by omega) } }

/-- The main procedure's arguments, read from the layout registers 13..21. -/
def pcCatalogArgExprs : List Expr :=
  let S := v 21
  let ctx := S +' v 14
  let sites := ctx +' k 18
  let dst := sites +' v 13
  let cursor := dst +' v 18
  [v 19,v 13,v 14,v 15,v 18,v 20,S,ctx,sites,dst,cursor,cursor +' k 1,
    v 14 +' k 18 +' v 13 +' v 18 +' k 1 +' (v 14 *' v 14 +' k 4 *' v 14)]

/-- The phase body. -/
def pcCatalogPhaseBody (b : ℕ) : Stmt :=
  .seq (pcLayoutPre (b+1)) (.call (b+6) pcCatalogArgExprs 0)

/-- The phase library, phase body at `b`. -/
def pcCatalogLib (b : ℕ) : Program :=
  [pcCatalogPhaseBody b] ++ pcLayoutLib ++
    [pcCatalogMainBody (b+7) (b+8) (b+9) (b+10) (b+36),fillBody,walshFrequencyPowersBody,
      pcCtxBody] ++ pcScanLib (b+10) ++ [pcStripBody]

/-! ## The catalog enumeration -/

theorem pcCatalogReady_of {m k : ℕ} (Mx : BinaryLocatorMatrixPair m k) {mem : ℕ → ℤ} {cat : ℕ}
    (hVals : ∀ i (hi : i < (selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx)
      ((m+k).choose m)).length),
      mem (cat+1+i) = (selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m))[i]-1) :
    ∃ blockAt : ℕ → WalshBandBlock m k,
      (∀ j < (selectorGoodLocatorFamily Mx).card, blockAt j ∈ selectorGoodLocatorFamily Mx ∧
        mem (cat+1+j) = (selectorPhysicalGoodMask (blockAt j) : ℤ)) ∧
      ∀ Q ∈ selectorGoodLocatorFamily Mx, ∃ j < (selectorGoodLocatorFamily Mx).card, blockAt j = Q := by
  classical
  set tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m) with htags
  have hLen : tags.length = (selectorGoodLocatorFamily Mx).card := selectorGoodLocatorCatalog_card Mx
  have hFind (j : ℕ) (hj : j < tags.length) :
      ∃ Q ∈ selectorGoodLocatorFamily Mx, tags[j] = (selectorPhysicalGoodMask Q : ℤ)+1 :=
    (selectorGoodCatalog_mem Mx tags[j]).mp (List.getElem_mem hj)
  let dflt : WalshBandBlock m k := ⟨(Finset.univ : Finset (Fin m)).map (Fin.castAddEmb k), by simp⟩
  let blockAt : ℕ → WalshBandBlock m k := fun j =>
    if hj : j < tags.length then Classical.choose (hFind j hj) else dflt
  have hAt (j : ℕ) (hj : j < tags.length) : blockAt j ∈ selectorGoodLocatorFamily Mx ∧
      tags[j] = (selectorPhysicalGoodMask (blockAt j) : ℤ)+1 := by
    simp only [blockAt,hj,↓reduceDIte]
    exact Classical.choose_spec (hFind j hj)
  refine ⟨blockAt,fun j hj => ?_,fun Q hQ => ?_⟩
  · rw [← hLen] at hj
    refine ⟨(hAt j hj).1,?_⟩
    rw [hVals j hj,(hAt j hj).2]
    ring
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem.mp ((selectorGoodCatalog_mem Mx _).mpr ⟨Q,hQ,rfl⟩)
    obtain ⟨hj,hEq⟩ := hj
    refine ⟨j,hLen ▸ hj,selectorPhysicalGoodMask.injective ?_⟩
    have h := (hAt j hj).2.symm.trans hEq
    exact_mod_cast add_right_cancel h

/-! ## Time -/

/-- Closing a cover-phase clock: `t₁ ≤ A·(Y+1)`, `c ≤ B·N+e`, `N ≤ Y` give
`t₁+(k+c) ≤ C·(Y+1)` once `A+B+k+e ≤ C`. -/
theorem pcClockClose {t1 c k e Y N A B C : ℕ} (ht : t1 ≤ A*(Y+1)) (hc : c ≤ B*N+e) (hN : N ≤ Y)
    (hC : A+B+k+e ≤ C) : t1+(k+c) ≤ C*(Y+1) := by
  have h1 : B*N ≤ B*Y := Nat.mul_le_mul_left _ hN
  have h2 : (A+B+k+e)*(Y+1) ≤ C*(Y+1) := Nat.mul_le_mul_right _ hC
  have h3 : k ≤ k*(Y+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h4 : e ≤ e*(Y+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h5 : (A+B+k+e)*(Y+1) = A*(Y+1)+B*Y+B+k*(Y+1)+e*(Y+1) := by ring
  omega

theorem pcVisitorTime_le (n : ℕ) : selectorGoodCatalogVisitorTime n n ≤ 100000*(n+1)^3 := by
  have := selectorGoodBinaryDeterminantTime_le n
  unfold selectorGoodCatalogVisitorTime selectorGoodCandidateTestTime selectorGoodPrepareCandidateTime
    selectorGoodRestrictionTestTime selectorGoodRestrictionTime selectorGoodRestrictionRowTime
    selectorGoodComplementTime walshSupportScatterTime Light.fillTime
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

theorem pcVisitorTime_mono {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n) :
    selectorGoodCatalogVisitorTime m k ≤ selectorGoodCatalogVisitorTime n n := by
  unfold selectorGoodCatalogVisitorTime selectorGoodCandidateTestTime selectorGoodPrepareCandidateTime
    selectorGoodRestrictionTestTime selectorGoodRestrictionTime selectorGoodRestrictionRowTime
    selectorGoodBinaryDeterminantTime selectorGoodBinaryStageTime selectorGoodBinaryPivotTime
    selectorGoodBinarySwapTime selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime
    selectorGoodComplementTime walshSupportScatterTime Light.fillTime Light.copyTime
  have hmk : m+k ≤ n+n := by omega
  gcongr

theorem pcCatalogMainTime_le (m k : ℕ) :
    pcCatalogMainTime m k ≤ 200000*((m+k).choose m*(m+k+1)^3) := by
  set n := m+k
  set c := n.choose m
  have hc : 1 ≤ c := Nat.choose_pos (by omega)
  have hV : selectorGoodCatalogVisitorTime m k ≤ 100000*(n+1)^3 :=
    (pcVisitorTime_mono (by omega) (by omega)).trans (pcVisitorTime_le n)
  unfold pcCatalogMainTime selectorGoodCatalogConcreteTime pcScanLen selectorGoodCandidateScratch
  change 16*m+c*(selectorGoodCatalogVisitorTime m k+60*m+215)+100+
    13*(n+18+m+c+1+(n*n+4*n))+45*c+30*n+1000 ≤ _
  have h1 : n*n ≤ (n+1)^3 := by nlinarith
  have h2 : n+1 ≤ (n+1)^3 := by nlinarith
  have h3 : c*(n+1) ≤ c*(n+1)^3 := Nat.mul_le_mul_left _ h2
  have h4 : (n+1)^3 ≤ c*(n+1)^3 := Nat.le_mul_of_pos_left _ hc
  have h5 : c*selectorGoodCatalogVisitorTime m k ≤ c*(100000*(n+1)^3) := Nat.mul_le_mul_left _ hV
  have h6 : c ≤ c*(n+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have h7 : c*(m+1) ≤ c*(n+1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem pcCube_le (M : ℕ) : (M+1)^3 ≤ 8*4^M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    · have h : (M+1+1)^3 ≤ 4*(M+1)^3 := by nlinarith [Nat.zero_le (M*M)]
      have h4 : 4^(M+1) = 4*4^M := by rw [pow_succ]; ring
      rw [h4]
      omega

theorem pcCatalogPhaseMainTime_le {M k n : ℕ} (hW : M+k ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    pcCatalogMainTime M k ≤ 2^48*n^2 := by
  have hT := pcCatalogMainTime_le M k
  have hCap : (M+k).choose M ≤ 2^(11*M) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hW)
  have hCube : (M+k+1)^3 ≤ 1331*(8*4^M) := by
    have h1 : (M+k+1)^3 ≤ (11*(M+1))^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 := pcCube_le M
    calc (M+k+1)^3 ≤ (11*(M+1))^3 := h1
      _ = 1331*(M+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hPow : 2^(11*M)*4^M = (2^M)^13 := by
    rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]; ring_nf
  calc pcCatalogMainTime M k ≤ 200000*((M+k).choose M*(M+k+1)^3) := hT
    _ ≤ 200000*(2^(11*M)*(1331*(8*4^M))) := by gcongr
    _ = 2129600000*(2^(11*M)*4^M) := by ring
    _ = 2129600000*(2^M)^13 := by rw [hPow]
    _ ≤ 2129600000*(65536*n^2) := Nat.mul_le_mul_left _ h13
    _ ≤ 2^48*n^2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)

/-- Cells used by the phase above `ptr`, through the layout and the scan scratch at `tabBase`. -/
theorem pcCatalogCells_le {n M k L1 : ℕ} (hL : L1 ≤ n+1) (hW : M+k ≤ 11*M) (h4M : 4^M ≤ 2*n)
    (h2W : 2^(M+k) ≤ (2*n)^4) :
    18*L1+(M+k)*(M+k)+1+(M+k).choose M+2^M*(M+k).choose M+
      ((M+k)+18+M+(M+k).choose M+1+((M+k)*(M+k)+4*(M+k))) ≤ 2^20*(n+1)^5 := by
  set W := M+k
  set C := W.choose M
  have hC : C ≤ 16*n^4 := (Nat.choose_le_two_pow _ _).trans (h2W.trans_eq (by ring))
  have hA : 2^M ≤ 2*n := (Nat.pow_le_pow_left (by norm_num) M).trans h4M
  have hM : M ≤ 2*n := (Nat.lt_two_pow_self).le.trans hA
  have hWn : W ≤ 22*n := by omega
  have hWW : W*W ≤ 484*(n*n) := by nlinarith
  have hAC : 2^M*C ≤ 32*n^5 := by
    calc 2^M*C ≤ (2*n)*(16*n^4) := Nat.mul_le_mul hA hC
      _ = 32*n^5 := by ring
  set N := n+1
  have hn1 : n ≤ N^5 := by
    have : N ≤ N^5 := Nat.le_self_pow (by norm_num) N
    omega
  have hn2 : n*n ≤ N^5 := by
    have : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn4 : n^4 ≤ N^5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn5 : n^5 ≤ N^5 := Nat.pow_le_pow_left (by omega) 5
  have hN : 1 ≤ N^5 := Nat.one_le_pow _ _ (by omega)
  omega

theorem pcParN_le (ps : List ℕ) : parN ps+1 ≤ (ps.map (·+1)).prod := by
  cases ps with
  | nil => simp [parN]
  | cons p ps =>
    simp only [parN,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.prod_cons]
    have : 1 ≤ (ps.map (·+1)).prod := by
      apply Nat.one_le_iff_ne_zero.mpr
      simp [List.prod_eq_zero_iff]
    nlinarith

/-- The phase's need: the layout and the scan scratch, and 20 call levels. -/
def pcCatalogNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 2^20*(parN pars+1)^5, depth := 20 }

theorem pcCatalogNeed_poly : PolyNeedN pcCatalogNeed := by
  refine ⟨20,5,fun ps => ?_⟩
  have h := pcParN_le ps
  have h5 : (parN ps+1)^5 ≤ (ps.map (·+1)).prod^5 := Nat.pow_le_pow_left h 5
  have h1 : 1 ≤ (parN ps+1)^5 := Nat.one_le_pow _ _ (by omega)
  simp only [pcCatalogNeed,polyBound]
  refine ⟨Nat.zero_le _,Nat.mul_le_mul_left _ h5,?_⟩
  have : 20 ≤ 2^20 := by norm_num
  nlinarith

set_option linter.unusedSimpArgs false in
/-- The main procedure's arguments from the layout registers. -/
theorem pcCatalogArgs_ok {lim : Limits} {σ : State} {mat m k cat S : ℕ}
    (h19 : σ.loc 19 = mat) (h13 : σ.loc 13 = m) (h14 : σ.loc 14 = ((m+k : ℕ) : ℤ))
    (h15 : σ.loc 15 = k) (h18 : σ.loc 18 = ((m+k).choose m : ℕ)) (h20 : σ.loc 20 = cat)
    (h21 : σ.loc 21 = S) (hRoom : S+pcScanLen m k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 18 ≤ lim.word) :
    pcCatalogArgExprs.map (·.val σ) = pcCatalogMainArgs mat m k cat S ∧
      ∀ e ∈ pcCatalogArgExprs, e.Safe lim σ ∧ oracleNativeRegisterExpr e = true := by
  set n := m+k with hn
  set cap := n.choose m with hcap
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have e2 : selectorGoodCandidateScratch n = n*n+4*n := rfl
  have hR : ((S+pcScanLen m k : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.cast_le (α := ℤ) |>.mpr hRoom
    omega
  rw [e3] at hR
  push_cast at hR
  have hnn : (0 : ℤ) ≤ (n : ℤ)*n := by positivity
  refine ⟨?_,?_⟩
  · simp only [pcCatalogArgExprs,pcCatalogMainArgs,List.map_cons,List.map_nil,Expr.val,Op.eval,
      h19,h13,h14,h15,h18,h20,h21]
    clear_value n cap
    subst hn hcap
    push_cast
    simp only [List.cons.injEq,and_true,true_and]
    simp only [selectorGoodCandidateScratch]
    push_cast
    ring
  · intro e he
    simp only [pcCatalogArgExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,Bool.and_true,
        and_true,true_and,h19,h13,h14,h15,h18,h20,h21,abs_le] <;>
      push_cast at * <;> omega

/-! ## The phase -/

/-- The phase's time constant. -/
abbrev pcCatalogC : ℕ := 2^49

set_option maxHeartbeats 4000000 in
theorem pcCatalog_spec (base : ℕ) (P : Program) (hInst : Installed P base (pcCatalogLib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (_hptr : freeBase x hp fr ≤ ptr)
    (hNeed : (pcCatalogNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hPre : PCLocatorsReady x hp ptr mem live) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime pcCatalogC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        PCCatalogReady x hp ptr out.mem live' ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < pcCatBase x hp ptr)) → out.mem z = mem z := by
  -- code
  obtain ⟨hI1,hIStrip⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hIScan⟩ := frontierP_installed_append hI1
  obtain ⟨hI3,hIMain⟩ := frontierP_installed_append hI2
  obtain ⟨hI4,hILay⟩ := frontierP_installed_append hI3
  have hBody : P[base+0]? = some (pcCatalogPhaseBody base) := by simpa using hI4 0 (by simp)
  have hLay : Installed P (base+1) pcLayoutLib := by simpa using hILay
  have hM (i : ℕ) (hi : i < 4) := hIMain i (by simpa using hi)
  have hMainCode : P[base+6]? = some (pcCatalogMainBody (base+7) (base+8) (base+9) (base+10)
      (base+36)) := by simpa [pcLayoutLib] using hM 0 (by omega)
  have hFill : P[base+7]? = some fillBody := by simpa [pcLayoutLib] using hM 1 (by omega)
  have hPowCode : P[base+8]? = some walshFrequencyPowersBody := by
    simpa [pcLayoutLib] using hM 2 (by omega)
  have hCtxCode : P[base+9]? = some pcCtxBody := by simpa [pcLayoutLib] using hM 3 (by omega)
  have L : SelectorGoodCatalogScanLinks P (base+10) :=
    pcScanLib_links (by simpa [pcLayoutLib,Nat.add_assoc] using hIScan)
  have hStripCode : P[base+36]? = some pcStripBody := by
    simpa [pcLayoutLib,pcScanLib,Nat.add_assoc] using hIStrip 0 (by simp)
  refine ⟨_,hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨_,hW11',_,h4M',h2W',_,h13',_⟩ := pcLayout_size x hp hn hs hIn.guard.2
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  have hW11 : M+K ≤ 11*M := hW11'
  have h4M : 4^M ≤ 2*x.n := h4M'
  have h2W : 2^(M+K) ≤ (2*x.n)^4 := h2W'
  have h13 : (2^M)^13 ≤ 65536*x.n^2 := h13'
  have hWdef : pcW x hp = M+K := rfl
  have hCapdef : pcCap x hp = (M+K).choose M := rfl
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells : ptr+2^20*(x.n+1)^5 ≤ lim.space := by
    have := hNeed.cells
    simpa [pcCatalogNeed,hpn] using this
  have hDepthN : d+20 ≤ lim.depth := by simpa [pcCatalogNeed] using hNeed.depth
  have hSpace := hIn.space
  have hL1 : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_le_self 2 x.n
    omega
  have hCellsLe := pcCatalogCells_le (M := M) (k := K) hL1 hW11 h4M h2W
  have hTabEq : pcTabBase x hp ptr =
      ptr+(18*(Nat.log 2 x.n+1)+(M+K)*(M+K)+1+(M+K).choose M) := by
    simp only [pcTabBase,pcCatBase,pcMatBase,pcRoom,hWdef,hCapdef]; ring
  have hScrEq : pcScrBase x hp ptr = pcTabBase x hp ptr+2^M*(M+K).choose M := rfl
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    rw [hScrEq,hTabEq]
    omega
  have hScanRoom : pcTabBase x hp ptr+pcScanLen M K ≤ lim.space := by
    have e3 : pcScanLen M K = (M+K)+18+M+(M+K).choose M+1+((M+K)*(M+K)+4*(M+K)) := rfl
    rw [e3,hTabEq]
    omega
  have hWordBig : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hTwo : (2 : ℤ) ≤ 2*x.n := by have : (1 : ℤ) ≤ x.n := by exact_mod_cast hn
                                    omega
  have hPowW : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((2^(M+K) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^4 := by exact_mod_cast h2W
    have h2 : (2*x.n : ℤ)^4 ≤ (2*x.n : ℤ)^132 := pow_le_pow_right₀ (by omega) (by norm_num)
    omega
  have hSmall : (18 : ℤ) ≤ lim.word := by
    have h1 : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) hTwo 132
    have h2 : (18 : ℤ) ≤ 2^132 := by norm_num
    omega
  -- the prelude
  obtain ⟨loc',t1,live1,ht1,hT1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hLay hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13r,h14r,h15r,_,_,h18r,h19r,h20r,h21r,_⟩ := hRegs
  -- the main call
  set mat := pcMatBase x ptr
  set cat := pcCatBase x hp ptr
  set S := pcTabBase x hp ptr
  have hMatCat : mat+(M+K)*(M+K) ≤ cat := le_rfl
  have hCatS : cat+1+(M+K).choose M ≤ S := le_rfl
  obtain ⟨hv,hArgs⟩ := pcCatalogArgs_ok (σ := ⟨loc',mem⟩) (mat := mat) (m := M) (k := K)
    (cat := cat) (S := S) h19r h13r h14r h15r h18r h20r h21r hScanRoom hSpace hSmall
  have hA : ∀ i q, mem (mat+i.val*(M+K)+q.val) = (((pcΓ x hp).1 i q).val : ℤ) := hPre.1
  have hB : ∀ i q, mem (mat+M*(M+K)+i.val*(M+K)+q.val) = (((pcΓ x hp).2 i q).val : ℤ) := hPre.2.1
  have hMeets := pcCatalogMain_meets (d := d+1) (μ := mem) (pcΓ x hp) hMainCode hFill hPowCode
    hCtxCode L hStripCode (by omega) hSpace (by omega) hPowW hMatCat hCatS hScanRoom hA hB
  obtain ⟨body',hb',σ',c,hExec,hc,hCount,hVals,hKeep⟩ := hMeets
  rw [hMainCode,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨final,hTm,hSpan⟩ := pcCatalogMain_initialized (d := d+1) (pcΓ x hp) hFill hPowCode
    hCtxCode L hStripCode (by omega) hSpace (by omega) hPowW hMatCat hCatS hScanRoom hA hB
    (pcDenseSpan_mono hPre.2.2 hT1.keeps) hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 0) (r := live1) (args := pcCatalogArgExprs)
    (fun e he => (hArgs e he).1) (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _)
    hMainCode (by omega) (by rw [hv]; exact hTm)
  have hCost : (pcCatalogArgExprs.map Expr.cost).sum = 59 := rfl
  rw [hCost] at hCall
  refine ⟨_,_,final,?_,.seq hT1 hCall,?_,?_⟩
  · -- clock
    have hMain := pcCatalogPhaseMainTime_le hW11 h13
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [cheapTime,hpn] at ht1 ⊢
    exact pcClockClose (e := 0) (N := x.n^2) ht1 (by simpa using hc.trans hMain) hX (by norm_num [pcLayoutC])
  · -- the catalog
    have hLen : (selectorGoodCatalogPrefix (selectorGoodLocatorTag (pcΓ x hp))
        ((M+K).choose M)).length = pcB x hp := selectorGoodLocatorCatalog_card _
    refine ⟨?_,?_,?_⟩
    · change σ'.mem cat = _
      rw [hCount,hLen]
    · exact pcCatalogReady_of (pcΓ x hp) (mem := σ'.mem) (cat := cat) hVals
    · change oracleLightDenseSpan final cat (1+pcB x hp : ℕ)
      rw [← hLen]
      exact hSpan
  · -- frame
    intro z hz
    change σ'.mem z = mem z
    apply hKeep
    simp only [cat,pcCatBase,pcMatBase,pcRoom] at hz ⊢
    omega

/-- (P-cover-2) The good-catalog phase. -/
def pcCatalogPhase : CatalogPhase where
  lib := pcCatalogLib
  entry := 0
  C := pcCatalogC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn hptr hNeed hPre =>
    pcCatalog_spec base P hInst lim d x hp hn source mem live fr ptr hIn hptr hNeed hPre

theorem frontierPC_catalog_done : stub_pi% @APSPResearch.Frontier.frontierPC_catalog.stmt :=
  ⟨pcCatalogPhase⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (library and callee facts)

Library at `b`: `[good, pow2, choose, zero, catMain, fill, powers, ctx, scan (26), strip]`. The
callees `pow2`, `choose` and the zero loop are given as `IMeets` facts.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- The argument expressions of the catalog main, from the registers `0..15` of `good`. -/
def h2q3k1lgArgs : List Expr :=
  [v 2, v 0, v 4, v 1, v 8, v 3, v 9, v 10, v 11, v 12, v 13, v 14, v 15]

/-- Registers `0 M, 1 k, 2 lc, 3 scr, 4 W, 5 tab, 6 2^W, 7 zero, 8 cap, 9 S, 10 ctx, 11 sites,
12 dst, 13 cursor, 14 fr, 15 len, 16 ret, 17 count, 18 j, 19 mask`. -/
def h2q3k1lgPre (b : ℕ) : List Sm :=
  [.set 4 (v 0 +' v 1), .set 5 (v 2 +' (v 4 *' v 4)), .call (b+1) [v 4] 6,
   .call (b+3) [v 5, v 6] 7, .call (b+2) [v 4, v 0] 8, .set 9 ((v 3 +' k 1) +' v 8),
   .set 10 (v 9 +' v 4), .set 11 (v 10 +' k 18), .set 12 (v 11 +' v 0), .set 13 (v 12 +' v 8),
   .set 14 (v 13 +' k 1),
   .set 15 ((((((v 4 +' k 18) +' v 0) +' v 8) +' k 1) +' ((v 4 *' v 4) +' (k 4 *' v 4))))]

def h2q3k1lgPre2 : List Sm := [.ld 17 (v 3)]

def h2q3k1lgLoop : List Sm := [.ld 19 ((v 3 +' k 1) +' v 18), .st (v 5 +' v 19) (k 1)]

def h2q3k1lgBody (b : ℕ) : Stmt :=
  smStmt (h2q3k1lgPre b) ;; (.call (b+4) h2q3k1lgArgs 16 ;;
    (smStmt h2q3k1lgPre2 ;; (Stmt.for 18 (v 17) (smStmt h2q3k1lgLoop) ;; smStmt [])))

def h2q3k1lgLib (b : ℕ) : Program :=
  [h2q3k1lgBody b, pcPow2Body, pcChooseBody, h2q3m3Zero,
    pcCatalogMainBody (b+5) (b+6) (b+7) (b+8) (b+34), fillBody, walshFrequencyPowersBody,
    pcCtxBody] ++ pcScanLib (b+8) ++ [pcStripBody]

theorem h2q3k1lgLib_length (b : ℕ) : (h2q3k1lgLib b).length = 35 := by
  simp [h2q3k1lgLib, pcScanLib]

/-- The oracles of the register calls. -/
def h2q3k1lgE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then 2^(vals.getD 0 0) else if p = b+2 then
    (vals.getD 0 0).choose (vals.getD 1 0) else vals.getD 0 0
  Mf p vals μ := if p = b+3 then m3zeroMem μ (vals.getD 0 0) (vals.getD 1 0) else μ
  Rf p vals r := if p = b+3 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r
  Tc p vals := if p = b+1 then 12*vals.getD 0 0+20 else if p = b+2 then
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60 else 13*vals.getD 1 0+6

section Callees

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1lg_pow2 {p : ℕ} (hp : P[p]? = some pcPow2Body) (e B : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hBe : 2^e ≤ B) (hB2 : 2 ≤ B) :
    IMeets lim P p d [(e : ℤ)] μ r (12*e+20)
      (fun ret μ' r' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(e : ℤ)] μ (12*e+20) (fun ret out => ret = ((2^e : ℕ) : ℤ) ∧ out = μ) :=
    Meets.of_body hp (pcPow2_ends hB hBe hB2)
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p body hp; simp at hp) (by decide) r
  exact ⟨r', h, h.keeps⟩

theorem h2q3k1lg_choose {p : ℕ} (hp : P[p]? = some pcChooseBody) (T M B : ℕ) (hMT : M ≤ T)
    (μ : ℕ → ℤ) (r : Set ℤ) (hB : (B : ℤ) ≤ lim.word) (hTB : 2^T*(T+2)+T+2 ≤ B) :
    IMeets lim P p d [(T : ℤ), (M : ℤ)] μ r (M*(20*2^T+80)+60)
      (fun ret μ' r' => ret = ((T.choose M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(T : ℤ), (M : ℤ)] μ (M*(20*2^T+80)+60)
      (fun ret out => ret = ((T.choose M : ℕ) : ℤ) ∧ out = μ) :=
    Meets.of_body hp (pcChoose_ends hMT hB hTB)
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p body hp; simp at hp) (by decide) r
  exact ⟨r', h, h.keeps⟩

end Callees

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the catalog call and the masks)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1lg_mask_eq {M k : ℕ} (Q : WalshBandBlock M k) :
    selectorPhysicalGoodMask Q = h2q3k1aMask Q.1 := by
  change (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val = _
  rw [oracleLightWalshWordIndex_eq_sum]
  unfold h2q3k1aMask
  simp [Finset.sum_ite_mem]

theorem h2q3k1lg_cat_eq (M k : ℕ) :
    selectorPhysicalGoodCatalog M k = selectorGoodLocatorFamily
      (deterministicBinaryLocatorMatrices M k Finset.univ) := rfl

/-- The catalog main returns `0`. -/
theorem h2q3k1lg_ret0 {lim : Limits} {P : Program} {d t pFill pPow pCtx pScan pStrip : ℕ}
    {σ out : State}
    (h : Exec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip) σ out t) :
    out.loc 0 = 0 := by
  unfold pcCatalogMainBody at h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | set hs
  simp [Expr.val]

/-- The result of the catalog main. -/
def h2q3k1lgCatR {m k : ℕ} (Mx : BinaryLocatorMatrixPair m k) (cat : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop :=
  fun ret μ' r' => ret = 0 ∧
    let tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)
    μ' cat = (tags.length : ℤ) ∧ (∀ i (hi : i < tags.length), μ' (cat+1+i) = tags[i]-1) ∧
    (∀ z < cat, μ' z = μ z) ∧ oracleLightDenseSpan r' cat (1+tags.length : ℕ) ∧ r ⊆ r'

set_option maxHeartbeats 4000000 in
theorem h2q3k1lg_cat {lim : Limits} {P : Program}
    {e pCat pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (Mx : BinaryLocatorMatrixPair m k)
    (hEntry : P[pCat]? = some (pcCatalogMainBody pFill pPow pCtx pScan pStrip))
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : e+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ))
    (hMatLive : oracleLightDenseSpan r mat ((m+k)*(m+k) : ℕ)) :
    IMeets lim P pCat e ((pcCatalogMainArgs mat m k cat S)) μ r (pcCatalogMainTime m k)
      (h2q3k1lgCatR Mx cat μ r) := by
  have hM := pcCatalogMain_meets (d := e) (μ := μ) Mx hEntry hFill hPowCode hCtxCode L hStripCode
    hDepth hSpace hSmall hWord hMatCat hCatS hRoom hA hB
  obtain ⟨body, hb, σ', c, hExec, hc, hCount, hVals, hKeep⟩ := hM
  rw [hEntry, Option.some.injEq] at hb
  subst hb
  obtain ⟨final, hTm, hSpan⟩ := pcCatalogMain_initialized (d := e) (ready := r) Mx hFill hPowCode
    hCtxCode L hStripCode hDepth hSpace hSmall hWord hMatCat hCatS hRoom hA hB hMatLive hExec
  exact ⟨_, hEntry, σ', c, final, hTm, hc, h2q3k1lg_ret0 hExec, hCount, hVals, hKeep, hSpan,
    hTm.keeps⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the math (popcount, the sorted list as a filter)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The popcount. -/
def h2q3k1abPc (m : ℕ) : ℕ := m.bitIndices.length

theorem h2q3k1abPc_zero : h2q3k1abPc 0 = 0 := by simp [h2q3k1abPc]

theorem h2q3k1abPc_step (m : ℕ) (hm : 1 ≤ m) :
    h2q3k1abPc m = h2q3k1abPc (m - 2^(Nat.log 2 m)) + 1 := by
  set a := Nat.log 2 m with ha
  have h1 : 2^a ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m < 2^(a+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  set r := m - 2^a with hr
  have hrlt : r < 2^a := by rw [hr]; rw [pow_succ] at h2; omega
  have hmr : m = r + 2^a := by omega
  have hmem : ∀ i ∈ r.bitIndices, i < a := by
    intro i hi
    have := Nat.two_pow_le_of_mem_bitIndices hi
    by_contra hc
    have : 2^a ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs : (r.bitIndices ++ [a]).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(List.sortedLT_iff_pairwise.mp (Nat.bitIndices_sorted)), by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; exact hmem x hx
  have hsum : ((r.bitIndices ++ [a]).map (fun i => 2^i)).sum = m := by
    rw [List.map_append, List.sum_append]; simp [Nat.sum_map_two_pow_bitIndices]; omega
  have := Nat.bitIndices_sum_map_two_pow hs
  rw [hsum] at this
  unfold h2q3k1abPc; rw [this]; simp

theorem h2q3k1abPc_mask {n : ℕ} (Q : Finset (Fin n)) : h2q3k1abPc (h2q3k1aMask Q) = Q.card := by
  have hs : ((Q.map Fin.valEmbedding).sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort _
  have hsum : (((Q.map Fin.valEmbedding).sort (· ≤ ·)).map (fun i => 2^i)).sum = h2q3k1aMask Q := by
    rw [((Finset.sort_perm_toList (Q.map Fin.valEmbedding) (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList]
    simp [h2q3k1aMask]
  have := Nat.bitIndices_sum_map_two_pow hs
  rw [hsum] at this
  unfold h2q3k1abPc; rw [this]; simp

theorem h2q3k1ab_mask_wwi {n : ℕ} (Q : Finset (Fin n)) :
    (walshWordIndex n (fun i => decide (i ∈ Q))).val = h2q3k1aMask Q := by
  rw [oracleLightWalshWordIndex_eq_sum]
  unfold h2q3k1aMask
  simp [Finset.sum_ite_mem]

theorem h2q3k1ab_mask_lt {n : ℕ} (Q : Finset (Fin n)) : h2q3k1aMask Q < 2^n := by
  rw [← h2q3k1ab_mask_wwi]; exact (walshWordIndex n _).isLt

theorem h2q3k1ab_exists_mask {n m : ℕ} (h : m < 2^n) : ∃ Q : Finset (Fin n), h2q3k1aMask Q = m := by
  obtain ⟨b, hb⟩ := (walshWordIndex n).surjective ⟨m, h⟩
  refine ⟨Finset.univ.filter (fun i => b i = true), ?_⟩
  rw [← h2q3k1ab_mask_wwi]
  have : (fun i => decide (i ∈ Finset.univ.filter (fun i => b i = true))) = b := by
    funext i; simp
  rw [this, hb]

/-- The good predicate: a mask of popcount `M` with table entry `1`. -/
def h2q3k1abGd (M : ℕ) (mem : ℕ → ℤ) (g m : ℕ) : Prop := h2q3k1abPc m = M ∧ mem (g+m) = 1

open Classical in
def h2q3k1abSg (M : ℕ) (mem : ℕ → ℤ) (g N : ℕ) : List ℕ :=
  (List.range N).filter (fun m => decide (h2q3k1abGd M mem g m))

theorem h2q3k1ab_sorted_eq {M k g : ℕ} {mem : ℕ → ℤ}
    (H : ∀ Q : WalshBandBlock M k, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    h2q3k1a2Sorted M k = h2q3k1abSg M mem g (2^(M+k)) := by
  classical
  unfold h2q3k1a2Sorted h2q3k1abSg
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ ?_
  · exact (Finset.sortedLT_sort _).pairwise
  · exact (List.pairwise_lt_range).filter _ |>.imp id
  · intro a
    simp only [Finset.mem_sort, Finset.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [h2q3k1lg_mask_eq]
      refine ⟨h2q3k1ab_mask_lt _, ?_, ?_⟩
      · rw [h2q3k1abPc_mask, Q.2]
      · rw [H Q, if_pos hQ]
    · rintro ⟨hlt, hpc, hm⟩
      obtain ⟨Q, hQ⟩ := h2q3k1ab_exists_mask hlt
      have hc : Q.card = M := by rw [← h2q3k1abPc_mask, hQ, hpc]
      refine ⟨⟨Q, hc⟩, ?_, by rw [h2q3k1lg_mask_eq]; exact hQ⟩
      have := H ⟨Q, hc⟩
      simp only [hQ, hm] at this
      by_contra hn
      rw [if_neg hn] at this
      exact absurd this (by norm_num)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the popcount table procedure `pcbuild`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_logstep (j : ℕ) :
    (if j+1 = 2*2^(Nat.log 2 j) then 2*2^(Nat.log 2 j) else 2^(Nat.log 2 j)) = 2^(Nat.log 2 (j+1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  set a := Nat.log 2 j with ha
  have h1 : 2^a ≤ j := Nat.pow_log_le_self 2 (by omega)
  have h2 : j < 2^(a+1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have e : 2*2^a = 2^(a+1) := by ring
  split_ifs with h
  · have h3 : j+1 = 2^(a+1) := by omega
    rw [e, h3, Nat.log_pow (by norm_num)]
  · have : Nat.log 2 (j+1) = a := by
      rw [Nat.log_eq_iff (by omega)]
      exact ⟨by omega, by omega⟩
    rw [this]

theorem h2q3k1abPc_le : ∀ m : ℕ, h2q3k1abPc m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h2q3k1abPc_zero]
    · rw [h2q3k1abPc_step m hm]
      have h1 : 0 < 2^(Nat.log 2 m) := by positivity
      have h2 : 2^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      have := ih (m - 2^(Nat.log 2 m)) (by omega)
      omega

/-- Frame `[rb, N, j, m, t, tmp, addr]`. -/
def h2q3k1abPcBody : List Sm :=
  [.set 3 (v 2 +' k 1), .cset (.eq (v 3) (v 4 *' k 2)) 4 (v 4 *' k 2),
   .set 6 ((v 0 +' v 3) -' v 4), .ld 5 (v 6), .set 5 (v 5 +' k 1), .st (v 0 +' v 3) (v 5)]

def h2q3k1abPcProc : Stmt :=
  smStmt [.set 4 (k 1)] ;; (Stmt.for 2 (v 1 -' k 1) (smStmt h2q3k1abPcBody) ;; smStmt [])

/-- The memory after `j` rounds. -/
def h2q3k1abPcMem (μ : ℕ → ℤ) (rb j : ℕ) : ℕ → ℤ :=
  fun z => if rb ≤ z ∧ z < rb+j then ((h2q3k1abPc (z-rb) : ℕ) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1ab_pc_st1 (s : SlSt) (j : ℕ) (a2 : s.ρ 2 = j) :
    Sm.step E (.set 3 (v 2 +' k 1)) s = ⟨Function.update s.ρ 3 (j+1), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, a2]

theorem h2q3k1ab_pc_st2 (s : SlSt) (j : ℕ) (a4 : s.ρ 4 = 2^(Nat.log 2 j)) :
    Sm.step E (.cset (.eq (v 3) (v 4 *' k 2)) 4 (v 4 *' k 2)) ⟨Function.update s.ρ 3 (j+1), s.μ, s.r⟩ =
      ⟨Function.update (Function.update s.ρ 3 (j+1)) 4 (2^(Nat.log 2 (j+1))), s.μ, s.r⟩ := by
  have hl := h2q3k1ab_logstep j
  rw [← hl]
  by_cases hc : j+1 = 2*2^(Nat.log 2 j)
  · simp [Sm.step, Cn.b, slEv, hc, a4, mul_comm]
  · simp [Sm.step, Cn.b, slEv, hc, a4, mul_comm]

theorem h2q3k1ab_pc_st3 (s : SlSt) (j rb : ℕ) (a0 : s.ρ 0 = rb) (t' : ℕ) :
    Sm.step E (.set 6 ((v 0 +' v 3) -' v 4))
      ⟨Function.update (Function.update s.ρ 3 (j+1)) 4 t', s.μ, s.r⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6 (rb+(j+1)-t'), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, a0, Function.update_apply]

theorem h2q3k1ab_pc_st4 (s : SlSt) (j rb : ℕ) (t' : ℕ) :
    Sm.step E (.ld 5 (v 6))
      ⟨Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6 (rb+(j+1)-t'), s.μ, s.r⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6
        (rb+(j+1)-t')) 5 (s.μ (rb+(j+1)-t')).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv, Function.update_apply]

theorem h2q3k1ab_pc_body (s : SlSt) (j rb N : ℕ) (a0 : s.ρ 0 = rb)
    (a2 : s.ρ 2 = j) (a4 : s.ρ 4 = 2^(Nat.log 2 j)) :
    ∃ ρ', smRun E h2q3k1abPcBody s = ⟨ρ', Function.update s.μ (rb+(j+1))
      (((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1 : ℕ) : ℤ), insert ((rb+(j+1) : ℕ) : ℤ) s.r⟩ ∧
      ρ' 0 = rb ∧ ρ' 2 = j ∧ ρ' 4 = 2^(Nat.log 2 (j+1)) ∧ (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → ρ' x = s.ρ x) := by
  refine ⟨Function.update (Function.update (Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4
    (2^(Nat.log 2 (j+1)))) 6 (rb+(j+1)-2^(Nat.log 2 (j+1)))) 5 ((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1)) 5
    ((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [smRun, h2q3k1abPcBody, h2q3k1ab_pc_st1 E s j a2, h2q3k1ab_pc_st2 E s j a4,
      h2q3k1ab_pc_st3 E s j rb a0, h2q3k1ab_pc_st4 E s j rb]
    simp [Sm.step, slEv, a0, Function.update_apply]
  · simp [Function.update_apply, a0]
  · simp [Function.update_apply, a2]
  · simp [Function.update_apply]
  · intro x h3 h4 h5 h6; simp [Function.update_apply, h3, h4, h5, h6]

theorem h2q3k1ab_pc_iter (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (h0 : μ rb = 0) (hN : 1 ≤ N)
    (hr : (rb : ℤ) ∈ r0) :
    ∀ j ≤ N-1, (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 0 = rb ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 1 = N ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 4 = 2^(Nat.log 2 j) ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).μ =
        h2q3k1abPcMem μ rb (j+1) ∧
      r0 ⊆ (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).r ∧
      m3cells rb (j+1) ⊆ (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init, Sm.step, slEv]
    refine ⟨by simp, by simp, by simp, by simp [Function.update_apply], ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp only [h2q3k1abPcMem]
      by_cases hz : z = rb
      · subst hz; simp [h0, h2q3k1abPc_zero]
      · rw [if_neg (by omega)]
    · intro z hz
      simp only [m3cells, Set.mem_setOf_eq] at hz
      have : z = rb := by omega
      subst this; exact hr
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at *
    obtain ⟨ρ', hrun, b0, b2, b4, bo⟩ := h2q3k1ab_pc_body E s j rb N a0 a2 a4
    rw [hrun]
    have hpos : 0 < 2^(Nat.log 2 (j+1)) := by positivity
    have hle : 2^(Nat.log 2 (j+1)) ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
    refine ⟨by simpa [b0] using b0, by simpa using (bo 1 (by omega) (by omega) (by omega) (by omega)).trans a1,
      by simp, by simpa [Function.update_apply] using b4, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · funext z
      show Function.update s.μ (rb+(j+1)) _ z = _
      have hrd : s.μ (rb+(j+1)-2^(Nat.log 2 (j+1))) = ((h2q3k1abPc (j+1-2^(Nat.log 2 (j+1))) : ℕ) : ℤ) := by
        rw [hm]; unfold h2q3k1abPcMem
        rw [if_pos ⟨by omega, by omega⟩]
        have e : rb+(j+1)-2^(Nat.log 2 (j+1))-rb = j+1-2^(Nat.log 2 (j+1)) := by omega
        rw [e]
      rw [hrd, Int.toNat_natCast]
      by_cases hz : z = rb+(j+1)
      · subst hz
        simp only [Function.update_self, h2q3k1abPcMem]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
          h2q3k1abPc_step (j+1) (by omega)]
      · rw [Function.update_of_ne hz, hm]; unfold h2q3k1abPcMem
        by_cases h3 : rb ≤ z ∧ z < rb+(j+1+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · exact Set.mem_insert_of_mem _ (hr1 hz)
    · simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((rb+(j+1) : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3k1ab_pc_ok {B : ℕ} (s : SlSt) (j rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hj : j+1 ≤ N-1) (hB2 : 2*N ≤ B)
    (hsp : rb+N ≤ lim.space) (hsB : lim.space ≤ B)
    (a0 : s.ρ 0 = rb) (a2 : s.ρ 2 = j) (a4 : s.ρ 4 = 2^(Nat.log 2 j))
    (hm : s.μ = h2q3k1abPcMem μ rb (j+1)) (hc : m3cells rb (j+1) ⊆ s.r) :
    smOk E lim P d B h2q3k1abPcBody s := by
  have hpos : 0 < 2^(Nat.log 2 (j+1)) := by positivity
  have hle : 2^(Nat.log 2 (j+1)) ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
  have hpos0 : 0 < 2^(Nat.log 2 j) := by positivity
  have hle0 : 2^(Nat.log 2 j) ≤ j+1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  have hrd : s.μ (rb+(j+1)-2^(Nat.log 2 (j+1))) = ((h2q3k1abPc (j+1-2^(Nat.log 2 (j+1))) : ℕ) : ℤ) := by
    rw [hm]; unfold h2q3k1abPcMem
    rw [if_pos ⟨by omega, by omega⟩]
    have e : rb+(j+1)-2^(Nat.log 2 (j+1))-rb = j+1-2^(Nat.log 2 (j+1)) := by omega
    rw [e]
  have hpl := h2q3k1abPc_le (j+1-2^(Nat.log 2 (j+1)))
  simp only [smOk, h2q3k1abPcBody, h2q3k1ab_pc_st1 E s j a2, h2q3k1ab_pc_st2 E s j a4,
    h2q3k1ab_pc_st3 E s j rb a0, h2q3k1ab_pc_st4 E s j rb]
  simp only [Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a2, a4]
  simp
  simp only [hrd, Int.toNat_natCast, Nat.cast_nonneg, and_true]
  have hmem : ((rb+(j+1)-2^(Nat.log 2 (j+1)) : ℕ) : ℤ) ∈ s.r := hc (by
    simp only [m3cells, Set.mem_ofPred_eq]; omega)
  refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, hmem⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem h2q3k1ab_pc_cost (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [.set 4 (k 1)] h2q3k1abPcBody [] 2 (v 1 -' k 1) (N-1) (m3init [rb, N] μ r0) ≤ 50*N+20 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1abPcBody, Finset.sum_const, m3init, slEv]
  omega

theorem h2q3k1ab_pc_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1abPcProc)
    (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hN : 1 ≤ N) (h0 : μ rb = 0) (hr : (rb : ℤ) ∈ r0)
    (hsp : rb+N ≤ lim.space) (hsB : lim.space ≤ B) (hB2 : 2*N ≤ B) (hn : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(rb : ℤ),(N : ℤ)] μ r0 (50*N+20)
      fun ret μ' r' => ret = (rb : ℤ) ∧ μ' = h2q3k1abPcMem μ rb N ∧ r0 ⊆ r' ∧ m3cells rb N ⊆ r' := by
  have hit := h2q3k1ab_pc_iter E rb N μ r0 h0 hN hr
  have hnn : (((N-1 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hn; exact_mod_cast Nat.sub_le _ _
  refine (m3proc3_imeets (d := d) E hB [.set 4 (k 1)] [] h2q3k1abPcBody 2 (v 1 -' k 1) (N-1) [rb, N] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hnn).mono (h2q3k1ab_pc_cost E rb N μ r0) ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · simp [h2q3k1abPcBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := hit j hj
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at a0 a1 a2 a4 hm hr1 hc ⊢
    simp only [slRok, slEv, a1]
    exact ⟨⟨trivial, by omega, by omega, by omega⟩, trivial⟩
  · intro j hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := hit j hj.le
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at a0 a1 a2 a4 hm hr1 hc ⊢
    exact h2q3k1ab_pc_ok E s j rb N μ r0 hj hB2 hsp hsB a0 a2 a4 hm hc
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, -, -, -, hm, hr1, hc⟩ := hit (N-1) le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 hm hr1 hc a0
    have e : N-1+1 = N := by omega
    rw [e] at hm hc
    exact ⟨by rw [h1, a0], by rw [h2, hm], hr1.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan procedure `scan`: code and one round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[M, g, sb, rb, N, j, cnt, ·, pcv, x, y, a, ·, e]`: round `j` of the scan. -/
def h2q3k1abScBody : List Sm :=
  [.st (v 2 +' v 6) (k 0), .ld 8 (v 3 +' v 6), .set 9 (v 2 +' v 6),
   .cset (.eq (v 8) (v 0)) 9 (v 1 +' v 6), .ld 10 (v 9), .set 11 (v 3 +' v 6),
   .cset (.eq (v 10) (k 1)) 11 (v 2 +' v 7), .st (v 11) (v 6), .set 13 (k 0),
   .cset (.eq (v 10) (k 1)) 13 (v 7 +' k 1), .stm1 (v 3 +' v 6) (v 13),
   .cset (.eq (v 10) (k 1)) 7 (v 7 +' k 1)]

def h2q3k1abScProc : Stmt :=
  smStmt [] ;; (Stmt.for 6 (v 4) (smStmt h2q3k1abScBody) ;; smStmt [.st (v 2 -' k 1) (v 7)])

/-- The table value of a mask for the scan: the `y` of round `m`. -/
def h2q3k1abY (M : ℕ) (μ : ℕ → ℤ) (g m : ℕ) : ℕ :=
  if h2q3k1abPc m = M then (μ (g+m)).toNat else 0

/-- The memory after the writes of rounds `m < j`, from the initial memory `μ`. -/
def h2q3k1abScMem (M : ℕ) (μ : ℕ → ℤ) (g sb rb j : ℕ) : ℕ → ℤ := fun z =>
  if sb ≤ z ∧ z < sb+j then (((h2q3k1abSg M μ g j)[z-sb]?).getD 0 : ℕ)
  else if rb ≤ z ∧ z < rb+j then
    (if h2q3k1abY M μ g (z-rb) = 1 then (((h2q3k1abSg M μ g (z-rb)).length : ℕ) : ℤ) else -1)
  else μ z

section

variable (E : SmEnv)

theorem h2q3k1ab_sc_body (s : SlSt) (M g sb rb m cnt : ℕ) (a0 : s.ρ 0 = M) (a1 : s.ρ 1 = g)
    (a2 : s.ρ 2 = sb) (a3 : s.ρ 3 = rb) (a6 : s.ρ 6 = m) (a7 : s.ρ 7 = cnt)
    (hpc : s.μ (rb+m) = ((h2q3k1abPc m : ℕ) : ℤ)) (hgs : g ≠ sb) (hrs : rb ≠ sb) :
    (smRun E h2q3k1abScBody s).ρ 0 = M ∧ (smRun E h2q3k1abScBody s).ρ 1 = g ∧
    (smRun E h2q3k1abScBody s).ρ 2 = sb ∧ (smRun E h2q3k1abScBody s).ρ 3 = rb ∧
    (smRun E h2q3k1abScBody s).ρ 4 = s.ρ 4 ∧ (smRun E h2q3k1abScBody s).ρ 6 = m ∧
    (smRun E h2q3k1abScBody s).ρ 7 = (if h2q3k1abY M s.μ g m = 1 then cnt+1 else cnt) ∧
    (smRun E h2q3k1abScBody s).μ =
      (if h2q3k1abY M s.μ g m = 1 then
        Function.update (Function.update (Function.update s.μ (sb+m) 0) (sb+cnt) (m : ℤ)) (rb+m) (cnt : ℤ)
       else Function.update (Function.update s.μ (sb+m) 0) (rb+m) (-1)) ∧
    (smRun E h2q3k1abScBody s).r =
      (if h2q3k1abY M s.μ g m = 1 then insert ((rb+m : ℕ) : ℤ) (insert ((sb+cnt : ℕ) : ℤ) (insert ((sb+m : ℕ) : ℤ) s.r))
       else insert ((rb+m : ℕ) : ℤ) (insert ((rb+m : ℕ) : ℤ) (insert ((sb+m : ℕ) : ℤ) s.r))) := by
  unfold h2q3k1abY
  by_cases hp : h2q3k1abPc m = M
  · by_cases hy : (s.μ (g+m)).toNat = 1
    · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hy, hpc, hgs, hrs]
    · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hy, hpc, hgs, hrs]
  · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hpc, hgs, hrs]

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan memory after one more round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_Y_iff (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) :
    h2q3k1abY M μ g j = 1 ↔ h2q3k1abGd M μ g j := by
  unfold h2q3k1abY h2q3k1abGd
  by_cases hp : h2q3k1abPc j = M
  · simp only [hp, if_true, true_and]; omega
  · simp [hp]

theorem h2q3k1ab_sg_succ (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) :
    h2q3k1abSg M μ g (j+1) = h2q3k1abSg M μ g j ++
      (if h2q3k1abY M μ g j = 1 then [j] else []) := by
  classical
  unfold h2q3k1abSg
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases hy : h2q3k1abY M μ g j = 1
  · have := (h2q3k1ab_Y_iff M μ g j).mp hy
    simp [hy, this]
  · have : ¬ h2q3k1abGd M μ g j := fun h => hy ((h2q3k1ab_Y_iff M μ g j).mpr h)
    simp [hy, this]

theorem h2q3k1ab_sg_len (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) : (h2q3k1abSg M μ g j).length ≤ j := by
  induction j with
  | zero => simp [h2q3k1abSg]
  | succ j ih => rw [h2q3k1ab_sg_succ]; split_ifs <;> simp <;> omega


theorem h2q3k1ab_getD_snoc (A : List ℕ) (j i : ℕ) :
    ((A ++ [j])[i]?).getD 0 = if i < A.length then (A[i]?).getD 0 else if i = A.length then j else 0 := by
  by_cases h : i < A.length
  · rw [List.getElem?_append_left h, if_pos h]
  · rw [List.getElem?_append_right (by omega), if_neg h]
    by_cases h2 : i = A.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl

theorem h2q3k1ab_sc_mem_succ (M : ℕ) (μ : ℕ → ℤ) (g sb rb N j : ℕ) (hj : j < N) (hrb : rb = sb+N) :
    (if h2q3k1abY M μ g j = 1 then
      Function.update (Function.update (Function.update (h2q3k1abScMem M μ g sb rb j) (sb+j) 0)
        (sb+(h2q3k1abSg M μ g j).length) (j : ℤ)) (rb+j) (((h2q3k1abSg M μ g j).length : ℕ) : ℤ)
     else Function.update (Function.update (h2q3k1abScMem M μ g sb rb j) (sb+j) 0) (rb+j) (-1)) =
    h2q3k1abScMem M μ g sb rb (j+1) := by
  have hl := h2q3k1ab_sg_len M μ g j
  funext z
  by_cases hy : h2q3k1abY M μ g j = 1
  · simp only [hy, if_true, Function.update_apply]
    simp only [h2q3k1abScMem, h2q3k1ab_sg_succ, hy, if_true, h2q3k1ab_getD_snoc]
    split_ifs <;> first | omega | (simp_all; try omega) | skip
  · simp only [hy, if_false, Function.update_apply]
    simp only [h2q3k1abScMem, h2q3k1ab_sg_succ, hy, if_false, List.append_nil]
    split_ifs <;> first | omega | (simp_all; try omega) | skip

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The facts the scan needs about the initial memory. -/
structure H2q3k1abScHyp (M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (g sb N : ℕ) : Prop where
  hN : 1 ≤ N
  hg : g+N+1 ≤ sb
  hpc : ∀ m < N, μ (sb+N+m) = ((h2q3k1abPc m : ℕ) : ℤ)
  hnn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m)
  hlive : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0
  hlpc : ∀ m < N, ((sb+N+m : ℕ) : ℤ) ∈ r0

theorem h2q3k1ab_scmem_g (M : ℕ) (μ : ℕ → ℤ) (g sb rb j m : ℕ) (h : g+m < sb) (hr : sb ≤ rb) :
    h2q3k1abScMem M μ g sb rb j (g+m) = μ (g+m) := by
  unfold h2q3k1abScMem
  rw [if_neg (by omega), if_neg (by omega)]

theorem h2q3k1ab_scmem_rb (M : ℕ) (μ : ℕ → ℤ) (g sb rb j : ℕ) (hr : sb+j ≤ rb) :
    h2q3k1abScMem M μ g sb rb j (rb+j) = μ (rb+j) := by
  unfold h2q3k1abScMem
  rw [if_neg (by omega), if_neg (by omega)]

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1ab_sc_iter (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : H2q3k1abScHyp M μ r0 g sb N) :
    ∀ j ≤ N, (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 0 = M ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 1 = g ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 2 = sb ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 3 = sb+N ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 4 = N ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 6 = j ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 7 =
        (h2q3k1abSg M μ g j).length ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).μ =
        h2q3k1abScMem M μ g sb (sb+N) j ∧
      r0 ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r ∧
      m3cells sb j ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r ∧
      m3cells (sb+N) j ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r := by
  obtain ⟨hN, hg, hpc, hnn, hlive, hlpc⟩ := H
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [h2q3k1abSg], ?_,
      Set.Subset.refl _, ?_, ?_⟩
    · funext z; unfold h2q3k1abScMem; rw [if_neg (by omega), if_neg (by omega)]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at *
    have hpcs : s.μ (sb+N+j) = ((h2q3k1abPc j : ℕ) : ℤ) := by
      rw [hm, h2q3k1ab_scmem_rb M μ g sb (sb+N) j (by omega)]; exact hpc j (by omega)
    have hgj : s.μ (g+j) = μ (g+j) := by
      rw [hm]; exact h2q3k1ab_scmem_g M μ g sb (sb+N) j j (by omega) (by omega)
    have hY : h2q3k1abY M s.μ g j = h2q3k1abY M μ g j := by
      unfold h2q3k1abY; rw [hgj]
    obtain ⟨b0, b1, b2, b3, b4, b6, b7, bm, br⟩ :=
      h2q3k1ab_sc_body E s M g sb (sb+N) j (h2q3k1abSg M μ g j).length a0 a1 a2 a3 a6 a7 hpcs (by omega) (by omega)
    rw [hY] at b7 bm br
    refine ⟨by simpa using b0, by simpa using b1, by simpa using b2, by simpa using b3,
      by simpa using b4.trans a4, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2q3k1ab_sg_succ]
      by_cases hy : h2q3k1abY M μ g j = 1 <;> simp [Function.update_apply, b7, hy]
    · show (smRun E h2q3k1abScBody s).μ = _
      rw [bm, hm]
      exact h2q3k1ab_sc_mem_succ M μ g sb (sb+N) N j (by omega) rfl
    · show r0 ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz; split_ifs <;> simp [hr1 hz]
    · show m3cells sb (j+1) ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((sb+j : ℕ) : ℤ)
      · split_ifs <;> simp [h]
      · have : z ∈ m3cells sb j := by simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
        split_ifs <;> simp [hc1 this]
    · show m3cells (sb+N) (j+1) ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((sb+N+j : ℕ) : ℤ)
      · split_ifs <;> simp [h, add_assoc]
      · have : z ∈ m3cells (sb+N) j := by simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
        split_ifs <;> simp [hc2 this]

theorem h2q3k1ab_sc_ok {B : ℕ} (s : SlSt) (M g sb N j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : H2q3k1abScHyp M μ r0 g sb N) (hj : j < N) (hB2 : 2*N+2 ≤ B)
    (hsp : sb+N+N ≤ lim.space) (hsB : lim.space ≤ B)
    (a0 : s.ρ 0 = M) (a1 : s.ρ 1 = g) (a2 : s.ρ 2 = sb) (a3 : s.ρ 3 = sb+N) (a6 : s.ρ 6 = j)
    (a7 : s.ρ 7 = (h2q3k1abSg M μ g j).length)
    (hm : s.μ = h2q3k1abScMem M μ g sb (sb+N) j) (hr1 : r0 ⊆ s.r) :
    smOk E lim P d B h2q3k1abScBody s := by
  obtain ⟨hN, hg, hpc, hnn, hlive, hlpc⟩ := H
  have hpcs : s.μ (sb+N+j) = ((h2q3k1abPc j : ℕ) : ℤ) := by
    rw [hm, h2q3k1ab_scmem_rb M μ g sb (sb+N) j (by omega)]; exact hpc j (by omega)
  have hgj : s.μ (g+j) = μ (g+j) := by
    rw [hm]; exact h2q3k1ab_scmem_g M μ g sb (sb+N) j j (by omega) (by omega)
  have hl := h2q3k1ab_sg_len M μ g j
  have hle := h2q3k1abPc_le j
  have hN0 : N ≠ 0 := by omega
  have hg0 : g + j ≠ sb + j := by omega
  have hgs : g ≠ sb := by omega
  have h3 : (sb:ℤ)+N+j ∈ s.r := by have := hr1 (hlpc j hj); push_cast at this; exact this
  unfold h2q3k1abY at *
  by_cases hp : h2q3k1abPc j = M
  · have h1 := hnn j hj hp
    have h2 : (g:ℤ)+j ∈ s.r := by have := hr1 (hlive j hj hp); push_cast at this; exact this
    simp [smOk, h2q3k1abScBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a1, a2, a3, a6, a7, hp, hpcs, hgj, hN0, hg0, hgs]
    by_cases hy : (μ (g+j)).toNat = 1
    · simp [hy, Function.update_apply, a0, a1, a2, a3, a6, a7]
      and_intros <;> first | omega | assumption
    · simp [hy, Function.update_apply, a0, a1, a2, a3, a6, a7]
      and_intros <;> first | omega | assumption
  · simp [smOk, h2q3k1abScBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a1, a2, a3, a6, a7, hp, hpcs, hgj, hN0, hg0, hgs]
    and_intros <;> first | omega | assumption

theorem h2q3k1ab_sc_cost (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [] h2q3k1abScBody [.st (v 2 -' k 1) (v 7)] 6 (v 4) N (m3init [M, g, sb, sb+N, N] μ r0) ≤
      150*N+30 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1abScBody, Finset.sum_const, m3init, slEv]
  omega

theorem h2q3k1ab_sc_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1abScProc)
    (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : H2q3k1abScHyp M μ r0 g sb N) (hsb : 1 ≤ sb)
    (hB2 : 2*N+2 ≤ B) (hsp : sb+N+N ≤ lim.space) (hsB : lim.space ≤ B) (hn : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(M : ℤ),(g : ℤ),(sb : ℤ),((sb+N : ℕ) : ℤ),(N : ℤ)] μ r0 (150*N+30)
      fun ret μ' r' => ret = (M : ℤ) ∧ μ' = Function.update (h2q3k1abScMem M μ g sb (sb+N) N) (sb-1)
          (((h2q3k1abSg M μ g N).length : ℕ) : ℤ) ∧
        r0 ⊆ r' ∧ m3cells sb N ⊆ r' ∧ m3cells (sb+N) N ⊆ r' ∧ ((sb-1 : ℕ) : ℤ) ∈ r' := by
  have hit := h2q3k1ab_sc_iter E M g sb N μ r0 H
  have hl := h2q3k1ab_sg_len M μ g N
  have hN := H.hN
  refine (m3proc3_imeets (d := d) E hB [] [.st (v 2 -' k 1) (v 7)] h2q3k1abScBody 6 (v 4) N
    [M, g, sb, sb+N, N] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (h2q3k1ab_sc_cost E M g sb N μ r0) ?_
  · trivial
  · simp [h2q3k1abScBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit j hj
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    simp [slRok, slEv, a4]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit j hj.le
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    exact h2q3k1ab_sc_ok E s M g sb N j μ r0 H hj hB2 hsp hsB a0 a1 a2 a3 a6 a7 hm hr1
  · obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit N le_rfl
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) N = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    simp only [smOk, Sm.ok, slRok, slEv, a2, a7, and_true]
    refine ⟨⟨trivial, by omega, by omega⟩, trivial, by omega⟩
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit N le_rfl
    simp only [smRun] at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2
    simp only [m3fin, smRun] at h1 h2 h3
    generalize smIter E h2q3k1abScBody 6 (m3init [M, g, sb, sb+N, N] μ r0) N = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 h1 h2 h3 ⊢
    simp only [Sm.step, slEv, a2, a7] at h2 h3
    refine ⟨by rw [h1]; simp [Sm.step, a0], by rw [h2, hm], hr1.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz)), ?_, ?_, ?_⟩
    · exact hc1.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz))
    · exact hc2.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz))
    · exact h3 (Set.mem_insert _ _)

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the list facts of the final catalog
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_sg_congr (M : ℕ) (μ μ' : ℕ → ℤ) (g N : ℕ) (h : ∀ m < N, μ' (g+m) = μ (g+m)) :
    h2q3k1abSg M μ' g N = h2q3k1abSg M μ g N := by
  classical
  unfold h2q3k1abSg
  refine List.filter_congr fun m hm => ?_
  have hm' := List.mem_range.mp hm
  unfold h2q3k1abGd; rw [h m hm']

theorem h2q3k1ab_sg_mem (M : ℕ) (μ : ℕ → ℤ) (g N m : ℕ) :
    m ∈ h2q3k1abSg M μ g N ↔ m < N ∧ h2q3k1abGd M μ g m := by
  classical
  simp [h2q3k1abSg]

theorem h2q3k1ab_sg_lt (M : ℕ) (μ : ℕ → ℤ) (g N x : ℕ) (h : x ∈ h2q3k1abSg M μ g N) : x < N :=
  ((h2q3k1ab_sg_mem M μ g N x).mp h).1

theorem h2q3k1ab_sg_idx (M : ℕ) (μ : ℕ → ℤ) (g m : ℕ) (hy : h2q3k1abY M μ g m = 1) :
    ∀ N, m < N → (h2q3k1abSg M μ g N).idxOf m = (h2q3k1abSg M μ g m).length := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [h2q3k1ab_sg_succ, if_pos hy, List.idxOf_append_of_notMem, List.idxOf_cons_self]
    · simp
    · intro hmem; have := h2q3k1ab_sg_lt M μ g m m hmem; omega
  | succ n hn ih =>
    rw [h2q3k1ab_sg_succ, List.idxOf_append_of_mem, ih]
    exact (h2q3k1ab_sg_mem M μ g n m).mpr ⟨by omega, (h2q3k1ab_Y_iff M μ g m).mp hy⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver code and the oracle of its two calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[M, k, g, pw, out, L, pw+L, N, sb, rb, ret]`. -/
def h2q3k1abCatPre (p1 p2 : ℕ) : List Sm :=
  [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
   .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]

def h2q3k1abCatProc (p1 p2 : ℕ) : Stmt :=
  smStmt (h2q3k1abCatPre p1 p2) ;; (Stmt.for 11 (k 0) (smStmt []) ;; smStmt [])

/-- The oracle of the calls: `p1` is `pcbuild`, anything else is `scan`. -/
def h2q3k1abCatE (p1 : ℕ) : SmEnv where
  O := fun _ args _ => args.headD 0
  Mf := fun p args μ => if p = p1 then h2q3k1abPcMem μ (args.headD 0) (args.getD 1 0) else
    Function.update (h2q3k1abScMem (args.headD 0) μ (args.getD 1 0) (args.getD 2 0) (args.getD 3 0)
      (args.getD 4 0)) (args.getD 2 0 - 1) (((h2q3k1abSg (args.headD 0) μ (args.getD 1 0) (args.getD 4 0)).length : ℕ) : ℤ)
  Rf := fun p args r => if p = p1 then r ∪ m3cells (args.headD 0) (args.getD 1 0) else
    r ∪ m3cells (args.getD 2 0) (args.getD 4 0) ∪ m3cells (args.getD 3 0) (args.getD 4 0) ∪
      {((args.getD 2 0 - 1 : ℕ) : ℤ)}
  Tc := fun p args => if p = p1 then 50*(args.getD 1 0)+20 else 150*(args.getD 4 0)+30

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the driver. -/
def h2q3k1abCatFinal (M g out N : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  let μ2 := h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N
  Function.update (h2q3k1abScMem M μ2 g (out+1) (out+1+N) N) out
    (((h2q3k1abSg M μ2 g N).length : ℕ) : ℤ)

theorem h2q3k1ab_smOk_append {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smOk E lim P d B (l1 ++ l2) s ↔
      smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smOk, smRun, h2q3k1ab_smOk_append E l1 l2 (a.step E s), and_assoc]

theorem h2q3k1ab_getD_upd (l : List ℕ) (v : ℕ) {n : ℕ} (hn : l.length = n) :
    Function.update (fun x => l.getD x 0) n v = fun x => (l ++ [v]).getD x 0 := by
  funext x
  by_cases hx : x = n
  · subst hx; simp [hn]
  · rw [Function.update_of_ne hx]
    by_cases h : x < l.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

theorem h2q3k1ab_step_set (E : SmEnv) (l : List ℕ) (x : ℕ) (e : Expr) (hx : l.length = x) (v : ℕ)
    (hv : slEv (fun y => l.getD y 0) e = v) (μ : ℕ → ℤ) (r : Set ℤ) :
    Sm.step E (.set x e) ⟨fun y => l.getD y 0, μ, r⟩ = ⟨fun y => (l ++ [v]).getD y 0, μ, r⟩ := by
  simp only [Sm.step, hv]; rw [h2q3k1ab_getD_upd l v hx]

theorem h2q3k1ab_step_ld (E : SmEnv) (l : List ℕ) (x : ℕ) (a : Expr) (hx : l.length = x) (v : ℕ) (μ : ℕ → ℤ)
    (hv : (μ (slEv (fun y => l.getD y 0) a)).toNat = v) (r : Set ℤ) :
    Sm.step E (.ld x a) ⟨fun y => l.getD y 0, μ, r⟩ = ⟨fun y => (l ++ [v]).getD y 0, μ, r⟩ := by
  simp only [Sm.step, hv]; rw [h2q3k1ab_getD_upd l v hx]

theorem h2q3k1ab_cat_run6 (E : SmEnv) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    smRun E [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) =
    ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
      Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ := by
  have e1 := h2q3k1ab_step_set E [M, kk, g, pw, out] 5 (v 0 +' v 1) rfl (M+kk) (by simp [slEv]) μ r0
  have e2 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk] 6 (v 3 +' v 5) rfl (pw+(M+kk)) (by simp [slEv]) μ r0
  have e3 := h2q3k1ab_step_ld E [M, kk, g, pw, out, M+kk, pw+(M+kk)] 7 (v 6) rfl N μ
    (by simp [slEv, hpwv]) r0
  have e4 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N] 8 (v 4 +' k 1) rfl (out+1)
    (by simp [slEv]) μ r0
  have e5 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1] 9 (v 8 +' v 7) rfl (out+1+N)
    (by simp [slEv]) μ r0
  simp only [smRun, m3init]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  simp [Sm.step, slEv]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_ok6 {B : ℕ} (E : SmEnv) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space)
    (hpw : pw+(M+kk+1) ≤ out)
    (hpwv : μ (pw+(M+kk)) = (N : ℤ)) (hpwl : ((pw+(M+kk) : ℕ) : ℤ) ∈ r0) :
    smOk E lim P d B [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) := by
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hL : M+kk < N := by rw [hN]; exact Nat.lt_two_pow_self
  have e1 := h2q3k1ab_step_set E [M, kk, g, pw, out] 5 (v 0 +' v 1) rfl (M+kk) (by simp [slEv]) μ r0
  have e2 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk] 6 (v 3 +' v 5) rfl (pw+(M+kk)) (by simp [slEv]) μ r0
  have e3 := h2q3k1ab_step_ld E [M, kk, g, pw, out, M+kk, pw+(M+kk)] 7 (v 6) rfl N μ
    (by simp [slEv, hpwv]) r0
  have e4 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N] 8 (v 4 +' k 1) rfl (out+1)
    (by simp [slEv]) μ r0
  have e5 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1] 9 (v 8 +' v 7) rfl (out+1+N)
    (by simp [slEv]) μ r0
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  simp only [smOk, m3init, e1, e2, e3, e4, e5]
  simp [Sm.ok, slRok, slEv]
  have hl' : (pw:ℤ) + (M + kk) ∈ r0 := by have := hpwl; push_cast at this; exact this
  refine ⟨by omega, by omega, ⟨by omega, hl', by rw [hpwv]; positivity⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the two calls of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_step1 (p1 : ℕ) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    Sm.step (h2q3k1abCatE p1) (.call p1 [v 9, v 7] 10)
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0, μ, r⟩ =
    ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N, out+1+N].getD x 0,
      h2q3k1abPcMem μ (out+1+N) N, r ∪ m3cells (out+1+N) N⟩ := by
  have := h2q3k1ab_getD_upd [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N] (out+1+N) (n := 10) rfl
  simp only [Sm.step, h2q3k1abCatE, List.map_cons, List.map_nil, slEv, if_true, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
  simp only [List.getD_eq_getElem?_getD] at *
  simp at *
  rw [this]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_okc {B p1 p2 : ℕ} (hp12 : p1 ≠ p2) (hp1 : P[p1]? = some h2q3k1abPcProc)
    (hp2 : P[p2]? = some h2q3k1abScProc) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hd : d < lim.depth) (hB : (B : ℤ) ≤ lim.word)
    (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space) (hg : g+N ≤ out)
    (hgn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m))
    (hgl : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0) :
    smOk (h2q3k1abCatE p1) lim P d B
      [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
        Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ := by
  simp only [smOk, Sm.ok, h2q3k1ab_cat_step1]
  simp only [slRok, slEv, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hn : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : N ≤ B)) hB
  have hμrb : Function.update μ (out+1+N) 0 (out+1+N) = 0 := by simp
  refine ⟨⟨?_, hd, ?_, ?_⟩, ⟨?_, hd, ?_, ?_⟩, trivial⟩
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [h2q3k1abCatE]
  · intro r1 hr1
    refine (h2q3k1ab_pc_imeets (d := d+1) (h2q3k1abCatE p1) hB hp1 (out+1+N) N _ r1 hN1 hμrb
      (hr1 (Set.mem_insert _ _)) (by omega) hsB (by omega) hn).mono (by simp [h2q3k1abCatE]) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [h2q3k1abCatE, h1], by simp [h2q3k1abCatE, h2], ?_⟩
    simp only [h2q3k1abCatE, if_true]
    exact Set.union_subset (hr1.trans h3) h4
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [h2q3k1abCatE, if_neg hp12.symm]
    exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  · intro r1 hr1
    have hpcm : ∀ m < N, h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N (out+1+N+m) =
        ((h2q3k1abPc m : ℕ) : ℤ) := by
      intro m hm; unfold h2q3k1abPcMem; rw [if_pos ⟨by omega, by omega⟩]; congr 2; omega
    have hgm : ∀ m < N, h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N (g+m) = μ (g+m) := by
      intro m hm; unfold h2q3k1abPcMem; rw [if_neg (by omega)]
      rw [Function.update_of_ne (by omega)]
    have H : H2q3k1abScHyp M (h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N) r1 g (out+1) N := by
      refine ⟨hN1, by omega, fun m hm => ?_, fun m hm hp => ?_, fun m hm hp => ?_, fun m hm => ?_⟩
      · have := hpcm m hm; rw [show out+1+N+m = out+1+N+m from rfl] at this; exact this
      · rw [hgm m hm]; exact hgn m hm hp
      · exact hr1 (Or.inl (Set.mem_insert_of_mem _ (hgl m hm hp)))
      · exact hr1 (Or.inr (show ((out+1+N+m : ℕ) : ℤ) ∈ m3cells (out+1+N) N by
          simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
    refine (h2q3k1ab_sc_imeets (d := d+1) (h2q3k1abCatE p1) hB hp2 M g (out+1) N _ r1 H (by omega)
      (by omega) (by omega) hsB hn).mono (by simp [h2q3k1abCatE, hp12.symm]) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by simp [h2q3k1abCatE, h1], by simp [h2q3k1abCatE, hp12.symm, h2], ?_⟩
    simp only [h2q3k1abCatE, if_neg hp12.symm, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
    refine Set.union_subset (Set.union_subset (Set.union_subset (hr1.trans h3) h4) h5) ?_
    intro z hz; simp at hz; subst hz; exact h6

theorem h2q3k1ab_smCost_append (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smCost, smRun, h2q3k1ab_smCost_append E l1 l2 (a.step E s)]; ring

theorem h2q3k1ab_cat_cost (p1 p2 : ℕ) (hp12 : p1 ≠ p2) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    smCost (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0) ≤ 200*N+150 := by
  have h6 := h2q3k1ab_cat_run6 (h2q3k1abCatE p1) M kk g pw out N μ r0 hN hpwv
  have := h2q3k1ab_smCost_append (h2q3k1abCatE p1)
    [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
    (m3init [M, kk, g, pw, out] μ r0)
  rw [h6] at this
  unfold h2q3k1abCatPre
  refine le_trans (le_of_eq this) ?_
  have c1 : smCost (h2q3k1abCatE p1) [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) = 22 := by
    simp [smCost, Sm.cost, Expr.cost]
  have c2 : smCost (h2q3k1abCatE p1) [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
        Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ = 200*N+61 := by
    simp only [smCost, Sm.cost, h2q3k1ab_cat_step1]
    simp [Expr.cost, h2q3k1abCatE, slEv, hp12.symm]
    omega
  rw [c1, c2]; omega

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_final (p1 p2 : ℕ) (hp12 : p1 ≠ p2) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    (smRun (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0)).μ =
        h2q3k1abCatFinal M g out N μ ∧
    (smRun (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0)).r =
      insert ((out+1+N : ℕ) : ℤ) r0 ∪ m3cells (out+1+N) N ∪ m3cells (out+1) N ∪ m3cells (out+1+N) N ∪
        {((out : ℕ) : ℤ)} := by
  have h6 := h2q3k1ab_cat_run6 (h2q3k1abCatE p1) M kk g pw out N μ r0 hN hpwv
  have hh := h2q3k1ab_getD_upd [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N] (out+1+N) (n := 10) rfl
  unfold h2q3k1abCatPre
  rw [show [Sm.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
    .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10] =
    [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] ++ [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
    from rfl, smRun_append, h6]
  simp only [smRun, h2q3k1ab_cat_step1]
  simp [Sm.step, h2q3k1abCatE, slEv, hp12.symm, h2q3k1abCatFinal]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_imeets {B p p1 p2 : ℕ} (hp12 : p1 ≠ p2) (hP : P[p]? = some (h2q3k1abCatProc p1 p2))
    (hp1 : P[p1]? = some h2q3k1abPcProc) (hp2 : P[p2]? = some h2q3k1abScProc)
    (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hd : d + 1 < lim.depth) (hB : (B : ℤ) ≤ lim.word)
    (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space)
    (hg : g+N ≤ out) (hpw : pw+(M+kk+1) ≤ out)
    (hpwv : μ (pw+(M+kk)) = (N : ℤ)) (hpwl : ((pw+(M+kk) : ℕ) : ℤ) ∈ r0)
    (hgn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m))
    (hgl : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0) :
    IMeets lim P p d [(M : ℤ),(kk : ℤ),(g : ℤ),(pw : ℤ),(out : ℤ)] μ r0 (200*N+160)
      fun _ μ' r' => μ' = h2q3k1abCatFinal M g out N μ ∧ r0 ⊆ r' ∧ m3cells out (1+2*N) ⊆ r' := by
  have hpre : smOk (h2q3k1abCatE p1) lim P d B (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0) := by
    unfold h2q3k1abCatPre
    rw [show [Sm.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
      .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10] =
      [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
        .set 9 (v 8 +' v 7), .st (v 9) (k 0)] ++ [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      from rfl, h2q3k1ab_smOk_append, h2q3k1ab_cat_run6 _ M kk g pw out N μ r0 hN hpwv]
    exact ⟨h2q3k1ab_cat_ok6 _ M kk g pw out N μ r0 hN hB2 hsB hsp hpw hpwv hpwl,
      h2q3k1ab_cat_okc hp12 hp1 hp2 M kk g pw out N μ r0 hN (by omega) hB hB2 hsB hsp hg hgn hgl⟩
  have hfin := h2q3k1ab_cat_final p1 p2 hp12 M kk g pw out N μ r0 hN hpwv
  have hcost := h2q3k1ab_cat_cost p1 p2 hp12 M kk g pw out N μ r0 hN hpwv
  have hn0 : ((0 : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ B := by positivity
    exact this.trans hB
  refine (m3proc3_imeets (d := d) (h2q3k1abCatE p1) hB (h2q3k1abCatPre p1 p2) [] [] 11 (k 0) 0
    [M, kk, g, pw, out] μ r0 hP hpre ?_ ?_ ?_ ?_ hn0).mono ?_ ?_
  · simp
  · intro j hj; simp [slRok, slEv]
  · intro j hj; omega
  · trivial
  · unfold m3cost
    simp [smCost, Expr.cost]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    simp only [m3fin, smIter, smRun] at h2 h3
    rw [h2, hfin.1]
    refine ⟨rfl, ?_, ?_⟩
    · refine (fun z hz => h3 ?_)
      rw [hfin.2]; exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem _ hz))))
    · intro z hz
      apply h3
      rw [hfin.2]
      simp only [m3cells, Set.mem_ofPred_eq] at hz ⊢
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, m3cells, Set.mem_ofPred_eq]
      push_cast at hz ⊢
      omega

end

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the final memory is the catalog
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_post (M kk g out N : ℕ) (mem : ℕ → ℤ) (r' : Set ℤ) (hN : N = 2^(M+kk))
    (hgood : ∀ Q : WalshBandBlock M kk, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M kk then 1 else 0)
    (hg : g+N ≤ out) (hc : m3cells out (1+2*N) ⊆ r') :
    (∀ y, Outside out (h2q3k1a2CatLen (M+kk)) y → h2q3k1abCatFinal M g out N mem y = mem y) ∧
      H2Q3K1a2CatAt (h2q3k1abCatFinal M g out N mem) r' M kk out := by
  set μ2 := h2q3k1abPcMem (Function.update mem (out+1+N) 0) (out+1+N) N with hμ2
  have hg2 : ∀ m < N, μ2 (g+m) = mem (g+m) := by
    intro m hm; rw [hμ2]; unfold h2q3k1abPcMem; rw [if_neg (by omega)]
    rw [Function.update_of_ne (by omega)]
  have hsg : ∀ j ≤ N, h2q3k1abSg M μ2 g j = h2q3k1abSg M mem g j := fun j hj =>
    h2q3k1ab_sg_congr M mem μ2 g j (fun m hm => hg2 m (by omega))
  have hS := h2q3k1ab_sorted_eq hgood
  rw [← hN] at hS
  have hY : ∀ m < N, h2q3k1abY M μ2 g m = h2q3k1abY M mem g m := fun m hm => by
    unfold h2q3k1abY; rw [hg2 m hm]
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hLen : h2q3k1a2CatLen (M+kk) = 1+2*N := by rw [hN]; rfl
  have hfin : h2q3k1abCatFinal M g out N mem = Function.update (h2q3k1abScMem M μ2 g (out+1) (out+1+N) N) out
      (((h2q3k1abSg M μ2 g N).length : ℕ) : ℤ) := rfl
  rw [hLen]
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · have hy' : y < out ∨ out+(1+2*N) ≤ y := hy
    have h0 : y ≠ out := by omega
    have h1 : ¬ (out+1 ≤ y ∧ y < out+1+N) := by omega
    have h2 : ¬ (out+1+N ≤ y ∧ y < out+1+N+N) := by omega
    have h3 : y ≠ out+1+N := by omega
    rw [hfin, Function.update_of_ne h0]
    simp only [h2q3k1abScMem, if_neg h1, if_neg h2, hμ2, h2q3k1abPcMem, Function.update_of_ne h3]
  · rw [hfin, Function.update_self, hsg N le_rfl, hS]
  · intro ρ hρ
    have hρN : ρ < N := lt_of_lt_of_le hρ (by rw [hS]; exact h2q3k1ab_sg_len M mem g N)
    rw [hfin, Function.update_of_ne (by omega)]
    unfold h2q3k1abScMem; rw [if_pos ⟨by omega, by omega⟩, hsg N le_rfl, hS]
    simp
  · intro m hm
    rw [← hN] at hm ⊢
    rw [hfin, Function.update_of_ne (by omega)]
    unfold h2q3k1abScMem; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have e1 : out+1+N+m-(out+1+N) = m := by omega
    rw [e1, hY m hm, hsg m hm.le, hS]
    by_cases hy : h2q3k1abY M mem g m = 1
    · have hmem : m ∈ h2q3k1abSg M mem g N := (h2q3k1ab_sg_mem M mem g N m).mpr ⟨hm, (h2q3k1ab_Y_iff M mem g m).mp hy⟩
      rw [if_pos hy, if_pos hmem, h2q3k1ab_sg_idx M mem g m hy N hm]
    · have hmem : m ∉ h2q3k1abSg M mem g N := fun h => hy ((h2q3k1ab_Y_iff M mem g m).mpr
        ((h2q3k1ab_sg_mem M mem g N m).mp h).2)
      rw [if_neg hy, if_neg hmem]
  · intro i hi0 hi
    apply hc
    simp only [m3cells, Set.mem_ofPred_eq]
    have : i < ((h2q3k1a2CatLen (M+kk) : ℕ) : ℤ) := hi
    rw [hLen] at this
    push_cast at this ⊢
    omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the raw table `frontierL2WBV_raw`

`frontierL2WBV_raw_of` proves `type_of% @frontierL2WBV_raw` from four native parts and one math
part. The cell words `cw = l2wbvCellAt sh mem dk i` (`i = π (bd s)`) sit at `cb = dk+15·i`:
`bandL = M cb`, `bandR = M (cb+1)`, the masks `M (cb+2)`, `M (cb+3)`, `run = M (cb+4)`,
`w = M (cb+5)` (side `w = 1`), `slab = M (cb+10)`, `copy = M (cb+11)`.

`l2bkRawAt` is rewritten (`l2bkRawAt_eq_fill`) as `l2wbvFillRaw` of a single band:
`l2bkBand q side (if side then bandR else bandL)`.

Parts:
* **div** `[a, dv] ↦ a/dv` (`0` if `dv = 0`), time `O(a/dv+1)`. Proved here.
* **bands** `[lay, rt, sc, B, w, bL, bR, slab, g] ↦ bt` (native L). The Walsh-transformed
  physical band `walshTransformBand (l2bkBand (slab·n²) (w = 1) (w = 1 ? bR : bL))` of every good
  block, addressed by catalog rank `ρ` (`l2wSorted`), `B·4^W` words (`L2WBVBandTabAt`).
* **gates** `[lay, g1, sc, B, w, i, j, g] ↦ gt` (native M). The first-accept route gate
  `l2wbvGate` of every good block and middle half, `B·2^M` words (`L2WBVGateTabAt`).
* **fill** `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g] ↦ tb` (native L). The
  `12^W` raw words `l2wbvFillRaw` (`L2WBVFillAt`): decode `a`, run test, regional crop, private
  block, binary search for its rank, normal bits, `Γ.1`/`Γ.2` addresses, translated band read,
  gate.
* **key** (math, S/M) `frontierL2WBV_rawKey`: the key's cell words are naturals and
  `copy < 4^M·sh`.

Body (frame `[r, lay, d₁, rt, so, s, g, pg]`):
```
v8 := M(d₁+2) (dk) ; v9 := M(so+3) ; v9 := M(v9+s) ; v10 := M(so+2) ; v9 := M(v10+v9) (i) ;
v9 := v8+15·v9 (cb) ; v10..v12 := M(pg+1..3) (g1, g2, sc) ; v13 := M(r+4) (B) ;
v14 := M(lay+10) ; v14 := M(v14+12) (free) ; v15 := M v14 (#L) ; v16 := M(v14+1) (#R) ;
v17 := v15·v16 (sh) ; v18 := div [M(cb+11), v17] ; v18 := M(cb+11)-v18·v17 (shift) ;
v19 := div [v18, v16] (i) ; v20 := v18-v19·v16 (j) ;
v21 := bands [...] ; v22 := gates [..., M v21] ; v23 := fill [..., M v22] ; return v23
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Formats -/

/-- The Walsh index of a bit vector. -/
abbrev l2wbvWI {n : ℕ} (b : Fin n → Bool) : ℕ := (walshWordIndex n b).val

/-- The size of a band table: good blocks × normal bits × frequencies × middles. -/
def l2wbvBandSize (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  pcB x hp*(4^outer x hp*4^mid x hp)

/-- The index of a band word: rank `ρ`, normal bits, frequency, middle pair. -/
def l2wbvBandIdx {M k : ℕ} (ρ : ℕ) (nb f : Fin k → Bool) (h : FoldMiddle M) : ℕ :=
  ((ρ*2^k+l2wbvWI nb)*2^k+l2wbvWI f)*4^M+(l2wbvWI h.1+2^M*l2wbvWI h.2)

/-- The transformed band `walshTransformBand band` of every good block at `bt` (`mem bt = f`). -/
def L2WBVBandTabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (mem : ℕ → ℤ) (live : Set ℤ) (bt f : ℕ) :
    Prop :=
  bt+1+l2wbvBandSize x hp ≤ f ∧ mem bt = (f : ℤ) ∧ oracleLightDenseSpan live bt (1+l2wbvBandSize x hp) ∧
  (∀ c < l2wbvBandSize x hp, |mem (bt+1+c)| ≤ ((2^outer x hp : ℕ) : ℤ)) ∧
  ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
    ∀ (nb fq : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
      mem (bt+1+l2wbvBandIdx ρ nb fq h) = walshTransformBand band Q nb fq h

/-- The first-accept route gate of block `Q` at the middle half `h` (side `side`, translation
`ti`), as in `walshRegionalSourceGatedBand`. -/
def l2wbvGate (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (side : Bool) (ti : ℕ)
    (Q : WalshBandBlock (mid x hp) (outer x hp)) (h : Fin (mid x hp) → Bool) : Bool :=
  let shifts := if side then plan.shiftsR else plan.shiftsL
  let cap := if side then plan.capR else plan.capL
  decide (routeTranslation shifts
    (fun q shift => walshRegionalTranslationGood (pcΓ x hp).1 Q plan.regions plan.sites cap
      (walshVectorEquiv (mid x hp) q) shift)
    ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti)

/-- The gates of every good block at `gt` (`mem gt = f`): word `ρ·2^M+WI h` is `0/1`. -/
def L2WBVGateTabAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (ti : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (gt f : ℕ) : Prop :=
  gt+1+pcB x hp*2^mid x hp ≤ f ∧ mem gt = (f : ℤ) ∧ oracleLightDenseSpan live gt (1+pcB x hp*2^mid x hp) ∧
  (∀ c < pcB x hp*2^mid x hp, mem (gt+1+c) = 0 ∨ mem (gt+1+c) = 1) ∧
  ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
    ∀ h : Fin (mid x hp) → Bool,
      mem (gt+1+(ρ*2^mid x hp+l2wbvWI h)) = if l2wbvGate x hp plan side ti Q h then 1 else 0

/-- The raw half of one band: `l2bkRawAt` with the band of the side. -/
def l2wbvFillRaw (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let runZ : ℤ := (run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  let pair := deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2 band band
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j runZ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) blockL).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) blockR).symm
  if side then fun a => raw.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => raw.1 (a.1 ∘ eL,a.2 ∘ eR)

/-- The filled raw table at `tb` (`mem tb = f`). -/
def L2WBVFillAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (mL mR : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (tb f : ℕ) : Prop :=
  tb+1+12^(mid x hp+outer x hp) ≤ f ∧ mem tb = (f : ℤ) ∧
  oracleLightDenseSpan live tb (1+12^(mid x hp+outer x hp)) ∧
  (∀ c < 12^(mid x hp+outer x hp), |mem (tb+1+c)| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ)) ∧
  ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
    siteMask blockL.val = mL → siteMask blockR.val = mR →
    ∀ a, mem (tb+1+l2wbvRawIdx a) = l2wbvFillRaw x hp plan band (decide (w = 1)) run i j blockL blockR a

/-- `l2bkRawAt` uses only the band of its side. -/
theorem l2bkRawAt_eq_fill (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (plan : Plan x hp) (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) :
    l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR =
      l2wbvFillRaw x hp plan (l2bkBand x hp source q side (if side then bandR else bandL)) side run i j
        blockL blockR := by
  unfold l2bkRawAt l2wbvFillRaw
  cases side <;> simp only [walshRegionalSourceGatedOperands,Bool.false_eq_true,ite_false,ite_true]

/-! ## The parts -/

/-- The band tables of a cell, `[lay, rt, sc, B, w, bL, bR, slab, g] ↦ bt`. -/
structure L2WBVRawBands (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rt f₁ e₁ sc top g : ℕ) (w : ℤ) (bL bR slab : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVResAt x source mem live rt f₁ e₁ → e₁ ≤ g →
    L2WSortedAt x hp mem live sc top → top ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(rt : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ bt f : ℕ, ret = (bt : ℤ) ∧ g ≤ bt ∧ bt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVBandTabAt x hp
          (l2bkBand x hp source (slab*(x.n*x.n)) (decide (w = 1)) (if w = 1 then bR else bL)) μ' live' bt f

/-- The gate tables of a cell, `[lay, g1, sc, B, w, i, j, g] ↦ gt`. -/
structure L2WBVRawGates (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (g1 sc top g : ℕ) (w : ℤ) (i j : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WGamma1At x hp mem live g1 top → L2WSortedAt x hp mem live sc top → top ≤ g →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(g1 : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ gt f : ℕ, ret = (gt : ℤ) ∧ g ≤ gt ∧ gt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) μ' live' gt f

/-- The raw words of a cell, `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g] ↦ tb`. -/
structure L2WBVRawFill (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (band : WalshBandTransform ℤ (mid x hp) (outer x hp))
      (g1 g2 sc top bt fb gt fg g : ℕ) (w : ℤ) (run i j mL mR : ℕ)
      (hi : i < plan.shiftsL.length) (hj : j < plan.shiftsR.length),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WGamma1At x hp mem live g1 top → L2WGammaAt x hp mem live g2 top →
    L2WSortedAt x hp mem live sc top → top ≤ g →
    L2WBVBandTabAt x hp band mem live bt fb → fb ≤ g →
    L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg → fg ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),
        (i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ tb f : ℕ, ret = (tb : ℤ) ∧ g ≤ tb ∧ tb ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVFillAt x hp plan band w run ⟨i,hi⟩ ⟨j,hj⟩ mL mR μ' live' tb f

set_option linter.unusedVariables false in
/-- (key, math S/M) The key's cell words are naturals and its copy word is below `4^M·sh`. -/
def frontierL2WBV_rawKey.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ}
    {live : Set ℤ} {r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (h : L2WBVCtx ps lim x hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D)
    {i : ℕ} (hi : i < m) (_ :
    (∀ t < 15, ∃ c : ℕ, mem (dk+15*i+t) = c) ∧
    ∃ c : ℕ, mem (dk+15*i+11) = c ∧ c < 4^mid x hp*(plan.shiftsL.length*plan.shiftsR.length)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (bands, native L) -/
def frontierL2WBV_rawBands.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRawBands ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (gates, native M) -/
def frontierL2WBV_rawGates.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRawGates ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (fill, native L) -/
def frontierL2WBV_rawFill.stmt (ps : PlanStage) (_ : Nonempty (L2WBVRawFill ps)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (poly, math S) The table sizes are polynomial. -/
def frontierL2WBV_rawPoly.stmt (_ : ∃ s k : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    16^(mid x hp+outer x hp) ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    Prop := True

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the band tables `frontierL2WBV_rawBands`

The band source of the cell does not depend on the good block `Q`, only on its sorted rank `ρ`
(`l2wSorted[ρ] = mask Q`): the physical rank of `(Q,nb,a)` is `WI a + 2^k·(WI nb + 2^k·ρ)`
(`selectorPhysicalSortedSuffixRank`), the outer address is `r = band·(B·4^k) + rank`,
`(j, col) = (r / side, r % side)`, the middle code is `WI h.2 + 2^M·WI h.1 = (t - slab·s)·p + z`,
and the 0/1 source compares `z` with the residue table `R` (`rt+1+…`).

* **src** (native L) `[lay, rt, B, w, bL, bR, slab, g] ↦ st`: the `B·4^k·4^M` 0/1 words
  `l2wbvSrcVal` at `st+1+l2wbvBandIdx ρ nb a h` (`L2WBVSrcTabAt`).
* **fwht** (native L) `[lay, st, B, g] ↦ st` (in place over the `a` axis, stride `4^M`, `k` butterfly
  stages; reuse `walshButterflyStage_meets`): `L2WBVSrcTabAt v` ⇒ table of `∑ a, binaryWalsh a f·v`.
* **math** `l2wbvSrcVal` = `l2bkBand` at good `Q` (`l2wbv_bandSrc_eq`), and the bound `2^k`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The 0/1 band source by sorted rank `ρ`, from the residue function `R` (row-major `BC` then `AC`
residues). `side = oracleUnitSide p`, `width = B·4^k`. -/
def l2wbvSrcVal (x : OracleInst) (hp : 0 < x.p) (R : ℕ → ℤ) (slab : ℕ) (right : Bool) (band : ℕ)
    (ρ : ℕ) (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)) : ℤ :=
  let r := band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ))
  let side := oracleUnitSide x.p
  let mc := l2wbvWI h.2+2^mid x hp*l2wbvWI h.1
  let inner := min x.s (x.n-slab*x.s)
  if r < x.n*side ∧ mc < inner*x.p then
    let j := r/side
    let col := r%side
    let t := slab*x.s+mc/x.p
    let z : ℤ := ((mc%x.p : ℕ) : ℤ)
    if right then
      if z = (-R (x.n*x.n+(j*x.n+t))-((side*col : ℕ) : ℤ))%(x.p : ℤ) then 1 else 0
    else
      if z = (R (j*x.n+t)+(col : ℤ))%(x.p : ℤ) then 1 else 0
  else 0

/-- A table of values `v (ρ,nb,a,h)` of absolute value `≤ bd` at `bt` (`mem bt = f`). -/
def L2WBVSrcTabAt (x : OracleInst) (hp : 0 < x.p)
    (v : ℕ → (Fin (outer x hp) → Bool) → (Fin (outer x hp) → Bool) → FoldMiddle (mid x hp) → ℤ)
    (bd : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bt f : ℕ) : Prop :=
  bt+1+l2wbvBandSize x hp ≤ f ∧ mem bt = (f : ℤ) ∧
  oracleLightDenseSpan live bt (1+l2wbvBandSize x hp) ∧
  (∀ c < l2wbvBandSize x hp, |mem (bt+1+c)| ≤ (bd : ℤ)) ∧
  ∀ ρ < pcB x hp, ∀ (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
    mem (bt+1+l2wbvBandIdx ρ nb a h) = v ρ nb a h

/-- The two words before the table hold `M` and `k`. -/
def L2WBVMetaAt (x : OracleInst) (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ) (bt : ℕ) : Prop :=
  2 ≤ bt ∧ mem (bt-2) = (mid x hp : ℤ) ∧ mem (bt-1) = (outer x hp : ℤ) ∧
    (((bt-2 : ℕ) : ℤ)) ∈ live ∧ (((bt-1 : ℕ) : ℤ)) ∈ live

/-- Part src. -/
structure L2WBVBandSrc (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rt f₁ e₁ g : ℕ) (w : ℤ) (bL bR slab : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVResAt x source mem live rt f₁ e₁ → e₁ ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(rt : ℤ),(pcB x hp : ℤ),w,(bL : ℤ),(bR : ℤ),(slab : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ bt f : ℕ, ret = (bt : ℤ) ∧ g ≤ bt ∧ bt ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (l2wbvSrcVal x hp (fun c => mem (rt+1+c)) slab (decide (w = 1)) (if w = 1 then bR else bL))
          1 μ' live' bt f ∧ L2WBVMetaAt x hp μ' live' bt

/-- Part fwht: in place over the `a` axis, `[lay, bt, B, g] ↦ 0`, with scratch `g…`. -/
structure L2WBVBandFwht (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (v : ℕ → (Fin (outer x hp) → Bool) → (Fin (outer x hp) → Bool) → FoldMiddle (mid x hp) → ℤ)
      (bt f g : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    L2WBVSrcTabAt x hp v 1 mem live bt f → L2WBVMetaAt x hp mem live bt → f ≤ g →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(bt : ℤ),(pcB x hp : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ret = 0 ∧ live ⊆ live' ∧
        (∀ z, (z < bt ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (fun ρ nb fq h => ∑ a : Fin (outer x hp) → Bool, binaryWalsh a fq * v ρ nb a h)
          (2^outer x hp) μ' live' bt f

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the strided in-place Walsh stage semantics

The table at `base` has the words `(c·2^k+f)·S+h` (`c < N`, `f < 2^k`, `h < S`, `S = 4^M`). Stage
`s` (width `W = 2^s·S`, `N·2^(k-s-1)` blocks) pairs `f` with `f+2^s` inside blocks of `2^(s+1)`
frequencies. After `s` stages the word is the block value `wbvN s (inp c h) (f/2^s) (f%2^s)`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- `walshBlockValue` with a natural frequency (zero out of range). -/
def wbvN (s : ℕ) (inp : ℕ → ℤ) (blk f : ℕ) : ℤ :=
  if h : f < 2^s then walshBlockValue s inp blk ⟨f,h⟩ else 0

theorem wbvN_zero (inp : ℕ → ℤ) (blk f : ℕ) (hf : f < 1) : wbvN 0 inp blk f = inp blk := by
  have : f = 0 := by omega
  subst this
  simp [wbvN]

theorem wbvN_step_low (s : ℕ) (inp : ℕ → ℤ) (q r : ℕ) (hr : r < 2^s) :
    wbvN (s+1) inp q r = wbvN s inp (2*q) r+wbvN s inp (2*q+1) r := by
  have h1 : r < 2^(s+1) := by rw [pow_succ]; omega
  have := walshBlockValue_step s inp q ⟨r,hr⟩ false
  simp only [wbvN,dif_pos hr,dif_pos h1]
  simpa using this

theorem wbvN_step_high (s : ℕ) (inp : ℕ → ℤ) (q r : ℕ) (hr : r < 2^s) :
    wbvN (s+1) inp q (r+2^s) = wbvN s inp (2*q) r-wbvN s inp (2*q+1) r := by
  have h1 : r+2^s < 2^(s+1) := by rw [pow_succ]; omega
  have := walshBlockValue_step s inp q ⟨r,hr⟩ true
  simp only [wbvN,dif_pos hr,dif_pos h1]
  simpa using this

/-- The strided stage semantics. -/
def FwhtSem (base k S N : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (s : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ c < N, ∀ f < 2^k, ∀ h < S, mem (base+(c*2^k+f)*S+h) = wbvN s (inp c h) (f/2^s) (f%2^s)

theorem fwhtSem_initial {base k S N : ℕ} {inp : ℕ → ℕ → ℕ → ℤ} {mem : ℕ → ℤ}
    (h : ∀ c < N, ∀ f < 2^k, ∀ h < S, mem (base+(c*2^k+f)*S+h) = inp c h f) :
    FwhtSem base k S N inp 0 mem := by
  intro c hc f hf hh hhS
  rw [h c hc f hf hh hhS]
  simp only [pow_zero,Nat.div_one,Nat.mod_one]
  rw [wbvN_zero _ _ _ (by omega)]

/-- One stage: the pair formulas of `walshButterflyStage_meets` give the next semantics. -/
theorem fwhtSem_step {base k S N s : ℕ} {inp : ℕ → ℕ → ℕ → ℤ} {mem out : ℕ → ℤ} (hs : s < k)
    (hS : 0 < S) (h : FwhtSem base k S N inp s mem)
    (pairs : ∀ b < N*2^(k-s-1), ∀ j < 2^s*S,
      out (base+b*(2*(2^s*S))+j) = mem (base+b*(2*(2^s*S))+j)+mem (base+b*(2*(2^s*S))+2^s*S+j) ∧
      out (base+b*(2*(2^s*S))+2^s*S+j) =
        mem (base+b*(2*(2^s*S))+j)-mem (base+b*(2*(2^s*S))+2^s*S+j)) :
    FwhtSem base k S N inp (s+1) out := by
  intro c hc f hf hh hhS
  have hk : 2^k = 2^(s+1)*2^(k-s-1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2^s := by positivity
  have hq : f/2^(s+1) < 2^(k-s-1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [mul_comm]; exact hk ▸ hf
  set q := f/2^(s+1) with hqdef
  set r := f%2^(s+1) with hrdef
  have hfqr : f = q*2^(s+1)+r := by rw [hqdef,hrdef]; exact (Nat.div_add_mod' f _).symm
  have hr2 : r < 2^(s+1) := Nat.mod_lt _ (by positivity)
  have h2s : 2^(s+1) = 2*2^s := by rw [pow_succ]; ring
  set W := 2^s*S with hW
  set b := c*2^(k-s-1)+q with hb
  have hbN : b < N*2^(k-s-1) := by
    have : (c+1)*2^(k-s-1) ≤ N*2^(k-s-1) := Nat.mul_le_mul_right _ hc
    nlinarith
  have hdm : ∀ a t : ℕ, (a*2^s+t)/2^s = a+t/2^s ∧ (a*2^s+t)%2^s = t%2^s := fun a t =>
    ⟨by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.add_comm],by rw [Nat.add_comm,Nat.add_mul_mod_self_right]⟩
  have hmem : ∀ f' < 2^k, mem (base+(c*2^k+f')*S+hh) = wbvN s (inp c hh) (f'/2^s) (f'%2^s) :=
    fun f' hf' => h c hc f' hf' hh hhS
  have hfr : f = (2*q)*2^s+r := by rw [hfqr,h2s]; ring
  have hlt : ∀ t < 2^s, q*2^(s+1)+t+2^s < 2^k := by
    intro t ht
    have : (q+1)*2^(s+1) ≤ 2^(k-s-1)*2^(s+1) := Nat.mul_le_mul_right _ hq
    rw [hk]; nlinarith
  have hP := pairs b hbN
  by_cases hlo : r < 2^s
  · have hj : r*S+hh < W := by
      have : (r+1)*S ≤ 2^s*S := Nat.mul_le_mul_right _ hlo
      nlinarith
    obtain ⟨p1,-⟩ := hP (r*S+hh) hj
    have eL : base+(c*2^k+f)*S+hh = base+b*(2*W)+(r*S+hh) := by
      rw [hfqr,hk]; simp only [hb,hW,h2s]; ring
    have eR : base+(c*2^k+(f+2^s))*S+hh = base+b*(2*W)+W+(r*S+hh) := by
      rw [hfqr,hk]; simp only [hb,hW,h2s]; ring
    have hfR : f+2^s < 2^k := by rw [hfqr]; exact hlt r hlo
    have vL := hmem f hf
    have vR := hmem (f+2^s) hfR
    rw [eL] at vL
    rw [eR] at vR
    have hfs : f = (2*q)*2^s+r := hfr
    have d1 := hdm (2*q) r
    have d2 := hdm (2*q+1) r
    rw [show f+2^s = (2*q+1)*2^s+r by rw [hfs]; ring,d2.1,d2.2] at vR
    rw [hfs,d1.1,d1.2] at vL
    rw [Nat.div_eq_of_lt hlo,Nat.mod_eq_of_lt hlo] at vL vR
    simp only [Nat.add_zero] at vL vR
    have hstep := wbvN_step_low s (inp c hh) q r hlo
    rw [hstep,← vL,← vR]
    have := p1
    rw [show base+(c*2^k+f)*S+hh = base+b*(2*W)+(r*S+hh) from eL]
    simpa [add_assoc] using this
  · obtain ⟨t,ht⟩ : ∃ t, r = t+2^s := ⟨r-2^s, by omega⟩
    have htl : t < 2^s := by omega
    have hj : t*S+hh < W := by
      have : (t+1)*S ≤ 2^s*S := Nat.mul_le_mul_right _ htl
      nlinarith
    obtain ⟨-,p2⟩ := hP (t*S+hh) hj
    have eR : base+(c*2^k+f)*S+hh = base+b*(2*W)+W+(t*S+hh) := by
      rw [hfqr,hk,ht]; simp only [hb,hW,h2s]; ring
    have eL : base+(c*2^k+(q*2^(s+1)+t))*S+hh = base+b*(2*W)+(t*S+hh) := by
      rw [hk]; simp only [hb,hW,h2s]; ring
    have hfL : q*2^(s+1)+t < 2^k := by have := hlt t htl; omega
    have vL := hmem (q*2^(s+1)+t) hfL
    have vR := hmem f hf
    rw [eL] at vL
    rw [eR] at vR
    have d1 := hdm (2*q) t
    have d2 := hdm (2*q+1) t
    rw [show q*2^(s+1)+t = (2*q)*2^s+t by rw [h2s]; ring,d1.1,d1.2] at vL
    rw [show f = (2*q+1)*2^s+t by rw [hfqr,ht,h2s]; ring,d2.1,d2.2] at vR
    rw [Nat.div_eq_of_lt htl,Nat.mod_eq_of_lt htl] at vL vR
    simp only [Nat.add_zero] at vL vR
    have hstep := wbvN_step_high s (inp c hh) q t htl
    rw [ht,hstep,← vL,← vR,eR]
    simpa [add_assoc] using p2

/-- One stage over `blocks` blocks of `2*width` words: pairs, doubled bound, frame. -/
theorem strideStage_meets
    {lim : Limits} {P : Program} {d entry pBlock base width blocks Bd : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth) (hw : 0 < width) (hbs : 0 < blocks)
    (hregion : base+blocks*(2*width) ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*Bd ≤ lim.word)
    (hinput : ∀ i < blocks*(2*width), |μ (base+i)| ≤ (Bd : ℤ)) :
    Meets lim P entry d [base,width,blocks] μ (walshButterflyStageTime width blocks) (fun _ mem =>
      (∀ b < blocks, ∀ j < width,
        mem (base+b*(2*width)+j) = μ (base+b*(2*width)+j)+μ (base+b*(2*width)+width+j) ∧
        mem (base+b*(2*width)+width+j) = μ (base+b*(2*width)+j)-μ (base+b*(2*width)+width+j)) ∧
      (∀ i < blocks*(2*width), |mem (base+i)| ≤ ((2*Bd : ℕ) : ℤ)) ∧
      SameOutside μ mem base (blocks*(2*width))) := by
  have hfit : ((2*width : ℕ) : ℤ) ≤ lim.word ∧ (blocks : ℤ) ≤ lim.word := by
    have h1 : 2*width ≤ blocks*(2*width) := Nat.le_mul_of_pos_left _ hbs
    have h2 : blocks ≤ blocks*(2*width) := Nat.le_mul_of_pos_right _ (by positivity)
    have : ((blocks*(2*width) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (le_trans (Nat.le_add_left _ base) hregion)) hspace
    exact ⟨by omega, by omega⟩
  have hLeft (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) : b*(2*width)+j < blocks*(2*width) := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hRight (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) :
      b*(2*width)+width+j < blocks*(2*width) := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have h := walshButterflyStage_meets (fun b j => μ (base+b*(2*width)+j))
    (fun b j => μ (base+b*(2*width)+width+j)) Bd he hb hdepth hregion hspace hfit hword
    (fun b hb j hj => ⟨rfl, by simpa only [Nat.add_assoc] using hinput _ (hLeft b hb j hj)⟩)
    (fun b hb j hj => ⟨rfl, by simpa only [Nat.add_assoc] using hinput _ (hRight b hb j hj)⟩)
  refine h.mono le_rfl fun _ mem ⟨hvals,hframe⟩ => ⟨hvals, ?_, hframe⟩
  intro i hi'
  obtain ⟨b,hb,j,hj,ha | ha⟩ := walshStageIndex hw hi'
  all_goals
    have hl : |μ (base+b*(2*width)+j)| ≤ (Bd : ℤ) := by
      simpa only [Nat.add_assoc] using hinput _ (hLeft b hb j hj)
    have hr : |μ (base+b*(2*width)+width+j)| ≤ (Bd : ℤ) := by
      simpa only [Nat.add_assoc] using hinput _ (hRight b hb j hj)
    rw [ha, ← Nat.add_assoc]
    push_cast
  · rw [(hvals b hb j hj).1]
    have := abs_add_le (μ (base+b*(2*width)+j)) (μ (base+b*(2*width)+width+j))
    omega
  · rw [← Nat.add_assoc, (hvals b hb j hj).2]
    have := abs_sub (μ (base+b*(2*width)+j)) (μ (base+b*(2*width)+width+j))
    omega

/-- The frequency-free input of the table `v` at block `c`, middle code `hidx`, position `n`. -/
def l2wbvInp (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (c hidx n : ℕ) : ℤ :=
  if hn : n < 2^k then
    v (c/2^k) ((walshWordIndex k).symm ⟨c%2^k,Nat.mod_lt _ (by positivity)⟩)
      ((walshWordIndex k).symm ⟨n,hn⟩)
      ((walshWordIndex M).symm ⟨hidx%2^M,Nat.mod_lt _ (by positivity)⟩,
        (walshWordIndex M).symm ⟨hidx/2^M%2^M,Nat.mod_lt _ (by positivity)⟩)
  else 0

theorem l2wbvInp_idx (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (ρ : ℕ) (nb a : Fin k → Bool) (h : FoldMiddle M) :
    l2wbvInp M k v (ρ*2^k+(walshWordIndex k nb).val) ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)
      (walshWordIndex k a).val = v ρ nb a h := by
  have hnb := (walshWordIndex k nb).isLt
  have h1 := (walshWordIndex M h.1).isLt
  have h2 := (walshWordIndex M h.2).isLt
  unfold l2wbvInp
  rw [dif_pos (walshWordIndex k a).isLt]
  have e1 : (ρ*2^k+(walshWordIndex k nb).val)/2^k = ρ := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hnb]; simp
  have e2 : (ρ*2^k+(walshWordIndex k nb).val)%2^k = (walshWordIndex k nb).val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hnb]
  have e3 : ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)%2^M = (walshWordIndex M h.1).val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]
  have e4 : ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val)/2^M%2^M = (walshWordIndex M h.2).val := by
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h1,Nat.zero_add,Nat.mod_eq_of_lt h2]
  simp only [e1,e2,e3,e4]
  have : ∀ (n : ℕ) (b : Fin n → Bool) (hb : (walshWordIndex n b).val < 2^n),
      (walshWordIndex n).symm ⟨(walshWordIndex n b).val,hb⟩ = b := fun n b hb => by
    exact (Equiv.symm_apply_eq _).mpr (Fin.ext rfl)
  rw [this k nb,this k a,this M h.1,this M h.2]

/-- The final block value is the Walsh sum. -/
theorem l2wbvInp_final (M k : ℕ) (v : ℕ → (Fin k → Bool) → (Fin k → Bool) → FoldMiddle M → ℤ)
    (c hidx : ℕ) (fq : Fin k → Bool) :
    wbvN k (l2wbvInp M k v c hidx) 0 (walshWordIndex k fq).val =
      ∑ a : Fin k → Bool, binaryWalsh a fq * l2wbvInp M k v c hidx (walshWordIndex k a).val := by
  unfold wbvN
  rw [dif_pos (walshWordIndex k fq).isLt]
  unfold walshBlockValue walshAddressValue
  have := walshButterfly_get k (fun x => l2wbvInp M k v c hidx (0*2^k+(walshWordIndex k x).val)) fq
  simpa using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: the math parts of the raw table

`frontierL2WBV_rawKey_done`: the key's cell words are naturals and its copy word is below
`4^M·sh`. `frontierL2WBV_rawPoly_done`: `16^(M+k)` is polynomial.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBV_rawKey_done : stub_pi% @frontierL2WBV_rawKey.stmt := by
  intro ps lim x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D h i hi
  obtain ⟨-,-,hOut,-,-,hDir,hs,-⟩ := h
  obtain ⟨m',dk',rk',hS',-,-,-,-,-,-,-,-,-,hKeys,-⟩ := hDir
  have a := hS' 1 (by simp); have b := hs 1 (by simp)
  have c := hS' 2 (by simp); have d := hs 2 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b c d
  have e1 : m' = m := by exact_mod_cast a.symm.trans b
  have e2 : dk' = dk := by exact_mod_cast c.symm.trans d
  subst e1 e2
  obtain ⟨jw,vw,hvw,hseg⟩ := hKeys i hi
  have hlen : (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]).length = 15 := by
    simp [l2wbColKey,l2wGroupWords]
  have hw : ∀ t (ht : t < 15), mem (dk'+15*i+t) =
      (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])[t]'(by omega) := fun t ht =>
    hseg t (by omega)
  refine ⟨?_,?_⟩
  · intro t ht
    rw [hw t ht]
    interval_cases t <;> simp [l2wbColKey,l2wGroupWords] <;> first | exact ⟨_,rfl⟩ | (split <;> [exact ⟨1,by simp⟩; exact ⟨0,by simp⟩])
  · rcases hOut with ⟨-,hD⟩|⟨hne,hW,hG⟩
    · subst hD; exact jw.elim0
    · obtain ⟨-,h2,hshape,-⟩ := hG
      have hr := (hshape jw).2.1
      obtain ⟨ρ,s,-,-,-,hc⟩ := h2 ⟨jw,⟨0,hr⟩,⟨vw,hvw⟩⟩
      have hcol : D[jw].cols[vw] = ρ.col := hc
      refine ⟨(D[jw].cols[vw]).2.1,?_,?_⟩
      · rw [hw 11 (by omega)]
        simp only [l2wbColKey,l2wGroupWords]
        have hv' : vw < D[jw.val].cols.length := hvw
        simp [List.getElem?_eq_getElem hv']
      · rw [hcol]
        have h1 : ρ.1.1 % l2Copies x hp plan < l2Copies x hp plan := ρ.mod_lt
        have h2 : l2Copies x hp plan ≤ 4^mid x hp*(plan.shiftsL.length*plan.shiftsR.length) := by
          unfold l2Copies selectorLowChannelCardPrefix
          rw [l2wc_sites]
          exact Nat.mul_le_mul_right _ (l2wb_channelCount_le (mid x hp))
        exact lt_of_lt_of_le h1 h2

theorem rawPoly_ceil_ge (M : ℕ) : M ≤ ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ := by
  have h0 : ((M : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((M : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  exact (Nat.cast_le (α := ℝ)).mp (h0.trans (Nat.le_ceil _))

theorem frontierL2WBV_rawPoly_done : stub_pi% @frontierL2WBV_rawPoly.stmt := by
  refine ⟨48,22,fun x hp => ?_⟩
  have hpb : polyBound (48) 22 (foldedScratchOracleTask.pars x) =
      2^(48)*((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^22 := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  set M := mid x hp with hM
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have e1 : (x.s+1)*(x.p+1) ≤ P := by
      rw [hP,mul_one]
      calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hC := l2wb_ceil_le M
  have hk : M+outer x hp ≤ 11*M+1 := by
    have e : outer x hp = ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M := rfl
    have hge := rawPoly_ceil_ge M
    omega
  clear_value P M
  calc 16^(M+outer x hp) ≤ 16^(11*M+1) := Nat.pow_le_pow_right (by norm_num) hk
    _ = 16*(4^M)^22 := by
        rw [pow_succ, pow_mul, ← pow_mul 4 M 22, mul_comm M 22, pow_mul, mul_comm]
        norm_num
    _ ≤ 16*(4*P)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4P _)
    _ ≤ 2^(48)*P^22 := by
        exact le_of_eq (by ring)

end

end Frontier
end APSPResearch


end
