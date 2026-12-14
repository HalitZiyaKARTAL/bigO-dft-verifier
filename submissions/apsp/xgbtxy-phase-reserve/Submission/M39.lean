module

public import Submission.M32
public import Submission.M34
public import Submission.M35
public import Submission.M46
public import Submission.M47
public import Submission.M55

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# The filtering host: small procedures

* `div(a, b) = ⌊a/b⌋` and `pow2(e) = 2^e`, by counting up.
* `aggr(cnt, act, dst, N, m)`: `dst[g] := Σ_{j<m} act[j N + g] · cnt[j N + g]` for `g < N`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Filter2

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Helpers for expressions -/

theorem gives_load {σ : State} {a : Expr} {b : ℕ} {z : ℤ} (ha : a.Gives lim σ (b : ℤ))
    (hb : b < lim.space) (hz : σ.mem b = z) : (M a).Gives lim σ z := by
  refine ⟨⟨ha.1, ?_⟩, ?_⟩
  · rw [ha.2]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · simp only [Expr.val, ha.2, Int.toNat_natCast, hz]

theorem gives_op {σ : State} {o : Op} {a b : Expr} {za zb : ℤ} (ha : a.Gives lim σ za)
    (hb : b.Gives lim σ zb) (hw : |o.eval za zb| ≤ lim.word) :
    (Expr.op o a b).Gives lim σ (o.eval za zb) := by
  refine ⟨⟨ha.1, hb.1, ?_⟩, ?_⟩
  · rw [ha.2, hb.2]; exact hw
  · simp only [Expr.val, ha.2, hb.2]

theorem gives_var (σ : State) (x : ℕ) : (v x).Gives lim σ (σ.loc x) := ⟨trivial, rfl⟩

theorem gives_const (σ : State) {c : ℕ} (hc : (c : ℤ) ≤ lim.word) : (k c).Gives lim σ c :=
  ⟨hc, rfl⟩

theorem gives_of_eq {σ : State} {e : Expr} {z z' : ℤ} (h : e.Gives lim σ z) (he : z = z') :
    e.Gives lim σ z' := he ▸ h

/-! ## Division and powers of two, by counting up -/

/-- div(a, b).  Locals: 0 a, 1 b, 2 the candidate q, 3 the multiple (q + 1) b. -/
def divBody : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (v 1) ;;
  .while (v 3 ≤' v 0) (
    .set 3 (v 3 +' v 1) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-- The time of div. -/
def tDiv (a b : ℕ) : ℕ := 14 * (a / b) + 12

/-- **div** returns `⌊a/b⌋`, for `b ≥ 1`. -/
theorem div_meets {μ : ℕ → ℤ} {q a b : ℕ} (hP : P[q]? = some divBody) (hb : 1 ≤ b)
    (hword : ((a + b + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [a, b] μ (tDiv a b) fun r μ' => r = (a / b : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have test : ∀ i, (i + 1) * b ≤ a ↔ i < a / b := fun i => by
    rw [← Nat.le_div_iff_mul_le hb]; omega
  have hle : a / b * b ≤ a := Nat.div_mul_le_self a b
  unfold tDiv
  generalize a / b = Q at test hle
  push_cast at hword
  light_set (0 : ℕ)
  light_set b
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [a, b, i, ((i + 1) * b : ℕ)], μ⟩) Q
    (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt := (test i).2 hi
    have hle' : i ≤ (i + 1) * b := by nlinarith
    rw [show (i + 1 + 1) * b = (i + 1) * b + b by ring]
    generalize (i + 1) * b = w at hlt hle'
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hnot : ¬ (Q + 1) * b ≤ a := fun h => absurd ((test Q).1 h) (lt_irrefl Q)
    have hQ : Q ≤ a := le_trans (Nat.le_mul_of_pos_right Q hb) hle
    generalize (Q + 1) * b = w at hnot
    exact ⟨by light_side, by light_side, Ends.setTo Q (by simp)⟩

/-- pow2(e).  Locals: 0 e, 1 the counter i, 2 the power 2^i. -/
def pow2Body : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 1) ;;
  .while (v 1 <' v 0) (
    .set 2 (v 2 +' v 2) ;;
    .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 2)

/-- The time of pow2. -/
def tPow2 (e : ℕ) : ℕ := 12 * e + 12

/-- **pow2** returns `2^e`. -/
theorem pow2_meets {μ : ℕ → ℤ} {q e : ℕ} (hP : P[q]? = some pow2Body)
    (hword : ((2 ^ e + e + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [e] μ (tPow2 e) fun r μ' => r = (2 ^ e : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  unfold tPow2
  push_cast at hword
  have h0 : (0 : ℤ) ≤ 2 ^ e := by positivity
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [e, i, (2 ^ i : ℕ)], μ⟩) e
    (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hpow : 2 ^ (i + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hi
    have hpowZ : ((2 ^ (i + 1) : ℕ) : ℤ) ≤ 2 ^ e := by exact_mod_cast hpow
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring] at hpowZ ⊢
    generalize 2 ^ i = w at hpowZ
    push_cast at hpowZ
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    exact ⟨by light_side, by light_side, Ends.setTo (2 ^ e : ℕ) (by simp)⟩

/-! ## Aggregation -/

/-- The inner loop of aggr.  Locals: 0 cnt, 1 act, 2 dst, 3 N, 4 m, 5 g, 6 acc, 7 j. -/
def aggrInner : Stmt :=
  Stmt.for 7 (v 4) (.set 6 (v 6 +' M (v 1 +' v 7 *' v 3 +' v 5) *' M (v 0 +' v 7 *' v 3 +' v 5)))

/-- aggr(cnt, act, dst, N, m): `dst[g] := Σ_{j<m} act[j N + g] · cnt[j N + g]` for `g < N`. -/
def aggrBody : Stmt :=
  Stmt.for 5 (v 3) (.set 6 (k 0) ;; aggrInner ;; .store (v 2 +' v 5) (v 6)) ;;
  .set 0 (k 0)

/-- The sum over the first `j` blocks of the counts of the active candidates of the group `g`. -/
def aggrSum (N g : ℕ) (A : ℕ → Bool) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ j' ∈ Finset.range j, if A (j' * N + g) then c (j' * N + g) else 0

theorem aggrSum_succ (N g : ℕ) (A : ℕ → Bool) (c : ℕ → ℕ) (j : ℕ) :
    ((aggrSum N g A c (j + 1) : ℕ) : ℤ) =
      (aggrSum N g A c j : ℤ) + bitB (A (j * N + g)) * (c (j * N + g) : ℤ) := by
  unfold aggrSum
  rw [Finset.sum_range_succ]
  cases A (j * N + g) <;> simp

theorem aggrSum_le (N g : ℕ) (A : ℕ → Bool) {c : ℕ → ℕ} {cmax : ℕ} (j : ℕ)
    (hc : ∀ j' < j, c (j' * N + g) ≤ cmax) : aggrSum N g A c j ≤ j * cmax := by
  unfold aggrSum
  calc _ ≤ ∑ j' ∈ Finset.range j, cmax := Finset.sum_le_sum fun j' hj' => by
        split_ifs
        · exact hc j' (Finset.mem_range.1 hj')
        · exact Nat.zero_le _
    _ = j * cmax := by simp

theorem toNat_lin (a j N g : ℕ) : ((a : ℤ) + (j : ℤ) * (N : ℤ) + (g : ℤ)).toNat = a + (j * N + g) := by
  rw [show (a : ℤ) + (j : ℤ) * (N : ℤ) + (g : ℤ) = ((a + (j * N + g) : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

/-- The time of aggr. -/
def tAggr (N m : ℕ) : ℕ := N * (30 * m + 30) + 10

theorem aggrInner_spec {ν : ℕ → ℤ} {cnt act dst N m g cmax : ℕ} {A : ℕ → Bool} {c : ℕ → ℕ}
    (hact : ∀ j < m, ν (act + (j * N + g)) = bitB (A (j * N + g)))
    (hcnt : ∀ j < m, ν (cnt + (j * N + g)) = (c (j * N + g) : ℤ))
    (hc : ∀ j < m, c (j * N + g) ≤ cmax) (hg : g < N)
    (hsa : act + m * N ≤ lim.space) (hsc : cnt + m * N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : ((m * cmax + m + 1 : ℕ) : ℤ) ≤ lim.word)
    (a7 : ℤ) :
    Ends lim P d aggrInner ⟨frame [cnt, act, dst, N, m, g, 0, a7], ν⟩ (28 * m + 6)
      (· = ⟨frame [cnt, act, dst, N, m, g, (aggrSum N g A c m : ℕ), m], ν⟩) := by
  push_cast at hword
  have hmc : (0 : ℤ) ≤ (m : ℤ) * cmax := by positivity
  refine Ends.for (fun j σ => σ = ⟨frame [cnt, act, dst, N, m, g, (aggrSum N g A c j : ℕ), j], ν⟩)
    m 20 ?start ?round ?done ?bound (by omega) (by simp; omega)
  case start => simp [update_frame_setLocal, aggrSum]
  case bound =>
    rintro j _ - - rfl
    simp
  case done =>
    rintro _ - rfl
    rfl
  case round =>
    rintro j _ hj - rfl
    have hjN : j * N + N ≤ m * N := by
      have := Nat.mul_le_mul_right N (show j + 1 ≤ m by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hsum := aggrSum_le N g A (j := j + 1) (cmax := cmax) fun j' hj' => hc j' (by omega)
    have hsucc := aggrSum_succ N g A c j
    have hcj := hc j hj
    have hb0 := bitB_nonneg (A (j * N + g))
    have hb1 := bitB_le_one (A (j * N + g))
    have hprod0 : 0 ≤ bitB (A (j * N + g)) * (c (j * N + g) : ℤ) := by positivity
    have hprod1 : bitB (A (j * N + g)) * (c (j * N + g) : ℤ) ≤ cmax := by
      calc bitB (A (j * N + g)) * (c (j * N + g) : ℤ) ≤ 1 * (c (j * N + g) : ℤ) :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
        _ ≤ cmax := by simpa using hcj
    have hsumZ : ((aggrSum N g A c (j + 1) : ℕ) : ℤ) ≤ ((j + 1) * cmax : ℕ) := by exact_mod_cast hsum
    have hjm : ((j + 1) * cmax : ℕ) ≤ m * cmax := Nat.mul_le_mul_right _ hj
    have hjmZ : (((j + 1) * cmax : ℕ) : ℤ) ≤ ((m * cmax : ℕ) : ℤ) := by exact_mod_cast hjm
    push_cast at hjmZ
    have hA := hact j hj
    have hC := hcnt j hj
    refine Ends.setTo (aggrSum N g A c (j + 1) : ℕ) ?_ ?_ (by light_time)
    · refine ⟨by simp, ?_⟩
      simp [update_frame_setLocal]
    · have ga : (v 1 +' v 7 *' v 3 +' v 5).Gives lim
          ⟨frame [cnt, act, dst, N, m, g, (aggrSum N g A c j : ℕ), j], ν⟩ ((act + (j * N + g) : ℕ) : ℤ) := by
        light_side
      have gc : (v 0 +' v 7 *' v 3 +' v 5).Gives lim
          ⟨frame [cnt, act, dst, N, m, g, (aggrSum N g A c j : ℕ), j], ν⟩ ((cnt + (j * N + g) : ℕ) : ℤ) := by
        light_side
      refine gives_of_eq (gives_op (gives_var _ 6) (gives_op (gives_load ga (by omega) hA)
        (gives_load gc (by omega) hC) ?_) ?_) ?_
      · simp only [Op.eval]
        rw [abs_le]
        constructor <;> omega
      · simp only [Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
        rw [abs_le]
        constructor <;> omega
      · simp only [Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
        rw [hsucc]

/-- **aggr(cnt, act, dst, N, m)** writes, for every group `g < N`, the sum of the counts of its
active candidates to `dst + g`, and changes no other cell. -/
theorem aggr_meets {μ : ℕ → ℤ} {p cnt act dst N m cmax : ℕ} {A : ℕ → Bool} {c : ℕ → ℕ}
    (hP : P[p]? = some aggrBody)
    (hact : Arr μ act (m * N) fun i => bitB (A i)) (hcnt : Arr μ cnt (m * N) fun i => (c i : ℤ))
    (hc : ∀ i < m * N, c i ≤ cmax)
    (hsa : act + m * N ≤ lim.space) (hsc : cnt + m * N ≤ lim.space) (hsd : dst + N ≤ lim.space)
    (hda : Apart dst N act (m * N)) (hdc : Apart dst N cnt (m * N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : ((m * cmax + m + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [cnt, act, dst, N, m] μ (tAggr N m) fun _ μ' =>
      Arr μ' dst N (fun g => (aggrSum N g A c m : ℤ)) ∧ SameOutside μ μ' dst N := by
  refine .of_body hP ?_
  have hmc : (0 : ℤ) ≤ ((m * cmax : ℕ) : ℤ) := by positivity
  have hm1 : (m : ℤ) ≤ lim.word := by push_cast at hword hmc ⊢; omega
  unfold aggrBody tAggr
  refine Ends.next _ (Ends.for (fun g σ => ∃ a6 a7 : ℤ,
      σ = ⟨frame [cnt, act, dst, N, m, g, a6, a7],
        wrote μ dst (fun g => (aggrSum N g A c m : ℤ)) g⟩) N (28 * m + 13)
    ?start ?round ?done ?bound (by omega) le_rfl) (by light_time)
  case start =>
    refine ⟨0, 0, ?_⟩
    rw [wrote_zero]
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(cnt : ℤ), act, dst, N, m, 0] 2).symm
  case bound =>
    rintro g _ - - ⟨a6, a7, rfl⟩
    simp
  case done =>
    rintro _ - ⟨a6, a7, rfl⟩
    refine Ends.setTo 0 ⟨fun g hg => wrote_done (μ := μ) (dst := dst)
        (f := fun g => (aggrSum N g A c m : ℤ)) hg,
      sameOutside_wrote (μ := μ) (dst := dst) (f := fun g => (aggrSum N g A c m : ℤ)) le_rfl⟩
      (by light_side) (by light_time)
  case round =>
    rintro g _ hg - ⟨a6, a7, rfl⟩
    have hν : ∀ i < m * N, ∀ base, (base = act ∨ base = cnt) →
        wrote μ dst (fun g => (aggrSum N g A c m : ℤ)) g (base + i) = μ (base + i) := by
      intro i hi base hb
      refine wrote_rest ?_
      rcases hb with rfl | rfl <;> omega
    have hjN : ∀ j < m, j * N + g < m * N := fun j hj => by
      have := Nat.mul_le_mul_right N (show j + 1 ≤ m by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    light_set (0 : ℕ)
    light_piece (aggrInner_spec (A := A) (c := c) (cmax := cmax)
      (fun j hj => (hν _ (hjN j hj) act (Or.inl rfl)).trans (hact _ (hjN j hj)))
      (fun j hj => (hν _ (hjN j hj) cnt (Or.inr rfl)).trans (hcnt _ (hjN j hj)))
      (fun j hj => hc _ (hjN j hj)) hg hsa hsc hw hword a7) with _ rfl
    light_store (dst + g) ((aggrSum N g A c m : ℕ) : ℤ)
    refine ⟨by simp, (aggrSum N g A c m : ℤ), m, ?_⟩
    simp only [update_frame_setLocal, setLocal, Nat.cast_add, Nat.cast_one]
    rw [← wrote_succ (f := fun g => (aggrSum N g A c m : ℤ))]

/-! ## Certification -/

/-- The inner loop of cert: the test of the group `g` against every prime of the pool.
Locals: 0 ua, 1 gt, 2 done, 3 N, 4 Q, 5 h, 6 g, 7 flag, 8 t. -/
def certInner : Stmt :=
  Stmt.for 8 (v 4) (.ite (v 4 *' M (v 1 +' v 8 *' v 3 +' v 6) <' v 5 *' M (v 0 +' v 6) +' k 1)
    (.set 7 (k 0)) .skip)

/-- cert(ua, gt, done, N, Q, h): every group `g < N` that is not done is certified, `done[g] := 1`,
if `h · ua[g] < Q · gt[t N + g]` for every `t < Q`. -/
def certBody : Stmt :=
  Stmt.for 6 (v 3) (.ite (M (v 2 +' v 6) =' k 0)
    (.set 7 (k 1) ;; certInner ;; .store (v 2 +' v 6) (v 7)) .skip) ;;
  .set 0 (k 0)

/-- The time of cert. -/
def tCert (N Q : ℕ) : ℕ := N * (30 * Q + 30) + 10

/-- One more cell is written, with the value that it holds already. -/
theorem wrote_succ_of_eq {μ : ℕ → ℤ} {dst j : ℕ} {f : ℕ → ℤ} (h : μ (dst + j) = f j) :
    wrote μ dst f (j + 1) = wrote μ dst f j := by
  rw [← wrote_succ]
  funext a
  by_cases ha : a = dst + j
  · subst ha
    rw [Function.update_self, wrote_rest (by omega), h]
  · rw [Function.update_of_ne ha]

theorem certInner_spec {ν : ℕ → ℤ} {ua gt done N Q h g Uv vmax : ℕ} {Gv : ℕ → ℕ}
    (hU : ν (ua + g) = Uv) (hG : ∀ t < Q, ν (gt + (t * N + g)) = Gv t)
    (hUb : Uv ≤ vmax) (hGb : ∀ t < Q, Gv t ≤ vmax) (hg : g < N)
    (hsu : ua + N ≤ lim.space) (hsg : gt + Q * N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (((Q + h + 1) * (vmax + 1) : ℕ) : ℤ) ≤ lim.word)
    (a8 : ℤ) :
    Ends lim P d certInner ⟨frame [ua, gt, done, N, Q, h, g, 1, a8], ν⟩ (30 * Q + 6)
      (· = ⟨frame [ua, gt, done, N, Q, h, g, bitB (decide (∀ t < Q, h * Uv < Q * Gv t)), Q], ν⟩) := by
  have hb1 : (Q + h + 1) * (vmax + 1) = Q * vmax + h * vmax + Q + h + vmax + 1 := by ring
  have hQv : Q * Uv ≤ Q * vmax := Nat.mul_le_mul_left _ hUb
  have hhv : h * Uv ≤ h * vmax := Nat.mul_le_mul_left _ hUb
  rw [hb1] at hword
  push_cast at hword
  have hQv0 : (0 : ℤ) ≤ (Q : ℤ) * vmax := by positivity
  have hhv0 : (0 : ℤ) ≤ (h : ℤ) * vmax := by positivity
  refine Ends.for (fun t σ => σ = ⟨frame [ua, gt, done, N, Q, h, g,
      bitB (decide (∀ t' < t, h * Uv < Q * Gv t')), t], ν⟩)
    Q 22 ?start ?round ?done ?bound (by omega) (by simp; omega)
  case start => simp [update_frame_setLocal]
  case bound =>
    rintro t _ - - rfl
    simp
  case done =>
    rintro _ - rfl
    rfl
  case round =>
    rintro t _ ht - rfl
    have hjN : t * N + N ≤ Q * N := by
      have := Nat.mul_le_mul_right N (show t + 1 ≤ Q by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hGt := hG t ht
    have hGbt := hGb t ht
    have hQG : Q * Gv t ≤ Q * vmax := Nat.mul_le_mul_left _ hGbt
    have haddr : ((gt : ℤ) + (t : ℤ) * (N : ℤ) + (g : ℤ)).toNat = gt + (t * N + g) := toNat_lin _ _ _ _
    have hQGZ : ((Q * Gv t : ℕ) : ℤ) ≤ ((Q * vmax : ℕ) : ℤ) := by exact_mod_cast hQG
    have hhUZ : ((h * Uv : ℕ) : ℤ) ≤ ((h * vmax : ℕ) : ℤ) := by exact_mod_cast hhv
    push_cast at hQGZ hhUZ
    have hsucc : (∀ t' < t + 1, h * Uv < Q * Gv t') ↔ (∀ t' < t, h * Uv < Q * Gv t') ∧ h * Uv < Q * Gv t :=
      ⟨fun H => ⟨fun t' ht' => H t' (by omega), H t (by omega)⟩, fun H t' ht' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
        · exact H.1 t' h'
        · exact H.2⟩
    refine Ends.ite 2 ?_ (fun hc => ?_) (fun hc => ?_) (by light_time)
    · light_side [haddr, hGt, hU]
    · -- the test holds: Q · G ≤ h · U, the group fails
      have hc' : Q * Gv t ≤ h * Uv := by
        have : (Q : ℤ) * (Gv t : ℤ) < (h : ℤ) * (Uv : ℤ) + 1 := by
          simpa [haddr, hGt, hU] using hc
        exact_mod_cast (show (Q : ℤ) * (Gv t) ≤ h * Uv by omega)
      refine Ends.setTo 0 ⟨by simp, ?_⟩ (by light_side) (by light_time)
      have hf : decide (∀ t' < t + 1, h * Uv < Q * Gv t') = false := by
        simp only [decide_eq_false_iff_not, hsucc, not_and]
        intro _; omega
      rw [hf]
      simp [update_frame_setLocal]
    · have hc' : h * Uv < Q * Gv t := by
        have : ¬ (Q : ℤ) * (Gv t : ℤ) < (h : ℤ) * (Uv : ℤ) + 1 := by
          simpa [haddr, hGt, hU] using hc
        exact_mod_cast (show (h : ℤ) * Uv < Q * (Gv t) by omega)
      refine Ends.skip ⟨by simp, ?_⟩
      have hf : decide (∀ t' < t + 1, h * Uv < Q * Gv t') = decide (∀ t' < t, h * Uv < Q * Gv t') := by
        simp only [hsucc, hc', and_true]
      rw [hf]
      simp [update_frame_setLocal]

/-- **cert(ua, gt, done, N, Q, h)** marks as done every group that is certified, and changes no
other cell. -/
theorem cert_meets {μ : ℕ → ℤ} {p ua gt done N Q h vmax : ℕ} {D : ℕ → Bool} {Uv : ℕ → ℕ}
    {Gv : ℕ → ℕ → ℕ} (hP : P[p]? = some certBody)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hU : ∀ g < N, D g = false → μ (ua + g) = Uv g)
    (hG : ∀ t < Q, ∀ g < N, μ (gt + (t * N + g)) = Gv t g)
    (hUb : ∀ g < N, Uv g ≤ vmax) (hGb : ∀ t < Q, ∀ g < N, Gv t g ≤ vmax)
    (hsu : ua + N ≤ lim.space) (hsg : gt + Q * N ≤ lim.space) (hsd : done + N ≤ lim.space)
    (hdu : Apart done N ua N) (hdg : Apart done N gt (Q * N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (((Q + h + 1) * (vmax + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [ua, gt, done, N, Q, h] μ (tCert N Q) fun _ μ' =>
      Arr μ' done N (fun g => bitB (D g || decide (∀ t < Q, h * Uv g < Q * Gv t g))) ∧
        SameOutside μ μ' done N := by
  refine .of_body hP ?_
  have hb1 : (Q + h + 1) * (vmax + 1) = Q * vmax + h * vmax + Q + h + vmax + 1 := by ring
  have hN1 : (N : ℤ) ≤ lim.word := by push_cast at hw; omega
  have hQv0 : (0 : ℤ) ≤ (Q : ℤ) * vmax := by positivity
  have hhv0 : (0 : ℤ) ≤ (h : ℤ) * vmax := by positivity
  have hword' := hword
  rw [hb1] at hword'
  push_cast at hword'
  unfold certBody tCert
  refine Ends.next _ (Ends.for (fun g σ => ∃ a7 a8 : ℤ,
      σ = ⟨frame [ua, gt, done, N, Q, h, g, a7, a8],
        wrote μ done (fun g => bitB (D g || decide (∀ t < Q, h * Uv g < Q * Gv t g))) g⟩)
      N (30 * Q + 20) ?start ?round ?done ?bound (by omega) le_rfl) (by light_time)
  case start =>
    refine ⟨0, 0, ?_⟩
    rw [wrote_zero]
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(ua : ℤ), gt, done, N, Q, h, 0] 2).symm
  case bound =>
    rintro g _ - - ⟨a7, a8, rfl⟩
    simp
  case done =>
    rintro _ - ⟨a7, a8, rfl⟩
    refine Ends.setTo 0 ⟨fun g hg => wrote_done (μ := μ) (dst := done)
        (f := fun g => bitB (D g || decide (∀ t < Q, h * Uv g < Q * Gv t g))) hg,
      sameOutside_wrote (μ := μ) (dst := done)
        (f := fun g => bitB (D g || decide (∀ t < Q, h * Uv g < Q * Gv t g))) le_rfl⟩
      (by light_side) (by light_time)
  case round =>
    rintro g _ hg - ⟨a7, a8, rfl⟩
    set F : ℕ → ℤ := fun g => bitB (D g || decide (∀ t < Q, h * Uv g < Q * Gv t g)) with hF
    have hcell : wrote μ done F g (done + g) = bitB (D g) := by
      rw [wrote_rest (by omega)]
      exact hdone g hg
    have hD0 := bitB_nonneg (D g)
    have hD1 := bitB_le_one (D g)
    refine Ends.ite (30 * Q + 13) (by light_side [hcell]) (fun hc => ?_) (fun hc => ?_)
      (by light_time)
    · -- not done: the test of the group
      have hD : D g = false := bitB_eq_zero.1 (by simpa [hcell] using hc)
      have hUg : wrote μ done F g (ua + g) = Uv g := by
        rw [wrote_rest (by omega)]
        exact hU g hg hD
      have hGg : ∀ t < Q, wrote μ done F g (gt + (t * N + g)) = Gv t g := fun t ht => by
        have : t * N + N ≤ Q * N := by
          have := Nat.mul_le_mul_right N (show t + 1 ≤ Q by omega)
          rwa [Nat.add_mul, Nat.one_mul] at this
        rw [wrote_rest (by omega)]
        exact hG t ht g hg
      light_set (1 : ℕ)
      light_piece (certInner_spec (ν := wrote μ done F g) (Gv := fun t => Gv t g) (vmax := vmax)
        hUg hGg (hUb g hg) (fun t ht => hGb t ht g hg) hg hsu hsg hw hword _) with _ rfl
      have hval : F g = bitB (decide (∀ t < Q, h * Uv g < Q * Gv t g)) := by
        simp [hF, hD]
      have hb0 := bitB_nonneg (decide (∀ t < Q, h * Uv g < Q * Gv t g))
      have hb1 := bitB_le_one (decide (∀ t < Q, h * Uv g < Q * Gv t g))
      light_store (done + g) (F g) using hval
      refine ⟨by simp, bitB (decide (∀ t < Q, h * Uv g < Q * Gv t g)), Q, ?_⟩
      simp only [update_frame_setLocal, setLocal, Nat.cast_add, Nat.cast_one]
      rw [← wrote_succ (f := F)]
    · -- done already
      have hD : D g = true := by
        cases hDg : D g
        · simp [hcell, hDg] at hc
        · rfl
      refine Ends.skip ⟨by simp, a7, a8, ?_⟩
      simp only [update_frame_setLocal, setLocal, Nat.cast_add, Nat.cast_one]
      rw [wrote_succ_of_eq (by rw [hdone g hg]; simp [hF, hD])]

/-! ## The choice of the prime -/

/-- The inner loop of argmin: the remaining mass of the row `t`.
Locals: 0 gt, 1 done, 2 N, 3 Q, 4 t, 5 S, 6 g, 7 best, 8 arg. -/
def argInner : Stmt :=
  Stmt.for 6 (v 2) (.set 5 (v 5 +' (k 1 -' M (v 1 +' v 6)) *' M (v 0 +' v 4 *' v 2 +' v 6)))

/-- argmin(gt, done, N, Q): the first row `t < Q` of least remaining mass
`Σ_{g < N} (1 - done[g]) gt[t N + g]`. -/
def argminBody : Stmt :=
  Stmt.for 4 (v 3) (.set 5 (k 0) ;; argInner ;;
    .ite (v 4 =' k 0) (.set 7 (v 5) ;; .set 8 (v 4))
      (.ite (v 5 <' v 7) (.set 7 (v 5) ;; .set 8 (v 4)) .skip)) ;;
  .set 0 (v 8)

/-- The time of argmin. -/
def tArgmin (N Q : ℕ) : ℕ := Q * (30 * N + 30) + 10

/-- The remaining mass of the first `g` groups in the row `t`. -/
def remSum (D : ℕ → Bool) (Gv : ℕ → ℕ → ℕ) (t g : ℕ) : ℕ :=
  ∑ g' ∈ Finset.range g, if D g' then 0 else Gv t g'

theorem remSum_succ (D : ℕ → Bool) (Gv : ℕ → ℕ → ℕ) (t g : ℕ) :
    ((remSum D Gv t (g + 1) : ℕ) : ℤ) = (remSum D Gv t g : ℤ) + (1 - bitB (D g)) * (Gv t g : ℤ) := by
  unfold remSum
  rw [Finset.sum_range_succ]
  cases D g <;> simp

theorem remSum_le (D : ℕ → Bool) {Gv : ℕ → ℕ → ℕ} {vmax t : ℕ} (g : ℕ)
    (hG : ∀ g' < g, Gv t g' ≤ vmax) : remSum D Gv t g ≤ g * vmax := by
  unfold remSum
  calc _ ≤ ∑ g' ∈ Finset.range g, vmax := Finset.sum_le_sum fun g' hg' => by
        split_ifs
        · exact Nat.zero_le _
        · exact hG g' (Finset.mem_range.1 hg')
    _ = g * vmax := by simp

theorem argInner_spec {μ : ℕ → ℤ} {gt done N Q t vmax : ℕ} {D : ℕ → Bool} {Gv : ℕ → ℕ → ℕ}
    (hdone : Arr μ done N fun g => bitB (D g))
    (hG : ∀ g < N, μ (gt + (t * N + g)) = Gv t g) (hGb : ∀ g < N, Gv t g ≤ vmax)
    (hsd : done + N ≤ lim.space) (hsg : gt + t * N + N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : ((N * vmax + N + 1 : ℕ) : ℤ) ≤ lim.word)
    (a6 b7 a8 : ℤ) :
    Ends lim P d argInner ⟨frame [gt, done, N, Q, t, 0, a6, b7, a8], μ⟩ (26 * N + 6)
      (· = ⟨frame [gt, done, N, Q, t, (remSum D Gv t N : ℕ), N, b7, a8], μ⟩) := by
  push_cast at hword
  have hNv : (0 : ℤ) ≤ (N : ℤ) * vmax := by positivity
  refine Ends.for (fun g σ => σ = ⟨frame [gt, done, N, Q, t, (remSum D Gv t g : ℕ), g, b7, a8], μ⟩)
    N 18 ?start ?round ?done ?bound (by omega) (by simp; omega)
  case start => simp [update_frame_setLocal, remSum]
  case bound =>
    rintro g _ - - rfl
    simp
  case done =>
    rintro _ - rfl
    rfl
  case round =>
    rintro g _ hg - rfl
    have hsum := remSum_le D (t := t) (vmax := vmax) (Gv := Gv) (g + 1) fun g' hg' => hGb g' (by omega)
    have hsucc := remSum_succ D Gv t g
    have hGg := hGb g hg
    have hb0 := bitB_nonneg (D g)
    have hb1 := bitB_le_one (D g)
    have hprod0 : 0 ≤ (1 - bitB (D g)) * (Gv t g : ℤ) := by
      apply mul_nonneg <;> [omega; positivity]
    have hprod1 : (1 - bitB (D g)) * (Gv t g : ℤ) ≤ vmax := by
      calc (1 - bitB (D g)) * (Gv t g : ℤ) ≤ 1 * (Gv t g : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ ≤ vmax := by simpa using hGg
    have hsumZ : ((remSum D Gv t (g + 1) : ℕ) : ℤ) ≤ ((g + 1) * vmax : ℕ) := by exact_mod_cast hsum
    have hjm : ((g + 1) * vmax : ℕ) ≤ N * vmax := Nat.mul_le_mul_right _ hg
    have hjmZ : (((g + 1) * vmax : ℕ) : ℤ) ≤ ((N * vmax : ℕ) : ℤ) := by exact_mod_cast hjm
    push_cast at hjmZ
    have hD := hdone g hg
    have hGt := hG g hg
    refine Ends.setTo (remSum D Gv t (g + 1) : ℕ) ?_ ?_ (by light_time)
    · simp [update_frame_setLocal]
    · have ga : (v 1 +' v 6).Gives lim
          ⟨frame [gt, done, N, Q, t, (remSum D Gv t g : ℕ), g, b7, a8], μ⟩ ((done + g : ℕ) : ℤ) := by
        light_side
      have gc : (v 0 +' v 4 *' v 2 +' v 6).Gives lim
          ⟨frame [gt, done, N, Q, t, (remSum D Gv t g : ℕ), g, b7, a8], μ⟩
          ((gt + (t * N + g) : ℕ) : ℤ) := by
        light_side
      have g1 : (k 1).Gives lim ⟨frame [gt, done, N, Q, t, (remSum D Gv t g : ℕ), g, b7, a8], μ⟩
          ((1 : ℕ) : ℤ) := gives_const _ (by push_cast; omega)
      refine gives_of_eq (gives_op (gives_var _ 5) (gives_op (gives_op g1
        (gives_load ga (by omega) hD) ?_) (gives_load gc (by omega) hGt) ?_) ?_) ?_
      · simp only [Op.eval]
        rw [abs_le]
        constructor <;> omega
      · simp only [Op.eval]
        push_cast
        rw [abs_le]
        constructor <;> omega
      · simp only [Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
        push_cast
        rw [abs_le]
        constructor <;> omega
      · simp only [Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
        rw [hsucc]
        push_cast
        ring

/-- **argmin(gt, done, N, Q)** returns a row `t* < Q` of least remaining mass (for `Q ≥ 1`), and
changes no cell. -/
theorem argmin_meets {μ : ℕ → ℤ} {p gt done N Q vmax : ℕ} {D : ℕ → Bool} {Gv : ℕ → ℕ → ℕ}
    (hP : P[p]? = some argminBody)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hG : ∀ t < Q, ∀ g < N, μ (gt + (t * N + g)) = Gv t g)
    (hGb : ∀ t < Q, ∀ g < N, Gv t g ≤ vmax)
    (hsd : done + N ≤ lim.space) (hsg : gt + Q * N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : ((N * vmax + N + Q + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [gt, done, N, Q] μ (tArgmin N Q) fun r μ' => μ' = μ ∧ ∃ ts : ℕ, r = ts ∧
      (0 < Q → ts < Q ∧ ∀ t < Q, remSum D Gv ts N ≤ remSum D Gv t N) := by
  refine .of_body hP ?_
  have hword' : ((N * vmax + N + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hword
  push_cast at hword
  have hNv : (0 : ℤ) ≤ (N : ℤ) * vmax := by positivity
  unfold argminBody tArgmin
  refine Ends.next _ (Ends.for (fun t σ => ∃ (s5 a6 b7 : ℤ) (arg : ℕ),
      σ = ⟨frame [gt, done, N, Q, t, s5, a6, b7, arg], μ⟩ ∧
        (0 < t → b7 = (remSum D Gv arg N : ℤ) ∧ arg < t ∧ ∀ t' < t, remSum D Gv arg N ≤ remSum D Gv t' N))
      Q (26 * N + 20) ?start ?round ?done ?bound (by omega) le_rfl) (by light_time)
  case start =>
    refine ⟨0, 0, 0, 0, ?_, fun h => absurd h (lt_irrefl 0)⟩
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(gt : ℤ), done, N, Q, 0] 4).symm
  case bound =>
    rintro t _ - - ⟨s5, a6, b7, arg, rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨s5, a6, b7, arg, rfl, hinv⟩
    refine Ends.setTo arg ⟨rfl, arg, rfl, fun hQ => ⟨(hinv hQ).2.1, (hinv hQ).2.2⟩⟩
      (by light_side) (by light_time)
  case round =>
    rintro t _ ht - ⟨s5, a6, b7, arg, rfl, hinv⟩
    have htN : t * N + N ≤ Q * N := by
      have := Nat.mul_le_mul_right N (show t + 1 ≤ Q by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have hSt : remSum D Gv t N ≤ N * vmax := remSum_le D N fun g hg => hGb t ht g hg
    have hStZ : ((remSum D Gv t N : ℕ) : ℤ) ≤ ((N * vmax : ℕ) : ℤ) := by exact_mod_cast hSt
    push_cast at hStZ
    light_set (0 : ℕ)
    light_piece (argInner_spec (Q := Q) (D := D) (Gv := Gv) (vmax := vmax) hdone (hG t ht)
      (hGb t ht) hsd (by omega) hw hword' a6 b7 arg) with _ rfl
    light_if h0 h1 : t = 0
    · -- the first row
      subst h0
      light_set (remSum D Gv 0 N : ℕ)
      light_set (0 : ℕ)
      refine ⟨by simp, (remSum D Gv 0 N : ℕ), N, (remSum D Gv 0 N : ℕ), 0, ?_, fun _ => ⟨rfl, by omega, fun t' ht' => ?_⟩⟩
      · simp [update_frame_setLocal]
      · obtain rfl : t' = 0 := by omega
        exact le_rfl
    · obtain ⟨hb7, harg, hmin⟩ := hinv (by omega)
      light_if h2 h3 : remSum D Gv t N < remSum D Gv arg N using hb7
      · light_set (remSum D Gv t N : ℕ)
        light_set t
        refine ⟨by simp, (remSum D Gv t N : ℕ), N, (remSum D Gv t N : ℕ), t, ?_, fun _ => ⟨rfl, by omega, fun t' ht' => ?_⟩⟩
        · simp [update_frame_setLocal]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
          · exact (le_of_lt h2).trans (hmin t' h')
          · exact le_rfl
      · light_skip
        refine ⟨by simp, (remSum D Gv t N : ℕ), N, b7, arg, ?_, fun _ => ⟨hb7, by omega, fun t' ht' => ?_⟩⟩
        · simp [update_frame_setLocal]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
          · exact hmin t' h'
          · omega

/-! ## The end of a round -/

/-- filterAct(act, cnt, L): `act[i] := 0` where `cnt[i] = 0`.  Locals: 0 act, 1 cnt, 2 L, 3 i. -/
def filterActBody : Stmt :=
  Stmt.for 3 (v 2) (.ite (M (v 1 +' v 3) =' k 0) (.store (v 0 +' v 3) (k 0)) .skip) ;;
  .set 0 (k 0)

/-- The time of filterAct. -/
def tFilterAct (L : ℕ) : ℕ := 20 * L + 10

/-- **filterAct(act, cnt, L)** keeps the candidates whose count is positive, and changes no other
cell. -/
theorem filterAct_meets {μ : ℕ → ℤ} {p act cnt L : ℕ} {A : ℕ → Bool} {c : ℕ → ℕ}
    (hP : P[p]? = some filterActBody)
    (hact : Arr μ act L fun i => bitB (A i)) (hcnt : Arr μ cnt L fun i => (c i : ℤ))
    (hsa : act + L ≤ lim.space) (hsc : cnt + L ≤ lim.space) (hac : Apart act L cnt L)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [act, cnt, L] μ (tFilterAct L) fun _ μ' =>
      Arr μ' act L (fun i => bitB (A i && decide (0 < c i))) ∧ SameOutside μ μ' act L := by
  refine .of_body hP ?_
  unfold filterActBody tFilterAct
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = wrote μ act
      (fun i => bitB (A i && decide (0 < c i))) j) L wrote_zero.symm ?round ?done
    (by intros; light_side) (by omega) le_rfl) (by light_time)
  case done =>
    intro μ' hμ'
    subst hμ'
    refine Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := act)
        (f := fun i => bitB (A i && decide (0 < c i))) hi,
      sameOutside_wrote (μ := μ) (dst := act) (f := fun i => bitB (A i && decide (0 < c i))) le_rfl⟩
      (by light_side) (by light_time)
  case round =>
    intro j μ' hj hμ'
    subst hμ'
    have hc := hcnt j hj
    have hcell : wrote μ act (fun i => bitB (A i && decide (0 < c i))) j (cnt + j) = c j := by
      rw [wrote_rest (by omega)]
      exact hc
    refine Ends.ite _ (by light_side [hcell]) (fun h0 => ?_) (fun h0 => ?_) (by light_time)
    · have hz : c j = 0 := by
        have : (c j : ℤ) = 0 := by simpa [hcell] using h0
        exact_mod_cast this
      refine Ends.storeTo (act + j) 0 ⟨by simp, ?_⟩ (by light_side) (by light_time)
      rw [← wrote_succ]
      simp [hz]
    · have hz : 0 < c j := by
        have : (c j : ℤ) ≠ 0 := by simpa [hcell] using h0
        omega
      refine Ends.skip ⟨by simp, ?_⟩
      rw [wrote_succ_of_eq (by rw [hact j hj]; simp [hz])]

/-! ## The pool -/

/-- poolFilter(src, c, R, dst): the entries `≥ R` of the `c` cells from `src` are written, in their
order, to the cells from `dst`; it returns their number.
Locals: 0 src, 1 c, 2 R, 3 dst, 4 i, 5 the number so far. -/
def poolFilterBody : Stmt :=
  Stmt.for 4 (v 1) (.ite (v 2 ≤' M (v 0 +' v 4))
    (.store (v 3 +' v 5) (M (v 0 +' v 4)) ;; .set 5 (v 5 +' k 1)) .skip) ;;
  .set 0 (v 5)

/-- The time of poolFilter. -/
def tPoolFilter (c : ℕ) : ℕ := 30 * c + 10

theorem take_succ_filter (l : List ℕ) (p : ℕ → Bool) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).filter p = (l.take i).filter p ++ (if p l[i] then [l[i]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  congr 1
  by_cases h : p l[i] <;> simp [h]

theorem length_take_filter_le (l : List ℕ) (p : ℕ → Bool) (i : ℕ) :
    ((l.take i).filter p).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- **poolFilter(src, c, R, dst)** writes the entries `≥ R` of the list at `src` to `dst`, returns
their number, and changes no cell outside the `c` cells from `dst`. -/
theorem poolFilter_meets {μ : ℕ → ℤ} {p src c R dst W : ℕ} {l : List ℕ}
    (hP : P[p]? = some poolFilterBody) (hsrc : SegN μ src l) (hlen : l.length = c)
    (hl : ∀ x ∈ l, x < W)
    (hss : src + c ≤ lim.space) (hsd : dst + c ≤ lim.space) (hap : Apart src c dst c)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : ((R + W + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [src, c, R, dst] μ (tPoolFilter c) fun r μ' =>
      r = ((l.filter fun q => decide (R ≤ q)).length : ℤ) ∧
        SegN μ' dst (l.filter fun q => decide (R ≤ q)) ∧ SameOutside μ μ' dst c := by
  refine .of_body hP ?_
  subst hlen
  push_cast at hword
  unfold poolFilterBody tPoolFilter
  refine Ends.next _ (Ends.for (fun i σ => ∃ μ', σ = ⟨frame [src, l.length, R, dst, i,
      (((l.take i).filter fun q => decide (R ≤ q)).length : ℕ)], μ'⟩ ∧
      SegN μ' dst ((l.take i).filter fun q => decide (R ≤ q)) ∧ SameOutside μ μ' dst l.length)
    l.length 21 ?start ?round ?done ?bound (by omega) le_rfl) (by light_time)
  case start =>
    refine ⟨μ, ?_, by simp [SegN], SameOn.refl⟩
    simpa [update_frame_setLocal] using (frame_append_zeros [(src : ℤ), l.length, R, dst, 0] 1).symm
  case bound =>
    rintro i _ - - ⟨μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨μ', rfl, hseg, hsame⟩
    rw [List.take_length] at hseg ⊢
    exact Ends.setTo _ ⟨rfl, hseg, hsame⟩ (by light_side) (by light_time)
  case round =>
    rintro i _ hi - ⟨μ', rfl, hseg, hsame⟩
    have hil : i < l.length := by omega
    have hread : μ' (src + i) = (l[i] : ℤ) := by
      rw [hsame _ (by omega)]
      exact hsrc.getElem hil
    have hW : l[i] < W := hl _ (List.getElem_mem hil)
    have hlenF := length_take_filter_le l (fun q => decide (R ≤ q)) i
    have hstep := take_succ_filter l (fun q => decide (R ≤ q)) hil
    refine Ends.ite 12 (by light_side [hread]) (fun hc => ?_) (fun hc => ?_) (by light_time)
    · have hc' : R ≤ l[i] := by
        have : (R : ℤ) < (l[i] : ℤ) + 1 := by simpa [hread] using hc
        omega
      simp only [hc', decide_true, if_true] at hstep
      refine Ends.storeToThen (dst + ((l.take i).filter fun q => decide (R ≤ q)).length) (l[i] : ℤ)
        ?_ (by light_side [hread]) (by light_time)
      refine Ends.setTo (((l.take i).filter fun q => decide (R ≤ q)).length + 1 : ℕ) ⟨by simp, ?_⟩
        (by light_side) (by light_time)
      refine ⟨Function.update μ' (dst + ((l.take i).filter fun q => decide (R ≤ q)).length)
        (l[i] : ℤ), ?_, ?_, hsame.update (by omega) _⟩
      · simp [update_frame_setLocal, hstep]
      · rw [hstep]
        exact hseg.snoc l[i]
    · have hc' : ¬ R ≤ l[i] := by
        have : ¬ (R : ℤ) < (l[i] : ℤ) + 1 := by simpa [hread] using hc
        omega
      simp only [hc', decide_false] at hstep
      refine Ends.skip ⟨by simp, μ', ?_, ?_, hsame⟩
      · simp [update_frame_setLocal, hstep]
      · rw [hstep]
        simpa using hseg

end Light.Filter2

end
end

section

/-!
# Section 4.4: the steps of the proof of Corollary 26 that hold for all parameters

The proof of Corollary 31 begins: "We repeat the proof of Corollary 26 with L := ⌈cm⌉ and t :=
⌈θm⌉". This file has the parts of the proof of Corollary 26 that mention neither `L = 21m` nor
`t = ⌈m/9⌉`, under the headings of that proof. Both corollaries use them.

* Setting up. The inner dimension is padded to `D = 4^m` with `m = ⌈log_4 D⌉`
  (`Corollary26.setting_up`). This changes no entry of the product (`Corollary26.padding`), and it
  changes the bounds by a constant factor (`padded_le`). The switching order `t = ⌈θm⌉` is
  `switchOf θ m`, and `t ≤ m` (`switchOf_le`).
* Queries. `∑_{d ≤ t} α_d ≤ (9x)^t (1 + 1/x)^m` for every `x ≥ 1/9` (`sum_alpha_le`), and for
  `x = (1-θ)/θ` the right-hand side at `t = θm` is `D^q` (`rpow_mul_pow_eq_D_rpow_qOf`).
* Encodings. Inequality (10), whose left-hand side is `lhs10 L m γ`, bounds the last term of (8) and
  gives the hypothesis `N ≥ √K N₀` of Theorem 30 (`Equation10.last_term`, `Equation10.tile_fits`).
* Conclusion. The expression (8) from a bound on its first term and (10)
  (`dominated_cost8_of_eq_10`).

Bounds "up to a constant" are written with `Dominated`, in the one parameter `m` or in the record
`Sizes` of the given inner dimension, of `N` and of `m`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- Proof of Corollary 26, "Setting up": for "m := ⌈log_4 D⌉" and `D ≥ 2` the padded inner dimension
satisfies `D ≤ 4^m` and "4^m < 4D", and "the original D was larger than 4^{m-1}". -/
theorem Corollary26.setting_up (D₀ m : ℕ) (hD : 2 ≤ D₀) (hm : m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊) :
    D₀ ≤ D m ∧ D m < 4 * D₀ ∧ 4 ^ (m - 1) < D₀ := by
  obtain rfl : m = Nat.clog 4 D₀ := by
    rw [hm, ← Real.natCeil_logb_natCast]
    norm_num
  have hpos : 1 ≤ Nat.clog 4 D₀ := Nat.clog_pos (by norm_num) hD
  have hlt : 4 ^ (Nat.clog 4 D₀ - 1) < D₀ := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hsucc : 4 ^ Nat.clog 4 D₀ = 4 * 4 ^ (Nat.clog 4 D₀ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_, hlt⟩
  unfold D
  omega

/-- Proof of Corollary 26, "Setting up": "pad the inner dimension to 4^m < 4D with zero columns of X
and zero rows of Y. This changes no entry of XY". -/
theorem Corollary26.padding {N D₀ : ℕ} (D' : ℕ) (hD : D₀ ≤ D') (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) :
    padInnerCols D' X * padInnerRows D' Y = X * Y := by
  ext I J
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- The sum over the `D'` columns has the `D₀` terms of `XY`, and zeros at the added columns.
  refine (Fintype.sum_of_injective (Fin.castLE hD) (Fin.castLE_injective hD) _ _
    (fun k hk => ?_) fun k => ?_).symm
  · have hk' : ¬ (k : ℕ) < D₀ := fun h => hk ⟨⟨k, h⟩, rfl⟩
    simp only [padInnerCols, dif_neg hk', zero_mul]
  · simp only [padInnerCols, padInnerRows, Fin.val_castLE, k.isLt, dite_true, Fin.eta]

/-- The numbers in which the bounds of Section 4.4 are stated. -/
structure Sizes where
  /-- The given inner dimension, before the padding. -/
  D₀ : ℕ
  /-- The size of the product: the matrices are `N × D₀` and `D₀ × N`. -/
  N : ℕ
  /-- The padded inner dimension is `D = 4^m`. -/
  m : ℕ

/-- Proof of Corollary 26, "Setting up": "m := ⌈log_4 D⌉", for a given inner dimension `D₀ ≥ 2`. -/
structure Sizes.SetUp (p : Sizes) : Prop where
  two_le : 2 ≤ p.D₀
  m_eq : p.m = ⌈Real.logb 4 (p.D₀ : ℝ)⌉₊

/-- The padded inner dimension is at least the given one. -/
theorem Sizes.SetUp.le {p : Sizes} (h : p.SetUp) : p.D₀ ≤ D p.m :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).1

/-- "4^m < 4D". -/
theorem Sizes.SetUp.lt {p : Sizes} (h : p.SetUp) : D p.m < 4 * p.D₀ :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.1

/-- "the original D was larger than 4^{m-1}". -/
theorem Sizes.SetUp.gt {p : Sizes} (h : p.SetUp) : 4 ^ (p.m - 1) < p.D₀ :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.2

/-- `m ≥ 1`, because `2 ≤ D₀ ≤ 4^m`. -/
theorem Sizes.SetUp.m_pos {p : Sizes} (h : p.SetUp) : 1 ≤ p.m :=
  Nat.pos_of_ne_zero fun h0 => by
    have hle := h.le
    have htwo := h.two_le
    rw [h0, D, pow_zero] at hle
    omega

/-- Proof of Corollary 26, "Setting up": padding "changes D by a factor less than 4, which only
affects the constants". A bound `D^a log^k D` in the padded `D = 4^m` is, up to a constant, the same
bound in the original inner dimension `D₀`. (Corollary 26 has `k = 0`; the bounds of Corollary 31
have logarithms.) -/
theorem padded_le (a : ℝ) (k : ℕ) :
    Dominated Sizes.SetUp (fun p => (D p.m : ℝ) ^ a * Real.log (D p.m) ^ k)
      fun p => (p.D₀ : ℝ) ^ a * Real.log p.D₀ ^ k := by
  refine .of_le_const_mul (C := 4 ^ |a| * 3 ^ k) (by positivity) fun ⟨D₀, _, m⟩ h => ?_
  have htwo : (2 : ℝ) ≤ D₀ := by exact_mod_cast h.two_le
  have hD₀ : (0 : ℝ) < D₀ := by linarith
  have hle' : 1 ≤ (D m : ℝ) / D₀ := (one_le_div hD₀).2 (by exact_mod_cast h.le)
  have hle4 : (D m : ℝ) ≤ 4 * D₀ := by exact_mod_cast h.lt.le
  have hpow : (D m : ℝ) ^ a ≤ 4 ^ |a| * (D₀ : ℝ) ^ a :=
    calc (D m : ℝ) ^ a = ((D m : ℝ) / D₀) ^ a * (D₀ : ℝ) ^ a := by
          rw [← Real.mul_rpow (by positivity) hD₀.le, div_mul_cancel₀ _ hD₀.ne']
      _ ≤ 4 ^ |a| * (D₀ : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le hle' (le_abs_self a)).trans
              (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hD₀).2 hle4) (abs_nonneg a)))
            (by positivity)
  have hlog : Real.log (D m) ≤ 3 * Real.log D₀ :=
    calc Real.log (D m) ≤ Real.log (4 * D₀) := Real.log_le_log (cast_D_pos m) hle4
      _ = 2 * Real.log 2 + Real.log D₀ := by
          rw [Real.log_mul (by norm_num) hD₀.ne', Real.log_four]
      _ ≤ 3 * Real.log D₀ := by linarith [Real.log_le_log two_pos htwo]
  calc (D m : ℝ) ^ a * Real.log (D m) ^ k
      ≤ 4 ^ |a| * (D₀ : ℝ) ^ a * (3 * Real.log D₀) ^ k :=
        mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hlog k) (by positivity) (by positivity)
    _ = 4 ^ |a| * 3 ^ k * ((D₀ : ℝ) ^ a * Real.log D₀ ^ k) := by
        rw [mul_pow]
        ring

/-- The switching order `t = ⌈θm⌉`: "t := ⌈m/9⌉" in the proof of Corollary 26, where `θ = 1/9`, and
"t := ⌈θm⌉" in the proof of Corollary 31. -/
noncomputable def switchOf (θ : ℝ) (m : ℕ) : ℕ := ⌈θ * (m : ℝ)⌉₊

/-- The hypothesis `t ≤ m` of Theorem 30 holds for `t = ⌈θm⌉` with `θ ≤ 1`. -/
theorem switchOf_le {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) : switchOf θ m ≤ m :=
  Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg m) hθ)

/-! ### Queries -/

/-- Proof of Corollary 26, "Queries": "A query reads ∑_{d≤t} α_d numbers, and we bound this sum as
in the proof of Lemma 11. Since 9^d = 72^d 8^{-d} ≤ 72^t 8^{-d} for d ≤ t", the sum `∑_{d ≤ t} α_d`
is at most `72^t ∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^t (9/8)^m`. Here any `x > 0` with `9x ≥ 1`
stands for 8, because the proof of Corollary 31 makes "the same calculation with x := (1-θ)/θ in
place of 8". -/
theorem sum_alpha_le {x : ℝ} (hx : 0 < x) (h9x : 1 ≤ 9 * x) {m t : ℕ} (htm : t ≤ m) :
    ∑ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (9 * x) ^ t * (1 + 1 / x) ^ m := by
  -- `9^d = (9x)^d x^{-d} ≤ (9x)^t x^{-d}` for `d ≤ t`
  have hterm : ∀ d ∈ range (t + 1),
      (alpha m d : ℝ) ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
    intro d hd
    have hpow : (9 * x) ^ d ≤ (9 * x) ^ t :=
      pow_le_pow_right₀ h9x (by rw [mem_range] at hd; omega)
    calc (alpha m d : ℝ) = (9 * x) ^ d * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
          rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow,
            show 9 * x * (1 / x) = 9 by field_simp]
          push_cast
          ring
      _ ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by gcongr
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ ∑ d ∈ range (t + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum hterm
    _ ≤ ∑ d ∈ range (m + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ => by positivity
    _ = (9 * x) ^ t * (1 + 1 / x) ^ m := by rw [← mul_sum, ← add_pow, add_comm]

/-- `(9x)^{θm} (1+1/x)^m = D^q` for "x := (1-θ)/θ". -/
theorem rpow_mul_pow_eq_D_rpow_qOf {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℕ) :
    (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ)) * (1 + 1 / ((1 - θ) / θ)) ^ m = (D m : ℝ) ^ qOf θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hinv : 1 + 1 / ((1 - θ) / θ) = (1 - θ)⁻¹ := by
    field_simp
    ring
  rw [← exp_entropy_eq_D_rpow_qOf, hinv, Real.rpow_def_of_pos (by positivity),
    ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.log_inv,
    Real.log_mul (by norm_num) (by positivity), Real.log_div h1θ.ne' hθ0.ne', entropy]
  congr 1
  ring

/-! ### Encodings -/

/-- The left-hand side of (10): "D^γ · 10^L / (√K N₀)", with `D = 4^m`. Inequality (10) says that it
is at most `N`. -/
noncomputable def lhs10 (L m : ℕ) (γ : ℝ) : ℝ := (D m : ℝ) ^ γ * (10 : ℝ) ^ L / sqrtKN0 L m

/-- Proof of Corollary 26: (10) implies "that the last term of (8) is at most N²/D^γ", "by
rearranging". -/
theorem Equation10.last_term {L m N : ℕ} {γ : ℝ} (h10 : lhs10 L m γ ≤ N) :
    (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ γ := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (cast_D_pos m) γ)]
  calc (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m * (D m : ℝ) ^ γ
      = (N : ℝ) * lhs10 L m γ := by rw [lhs10]; ring
    _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg N)
    _ = (N : ℝ) ^ 2 := (sq _).symm

/-- Proof of Corollary 26: (10) implies "that N ≥ √K N₀", "because 10^L ≥ M = K N₀² and D^γ ≥ 1"
(here `γ ≥ 0`). -/
theorem Equation10.tile_fits {L m N : ℕ} (hmL : m ≤ L) {γ : ℝ} (hγ : 0 ≤ γ)
    (h10 : lhs10 L m γ ≤ N) : sqrtKN0 L m ≤ N := by
  have hpos := sqrtKN0_pos hmL
  have hM : sqrtKN0 L m ^ 2 ≤ (10 : ℝ) ^ L := by
    rw [sqrtKN0_sq]
    exact_mod_cast M_le_ten_pow L m
  have hD1 : 1 ≤ (D m : ℝ) ^ γ := Real.one_le_rpow (one_le_cast_D m) hγ
  calc sqrtKN0 L m = sqrtKN0 L m ^ 2 / sqrtKN0 L m := by field_simp
    _ ≤ (10 : ℝ) ^ L / sqrtKN0 L m := div_le_div_of_nonneg_right hM hpos.le
    _ ≤ lhs10 L m γ :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hD1) hpos.le
    _ ≤ (N : ℝ) := h10

/-! ### Conclusion -/

/-- The expression (8) from its two terms, with `L` and `t` given as functions of `m`. If the first
term, without its factor `N²`, is `O(G)`, where `G ≥ D^{-γ}`, then (8) is `O(G N²)` wherever (10)
holds. -/
theorem dominated_cost8_of_eq_10 {Lof tof : ℕ → ℕ} {γ : ℝ} {G : ℕ → ℝ} {domM : ℕ → Prop}
    {dom : Sizes → Prop}
    (hfirst : Dominated domM
      (fun m => (Lof m : ℝ) * m * (rho (Lof m) m ^ tof m / (1 - rho (Lof m) m))) G)
    (hdom : ∀ p, dom p → domM p.m) (hG : ∀ p, dom p → (D p.m : ℝ) ^ (-γ) ≤ G p.m)
    (h10 : ∀ p, dom p → lhs10 (Lof p.m) p.m γ ≤ p.N) :
    Dominated dom (fun p => cost8 (Lof p.m) p.m (tof p.m) p.N) fun p => G p.m * (p.N : ℝ) ^ 2 := by
  -- the first term of (8), with its factor `N²`
  have hboxes := (hfirst.comp Sizes.m hdom).mul_right (k := fun p => (p.N : ℝ) ^ 2)
    fun _ _ => sq_nonneg _
  -- the last term
  have hencodings : Dominated dom
      (fun p => (p.N : ℝ) * (10 : ℝ) ^ Lof p.m / sqrtKN0 (Lof p.m) p.m)
      fun p => G p.m * (p.N : ℝ) ^ 2 :=
    .of_le fun p hp => (Equation10.last_term (h10 p hp)).trans <| by
      rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (cast_D_pos p.m).le]
      exact mul_le_mul_of_nonneg_right (hG p hp) (sq_nonneg _)
  exact hboxes.add hencodings

end ThreeSumApsp

end
end

section

/-!
# Corollary 31: the costs of Theorem 30 as powers of `D`

"We repeat the proof of Corollary 26 with L := ⌈cm⌉ and t := ⌈θm⌉". Here `L` is `levelsOf c m` and
`t` is `switchOf θ m`, for constants `c > 10` and `0 < θ < 0.9`; the inner dimension satisfies
`2 ≤ D ≤ N^ε` with `ε < R_c(γ)`, and `m = ⌈log_4 D⌉`. The main result is `Corollary31.costs`: for
all `m` from some `m₀` on, the preprocessing cost (8) of Theorem 30 (`cost8`, the sum of a first
term for the boxes and a last term for the encodings) is `O(N² log² D / D^γ)`, and its query cost
`L ∑_{d ≤ t} α_d` (`costQuery`) is `O(D^q log D)`. What the paper says of the finitely many smaller
`m` is `Corollary31.small_m`; nothing else rests on that lemma.

The steps are those of the proof of Corollary 26. What does not depend on `c` and `θ` is proved
before, for both corollaries; the rest is what the paper says of each step.

* Setting up. As for Corollary 26, the inner dimension is padded to `D = 4^m`
  (`Corollary26.setting_up`, `Corollary26.padding`); this changes the bounds by a constant factor
  (`padded_le`). The hypothesis reads `N ≥ 4^{(m-1)/ε}` (`Corollary31.hypothesis`).
* Boxes. `ρ < ρ_c` and `ρ^t ≤ D^{-γ}` (`Corollary31.rho_lt`, `Corollary31.rho_pow_le`), which bounds
  the first term of (8) (`Corollary31.first_term`).
* Queries. The calculation of Corollary 26, `∑_{d ≤ t} α_d ≤ (9x)^t (1 + 1/x)^m` (`sum_alpha_le`),
  with `x = (1-θ)/θ` in place of 8 gives `O(D^q)` (`Corollary31.sum_alpha`) and so
  `Corollary31.query_cost`.
* Encodings. As for Corollary 26, inequality (10) (`eq_10`) bounds the last term of (8)
  (`Equation10.last_term`) and gives the hypothesis `N ≥ √K N₀` of Theorem 30
  (`Equation10.tile_fits`). Its left-hand side is `O(√m · Λ^m)` (`Corollary31.lhs10_le`), and the
  base `Λ` is smaller than the base `4^{1/ε}` (`eq_11_iff`). This `Λ` is the general form of the `Λ`
  of Corollary 26 (`exp_lnΛ`, `baseLambda_eq_exp_lnΛ`).

The last sentence of the corollary, on `R_c(0)`, is `sec4_Rc_strictAntiOn` and
`sec4_Rc_zero_tendsto`. Bounds "up to a constant" are written with `Dominated`, in the one parameter
`m` or in the record `Sizes` of the given `D`, of `N` and of `m`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- The hypotheses of Corollary 31 on its parameters: "Let c > 10 and 0 < θ < 0.9", and "ε <
R_c(γ)". -/
structure Admissible (c θ ε : ℝ) : Prop where
  c_gt : 10 < c
  θ_pos : 0 < θ
  θ_lt : θ < 0.9
  thin : ε < Rc c (gammaOf c θ)

/-- The exponent `γ` of admissible parameters is positive. -/
theorem Admissible.gamma_pos {c θ ε : ℝ} (h : Admissible c θ ε) : 0 < gammaOf c θ :=
  corollary_31_gamma_pos c θ h.c_gt h.θ_pos

/-- With "L := ⌈cm⌉" (proof of Corollary 31) the hypothesis `L ≥ 10m` of Theorem 30 holds. -/
theorem ten_mul_le_levelsOf {c : ℝ} (hc : 10 < c) (m : ℕ) : 10 * m ≤ levelsOf c m := by
  have h : ((10 * m : ℕ) : ℝ) ≤ c * m := by
    push_cast
    exact mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg m)
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- `L = ⌈cm⌉ ≤ (c + 1) m` for `m ≥ 1`. -/
private lemma levelsOf_le {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    (levelsOf c m : ℝ) ≤ (c + 1) * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : (levelsOf c m : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- `m = O(log D)` for `D = 4^m`. -/
private lemma dominated_cast_log_D :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (m : ℝ)) fun m => Real.log (D m) :=
  .of_le fun m _ => cast_le_log_cast_D m

/-- `L = ⌈cm⌉ = O(log D)` for `D = 4^m`. -/
private lemma dominated_levelsOf_log_D {c : ℝ} (hc : 10 < c) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (levelsOf c m : ℝ)) fun m => Real.log (D m) :=
  (Dominated.of_le_const_mul (C := c + 1) (by linarith) fun _ hm => levelsOf_le hc hm).trans
    dominated_cast_log_D

/-- Proof of Corollary 31: "After the padding, the assumption D ≤ N^ε now reads N ≥ 4^{(m-1)/ε}",
because `4^{m-1} < D ≤ N^ε` for the original `D`. -/
theorem Corollary31.hypothesis {m D₀ N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hgt : 4 ^ (m - 1) < D₀) (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) :
    (4 : ℝ) ^ (((m : ℝ) - 1) / ε) ≤ (N : ℝ) := by
  have hle : (4 : ℝ) ^ ((m : ℝ) - 1) ≤ (N : ℝ) ^ ε := by
    rw [← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]
    exact le_trans (by exact_mod_cast hgt.le) hthin
  calc (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ ((m : ℝ) - 1)) ^ (1 / ε) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div]
    _ ≤ ((N : ℝ) ^ ε) ^ (1 / ε) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = (N : ℝ) := by
        rw [← Real.rpow_mul N.cast_nonneg, mul_one_div_cancel hε.ne', Real.rpow_one]

/-! ### Boxes -/

/-- Proof of Corollary 31: "ρ < ρ_c", where `ρ = 9m/(L-m+1)` and `L = ⌈cm⌉ ≥ cm`. -/
theorem Corollary31.rho_lt {c : ℝ} (hc : 10 < c) (m : ℕ) : rho (levelsOf c m) m < rhoC c := by
  have hL : c * m ≤ levelsOf c m := Nat.le_ceil _
  have hm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  unfold rho rhoC
  -- after clearing denominators: `9m (c - 1) < 9 (L - m + 1)`, from `cm ≤ L`
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Proof of Corollary 31: "ρ < ρ_c gives ρ^t ≤ ρ_c^{θm} = D^{-γ}". -/
theorem Corollary31.rho_pow_le {c : ℝ} (hc : 10 < c) (θ : ℝ) (m : ℕ) :
    rho (levelsOf c m) m ^ switchOf θ m ≤ (D m : ℝ) ^ (-gammaOf c θ) := by
  calc rho (levelsOf c m) m ^ switchOf θ m
      ≤ rhoC c ^ switchOf θ m :=
        pow_le_pow_left₀ (rho_nonneg (ten_mul_le_levelsOf hc m))
          (Corollary31.rho_lt hc m).le _
    _ = rhoC c ^ ((switchOf θ m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ rhoC c ^ (θ * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (rhoC_pos hc) (rhoC_lt_one hc).le (Nat.le_ceil _)
    _ = (D m : ℝ) ^ (-gammaOf c θ) := rhoC_rpow_eq_D_rpow c θ hc m

/-- The step on the boxes for general `c` and `θ`: `1/(1-ρ) = O(1)` and `ρ^t ≤ D^{-γ}`, so the first
term of (8) is `O(L m D^{-γ} N²) = O(N² log² D / D^γ)`. (In the proof of Corollary 26: "Hence the
first term of (8) is O(m² N²/D^γ)".) The common factor `N²` is left out. -/
theorem Corollary31.first_term {c : ℝ} (hc : 10 < c) (θ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => (levelsOf c m : ℝ) * m *
        (rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m)))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2 := by
  have hgap : 0 < 1 - rhoC c := sub_pos.2 (rhoC_lt_one hc)
  have hgap_le : ∀ m, 1 - rhoC c ≤ 1 - rho (levelsOf c m) m := fun m => by
    linarith [Corollary31.rho_lt hc m]
  -- `ρ^t/(1-ρ) = O(D^{-γ})`
  have hboxes : Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) :=
    .of_le_const_mul (C := 1 / (1 - rhoC c)) (by positivity) fun m _ => by
      rw [one_div_mul_eq_div]
      exact div_le_div₀ (by positivity) (Corollary31.rho_pow_le hc θ m) hgap (hgap_le m)
  -- `L m = O(log² D)`
  have hLm := (dominated_levelsOf_log_D hc).mul dominated_cast_log_D
    (fun _ _ => by positivity) (fun _ _ => by positivity)
  exact (hLm.mul hboxes (fun _ _ => by positivity)
    fun m _ => rho_pow_div_nonneg _ (ten_mul_le_levelsOf hc m)).congr (fun _ _ => rfl)
      fun m _ => by ring

/-! ### Queries -/

/-- Proof of Corollary 31: "the same calculation with x := (1-θ)/θ in place of 8, where 9x > 1
because θ < 0.9, gives ∑_{d≤t} α_d ≤ (9x)^t (1+1/x)^m = O(D^q)". The constant is `9x`, because
`t = ⌈θm⌉ < θm + 1`. -/
theorem Corollary31.sum_alpha {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ))
      fun m => (D m : ℝ) ^ qOf θ := by
  have hx : 0 < (1 - θ) / θ := div_pos (by linarith) hθ0
  have h9x : 1 < 9 * ((1 - θ) / θ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hθ0]
    linarith
  refine .of_le_const_mul (C := 9 * ((1 - θ) / θ)) (by positivity) fun m _ => ?_
  have ht : ((switchOf θ m : ℕ) : ℝ) ≤ θ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ)
      ≤ (9 * ((1 - θ) / θ)) ^ switchOf θ m * (1 + 1 / ((1 - θ) / θ)) ^ m :=
        sum_alpha_le hx h9x.le (switchOf_le (by linarith) m)
    _ ≤ (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ) + 1) * (1 + 1 / ((1 - θ) / θ)) ^ m := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h9x.le ht
    _ = 9 * ((1 - θ) / θ) * (D m : ℝ) ^ qOf θ := by
        rw [← rpow_mul_pow_eq_D_rpow_qOf hθ0 (by linarith) m, Real.rpow_add (by positivity),
          Real.rpow_one]
        ring

/-- The query cost `L ∑_{d ≤ t} α_d` of Theorem 30 is `O(L D^q) = O(D^q log D)`, for `D = 4^m`. (In
the proof of Corollary 26: "Hence a query takes O(L D^q) = O(m D^q) time".) -/
theorem Corollary31.query_cost {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => costQuery (levelsOf c m) m (switchOf θ m))
      fun m => (D m : ℝ) ^ qOf θ * Real.log (D m) :=
  ((dominated_levelsOf_log_D hc).mul (Corollary31.sum_alpha hθ0 hθ1) (fun _ _ => by positivity)
    fun _ _ => by positivity).congr (fun _ _ => rfl) fun m _ => by ring

/-! ### Encodings

As in the proof of Corollary 26, `m`-th powers are compared by comparing their bases. The paper's
sentences are one lemma each: the bound on the binomial coefficient (`Corollary31.le_K`, for which
`Corollary31.mul_entropy_monotoneOn` passes from `L` to `cm`), the bound `O(√m · Λ^m)` on the
left-hand side (`Corollary31.lhs10_le`), where `Λ` is `Real.exp (lnΛ c γ)` (`exp_lnΛ`), and
`Λ < 4^{1/ε}` (`eq_11_iff`); `eq_10` puts them together with `Corollary31.hypothesis`. Throughout,
`L = ⌈cm⌉`, and `D₀` is the inner dimension before padding. -/

/-- The function `x ↦ x H(m/x)` is increasing on `x ≥ m ≥ 1`. The entropy function is concave with
`H(0) = 0`, and `m/y` is the point `(x/y) (m/x) + (1 - x/y) 0`. -/
theorem Corollary31.mul_entropy_monotoneOn {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ => x * entropy ((m : ℝ) / x)) (Set.Ici (m : ℝ)) := by
  intro x hx y _ hxy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 < x := hm0.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hmem : (m : ℝ) / x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hx hx0.le⟩
  have hconc := entropy_concaveOn.2 hmem ⟨le_rfl, zero_le_one⟩ (by positivity : 0 ≤ x / y)
    (sub_nonneg.2 ((div_le_one hy0).2 hxy)) (by ring)
  simp only [smul_eq_mul, entropy_zero, mul_zero, add_zero] at hconc
  rw [show x / y * ((m : ℝ) / x) = (m : ℝ) / y by field_simp] at hconc
  calc x * entropy ((m : ℝ) / x) = y * (x / y * entropy ((m : ℝ) / x)) := by field_simp
    _ ≤ y * entropy ((m : ℝ) / y) := mul_le_mul_of_nonneg_left hconc hy0.le

/-- Proof of Corollary 31: the bound on the binomial coefficient (`exp_entropy_div_le_choose`), for
`K = binom(L, m)`. It gives `K ≥ e^{L H(m/L)}/(L+1) ≥ e^{cm H(1/c)}/(cm+2)`, as `cm ≤ L < cm + 1`
and `x ↦ x H(m/x)` is increasing. -/
theorem Corollary31.le_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (c * m * entropy (1 / c)) / (c * m + 2) ≤ (K (levelsOf c m) m : ℝ) := by
  set L : ℕ := levelsOf c m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  have hcL : c * m ≤ L := Nat.le_ceil _
  have hLc : (L : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : m ≤ L := by exact_mod_cast hcm.trans hcL
  calc Real.exp (c * m * entropy (1 / c)) / (c * m + 2)
      = Real.exp (c * m * entropy (m / (c * m))) / (c * m + 2) := by
        rw [show (m : ℝ) / (c * m) = 1 / c by field_simp]
    _ ≤ Real.exp (L * entropy (m / L)) / (L + 1) :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2
          (mul_entropy_monotoneOn hm (Set.mem_Ici.2 hcm) (Set.mem_Ici.2 (hcm.trans hcL)) hcL))
          (by positivity) (by linarith)
    _ ≤ (K L m : ℝ) := exp_entropy_div_le_choose m L hmL

/-- The bound on `K`, under the square root: `√K ≥ (e^{(1/2) c H(1/c)})^m / (√(c+2) √m)`. -/
private lemma le_sqrt_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)
      ≤ Real.sqrt (K (levelsOf c m) m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.le_sqrt_of_sq_le ?_
  calc (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) ^ 2
      = Real.exp (c * m * entropy (1 / c)) / ((c + 2) * m) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← pow_mul,
          ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ Real.exp (c * m * entropy (1 / c)) / (c * m + 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
    _ ≤ (K (levelsOf c m) m : ℝ) := Corollary31.le_K hc hm

/-- `10^L / N₀ = (10/3)^L 3^m ≤ (10/3) (10^c 3^{-(c-1)})^m`, as `N₀ = 3^{L-m}` and `L < cm + 1`. -/
private lemma ten_pow_div_N0_le {c : ℝ} (hc : 10 < c) (m : ℕ) :
    (10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ)
      ≤ 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
  set L : ℕ := levelsOf c m
  have hmL : m ≤ L := by have := ten_mul_le_levelsOf hc m; omega
  have hLc : (L : ℝ) ≤ c * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : (10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1)) = (10 / 3 : ℝ) ^ c * 3 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), neg_sub, Real.rpow_sub (by norm_num),
      Real.rpow_one]
    ring
  calc (10 : ℝ) ^ L / (N0 L m : ℝ) = (10 / 3 : ℝ) ^ L * 3 ^ m := by
        rw [N0]
        push_cast
        rw [div_pow, pow_sub₀ _ (by norm_num) hmL]
        field_simp
    _ = (10 / 3 : ℝ) ^ (L : ℝ) * 3 ^ m := by rw [Real.rpow_natCast]
    _ ≤ (10 / 3 : ℝ) ^ (c * m + 1) * 3 ^ m := by
        gcongr
        norm_num
    _ = 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
        rw [hbase, mul_pow, Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring

/-- `Real.exp (lnΛ c γ)` is the `Λ` of Section 4.4: "Λ := 10^c e^{-(1/2) c H(1/c)} 3^{-(c-1)} 4^γ".
-/
theorem exp_lnΛ (c γ : ℝ) :
    Real.exp (lnΛ c γ)
      = (10 : ℝ) ^ c * Real.exp (-(1 / 2 * c * entropy (1 / c))) * (3 : ℝ) ^ (-(c - 1))
        * (4 : ℝ) ^ γ := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, lnΛ]
  congr 1
  ring

/-- Proof of Corollary 31: "the left-hand side of (10) is O(√m · Λ^m)", for `m ≥ 1`, with
`L = ⌈cm⌉`, `Λ = Real.exp (lnΛ c γ)` and any real `γ`. -/
theorem Corollary31.lhs10_le {c : ℝ} (hc : 10 < c) (γ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => lhs10 (levelsOf c m) m γ)
      fun m => Real.sqrt m * Real.exp (lnΛ c γ) ^ m := by
  refine .of_le_const_mul (C := 10 / 3 * Real.sqrt (c + 2)) (by positivity) fun m hm => ?_
  have hD : (D m : ℝ) ^ γ = ((4 : ℝ) ^ γ) ^ m := by
    rw [cast_D_eq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hc2 : 0 < Real.sqrt (c + 2) := Real.sqrt_pos.2 (by linarith)
  have hroot : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  calc lhs10 (levelsOf c m) m γ
      = ((4 : ℝ) ^ γ) ^ m * ((10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ))
        / Real.sqrt (K (levelsOf c m) m) := by
        rw [lhs10, sqrtKN0, hD]
        ring
    _ ≤ ((4 : ℝ) ^ γ) ^ m * (10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m)
        / (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) := by
        gcongr
        · exact ten_pow_div_N0_le hc m
        · exact le_sqrt_K hc hm
    _ = 10 / 3 * Real.sqrt (c + 2) * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := by
        rw [exp_lnΛ, Real.exp_neg, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp

/-- A power `r^m` with `r > 1` exceeds `A √m` "once m exceeds a constant". -/
private lemma exists_mul_sqrt_le_pow {A r : ℝ} (hA : 0 ≤ A) (hr : 1 < r) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → A * Real.sqrt m ≤ r ^ m := by
  -- `A m / r^m` tends to 0
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul A
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (by norm_num : A * 0 < 1))
  refine ⟨m₀, fun m hm => ?_⟩
  have hpow : 0 < r ^ m := by positivity
  have hsqrt : Real.sqrt m ≤ m := Real.sqrt_le_self_iff.2 <| by
    rcases m.eq_zero_or_pos with rfl | hpos
    · exact .inl Nat.cast_zero
    · exact .inr (by exact_mod_cast hpos)
  calc A * Real.sqrt m ≤ A * m := mul_le_mul_of_nonneg_left hsqrt hA
    _ = A * ((m : ℝ) ^ 1 / r ^ m) * r ^ m := by field_simp
    _ ≤ 1 * r ^ m := mul_le_mul_of_nonneg_right (hm₀ m hm) hpow.le
    _ = r ^ m := one_mul _

/-- `4^{m-1} < D₀ ≤ N^ε` is possible only for `ε > 0`, because `D₀ ≥ 2`. -/
private lemma pos_of_le_rpow {m D₀ N : ℕ} {ε : ℝ} (hgt : 4 ^ (m - 1) < D₀)
    (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : 0 < ε := by
  have hD : (2 : ℝ) ≤ D₀ := by
    have : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 2 ≤ D₀)
  have hN : 0 < N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero] at hthin
    linarith [Real.zero_rpow_le_one ε]
  refine lt_of_not_ge fun hε => ?_
  linarith [Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hN) hε]

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, with the parameters of Corollary 31, whose proof
says: "the inequality (10) thus holds once m exceeds a constant depending on c, θ, and ε". Here `D₀`
is the original inner dimension, `m = ⌈log_4 D₀⌉` (that is, `4^{m-1} < D₀ ≤ 4^m`), the `D` of (10)
is the padded `4^m`, `L = ⌈cm⌉`, `γ = θ ln(1/ρ_c)/ln 4`, and `D₀ ≤ N^ε` with `ε < R_c(γ)`. The
threshold `m₀` depends only on `c`, `θ`, `ε`. No hypothesis `ε > 0` is needed: for `ε ≤ 0` no
natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`. -/
theorem eq_10 (c θ ε : ℝ) (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9)
    (hε : ε < Rc c (gammaOf c θ)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ D₀ N : ℕ, 4 ^ (m - 1) < D₀ → D₀ ≤ D m → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
        (D m : ℝ) ^ gammaOf c θ * (10 : ℝ) ^ levelsOf c m
            / (Real.sqrt (K (levelsOf c m) m) * (N0 (levelsOf c m) m : ℝ))
          ≤ (N : ℝ) := by
  have _ := hθ1 -- the corollary's hypothesis `θ < 0.9` is not needed for (10)
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact ⟨0, fun m _ D₀ N hgt _ hthin => absurd (pos_of_le_rpow hgt hthin) hε0.not_gt⟩
  set γ : ℝ := gammaOf c θ
  obtain ⟨C, hC, hlhs⟩ := Corollary31.lhs10_le hc γ
  -- "As ε < R_c(γ) says that Λ < 4^{1/ε}"
  have hΛ0 : 0 < Real.exp (lnΛ c γ) := Real.exp_pos _
  have hΛ : Real.exp (lnΛ c γ) < (4 : ℝ) ^ (1 / ε) :=
    (eq_11_iff c γ ε hc.le (corollary_31_gamma_pos c θ hc hθ0).le hε0).2 hε
  -- "once m exceeds a constant": `(4^{1/ε}/Λ)^m ≥ C 4^{1/ε} √m`
  obtain ⟨m₀, hm₀⟩ := exists_mul_sqrt_le_pow (A := C * (4 : ℝ) ^ (1 / ε)) (by positivity)
    ((one_lt_div hΛ0).2 hΛ)
  refine ⟨m₀ + 1, fun m hm D₀ N hgt _ hthin => ?_⟩
  have hpow : (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ (1 / ε)) ^ m / (4 : ℝ) ^ (1 / ε) := by
    rw [sub_div, Real.rpow_sub (by norm_num), div_eq_mul_one_div (m : ℝ) ε, mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc lhs10 (levelsOf c m) m γ
      ≤ C * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := hlhs m (by omega)
    _ = C * (4 : ℝ) ^ (1 / ε) * Real.sqrt m / ((4 : ℝ) ^ (1 / ε) / Real.exp (lnΛ c γ)) ^ m
          * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        rw [hpow, div_pow]
        field_simp
    _ ≤ 1 * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        gcongr
        exact (div_le_one (by positivity)).2 (hm₀ m (by omega))
    _ ≤ (N : ℝ) := by
        rw [one_mul]
        exact Corollary31.hypothesis (by omega) hε0 hgt hthin

/-! ### The corollary -/

/-- The expression (8) is `O(N² log² D / D^γ)`, in the given `D`, wherever (10) holds: by the step
on the boxes and by (10) this is so for `D = 4^m`, and the padding only affects the constant. -/
private lemma dominated_cost8 {c : ℝ} (hc : 10 < c) (θ : ℝ) {dom : Sizes → Prop}
    (hset : ∀ p, dom p → p.SetUp)
    (h10 : ∀ p, dom p → lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N) :
    Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (p.N : ℝ) ^ 2 * Real.log p.D₀ ^ 2 / (p.D₀ : ℝ) ^ gammaOf c θ := by
  have hpadded : Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (D p.m : ℝ) ^ (-gammaOf c θ) * Real.log (D p.m) ^ 2 * (p.N : ℝ) ^ 2 :=
    dominated_cost8_of_eq_10 (Lof := levelsOf c) (tof := switchOf θ)
      (G := fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2)
      (Corollary31.first_term hc θ) (fun p hp => (hset p hp).m_pos)
      (fun p hp => le_mul_of_one_le_right (by positivity) (one_le_pow₀
        ((Nat.one_le_cast.2 (hset p hp).m_pos).trans (cast_le_log_cast_D p.m)))) h10
  refine (hpadded.trans (((padded_le (-gammaOf c θ) 2).mono_dom hset).mul_right
    fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl) fun p _ => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- The cost of a query is `O(D^q log D)`, in the given `D`. -/
private lemma dominated_costQuery {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated Sizes.SetUp (fun p => costQuery (levelsOf c p.m) p.m (switchOf θ p.m))
      fun p => (p.D₀ : ℝ) ^ qOf θ * Real.log p.D₀ :=
  ((Corollary31.query_cost hc hθ0 hθ1).comp Sizes.m fun _ hp => hp.m_pos).trans
    (by simpa only [pow_one] using padded_le (qOf θ) 1)

/-- The instances of Corollary 31 from a threshold `m₀` on: `2 ≤ D ≤ N^ε` and `m = ⌈log_4 D⌉ ≥ m₀`.
-/
structure Sizes.Corollary31 (ε : ℝ) (m₀ : ℕ) (p : Sizes) : Prop where
  setUp : p.SetUp
  thin : (p.D₀ : ℝ) ≤ (p.N : ℝ) ^ ε
  large : m₀ ≤ p.m

/-- Corollary 31, the cost bounds obtained from Theorem 30, for all large `m`. For `c > 10`,
`0 < θ < 0.9`, `ε < R_c(γ)` there are a constant `C` and a threshold `m₀`, depending only on `c`,
`θ`, `ε` ("The constants hidden in the O(·) depend on c, θ, and ε"), such that for all `2 ≤ D ≤ N^ε`
with `m = ⌈log_4 D⌉ ≥ m₀`, `L = ⌈cm⌉`, `t = ⌈θm⌉`: the hypothesis `N ≥ √K N₀` of Theorem 30 holds,
the expression (8) is at most `C N² log² D / D^γ`, and the query cost is at most `C D^q log D`, all
in terms of the original `D`. (The case `m < m₀` is `Corollary31.small_m`. No hypothesis `ε > 0` is
needed: for `ε ≤ 0` no natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`.) -/
theorem Corollary31.costs {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ D₀ N m : ℕ, 2 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
      m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → m₀ ≤ m →
      sqrtKN0 (levelsOf c m) m ≤ N ∧
      cost8 (levelsOf c m) m (switchOf θ m) N
        ≤ C * ((N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ gammaOf c θ) ∧
      costQuery (levelsOf c m) m (switchOf θ m) ≤ C * ((D₀ : ℝ) ^ qOf θ * Real.log (D₀ : ℝ)) := by
  obtain ⟨hc, hθ0, hθ1, hε⟩ := h
  obtain ⟨m₀, heq10⟩ := eq_10 c θ ε hc hθ0 hθ1 hε
  -- (10) holds for the instances of the corollary from the threshold on
  have h10 : ∀ p : Sizes, p.Corollary31 ε m₀ →
      lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N :=
    fun p hp => heq10 p.m hp.large p.D₀ p.N hp.setUp.gt hp.setUp.le hp.thin
  have hpre := dominated_cost8 hc θ (fun p (hp : p.Corollary31 ε m₀) => hp.setUp) h10
  have hquery := (dominated_costQuery hc hθ0 hθ1).mono_dom
    fun p (hp : p.Corollary31 ε m₀) => hp.setUp
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery
    (fun p _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun p hp => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (Nat.one_le_cast.2 (one_le_two.trans hp.setUp.two_le)))
  refine ⟨C, m₀, hC, fun D₀ N m hD hDN hm hm₀ => ?_⟩
  have hp : Sizes.Corollary31 ε m₀ ⟨D₀, N, m⟩ := ⟨⟨hD, hm⟩, hDN, hm₀⟩
  have hmL : m ≤ levelsOf c m := by have := ten_mul_le_levelsOf hc m; omega
  exact ⟨Equation10.tile_fits hmL (corollary_31_gamma_pos c θ hc hθ0).le (h10 ⟨D₀, N, m⟩ hp),
    hboth ⟨D₀, N, m⟩ hp⟩

/-- Proof of Corollary 31: "for smaller m the corollary again holds trivially": `D` is bounded, and
a query can compute an inner product. For `D₀ ≤ 4^{m₀}` the `D₀` operations of an inner product are
at most `C D₀^q log D₀`, with a constant `C` that depends only on `q` and `m₀`. -/
theorem Corollary31.small_m (q : ℝ) (hq : 0 ≤ q) (m₀ : ℕ) :
    ∃ C : ℝ, ∀ D₀ : ℕ, 2 ≤ D₀ → D₀ ≤ 4 ^ m₀ →
      (D₀ : ℝ) ≤ C * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 : ℝ) ^ m₀ / Real.log 2, fun D₀ hD hD' => ?_⟩
  have hD2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hpow : (1 : ℝ) ≤ (D₀ : ℝ) ^ q := Real.one_le_rpow (by linarith) hq
  have hlog : Real.log 2 ≤ Real.log (D₀ : ℝ) := Real.log_le_log (by norm_num) hD2
  have hle : (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := by exact_mod_cast hD'
  calc (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := hle
    _ = (4 : ℝ) ^ m₀ / Real.log 2 * (1 * Real.log 2) := by field_simp
    _ ≤ (4 : ℝ) ^ m₀ / Real.log 2 * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hlog hlog2.le (by linarith)) (by positivity)

end ThreeSumApsp

end
end

section

/-!
# Corollaries 26 and 31 in the light language: m, the places of the padded matrices, the query

m = ⌈log₄ D⌉ (`logFour`), the places of the padded matrices and of the block of Theorem 30 behind
the free pointer (`paddedXAt`, `paddedYAt`, `blockAt`), the text of the query, and the bounds on the
entries of the padded matrices. The text of the query serves all rational parameters; its
specification is `QuerySpec31`, proved in `query31_meets`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters and map -/

/-- m = ⌈log₄ D⌉. -/
def logFour (D₀ : ℕ) : ℕ := Nat.clog 4 D₀
/-- The address of the padded X. -/
def paddedXAt (fr : ℕ) : ℕ := fr + 3
/-- The address of the padded Y. -/
def paddedYAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀)
/-- The base address of the block of Theorem 30. -/
def blockAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀) + N * D (logFour D₀)
/-! ## The query -/

namespace Query31

/-- The locals of query31 are its arguments I, J, N, D, aX, aY, fr; the answer replaces I. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Size : ℕ := 2
@[inherit_doc Row] abbrev Dim : ℕ := 3
@[inherit_doc Row] abbrev MatX : ℕ := 4
@[inherit_doc Row] abbrev MatY : ℕ := 5
@[inherit_doc Row] abbrev Free : ℕ := 6

end Query31

open Query31 in
/-- query31(I, J, N, D, aX, aY, fr): if the flag is 1, the query of Theorem 30, and otherwise the
inner product. -/
def query31Body : Stmt :=
  .ite (M (v Free) =' k 1) (.call Proc.queryAt [v Row, v Col, M (v Free +' k 1)] Row)
    (.call Proc.ipAt [v Row, v Col, v Size, v Dim, v MatX, v MatY] Row)

theorem abs_padInnerCols_le {N D₀ D' : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {U : ℤ}
    (h : ∀ i j, |X i j| ≤ U) (hU : 0 ≤ U) (i : Fin N) (j : Fin D') :
    |padInnerCols D' X i j| ≤ U := by
  unfold padInnerCols
  split_ifs
  · exact h _ _
  · simpa using hU

theorem abs_padInnerRows_le {N D₀ D' : ℕ} {Y : Matrix (Fin D₀) (Fin N) ℤ} {U : ℤ}
    (h : ∀ i j, |Y i j| ≤ U) (hU : 0 ≤ U) (i : Fin D') (j : Fin N) :
    |padInnerRows D' Y i j| ≤ U := by
  unfold padInnerRows
  split_ifs
  · exact h _ _
  · simpa using hU

theorem le_D_logFour (D₀ : ℕ) : D₀ ≤ D (logFour D₀) := Nat.le_pow_clog (by norm_num) D₀

/-- The ceiling ⌈log₄ D⌉ in natural numbers. -/
theorem ceil_logb_four (D₀ : ℕ) : ⌈Real.logb 4 (D₀ : ℝ)⌉₊ = logFour D₀ := by
  have := Real.natCeil_logb_natCast 4 D₀
  simpa [logFour] using this

/-- m ≤ 4 D, because m ≤ 4^m ≤ 4 D. -/
theorem logFour_le_four_mul {D₀ : ℕ} (hD : 1 ≤ D₀) : logFour D₀ ≤ 4 * D₀ :=
  le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_clog_le_mul (b := 4) (by norm_num) hD)

/-- m ≥ 1 means D ≥ 2. -/
theorem two_le_of_clog {D₀ : ℕ} (h : 1 ≤ logFour D₀) : 2 ≤ D₀ := by
  by_contra hc
  have : logFour D₀ = 0 := Nat.clog_of_right_le_one (by omega) 4
  omega

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: rational parameters in the program text

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D";
proof of Corollary 31: "with L := ⌈cm⌉ and t := ⌈θm⌉". A program is a finite text, so it can hold c
and θ only if they are rational: c = a/b and θ = p/q (`RatParams`). For real c and θ the statements
follow by approximation (`exists_ratParams`). Corollary 26 is the case c = 21, θ = 1/9, with the
threshold 60 (`ratParams26`).

This file has the parameters, what a structure at the free pointer fr consists of (`structEnd`,
`Ready31`), what the routines ask of the limits (`Lim31`), the query with its specification and its
proof (`QuerySpec31`, `query31_meets`), and the text and the specification of the preprocessing
(`pre31Body`, `PreSpec31`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters -/

/-- The parameters in the program text: c = a/b > 10, θ = p/q in (0, 0.9), and the threshold m₀ ≥ 1
below which queries compute inner products. -/
structure RatParams where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  m₀ : ℕ
  hb : 1 ≤ b
  hq : 1 ≤ q
  hc : 10 * b < a
  hp : 1 ≤ p
  hθ : 10 * p < 9 * q
  hm₀ : 1 ≤ m₀

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-- L = ⌈(a/b) m⌉. -/
def RatParams.L (G : RatParams) (m : ℕ) : ℕ := (G.a * m + G.b - 1) / G.b
/-- t = ⌈(p/q) m⌉. -/
def RatParams.t (G : RatParams) (m : ℕ) : ℕ := (G.p * m + G.q - 1) / G.q

/-- 10 m ≤ L. -/
theorem RatParams.ten_le_L (G : RatParams) (m : ℕ) : 10 * m ≤ G.L m := by
  unfold RatParams.L
  rw [Nat.le_div_iff_mul_le G.hb]
  have h1 : 10 * G.b * m ≤ G.a * m := Nat.mul_le_mul_right _ G.hc.le
  have h2 : 10 * m * G.b = 10 * G.b * m := by ring
  have := G.hb
  omega

/-- t ≤ m. -/
theorem RatParams.t_le (G : RatParams) (m : ℕ) : G.t m ≤ m := by
  unfold RatParams.t
  have hq := G.hq
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : 10 * G.p * m ≤ 9 * G.q * m := Nat.mul_le_mul_right _ G.hθ.le
  have h2 : G.p * m ≤ G.q * m := by
    have e1 : 10 * G.p * m = 10 * (G.p * m) := by ring
    have e2 : 9 * G.q * m = 9 * (G.q * m) := by ring
    omega
  omega

theorem RatParams.L_mono (G : RatParams) {m m' : ℕ} (h : m ≤ m') : G.L m ≤ G.L m' := by
  unfold RatParams.L
  have := Nat.mul_le_mul_left G.a h
  exact Nat.div_le_div_right (by omega)

/-- a m ≤ b L. -/
theorem RatParams.am_le (G : RatParams) (m : ℕ) : G.a * m ≤ G.b * G.L m := by
  unfold RatParams.L
  have hb := G.hb
  have hdiv := Nat.div_add_mod (G.a * m + G.b - 1) G.b
  have hmod := Nat.mod_lt (G.a * m + G.b - 1) (by omega : 0 < G.b)
  omega

/-- p m ≤ q m. -/
theorem RatParams.pm_le (G : RatParams) (m : ℕ) : G.p * m ≤ G.q * m :=
  Nat.mul_le_mul_right _ (by have := G.hθ; omega)

/-- The parameters of Theorem 30. -/
def parOf (G : RatParams) (N D₀ : ℕ) : Sec2.Par := ⟨G.L (logFour D₀), logFour D₀, N⟩
/-- The switching order. -/
def switchOf31 (G : RatParams) (D₀ : ℕ) : ℕ := G.t (logFour D₀)
/-- The hypotheses of Theorem 30 at these parameters. -/
abbrev RatParams.Hyp (G : RatParams) (N D₀ : ℕ) : Prop := Hyp30 (parOf G N D₀) (switchOf31 G D₀)
/-- The cost (8) of the preprocessing of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.preCost (G : RatParams) (N D₀ : ℕ) : ℝ :=
  cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N
/-- The cost L ∑ α_d of a query of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.queryCost (G : RatParams) (D₀ : ℕ) : ℝ :=
  costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀)
/-- The first address after the block of Theorem 30. -/
abbrev RatParams.blockEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)
/-- The first address that is not used. -/
def structEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  if logFour D₀ < G.m₀ then fr + 3 else top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)

/-- Below the threshold a structure has three cells. -/
theorem structEnd_small (h : logFour D₀ < G.m₀) (N fr : ℕ) : structEnd G N D₀ fr = fr + 3 :=
  if_pos h

/-- For m ≥ m₀ a structure ends with the block of Theorem 30. -/
theorem structEnd_large (h : G.m₀ ≤ logFour D₀) (N fr : ℕ) :
    structEnd G N D₀ fr = G.blockEnd N D₀ fr :=
  if_neg (not_lt.2 h)

/-- The block of Theorem 30 begins after the first three cells. -/
theorem add_three_le_blockAt (N D₀ fr : ℕ) : fr + 3 ≤ blockAt N D₀ fr := by
  unfold blockAt
  omega

/-- The block of Theorem 30 is not empty. -/
theorem RatParams.blockAt_lt_blockEnd (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr < G.blockEnd N D₀ fr :=
  base_lt_top _ _ _

/-- The cells that a query of Theorem 30 writes lie in the block. -/
theorem RatParams.scratch_in_block (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr ≤ aWD (parOf G N D₀) (blockAt N D₀ fr) ∧
      aWD (parOf G N D₀) (blockAt N D₀ fr) + (3 * (parOf G N D₀).L + (parOf G N D₀).m)
        ≤ G.blockEnd N D₀ fr :=
  Sec4.scratch_in_block _ _ _

/-- A structure has at least three cells. -/
theorem add_three_le_structEnd (G : RatParams) (N D₀ fr : ℕ) : fr + 3 ≤ structEnd G N D₀ fr := by
  have hblock := add_three_le_blockAt N D₀ fr
  have hend := G.blockAt_lt_blockEnd N D₀ fr
  by_cases h : logFour D₀ < G.m₀
  · rw [structEnd_small h]
  · rw [structEnd_large (not_lt.1 h)]
    omega

/-- m ≤ L. -/
theorem logFour_le_levels (G : RatParams) (N D₀ : ℕ) : (parOf G N D₀).m ≤ (parOf G N D₀).L := by
  change logFour D₀ ≤ G.L (logFour D₀)
  have := G.ten_le_L (logFour D₀)
  omega

/-- The data structure of Theorem 30 for the padded matrices has been built in the cells after fr.
-/
abbrev Built31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (fr : ℕ) (μ : ℕ → ℤ) : Prop :=
  DSReady (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
    (paddedYAt N D₀ fr) (blockAt N D₀ fr) (padInnerCols (D (logFour D₀)) X)
    (padInnerRows (D (logFour D₀)) Y) μ

/-- **The cells from fr on hold what a query needs.** -/
structure Ready31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  small : logFour D₀ < G.m₀ → μ fr = 0
  large : G.m₀ ≤ logFour D₀ → μ fr = 1 ∧ μ (fr + 1) = blockAt N D₀ fr ∧ Built31 G X Y fr μ

/-- The limits that the two routines need. -/
structure Lim31 (lim : Limits) (G : RatParams) (N D₀ fr : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : structEnd G N D₀ fr ≤ lim.space
  pow : ((4 ^ logFour D₀ : ℕ) : ℤ) ≤ lim.word
  /-- For the computation of L and t. -/
  mword : ((G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word
  m0word : (G.m₀ : ℤ) ≤ lim.word
  ip : (D₀ : ℤ) * (U * U) ≤ lim.word
  large : G.m₀ ≤ logFour D₀ → Lim30 lim (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) U

/-- The numbers formed on the way to L fit in a word. -/
theorem Lim31.wordL (h : Lim31 lim G N D₀ fr U) : ((G.a * logFour D₀ + G.b : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.a * logFour D₀ + G.b ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- The numbers formed on the way to t fit in a word. -/
theorem Lim31.wordT (h : Lim31 lim G N D₀ fr U) : ((G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.p * logFour D₀ + G.q ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- **What both routines are given**: matrices X and Y with entries bounded by U, the addresses aX
and aY of their cells, which lie below the free pointer fr, and limits that suffice. -/
structure Input31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) : Prop where
  one_le_D : 1 ≤ D₀
  one_le_N : 1 ≤ N
  lim : Lim31 lim G N D₀ fr U
  absX : ∀ i j, |X i j| ≤ U
  absY : ∀ i j, |Y i j| ≤ U
  belowX : aX + N * D₀ ≤ fr
  belowY : aY + D₀ * N ≤ fr

theorem Input31.zero_le_U (h : Input31 lim G X Y aX aY fr U) : 0 ≤ U :=
  le_trans (abs_nonneg _) (h.absX ⟨0, h.one_le_N⟩ ⟨0, h.one_le_D⟩)

/-! ## The query: the text is query31Body -/

/-- The time of a query. -/
def tQuery31 (G : RatParams) (D₀ : ℕ) : ℕ :=
  (if logFour D₀ < G.m₀ then tIpAt D₀ else tQueryAt (G.L (logFour D₀)) (logFour D₀)
      (switchOf31 G D₀)) + 20

/-- query31 returns the entry (XY)[I, J], keeps the structure ready, and changes only cells of the
structure behind its first three. -/
def QuerySpec31 (lim : Limits) (P : Program) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N), Input31 lim G X Y aX aY fr U → Ready31 G X Y aX aY fr μ →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
        (tQuery31 G D₀) fun r μ' =>
      r = (X * Y) I J ∧ Ready31 G X Y aX aY fr μ' ∧
          SameOutside μ μ' (fr + 3) (structEnd G N D₀ fr - (fr + 3))

/-- A query to the data structure of Theorem 30 changes only cells of its block, so that the
structure stays ready. -/
theorem Ready31.of_query (h : Ready31 G X Y aX aY fr μ) (bX : aX + N * D₀ ≤ fr)
    (bY : aY + D₀ * N ≤ fr) (hm : G.m₀ ≤ logFour D₀) (hkept : ∀ a < blockAt N D₀ fr, μ' a = μ a)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' := by
  have hb0 := add_three_le_blockAt N D₀ fr
  obtain ⟨hflag, hbase, -⟩ := h.large hm
  exact ⟨h.matX.congr_below hkept (by omega), h.matY.congr_below hkept (by omega),
    fun hm' => absurd hm (by omega),
    fun _ => ⟨(hkept _ (by omega)).trans hflag, (hkept _ (by omega)).trans hbase, hDS⟩⟩

/-- query31 reads the flag and calls the query of Theorem 30 if it is 1 and the inner product
otherwise; it returns the entry (XY)[I, J] and keeps the structure ready. -/
theorem query31_meets (G : RatParams) (hP : P[Proc.query31]? = some query31Body)
    (hq : QueryAtSpec lim P) (hip : IpAtSpec lim P) : QuerySpec31 lim P G := by
  intro N D₀ aX aY fr X Y U μ I J hin hR
  have hlim := hin.lim
  have bX := hin.belowX
  have bY := hin.belowY
  refine fun d hd => ⟨query31Body, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hU0 := hin.zero_le_U
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  unfold query31Body
  -- if mem[fr] = 1
  refine Ends.iteLast (fun hflag => ?_) (fun hflag => ?_) (hT := by simp [tQuery31])
  · -- the data structure has been built: return queryAt(I, J, mem[fr + 1])
    have hlarge : G.m₀ ≤ logFour D₀ := by
      by_contra hc
      have hzero := hR.small (by omega)
      have hone : μ fr = 1 := by simpa using hflag
      omega
    obtain ⟨-, hbase, hDS⟩ := hR.large hlarge
    have haddr : ((fr : ℤ) + 1).toNat = fr + 1 := by omega
    refine Ends.callTo
      (hq (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
        (paddedYAt N D₀ fr) (blockAt N D₀ fr) _ _ U μ I J (G.t_le _) (hlim.large hlarge)
        (abs_padInnerCols_le hin.absX hU0) (abs_padInnerRows_le hin.absY hU0) hDS _ (by omega)) ?_
      (by light_side [haddr, hbase])
      (hT := by simp [tQuery31, if_neg (not_lt.mpr hlarge), parOf]; omega)
    rintro r μ' ⟨hr, hDS', hout⟩
    have hscratch := G.scratch_in_block N D₀ fr
    have hb0 := add_three_le_blockAt N D₀ fr
    have htop := structEnd_large hlarge N fr
    refine ⟨?_, hR.of_query bX bY hlarge (fun a ha => hout a (by omega)) hDS',
      fun a ha => hout a (by omega)⟩
    -- padding changes no entry of the product
    exact hr.trans (congrFun (congrFun
      (Corollary26.padding (D (logFour D₀)) (le_D_logFour D₀) X Y) I) J)
  · -- m is below the threshold: return the inner product ipAt(I, J, N, D, aX, aY)
    have hsmall : logFour D₀ < G.m₀ := by
      by_contra hc
      exact hflag (by simpa using (hR.large (by omega)).1)
    refine Ends.callTo (hip N D₀ aX aY X Y U μ I J hin.one_le_D hR.matX hR.matY hin.absX hin.absY
      (by omega) (by omega) hlim.ip _ (by omega)) ?_
      (hT := by simp [tQuery31, if_pos hsmall]; omega)
    rintro r μ' ⟨hr, rfl⟩
    exact ⟨hr, hR, .refl⟩

/-! ## The preprocessing: text and interface -/

/-- The time of ceilMul: it counts up to ⌈a m / b⌉. -/
def tCeilMul (a m : ℕ) : ℕ := 20 * (a * m) + 40

/-- Procedure number pn returns ⌈a m / b⌉ on the argument m, and changes no cell. -/
def CeilMulSpec (lim : Limits) (P : Program) (pn a b : ℕ) : Prop :=
  ∀ (m : ℕ) (μ : ℕ → ℤ), ((a * m + b : ℕ) : ℤ) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P pn d [m] μ (tCeilMul a m) fun r μ' => r = ((a * m + b - 1) / b : ℕ) ∧ μ' = μ

namespace Pre31

/-- The locals of pre31. The first five are its arguments N, D, aX, aY, fr. Then come m, 4^m, L, t,
the addresses of the padded matrices, the base address b0 of the block of Theorem 30, a result that
is not used, and the product N 4^m. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev MatX : ℕ := 2
@[inherit_doc Size] abbrev MatY : ℕ := 3
@[inherit_doc Size] abbrev Free : ℕ := 4
@[inherit_doc Size] abbrev Log : ℕ := 5
@[inherit_doc Size] abbrev Padded : ℕ := 6
@[inherit_doc Size] abbrev Levels : ℕ := 7
@[inherit_doc Size] abbrev Switch : ℕ := 8
@[inherit_doc Size] abbrev PadX : ℕ := 9
@[inherit_doc Size] abbrev PadY : ℕ := 10
@[inherit_doc Size] abbrev Block : ℕ := 11
@[inherit_doc Size] abbrev Res : ℕ := 12
@[inherit_doc Size] abbrev Area : ℕ := 13

end Pre31

open Pre31 in
/-- The first part of pre31 for m ≥ m₀: L, t, the addresses, and the padded matrices. -/
def prePad31 : Stmt :=
  .set Padded (M (v Free +' k 2)) ;;
  .call Proc.levels31 [v Log] Levels ;;
  .call Proc.switch31 [v Log] Switch ;;
  .set PadX (v Free +' k 3) ;;
  .set Area (v Size *' v Padded) ;;
  .set PadY (v PadX +' v Area) ;;
  .set Block (v PadY +' v Area) ;;
  .call Proc.padX [v Size, v Dim, v Padded, v MatX, v PadX] Res ;;
  .call Proc.copy [v MatY, v PadY, v Dim *' v Size] Res ;;
  .call Proc.fill [v PadY +' v Dim *' v Size, (v Padded -' v Dim) *' v Size, k 0] Res

open Pre31 in
/-- The second part: the preprocessing of Theorem 30, the base address and the flag 1. -/
def preBuild31 : Stmt :=
  .call Proc.preCore [v Levels, v Log, v Switch, v Size, v Padded, v PadX, v PadY, v Block] Res ;;
  .store (v Free +' k 1) (v Block) ;;
  .store (v Free) (k 1)

/-- The part of pre31 for m ≥ m₀. -/
def preLarge31 : Stmt := prePad31 ;; preBuild31

open Pre31 in
/-- pre31(N, D, aX, aY, fr): m and 4^m; for m < m₀ the flag 0, for m ≥ m₀ preLarge31. -/
def pre31Body (G : RatParams) : Stmt :=
  .call Proc.log4 [v Dim, v Free +' k 2] Log ;;
  .ite (v Log <' k G.m₀) (.store (v Free) (k 0)) preLarge31

/-- The time of the preprocessing; c is the constant of the shared stage. -/
def tPre31 (c : ℕ) (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tLog4 (logFour D₀) + 30 +
    if logFour D₀ < G.m₀ then 0 else
      tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀))
        + tCopy (D₀ * N) + tFill ((D (logFour D₀) - D₀) * N)
        + tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 120

/-- pre31 prepares the cells from fr on, about which nothing is assumed, for queries to XY. -/
def PreSpec31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ), Input31 lim G X Y aX aY fr U → MatAt μ aX X → MatAt μ aY Y →
    ∀ d, d + (G.L (logFour D₀) + 7) ≤ lim.depth → Meets lim P Proc.pre31 d [N, D₀, aX, aY, fr] μ
        (tPre31 c G N D₀) fun _ μ' =>
      Ready31 G X Y aX aY fr μ' ∧ SameOutside μ μ' fr (structEnd G N D₀ fr - fr)

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: ⌈a m / b⌉ by counting

Proof of Corollary 26: "Let L := 21m and t := ⌈m/9⌉"; proof of Corollary 31: "with L := ⌈cm⌉ and t
:= ⌈θm⌉". For rational c = a/b the number ⌈a m / b⌉ is found without division: count in steps of b
up to a m. The numbers a and b are constants of the program text.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

namespace CeilMul

/-- The locals of ceilMul: the argument m, which the result replaces; the product a m; a counter
that goes up in steps of b; and the number of its steps. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Goal : ℕ := 1
@[inherit_doc Arg] abbrev Reached : ℕ := 2
@[inherit_doc Arg] abbrev Steps : ℕ := 3

end CeilMul

open CeilMul in
/-- ceilMul(m) counts up to a m in steps of b. For m = 0 the result is 0, and the constant a is not
touched (it need not fit in a word then). -/
def ceilMulBody (a b : ℕ) : Stmt :=
  .ite (v Arg =' k 0) .skip
    (.set Goal (k a *' v Arg) ;; .set Reached (k 0) ;; .set Steps (k 0) ;;
      .while (v Reached <' v Goal)
        (.set Reached (v Reached +' k b) ;; .set Steps (v Steps +' k 1)) ;;
      .set Arg (v Steps))

theorem ceilMul_meets {lim : Limits} {P : Program} {pn a b : ℕ} (hb : 1 ≤ b)
    (hP : P[pn]? = some (ceilMulBody a b)) : CeilMulSpec lim P pn a b := by
  intro m μ hw
  refine fun d _ => ⟨ceilMulBody a b, hP, ?_⟩
  unfold ceilMulBody tCeilMul
  -- if m = 0
  refine Ends.iteLast (fun h0 => ?_) (fun h0 => ?_)
  · -- return m
    obtain rfl : m = 0 := by simpa using h0
    exact Ends.skip ⟨by simp [Nat.div_eq_of_lt (by omega : b - 1 < b)], rfl⟩
  · have hm : m ≠ 0 := by simpa using h0
    have hax : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
    have hxZ : (a : ℤ) * m = (a * m : ℕ) := by push_cast; rfl
    generalize a * m = x at hw hax hxZ ⊢
    have hlt : ∀ i, i < (x + b - 1) / b ↔ i * b < x := fun i => Nat.lt_ceilDiv_iff hb
    have hnx : (x + b - 1) / b ≤ x := by
      by_contra hc
      have := (hlt x).1 (by omega)
      have := Nat.le_mul_of_pos_right x hb
      omega
    generalize (x + b - 1) / b = n at hlt hnx ⊢
    -- am := a * m ; c := 0 ; steps := 0
    light_set x using hxZ
    light_set 0
    light_set 0
    -- while c < am: c := c + b ; steps := steps + 1.  Before round i, c = i b and steps = i.
    refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [m, x, ((i * b : ℕ) : ℤ), i], μ⟩) n
      (by simp) ?round ?done (hT := le_rfl))
    case round =>
      rintro i _ hi rfl
      have hbi := (hlt i).1 hi
      rw [Nat.succ_mul]
      generalize i * b = c at hbi ⊢
      exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩
    case done =>
      rintro _ rfl
      have hbn := mt (hlt n).2 (lt_irrefl n)
      generalize n * b = c at hbn ⊢
      -- return steps
      exact ⟨by light_side, by simp; omega, Ends.setTo (n : ℤ) ⟨rfl, rfl⟩⟩

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: the preprocessing, with rational parameters

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D with
zero columns of X and zero rows of Y." Proof of Corollary 31: "We repeat the proof of Corollary 26
with L := ⌈cm⌉ and t := ⌈θm⌉". Then the preprocessing of Theorem 30 on the padded matrices; "for
smaller m the corollary again holds trivially".

The routine meets its specification (`pre31_meets`). It computes m and branches. Below the threshold
it writes the flag 0 (`PreInput31.ready_small`). From the threshold on it computes L, t and the
addresses, pads X, and pads Y by a copy and a fill with zeros (`prePad31_ends`,
`matAt_padInnerRows`); then it calls the preprocessing of Theorem 30 and writes the base address and
the flag 1 (`preBuild31_ends`, `PreInput31.ready_large`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## What the routine is given, and what it leaves -/

/-- The routines that the preprocessing calls meet their specifications. -/
structure PreCalls31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop where
  log4 : Log4Spec lim P
  levels : CeilMulSpec lim P Proc.levels31 G.a G.b
  switch : CeilMulSpec lim P Proc.switch31 G.p G.q
  padX : PadXSpec lim P
  copy : CopySpec lim P
  fill : FillSpec lim P
  preCore : PreCoreSpec lim P c

/-- What the preprocessing is given: besides what both routines are given, the matrices X and Y
stand at aX and aY. -/
structure PreInput31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) (μ : ℕ → ℤ) : Prop
    extends Input31 lim G X Y aX aY fr U where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y

/-- Below the threshold the flag 0 is all that a query needs. -/
theorem PreInput31.ready_small (h : PreInput31 lim G X Y aX aY fr U μ) (hm : logFour D₀ < G.m₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 0) : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY, fun _ => hflag,
    fun hm' => absurd hm' (by omega)⟩

/-- From the threshold on a query needs the flag 1, the base address, and the data structure of
Theorem 30 for the padded matrices. -/
theorem PreInput31.ready_large (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 1) (hbase : μ' (fr + 1) = blockAt N D₀ fr)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY,
    fun hm' => absurd hm (by omega), fun _ => ⟨hflag, hbase, hDS⟩⟩

/-- **Y with zero rows**: a copy of Y followed by zeros is the padded matrix. -/
theorem matAt_padInnerRows {F a : ℕ} (mY : MatAt μ aY Y)
    (hcopy : ∀ i < D₀ * N, μ' (a + i) = μ (aY + i))
    (hzero : ∀ i < (F - D₀) * N, μ' (a + D₀ * N + i) = 0) : MatAt μ' a (padInnerRows F Y) := by
  intro i j
  unfold padInnerRows
  by_cases hi : (i : ℕ) < D₀
  · rw [dif_pos hi, Nat.add_assoc, hcopy _ (Nat.mul_add_lt_mul hi j.isLt), ← Nat.add_assoc]
    exact mY ⟨i, hi⟩ j
  · have hrow : (i : ℕ) * N = D₀ * N + ((i : ℕ) - D₀) * N := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (not_lt.mp hi)]
    have hidx := Nat.mul_add_lt_mul (by have := i.isLt; omega : (i : ℕ) - D₀ < F - D₀) j.isLt
    rw [dif_neg hi, hrow, ← Nat.add_assoc, Nat.add_assoc (a + D₀ * N), hzero _ hidx]

/-! ## From the threshold on -/

/-- The areas from the free pointer on: fr, fr + 1, fr + 2 | X' | Y' | the block of Theorem 30 from
b0 on. F = 4^m is the padded inner dimension, and R the number of cells in the zero rows of Y'. -/
structure Areas31 (lim : Limits) (N D₀ fr F R : ℕ) : Prop where
  F_eq : F = D (logFour D₀)
  R_eq : R = (F - D₀) * N
  base : blockAt N D₀ fr = fr + 3 + N * F + N * F
  base_lt : blockAt N D₀ fr < lim.space
  D_le : D₀ ≤ F
  rows : D₀ * N + R = N * F
  F_le : F ≤ N * F

theorem PreInput31.areas (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀) :
    Areas31 lim N D₀ fr (D (logFour D₀)) ((D (logFour D₀) - D₀) * N) where
  F_eq := rfl
  R_eq := rfl
  base := rfl
  base_lt := (G.blockAt_lt_blockEnd N D₀ fr).trans_le (structEnd_large hm N fr ▸ h.lim.space)
  D_le := le_D_logFour D₀
  rows := by rw [← Nat.add_mul, Nat.add_sub_cancel' (le_D_logFour D₀), Nat.mul_comm]
  F_le := Nat.le_mul_of_pos_left _ h.one_le_N

/-- The time of prePad31. -/
def tPrePad31 (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀)) + tCopy (D₀ * N)
    + tFill ((D (logFour D₀) - D₀) * N) + 60

/-- The state after prePad31: the locals hold the parameters and the addresses, the padded matrices
stand at their places, and only cells between fr and b0 have changed. -/
def Padded31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY fr : ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [N, D₀, aX, aY, fr, logFour D₀, (D (logFour D₀) : ℕ), (G.L (logFour D₀) : ℕ),
      (G.t (logFour D₀) : ℕ), (paddedXAt fr : ℕ), (paddedYAt N D₀ fr : ℕ), (blockAt N D₀ fr : ℕ), r,
      (N * D (logFour D₀) : ℕ)], μ'⟩ ∧
    MatAt μ' (paddedXAt fr) (padInnerCols (D (logFour D₀)) X) ∧
    MatAt μ' (paddedYAt N D₀ fr) (padInnerRows (D (logFour D₀)) Y) ∧
    SameOutside μ μ' fr (blockAt N D₀ fr - fr)

/-- **Setting up**: L, t, the addresses, and the padded matrices. The cell fr + 2 holds 4^m. -/
theorem prePad31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) :
    Ends lim P d prePad31
      ⟨frame [N, D₀, aX, aY, fr, logFour D₀], Function.update μ (fr + 2) ((D (logFour D₀) : ℕ) : ℤ)⟩
      (tPrePad31 G N D₀) (Padded31 G X Y aX aY fr μ) := by
  have A := h.areas hm
  unfold prePad31 tPrePad31 Padded31 paddedXAt paddedYAt
  rw [A.base]
  generalize D (logFour D₀) = F at A ⊢
  generalize (F - D₀) * N = R at A ⊢
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = Function.update μ (fr + 2) ((F : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hμ₁]
  obtain ⟨-, hR, hb0, hb0lt, hDF, hrows, hFN⟩ := A
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hD := h.one_le_D
  have hbX := h.belowX
  have hbY := h.belowY
  have hRZ : ((F : ℤ) - D₀) * N = R := by rw [hR]; push_cast [Nat.cast_sub hDF]; rfl
  have hread : μ₁ (fr + 2) = F := by rw [hμ₁]; exact Function.update_self ..
  have hout₁ : SameOutside μ μ₁ (fr + 2) 1 := hμ₁ ▸ SameOn.refl.write (by omega) _
  have hkept₁ : ∀ b < fr, μ₁ b = μ b := fun b hb => hout₁ b (.inl (by omega))
  have haddr : ((fr : ℤ) + 2).toNat = fr + 2 := by omega
  -- F := mem[fr + 2]
  light_set F using haddr, hread
  -- L := ⌈a m / b⌉
  light_call (C.levels (logFour D₀) μ₁ h.lim.wordL _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- t := ⌈p m / q⌉
  light_call (C.switch (logFour D₀) μ₁ h.lim.wordT _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- aX' := fr + 3 ; NF := N * F ; aY' := aX' + NF ; b0 := aY' + NF
  light_set (fr + 3 : ℕ)
  light_set (N * F : ℕ)
  light_set (fr + 3 + N * F : ℕ)
  light_set (fr + 3 + N * F + N * F : ℕ)
  -- padX(N, D, F, aX, aX')
  light_call (C.padX N D₀ F aX (fr + 3) X μ₁ hDF (by omega)
    (h.matX.congr_below hkept₁ hbX) (by omega) (by omega) _ (by omega)) with - μ₂ ⟨hpadX, hout₂⟩
  -- copy(aY, aY', D N)
  light_call (C.copy aY (fr + 3 + N * F) (D₀ * N) μ₂ (by omega) (by omega) (by omega)
    (.inl (by omega)) _ (by omega)) with - μ₃ ⟨hcopy, hout₃⟩
  -- fill(aY' + D N, (F - D) N, 0)
  light_call (C.fill (fr + 3 + N * F + D₀ * N) R 0 μ₃ (by omega) (by omega) _
    (by omega)) using hRZ with r μ₄ ⟨hfill, hout₄⟩
  refine ⟨r, μ₄, rfl, ?_, ?_, fun b hb => ?_⟩
  · exact hpadX.congr fun b _ hb => by rw [hout₄ b (.inl (by omega)), hout₃ b (.inl (by omega))]
  · refine matAt_padInnerRows (h.matY.congr_below hkept₁ hbY) (fun i hi => ?_) (hR ▸ hfill)
    rw [hout₄ _ (.inl (by omega)), hcopy i hi, hout₂ _ (.inl (by omega))]
  · rw [hout₄ b (by omega), hout₃ b (by omega), hout₂ b (by omega), hout₁ b (by omega)]

/-- **The preprocessing of Theorem 30** on the padded matrices, the base address and the flag 1. -/
theorem preBuild31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) {σ : State}
    (hσ : Padded31 G X Y aX aY fr μ σ) :
    Ends lim P d preBuild31 σ (tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 60) fun σ' =>
      Ready31 G X Y aX aY fr σ'.mem ∧ SameOutside μ σ'.mem fr (structEnd G N D₀ fr - fr) := by
  obtain ⟨r, μ₄, rfl, mX, mY, hout₄⟩ := hσ
  have hb0 := (h.areas hm).base
  have hb0lt := (h.areas hm).base_lt
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hb0top := G.blockAt_lt_blockEnd N D₀ fr
  have hfr3 := add_three_le_structEnd G N D₀ fr
  unfold preBuild31
  -- preCore(L, m, t, N, F, aX', aY', b0)
  light_call (C.preCore (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
      (paddedYAt N D₀ fr)
    (blockAt N D₀ fr) _ _ U μ₄ (G.t_le _) (h.lim.large hm) (abs_padInnerCols_le h.absX h.zero_le_U)
    (abs_padInnerRows_le h.absY h.zero_le_U) mX mY
    (by change fr + 3 + N * D (logFour D₀) ≤ _; omega)
    (by change fr + 3 + N * D (logFour D₀) + D (logFour D₀) * N ≤ _
        rw [Nat.mul_comm (D (logFour D₀)) N]; omega) _
    (by change d + 1 + (G.L (logFour D₀) + 6) ≤ _; omega)) using parOf, switchOf31, Sec2.Par.D
    with - μ₅ ⟨hDS, hout₅⟩
  have hout₅ : SameOutside μ₄ μ₅ (blockAt N D₀ fr) (G.blockEnd N D₀ fr - blockAt N D₀ fr) := hout₅
  -- mem[fr + 1] := b0
  light_store (fr + 1) (blockAt N D₀ fr)
  -- mem[fr] := 1
  light_store fr 1
  -- outside the cells from fr to the end of the block nothing has changed
  have hsame : SameOutside μ μ₅ fr (structEnd G N D₀ fr - fr) := by
    rw [structEnd_large hm]
    exact fun b hb => (hout₅ b (by omega)).trans (hout₄ b (by omega))
  dsimp only
  refine ⟨h.ready_large hm (fun b (hb : b < fr) => ?_) (Function.update_self ..) ?_
    (dsReady_congr hDS fun a ha => ?_), (hsame.write (by omega) _).write (by omega) _⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsame b (.inl hb)]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## The routine -/

theorem pre31_meets {c : ℕ} (G : RatParams) (hP : P[Proc.pre31]? = some (pre31Body G))
    (C : PreCalls31 lim P c G) : PreSpec31 lim P c G :=
        by
  intro N D₀ aX aY fr X Y U μ hin mX mY
  have h : PreInput31 lim G X Y aX aY fr U μ := ⟨hin, mX, mY⟩
  have hlim := hin.lim
  refine fun d hd => ⟨pre31Body G, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  have hm₀word := hlim.m0word
  have hmword : (logFour D₀ : ℤ) ≤ lim.word := by
    have : logFour D₀ ≤ G.a * logFour D₀ := Nat.le_mul_of_pos_left _ (by have := G.hc; omega)
    exact le_trans (by exact_mod_cast (by omega :
      logFour D₀ ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) hlim.mword
  unfold pre31Body
  -- m := log4(D, fr + 2), which writes 4^m to the cell fr + 2
  refine Ends.callToThen (C.log4 D₀ (fr + 2) μ (by omega) hlim.pow hmword _ (by omega)) ?_
    (hT := by simp [tPre31, logFour]; omega)
  rintro _ _ ⟨rfl, rfl⟩
  -- if m < m₀
  refine Ends.iteLast (fun hsmall => ?_) (fun hlarge => ?_) (hT := by simp [tPre31, logFour]; omega)
  · -- mem[fr] := 0
    have hm : logFour D₀ < G.m₀ := by simpa [logFour] using hsmall
    have htop : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    refine Ends.storeTo fr 0 ⟨h.ready_small hm (fun b (hb : b < fr) => ?_)
      (Function.update_self ..), ?_⟩ (hT := by simp [tPre31, logFour]; omega)
    · change Function.update (Function.update μ _ _) fr 0 b = μ b
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [htop]
      exact (SameOn.refl.write (by omega) _).write (by omega) _
  · have hm : G.m₀ ≤ logFour D₀ := by simpa [logFour] using hlarge
    -- the padded matrices, then the data structure of Theorem 30
    refine Ends.next (tPrePad31 G N D₀) ((prePad31_ends C h hm hd).mono le_rfl fun σ hσ =>
      (preBuild31_ends C h hm hd hσ).mono ?_ fun _ hQ => hQ) ?_
    all_goals
      simp only [tPre31, tPrePad31, if_neg (not_lt.mpr hm)]
      simp [logFour]
      omega

end Light.Sec4

end
end

section

/-!
# Section 4.4, the data structure: the two main procedures for the layout of the statements

The input is N, D, X, Y (`ThinPair.input []`), as in the statements of the corollaries; the free
pointer is the first cell after it. The texts `preMain31Body` and `queryMain31Body` serve all
rational parameters c and θ. Each reads N and D, computes the address of Y and the free pointer, and
calls the relocatable routine: `preMain31_meets` for the preprocessing, `queryMain31_meets` for a
query. Between them the memory satisfies `InputReady31`. The relocatable routines enter through
their specifications `PreSpec31` and `QuerySpec31`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The texts -/

namespace Main31

/-- The locals of the two main procedures: the answer, which in a query is at first the row I, and
the column J; then N, D, the product N D, the address of Y, the free pointer, and in the
preprocessing the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Col : ℕ := 1
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Area : ℕ := 4
@[inherit_doc Ans] abbrev MatY : ℕ := 5
@[inherit_doc Ans] abbrev Free : ℕ := 6
@[inherit_doc Ans] abbrev Res : ℕ := 7

end Main31

open Main31 in
/-- The main procedure of the preprocessing: read the sizes, compute the two addresses, call pre31,
answer 1. -/
def preMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.pre31 [v Size, v Dim, k 2, v MatY, v Free] Res ;;
  .set Ans (k 1)

open Main31 in
/-- The main procedure of a query (I, J): the same five assignments, then call query31. -/
def queryMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.query31 [v Ans, v Col, v Size, v Dim, k 2, v MatY, v Free] Ans

/-- The free pointer behind the input. -/
def inputEnd (N D₀ : ℕ) : ℕ := 2 + N * D₀ + N * D₀

/-! ## What they do -/

/-- **The memory holds the input and what a query needs.** -/
structure InputReady31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D₀
  ready : Ready31 G X Y 2 (2 + N * D₀) (inputEnd N D₀) μ

/-- **The main procedure of the preprocessing** leaves a memory that is ready for queries. -/
theorem preMain31_meets {c : ℕ} (hP : P[Proc.preMain31]? = some preMain31Body)
    (hpre : PreSpec31 lim P c G) (hD : 1 ≤ D₀) (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : G.L (logFour D₀) + 9 ≤ lim.depth) (μ : ℕ → ℤ)
    (h0 : μ 0 = N) (h1 : μ 1 = D₀) (hmX : MatAt μ 2 X) (hmY : MatAt μ (2 + N * D₀) Y) :
    Meets lim P Proc.preMain31 1 [0, 0] μ (tPre31 c G N D₀ + 30) fun _ μ' => InputReady31 G X Y
        μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using h0
  light_set D₀ using h1
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Res := pre31(Size, Dim, 2, MatY, Free)
  light_call (hpre N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ
    { one_le_D := hD, one_le_N := hN, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega } hmX (harea ▸ hmY) _
      (by omega)) with r μ' ⟨hready, hsame⟩
  -- Ans := 1
  light_set 1
  subst harea
  exact ⟨(hsame 0 (Or.inl (by omega))).trans h0, (hsame 1 (Or.inl (by omega))).trans h1, hready⟩

/-- **The main procedure of a query** returns the entry and keeps the memory ready. -/
theorem queryMain31_meets (hP : P[Proc.queryMain31]? = some queryMain31Body)
    (hq : QuerySpec31 lim P G) (hD : 1 ≤ D₀) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : 5 ≤ lim.depth) (μ : ℕ → ℤ)
    (hM : InputReady31 G X Y μ) (I J : Fin N) :
    Meets lim P Proc.queryMain31 1 [((I : ℕ) : ℤ), ((J : ℕ) : ℤ)] μ (tQuery31 G D₀ + 30)
      fun r μ' => r = (X * Y) I J ∧ InputReady31 G X Y μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using hM.cellN
  light_set D₀ using hM.cellD
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Ans := query31(I, J, Size, Dim, 2, MatY, Free)
  light_call (hq N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ I J
    { one_le_D := hD, one_le_N := I.pos, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega }
    (harea ▸ hM.ready) _ (by omega)) with r μ' ⟨hr, hready, hsame⟩
  subst harea
  exact ⟨by simpa using hr, (hsame 0 (Or.inl (by omega))).trans hM.cellN,
    (hsame 1 (Or.inl (by omega))).trans hM.cellD, hready⟩

end Light.Sec4

end
end

section

/-!
# Rational parameters for Corollary 31

Corollary 31 has real parameters `c > 10` and `0 < θ < 0.9`, and a real `ε < R_c(γ)` with
`γ = θ ln(1/ρ_c)/ln 4`. A program can only contain rational numbers. This file shows that the
parameters can be replaced by rational ones without loss (`exists_rat_params`): first a rational
`c' > c` so close to `c` that `ε` is still below `R_{c'}(γ)`, by continuity (`continuousAt_Rc`);
then a rational `θ' < θ` so close to `θ` that the exponent `γ` of `c'` and `θ'` is still at least
that of `c` and `θ`. A smaller `θ` makes `q` smaller and `R_{c'}(γ)` larger. The file also writes
the numbers `⌈c m⌉` and `⌈θ m⌉` for rational parameters in integer arithmetic (`levelsOf_div`,
`switchOf_div`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- Between two real numbers, the smaller of which is not negative, lies a quotient of two natural
numbers. -/
private lemma exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a b : ℕ, 1 ≤ b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
  have hr : 0 ≤ r := by exact_mod_cast hx.trans hxr.le
  have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = r := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)]
  exact ⟨r.num.toNat, r.den, r.den_pos, hcast ▸ hxr, hcast ▸ hry⟩

/-- With `θ` fixed, `R_c(γ)` is continuous in `c`. -/
private lemma continuousAt_Rc {c θ : ℝ} (hc : 10 < c) (hθ : 0 < θ) :
    ContinuousAt (fun x : ℝ => Rc x (gammaOf x θ)) c := by
  have hc0 : c ≠ 0 := by linarith
  have hc9 : (c - 1) / 9 ≠ 0 := by linarith
  have hgamma : ContinuousAt (fun x : ℝ => gammaOf x θ) c := by
    simp only [gammaOf, one_div_rhoC]
    exact (continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).div_const 9).log hc9)).div_const _
  have hentropy : ContinuousAt (fun x : ℝ => entropy (1 / x)) c :=
    entropy_continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hc0)
  have hlnΛ : ContinuousAt (fun x : ℝ => lnΛ x (gammaOf x θ)) c := by
    unfold lnΛ
    fun_prop
  exact continuousAt_const.div hlnΛ (lnΛ_pos c _ hc.le (corollary_31_gamma_pos c θ hc hθ).le).ne'

/-- The rational numbers `a/b` and `p/q` can take the place of the parameters `c` and `θ` of
Corollary 31, for the same `ε`. -/
structure RatApprox (c θ ε : ℝ) (a b p q : ℕ) : Prop where
  b_pos : 1 ≤ b
  q_pos : 1 ≤ q
  /-- `a/b > 10`, in the natural numbers. -/
  ratio_gt : 10 * b < a
  /-- `p/q > 0`, in the natural numbers. -/
  p_pos : 1 ≤ p
  /-- `p/q < 0.9`, in the natural numbers. -/
  switch_lt : 10 * p < 9 * q
  /-- The hypotheses of Corollary 31 hold for `a/b`, `p/q` and `ε`. -/
  admissible : Admissible ((a : ℝ) / b) ((p : ℝ) / q) ε
  /-- The exponent `γ` does not get smaller. -/
  gamma_le : gammaOf c θ ≤ gammaOf ((a : ℝ) / b) ((p : ℝ) / q)
  /-- The exponent `q` does not get larger. -/
  qOf_le : qOf ((p : ℝ) / q) ≤ qOf θ

/-- A rational `c' = a/b` above `c` for which `ε` is still below `R_{c'}(γ)`, at the same `θ`. -/
private lemma exists_rat_ratio {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b : ℕ, 1 ≤ b ∧ c < (a : ℝ) / b ∧ ε < Rc ((a : ℝ) / b) (gammaOf ((a : ℝ) / b) θ) := by
  have hc := h.c_gt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_Rc hc h.θ_pos).tendsto.eventually_const_lt h.thin)
  obtain ⟨a, b, hb, hca, hac⟩ := exists_nat_div_btwn (x := c) (y := c + δ) (by linarith)
    (by linarith)
  exact ⟨a, b, hb, hca, hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)⟩

/-- **Rational parameters suffice.** For `c`, `θ`, `ε` as in Corollary 31 there are rational numbers
`c' = a/b > c` and `θ' = p/q < θ` that satisfy the hypotheses of the corollary with the same `ε`,
and whose exponents are no worse: `γ(c', θ') ≥ γ(c, θ)` and `q(θ') ≤ q(θ)`. -/
theorem exists_rat_params {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b p q : ℕ, RatApprox c θ ε a b p q := by
  obtain ⟨a, b, hb, hca, hε'⟩ := exists_rat_ratio h
  obtain ⟨hc, hθ0, hθ1, -⟩ := h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (10 : ℝ) < (a : ℝ) / b := hc.trans hca
  have hlog' := log_inv_rhoC_pos hc'
  -- a rational `θ'` between `θ ln(1/ρ_c)/ln(1/ρ_{c'})` and `θ`
  have hlow : θ * Real.log (1 / rhoC c) / Real.log (1 / rhoC ((a : ℝ) / b)) < θ :=
    (div_lt_iff₀ hlog').2 (mul_lt_mul_of_pos_left (log_inv_rhoC_lt hc hca) hθ0)
  obtain ⟨p, q, hq, hlp, hpθ⟩ := exists_nat_div_btwn
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le) hlow
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hθ'0 : (0 : ℝ) < (p : ℝ) / q :=
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le).trans_lt hlp
  have hθ'1 : (p : ℝ) / q < 0.9 := hpθ.trans hθ1
  -- `γ` gets smaller with `θ`, so `R_{c'}(γ)` gets larger
  have hγ' := corollary_31_gamma_pos _ _ hc' hθ'0
  have hγlt : gammaOf ((a : ℝ) / b) ((p : ℝ) / q) < gammaOf ((a : ℝ) / b) θ :=
    gammaOf_strictMono _ hc' hpθ
  have hthin := hε'.trans (Rc_strictAntiOn_right _ hc'.le (Set.mem_Ici.2 hγ'.le)
    (Set.mem_Ici.2 (hγ'.trans hγlt).le) hγlt)
  refine ⟨a, b, p, q, hb, hq, ?_, ?_, ?_, ⟨hc', hθ'0, hθ'1, hthin⟩, ?_,
    (qOf_strictMonoOn ⟨hθ'0.le, hθ'1.le⟩ ⟨hθ0.le, hθ1.le⟩ hpθ).le⟩
  · exact_mod_cast (lt_div_iff₀ hb').1 hc'
  · exact Nat.pos_of_ne_zero fun hp => by simp [hp] at hθ'0
  · have hpq : (10 : ℝ) * p < 9 * q := by linarith [(div_lt_iff₀ hq').1 hθ'1]
    exact_mod_cast hpq
  · exact div_le_div_of_nonneg_right ((div_lt_iff₀ hlog').1 hlp).le log_four_pos.le

/-- `L = ⌈c m⌉` for a rational `c = a/b`. -/
theorem levelsOf_div (a m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    levelsOf ((a : ℝ) / b) m = (a * m + b - 1) / b := by
  unfold levelsOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (a * m) hb]
  congr 1
  push_cast
  ring

/-- `t = ⌈θ m⌉` for a rational `θ = p/q`. -/
theorem switchOf_div (p m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    switchOf ((p : ℝ) / q) m = (p * m + q - 1) / q := by
  unfold switchOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (p * m) hq]
  congr 1
  push_cast
  ring

end ThreeSumApsp

end
end

section

/-!
# 3SUM from Convolution-3SUM: the routines of the general library

The programs of the reduction call five routines of the general library: the remainder, the two
logarithms, the sieve and sorting.  Each theorem here says that the routine meets the specification
under which the reduction calls it (`EmodSpec`, `Log2Spec`, `Clog2Spec`, `PrimesSpec`, `SortSpec`).
The library's theorem about the body gives the result.  What is left is to read the limits off the
need, and to compare the library's count of steps with the rounder time function of the
specification.
-/

public section

namespace Light.Sec3.ChanHe

variable {lim : Limits} {P : Program} {p : ℕ}

/-- `⌈log₂ x⌉ ≤ ⌊log₂ x⌋ + 1`. -/
private theorem clog_le_log_succ (x : ℕ) : Nat.clog 2 x ≤ Nat.log 2 x + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) x).le

/-- The remainder. -/
theorem emodSpec_of (hP : P[p]? = some emodBody) : EmodSpec lim P p := by
  intro d fr V M x μ hM hx hok
  have hword := hok.word
  have hcells := hok.cells
  simp only [emodNeed] at hword hcells
  push_cast at hword
  have hrounds := emodRounds_le (M := M) (show x.natAbs ≤ V by have := abs_le.mp hx; omega)
  refine (emod_meets hP ⟨hM, hok.space, hword, hcells⟩ hx).mono_time ?_
  unfold tEmod emodTime
  omega

/-- The logarithm, rounded down. -/
theorem log2Spec_of (hP : P[p]? = some log2Body) : Log2Spec lim P p := by
  intro d x μ hword
  refine (log2_meets hP μ (by push_cast; omega)).mono_time ?_
  unfold tLog2 log2Time
  omega

/-- The logarithm, rounded up. -/
theorem clog2Spec_of (hP : P[p]? = some clog2Body) : Clog2Spec lim P p := by
  intro d x μ hword
  have := clog_le_log_succ x
  refine (clog2_meets hP μ (by push_cast; omega)).mono_time ?_
  unfold tLog2 clog2Time
  omega

/-- The sieve. -/
theorem primesSpec_of (hP : P[p]? = some sieveBody) : PrimesSpec lim P p := by
  intro d fr m out μ hout hok
  have hword := hok.word
  have hcells := hok.cells
  simp only [primesNeed] at hword hcells
  push_cast at hword
  refine (sieve_meets hP ⟨hok.space, by push_cast; omega, hout, hcells⟩).mono ?_
    fun _ _ ⟨hcount, hseg, hkept⟩ => ⟨hcount, hseg, hkept.mono fun _ ha => ⟨ha.2, Or.inl ha.1⟩⟩
  -- `15 m (⌊log₂ m⌋ + 5) + …` against `60 m (⌊log₂ m⌋ + 2) + 60`
  unfold tPrimes sieveTime
  rw [mul_assoc 15, mul_assoc 60, mul_add m, mul_add m]
  omega

/-- Sorting.  The program holds sort at the number p, and half, merge and copy, which sort
calls. -/
theorem sortSpec_of {pHalf pMerge pCopy : ℕ} (C : MergeSort.Procs P p pHalf pMerge pCopy) :
    SortSpec lim P p := by
  intro d fr a V L μ hseg _ hbelow hok
  have hword := hok.word
  have hcells := hok.cells
  have hdepth := hok.depth
  simp only [sortNeed] at hword hcells hdepth
  push_cast at hword
  have hclog := clog_le_log_succ L.length
  refine (sort_meets C hok.space (by omega) hseg hbelow hcells d (by omega)).mono ?_ fun _ _ h => h
  -- `n ⌈log₂ n⌉ ≤ n (⌊log₂ n⌋ + 1)`
  have hmul := Nat.mul_le_mul_left L.length hclog
  unfold tSort sortTime
  rw [mul_assoc 80, mul_add L.length] at *
  omega

end Light.Sec3.ChanHe

end
end
