import Submission.M4
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M60
import Submission.M63
import Submission.M64
import Submission.M65
import Submission.M70
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M82
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5 (`greedy`): pure layer

* `h2q3s5_runFix_cons`: one step of `runFix`.
* `h2q3s5_delta`: the greedy test in counter form, with the cover sum saturated at `M`.
* `h2q3s5Mix`: a block half updated (`take j` new, `drop j` old).
* bounds on `rateK`, `tK`, `tR`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-! ## The greedy step -/

theorem h2q3s5_runFix_cons {α : Type} (K b : ℕ) (covs : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (x : α) :
    Greedy.runFix K b covs caps S (x :: rest) =
      Greedy.runFix K b covs caps
        (if Greedy.phiHat K b covs caps (x :: S) rest ≤ Greedy.phiHat K b covs caps S rest
          then x :: S else S) rest := by
  rw [Greedy.runFix]; split_ifs <;> rfl

theorem h2q3s5_sum_filter {β : Type} (l : List β) (p : β → Bool) (f : β → ℕ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem h2q3s5_mulUp_le (v K : ℕ) (hK : 1 ≤ K) : Greedy.mulUp v (K-1) K ≤ v := by
  unfold Greedy.mulUp
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : v*(K-1) ≤ v*K := Nat.mul_le_mul_left _ (by omega)
  rw [mul_comm K v]; omega

theorem h2q3s5_covHat_le (K b : ℕ) (hK : 1 ≤ K) (u : ℕ) : Greedy.covHat K b u ≤ 2^b := by
  unfold Greedy.covHat
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    exact (h2q3s5_mulUp_le _ K hK).trans ih

theorem h2q3s5_capHat_le (K b X u t : ℕ) : Greedy.capHat K b X u t ≤ 2^b := by
  unfold Greedy.capHat; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- The cover term of a candidate `x` (a cover containing `x`, not yet hit). -/
def h2q3s5CovT {α : Type} (K b : ℕ) (S rest : List α) (x : α) (c : α → Bool) : ℕ :=
  if c x then (if S.any c then 0 else Greedy.covHat K b (rest.countP c)) else 0

/-- The cap term of `x` with `e` extra copies (`e = 1`: after adding `x`). -/
def h2q3s5CapT {α : Type} (K b e : ℕ) (S rest : List α) (x : α) (a : (α → Bool) × ℕ) : ℕ :=
  if a.1 x then Greedy.capHat K b (S.countP a.1+e) (rest.countP a.1) a.2 else 0

theorem h2q3s5_capT_le {α : Type} (K b e : ℕ) (S rest : List α) (x : α)
    (cs : List ((α → Bool) × ℕ)) :
    (cs.map (h2q3s5CapT K b e S rest x)).sum ≤ cs.length*2^b := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : h2q3s5CapT K b e S rest x a ≤ 2^b := by
      unfold h2q3s5CapT; split_ifs
      · exact h2q3s5_capHat_le _ _ _ _ _
      · exact Nat.zero_le _
    rw [Nat.add_mul]; omega

/-- **The counter form of the greedy test**, the cover sum saturated at `M`. -/
theorem h2q3s5_delta {α : Type} (K b M : ℕ) (covs : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (x : α)
    (hM : (caps.map (h2q3s5CapT K b 1 S rest x)).sum ≤ M) :
    Greedy.phiHat K b covs caps (x :: S) rest ≤ Greedy.phiHat K b covs caps S rest ↔
      (caps.map (h2q3s5CapT K b 1 S rest x)).sum ≤
        min (covs.map (h2q3s5CovT K b S rest x)).sum M +
          (caps.map (h2q3s5CapT K b 0 S rest x)).sum := by
  rw [runFix_delta_iff]
  have e1 : ((covs.filter fun c => c x).map (fun c => if (x :: S).any c then 0
      else Greedy.covHat K b (rest.countP c))).sum = 0 := by
    rw [h2q3s5_sum_filter]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    by_cases h : c x <;> simp [h]
  have e2 : ((covs.filter fun c => c x).map (fun c => if S.any c then 0
      else Greedy.covHat K b (rest.countP c))).sum = (covs.map (h2q3s5CovT K b S rest x)).sum := by
    rw [h2q3s5_sum_filter]; rfl
  have e3 : ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b ((x :: S).countP a.1)
      (rest.countP a.1) a.2).sum = (caps.map (h2q3s5CapT K b 1 S rest x)).sum := by
    rw [h2q3s5_sum_filter]
    congr 1
    apply List.map_congr_left
    intro a _
    unfold h2q3s5CapT
    by_cases h : a.1 x
    · simp [h, List.countP_cons]
    · simp [h]
  have e4 : ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b (S.countP a.1)
      (rest.countP a.1) a.2).sum = (caps.map (h2q3s5CapT K b 0 S rest x)).sum := by
    rw [h2q3s5_sum_filter]; rfl
  rw [e1, e2, e3, e4]
  constructor
  · intro h
    rcases le_total (covs.map (h2q3s5CovT K b S rest x)).sum M with h' | h'
    · rw [min_eq_left h']; omega
    · rw [min_eq_right h']; omega
  · intro h
    have := min_le_left (covs.map (h2q3s5CovT K b S rest x)).sum M
    omega

/-! ## Half-updated blocks -/

/-- The first `j` entries mapped by `g`, the rest by `f`. -/
def h2q3s5Mix {β : Type} (l : List β) (j : ℕ) (f g : β → ℤ) : List ℤ :=
  l.mapIdx fun i a => if i < j then g a else f a


theorem h2q3s5Mix_zero {β : Type} (l : List β) (f g : β → ℤ) :
    h2q3s5Mix l 0 f g = l.map f := by
  apply List.ext_getElem (by simp [h2q3s5Mix])
  intro i h1 h2; simp [h2q3s5Mix]

theorem h2q3s5Mix_full {β : Type} (l : List β) (f g : β → ℤ) :
    h2q3s5Mix l l.length f g = l.map g := by
  apply List.ext_getElem (by simp [h2q3s5Mix])
  intro i h1 h2
  simp only [h2q3s5Mix, List.getElem_mapIdx, List.getElem_map]
  simp at h2; simp [h2]

theorem h2q3s5Mix_get {β : Type} (l : List β) (j : ℕ) (f g : β → ℤ) (hj : j < l.length) :
    (h2q3s5Mix l j f g)[j]? = some (f l[j]) := by
  simp [h2q3s5Mix, hj]

theorem h2q3s5Mix_set {β : Type} (l : List β) (j : ℕ) (f g : β → ℤ) (hj : j < l.length) :
    (h2q3s5Mix l j f g).set j (g l[j]) = h2q3s5Mix l (j+1) f g := by
  apply List.ext_getElem (by simp [h2q3s5Mix])
  intro i h1 h2
  simp only [h2q3s5Mix, List.getElem_set, List.getElem_mapIdx]
  split_ifs <;> first | subst_vars; rfl | omega | rfl

/-- The two codes of every pair. -/
theorem h2q3s5_pairs_get {β : Type} (l : List (β × β)) (c : β → ℤ) (j : ℕ) (hj : j < l.length) :
    (l.flatMap fun qb => [c qb.1, c qb.2])[2*j]? = some (c l[j].1) ∧
      (l.flatMap fun qb => [c qb.1, c qb.2])[2*j+1]? = some (c l[j].2) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rcases j with _ | j
    · simp
    · simp only [List.length_cons] at hj
      obtain ⟨h1, h2⟩ := ih j (by omega)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      refine ⟨?_, ?_⟩
      · rw [show 2*(j+1) = 2*j+2 by ring, List.getElem?_append_right (by simp)]
        simpa using h1
      · rw [show 2*(j+1)+1 = 2*j+1+2 by ring, List.getElem?_append_right (by simp)]
        simpa using h2

theorem h2q3s5_pairs_length {β : Type} (l : List (β × β)) (c : β → ℤ) :
    (l.flatMap fun qb => [c qb.1, c qb.2]).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

/-! ## Counter updates -/




/-! ## Bounds on the unit constants -/

theorem h2q3s5_prod_le {m N : ℕ} (c : Fin m → Prop) [DecidablePred c] (f g : Fin m → ℕ)
    (hN : ∑ d, (if c d then f d else 0) ≤ N) :
    (∏ d, if c d then (f d).choose (g d) else 1) * 4^(∑ d, if c d then g d else 0) ≤ 8^N := by
  by_cases h0 : (∏ d, if c d then (f d).choose (g d) else 1) = 0
  · rw [h0]; simp
  have hg : ∀ d, c d → g d ≤ f d := by
    intro d hd
    by_contra hlt
    apply h0
    rw [Finset.prod_eq_zero_iff]
    exact ⟨d, Finset.mem_univ _, by rw [if_pos hd, Nat.choose_eq_zero_iff]; omega⟩
  have h1 : (∏ d, if c d then (f d).choose (g d) else 1) ≤ 2^(∑ d, if c d then f d else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro d _
    split_ifs
    · exact Nat.choose_le_two_pow _ _
    · simp
  have h2 : (∑ d, if c d then g d else 0) ≤ ∑ d, if c d then f d else 0 := by
    apply Finset.sum_le_sum
    intro d _
    split_ifs with hd
    · exact hg d hd
    · exact le_rfl
  calc (∏ d, if c d then (f d).choose (g d) else 1) * 4^(∑ d, if c d then g d else 0)
      ≤ 2^N * 4^N := Nat.mul_le_mul (h1.trans (Nat.pow_le_pow_right (by norm_num) hN))
        (Nat.pow_le_pow_right (by norm_num) (h2.trans hN))
    _ = 8^N := by rw [← mul_pow]; norm_num

variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

theorem h2q3s5_shell_sum :
    ∑ d : Fin (U.L+1), (if A.j ≤ d.val then U.shellSize d else 0) ≤ U.n := by
  rw [UnitSpec.sum_shellSize U A.j A.hj]
  have := U.hh; omega

theorem h2q3s5_wsum_eq : A.wsum = ∑ d : Fin (U.L+1), (if A.j ≤ d.val then A.w d else 0) := by
  unfold UnitAct.wsum
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with h
  · rfl
  · exact A.hw d (by omega)

theorem h2q3s5_elig_le : A.eligCount ρ ≤ 8^U.n := by
  unfold UnitAct.eligCount
  rw [h2q3s5_wsum_eq]
  apply h2q3s5_prod_le (fun d : Fin (U.L+1) => A.j ≤ d.val) (fun d => U.shellSize d - ρ d) A.w
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) (h2q3s5_shell_sum A)
  split_ifs <;> omega

theorem h2q3s5_compat_le : A.compatCount ρ ≤ 8^U.n := by
  unfold UnitAct.compatCount
  exact h2q3s5_prod_le (fun d : Fin (U.L+1) => A.j ≤ d.val) (fun d => U.shellSize d)
    (fun d => ρ d + A.w d) (h2q3s5_shell_sum A)

theorem h2q3s5_above_le : A.aboveCount ρ ≤ 8^U.n := by
  unfold UnitAct.aboveCount
  have hp : A.pout ρ ≤ U.n := by
    unfold UnitAct.pout
    refine le_trans (Finset.sum_le_sum fun d _ => ?_) (h2q3s5_shell_sum A)
    split_ifs <;> omega
  by_cases h : A.pout ρ < A.wsum
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  calc (A.pout ρ).choose A.wsum * 4^A.wsum ≤ 2^U.n * 4^U.n :=
        Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hp))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 8^U.n := by rw [← mul_pow]; norm_num

theorem h2q3s5_rateK_pos : 1 ≤ A.rateK ρ := le_max_left _ _

theorem h2q3s5_rateK_le : A.rateK ρ ≤ 8^U.n := by
  unfold UnitAct.rateK
  apply max_le (Nat.one_le_pow _ _ (by norm_num))
  exact (Nat.div_le_self _ _).trans (h2q3s5_elig_le A ρ)

theorem h2q3s5_tK_le : A.tK ρ ≤ 2*UnitAct.listFactor U*8^U.n+1 := by
  unfold UnitAct.tK
  have h1 := h2q3s5_above_le A ρ
  have h2 := h2q3s5_elig_le A ρ
  have : UnitAct.listFactor U * (A.aboveCount ρ + A.eligCount ρ) / A.eligCount ρ ≤
      UnitAct.listFactor U * (A.aboveCount ρ + A.eligCount ρ) := Nat.div_le_self _ _
  have : UnitAct.listFactor U * (A.aboveCount ρ + A.eligCount ρ) ≤ UnitAct.listFactor U * (2*8^U.n) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem h2q3s5_tR_le : A.tR ρ ≤ 2*UnitAct.listFactor U*8^U.n+1 := by
  unfold UnitAct.tR
  have h1 := h2q3s5_compat_le A ρ
  have h2 := h2q3s5_elig_le A ρ
  have : UnitAct.listFactor U * (A.compatCount ρ + A.eligCount ρ) / A.eligCount ρ ≤
      UnitAct.listFactor U * (A.compatCount ρ + A.eligCount ρ) := Nat.div_le_self _ _
  have : UnitAct.listFactor U * (A.compatCount ρ + A.eligCount ρ) ≤ UnitAct.listFactor U * (2*8^U.n) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith


/-! ## Memory transports -/

open Light

theorem h2q3s5_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s5_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have h := h2q3s5_code_lt (Fin.tail w)
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, pow_succ]
    have := h2q3s5_letter_le (w 0)
    omega

theorem h2q3s5_seg_trans {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hμ i hi]; exact h i hi

theorem h2q3s5_seg_keep {μ μ' : ℕ → ℤ} {a w : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ z, z ≠ w → μ' z = μ z) (hw : w < a ∨ a+l.length ≤ w) : Seg μ' a l :=
  h2q3s5_seg_trans h fun i hi => hμ _ (by omega)

theorem h2q3s5_seg_set {μ μ' : ℕ → ℤ} {a j : ℕ} {l : List ℤ} {z : ℤ} (h : Seg μ a l)
    (hj : j < l.length) (h1 : μ' (a+j) = z) (hμ : ∀ y, y ≠ a+j → μ' y = μ y) :
    Seg μ' a (l.set j z) := by
  intro i hi
  rw [List.getElem_set]
  split_ifs with hij
  · subst hij; exact h1
  · rw [hμ _ (by omega)]; exact h i (by simpa using hi)

theorem h2q3s5_seg_snoc {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} {z : ℤ} (h : Seg μ a l)
    (h1 : μ' (a+l.length) = z) (hμ : ∀ y, y ≠ a+l.length → μ' y = μ y) :
    Seg μ' a (l ++ [z]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil, hμ _ (by omega)]; exact h i hil
  · have : i = l.length := by omega
    subst this; simpa using h1

theorem h2q3s5_span_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3s5_in_mono {r r' : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (hr : r ⊆ r') :
    H2Q3SIn r' lo hi a l := ⟨h.1, h.2.1, h2q3s5_span_mono h.2.2 hr⟩

theorem h2q3s5_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (a b c d e : ℕ) : (h2Q3SCtxWords U A ρ a b c d e).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem h2q3s5_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [h2Q3HistWords, Nat.mul_succ]; ring

theorem h2q3s5_ctx_trans {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hμ : ∀ z < top, μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SCtxAt U Ac ρ μ' r' u top := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, dj, s3, i3, dl⟩ := h
  refine ⟨catJ, catL, ?_, h2q3s5_in_mono i1 hr, ?_, h2q3s5_in_mono i2 hr, dj, ?_,
    h2q3s5_in_mono i3 hr, dl⟩
  · refine h2q3s5_seg_trans s1 fun i hi => hμ _ ?_
    rw [h2q3s5_ctxWords_length] at hi; have := i1.2.1; omega
  · refine h2q3s5_seg_trans s2 fun i hi => hμ _ ?_
    rw [h2q3s5_cat_length] at hi; have := i2.2.1; omega
  · refine h2q3s5_seg_trans s3 fun i hi => hμ _ ?_
    rw [h2q3s5_cat_length] at hi; have := i3.2.1; omega

theorem h2q3s5_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z < wi+5^U.n*(U.L+3), μ' z = μ z) (hr : r ⊆ r') :
    H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s5_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s5_seg_trans h1 fun i hi => hμ _ ?_, h2q3s5_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

/-! ## Word bounds -/

theorem h2q3s5_word_big (n L : ℕ) : 2^(14*n+18) ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have : 2^8 ≤ (n+2)^(L+8) :=
    (Nat.pow_le_pow_left (by omega) 8).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 2^(14*n+18) = 2^8*2^(14*n+10) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Nat.mul_le_mul_right _ this

theorem h2q3s5_five_le (n : ℕ) : 5^n ≤ 2^(3*n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n

theorem h2q3s5_eight_eq (n : ℕ) : 8^n = 2^(3*n) := by
  rw [pow_mul]; norm_num

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5 (`greedy`): the program, the environment and the memory form

Registers: `0 u, 1 wi, 2 p, 3 s`, the header `4 candP, 5 nc, 6 covP, 7 np, 8 rteP, 9 nr,
10 hitP, 11 crP, 12 kxP, 13 krP, 14 rxP, 15 rrP, 16 accP`, then `17 n, 18 K, 19 b, 20 tK,
21 tR, 22 W = 5^n, 23 M = 2·5^n·2^b` (the saturation of the cover sum); the variables
`24 alen, 25 i, 26 x, 27 lhs, 28 rhs, 29 j, 30 q, 31 bb, 32 t, 33 y, 34 h, 35 z`.

Per candidate `x` (rest `x :: rest'`): pass AB over the covers, keys and routes subtracts the
membership `t` from the rest counters and sums the delta terms (`h2q3s5_delta`); if
`lhs ≤ rhs`, pass C adds `t` to the included counters and appends `x`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-! ## The program -/

section Code

variable (A : H2Q3SAddr)

/-- Cover pair `j`, pass AB. -/
def h2q3s5PairAB : Stmt :=
  .set 30 (M (v 6 +' (k 2 *' v 29))) ;; .set 31 (M ((v 6 +' (k 2 *' v 29)) +' k 1)) ;;
  .call A.elig [v 0, v 1, v 2, v 30, v 31, v 26] 32 ;;
  .set 33 (M (v 11 +' v 29) -' v 32) ;; .store (v 11 +' v 29) (v 33) ;;
  .set 34 (M (v 10 +' v 29)) ;;
  .call A.covHat [v 18, v 19, v 33] 35 ;;
  .set 28 (v 28 +' (v 32 *' ((k 1 -' v 34) *' v 35))) ;;
  .ite (v 23 <' v 28) (.set 28 (v 23)) .skip

/-- Cap `j` (counters at `xP`, `rP`, threshold register `tr`), pass AB, after `q, t` are set. -/
def h2q3s5CapAB (xP rP tr : ℕ) : Stmt :=
  .set 33 (M (v rP +' v 29) -' v 32) ;; .store (v rP +' v 29) (v 33) ;;
  .set 34 (M (v xP +' v 29)) ;;
  .call A.capHat [v 18, v 19, v 34 +' k 1, v 33, v tr] 35 ;;
  .set 27 (v 27 +' (v 32 *' v 35)) ;;
  .call A.capHat [v 18, v 19, v 34, v 33, v tr] 35 ;;
  .set 28 (v 28 +' (v 32 *' v 35))

/-- Key `j`, pass AB. -/
def h2q3s5KeyAB : Stmt :=
  .call (A.greedy+1) [v 17, v 29] 30 ;;
  .call A.keyFits [v 0, v 1, v 2, v 26, v 30] 32 ;;
  h2q3s5CapAB A 12 13 20

/-- Route `j`, pass AB. -/
def h2q3s5RteAB : Stmt :=
  .set 30 (M (v 8 +' v 29)) ;;
  .call A.route [v 0, v 1, v 2, v 30, v 26] 32 ;;
  h2q3s5CapAB A 14 15 21

/-- Cover pair `j`, pass C. -/
def h2q3s5PairC : Stmt :=
  .set 30 (M (v 6 +' (k 2 *' v 29))) ;; .set 31 (M ((v 6 +' (k 2 *' v 29)) +' k 1)) ;;
  .call A.elig [v 0, v 1, v 2, v 30, v 31, v 26] 32 ;;
  .set 34 (M (v 10 +' v 29)) ;;
  .store (v 10 +' v 29) ((v 34 +' v 32) -' (v 34 *' v 32))

/-- Key `j`, pass C. -/
def h2q3s5KeyC : Stmt :=
  .call (A.greedy+1) [v 17, v 29] 30 ;;
  .call A.keyFits [v 0, v 1, v 2, v 26, v 30] 32 ;;
  .store (v 12 +' v 29) (M (v 12 +' v 29) +' v 32)

/-- Route `j`, pass C. -/
def h2q3s5RteC : Stmt :=
  .set 30 (M (v 8 +' v 29)) ;;
  .call A.route [v 0, v 1, v 2, v 30, v 26] 32 ;;
  .store (v 14 +' v 29) (M (v 14 +' v 29) +' v 32)

/-- Accepting `x`. -/
def h2q3s5Accept : Stmt :=
  Stmt.for 29 (v 7) (h2q3s5PairC A) ;; Stmt.for 29 (v 22) (h2q3s5KeyC A) ;;
  Stmt.for 29 (v 9) (h2q3s5RteC A) ;;
  .store (v 16 +' v 24) (v 26) ;; .set 24 (v 24 +' k 1)

/-- One candidate. -/
def h2q3s5Step : Stmt :=
  .set 26 (M (v 4 +' v 25)) ;; .set 27 (k 0) ;; .set 28 (k 0) ;;
  Stmt.for 29 (v 7) (h2q3s5PairAB A) ;; Stmt.for 29 (v 22) (h2q3s5KeyAB A) ;;
  Stmt.for 29 (v 9) (h2q3s5RteAB A) ;;
  .ite (v 28 <' v 27) .skip (h2q3s5Accept A)

/-- The header and the constants. -/
def h2q3s5Pre : Stmt :=
  .set 4 (M (v 3)) ;; .set 5 (M (v 3 +' k 1)) ;; .set 6 (M (v 3 +' k 2)) ;;
  .set 7 (M (v 3 +' k 3)) ;; .set 8 (M (v 3 +' k 4)) ;; .set 9 (M (v 3 +' k 5)) ;;
  .set 10 (M (v 3 +' k 6)) ;; .set 11 (M (v 3 +' k 7)) ;; .set 12 (M (v 3 +' k 8)) ;;
  .set 13 (M (v 3 +' k 9)) ;; .set 14 (M (v 3 +' k 10)) ;; .set 15 (M (v 3 +' k 11)) ;;
  .set 16 (M (v 3 +' k 12)) ;;
  .set 17 (M (v 0)) ;; .set 18 (M (v 0 +' k 8)) ;; .set 19 ((k 10 *' v 17) +' k 6) ;;
  .set 20 (M (v 0 +' k 9)) ;; .set 21 (M (v 0 +' k 10)) ;;
  .set 22 (k 1) ;; Stmt.for 29 (v 17) (.set 22 (v 22 *' k 5)) ;;
  .set 23 (k 2 *' v 22) ;; Stmt.for 29 (v 19) (.set 23 (v 23 *' k 2))

/-- The procedure `greedy(u, wi, p, s)`. -/
def h2q3s5Body : Stmt :=
  h2q3s5Pre ;; .set 24 (k 0) ;;
  Stmt.for 25 (v 5) (h2q3s5Step A) ;;
  .store (v 3 +' k 13) (v 24)

end Code

/-! ## The environment -/

/-- The unit, the prefix, the procedure arguments and the workspace layout. -/
structure H2q3s5E where
  U : UnitSpec
  Ac : UnitAct U
  ρ : Fin (U.L+1) → ℕ
  p : Ac.Pre
  u : ℕ
  wi : ℕ
  s : ℕ
  top : ℕ
  candP : ℕ
  covP : ℕ
  rteP : ℕ
  hitP : ℕ
  crP : ℕ
  kxP : ℕ
  krP : ℕ
  rxP : ℕ
  rrP : ℕ
  accP : ℕ

namespace H2q3s5E

variable (E : H2q3s5E)

abbrev n : ℕ := E.U.n
abbrev C : List (Word E.U.n) := E.Ac.cands E.ρ E.p
abbrev PR : List (Word E.U.n × Word E.U.n) := h2Q3SCovPairs E.Ac E.ρ E.p
abbrev RT : List (Word E.U.n) := h2Q3SRoutes E.Ac E.p
abbrev KW : List (Word E.U.n) := allWords E.U.n
abbrev cs (qb : Word E.U.n × Word E.U.n) : Word E.U.n → Bool := h2Q3SCovSet E.Ac E.p qb
abbrev ks (k : Word E.U.n) : Word E.U.n → Bool := h2Q3SKeySet E.Ac E.ρ E.p k
abbrev rs (q : Word E.U.n) : Word E.U.n → Bool := h2Q3SRteSet E.Ac E.ρ E.p q
abbrev K : ℕ := E.Ac.rateK E.ρ
abbrev b : ℕ := fixBits E.U
abbrev tK : ℕ := E.Ac.tK E.ρ
abbrev tR : ℕ := E.Ac.tR E.ρ
abbrev W : ℕ := 5^E.U.n
abbrev Mc : ℕ := 2*E.W*2^E.b
abbrev covs : List (Word E.U.n → Bool) := E.Ac.coverList E.ρ E.p
abbrev caps : List ((Word E.U.n → Bool) × ℕ) := E.Ac.capList E.ρ E.p


theorem W_pos : 1 ≤ E.W := Nat.one_le_pow _ _ (by norm_num)
theorem pb_pos : 1 ≤ 2^E.b := Nat.one_le_pow _ _ (by norm_num)
theorem Mc_eq : E.Mc = 2*E.W*2^E.b := rfl
theorem pb_le : 2^E.b ≤ E.Mc := by
  rw [Mc_eq]; have := E.W_pos
  calc 2^E.b = 1*2^E.b := (one_mul _).symm
    _ ≤ (2*E.W)*2^E.b := Nat.mul_le_mul_right _ (by omega)
theorem W1pb_le : (E.W+1)*2^E.b ≤ E.Mc := by
  rw [Mc_eq]; have := E.W_pos; exact Nat.mul_le_mul_right _ (by omega)
theorem Wpb_le : E.W*2^E.b ≤ E.Mc := by
  rw [Mc_eq]; exact Nat.mul_le_mul_right _ (by omega)
theorem W1_le : E.W+1 ≤ E.Mc := by
  rw [Mc_eq]; have := E.W_pos; have := E.pb_pos
  calc E.W+1 ≤ (2*E.W)*1 := by omega
    _ ≤ (2*E.W)*2^E.b := Nat.mul_le_mul_left _ this

/-- The constant registers `0 … 23`. -/
def vals : List ℕ :=
  [E.u,E.wi,E.p.val,E.s,E.candP,E.C.length,E.covP,E.PR.length,E.rteP,E.RT.length,E.hitP,E.crP,
    E.kxP,E.krP,E.rxP,E.rrP,E.accP,E.n,E.K,E.b,E.tK,E.tR,E.W,E.Mc]

/-- The cover, key and route caps, as `capList` lists them. -/
abbrev kcap (k : Word E.U.n) : (Word E.U.n → Bool) × ℕ := (E.ks k, E.tK)
abbrev rcap (q : Word E.U.n) : (Word E.U.n → Bool) × ℕ := (E.rs q, E.tR)

theorem covs_eq : E.covs = E.PR.map E.cs := h2Q3S_coverList_eq _ _ _
theorem caps_eq : E.caps = E.KW.map E.kcap ++ E.RT.map E.rcap := h2Q3S_capList_eq _ _ _

/-! ### Block contents -/

def hitF (S : List (Word E.U.n)) (qb : Word E.U.n × Word E.U.n) : ℤ :=
  ((if S.any (E.cs qb) then 1 else 0 : ℕ) : ℤ)
def crF (rest : List (Word E.U.n)) (qb : Word E.U.n × Word E.U.n) : ℤ :=
  ((rest.countP (E.cs qb) : ℕ) : ℤ)
def kxF (S : List (Word E.U.n)) (k : Word E.U.n) : ℤ := ((S.countP (E.ks k) : ℕ) : ℤ)
def krF (rest : List (Word E.U.n)) (k : Word E.U.n) : ℤ := ((rest.countP (E.ks k) : ℕ) : ℤ)
def rxF (S : List (Word E.U.n)) (q : Word E.U.n) : ℤ := ((S.countP (E.rs q) : ℕ) : ℤ)
def rrF (rest : List (Word E.U.n)) (q : Word E.U.n) : ℤ := ((rest.countP (E.rs q) : ℕ) : ℤ)

/-- The header without the accepted length. -/
def hdr : List ℤ :=
  [(E.candP : ℤ),(E.C.length : ℤ),(E.covP : ℤ),(E.PR.length : ℤ),(E.rteP : ℤ),(E.RT.length : ℤ),
    (E.hitP : ℤ),(E.crP : ℤ),(E.kxP : ℤ),(E.krP : ℤ),(E.rxP : ℤ),(E.rrP : ℤ),(E.accP : ℤ)]

/-- The layout chain. -/
def Chain (lim : Limits) : Prop :=
  E.s+14 ≤ E.candP ∧ E.candP+E.C.length ≤ E.covP ∧ E.covP+2*E.PR.length ≤ E.rteP ∧
  E.rteP+E.RT.length ≤ E.hitP ∧ E.hitP+E.PR.length ≤ E.crP ∧ E.crP+E.PR.length ≤ E.kxP ∧
  E.kxP+E.W ≤ E.krP ∧ E.krP+E.W ≤ E.rxP ∧ E.rxP+E.RT.length ≤ E.rrP ∧
  E.rrP+E.RT.length ≤ E.accP ∧ E.accP+E.C.length+E.PR.length ≤ E.s+h2Q3SWsCells E.n ∧
  E.s+h2Q3SWsCells E.n ≤ lim.space

/-- The workspace memory with the given counter blocks and accepted array. -/
def Mem (hitL crL kxL krL rxL rrL : List ℤ) (acc : List (Word E.U.n)) (μ : ℕ → ℤ) (r : Set ℤ) :
    Prop :=
  Seg μ E.s E.hdr ∧ Seg μ E.candP (E.C.map h2Q3SC) ∧
  Seg μ E.covP (E.PR.flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ∧
  Seg μ E.rteP (E.RT.map h2Q3SC) ∧
  Seg μ E.hitP hitL ∧ hitL.length = E.PR.length ∧ Seg μ E.crP crL ∧ crL.length = E.PR.length ∧
  Seg μ E.kxP kxL ∧ kxL.length = E.W ∧ Seg μ E.krP krL ∧ krL.length = E.W ∧
  Seg μ E.rxP rxL ∧ rxL.length = E.RT.length ∧ Seg μ E.rrP rrL ∧ rrL.length = E.RT.length ∧
  Seg μ E.accP (acc.map h2Q3SC) ∧ oracleLightDenseSpan r E.accP acc.length


/-! ### Registers -/

/-- The constant registers. -/
def Regs (loc : ℕ → ℤ) : Prop := ∀ y, y < 24 → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Regs.get {E : H2q3s5E} {loc : ℕ → ℤ} (h : E.Regs loc) (y : ℕ) (hy : y < 24) {w : ℕ}
    (hw : E.vals.getD y 0 = w) : loc y = (w : ℤ) := by rw [h y hy, hw]

theorem Regs.frame {E : H2q3s5E} {loc loc' : ℕ → ℤ} (h : E.Regs loc)
    (ho : ∀ y, y < 24 → loc' y = loc y) : E.Regs loc' := fun y hy => by rw [ho y hy]; exact h y hy

/-! ### Memory -/

theorem Mem.mono {E : H2q3s5E} {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    {μ : ℕ → ℤ} {r r' : Set ℤ} (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hr : r ⊆ r') :
    E.Mem hitL crL kxL krL rxL rrL acc μ r' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h2q3s5_span_mono h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr⟩

theorem hdr_length : E.hdr.length = 13 := rfl

section Store

variable {E : H2q3s5E} {lim : Limits} {hitL crL kxL krL rxL rrL : List ℤ}
  {acc : List (Word E.U.n)} {μ μ' : ℕ → ℤ} {r : Set ℤ} {w : ℕ} {z : ℤ}

theorem Mem.set_hit (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.PR.length) (h1 : μ' (E.hitP+j) = z) (hμ : ∀ y, y ≠ E.hitP+j → μ' y = μ y) :
    E.Mem (hitL.set j z) crL kxL krL rxL rrL acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_set s4 (by omega) h1 hμ, by simp [l4], h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.set_cr (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.PR.length) (h1 : μ' (E.crP+j) = z) (hμ : ∀ y, y ≠ E.crP+j → μ' y = μ y) :
    E.Mem hitL (crL.set j z) kxL krL rxL rrL acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_set s5 (by omega) h1 hμ, by simp [l5],
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.set_kx (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.W) (h1 : μ' (E.kxP+j) = z) (hμ : ∀ y, y ≠ E.kxP+j → μ' y = μ y) :
    E.Mem hitL crL (kxL.set j z) krL rxL rrL acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_set s6 (by omega) h1 hμ, by simp [l6], h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.set_kr (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.W) (h1 : μ' (E.krP+j) = z) (hμ : ∀ y, y ≠ E.krP+j → μ' y = μ y) :
    E.Mem hitL crL kxL (krL.set j z) rxL rrL acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_set s7 (by omega) h1 hμ, by simp [l7],
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.set_rx (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.RT.length) (h1 : μ' (E.rxP+j) = z) (hμ : ∀ y, y ≠ E.rxP+j → μ' y = μ y) :
    E.Mem hitL crL kxL krL (rxL.set j z) rrL acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_set s8 (by omega) h1 hμ, by simp [l8], h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.set_rr (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim) {j : ℕ}
    (hj : j < E.RT.length) (h1 : μ' (E.rrP+j) = z) (hμ : ∀ y, y ≠ E.rrP+j → μ' y = μ y) :
    E.Mem hitL crL kxL krL rxL (rrL.set j z) acc μ' r := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_set s9 (by omega) h1 hμ, by simp [l9],
    h2q3s5_seg_keep sa hμ (by simp; omega), sp⟩

theorem Mem.snoc_acc (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim)
    {x : Word E.U.n} (hacc : acc.length < E.C.length)
    (h1 : μ' (E.accP+acc.length) = h2Q3SC x) (hμ : ∀ y, y ≠ E.accP+acc.length → μ' y = μ y) :
    E.Mem hitL crL kxL krL rxL rrL (acc ++ [x]) μ' (insert ((E.accP+acc.length : ℕ) : ℤ) r) := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  have := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by simp; omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by simp; omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton]
    exact h2q3s5_seg_snoc sa (by simpa using h1) (by simpa using hμ)
  · intro i h0 hi
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hi
    by_cases hil : i < acc.length
    · exact Set.mem_insert_of_mem _ (sp i h0 hil)
    · have : i = acc.length := by omega
      subst this; push_cast; exact Set.mem_insert _ _

end Store

theorem seg_get {μ : ℕ → ℤ} {a i : ℕ} {l : List ℤ} {w : ℤ} (h : Seg μ a l) (hi : l[i]? = some w) :
    μ (a+i) = w := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h i hl, e]


/-! ### Callees, live cells, frame -/

/-- The callees on memory `μ` and live set `r`, with uniform clocks. -/
def Calls (lim : Limits) (P : Program) (A : H2Q3SAddr) (d Tp Tn Tr : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    Prop :=
  (∀ (qb : Word E.U.n × Word E.U.n) (ω : Word E.U.n), IMeets lim P A.elig (d+1)
      [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC qb.1,h2Q3SC qb.2,h2Q3SC ω] μ r Tp
      (fun ret μ' r' => ret = ((if E.cs qb ω then 1 else 0 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r')) ∧
  (∀ ω k : Word E.U.n, IMeets lim P A.keyFits (d+1)
      [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC ω,h2Q3SC k] μ r Tp
      (fun ret μ' r' => ret = ((if E.ks k ω then 1 else 0 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r')) ∧
  (∀ q ω : Word E.U.n, IMeets lim P A.route (d+1)
      [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC q,h2Q3SC ω] μ r Tp
      (fun ret μ' r' => ret = ((if E.rs q ω then 1 else 0 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r')) ∧
  (∀ y : ℕ, y ≤ E.W → IMeets lim P A.covHat (d+1) [(E.K : ℤ),(E.b : ℤ),(y : ℤ)] μ r Tn
      (fun ret μ' r' => ret = (Greedy.covHat E.K E.b y : ℤ) ∧ μ' = μ ∧ r ⊆ r')) ∧
  (∀ X y t : ℕ, X ≤ E.W+1 → y ≤ E.W → (t = E.tK ∨ t = E.tR) →
      IMeets lim P A.capHat (d+1) [(E.K : ℤ),(E.b : ℤ),(X : ℤ),(y : ℤ),(t : ℤ)] μ r Tn
      (fun ret μ' r' => ret = (Greedy.capHat E.K E.b X y t : ℤ) ∧ μ' = μ ∧ r ⊆ r')) ∧
  (∀ j : ℕ, j < E.W → IMeets lim P (A.greedy+1) (d+1) [(E.n : ℤ),(j : ℤ)] μ r Tr
      (fun ret μ' r' => ret = (h2Q3RankCode E.n j : ℤ) ∧ μ' = μ ∧ r ⊆ r'))

/-- The read-only and counter blocks are live. -/
def Live (r : Set ℤ) : Prop :=
  oracleLightDenseSpan r E.s 14 ∧ oracleLightDenseSpan r E.candP E.C.length ∧
  oracleLightDenseSpan r E.covP ((2*E.PR.length : ℕ) : ℤ) ∧ oracleLightDenseSpan r E.rteP E.RT.length ∧
  oracleLightDenseSpan r E.hitP E.PR.length ∧ oracleLightDenseSpan r E.crP E.PR.length ∧
  oracleLightDenseSpan r E.kxP E.W ∧ oracleLightDenseSpan r E.krP E.W ∧
  oracleLightDenseSpan r E.rxP E.RT.length ∧ oracleLightDenseSpan r E.rrP E.RT.length

theorem Live.mono {E : H2q3s5E} {r r' : Set ℤ} (h : E.Live r) (hr : r ⊆ r') : E.Live r' :=
  ⟨h2q3s5_span_mono h.1 hr, h2q3s5_span_mono h.2.1 hr, h2q3s5_span_mono h.2.2.1 hr,
    h2q3s5_span_mono h.2.2.2.1 hr, h2q3s5_span_mono h.2.2.2.2.1 hr,
    h2q3s5_span_mono h.2.2.2.2.2.1 hr, h2q3s5_span_mono h.2.2.2.2.2.2.1 hr,
    h2q3s5_span_mono h.2.2.2.2.2.2.2.1 hr, h2q3s5_span_mono h.2.2.2.2.2.2.2.2.1 hr,
    h2q3s5_span_mono h.2.2.2.2.2.2.2.2.2 hr⟩

theorem span_get {r : Set ℤ} {a l z : ℕ} (h : oracleLightDenseSpan r a l) (h1 : a ≤ z)
    (h2 : z < a+l) : (z : ℤ) ∈ r := by
  have := h ((z : ℤ)-a) (by omega) (by omega)
  rwa [add_sub_cancel] at this

/-- Outside the workspace the memory is `μ0`. -/
def Fix (μ0 μ : ℕ → ℤ) : Prop := ∀ z, (z < E.s ∨ E.s+h2Q3SWsCells E.n ≤ z) → μ z = μ0 z

theorem Fix.store {E : H2q3s5E} {μ0 μ μ' : ℕ → ℤ} (h : E.Fix μ0 μ) {w : ℕ} (hw1 : E.s ≤ w)
    (hw2 : w < E.s+h2Q3SWsCells E.n) (hμ : ∀ y, y ≠ w → μ' y = μ y) : E.Fix μ0 μ' :=
  fun z hz => by rw [hμ z (by omega)]; exact h z hz


/-- The static hypotheses of the procedure. -/
structure Env (lim : Limits) (P : Program) (A : H2Q3SAddr) (d Tp Tn Tr : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  dep : d < lim.depth
  chain : E.Chain lim
  word : ((4*E.Mc : ℕ) : ℤ) ≤ lim.word
  cw : E.C.length ≤ E.W
  rw : E.RT.length ≤ E.W
  calls : ∀ μ r, E.Fix μ0 μ → r0 ⊆ r → E.Calls lim P A d Tp Tn Tr μ r
  live : E.Live r0

end H2q3s5E

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: one cover pair, pass AB
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

theorem pairAB_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.PR.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} {rhs : ℕ} (h28 : σ.loc 28 = rhs)
    (hrhs : rhs ≤ E.Mc) {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hcr : crL[j]? = some (E.crF (x :: rest) E.PR[j])) (hhit : hitL[j]? = some (E.hitF S E.PR[j]))
    (hrest : rest.length < E.C.length) :
    IEnds lim P d (h2q3s5PairAB A) σ r (Tp+Tn+200) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 28 → σ'.loc y = σ.loc y) ∧
      σ'.loc 28 = ((min (rhs + h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j])) E.Mc : ℕ) : ℤ) ∧
      E.Mem hitL (crL.set j (E.crF rest E.PR[j])) kxL krL rxL rrL acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.crP+j → σ'.mem z = σ.mem z) := by
  have hS := hE.std
  have hB := hE.word
  have hCW := hE.cw
  have hL : E.Live r := hE.live.mono hr0
  have hw := hS.const_le
  have hsp := hS.space_le
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hpl := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  have hb2 : 2^E.b ≤ E.Mc := E.pb_le
  have hWM : E.W+1 ≤ E.Mc := E.W1_le
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r6 : σ.loc 6 = (E.covP : ℤ) := hR.get 6 (by decide) rfl
  have r10 : σ.loc 10 = (E.hitP : ℤ) := hR.get 10 (by decide) rfl
  have r11 : σ.loc 11 = (E.crP : ℤ) := hR.get 11 (by decide) rfl
  have r18 : σ.loc 18 = (E.K : ℤ) := hR.get 18 (by decide) rfl
  have r19 : σ.loc 19 = (E.b : ℤ) := hR.get 19 (by decide) rfl
  have r23 : σ.loc 23 = (E.Mc : ℤ) := hR.get 23 (by decide) rfl
  obtain ⟨-, -, sCov, -, sHit, -, sCr, -⟩ := id hM
  obtain ⟨g1, g2⟩ := h2q3s5_pairs_get E.PR (fun w => h2Q3SC w) j hj
  have m30 := H2q3s5E.seg_get sCov g1
  have m31 := H2q3s5E.seg_get sCov g2
  have mCr := H2q3s5E.seg_get sCr hcr
  have mHit := H2q3s5E.seg_get sHit hhit
  -- the pure values
  set tb : ℕ := if E.cs E.PR[j] x then 1 else 0 with htb
  set hv : ℕ := if S.any (E.cs E.PR[j]) then 1 else 0 with hhv
  set cnt : ℕ := (x :: rest).countP (E.cs E.PR[j]) with hcnt
  have hcnt' : cnt = rest.countP (E.cs E.PR[j]) + tb := by
    rw [hcnt, htb, List.countP_cons]
  have hrc : rest.countP (E.cs E.PR[j]) ≤ rest.length := List.countP_le_length
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have hhv1 : hv ≤ 1 := by rw [hhv]; split_ifs <;> omega
  have eCr : E.crF (x :: rest) E.PR[j] = ((cnt : ℕ) : ℤ) := rfl
  have eHit : E.hitF S E.PR[j] = ((hv : ℕ) : ℤ) := rfl
  rw [eCr] at mCr
  rw [eHit] at mHit
  -- q := pair code 1
  refine IEnds.setI (IPR.load (z := E.covP+2*j) (IPR.addN (IPR.var r6) (IPR.mulN (IPR.const
    (by push_cast; omega)) (IPR.var h29) (by push_cast; omega)) (by push_cast; omega)) (by omega)
    m30 (H2q3s5E.span_get hL.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ1 a1 o1 m1 => ?_
  -- bb := pair code 2
  refine IEnds.setI (IPR.load (z := E.covP+2*j+1) (w := h2Q3SC E.PR[j].2) (IPR.addN (IPR.addN
    (IPR.var (by rewrite [o1 6 (by decide)]; exact r6)) (IPR.mulN (IPR.const (by push_cast; omega))
    (IPR.var (by rewrite [o1 29 (by decide)]; exact h29)) (by push_cast; omega)) (by push_cast; omega))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega)
    (by rewrite [m1]; exact m31) (H2q3s5E.span_get hL.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ2 a2 o2 m2 => ?_
  have o12 : ∀ y, y ≠ 30 → y ≠ 31 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  have m12 : σ2.mem = σ.mem := by rw [m2, m1]
  -- t := elig
  have hC2 := hE.calls σ2.mem r (by rewrite [m12]; exact hF) hr0
  refine IEnds.callI (hC2.1 E.PR[j] x) (.cons (IPR.var (by rewrite [o12 0 (by decide) (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o12 1 (by decide) (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o12 2 (by decide) (by decide)]; exact r2'))
    (.cons (IPR.var (by rewrite [o2 30 (by decide)]; exact a1))
    (.cons (IPR.var a2)
    (.cons (IPR.var (by rewrite [o12 26 (by decide) (by decide)]; exact h26)) .nil))))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ3 r3 ⟨hret, hμ3, hr3⟩ σ3 a3 o3 m3
  rw [← htb] at hret
  have o13 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [o3 y h3, o12 y h1 h2]
  have m13 : σ3.mem = σ.mem := by rw [m3, hμ3, m12]
  have hrr3 : r ⊆ r3 := hr3
  -- y := cr[j] - t
  refine IEnds.setI (IPR.subN (IPR.load (z := E.crP+j) (w := ((cnt : ℕ) : ℤ)) (IPR.addN
    (IPR.var (by rewrite [o13 11 (by decide) (by decide) (by decide)]; exact r11))
    (IPR.var (by rewrite [o13 29 (by decide) (by decide) (by decide)]; exact h29)) (by push_cast; omega))
    (by omega) (by rewrite [m13]; exact mCr) (hrr3 (H2q3s5E.span_get hL.2.2.2.2.2.1 (by omega) (by omega))))
    (IPR.var (by rw [a3, hret])) (by omega) (by push_cast; omega)) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ4 a4 o4 m4 => ?_
  have o14 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → σ4.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 => by rw [o4 y h4, o13 y h1 h2 h3]
  have m14 : σ4.mem = σ.mem := by rw [m4, m13]
  -- store
  refine IEnds.storeI (b := E.crP+j) (IPR.addN
    (IPR.var (by rewrite [o14 11 (by decide) (by decide) (by decide) (by decide)]; exact r11))
    (IPR.var (by rewrite [o14 29 (by decide) (by decide) (by decide) (by decide)]; exact h29))
    (by push_cast; omega)) (IPR.var a4) (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ5 l5 s5 k5 => ?_
  have o15 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → σ5.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 => by rewrite [l5]; exact o14 y h1 h2 h3 h4
  have k15 : ∀ z, z ≠ E.crP+j → σ5.mem z = σ.mem z := fun z hz => by rw [k5 z hz, m14]
  have hF5 : E.Fix μ0 σ5.mem := (hF.store (w := E.crP+j) (by omega) (by omega) k15)
  set r5 := insert ((E.crP+j : ℕ) : ℤ) r3 with hr5
  have hrr5 : r ⊆ r5 := fun z hz => Set.mem_insert_of_mem _ (hrr3 hz)
  -- h := hit[j]
  refine IEnds.setI (IPR.load (z := E.hitP+j) (w := ((hv : ℕ) : ℤ)) (IPR.addN
    (IPR.var (by rewrite [o15 10 (by decide) (by decide) (by decide) (by decide)]; exact r10))
    (IPR.var (by rewrite [o15 29 (by decide) (by decide) (by decide) (by decide)]; exact h29))
    (by push_cast; omega)) (by omega) (by rewrite [k15 _ (by omega)]; exact mHit)
    (hrr5 (H2q3s5E.span_get hL.2.2.2.2.1 (by omega) (by omega)))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ6 a6 o6 m6 => ?_
  have o16 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 34 → σ6.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 => by rw [o6 y h5, o15 y h1 h2 h3 h4]
  -- z := covHat(K, b, y)
  have hy : cnt - tb ≤ E.W := by omega
  have hC6 := hE.calls σ6.mem r5 (by rewrite [m6]; exact hF5) (hr0.trans hrr5)
  refine IEnds.callI (hC6.2.2.2.1 (cnt - tb) hy)
    (.cons (IPR.var (by rewrite [o16 18 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r18))
    (.cons (IPR.var (by rewrite [o16 19 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r19))
    (.cons (IPR.var (by rewrite [o6 33 (by decide), l5]; exact a4)) .nil)))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret7 μ7 r7 ⟨hret7, hμ7, hr7⟩ σ7 a7 o7 m7
  have o17 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 35 → σ7.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 h6 => by rw [o7 y h6, o16 y h1 h2 h3 h4 h5]
  have m57 : σ7.mem = σ5.mem := by rw [m7, hμ7, m6]
  set zv : ℕ := Greedy.covHat E.K E.b (cnt - tb) with hzv
  have hz : zv ≤ 2^E.b := h2q3s5_covHat_le _ _ (h2q3s5_rateK_pos _ _) _
  have h1z : (1-hv)*zv ≤ 2^E.b :=
    (Nat.mul_le_mul_right zv (show 1-hv ≤ 1 by omega)).trans (by omega)
  have hterm : tb*((1-hv)*zv) ≤ 2^E.b :=
    (Nat.mul_le_mul_right _ htb1).trans (by omega)
  -- rhs := rhs + t*((1-h)*z)
  refine IEnds.setI (IPR.addN (IPR.var (by
      rw [o17 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h28))
    (IPR.mulN (IPR.var (by rw [o7 32 (by decide), o6 32 (by decide), l5, o4 32 (by decide), a3, hret]))
      (IPR.mulN (IPR.subN (IPR.const (by push_cast; omega))
        (IPR.var (by rewrite [o7 34 (by decide)]; exact a6)) hhv1 (by push_cast; omega))
        (IPR.var (by rw [a7, hret7])) (le_trans (Nat.cast_le.mpr (by omega)) hB))
      (le_trans (Nat.cast_le.mpr (by omega)) hB)) (le_trans (Nat.cast_le.mpr (by omega)) hB)) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ8 a8 o8 m8 => ?_
  have hcrv : ((cnt - tb : ℕ) : ℤ) = E.crF rest E.PR[j] := by
    show ((cnt - tb : ℕ) : ℤ) = ((rest.countP (E.cs E.PR[j]) : ℕ) : ℤ)
    congr 1; omega
  have hval : tb*((1-hv)*zv) = h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j]) := by
    have e1 : cnt - tb = rest.countP (E.cs E.PR[j]) := by omega
    rw [hzv, e1]
    unfold h2q3s5CovT
    rw [htb, hhv]
    by_cases g1 : E.cs E.PR[j] x <;> by_cases g2 : S.any (E.cs E.PR[j]) <;> simp [g1, g2]
  have post : ∀ σf : State, σf.mem = σ5.mem → (∀ y, y < 28 → σf.loc y = σ.loc y) →
      σf.loc 29 = j →
      σf.loc 28 = ((min (rhs + h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j])) E.Mc : ℕ) : ℤ) →
      σf.loc 29 = j ∧ (∀ y, y < 28 → σf.loc y = σ.loc y) ∧
      σf.loc 28 = ((min (rhs + h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j])) E.Mc : ℕ) : ℤ) ∧
      E.Mem hitL (crL.set j (E.crF rest E.PR[j])) kxL krL rxL rrL acc σf.mem r7 ∧ r ⊆ r7 ∧
      (∀ z, z ≠ E.crP+j → σf.mem z = σ.mem z) := by
    intro σf hm hl h29' h28'
    refine ⟨h29', hl, h28', ?_, hrr5.trans hr7, fun z hz => by rewrite [hm]; exact k15 z hz⟩
    rw [hm, ← hcrv]
    refine (H2q3s5E.Mem.set_cr (hM.mono (hrr5.trans hr7)) hE.chain hj s5
      (fun y hy => by rw [k5 y hy, m14])).mono le_rfl
  have hre : ∀ y, y < 28 → σ8.loc y = σ.loc y := fun y hy => by
    rw [o8 y (by omega), o17 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have h29' : σ8.loc 29 = j := by
    rw [o8 29 (by decide), o17 29 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h29
  refine IEnds.iteL (ICR.lt (IPR.var (by rewrite [hre 23 (by decide)]; exact r23)) (IPR.var a8)) ?_ ?_
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
  · intro hlt
    refine IEnds.setL (IPR.var (by rewrite [hre 23 (by decide)]; exact r23)) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
      fun σ9 a9 o9 m9 => post σ9 (by rw [m9, m8, m57]) (fun y hy => by rewrite [o9 y (by omega)]; exact hre y hy)
        (by rewrite [o9 29 (by decide)]; exact h29') ?_
    rw [a9, hval] at *
    have : E.Mc < rhs + h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j]) := by exact_mod_cast hlt
    rw [min_eq_right this.le]
  · intro hlt
    refine IEnds.skip (post σ8 (by rw [m8, m57]) hre h29' ?_)
    rw [a8, hval]
    rw [hval] at hlt
    have : ¬ E.Mc < rhs + h2q3s5CovT E.K E.b S rest x (E.cs E.PR[j]) := by exact_mod_cast hlt
    rw [min_eq_left (by omega)]

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: one cap, pass AB (after `q` and `t` are set)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

theorem capAB_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {xP rP tr : ℕ} (hxP : xP < 24) (hrP : rP < 24)
    (htr : tr < 24) {XP RP TR j tb kxv krv lhs rhs : ℕ}
    (hX : σ.loc xP = XP) (hRP : σ.loc rP = RP) (hT : σ.loc tr = TR) (h18 : σ.loc 18 = E.K)
    (h19 : σ.loc 19 = E.b) (h29 : σ.loc 29 = j) (h32 : σ.loc 32 = tb) (h27 : σ.loc 27 = lhs)
    (h28 : σ.loc 28 = rhs) (hTR : TR = E.tK ∨ TR = E.tR)
    (mR : σ.mem (RP+j) = krv) (mX : σ.mem (XP+j) = kxv) (lR : ((RP+j : ℕ) : ℤ) ∈ r)
    (lX : ((XP+j : ℕ) : ℤ) ∈ r) (sR1 : E.s ≤ RP+j) (sR2 : RP+j < E.s+h2Q3SWsCells E.n)
    (sX : XP+j < lim.space) (hne : XP+j ≠ RP+j) (htb : tb ≤ 1) (htk : tb ≤ krv) (hkr : krv ≤ E.W) (hkx : kxv ≤ E.W)
    (hl : lhs + 2^E.b ≤ 4*E.Mc) (hr : rhs + 2^E.b ≤ 4*E.Mc) :
    IEnds lim P d (h2q3s5CapAB A xP rP tr) σ r (2*Tn+100) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 27 = ((lhs + tb*Greedy.capHat E.K E.b (kxv+1) (krv-tb) TR : ℕ) : ℤ) ∧
      σ'.loc 28 = ((rhs + tb*Greedy.capHat E.K E.b kxv (krv-tb) TR : ℕ) : ℤ) ∧
      σ'.mem (RP+j) = ((krv-tb : ℕ) : ℤ) ∧ (∀ z, z ≠ RP+j → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  have hS := hE.std
  have hB := hE.word
  have hw := hS.const_le
  have hsp := hS.space_le
  have hc := hE.chain
  have hWs : E.s+h2Q3SWsCells E.n ≤ lim.space := hc.2.2.2.2.2.2.2.2.2.2.2
  have hb2 : 2^E.b ≤ E.Mc := E.pb_le
  have hWM : E.W+1 ≤ E.Mc := E.W1_le
  -- y := r[j] - t
  refine IEnds.setI (IPR.subN (IPR.load (z := RP+j) (IPR.addN (IPR.var hRP) (IPR.var h29)
    (by push_cast; omega)) (by omega) mR lR) (IPR.var h32) htk (by push_cast; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.storeI (b := RP+j) (IPR.addN (IPR.var (by rewrite [o1 rP (by omega)]; exact hRP))
    (IPR.var (by rewrite [o1 29 (by decide)]; exact h29)) (by push_cast; omega)) (IPR.var a1)
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ2 l2 s2 k2 => ?_
  have o2 : ∀ y, y ≠ 33 → σ2.loc y = σ.loc y := fun y h => by rw [l2, o1 y h]
  have k2' : ∀ z, z ≠ RP+j → σ2.mem z = σ.mem z := fun z hz => by rw [k2 z hz, m1]
  have hF2 : E.Fix μ0 σ2.mem := hF.store sR1 sR2 k2'
  set r2 := insert ((RP+j : ℕ) : ℤ) r with hr2
  have hrr2 : r ⊆ r2 := fun z hz => Set.mem_insert_of_mem _ hz
  -- h := x[j]
  refine IEnds.setI (IPR.load (z := XP+j) (w := (kxv : ℤ)) (IPR.addN (IPR.var (by rewrite [o2 xP (by omega)]; exact hX))
    (IPR.var (by rewrite [o2 29 (by decide)]; exact h29)) (by push_cast; omega)) sX
    (by rewrite [k2' _ hne]; exact mX) (hrr2 lX)) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ3 a3 o3 m3 => ?_
  have o3' : ∀ y, y ≠ 33 → y ≠ 34 → σ3.loc y = σ.loc y := fun y h1 h2 => by rw [o3 y h2, o2 y h1]
  have r33 : σ3.loc 33 = ((krv-tb : ℕ) : ℤ) := by rw [o3 33 (by decide), l2, a1]
  have hC3 := hE.calls σ3.mem r2 (by rewrite [m3]; exact hF2) (hr0.trans hrr2)
  have hz1 := h2q3s5_capHat_le E.K E.b (kxv+1) (krv-tb) TR
  have hz0 := h2q3s5_capHat_le E.K E.b kxv (krv-tb) TR
  refine IEnds.callI (hC3.2.2.2.2.1 (kxv+1) (krv-tb) TR (by omega) (by omega) hTR)
    (.cons (IPR.var (by rewrite [o3' 18 (by decide) (by decide)]; exact h18))
    (.cons (IPR.var (by rewrite [o3' 19 (by decide) (by decide)]; exact h19))
    (.cons (IPR.addN (IPR.var a3) (IPR.const (by push_cast; omega)) (by push_cast; omega))
    (.cons (IPR.var r33)
    (.cons (IPR.var (by rewrite [o3' tr (by omega) (by omega)]; exact hT)) .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret4 μ4 r4 ⟨hret4, hμ4, hr4⟩ σ4 a4 o4 m4
  have o4' : ∀ y, y ≠ 33 → y ≠ 34 → y ≠ 35 → σ4.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [o4 y h3, o3' y h1 h2]
  have hm4 : σ4.mem = σ2.mem := by rw [m4, hμ4, m3]
  have ht4 : tb*Greedy.capHat E.K E.b (kxv+1) (krv-tb) TR ≤ 2^E.b :=
    (Nat.mul_le_mul_right _ htb).trans (by omega)
  refine IEnds.setI (IPR.addN (IPR.var (by rewrite [o4' 27 (by decide) (by decide) (by decide)]; exact h27))
    (IPR.mulN (IPR.var (by rewrite [o4' 32 (by decide) (by decide) (by decide)]; exact h32))
      (IPR.var (by rw [a4, hret4])) (by push_cast; omega)) (by push_cast; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 a5 o5 m5 => ?_
  have hm5 : σ5.mem = σ2.mem := by rw [m5, hm4]
  have hC5 := hE.calls σ5.mem r4 (by rewrite [hm5]; exact hF2) (hr0.trans (hrr2.trans hr4))
  refine IEnds.callI (hC5.2.2.2.2.1 kxv (krv-tb) TR (by omega) (by omega) hTR)
    (.cons (IPR.var (by rewrite [o5 18 (by decide), o4' 18 (by decide) (by decide) (by decide)]; exact h18))
    (.cons (IPR.var (by rewrite [o5 19 (by decide), o4' 19 (by decide) (by decide) (by decide)]; exact h19))
    (.cons (IPR.var (by rewrite [o5 34 (by decide), o4 34 (by decide)]; exact a3))
    (.cons (IPR.var (by rewrite [o5 33 (by decide), o4 33 (by decide)]; exact r33))
    (.cons (IPR.var (by rewrite [o5 tr (by omega), o4' tr (by omega) (by omega) (by omega)]; exact hT))
      .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret6 μ6 r6 ⟨hret6, hμ6, hr6⟩ σ6 a6 o6 m6
  have ht6 : tb*Greedy.capHat E.K E.b kxv (krv-tb) TR ≤ 2^E.b :=
    (Nat.mul_le_mul_right _ htb).trans (by omega)
  refine IEnds.setL (IPR.addN (IPR.var (by
      rw [o6 28 (by decide), o5 28 (by decide), o4' 28 (by decide) (by decide) (by decide)]; exact h28))
    (IPR.mulN (IPR.var (by
      rw [o6 32 (by decide), o5 32 (by decide), o4' 32 (by decide) (by decide) (by decide)]; exact h32))
      (IPR.var (by rw [a6, hret6])) (by push_cast; omega)) (by push_cast; omega))
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ7 a7 o7 m7 => ?_
  have hm7 : σ7.mem = σ2.mem := by rw [m7, m6, hμ6, hm5]
  refine ⟨by rewrite [o7 29 (by decide), o6 29 (by decide), o5 29 (by decide),
      o4' 29 (by decide) (by decide) (by decide)]; exact h29, fun y hy => ?_, ?_, a7, ?_,
    fun z hz => by rewrite [hm7]; exact k2' z hz, hrr2.trans (hr4.trans hr6)⟩
  · rw [o7 y (by omega), o6 y (by omega), o5 y (by omega), o4' y (by omega) (by omega) (by omega)]
  · rw [o7 27 (by decide), o6 27 (by decide), a5]
  · rw [hm7, s2]

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: one key cap and one route cap, pass AB
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

theorem capT_eq {α : Type} (K b : ℕ) (S rest : List α) (x : α) (c : α → Bool) (t e : ℕ) :
    (if c x then 1 else 0)*Greedy.capHat K b (S.countP c+e)
      ((x :: rest).countP c-(if c x then 1 else 0)) t = h2q3s5CapT K b e S rest x (c, t) := by
  unfold h2q3s5CapT
  by_cases h : c x <;> simp [h, List.countP_cons]

theorem keyAB_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.W) (hjK : j < E.KW.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} {lhs rhs : ℕ} (h27 : σ.loc 27 = lhs)
    (h28 : σ.loc 28 = rhs) (hl : lhs + 2^E.b ≤ 4*E.Mc) (hr : rhs + 2^E.b ≤ 4*E.Mc)
    {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hkx : kxL[j]? = some (E.kxF S E.KW[j]))
    (hkr : krL[j]? = some (E.krF (x :: rest) E.KW[j]))
    (hS : S.length ≤ E.C.length) (hrest : rest.length < E.C.length) :
    IEnds lim P d (h2q3s5KeyAB A) σ r (Tr+Tp+2*Tn+150) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 27 = ((lhs + h2q3s5CapT E.K E.b 1 S rest x
        (E.kcap E.KW[j]) : ℕ) : ℤ) ∧
      σ'.loc 28 = ((rhs + h2q3s5CapT E.K E.b 0 S rest x
        (E.kcap E.KW[j]) : ℕ) : ℤ) ∧
      E.Mem hitL crL kxL (krL.set j (E.krF rest E.KW[j]))
        rxL rrL acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.krP+j → σ'.mem z = σ.mem z) := by
  have hjK : j < E.KW.length := by rewrite [length_allWords]; exact hj
  set kw := E.KW[j]'hjK with hkw
  have hS' := hE.std
  have hw := hS'.const_le
  have hsp := hS'.space_le
  have hB := hE.word
  have hCW := hE.cw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL : E.Live r := hE.live.mono hr0
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r12 : σ.loc 12 = (E.kxP : ℤ) := hR.get 12 (by decide) rfl
  have r13 : σ.loc 13 = (E.krP : ℤ) := hR.get 13 (by decide) rfl
  have r17 : σ.loc 17 = (E.n : ℤ) := hR.get 17 (by decide) rfl
  have r18 : σ.loc 18 = (E.K : ℤ) := hR.get 18 (by decide) rfl
  have r19 : σ.loc 19 = (E.b : ℤ) := hR.get 19 (by decide) rfl
  have r20 : σ.loc 20 = (E.tK : ℤ) := hR.get 20 (by decide) rfl
  obtain ⟨-, -, -, -, -, -, -, -, sKx, -, sKr, -⟩ := id hM
  have mKx := H2q3s5E.seg_get sKx hkx
  have mKr := H2q3s5E.seg_get sKr hkr
  have hrank : h2Q3RankCode E.n j = h2Q3WordCode kw := by
    unfold h2Q3RankCode; rw [hkw]; congr 1; simp [List.getD_eq_getElem?_getD, hjK]
  -- q := rank(n, j)
  have hC0 := hE.calls σ.mem r hF hr0
  refine IEnds.callI (hC0.2.2.2.2.2 j hj) (.cons (IPR.var r17) (.cons (IPR.var h29) .nil))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret1 μ1 r1 ⟨hret1, hμ1, hr1⟩ σ1 a1 o1 m1
  have m1' : σ1.mem = σ.mem := by rw [m1, hμ1]
  -- t := keyFits(u, wi, p, x, q)
  have hC1 := hE.calls σ1.mem r1 (by rewrite [m1']; exact hF) (hr0.trans hr1)
  refine IEnds.callI (hC1.2.1 x kw)
    (.cons (IPR.var (by rewrite [o1 0 (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o1 1 (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o1 2 (by decide)]; exact r2'))
    (.cons (IPR.var (by rewrite [o1 26 (by decide)]; exact h26))
    (.cons (IPR.var (by rw [a1, hret1, hrank])) .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩ σ2 a2 o2 m2
  have m2' : σ2.mem = σ.mem := by rw [m2, hμ2, m1']
  have o12 : ∀ y, y ≠ 30 → y ≠ 32 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  set tb : ℕ := if E.ks kw x then 1 else 0 with htb
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have hcnt : (x :: rest).countP (E.ks kw) = rest.countP (E.ks kw) + tb := by
    rw [htb, List.countP_cons]
  have hrc : rest.countP (E.ks kw) ≤ rest.length := List.countP_le_length
  have hsc : S.countP (E.ks kw) ≤ S.length := List.countP_le_length
  have hrr : r ⊆ r2 := hr1.trans hr2
  refine (capAB_round (xP := 12) (rP := 13) (tr := 20) hE (by rewrite [m2']; exact hF) (hr0.trans hrr)
    (by decide) (by decide) (by decide)
    (by rewrite [o12 12 (by decide) (by decide)]; exact r12) (by rewrite [o12 13 (by decide) (by decide)]; exact r13)
    (by rewrite [o12 20 (by decide) (by decide)]; exact r20) (by rewrite [o12 18 (by decide) (by decide)]; exact r18)
    (by rewrite [o12 19 (by decide) (by decide)]; exact r19) (by rewrite [o12 29 (by decide) (by decide)]; exact h29)
    (by rw [a2, hret2]) (by rewrite [o12 27 (by decide) (by decide)]; exact h27)
    (by rewrite [o12 28 (by decide) (by decide)]; exact h28) (Or.inl rfl)
    (by rewrite [m2']; exact mKr) (by rewrite [m2']; exact mKx) (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.2.1 (by omega) (by omega)))
    (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.1 (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
    htb1 (by omega) (by omega) (by omega) hl hr).mono
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ' r' ⟨q29, qy, q27, q28, qm, qk, qr⟩
  refine ⟨q29, fun y hy => by rw [qy y hy, o12 y (by omega) (by omega)], ?_, ?_, ?_, hrr.trans qr,
    fun z hz => by rw [qk z hz, m2']⟩
  · rw [q27, htb, capT_eq]
  · rw [q28, htb]
    have := capT_eq E.K E.b S rest x (E.ks kw) E.tK 0
    simp only [Nat.add_zero] at this
    rw [this]
  · refine H2q3s5E.Mem.set_kr (hM.mono (hrr.trans qr)) hE.chain hj ?_ (fun y hy => by rw [qk y hy, m2'])
    rw [qm]
    show ((((x :: rest).countP (E.ks kw)) - tb : ℕ) : ℤ) = ((rest.countP (E.ks kw) : ℕ) : ℤ)
    congr 1; omega


theorem rteAB_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.RT.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} {lhs rhs : ℕ} (h27 : σ.loc 27 = lhs)
    (h28 : σ.loc 28 = rhs) (hl : lhs + 2^E.b ≤ 4*E.Mc) (hr : rhs + 2^E.b ≤ 4*E.Mc)
    {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hkx : rxL[j]? = some (E.rxF S E.RT[j])) (hkr : rrL[j]? = some (E.rrF (x :: rest) E.RT[j]))
    (hS : S.length ≤ E.C.length) (hrest : rest.length < E.C.length) :
    IEnds lim P d (h2q3s5RteAB A) σ r (Tp+2*Tn+150) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 27 = ((lhs + h2q3s5CapT E.K E.b 1 S rest x (E.rcap E.RT[j]) : ℕ) : ℤ) ∧
      σ'.loc 28 = ((rhs + h2q3s5CapT E.K E.b 0 S rest x (E.rcap E.RT[j]) : ℕ) : ℤ) ∧
      E.Mem hitL crL kxL krL rxL (rrL.set j (E.rrF rest E.RT[j])) acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.rrP+j → σ'.mem z = σ.mem z) := by
  set kw := E.RT[j] with hkw
  have hS' := hE.std
  have hw := hS'.const_le
  have hsp := hS'.space_le
  have hB := hE.word
  have hCW := hE.cw
  have hRW := hE.rw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL : E.Live r := hE.live.mono hr0
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r8 : σ.loc 8 = (E.rteP : ℤ) := hR.get 8 (by decide) rfl
  have r14 : σ.loc 14 = (E.rxP : ℤ) := hR.get 14 (by decide) rfl
  have r15 : σ.loc 15 = (E.rrP : ℤ) := hR.get 15 (by decide) rfl
  have r18 : σ.loc 18 = (E.K : ℤ) := hR.get 18 (by decide) rfl
  have r19 : σ.loc 19 = (E.b : ℤ) := hR.get 19 (by decide) rfl
  have r21 : σ.loc 21 = (E.tR : ℤ) := hR.get 21 (by decide) rfl
  obtain ⟨-, -, -, sRt, -, -, -, -, -, -, -, -, sRx, -, sRr, -⟩ := id hM
  have mKx := H2q3s5E.seg_get sRx hkx
  have mKr := H2q3s5E.seg_get sRr hkr
  have mRt := H2q3s5E.seg_get sRt (show (E.RT.map h2Q3SC)[j]? = some (h2Q3SC kw) by simp [hkw, hj])
  -- q := routes[j]
  refine IEnds.setI (IPR.load (z := E.rteP+j) (IPR.addN (IPR.var r8) (IPR.var h29)
    (by push_cast; omega)) (by omega) mRt (H2q3s5E.span_get hL.2.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ1 a1 o1 m1 => ?_
  -- t := route(u, wi, p, q, x)
  have hC1 := hE.calls σ1.mem r (by rewrite [m1]; exact hF) hr0
  refine IEnds.callI (hC1.2.2.1 kw x)
    (.cons (IPR.var (by rewrite [o1 0 (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o1 1 (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o1 2 (by decide)]; exact r2'))
    (.cons (IPR.var a1)
    (.cons (IPR.var (by rewrite [o1 26 (by decide)]; exact h26)) .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩ σ2 a2 o2 m2
  have m2' : σ2.mem = σ.mem := by rw [m2, hμ2, m1]
  have o12 : ∀ y, y ≠ 30 → y ≠ 32 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  set tb : ℕ := if E.rs kw x then 1 else 0 with htb
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have hcnt : (x :: rest).countP (E.rs kw) = rest.countP (E.rs kw) + tb := by
    rw [htb, List.countP_cons]
  have hrc : rest.countP (E.rs kw) ≤ rest.length := List.countP_le_length
  have hsc : S.countP (E.rs kw) ≤ S.length := List.countP_le_length
  have hrr : r ⊆ r2 := hr2
  refine (capAB_round (xP := 14) (rP := 15) (tr := 21) hE (by rewrite [m2']; exact hF) (hr0.trans hrr)
    (by decide) (by decide) (by decide)
    (by rewrite [o12 14 (by decide) (by decide)]; exact r14) (by rewrite [o12 15 (by decide) (by decide)]; exact r15)
    (by rewrite [o12 21 (by decide) (by decide)]; exact r21) (by rewrite [o12 18 (by decide) (by decide)]; exact r18)
    (by rewrite [o12 19 (by decide) (by decide)]; exact r19) (by rewrite [o12 29 (by decide) (by decide)]; exact h29)
    (by rw [a2, hret2]) (by rewrite [o12 27 (by decide) (by decide)]; exact h27)
    (by rewrite [o12 28 (by decide) (by decide)]; exact h28) (Or.inr rfl)
    (by rewrite [m2']; exact mKr) (by rewrite [m2']; exact mKx) (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.2.2.2 (by omega) (by omega)))
    (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.2.2.1 (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
    htb1 (by omega) (by omega) (by omega) hl hr).mono
    (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ' r' ⟨q29, qy, q27, q28, qm, qk, qr⟩
  refine ⟨q29, fun y hy => by rw [qy y hy, o12 y (by omega) (by omega)], ?_, ?_, ?_, hrr.trans qr,
    fun z hz => by rw [qk z hz, m2']⟩
  · rw [q27, htb, capT_eq]
  · rw [q28, htb]
    have := capT_eq E.K E.b S rest x (E.rs kw) E.tR 0
    simp only [Nat.add_zero] at this
    rw [this]
  · refine H2q3s5E.Mem.set_rr (hM.mono (hrr.trans qr)) hE.chain hj ?_ (fun y hy => by rw [qk y hy, m2'])
    rw [qm]
    show ((((x :: rest).countP (E.rs kw)) - tb : ℕ) : ℤ) = ((rest.countP (E.rs kw) : ℕ) : ℤ)
    congr 1; omega

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: pass C rounds (accepting `x`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

theorem pairC_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.PR.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hhit : hitL[j]? = some (E.hitF S E.PR[j])) :
    IEnds lim P d (h2q3s5PairC A) σ r (Tp+100) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 30 → σ'.loc y = σ.loc y) ∧
      E.Mem (hitL.set j (E.hitF (x :: S) E.PR[j])) crL kxL krL rxL rrL acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.hitP+j → σ'.mem z = σ.mem z) := by
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hpl := h2q3s5_pairs_length E.PR (fun w => h2Q3SC w)
  have hL : E.Live r := hE.live.mono hr0
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r6 : σ.loc 6 = (E.covP : ℤ) := hR.get 6 (by decide) rfl
  have r10 : σ.loc 10 = (E.hitP : ℤ) := hR.get 10 (by decide) rfl
  obtain ⟨-, -, sCov, -, sHit, -⟩ := id hM
  obtain ⟨g1, g2⟩ := h2q3s5_pairs_get E.PR (fun w => h2Q3SC w) j hj
  have m30 := H2q3s5E.seg_get sCov g1
  have m31 := H2q3s5E.seg_get sCov g2
  have mHit := H2q3s5E.seg_get sHit hhit
  set hv : ℕ := if S.any (E.cs E.PR[j]) then 1 else 0 with hhv
  set tb : ℕ := if E.cs E.PR[j] x then 1 else 0 with htb
  have hhv1 : hv ≤ 1 := by rw [hhv]; split_ifs <;> omega
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have eHit : E.hitF S E.PR[j] = ((hv : ℕ) : ℤ) := rfl
  rw [eHit] at mHit
  refine IEnds.setI (IPR.load (z := E.covP+2*j) (IPR.addN (IPR.var r6) (IPR.mulN (IPR.const
    (by push_cast; omega)) (IPR.var h29) (by push_cast; omega)) (by push_cast; omega)) (by omega)
    m30 (H2q3s5E.span_get hL.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.load (z := E.covP+2*j+1) (w := h2Q3SC E.PR[j].2) (IPR.addN (IPR.addN
    (IPR.var (by rewrite [o1 6 (by decide)]; exact r6)) (IPR.mulN (IPR.const (by push_cast; omega))
    (IPR.var (by rewrite [o1 29 (by decide)]; exact h29)) (by push_cast; omega)) (by push_cast; omega))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega)
    (by rewrite [m1]; exact m31) (H2q3s5E.span_get hL.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ2 a2 o2 m2 => ?_
  have o12 : ∀ y, y ≠ 30 → y ≠ 31 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  have m12 : σ2.mem = σ.mem := by rw [m2, m1]
  have hC2 := hE.calls σ2.mem r (by rewrite [m12]; exact hF) hr0
  refine IEnds.callI (hC2.1 E.PR[j] x) (.cons (IPR.var (by rewrite [o12 0 (by decide) (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o12 1 (by decide) (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o12 2 (by decide) (by decide)]; exact r2'))
    (.cons (IPR.var (by rewrite [o2 30 (by decide)]; exact a1))
    (.cons (IPR.var a2)
    (.cons (IPR.var (by rewrite [o12 26 (by decide) (by decide)]; exact h26)) .nil))))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ3 r3 ⟨hret, hμ3, hr3⟩ σ3 a3 o3 m3
  rw [← htb] at hret
  have o13 : ∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [o3 y h3, o12 y h1 h2]
  have m13 : σ3.mem = σ.mem := by rw [m3, hμ3, m12]
  refine IEnds.setI (IPR.load (z := E.hitP+j) (w := ((hv : ℕ) : ℤ)) (IPR.addN
    (IPR.var (by rewrite [o13 10 (by decide) (by decide) (by decide)]; exact r10))
    (IPR.var (by rewrite [o13 29 (by decide) (by decide) (by decide)]; exact h29))
    (by push_cast; omega)) (by omega) (by rewrite [m13]; exact mHit)
    (hr3 (H2q3s5E.span_get hL.2.2.2.2.1 (by omega) (by omega)))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ4 a4 o4 m4 => ?_
  have h32 : σ4.loc 32 = ((tb : ℕ) : ℤ) := by rw [o4 32 (by decide), a3, hret]
  have hle : hv*tb ≤ hv+tb := (Nat.mul_le_mul_left hv htb1).trans (by omega)
  refine IEnds.storeL (b := E.hitP+j) (IPR.addN
    (IPR.var (by rewrite [o4 10 (by decide), o13 10 (by decide) (by decide) (by decide)]; exact r10))
    (IPR.var (by rewrite [o4 29 (by decide), o13 29 (by decide) (by decide) (by decide)]; exact h29))
    (by push_cast; omega))
    (IPR.subN (IPR.addN (IPR.var a4) (IPR.var h32) (by push_cast; omega))
      (IPR.mulN (IPR.var a4) (IPR.var h32) (le_trans (Nat.cast_le.mpr (le_trans hle (show hv+tb ≤ 100 by omega))) (by push_cast; omega))) hle (by push_cast; omega))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 l5 s5 k5 => ?_
  have m45 : σ4.mem = σ.mem := by rw [m4, m13]
  refine ⟨by rewrite [l5, o4 29 (by decide), o13 29 (by decide) (by decide) (by decide)]; exact h29,
    fun y hy => by rw [l5, o4 y (by omega), o13 y (by omega) (by omega) (by omega)], ?_,
    fun z hz => Set.mem_insert_of_mem _ (hr3 hz), fun z hz => by rw [k5 z hz, m45]⟩
  refine (H2q3s5E.Mem.set_hit hM hE.chain hj ?_ (fun y hy => by rw [k5 y hy, m45])).mono
    (fun z hz => Set.mem_insert_of_mem _ (hr3 hz))
  rw [s5]
  show (((hv+tb) - hv*tb : ℕ) : ℤ) = (((if (x :: S).any (E.cs E.PR[j]) then 1 else 0 : ℕ)) : ℤ)
  rw [hhv, htb]
  by_cases g1 : E.cs E.PR[j] x <;> by_cases g2 : S.any (E.cs E.PR[j]) <;> simp [g1, g2]

/-- Key `j`, pass C. -/
theorem keyC_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.W) (hjK : j < E.KW.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hkx : kxL[j]? = some (E.kxF S E.KW[j]))
    (hS : S.length < E.C.length) :
    IEnds lim P d (h2q3s5KeyC A) σ r (Tr+Tp+100) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 30 → σ'.loc y = σ.loc y) ∧
      E.Mem hitL crL (kxL.set j (E.kxF (x :: S) E.KW[j]))
        krL rxL rrL acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.kxP+j → σ'.mem z = σ.mem z) := by
  have hjK : j < E.KW.length := by rewrite [length_allWords]; exact hj
  set kw := E.KW[j]'hjK with hkw
  have hS' := hE.std
  have hw := hS'.const_le
  have hsp := hS'.space_le
  have hB := hE.word
  have hCW := hE.cw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL : E.Live r := hE.live.mono hr0
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r12 : σ.loc 12 = (E.kxP : ℤ) := hR.get 12 (by decide) rfl
  have r17 : σ.loc 17 = (E.n : ℤ) := hR.get 17 (by decide) rfl
  obtain ⟨-, -, -, -, -, -, -, -, sKx, -⟩ := id hM
  have mKx := H2q3s5E.seg_get sKx hkx
  have hrank : h2Q3RankCode E.n j = h2Q3WordCode kw := by
    unfold h2Q3RankCode; rw [hkw]; congr 1; simp [List.getD_eq_getElem?_getD, hjK]
  have hWM : E.W+1 ≤ E.Mc := E.W1_le
  have hC0 := hE.calls σ.mem r hF hr0
  refine IEnds.callI (hC0.2.2.2.2.2 j hj) (.cons (IPR.var r17) (.cons (IPR.var h29) .nil))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret1 μ1 r1 ⟨hret1, hμ1, hr1⟩ σ1 a1 o1 m1
  have m1' : σ1.mem = σ.mem := by rw [m1, hμ1]
  have hC1 := hE.calls σ1.mem r1 (by rewrite [m1']; exact hF) (hr0.trans hr1)
  refine IEnds.callI (hC1.2.1 x kw)
    (.cons (IPR.var (by rewrite [o1 0 (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o1 1 (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o1 2 (by decide)]; exact r2'))
    (.cons (IPR.var (by rewrite [o1 26 (by decide)]; exact h26))
    (.cons (IPR.var (by rw [a1, hret1, hrank])) .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩ σ2 a2 o2 m2
  have m2' : σ2.mem = σ.mem := by rw [m2, hμ2, m1']
  have o12 : ∀ y, y ≠ 30 → y ≠ 32 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  set tb : ℕ := if E.ks kw x then 1 else 0 with htb
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have hsc : S.countP (E.ks kw) ≤ S.length := List.countP_le_length
  have hrr : r ⊆ r2 := hr1.trans hr2
  have r12' : σ2.loc 12 = (E.kxP : ℤ) := by rewrite [o12 12 (by decide) (by decide)]; exact r12
  have r29' : σ2.loc 29 = (j : ℤ) := by rewrite [o12 29 (by decide) (by decide)]; exact h29
  refine IEnds.storeL (b := E.kxP+j) (IPR.addN (IPR.var r12') (IPR.var r29') (by push_cast; omega))
    (IPR.addN (IPR.load (z := E.kxP+j) (w := E.kxF S kw) (IPR.addN (IPR.var r12') (IPR.var r29') (by push_cast; omega))
      (by omega) (by rewrite [m2']; exact mKx) (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.1 (by omega) (by omega))))
      (IPR.var (by rw [a2, hret2])) (by push_cast; omega))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 l5 s5 k5 => ?_
  refine ⟨by rewrite [l5]; exact r29', fun y hy => by rw [l5, o12 y (by omega) (by omega)], ?_,
    fun z hz => Set.mem_insert_of_mem _ (hrr hz), fun z hz => by rw [k5 z hz, m2']⟩
  refine (H2q3s5E.Mem.set_kx hM hE.chain hj ?_ (fun y hy => by rw [k5 y hy, m2'])).mono
    (fun z hz => Set.mem_insert_of_mem _ (hrr hz))
  rw [s5]
  show ((S.countP (E.ks kw) + tb : ℕ) : ℤ) = (((x :: S).countP (E.ks kw) : ℕ) : ℤ)
  rw [htb, List.countP_cons]

/-- Route `j`, pass C. -/
theorem rteC_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r)
    {j : ℕ} (hj : j < E.RT.length) (h29 : σ.loc 29 = j) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {hitL crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL rxL rrL acc σ.mem r)
    (hkx : rxL[j]? = some (E.rxF S E.RT[j])) (hS : S.length < E.C.length) :
    IEnds lim P d (h2q3s5RteC A) σ r (Tp+100) fun σ' r' =>
      σ'.loc 29 = j ∧ (∀ y, y < 30 → σ'.loc y = σ.loc y) ∧
      E.Mem hitL crL kxL krL (rxL.set j (E.rxF (x :: S) E.RT[j])) rrL acc σ'.mem r' ∧ r ⊆ r' ∧
      (∀ z, z ≠ E.rxP+j → σ'.mem z = σ.mem z) := by
  set kw := E.RT[j] with hkw
  have hS' := hE.std
  have hw := hS'.const_le
  have hsp := hS'.space_le
  have hB := hE.word
  have hCW := hE.cw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL : E.Live r := hE.live.mono hr0
  have r0' : σ.loc 0 = (E.u : ℤ) := hR.get 0 (by decide) rfl
  have r1' : σ.loc 1 = (E.wi : ℤ) := hR.get 1 (by decide) rfl
  have r2' : σ.loc 2 = (E.p.val : ℤ) := hR.get 2 (by decide) rfl
  have r8 : σ.loc 8 = (E.rteP : ℤ) := hR.get 8 (by decide) rfl
  have r14 : σ.loc 14 = (E.rxP : ℤ) := hR.get 14 (by decide) rfl
  obtain ⟨-, -, -, sRt, -, -, -, -, -, -, -, -, sRx, -⟩ := id hM
  have mKx := H2q3s5E.seg_get sRx hkx
  have mRt := H2q3s5E.seg_get sRt (show (E.RT.map h2Q3SC)[j]? = some (h2Q3SC kw) by simp [hkw, hj])
  have hWM : E.W+1 ≤ E.Mc := E.W1_le
  refine IEnds.setI (IPR.load (z := E.rteP+j) (IPR.addN (IPR.var r8) (IPR.var h29)
    (by push_cast; omega)) (by omega) mRt (H2q3s5E.span_get hL.2.2.2.1 (by omega) (by omega))) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega)
    fun σ1 a1 o1 m1 => ?_
  have hC1 := hE.calls σ1.mem r (by rewrite [m1]; exact hF) hr0
  refine IEnds.callI (hC1.2.2.1 kw x)
    (.cons (IPR.var (by rewrite [o1 0 (by decide)]; exact r0'))
    (.cons (IPR.var (by rewrite [o1 1 (by decide)]; exact r1'))
    (.cons (IPR.var (by rewrite [o1 2 (by decide)]; exact r2'))
    (.cons (IPR.var a1)
    (.cons (IPR.var (by rewrite [o1 26 (by decide)]; exact h26)) .nil)))))
    hE.dep (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩ σ2 a2 o2 m2
  have m2' : σ2.mem = σ.mem := by rw [m2, hμ2, m1]
  have o12 : ∀ y, y ≠ 30 → y ≠ 32 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  set tb : ℕ := if E.rs kw x then 1 else 0 with htb
  have htb1 : tb ≤ 1 := by rw [htb]; split_ifs <;> omega
  have hsc : S.countP (E.rs kw) ≤ S.length := List.countP_le_length
  have hrr : r ⊆ r2 := hr2
  have r14' : σ2.loc 14 = (E.rxP : ℤ) := by rewrite [o12 14 (by decide) (by decide)]; exact r14
  have r29' : σ2.loc 29 = (j : ℤ) := by rewrite [o12 29 (by decide) (by decide)]; exact h29
  refine IEnds.storeL (b := E.rxP+j) (IPR.addN (IPR.var r14') (IPR.var r29') (by push_cast; omega))
    (IPR.addN (IPR.load (z := E.rxP+j) (w := E.rxF S kw) (IPR.addN (IPR.var r14') (IPR.var r29') (by push_cast; omega))
      (by omega) (by rewrite [m2']; exact mKx) (hrr (H2q3s5E.span_get hL.2.2.2.2.2.2.2.2.1 (by omega) (by omega))))
      (IPR.var (by rw [a2, hret2])) (by push_cast; omega))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil]; omega) fun σ5 l5 s5 k5 => ?_
  refine ⟨by rewrite [l5]; exact r29', fun y hy => by rw [l5, o12 y (by omega) (by omega)], ?_,
    fun z hz => Set.mem_insert_of_mem _ (hrr hz), fun z hz => by rw [k5 z hz, m2']⟩
  refine (H2q3s5E.Mem.set_rx hM hE.chain hj ?_ (fun y hy => by rw [k5 y hy, m2'])).mono
    (fun z hz => Set.mem_insert_of_mem _ (hrr hz))
  rw [s5]
  show ((S.countP (E.rs kw) + tb : ℕ) : ℤ) = (((x :: S).countP (E.rs kw) : ℕ) : ℤ)
  rw [htb, List.countP_cons]

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: the six inner loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem sum_take_succ {β : Type} (l : List β) (f : β → ℕ) (j : ℕ) (hj : j < l.length) :
    ((l.take (j+1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_succ, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]

theorem upd_lt {σ : State} {i : ℕ} {z : ℤ} (y : ℕ) (hy : y < i) :
    ({ σ with loc := Function.update σ.loc i z } : State).loc y = σ.loc y := by
  simp [Function.update_apply, show y ≠ i by omega]


variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

/-- Pass AB over the cover pairs. -/
theorem pairAB_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} (h28 : σ.loc 28 = 0)
    {kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem (E.PR.map (E.hitF S)) (E.PR.map (E.crF (x :: rest))) kxL krL rxL rrL acc σ.mem r)
    (hrest : rest.length < E.C.length) :
    IEnds lim P d (Stmt.for 29 (v 7) (h2q3s5PairAB A)) σ r (E.PR.length*(Tp+Tn+208)+6)
      fun σ' r' => (∀ y, y < 28 → σ'.loc y = σ.loc y) ∧
        σ'.loc 28 = ((min (E.PR.map (h2q3s5CovT E.K E.b S rest x ∘ E.cs)).sum E.Mc : ℕ) : ℤ) ∧
        E.Mem (E.PR.map (E.hitF S)) (E.PR.map (E.crF rest)) kxL krL rxL rrL acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS := hE.std
  have hsp := hS.space_le
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r7 : σ.loc 7 = (E.PR.length : ℤ) := hR.get 7 (by decide) rfl
  refine IEnds.for (fun j σ' r' => (∀ y, y < 28 → σ'.loc y = σ.loc y) ∧
      σ'.loc 28 = ((min ((E.PR.take j).map (h2q3s5CovT E.K E.b S rest x ∘ E.cs)).sum E.Mc : ℕ) : ℤ) ∧
      E.Mem (E.PR.map (E.hitF S)) (h2q3s5Mix E.PR j (E.crF (x :: rest)) (E.crF rest)) kxL krL rxL
        rrL acc σ'.mem r' ∧ r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.PR.length (Tp+Tn+200) ⟨fun y hy => upd_lt y (by omega), by rw [upd_lt 28 (by decide), h28]; simp,
      by rewrite [h2q3s5Mix_zero]; exact hM, le_rfl, hF⟩ ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, h28', hM', hr', hF'⟩
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    refine (pairAB_round (S := S) (rest := rest) hE hR' hF' (hr0.trans hr') hj h29 (by rewrite [hy 26 (by decide)]; exact h26)
      h28' (min_le_right _ _) hM' (h2q3s5Mix_get _ _ _ _ hj) (by simp [hj]) hrest).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, q28, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y hy', hy y hy'], ?_, ?_, hr'.trans qr,
      hF'.store (w := E.crP+j) (by omega) (by omega) qk⟩
    · rw [upd_lt 28 (by decide), q28, sum_take_succ _ _ _ hj]
      congr 1
      simp only [Function.comp_apply]
      rw [Nat.min_def, Nat.min_def, Nat.min_def]; split_ifs <;> omega
    · rw [← h2q3s5Mix_set _ _ _ _ hj]; exact qM
  · rintro σ' r' - ⟨hy, h28', hM', hr', hF'⟩
    refine ⟨hy, by rw [h28', List.take_length], ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.PR (E.crF (x :: rest)) (E.crF rest)]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 7 (by decide)]; exact r7)
  · push_cast; have := hS.const_le; omega


theorem sum_take_succ' {β γ : Type} (l : List β) (g : β → γ) (f : γ → ℕ) (j : ℕ) (hj : j < l.length) :
    (((l.map g).take (j+1)).map f).sum = (((l.map g).take j).map f).sum + f (g l[j]) := by
  rw [sum_take_succ _ _ _ (by simpa using hj)]; simp

theorem capT_take_le {α : Type} (K b e : ℕ) (S rest : List α) (x : α)
    (cs : List ((α → Bool) × ℕ)) (j : ℕ) :
    ((cs.take j).map (h2q3s5CapT K b e S rest x)).sum ≤ j*2^b :=
  (h2q3s5_capT_le K b e S rest x _).trans (Nat.mul_le_mul_right _ (by simp))

/-- Pass AB over the keys. -/
theorem keyAB_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} {L0 R0 : ℕ} (h27 : σ.loc 27 = L0)
    (h28 : σ.loc 28 = R0) (hL0 : L0+(E.W+1)*2^E.b ≤ 4*E.Mc) (hR0 : R0+(E.W+1)*2^E.b ≤ 4*E.Mc)
    {hitL crL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL (E.KW.map (E.kxF S)) (E.KW.map (E.krF (x :: rest))) rxL rrL acc σ.mem r)
    (hS : S.length ≤ E.C.length) (hrest : rest.length < E.C.length) :
    IEnds lim P d (Stmt.for 29 (v 22) (h2q3s5KeyAB A)) σ r (E.W*(Tr+Tp+2*Tn+158)+6)
      fun σ' r' => (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
        σ'.loc 27 = ((L0 + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum : ℕ) : ℤ) ∧
        σ'.loc 28 = ((R0 + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum : ℕ) : ℤ) ∧
        E.Mem hitL crL (E.KW.map (E.kxF S)) (E.KW.map (E.krF rest)) rxL rrL acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS' := hE.std
  have hsp := hS'.space_le
  have hB := hE.word
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r22 : σ.loc 22 = (E.W : ℤ) := hR.get 22 (by decide) rfl
  have hKW : E.KW.length = E.W := length_allWords _
  refine IEnds.for (fun j σ' r' => (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 27 = ((L0 + (((E.KW.map E.kcap).take j).map (h2q3s5CapT E.K E.b 1 S rest x)).sum : ℕ) : ℤ) ∧
      σ'.loc 28 = ((R0 + (((E.KW.map E.kcap).take j).map (h2q3s5CapT E.K E.b 0 S rest x)).sum : ℕ) : ℤ) ∧
      E.Mem hitL crL (E.KW.map (E.kxF S)) (h2q3s5Mix E.KW j (E.krF (x :: rest)) (E.krF rest)) rxL
        rrL acc σ'.mem r' ∧ r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.W (Tr+Tp+2*Tn+150) ⟨fun y hy => upd_lt y (by omega), by rw [upd_lt 27 (by decide), h27]; simp,
      by rw [upd_lt 28 (by decide), h28]; simp, by rewrite [h2q3s5Mix_zero]; exact hM, le_rfl, hF⟩
    ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, h27', h28', hM', hr', hF'⟩
    have hjK : j < E.KW.length := by omega
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    have b1 := capT_take_le E.K E.b 1 S rest x (E.KW.map E.kcap) j
    have b0 := capT_take_le E.K E.b 0 S rest x (E.KW.map E.kcap) j
    have : j*2^E.b ≤ E.W*2^E.b := Nat.mul_le_mul_right _ hj.le
    have e : (E.W+1)*2^E.b = E.W*2^E.b + 2^E.b := by ring
    refine (keyAB_round (S := S) (rest := rest) hE hR' hF' (hr0.trans hr') hj hjK h29 (by rewrite [hy 26 (by decide)]; exact h26)
      h27' h28' (by omega) (by omega) hM' (by simp [hjK]) (h2q3s5Mix_get _ _ _ _ hjK) hS
      hrest).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, q27, q28, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y hy', hy y hy'], ?_, ?_, ?_, hr'.trans qr,
      hF'.store (w := E.krP+j) (by omega) (by omega) qk⟩
    · rw [upd_lt 27 (by decide), q27, sum_take_succ' _ _ _ _ hjK]; push_cast; ring
    · rw [upd_lt 28 (by decide), q28, sum_take_succ' _ _ _ _ hjK]; push_cast; ring
    · rw [← h2q3s5Mix_set _ _ _ _ hjK]; exact qM
  · rintro σ' r' - ⟨hy, h27', h28', hM', hr', hF'⟩
    refine ⟨hy, by rw [h27', ← hKW, List.take_of_length_le (by simp)],
      by rw [h28', ← hKW, List.take_of_length_le (by simp)], ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.KW (E.krF (x :: rest)) (E.krF rest), hKW]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 22 (by decide)]; exact r22)
  · exact le_trans (Nat.cast_le.mpr (show E.W ≤ 4*E.Mc by have := E.W1_le; omega)) hB

/-- Pass AB over the routes. -/
theorem rteAB_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S rest : List (Word E.U.n)} {L0 R0 : ℕ} (h27 : σ.loc 27 = L0)
    (h28 : σ.loc 28 = R0) (hL0 : L0+(E.W+1)*2^E.b ≤ 4*E.Mc) (hR0 : R0+(E.W+1)*2^E.b ≤ 4*E.Mc)
    {hitL crL kxL krL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL (E.RT.map (E.rxF S)) (E.RT.map (E.rrF (x :: rest))) acc σ.mem r)
    (hS : S.length ≤ E.C.length) (hrest : rest.length < E.C.length) :
    IEnds lim P d (Stmt.for 29 (v 9) (h2q3s5RteAB A)) σ r (E.RT.length*(Tp+2*Tn+158)+6)
      fun σ' r' => (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
        σ'.loc 27 = ((L0 + ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum : ℕ) : ℤ) ∧
        σ'.loc 28 = ((R0 + ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum : ℕ) : ℤ) ∧
        E.Mem hitL crL kxL krL (E.RT.map (E.rxF S)) (E.RT.map (E.rrF rest)) acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS' := hE.std
  have hsp := hS'.space_le
  have hB := hE.word
  have hRW := hE.rw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r9 : σ.loc 9 = (E.RT.length : ℤ) := hR.get 9 (by decide) rfl
  refine IEnds.for (fun j σ' r' => (∀ y, y < 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 27 = ((L0 + (((E.RT.map E.rcap).take j).map (h2q3s5CapT E.K E.b 1 S rest x)).sum : ℕ) : ℤ) ∧
      σ'.loc 28 = ((R0 + (((E.RT.map E.rcap).take j).map (h2q3s5CapT E.K E.b 0 S rest x)).sum : ℕ) : ℤ) ∧
      E.Mem hitL crL kxL krL (E.RT.map (E.rxF S)) (h2q3s5Mix E.RT j (E.rrF (x :: rest)) (E.rrF rest))
        acc σ'.mem r' ∧ r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.RT.length (Tp+2*Tn+150) ⟨fun y hy => upd_lt y (by omega), by rw [upd_lt 27 (by decide), h27]; simp,
      by rw [upd_lt 28 (by decide), h28]; simp, by rewrite [h2q3s5Mix_zero]; exact hM, le_rfl, hF⟩
    ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, h27', h28', hM', hr', hF'⟩
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    have b1 := capT_take_le E.K E.b 1 S rest x (E.RT.map E.rcap) j
    have b0 := capT_take_le E.K E.b 0 S rest x (E.RT.map E.rcap) j
    have : j*2^E.b ≤ E.W*2^E.b := Nat.mul_le_mul_right _ (by omega)
    have e : (E.W+1)*2^E.b = E.W*2^E.b + 2^E.b := by ring
    refine (rteAB_round (S := S) (rest := rest) hE hR' hF' (hr0.trans hr') hj h29 (by rewrite [hy 26 (by decide)]; exact h26)
      h27' h28' (by omega) (by omega) hM' (by simp [hj]) (h2q3s5Mix_get _ _ _ _ hj) hS
      hrest).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, q27, q28, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y hy', hy y hy'], ?_, ?_, ?_, hr'.trans qr,
      hF'.store (w := E.rrP+j) (by omega) (by omega) qk⟩
    · rw [upd_lt 27 (by decide), q27, sum_take_succ' _ _ _ _ hj]; push_cast; ring
    · rw [upd_lt 28 (by decide), q28, sum_take_succ' _ _ _ _ hj]; push_cast; ring
    · rw [← h2q3s5Mix_set _ _ _ _ hj]; exact qM
  · rintro σ' r' - ⟨hy, h27', h28', hM', hr', hF'⟩
    refine ⟨hy, by rw [h27', List.take_of_length_le (by simp)],
      by rw [h28', List.take_of_length_le (by simp)], ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.RT (E.rrF (x :: rest)) (E.rrF rest)]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 9 (by decide)]; exact r9)
  · push_cast; have := hS'.const_le; omega

/-- Pass C over the cover pairs. -/
theorem pairC_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {crL kxL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem (E.PR.map (E.hitF S)) crL kxL krL rxL rrL acc σ.mem r) :
    IEnds lim P d (Stmt.for 29 (v 7) (h2q3s5PairC A)) σ r (E.PR.length*(Tp+108)+6)
      fun σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
        E.Mem (E.PR.map (E.hitF (x :: S))) crL kxL krL rxL rrL acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS' := hE.std
  have hsp := hS'.space_le
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r7 : σ.loc 7 = (E.PR.length : ℤ) := hR.get 7 (by decide) rfl
  refine IEnds.for (fun j σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
      E.Mem (h2q3s5Mix E.PR j (E.hitF S) (E.hitF (x :: S))) crL kxL krL rxL rrL acc σ'.mem r' ∧
      r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.PR.length (Tp+100) ⟨fun y hy => upd_lt y (by omega), by rewrite [h2q3s5Mix_zero]; exact hM,
      le_rfl, hF⟩ ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, hM', hr', hF'⟩
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    refine (pairC_round (S := S) hE hR' hF' (hr0.trans hr') hj h29 (by rewrite [hy 26 (by decide)]; exact h26)
      hM' (h2q3s5Mix_get _ _ _ _ hj)).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y (by omega), hy y hy'], ?_, hr'.trans qr,
      hF'.store (w := E.hitP+j) (by omega) (by omega) qk⟩
    rw [← h2q3s5Mix_set _ _ _ _ hj]; exact qM
  · rintro σ' r' - ⟨hy, hM', hr', hF'⟩
    refine ⟨hy, ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.PR (E.hitF S) (E.hitF (x :: S))]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 7 (by decide)]; exact r7)
  · push_cast; have := hS'.const_le; omega

/-- Pass C over the keys. -/
theorem keyC_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {hitL crL krL rxL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL (E.KW.map (E.kxF S)) krL rxL rrL acc σ.mem r)
    (hS : S.length < E.C.length) :
    IEnds lim P d (Stmt.for 29 (v 22) (h2q3s5KeyC A)) σ r (E.W*(Tr+Tp+108)+6)
      fun σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
        E.Mem hitL crL (E.KW.map (E.kxF (x :: S))) krL rxL rrL acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS' := hE.std
  have hsp := hS'.space_le
  have hB := hE.word
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r22 : σ.loc 22 = (E.W : ℤ) := hR.get 22 (by decide) rfl
  have hKW : E.KW.length = E.W := length_allWords _
  refine IEnds.for (fun j σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
      E.Mem hitL crL (h2q3s5Mix E.KW j (E.kxF S) (E.kxF (x :: S))) krL rxL rrL acc σ'.mem r' ∧
      r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.W (Tr+Tp+100) ⟨fun y hy => upd_lt y (by omega), by rewrite [h2q3s5Mix_zero]; exact hM,
      le_rfl, hF⟩ ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, hM', hr', hF'⟩
    have hjK : j < E.KW.length := by omega
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    refine (keyC_round (S := S) hE hR' hF' (hr0.trans hr') hj hjK h29 (by rewrite [hy 26 (by decide)]; exact h26)
      hM' (h2q3s5Mix_get _ _ _ _ hjK) hS).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y (by omega), hy y hy'], ?_, hr'.trans qr,
      hF'.store (w := E.kxP+j) (by omega) (by omega) qk⟩
    rw [← h2q3s5Mix_set _ _ _ _ hjK]; exact qM
  · rintro σ' r' - ⟨hy, hM', hr', hF'⟩
    refine ⟨hy, ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.KW (E.kxF S) (E.kxF (x :: S)), hKW]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 22 (by decide)]; exact r22)
  · exact le_trans (Nat.cast_le.mpr (show E.W ≤ 4*E.Mc by have := E.W1_le; omega)) hB

/-- Pass C over the routes. -/
theorem rteC_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) {x : Word E.U.n}
    (h26 : σ.loc 26 = h2Q3SC x) {S : List (Word E.U.n)}
    {hitL crL kxL krL rrL : List ℤ} {acc : List (Word E.U.n)}
    (hM : E.Mem hitL crL kxL krL (E.RT.map (E.rxF S)) rrL acc σ.mem r)
    (hS : S.length < E.C.length) :
    IEnds lim P d (Stmt.for 29 (v 9) (h2q3s5RteC A)) σ r (E.RT.length*(Tp+108)+6)
      fun σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
        E.Mem hitL crL kxL krL (E.RT.map (E.rxF (x :: S))) rrL acc σ'.mem r' ∧
        r ⊆ r' ∧ E.Fix μ0 σ'.mem := by
  have hS' := hE.std
  have hsp := hS'.space_le
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have r9 : σ.loc 9 = (E.RT.length : ℤ) := hR.get 9 (by decide) rfl
  refine IEnds.for (fun j σ' r' => (∀ y, y < 29 → σ'.loc y = σ.loc y) ∧
      E.Mem hitL crL kxL krL (h2q3s5Mix E.RT j (E.rxF S) (E.rxF (x :: S))) rrL acc σ'.mem r' ∧
      r ⊆ r' ∧ E.Fix μ0 σ'.mem)
    E.RT.length (Tp+100) ⟨fun y hy => upd_lt y (by omega), by rewrite [h2q3s5Mix_zero]; exact hM,
      le_rfl, hF⟩ ?_ ?_ ?_ ?_ (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj h29 ⟨hy, hM', hr', hF'⟩
    have hR' : E.Regs σ'.loc := hR.frame fun y h => hy y (by omega)
    refine (rteC_round (S := S) hE hR' hF' (hr0.trans hr') hj h29 (by rewrite [hy 26 (by decide)]; exact h26)
      hM' (h2q3s5Mix_get _ _ _ _ hj) hS).mono le_rfl ?_
    rintro σ'' r'' ⟨q29, qy, qM, qr, qk⟩
    refine ⟨q29, fun y hy' => by rw [upd_lt y (by omega), qy y (by omega), hy y hy'], ?_, hr'.trans qr,
      hF'.store (w := E.rxP+j) (by omega) (by omega) qk⟩
    rw [← h2q3s5Mix_set _ _ _ _ hj]; exact qM
  · rintro σ' r' - ⟨hy, hM', hr', hF'⟩
    refine ⟨hy, ?_, hr', hF'⟩
    rw [← h2q3s5Mix_full E.RT (E.rxF S) (E.rxF (x :: S))]; exact hM'
  · rintro j σ' r' - - ⟨hy, -⟩
    exact IPR.var (by rewrite [hy 9 (by decide)]; exact r9)
  · push_cast; have := hS'.const_le; omega

end

end H2q3s5
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: one candidate (the outer round)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s5E

variable (E : H2q3s5E)

/-- The outer invariant before candidate `i`. -/
def OInv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  E.Regs σ.loc ∧ E.Fix μ0 σ.mem ∧ r0 ⊆ r ∧ ∃ S : List (Word E.U.n), S.length ≤ i ∧
    σ.loc 24 = (S.length : ℤ) ∧
    Greedy.runFix E.K E.b E.covs E.caps [] E.C = Greedy.runFix E.K E.b E.covs E.caps S (E.C.drop i) ∧
    E.Mem (E.PR.map (E.hitF S)) (E.PR.map (E.crF (E.C.drop i))) (E.KW.map (E.kxF S))
      (E.KW.map (E.krF (E.C.drop i))) (E.RT.map (E.rxF S)) (E.RT.map (E.rrF (E.C.drop i)))
      S.reverse σ.mem r

/-- The clock of pass AB. -/
def tAB (Tp Tn Tr : ℕ) : ℕ :=
  E.PR.length*(Tp+Tn+208)+6+(E.W*(Tr+Tp+2*Tn+158)+6)+(E.RT.length*(Tp+2*Tn+158)+6)

/-- The clock of pass C. -/
def tC (Tp Tr : ℕ) : ℕ :=
  E.PR.length*(Tp+108)+6+(E.W*(Tr+Tp+108)+6)+(E.RT.length*(Tp+108)+6)

/-- The clock of one candidate. -/
def tStep (Tp Tn Tr : ℕ) : ℕ := E.tAB Tp Tn Tr+E.tC Tp Tr+60

end H2q3s5E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

/-- The greedy decision on the counters. -/
theorem decide_eq (S rest : List (Word E.U.n)) (x : Word E.U.n) (hRW : E.RT.length ≤ E.W) :
    Greedy.phiHat E.K E.b E.covs E.caps (x :: S) rest ≤ Greedy.phiHat E.K E.b E.covs E.caps S rest ↔
      ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum ≤
      min (E.PR.map (h2q3s5CovT E.K E.b S rest x ∘ E.cs)).sum E.Mc +
        ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum := by
  have hb := h2q3s5_capT_le E.K E.b 1 S rest x E.caps
  have hlen : E.caps.length ≤ 2*E.W := by
    rw [E.caps_eq, List.length_append, List.length_map, List.length_map, length_allWords]
    have : E.W = 5^E.U.n := rfl
    omega
  have hM : (E.caps.map (h2q3s5CapT E.K E.b 1 S rest x)).sum ≤ E.Mc := by
    refine hb.trans ?_
    rw [E.Mc_eq]; exact Nat.mul_le_mul_right _ hlen
  rw [h2q3s5_delta E.K E.b E.Mc E.covs E.caps S rest x hM, E.caps_eq, E.covs_eq, List.map_map,
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  omega


theorem step_round {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {i : ℕ} (hi : i < E.C.length) {σ : State} {r : Set ℤ}
    (h25 : σ.loc 25 = i) (hI : E.OInv μ0 r0 i σ r) :
    IEnds lim P d (h2q3s5Step A) σ r (E.tStep Tp Tn Tr) fun σ' r' =>
      σ'.loc 25 = i ∧ E.OInv μ0 r0 (i+1) σ' r' := by
  obtain ⟨hR, hF, hr0, S, hSi, h24, hrun, hM⟩ := hI
  have hS' := hE.std
  have hsp := hS'.space_le
  have hB := hE.word
  have hRW := hE.rw
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL : E.Live r := hE.live.mono hr0
  set x := E.C[i] with hx
  set rest := E.C.drop (i+1) with hrest
  have hdrop : E.C.drop i = x :: rest := List.drop_eq_getElem_cons hi
  rw [hdrop] at hrun hM
  have hSl : S.length < E.C.length := by omega
  have hrl : rest.length < E.C.length := by rw [hrest, List.length_drop]; omega
  have r4 : σ.loc 4 = (E.candP : ℤ) := hR.get 4 (by decide) rfl
  have mC := H2q3s5E.seg_get hM.2.1 (show (E.C.map h2Q3SC)[i]? = some (h2Q3SC x) by simp [hx, hi])
  have hT : E.tStep Tp Tn Tr = (E.PR.length*(Tp+Tn+208)+6)+(E.W*(Tr+Tp+2*Tn+158)+6)+
      (E.RT.length*(Tp+2*Tn+158)+6)+((E.PR.length*(Tp+108)+6)+(E.W*(Tr+Tp+108)+6)+
      (E.RT.length*(Tp+108)+6))+60 := rfl
  rw [hT]
  unfold h2q3s5Step
  -- x := cands[i]; lhs := 0; rhs := 0
  refine IEnds.setI (IPR.load (z := E.candP+i) (w := h2Q3SC x) (IPR.addN (IPR.var r4) (IPR.var h25)
    (by push_cast; omega)) (by omega) mC (H2q3s5E.span_get hL.2.1 (by omega) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ2 a2 o2 m2 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ3 a3 o3 m3 => ?_
  have o13 : ∀ y, y ≠ 26 → y ≠ 27 → y ≠ 28 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [o3 y h3, o2 y h2, o1 y h1]
  have m13 : σ3.mem = σ.mem := by rw [m3, m2, m1]
  have hR3 : E.Regs σ3.loc := hR.frame fun y hy => o13 y (by omega) (by omega) (by omega)
  have h26 : σ3.loc 26 = h2Q3SC x := by rw [o3 26 (by decide), o2 26 (by decide), a1]
  have h27 : σ3.loc 27 = ((0 : ℕ) : ℤ) := by rw [o3 27 (by decide), a2]
  -- pass AB
  refine IEnds.thenI (E.PR.length*(Tp+Tn+208)+6) (pairAB_loop (S := S) (rest := rest) hE hR3
    (by rw [m13]; exact hF) hr0 h26 (by rw [a3]; rfl) (by rw [m13]; exact hM) hrl)
    (by simp only [Expr.cost]; omega) ?_
  rintro σA rA ⟨yA, hA28, hMA, hrA, hFA⟩
  have hRA : E.Regs σA.loc := hR3.frame fun y hy => yA y (by omega)
  set mn := min (E.PR.map (h2q3s5CovT E.K E.b S rest x ∘ E.cs)).sum E.Mc with hmn
  have bmin : mn ≤ E.Mc := min_le_right _ _
  have e1 := E.W1pb_le
  have e2 := E.Wpb_le
  have bK1 := h2q3s5_capT_le E.K E.b 1 S rest x (E.KW.map E.kcap)
  have bK0 := h2q3s5_capT_le E.K E.b 0 S rest x (E.KW.map E.kcap)
  have bR1 := h2q3s5_capT_le E.K E.b 1 S rest x (E.RT.map E.rcap)
  have bR0 := h2q3s5_capT_le E.K E.b 0 S rest x (E.RT.map E.rcap)
  rw [List.length_map, length_allWords] at bK1 bK0
  rw [List.length_map] at bR1 bR0
  have eW : 5^E.U.n = E.W := rfl
  rw [eW] at bK1 bK0
  have eR : E.RT.length*2^E.b ≤ E.W*2^E.b := Nat.mul_le_mul_right _ hRW
  refine IEnds.thenI (E.W*(Tr+Tp+2*Tn+158)+6) (keyAB_loop (S := S) (rest := rest) hE hRA hFA
    (hr0.trans hrA) (by rw [yA 26 (by decide)]; exact h26) (by rw [yA 27 (by decide)]; exact h27)
    hA28 (by omega) (by omega) hMA hSl.le hrl)
    (by simp only [Expr.cost]; omega) ?_
  rintro σK rK ⟨yK, hK27, hK28, hMK, hrK, hFK⟩
  have hRK : E.Regs σK.loc := hRA.frame fun y hy => yK y (by omega)
  refine IEnds.thenI (E.RT.length*(Tp+2*Tn+158)+6) (rteAB_loop (S := S) (rest := rest) hE hRK hFK
    ((hr0.trans hrA).trans hrK) (by rw [yK 26 (by decide), yA 26 (by decide)]; exact h26)
    hK27 hK28 (by omega) (by omega) hMK hSl.le hrl)
    (by simp only [Expr.cost]; omega) ?_
  rintro σR rR ⟨yR, hR27, hR28, hMR, hrR, hFR⟩
  have hRR : E.Regs σR.loc := hRK.frame fun y hy => yR y (by omega)
  have y25 : σR.loc 25 = i := by
    rw [yR 25 (by decide), yK 25 (by decide), yA 25 (by decide), o13 25 (by decide) (by decide)
      (by decide), h25]
  have y24 : σR.loc 24 = (S.length : ℤ) := by
    rw [yR 24 (by decide), yK 24 (by decide), yA 24 (by decide), o13 24 (by decide) (by decide)
      (by decide), h24]
  have y26 : σR.loc 26 = h2Q3SC x := by
    rw [yR 26 (by decide), yK 26 (by decide), yA 26 (by decide), h26]
  have hrR0 : r0 ⊆ rR := ((hr0.trans hrA).trans hrK).trans hrR
  have hdec := decide_eq S rest x hRW
  rw [← hmn] at hdec
  refine IEnds.iteL (ICR.lt (IPR.var hR28) (IPR.var hR27)) ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · intro hlt
    have hlt' : mn + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum <
        0 + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum := by exact_mod_cast hlt
    have hnot : ¬ Greedy.phiHat E.K E.b E.covs E.caps (x :: S) rest ≤
        Greedy.phiHat E.K E.b E.covs E.caps S rest := fun h => by have := hdec.mp h; omega
    rw [h2q3s5_runFix_cons, if_neg hnot] at hrun
    exact IEnds.skip ⟨y25, hRR, hFR, hrR0, S, by omega, y24, hrun, hMR⟩
  · intro hlt
    have hlt' : ¬ (mn + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 0 S rest x)).sum <
        0 + ((E.KW.map E.kcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum +
        ((E.RT.map E.rcap).map (h2q3s5CapT E.K E.b 1 S rest x)).sum) := by exact_mod_cast hlt
    have hyes : Greedy.phiHat E.K E.b E.covs E.caps (x :: S) rest ≤
        Greedy.phiHat E.K E.b E.covs E.caps S rest := hdec.mpr (by omega)
    rw [h2q3s5_runFix_cons, if_pos hyes] at hrun
    unfold h2q3s5Accept
    refine IEnds.thenI (E.PR.length*(Tp+108)+6) (pairC_loop (S := S) hE hRR hFR hrR0 y26 hMR)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σP rP ⟨yP, hMP, hrP, hFP⟩
    have hRP : E.Regs σP.loc := hRR.frame fun y hy => yP y (by omega)
    refine IEnds.thenI (E.W*(Tr+Tp+108)+6) (keyC_loop (S := S) hE hRP hFP (hrR0.trans hrP)
      (by rw [yP 26 (by decide)]; exact y26) hMP hSl)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σQ rQ ⟨yQ, hMQ, hrQ, hFQ⟩
    have hRQ : E.Regs σQ.loc := hRP.frame fun y hy => yQ y (by omega)
    refine IEnds.thenI (E.RT.length*(Tp+108)+6) (rteC_loop (S := S) hE hRQ hFQ
      ((hrR0.trans hrP).trans hrQ) (by rw [yQ 26 (by decide), yP 26 (by decide)]; exact y26) hMQ hSl)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σC rC ⟨yC, hMC, hrC, hFC⟩
    have hRC : E.Regs σC.loc := hRQ.frame fun y hy => yC y (by omega)
    have z16 : σC.loc 16 = (E.accP : ℤ) := hRC.get 16 (by decide) rfl
    have z24 : σC.loc 24 = (S.length : ℤ) := by
      rw [yC 24 (by decide), yQ 24 (by decide), yP 24 (by decide), y24]
    have z25 : σC.loc 25 = i := by
      rw [yC 25 (by decide), yQ 25 (by decide), yP 25 (by decide), y25]
    have z26 : σC.loc 26 = h2Q3SC x := by
      rw [yC 26 (by decide), yQ 26 (by decide), yP 26 (by decide), y26]
    refine IEnds.storeI (b := E.accP+S.length) (IPR.addN (IPR.var z16) (IPR.var z24)
      (by push_cast; omega)) (IPR.var z26) (by omega) (by simp only [Cond.cost, Expr.cost]; omega)
      fun σs s1 s2 s3 => ?_
    have w24 : σs.loc 24 = (S.length : ℤ) := by rw [s1, z24]
    refine IEnds.setL (IPR.addN (IPR.var w24) (IPR.const (n := 1) (by push_cast; omega))
      (by push_cast; omega)) (by simp only [Cond.cost, Expr.cost]; omega)
      fun σf f1 f2 f3 => ⟨by rw [f2 25 (by decide), s1, z25], ?_, ?_, ?_, x :: S, ?_, ?_, hrun, ?_⟩
    · exact hRC.frame fun y hy => by rw [f2 y (by omega), s1]
    · rw [f3]; exact H2q3s5E.Fix.store hFC (by omega) (by omega) s3
    · exact (((hrR0.trans hrP).trans hrQ).trans hrC).trans (Set.subset_insert _ _)
    · simp only [List.length_cons]; omega
    · rw [f1]; simp only [List.length_cons]
    · have hacc : S.reverse.length < E.C.length := by rw [List.length_reverse]; exact hSl
      have := H2q3s5E.Mem.snoc_acc hMC hE.chain (x := x) hacc
        (by rw [List.length_reverse]; exact s2) (by rw [List.length_reverse]; exact s3)
      rw [List.length_reverse] at this
      rw [f3, List.reverse_cons]
      exact this

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: the candidate loop and the constant loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s5E

variable (E : H2q3s5E)

/-- The greedy result. -/
abbrev R : List (Word E.U.n) := Greedy.runFix E.K E.b E.covs E.caps [] E.C

theorem OInv_upd {E : H2q3s5E} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {i : ℕ} {σ : State} {r : Set ℤ}
    (h : E.OInv μ0 r0 i σ r) (z : ℤ) :
    E.OInv μ0 r0 i { σ with loc := Function.update σ.loc 25 z } r := by
  obtain ⟨hR, hF, hr0, S, h1, h24, h2, hM⟩ := h
  exact ⟨fun y hy => by rw [H2q3s5.upd_lt y (by omega)]; exact hR y hy, hF, hr0, S, h1,
    by rw [H2q3s5.upd_lt 24 (by decide)]; exact h24, h2, hM⟩

end H2q3s5E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

/-- The loop over the candidates. -/
theorem outer_loop {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} {r : Set ℤ}
    (hR : E.Regs σ.loc) (hF : E.Fix μ0 σ.mem) (hr0 : r0 ⊆ r) (h24 : σ.loc 24 = ((0 : ℕ) : ℤ))
    (hM : E.Mem (E.PR.map (E.hitF [])) (E.PR.map (E.crF E.C)) (E.KW.map (E.kxF []))
      (E.KW.map (E.krF E.C)) (E.RT.map (E.rxF [])) (E.RT.map (E.rrF E.C)) [] σ.mem r) :
    IEnds lim P d (Stmt.for 25 (v 5) (h2q3s5Step A)) σ r (E.C.length*(E.tStep Tp Tn Tr+8)+6)
      fun σ' r' => E.Regs σ'.loc ∧ E.Fix μ0 σ'.mem ∧ r0 ⊆ r' ∧ σ'.loc 24 = (E.R.length : ℤ) ∧
        E.R.length ≤ E.C.length ∧ E.Mem (E.PR.map (E.hitF E.R)) (E.PR.map (E.crF [])) (E.KW.map (E.kxF E.R))
          (E.KW.map (E.krF [])) (E.RT.map (E.rxF E.R)) (E.RT.map (E.rrF [])) E.R.reverse
          σ'.mem r' := by
  have hB := hE.word
  have hCW := hE.cw
  have e1 := E.W1_le
  refine IEnds.for (fun j σ' r' => E.OInv μ0 r0 j σ' r') E.C.length (E.tStep Tp Tn Tr)
    (H2q3s5E.OInv_upd ⟨hR, hF, hr0, [], le_rfl, by rw [h24]; rfl, rfl, hM⟩ 0) ?_ ?_ ?_ ?_
    (le_of_eq (by simp only [Expr.cost]; ring))
  · intro j σ' r' hj h25 hI
    exact (step_round hE hj h25 hI).mono le_rfl fun σ'' r'' ⟨a, b⟩ => ⟨a, H2q3s5E.OInv_upd b _⟩
  · rintro σ' r' - ⟨hR', hF', hr', S, hSl, h24', hrun, hM'⟩
    rw [List.drop_length] at hrun hM'
    have hRS : E.R = S := hrun.trans (by unfold Greedy.runFix; rfl)
    rw [hRS]
    exact ⟨hR', hF', hr', h24', hSl, hM'⟩
  · rintro j σ' r' - - ⟨hR', -⟩
    exact IPR.var (hR'.get 5 (by decide) rfl)
  · exact le_trans (Nat.cast_le.mpr (by omega : E.C.length ≤ 4*E.Mc)) hB

/-- A register multiplied by a constant `N` times. -/
theorem mul_loop {σ : State} {r : Set ℤ} {x h : ℕ} (hx : x ≠ 29) (hh : h ≠ 29) (hhx : h ≠ x)
    {N a c : ℕ} (hN : σ.loc h = (N : ℤ)) (ha : σ.loc x = (a : ℤ)) (hc : 1 ≤ c)
    (hw : ((a*c^N : ℕ) : ℤ) ≤ lim.word) (hcw : (c : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 29 (v h) (.set x (v x *' k c))) σ r (12*N+6) fun σ' r' =>
      σ'.loc x = ((a*c^N : ℕ) : ℤ) ∧ (∀ y, y ≠ x → y ≠ 29 → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (fun j σ' r' => σ'.loc x = ((a*c^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ x → y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) N 4
    ⟨by simp [Function.update_apply, hx, ha], fun y h1 h2 => by simp [Function.update_apply, h2],
      rfl, rfl⟩ ?_ ?_ ?_ hNw (by simp only [Expr.cost]; omega)
  · rintro j σ' r' hj h29 ⟨a1, a2, a3, a4⟩
    have hle : a*c^j*c ≤ a*c^N := by
      rw [mul_assoc, ← pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc hj)
    refine IEnds.setL (IPR.mulN (IPR.var a1) (IPR.const hcw)
      (le_trans (Nat.cast_le.mpr hle) hw)) (by simp only [Expr.cost]; omega)
      fun σ'' b1 b2 b3 => ⟨by rw [b2 29 (Ne.symm hx)]; exact h29, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, hx, ite_false, b1]; push_cast; ring
    · intro y h1 h2
      simp only [Function.update_apply, h2, ite_false]; rw [b2 y h1]; exact a2 y h1 h2
    · rw [b3]; exact a3
    · exact a4
  · rintro σ' r' - ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro j σ' r' - - ⟨a1, a2, a3, a4⟩
    exact IPR.var (by rw [a2 h hhx hh]; exact hN)

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: the prelude (header and constant registers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s5E

variable (E : H2q3s5E)

/-- The registers below `m` hold their constants. -/
def Pref (m : ℕ) (loc : ℕ → ℤ) : Prop := ∀ y, y < m → loc y = ((E.vals.getD y 0 : ℕ) : ℤ)

theorem Pref.get {E : H2q3s5E} {m : ℕ} {loc : ℕ → ℤ} (h : E.Pref m loc) (y : ℕ) (hy : y < m)
    {w : ℕ} (hw : E.vals.getD y 0 = w) : loc y = (w : ℤ) := by rw [h y hy, hw]

end H2q3s5E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

theorem pref_step {σ : State} {r : Set ℤ} {μ : ℕ → ℤ} {T m : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h : E.Pref m σ.loc) (hm : σ.mem = μ) {w : ℕ}
    (hw : E.vals.getD m 0 = w) (he : IPR lim σ r e (w : ℤ)) (hT : e.cost+1 ≤ T)
    (k : ∀ σ' : State, E.Pref (m+1) σ'.loc → σ'.mem = μ →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set m e ;; s) σ r T Q :=
  IEnds.setI he hT fun σ' a o m' => k σ' (fun y hy => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | hy
    · rw [o y (by omega)]; exact h y hy
    · subst hy; rw [a, hw]) (m'.trans hm)

/-- The prelude. -/
theorem pre_ends {σ : State} {r : Set ℤ} (hS : Std lim) (hB : ((4*E.Mc : ℕ) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = (E.u : ℤ)) (l1 : σ.loc 1 = (E.wi : ℤ)) (l2 : σ.loc 2 = (E.p.val : ℤ))
    (l3 : σ.loc 3 = (E.s : ℤ))
    (hh : ∀ i, i < 13 → σ.mem (E.s+i) = ((E.vals.getD (i+4) 0 : ℕ) : ℤ))
    (hn : σ.mem E.u = (E.n : ℤ)) (hK : σ.mem (E.u+8) = (E.K : ℤ))
    (htK : σ.mem (E.u+9) = (E.tK : ℤ)) (htR : σ.mem (E.u+10) = (E.tR : ℤ))
    (hsl : ∀ i, i < 13 → ((E.s+i : ℕ) : ℤ) ∈ r) (hul : ∀ i, i < 11 → ((E.u+i : ℕ) : ℤ) ∈ r)
    (hsS : E.s+13 ≤ lim.space) (huS : E.u+11 ≤ lim.space) :
    IEnds lim P d h2q3s5Pre σ r (12*E.n+12*E.b+200) fun σ' r' =>
      E.Regs σ'.loc ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have e1 := E.W1_le
  have e2 := E.pb_le
  have hb2 : E.b < 2^E.b := Nat.lt_two_pow_self
  have hbn : E.b = 10*E.n+6 := rfl
  have hBb : (E.b : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (by omega)) hB
  have hBn : ((10*E.n+6 : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (by omega)) hB
  have p4 : E.Pref 4 σ.loc := by
    intro y hy
    interval_cases y
    · rw [l0]; rfl
    · rw [l1]; rfl
    · rw [l2]; rfl
    · rw [l3]; rfl
  unfold h2q3s5Pre
  refine pref_step p4 rfl rfl (IPR.load (z := E.s) (IPR.var l3) (by omega) (hh 0 (by decide))
    (hsl 0 (by decide))) (by simp only [Expr.cost]; omega) fun σ5 p5 m5 => ?_
  refine pref_step p5 m5 rfl (IPR.load (z := E.s+1) (IPR.addN (IPR.var (p5.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m5]; exact hh 1 (by decide))
    (hsl 1 (by decide))) (by simp only [Expr.cost]; omega) fun σ6 p6 m6 => ?_
  refine pref_step p6 m6 rfl (IPR.load (z := E.s+2) (IPR.addN (IPR.var (p6.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m6]; exact hh 2 (by decide))
    (hsl 2 (by decide))) (by simp only [Expr.cost]; omega) fun σ7 p7 m7 => ?_
  refine pref_step p7 m7 rfl (IPR.load (z := E.s+3) (IPR.addN (IPR.var (p7.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m7]; exact hh 3 (by decide))
    (hsl 3 (by decide))) (by simp only [Expr.cost]; omega) fun σ8 p8 m8 => ?_
  refine pref_step p8 m8 rfl (IPR.load (z := E.s+4) (IPR.addN (IPR.var (p8.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m8]; exact hh 4 (by decide))
    (hsl 4 (by decide))) (by simp only [Expr.cost]; omega) fun σ9 p9 m9 => ?_
  refine pref_step p9 m9 rfl (IPR.load (z := E.s+5) (IPR.addN (IPR.var (p9.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m9]; exact hh 5 (by decide))
    (hsl 5 (by decide))) (by simp only [Expr.cost]; omega) fun σ10 p10 m10 => ?_
  refine pref_step p10 m10 rfl (IPR.load (z := E.s+6) (IPR.addN (IPR.var (p10.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m10]; exact hh 6 (by decide))
    (hsl 6 (by decide))) (by simp only [Expr.cost]; omega) fun σ11 p11 m11 => ?_
  refine pref_step p11 m11 rfl (IPR.load (z := E.s+7) (IPR.addN (IPR.var (p11.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m11]; exact hh 7 (by decide))
    (hsl 7 (by decide))) (by simp only [Expr.cost]; omega) fun σ12 p12 m12 => ?_
  refine pref_step p12 m12 rfl (IPR.load (z := E.s+8) (IPR.addN (IPR.var (p12.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m12]; exact hh 8 (by decide))
    (hsl 8 (by decide))) (by simp only [Expr.cost]; omega) fun σ13 p13 m13 => ?_
  refine pref_step p13 m13 rfl (IPR.load (z := E.s+9) (IPR.addN (IPR.var (p13.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m13]; exact hh 9 (by decide))
    (hsl 9 (by decide))) (by simp only [Expr.cost]; omega) fun σ14 p14 m14 => ?_
  refine pref_step p14 m14 rfl (IPR.load (z := E.s+10) (IPR.addN (IPR.var (p14.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m14]; exact hh 10 (by decide))
    (hsl 10 (by decide))) (by simp only [Expr.cost]; omega) fun σ15 p15 m15 => ?_
  refine pref_step p15 m15 rfl (IPR.load (z := E.s+11) (IPR.addN (IPR.var (p15.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m15]; exact hh 11 (by decide))
    (hsl 11 (by decide))) (by simp only [Expr.cost]; omega) fun σ16 p16 m16 => ?_
  refine pref_step p16 m16 rfl (IPR.load (z := E.s+12) (IPR.addN (IPR.var (p16.get 3 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m16]; exact hh 12 (by decide))
    (hsl 12 (by decide))) (by simp only [Expr.cost]; omega) fun σ17 p17 m17 => ?_
  refine pref_step p17 m17 rfl (IPR.load (z := E.u) (IPR.var (p17.get 0 (by decide) rfl)) (by omega)
    (by rw [m17]; exact hn) (by simpa using hul 0 (by decide))) (by simp only [Expr.cost]; omega)
    fun σ18 p18 m18 => ?_
  refine pref_step p18 m18 rfl (IPR.load (z := E.u+8) (IPR.addN (IPR.var (p18.get 0 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m18]; exact hK)
    (hul 8 (by decide))) (by simp only [Expr.cost]; omega) fun σ19 p19 m19 => ?_
  refine pref_step p19 m19 (w := 10*E.n+6) rfl (IPR.addN (IPR.mulN (IPR.const (n := 10) (by push_cast; omega))
    (IPR.var (p19.get 17 (by decide) rfl)) (by push_cast; omega)) (IPR.const (n := 6) (by push_cast; omega))
    hBn) (by simp only [Expr.cost]; omega) fun σ20 p20 m20 => ?_
  refine pref_step p20 m20 rfl (IPR.load (z := E.u+9) (IPR.addN (IPR.var (p20.get 0 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m20]; exact htK)
    (hul 9 (by decide))) (by simp only [Expr.cost]; omega) fun σ21 p21 m21 => ?_
  refine pref_step p21 m21 rfl (IPR.load (z := E.u+10) (IPR.addN (IPR.var (p21.get 0 (by decide) rfl))
    (IPR.const (by push_cast; omega)) (by push_cast; omega)) (by omega) (by rw [m21]; exact htR)
    (hul 10 (by decide))) (by simp only [Expr.cost]; omega) fun σ22 p22 m22 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σa aa oa ma => ?_
  have hWn : ((1*5^E.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.mpr (show 1*5^E.n ≤ 4*E.Mc by rw [one_mul]; exact (by omega : E.W ≤ 4*E.Mc))) hB
  refine IEnds.thenI (12*E.n+6) (mul_loop (x := 22) (h := 17) (by decide) (by decide) (by decide)
    (N := E.n) (a := 1) (c := 5) (by rw [oa 17 (by decide)]; exact p22.get 17 (by decide) rfl)
    (by rw [aa]) (by norm_num) hWn (by push_cast; omega) (le_trans (Nat.cast_le.mpr (by omega)) hBb))
    (by simp only [Expr.cost]; omega) ?_
  rintro σb rb ⟨b22, bo, bm, rfl⟩
  have p23 : E.Pref 23 σb.loc := fun y hy => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | hy
    · rw [bo y (by omega) (by omega), oa y (by omega)]; exact p22 y hy
    · subst hy; rw [b22, one_mul]; rfl
  have hW2 : ((2*E.W : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (by omega)) hB
  refine IEnds.setI (IPR.mulN (IPR.const (n := 2) (by push_cast; omega))
    (IPR.var (p23.get 22 (by decide) rfl)) hW2) (by simp only [Expr.cost]; omega)
    fun σc ac oc mc => ?_
  have hMc : ((2*E.W*2^E.b : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.mpr (by rw [← E.Mc_eq]; omega)) hB
  refine (mul_loop (x := 23) (h := 19) (by decide) (by decide) (by decide)
    (N := E.b) (a := 2*E.W) (c := 2) (by rw [oc 19 (by decide)]; exact p23.get 19 (by decide) rfl)
    ac (by norm_num) hMc (by push_cast; omega) hBb).mono (by simp only [Expr.cost]; omega) ?_
  rintro σd rd ⟨d23, dO, dm, rfl⟩
  refine ⟨fun y hy => ?_, by rw [dm, mc, bm, ma, m22], rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | hy
  · rw [dO y (by omega) (by omega), oc y (by omega)]; exact p23 y hy
  · subst hy; rw [d23]; rfl

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: the procedure body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s5E

theorem Mem.keep13 {E : H2q3s5E} {lim : Limits} {hitL crL kxL krL rxL rrL : List ℤ}
    {acc : List (Word E.U.n)} {μ μ' : ℕ → ℤ} {r : Set ℤ}
    (h : E.Mem hitL crL kxL krL rxL rrL acc μ r) (hc : E.Chain lim)
    (hμ : ∀ y, y ≠ E.s+13 → μ' y = μ y) :
    E.Mem hitL crL kxL krL rxL rrL acc μ' (insert ((E.s+13 : ℕ) : ℤ) r) := by
  obtain ⟨s0, s1, s2, s3, s4, l4, s5, l5, s6, l6, s7, l7, s8, l8, s9, l9, sa, sp⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hc
  refine ⟨h2q3s5_seg_keep s0 hμ (by rw [hdr_length]; omega), h2q3s5_seg_keep s1 hμ (by omega),
    h2q3s5_seg_keep s2 hμ (by omega), h2q3s5_seg_keep s3 hμ (by omega),
    h2q3s5_seg_keep s4 hμ (by omega), l4, h2q3s5_seg_keep s5 hμ (by omega), l5,
    h2q3s5_seg_keep s6 hμ (by omega), l6, h2q3s5_seg_keep s7 hμ (by omega), l7,
    h2q3s5_seg_keep s8 hμ (by omega), l8, h2q3s5_seg_keep s9 hμ (by omega), l9,
    h2q3s5_seg_keep sa hμ (by omega), h2q3s5_span_mono sp (Set.subset_insert _ _)⟩

end H2q3s5E

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr} {E : H2q3s5E}

/-- The clock of the body. -/
def bodyT (E : H2q3s5E) (Tp Tn Tr : ℕ) : ℕ :=
  12*E.n+12*E.b+200+2+(E.C.length*(E.tStep Tp Tn Tr+8)+6)+5

/-- The body: prelude, candidate loop, accepted length. -/
theorem body_ends {Tp Tn Tr : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hE : E.Env lim P A d Tp Tn Tr μ0 r0) {σ : State} (hσm : σ.mem = μ0)
    (l0 : σ.loc 0 = (E.u : ℤ)) (l1 : σ.loc 1 = (E.wi : ℤ)) (l2 : σ.loc 2 = (E.p.val : ℤ))
    (l3 : σ.loc 3 = (E.s : ℤ))
    (hn : μ0 E.u = (E.n : ℤ)) (hK : μ0 (E.u+8) = (E.K : ℤ))
    (htK : μ0 (E.u+9) = (E.tK : ℤ)) (htR : μ0 (E.u+10) = (E.tR : ℤ))
    (hul : ∀ i, i < 11 → ((E.u+i : ℕ) : ℤ) ∈ r0) (huS : E.u+11 ≤ lim.space)
    (hM : E.Mem (E.PR.map (E.hitF [])) (E.PR.map (E.crF E.C)) (E.KW.map (E.kxF []))
      (E.KW.map (E.krF E.C)) (E.RT.map (E.rxF [])) (E.RT.map (E.rrF E.C)) [] μ0 r0) :
    IEnds lim P d (h2q3s5Body A) σ r0 (bodyT E Tp Tn Tr) fun σ' r' =>
      E.Fix μ0 σ'.mem ∧ r0 ⊆ r' ∧ E.R.length ≤ E.C.length ∧ σ'.mem (E.s+13) = (E.R.length : ℤ) ∧
      E.Mem (E.PR.map (E.hitF E.R)) (E.PR.map (E.crF [])) (E.KW.map (E.kxF E.R))
        (E.KW.map (E.krF [])) (E.RT.map (E.rxF E.R)) (E.RT.map (E.rrF [])) E.R.reverse
        σ'.mem r' := by
  have hS := hE.std
  have hw := hS.const_le
  have hsp := hS.space_le
  have hB := hE.word
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ca, cb⟩ := hE.chain
  have hL := hE.live
  unfold h2q3s5Body bodyT
  refine IEnds.thenI (12*E.n+12*E.b+200) (pre_ends (P := P) (d := d) (r := r0) hS hB l0 l1 l2 l3
    (fun i hi => by
      rw [hσm, hM.1 i (by rw [H2q3s5E.hdr_length]; exact hi)]
      interval_cases i <;> rfl)
    (by rw [hσm]; exact hn) (by rw [hσm]; exact hK) (by rw [hσm]; exact htK) (by rw [hσm]; exact htR)
    (fun i hi => H2q3s5E.span_get (l := 14) hL.1 (by omega) (by omega)) hul (by omega) huS) (by omega) ?_
  rintro σ1 r1 ⟨hR1, hm1, rfl⟩
  refine IEnds.setI (IPR.const (n := 0) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ2 a2 o2 m2 => ?_
  have hm2 : σ2.mem = μ0 := by rw [m2, hm1, hσm]
  refine IEnds.thenI (E.C.length*(E.tStep Tp Tn Tr+8)+6) (outer_loop hE
    (hR1.frame fun y hy => o2 y (by omega)) (fun z _ => by rw [hm2]) subset_rfl a2
    (by rw [hm2]; exact hM)) (by simp only [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨hR3, hF3, hr3, h24, hlen, hM3⟩
  refine IEnds.storeL (b := E.s+13) (IPR.addN (IPR.var (hR3.get 3 (by decide) rfl))
    (IPR.const (n := 13) (by push_cast; omega)) (by push_cast; omega)) (IPR.var h24) (by omega)
    (by simp only [Expr.cost]; omega) fun σ4 s1 s2 s3 => ⟨H2q3s5E.Fix.store hF3 (by omega)
      (by omega) s3, hr3.trans (Set.subset_insert _ _), hlen, s2,
      H2q3s5E.Mem.keep13 hM3 hE.chain s3⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: word and clock arithmetic
-/

namespace APSPResearch
namespace Frontier

theorem h2q3s5_b_mc (n : ℕ) : 4*(2*5^n*2^(10*n+6)) ≤ 2^(14*n+18) := by
  have h5 := h2q3s5_five_le n
  calc 4*(2*5^n*2^(10*n+6)) ≤ 4*(2*2^(3*n)*2^(10*n+6)) := by gcongr
    _ = 2^(13*n+9) := by
        rw [show 13*n+9 = 3+3*n+(10*n+6) by ring, pow_add, pow_add]; ring
    _ ≤ 2^(14*n+18) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem h2q3s5_b_cov (n K y : ℕ) (hK : K ≤ 8^n) (hy : y ≤ 5^n) :
    2^(10*n+6+3)*(K+2)+y ≤ 2^(14*n+18) := by
  rw [h2q3s5_eight_eq] at hK
  have h5 := h2q3s5_five_le n
  have h1 : 1 ≤ 2^(3*n) := Nat.one_le_two_pow
  have hK2 : K+2 ≤ 3*2^(3*n) := by omega
  have e : 2^(10*n+6+3)*(3*2^(3*n)) = 3*2^(13*n+9) := by
    rw [show 13*n+9 = (10*n+6+3)+3*n by ring, pow_add]; ring
  have h3 : 2^(3*n) ≤ 2^(13*n+9) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4*2^(13*n+9) ≤ 2^(14*n+18) := by
    calc 4*2^(13*n+9) = 2^(13*n+11) := by
          rw [show 13*n+11 = 2+(13*n+9) by ring, pow_add 2 2 (13*n+9)]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2^(10*n+6+3)*(K+2)+y ≤ 2^(10*n+6+3)*(3*2^(3*n)) + 2^(3*n) :=
        add_le_add (Nat.mul_le_mul_left _ hK2) (hy.trans h5)
    _ ≤ _ := by rw [e]; omega

theorem h2q3s5_b_cap (n L X t : ℕ) (hX : X ≤ 5^n+1) (ht : t ≤ 2*(n+2)^(L+8)*8^n+1) :
    X+t ≤ (n+2)^(L+8)*2^(14*n+10) := by
  rw [h2q3s5_eight_eq] at ht
  have h5 := h2q3s5_five_le n
  have hF : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ 2^(3*n) := Nat.one_le_two_pow
  have hFQ : 2^(3*n) ≤ (n+2)^(L+8)*2^(3*n) := Nat.le_mul_of_pos_left _ hF
  have e2 : 2*(n+2)^(L+8)*2^(3*n) = 2*((n+2)^(L+8)*2^(3*n)) := by ring
  have h8 : 8*((n+2)^(L+8)*2^(3*n)) ≤ (n+2)^(L+8)*2^(14*n+10) := by
    calc 8*((n+2)^(L+8)*2^(3*n)) = (n+2)^(L+8)*2^(3*n+3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

theorem h2q3s5_b_rank (n : ℕ) : 5^(n+1) ≤ 2^(14*n+18) :=
  (h2q3s5_five_le (n+1)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The per-candidate clock. -/
theorem h2q3s5_b_step (Tp Tn Tr B V PR W RT : ℕ) (hTp : Tp ≤ B) (hTn : Tn ≤ 20*B) (hTr : Tr ≤ B)
    (h208 : 208 ≤ B) (hPR : PR ≤ 16*V) (hW : W ≤ V) (hRT : RT ≤ V) (hVB : 1 ≤ V*B) :
    PR*(Tp+Tn+208)+6+(W*(Tr+Tp+2*Tn+158)+6)+(RT*(Tp+2*Tn+158)+6)+
      (PR*(Tp+108)+6+(W*(Tr+Tp+108)+6)+(RT*(Tp+108)+6))+60+8 ≤ 1700*(V*B) := by
  have q1 : PR*(Tp+Tn+208) ≤ (16*V)*(43*B) := Nat.mul_le_mul hPR (by omega)
  have q2 : W*(Tr+Tp+2*Tn+158) ≤ V*(43*B) := Nat.mul_le_mul hW (by omega)
  have q3 : RT*(Tp+2*Tn+158) ≤ V*(43*B) := Nat.mul_le_mul hRT (by omega)
  have q4 : PR*(Tp+108) ≤ (16*V)*(43*B) := Nat.mul_le_mul hPR (by omega)
  have q5 : W*(Tr+Tp+108) ≤ V*(43*B) := Nat.mul_le_mul hW (by omega)
  have q6 : RT*(Tp+108) ≤ V*(43*B) := Nat.mul_le_mul hRT (by omega)
  have e1 : (16*V)*(43*B) = 688*(V*B) := by ring
  have e2 : V*(43*B) = 43*(V*B) := by ring
  omega

/-- The callee clocks against `B`. -/
theorem h2q3s5_b_callee (c2 c3 n L W : ℕ) (hW : 1 ≤ W) :
    c2*((n+1)*(L+2)) ≤ (c2+c3+400)*((n+1)*(L+2)*W) ∧
    c3*((W+1)*(10*n+6+1)) ≤ 20*((c2+c3+400)*((n+1)*(L+2)*W)) ∧
    100*(n+1) ≤ (c2+c3+400)*((n+1)*(L+2)*W) ∧ 208 ≤ (c2+c3+400)*((n+1)*(L+2)*W) ∧
    n+1 ≤ (n+1)*(L+2)*W := by
  have hG1 : n+1 ≤ (n+1)*(L+2)*W := by
    calc n+1 = (n+1)*1*1 := by ring
      _ ≤ (n+1)*(L+2)*W := by gcongr <;> omega
  have hG : (n+1)*(L+2) ≤ (n+1)*(L+2)*W := Nat.le_mul_of_pos_right _ hW
  have hk : ∀ a : ℕ, a ≤ c2+c3+400 → a*((n+1)*(L+2)*W) ≤ (c2+c3+400)*((n+1)*(L+2)*W) :=
    fun a ha => Nat.mul_le_mul_right _ ha
  refine ⟨(Nat.mul_le_mul_left _ hG).trans (hk c2 (by omega)), ?_, ?_, ?_, hG1⟩
  · have : (W+1)*(10*n+6+1) ≤ 20*((n+1)*(L+2)*W) := by
      calc (W+1)*(10*n+6+1) ≤ (2*W)*(10*(n+1)) := by gcongr <;> omega
        _ = 20*((n+1)*1*W) := by ring
        _ ≤ 20*((n+1)*(L+2)*W) := by gcongr; omega
    calc c3*((W+1)*(10*n+6+1)) ≤ c3*(20*((n+1)*(L+2)*W)) := Nat.mul_le_mul_left _ this
      _ = 20*(c3*((n+1)*(L+2)*W)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hk c3 (by omega))
  · calc 100*(n+1) ≤ 100*((n+1)*(L+2)*W) := Nat.mul_le_mul_left _ hG1
      _ ≤ _ := hk 100 (by omega)
  · calc 208 ≤ 400*((n+1)*(L+2)*W) := by omega
      _ ≤ _ := hk 400 (by omega)

/-- The whole clock. -/
theorem h2q3s5_b_total (c2 c3 n L W C X : ℕ) (hW : 1 ≤ W) (hC : C ≤ W)
    (hX : X ≤ 1700*((W*W)*((c2+c3+400)*((n+1)*(L+2)*W)))) :
    12*n+12*(10*n+6)+200+2+(C*X+6)+5 ≤
      2124*(c2+c3+400)*((n+1)^2*(L+2)*(W*W*W*W)) := by
  obtain ⟨-, -, -, -, hG1⟩ := h2q3s5_b_callee c2 c3 n L W hW
  set B := (c2+c3+400)*((n+1)*(L+2)*W) with hB
  have hGB : (n+1)*(L+2)*W ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hWW : 1 ≤ W*W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hVB : B ≤ (W*W)*B := Nat.le_mul_of_pos_left _ hWW
  have hWVB : (W*W)*B ≤ W*((W*W)*B) := Nat.le_mul_of_pos_left _ hW
  have h1 : C*X ≤ W*(1700*((W*W)*B)) := Nat.mul_le_mul hC hX
  have e1 : W*(1700*((W*W)*B)) = 1700*(W*((W*W)*B)) := by ring
  have e2 : W*((W*W)*B) = (c2+c3+400)*((n+1)*(L+2)*(W*W*W*W)) := by rw [hB]; ring
  have h5 : (n+1)*(L+2)*(W*W*W*W) ≤ (n+1)^2*(L+2)*(W*W*W*W) := by
    gcongr; exact Nat.le_self_pow (by norm_num) _
  have h6 : 2124*(W*((W*W)*B)) ≤ 2124*(c2+c3+400)*((n+1)^2*(L+2)*(W*W*W*W)) := by
    rw [e2, ← mul_assoc]; exact Nat.mul_le_mul_left _ h5
  omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: the part `greedy`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

namespace H2q3s5E

/-- The body of `H2Q3SWsAt` at the pointers of `E`. -/
def WsBody (E : H2q3s5E) (S rest acc : List (Word E.U.n)) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
    Seg μ E.s [(E.candP : ℤ),((E.Ac.cands E.ρ E.p).length : ℤ),(E.covP : ℤ),((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℤ),
      (E.rteP : ℤ),((h2Q3SRoutes E.Ac E.p).length : ℤ),(E.hitP : ℤ),(E.crP : ℤ),(E.kxP : ℤ),(E.krP : ℤ),
      (E.rxP : ℤ),(E.rrP : ℤ),(E.accP : ℤ),(acc.length : ℤ)] ∧
    H2Q3SIn r E.s (E.s+h2Q3SWsCells E.U.n) E.s 14 ∧
    E.s+14 ≤ E.candP ∧ E.candP+(E.Ac.cands E.ρ E.p).length ≤ E.covP ∧
    E.covP+2*(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ E.rteP ∧ E.rteP+(h2Q3SRoutes E.Ac E.p).length ≤ E.hitP ∧
    E.hitP+(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ E.crP ∧ E.crP+(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ E.kxP ∧
    E.kxP+5^E.U.n ≤ E.krP ∧ E.krP+5^E.U.n ≤ E.rxP ∧ E.rxP+(h2Q3SRoutes E.Ac E.p).length ≤ E.rrP ∧
    E.rrP+(h2Q3SRoutes E.Ac E.p).length ≤ E.accP ∧
    Seg μ E.candP ((E.Ac.cands E.ρ E.p).map h2Q3SC) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.candP (E.Ac.cands E.ρ E.p).length ∧
    Seg μ E.covP ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.covP (2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) ∧
    Seg μ E.rteP ((h2Q3SRoutes E.Ac E.p).map h2Q3SC) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.rteP (h2Q3SRoutes E.Ac E.p).length ∧
    Seg μ E.hitP ((h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb => if S.any (h2Q3SCovSet E.Ac E.p qb) then 1 else 0) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.hitP (h2Q3SCovPairs E.Ac E.ρ E.p).length ∧
    Seg μ E.crP ((h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb => ((rest.countP (h2Q3SCovSet E.Ac E.p qb) : ℕ) : ℤ)) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.crP (h2Q3SCovPairs E.Ac E.ρ E.p).length ∧
    Seg μ E.kxP ((allWords E.U.n).map fun k => ((S.countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ)) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.kxP (5^E.U.n) ∧
    Seg μ E.krP ((allWords E.U.n).map fun k => ((rest.countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ)) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.krP (5^E.U.n) ∧
    Seg μ E.rxP ((h2Q3SRoutes E.Ac E.p).map fun q => ((S.countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ)) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.rxP (h2Q3SRoutes E.Ac E.p).length ∧
    Seg μ E.rrP ((h2Q3SRoutes E.Ac E.p).map fun q => ((rest.countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ)) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.rrP (h2Q3SRoutes E.Ac E.p).length ∧
    Seg μ E.accP (acc.map h2Q3SC) ∧
    H2Q3SIn r (E.s+14) (E.s+h2Q3SWsCells E.U.n) E.accP acc.length ∧
    E.accP+(E.Ac.cands E.ρ E.p).length+(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ E.s+h2Q3SWsCells E.U.n

theorem hitF_map (E : H2q3s5E) (S : List (Word E.U.n)) :
    E.PR.map (E.hitF S) = E.PR.map fun qb => if S.any (h2Q3SCovSet E.Ac E.p qb) then 1 else 0 := by
  congr 1; funext qb; unfold H2q3s5E.hitF; split <;> simp_all

theorem seg_hdr {E : H2q3s5E} {μ : ℕ → ℤ} {x : ℤ} (h : Seg μ E.s (E.hdr ++ [x])) : Seg μ E.s E.hdr :=
  fun i hi => by
    have := h i (by simp only [List.length_append, List.length_singleton]; omega)
    rwa [List.getElem_append_left hi] at this

end H2q3s5E

namespace H2q3s5

/-- The procedure on the unit and the workspace of `E`. -/
theorem greedy_E {c2 c3 : ℕ} {A : H2Q3SAddr} {P : Program}
    (hP0 : P[A.greedy]? = some (h2q3s5Body A))
    (hPred : H2Q3SPredSpec c2 A P) (hNum : H2Q3SNumSpec c3 A P)
    (hRank : H2Q3SRankSpec 100 {A with rank := A.greedy+1} P)
    {lim : Limits} {d : ℕ} (E : H2q3s5E) {μ : ℕ → ℤ} {r : Set ℤ}
    (hU : H2Q3SUnitLim E.U lim d 3) (hC : H2Q3SCtxAt E.U E.Ac E.ρ μ r E.u E.top)
    (hBnd : H2Q3SBnd E.U E.Ac E.ρ) (hWi : H2Q3SWiAt E.U E.Ac μ r E.wi) (htop : E.top ≤ E.wi)
    (hwi : E.wi+5^E.U.n*(E.U.L+3) ≤ E.s) (hs : E.s+h2Q3SWsCells E.U.n ≤ lim.space)
    (hWs : E.WsBody [] E.C [] μ r) :
    IMeets lim P A.greedy d [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),(E.s : ℤ)] μ r
      (2124*(c2+c3+400)*((E.U.n+1)^2*(E.U.L+2)*625^E.U.n))
      (fun _ μ' r' => SameOutside μ μ' E.s (h2Q3SWsCells E.U.n) ∧ r ⊆ r' ∧
        H2Q3SWsAt E.Ac E.ρ E.p E.R [] E.R.reverse μ' r' E.s) := by
  obtain ⟨h0, i0, c0, c1, c2', c3', c4, c5, c6, c7, c8, c9, sC, iC, sCov, iCov, sR, iR, sH, iH,
    sCr, iCr, sKx, iKx, sKr, iKr, sRx, iRx, sRr, iRr, sA, iA, ca⟩ := hWs
  have hS := hU.1
  have hdep := hU.2.1
  have hWd := hU.2.2
  have hbig := h2q3s5_word_big E.U.n E.U.L
  have hW1 := E.W_pos
  have hCW : E.C.length ≤ E.W := (List.length_filter_le _ _).trans (by rw [length_allWords])
  have hRW : E.RT.length ≤ E.W := (List.length_filter_le _ _).trans (by rw [length_allWords])
  have hchain : E.Chain lim := ⟨c0, c1, c2', c3', c4, c5, c6, c7, c8, c9, ca, hs⟩
  -- the context words
  obtain ⟨catJ, catL, sU, iU, -⟩ := id hC
  have hcw : 11 ≤ h2Q3SCtxW E.U.L := by unfold h2Q3SCtxW; omega
  have hlen := h2q3s5_ctxWords_length E.U E.Ac E.ρ catJ catL (E.Ac.rateK E.ρ) (E.Ac.tK E.ρ)
    (E.Ac.tR E.ρ)
  have g0 := sU 0 (by rw [hlen]; omega)
  have g8 := sU 8 (by rw [hlen]; omega)
  have g9 := sU 9 (by rw [hlen]; omega)
  have g10 := sU 10 (by rw [hlen]; omega)
  simp only [h2Q3SCtxWords, List.append_assoc, List.cons_append, List.getElem_cons_succ,
    List.getElem_cons_zero, add_zero] at g0 g8 g9 g10
  have hul : ∀ i, i < 11 → ((E.u+i : ℕ) : ℤ) ∈ r := fun i hi =>
    H2q3s5E.span_get iU.2.2 (by omega) (by have := iU.2.1; omega)
  have huS : E.u+11 ≤ lim.space := by have := iU.2.1; omega
  -- the callees
  have hcalls : ∀ μ' r', E.Fix μ μ' → r ⊆ r' →
      E.Calls lim P A d (c2*((E.U.n+1)*(E.U.L+2))) (c3*((E.W+1)*(E.b+1))) (100*(E.U.n+1)) μ' r' := by
    intro μ' r' hF hr
    have hag : ∀ z, z < E.s → μ' z = μ z := fun z hz => hF z (Or.inl hz)
    have hC' := h2q3s5_ctx_trans hC (fun z hz => hag z (by omega)) hr
    have hWi' := h2q3s5_wi_trans hWi (fun z hz => hag z (by omega)) hr
    obtain ⟨-, -, pe, pk, pr⟩ := hPred lim (d+1) E.U E.Ac E.ρ μ' r' E.u E.top E.wi
      ⟨hS, by omega, hWd⟩ hC' hBnd hWi' htop (by omega)
    have hK1 : 1 ≤ E.K := h2q3s5_rateK_pos E.Ac E.ρ
    have hKle : E.K ≤ 8^E.U.n := h2q3s5_rateK_le E.Ac E.ρ
    have hcov : ∀ y, y ≤ E.W → (((2^(E.b+3)*(E.K+2)+y : ℕ)) : ℤ) ≤ lim.word := fun y hy =>
      le_trans (Nat.cast_le.mpr ((h2q3s5_b_cov E.U.n E.K y hKle hy).trans hbig)) hWd
    refine ⟨fun qb ω => (pe E.p qb.1 qb.2 ω).mono le_rfl fun ret μ2 r2 ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩,
      fun ω k => (pk E.p ω k).mono le_rfl fun ret μ2 r2 ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩,
      fun q ω => (pr E.p q ω).mono le_rfl fun ret μ2 r2 ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩,
      fun y hy => ((hNum lim (d+1) E.K E.b y μ' r' hS (by omega) hK1 (hcov y hy)).1).mono
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) (fun _ _ _ h => h),
      fun X y t hX hy ht => ((hNum lim (d+1) E.K E.b y μ' r' hS (by omega) hK1 (hcov y hy)).2 X t
        (le_trans (Nat.cast_le.mpr (h2q3s5_b_cap E.U.n E.U.L X t hX (by
          rcases ht with rfl | rfl
          exacts [h2q3s5_tK_le E.Ac E.ρ, h2q3s5_tR_le E.Ac E.ρ]))) hWd)).mono
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) (fun _ _ _ h => h),
      fun j hj => (hRank lim (d+1) E.U.n j μ' r' hS (by omega)
        (le_trans (Nat.cast_le.mpr ((h2q3s5_b_rank _).trans hbig)) hWd) hj).mono le_rfl
        (fun _ _ _ h => h)⟩
    · rw [h1]; by_cases hP : E.Ac.Eligible E.p qb.1 (E.Ac.rawKey E.p qb.2).1 ω <;>
        simp [hP, h2Q3SCovSet]
    · rw [h1]; by_cases hP : E.Ac.KeyFits E.ρ E.p ω (k, E.Ac.canonKey E.ρ) <;>
        simp [hP, h2Q3SKeySet]
    · rw [h1]; by_cases hP : E.Ac.RouteOK E.ρ E.p q ω <;> simp [hP, h2Q3SRteSet]
  have hE : E.Env lim P A d (c2*((E.U.n+1)*(E.U.L+2))) (c3*((E.W+1)*(E.b+1))) (100*(E.U.n+1)) μ r :=
    { std := hS, dep := by omega, chain := hchain,
      word := le_trans (Nat.cast_le.mpr
        (show 4*E.Mc ≤ h2Q3SUnitWord E.U.n E.U.L from (h2q3s5_b_mc E.U.n).trans hbig)) hWd,
      cw := hCW, rw := hRW, calls := hcalls,
      live := ⟨i0.2.2, iC.2.2, iCov.2.2, iR.2.2, iH.2.2, iCr.2.2, iKx.2.2, iKr.2.2, iRx.2.2,
        iRr.2.2⟩ }
  -- the clock
  have hbody : bodyT E (c2*((E.U.n+1)*(E.U.L+2))) (c3*((E.W+1)*(E.b+1))) (100*(E.U.n+1)) ≤
      2124*(c2+c3+400)*((E.U.n+1)^2*(E.U.L+2)*625^E.U.n) := by
    obtain ⟨b1, b2, b3, b4, -⟩ := h2q3s5_b_callee c2 c3 E.U.n E.U.L E.W hW1
    have hPR : E.PR.length ≤ 16*(E.W*E.W) := by
      have e : 16+16*25^E.U.n = 16+16*(E.W*E.W) := by
        show 16+16*25^E.U.n = 16+16*(5^E.U.n*5^E.U.n); rw [← mul_pow]; norm_num
      have ca' : E.accP+E.C.length+E.PR.length ≤ E.s+(16+16*25^E.U.n) := ca
      have c0' : E.s+14 ≤ E.candP := c0
      rw [e] at ca'
      obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, d9, -, -⟩ := hchain
      linarith
    have hX := h2q3s5_b_step (c2*((E.U.n+1)*(E.U.L+2))) (c3*((E.W+1)*(E.b+1))) (100*(E.U.n+1))
      ((c2+c3+400)*((E.U.n+1)*(E.U.L+2)*E.W)) (E.W*E.W) E.PR.length E.W E.RT.length b1 b2 b3 b4
      hPR (Nat.le_mul_of_pos_left _ hW1) (hRW.trans (Nat.le_mul_of_pos_left _ hW1))
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have h625 : E.W*E.W*E.W*E.W = 625^E.U.n := by
      show 5^E.U.n*5^E.U.n*5^E.U.n*5^E.U.n = 625^E.U.n
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have := h2q3s5_b_total c2 c3 E.U.n E.U.L E.W E.C.length _ hW1 hCW hX
    rw [h625] at this
    exact this
  -- the start memory
  have hM : E.Mem (E.PR.map (E.hitF [])) (E.PR.map (E.crF E.C)) (E.KW.map (E.kxF []))
      (E.KW.map (E.krF E.C)) (E.RT.map (E.rxF [])) (E.RT.map (E.rrF E.C)) [] μ r := by
    rw [← H2q3s5E.hitF_map] at sH
    exact ⟨H2q3s5E.seg_hdr (x := (([] : List (Word E.U.n)).length : ℤ)) h0, sC, sCov, sR, sH,
      by simp, sCr, by simp, sKx, by simp [length_allWords], sKr, by simp [length_allWords], sRx,
      by simp, sRr, by simp, sA, iA.2.2⟩
  refine ⟨_, hP0, ?_⟩
  refine (body_ends (σ := ⟨frame [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),(E.s : ℤ)], μ⟩) hE rfl rfl rfl
    rfl rfl g0 g8 g9 g10 hul huS hM).mono hbody ?_
  rintro σ' r' ⟨hF, hr, hlenR, h13, hM'⟩
  refine ⟨fun z hz => hF z hz, hr, ?_⟩
  obtain ⟨s0, s1, s2, s3, s4, -, s5, -, s6, -, s7, -, s8, -, s9, -, sa, sp⟩ := hM'
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := hE.live.mono hr
  have hdr14 := h2q3s5_seg_snoc (μ' := σ'.mem) s0 (z := (E.R.reverse.length : ℤ))
    (by rw [H2q3s5E.hdr_length, List.length_reverse]; exact h13) (fun _ _ => rfl)
  rw [H2q3s5E.hitF_map] at s4
  have hWs' : E.WsBody E.R [] E.R.reverse σ'.mem r' :=
    ⟨hdr14, ⟨le_rfl, by linarith, v0⟩, c0, c1, c2', c3', c4, c5, c6, c7, c8, c9,
      s1, ⟨by linarith, by linarith, v1⟩, s2, ⟨by linarith, by linarith, v2⟩, s3, ⟨by linarith, by linarith, v3⟩,
      s4, ⟨by linarith, by linarith, v4⟩, s5, ⟨by linarith, by linarith, v5⟩, s6, ⟨by linarith, by linarith, v6⟩,
      s7, ⟨by linarith, by linarith, v7⟩, s8, ⟨by linarith, by linarith, v8⟩, s9, ⟨by linarith, by linarith, v9⟩,
      sa, ⟨by linarith, by rw [List.length_reverse]; linarith, sp⟩, ca⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, hWs'⟩

/-- The greedy specification from the callee specifications. -/
theorem greedy_spec {c2 c3 : ℕ} {A : H2Q3SAddr} {P : Program}
    (hP0 : P[A.greedy]? = some (h2q3s5Body A))
    (hPred : H2Q3SPredSpec c2 A P) (hNum : H2Q3SNumSpec c3 A P)
    (hRank : H2Q3SRankSpec 100 {A with rank := A.greedy+1} P) :
    H2Q3SGreedySpec (2124*(c2+c3+400)) A P := by
  intro lim d U Ac ρ μ r u top wi s p hU hC hBnd hWi htop hwi hs hWs
  obtain ⟨candP, covP, rteP, hitP, crP, kxP, krP, rxP, rrP, accP, hb⟩ := hWs
  exact greedy_E hP0 hPred hNum hRank
    ⟨U, Ac, ρ, p, u, wi, s, top, candP, covP, rteP, hitP, crP, kxP, krP, rxP, rrP, accP⟩
    hU hC hBnd hWi htop hwi hs hb

end H2q3s5

/-- The part: the greedy body, then a private copy of `rank` at `greedy+1`. -/
def h2q3s5Part (c2 c3 : ℕ) : H2Q3SPart 1 (fun A _ => A.greedy)
    (fun A P => H2Q3SPredSpec c2 A P ∧ H2Q3SNumSpec c3 A P)
    (H2Q3SGreedySpec (2124*(c2+c3+400))) where
  lib := fun A => [h2q3s5Body A, h2q3sRankBody]
  len := 2
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst ⟨hPred, hNum⟩
    have hA : A.greedy = base := by simpa using hown 0
    have hP0 : P[A.greedy]? = some (h2q3s5Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    have hRank : H2Q3SRankSpec 100 {A with rank := A.greedy+1} P :=
      h2q3sRankPart.spec _ P (base+1) (fun _ => by show A.greedy+1 = base+1+0; omega)
        (fun i hi => by
          have hi0 : i = 0 := by
            have : i < 1 := hi
            omega
          subst hi0
          show P[base+1+0]? = some h2q3sRankBody
          simpa using hinst 1 (by simp)) trivial
    exact H2q3s5.greedy_spec hP0 hPred hNum hRank

/-- (P5, L) The fixed-point greedy pass on counters. -/
theorem h2Q3S_p5_greedy_done : stub_pi% @h2Q3S_p5_greedy.stmt :=
  fun c2 c3 => ⟨2124*(c2+c3+400), ⟨h2q3s5Part c2 c3⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7b (`unitRun`): list-length bounds
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

theorem h2q3s7_runFix_length {α : Type} (K b : ℕ) (covs : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) : ∀ (S rest : List α),
    (Greedy.runFix K b covs caps S rest).length ≤ S.length+rest.length
  | S, [] => by simp [Greedy.runFix]
  | S, x :: rest => by
    rw [h2q3s5_runFix_cons]
    split_ifs
    · have := h2q3s7_runFix_length K b covs caps (x :: S) rest
      simp only [List.length_cons] at this ⊢; omega
    · have := h2q3s7_runFix_length K b covs caps S rest
      simp only [List.length_cons]; omega

theorem h2q3s7_complete_length {α : Type} (covs : List (α → Bool)) (xs : List α) :
    ∀ S : List α, (Greedy.complete covs xs S).length ≤ S.length+covs.length := by
  induction covs with
  | nil => intro S; simp [Greedy.complete]
  | cons c cs ih =>
    intro S
    simp only [Greedy.complete, List.foldl_cons] at ih ⊢
    split_ifs
    · have := ih S; simp only [List.length_cons]; omega
    · split
      · next y _ => have := ih (y :: S); simp only [List.length_cons] at this ⊢; omega
      · have := ih S; simp only [List.length_cons]; omega

theorem h2q3s7_coverList_length {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (p : A.Pre) : (A.coverList ρ p).length ≤ 5^U.n*5^U.n := by
  unfold UnitAct.coverList
  rw [List.length_flatMap]
  calc ((allWords U.n).map fun q => ((allWords U.n).filterMap _).length).sum
      ≤ ((allWords U.n).map fun _ => 5^U.n).sum := by
        apply List.sum_le_sum
        intro q _
        exact (List.length_filterMap_le _ _).trans (length_allWords _).le
    _ = 5^U.n*5^U.n := by simp [length_allWords]

theorem h2q3s7_smpFix_length {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.smpFix ρ p).length ≤ 5^U.n+5^U.n*5^U.n := by
  unfold UnitAct.smpFix
  have h1 := h2q3s7_complete_length (A.coverList ρ p) (A.cands ρ p)
    (Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))
  have h2 := h2q3s7_runFix_length (A.rateK ρ) (fixBits U) (A.coverList ρ p) (A.capList ρ p) []
    (A.cands ρ p)
  have h3 := A.length_cands_le ρ p
  have h4 := h2q3s7_coverList_length A ρ p
  simp only [List.length_nil, zero_add] at h2
  omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `samples`: the assembly (P8, proved)

* the eleven native libraries are placed one after another (`H2Q3SKit.lib`), and the address
  record is filled from their entry offsets (`H2Q3SKit.addr`);
* the driver specification gives the run, the record and `H2Q3OSmpAt` for `h2Q3Smp`;
* `h2Q3Smp_good` (proved here) gives `H2Q3OSmpGood` for every input: `smpFix_correct_all`
  and `smpFix_ok` with feasibility from `ValidCls`, and the list cap `h2q3s7_smpFix_length`;
* the clock is `K₀·(KS+1)·(h2Env+1)` on the regular set (`h2Q3S_cost`), and off it
  `g = c·(polyBound+1)` (`h2Q3S_caps`). The need is `polyBound`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The samples are good for every input -/

/-- The fixed-point samples are correct and meet the full spec on every valid class, for
every input. -/
theorem h2Q3Smp_good (C : MixCert) (Nb : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) :
    H2Q3OSmpGood C Nb G sel (h2Q3Smp C G sel) := by
  have hOK : ∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (h2Q3Smp C G sel τ) := by
    intro τ c hv f
    exact ((G.fam τ).uact (selPolicy C (sel τ)) c f).smpFix_ok ((G.fam τ).clsρ c f)
      (unitActOf_feasible ((G.fam τ).U f) ((G.fam τ).clsρ c f) (selPolicy C (sel τ) c f)
        (fun d => hv.2 f d))
  exact ⟨fun τ => (hOK τ).correct,
    fun τ c f p => h2q3s7_smpFix_length ((G.fam τ).uact (selPolicy C (sel τ)) c f) _ p, fun _ => hOK⟩

/-! ## Linking -/

/-- Splitting an installed library. -/
theorem h2Q3S_installed_append {P : Program} {base : ℕ} {l₁ l₂ : Program}
    (h : Installed P base (l₁ ++ l₂)) : Installed P base l₁ ∧ Installed P (base+l₁.length) l₂ := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getElem?_append_left hi]
  · intro i hi
    have := h (l₁.length+i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem?_append_right (by omega)]
    congr 1
    omega

theorem h2Q3S_installed_eq {P : Program} {a b : ℕ} {l : Program} (hab : a = b)
    (h : Installed P a l) : Installed P b l := hab ▸ h

/-- All parts with their constants. -/
structure H2Q3SKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) where
  c1 : ℕ
  c2a : ℕ
  c2b : ℕ
  c3 : ℕ
  c3b : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7a : ℕ
  c7b : ℕ
  c7c : ℕ
  X1 : H2Q3SPart 1 (fun A _ => A.rank) (fun _ _ => True) (H2Q3SRankSpec c1)
  X2a : H2Q3SPart 1 (fun A _ => A.wiTab) (fun _ _ => True) (H2Q3SWiSpec c2a)
  X2b : H2Q3SPart 5 (fun A => ![A.shaped, A.inc, A.elig, A.keyFits, A.route]) (fun _ _ => True)
    (H2Q3SPredSpec c2b)
  X3 : H2Q3SPart 2 (fun A => ![A.covHat, A.capHat]) (fun _ _ => True) (H2Q3SNumSpec c3)
  X3b : H2Q3SPart 1 (fun A _ => A.consts) (fun _ _ => True) (H2Q3SConstSpec c3b)
  X4 : H2Q3SPart 1 (fun A _ => A.sets) (fun A P => H2Q3SRankSpec c1 A P ∧ H2Q3SPredSpec c2b A P)
    (H2Q3SSetsSpec c4)
  X5 : H2Q3SPart 1 (fun A _ => A.greedy) (fun A P => H2Q3SPredSpec c2b A P ∧ H2Q3SNumSpec c3 A P)
    (H2Q3SGreedySpec c5)
  X6 : H2Q3SPart 1 (fun A _ => A.complete) (fun A P => H2Q3SPredSpec c2b A P)
    (H2Q3SCompleteSpec c6)
  X7a : H2Q3SPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A P)
    (H2Q3SClassSpec C c7a)
  X7b : H2Q3SPart 1 (fun A _ => A.unitRun)
    (fun A P => H2Q3SWiSpec c2a A P ∧ H2Q3SSetsSpec c4 A P ∧ H2Q3SGreedySpec c5 A P ∧
      H2Q3SCompleteSpec c6 A P) (H2Q3SUnitRunSpec c7b)
  X7c : H2Q3SPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3SClassSpec C c7a A P ∧ H2Q3SUnitRunSpec c7b A P) (H2Q3SDriverSpec C Q ps c7c)


namespace H2Q3SKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3SKit C Q ps)

/-- Slot offsets of the eleven libraries. -/
def o2 : ℕ := K.X1.len
def o3 : ℕ := K.o2+K.X2a.len
def o4 : ℕ := K.o3+K.X2b.len
def o5 : ℕ := K.o4+K.X3.len
def o6 : ℕ := K.o5+K.X3b.len
def o7 : ℕ := K.o6+K.X4.len
def o8 : ℕ := K.o7+K.X5.len
def o9 : ℕ := K.o8+K.X6.len
def o10 : ℕ := K.o9+K.X7a.len
def o11 : ℕ := K.o10+K.X7b.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3SAddr where
  rank := base+K.X1.ent 0
  wiTab := base+K.o2+K.X2a.ent 0
  shaped := base+K.o3+K.X2b.ent 0
  inc := base+K.o3+K.X2b.ent 1
  elig := base+K.o3+K.X2b.ent 2
  keyFits := base+K.o3+K.X2b.ent 3
  route := base+K.o3+K.X2b.ent 4
  covHat := base+K.o4+K.X3.ent 0
  capHat := base+K.o4+K.X3.ent 1
  consts := base+K.o5+K.X3b.ent 0
  sets := base+K.o6+K.X4.ent 0
  greedy := base+K.o7+K.X5.ent 0
  complete := base+K.o8+K.X6.ent 0
  valid := base+K.o9+K.X7a.ent 0
  ctx := base+K.o9+K.X7a.ent 1
  unitRun := base+K.o10+K.X7b.ent 0
  driver := base+K.o11+K.X7c.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X1.lib (K.addr base) ++ (K.X2a.lib (K.addr base) ++ (K.X2b.lib (K.addr base) ++
    (K.X3.lib (K.addr base) ++ (K.X3b.lib (K.addr base) ++ (K.X4.lib (K.addr base) ++
    (K.X5.lib (K.addr base) ++ (K.X6.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++
    (K.X7b.lib (K.addr base) ++ K.X7c.lib (K.addr base))))))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3SDriverSpec C Q ps K.c7c (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h⟩ := h2Q3S_installed_append h
  obtain ⟨h6, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7b, h7c⟩ := h2Q3S_installed_append h
  simp only [K.X1.hlen, K.X2a.hlen, K.X2b.hlen, K.X3.hlen, K.X3b.hlen, K.X4.hlen, K.X5.hlen,
    K.X6.hlen, K.X7a.hlen, K.X7b.hlen] at h2a h2b h3 h3b h4 h5 h6 h7a h7b h7c
  have g1 : H2Q3SRankSpec K.c1 A P := K.X1.spec A P base (fun i => by fin_cases i; rfl) h1 trivial
  have g2a : H2Q3SWiSpec K.c2a A P := K.X2a.spec A P (base+K.o2) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2]) h2a) trivial
  have g2b : H2Q3SPredSpec K.c2b A P := K.X2b.spec A P (base+K.o3)
    (fun i => by fin_cases i <;> rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h2b) trivial
  have g3 : H2Q3SNumSpec K.c3 A P := K.X3.spec A P (base+K.o4)
    (fun i => by fin_cases i <;> rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h3) trivial
  have g3b : H2Q3SConstSpec K.c3b A P := K.X3b.spec A P (base+K.o5) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h3b) trivial
  have g4 : H2Q3SSetsSpec K.c4 A P := K.X4.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h4) ⟨g1, g2b⟩
  have g5 : H2Q3SGreedySpec K.c5 A P := K.X5.spec A P (base+K.o7) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h5) ⟨g2b, g3⟩
  have g6 : H2Q3SCompleteSpec K.c6 A P := K.X6.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h6) g2b
  have g7a : H2Q3SClassSpec C K.c7a A P := K.X7a.spec A P (base+K.o9)
    (fun i => by fin_cases i <;> rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h7a) g3b
  have g7b : H2Q3SUnitRunSpec K.c7b A P := K.X7b.spec A P (base+K.o10) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10]; omega) h7b)
    ⟨g2a, g4, g5, g6⟩
  exact K.X7c.spec A P (base+K.o11) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11]; omega) h7c)
    ⟨g7a, g7b⟩

end H2Q3SKit

/-! ## The stage -/

theorem h2Q3S_polyBound_ge (s k : ℕ) (pars : List ℕ) : 2^s ≤ polyBound s k pars := by
  unfold polyBound
  have : 1 ≤ (pars.map (·+1)).prod := List.one_le_prod (by simp)
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos this)

theorem h2Q3S_polyBound_le (s k : ℕ) (pars : List ℕ) : polyBound s k pars ≤ polyBound (s+7) k pars :=
  polyBound_mono (by omega) le_rfl pars

/-- The caps with the owner-rate constant: `OwnW ≤ 2^OwnW`, so the word bound holds at
`s+OwnW`. -/
theorem h2Q3S_caps_own (C : MixCert) (s k : ℕ)
    (hcap : ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
      {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC L : ℕ), H2MGeoCap C G →
      (∀ τ, (G.fam τ).L = L) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      (∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
      h2Q3SmpWork G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3SmpCells G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < T → h2Q3SUnitWord (h2QSites x hp) L ≤ polyBound s k (foldedScratchOracleTask.pars x))) :
    ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
      {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC L : ℕ), H2MGeoCap C G →
      (∀ τ, (G.fam τ).L = L) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      (∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
      h2Q3SmpWork G NC ≤ polyBound (s+h2Q3SOwnW C) k (foldedScratchOracleTask.pars x) ∧
      h2Q3SmpCells G NC ≤ polyBound (s+h2Q3SOwnW C) k (foldedScratchOracleTask.pars x) ∧
      (0 < T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L ≤
        polyBound (s+h2Q3SOwnW C) k (foldedScratchOracleTask.pars x)) := by
  intro x _ hp D hc F T G NC L hC hL hN hn
  obtain ⟨h1, h2, h3⟩ := hcap G NC L hC hL hN hn
  have hmono : polyBound s k (foldedScratchOracleTask.pars x) ≤
      polyBound (s+h2Q3SOwnW C) k (foldedScratchOracleTask.pars x) :=
    polyBound_mono (by omega) le_rfl _
  have hsplit : polyBound (s+h2Q3SOwnW C) k (foldedScratchOracleTask.pars x) =
      2^h2Q3SOwnW C*polyBound s k (foldedScratchOracleTask.pars x) := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨h1.trans hmono, h2.trans hmono, fun hT => ?_⟩
  rw [hsplit]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self).le (h3 hT)

set_option maxHeartbeats 4000000 in
def h2Q3SStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (F : ℕ) (hQF : Q.F = F) (K : H2Q3SKit C Q ps) (KS N₀ s k : ℕ)
    (hcost : ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
      (hc : D.AnchorsCapped) {T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ),
      @Fintype.card D.I D.fin ≤ h2QSites x hp → G.Sized →
      (∀ τ, UnitMatches C (G.fam τ) D.anchor) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      h2Q3SmpWork G NC ≤ KS*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
      {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC L : ℕ), H2MGeoCap C G →
      (∀ τ, (G.fam τ).L = L) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      (∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
      h2Q3SmpWork G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3SmpCells G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L ≤
        polyBound s k (foldedScratchOracleTask.pars x))) :
    H2QStage (H2Q3OPol C Q Nb M ε ps) (H2Q3OSmp C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o11+K.X7c.ent 0
  K := K.c7c*(KS+1)
  N := max Q.N N₀
  g pars := K.c7c*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 6⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 6 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rd,frd,cat,sh,pre,pol,L,nmax,NC,D,hc,F',T,G,sel,entC,hSeg,hSpan,hrfr,hBase,hPolAt,
      hPolGood,hNC⟩ := hPre
    have hBase0 := hBase
    obtain ⟨-,hDA,hLn,-,-⟩ := hBase0
    obtain ⟨-,hNat,hCap,-,hReg⟩ := hDA
    obtain ⟨ra,fra,dsc,geo,e,-,-,-,-,-,-,hGeo⟩ := hNat
    obtain ⟨L',nmax',partTab,pickTab,unitTab,-,-,-,-,-,hRows,-⟩ := hGeo
    -- unit sizes are at most the site count
    have hnS : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp := by
      intro τ f
      rw [← (hRows τ f).1]
      unfold h2MUnitSites
      exact (List.length_filter_le _ _).trans (by simp)
    have hI : @Fintype.card D.I D.fin ≤ h2QSites x hp := by
      have := @Fintype.card_congr _ _ D.fin _ e
      simp at this
      omega
    have hNCτ : ∀ τ, h2Q3NC (G.fam τ) = NC := by
      intro τ
      unfold h2Q3NC
      rw [(hLn τ).1, (hLn τ).2, hNC]
    have hLτ : ∀ τ, (G.fam τ).L = L := fun τ => (hLn τ).1
    obtain ⟨hWk, hCl, hWd⟩ := hcap G NC L hCap hLτ hNCτ hnS
    -- limits
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hOWord : 0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word := by
      intro hT
      have : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤
          ((polyBound (s+7) k pars : ℕ) : ℤ) := by
        exact_mod_cast (hWd hT).trans hle
      linarith
    have hWord : 0 < T → ((h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word := by
      intro hT
      have h1 := Nat.le_mul_of_pos_left (h2Q3SUnitWord (h2QSites x hp) L) (h2Q3SOwnW_pos C)
      have : ((h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤
          ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) := by exact_mod_cast h1
      linarith [hOWord hT]
    obtain ⟨body,hbody,out,t,live',r',fr',smpT,ht,hexec,hret,hfr,hfr'e,hfrB,hrec,hlive,hkeep,hseg',
      hspan',hBase',hPolAt',hSmpAt'⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live r fr rd frd cat sh pre pol L nmax NC
        D hc F' T G sel entC hSeg hSpan hrfr hBase hPolAt hNC hstd (by omega) (by omega) hWord hOWord
    refine ⟨body, ?_, out, t, live', r', fr', ?_, hexec, hret, hfr, by omega,
      (show fr' ≤ fr+polyBound (s+7) k pars by omega), hrec, hlive,
      hkeep, ⟨rd,frd,cat,sh,pre,pol,smpT,L,nmax,NC,D,hc,F',T,G,sel,entC,h2Q3Smp C G sel,hseg',
        hspan',by omega,hBase',hPolAt',hPolGood,hSmpAt',h2Q3Smp_good C Nb G sel,hNC⟩⟩
    · simpa [H2Q3SKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hR
      · obtain ⟨hFQ, hSized, -, hUM, -⟩ := hReg (h2Regular_mono (le_max_left _ _) hR)
        have hF'F : F' = F := hFQ.trans hQF
        subst hF'F
        have hWk' := hcost D hc G NC hI hSized hUM hNCτ (h2Regular_mono (le_max_right _ _) hR)
        have h1 : h2Q3SmpWork G NC+1 ≤ (KS+1)*(h2Env pars+1) := by nlinarith
        have h2 := Nat.mul_le_mul_left K.c7c h1
        rw [Nat.add_zero, Nat.mul_assoc]
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c7c (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c7c*(polyBound s k pars+1)) (K.c7c*(KS+1)*(h2Env pars+1))
        omega

/-! ## The samples stage -/


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank`: the fill stage and the composition

* `frontierH2Q3D_bank_of_parts : type_of% @frontierH2Q3D_bank` is `tabs ; fill ; pack`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The fill kit -/

/-- All fill parts with their constants. -/
structure H2Q3KKit (Q : H2MDictReq) (ps : PlanStage) where
  ca : ℕ
  cb : ℕ
  cc : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  Xa : H2Q3KPart 2 (fun A => ![A.octx, A.oper]) (fun _ _ => True) (H2Q3KOctxSpec Q ps ca)
  Xb : H2Q3KPart 1 (fun A _ => A.dict) (fun _ _ => True) (H2Q3KDictSpec Q ps cb)
  Xc : H2Q3KPart 1 (fun A _ => A.obs)
    (fun A P => H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P) (H2Q3KObsSpec Q ps cc)
  X2 : H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c2)
  X3 : H2Q3KPart 1 (fun A _ => A.szeta) (fun _ _ => True) (H2Q3KSzetaSpec c3)
  X4 : H2Q3KPart 1 (fun A _ => A.store) (fun _ _ => True) (H2Q3KStoreSpec c4)
  X5 : H2Q3KPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3KObsSpec Q ps cc A P ∧ H2Q3KLinksSpec Q ps c2 A P ∧ H2Q3KSzetaSpec c3 A P ∧
      H2Q3KStoreSpec c4 A P)
    (H2Q3KDriverSpec Q ps c5)


namespace H2Q3KKit

variable {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3KKit Q ps)

/-- Slot offsets of the seven libraries. -/
def o2 : ℕ := K.Xa.len
def o3 : ℕ := K.o2+K.Xb.len
def o4 : ℕ := K.o3+K.Xc.len
def o5 : ℕ := K.o4+K.X2.len
def o6 : ℕ := K.o5+K.X3.len
def o7 : ℕ := K.o6+K.X4.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3KAddr where
  octx := base+K.Xa.ent 0
  oper := base+K.Xa.ent 1
  dict := base+K.o2+K.Xb.ent 0
  obs := base+K.o3+K.Xc.ent 0
  links := base+K.o4+K.X2.ent 0
  szeta := base+K.o5+K.X3.ent 0
  store := base+K.o6+K.X4.ent 0
  driver := base+K.o7+K.X5.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.Xa.lib (K.addr base) ++ (K.Xb.lib (K.addr base) ++ (K.Xc.lib (K.addr base) ++
    (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++ (K.X4.lib (K.addr base) ++
    K.X5.lib (K.addr base))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3KDriverSpec Q ps K.c5 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨ha, h⟩ := h2Q3S_installed_append h
  obtain ⟨hb, h⟩ := h2Q3S_installed_append h
  obtain ⟨hc, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h5⟩ := h2Q3S_installed_append h
  simp only [K.Xa.hlen, K.Xb.hlen, K.Xc.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen] at hb hc h2 h3 h4 h5
  have ga : H2Q3KOctxSpec Q ps K.ca A P := K.Xa.spec A P base (fun i => by fin_cases i <;> rfl) ha
    trivial
  have gb : H2Q3KDictSpec Q ps K.cb A P := K.Xb.spec A P (base+K.o2) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2]) hb) trivial
  have gc : H2Q3KObsSpec Q ps K.cc A P := K.Xc.spec A P (base+K.o3) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3]; omega) hc) ⟨ga, gb⟩
  have g2 : H2Q3KLinksSpec Q ps K.c2 A P := K.X2.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h2) trivial
  have g3 : H2Q3KSzetaSpec K.c3 A P := K.X3.spec A P (base+K.o5) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h3) trivial
  have g4 : H2Q3KStoreSpec K.c4 A P := K.X4.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h4) trivial
  exact K.X5.spec A P (base+K.o7) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h5) ⟨gc, g2, g3, g4⟩

end H2Q3KKit

/-! ## The fill stage -/

set_option maxHeartbeats 4000000 in
def h2Q3KStage (Q : H2MDictReq) (ps : PlanStage) (K : H2Q3KKit Q ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3KObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3KFillWork o.D ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3KObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3KFillWork o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KFillCells o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KW x ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3KTabs Q ps) (H2Q3KFilled Q ps) where
  lib := K.lib
  entry := K.o7+K.X5.ent 0
  K := K.c5*(K₁+1)
  N := N
  g pars := K.c5*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 32⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 32 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2Q3K_tabs_iff.mp hPre
    obtain ⟨hWk, hCl, hKW⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ hKW)
    refine ⟨body, ?_, out, t, live', r', r'+3, ?_, hexec, hret, hfr, by omega,
      (show r'+3 ≤ o.fr₀+polyBound (s+7) k pars by have := hCl.trans hle; omega), hrec,
      hlive, hkeep, hVals⟩
    · simpa [H2Q3KKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3KFillWork o.D ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c5 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c5*(K₁*(h2Env pars+1)+1) ≤ K.c5*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c5 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c5*(polyBound s k pars+1)) (K.c5*(K₁+1)*(h2Env pars+1))
        omega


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
# H2 / Q3, F1a reader: the straight-line plus loop `IEnds` proof
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3k1al_digsum_lt (a : ℕ → ℕ) (b : ℕ) (ha : ∀ i, a i < b) (j : ℕ) :
    ∑ i ∈ Finset.range j, a i * b^i < b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_right (b^j) (ha j : a j+1 ≤ b)
    nlinarith

/-- The memory/live hypotheses of the reader, on a state `σ`. -/
structure H2q3k1alRd (lim : Limits) (σ : State) (r : Set ℤ) (a b : ℕ → ℕ)
    (L np op tab p4 p3 ctx X : ℕ) (V : ℤ) : Prop where
  h0 : σ.loc 0 = np
  h1 : σ.loc 1 = op
  h2 : σ.loc 2 = L
  h6 : σ.loc 6 = ctx
  m0 : σ.mem ctx = tab
  m1 : σ.mem (ctx+1) = p4
  m2 : σ.mem (ctx+2) = p3
  mn : ∀ i < L, σ.mem (np+i) = a i
  mo : ∀ i < L, σ.mem (op+i) = b i
  mp4 : ∀ i ≤ L, σ.mem (p4+i) = ((4^i : ℕ) : ℤ)
  mp3 : ∀ i < L, σ.mem (p3+i) = ((3^i : ℕ) : ℤ)
  mt : σ.mem (tab+X) = V
  lc : ∀ k < 3, ((ctx+k : ℕ) : ℤ) ∈ r
  ln : ∀ i < L, ((np+i : ℕ) : ℤ) ∈ r
  lo : ∀ i < L, ((op+i : ℕ) : ℤ) ∈ r
  l4 : ∀ i ≤ L, ((p4+i : ℕ) : ℤ) ∈ r
  l3 : ∀ i < L, ((p3+i : ℕ) : ℤ) ∈ r
  lt : ∀ x < 12^L, ((tab+x : ℕ) : ℤ) ∈ r
  sc : ctx+3 ≤ lim.space
  sn : np+L ≤ lim.space
  so : op+L ≤ lim.space
  s4 : p4+(L+1) ≤ lim.space
  s3 : p3+L ≤ lim.space
  st : tab+12^L ≤ lim.space
  ha : ∀ i, a i < 4
  hb : ∀ i, b i < 3


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1al_loop {σ : State} {r : Set ℤ} {a b : ℕ → ℕ} {L np op tab p4 p3 ctx : ℕ}
    {X : ℕ} {V : ℤ} (hS : Std lim) (R : H2q3k1alRd lim σ r a b L np op tab p4 p3 ctx X V)
    (hW : ((12^L : ℕ) : ℤ) ≤ lim.word)
    (h7 : σ.loc 7 = tab) (h8 : σ.loc 8 = p4) (h9 : σ.loc 9 = p3)
    (h10 : σ.loc 10 = 0) (h11 : σ.loc 11 = 0) :
    IEnds lim P d (.for 12 (v 2)
      (.set 10 (v 10 +' (M (v 0 +' v 12) *' M (v 8 +' v 12))) ;;
        .set 11 (v 11 +' (M (v 1 +' v 12) *' M (v 9 +' v 12))))) σ r (100*(L+1))
      fun σ' r' => σ'.loc 10 = ((∑ i ∈ Finset.range L, a i * 4^i : ℕ) : ℤ) ∧
        σ'.loc 11 = ((∑ i ∈ Finset.range L, b i * 3^i : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        (∀ x, x ≠ 12 → x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x) := by
  have hsw := hS.space_le
  have hWs : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have p12 : 12^L ≤ lim.space := le_trans (Nat.le_add_left _ _) R.st
  have e4 : ∀ j ≤ L, 4^j ≤ 12^L := fun j hj =>
    (Nat.pow_le_pow_left (by norm_num) j).trans (Nat.pow_le_pow_right (by norm_num) hj)
  have e3 : ∀ j ≤ L, 3^j ≤ 12^L := fun j hj =>
    (Nat.pow_le_pow_left (by norm_num) j).trans (Nat.pow_le_pow_right (by norm_num) hj)
  have hL : (L : ℤ) ≤ lim.word := by
    have : L ≤ 12^L := (Nat.lt_pow_self (by norm_num)).le
    exact le_trans (by exact_mod_cast this) hW
  refine IEnds.forVar (i := 12) (hi := v 2)
    (fun j σ1 r1 => σ1.loc 10 = ((∑ i ∈ Finset.range j, a i * 4^i : ℕ) : ℤ) ∧
      σ1.loc 11 = ((∑ i ∈ Finset.range j, b i * 3^i : ℕ) : ℤ) ∧ σ1.mem = σ.mem ∧ r1 = r ∧
      (∀ x, x ≠ 12 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x)) L (fun _ => 30) ?_ ?_ ?_ ?_
    hL ?_
  · refine ⟨by simpa using h10, by simpa using h11, rfl, rfl, fun x hx _ _ => ?_⟩
    simp [Function.update_apply, hx]
  · intro j σ1 r1 hj hj12 ⟨c10, c11, cm, cr, co⟩
    subst cr
    have e0 : σ1.loc 0 = np := by rw [co 0 (by norm_num) (by norm_num) (by norm_num)]; exact R.h0
    have e1 : σ1.loc 1 = op := by rw [co 1 (by norm_num) (by norm_num) (by norm_num)]; exact R.h1
    have e8 : σ1.loc 8 = p4 := by rw [co 8 (by norm_num) (by norm_num) (by norm_num)]; exact h8
    have e9 : σ1.loc 9 = p3 := by rw [co 9 (by norm_num) (by norm_num) (by norm_num)]; exact h9
    have s1 := h2q3k1al_digsum_lt a 4 R.ha j
    have s2 := h2q3k1al_digsum_lt b 3 R.hb j
    have hb4 := Nat.pow_le_pow_right (by norm_num : 0 < 4) (show j ≤ L by omega)
    have hjL : j < L := hj
    have q4 := e4 j hjL.le
    have q3 := e3 j hjL.le
    have hp4 : 4^(j+1) ≤ 12^L :=
      (Nat.pow_le_pow_right (by norm_num) hjL).trans (e4 L le_rfl)
    have hp3 : 3^(j+1) ≤ 12^L :=
      (Nat.pow_le_pow_right (by norm_num) hjL).trans (e3 L le_rfl)
    rw [pow_succ] at hp4 hp3
    have ha4 := R.ha j
    have hb3 := R.hb j
    have a4 : a j * 4^j ≤ 12^L := by
      have := Nat.mul_le_mul_right (4^j) (show a j ≤ 3 by omega); linarith
    have b3 : b j * 3^j ≤ 12^L := by
      have := Nat.mul_le_mul_right (3^j) (show b j ≤ 2 by omega); linarith
    have A1 : (∑ i ∈ Finset.range j, a i * 4^i) + a j * 4^j ≤ 12^L := by
      have := Nat.mul_le_mul_right (4^j) (show a j ≤ 3 by omega); linarith
    have B1 : (∑ i ∈ Finset.range j, b i * 3^i) + b j * 3^j ≤ 12^L := by
      have := Nat.mul_le_mul_right (3^j) (show b j ≤ 2 by omega); linarith
    have hnp := R.sn
    have hop := R.so
    have h4' := R.s4
    have h3' := R.s3
    have pa : IPR lim σ1 r1 (M (v 0 +' v 12)) ((a j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var e0) (IPR.var hj12) (hWs _ (by omega))) (by omega)
        (by rw [cm]; exact R.mn j hj) (R.ln j hj)
    have pb : IPR lim σ1 r1 (M (v 8 +' v 12)) ((4^j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var e8) (IPR.var hj12) (hWs _ (by omega))) (by omega)
        (by rw [cm]; exact R.mp4 j hjL.le) (R.l4 j hjL.le)
    have pc : IPR lim σ1 r1 (M (v 1 +' v 12)) ((b j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var e1) (IPR.var hj12) (hWs _ (by omega))) (by omega)
        (by rw [cm]; exact R.mo j hj) (R.lo j hj)
    have pd : IPR lim σ1 r1 (M (v 9 +' v 12)) ((3^j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var e9) (IPR.var hj12) (hWs _ (by omega))) (by omega)
        (by rw [cm]; exact R.mp3 j hj) (R.l3 j hj)
    have pe : IPR lim σ1 r1 (v 10 +' (M (v 0 +' v 12) *' M (v 8 +' v 12)))
        ((((∑ i ∈ Finset.range j, a i * 4^i) + a j * 4^j : ℕ)) : ℤ) :=
      IPR.addN (IPR.var c10) (IPR.mulN pa pb (hWs _ (by omega))) (hWs _ (by omega))
    refine IEnds.setI pe (by simp [Expr.cost]) fun σ2 f10 o2 m2 => ?_
    have g0 : σ2.loc 0 = np := by rw [o2 0 (by norm_num)]; exact e0
    have g1 : σ2.loc 1 = op := by rw [o2 1 (by norm_num)]; exact e1
    have g9 : σ2.loc 9 = p3 := by rw [o2 9 (by norm_num)]; exact e9
    have g11 : σ2.loc 11 = ((∑ i ∈ Finset.range j, b i * 3^i : ℕ) : ℤ) := by
      rw [o2 11 (by norm_num)]; exact c11
    have g12 : σ2.loc 12 = j := by rw [o2 12 (by norm_num)]; exact hj12
    have pc' : IPR lim σ2 r1 (M (v 1 +' v 12)) ((b j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var g1) (IPR.var g12) (hWs _ (by omega))) (by omega)
        (by rw [m2, cm]; exact R.mo j hj) (R.lo j hj)
    have pd' : IPR lim σ2 r1 (M (v 9 +' v 12)) ((3^j : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var g9) (IPR.var g12) (hWs _ (by omega))) (by omega)
        (by rw [m2, cm]; exact R.mp3 j hj) (R.l3 j hj)
    have pf : IPR lim σ2 r1 (v 11 +' (M (v 1 +' v 12) *' M (v 9 +' v 12)))
        ((((∑ i ∈ Finset.range j, b i * 3^i) + b j * 3^j : ℕ)) : ℤ) :=
      IPR.addN (IPR.var g11) (IPR.mulN pc' pd' (hWs _ (by omega))) (hWs _ (by omega))
    refine IEnds.setL pf (by simp [Expr.cost]) fun σ3 f11 o3 m3 => ?_
    have o23 : ∀ x, x ≠ 10 → x ≠ 11 → σ3.loc x = σ1.loc x := fun x h10 h11 => by
      rw [o3 x h11, o2 x h10]
    refine ⟨by rw [o23 12 (by norm_num) (by norm_num)]; exact hj12, ?_⟩
    simp only [Finset.sum_range_succ]
    refine ⟨?_, ?_, ?_, ?_, fun x h12 h10 h11 => ?_⟩
    · simp [Function.update_apply, o3 10 (by norm_num), f10]
    · simp [Function.update_apply, f11]
    · simp [m3, m2, cm]
    · trivial
    · simp [Function.update_apply, h12, o23 x h10 h11, co x h12 h10 h11]
  · intro σ1 r1 h12 ⟨c10, c11, cm, cr, co⟩
    exact ⟨c10, c11, cm, cr, co⟩
  · intro j σ1 r1 hj h12 ⟨c10, c11, cm, cr, co⟩
    subst cr
    have e2 : σ1.loc 2 = L := by rw [co 2 (by norm_num) (by norm_num) (by norm_num)]; exact R.h2
    exact ⟨trivial, by simpa [Expr.val] using e2, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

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
# H2 / Q3, F1a reader: the body and the contract (`h2Q3K1a_reader`)
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem H2q3k1alRd.of_loc {lim : Limits} {σ σ' : State} {r : Set ℤ} {a b : ℕ → ℕ}
    {L np op tab p4 p3 ctx : ℕ} {X : ℕ} {V : ℤ} (R : H2q3k1alRd lim σ r a b L np op tab p4 p3 ctx X V)
    (hm : σ'.mem = σ.mem) (h0 : σ'.loc 0 = np) (h1 : σ'.loc 1 = op) (h2 : σ'.loc 2 = L)
    (h6 : σ'.loc 6 = ctx) : H2q3k1alRd lim σ' r a b L np op tab p4 p3 ctx X V :=
  { R with
    h0 := h0
    h1 := h1
    h2 := h2
    h6 := h6
    m0 := (by rw [hm]; exact R.m0)
    m1 := (by rw [hm]; exact R.m1)
    m2 := (by rw [hm]; exact R.m2)
    mn := fun i hi => (by rw [hm]; exact R.mn i hi)
    mo := fun i hi => (by rw [hm]; exact R.mo i hi)
    mp4 := fun i hi => (by rw [hm]; exact R.mp4 i hi)
    mp3 := fun i hi => (by rw [hm]; exact R.mp3 i hi)
    mt := (by rw [hm]; exact R.mt) }

theorem h2q3k1al_idx_lt (a b : ℕ → ℕ) (ha : ∀ i, a i < 4) (hb : ∀ i, b i < 3) (L : ℕ) :
    (∑ i ∈ Finset.range L, a i * 4^i) + 4^L*∑ i ∈ Finset.range L, b i * 3^i < 12^L := by
  have s1 := h2q3k1al_digsum_lt a 4 ha L
  have s2 := h2q3k1al_digsum_lt b 3 hb L
  have h1 : (∑ i ∈ Finset.range L, b i * 3^i) + 1 ≤ 3^L := s2
  have := Nat.mul_le_mul_left (4^L) h1
  rw [show (12:ℕ)^L = 4^L*3^L by rw [← mul_pow]; norm_num]
  rw [Nat.mul_add, Nat.mul_one] at this
  linarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem h2q3k1al_body {σ : State} {r : Set ℤ} {a b : ℕ → ℕ} {L np op tab p4 p3 ctx : ℕ}
    {X : ℕ} {V : ℤ} (hS : Std lim) (R : H2q3k1alRd lim σ r a b L np op tab p4 p3 ctx X V)
    (hW : ((12^L : ℕ) : ℤ) ≤ lim.word)
    (hX : X = (∑ i ∈ Finset.range L, a i * 4^i) + 4^L*∑ i ∈ Finset.range L, b i * 3^i) :
    IEnds lim P d h2q3k1aReaderBody σ r (200*(L+1)) fun σ' r' =>
      σ'.loc 0 = V ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hsw := hS.space_le
  have hWs : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hc := R.sc
  have hz : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hk : ∀ n : ℕ, n ≤ 2 → (n : ℤ) ≤ lim.word := fun n hn => by
    have := hS.const_le; exact le_trans (by exact_mod_cast (by omega : n ≤ 100)) this
  unfold h2q3k1aReaderBody
  have ld : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 6 = ctx → ∀ n < 3,
      IPR lim σ' r (M (v 6 +' k n)) (σ.mem (ctx+n)) := fun σ' hm h6 n hn =>
    IPR.load (IPR.addN (IPR.var h6) (IPR.const (hk n (by omega))) (hWs _ (by omega)))
      (by omega) (by rw [hm]) (R.lc n hn)
  refine IEnds.setI (ld σ rfl R.h6 0 (by norm_num)) (by simp [Expr.cost] <;> omega) fun σ1 f7 o1 m1 => ?_
  have R1 := R.of_loc (σ' := σ1) m1 (by rw [o1 0 (by norm_num)]; exact R.h0)
    (by rw [o1 1 (by norm_num)]; exact R.h1) (by rw [o1 2 (by norm_num)]; exact R.h2)
    (by rw [o1 6 (by norm_num)]; exact R.h6)
  have f7a : σ1.loc 7 = tab := by rw [f7]; simpa using R.m0
  refine IEnds.setI (ld σ1 m1 R1.h6 1 (by norm_num)) (by simp [Expr.cost] <;> omega) fun σ2 f8 o2 m2 => ?_
  have m2a : σ2.mem = σ.mem := by rw [m2, m1]
  have R2 := R.of_loc (σ' := σ2) m2a (by rw [o2 0 (by norm_num)]; exact R1.h0)
    (by rw [o2 1 (by norm_num)]; exact R1.h1) (by rw [o2 2 (by norm_num)]; exact R1.h2)
    (by rw [o2 6 (by norm_num)]; exact R1.h6)
  have f8a : σ2.loc 8 = p4 := by rw [f8]; exact R.m1
  have f7b : σ2.loc 7 = tab := by rw [o2 7 (by norm_num)]; exact f7a
  refine IEnds.setI (ld σ2 m2a R2.h6 2 (by norm_num)) (by simp [Expr.cost] <;> omega) fun σ3 f9 o3 m3 => ?_
  have m3a : σ3.mem = σ.mem := by rw [m3, m2a]
  have R3 := R.of_loc (σ' := σ3) m3a (by rw [o3 0 (by norm_num)]; exact R2.h0)
    (by rw [o3 1 (by norm_num)]; exact R2.h1) (by rw [o3 2 (by norm_num)]; exact R2.h2)
    (by rw [o3 6 (by norm_num)]; exact R2.h6)
  have f9a : σ3.loc 9 = p3 := by rw [f9]; exact R.m2
  have f8b : σ3.loc 8 = p4 := by rw [o3 8 (by norm_num)]; exact f8a
  have f7c : σ3.loc 7 = tab := by rw [o3 7 (by norm_num)]; exact f7b
  refine IEnds.setI (IPR.const (hk 0 (by norm_num))) (by simp [Expr.cost] <;> omega) fun σ4 f10 o4 m4 => ?_
  have m4a : σ4.mem = σ.mem := by rw [m4, m3a]
  have R4 := R.of_loc (σ' := σ4) m4a (by rw [o4 0 (by norm_num)]; exact R3.h0)
    (by rw [o4 1 (by norm_num)]; exact R3.h1) (by rw [o4 2 (by norm_num)]; exact R3.h2)
    (by rw [o4 6 (by norm_num)]; exact R3.h6)
  refine IEnds.setI (IPR.const (hk 0 (by norm_num))) (by simp [Expr.cost] <;> omega) fun σ5 f11 o5 m5 => ?_
  have m5a : σ5.mem = σ.mem := by rw [m5, m4a]
  have R5 := R.of_loc (σ' := σ5) m5a (by rw [o5 0 (by norm_num)]; exact R4.h0)
    (by rw [o5 1 (by norm_num)]; exact R4.h1) (by rw [o5 2 (by norm_num)]; exact R4.h2)
    (by rw [o5 6 (by norm_num)]; exact R4.h6)
  have g7 : σ5.loc 7 = tab := by rw [o5 7 (by norm_num), o4 7 (by norm_num)]; exact f7c
  have g8 : σ5.loc 8 = p4 := by rw [o5 8 (by norm_num), o4 8 (by norm_num)]; exact f8b
  have g9 : σ5.loc 9 = p3 := by rw [o5 9 (by norm_num), o4 9 (by norm_num)]; exact f9a
  have g10 : σ5.loc 10 = 0 := by rw [o5 10 (by norm_num)]; simpa using f10
  have g11 : σ5.loc 11 = 0 := by simpa using f11
  refine IEnds.seq (100*(L+1)) (h2q3k1al_loop hS R5 hW g7 g8 g9 g10 g11) ?_ (by simp [Expr.cost]; omega)
  rintro σ6 r6 ⟨c10, c11, m6, cr, co⟩
  subst cr
  have m6a : σ6.mem = σ.mem := by rw [m6, m5a]
  have k0 : σ6.loc 0 = np := by rw [co 0 (by norm_num) (by norm_num) (by norm_num)]; exact R5.h0
  have k2 : σ6.loc 2 = L := by rw [co 2 (by norm_num) (by norm_num) (by norm_num)]; exact R5.h2
  have k7 : σ6.loc 7 = tab := by rw [co 7 (by norm_num) (by norm_num) (by norm_num)]; exact g7
  have k8 : σ6.loc 8 = p4 := by rw [co 8 (by norm_num) (by norm_num) (by norm_num)]; exact g8
  have hs4 := R.s4
  have p13 : IPR lim σ6 r6 (M (v 8 +' v 2)) ((4^L : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var k8) (IPR.var k2) (hWs _ (by omega))) (by omega)
      (by rw [m6a]; exact R.mp4 L le_rfl) (R.l4 L le_rfl)
  refine IEnds.setI p13 (by simp [Expr.cost] <;> omega) fun σ7 f13 o7 m7 => ?_
  have m7a : σ7.mem = σ.mem := by rw [m7, m6a]
  have s2 := h2q3k1al_digsum_lt b 3 R.hb L
  have q3 : 3^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) L
  have q4 : 4^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) L
  have s1 := h2q3k1al_digsum_lt a 4 R.ha L
  have idx := h2q3k1al_idx_lt a b R.ha R.hb L
  have j7 : σ7.loc 7 = tab := by rw [o7 7 (by norm_num)]; exact k7
  have j10 : σ7.loc 10 = ((∑ i ∈ Finset.range L, a i * 4^i : ℕ) : ℤ) := by
    rw [o7 10 (by norm_num)]; exact c10
  have j11 : σ7.loc 11 = ((∑ i ∈ Finset.range L, b i * 3^i : ℕ) : ℤ) := by
    rw [o7 11 (by norm_num)]; exact c11
  have hst := R.st
  have pf : IPR lim σ7 r6 (M ((v 7 +' v 10) +' (v 13 *' v 11)))
      V :=
    IPR.load (IPR.addN (IPR.addN (IPR.var j7) (IPR.var j10) (hWs _ (by omega)))
      (IPR.mulN (IPR.var f13) (IPR.var j11) (hWs _ (by omega))) (hWs _ (by linarith)))
      (by linarith) (by rw [m7a, Nat.add_assoc, ← hX]; exact R.mt)
      (by rw [Nat.add_assoc, ← hX]; exact R.lt _ (hX ▸ idx))
  exact IEnds.setL pf (by simp [Expr.cost] <;> omega) fun σ8 f0 o8 m8 =>
    ⟨f0, by rw [m8, m7a], rfl⟩

/-- (K1a-r, S) The fixed reader meets the reader contract. -/
theorem h2q3k1al_reader : ∃ cr : ℕ, ∀ (P : Program) (pOper : ℕ),
    P[pOper]? = some h2q3k1aReaderBody → H2Q3K1aReaderSpec cr pOper P := by
  refine ⟨200, fun P pOper hP lim L right run ctx top operand μ₀ live₀ hS hw1 hw2 hC => ?_⟩
  obtain ⟨tab, p4, p3, hs0, hd0, hs4, hd4, hs3, hd3, hc3, hdt, hc3b, h4t, h3t, httop⟩ := hC
  intro d np op powers binLen fr u mem r hd htop hfr hμ hr hnp hop hdig hspn hspo hL hpw hseg hspp
  have hRW : (0 : ℕ) ≤ h2Q3KReadWs L := Nat.zero_le _
  refine IMeets.of_body hP ?_
  let a : ℕ → ℕ := fun i => if h : i < L then (u.1 ⟨i, h⟩).val else 0
  let b : ℕ → ℕ := fun i => if h : i < L then (u.2 ⟨i, h⟩).val else 0
  have ha : ∀ i, a i < 4 := fun i => by
    simp only [a]; split
    · exact (u.1 _).isLt
    · norm_num
  have hb : ∀ i, b i < 3 := fun i => by
    simp only [b]; split
    · exact (u.2 _).isLt
    · norm_num
  have hX : h2q3k1aIdx u = (∑ i ∈ Finset.range L, a i * 4^i) +
      4^L*∑ i ∈ Finset.range L, b i * 3^i := by
    unfold h2q3k1aIdx
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun i => a i * 4^i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, i.isLt]
    · congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => b i * 3^i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, i.isLt]
  have hidx := h2q3k1al_idx_lt a b ha hb L
  have hlt : ∀ z, z < top → mem z = μ₀ z := fun z hz => hμ z hz
  have lv : ∀ (s : Set ℤ) (base len : ℕ), oracleLightDenseSpan live₀ base len → ∀ i < len,
      ((base+i : ℕ) : ℤ) ∈ r := fun s base len h i hi => by
    have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
    exact hr (by simpa using this)
  have R : H2q3k1alRd lim ⟨frame (walshWeightedReadWords np op L right run powers ctx), mem⟩ r a b
      L np op tab p4 p3 ctx (h2q3k1aIdx u) (operand u) :=
    { h0 := by simp [frame, walshWeightedReadWords]
      h1 := by simp [frame, walshWeightedReadWords]
      h2 := by simp [frame, walshWeightedReadWords]
      h6 := by simp [frame, walshWeightedReadWords]
      m0 := by
        have := hs0 0 (by simp); simp at this
        show mem ctx = _
        rw [hlt ctx (by omega)]; exact_mod_cast this
      m1 := by
        have := hs0 1 (by simp); simp at this
        show mem (ctx+1) = _
        rw [hlt _ (by omega)]; exact_mod_cast this
      m2 := by
        have := hs0 2 (by simp); simp at this
        show mem (ctx+2) = _
        rw [hlt _ (by omega)]; exact_mod_cast this
      mn := fun i hi => by
        show mem (np+i) = _
        simp only [a, dif_pos hi]; exact (hdig ⟨i, hi⟩).1
      mo := fun i hi => by
        show mem (op+i) = _
        simp only [b, dif_pos hi]; exact (hdig ⟨i, hi⟩).2
      mp4 := fun i hi => by
        show mem (p4+i) = _
        rw [hlt _ (by omega)]
        have := hs4 i (by simp; omega)
        simpa [powList] using this
      mp3 := fun i hi => by
        show mem (p3+i) = _
        rw [hlt _ (by omega)]
        have := hs3 i (by simp; omega)
        simpa [powList] using this
      mt := by
        show mem (tab+h2q3k1aIdx u) = _
        rw [hlt _ (by omega), hc3 u]
      lc := fun k hk => lv live₀ ctx 3 hd0 k hk
      ln := fun i hi => by simpa using hspn i (by positivity) (by exact_mod_cast hi)
      lo := fun i hi => by simpa using hspo i (by positivity) (by exact_mod_cast hi)
      l4 := fun i hi => lv live₀ p4 (L+1) hd4 i (by omega)
      l3 := fun i hi => lv live₀ p3 L hd3 i hi
      lt := fun x hx => lv live₀ tab (12^L) hdt x hx
      sc := by omega
      sn := by omega
      so := by omega
      s4 := by omega
      s3 := by omega
      st := by omega
      ha := ha
      hb := hb }
  have := h2q3k1al_body (P := P) (d := d) hS R hw1 hX
  refine this.mono le_rfl fun σ' r' ⟨h0, hm, hr'⟩ => ⟨h0, fun z _ => by rw [hm], by rw [hr']⟩

/-- (done) -/
theorem h2Q3K1a_reader_done : stub_pi% @h2Q3K1a_reader.stmt := h2q3k1al_reader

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
# H2 / Q3, F1a fill: the mixed-radix decoding of the operand index (math only)

`h2q3k1al_digit`: the `j`th base-`b` digit of `Σ a i·b^i` is `a j`. From it, `h2q3k1aIdx` is
injective on operand words (`h2q3k1al_idx_injective`) and every index `< 12^L` is the index of a
word (`h2q3k1al_idx_surj`), with the words read off by the digit formulas the native fill loop
uses: `normal i = (n / 4^i) % 4`, `opposite i = ((n / 4^L) / 3^i) % 3`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section







/-- The words read off from an index by the digit formulas. -/
def h2q3k1alWord (L n : ℕ) : WalshOperandWords L :=
  (fun i => ⟨n / 4^i.val % 4, Nat.mod_lt _ (by norm_num)⟩,
   fun i => ⟨n / 4^L / 3^i.val % 3, Nat.mod_lt _ (by norm_num)⟩)

theorem h2q3k1al_digsum_mod (n b : ℕ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (n / b^i % b) * b^i = n % b^L := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- Every index below `12^L` is the index of its decoded word. -/
theorem h2q3k1al_idx_word (L n : ℕ) (hn : n < 12^L) : h2q3k1aIdx (h2q3k1alWord L n) = n := by
  have h12 : (12:ℕ)^L = 4^L*3^L := by rw [← mul_pow]; norm_num
  have hq : n / 4^L < 3^L := by
    rw [h12] at hn; exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [mul_comm]; exact hn)
  unfold h2q3k1aIdx h2q3k1alWord
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun i => (n / 4^i % 4) * 4^i) L,
    Fin.sum_univ_eq_sum_range (fun i => (n / 4^L / 3^i % 3) * 3^i) L,
    h2q3k1al_digsum_mod, h2q3k1al_digsum_mod, Nat.mod_eq_of_lt hq]
  exact Nat.mod_add_div n (4^L)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the innermost loop

`for v11 < D: v32 := v25+v11+v27 ; v33..v36 := loads ; if nb then M(v26+v11) := wo·v36 else ...`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrGBody : Stmt :=
  .set 32 (v 25 +' v 11 +' v 27) ;;
  .set 33 (M (v 32)) ;; .set 34 (M (v 32 +' v 29)) ;; .set 35 (M (v 32 +' v 30)) ;;
  .set 36 (M (v 32 +' v 31)) ;;
  .ite (v 16 =' k 1)
    (.store (v 26 +' v 11) (v 19 *' v 36))
    (.ite (v 11 =' k 0)
      (.store (v 26 +' v 11) (v 19 *' (k 0 -' v 33 -' v 34 +' v 35)))
      (.set 37 (M (v 32 +' v 30 -' k 1)) ;;
       .store (v 26 +' v 11) (v 19 *' (k 0 -' v 33 -' v 34 +' v 35 +' v 37))))

def l2wbrGLoop : Stmt := Stmt.for 11 (v 4) l2wbrGBody

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.loadThen {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : a.val σ = A) (hsafe : a.Safe lim σ)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a) (hl : (A : ℤ) ∈ r)
    (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r T Q :=
  IEnds.setAtThen' (σ.mem A) ⟨hsafe, by rw [hav]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩
    (by simp [Expr.val, hav]) ⟨hra, by rw [hav]; exact hl⟩ hT h

theorem l2wbr_abs8 {x w : ℤ} (h : 8*|x| ≤ w) : -w ≤ 8*x ∧ 8*x ≤ w := by
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
theorem l2wbrGBody_iends {σ : State} {r : Set ℤ} {outB ob ib S lo hi j oo : ℕ}
    {μ0 : ℕ → ℤ} {right α β : Bool} {F : ℕ → ℤ}
    (hoo : oo = if (if right then α else β) then 2 else 0)
    (l11 : σ.loc 11 = j)
    (l16 : σ.loc 16 = if (if right then β else α) then 1 else 0)
    (l19 : σ.loc 19 = if (if right then α else β) then 1 else 2)
    (l25 : σ.loc 25 = ib) (l26 : σ.loc 26 = ((outB+ob : ℕ) : ℤ))
    (l27 : σ.loc 27 = ((oo*S : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*S : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*S : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*S : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hF : F (ob+j) = l2wbrCell right α β S ib j μ0)
    (hbd : ∀ z, lo ≤ z → z < hi → 8*|μ0 z| ≤ lim.word)
    (hrng : ∀ δ < 12, lo ≤ ib+j+δ*S ∧ ib+j+δ*S < hi)
    (hrng' : 1 ≤ j → lo ≤ ib+(j-1)+(l2wbrYi right α β)*S ∧
      ib+(j-1)+(l2wbrYi right α β)*S < hi)
    (hhi : hi ≤ outB) (hlive : ∀ z, lo ≤ z → z < hi → (z : ℤ) ∈ r)
    (hS : outB+ob+j < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d l2wbrGBody σ r 70 fun σ' r' => ∃ v, WrR outB F (ob+j) 1 σ.mem
        (Function.update σ.mem (outB+(ob+j)) v) r r' ∧
      σ'.mem = Function.update σ.mem (outB+(ob+j)) v ∧
      ∀ y, (y < 32 ∨ 38 ≤ y) → σ'.loc y = σ.loc y := by
  have hoo2 : oo = 0 ∨ oo = 2 := by rw [hoo]; split <;> simp
  have hyi : l2wbrYi right α β = 6+oo := by rw [hoo]; rfl
  rw [hyi] at hrng'
  simp only [l2wbrCell, l2wbrProg, hyi] at hF
  have hwo : σ.loc 19 = 1 ∨ σ.loc 19 = 2 := by rw [l19]; split <;> simp
  obtain ⟨A, hA⟩ : ∃ A, A = ib+j+oo*S := ⟨_, rfl⟩
  have rA : lo ≤ A ∧ A < hi := by have := hrng oo (by omega); rw [hA]; exact this
  have r3 : lo ≤ A+3*S ∧ A+3*S < hi := by
    have := hrng (3+oo) (by omega)
    rw [show ib+j+(3+oo)*S = A+3*S by rw [hA]; ring] at this; exact this
  have r6 : lo ≤ A+6*S ∧ A+6*S < hi := by
    have := hrng (6+oo) (by omega)
    rw [show ib+j+(6+oo)*S = A+6*S by rw [hA]; ring] at this; exact this
  have r9 : lo ≤ A+9*S ∧ A+9*S < hi := by
    have := hrng (9+oo) (by omega)
    rw [show ib+j+(9+oo)*S = A+9*S by rw [hA]; ring] at this; exact this
  have hSw : (hi : ℤ) ≤ lim.word := by
    have : hi ≤ lim.space := by omega
    have : (hi : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have b0 := l2wbr_abs8 (hbd _ rA.1 rA.2)
  have b3 := l2wbr_abs8 (hbd _ r3.1 r3.2)
  have b6 := l2wbr_abs8 (hbd _ r6.1 r6.2)
  have b9 := l2wbr_abs8 (hbd _ r9.1 r9.2)
  have m0 : σ.mem A = μ0 A := hμ _ (by omega)
  have m3 : σ.mem (A+3*S) = μ0 (A+3*S) := hμ _ (by omega)
  have m6 : σ.mem (A+6*S) = μ0 (A+6*S) := hμ _ (by omega)
  have m9 : σ.mem (A+9*S) = μ0 (A+9*S) := hμ _ (by omega)
  -- the final store
  have hfin : ∀ (σ5 : State) (e : Expr) (w1 : ℤ) (T : ℕ), σ5.mem = σ.mem →
      σ5.loc 26 = ((outB+ob : ℕ) : ℤ) → σ5.loc 11 = j →
      (∀ y, (y < 32 ∨ 38 ≤ y) → σ5.loc y = σ.loc y) → e.Safe lim σ5 → e.val σ5 = w1 →
      OracleNativeExpressionReads σ5 r e → e.cost+4 ≤ T → w1 = F (ob+j) →
      IEnds lim P d (.store (v 26 +' v 11) e) σ5 r T fun σ' r' => ∃ w1, WrR outB F (ob+j) 1 σ.mem
        (Function.update σ.mem (outB+(ob+j)) w1) r r' ∧
      σ'.mem = Function.update σ.mem (outB+(ob+j)) w1 ∧
      ∀ y, (y < 32 ∨ 38 ≤ y) → σ'.loc y = σ.loc y := by
    intro σ5 e w1 T hm h26 h11 hl he hev hre hT hv
    have ea : (v 26 +' v 11).val σ5 = ((outB+(ob+j) : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, h26, h11]; push_cast; ring
    refine IEnds.store ?_ he ?_ (reads_reg rfl) hre (by simp [Expr.cost]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, h26, h11, abs_le, true_and]
      push_cast; omega
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    · rw [ea, hev, Int.toNat_natCast, hm]
      exact ⟨w1, (WrR.zero (outB := outB) (F := F) (o := ob+j) (μ := σ.mem) (r := r)).snoc
        (by simpa using hv), rfl, hl⟩
  generalize hnb : (if right then β else α) = nb at l16 hF
  generalize hob : (if right then α else β) = obb at hoo l19 hF hwo
  have e0 : ib+j+oo*S = A := hA.symm
  have e3 : ib+j+(3+oo)*S = A+3*S := by rw [hA]; ring
  have e6 : ib+j+(6+oo)*S = A+6*S := by rw [hA]; ring
  have e9 : ib+j+(9+oo)*S = A+9*S := by rw [hA]; ring
  rw [← hoo] at hF
  rw [e0, e3, e6, e9] at hF
  have hrest : ∀ σ5 : State, σ5.mem = σ.mem → σ5.loc 26 = ((outB+ob : ℕ) : ℤ) → σ5.loc 11 = j →
      σ5.loc 16 = (if nb then 1 else 0) → σ5.loc 19 = (if obb then 1 else 2) →
      σ5.loc 32 = A → σ5.loc 33 = μ0 A → σ5.loc 34 = μ0 (A+3*S) → σ5.loc 35 = μ0 (A+6*S) →
      σ5.loc 36 = μ0 (A+9*S) → σ5.loc 30 = ((6*S : ℕ) : ℤ) →
      (∀ y, (y < 32 ∨ 38 ≤ y) → σ5.loc y = σ.loc y) →
      IEnds lim P d (.ite (v 16 =' k 1)
    (.store (v 26 +' v 11) (v 19 *' v 36))
    (.ite (v 11 =' k 0)
      (.store (v 26 +' v 11) (v 19 *' (k 0 -' v 33 -' v 34 +' v 35)))
      (.set 37 (M (v 32 +' v 30 -' k 1)) ;;
       .store (v 26 +' v 11) (v 19 *' (k 0 -' v 33 -' v 34 +' v 35 +' v 37))))) σ5 r 46
      fun σ' r' => ∃ w1, WrR outB F (ob+j) 1 σ.mem
        (Function.update σ.mem (outB+(ob+j)) w1) r r' ∧
      σ'.mem = Function.update σ.mem (outB+(ob+j)) w1 ∧
      ∀ y, (y < 32 ∨ 38 ≤ y) → σ'.loc y = σ.loc y := by
    intro σ5 hm h26 h11 h16 h19 h32 h33 h34 h35 h36 h30 hl
    have hw5 : σ5.loc 19 = 1 ∨ σ5.loc 19 = 2 := by rw [h19]; split <;> simp
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc
      have hnbt : nb = true := by
        by_contra hn
        simp [Cond.Holds, Expr.val, h16, hn] at hc
      refine (hfin σ5 _ (σ5.loc 19 * μ0 (A+9*S)) 42 hm h26 h11 hl ?_ (by simp [Expr.val, h36])
        (reads_reg rfl) (by simp [Expr.cost]) ?_).mono (by simp [Cond.cost]) (fun _ _ h => h)
      · simp only [Expr.Safe, Expr.val, Op.eval, h36, abs_le, true_and]
        rcases hw5 with h|h <;> rw [h] <;> omega
      · rw [hF, hnbt, h19]; simp
    · intro hc
      have hnbf : nb = false := by
        by_contra hn
        exact hc (by
          have : nb = true := by simpa using hn
          simp [Cond.Holds, Expr.val, h16, this])
      have hFn : F (ob+j) = (σ5.loc 19) * (-μ0 A - μ0 (A+3*S) + μ0 (A+6*S) +
          if 1 ≤ j then μ0 (ib+(j-1)+(6+oo)*S) else 0) := by
        rw [hF, hnbf, h19]; simp
      refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩
        ?_ ?_ (by simp [Cond.cost])
      · intro hc2
        have hj0 : j = 0 := by
          simpa [Cond.Holds, Expr.val, h11] using hc2
        subst hj0
        refine (hfin σ5 _ (σ5.loc 19 * (0 - μ0 A - μ0 (A+3*S) + μ0 (A+6*S))) 38 hm h26 h11 hl ?_
          (by simp [Expr.val, h33, h34, h35]) (reads_reg rfl) (by simp [Expr.cost]) ?_).mono
          (by simp [Cond.cost]) (fun _ _ h => h)
        · simp only [Expr.Safe, Expr.val, Op.eval, h33, h34, h35, abs_le, true_and]
          rcases hw5 with h|h <;> rw [h] <;> omega
        · rw [hFn]; simp
      · intro hc2
        have hj1 : 1 ≤ j := by
          by_contra hn
          exact hc2 (by simp [Cond.Holds, Expr.val, h11]; omega)
        obtain ⟨hy1, hy2⟩ := hrng' hj1
        have hAy : (((ib+(j-1)+(6+oo)*S : ℕ)) : ℤ) = (A : ℤ)+((6*S : ℕ) : ℤ)-1 := by
          have : (6+oo)*S = 6*S+oo*S := Nat.add_mul _ _ _
          rw [this]; omega
        have bY := l2wbr_abs8 (hbd _ hy1 hy2)
        have mY : σ.mem (ib+(j-1)+(6+oo)*S) = μ0 (ib+(j-1)+(6+oo)*S) := hμ _ (by omega)
        refine IEnds.loadThen (x := 37) (ib+(j-1)+(6+oo)*S)
          (by simp [Expr.val, Op.eval, h32, h30, hAy]) (by
            simp only [Expr.Safe, Expr.val, Op.eval, h32, h30, abs_le, true_and]
            push_cast at *; omega)
          (by omega) (reads_reg rfl) (hlive _ hy1 hy2) (by simp [Expr.cost]) ?_
        refine (hfin _ _ (σ5.loc 19 * (0 - μ0 A - μ0 (A+3*S) + μ0 (A+6*S) +
            μ0 (ib+(j-1)+(6+oo)*S))) 31 (by simpa using hm) (by simpa using h26)
          (by simpa using h11) (fun y hy => by
            simp only [Function.update_apply]; split_ifs <;> first | omega | exact hl y hy) ?_
          (by simp [Expr.val, h33, h34, h35, hm, mY]) (reads_reg rfl) (by simp [Expr.cost]) ?_).mono
          (by simp [Cond.cost]) (fun _ _ h => h)
        · simp only [Expr.Safe, Expr.val, Op.eval, h33, h34, h35, hm, mY, abs_le, true_and,
            Function.update_apply]
          rcases hw5 with h|h <;> simp [h] <;> omega
        · rw [hFn, if_pos hj1]; ring
  have rj0 := hrng 0 (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at rj0
  have hjz : (j : ℤ) = σ.loc 11 := by rw [l11]
  refine IEnds.setAtThen' (A : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l25, l11, l27, abs_le, true_and]; omega
  · simp only [Expr.val, Op.eval, l25, l11, l27]; omega
  -- v33 := M(v32)
  refine IEnds.loadThen (x := 33) A (by simp [Expr.val]) (by simp [Expr.Safe]) (by omega)
    (reads_reg rfl) (hlive _ rA.1 rA.2) (by simp [Expr.cost]) ?_
  refine IEnds.loadThen (x := 34) (A+3*S) (by simp [Expr.val, Op.eval, l29])
    (by simp [Expr.Safe, Expr.val, Op.eval, l29, abs_le]; omega) (by omega)
    (reads_reg rfl) (hlive _ r3.1 r3.2) (by simp [Expr.cost]) ?_
  refine IEnds.loadThen (x := 35) (A+6*S) (by simp [Expr.val, Op.eval, l30])
    (by simp [Expr.Safe, Expr.val, Op.eval, l30, abs_le]; omega) (by omega)
    (reads_reg rfl) (hlive _ r6.1 r6.2) (by simp [Expr.cost]) ?_
  refine IEnds.loadThen (x := 36) (A+9*S) (by simp [Expr.val, Op.eval, l31])
    (by simp [Expr.Safe, Expr.val, Op.eval, l31, abs_le]; omega) (by omega)
    (reads_reg rfl) (hlive _ r9.1 r9.2) (by simp [Expr.cost]) ?_
  refine (hrest _ (by simp) (by simp [l26]) (by simp [l11]) (by simp [l16]) (by simp [l19])
    (by simp) (by simp [m0]) (by simp [m3]) (by simp [m6]) (by simp [m9]) (by simp [l30])
    (fun y hy => by
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)).mono
    (by simp [Expr.cost]) (fun _ _ h => h)

set_option maxHeartbeats 4000000 in
theorem l2wbrGLoop_iends {σ : State} {r : Set ℤ} {outB ob ib S lo hi D oo : ℕ}
    {μ0 : ℕ → ℤ} {right α β : Bool} {F : ℕ → ℤ}
    (hoo : oo = if (if right then α else β) then 2 else 0)
    (l4 : σ.loc 4 = D)
    (l16 : σ.loc 16 = if (if right then β else α) then 1 else 0)
    (l19 : σ.loc 19 = if (if right then α else β) then 1 else 2)
    (l25 : σ.loc 25 = ib) (l26 : σ.loc 26 = ((outB+ob : ℕ) : ℤ))
    (l27 : σ.loc 27 = ((oo*S : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*S : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*S : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*S : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hF : ∀ j < D, F (ob+j) = l2wbrCell right α β S ib j μ0)
    (hbd : ∀ z, lo ≤ z → z < hi → 8*|μ0 z| ≤ lim.word)
    (hrng : ∀ j < D, ∀ δ < 12, lo ≤ ib+j+δ*S ∧ ib+j+δ*S < hi)
    (hrng' : ∀ j < D, 1 ≤ j → lo ≤ ib+(j-1)+(l2wbrYi right α β)*S ∧
      ib+(j-1)+(l2wbrYi right α β)*S < hi)
    (hhi : hi ≤ outB) (hlive : ∀ z, lo ≤ z → z < hi → (z : ℤ) ∈ r)
    (hS : outB+ob+D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d l2wbrGLoop σ r (80*D+6) fun σ' r' =>
      (∀ y, (y < 32 ∨ 38 ≤ y) → y ≠ 11 → σ'.loc y = σ.loc y) ∧ WrR outB F ob D σ.mem σ'.mem r r' := by
  have hDw : (D : ℤ) ≤ lim.word := by
    have : (D : ℤ) ≤ lim.space := by exact_mod_cast (by omega : D ≤ lim.space)
    omega
  refine IEnds.for (i := 11) (hi := v 4)
    (fun j σ' r' => (∀ y, (y < 32 ∨ 38 ≤ y) → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      WrR outB F ob j σ.mem σ'.mem r r') D 70 ?_ ?_ (fun _ _ _ h => h) ?_ hDw
    (by simp [Expr.cost]; omega)
  · exact ⟨fun y hy hy11 => by simp [Function.update_apply, hy11], WrR.zero⟩
  · rintro j σ' r' hj hc ⟨gl, gW⟩
    have gl' : ∀ y, (y < 32 ∨ 38 ≤ y) → y ≠ 11 → σ'.loc y = σ.loc y := gl
    have hμ' : ∀ z < outB, σ'.mem z = μ0 z := fun z hz => by
      rw [gW.1 z (Or.inl (by omega)), hμ z hz]
    have key := l2wbrGBody_iends (P := P) (d := d) (σ := σ') (r := r') (outB := outB) (ob := ob) (ib := ib) (S := S)
      (lo := lo) (hi := hi) (j := j) (oo := oo) (μ0 := μ0) (right := right) (α := α) (β := β)
      (F := F) hoo hc (by rw [gl' 16 (by omega) (by omega), l16])
      (by rw [gl' 19 (by omega) (by omega), l19]) (by rw [gl' 25 (by omega) (by omega), l25])
      (by rw [gl' 26 (by omega) (by omega), l26]) (by rw [gl' 27 (by omega) (by omega), l27])
      (by rw [gl' 29 (by omega) (by omega), l29]) (by rw [gl' 30 (by omega) (by omega), l30])
      (by rw [gl' 31 (by omega) (by omega), l31]) hμ' (hF j hj) hbd (hrng j hj) (hrng' j hj) hhi
      (fun z h1 h2 => gW.2.2.1 (hlive z h1 h2)) (by omega) hsw hw64
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨w1, hw, hm, hl⟩
    refine ⟨(hl 11 (Or.inl (by omega))).trans hc, fun y hy hy11 => ?_, ?_⟩
    · simp [Function.update_apply, hy11, hl y hy, gl' y hy hy11]
    · show WrR outB F ob (j+1) σ.mem σ''.mem r r''
      rw [hm]; exact gW.trans hw
  · rintro j σ' r' hj hc ⟨gl, -⟩
    exact ⟨trivial, by simp [Expr.val, gl 4 (Or.inl (by omega)) (by omega), l4], reads_reg rfl⟩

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
# Raw fill: a read-only counted loop

`for i < n` whose rounds keep the memory and the live set and update registers: the invariant `J`
is a predicate on the registers, insensitive to register `i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.readLoop {σ : State} {r : Set ℤ} {i kr : ℕ} {body : Stmt} {n Tb T : ℕ}
    (J : ℕ → (ℕ → ℤ) → Prop) (hik : i ≠ kr)
    (hJi : ∀ j L v, J j L → J j (Function.update L i v))
    (hJk : ∀ j L, J j L → L kr = n) (J0 : J 0 σ.loc) (hn : (n : ℤ) ≤ lim.word)
    (round : ∀ j < n, ∀ σ' : State, σ'.mem = σ.mem → σ'.loc i = j → J j σ'.loc →
      IEnds lim P d body σ' r Tb fun σ'' r'' =>
        σ''.mem = σ.mem ∧ r'' = r ∧ σ''.loc i = j ∧ J (j+1) σ''.loc)
    (hT : n*(1+Tb+7)+6 ≤ T) :
    IEnds lim P d (Stmt.for i (v kr) body) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc i = n ∧ J n σ'.loc := by
  refine IEnds.for (i := i) (hi := v kr)
    (fun j σ' r' => σ'.mem = σ.mem ∧ r' = r ∧ J j σ'.loc) n Tb ?_ ?_ ?_ ?_ hn
    (by simp [Expr.cost]; omega)
  · exact ⟨rfl, rfl, hJi _ _ _ J0⟩
  · rintro j σ' r' hj hc ⟨hm, hr, hJ⟩
    subst hr
    refine (round j hj σ' hm hc hJ).mono le_rfl ?_
    rintro σ'' r'' ⟨hm', hr', hi', hJ'⟩
    refine ⟨hi', hm', hr', ?_⟩
    exact hJi _ _ _ hJ'
  · rintro σ' r' hc ⟨hm, hr, hJ⟩
    exact ⟨hm, hr, hc, hJ⟩
  · rintro j σ' r' hj hc ⟨hm, hr, hJ⟩
    subst hr
    refine ⟨trivial, ?_, reads_reg rfl⟩
    simp [Expr.val, hJk j _ hJ]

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
# Raw fill: read-only step tools
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := M(v a + v b)`. -/
theorem IEnds.loadSum {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+σ.loc b = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hT : 6 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-6) Q) :
    IEnds lim P d (.set x (M (v a +' v b)) ;; s) σ r T Q := by
  refine IEnds.loadThen (a := v a +' v b) A (by simp [Expr.val, Op.eval, hav]) ?_ hA
    ⟨reads_reg rfl, reads_reg rfl⟩ hl (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, hav, abs_le, true_and]
    have : (A : ℤ) < lim.space := by exact_mod_cast hA
    constructor <;> [skip; skip] <;> omega
  · refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]; omega

/-- `x := M(v a)`. -/
theorem IEnds.loadReg {σ : State} {r : Set ℤ} {T x a : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a = A) (hA : A < lim.space)
    (hl : (A : ℤ) ∈ r) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (M (v a)) ;; s) σ r T Q := by
  refine IEnds.loadThen (a := v a) A (by simp [Expr.val, hav]) (by simp [Expr.Safe]) hA
    (reads_reg rfl) hl (by simp [Expr.cost]; omega) ?_
  refine h.mono ?_ (fun _ _ h => h)
  simp [Expr.cost]; omega

/-- `if v c = K then x += 1`. -/
theorem IEnds.condIncr {σ : State} {r : Set ℤ} {T c x K : ℕ} {a n : ℤ}
    (hc : σ.loc c = a) (hx : σ.loc x = n) (hxb : n+1 ≤ lim.word) (hxb' : 0 ≤ n)
    (hK : (K : ℤ) ≤ lim.word) (h1 : 1 ≤ lim.word) (hT : 8 ≤ T) :
    IEnds lim P d (.ite (v c =' k K) (.set x (v x +' k 1)) .skip) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc x = n+(if a = K then 1 else 0) ∧
      ∀ y, y ≠ x → σ'.loc y = σ.loc y := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, abs_le]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost]; omega)
  · intro hh
    have : a = K := by simpa [Cond.Holds, Expr.val, hc] using hh
    refine IEnds.set (by simp only [Expr.Safe, Expr.val, Op.eval, hx, abs_le, true_and]; push_cast; and_intros <;> linarith)
      (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    refine ⟨rfl, rfl, by simp [Expr.val, Op.eval, hx, this], fun y hy => by simp [Function.update_apply, hy]⟩
  · intro hh
    have : a ≠ K := fun h => hh (by simp [Cond.Holds, Expr.val, hc, h])
    exact IEnds.skip ⟨rfl, rfl, by simp [hx, this], fun y hy => rfl⟩

/-- `if v c < v e then x := 0`. -/
theorem IEnds.condLtZero {σ : State} {r : Set ℤ} {T c e x : ℕ} {a b n : ℤ}
    (hc : σ.loc c = a) (he : σ.loc e = b) (hx : σ.loc x = n) (hT : 8 ≤ T)
    (h0 : 0 ≤ lim.word) :
    IEnds lim P d (.ite (v c <' v e) (.set x (k 0)) .skip) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc x = (if a < b then 0 else n) ∧
      ∀ y, y ≠ x → σ'.loc y = σ.loc y := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost]; omega)
  · intro hh
    have : a < b := by simpa [Cond.Holds, Expr.val, hc, he] using hh
    refine IEnds.set (by simp [Expr.Safe, h0]) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    refine ⟨rfl, rfl, by simp [Expr.val, this], fun y hy => by simp [Function.update_apply, hy]⟩
  · intro hh
    have : ¬ a < b := fun h => hh (by simp [Cond.Holds, Expr.val, hc, he, h])
    exact IEnds.skip ⟨rfl, rfl, by simp [hx, this], fun y hy => rfl⟩

/-- `x := M(v a + v b + 1)`. -/
theorem IEnds.loadSum1 {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+σ.loc b+1 = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hw1 : 1 ≤ lim.word) (hT : 8 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-8) Q) :
    IEnds lim P d (.set x (M (v a +' v b +' k 1)) ;; s) σ r T Q := by
  refine IEnds.loadThen (a := v a +' v b +' k 1) A (by simp [Expr.val, Op.eval, hav]) ?_ hA
    ⟨⟨reads_reg rfl, reads_reg rfl⟩, reads_reg rfl⟩ hl (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    have : (A : ℤ) < lim.space := by exact_mod_cast hA
    have : (0:ℤ) ≤ σ.loc a + σ.loc b ∨ σ.loc a + σ.loc b + 1 = A := Or.inr hav
    and_intros <;> first | omega | (push_cast; omega)
  · refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]; omega

/-- `x := M(v a + v b - 1)`. -/
theorem IEnds.loadSumSub1 {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+σ.loc b-1 = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hw1 : 1 ≤ lim.word) (hT : 8 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-8) Q) :
    IEnds lim P d (.set x (M (v a +' v b -' k 1)) ;; s) σ r T Q := by
  refine IEnds.loadThen (a := v a +' v b -' k 1) A (by simp [Expr.val, Op.eval, hav]) ?_ hA
    ⟨⟨reads_reg rfl, reads_reg rfl⟩, reads_reg rfl⟩ hl (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    have : (A : ℤ) < lim.space := by exact_mod_cast hA
    have h0 : (0:ℤ) ≤ A := by positivity
    and_intros <;> first | omega | (push_cast; omega)
  · refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]; omega

/-- `x := M(v a + k c)`. -/
theorem IEnds.loadAddK {σ : State} {r : Set ℤ} {T x a c : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+c = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hw : (c : ℤ) ≤ lim.word) (hT : 6 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-6) Q) :
    IEnds lim P d (.set x (M (v a +' k c)) ;; s) σ r T Q := by
  refine IEnds.loadThen (a := v a +' k c) A (by simp [Expr.val, Op.eval, hav]) ?_ hA
    ⟨reads_reg rfl, reads_reg rfl⟩ hl (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    have : (A : ℤ) < lim.space := by exact_mod_cast hA
    have h0 : (0:ℤ) ≤ A := by positivity
    and_intros <;> first | omega | (push_cast; omega)
  · refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Generate the four ordinary keys, then initialize the five-word
dictionary record. The unconditional link pass has no zero-cell read. -/
theorem oracleLightHighDictionaryRecord_initialized {lim : Limits} {P : Program}
    {d t pChildren pChild pKey pCompact pPair pPack pLinks pRank : ℕ}
    {a b : State} {ready : Set ℤ} {blocks : ℤ}
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighDictionaryRecordBody pChildren pLinks) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0)
    (hOffsets : oracleLightDenseSpan ready (a.loc 8) blocks)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 4+2*i).toNat ≠ (a.loc 9+j).toNat)
    (hCodeFits : ∀ b cost, Exec lim P (d+1) (selectorHighZetaChildKeysBody pChild)
      ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5],a.mem⟩ b cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ b.mem (a.loc 4+2*i).toNat ∧ b.mem (a.loc 4+2*i).toNat < blocks) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRecordBody pChildren pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 9) 5 := by
  unfold selectorHighDictionaryRecordBody at h ⊢
  cases h with | seq hChildCall hLinkCall =>
  cases hChildCall with | call hs he hDepth hRun =>
  rw [hChildren,Option.some.injEq] at he
  cases he
  have hCode := hCodeFits _ _ (by simpa [Expr.val] using hRun)
  obtain ⟨live,hChildTrack,hKeySpan⟩ := oracleLightHighZetaChildKeys_initialized
    hChild hc hPair hKey hp hRun
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
  cases hLinkCall with | call hs' he' hDepth' hRun' =>
  rw [hLinks,Option.some.injEq] at he'
  cases he'
  have hKeySpan' : oracleLightDenseSpan live (a.loc 4) 8 := by
    simpa [frame,Expr.val] using hKeySpan
  obtain ⟨final,hLinksTrack,hSpan⟩ := oracleLightZetaLinks_initialized hRank hRun'
    (by
      intro _ i hi hEnd
      simp only [frame,Expr.val,List.map_cons,List.map_nil,Function.update_of_ne (by decide : 4 ≠ 0),
        Function.update_of_ne (by decide : 8 ≠ 0),List.getD]
      change a.loc 4+2*i ∈ live ∧ a.loc 4+(2*i+1) ∈ live ∧
        a.loc 8+_ ∈ live
      obtain ⟨hm0,hm1⟩ := hCode i hi hEnd
      exact ⟨hKeySpan' _ (by omega) (by omega),hKeySpan' _ (by omega) (by omega),
        hChildTrack.keeps (hOffsets _ hm0 hm1)⟩)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hApart)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hChildren hDepth hChildTrack)
    (.call hs' (by simp [OracleNativeExpressionReads]) hLinks hDepth' hLinksTrack),
    by simpa [frame,Expr.val,Function.update_of_ne] using hSpan⟩

/-- Rank search, decoded parent and forced-active dictionary record in one initialized execution. -/
theorem oracleLightHighRankedDictionary_initialized {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecodeKey pDecode pDigit pDiv pMod pQuot pMerge pLinks
      pRecord pChildren pChild pCompactKey pCompact pPair pPack pWrite pRank : ℕ}
    {a b : State} {ready : Set ℤ}
    (hLocate : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDecodeKey : P[pDecodeKey]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pWrite))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pCompactKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pCompactKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hWrite : P[pWrite]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks) a b t)
    (hOffset : oracleLightDenseSpan ready (a.loc 4) (a.loc 3+1))
    (hSearchPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 2))
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → 0 < a.mem (a.loc 5+i).toNat)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 10))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 7) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 8) (a.loc 0))
    (hCoord : 0 ≤ a.loc 17 ∧ a.loc 17 < a.loc 0)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 16+2*i).toNat ≠ (a.loc 20+j).toNat)
    (hCut : ∀ state cost, Exec lim P (d+2) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 2,a.loc 3+1,a.loc 4,a.loc 1+1,a.loc 5],a.mem⟩ state cost →
        1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 3+1)
    (hChildCodes : ∀ located locateTime,
      Exec lim P (d+1) (selectorHighZetaBlockLocateBody pLookup)
        ⟨frame [a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ located locateTime →
      ∀ decoded decodeTime, Exec lim P (d+1) (selectorHighZetaDecodeKeyBody pDecode pMerge)
        ⟨frame [a.loc 0,located.mem (a.loc 6).toNat,located.loc 0,a.loc 7,a.loc 8,a.loc 9,
          a.loc 5,a.loc 10,a.loc 11,a.loc 12,a.loc 13],located.mem⟩ decoded decodeTime →
      ∀ state cost, Exec lim P (d+3) (selectorHighZetaChildKeysBody pChild)
        ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17],decoded.mem⟩ state cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ state.mem (a.loc 16+2*i).toNat ∧ state.mem (a.loc 16+2*i).toNat < a.loc 3) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) 5 ∧
        oracleLightDenseSpan final (a.loc 13) (a.loc 0) := by
  apply oracleLightHighRankedRow_initialized hLocate hLookup hStep
    hDecodeKey hDecode hDigit hDiv hm hq hMerge hLinks h hOffset hSearchPowers hPowerValues
    hPowers hPlaces2 hPlaces4 hCut
  intro located locateTime hLocated decoded decodeTime hDecoded state work live hRaw hOffsets hRun
  unfold selectorHighDictionaryRecordAdapterBody at hRun
  cases hRun with | call hs he hd hRun' =>
  rw [hRecord,Option.some.injEq] at he
  cases he
  have hCodes := hChildCodes _ _ hLocated _ _ hDecoded
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightHighDictionaryRecord_initialized
    hChildren hChild hc hPair hKey hp hWrite hRank hRun'
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
    (by simpa [frame,Expr.val] using hOffsets)
    (by simpa [frame,Expr.val] using hApart)
    (by simpa [frame,Expr.val,Nat.add_assoc] using hCodes)
  exact ⟨final,.call hs (by simp [OracleNativeExpressionReads]) hRecord hd hTrack,
    by simpa [frame,Expr.val] using hSpan⟩


private theorem highDictionaryReadyAddrNe {base len i slot : ℕ} (h : Outside base len slot)
    (hi : i < len) : base+i ≠ slot := by
  unfold Outside at h
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Actual dense-row execution with canonical numeric premises. The
only incoming ready cells are the offset and power/place tables. -/
theorem oracleLightHighCappedRankedDictionary_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pRecord pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hTotal : (∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    let args : List ℤ := [n,row.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst]
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) 5 ∧
      oracleLightDenseSpan final (decoded : ℤ) n := by
  intro blocks ranking key args hC hL hCB hLB hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let edited := Function.update μ slot (key.1.val : ℤ)
  have hSourceCut : ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hTotal).trans hSpace
  have hLocate := selectorHighZetaBlockLocate_meets (d := d+1)
    (alignedMaskBlockSize sites cap) row hl hLookup hs (by omega) (by omega)
    hPowers hSlot hSpace (by omega) hBinary hFit hLevels hSourceCut hPowSearch hOffsets
  have hPow' : Seg edited powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact Function.update_of_ne (highDictionaryReadyAddrNe hSlotPow hi) (key.1.val : ℤ) μ)
  have hData2' (i) (hi : i < n) : edited (p2+i) = ((2^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highDictionaryReadyAddrNe hSlotP2 hi) (key.1.val : ℤ) μ).trans (hData2 i hi)
  have hData4' (i) (hi : i < n) : edited (p4+i) = ((4^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highDictionaryReadyAddrNe hSlotP4 hi) (key.1.val : ℤ) μ).trans (hData4 i hi)
  have hDecodeSpec := selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd
    hDecode hDigit hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word
    hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
    hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
    hDecodedMask hDecodedLabels hData2' hData4' hC hL hCB hLB
  obtain ⟨final,hTrack,hSpan,hDecodedSpan⟩ := oracleLightHighRankedDictionary_initialized hl hLookup hs
    hd hDecode hDigit hDiv hm hq hMerge hLinkRow hRecord hChildren hChild hCompact hPair hKey hPack hLinks hRankLookup h
    (by simpa [frame,args,Nat.cast_add] using hOffsetReady)
    (by simpa [frame,args] using hSearchReady)
    (by
      intro i hi hj
      change i < (levels : ℤ) at hj
      change 0 < μ ((powers : ℤ)+i).toNat
      have hEq : ((powers : ℤ)+i).toNat = powers+i.toNat := by omega
      rw [hEq,hPowSearch _ (by omega)]
      positivity)
    (by simpa [frame,args] using hPowReady)
    (by simpa [frame,args] using h2Ready)
    (by simpa [frame,args] using h4Ready)
    (by simp [frame,args,hCoord])
    (by
      intro i j hi hI hj hJ
      change ((keys : ℤ)+2*i).toNat ≠ ((dst : ℤ)+j).toNat
      intro hEq
      unfold Apart at hDstKeys
      omega)
    (by
      intro state cost hRun
      exact oracleLightHighZetaCanonicalCut (d := d+2) (alignedMaskBlockSize sites cap) row hLookup hs
        (by omega) (by omega) hPowers hSpace (by omega) hBinary hFit hLevels
        hSourceCut hPowSearch hOffsets (by simpa [frame,args,Nat.cast_add] using hRun))
    (by
      intro located locateTime hLocated decodedState decodeTime hDecodedRun observed observedTime hObserved
      obtain ⟨program,hh,reference,spent,hRef,hTime,hResult⟩ := hLocate
      rw [hl,Option.some.injEq] at hh
      subst program
      have hEq := (oracleNativeExec_unique hRef (by simpa [frame,args,blocks,Nat.cast_pow] using hLocated)).1
      subst located
      rw [← hKeyEq] at hResult
      obtain ⟨hPos,hMaskOut,hKeep⟩ := hResult
      have hMem : reference.mem = edited := by
        funext x
        by_cases he : x = slot
        · subst x
          rw [hMaskOut]; exact (Function.update_self slot _ μ).symm
        · exact (hKeep x he).trans (Function.update_of_ne he _ μ).symm
      obtain ⟨program,hh',reference',spent',hRef',hTime',hResult'⟩ := hDecodeSpec
      rw [hd,Option.some.injEq] at hh'
      subst program
      have hEq' := (oracleNativeExec_unique hRef'
        (by simpa [frame,args,hPos,hMaskOut,hMem] using hDecodedRun)).1
      subst decodedState
      intro i hi hj
      exact oracleLightHighZetaCanonicalChildCodes (d := d+3) sites cap (ranking.symm row) coord
        hChildren hChild hKey hCompact hPair hPack (by omega) (by omega) hMask hKeys hSpace hSmall
        hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        hResult'.2.1 (by simpa [frame,args] using hObserved) i hi hj)
  exact ⟨final,hTrack,by simpa [frame,args] using hSpan,by simpa [frame,args] using hDecodedSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighDictionaryPackPointer_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorHighDictionaryPackPointerBody a b t)
    (hRow : a.loc 0+1 ∈ r) (hDigit : a.loc 1+a.loc 2 ∈ r) :
    OracleNativeInitializedExec lim P d selectorHighDictionaryPackPointerBody a b t r
      (insert (a.loc 5) r) := by
  unfold selectorHighDictionaryPackPointerBody at h ⊢
  cases h with | seq hStore hRet =>
  cases hStore with | store ha he haddr =>
  cases hRet with | set hs =>
  refine .seq (.store ha he haddr trivial ?_) (.set hs trivial)
  simp [OracleNativeExpressionReads,Expr.val,Op.eval,hRow,hDigit]

/-- The plan consumes the generated record and decoded parent, retaining
readiness of both while filling its separate mark and map cells. -/
theorem oracleLightHighDictionaryPlanRow_initialized
    {lim : Limits} {P : Program} {d t pRecord pMark pMap : ℕ}
    {record mark map : Stmt} {a b : State} {r : Set ℤ}
    (hr : P[pRecord]? = some record) (hm : P[pMark]? = some mark) (hp : P[pMap]? = some map)
    (h : Exec lim P d (selectorHighDictionaryPlanRowBody pRecord pMark pMap) a b t)
    (hRecord : ∀ {b : State} {work : ℕ},
      Exec lim P (d+1) record ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,
        a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15,a.loc 16,
        a.loc 17,a.loc 18,0,a.loc 20],a.mem⟩ b work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) record
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,
          a.loc 9,a.loc 10,a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17,
          a.loc 18,0,a.loc 20],a.mem⟩ b work r live ∧
        oracleLightDenseSpan live (a.loc 20) 5 ∧ oracleLightDenseSpan live (a.loc 13) (a.loc 0))
    (hMark : ∀ {μ : ℕ → ℤ} {b : State} {work : ℕ} {live : Set ℤ},
      r ⊆ live → oracleLightDenseSpan live (a.loc 13) (a.loc 0) →
      Exec lim P (d+1) mark ⟨frame [a.loc 0,a.loc 13,a.loc 19,a.loc 22],μ⟩ b work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) mark
        ⟨frame [a.loc 0,a.loc 13,a.loc 19,a.loc 22],μ⟩ b work live next ∧ a.loc 22 ∈ next)
    (hMap : ∀ {μ : ℕ → ℤ} {b : State} {work : ℕ} {live : Set ℤ},
      r ⊆ live → oracleLightDenseSpan live (a.loc 13) (a.loc 0) →
      oracleLightDenseSpan live (a.loc 20) 5 →
      Exec lim P (d+1) map
        ⟨frame [a.loc 0,a.loc 13,a.loc 21,a.loc 20,a.loc 17,a.loc 18,a.loc 24,a.loc 23],μ⟩ b work →
      ∃ next, OracleNativeInitializedExec lim P (d+1) map
        ⟨frame [a.loc 0,a.loc 13,a.loc 21,a.loc 20,a.loc 17,a.loc 18,a.loc 24,a.loc 23],μ⟩
        b work live next ∧ a.loc 23 ∈ next) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlanRowBody pRecord pMark pMap)
      a b t r final ∧ oracleLightDenseSpan final (a.loc 20) 5 ∧
      a.loc 22 ∈ final ∧ a.loc 23 ∈ final := by
  unfold selectorHighDictionaryPlanRowBody at h ⊢
  cases h with | seq hRec hTail =>
  cases hRec with | call hs he hd hRun =>
  rw [hr,Option.some.injEq] at he
  cases he
  obtain ⟨live,hRec',hRow,hDigits⟩ := hRecord hRun
  cases hTail with | seq hMarkCall hMapCall =>
  cases hMarkCall with | call hs' he' hd' hRun' =>
  rw [hm,Option.some.injEq] at he'
  cases he'
  obtain ⟨next,hMark',hFlag⟩ := hMark hRec'.keeps hDigits
    (by simpa [Expr.val,Function.update_of_ne] using hRun')
  cases hMapCall with | call hs'' he'' hd'' hRun'' =>
  rw [hp,Option.some.injEq] at he''
  cases he''
  have hRow' : oracleLightDenseSpan next (a.loc 20) 5 :=
    fun i hi hI => hMark'.keeps (hRow i hi hI)
  have hDigits' : oracleLightDenseSpan next (a.loc 13) (a.loc 0) :=
    fun i hi hI => hMark'.keeps (hDigits i hi hI)
  obtain ⟨final,hMap',hPointer⟩ := hMap (hRec'.keeps.trans hMark'.keeps) hDigits' hRow'
    (by simpa [Expr.val,Function.update_of_ne] using hRun'')
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hr hd hRec')
    (.seq (r' := next) (.call hs' (by simp [OracleNativeExpressionReads]) hm hd' ?_)
      (.call hs'' (by simp [OracleNativeExpressionReads]) hp hd'' ?_)),?_,
    hMap'.keeps hFlag,hPointer⟩
  · simpa [Expr.val,Function.update_of_ne] using hMark'
  · simpa [Expr.val,Function.update_of_ne] using hMap'
  · exact fun i hi hI => hMap'.keeps (hRow' i hi hI)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighDictionaryDigitAccept_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorHighDictionaryDigitAcceptBody a b t)
    (hDigit : a.loc 0+a.loc 3 ∈ r) (hLimit : a.loc 1+a.loc 3 ∈ r) :
    OracleNativeInitializedExec lim P d selectorHighDictionaryDigitAcceptBody a b t r r := by
  unfold selectorHighDictionaryDigitAcceptBody at h ⊢
  cases h with | seq ha ht =>
  cases ha with | set hs =>
  cases ht with | seq hb hI =>
  cases hb with | set hs' =>
  refine .seq (.set hs ?_) (.seq (.set hs' ?_) ?_)
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hLimit
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne] using hDigit
  · cases hI with
    | iteTrue hs hp hSet =>
      cases hSet with | set hs' =>
      exact .iteTrue hs hp ⟨trivial,trivial⟩ (.set hs' trivial)
    | iteFalse hs hp hTail =>
      refine .iteFalse hs hp ⟨trivial,trivial⟩ ?_
      cases hTail with
      | iteTrue hs hp hSet =>
        cases hSet with | set hs' =>
        exact .iteTrue hs hp ⟨trivial,trivial⟩ (.set hs' trivial)
      | iteFalse hs hp hTail =>
        refine .iteFalse hs hp ⟨trivial,trivial⟩ ?_
        cases hTail with
        | iteTrue hs hp hSet =>
          cases hSet with | set hs' =>
          exact .iteTrue hs hp ⟨trivial,trivial⟩ (.set hs' trivial)
        | iteFalse hs hp hSet =>
          cases hSet with | set hs' =>
          exact .iteFalse hs hp ⟨trivial,trivial⟩ (.set hs' trivial)

private def ownerScanLoop (p : ℕ) : Stmt :=
  .while (v 5 <' v 0)
    ((.call p [v 2,v 3,v 4,v 5] 6 ;;
      .ite (v 6 <' v 1) (.set 1 (v 6)) .skip) ;;
      .set 5 (v 5 +' k 1))

private theorem oracleLightOwnerScanLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {test code : Stmt}
    {a b : State} {r : Set ℤ} {digits limits count : ℤ}
    (ht : P[p]? = some test)
    (h : Exec lim P d code a b t) (hCode : code = ownerScanLoop p)
    (hArgs : a.loc 0 = count ∧ a.loc 2 = digits ∧ a.loc 3 = limits)
    (hStart : 0 ≤ a.loc 5)
    (hDigit : oracleLightDenseSpan r digits count) (hLimit : oracleLightDenseSpan r limits count)
    (hTest : ∀ {pre post : State} {work : ℕ}, pre.loc 0+pre.loc 3 ∈ r →
      pre.loc 1+pre.loc 3 ∈ r → Exec lim P (d+1) test pre post work →
      OracleNativeInitializedExec lim P (d+1) test pre post work r r) :
    OracleNativeInitializedExec lim P d code a b t r r := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc ⟨trivial,trivial⟩
  | @whileTrue _ a mid _ _ _ _ _ hs hc hStep hTail _ ih =>
    cases hCode
    have hI : a.loc 5 < count := by
      change a.loc 5 < a.loc 0 at hc
      rwa [hArgs.1] at hc
    cases hStep with | seq hPre hInc =>
    cases hPre with | seq hCall hCond =>
    cases hCall with | call hSafe he hd hRun =>
    rw [ht,Option.some.injEq] at he
    cases he
    have hRun' := hTest
      (by simpa [frame,Expr.val,hArgs.2.1] using hDigit _ hStart hI)
      (by simpa [frame,Expr.val,hArgs.2.2] using hLimit _ hStart hI) hRun
    have hCall' := OracleNativeInitializedExec.call (x := 6) hSafe
      (by simp [OracleNativeExpressionReads]) ht hd hRun'
    cases hCond with
    | iteTrue hs' hc' hSet =>
      cases hSet with | set hs'' =>
      cases hInc with | set hsInc =>
      exact .whileTrue hs hc ⟨trivial,trivial⟩
        (.seq (.seq hCall' (.iteTrue hs' hc' ⟨trivial,trivial⟩ (.set hs'' trivial)))
          (.set hsInc ⟨trivial,trivial⟩))
        (ih rfl (by simpa [Expr.val,Function.update_of_ne] using hArgs)
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (@hTest))
    | iteFalse hs' hc' hSkip =>
      cases hSkip
      cases hInc with | set hsInc =>
      exact .whileTrue hs hc ⟨trivial,trivial⟩
        (.seq (.seq hCall' (.iteFalse hs' hc' ⟨trivial,trivial⟩ .skip))
          (.set hsInc ⟨trivial,trivial⟩))
        (ih rfl (by simpa [Expr.val,Function.update_of_ne] using hArgs)
          (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (@hTest))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The classifier's actual scan reads only the decoded and limit spans,
with no destination writes in the inner callback. -/
theorem oracleLightHighDictionaryClassify_initialized
    {lim : Limits} {P : Program} {d t pTest : ℕ} {a b : State} {r : Set ℤ}
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (h : Exec lim P d (selectorHighOwnerScanBody pTest) a b t)
    (hDigit : oracleLightDenseSpan r (a.loc 2) (a.loc 0))
    (hLimit : oracleLightDenseSpan r (a.loc 3) (a.loc 0)) :
    OracleNativeInitializedExec lim P d (selectorHighOwnerScanBody pTest) a b t r r := by
  unfold selectorHighOwnerScanBody Stmt.for at h ⊢
  cases h with | seq hf hr =>
  cases hf with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hr with | set hs' =>
  refine .seq (.seq (.set hs trivial) ?_) (.set hs' trivial)
  exact oracleLightOwnerScanLoop_initialized ht hLoop rfl (by simp [Function.update_of_ne])
    (by simp [Expr.val]) hDigit hLimit
    (fun hD hL hRun => oracleLightHighDictionaryDigitAccept_initialized hRun hD hL)


theorem oracleLightHighDictionaryMark_initialized
    {lim : Limits} {P : Program} {d t pClass pTest : ℕ} {a b : State} {r : Set ℤ}
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (h : Exec lim P d (selectorHighDictionaryMarkBody pClass) a b t)
    (hDigit : oracleLightDenseSpan r (a.loc 1) (a.loc 0))
    (hLimit : oracleLightDenseSpan r (a.loc 2) (a.loc 0)) :
    OracleNativeInitializedExec lim P d (selectorHighDictionaryMarkBody pClass) a b t r
      (insert (a.loc 3) r) := by
  unfold selectorHighDictionaryMarkBody at h ⊢
  cases h with | seq hCall hTail =>
  cases hCall with | call hs he hd hRun =>
  rw [hc,Option.some.injEq] at he
  cases he
  have hTrace := oracleLightHighDictionaryClassify_initialized ht hRun
    (by simpa [frame,Expr.val] using hDigit) (by simpa [frame,Expr.val] using hLimit)
  cases hTail with | seq hStore hRet =>
  cases hStore with | store ha hv hAddr =>
  cases hRet with | set hr =>
  exact .seq (.call hs (by simp [OracleNativeExpressionReads]) hc hd hTrace)
    (.seq (r' := insert (a.loc 3) r) (by simpa [Expr.val,Function.update_of_ne] using
      (OracleNativeInitializedExec.store (r := r) ha hv hAddr trivial trivial))
      (.set hr trivial))

/-- The rejected branch writes zero directly. A successful branch reads
only the first ordinary-variant pointer and selected parent digit. -/
theorem oracleLightHighDictionaryGuardedPack_initialized
    {lim : Limits} {P : Program} {d t pClass pTest pPointer : ℕ} {a b : State} {r : Set ℤ}
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hp : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (h : Exec lim P d (selectorHighDictionaryGuardedPackBody pClass pPointer) a b t)
    (hDigit : oracleLightDenseSpan r (a.loc 1) (a.loc 0))
    (hLimit : oracleLightDenseSpan r (a.loc 2) (a.loc 0))
    (hRow : a.loc 3+1 ∈ r) (hCoord : 0 ≤ a.loc 4 ∧ a.loc 4 < a.loc 0) :
    OracleNativeInitializedExec lim P d (selectorHighDictionaryGuardedPackBody pClass pPointer)
      a b t r (insert (a.loc 7) r) := by
  unfold selectorHighDictionaryGuardedPackBody at h ⊢
  cases h with | seq hCall hTail =>
  cases hCall with | call hs he hd hRun =>
  rw [hc,Option.some.injEq] at he
  cases he
  have hTrace := oracleLightHighDictionaryClassify_initialized ht hRun
    (by simpa [frame,Expr.val] using hDigit) (by simpa [frame,Expr.val] using hLimit)
  refine .seq (.call hs (by simp [OracleNativeExpressionReads]) hc hd hTrace) ?_
  cases hTail with
  | iteTrue hs' ha hPointer =>
    cases hPointer with | call hsP he' hd' hRun' =>
    rw [hp,Option.some.injEq] at he'
    cases he'
    have hTrack := oracleLightHighDictionaryPackPointer_initialized hRun'
      (by simpa [frame,Expr.val,Function.update_of_ne] using hRow)
      (by simpa [frame,Expr.val,Function.update_of_ne] using hDigit _ hCoord.1 hCoord.2)
    exact .iteTrue hs' ha ⟨trivial,trivial⟩
      (.call hsP (by simp [OracleNativeExpressionReads]) hp hd'
        (by simpa [frame,Expr.val,Function.update_of_ne] using hTrack))
  | iteFalse hs' ha hElse =>
    cases hElse with | seq hStore hRet =>
    cases hStore with | store ha' hv hAddr =>
    cases hRet with | set hr =>
    exact .iteFalse hs' ha ⟨trivial,trivial⟩
      (.seq (r' := insert (a.loc 7) r) (by simpa [Expr.val,Function.update_of_ne] using
        (OracleNativeInitializedExec.store (r := r) ha' hv hAddr trivial trivial))
        (.set hr trivial))

/-- The plan row's two classifier calls consume exactly the two limit
tables. The map is initialized even when the classifier rejects. -/
theorem oracleLightHighDictionaryPlanRowWithClassifiers_initialized
    {lim : Limits} {P : Program} {d t pRecord pMark pMap pClass pTest pPointer : ℕ}
    {record : Stmt} {a b : State} {r : Set ℤ}
    (hr : P[pRecord]? = some record)
    (hm : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hp : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hw : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (h : Exec lim P d (selectorHighDictionaryPlanRowBody pRecord pMark pMap) a b t)
    (hFiber : oracleLightDenseSpan r (a.loc 19) (a.loc 0))
    (hOutput : oracleLightDenseSpan r (a.loc 21) (a.loc 0))
    (hCoord : 0 ≤ a.loc 17 ∧ a.loc 17 < a.loc 0)
    (hRecord : ∀ {b : State} {work : ℕ},
      Exec lim P (d+1) record ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,
        a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15,a.loc 16,
        a.loc 17,a.loc 18,0,a.loc 20],a.mem⟩ b work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) record
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,
          a.loc 9,a.loc 10,a.loc 11,a.loc 12,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17,
          a.loc 18,0,a.loc 20],a.mem⟩ b work r live ∧
        oracleLightDenseSpan live (a.loc 20) 5 ∧ oracleLightDenseSpan live (a.loc 13) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlanRowBody pRecord pMark pMap)
      a b t r final ∧ oracleLightDenseSpan final (a.loc 20) 5 ∧
      a.loc 22 ∈ final ∧ a.loc 23 ∈ final := by
  apply oracleLightHighDictionaryPlanRow_initialized hr hm hp h hRecord
  · intro mem state work live hKeep hDigits hRun
    have hTrack := oracleLightHighDictionaryMark_initialized hc ht hRun
      (by simpa [frame] using hDigits)
      (by simpa [frame,oracleLightDenseSpan] using (fun i hi hI => hKeep (hFiber i hi hI) :
        oracleLightDenseSpan live (a.loc 19) (a.loc 0)))
    exact ⟨insert (a.loc 22) live,by simpa [frame] using hTrack,Set.mem_insert _ _⟩
  · intro mem state work live hKeep hDigits hRow hRun
    have hTrack := oracleLightHighDictionaryGuardedPack_initialized hc ht hw hRun
      (by simpa [frame] using hDigits)
      (by simpa [frame,oracleLightDenseSpan] using (fun i hi hI => hKeep (hOutput i hi hI) :
        oracleLightDenseSpan live (a.loc 21) (a.loc 0)))
      (by simpa [frame] using hRow 1 (by decide) (by decide))
      (by simpa [frame] using hCoord)
    exact ⟨insert (a.loc 23) live,by simpa [frame] using hTrack,Set.mem_insert _ _⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The three initialized output regions for a prefix of the rank sweep. -/
def OracleLightDictionaryPlanSpans (ready : Set ℤ) (a : State) (count : ℤ) : Prop :=
  oracleLightDenseSpan ready (a.loc 20) (5*count) ∧
  oracleLightDenseSpan ready (a.loc 22) count ∧
  oracleLightDenseSpan ready (a.loc 23) count

def oracleLightDictionaryPlanSweepArgs : List Expr :=
  [v 0,v 25,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,
    v 20 +' k 5 *' v 25,v 21,v 22 +' v 25,v 23 +' v 25,v 24]

private def dictionaryPlanSweepLoop (p : ℕ) : Stmt :=
  .while (v 25 <' v 1) (.call p oracleLightDictionaryPlanSweepArgs 26 ;;
    .set 25 (v 25 +' k 1))

private theorem planSpanAdd {r live : Set ℤ} {base i width : ℤ}
    (h : r ⊆ live) (hPrefix : oracleLightDenseSpan r base (width*i))
    (hPart : oracleLightDenseSpan live (base+width*i) width) :
    oracleLightDenseSpan live base (width*(i+1)) := by
  intro j hj hEnd
  rw [mul_add,mul_one] at hEnd
  by_cases hs : j < width*i
  · exact h (hPrefix j hj hs)
  · convert hPart (j-width*i) (by omega) (by omega) using 1
    ring

private theorem oracleLightDictionaryPlanSweepLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job code : Stmt}
    {root a b : State} {known ready : Set ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d code a b t) (hCode : code = dictionaryPlanSweepLoop p)
    (hStable : ∀ j ≠ 25, j ≠ 26 → a.loc j = root.loc j)
    (hIdx : 0 ≤ a.loc 25) (hSub : known ⊆ ready)
    (hInv : Inv a.mem) (hPrefix : OracleLightDictionaryPlanSpans ready root (a.loc 25))
    (hJob : ∀ {pre post : State} {work : ℕ} {live : Set ℤ},
      Inv pre.mem → known ⊆ live → 0 ≤ pre.loc 25 → pre.loc 25 < root.loc 1 →
      (∀ j ≠ 25, j ≠ 26 → pre.loc j = root.loc j) →
      Exec lim P (d+1) job ⟨frame (oracleLightDictionaryPlanSweepArgs.map (·.val pre)),pre.mem⟩ post work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame (oracleLightDictionaryPlanSweepArgs.map (·.val pre)),pre.mem⟩ post work live final ∧
        oracleLightDenseSpan final (root.loc 20+5*pre.loc 25) 5 ∧
        root.loc 22+pre.loc 25 ∈ final ∧ root.loc 23+pre.loc 25 ∈ final ∧ Inv post.mem) :
    ∃ final, OracleNativeInitializedExec lim P d code a b t ready final ∧
      OracleLightDictionaryPlanSpans final root (root.loc 1) ∧ Inv b.mem := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hc =>
    cases hCode
    change ¬ a.loc 25 < a.loc 1 at hc
    have hLe : root.loc 1 ≤ a.loc 25 := by
      rw [← hStable 1 (by decide) (by decide)]
      omega
    exact ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,
      ⟨fun i hi hI => hPrefix.1 i hi (hI.trans_le (by omega)),
        fun i hi hI => hPrefix.2.1 i hi (hI.trans_le hLe),
        fun i hi hI => hPrefix.2.2 i hi (hI.trans_le hLe)⟩,hInv⟩
  | @whileTrue _ a _ _ _ _ _ _ hs hc hStep _ _ ih =>
    cases hCode
    have hI : a.loc 25 < root.loc 1 := by
      change a.loc 25 < a.loc 1 at hc
      simpa [hStable 1 (by decide) (by decide)] using hc
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hs' he' hd hRun =>
    rw [he,Option.some.injEq] at he'
    cases he'
    obtain ⟨live,hTrack,hRow,hMarks,hMaps,hInv'⟩ := hJob hInv hSub hIdx hI hStable hRun
    cases hInc with | set hs'' =>
    obtain ⟨final,hTail,hSpans,hEnd⟩ := ih rfl
      (by intro j h25 h26; simpa only [Function.update_of_ne h25,Function.update_of_ne h26] using hStable j h25 h26)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) (hSub.trans hTrack.keeps) hInv' (by
        simp only [Expr.val,Op.eval,Function.update_self,Function.update_of_ne (by decide : 25 ≠ 26)]
        refine ⟨planSpanAdd hTrack.keeps hPrefix.1 hRow,?_,?_⟩
        · simpa only [one_mul,Int.natCast_one] using (planSpanAdd (width := 1) hTrack.keeps
            (by simpa using hPrefix.2.1) (by
              intro j hj hJ
              have hz : j = 0 := by omega
              simpa [hz] using hMarks))
        · simpa only [one_mul,Int.natCast_one] using (planSpanAdd (width := 1) hTrack.keeps
            (by simpa using hPrefix.2.2) (by
              intro j hj hJ
              have hz : j = 0 := by omega
              simpa [hz] using hMaps))) (@hJob)
    exact ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.call hs' (by simp [oracleLightDictionaryPlanSweepArgs,OracleNativeExpressionReads])
        he hd hTrack) (.set hs'' ⟨trivial,trivial⟩)) hTail,hSpans,hEnd⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Run all plan rows on their original native sweep, carrying a
semantic invariant for the five static rank tables and both limit tables. -/
theorem oracleLightHighDictionaryPlanSweep_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job : Stmt}
    {a b : State} {ready : Set ℤ} (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d (selectorHighDictionaryPlanSweepBody p) a b t)
    (hInv : Inv a.mem)
    (hJob : ∀ {pre post : State} {work : ℕ} {live : Set ℤ},
      Inv pre.mem → ready ⊆ live → 0 ≤ pre.loc 25 → pre.loc 25 < a.loc 1 →
      (∀ j ≠ 25, j ≠ 26 → pre.loc j = a.loc j) →
      Exec lim P (d+1) job ⟨frame (oracleLightDictionaryPlanSweepArgs.map (·.val pre)),pre.mem⟩ post work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame (oracleLightDictionaryPlanSweepArgs.map (·.val pre)),pre.mem⟩ post work live final ∧
        oracleLightDenseSpan final (a.loc 20+5*pre.loc 25) 5 ∧
        a.loc 22+pre.loc 25 ∈ final ∧ a.loc 23+pre.loc 25 ∈ final ∧ Inv post.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlanSweepBody p) a b t ready final ∧
      OracleLightDictionaryPlanSpans final a (a.loc 1) ∧ Inv b.mem := by
  unfold selectorHighDictionaryPlanSweepBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨final,hTrace,hSpans,hEnd⟩ := oracleLightDictionaryPlanSweepLoop_initialized
    Inv he hLoop rfl (by intro j h25 _; exact Function.update_of_ne h25 ..) (by simp [Expr.val]) Set.Subset.rfl hInv
    (by
      have hZero (base : ℤ) : oracleLightDenseSpan ready base 0 := by intro i hi hI; omega
      simpa [OracleLightDictionaryPlanSpans,Expr.val] using
        And.intro (hZero (a.loc 20)) (And.intro (hZero (a.loc 22)) (hZero (a.loc 23)))) hJob
  exact ⟨final,.seq (.seq (.set hs trivial) hTrace) (.set hr trivial),hSpans,hEnd⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 1000000 in
open Classical in
/-- All three calls of one canonical plan row are initialization-checked.
The only incoming ready cells are the static offset, place and limit tables. -/
theorem oracleLightHighCappedDictionaryPlanRow_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pRanked pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pRecord pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src dst V fiberLimits outputLimits mark map expanded : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hTotal : (∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    let args := selectorHighDictionaryPlanRowArgs n row.val levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord.val src fiberLimits dst outputLimits mark map expanded
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    oracleLightDenseSpan ready (fiberLimits : ℤ) n →
    oracleLightDenseSpan ready (outputLimits : ℤ) n →
    Exec lim P d (selectorHighDictionaryPlanRowBody pRanked pMark pMap) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlanRowBody pRanked pMark pMap)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) 5 ∧
      (mark : ℤ) ∈ final ∧ (map : ℤ) ∈ final := by
  intro blocks ranking key args hC hL hCB hLB hOffsetReady hSearchReady hPowReady h2Ready h4Ready hFiber hOutput h
  have hCoord := coord.isLt
  have hArgs := oracleLightHighDictionaryPlanRowWithClassifiers_initialized hRanked hMark hMap
    hClass hTest hPointer h (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hFiber)
    (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hOutput)
    (by simp [args,selectorHighDictionaryPlanRowArgs,frame,hCoord]) (by
      intro b work hExec
      obtain ⟨final,hTrace,hRow,hDecoded⟩ := oracleLightHighCappedRankedDictionary_initialized
        (d := d+1) (src := src) (zeroCell := 0) sites cap coord row hl hLookup hs hd hDecode hDigit hDiv hm hq
        hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
        (by omega) hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4
        hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
        hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
        hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits
        hKeys hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        hDstKeys hOff hTotal hOffsets hC hL hCB hLB hOffsetReady hSearchReady hPowReady h2Ready h4Ready
        (by simpa [args,selectorHighDictionaryPlanRowArgs,frame,blocks] using hExec)
      exact ⟨final,by simpa [args,selectorHighDictionaryPlanRowArgs,frame,blocks] using hTrace,
        by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hRow,
        by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hDecoded⟩)
  simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hArgs

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem nativePlanSubApart {a width offset width' b w : ℕ}
    (h : Apart a width b w) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b w := by
  unfold Apart at *
  omega

set_option maxHeartbeats 3000000 in
open Classical in
theorem oracleLightHighCappedDictionaryPlanSweep_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+8 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits marks maps expanded
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    oracleLightDenseSpan ready (fiberLimits : ℤ) n → oracleLightDenseSpan ready (outputLimits : ℤ) n →
    Exec lim P d (selectorHighDictionaryPlanSweepBody pRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlanSweepBody pRow)
      ⟨frame args,μ⟩ out t ready final ∧ OracleLightDictionaryPlanSpans final ⟨frame args,μ⟩ count ∧
      ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → out.mem x = μ x := by
  intro count blocks ranking args scratch hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect hKeyFit
    hOffReady hSearchReady hPowReady h2Ready h4Ready hFiberReady hOutputReady h
  let stable (m : ℕ → ℤ) := ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → m x = μ x
  have hSem := selectorHighCappedDictionaryPlanRows_meets sites cap coord processed radix hRadix
    hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq
    hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
    hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4
    hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
    hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
    hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys
    hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
    hSlotOff hSrc hFLFit hOLFit hFL hOL hOffsets hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect hKeyFit
  apply oracleLightHighDictionaryPlanSweep_initialized stable hRow h (by intro x hx; rfl)
  intro pre post work live hKeep hLive hNonneg hBound hLoc hRun
  let k := (pre.loc 25).toNat
  have hKZ : (k : ℤ) = pre.loc 25 := Int.toNat_of_nonneg hNonneg
  have hk : k < count := by
    change pre.loc 25 < (frame args) 1 at hBound
    simp [args,selectorHighDictionaryPlanRowArgs,frame] at hBound
    omega
  let rank : Fin count := ⟨k,hk⟩
  let row := rows+5*k
  let mark := marks+k
  let map := maps+k
  let rowArgs := selectorHighDictionaryPlanRowArgs n k levels blocks offsets powers slot p2 p4 fr bits
    maskTape labelTape decoded mask digits keys coord.val src fiberLimits row outputLimits mark map expanded
  have hFrozen (i : ℕ) (h25 : i ≠ 25) (h26 : i ≠ 26) : pre.loc i = (frame args) i :=
    hLoc i h25 h26
  have hArgs : oracleLightDictionaryPlanSweepArgs.map (·.val pre) = rowArgs := by
    simp [rowArgs,oracleLightDictionaryPlanSweepArgs,selectorHighDictionaryPlanRowArgs,Expr.val,Op.eval,
      args,frame,row,mark,map,hFrozen,Nat.cast_add,Nat.cast_mul,hKZ]
  have hExec := hArgs ▸ hRun
  have hWidth : 5*k+5 ≤ 5*count := by omega
  have hKD : Apart row 5 keys 8 := nativePlanSubApart hDstKeys hWidth
  have hData (base len i : ℕ) (hi : i < len)
      (hStatic : ¬ Outside base len (base+i) →
        selectorHighDictionaryPlanFrame scratch rows marks maps count (base+i)) :
      pre.mem (base+i) = μ (base+i) :=
    hKeep _ (hStatic (by unfold Outside; omega))
  have hSearch (i : ℕ) (hi : i < levels) : pre.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hData powers levels i hi (fun ho => hProtect _ (Or.inr (Or.inl ho)))).trans (hPowSearch i hi)
  have hOffsets' (i : Fin (blocks+1)) :
      pre.mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) :=
    (hData offsets (blocks+1) i.val i.isLt (fun ho =>
      hProtect _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho))))))).trans (hOffsets i)
  have hPow' : Seg pre.mem powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hData powers bits i hi (fun ho => hProtect _ (Or.inl ho)))
  have hData2' (i : ℕ) (hi : i < n) : pre.mem (p2+i) = ((2^i : ℕ) : ℤ) :=
    (hData p2 n i hi (fun ho => hProtect _ (Or.inr (Or.inr (Or.inl ho))))).trans (hData2 i hi)
  have hData4' (i : ℕ) (hi : i < n) : pre.mem (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hData p4 n i hi (fun ho => hProtect _ (Or.inr (Or.inr (Or.inr (Or.inl ho)))))).trans (hData4 i hi)
  obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit rank
  obtain ⟨final,hTrack,hSpan,hMarkOut,hMapOut⟩ := oracleLightHighCappedDictionaryPlanRow_initialized
    (d := d+1) sites cap coord rank hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd
    hDecode hDigit hDiv hm hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack
    hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4
    hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit
    hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4
    hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2 hSlotP4
    hMask hDigits hKeys hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    hKD hOff (by omega) hOffsets' hC hL hCB hLB
    (fun i hi hj => hLive (hOffReady i hi hj))
    (fun i hi hj => hLive (hSearchReady i hi hj)) (fun i hi hj => hLive (hPowReady i hi hj))
    (fun i hi hj => hLive (h2Ready i hi hj)) (fun i hi hj => hLive (h4Ready i hi hj))
    (fun i hi hj => hLive (hFiberReady i hi hj)) (fun i hi hj => hLive (hOutputReady i hi hj))
    (show Exec lim P (d+1) _ ⟨frame rowArgs,pre.mem⟩ post work from hExec)
  obtain ⟨code,hCode,refState,spent,hRef,_,_,_,_,hFrame⟩ := hSem k hk pre.mem hKeep
  rw [hRow,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef (show Exec lim P (d+1) _ ⟨frame rowArgs,pre.mem⟩ post work from hExec)
  refine ⟨final,hArgs.symm ▸ hTrack,?_,?_,?_,?_⟩
  · simpa [args,selectorHighDictionaryPlanRowArgs,frame,row,Nat.cast_add,Nat.cast_mul,hKZ] using hSpan
  · simpa [args,selectorHighDictionaryPlanRowArgs,frame,mark,Nat.cast_add,hKZ] using hMarkOut
  · simpa [args,selectorHighDictionaryPlanRowArgs,frame,map,Nat.cast_add,hKZ] using hMapOut
  · intro x hX
    obtain ⟨hR,hM,hP,hS⟩ := hX
    exact (hFrame x ⟨by unfold Outside at *; omega,by unfold Outside at *; omega,
      by unfold Outside at *; omega,hS⟩).trans (hKeep x ⟨hR,hM,hP,hS⟩)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The guard always reads the marker; a rejected row initializes all five
outputs without reading the record base or any operand. -/
theorem oracleLightHighDictionaryGuardedJob_initialized
    {lim : Limits} {P : Program} {d t pJob pFill : ℕ} {job : Stmt}
    {ctx i dst marks records : ℤ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hj : P[pJob]? = some job) (hf : P[pFill]? = some oracleOneFillBody)
    (hMarks : μ (ctx+1).toNat = marks) (hCtxReady : ctx+1 ∈ r)
    (hMarkReady : marks+i ∈ r) (hRecords : μ ctx.toNat = records)
    (h : Exec lim P d (selectorHighDictionaryGuardedJobBody pJob pFill)
      ⟨frame [ctx,i,dst],μ⟩ out t)
    (hActive : μ (marks+i).toNat = 1 →
      ctx ∈ r ∧
      ∀ {after : State} {work : ℕ},
        Exec lim P (d+1) job ⟨frame [records,i,dst],μ⟩ after work →
        ∃ ready, OracleNativeInitializedExec lim P (d+1) job
          ⟨frame [records,i,dst],μ⟩ after work r ready ∧
          oracleLightDenseSpan ready dst 5) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighDictionaryGuardedJobBody pJob pFill)
      ⟨frame [ctx,i,dst],μ⟩ out t r ready ∧ oracleLightDenseSpan ready dst 5 := by
  have hCond : OracleNativeConditionReads ⟨frame [ctx,i,dst],μ⟩ r
      (M (M (v 0 +' k 1) +' v 1) =' k 1) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,frame,hMarks]
      using And.intro hCtxReady hMarkReady
  unfold selectorHighDictionaryGuardedJobBody at h ⊢
  cases h with
  | iteTrue hs hc hCall =>
    have ha : μ (marks+i).toNat = 1 := by
      simpa [Cond.Holds,Expr.val,Op.eval,frame,hMarks] using hc
    cases hCall with | call hs' he hd hRun =>
    rw [hj,Option.some.injEq] at he
    cases he
    obtain ⟨hCtx,hRun'⟩ := hActive ha
    have hArgs : [M (v 0),v 1,v 2].map (·.val (⟨frame [ctx,i,dst],μ⟩ : State)) =
        [records,i,dst] := by simp [Expr.val,frame,hRecords]
    obtain ⟨ready,hTrack,hSpan⟩ := hRun' (hArgs ▸ hRun)
    exact ⟨ready,.iteTrue hs hc hCond (.call hs'
      (by simp [OracleNativeExpressionReads,Expr.val,frame,hCtx]) hj hd (hArgs.symm ▸ hTrack)),hSpan⟩
  | iteFalse hs hc hCall =>
    cases hCall with | call hs' he hd hRun =>
    rw [hf,Option.some.injEq] at he
    cases he
    obtain ⟨ready,hTrack,hSpan⟩ := oracleLightOracleOneFill_initialized (r := r) hRun
    exact ⟨ready,.iteFalse hs hc hCond
      (.call hs' (by simp [OracleNativeExpressionReads]) hf hd hTrack),by
        simpa [OracleWalshInitializedRange,oracleLightDenseSpan,Expr.val,frame] using hSpan⟩


private theorem oracleLightDictionaryCoordinate_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (normal : Bool)
    (h : Exec lim P d (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (if normal then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody)
      a b t r ready ∧ oracleLightDenseSpan ready (a.loc 0) 5 := by
  cases normal
  · simp only [Bool.false_eq_true,ite_false,selectorHighOppositeCoordinateBody] at h ⊢
    simpa [selectorHighOppositeCoordinateExprs] using
      (oracleLightArenaEmit_initialized (r := r) h (by decide))
  · simp only [ite_true,selectorHighNormalCoordinateBody] at h ⊢
    simpa [selectorHighNormalCoordinateExprs] using
      (oracleLightArenaEmit_initialized (r := r) h (by decide))

private theorem oracleLightDictionaryFiber_initialized
    {lim : Limits} {P : Program} {d t pCoord : ℕ} {a b : State} {r : Set ℤ}
    (normal : Bool)
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hSources : a.loc 1 ∈ r ∧ a.loc 2 ∈ r ∧ a.loc 3 ∈ r ∧ (normal = true → a.loc 4 ∈ r))
    (h : Exec lim P d (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d
      (if normal then selectorHighNormalFiberBody pCoord else selectorHighOppositeFiberBody pCoord)
      a b t r ready ∧ oracleLightDenseSpan ready (a.loc 0) 5 := by
  rcases hSources with ⟨h1,h2,h3,h4⟩
  cases normal
  · simp only [Bool.false_eq_true,ite_false,selectorHighOppositeFiberBody] at h hc ⊢
    cases h with | call hs he hd hRun =>
    rw [hc,Option.some.injEq] at he
    cases he
    obtain ⟨ready,hTrack,hSpan⟩ :=
      oracleLightDictionaryCoordinate_initialized false (r := r) hRun
    refine ⟨ready,.call hs ?_ hc hd hTrack,?_⟩
    · simp [OracleNativeExpressionReads,Expr.val,h1,h2,h3]
    · simpa [frame,Expr.val] using hSpan
  · simp only [ite_true,selectorHighNormalFiberBody] at h hc ⊢
    cases h with | call hs he hd hRun =>
    rw [hc,Option.some.injEq] at he
    cases he
    obtain ⟨ready,hTrack,hSpan⟩ :=
      oracleLightDictionaryCoordinate_initialized true (r := r) hRun
    refine ⟨ready,.call hs ?_ hc hd hTrack,?_⟩
    · simp [OracleNativeExpressionReads,Expr.val,h1,h2,h3,h4 rfl]
    · simpa [frame,Expr.val] using hSpan


/-- An active row loads the relevant source pointers and source cells.
Opposite coordinates consume only the first three columns. -/
theorem oracleLightHighDictionaryLayerJob_initialized
    {lim : Limits} {P : Program} {d t pFiber pCoord : ℕ}
    {records i dst : ℤ} {μ : ℕ → ℤ} {b : State} {r : Set ℤ}
    (normal : Bool)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hRead : ∀ j : Fin 4, normal = true ∨ j.val < 3 →
      records+5*i+(j.val+1 : ℕ) ∈ r ∧ μ (records+5*i+(j.val+1 : ℕ)).toNat ∈ r)
    (h : Exec lim P d (selectorHighDictionaryLayerJobBody normal pFiber)
      ⟨frame [records,i,dst],μ⟩ b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorHighDictionaryLayerJobBody normal pFiber)
      ⟨frame [records,i,dst],μ⟩ b t r ready ∧ oracleLightDenseSpan ready dst 5 := by
  let ptr (j : ℕ) := M (v 0 +' k 5 *' v 1 +' k j)
  have read (j : ℕ) (hj : records+5*i+j ∈ r) :
      OracleNativeExpressionReads ⟨frame [records,i,dst],μ⟩ r (ptr j) := by
    simpa [ptr,OracleNativeExpressionReads,Expr.val,Op.eval,frame] using hj
  have hVal (j : ℕ) : (ptr j).val ⟨frame [records,i,dst],μ⟩ =
      μ (records+5*i+j).toNat := by simp [ptr,Expr.val,Op.eval,frame]
  have one : records+5*i+1 ∈ r ∧ μ (records+5*i+1).toNat ∈ r :=
    hRead 0 (Or.inr (by decide))
  have two : records+5*i+2 ∈ r ∧ μ (records+5*i+2).toNat ∈ r :=
    hRead 1 (Or.inr (by decide))
  have three : records+5*i+3 ∈ r ∧ μ (records+5*i+3).toNat ∈ r :=
    hRead 2 (Or.inr (by decide))
  cases normal
  · change Exec lim P d (.call pFiber [v 2,ptr 1,ptr 2,ptr 3] 0) _ b t at h
    change ∃ ready, OracleNativeInitializedExec lim P d (.call pFiber [v 2,ptr 1,ptr 2,ptr 3] 0)
      _ b t r ready ∧ oracleLightDenseSpan ready dst 5
    cases h with | call hs he hd hRun =>
    rw [hf,Option.some.injEq] at he
    cases he
    obtain ⟨ready,hTrack,hSpan⟩ :=
      oracleLightDictionaryFiber_initialized false (r := r) hc
        (by simp [frame,hVal,one.2,two.2,three.2]) hRun
    exact ⟨ready,.call hs (by simp [read 1 one.1,read 2 two.1,read 3 three.1,
      OracleNativeExpressionReads]) hf hd hTrack,by simpa [frame,Expr.val] using hSpan⟩
  · have four : records+5*i+4 ∈ r ∧ μ (records+5*i+4).toNat ∈ r :=
      hRead 3 (Or.inl rfl)
    change Exec lim P d (.call pFiber [v 2,ptr 1,ptr 2,ptr 3,ptr 4] 0) _ b t at h
    change ∃ ready, OracleNativeInitializedExec lim P d (.call pFiber [v 2,ptr 1,ptr 2,ptr 3,ptr 4] 0)
      _ b t r ready ∧ oracleLightDenseSpan ready dst 5
    cases h with | call hs he hd hRun =>
    rw [hf,Option.some.injEq] at he
    cases he
    obtain ⟨ready,hTrack,hSpan⟩ :=
      oracleLightDictionaryFiber_initialized true (r := r) hc
        (by simp [frame,hVal,one.2,two.2,three.2,four.2]) hRun
    exact ⟨ready,.call hs (by simp [read 1 one.1,read 2 two.1,read 3 three.1,read 4 four.1,
      OracleNativeExpressionReads]) hf hd hTrack,by simpa [frame,Expr.val] using hSpan⟩


/-- Initialized trace for a whole layer. The per-row frame property keeps
all read-only cells stable across the sweep; active rows alone require
initialized fiber pointers and values. -/
theorem oracleLightHighDictionaryGuardedLayer_initialized
    {lim : Limits} {P : Program} {d t pGuard pJob pFill pFiber pCoord : ℕ}
    {count dst ctx records marks : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (normal : Bool)
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hCtxSep : Apart dst (count*5) ctx 2)
    (hMarkSep : Apart dst (count*5) marks count)
    (hRecSep : Apart dst (count*5) records (5*count))
    (hCtxReady : (ctx : ℤ)+1 ∈ r)
    (hMarkReady : ∀ i < count, ((marks+i : ℕ) : ℤ) ∈ r)
    (hRead : ∀ i < count, μ (marks+i) = 1 →
      (ctx : ℤ) ∈ r ∧
      ∀ j : Fin 4, normal = true ∨ j.val < 3 →
        ((records+5*i+(j.val+1) : ℕ) : ℤ) ∈ r ∧
        μ (records+5*i+(j.val+1)) ∈ r)
    (hFrame : ∀ i < count, ∀ mem : ℕ → ℤ,
      (∀ z, Outside dst (count*5) z → mem z = μ z) →
      ∀ {b : State} {work : ℕ},
        Exec lim P (d+1) (selectorHighDictionaryGuardedJobBody pJob pFill)
          ⟨frame [ctx,i,dst+i*5],mem⟩ b work →
        SameOutside mem b.mem (dst+i*5) 5)
    (h : Exec lim P d (walshDenseSweepBody pGuard) ⟨frame [count,dst,5,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepBody pGuard)
      ⟨frame [count,dst,5,ctx],μ⟩ out t r final ∧
      oracleLightDenseSpan final dst (count*5) := by
  let Inv (mem : ℕ → ℤ) := ∀ z, Outside dst (count*5) z → mem z = μ z
  obtain ⟨final,hTrace,_,hRows⟩ :=
    walshDenseSweep_initialized (ready := r) Inv hg h (by
      intro i mem b work live hi hLt hLive hMem hRun
      have hI : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi
      let j := i.toNat
      have hjCast : (j : ℤ) = i := hI
      have hjLt : j < count := by
        change i < (count : ℤ) at hLt
        omega
      rw [← hjCast] at hRun
      have hCtx : mem ctx = (records : ℤ) :=
        (hMem ctx (by unfold Outside Apart at *; omega)).trans hContext.1
      have hMarks : mem (ctx+1) = (marks : ℤ) :=
        (hMem (ctx+1) (by unfold Outside Apart at *; omega)).trans hContext.2
      have hMark : mem (marks+j) = μ (marks+j) :=
        hMem (marks+j) (by unfold Outside Apart at *; omega)
      have hn : ((dst : ℤ)+j*5) = ((dst+j*5 : ℕ) : ℤ) := by push_cast; ring
      change Exec lim P (d+1) _ ⟨frame [(ctx:ℤ),(j:ℤ),(dst:ℤ)+j*5],mem⟩ b work at hRun
      have hm : mem ((ctx:ℤ)+1).toNat = marks := by simpa using hMarks
      have hr : mem (ctx:ℤ).toNat = records := by simpa using hCtx
      obtain ⟨next,hNext,hSpan⟩ := oracleLightHighDictionaryGuardedJob_initialized
        hj hz hm (hLive (by simpa using hCtxReady))
        (hLive (by exact_mod_cast hMarkReady j hjLt)) hr hRun (by
          intro hA
          have hTrue : μ (marks+j) = 1 := by
            have hA' : mem (marks+j) = 1 := by exact_mod_cast hA
            exact hMark.symm.trans hA'
          obtain ⟨hR,hReads⟩ := hRead j hjLt hTrue
          refine ⟨hLive hR,?_⟩
          intro after spent hExec
          apply oracleLightHighDictionaryLayerJob_initialized normal hf hc _ hExec
          intro col hu
          have hCol := col.isLt
          obtain ⟨hPtr,hSrc⟩ := hReads col hu
          have hEq := hMem (records+5*j+(col.val+1)) (by unfold Outside Apart at *; omega)
          constructor
          · apply hLive
            exact_mod_cast hPtr
          · apply hLive
            have he : ((records : ℤ)+5*(j : ℤ)+(col.val+1 : ℕ)).toNat =
                records+5*j+(col.val+1) := by omega
            rw [he,hEq]
            exact hSrc)
      refine ⟨next,?_,?_,?_⟩
      · rw [← hjCast]
        exact hNext
      · rw [← hjCast]
        exact hSpan
      · intro z hzOut
        have hRun' := hn ▸ hRun
        exact (hFrame j hjLt mem hMem hRun' z (by unfold Outside at *; omega)).trans (hMem z hzOut))
    (fun _ _ => rfl)
  refine ⟨final,hTrace,?_⟩
  intro i hi hEnd
  have hPos : 0 ≤ i / 5 := Int.ediv_nonneg hi (by decide)
  have hRow : i / 5 < (count : ℤ) := (Int.ediv_lt_iff_lt_mul (by decide)).2 hEnd
  have hRead := hRows (i/5) hPos hRow (i%5) (Int.emod_nonneg _ (by decide))
    (Int.emod_lt_of_pos _ (by decide))
  change (dst : ℤ)+i/5*5+i%5 ∈ final at hRead
  convert hRead using 1
  omega


/-- Concrete initialized sweep under the native layer geometry and the
same read-only frame and word-fit hypotheses as the semantic runner. -/
theorem oracleLightHighDictionaryGuardedConcreteLayer_initialized
    {lim : Limits} {P : Program} {d t pGuard pJob pFill pFiber pCoord
      ctx records marks dst count fr : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hDst : dst+count*5 ≤ fr)
    (hCtxSep : Apart dst (count*5) ctx 2) (hMarkSep : Apart dst (count*5) marks count)
    (hRecSep : Apart dst (count*5) records (5*count))
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hActive : ∀ i < count, μ (marks+i) = (if active i then 1 else 0))
    (hRead : ∀ i < count, active i = true → ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside dst (count*5) (address i j) ∧ |μ (address i j)| ≤ B))
    (hCtxReady : (ctx : ℤ)+1 ∈ r)
    (hMarkReady : ∀ i < count, ((marks+i : ℕ) : ℤ) ∈ r)
    (hReady : ∀ i < count, active i = true → (ctx : ℤ) ∈ r ∧
      ∀ j : Fin 4, normal = true ∨ j.val < 3 →
        ((records+5*i+(j.val+1) : ℕ) : ℤ) ∈ r ∧ (address i j : ℤ) ∈ r)
    (h : Exec lim P d (walshDenseSweepBody pGuard) ⟨frame [count,dst,5,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshDenseSweepBody pGuard)
      ⟨frame [count,dst,5,ctx],μ⟩ out t r final ∧
      oracleLightDenseSpan final dst (count*5) := by
  apply oracleLightHighDictionaryGuardedLayer_initialized normal hg hj hz hf hc
    hContext hCtxSep hMarkSep hRecSep hCtxReady hMarkReady _ _ h
  · intro i hi hA
    have ha : active i = true := by
      rw [hActive i hi] at hA
      cases hcA : active i <;> simp [hcA] at hA ⊢
    obtain ⟨hBase,hR⟩ := hReady i hi ha
    refine ⟨hBase,fun j hu => ?_⟩
    rw [(hRead i hi ha j).1]
    exact hR j hu
  · intro i hi mem hKeep after work hRun
    have hm := (hKeep (ctx+1) (by unfold Outside Apart at *; omega)).trans hContext.2
    have hr := (hKeep ctx (by unfold Outside Apart at *; omega)).trans hContext.1
    have ha := (hKeep (marks+i) (by unfold Outside Apart at *; omega)).trans (hActive i hi)
    let value (l : Fin 5) := selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
      (fun j => mem (address i j))
    have hJob (hA : active i = true) : Meets lim P pJob (d+2) [records,i,dst+i*5] mem
        200 (fun _ out => Seg out (dst+i*5) (List.ofFn value) ∧
          SameOutside mem out (dst+i*5) 5) := by
      apply selectorHighDictionaryLayerJob_meets (dst := dst+i*5) (i := i) (records := records) normal (address i) B hj hf hc
        (by omega) (by omega) (by omega) hSpace hFive hWord
      · intro j
        have := j.isLt
        exact (hKeep _ (by unfold Outside Apart at *; omega)).trans (hRead i hi hA j).1
      · intro j hu
        obtain ⟨hFit,hSep,hBound⟩ := (hRead i hi hA j).2 hu
        exact ⟨by omega,by rwa [hKeep _ hSep]⟩
    obtain ⟨code,hCode,reference,spent,hRef,_,_,hFrame⟩ :=
      selectorHighDictionaryGuardedJob_meets (d := d+1) (μ := mem)
        (dst := dst+i*5) (active i) value hg hz (by omega) hSpace hFive
        (by omega) (by omega) (by omega) hm hr (by omega) ha hJob
    rw [hg,Option.some.injEq] at hCode
    subst code
    obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef hRun
    exact hFrame

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The packed stage reads expanded values only on positive map entries.
Expanded and packed ranges both remain initialized after the two calls. -/
theorem oracleLightHighDictionaryPackedLayer_initialized
    {lim : Limits} {P : Program} {d t pLayer pPack : ℕ} {layer : Stmt}
    {count expanded ctx table dst : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (hl : P[pLayer]? = some layer) (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hSep : Apart table count dst count)
    (hMapReady : oracleLightDenseSpan r table count)
    (source : ℤ → ℤ)
    (hSource : ∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → 0 < source i →
      (expanded : ℤ) ≤ source i-1 ∧ source i-1 < (expanded : ℤ)+count*5)
    (hLayer : ∀ {b : State} {work : ℕ},
      Exec lim P (d+1) layer ⟨frame [count,expanded,5,ctx],μ⟩ b work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) layer
        ⟨frame [count,expanded,5,ctx],μ⟩ b work r live ∧
        oracleLightDenseSpan live expanded (count*5) ∧
        ∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → b.mem ((table : ℤ)+i).toNat = source i)
    (h : Exec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t r final ∧
      oracleLightDenseSpan final expanded (count*5) ∧ oracleLightDenseSpan final dst count := by
  unfold selectorHighDictionaryPackedLayerBody at h ⊢
  cases h with | seq hL hP =>
  cases hL with | @call _ _ mid _ _ _ _ _ hsL heL hdL hRunL =>
  rw [hl,Option.some.injEq] at heL
  cases heL
  cases hP with | call hsP heP hdP hRunP =>
  rw [hp,Option.some.injEq] at heP
  cases heP
  have hArgsL : [v 0,v 1,k 5,v 2].map (·.val (⟨frame [count,expanded,ctx,count,table,dst],μ⟩ : State)) =
      [(count : ℤ),expanded,5,ctx] := by simp [Expr.val,frame]
  obtain ⟨live,hTrackL,hExpanded,hMap⟩ := hLayer (hArgsL ▸ hRunL)
  have hArgsP : [v 3,v 4,v 5].map (·.val (⟨Function.update
      (frame [count,expanded,ctx,count,table,dst]) 6 (mid.loc 0),mid.mem⟩ : State)) =
      [(count : ℤ),table,dst] := by simp [Expr.val,frame,Function.update_of_ne]
  have hRunP' := hArgsP ▸ hRunP
  obtain ⟨final,hTrackP,hDst⟩ := oracleLightSelectorPackTileOperand_initialized (r := live) source hRunP'
    (by simp [frame]) (by simp [frame]) (by
      change (table : ℤ)+count ≤ dst ∨ (dst : ℤ)+count ≤ table
      exact_mod_cast hSep)
    (fun i hi hI => hTrackL.keeps (hMapReady i hi hI))
    hMap (by
      intro i hi hI hPos
      obtain ⟨hLo,hHi⟩ := hSource i hi hI hPos
      have hLive := hExpanded (source i-1-expanded) (by omega) (by omega)
      convert hLive using 1
      omega)
  refine ⟨final,.seq (.call hsL (by simp [OracleNativeExpressionReads]) hl hdL (hArgsL.symm ▸ hTrackL))
    (.call hsP (by simp [OracleNativeExpressionReads]) hp hdP (hArgsP.symm ▸ hTrackP)),?_,hDst⟩
  intro i hi hI
  exact hTrackP.keeps (hExpanded i hi hI)


/-- Concrete native guarded evaluation and packing, with no nested
execution or preservation premise. A retained map entry, encoded one
past its source, points into the initialized expanded interval. -/
theorem oracleLightHighDictionaryGuardedPackedLayer_initialized
    {lim : Limits} {P : Program}
    {d t pLayer pPack pGuard pJob pFill pFiber pCoord ctx records marks expanded count fr table dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (hl : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+4 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hExpanded : expanded+count*5 ≤ fr) (hTable : table+count ≤ fr)
    (hCtxSep : Apart expanded (count*5) ctx 2) (hMarkSep : Apart expanded (count*5) marks count)
    (hRecSep : Apart expanded (count*5) records (5*count))
    (hTableSep : Apart expanded (count*5) table count) (hDstSep : Apart table count dst count)
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hActive : ∀ i < count, μ (marks+i) = (if active i then 1 else 0))
    (hRead : ∀ i < count, active i = true → ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside expanded (count*5) (address i j) ∧ |μ (address i j)| ≤ B))
    (hCtxReady : (ctx : ℤ)+1 ∈ r)
    (hMarkReady : ∀ i < count, ((marks+i : ℕ) : ℤ) ∈ r)
    (hReady : ∀ i < count, active i = true → (ctx : ℤ) ∈ r ∧
      ∀ j : Fin 4, normal = true ∨ j.val < 3 →
        ((records+5*i+(j.val+1) : ℕ) : ℤ) ∈ r ∧ (address i j : ℤ) ∈ r)
    (hTableReady : oracleLightDenseSpan r table count)
    (hSource : ∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → 0 < μ ((table : ℤ)+i).toNat →
      (expanded : ℤ) ≤ μ ((table : ℤ)+i).toNat-1 ∧
        μ ((table : ℤ)+i).toNat-1 < (expanded : ℤ)+count*5)
    (h : Exec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t r final ∧
      oracleLightDenseSpan final expanded (count*5) ∧ oracleLightDenseSpan final dst count := by
  apply oracleLightHighDictionaryPackedLayer_initialized hl hp hDstSep hTableReady
    (fun i => μ ((table : ℤ)+i).toNat) hSource _ h
  intro b work hExec
  obtain ⟨live,hTrace,hSpan⟩ := oracleLightHighDictionaryGuardedConcreteLayer_initialized
    normal active address B hg hj hz hf hc (by omega) hSpace hFive hWord
    hFr hCtx hRec hMarks hExpanded hCtxSep hMarkSep hRecSep hContext hActive hRead
    hCtxReady hMarkReady hReady hExec
  refine ⟨live,hTrace,hSpan,?_⟩
  obtain ⟨code,hCode,refState,spent,hRef,_,_,_,hFrame⟩ :=
    selectorHighDictionaryGuardedLayer_meets normal active address B hl hg hj hz hf hc
      (by omega) hSpace hFive hWord hFr hCtx hRec hMarks hExpanded
      hCtxSep hMarkSep hRecSep hContext hActive hRead
  rw [hl,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef hExec
  intro i hi hI
  have hz0 : table ≤ ((table : ℤ)+i).toNat := by omega
  have hz1 : ((table : ℤ)+i).toNat < table+count := by omega
  exact hFrame _ (by omega) (by unfold Apart Outside at *; omega)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

def oracleLightDictionaryPlannedArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24]

/-- Pass all three newly initialized planner spans to the genuine packed
evaluation, preserving any earlier initialized cells. -/
theorem oracleLightHighDictionaryPlannedLayer_initialized
    {lim : Limits} {P : Program} {d t pPlan pPacked : ℕ} {plan packed : Stmt}
    {a b : State} {ready : Set ℤ}
    (hq : P[pPlan]? = some plan) (hp : P[pPacked]? = some packed)
    (h : Exec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked) a b t)
    (hPlan : ∀ {after : State} {work : ℕ},
      Exec lim P (d+1) plan ⟨frame (oracleLightDictionaryPlannedArgs.map (·.val a)),a.mem⟩ after work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) plan
        ⟨frame (oracleLightDictionaryPlannedArgs.map (·.val a)),a.mem⟩ after work ready live ∧
        OracleLightDictionaryPlanSpans live a (a.loc 1))
    (hPacked : ∀ {pre post : State} {work : ℕ} {live : Set ℤ},
      ready ⊆ live → OracleLightDictionaryPlanSpans live a (a.loc 1) →
      Exec lim P (d+1) plan ⟨frame (oracleLightDictionaryPlannedArgs.map (·.val a)),a.mem⟩ pre work →
      ∀ {fuel : ℕ}, Exec lim P (d+1) packed
        ⟨frame [a.loc 1,a.loc 24,a.loc 25,a.loc 1,a.loc 23,a.loc 26],pre.mem⟩ post fuel →
        ∃ final, OracleNativeInitializedExec lim P (d+1) packed
          ⟨frame [a.loc 1,a.loc 24,a.loc 25,a.loc 1,a.loc 23,a.loc 26],pre.mem⟩ post fuel live final ∧
          oracleLightDenseSpan final (a.loc 26) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 26) (a.loc 1) := by
  unfold selectorHighDictionaryPlannedLayerBody at h ⊢
  cases h with | seq hPlanCall hPackedCall =>
  cases hPlanCall with | call hs he hd hRun =>
  rw [hq,Option.some.injEq] at he
  cases he
  obtain ⟨live,hTrace,hSpans⟩ := hPlan hRun
  cases hPackedCall with | call hs' he' hd' hRun' =>
  rw [hp,Option.some.injEq] at he'
  cases he'
  obtain ⟨final,hTrack,hSpan⟩ := hPacked hTrace.keeps hSpans hRun
    (by simpa [Expr.val,Function.update_of_ne] using hRun')
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hq hd hTrace)
    (.call hs' (by simp [OracleNativeExpressionReads]) hp hd'
      (by simpa [Expr.val,Function.update_of_ne] using hTrack)),hSpan⟩


/-- Concrete consumer of the three planner regions. The input contract
supplies their decoded values, but their initialization is derived
from the actual planning trace. -/
theorem oracleLightHighDictionaryConsumePlan_initialized
    {lim : Limits} {P : Program} {d t pLayer pPack pGuard pJob pFill pFiber pCoord
      count expanded ctx table dst records marks fr : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (hl : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+4 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hExpanded : expanded+count*5 ≤ fr) (hTable : table+count ≤ fr)
    (hCtxSep : Apart expanded (count*5) ctx 2) (hMarkSep : Apart expanded (count*5) marks count)
    (hRecSep : Apart expanded (count*5) records (5*count))
    (hTableSep : Apart expanded (count*5) table count) (hDstSep : Apart table count dst count)
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hActive : ∀ i < count, μ (marks+i) = (if active i then 1 else 0))
    (hRead : ∀ i < count, active i = true → ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside expanded (count*5) (address i j) ∧ |μ (address i j)| ≤ B))
    (hContextReady : oracleLightDenseSpan ready ctx 2)
    (hSourceReady : ∀ i < count, active i = true → ∀ j : Fin 4, normal = true ∨ j.val < 3 →
      (address i j : ℤ) ∈ ready)
    (hRecordReady : oracleLightDenseSpan ready records (5*count))
    (hMarkReady : oracleLightDenseSpan ready marks count)
    (hTableReady : oracleLightDenseSpan ready table count)
    (hSource : ∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → 0 < μ ((table : ℤ)+i).toNat →
      (expanded : ℤ) ≤ μ ((table : ℤ)+i).toNat-1 ∧
        μ ((table : ℤ)+i).toNat-1 < (expanded : ℤ)+count*5)
    (h : Exec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPackedLayerBody pLayer pPack)
      ⟨frame [count,expanded,ctx,count,table,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst count := by
  obtain ⟨final,hTrace,_,hDst⟩ := oracleLightHighDictionaryGuardedPackedLayer_initialized normal active
    address B hl hg hj hz hf hc hp hDepth hSpace hFive hWord hFr hCtx hRec hMarks hExpanded hTable
    hCtxSep hMarkSep hRecSep hTableSep hDstSep hContext hActive hRead
    (hContextReady 1 (by decide) (by decide))
    (fun i hi => by exact_mod_cast hMarkReady i (Int.natCast_nonneg _) (by exact_mod_cast hi))
    (by
      intro i hi hA
      refine ⟨by simpa using hContextReady 0 (by decide) (by decide),fun j hj => ?_⟩
      have hJ := j.isLt
      have hIn : (5*(i : ℤ)+(j.val+1 : ℕ)) < 5*(count : ℤ) := by omega
      refine ⟨?_,hSourceReady i hi hA j hj⟩
      have hMem := hRecordReady (5*i+(j.val+1 : ℕ)) (by positivity) hIn
      convert hMem using 1
      push_cast
      ring)
    hTableReady hSource h
  exact ⟨final,hTrace,hDst⟩


/-- Connect the concrete native planner and the guarded evaluator at
their ordinary two-call entry point. The planning pass supplies both
initialization and the semantic values used by the evaluator. -/
theorem oracleLightHighDictionaryPlannedConcreteLayer_initialized
    {lim : Limits} {P : Program}
    {d t planFuel pPlan pPacked pRow pLayer pPack pGuard pJob pFill pFiber pCoord
      n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded mask digits keys
      coord src fiberLimits records outputLimits marks table expanded ctx dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (hq : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hp : P[pPacked]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hl : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hk : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+5 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hExpanded : expanded+count*5 ≤ fr) (hTable : table+count ≤ fr)
    (hCtxSep : Apart expanded (count*5) ctx 2) (hMarkSep : Apart expanded (count*5) marks count)
    (hRecSep : Apart expanded (count*5) records (5*count))
    (hTableSep : Apart expanded (count*5) table count) (hDstSep : Apart table count dst count)
    (hContextReady : oracleLightDenseSpan ready ctx 2)
    (hSourceReady : ∀ i < count, active i = true → ∀ j : Fin 4, normal = true ∨ j.val < 3 →
      (address i j : ℤ) ∈ ready) :
    let args := selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord src fiberLimits records outputLimits marks table expanded
    (∀ {b : State} {work : ℕ},
      Exec lim P (d+1) (selectorHighDictionaryPlanSweepBody pRow) ⟨frame args,μ⟩ b work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) (selectorHighDictionaryPlanSweepBody pRow)
        ⟨frame args,μ⟩ b work ready live ∧ OracleLightDictionaryPlanSpans live ⟨frame args,μ⟩ count) →
    Meets lim P pPlan (d+1) args μ planFuel (fun _ out =>
      (out ctx = (records : ℤ) ∧ out (ctx+1) = (marks : ℤ)) ∧
      (∀ i < count, out (marks+i) = (if active i then 1 else 0)) ∧
      (∀ i < count, active i = true → ∀ j : Fin 4,
        out (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
        (normal = true ∨ j.val < 3 →
          address i j < fr ∧ Outside expanded (count*5) (address i j) ∧ |out (address i j)| ≤ B)) ∧
      (∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → 0 < out ((table : ℤ)+i).toNat →
        (expanded : ℤ) ≤ out ((table : ℤ)+i).toNat-1 ∧
          out ((table : ℤ)+i).toNat-1 < (expanded : ℤ)+count*5)) →
    Exec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked)
      ⟨frame (args++[(ctx : ℤ),dst]),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked)
      ⟨frame (args++[(ctx : ℤ),dst]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst count := by
  intro args hTrack hValues h
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightHighDictionaryPlannedLayer_initialized hq hp h
    (by
      intro after work hExec
      obtain ⟨live,hNative,hSpans⟩ := hTrack (by
        simpa [oracleLightDictionaryPlannedArgs,args,selectorHighDictionaryPlanRowArgs,frame,Expr.val] using hExec)
      exact ⟨live,by
        simpa [oracleLightDictionaryPlannedArgs,args,selectorHighDictionaryPlanRowArgs,frame,Expr.val] using hNative,
        by simpa [OracleLightDictionaryPlanSpans,args,selectorHighDictionaryPlanRowArgs,frame] using hSpans⟩)
    (by
      intro pre post work live hKeep hSpans hExec fuel hRun
      obtain ⟨code,hCode,reference,spent,hRef,_,hPost⟩ := hValues
      rw [hq,Option.some.injEq] at hCode
      subst code
      obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef (by
        simpa [oracleLightDictionaryPlannedArgs,args,selectorHighDictionaryPlanRowArgs,frame,Expr.val] using hExec)
      obtain ⟨hContext,hActive,hRead,hSource⟩ := hPost
      obtain ⟨hRecordReady,hMarkReady,hTableReady⟩ := hSpans
      have hReady : oracleLightDenseSpan live ctx 2 := fun i hi hEnd => hKeep (hContextReady i hi hEnd)
      obtain ⟨final,hTrace,hDst⟩ := oracleLightHighDictionaryConsumePlan_initialized normal active address B hl hg hj
        hz hf hc hk (by omega) hSpace hFive hWord hFr hCtx hRec hMarks hExpanded hTable hCtxSep hMarkSep hRecSep
        hTableSep hDstSep hContext hActive hRead hReady
        (fun i hi hA j hJ => hKeep (hSourceReady i hi hA j hJ))
        (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hRecordReady)
        (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hMarkReady)
        (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hTableReady) hSource
        (by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hRun)
      exact ⟨final,by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hTrace,
        by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hDst⟩)
  exact ⟨final,hTrack,by simpa [args,selectorHighDictionaryPlanRowArgs,frame] using hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

open Classical in
/-- Adapt canonical planner values to the packed evaluator's read and
range contract. The tag at a retained rank selects one of five generated
cells, so every positive pack pointer lies in the expanded region. -/
theorem selectorHighCappedDictionaryPlan_readerFacts {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d pPlan ctx marks records maps src expanded fr fuel : ℕ}
    {μ : ℕ → ℤ} {args : List ℤ}
    (normal : Bool) (B : ℤ) (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (keep : ℕ → Prop)
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hKeepCtx : keep ctx ∧ keep (ctx+1)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    let source := fun word j => src+(ranking (selectorHighDictionaryOrdinaryKey word coord j)).val
    let on := fun i => if h : i < count then decide (active (ranking.symm ⟨i,h⟩)) else false
    let address := fun i j => if h : i < count then source (ranking.symm ⟨i,h⟩) j else 0
    src+count ≤ fr → Apart expanded (count*5) src count →
    (∀ i < count, keep (src+i) ∧ |μ (src+i)| ≤ B) →
    Meets lim P pPlan d args μ fuel (fun _ out =>
        (∀ i : Fin count, ∀ j : Fin 4, out (records+5*i.val+(j.val+1)) = (source (ranking.symm i) j : ℤ)) ∧
        (∀ i : Fin count, out (marks+i.val) = (if active (ranking.symm i) then 1 else 0) ∧
          out (maps+i.val) = (if retained (ranking.symm i) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm i) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm i).val coord)+1 else 0)) ∧
        ∀ x, keep x → out x = μ x) →
    Meets lim P pPlan d args μ fuel (fun _ out =>
      (out ctx = (records : ℤ) ∧ out (ctx+1) = (marks : ℤ)) ∧
      (∀ i < count, out (marks+i) = (if on i then 1 else 0)) ∧
      (∀ i < count, on i = true → ∀ j : Fin 4,
        out (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
        (normal = true ∨ j.val < 3 →
          address i j < fr ∧ Outside expanded (count*5) (address i j) ∧ |out (address i j)| ≤ B)) ∧
      (∀ i : ℤ, 0 ≤ i → i < (count : ℤ) → 0 < out ((maps : ℤ)+i).toNat →
        (expanded : ℤ) ≤ out ((maps : ℤ)+i).toNat-1 ∧
          out ((maps : ℤ)+i).toNat-1 < (expanded : ℤ)+count*5)) := by
  intro count ranking hFiberRadix active retained source on address hSrc hApart hInput h
  refine h.mono le_rfl ?_
  rintro ret out ⟨hRecords,hMarksMaps,hKeep⟩
  refine ⟨⟨(hKeep _ hKeepCtx.1).trans hContext.1,(hKeep _ hKeepCtx.2).trans hContext.2⟩,?_,?_,?_⟩
  · intro i hi
    simpa only [on,dif_pos hi,decide_eq_true_eq] using (hMarksMaps ⟨i,hi⟩).1
  · intro i hi _ j
    refine ⟨by simpa only [address,dif_pos hi] using hRecords ⟨i,hi⟩ j,?_⟩
    intro _
    let k := ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨i,hi⟩) coord j)
    have hk := k.isLt
    have hEq : address i j = src+k.val := by simp only [address,dif_pos hi,source,k]
    rw [hEq,hKeep _ (hInput k.val hk).1]
    exact ⟨by omega,by unfold Apart Outside at *; omega,(hInput k.val hk).2⟩
  · intro i hi hI hPos
    let k := i.toNat
    have hk : k < count := by dsimp [k]; omega
    have hAddr : ((maps : ℤ)+i).toNat = maps+k := by dsimp [k]; omega
    rw [hAddr,(hMarksMaps ⟨k,hk⟩).2]
    rw [hAddr,(hMarksMaps ⟨k,hk⟩).2] at hPos
    by_cases hWant : retained (ranking.symm ⟨k,hk⟩)
    · rw [if_pos hWant]
      clear hPos
      let rank := ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨k,hk⟩) coord)
      have hRank : (rank.val : ℤ) < count := by exact_mod_cast rank.isLt
      have hR0 : (0 : ℤ) ≤ rank.val := by positivity
      have hDigit := selectorHighDictionaryLetter_code_bounds ((ranking.symm ⟨k,hk⟩).val coord)
      change (expanded : ℤ) ≤ expanded+5*(rank.val : ℤ)+
        selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)+1-1 ∧
        (expanded : ℤ)+5*(rank.val : ℤ)+selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)
          +1-1 < expanded+(count : ℤ)*5
      omega
    · rw [if_neg hWant] at hPos
      omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxHeartbeats 3000000 in
open Classical in
theorem oracleLightHighCappedDictionaryPlannedLayer_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pPlan pPacked pLayer pTilePack pGuard pJob pFill pFiber pCoord pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded ctx dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (normal : Bool) (B : ℤ)
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hPacked : P[pPacked]? = some (selectorHighDictionaryPackedLayerBody pLayer pTilePack))
    (hLayer : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hGuard : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hJob : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hFiber : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hCoordCode : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hPackCode : P[pTilePack]? = some selectorPackTileOperandBody)
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+9 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits marks maps expanded
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let keep := selectorHighDictionaryPlanFrame scratch rows marks maps count
    (hB : 3*B ≤ lim.word) → ctx+2 ≤ fr → (keep ctx ∧ keep (ctx+1)) →
    (μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) →
    expanded+count*5 ≤ fr → src+count ≤ fr →
    Apart expanded (count*5) ctx 2 → Apart expanded (count*5) marks count →
    Apart expanded (count*5) rows (5*count) → Apart expanded (count*5) src count →
    Apart expanded (count*5) maps count → Apart maps count dst count →
    (∀ i < count, keep (src+i) ∧ |μ (src+i)| ≤ B) →
    oracleLightDenseSpan ready ctx 2 → oracleLightDenseSpan ready src count →
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    oracleLightDenseSpan ready (fiberLimits : ℤ) n → oracleLightDenseSpan ready (outputLimits : ℤ) n →
    Exec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked)
      ⟨frame (args++[(ctx : ℤ),dst]),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryPlannedLayerBody pPlan pPacked)
      ⟨frame (args++[(ctx : ℤ),dst]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst count := by
  intro count blocks ranking args scratch keep hB hCtx hCtxKeep hContext hExp hSrcFit
    hExpCtx hExpMark hExpRows hExpSrc hExpMaps hMapDst hInput hCtxReady hSrcReady
    hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect hKeysFit hOffReady hSearchReady hPowReady
    h2Ready h4Ready hFiberReady hOutputReady h
  have hSpace := hRadix4.space
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hSem := selectorHighCappedDictionaryPlanSweep_meets (d := d+1) sites cap coord processed radix hRadix
    hPlan hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq
    hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
    (by omega) hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4
    hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
    hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask
    hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap
    hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff
    hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hSrc hFLFit hOLFit
    hFL hOL hOffsets hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect hKeysFit
  have hFacts := selectorHighCappedDictionaryPlan_readerFacts
    (lim := lim) (P := P) (d := d+1) (pPlan := pPlan) (args := args)
    (marks := marks) (maps := maps) (expanded := expanded) (src := src)
    (fuel := count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20)
    normal B sites cap coord processed radix hRadix keep hContext hCtxKeep hSrcFit hExpSrc hInput (by
      refine hSem.mono le_rfl ?_
      rintro _ mem ⟨hRecords,hMarksMaps,hKeep⟩
      refine ⟨hRecords,?_,hKeep⟩
      intro j
      obtain ⟨hm',hp'⟩ := hMarksMaps j
      constructor
      · split
        · rename_i h
          exact hm'.trans (if_pos h)
        · rename_i h
          exact hm'.trans (if_neg h)
      · split
        · rename_i h
          exact hp'.trans (if_pos h)
        · rename_i h
          exact hp'.trans (if_neg h))
  apply oracleLightHighDictionaryPlannedConcreteLayer_initialized normal _ _ B hPlan hPacked hLayer hGuard
    hJob hFill hFiber hCoordCode hPackCode (by omega) hSpace (by omega) hB hFr hCtx hDst hMarks hExp hMaps
    hExpCtx hExpMark hExpRows hExpMaps hMapDst hCtxReady _ _ hFacts h
  · intro i hi _ j _
    let rank := ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨i,hi⟩) coord j)
    have hCell := hSrcReady rank.val (Int.natCast_nonneg _) (by exact_mod_cast rank.isLt)
    simpa only [dif_pos hi,Nat.cast_add,rank] using hCell
  · intro after work hExec
    obtain ⟨live,hNative,hSpans,_⟩ := oracleLightHighCappedDictionaryPlanSweep_initialized (d := d+1)
      sites cap coord processed radix hRadix hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs
      hd hDecode hDigit hDiv hm hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack
      hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4
      hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit
      hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4
      hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4
      hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff
      hLabelTapeOff hSlotOff hSrc hFLFit hOLFit hFL hOL hOffsets hMarks hMaps hExpanded hRM hRP hMP
      hScratch hProtect hKeysFit hOffReady hSearchReady hPowReady h2Ready h4Ready hFiberReady hOutputReady hExec
    exact ⟨live,hNative,hSpans⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def limitDigitWrite (first second : ℕ) : Stmt :=
  .ite (v 5 <' v 2) (.store (v 0 +' v 5) (k 5))
    (.ite (v 5 =' v 2) (.store (v 0 +' v 5) (v 4))
      (.ite (v 5 <' v 3) (.store (v 0 +' v 5) (k first))
        (.store (v 0 +' v 5) (k second))))

private def limitDigitLoop (first second : ℕ) : Stmt :=
  .while (v 5 <' v 1) (.seq (limitDigitWrite first second) (.set 5 (v 5 +' k 1)))

private theorem limitDigitWrite_effect
    {lim : Limits} {P : Program} {d t first second : ℕ}
    {a b : State} {live after : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq (limitDigitWrite first second) (.set 5 (v 5 +' k 1))) a b t live after) :
    after = insert (a.loc 0+a.loc 5) live ∧
      b.loc 0 = a.loc 0 ∧ b.loc 1 = a.loc 1 ∧ b.loc 5 = a.loc 5+1 := by
  unfold limitDigitWrite at h
  cases h with | seq hWrite hInc =>
  cases hInc
  cases hWrite with
  | iteTrue _ _ _ hStore =>
    cases hStore
    simp [Expr.val,Op.eval,Function.update_of_ne]
  | iteFalse _ _ _ hElse =>
    cases hElse with
    | iteTrue _ _ _ hStore =>
      cases hStore
      simp [Expr.val,Op.eval,Function.update_of_ne]
    | iteFalse _ _ _ hElse =>
      cases hElse with
      | iteTrue _ _ _ hStore =>
        cases hStore
        simp [Expr.val,Op.eval,Function.update_of_ne]
      | iteFalse _ _ _ hStore =>
        cases hStore
        simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem limitDigitLoop_effect
    {lim : Limits} {P : Program} {d t first second : ℕ} {s : Stmt} {a b : State}
    {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s a b t r r')
    (hCode : s = limitDigitLoop first second) :
    ∀ i : ℤ, a.loc 5 ≤ i → i < a.loc 1 → a.loc 0+i ∈ r' := by
  unfold limitDigitLoop at hCode
  induction h with
  | whileFalse _ hStop =>
    cases hCode
    change ¬ _ < _ at hStop
    intro i hi he
    exact (hStop (lt_of_le_of_lt hi he)).elim
  | @whileTrue _ a mid _ _ _ _ _ _ _ _ _ _ _ hStep hTail _ ihTail =>
    cases hCode
    obtain ⟨hReady,hBase,hCount,hInc⟩ := limitDigitWrite_effect hStep
    intro i hi hEnd
    by_cases he : i = a.loc 5
    · subst i
      exact hTail.keeps (hReady.symm ▸ Set.mem_insert _ _)
    · rw [← hBase]
      exact ihTail rfl i (by omega) (by omega)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem selectorHighDictionaryLimitRowWithRadices_initialized
    {lim : Limits} {P : Program} {d t first second : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d (selectorHighDictionaryLimitRowWithRadicesBody first second) a b t) :
    ∃ r', OracleNativeInitializedExec lim P d
      (selectorHighDictionaryLimitRowWithRadicesBody first second) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0) (a.loc 1) := by
  obtain ⟨r',h'⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) h (by simp) (by rfl) r
  refine ⟨r',h',?_⟩
  change OracleNativeInitializedExec lim P d
    (.seq (.seq (.set 5 (k 0)) (limitDigitLoop first second)) (.set 0 (k 0))) a b t r r' at h'
  cases h' with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit
  cases hOut
  intro i hi hEnd
  simpa [Expr.val,Function.update_of_ne] using
    limitDigitLoop_effect hLoop rfl i (by simpa [Expr.val]) (by simpa [Function.update_of_ne])

private def limitSlabArgs : List Expr := [v 0 +' v 1 *' v 4,v 1,v 4,v 2,v 3]

private def limitSlabLoop (pRow : ℕ) : Stmt :=
  .while (v 4 <' v 1) (.seq (.call pRow limitSlabArgs 5) (.set 4 (v 4 +' k 1)))

private theorem limitSlabLoop_initialized
    {lim : Limits} {P : Program} {d t pRow first second : ℕ} {s : Stmt}
    {a b : State} {ready : Set ℤ}
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (h : Exec lim P d s a b t) (hs : s = limitSlabLoop pRow) :
    ∃ after, OracleNativeInitializedExec lim P d s a b t ready after ∧
      ∀ i : ℤ, a.loc 4 ≤ i → i < a.loc 1 →
        oracleLightDenseSpan after (a.loc 0+a.loc 1*i) (a.loc 1) := by
  unfold limitSlabLoop at hs
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hs
    refine ⟨ready,.whileFalse hSafe hStop ⟨trivial,trivial⟩,?_⟩
    change ¬ _ < _ at hStop
    intro i hi hend
    exact (hStop (lt_of_le_of_lt hi hend)).elim
  | @whileTrue _ a mid _ _ _ _ _ hSafe hOn hStep hTail _ ihTail =>
    cases hs
    cases hStep with | seq hCall hInc =>
    cases hCall with | @call _ _ called _ _ _ _ _ hArgs hLookup hDepth hRun =>
    rw [hRow,Option.some.injEq] at hLookup
    subst_vars
    obtain ⟨after,hRow',hSpan⟩ := selectorHighDictionaryLimitRowWithRadices_initialized (r := ready) hRun
    have hCall' := OracleNativeInitializedExec.call (x := 5) (r := ready) hArgs
      (by simp [limitSlabArgs,OracleNativeExpressionReads]) hRow hDepth hRow'
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail',hRows⟩ := ihTail (ready := after) rfl
    refine ⟨final,.whileTrue hSafe hOn ⟨trivial,trivial⟩
      (.seq hCall' (.set hIncSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro i hi he j hj hEnd
    by_cases hEq : i = a.loc 4
    · subst i
      apply hTail'.keeps
      simpa [limitSlabArgs,Expr.val,Op.eval,frame] using hSpan j hj (by simpa [limitSlabArgs,Expr.val,frame] using hEnd)
    · have hNext : a.loc 4+1 ≤ i := by omega
      have hOther := hRows i (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hNext)
        (by simpa [Expr.val,Op.eval,Function.update_of_ne] using he)
        j hj (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hEnd)
      simpa [Expr.val,Op.eval,Function.update_of_ne] using hOther
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hs

theorem selectorHighDictionaryLimitSlabWithRadices_initialized
    {lim : Limits} {P : Program} {d t pRow first second : ℕ}
    {a b : State} {ready : Set ℤ}
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (h : Exec lim P d (selectorHighDictionaryLimitSlabBody pRow) a b t) :
    ∃ after, OracleNativeInitializedExec lim P d
      (selectorHighDictionaryLimitSlabBody pRow) a b t ready after ∧
      ∀ i : ℤ, 0 ≤ i → i < a.loc 1 →
        oracleLightDenseSpan after (a.loc 0+a.loc 1*i) (a.loc 1) := by
  change Exec lim P d (.seq (.seq (.set 4 (k 0)) (limitSlabLoop pRow)) (.set 0 (k 0))) a b t at h
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit
  cases hOut
  obtain ⟨after,hLoop',hRows⟩ := limitSlabLoop_initialized (ready := ready) hRow hLoop rfl
  refine ⟨after,.seq (.seq (.set ‹_› trivial) hLoop') (.set ‹_› trivial),?_⟩
  simpa [Expr.val,Function.update_of_ne] using hRows

private theorem limitSlab_full_span {live : Set ℤ} {base : ℤ} {n : ℕ}
    (h : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) →
      oracleLightDenseSpan live (base+(n : ℤ)*i) n) :
    oracleLightDenseSpan live base (n*n : ℕ) := by
  intro x hx hEnd
  have hEndN : x.toNat < n*n := by omega
  have hn : 0 < n := by by_contra! hn; simp [show n = 0 by omega] at hEndN
  let i := x.toNat/n
  let j := x.toNat%n
  have hi : i < n := (Nat.div_lt_iff_lt_mul hn).mpr hEndN
  have hj : j < n := Nat.mod_lt _ hn
  have hEq : x = (n : ℤ)*i+j := by
    have hh : n*i+j = x.toNat := by
      dsimp [i,j]
      rw [Nat.add_comm,Nat.mod_add_div]
    rw [← Nat.cast_mul,← Nat.cast_add,hh,Int.toNat_of_nonneg hx]
  have hAt := h (i : ℤ) (by positivity) (by exact_mod_cast hi) (j : ℤ) (by positivity) (by exact_mod_cast hj)
  rw [hEq,← add_assoc]
  exact hAt

theorem selectorHighDictionaryLimitTablesWithRadices_initialized
    {lim : Limits} {P : Program} {d t pSlab pRow first second n : ℕ}
    {a b : State} {ready : Set ℤ}
    (hSlab : P[pSlab]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hn : a.loc 2 = (n : ℤ))
    (h : Exec lim P d (selectorHighDictionaryLimitTablesBody pSlab) a b t) :
    ∃ after, OracleNativeInitializedExec lim P d
      (selectorHighDictionaryLimitTablesBody pSlab) a b t ready after ∧
      oracleLightDenseSpan after (a.loc 0) (n*n : ℕ) ∧
      oracleLightDenseSpan after (a.loc 1) (n*n : ℕ) := by
  unfold selectorHighDictionaryLimitTablesBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ f _ _ _ _ _ hSafeF hLookupF hDepthF hRunF =>
  rw [hSlab,Option.some.injEq] at hLookupF
  subst_vars
  obtain ⟨live,hFirst',hF⟩ := selectorHighDictionaryLimitSlabWithRadices_initialized (ready := ready) hRow hRunF
  cases hSecond with | @call _ _ o _ _ _ _ _ hSafeO hLookupO hDepthO hRunO =>
  rw [hSlab,Option.some.injEq] at hLookupO
  subst_vars
  obtain ⟨after,hSecond',hO⟩ := selectorHighDictionaryLimitSlabWithRadices_initialized (ready := live) hRow hRunO
  refine ⟨after,.seq (.call hSafeF (by simp [OracleNativeExpressionReads]) hSlab hDepthF hFirst')
    (.call hSafeO (by simp [OracleNativeExpressionReads]) hSlab hDepthO hSecond'),?_,?_⟩
  · intro i hi he
    apply hSecond'.keeps
    have hFull : oracleLightDenseSpan live (a.loc 0) (n*n : ℕ) := by
      apply limitSlab_full_span
      simpa [Expr.val,frame,hn] using hF
    exact hFull i hi he
  · apply limitSlab_full_span
    simpa [Expr.val,frame,Function.update_of_ne,hn] using hO

theorem selectorHighDictionaryOrientedLimitTables_initialized
    {lim : Limits} {P : Program}
    {d t pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow n : ℕ}
    {a b : State} {ready : Set ℤ}
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hn : a.loc 2 = (n : ℤ))
    (h : Exec lim P d (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite) a b t) :
    ∃ after, OracleNativeInitializedExec lim P d
      (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite) a b t ready after ∧
      oracleLightDenseSpan after (a.loc 0) (n*n : ℕ) ∧
      oracleLightDenseSpan after (a.loc 1) (n*n : ℕ) := by
  unfold selectorHighDictionaryOrientedLimitTablesBody at h ⊢
  cases h with
  | iteTrue hSafe hTrue hCall =>
    cases hCall with | @call _ _ out _ _ _ _ _ hArgs hLookup hDepth hRun =>
    rw [hNormal,Option.some.injEq] at hLookup
    subst_vars
    obtain ⟨after,h',hF,hO⟩ := selectorHighDictionaryLimitTablesWithRadices_initialized
      (ready := ready) hNormalSlab hNormalRow (by simpa [Expr.val,frame] using hn) hRun
    exact ⟨after,.iteTrue hSafe hTrue ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hNormal hDepth h'),
      by simpa [Expr.val,frame] using hF,by simpa [Expr.val,frame] using hO⟩
  | iteFalse hSafe hFalse hCall =>
    cases hCall with | @call _ _ out _ _ _ _ _ hArgs hLookup hDepth hRun =>
    rw [hOpposite,Option.some.injEq] at hLookup
    subst_vars
    obtain ⟨after,h',hF,hO⟩ := selectorHighDictionaryLimitTablesWithRadices_initialized
      (ready := ready) hOppositeSlab hOppositeRow (by simpa [Expr.val,frame] using hn) hRun
    exact ⟨after,.iteFalse hSafe hFalse ⟨trivial,trivial⟩
      (.call hArgs (by simp [OracleNativeExpressionReads]) hOpposite hDepth h'),
      by simpa [Expr.val,frame] using hF,by simpa [Expr.val,frame] using hO⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def oracleLightHighDictionaryScheduleStep (pFirst pSecond : ℕ) : Stmt :=
  .ite (v 26 <' v 25)
    (.call pFirst selectorHighDictionaryScheduleStageArgs 27)
    (.call pSecond selectorHighDictionaryScheduleStageArgs 27)

/-- The coordinate loop makes every completed layer available to
the next call. The first call reads the already initialized raw layer. -/
theorem oracleLightHighDictionarySchedule_indexed_initialized
    {lim : Limits} {P : Program} {d t pFirst pSecond : ℕ} {first second : Stmt}
    {a b : State} {ready : Set ℤ}
    (inv : ℤ → (ℕ → ℤ) → Prop)
    (hf : P[pFirst]? = some first) (hs : P[pSecond]? = some second)
    (h : Exec lim P d (selectorHighDictionaryScheduleBody pFirst pSecond) a b t)
    (hInv : inv 0 a.mem) (hCount : 0 ≤ a.loc 1) (hn : 0 ≤ a.loc 0)
    (hInitial : oracleLightDenseSpan ready (a.loc 17) (a.loc 1))
    (hStage : ∀ {before after t live} (choose : Bool),
      inv (before.loc 26) before.mem → ready ⊆ live →
      0 ≤ before.loc 26 → before.loc 26 < a.loc 0 →
      (∀ i ≠ 26, i ≠ 27 → before.loc i = a.loc i) →
      (choose = true ↔ before.loc 26 < a.loc 25) →
      oracleLightDenseSpan live (a.loc 17+a.loc 1*before.loc 26) (a.loc 1) →
      Exec lim P (d+1) (if choose then first else second)
        ⟨frame (selectorHighDictionaryScheduleStageArgs.map (·.val before)),before.mem⟩ after t →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (if choose then first else second)
        ⟨frame (selectorHighDictionaryScheduleStageArgs.map (·.val before)),before.mem⟩ after t live final ∧
        oracleLightDenseSpan final (a.loc 17+a.loc 1*(before.loc 26+1)) (a.loc 1) ∧ inv (before.loc 26+1) after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryScheduleBody pFirst pSecond)
      a b t ready final ∧
      oracleLightDenseSpan final (a.loc 17) (a.loc 1*(a.loc 0+1)) ∧ inv (b.loc 26) b.mem := by
  change Exec lim P d
    (.for 26 (v 0) (oracleLightHighDictionaryScheduleStep pFirst pSecond) ;; .set 0 (k 0)) a b t at h
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let stable (s : State) := inv (s.loc 26) s.mem ∧ ∀ i ≠ 26, i ≠ 27 → s.loc i = a.loc i
  have hWorker : ∀ {u v fuel live}, stable u → ready ⊆ live → 0 ≤ u.loc 26 → u.loc 26 < a.loc 0 →
      u.loc 0 = a.loc 0 →
      oracleLightDenseSpan live (a.loc 17+a.loc 1) (a.loc 1*u.loc 26) →
      Exec lim P d (oracleLightHighDictionaryScheduleStep pFirst pSecond) u v fuel →
      ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighDictionaryScheduleStep pFirst pSecond)
        u v fuel live final ∧
        oracleLightDenseSpan final ((a.loc 17+a.loc 1)+a.loc 1*u.loc 26) (a.loc 1) ∧
        v.loc 26 = u.loc 26 ∧ (Function.update v.loc 26 (u.loc 26+1)) 0 = a.loc 0 ∧
        stable {v with loc := Function.update v.loc 26 (u.loc 26+1)} := by
    intro u v fuel live hU hIncl hLo hHi hLim hPrefix hJob
    have hSrc : oracleLightDenseSpan live (a.loc 17+a.loc 1*u.loc 26) (a.loc 1) := by
      intro j hj hj'
      by_cases hZero : u.loc 26 = 0
      · simpa only [hZero,mul_zero,add_zero] using hIncl (hInitial j hj hj')
      · have hOne : 1 ≤ u.loc 26 := by omega
        have hMul : a.loc 1 ≤ a.loc 1*u.loc 26 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hCount
        convert hPrefix (a.loc 1*u.loc 26-a.loc 1+j) (by omega) (by omega) using 1
        ring
    have hInvoke (choose : Bool) (hChoice : choose = true ↔ u.loc 26 < a.loc 25)
        {ret : State} {work : ℕ}
        (hRun : Exec lim P (d+1) (if choose then first else second)
          ⟨frame (selectorHighDictionaryScheduleStageArgs.map (·.val u)),u.mem⟩ ret work) :
        ∃ final, OracleNativeInitializedExec lim P (d+1) (if choose then first else second)
          ⟨frame (selectorHighDictionaryScheduleStageArgs.map (·.val u)),u.mem⟩ ret work live final ∧
          oracleLightDenseSpan final ((a.loc 17+a.loc 1)+a.loc 1*u.loc 26) (a.loc 1) ∧
          u.loc 26 = u.loc 26 ∧
          (Function.update (Function.update u.loc 27 (ret.loc 0)) 26 (u.loc 26+1)) 0 = a.loc 0 ∧
          stable ⟨Function.update (Function.update u.loc 27 (ret.loc 0)) 26 (u.loc 26+1),ret.mem⟩ := by
      obtain ⟨final,hTrace,hSpan,hInv'⟩ := hStage choose hU.1 hIncl hLo hHi hU.2 hChoice hSrc hRun
      refine ⟨final,hTrace,?_,rfl,?_,?_,?_⟩
      · convert hSpan using 1
        ring
      · simpa using hLim
      · simpa using hInv'
      · intro j hj hj'
        simp only [Function.update_of_ne hj,Function.update_of_ne hj',hU.2 j hj hj']
    unfold oracleLightHighDictionaryScheduleStep at hJob ⊢
    have hCut : u.loc 25 = a.loc 25 := hU.2 25 (by decide) (by decide)
    have hArgs : ∀ e ∈ selectorHighDictionaryScheduleStageArgs, OracleNativeExpressionReads u live e := by
      simp [selectorHighDictionaryScheduleStageArgs,OracleNativeExpressionReads]
    cases hJob with
    | iteTrue hSafe hYes hCall =>
      cases hCall with | call hCallSafe hCode hDepth hRun =>
      rw [hf,Option.some.injEq] at hCode
      cases hCode
      have hLt : u.loc 26 < a.loc 25 := by simpa [Cond.Holds,Expr.val,hCut] using hYes
      obtain ⟨final,hTrack,hSpan,_,hLim',hInv'⟩ :=
        hInvoke true (by simp [hLt]) (by simpa only [ite_true] using hRun)
      exact ⟨final,.iteTrue hSafe hYes ⟨trivial,trivial⟩
        (.call hCallSafe hArgs hf hDepth hTrack),hSpan,by simp,hLim',hInv'⟩
    | iteFalse hSafe hNo hCall =>
      cases hCall with | call hCallSafe hCode hDepth hRun =>
      rw [hs,Option.some.injEq] at hCode
      cases hCode
      have hN : ¬ u.loc 26 < a.loc 25 := by simpa [Cond.Holds,Expr.val,hCut] using hNo
      obtain ⟨final,hTrack,hSpan,_,hLim',hInv'⟩ :=
        hInvoke false (by simp [hN]) (by simpa only [Bool.false_eq_true,ite_false] using hRun)
      exact ⟨final,.iteFalse hSafe hNo ⟨trivial,trivial⟩
        (.call hCallSafe hArgs hs hDepth hTrack),hSpan,by simp,hLim',hInv'⟩
  obtain ⟨final,hLoop',hAll,hAfter⟩ := oracleLightDenseCountedLoop_initialized stable hLoop rfl
    (base := a.loc 17+a.loc 1) (width := a.loc 1) (count := a.loc 0)
    hCount ⟨by simpa using hInv,fun i h26 _ => by simp only [Function.update_of_ne h26]⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega) hWorker
  have hTrack := OracleNativeInitializedExec.seq
    (.seq (.set (x := 26) hZero trivial) hLoop') (.set (x := 0) hRet trivial)
  refine ⟨final,hTrack,?_,by simpa using hAfter.1⟩
  intro j hj hEnd
  rw [mul_add,mul_one] at hEnd
  by_cases hRaw : j < a.loc 1
  · exact hTrack.keeps (hInitial j hj hRaw)
  · convert hAll (j-a.loc 1) (by omega) (by omega) using 1
    ring


def dictionaryPreparedRunArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25]

/-- The first call creates both ready limit spans and supplies their
exact values to the actual dictionary schedule call. -/
theorem oracleLightHighPreparedDictionarySchedule_initialized
    {lim : Limits} {P : Program}
    {d t pLimit pRun pFirst pSecond pNormal pOpposite pSlabNormal pSlabOpposite
      pNormalRow pOppositeRow fibers outputs n cut : ℕ}
    {a b : State} {ready : Set ℤ}
    (orientation : Bool)
    (hLimit : P[pLimit]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hCode : P[pRun]? = some (selectorHighDictionaryScheduleBody pFirst pSecond))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hSlabNormal : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hSlabOpposite : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hn : a.loc 0 = (n : ℤ)) (hf : a.loc 18 = (fibers : ℤ)) (ho : a.loc 20 = (outputs : ℤ))
    (hc : a.loc 25 = (cut : ℤ)) (hOrient : a.loc 26 = (orientation.toNat : ℤ))
    (hDepth : d+3 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n)) (hCut : cut ≤ n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (h : Exec lim P d (selectorHighPreparedDictionaryScheduleBody pLimit pRun) a b t)
    (hRun : ∀ {stage out fuel live},
      (∀ j < n, ∀ i < n,
        stage.mem (fibers+n*j+i) =
          (selectorHighDictionaryOrientedDigitLimit orientation cut 1 j i : ℤ)) →
      (∀ j < n, ∀ i < n,
        stage.mem (outputs+n*j+i) =
          (selectorHighDictionaryOrientedDigitLimit orientation cut 5 j i : ℤ)) →
      SameOutside2 a.mem stage.mem fibers (n*n) outputs (n*n) →
      ready ⊆ live → oracleLightDenseSpan live fibers (n*n : ℕ) →
      oracleLightDenseSpan live outputs (n*n : ℕ) →
      (∀ i ≠ 27, stage.loc i = a.loc i) →
      Exec lim P (d+1) (selectorHighDictionaryScheduleBody pFirst pSecond)
        ⟨frame (dictionaryPreparedRunArgs.map (·.val stage)),stage.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorHighDictionaryScheduleBody pFirst pSecond)
        ⟨frame (dictionaryPreparedRunArgs.map (·.val stage)),stage.mem⟩ out fuel live final ∧
        oracleLightDenseSpan final (a.loc 17) (a.loc 1*(a.loc 0+1))) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighPreparedDictionaryScheduleBody pLimit pRun)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 17) (a.loc 1*(a.loc 0+1)) := by
  unfold selectorHighPreparedDictionaryScheduleBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hSem := selectorHighDictionaryOrientedLimitTables_meets (μ := a.mem) (d := d+1)
    orientation hLimit hNormal hOpposite hSlabNormal hSlabOpposite hNormalRow hOppositeRow
    (by omega) hFibers hOutputs hApart hCut hSpace hFive
  have hValues := oracleLightNativeCall_post (by
    simpa [Expr.val,hf,ho,hn,hc,hOrient] using hSem) hFirst
  cases hFirst with | call hSafe hLookup hDepth' hExec =>
  rw [hLimit,Option.some.injEq] at hLookup
  subst hLookup
  obtain ⟨live,hLimits,hF,hO⟩ := selectorHighDictionaryOrientedLimitTables_initialized
    (ready := ready) hNormal hOpposite hSlabNormal hSlabOpposite hNormalRow hOppositeRow
    (by simpa [Expr.val,frame] using hn) hExec
  have hF' : oracleLightDenseSpan live fibers (n*n : ℕ) := by
    simpa [Expr.val,frame,hf] using hF
  have hO' : oracleLightDenseSpan live outputs (n*n : ℕ) := by
    simpa [Expr.val,frame,ho] using hO
  cases hSecond with | call hSafe' hLookup' hDepth'' hExec' =>
  rw [hCode,Option.some.injEq] at hLookup'
  subst hLookup'
  obtain ⟨final,hStage,hSpan⟩ := hRun hValues.2.1 hValues.2.2.1 hValues.2.2.2
    hLimits.keeps hF' hO' (fun i hi => Function.update_of_ne hi _ _) hExec'
  refine ⟨final,.seq (.call hSafe ?_ hLimit hDepth' hLimits)
    (.call hSafe' ?_ hCode hDepth'' hStage),hSpan⟩
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem nativeScheduleSubApart {a len b off width w : ℕ}
    (h : Apart a len b width) (hFit : off+w ≤ width) : Apart a len (b+off) w := by
  rcases h with h|h <;> unfold Apart <;> omega (config := { splitDisjunctions := false })

private theorem nativeScheduleMem {a len j : ℕ} (hj : j < len) :
    ¬ Outside a len (a+j) := by
  rintro (h|h) <;> omega (config := { splitDisjunctions := false })

set_option maxRecDepth 1800 in
set_option maxHeartbeats 6500000 in
open Classical in
theorem oracleLightHighCappedDictionarySchedule_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (hStageCode : ∀ b, P[pStage b]? = some (selectorHighDictionaryPlannedLayerBody pPlan (pPacked b)))
    (hPackedCode : ∀ b, P[pPacked b]? = some (selectorHighDictionaryPackedLayerBody (pLayer b) pTilePack))
    (hLayerCode : ∀ b, P[pLayer b]? = some (walshDenseSweepBody (pGuard b)))
    (hGuardCode : ∀ b, P[pGuard b]? = some (selectorHighDictionaryGuardedJobBody (pJob b) pFill))
    (hJobCode : ∀ b, P[pJob b]? = some (selectorHighDictionaryLayerJobBody b (pFiber b)))
    (hFiberCode : ∀ b, P[pFiber b]? = some (if b then selectorHighNormalFiberBody (pCoord b)
      else selectorHighOppositeFiberBody (pCoord b)))
    (hCoordCode : ∀ b, P[pCoord b]? = some
      (if b then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody))
    (hTilePack : P[pTilePack]? = some selectorPackTileOperandBody)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+10 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hFiberLimits : fiberLimits+n*n ≤ fr) (hOutputLimits : outputLimits+n*n ≤ fr)
    (hCtx : ctx+2 ≤ fr) (hCut : (cut : ℤ) ≤ lim.word)
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let normal := fun i : Fin n => if i.val < cut then firstNormal else !firstNormal
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let planScratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let scratch := fun x => planScratch x ∨ ¬ Outside rows (5*count) x ∨
      ¬ Outside marks count x ∨ ¬ Outside maps count x ∨ ¬ Outside expanded (5*count) x
    ∀ raw : (∀ i, Fin (radix i)) → ℤ, ∀ B : ℤ, 0 ≤ B → (∀ w, |raw w| ≤ B) →
    B*3^(n+1) ≤ lim.word →
    arena+count*(n+1) ≤ fr → marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ fr →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    Apart expanded (5*count) rows (5*count) → Apart expanded (5*count) marks count →
    Apart expanded (5*count) maps count → Apart expanded (5*count) ctx 2 →
    Apart expanded (5*count) arena (count*(n+1)) → Apart maps count arena (count*(n+1)) →
    (∀ x, planScratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, scratch x → Outside arena (count*(n+1)) x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena (count*(n+1)) x ∧ ¬ scratch x) →
    (∀ k i : Fin n, μ (fiberLimits+n*k.val+i.val) =
        ((if i.val < k.val then 5 else (Function.update radix k 1) i : ℕ) : ℤ)) →
    (∀ k i : Fin n, μ (outputLimits+n*k.val+i.val) =
        ((if i.val < k.val+1 then 5 else radix i : ℕ) : ℤ)) →
    4^n ≤ V → 2*n+1 ≤ bits →
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    let args := selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut
    oracleLightDenseSpan ready arena count →
    oracleLightDenseSpan ready offsets ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready powers levels → oracleLightDenseSpan ready powers bits →
    oracleLightDenseSpan ready p2 n → oracleLightDenseSpan ready p4 n →
    oracleLightDenseSpan ready fiberLimits (n*n : ℕ) → oracleLightDenseSpan ready outputLimits (n*n : ℕ) →
    oracleLightDenseSpan ready ctx 2 →
    Exec lim P d (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal)))
      ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal)))
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final arena (count*(n+1) : ℕ) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hFL hOL hV hBits hInitial args hInitialReady hOffReady hSearchReady
    hPowReady h2Ready h4Ready hFiberReady hOutputReady hCtxReady h
  let value (k i : ℕ) : ℤ := if hi : i < count then
    selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm ⟨i,hi⟩) else 0
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hOff' : offsets+(blocks+1) ≤ fr := hOff
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff'.trans hFrSpace))).trans hSpace
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  let Inv (k : ℤ) (mem : ℕ → ℤ) :=
    (∀ j < count, mem (arena+count*k.toNat+j) = value k.toNat j) ∧
    (∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → mem x = μ x)
  obtain ⟨final,hTrack,hReady,_⟩ := oracleLightHighDictionarySchedule_indexed_initialized
      Inv (hStageCode firstNormal) (hStageCode (!firstNormal)) h
      (by
        constructor
        · intro j hj
          simpa [value,hj] using hInitial ⟨j,hj⟩
        · intro x _ _; rfl)
      (by simp [args,selectorHighDictionaryScheduleArgs,frame])
      (by simp [args,selectorHighDictionaryScheduleArgs,frame])
      (by simpa [args,selectorHighDictionaryScheduleArgs,frame] using hInitialReady) (by
    intro before after fuel live choose hInv hLive hLo hHi hLoc hChoose hStageReady hRun
    let k := (before.loc 26).toNat
    have hkZ : (k : ℤ) = before.loc 26 := Int.toNat_of_nonneg hLo
    have hk : k < n := by
      change before.loc 26 < (frame args) 0 at hHi
      simp [args,selectorHighDictionaryScheduleArgs,frame] at hHi
      omega
    let mem := before.mem
    have hInput (j : ℕ) (hj : j < count) : mem (arena+count*k+j) = value k j := hInv.1 j hj
    have hKeep := hInv.2
    let i : Fin n := ⟨k,hk⟩
    let processed := selectorHighDictionaryProcessed n k
    let src := arena+count*k
    let dst := arena+count*(k+1)
    let fLimits := fiberLimits+n*k
    let oLimits := outputLimits+n*k
    let keep (x : ℕ) := selectorHighDictionaryPlanFrame planScratch rows marks maps count x
    have hNotScratch (x : ℕ) (h : ¬ scratch x) : keep x := by
      exact ⟨Classical.byContradiction (fun z => h (Or.inr (Or.inl z))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inl z)))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))),
        fun z => h (Or.inl z)⟩
    have hRead (x : ℕ) (hx : Outside arena (count*(n+1)) x ∧ ¬ scratch x) : mem x = μ x :=
      hKeep x hx.1 hx.2
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro t ht
      rw [length_powList] at ht
      exact hRead _ (hStatic _ (Or.inl (nativeScheduleMem ht))))
    have hSearch (t : ℕ) (ht : t < levels) : mem (powers+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inl (nativeScheduleMem ht))))).trans (hPowSearch t ht)
    have h2 (t : ℕ) (ht : t < n) : mem (p2+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inl (nativeScheduleMem ht)))))).trans (hData2 t ht)
    have h4 (t : ℕ) (ht : t < n) : mem (p4+t) = ((4^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inl (nativeScheduleMem ht))))))).trans (hData4 t ht)
    have hOffsets' (c : Fin (blocks+1)) :
        mem (offsets+c.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nativeScheduleMem c.isLt)))))))).trans
        (hOffsets c)
    have hNK := Nat.mul_le_mul_left n (show k+1 ≤ n by omega)
    rw [Nat.mul_add,Nat.mul_one] at hNK
    have hF (x : ℕ) (hx : ¬ Outside fLimits n x) : ¬ Outside fiberLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside fLimits <;> omega (config := { splitDisjunctions := false })
    have hO (x : ℕ) (hx : ¬ Outside oLimits n x) : ¬ Outside outputLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside oLimits <;> omega (config := { splitDisjunctions := false })
    have hFL' (j : Fin n) : mem (fLimits+j.val) =
        ((if j ∈ processed then 5 else (Function.update radix i 1) j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (hF _ (nativeScheduleMem j.isLt))))))))
      rw [hRead _ hh]
      simpa only [fLimits,processed,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hFL i j
    have hOL' (j : Fin n) : mem (oLimits+j.val) =
        ((if j ∈ insert i processed then 5 else radix j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (hO _ (nativeScheduleMem j.isLt)))))))))
      rw [hRead _ hh]
      rw [← selectorHighDictionaryProcessed_succ i]
      simpa only [oLimits,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hOL i j
    have hCtxKeep (t : ℕ) (ht : t < 2) := hStatic (ctx+t)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (nativeScheduleMem ht))))))))
    have hCtxLive : keep ctx ∧ keep (ctx+1) :=
      ⟨hNotScratch ctx (by simpa using (hCtxKeep 0 (by decide)).2),
        hNotScratch _ (hCtxKeep 1 (by decide)).2⟩
    have hContext' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
      ⟨(hRead _ (by simpa using hCtxKeep 0 (by decide))).trans hContext.1,
        (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
    have hSrcWidth := Nat.mul_le_mul_left count (show k+1 ≤ n+1 by omega)
    have hDstWidth := Nat.mul_le_mul_left count (show k+2 ≤ n+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hSrcWidth
    rw [show k+2 = k+1+1 by rfl,Nat.mul_add,Nat.mul_one] at hDstWidth
    have hSrcFit : src+count ≤ fr := by dsimp [src]; omega (config := { splitDisjunctions := false })
    have hDstFit : dst+count ≤ fr := by dsimp [dst]; omega (config := { splitDisjunctions := false })
    have hInput' (j : Fin count) : mem (src+j.val) =
        selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm j) := by
      simpa only [src,value,dif_pos j.isLt,Fin.eta] using hInput j.val j.isLt
    have hSrcKeep (j : ℕ) (hj : j < count) : keep (src+j) := by
      apply hNotScratch
      intro hS
      have h := hScratch _ hS
      rcases h with h|h <;> dsimp [src] at h <;> omega (config := { splitDisjunctions := false })
    have hMagnitude (j : ℕ) (hj : j < count) : |mem (src+j)| ≤ B*3^n := by
      rw [hInput' ⟨j,hj⟩]
      unfold selectorHighDictionaryStageValue
      split
      · refine (selectorHighDictionaryCanonicalValue_abs_le normal raw B hB hRaw _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB
        have hCard := Finset.card_le_univ (selectorHighDictionaryProcessed n k)
        exact pow_le_pow_right₀ (by decide) (by simpa only [Fintype.card_fin] using hCard)
      · rw [abs_zero]
        exact mul_nonneg hB (by positivity)
    have hStageWord : 3*(B*3^n) ≤ lim.word := by
      rw [pow_succ] at hWord
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hWord
    have hKeyFits (j : Fin count) :
        let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
        key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits := by
      dsimp only
      obtain ⟨h1,h2,h3,h4⟩ := selectorHighDictionarySchedule_keyBounds sites cap (ranking.symm j)
      have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) hBits
      exact ⟨h1.trans hV,h2.trans hV,h3.trans_le hPow,h4.trans_le hPow⟩
    have hPlanRun := selectorHighCappedDictionaryPlanSweep_meets (d := d+2) (μ := mem)
      (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      hPlan hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm
      hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels h2 h4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst
      hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys
      hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff
      (hSrcFit.trans hFrSpace) (by dsimp [fLimits]; omega (config := { splitDisjunctions := false }))
      (by dsimp [oLimits]; omega (config := { splitDisjunctions := false })) hFL' hOL' hOffsets'
      hMarks hMaps (hExpanded.trans hFrSpace) hRM hRP hMP hScratchPlan (by
        intro x hx
        apply hNotScratch
        apply (hStatic x ?_).2
        rcases hx with h|h|h|h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF x h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hO x h)))))))) hKeyFits
    have hStageRun := selectorHighDictionaryPlannedLayer_meets (d := d+1) (μ := mem) (V := V)
      (dst := dst) (ctx := ctx) (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      (pPlan := pPlan) (levels := levels) (offsets := offsets) (powers := powers) (slot := slot)
      (p2 := p2) (p4 := p4) (fr := fr) (bits := bits) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (keys := keys)
      (rows := rows) (marks := marks) (maps := maps) (expanded := expanded)
      (normal i) (B*3^n) sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      keep (hStageCode _) (hPackedCode _) hTilePack (hLayerCode _) (hGuardCode _) (hJobCode _)
      hFill (hFiberCode _) (hCoordCode _) (by omega) hSpace (by omega) hStageWord hFrSpace hCtx
      hCtxLive hContext' hDst hMarks hMaps hExpanded hSrcFit hDstFit
      (by simpa only [Nat.mul_comm] using hEC) (by simpa only [Nat.mul_comm] using hEM)
      (by change Apart expanded (count*5) rows (5*count); rw [Nat.mul_comm count 5]; exact hER)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using nativeScheduleSubApart hEA hSrcWidth)
      (by simpa only [Nat.mul_comm] using hEP)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using (nativeScheduleSubApart hEA hDstWidth).symm)
      (nativeScheduleSubApart hPA hDstWidth).symm (fun j hj => ⟨hSrcKeep j hj,hMagnitude j hj⟩)
      (by
        intro x hx
        simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
        have hF' : fLimits+n ≤ fr := by dsimp [fLimits]; omega (config := { splitDisjunctions := false })
        have hO' : oLimits+n ≤ fr := by dsimp [oLimits]; omega (config := { splitDisjunctions := false })
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | assumption | omega (config := { splitDisjunctions := false }))
      (by
        refine hPlanRun.mono le_rfl ?_
        rintro _ out ⟨hRecords,hMarksMaps,hFrame⟩
        refine ⟨?_,?_,hFrame⟩
        · intro j a
          exact hRecords j a
        · intro j
          obtain ⟨hm',hp'⟩ := hMarksMaps j
          constructor
          · have hr : ∀ j, (Function.update radix i 1) j ≤ 4 := by
              intro j
              by_cases h : j = i
              · subst j
                simp
              · simpa only [Function.update_of_ne h] using selectorHighDictionaryRawRadix_le (normal j)
            by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap processed (Function.update radix i 1) hr)
            · rw [if_pos h] at hm' ⊢
              exact hm'
            · rw [if_neg h] at hm' ⊢
              exact hm'
          · by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap (insert i processed) radix
                (fun j => selectorHighDictionaryRawRadix_le (normal j)))
            · rw [if_pos h] at hp' ⊢
              exact hp'
            · rw [if_neg h] at hp' ⊢
              exact hp')
    have hChoice : normal i = (if choose then firstNormal else !firstNormal) := by
      have hEquiv : choose = true ↔ k < cut := by
        rw [hChoose]
        change before.loc 26 < (frame args) 25 ↔ k < cut
        simpa [args,selectorHighDictionaryScheduleArgs,frame,← hkZ]
      cases hc : choose
      · have hGe : ¬ k < cut := fun h => Bool.noConfusion (hc.symm.trans (hEquiv.mpr h))
        simp [normal,i,hGe]
      · simp [normal,i,hEquiv.mp hc]
    have hArgValues : selectorHighDictionaryScheduleStageArgs.map (·.val before) =
        (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys i.val src fLimits rows oLimits marks maps expanded) ++
        [(ctx : ℤ),dst] := by
      have hFrozen (j : ℕ) (h26 : j ≠ 26) (h27 : j ≠ 27) : before.loc j = (frame args) j :=
        hLoc j h26 h27
      simp [selectorHighDictionaryScheduleStageArgs,args,selectorHighDictionaryScheduleArgs,
        selectorHighDictionaryPlanRowArgs,Expr.val,Op.eval,frame,hFrozen,src,dst,fLimits,oLimits,i,
        Nat.cast_add,Nat.cast_mul,hkZ]
    have hCode : (if choose then selectorHighDictionaryPlannedLayerBody pPlan (pPacked firstNormal)
        else selectorHighDictionaryPlannedLayerBody pPlan (pPacked (!firstNormal))) =
        selectorHighDictionaryPlannedLayerBody pPlan (pPacked (normal i)) := by
      rw [hChoice]
      cases choose <;> rfl
    have hRun' := hCode ▸ (hArgValues ▸ hRun)
    have hProtect (x : ℕ) (hx : ¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨
        ¬ Outside p2 n x ∨ ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
        ¬ Outside fLimits n x ∨ ¬ Outside oLimits n x) :
        selectorHighDictionaryPlanFrame planScratch rows marks maps count x := by
      apply hNotScratch
      apply (hStatic x ?_).2
      rcases hx with h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF x h))))))
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (hO x h)
    have hSrcReady : oracleLightDenseSpan live src count := by
      simpa [args,selectorHighDictionaryScheduleArgs,frame,src,Nat.cast_add,Nat.cast_mul,hkZ] using hStageReady
    have hLimit (base : ℕ) (hReady : oracleLightDenseSpan ready base (n*n : ℕ)) :
        oracleLightDenseSpan live ((base+n*k : ℕ) : ℤ) n := by
      intro j hj hJ
      apply hLive
      have hBound : (n : ℤ)*k+n ≤ (n : ℤ)*n := by exact_mod_cast hNK
      simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using
        hReady ((n : ℤ)*k+j) (by positivity) (by omega)
    obtain ⟨next,hNative,hDstReady⟩ := oracleLightHighCappedDictionaryPlannedLayer_initialized
      (d := d+1) (normal i) (B*3^n) sites cap i processed radix
      (fun j => selectorHighDictionaryRawRadix_le (normal j)) hPlan (hPackedCode _) (hLayerCode _)
      (hGuardCode _) (hJobCode _) hFill (hFiberCode _) (hCoordCode _) hTilePack
      hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm
      hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels h2 h4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst
      hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys
      hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff
      (hSrcFit.trans hFrSpace) (by dsimp [fLimits]; omega (config := { splitDisjunctions := false }))
      (by dsimp [oLimits]; omega (config := { splitDisjunctions := false })) hFL' hOL' hOffsets'
      hStageWord hCtx hCtxLive hContext' (by simpa only [Nat.mul_comm] using hExpanded) hSrcFit
      (by simpa only [Nat.mul_comm] using hEC) (by simpa only [Nat.mul_comm] using hEM)
      (by change Apart expanded (count*5) rows (5*count); rw [Nat.mul_comm count 5]; exact hER)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using nativeScheduleSubApart hEA hSrcWidth)
      (by simpa only [Nat.mul_comm] using hEP) (nativeScheduleSubApart hPA hDstWidth)
      (fun j hj => ⟨hSrcKeep j hj,hMagnitude j hj⟩)
      (fun j hj hJ => hLive (hCtxReady j hj hJ)) hSrcReady
      hMarks hMaps (hExpanded.trans hFrSpace) hRM hRP hMP hScratchPlan hProtect hKeyFits
      (fun j hj hJ => hLive (hOffReady j hj hJ)) (fun j hj hJ => hLive (hSearchReady j hj hJ))
      (fun j hj hJ => hLive (hPowReady j hj hJ)) (fun j hj hJ => hLive (h2Ready j hj hJ))
      (fun j hj hJ => hLive (h4Ready j hj hJ))
      (hLimit _ hFiberReady) (hLimit _ hOutputReady) hRun'
    obtain ⟨prog,hProg,reference,spent,hRef,_,hPost⟩ := hStageRun
    rw [hStageCode,Option.some.injEq] at hProg
    subst prog
    obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef hRun'
    obtain ⟨hOutput,hFrame⟩ := hPost
    refine ⟨next,hArgValues.symm ▸ (hCode.symm ▸ hNative),?_,?_⟩
    · change oracleLightDenseSpan next (dst : ℤ) (count : ℤ) at hDstReady
      simpa [args,selectorHighDictionaryScheduleArgs,frame,dst,Nat.cast_add,Nat.cast_mul,hkZ] using hDstReady
    · have hKSucc : (before.loc 26+1).toNat = k+1 := by omega
      change (∀ j < count, reference.mem (arena+count*(before.loc 26+1).toNat+j) =
        value (before.loc 26+1).toNat j) ∧ _
      rw [hKSucc]
      constructor
      · intro j hj
        have hv := selectorHighDictionaryStageValue_from_ranked_reads sites cap normal raw i src mem hInput' ⟨j,hj⟩
        simpa only [value,dif_pos hj,dst,i] using (hOutput ⟨j,hj⟩).trans hv
      · intro x hx hS
        refine (hFrame x ?_ (hNotScratch x hS) ?_ ?_).trans (hKeep x hx hS)
        · exact not_le.mp (fun h => hS (Or.inl (Or.inl h)))
        · have hh : Outside expanded (5*count) x := Classical.byContradiction
            (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          simpa only [Nat.mul_comm (5 : ℕ) count] using hh
        · unfold Outside at hx ⊢
          exact hx.imp (by dsimp [dst]; omega) (by dsimp [dst]; omega))
  exact ⟨final,hTrack,by simpa [args,selectorHighDictionaryScheduleArgs,frame,Nat.cast_add,Nat.cast_mul] using hReady⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem nativeDictionaryLimitInside {base len i : ℕ} (h : i < len) :
    ¬ Outside base len (base+i) := by
  rintro (h'|h') <;> omega

set_option maxRecDepth 1800 in
set_option maxHeartbeats 4200000 in
open Classical in
theorem oracleLightHighPreparedCappedDictionarySchedule_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pRun pLimit pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (hRun : P[pRun]? = some (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal))))
    (hLimit : P[pLimit]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hStageCode : ∀ b, P[pStage b]? = some (selectorHighDictionaryPlannedLayerBody pPlan (pPacked b)))
    (hPackedCode : ∀ b, P[pPacked b]? = some (selectorHighDictionaryPackedLayerBody (pLayer b) pTilePack))
    (hLayerCode : ∀ b, P[pLayer b]? = some (walshDenseSweepBody (pGuard b)))
    (hGuardCode : ∀ b, P[pGuard b]? = some (selectorHighDictionaryGuardedJobBody (pJob b) pFill))
    (hJobCode : ∀ b, P[pJob b]? = some (selectorHighDictionaryLayerJobBody b (pFiber b)))
    (hFiberCode : ∀ b, P[pFiber b]? = some (if b then selectorHighNormalFiberBody (pCoord b)
      else selectorHighOppositeFiberBody (pCoord b)))
    (hCoordCode : ∀ b, P[pCoord b]? = some
      (if b then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody))
    (hTilePack : P[pTilePack]? = some selectorPackTileOperandBody)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+11 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hFiberLimits : fiberLimits+n*n ≤ fr) (hOutputLimits : outputLimits+n*n ≤ fr)
    (hCtx : ctx+2 ≤ fr) (hCut : cut ≤ n)
    (hLimitApart : Apart fiberLimits (n*n) outputLimits (n*n))
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let normal := fun i : Fin n => if i.val < cut then firstNormal else !firstNormal
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let planScratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let scratch := fun x => planScratch x ∨ ¬ Outside rows (5*count) x ∨
      ¬ Outside marks count x ∨ ¬ Outside maps count x ∨ ¬ Outside expanded (5*count) x
    ∀ raw : (∀ i, Fin (radix i)) → ℤ, ∀ B : ℤ, 0 ≤ B → (∀ w, |raw w| ≤ B) →
    B*3^(n+1) ≤ lim.word →
    arena+count*(n+1) ≤ fr → marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ fr →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    Apart expanded (5*count) rows (5*count) → Apart expanded (5*count) marks count →
    Apart expanded (5*count) maps count → Apart expanded (5*count) ctx 2 →
    Apart expanded (5*count) arena (count*(n+1)) → Apart maps count arena (count*(n+1)) →
    (∀ x, planScratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, scratch x → Outside arena (count*(n+1)) x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena (count*(n+1)) x ∧ ¬ scratch x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside ctx 2 x ∨ ¬ Outside arena count x) →
      Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) →
    4^n ≤ V → 2*n+1 ≤ bits →
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    let args := selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut
    oracleLightDenseSpan ready arena count →
    oracleLightDenseSpan ready offsets ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready powers levels → oracleLightDenseSpan ready powers bits →
    oracleLightDenseSpan ready p2 n → oracleLightDenseSpan ready p4 n →
    oracleLightDenseSpan ready ctx 2 →
    Exec lim P d (selectorHighPreparedDictionaryScheduleBody pLimit pRun)
      ⟨frame (args++[(firstNormal.toNat : ℤ)]),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighPreparedDictionaryScheduleBody pLimit pRun)
      ⟨frame (args++[(firstNormal.toNat : ℤ)]),μ⟩ out t ready final ∧
      oracleLightDenseSpan final arena (count*(n+1) : ℕ) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic
    hLimitKeep hV hBits hInitial args hInitialReady hOffReady hSearchReady hPowReady h2Ready h4Ready hCtxReady h
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hCutWord : (cut : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  obtain ⟨final,hTrace,hSpan⟩ := oracleLightHighPreparedDictionarySchedule_initialized
    firstNormal hLimit hRun hNormal hOpposite hNormalSlab hOppositeSlab hNormalRow hOppositeRow
    (by simp [args,selectorHighDictionaryScheduleArgs,frame])
    (by simp [args,selectorHighDictionaryScheduleArgs,frame])
    (by simp [args,selectorHighDictionaryScheduleArgs,frame])
    (by simp [args,selectorHighDictionaryScheduleArgs,frame])
    (by simp [args,selectorHighDictionaryScheduleArgs,frame])
    (by omega) (hFiberLimits.trans hFrSpace) (hOutputLimits.trans hFrSpace) hLimitApart hCut hSpace
    (by omega) h (by
    intro stage result fuel live hFiber hOutput hKeep hLive hFiberReady hOutputReady hLoc hExec
    let mem := stage.mem
    have hRead (x : ℕ) (hx : Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) : mem x = μ x :=
      hKeep x hx
    have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
      (hRead _ (hLimitKeep _ (Or.inr (Or.inl (nativeDictionaryLimitInside hi))))).trans (hPowSearch i hi)
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      exact hRead _ (hLimitKeep _ (Or.inl (nativeDictionaryLimitInside hi))))
    have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
      (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inl (nativeDictionaryLimitInside hi)))))).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
      (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inl (nativeDictionaryLimitInside hi))))))).trans (hData4 i hi)
    have hOffsets' (j : Fin (blocks+1)) :
        mem (offsets+j.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get j : ℤ) :=
      (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nativeDictionaryLimitInside j.isLt)))))))).trans
        (hOffsets j)
    have hCtxKeep (i : ℕ) (hi : i < 2) :=
      hLimitKeep (ctx+i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nativeDictionaryLimitInside hi)))))))
    have hCtx' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
      ⟨(hRead _ (by simpa only [Nat.add_zero] using hCtxKeep 0 (by decide))).trans hContext.1,
        (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
    have hFiber' (k j : Fin n) : mem (fiberLimits+n*k.val+j.val) =
        ((if j.val < k.val then 5 else (Function.update radix k 1) j : ℕ) : ℤ) := by
      change stage.mem (fiberLimits+n*k.val+j.val) = _
      rw [hFiber k.val k.isLt j.val j.isLt]
      by_cases hlt : j.val < k.val
      · simp [selectorHighDictionaryOrientedDigitLimit,hlt]
      · by_cases he : j = k
        · subst j
          simp [selectorHighDictionaryOrientedDigitLimit]
        · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
          simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,Function.update_of_ne he,
            selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
    have hOutput' (k j : Fin n) : mem (outputLimits+n*k.val+j.val) =
        ((if j.val < k.val+1 then 5 else radix j : ℕ) : ℤ) := by
      change stage.mem (outputLimits+n*k.val+j.val) = _
      rw [hOutput k.val k.isLt j.val j.isLt]
      by_cases hlt : j.val < k.val
      · have hnext : j.val < k.val+1 := by omega (config := { splitDisjunctions := false })
        simp [selectorHighDictionaryOrientedDigitLimit,hlt,hnext]
      · by_cases he : j = k
        · subst j
          simp [selectorHighDictionaryOrientedDigitLimit]
        · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
          have hnext : ¬ j.val < k.val+1 :=
            Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hn)))
          simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,hnext,
            selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
    have hInitial' (j : Fin count) : mem (arena+j.val) =
        selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j) :=
      (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (nativeDictionaryLimitInside j.isLt))))))))).trans (hInitial j)
    have hArgs : dictionaryPreparedRunArgs.map (·.val stage) = args := by
      have hFrozen (j : ℕ) (hj : j ≠ 27) : stage.loc j = (frame (args++[(firstNormal.toNat : ℤ)])) j :=
        hLoc j hj
      simp [dictionaryPreparedRunArgs,args,selectorHighDictionaryScheduleArgs,frame,Expr.val,hFrozen]
    obtain ⟨next,hNative,hReady⟩ := oracleLightHighCappedDictionarySchedule_initialized (d := d+1) (μ := mem)
      (arena := arena) (fiberLimits := fiberLimits) (outputLimits := outputLimits)
      (ctx := ctx) (cut := cut) (levels := levels) (bits := bits) (expanded := expanded)
      sites cap firstNormal pStage pPacked pLayer pGuard pJob pFiber pCoord pTilePack pFill
      hStageCode hPackedCode hLayerCode hGuardCode hJobCode hFiberCode hCoordCode hTilePack hFill hPlan
      hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge
      hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega)
      hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
      hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers
      hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels
      hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep
      hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff
      hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets'
      hFiberLimits hOutputLimits hCtx hCutWord hCtx'
      raw B hB hRaw hWord hArena hMarks hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
      hScratchPlan hScratch hStatic hFiber' hOutput' hV hBits hInitial'
      (fun j hj hJ => hLive (hInitialReady j hj hJ))
      (fun j hj hJ => hLive (hOffReady j hj hJ))
      (fun j hj hJ => hLive (hSearchReady j hj hJ))
      (fun j hj hJ => hLive (hPowReady j hj hJ))
      (fun j hj hJ => hLive (h2Ready j hj hJ))
      (fun j hj hJ => hLive (h4Ready j hj hJ)) hFiberReady hOutputReady
      (fun j hj hJ => hLive (hCtxReady j hj hJ)) (hArgs ▸ hExec)
    refine ⟨next,hArgs.symm ▸ hNative,?_⟩
    change oracleLightDenseSpan next (arena : ℤ) ((count*(n+1) : ℕ) : ℤ) at hReady
    simpa [args,selectorHighDictionaryScheduleArgs,frame,Nat.cast_add,Nat.cast_mul] using hReady)
  exact ⟨final,hTrace,
    by simpa [args,selectorHighDictionaryScheduleArgs,frame,Nat.cast_add,Nat.cast_mul] using hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the library

Library of the sweep sub-part at base `b`: the 51 legacy bodies of
`selectorHighPreparedDictionarySchedule_meets`, the powers table, the two entries (one per side)
and the adapter (the entry, last). Indices: see `h2q3k1lSwLib`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The stage procedures `pStage c = b+7+c`, etc. (Bool-indexed families take two slots). -/
def h2q3k1lPStage (b : ℕ) (c : Bool) : ℕ := b+7+c.toNat
def h2q3k1lPPacked (b : ℕ) (c : Bool) : ℕ := b+9+c.toNat
def h2q3k1lPLayer (b : ℕ) (c : Bool) : ℕ := b+11+c.toNat
def h2q3k1lPGuard (b : ℕ) (c : Bool) : ℕ := b+13+c.toNat
def h2q3k1lPJob (b : ℕ) (c : Bool) : ℕ := b+15+c.toNat
def h2q3k1lPFiber (b : ℕ) (c : Bool) : ℕ := b+17+c.toNat
def h2q3k1lPCoord (b : ℕ) (c : Bool) : ℕ := b+19+c.toNat
def h2q3k1lPRun (b : ℕ) (fn : Bool) : ℕ := b+51+fn.toNat
def h2q3k1lPEntry (b : ℕ) (fn : Bool) : ℕ := b+54+fn.toNat

/-- The two legacy entries (one per `firstNormal`) are at `b+54`, `b+55`; the powers table at
`b+53`; `b+56` is the adapter and `b+57` the halving procedure. -/
def h2q3k1lSwLib (b : ℕ) (adapter half : Stmt) : Program :=
  [selectorHighDictionaryOrientedLimitTablesBody (b+1) (b+2),
   selectorHighDictionaryLimitTablesBody (b+3),
   selectorHighDictionaryLimitTablesBody (b+4),
   selectorHighDictionaryLimitSlabBody (b+5),
   selectorHighDictionaryLimitSlabBody (b+6),
   selectorHighDictionaryLimitRowWithRadicesBody 4 3,
   selectorHighDictionaryLimitRowWithRadicesBody 3 4] ++
  (([false, true].map fun c =>
      selectorHighDictionaryPlannedLayerBody (b+23) (h2q3k1lPPacked b c)) ++
   ([false, true].map fun c =>
      selectorHighDictionaryPackedLayerBody (h2q3k1lPLayer b c) (b+21)) ++
   ([false, true].map fun c => walshDenseSweepBody (h2q3k1lPGuard b c)) ++
   ([false, true].map fun c => selectorHighDictionaryGuardedJobBody (h2q3k1lPJob b c) (b+22)) ++
   ([false, true].map fun c => selectorHighDictionaryLayerJobBody c (h2q3k1lPFiber b c)) ++
   ([false, true].map fun c => if c then selectorHighNormalFiberBody (h2q3k1lPCoord b c)
      else selectorHighOppositeFiberBody (h2q3k1lPCoord b c)) ++
   ([false, true].map fun c => if c then selectorHighNormalCoordinateBody
      else selectorHighOppositeCoordinateBody)) ++
  [selectorPackTileOperandBody,
   oracleOneFillBody,
   selectorHighDictionaryPlanSweepBody (b+24),
   selectorHighDictionaryPlanRowBody (b+25) (b+26) (b+27),
   selectorHighZetaRankedLinksBody (b+31) (b+34) (b+41),
   selectorHighDictionaryMarkBody (b+28),
   selectorHighDictionaryGuardedPackBody (b+28) (b+30),
   selectorHighOwnerScanBody (b+29),
   selectorHighDictionaryDigitAcceptBody,
   selectorHighDictionaryPackPointerBody,
   selectorHighZetaBlockLocateBody (b+32),
   selectorMaskLookupBody (b+33),
   selectorMaskLookupStepBody,
   selectorHighZetaDecodeKeyBody (b+35) (b+40),
   selectorHighOwnerCatalogDecodeBody (b+36),
   selectorHighOwnerCatalogDigitBody (b+37),
   selectorNatDivmodBody (b+38) (b+39),
   emodBody,
   exactQuotientBody,
   selectorHighZetaParentDigitsBody,
   selectorHighDictionaryRecordAdapterBody (b+42),
   selectorHighDictionaryRecordBody (b+43) (b+49),
   selectorHighZetaChildKeysBody (b+44),
   selectorHighZetaChildKeyBody (b+45),
   selectorHighZetaCompactKeyBody (b+46) (b+47),
   selectorHighZetaDigitCompactBody,
   selectorHighZetaPackKeyBody (b+48),
   selectorHighZetaPackDigitsBody,
   selectorHighZetaLinksBody (b+50),
   selectorHighZetaRankLookupBody,
   selectorHighDictionaryScheduleBody (h2q3k1lPStage b false) (h2q3k1lPStage b true),
   selectorHighDictionaryScheduleBody (h2q3k1lPStage b true) (h2q3k1lPStage b false),
   powTableBody,
   selectorHighPreparedDictionaryScheduleBody b (b+51),
   selectorHighPreparedDictionaryScheduleBody b (b+52),
   adapter, half]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: `powTable` and the halving procedure as `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Pow

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `powTable_ends` with the returned local (`dst`, untouched). -/
theorem h2q3k1l_pow_ends {μ : ℕ → ℤ} {dst L b : ℕ} (e p : ℤ) (t : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d powTableBody ⟨frame (dst :: L :: b :: e :: p :: t), μ⟩ (powTableTime L) fun σ' =>
      σ'.loc 0 = dst ∧ Seg σ'.mem dst (powList b L) ∧ SameOutside μ σ'.mem dst L := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  unfold powTableBody powTableTime
  light_set 1
  refine Ends.for (PowTable.Filled μ dst L b t) L powTableRound.blockCost ?start ?round ?done ?bound
    (hT := by light_time [powTableRound])
  case start => exact ⟨μ, by simp [update_frame_setLocal], fun i hi => absurd hi (by omega), .refl⟩
  case bound =>
    rintro j _ - - ⟨μ', rfl, -⟩
    light_side
  case done =>
    rintro _ - ⟨μ', rfl, powers, same⟩
    exact ⟨by simp [frame],
      fun i hi => by rw [getElem_powList]; exact powers i (by simpa using hi), same⟩
  case round =>
    rintro j _ hj - ⟨μ', rfl, powers, same⟩
    have hfits : (b : ℤ) ^ (j + 1) ≤ lim.word := by exact_mod_cast hpow (j + 1) (by omega)
    have hnonneg : 0 ≤ (b : ℤ) ^ (j + 1) := by positivity
    unfold powTableRound
    light_store (dst + j) (b ^ j : ℕ)
    light_set (b ^ (j + 1) : ℕ) using ← pow_succ
    refine ⟨by simp, Function.update μ' (dst + j) (b ^ j : ℕ), by simp [update_frame_setLocal],
      fun i hi => ?_, by light_keep⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [Function.update_of_ne (by omega)]
      exact powers i hi
    · exact Function.update_self ..

/-- `powTable(dst, L, b)` as an initialized procedure with its result. -/
theorem h2q3k1l_pow_imeets {p dst L b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ r (powTableTime L)
      (fun ret μ' r' => (ret = dst ∧ Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) ∧
        (r ⊆ r' ∧ oracleLightDenseSpan r' dst L)) := by
  have hM : Meets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ (powTableTime L)
      (fun ret μ' => ret = dst ∧ Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) :=
    .of_body hp (frame_append_zeros [(dst : ℤ), L, b] 2 ▸ h2q3k1l_pow_ends 0 0 [] hw hdst hpow)
  refine IMeets.of_meets hM ?_
  intro body out t hb hE
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hspan⟩ := oracleLightPowTable_initialized (r := r) hE
  refine ⟨r', hI, hI.keeps, ?_⟩
  intro i hi hil
  have := hspan i hi (by simpa [frame] using hil)
  simpa [frame] using this

end Pow

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the halving procedure

`h2q3k1lHalf` (locals `0 S, 1 L, 2 i`): `L := 0; for i < S: if 2(i+1) = S then L := i+1; return L`.
For `S = L+L` it returns `L`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1lHalfPre : List Sm := [.set 1 (k 0)]
def h2q3k1lHalfBody : List Sm :=
  [.cset (.eq ((v 2 +' k 1) +' (v 2 +' k 1)) (v 0)) 1 (v 2 +' k 1)]
def h2q3k1lHalfPost : List Sm := [.set 0 (v 1)]

def h2q3k1lHalf : Stmt :=
  smStmt h2q3k1lHalfPre ;; (Stmt.for 2 (v 0) (smStmt h2q3k1lHalfBody) ;; smStmt h2q3k1lHalfPost)

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1l_half_iter (L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ 2*L, ∀ s, s = smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j →
      s.ρ 0 = 2*L ∧ s.ρ 1 = (if 1 ≤ L ∧ L ≤ j then L else 0) ∧ s.ρ 2 = j ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, h2q3k1lHalfPre, Sm.step, m3init, slEv]
    omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j = s' at *
    simp only [smRun, h2q3k1lHalfBody, Sm.step, slEv, Cn.b, h0, h1, h2]
    refine ⟨?_, ?_, ?_, hm, hr⟩
    · by_cases hL : j+1+(j+1) = 2*L <;> simp [hL, Function.update_apply, h0]
    · by_cases hL : j+1+(j+1) = 2*L
      · have hjl : j+1 = L := by omega
        simp [hL, Function.update_apply, ← hjl]
      · by_cases hc : 1 ≤ L ∧ L ≤ j
        · have : 1 ≤ L ∧ L ≤ j+1 := by omega
          simp [hL, Function.update_apply, h1, hc, this]
        · have : ¬ (1 ≤ L ∧ L ≤ j+1) := by omega
          simp [hL, Function.update_apply, h1, hc, this]
    · by_cases hL : j+1+(j+1) = 2*L <;> simp [hL, Function.update_apply, h2]

theorem h2q3k1l_half_cost (s : SlSt) : smCost E h2q3k1lHalfBody s = 14 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3k1lHalfBody]

theorem h2q3k1l_half_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3k1lHalf) (L : ℕ) (hBL : 4*L+4 ≤ B) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [((2*L : ℕ) : ℤ)] μ r0 (60*L+40)
      fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1l_half_iter E L μ r0
  have hrun := fun j (hj : j ≤ 2*L) => hit j hj _ rfl
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) E hB h2q3k1lHalfPre h2q3k1lHalfPost
    h2q3k1lHalfBody 2 (v 0) (2*L) [2*L] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine (by simpa using h : IMeets lim P p d [((2*L : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      simp only [h2q3k1l_half_cost, smCost, Sm.cost, Expr.cost, h2q3k1lHalfPre, h2q3k1lHalfPost,
        Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, am, ar⟩ := hrun (2*L) le_rfl
      have hfin : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).ρ 0 = L := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simp only [smRun, h2q3k1lHalfPost, Sm.step, slEv, Function.update_apply]
        simp only [a1]
        by_cases hc : 1 ≤ L ∧ L ≤ 2*L
        · simp [hc]
        · have : L = 0 := by omega
          simp [hc, this]
      have hfm : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).μ = μ := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simpa [smRun, h2q3k1lHalfPost, Sm.step] using am
      have hfr : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).r = r0 := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simpa [smRun, h2q3k1lHalfPost, Sm.step] using ar
      refine ⟨by rw [h1, hfin], by rw [h2, hfm], by rw [← hfr]; exact h3⟩
  · simp [h2q3k1lHalfPre, smOk, Sm.ok, slRok]
  · simp [h2q3k1lHalfBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, -, -, -, -⟩ := hrun j hj
    exact ⟨by trivial, a0⟩
  · intro j hj
    obtain ⟨a0, a1, a2, am, ar⟩ := hrun j (by omega)
    generalize smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j = s' at *
    simp only [smOk, h2q3k1lHalfBody, Sm.ok, Cn.ok, slRok, slEv, a2, smRun, Sm.step, and_true]
    exact ⟨⟨⟨trivial, by omega, by omega⟩, ⟨trivial, by omega, by omega⟩, by omega⟩, fun _ => ⟨trivial, by omega, by omega⟩⟩
  · simp [h2q3k1lHalfPost, smOk, Sm.ok, slRok]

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
# H2 / Q3, bank fill F1b `dict`, sweep: word-size facts of the layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The word facts the sweep needs, from `2^(7n+5) ≤ word` and `Std`. -/
theorem h2q3k1l_numfacts {lim : Limits} (hS : Std lim) {n : ℕ}
    (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) :
    (((n+2 : ℕ) : ℤ) ≤ lim.word) ∧
    (((2^n+1+2^(n+2) : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    (∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    ((4 : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    (((2^n : ℕ) : ℤ) ≤ lim.word) ∧ (((4^n : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ Mo : ℕ, Mo ≤ 4^n+4 → 4*((4^n : ℕ) : ℤ)+4*(Mo : ℤ)+16 ≤ lim.word) ∧
    (∀ j ≤ 2*n+2, ((2^j : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ j ≤ n, ((4^j : ℕ) : ℤ) ≤ lim.word) := by
  have h100 := hS.const_le
  have p2 : ∀ a b : ℕ, a ≤ b → (2 : ℤ)^a ≤ 2^b := fun a b h =>
    pow_le_pow_right₀ (by norm_num) h
  have hp : ∀ m : ℕ, m ≤ 7*n+5 → ((2^m : ℕ) : ℤ) ≤ lim.word := fun m hm => by
    have := p2 m _ hm
    push_cast
    exact this.trans hW
  have e4 : ∀ i : ℕ, ((4^i : ℕ) : ℤ) = (2 : ℤ)^(2*i) := fun i => by
    push_cast; rw [pow_mul]; norm_num
  have mulp : ∀ a b : ℕ, (2 : ℤ)^a*2^b = 2^(a+b) := fun a b => (pow_add _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hp (n+2) (by omega)
    have h1 : n+2 ≤ 2^(n+2) := (Nat.lt_two_pow_self).le
    exact (by exact_mod_cast h1 : ((n+2 : ℕ) : ℤ) ≤ ((2^(n+2) : ℕ) : ℤ)).trans this
  · have h1 : 2^n+1+2^(n+2) ≤ 2^(7*n+5) := by
      have a : 1 ≤ 2^n := Nat.one_le_two_pow
      have b : 2^(n+2) ≤ 2^(7*n+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have c : 2^n+1 ≤ 2^(7*n+4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have d : 2^(7*n+5) = 2*2^(7*n+4) := by rw [pow_succ]; ring
      omega
    exact (by exact_mod_cast h1 : ((2^n+1+2^(n+2) : ℕ) : ℤ) ≤ ((2^(7*n+5) : ℕ) : ℤ)).trans
      (hp _ le_rfl)
  · intro i hi
    push_cast
    rw [mulp]
    exact (p2 _ _ (by omega)).trans hW
  · intro i hi
    rw [e4, mulp]
    exact (p2 _ _ (by omega)).trans hW
  · have : (4 : ℤ) = 2^2 := by norm_num
    rw [this, mulp]
    exact (p2 _ _ (by omega)).trans hW
  · exact hp n (by omega)
  · have h1 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
    rw [h1]; exact hp (2*n) (by omega)
  · intro Mo hMo
    have h1 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : Mo ≤ 5 := by simpa using hMo
      have h6 : (Mo : ℤ) ≤ 5 := by exact_mod_cast this
      simp only [pow_zero, Nat.cast_one]
      linarith
    · have h2 : 2^(2*n+5) ≤ 2^(7*n+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2^(2*n+5) = 32*4^n := by rw [pow_add, h1]; ring
      have h4 : 4 ≤ 4^n := by
        calc 4 = 4^1 := by norm_num
          _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hn
      have key : 32*4^n ≤ 2^(7*n+5) := h3 ▸ h2
      have : (4*4^n+4*Mo+16 : ℕ) ≤ 2^(7*n+5) := by
        generalize 4^n = T at *
        generalize 2^(7*n+5) = Wv at *
        omega
      have h5 : ((4*4^n+4*Mo+16 : ℕ) : ℤ) ≤ ((2^(7*n+5) : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h5
      exact h5.trans (by exact_mod_cast hW)
  · intro j hj
    exact hp j (by omega)
  · intro j hj
    rw [e4]
    exact (p2 _ _ (by omega)).trans hW

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open Light Light.Filter2

theorem umfix_sites_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp = 2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
  have h : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (mid x hp); nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  unfold h2QSites outer
  omega

theorem umfix_c_cast (q : ℚ) (hq : q = 10107/1000) : ((q : ℚ) : ℝ) = (10107/1000 : ℝ) := by
  subst hq; push_cast; ring

end APSPResearch.Frontier

end
