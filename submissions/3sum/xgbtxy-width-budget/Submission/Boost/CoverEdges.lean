/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverNumbers

noncomputable section
open scoped Classical
open Finset
namespace Boost.Cone

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def splitPairs (z : Letter) : Finset (Letter × Letter) :=
  univ.filter (fun xy => label xy.1 + label xy.2 = label z)

theorem splitPairs_card : ∀ z, (splitPairs z).card = splits z := by decide +kernel

abbrev Cell := Σ z, ↥(splitPairs z)
def cellOut (c : Cell) : Letter := c.1
def cellL (c : Cell) : Letter := c.2.1.1
def cellR (c : Cell) : Letter := c.2.1.2
def cellFreq (c : Cell) := edgeMult c.1

theorem cell_left : ∀ a, (∑ c, if cellL c = a then cellFreq c else 0) = ends a := by
  decide +kernel

theorem cell_right : ∀ a, (∑ c, if cellR c = a then cellFreq c else 0) = ends a := by
  decide +kernel

theorem cell_output : ∀ a, (∑ c, if cellOut c = a then cellFreq c else 0) = counts a := by
  decide +kernel

theorem cell_sum : (∑ c, cellFreq c) = 120000000 := by decide +kernel
theorem cell_size : Fintype.card Cell = 62 := by decide +kernel
theorem cell_add (c : Cell) : label (cellL c) + label (cellR c) = label (cellOut c) :=
  (mem_filter.mp c.2.2).2

theorem label_inj : Function.Injective label := by
  unfold Function.Injective
  decide +kernel

theorem cell_inj (c d : Cell) (hx : cellL c = cellL d) (hy : cellR c = cellR d) : c = d := by
  have hz : cellOut c = cellOut d := label_inj (by rw [← cell_add, ← cell_add d, hx, hy])
  rcases c with ⟨z, c⟩
  rcases d with ⟨w, d⟩
  change z = w at hz
  subst w
  exact congrArg (Sigma.mk z) (Subtype.ext (Prod.ext hx hy))

theorem cast_inj {p : ℕ} [Fact p.Prime] (hp : 110 < p) :
    Function.Injective (fun i => (label i : ZMod p)) := by
  intro i j h
  have hb : ∀ a, label a < 110 := by decide +kernel
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ((hb i).trans hp), ZMod.val_natCast_of_lt ((hb j).trans hp)] at he
  exact label_inj he

def edgeSet (m : ℕ) := wordsOfType (length m) (fun c => cellFreq c * m)
abbrev Edge (m : ℕ) := ↥(edgeSet m)

variable {m : ℕ}

def leftWord (e : Edge m) : Word m := cellL ∘ e.val
def rightWord (e : Edge m) : Word m := cellR ∘ e.val
def targetWord (e : Edge m) : Word m := cellOut ∘ e.val

theorem edge_add (e : Edge m) : (domain m).add (leftWord e) (rightWord e) (targetWord e) :=
  fun i => cell_add (e.val i)

theorem edge_inj {e d : Edge m} (hl : leftWord e = leftWord d) (hr : rightWord e = rightWord d) :
    e = d := by
  apply Subtype.ext
  funext i
  exact cell_inj _ _ (congrFun hl i) (congrFun hr i)

theorem edge_role (e : Edge m) (role : Cell → Letter) (freq : Letter → ℕ)
    (h : ∀ a, (∑ c, if role c = a then cellFreq c else 0) = freq a) :
    role ∘ e.val ∈ typed m freq := by
  refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
  have hs := hist_sum (show e.val ∈ wordsOfType (length m) (fun c => cellFreq c * m) from e.2)
    (fun c => if role c = a then (1 : ℕ) else 0)
  rw [← h, sum_mul]
  simpa only [Function.comp_apply, sum_boole, Nat.cast_id, smul_eq_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul] using hs

theorem edge_left (e : Edge m) : leftWord e ∈ typed m ends := edge_role e cellL ends cell_left
theorem edge_right (e : Edge m) : rightWord e ∈ typed m ends := edge_role e cellR ends cell_right
theorem edge_target (e : Edge m) : targetWord e ∈ typed m counts :=
  edge_role e cellOut counts cell_output

theorem typed_eq (m : ℕ) (freq : Letter → ℕ) :
    typed m freq = wordsOfType (length m) (fun a => freq a * m) := by
  ext w
  simp only [typed, wordsOfType, mem_filter]

theorem typed_prod {freq : Letter → ℕ} {w : Word m} (hw : w ∈ typed m freq) (g : Letter → ℕ) :
    (∏ i, g (w i)) = (∏ a, g a ^ freq a)^m := by
  rw [typed_eq] at hw
  rw [hist_prod hw g, ← prod_pow]
  exact prod_congr rfl (fun _ _ => pow_mul _ _ _)

theorem cell_prod : (∏ c, cellFreq c ^ cellFreq c) = ∏ i, edgeMult i ^ counts i := by
  rw [← prod_fiberwise univ cellOut (fun c => cellFreq c ^ cellFreq c)]
  refine prod_congr rfl (fun a _ => ?_)
  have he := cell_output a
  rw [← sum_filter] at he
  rw [← he, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl (fun c hc => ?_)
  rw [← (mem_filter.mp hc).2]
  rfl

theorem typed_bound (f : Letter → ℕ) (k : ℕ) (hf : ∑ a, f a = 120000000)
    (hp : ∀ a, 0 < f a)
    (hc : 120000000 ^ 120000000 ≤ 2^(k*120) * (∏ i, f i ^ f i)) (m : ℕ) :
    (typed m f).card ≤ 2^(k*(120*m)) := by
  have hh := words_weight_upper (length m) (fun a => f a * m) f
  have hprod : (∏ a, f a ^ (f a * m)) = (∏ a, f a ^ f a)^m := by
    rw [← prod_pow]; exact prod_congr rfl (fun _ _ => pow_mul _ _ _)
  rw [hf, hprod, length, pow_mul] at hh
  have hn := Nat.pow_le_pow_left hc m
  rw [mul_pow, ← pow_mul 2, mul_assoc] at hn
  rw [typed_eq]
  exact Nat.le_of_mul_le_mul_right (hh.trans hn)
    (Nat.pow_pos (prod_pos fun a _ => Nat.pow_pos (hp a)))

theorem source_bound (m : ℕ) : (typed m ends).card ≤ 2^(1379020*(120*m)) :=
  typed_bound ends _ (by decide +kernel) (by decide +kernel) source_numeric m

theorem output_bound (m : ℕ) : (typed m counts).card ≤ 2^(2194674*(120*m)) :=
  typed_bound counts _ (by decide +kernel) (by decide +kernel) output_numeric m

theorem split_bound (z : Word m) (hz : z ∈ typed m counts) :
    (((typed m ends) ×ˢ (typed m ends)).filter (fun xy => (domain m).add xy.1 xy.2 z)).card ≤
      2^(555584*(120*m)) := by
  let S := ((typed m ends) ×ˢ (typed m ends)).filter (fun xy => (domain m).add xy.1 xy.2 z)
  let code (e : ↥S) (i : Fin (length m)) : ↥(splitPairs (z i)) :=
    ⟨(e.val.1 i, e.val.2 i), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp e.2).2 i⟩⟩
  have hi : Function.Injective code := by
    intro e d h
    apply Subtype.ext
    exact Prod.ext (funext fun i => congrArg (fun x => x.val.1) (congrFun h i))
      (funext fun i => congrArg (fun x => x.val.2) (congrFun h i))
  have he := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Fintype.card_pi] at he
  simp only [Fintype.card_coe, splitPairs_card] at he
  rw [typed_prod hz splits] at he
  have hn := Nat.pow_le_pow_left splits_numeric m
  rw [← pow_mul, mul_assoc] at hn
  exact he.trans hn

theorem edge_lower (hm : 0 < m) :
    2^(2750256*(120*m)) ≤ (length m + 1)^62 * Fintype.card (Edge m) := by
  have hfreq : (∑ c, cellFreq c * m) = length m := by rw [← sum_mul, cell_sum]; rfl
  have hprod : (∏ c, (cellFreq c * m) ^ (cellFreq c * m)) =
      (∏ i, edgeMult i ^ counts i)^m * m^(length m) := by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hfreq]
    rw [← cell_prod, ← prod_pow]
    exact congrArg (· * m^length m) (prod_congr rfl fun _ _ => pow_mul _ _ _)
  have hh := words_weight_lower _ hfreq
  rw [cell_size, hprod] at hh
  have hl : (length m) ^ (length m) = (120000000^120000000)^m * m^(length m) := by
    unfold length
    rw [mul_pow, pow_mul]
  rw [hl] at hh
  have hc := Nat.pow_le_pow_left edges_numeric m
  rw [mul_pow, ← pow_mul, mul_assoc] at hc
  have hp : ∀ i, 0 < edgeMult i := by decide +kernel
  have h := (Nat.mul_le_mul_right (m^length m) hc).trans hh
  rw [mul_assoc] at h
  rw [Fintype.card_coe]
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos
    (Nat.pow_pos (prod_pos fun i _ => Nat.pow_pos (hp i))) (Nat.pow_pos hm))

end Boost.Cone
