import Statement

/-! Controls for the contingency-tables statement (Big O Speedrun, verifier #321; the exponent `p` since verifier #371).
Not trusted: they show that `Bound` means what the board says.
1. `bound_mono`: a larger constant is a weaker claim, at the same exponent.
2. `bound_17_80000_iff`: `Bound 17 80000` is EcoDataLab's theorem
   `Math115.IdealRepairRefinement.feasibleChain_poincare_d17_refined` (d851f005), its type written out over the
   statement's constants (at universe 0), term for term (80000 = 128 * 5^4).
3. `not_bound_zero`: the statement is not vacuous: on a 2-by-2 instance with all margins 1 the chain has two states,
   and an observable with two values has positive variance, so `Bound p 0` fails for every `p`.
4. `bound_mono_exp`: a larger exponent is a weaker claim, at the same constant (`d >= 10 >= 1`; a constant `A <= 0`
   gives no true `Bound p A`). So the board's order (a smaller `p` first, then a smaller `A`) ranks a stronger claim
   first. -/

namespace BigOSpeedrun.ContingencyTables.Validation

open OAI.ContingencyTables OAI.CommonBasesFPRAS OAI.ContingencyTables.CompletionCounts
open Math115.IdealOracleScales
open Math115.ReducedSmallChain Math115.PhysicalStateNonempty
open OAI.ContingencyTables.SmallGraphProfiles OAI.ContingencyTables.PhysicalCompletionFibres
open OAI.ContingencyTables.FirstPaperProfiles OAI.ContingencyTables.FirstPaperPhysicalMarginal
open OAI.ContingencyTables.PaddedCompletions OAI.ContingencyTables.SmallContextCoordinates
open OAI.ContingencyTables.SmallContextFibres OAI.ContingencyTables.SmallContextEnumeration
open OAI.ContingencyTables.RowMajorEnumeration
open scoped BigOperators

section Chain
variable {X : Type*} [Fintype X] (C : FiniteChain X)

/-- The stationary law (from reversibility and stochastic rows); as `FiniteChain.stationary` in openai/math. -/
theorem stationary' (y : X) : ∑ x, C.π x * C.P x y = C.π y := by
  simp_rw [C.reversible]
  rw [← Finset.mul_sum, C.stochastic, mul_one]

/-- The energy as a Dirichlet form; as `FiniteChain.energy_eq` in openai/math. -/
theorem energy_eq' (f : X → ℝ) : C.energy f = (∑ x, ∑ y, C.π x * C.P x y * (f x - f y) ^ 2) / 2 := by
  have h₁ : (∑ x, ∑ y, C.π x * C.P x y * (f x) ^ 2) = ∑ x, C.π x * f x * f x := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, C.stochastic, one_mul]
    apply Finset.sum_congr rfl; intro x _; ring
  have h₂ : (∑ x, ∑ y, C.π x * C.P x y * (f y) ^ 2) = ∑ x, C.π x * f x * f x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, stationary' C]
    apply Finset.sum_congr rfl; intro x _; ring
  have h₃ : (∑ x, ∑ y, C.π x * C.P x y * (f x * f y)) = ∑ x, C.π x * f x * C.apply f x := by
    unfold FiniteChain.apply
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  have he (x y : X) : C.π x * C.P x y * (f x - f y) ^ 2 =
      C.π x * C.P x y * (f x) ^ 2 + C.π x * C.P x y * (f y) ^ 2 - 2 * (C.π x * C.P x y * (f x * f y)) := by ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h₁, h₂, h₃]
  unfold FiniteChain.energy FiniteChain.inner
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem energy_nonneg' (f : X → ℝ) : 0 ≤ C.energy f := by
  rw [energy_eq' C]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  exact mul_nonneg (mul_nonneg (C.positive x).le (C.nonnegative x y)) (sq_nonneg _)

/-- An observable that differs at two states has positive variance (π > 0). -/
theorem variance_pos {a b : X} (hab : a ≠ b) (f : X → ℝ) (hf : f a ≠ f b) : 0 < C.variance f := by
  unfold FiniteChain.variance FiniteChain.inner
  set m := C.mean f
  have hnn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ C.π x * (f x - m) * (f x - m) := fun x _ => by
    have := (C.positive x).le; nlinarith [sq_nonneg (f x - m)]
  by_contra hle
  have h0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hnn)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 a (Finset.mem_univ _)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 b (Finset.mem_univ _)
  have hpa := C.positive a; have hpb := C.positive b
  have ha' : f a - m = 0 := by
    have : C.π a * ((f a - m) * (f a - m)) = 0 := by rw [← mul_assoc]; exact ha
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpa.ne'
    · exact mul_self_eq_zero.mp h
  have hb' : f b - m = 0 := by
    have : C.π b * ((f b - m) * (f b - m)) = 0 := by rw [← mul_assoc]; exact hb
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpb.ne'
    · exact mul_self_eq_zero.mp h
  exact hf (by linarith)

end Chain

theorem bound_mono {p : ℕ} {A B : ℚ} (hAB : A ≤ B) (h : Bound p A) : Bound p B := by
  intro I J _ _ _ _ r c htotal H
  refine (h r c htotal H).trans ?_
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg' _ H)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) (by positivity)

theorem bound_17_80000_iff : Bound 17 80000 ↔
    ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
      (r : I → ℕ) (c : J → ℕ) (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ),
      (feasibleChain r c htotal).variance H ≤
        ((128 * 5^4 : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ)^17) *
          (feasibleChain r c htotal).energy H := by
  have h : ((80000 : ℚ) : ℝ) = 128 * 5 ^ 4 := by norm_num
  simp only [Bound, h]

/-- A state from a table: the construction of `Math115.PhysicalStateNonempty.states_nonempty_of_table`
(EcoDataLab d851f005, formal/Math115/PhysicalStateNonempty.lean lines 60-112), copied, ending in the state itself. -/
noncomputable def stateOfTable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (X : Table r c) : States r c U L := by
  let small := firstPaperSmall r c U
  let B := capacity r c U L
  let Y := paddedTable small L X
  have hB : ∀ i j, small i j = true → B i j = U := capacity_small r c U L
  have hR : ∀ i, smallRow small Y.val i ≤ r i := by
    intro i
    calc
      _ = ∑ j, if small i j then X.val i j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        cases hs : small i j <;> simp [Y, paddedTable, hs]
      _ ≤ ∑ j, X.val i j := Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
      _ = _ := X.property.1 i
  have hC : ∀ j, smallColumnView small Y.val j ≤ c j := by
    intro j
    calc
      _ = ∑ i, if small i j then X.val i j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        cases hs : small i j <;> simp [Y, paddedTable, hs]
      _ ≤ ∑ i, X.val i j := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = _ := X.property.2 j
  have hY : ∀ i j, small i j = true → Y.val i j ≤ U := by
    intro i j hs
    change X.val i j + (if small i j then 0 else L) ≤ U
    simpa only [hs, ite_true, Nat.add_zero] using small_entry_le r c U X i j hs
  let x : Cells small → Fin (U + 1) :=
    fun a => ⟨Y.val a.val.1 a.val.2, Nat.lt_succ_of_le (hY _ _ a.property)⟩
  let p : Profiles small B :=
    ⟨choiceProfile small B U hB x, Or.inl (choiceProfile_balanced small B U hB x)⟩
  let Z : CompletionFibre small B r (fun i => r i + rowLargeCount small i * L)
      c (fun j => c j + columnLargeCount small j * L) (naturalProfile p.val) := by
    refine ⟨⟨(Y.val, Y.val), Y.property⟩, hR, hC, ?_, ?_, ?_⟩
    · intro i j hs
      constructor
      · rfl
      · change Y.val i j = B i j - (U - Y.val i j)
        rw [hB i j hs, Nat.sub_sub_self (hY i j hs)]
    · intro _ _ _
      rfl
    · intro i j _
      exact paper_residual_capacity r c (dimensionAllowance (I := I) (J := J)) L U
        dimension_le_allowance ⟨Y, hR, hC⟩ i j
  have hp : 0 < hardMarginal small B r c L (naturalProfile p.val) := by
    rw [hardMarginal_eq_fibre_card small B r c L _ (naturalProfile_bounded p.val)]
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (CompletionFibre small B r
      (fun i => r i + rowLargeCount small i * L) c
      (fun j => c j + columnLargeCount small j * L) (naturalProfile p.val)) from ⟨Z⟩)
  exact ⟨p, hp⟩

/-- On a small cell, the state's row view is the table entry. -/
theorem stateOfTable_val {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (X : Table r c) (a : Cells (firstPaperSmall r c U)) :
    ((stateOfTable r c U L X).val.val (a, false)).val = X.val a.val.1 a.val.2 := by
  have hs : firstPaperSmall r c U a.val.1 a.val.2 = true := a.property
  simp [stateOfTable, choiceProfile, paddedTable, hs]

/-- `Bound p 0` fails: on `Fin 2 × Fin 2` with all margins 1 the two permutation tables give two states, and the
indicator of one of them has positive variance, while `Bound p 0` would bound it by `0`. -/
theorem not_bound_zero (p : ℕ) : ¬ Bound p 0 := by
  intro h
  let r : Fin 2 → ℕ := fun _ => 1
  have htotal : ∑ i, r i = ∑ j, r j := rfl
  let X₁ : Table r r := ⟨fun i j => if i = j then 1 else 0, by refine ⟨?_, ?_⟩ <;> decide⟩
  let X₂ : Table r r := ⟨fun i j => if i = j then 0 else 1, by refine ⟨?_, ?_⟩ <;> decide⟩
  have hU : 1 < cutoff (I := Fin 2) (J := Fin 2) := by
    simp only [cutoff, idealU, dimensionAllowance, Fintype.card_fin]; norm_num
  have hsmall : firstPaperSmall r r (cutoff (I := Fin 2) (J := Fin 2)) (0 : Fin 2) (0 : Fin 2) = true := by
    simp [firstPaperSmall, r, hU]
  let s₁ : IdealStates r r := stateOfTable r r _ _ X₁
  let s₂ : IdealStates r r := stateOfTable r r _ _ X₂
  have hne : s₁ ≠ s₂ := by
    intro he
    have := congrArg (fun s : IdealStates r r => (s.val.val (⟨((0 : Fin 2), (0 : Fin 2)), hsmall⟩, false)).val) he
    simp only [s₁, s₂] at this
    rw [stateOfTable_val, stateOfTable_val] at this
    simp [X₁, X₂] at this
  let H : IdealStates r r → ℝ := fun s => if s = s₁ then 1 else 0
  have hH : H s₁ ≠ H s₂ := by simp [H, Ne.symm hne]
  have hpos := variance_pos (feasibleChain r r htotal) hne H hH
  have hb := h r r htotal H
  simp only [Rat.cast_zero, zero_mul] at hb
  linarith

theorem bound_mono_exp {p q : ℕ} {A : ℚ} (hpq : p ≤ q) (h : Bound p A) : Bound q A := by
  rcases le_or_gt A 0 with hA | hA
  · exact (not_bound_zero p (bound_mono hA h)).elim
  intro I J _ _ _ _ r c htotal H
  refine (h r c htotal H).trans ?_
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg' _ H)
  have hd : (1 : ℝ) ≤ (dimensionAllowance (I := I) (J := J) : ℝ) := by
    have : 1 ≤ dimensionAllowance (I := I) (J := J) := by unfold dimensionAllowance; omega
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hpq) (by exact_mod_cast hA.le)


end BigOSpeedrun.ContingencyTables.Validation

#print axioms BigOSpeedrun.ContingencyTables.Validation.bound_mono
#print axioms BigOSpeedrun.ContingencyTables.Validation.bound_17_80000_iff
#print axioms BigOSpeedrun.ContingencyTables.Validation.not_bound_zero
#print axioms BigOSpeedrun.ContingencyTables.Validation.bound_mono_exp
