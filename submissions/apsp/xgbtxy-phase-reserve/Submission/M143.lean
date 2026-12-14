import Submission.M4
import Submission.M70

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true


/-!
# H2 / Q3, bank fill F1b `dict`, seed: two calls in a row

`h2q3k1bs_two`: the body `call p₁ a₁ x₁ ;; call p₂ a₂ x₂` as an `IMeets` from the two callees. The
second call must not read the local `x₁`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_two {lim : Limits} {P : Program} {d p p₁ p₂ x₁ x₂ : ℕ} {a₁ a₂ : List Expr}
    {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {vals₁ vals₂ : List ℤ} {T₁ T₂ : ℕ}
    {R₁ : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    {R₂ : (ℕ → ℤ) → Set ℤ → ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : P[p]? = some (.call p₁ a₁ x₁ ;; .call p₂ a₂ 0))
    (hd : d < lim.depth)
    (h₁ : IMeets lim P p₁ (d+1) vals₁ μ r T₁ R₁)
    (ha₁ : (∀ e ∈ a₁, e.Safe lim ⟨frame l, μ⟩) ∧ a₁.map (·.val ⟨frame l, μ⟩) = vals₁)
    (hr₁ : ∀ e ∈ a₁, OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (ha₂ : ∀ ret m (r' : Set ℤ), (∀ e ∈ a₂, e.Safe lim ⟨frame (setLocal l x₁ ret), m⟩) ∧
      a₂.map (·.val ⟨frame (setLocal l x₁ ret), m⟩) = vals₂)
    (hr₂ : ∀ ret m (r' : Set ℤ), ∀ e ∈ a₂,
      OracleNativeExpressionReads ⟨frame (setLocal l x₁ ret), m⟩ r' e)
    (h₂ : ∀ ret m (r' : Set ℤ), R₁ ret m r' → IMeets lim P p₂ (d+1) vals₂ m r' T₂ (R₂ m r')) :
    IMeets lim P p d l μ r ((a₁.map Expr.cost).sum+2+T₁+((a₂.map Expr.cost).sum+2+T₂))
      (fun ret out r'' => ∃ ret₁ m r', R₁ ret₁ m r' ∧ R₂ m r' ret out r'') := by
  refine IMeets.of_body hp ?_
  refine IEnds.callToThen h₁ ha₁ hr₁ hd (by omega) ?_
  intro ret m r' hR
  refine IEnds.callTo (h₂ ret m r' hR) (ha₂ ret m r') (hr₂ ret m r') hd (by omega) ?_
  intro ret₂ μ' r'' hq
  refine ⟨ret, m, r', hR, ?_⟩
  have h0 : frame (setLocal (setLocal l x₁ ret) 0 ret₂) 0 = ret₂ := by
    generalize setLocal l x₁ ret = l'
    cases l' <;> simp [frame]
  show R₂ m r' (frame (setLocal (setLocal l x₁ ret) 0 ret₂) 0) μ' r''
  rw [h0]
  exact hq

end

end Frontier
end APSPResearch

end
