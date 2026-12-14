/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairChoices
import Submission.Boost.PairCollision

noncomputable section
open scoped Classical
open Finset ThreeSum.TernaryPairedPotential
namespace Boost

variable {n d j p l m g : ℕ} {D : Domain}

namespace Paired

abbrev event [Fact p.Prime] (M : Menu p m d) (A : (Fin m ⊕ Fin m) → Fin d → ℤ)
    (r : (Fin m ⊕ Fin m) → ZMod p) (a : Fin M.len) : Prop :=
  ∀ i, ∑ k, M.row a k * (A ((Fintype.equivFin (Fin m ⊕ Fin m)).symm i) k : ZMod p) =
    r ((Fintype.equivFin (Fin m ⊕ Fin m)).symm i)

theorem event_card [Fact p.Prime] (M : Menu p m d) (A : (Fin m ⊕ Fin m) → Fin d → ℤ)
    (r : (Fin m ⊕ Fin m) → ZMod p) (hb : ∀ i k, (A i k).natAbs ≤ g)
    (hdet : (2*m).factorial*g^(2*m) < p) (hw : 0 < rowWeight A) :
    p^(2*m) * (univ.filter (event M A r)).card ≤ 2*M.len := by
  let e := (Fintype.equivFin (Fin m ⊕ Fin m)).symm
  have hc : Fintype.card (Fin m ⊕ Fin m) = 2*m := by
    rw [Fintype.card_sum,Fintype.card_fin,two_mul]
  have hind : LinearIndependent (ZMod p) (fun i k => (A i k : ZMod p)) := by
    apply mod_independent_of_rowWeight_pos A hw
    exact minor_small_of_entry_bound _ g (fun _ _ => hb _ _) (by rwa [hc])
  have h := M.even _ hc.le _ (hind.comp e e.injective) (fun i => r (e i))
  exact (congrArg (fun k => p^k * (univ.filter (event M A r)).card) hc.symm).le.trans h

end Paired

open Paired in
theorem potential_sum_le (C : Cover l D) [Fact C.p.Prime] (T : Trial n d) (G : Rows C.p j d)
    (M : Menu C.p m d) (hb : T.Bounded g) (hdet : (2*m).factorial*g^(2*m) < C.p) :
    C.p^(2*m) * (∑ a, potential C T (step G (M.row a)) m) ≤
      2*M.len*(C.maps*2^(2194680*l)*2^(555584*l*m)*potential C T G m) := by
  let old := bundles C T G m ×ˢ extensions C m
  let next := fun a => bundles C T (step G (M.row a)) m
  let w := fun bc : Bundle C n j m × Extension C m => rowWeight (endpoints T bc.1.2)
  let test := fun bc : Bundle C n j m × Extension C m =>
    event M (endpoints T bc.1.2) (residues bc.2)
  have hin (a) (x) (hx : x ∈ next a) : cut x ∈ old ∧ test (cut x) a := by
    obtain ⟨hs,hr⟩ := cut_mem hx
    exact ⟨hs,fun i => hr _⟩
  have he (bc) (hbc : bc ∈ old) (hw : 0 < w bc) :
      C.p^(2*m) * (univ.filter (test bc)).card ≤ 2*M.len :=
    event_card M _ _ (endpoints_bounded hb (mem_product.mp hbc).1) hdet hw
  have h := sum_candidates_le old next cut cut_injective w test hin (C.p^(2*m)) (2*M.len) he
  simp only [potential_eq]
  apply h.trans
  apply Nat.mul_le_mul_left
  unfold old w
  rw [sum_product,mul_sum]
  apply sum_le_sum
  intro b _
  dsimp only
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (extensions_card C m)

end Boost
