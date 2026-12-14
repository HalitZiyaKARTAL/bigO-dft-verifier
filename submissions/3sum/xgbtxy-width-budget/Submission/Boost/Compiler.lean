/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompTime

namespace Boost
open RAM

theorem compile {r : ℚ} (hr : 0 < r)
    (h : ∀ κ : ℕ, ∃ t : Input κ → ℕ, Can Input.n Input.env t Input.out ∧
      ∃ a : ℝ, 0 ≤ a ∧ a < (r : ℝ) ∧ ∃ C : ℕ,
        ∀ u : Input κ, (t u : ℝ) ≤ C * ((u.n : ℝ)+2)^a) :
    EndStatement.ThreeSum.SolvedInTime r := by
  intro κ
  obtain ⟨t,hcan,a,ha,har,C,hC⟩ := h κ
  obtain ⟨p,d,k,hp⟩ := realizes hcan 0
  obtain ⟨T,hT,ht⟩ := time_bound hr ha har d k C
  obtain ⟨b,_,hb⟩ := space_width d hT
  refine ⟨program d p,b,T,hT,?_⟩
  intro n x hmag W hW
  let u : Input κ := ⟨n,x,fun i => hmag (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  obtain ⟨hw,hs⟩ := hb n W hW
  exact program_correct u hw (hp u _ (block_gt n d)) (T n) (ht n (t u) (hC u)) hs

end Boost
