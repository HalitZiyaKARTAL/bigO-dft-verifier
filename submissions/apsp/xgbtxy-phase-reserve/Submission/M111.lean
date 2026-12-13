import Submission.M110

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open private leafActions validAction ReplayTree.leaves leafMenu leafActions_guards
  from Submission.M6

namespace APSP.PriceCertificate.MixShapeCheck

/-! Every decoded menu action passed `leafActions`, hence `validAction`, which already gives all the
shape conditions except `a ≤ 1`.  That one is certified on the raw leaf actions. -/

/-- The only shape condition `validAction` does not imply. -/
def rawOk (tree : ReplayTree) : Bool :=
  (ReplayTree.leaves tree).all fun leaf => leaf.actions.all fun a => decide (a.a ≤ 1)

theorem leafActions_eq (g : Geometry) (node : ReplayLeaf) (row : List Action)
    (h : leafActions g node = .ok row) : row = node.actions := by
  simp only [leafActions] at h
  split at h
  · contradiction
  · exact (Except.ok.inj h).symm

theorem menu_row_leaf (g : Geometry) (tree : ReplayTree) (row : List Action)
    (hm : row ∈ decodedMenu g tree) :
    ∃ node ∈ (ReplayTree.leaves tree), leafActions g node = .ok row := by
  unfold decodedMenu leafMenu at hm
  obtain ⟨node, hn, ha⟩ := List.mem_filterMap.mp hm
  cases he : leafActions g node with
  | error err => simp [he, Except.toOption] at ha
  | ok r =>
    have eq : r = row := Option.some.inj (by simpa [he, Except.toOption] using ha)
    exact ⟨node, hn, by rw [he, eq]⟩

/-- Generic: every decoded menu action is valid, and is one of the raw leaf actions. -/
theorem menu_action_valid (g : Geometry) (tree : ReplayTree) (b : MenuAction g tree) :
    validAction g b.action ∧ ∃ node ∈ (ReplayTree.leaves tree), b.action ∈ node.actions := by
  have key : ∀ row ∈ decodedMenu g tree, ∀ a ∈ row,
      validAction g a ∧ ∃ node ∈ (ReplayTree.leaves tree), a ∈ node.actions := by
    intro row hrow a ha
    obtain ⟨node, hn, he⟩ := menu_row_leaf g tree row hrow
    exact ⟨(leafActions_guards g node _ he).2 a ha, node, hn, by rwa [leafActions_eq g node _ he] at ha⟩
  exact key _ (List.get_mem _ b.1) _ (List.get_mem _ b.2)

theorem hshape_hvalid_of_rawOk (g : Geometry) (tree : ReplayTree) (h : rawOk tree = true)
    (b : MenuAction g tree) :
    (b.action.depth < g.sizes.length ∧ b.action.depth + b.action.owners.length = g.sizes.length) ∧
    0 < b.action.a ∧ b.action.a ≤ 1 ∧ 1 ≤ b.action.k ∧
      ∀ u ∈ b.action.owners, 0 ≤ u ∧ u ≤ 1 := by
  obtain ⟨hv, node, hn, hmem⟩ := menu_action_valid g tree b
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hv
  have hle : b.action.a ≤ 1 := by
    have := List.all_eq_true.mp (List.all_eq_true.mp h node hn) _ hmem
    simpa using this
  refine ⟨⟨h1, h2⟩, h4, hle, h5.le, fun u hu => ?_⟩
  have := List.all_eq_true.mp h6 u hu
  simp only [decide_eq_true_eq] at this
  exact ⟨this.1.le, this.2.le⟩

theorem concrete_rawOk : rawOk node_root = true := by decide +kernel

theorem concrete_hshape : ∀ b : MenuAction geometry node_root,
    0 < b.action.a ∧ b.action.a ≤ 1 ∧ 1 ≤ b.action.k ∧
      ∀ u ∈ b.action.owners, 0 ≤ u ∧ u ≤ 1 :=
  fun b => (hshape_hvalid_of_rawOk _ _ concrete_rawOk b).2

theorem concrete_hvalid : ∀ b : MenuAction geometry node_root,
    b.action.depth < geometry.sizes.length ∧
      b.action.depth + b.action.owners.length = geometry.sizes.length :=
  fun b => (hshape_hvalid_of_rawOk _ _ concrete_rawOk b).1

end APSP.PriceCertificate.MixShapeCheck
#print axioms APSP.PriceCertificate.MixShapeCheck.concrete_hshape
#print axioms APSP.PriceCertificate.MixShapeCheck.concrete_hvalid

end
