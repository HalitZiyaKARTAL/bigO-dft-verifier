import Submission.Sharp.ProgramTop
import Submission.Sharp.UniformZSolve

set_option autoImplicit false

/-! # Instantiating the uniform sharing program with a fixed signed device -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Abel.Shared
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 2600

attribute [local irreducible] digit rounds count budget dense Branch.tags tower load

namespace Share

theorem sizes (α β : Type) [Fintype α] [Fintype β] (d : ℕ) :
    ∃ h c, Large α β h ∧ d ≤ h ∧ h ≤ c ∧ stages h + 1 ≤ c ∧
        280 ≤ c ∧ 12*factor α ≤ c := by
  let h := 100 + (symbols α + 5) + 3*(Fintype.card α+1) +
    (load α + 2) + Fintype.card (α ⊕ β) + d
  refine ⟨h, h + (stages h + 1) + 280 + 12*factor α, ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    unfold h <;> omega
end Share

theorem shared_of_solve (solve : Share.Solve) : ∃ c, 1 ≤ c ∧ SharedTop c := by
  obtain ⟨α,β,fa,da,fb,db,V,sign,pa,pb,ratio⟩ := Trit.devices (dense*digit)
  let _ := Fintype.card_pos_iff.mp pa
  let _ := Fintype.card_pos_iff.mp pb
  obtain ⟨d,_,pr⟩ := programTop
  obtain ⟨k,c,g,dk,kc,high,low,rate⟩ := Share.sizes α β d
  refine ⟨c,le_trans (by decide) low,?_⟩
  intro ι b D T U X C J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    s G t y x z j q B ord A pos group hq hb ho big wide size key root unity regime fit child
    S Z a h cap few lines guided
  have l (i) := kc.trans (big i)
  have p : Share.Equipment α β k c A q B s G t := by
    refine ⟨⟨g,l,hq,hb,t.size,t.positive,?_⟩,group,size,wide,pos,high,low,rate,child⟩
    exact y.size.small.mono fun i => (Share.slots_top g (l i) high).trans (fit i)
  have small := p.pack.small (dk.trans (Share.Pack.tier (h := k)))
  obtain ⟨r⟩ := pr (s:=s) (G:=G) (x:=x) (j:=j) (S:=S)
    (a:=fun i => (a i).slots) (h:=h) (cap:=cap)
    group hq ho (fun i => dk.trans (l i)) key root unity small few guided
  have u := solve (V:=V) (x:=x) (z:=z) (y:=y) (j:=j) (S:=S)
    (P:=fun i => (a i).P) (goal:=fun i => (a i).sign) sign ratio p regime fit lines r
  simp only [Request.realize] at u
  exact u
end
end Sharp.Uniform.Zed
