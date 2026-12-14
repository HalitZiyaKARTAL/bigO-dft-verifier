import Submission.M142
import Submission.M147
import Submission.M4

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the aggregated array is `h2q3mrX` (`mrc_X_eq`), and the count matrices
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

open Classical in
theorem mrc_X_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) {t : ℕ} (ht : t < o.D.tags) {cc : ℕ}
    (hcc : cc < o.D.cols) (k : ℕ) :
    mrqXk σ.mem (mrcBi o w) o.D.count (o.D.bank+t*(o.D.cols*o.D.count)+cc) o.D.cols k =
      ∑ β ∈ Finset.univ.filter (fun β : o.D.Base =>
        h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) = (k : ℤ)), mem (o.D.cell t (o.D.rank β).val cc) := by
  obtain ⟨hb, hd⟩ := mrc_envBank o mem live I.hE
  have h2 := I.hr0
  have h3 := mrc_r0_fr o mem live I.hE
  unfold mrqXk
  rw [← Fin.sum_univ_eq_sum_range (fun r' => if σ.mem (mrcBi o w+r') = (k : ℤ) then
    σ.mem (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r') else 0) o.D.count]
  rw [← Equiv.sum_comp (mrcRankE o.D)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hbv := S.bi_val (mrcRankE o.D β)
  rw [Equiv.symm_apply_apply] at hbv
  have hcell : σ.mem (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*(mrcRankE o.D β).val) =
      mem (o.D.cell t (o.D.rank β).val cc) := by
    have hlt := mrc_cell_lt o ht (mrcRankE o.D β).isLt hcc hb
    rw [S.low _ (by omega)]
    congr 1
    unfold H2ADict.cell
    rw [mrcRankE_apply]; ring
  rw [hbv, hcell]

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
# H2 / Q3, marg `run` `pre`: the slot words of a record (`mrc_slotv`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem mrc_slotv {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (s : Fin o.ng) (hs : s₀ ≤ s.val)
    (hs' : s.val < s₁) (t : ℕ) (ht : t < o.O.keys (o.gs s)) (f : Fin o.F)
    (hnn : 0 ≤ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val)) :
    ∃ pn kn : ℕ, mem (o.descPtr s+2+2*f.val) = (pn : ℤ) ∧ mem (o.keyPtr s+t*(2*o.F)+2*f.val) = (kn : ℤ) ∧
      σ.mem (o.descPtr s+2+2*f.val) = (pn : ℤ) ∧ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val) = (kn : ℤ) ∧
      (pn, kn) ∈ h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) ∧
      σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f) =
        (((h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf (pn, kn) : ℕ) : ℤ) := by
  obtain ⟨p, ω, hseg, h1, -, -, -, -, h6⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC s hs hs'
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -, hkb, -⟩ := hrec s
  have hfa : o.r₀ ≤ w := by
    have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; have := mrc_r0_fr o mem live I.hE; omega
  have hkey : ∀ i, i < 2*o.F → o.keyPtr s+t*(2*o.F)+i < o.r₀ := fun i hi => by
    have : (t+1)*(2*o.F) ≤ o.O.keys (o.gs s)*(2*o.F) := Nat.mul_le_mul_right _ ht
    nlinarith
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by omega)
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  have hnn' : 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) := by
    rw [← hlow _ (hkey _ (by have := f.isLt; omega))]; exact hnn
  obtain ⟨κ, hκ, hκs⟩ := h6 t ht f hnn'
  have w0 : mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    have := hκs 0 (by simp [h2Q3RawKeyWords])
    simpa [h2Q3RawKeyWords] using this
  have hdl : σ.mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    rw [hlow _ (by have := f.isLt; omega)]; exact d0
  have hkl : σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    rw [hlow _ (hkey _ (by have := f.isLt; omega))]; exact w0
  have hsl : mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f =
      mrcKtF o τ cl w f+(p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1 := by
    unfold mrqSlot
    rw [hdl, hkl]
    simp [mrcPwF]
  have htab := S.tabs f
  have hm := h2q3mm_slot_mem ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
    (o.smp τ cl f) (p f) (ω f) (h1 f) κ hκ
  have hk := htab.1 (p f) κ.1
  rw [if_pos hm] at hk
  refine ⟨(p f).val, h2Q3WordCode κ.1, d0, w0, hdl, hkl, hm, ?_⟩
  rw [hsl]
  exact hk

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
# H2 / Q3, marg `run` `pre`: the count matrices of the map tables are `h2Q3MMat` (`mrc_cnt_eq`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

open Classical in
theorem mrc_cnt_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) {μ : ℕ → ℤ}
    {um : ℕ} (htab : ∀ (i : Fin (h2Q3MProf U ρ).length) (p : A.Pre),
      μ (um+i.val*(U.catalog A.j).length+p.val) = h2Q3MMap U A ρ S ((h2Q3MProf U ρ).get i) p)
    (j i : ℕ) (hi : i < (h2Q3MProf U ρ).length) :
    h2Q3MCnt μ um (U.catalog A.j).length j i = h2Q3MMat U A ρ S j i := by
  unfold h2Q3MCnt h2Q3MMat
  have e : List.range (U.catalog A.j).length = (List.finRange (U.catalog A.j).length).map Fin.val :=
    by first | exact (List.finRange_map_get _ ).symm | simp
  rw [e, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun p _ => ?_)
  have h1 := htab ⟨i, hi⟩ p
  have h2 : (h2Q3MProf U ρ).getD i (fun _ => none) = (h2Q3MProf U ρ).get ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [Function.comp, h2, ← h1]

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
# H2 / Q3, marg `run` `pre`: the blocks' value is `h2q3mrCV` (`mrc_val_eq`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

set_option maxHeartbeats 4000000 in
open Classical in
theorem mrc_val_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl)
    (s : Fin o.ng) (hs : s₀ ≤ s.val) (hs' : s.val < s₁) {cc : ℕ} (hcc : cc < o.D.cols)
    {tt : ℕ} (htt : tt < o.O.keys (o.gs s)) :
    (mrcAll I S h01 hIN).Val s.val cc tt = h2q3mrCV o τ cl mem s tt cc := by
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -, hkb, -⟩ := hrec s
  have hr0 := mrc_r0_fr o mem live I.hE
  have hkey : ∀ f : Fin o.F, o.keyPtr s+tt*(2*o.F)+2*f.val < o.r₀ := fun f => by
    have : (tt+1)*(2*o.F) ≤ o.O.keys (o.gs s)*(2*o.F) := Nat.mul_le_mul_right _ htt
    have := f.isLt
    nlinarith
  have hfa : o.r₀ ≤ w := by
    have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; omega
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by omega)
  have e1 : mrcDesc o s.val = o.descPtr s := by rw [mrcDesc_eq o s.isLt]
  have e2 : mrcKp o s.val = o.keyPtr s := by rw [mrcKp_eq o s.isLt]
  have e3 : mrcTag o s.val = o.O.tag (o.gs s) := by rw [mrcTag_eq o s.isLt]
  unfold MRQAll.Val h2q3mrCV mrqCVal
  simp only [mrcAll, mrcBlk]
  simp only [e1, e2, e3]
  have hcond : (∀ f : Fin o.F, 0 ≤ σ.mem (o.keyPtr s+tt*(2*o.F)+2*f.val)) ↔
      (∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val)) :=
    forall_congr' fun f => by rw [hlow _ (hkey f)]
  by_cases hc : ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val)
  · have hc' := hcond.2 hc
    rw [if_pos hc', if_pos hc]
    have hv := fun f : Fin o.F => mrc_slotv I S s hs hs' tt htt f (hc' f)
    rw [if_pos (fun f => by
        obtain ⟨pn, kn, -, -, -, -, -, h⟩ := hv f
        rw [h]; exact Int.natCast_nonneg _),
      if_pos (fun f => by
        obtain ⟨pn, kn, e1, e2, -, -, hm, -⟩ := hv f
        rw [e1, e2]; simpa using hm)]
    unfold h2Q3MKr
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : ∀ f, i f < mrcDinF o τ cl f := fun f => by
      have := Fintype.mem_piFinset.mp hi f; simpa [mrcDinF] using this
    have hk : (fun f : Fin o.F => (σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s)
        (o.keyPtr s) tt f)).toNat) = fun f => (h2Q3MSlots ((o.G.fam τ).U f)
          ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
          ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat) := by
      funext f
      obtain ⟨pn, kn, e1, e2, -, -, -, h⟩ := hv f
      rw [h, e1, e2]; simp
    rw [hk]
    have hx : (fun i : Fin o.F → ℕ => mrqXk σ.mem (mrcBi o w) o.D.count
        (o.D.bank+o.O.tag (o.gs s)*(o.D.cols*o.D.count)+cc) o.D.cols (h2Q3MRad (mrcDinF o τ cl) i)) =
        h2q3mrX o τ cl mem (o.O.tag (o.gs s)) cc := by
      funext i
      exact mrc_X_eq I S (h2q3mr_tag_lt o s) hcc _
    rw [hx]
    have hcnt : ∀ f j, h2Q3MCnt σ.mem (mrcUmF o τ cl w f) (mrcCatF o τ cl f) j (i f) =
        h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f j (i f) := fun f j =>
      mrc_cnt_eq ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
        (o.smp τ cl f) (um := mrcUmF o τ cl w f) (S.tabs f).2.2.1 j (i f) (hi' f)
    simp only [hcnt]
    congr
  · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]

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
# H2 / Q3, marg `run` `pre`: the total clock `mrcTotT` and its bound `c * h2q3mrBudget`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The clock of the blocks stage, in closed form (`MRQAll.T` of `mrcAll`). -/
def mrcBlkT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ c6 c8 : ℕ) : ℕ :=
  o.D.tags*((o.D.cols*((c6*(o.D.count+mrcIN o τ cl+1)+(40*o.F+20)+
    c8*((∑ f, mrcCatF o τ cl f+o.F+1)*mrcV o τ cl+(o.F+1)^2)+200)+20)+300)+10)+
  ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90)+60

/-- The whole clock of `pre` in the flag-`0` branch with records, columns and `IN > 0`. -/
def mrcTotT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ c2 c3 c4 c5 c6 c8 : ℕ) : ℕ :=
  200+400+100+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+
    mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8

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
# H2 / Q3, marg `run` `pre`: the post of the flag-`0` branch with values (`mrc_post0`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_a1_le (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    mrcA1 o τ cl w+2*mrcV o τ cl ≤ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  unfold mrcA1 mrcV mrcIN mrcOUT mrcSC mrcK mrcMq mrcKt mrcSm mrcBi
  omega

set_option maxHeartbeats 4000000 in
theorem mrc_post0 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl)
    {σ' : State} {r' : Set ℤ} (inv : MRQInv (mrcAll I S h01 hIN) σ r s₁ σ' r') :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w
      ⟨Function.update σ'.loc 38 0, σ'.mem⟩ r' := by
  have hreg : ∀ i, i < 39 → i ≠ 38 → σ'.loc i = σ.loc i := fun i hi h38 =>
    inv.regs i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega))
  have hr0 := I.hr0
  have hf := mrc_a1_le I
  refine ⟨fun i hi => ?_, Or.inl (by simp), ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg i (by omega) (by omega)]; exact S.regs.fr i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg 12 (by omega) (by omega)]; exact S.regs.g12
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg 17 (by omega) (by omega)]; exact S.regs.g17
  · intro y hy
    show σ'.mem y = mem y
    have hw := (mrc_f_ktK I).2
    have hlow : y < w ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y := by
      rcases hy with hy | hy
      · left; omega
      · right; exact hy
    have hK : (mrcAll I S h01 hIN).KBp s₁ y := by
      have e1 : (mrcAll I S h01 hIN).C.sm = mrcSm o w := rfl
      have e2 : (mrcAll I S h01 hIN).C.a1 = mrcA1 o τ cl w := rfl
      have e3 : (mrcAll I S h01 hIN).C.a2 = mrcA1 o τ cl w+mrcV o τ cl := rfl
      have e4 : (mrcAll I S h01 hIN).C.V = mrcV o τ cl := rfl
      have e5 : (mrcAll I S h01 hIN).C.vp (mrcAll I S h01 hIN).C.s = a := by
        show mrcVp o s₀ a s₀ = a; unfold mrcVp; rw [mrc_tot_self]; rfl
      have e6 : (mrcAll I S h01 hIN).C.F = o.F := rfl
      unfold MRQAll.KBp
      rw [e1, e2, e3, e4, e5, e6]
      have := (mrc_f_ktK I).1
      have := (mrc_f_ktK I).2
      have hvp : (mrcAll I S h01 hIN).C.vp s₁ ≤ w := by
        show mrcVp o s₀ a s₁ ≤ w; unfold mrcVp; omega
      unfold mrcA1 mrcKt mrcSm mrcBi at *
      rcases hy with hy | hy
      · refine ⟨Or.inl (by omega), Or.inl (by omega), Or.inl hy⟩
      · refine ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    rw [← inv.mem y hK]
    rcases hlow with h | h
    · exact S.low y h
    · exact S.high y h
  · exact S.live.trans inv.live
  · intro _ s hs tt htt cc hcc
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hc := inv.cells s.val hs.1 hs.2 cc hcc tt (by show tt < mrcKeys o s.val; rw [mrcKeys_eq o s.isLt]; exact htt)
    refine ⟨?_, ?_⟩
    · show σ'.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = _
      rw [← mrc_val_eq I S h01 hIN s hs.1 hs.2 hcc htt]
      exact hc.2
    · exact hc.1
  · exact absurd h (by simp)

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
# H2 / Q3, marg `run` `pre`: register conditions (`mrc_ite_vv`, `mrc_ite_kv`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrc_ite_vv {σ : State} {r : Set ℤ} {T i j : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 4 ≤ T) (hA : σ.loc i < σ.loc j → IEnds lim P d s₁ σ r (T-4) Q)
    (hB : ¬ σ.loc i < σ.loc j → IEnds lim P d s₂ σ r (T-4) Q) :
    IEnds lim P d (.ite (.lt (v i) (v j)) s₁ s₂) σ r T Q := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe])
    (condReads_reg (by simp [oracleNativeRegisterExpr]) (by simp [oracleNativeRegisterExpr])).1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro h
    have h' : σ.loc i < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hA h'
    simpa [Cond.cost, Expr.cost] using this
  · intro h
    have h' : ¬ σ.loc i < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hB h'
    simpa [Cond.cost, Expr.cost] using this

theorem mrc_ite_kv {σ : State} {r : Set ℤ} {T j : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (hT : 4 ≤ T) (hA : 0 < σ.loc j → IEnds lim P d s₁ σ r (T-4) Q)
    (hB : ¬ 0 < σ.loc j → IEnds lim P d s₂ σ r (T-4) Q) :
    IEnds lim P d (.ite (.lt (k 0) (v j)) s₁ s₂) σ r T Q := by
  have hc := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega)
    (condReads_reg (by simp [oracleNativeRegisterExpr]) (by simp [oracleNativeRegisterExpr])).1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro h
    have h' : 0 < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hA h'
    simpa [Cond.cost, Expr.cost] using this
  · intro h
    have h' : ¬ 0 < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hB h'
    simpa [Cond.cost, Expr.cost] using this

/-- `set 38 c`. -/
theorem mrc_set38 {σ : State} {r : Set ℤ} {T : ℕ} {c : ℕ} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (hT : 3 ≤ T) (hc : c ≤ 1)
    (h : Q ⟨Function.update σ.loc 38 (c : ℤ), σ.mem⟩ r) :
    IEnds lim P d (.set 38 (k c)) σ r T Q := by
  have hc1 := hS.const_le
  refine IEnds.ngkSetLV (c : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]; omega) h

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
# H2 / Q3, marg `run` `pre`: the full branch of `pre` (`mrc_stage_full`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

theorem mrc_blkT_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} {r : Set ℤ} (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁)
    (hIN : 0 < mrcIN o τ cl) (c6 c8 : ℕ) :
    (mrcAll I S h01 hIN).T c6 c8 = mrcBlkT o τ cl s₀ s₁ c6 c8 := by
  unfold MRQAll.T MRQAll.K0 MRQAll.G MRQAll.u MRQAll.w mrcBlkT
  rfl

/-- The registers after HDR, CLS, LAY. -/
theorem mrc_regs_of (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ0 σ1 σ2 : State}
    (h0 : ∀ i < 7, σ0.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0)
    (hk1 : ∀ i, (i < 7 ∨ 20 < i) → σ1.loc i = σ0.loc i)
    (h11 : σ1.loc 11 = o.D.count) (h12 : σ1.loc 12 = o.D.cols) (h13 : σ1.loc 13 = o.D.tags)
    (h14 : σ1.loc 14 = o.D.bank) (h16 : σ1.loc 16 = o.F) (h17 : σ1.loc 17 = o.grp)
    (hk2 : ∀ i, (i < 21 ∨ 30 < i) → σ2.loc i = σ1.loc i)
    (e22 : σ2.loc 22 = τ.val) (e24 : σ2.loc 24 = o.L)
    (e25 : σ2.loc 25 = ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F : ℕ) : ℤ))
    (e26 : σ2.loc 26 = w) (e27 : σ2.loc 27 = ((w+4 : ℕ) : ℤ))
    (e28 : σ2.loc 28 = ((w+4+o.D.count*o.F+h2QSites x hp : ℕ) : ℤ))
    (e29 : σ2.loc 29 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count : ℕ) : ℤ))
    (e30 : σ2.loc 30 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F : ℕ) : ℤ)) :
    MrcRegs o τ cl s₀ s₁ us grp' a w σ2 := by
  have hL : (o.G.fam τ).L = o.L := mrc_famL o mem live I.hE τ
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, e22, ?_, ?_, e26, e27, e28, e29, e30⟩
  · rw [hk2 i (by omega), hk1 i (by omega)]; exact h0 i hi
  · rw [hk2 11 (by omega)]; exact h11
  · rw [hk2 12 (by omega)]; exact h12
  · rw [hk2 13 (by omega)]; exact h13
  · rw [hk2 14 (by omega)]; exact h14
  · rw [hk2 16 (by omega)]; exact h16
  · rw [hk2 17 (by omega)]; exact h17
  · rw [e24, hL]
  · exact e25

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
# H2 / Q3, marg `run` `pre`: the fill chain after DIMS (`mrc_fill_tail`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

/-- After DIMS: the `IN = 0` branch (flag `1`). -/
theorem mrc_post1 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} {r : Set ℤ} (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r)
    (h01 : s₀ < s₁) (hcols : 0 < o.D.cols) (hIN : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0) :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w ⟨Function.update σ.loc 38 1, σ.mem⟩ r := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have hr0 := I.hr0
  refine ⟨fun i hi => ?_, Or.inr (by simp), ?_, ?_, ?_, S.live, fun h => ?_, fun _ => ⟨hcols, h01, hIN⟩⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.fr i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.g12
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.g17
  · intro y hy
    show σ.mem y = mem y
    refine S.same y ?_ ?_ ?_
    · rcases hy with hy | hy <;> omega
    · rcases hy with hy | hy <;> (unfold mrcSm mrcBi; omega)
    · rcases hy with hy | hy <;> (unfold mrcKt mrcSm mrcBi; omega)
  · simp at h

/-- After HDR: the other branches (flag `0`, no records or no columns). -/
theorem mrc_post_empty (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} (hm : σ.mem = mem)
    (h0 : ∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0)
    (h12 : σ.loc 12 = o.D.cols) (h17 : σ.loc 17 = o.grp) (hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols)) :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w ⟨Function.update σ.loc 38 0, σ.mem⟩ live := by
  refine ⟨fun i hi => ?_, Or.inl (by simp), ?_, ?_, ?_, subset_rfl, fun _ => ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h0 i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h12
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h17
  · intro y _; show σ.mem y = mem y; rw [hm]
  · intro s hs tt htt cc hcc
    exfalso
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hc ⟨by omega, by omega⟩
  · simp at h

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
# H2 / Q3, marg `run` `pre`: the fill chain after DIMS (`mrc_fill_tail`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}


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
# H2 / Q3, marg `run` `pre`: the whole of `h2q3mrPre` (`mrc_pre_stage`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}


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
# H2 / Q3, marg `run` `pre`: the scratch sums are bounded by the unit work (`mrc_scr_le`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section


theorem mrc_scr_le {F : ℕ} (fam : UnitFam F) :
    ∑ f, h2Q3MScr (fam.U f).n fam.L ≤ 28*∑ f, h2Q3SUW (fam.U f) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have hLf : fam.L = (fam.U f).L := (fam.hL f).symm
  rw [hLf]
  unfold h2Q3MScr h2Q3SUW
  set n := (fam.U f).n
  set L := (fam.U f).L
  have h6 : 1 ≤ 625^n := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 1 ≤ h2Q3SCatS (fam.U f)+1 := by omega
  have key : (n+2)^2+4*(n+L+4)+16 ≤ 28*((n+1)^2*(L+2)) := by nlinarith [Nat.zero_le (n*L), Nat.zero_le n, Nat.zero_le L, Nat.zero_le (n*n), Nat.zero_le (n*n*L)]
  calc _ ≤ 28*((n+1)^2*(L+2)) := key
    _ ≤ 28*((h2Q3SCatS (fam.U f)+1)*(n+1)^2*(L+2)*625^n) := by
      refine Nat.mul_le_mul_left _ ?_
      calc (n+1)^2*(L+2) = 1*((n+1)^2*(L+2))*1 := by ring
        _ ≤ (h2Q3SCatS (fam.U f)+1)*((n+1)^2*(L+2))*625^n := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h6
        _ = _ := by ring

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
# H2 / Q3, marg `run` `pre`: the class-work facts behind `mrc_time`

`mrtCW` is `h2Q3MClassW` in family form. Under `F ≥ 1`, `IN > 0` and nonempty catalogs, the per-class
pieces of the clock of `pre` (scratch, bank index, unit contexts, the volume `V`, the blocks
factors) are at most a constant times `(L+2)·mrtCW`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrt_n1 (n : ℕ) : n+1 ≤ 5^n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem mrt_sq (n : ℕ) : (n+2)^2 ≤ 4*5^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := mrt_n1 k
    rw [pow_succ 5 k]; nlinarith

section

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)

/-- `h2Q3MClassW` in family form. -/
def mrtCW (count sites : ℕ) : ℕ :=
  ((h2Q3MargCat fam pol cl+1)*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)+count)*
    h2Q3MargW fam sites

theorem mrt_din_le (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (f : Fin F) :
    1 ≤ h2Q3MDin fam cl f ∧ h2Q3MDin fam cl f ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) := by
  have hd : h2Q3MDin fam cl f ∣ ∏ f, h2Q3MDin fam cl f := Finset.dvd_prod_of_mem _ (Finset.mem_univ f)
  have h1 := Nat.le_of_dvd hIN hd
  have h2 := mrc_in_le fam cl
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, le_trans h1 (le_trans h2 (le_max_left _ _))⟩
  rw [h0] at hd
  have := Nat.eq_zero_of_zero_dvd hd
  omega

theorem mrt_V_le :
    max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤
      max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) :=
  max_le_max (mrc_in_le fam cl) (mrc_out_le fam pol smp cl)

theorem mrt_F_cat (hcat : ∀ f, 1 ≤ mrpCat fam pol cl f) : F ≤ h2Q3MargCat fam pol cl := by
  rw [mrc_cat_eq]
  calc F = ∑ _f : Fin F, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun f _ => hcat f

theorem mrt_S5 (sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites) :
    sites+F ≤ ∑ f, 5^(fam.U f).n := by
  calc sites+F = ∑ f, ((fam.U f).n+1) := by rw [Finset.sum_add_distrib, hsum]; simp
    _ ≤ _ := Finset.sum_le_sum fun f _ => mrt_n1 _

/-- The basic facts: with `X = max(MargIn, MargOut)`, `S5 = Σ 5^n`, `MW = (sites+2)·S5`. -/
theorem mrt_base (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    1 ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) ∧
    sites+F ≤ ∑ f, 5^(fam.U f).n ∧
    h2Q3MargW fam sites = (sites+2)*∑ f, 5^(fam.U f).n ∧
    (h2Q3MargCat fam pol cl+1)*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)*h2Q3MargW fam sites ≤
      mrtCW fam pol smp cl count sites ∧
    count*h2Q3MargW fam sites ≤ mrtCW fam pol smp cl count sites ∧
    h2Q3MargW fam sites ≤ mrtCW fam pol smp cl count sites := by
  have hX : 1 ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) :=
    le_trans hIN (le_trans (mrc_in_le fam cl) (le_max_left _ _))
  refine ⟨hX, mrt_S5 fam sites hF hsum, rfl, ?_, ?_, ?_⟩ <;> unfold mrtCW
  · generalize h2Q3MargW fam sites = W
    nlinarith
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · generalize h2Q3MargW fam sites = W
    generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX ⊢
    generalize h2Q3MargCat fam pol cl = Cat
    exact Nat.le_mul_of_pos_left _ (by nlinarith)

/-- The scratch of the units. -/
theorem mrt_scr (count sites L : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    ∑ f, h2Q3MScr (fam.U f).n L ≤ 20*(L+2)*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hs : ∑ f, h2Q3MScr (fam.U f).n L ≤ ∑ f, 40*(L+2)*5^(fam.U f).n := by
    refine Finset.sum_le_sum fun f _ => ?_
    unfold h2Q3MScr
    have a := mrt_sq (fam.U f).n
    have b := mrt_n1 (fam.U f).n
    generalize (fam.U f).n = n at a b
    generalize 5^n = P at a b
    nlinarith
  rw [← Finset.mul_sum] at hs
  rw [hW] at h3
  generalize ∑ f, 5^(fam.U f).n = S at hs h3
  generalize mrtCW fam pol smp cl count sites = CW at h3 ⊢
  have : 2*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  nlinarith

/-- The bank-index part of `setup` (`c2`). -/
theorem mrt_c2 (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    (count+1)*(sites+1)^2 ≤ 2*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hsq : (sites+1)^2 ≤ h2Q3MargW fam sites := by
    rw [hW]; nlinarith
  generalize h2Q3MargW fam sites = W at hsq h2 h3
  generalize mrtCW fam pol smp cl count sites = CW at h2 h3 ⊢
  nlinarith

/-- The contexts part of `setup` (`c3`). -/
theorem mrt_c3 (count sites L : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    (count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(L+1) ≤
      6*(L+2)*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have e1 : ∑ f, ((fam.U f).n+2) = sites+2*F := by rw [Finset.sum_add_distrib, hsum]; simp; ring
  have e2 : ∑ f, ((fam.U f).n+2)^2 ≤ 4*∑ f, 5^(fam.U f).n := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ => mrt_sq _
  rw [e1]
  rw [hW] at h2 h3
  generalize ∑ f, 5^(fam.U f).n = S at hS5 e2 h2 h3
  generalize ∑ f, ((fam.U f).n+2)^2 = Q at e2
  generalize mrtCW fam pol smp cl count sites = CW at h2 h3 ⊢
  have a1 : 2*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  have a2 : count*(2*S) ≤ CW := by
    have : 2*S ≤ (sites+2)*S := Nat.mul_le_mul_right S (by omega)
    exact le_trans (Nat.mul_le_mul_left count this) h2
  have a3 : F*(L+1) ≤ S*(L+2) := Nat.mul_le_mul (by omega) (by omega)
  have a4 : S*(L+2) ≤ CW*(L+2) := Nat.mul_le_mul_right _ (by omega)
  have a5 : (count+1)*(sites+2*F+1) ≤ (count+1)*(3*S) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The blocks factors (`c6`, `c8` and the rest). -/
theorem mrt_blk (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (hcat : ∀ f, 1 ≤ mrpCat fam pol cl f) :
    count+∏ f, h2Q3MDin fam cl f+1 ≤ 3*mrtCW fam pol smp cl count sites ∧
    40*F+240 ≤ 280*mrtCW fam pol smp cl count sites ∧
    (∑ f, mrpCat fam pol cl f+F+1)*max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f)+
      (F+1)^2 ≤ 3*mrtCW fam pol smp cl count sites ∧
    max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤ mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hV := mrt_V_le fam pol smp cl
  have hI : ∏ f, h2Q3MDin fam cl f ≤ max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) :=
    le_max_left _ _
  have hFC := mrt_F_cat fam pol cl hcat
  rw [← mrc_cat_eq]
  have hMW : 2*F ≤ h2Q3MargW fam sites := by rw [hW]; nlinarith
  generalize max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) = V at hV hI ⊢
  generalize ∏ f, h2Q3MDin fam cl f = IN at hI ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX hV h1
  generalize h2Q3MargCat fam pol cl = Cat at hFC h1 ⊢
  generalize h2Q3MargW fam sites = W at hMW h1 h2 h3
  generalize mrtCW fam pol smp cl count sites = CW at h1 h2 h3 ⊢
  have a1 : (Cat+1)*X ≤ (Cat+1)*X*W := Nat.le_mul_of_pos_right _ (by omega)
  have a2 : count ≤ count*W := Nat.le_mul_of_pos_right _ (by omega)
  have a3 : X ≤ (Cat+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  have a4 : (Cat+F+1)*V ≤ (2*(Cat+1))*X := Nat.mul_le_mul (by omega) hV
  have a5 : (F+1)^2 ≤ (Cat+1)*X*W := by
    have : (F+1)*(F+1) ≤ (Cat+1)*(2*F) := Nat.mul_le_mul (by omega) (by omega)
    have : (Cat+1)*(2*F) ≤ (Cat+1)*W := Nat.mul_le_mul_left _ hMW
    have : (Cat+1)*W ≤ (Cat+1)*X*W := by
      rw [mul_comm (Cat+1) X, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  refine ⟨by omega, by omega, by nlinarith, by omega⟩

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
# H2 / Q3, marg `run` `pre`: the clock of `units` against the class work

`mruUnitsT ≤ c4·(KT + (L+2)·CW) + c5·3(L+2)·CW + 648·CW + 150`, where `KT` is the list-length part of
`keyTab` (`h2q3mrKT`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)

/-- One round of `units`. -/
theorem mrt_round (sites L c4 c5 : ℕ) (hL : fam.L = L) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (f : Fin F) :
    mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f)+48 ≤
      c4*(((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n)+
      (c4*((L+2)*(h2Q3MargCat fam pol cl+1)*(sites+1))+
        c5*((L+2)*((sites+1)+2*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)*
          (h2Q3MargCat fam pol cl+1)))+648)*5^(fam.U f).n := by
  unfold mruRoundT
  have hUL : (fam.U f).L = L := (fam.hL f).trans hL
  rw [hUL]
  have hn : (fam.U f).n ≤ sites := by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => (fam.U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hc : mrpCat fam pol cl f ≤ h2Q3MargCat fam pol cl := mrc_cat_le fam pol cl f
  have hd := mrt_din_le fam pol smp cl hIN f
  have hP := mrt_n1 (fam.U f).n
  unfold mrpCat at hc
  unfold h2Q3MDin at hd
  generalize (∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length) = K
  generalize ((fam.U f).catalog (fam.uact pol cl f).j).length = c at hc ⊢
  generalize (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length = dn at hd ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hd ⊢
  generalize h2Q3MargCat fam pol cl = Cat at hc ⊢
  generalize 5^(fam.U f).n = P at hP ⊢
  generalize (fam.U f).n = n at hn hP ⊢
  obtain ⟨hd1, hd2⟩ := hd
  have b1 : (n+1)*(c+1) ≤ (sites+1)*(Cat+1) := Nat.mul_le_mul (by omega) (by omega)
  have b2 : (n+1)*((dn+1)*(c+1)) ≤ P*(2*X*(Cat+1)) :=
    Nat.mul_le_mul hP (Nat.mul_le_mul (by omega) (by omega))
  have m1 : c4*(L+2)*P*((n+1)*(c+1)) ≤ c4*(L+2)*P*((sites+1)*(Cat+1)) := Nat.mul_le_mul_left _ b1
  have m2 : c5*(L+2)*((n+1)*((dn+1)*(c+1))) ≤ c5*(L+2)*(P*(2*X*(Cat+1))) := Nat.mul_le_mul_left _ b2
  have m3 : c5*(L+2)*P*(n+1) ≤ c5*(L+2)*P*(sites+1) := Nat.mul_le_mul_left _ (by omega)
  have m4 : 648 ≤ 648*P := by omega
  nlinarith

/-- The whole of `units`. -/
theorem mrt_units (count sites L c4 c5 : ℕ) (hL : fam.L = L) (hF : 1 ≤ F)
    (hsum : ∑ f, (fam.U f).n = sites) (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    mruUnitsT fam pol cl smp c4 c5 ≤
      c4*(∑ f, ((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n+
        (L+2)*mrtCW fam pol smp cl count sites)+
      c5*(3*(L+2)*mrtCW fam pol smp cl count sites)+648*mrtCW fam pol smp cl count sites+150 := by
  unfold mruUnitsT
  rw [← Fin.sum_univ_eq_sum_range (fun j => mruRT fam pol cl smp c4 c5 j+48)]
  have e : ∀ f : Fin F, mruRT fam pol cl smp c4 c5 f.val =
      mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) := fun f => by
    unfold mruRT; rw [dite_cond_eq_true (eq_true f.isLt)]
  simp only [e]
  have hs := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => mrt_round fam pol smp cl sites L c4 c5 hL hsum hIN f
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  rw [hW] at h1 h3
  generalize ∑ f, ((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*
    2^(fam.U f).n = KT at hs ⊢
  generalize ∑ f, mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) = T at hs ⊢
  generalize ∑ _f : Fin F, 48 = T' at hs ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX hs h1
  generalize h2Q3MargCat fam pol cl = Cat at hs h1
  generalize ∑ f, 5^(fam.U f).n = S at hS5 hs h1 h3
  generalize mrtCW fam pol smp cl count sites = CW at h1 h3 ⊢
  -- `(Cat+1)·X·(sites+2)·S ≤ CW`
  have a1 : (Cat+1)*(sites+1)*S ≤ CW := by
    calc (Cat+1)*(sites+1)*S = (Cat+1)*1*((sites+1)*S) := by ring
      _ ≤ (Cat+1)*X*((sites+2)*S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ CW := h1
  have a2 : 2*X*(Cat+1)*S ≤ 2*CW := by
    calc 2*X*(Cat+1)*S = 2*((Cat+1)*X*(1*S)) := by ring
      _ ≤ 2*((Cat+1)*X*((sites+2)*S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ 2*CW := Nat.mul_le_mul_left _ h1
  have a3 : (sites+1)*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  have a4 : S ≤ CW := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h3
  have m1 : c4*(L+2)*((Cat+1)*(sites+1)*S) ≤ c4*(L+2)*CW := Nat.mul_le_mul_left _ a1
  have m2 : c5*(L+2)*((sites+1)*S) ≤ c5*(L+2)*CW := Nat.mul_le_mul_left _ a3
  have m3 : c5*(L+2)*(2*X*(Cat+1)*S) ≤ c5*(L+2)*(2*CW) := Nat.mul_le_mul_left _ a2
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
# H2 / Q3, marg `run` `pre`: the total clock is `O(h2q3mrBudget)` (`mrc_time`)

`mrcTotT ≤ 3000·(c2+c3+c4+c5+c6+c8+1)·h2q3mrBudget`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The arithmetic of `mrc_time`, on atoms. -/
theorem mrt_arith (c2 c3 c4 c5 c6 c8 Scr A2 A3 Un KT V G6 F G8 tags cols Rj R SU CW L : ℕ)
    (hscr : Scr ≤ 20*(L+2)*CW) (h2 : A2 ≤ 2*CW) (h3 : A3 ≤ 6*(L+2)*CW)
    (hu : Un ≤ c4*(KT+(L+2)*CW)+c5*(3*(L+2)*CW)+648*CW+150) (hkt : KT ≤ 3*SU)
    (hV : V ≤ CW) (h6 : G6 ≤ 3*CW) (hF : 40*F+240 ≤ 280*CW) (h8 : G8 ≤ 3*CW) (hR : Rj ≤ 1000*R)
    (ht : 1 ≤ tags) (hc : 1 ≤ cols) (hCW : 1 ≤ CW) :
    200+400+100+(60*Scr+100)+((c2*A2+50)+(c3*A3+100)+Un+(13*(2*V)+6+100))+
      (tags*((cols*((c6*G6+(40*F+20)+c8*G8+200)+20)+300)+10)+Rj+60) ≤
    3000*(c2+c3+c4+c5+c6+c8+1)*((L+2)^3*CW*(tags*cols)+R+1+SU) := by
  obtain ⟨tc, htc⟩ : ∃ tc, tc = tags*cols := ⟨_, rfl⟩
  have htc1 : 1 ≤ tc := by rw [htc]; exact Nat.mul_le_mul ht hc
  have htg : tags ≤ tc := by rw [htc]; exact Nat.le_mul_of_pos_right _ hc
  have eB : tags*((cols*((c6*G6+(40*F+20)+c8*G8+200)+20)+300)+10) =
      c6*(tc*G6)+c8*(tc*G8)+tc*(40*F+240)+310*tags := by rw [htc]; ring
  rw [eB, ← htc]
  obtain ⟨P, hP⟩ : ∃ P, P = (L+2)^3 := ⟨_, rfl⟩
  have hLP : L+2 ≤ P := by
    rw [hP]; exact Nat.le_self_pow (by norm_num) _
  rw [← hP]
  obtain ⟨W, hW⟩ : ∃ W, W = P*CW*tc := ⟨_, rfl⟩
  rw [← hW]
  have w1 : (L+2)*CW ≤ W := by
    rw [hW]
    calc (L+2)*CW = (L+2)*CW*1 := by ring
      _ ≤ P*CW*tc := Nat.mul_le_mul (Nat.mul_le_mul_right _ hLP) htc1
  have w2 : CW*tc ≤ W := by
    rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have w0 : CW ≤ (L+2)*CW := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨B, hB⟩ : ∃ B, B = W+R+1+SU := ⟨_, rfl⟩
  rw [← hB]
  have b2 : c2*A2 ≤ c2*(2*B) := Nat.mul_le_mul_left _ (by linarith)
  have b3 : c3*A3 ≤ c3*(6*B) := Nat.mul_le_mul_left _ (by linarith)
  have b4 : c4*(KT+(L+2)*CW) ≤ c4*(4*B) := Nat.mul_le_mul_left _ (by linarith)
  have b5 : c5*(3*(L+2)*CW) ≤ c5*(3*B) := Nat.mul_le_mul_left _ (by linarith)
  have g6 : tc*G6 ≤ 3*B := by
    have : tc*G6 ≤ tc*(3*CW) := Nat.mul_le_mul_left _ h6
    linarith
  have g8 : tc*G8 ≤ 3*B := by
    have : tc*G8 ≤ tc*(3*CW) := Nat.mul_le_mul_left _ h8
    linarith
  have b6 : c6*(tc*G6) ≤ c6*(3*B) := Nat.mul_le_mul_left _ g6
  have b8 : c8*(tc*G8) ≤ c8*(3*B) := Nat.mul_le_mul_left _ g8
  have bF : tc*(40*F+240) ≤ 280*W := by
    have : tc*(40*F+240) ≤ tc*(280*CW) := Nat.mul_le_mul_left _ hF
    linarith
  have bS : 60*Scr ≤ 1200*W := by
    have : Scr ≤ 20*((L+2)*CW) := by rw [← mul_assoc]; exact hscr
    omega
  have bt : 310*tags ≤ 310*W := by
    have : tc ≤ W := le_trans (Nat.le_mul_of_pos_left _ (by omega)) w2
    omega
  have bV : 26*V ≤ 26*W := by omega
  have bW : 648*CW ≤ 648*W := by omega
  have z2 := Nat.zero_le (c2*B); have z3 := Nat.zero_le (c3*B); have z4 := Nat.zero_le (c4*B)
  have z5 := Nat.zero_le (c5*B); have z6 := Nat.zero_le (c6*B); have z8 := Nat.zero_le (c8*B)
  linarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `mrc_time`

The total clock of `pre` is at most `3000·(c2+c3+c4+c5+c6+c8+1)·h2q3mrBudget`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The records part of the blocks clock. -/
theorem mrt_recs (o : H2Q3MObj C x hp) (s₀ s₁ : ℕ) (hs1 : s₁ ≤ o.ng) :
    ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90) ≤
      1000*∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90)
      = ∑ s ∈ h2q3mrIn o s₀ s₁, (o.D.cols*(400*((o.O.keys (o.gs s)+1)*(o.F+1))+100)+90) := by
        symm
        refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_Ico.2 hs
        · intro a _ b _ h; exact Fin.ext h
        · intro j hj
          have hj' := Finset.mem_Ico.1 hj
          exact ⟨⟨j, by omega⟩, by simp [h2q3mrIn, hj'.1, hj'.2], rfl⟩
        · intro s hs; simp [mrcKeys, s.isLt]
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
        have hk := h2Q3Owner_keys_pos C o.G o.sel o.smp o.hreq o.entC (o.gs s)
        generalize o.O.keys (o.gs s) = k at hk ⊢
        generalize o.D.cols = c
        generalize o.F = F
        have : c*(k+1) ≤ c*(2*k) := Nat.mul_le_mul_left _ (by omega)
        have : c ≤ c*(k*(F+1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (by omega))
        nlinarith

end

theorem mrc_time (c2 c3 c4 c5 c6 c8 : ℕ) : ∃ K : ℕ, ∀ {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
    {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T} {cl : (o.G.fam τ).Cls}
    {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) (h01 : s₀ < s₁)
    (hcols : 0 < o.D.cols) (hIN : 0 < mrcIN o τ cl),
    mrcTotT o τ cl s₀ s₁ c2 c3 c4 c5 c6 c8 ≤ K*h2q3mrBudget o τ cl s₀ s₁ := by
  refine ⟨3000*(c2+c3+c4+c5+c6+c8+1), ?_⟩
  intro lim d C Q Nb Mn ε ps x _ hp o mem live τ cl s₀ s₁ us top grp' a w I h01 hcols hIN
  have hF : 1 ≤ o.F := I.hF
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hL := mrc_famL o mem live I.hE τ
  have hng := (MrcIn.hr0 I).2.2.2.2
  have ht := mrc_f_tags I h01
  have hS : ∀ f p, (o.smp τ cl f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n := by
    have hG : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
      obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := I.hE
      exact r8
    exact fun f p => hG.2.1 τ cl f p
  have hkt := mrc_kt_le' o mem live I.hE τ cl hS
  have hcat : ∀ f, 1 ≤ mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f := by
    obtain ⟨p, -⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC ⟨s₀, by omega⟩ le_rfl h01
    intro f
    exact Fin.pos (p f)
  have hIN' : 0 < ∏ f, h2Q3MDin (o.G.fam τ) cl f := hIN
  have hscr := mrt_scr (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp)
    (o.G.fam τ).L hF hsum hIN'
  have hc2 := mrt_c2 (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) hF hsum hIN'
  have hc3 := mrt_c3 (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp)
    (o.G.fam τ).L hF hsum hIN'
  have hu := mrt_units (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) o.L c4 c5
    hL hF hsum hIN'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := mrt_blk (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count
    (h2QSites x hp) hF hsum hIN' hcat
  have hR := mrt_recs o s₀ s₁ hng
  have hCW : h2Q3MClassW C o.G o.sel o.smp τ cl =
      mrtCW (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) := rfl
  rw [hL] at hscr hc3
  have hKT : ∑ f, (((o.G.fam τ).U f).n+1)*(o.L+2)*
      (∑ p : ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre, (o.smp τ cl f p).length)*
      2^((o.G.fam τ).U f).n ≤ 3*∑ f, h2Q3SUW ((o.G.fam τ).U f) := hkt
  have hV1 : 1 ≤ max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) := le_trans hIN' (le_max_left _ _)
  unfold mrcTotT mrcBlkT mrcSetupT h2q3mrBudget
  unfold mrcV mrcIN mrcOUT mrcCatF
  rw [hCW, hL]
  exact mrt_arith c2 c3 c4 c5 c6 c8 _ _ _ _ _ _ _ o.F _ o.D.tags o.D.cols _ _ _ _ o.L hscr hc2 hc3 hu hKT
    hb4 hb1 hb2 hb3 hR ht hcols (le_trans hV1 hb4)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `h2Q3MR_pre_done`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

end

end Frontier
end APSPResearch

end
