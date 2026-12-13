import Submission.M112
import Submission.M120
import Submission.M126
import Submission.M130
import Submission.M131
import Submission.M132
import Submission.M133
import Submission.M135
import Submission.M138
import Submission.M140
import Submission.M142
import Submission.M144
import Submission.M146
import Submission.M147
import Submission.M149
import Submission.M153
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M77
import Submission.M79
import Submission.M81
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
# H2 / Q3, bank `tabs`, `off`: the epilogue (last offset and the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_fin {fr S K cnt rw powT mid cut repT : ℕ} (sK : SlSt) (e13 : sK.ρ 13 = K)
    (e20 : sK.ρ 20 = fr+S) (e21 : sK.ρ 21 = cnt) (e3 : sK.ρ 3 = rw) (e9 : sK.ρ 9 = powT)
    (e10 : sK.ρ 10 = mid) (e11 : sK.ρ 11 = cut) (e12 : sK.ρ 12 = repT)
    (hsp : fr+S+K+1+8 ≤ lim.space) (hB : lim.space ≤ B) (hcnt : cnt ≤ B) :
    smOk ktE lim P d B offFin sK ∧ (smRun ktE offFin sK).ρ 0 = fr+S+K+1 ∧
    (∀ z, z ≠ fr+S+K → (z < fr+S+K+1 ∨ fr+S+K+9 ≤ z) → (smRun ktE offFin sK).μ z = sK.μ z) ∧
    (smRun ktE offFin sK).μ (fr+S+K) = (cnt : ℤ) ∧
    Seg (smRun ktE offFin sK).μ (fr+S+K+1) [((fr+S+K+9 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ),
      (cut : ℤ), (repT : ℤ), ((fr+S : ℕ) : ℤ), (cnt : ℤ)] ∧
    sK.r ⊆ (smRun ktE offFin sK).r ∧ (∀ i < 8, ((fr+S+K+1+i : ℕ) : ℤ) ∈ (smRun ktE offFin sK).r) ∧
    ((fr+S+K : ℕ) : ℤ) ∈ (smRun ktE offFin sK).r := by
  simp +decide only [smOk, smRun, offFin, Sm.ok, Sm.step, slEv, slRok, Function.update_apply,
    e13, e20, e21, e3, e9, e10, e11, e12, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega
  · intro z h1 h2
    split_ifs <;> first | rfl | (exfalso; omega)
  · split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp only [Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_zero, Set.mem_insert_iff, add_right_inj, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, add_eq_left, one_ne_zero, OfNat.ofNat_ne_zero, false_or, true_or, or_true]
  · simp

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
# H2 / Q3, bank `tabs`, `off`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def offTcost (S nG : ℕ) : ℕ := 2^S*(nG*(108*S+308)+108*S+428)+108*S+1100

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3kt_off_run {b r fr rw dsc S nG siteTab capTab powT mid cut repT : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (szD : ℕ → ℕ) (hS : Std lim)
    (hsp : fr+S+2^S+1+8 ≤ lim.space) (h5 : 5^S ≤ lim.space) (hnG : nG ≤ lim.space)
    (hgS : nG*S ≤ lim.space) (hsB : siteTab+nG*S ≤ lim.space)
    (hrf : r+6 ≤ fr) (hrw : rw+3 < fr) (hdsc : dsc+3 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = repT) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (k2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (q0 : mem dsc = S) (q1 : mem (dsc+1) = nG) (q2 : mem (dsc+2) = siteTab) (q3 : mem (dsc+3) = capTab)
    (j0 : ((dsc : ℕ) : ℤ) ∈ live) (j1 : ((dsc+1 : ℕ) : ℤ) ∈ live) (j2 : ((dsc+2 : ℕ) : ℤ) ∈ live)
    (j3 : ((dsc+3 : ℕ) : ℤ) ∈ live)
    (hsite : ∀ g < nG, ∀ k < S, siteTab+g*S+k < fr ∧ ((siteTab+g*S+k : ℕ) : ℤ) ∈ live ∧
      (mem (siteTab+g*S+k) = 0 ∨ mem (siteTab+g*S+k) = 1))
    (hcap : ∀ g < nG, capTab+g < fr ∧ ((capTab+g : ℕ) : ℤ) ∈ live ∧ 0 ≤ mem (capTab+g))
    (hacc : ∀ m ≤ 2^S, ∑ j ∈ Finset.range m, szD j ≤ lim.space)
    (hszD : ∀ m < 2^S, ∀ b : ℕ → ℕ, (∀ k < S, b k ≤ 1) → ∑ k ∈ Finset.range S, b k * 2^k = m →
      szD m = if ∀ g < nG, ∑ k ∈ Finset.range S, bt mem (siteTab+g*S+k) * b k ≤ bt mem (capTab+g)
        then ∏ k ∈ Finset.range S, (4-3*b k) else 0) :
    IEnds lim P d h2q3ktOffBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live (offTcost S nG)
      fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧ sF.ρ 0 = fr+S+2^S+1 ∧ live ⊆ sF.r ∧
        (∀ z, z < fr → sF.μ z = mem z) ∧ (∀ k < S, ((fr+k : ℕ) : ℤ) ∈ sF.r) ∧
        (∀ j ≤ 2^S, ((fr+S+j : ℕ) : ℤ) ∈ sF.r) ∧ (∀ i < 8, ((fr+S+2^S+1+i : ℕ) : ℤ) ∈ sF.r) ∧
        Seg sF.μ (fr+S+2^S+1) [((fr+S+2^S+9 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ),
          (repT : ℤ), ((fr+S : ℕ) : ℤ), ((∑ j ∈ Finset.range (2^S), szD j : ℕ) : ℤ)] ∧
        (∀ j ≤ 2^S, sF.μ (fr+S+j) = ((∑ i ∈ Finset.range j, szD i : ℕ) : ℤ)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have hfr : fr ≤ lim.space := by omega
  obtain ⟨hpre, hρ, hμ0, hr0⟩ := off_pre (lim := lim) (P := P) (d := d) (b := b) (B := lim.space)
    (live := live) hrf hfr hrw hdsc m1 m2 m3 m4 m5 l1 l2 l3 l4 l5 n2 k2 q0 q1 q2 q3 j0 j1 j2 j3
    le_rfl (by omega) (by omega)
  obtain ⟨ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, ρ7, ρ8, ρ9, ρ10, ρ11, ρ12, ρ13, ρ20, ρhi⟩ := hρ
  set s1 := smRun ktE offPre (m3init [b,r,fr] mem live) with hs1
  have hbody : ∀ a ∈ offZBody, a.dest ≠ some 14 := by simp [offZBody, Sm.dest]
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ lim.space)) hB
  obtain ⟨hzb, hzI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hB 14 (v 5) S offZBody 100 s1
    (OffZInv fr s1) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h13 h14 => by simp [Function.update_apply, h14], by simp [ρ13],
        fun z _ => rfl, fun k hk => absurd hk (by omega), Set.Subset.refl _,
        fun k hk => absurd hk (by omega)⟩)
    (fun j hj s h => off_z_step ρ2 (by omega) le_rfl (by omega) hj h)
    (fun j hj s h => ⟨trivial, by
      simp only [slEv]; rw [h.2.1 5 (by norm_num) (by norm_num), ρ5]⟩)
    hnS
  set sZ := loopIt (smRun ktE offZBody) 14 s1 S with hsZ
  obtain ⟨z14, zρ, z13, zμ, zz, zr, zlv⟩ := hzI
  set s00 := smRun ktE offZPost sZ with hs00
  have c21 : s00.ρ 21 = 0 := by simp [hs00, smRun, offZPost, Sm.step, slEv]
  have cx : ∀ x, x ≠ 21 → s00.ρ x = sZ.ρ x := fun x hx => by
    simp [hs00, smRun, offZPost, Sm.step, Function.update_apply, hx]
  have cμ : s00.μ = sZ.μ := rfl
  have cr : s00.r = sZ.r := rfl
  have c2 : s00.ρ 2 = fr := by rw [cx 2 (by norm_num), zρ 2 (by norm_num) (by norm_num), ρ2]
  have c5 : s00.ρ 5 = S := by rw [cx 5 (by norm_num), zρ 5 (by norm_num) (by norm_num), ρ5]
  have c6 : s00.ρ 6 = nG := by rw [cx 6 (by norm_num), zρ 6 (by norm_num) (by norm_num), ρ6]
  have c7 : s00.ρ 7 = siteTab := by rw [cx 7 (by norm_num), zρ 7 (by norm_num) (by norm_num), ρ7]
  have c8 : s00.ρ 8 = capTab := by rw [cx 8 (by norm_num), zρ 8 (by norm_num) (by norm_num), ρ8]
  have c13 : s00.ρ 13 = 2^S := by rw [cx 13 (by norm_num), z13]
  have c20 : s00.ρ 20 = fr+S := by rw [cx 20 (by norm_num), zρ 20 (by norm_num) (by norm_num), ρ20]
  have cμfr : ∀ z < fr, s00.μ z = mem z := fun z hz => by
    rw [cμ, zμ z (Or.inl hz), hμ0]
  have clive : live ⊆ s00.r := by rw [cr, ← hr0]; exact zr
  have hsite' : ∀ g < nG, ∀ k < S, s00.ρ 7+g*S+k < fr ∧ ((s00.ρ 7+g*S+k : ℕ) : ℤ) ∈ s00.r ∧
      (s00.μ (s00.ρ 7+g*S+k) = 0 ∨ s00.μ (s00.ρ 7+g*S+k) = 1) := fun g hg k hk => by
    obtain ⟨a1, a2, a3⟩ := hsite g hg k hk
    rw [c7]
    exact ⟨a1, clive a2, by rw [cμfr _ a1]; exact a3⟩
  have hcap' : ∀ g < nG, s00.ρ 8+g < fr ∧ ((s00.ρ 8+g : ℕ) : ℤ) ∈ s00.r ∧ 0 ≤ s00.μ (s00.ρ 8+g) :=
    fun g hg => by
    obtain ⟨a1, a2, a3⟩ := hcap g hg
    rw [c8]
    exact ⟨a1, clive a2, by rw [cμfr _ a1]; exact a3⟩
  have hc : OffCtx lim lim.space fr S nG s00 szD :=
    ⟨c2, c5, c6, c13, c20, hsp, le_rfl, h5, hnG, hgS, by rw [c7]; exact hsB, hsite', hcap', hacc,
      fun m hm b hb hsum => by
        rw [hszD m hm b hb hsum]
        congr 1
        refine propext (forall_congr' fun g => imp_congr_right fun hg => ?_)
        have e1 : bt s00.μ (s00.ρ 8+g) = bt mem (capTab+g) := by
          unfold bt; rw [c8, cμfr _ (hcap g hg).1]
        have e2 : ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * b k =
            ∑ k ∈ Finset.range S, bt mem (siteTab+g*S+k) * b k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have := (hsite g hg k (Finset.mem_range.mp hk)).1
          unfold bt; rw [c7, cμfr _ this]
        rw [e1, e2]⟩
  have hnK : ((2^S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^S ≤ lim.space)) hB
  obtain ⟨hMb, hMI⟩ := blk_loop (lim := lim) (P := P) (d := d) hB 15 (v 13) (2^S) offMask
    (offMaskSt S nG) (nG*(108*S+308)+108*S+420) s00 (OffOInv fr S szD s00)
    (by
      refine ⟨by simp, fun x hx => ?_, by simp [c21], fun z _ => rfl, ?_, ?_,
        fun j hj => absurd hj (by omega), Set.Subset.refl _, ?_, fun j hj => absurd hj (by omega)⟩
      · simp [Function.update_apply, show x ≠ 15 by omega]
      · intro k hk
        show 0 ≤ s00.μ (fr+k) ∧ s00.μ (fr+k) ≤ 1
        rw [cμ, zz k hk]; simp
      · show ∑ k ∈ Finset.range S, bt s00.μ (fr+k) * 2^k = 0-1
        refine (Finset.sum_eq_zero fun k hk => ?_).trans rfl
        have : bt s00.μ (fr+k) = 0 := by
          unfold bt; rw [cμ, zz k (Finset.mem_range.mp hk)]; rfl
        rw [this]; simp
      · intro k hk
        show _ ∈ s00.r
        rw [cr]; exact zlv k hk)
    (fun m hm s' h' => off_mask_step hc hB hm h')
    (fun j hj s' h' => ⟨trivial, by simp only [slEv]; rw [h'.2.1 13 (by omega), c13]⟩) hnK
  set sK := loopIt (offMaskSt S nG) 15 s00 (2^S) with hsK
  obtain ⟨k15, kρ, k21, kμ, kb, ksum, koff, kr, klb, klo⟩ := hMI
  have kx : ∀ x, x ≤ 12 → sK.ρ x = s1.ρ x := fun x hx => by
    rw [kρ x (Or.inl (by omega)), cx x (by omega), zρ x (by omega) (by omega)]
  have hfin := off_fin (lim := lim) (P := P) (d := d) (B := lim.space) (fr := fr) (S := S) (K := 2^S)
    (cnt := ∑ j ∈ Finset.range (2^S), szD j) (rw := rw) (powT := powT) (mid := mid) (cut := cut)
    (repT := repT) sK (by rw [kρ 13 (Or.inl (by norm_num)), c13]) (by rw [kρ 20 (Or.inr rfl), c20])
    k21 (by rw [kx 3 (by norm_num), ρ3]) (by rw [kx 9 (by norm_num), ρ9])
    (by rw [kx 10 (by norm_num), ρ10]) (by rw [kx 11 (by norm_num), ρ11])
    (by rw [kx 12 (by norm_num), ρ12]) hsp le_rfl (hacc _ le_rfl)
  obtain ⟨hfok, hf0, hfμ, hfA, hfSeg, hfr1, hfr2, hfr3⟩ := hfin
  have hcZ : smCost ktE offZPost sZ ≤ 100 := by simp [smCost, offZPost, Sm.cost, Expr.cost]
  have hcP : smCost ktE offPre (m3init [b,r,fr] mem live) ≤ 100 := by
    simp [smCost, offPre, Sm.cost, Expr.cost]
  have hcF : smCost ktE offFin sK ≤ 300 := by simp [smCost, offFin, Sm.cost, Expr.cost]
  have hblk := blk_seq
    (blk_seq (blk_sm ktE hB offPre (m3init [b,r,fr] mem live) hpre)
      (blk_seq hzb (blk_sm ktE hB offZPost sZ (by simp [smOk, offZPost, Sm.ok, slRok]))))
    (blk_seq (blk_sm ktE hB [] s00 trivial) (blk_seq hMb (blk_sm ktE hB offFin sK hfok)))
  have hI := hblk live (by simp [m3init])
  rw [m3init_σ] at hI
  refine hI.mono (by
    simp only [Expr.cost, smCost, offTcost]
    rw [show 1+(nG*(108*S+308)+108*S+420)+7 = nG*(108*S+308)+108*S+428 by omega]
    omega) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  refine ⟨smRun ktE offFin sK, rfl, hr', hf0, ?_, fun z hz => ?_, fun k hk => hfr1 (klb k hk), fun j hj => ?_, hfr2,
    hfSeg, fun j hj => ?_⟩
  · intro z hz
    exact hfr1 (kr (clive hz))
  · rw [hfμ z (by omega) (Or.inl (by omega)), kμ z hz, cμfr z hz]
  · rcases Nat.lt_or_ge j (2^S) with hj' | hj'
    · exact hfr1 (klo j hj')
    · rw [show j = 2^S by omega]; exact hfr3
  · rcases Nat.lt_or_ge j (2^S) with hj' | hj'
    · rw [hfμ _ (by omega) (Or.inl (by omega))]; exact koff j hj'
    · rw [show j = 2^S by omega, hfA]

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
# H2 / Q3, bank `tabs`, `off`: size arithmetic and the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_arith (PP S : ℕ) (hPP : 1 ≤ PP) (h1 : S+8 ≤ 128*PP) (h2 : 5^S ≤ 2^144*PP^36) :
    S+2^S+9 ≤ 2^5000*PP^5000 ∧ 5^S ≤ 2^5000*PP^5000 ∧
      1836*(2^S*(S+1)^2) ≤ 2^5000*PP^5000 := by
  have hK : 2^S ≤ 2^144*PP^36 := (Nat.pow_le_pow_left (by norm_num) S).trans h2
  have hP1 : 1 ≤ PP^36 := Nat.one_le_pow _ _ hPP
  have hPle : PP ≤ PP^36 := by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 36 by norm_num)
  refine ⟨?_, h2.trans (h2q3kc_mono2 hPP (by norm_num) (by norm_num)), ?_⟩
  · have e1 : S+9 ≤ 2^8*PP^36 := by nlinarith
    have e2 : 2^8*PP^36+2^144*PP^36 ≤ 2^145*PP^36 := by nlinarith [Nat.one_le_two_pow (n := 144)]
    have e3 : 2^145*PP^36 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega
  · have hs : (S+1)^2 ≤ 2^14*PP^2 := by
      calc (S+1)^2 ≤ (128*PP)^2 := Nat.pow_le_pow_left (by omega) _
        _ = 2^14*PP^2 := by ring
    have e1 : 2^S*(S+1)^2 ≤ (2^144*PP^36)*(2^14*PP^2) := Nat.mul_le_mul hK hs
    have e2 : 1836*(2^S*(S+1)^2) ≤ 2^11*((2^144*PP^36)*(2^14*PP^2)) :=
      Nat.mul_le_mul (by norm_num) e1
    have e3 : 2^11*((2^144*PP^36)*(2^14*PP^2)) = 2^169*PP^38 := by ring
    have e4 : 2^169*PP^38 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega

theorem off_tcost_le (S nG : ℕ) (h : nG ≤ S+1) : offTcost S nG ≤ 1836*(2^S*(S+1)^2) := by
  unfold offTcost
  have hA : 1 ≤ 2^S := Nat.one_le_two_pow
  have h1 : nG*(108*S+308) ≤ 308*(S+1)^2 := by
    calc nG*(108*S+308) ≤ (S+1)*(108*S+308) := Nat.mul_le_mul_right _ h
      _ ≤ 308*(S+1)^2 := by nlinarith
  have h2 : nG*(108*S+308)+108*S+428 ≤ 736*(S+1)^2 := by nlinarith
  have h3 : 2^S*(nG*(108*S+308)+108*S+428) ≤ 2^S*(736*(S+1)^2) := Nat.mul_le_mul_left _ h2
  have h4 : 108*S+1100 ≤ 1100*(2^S*(S+1)^2) := by nlinarith [Nat.one_le_two_pow (n := S)]
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the block sizes of a dictionary as a function of the code
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- The size of the block of the code `m` (`0` beyond the codes). -/
def offSz (D : H2ADict x hp) (m : ℕ) : ℕ :=
  letI := D.fin
  letI := D.ord
  if h : m < 2^Fintype.card D.I then alignedMaskBlockSize D.sites D.cap ⟨m, h⟩ else 0

open Classical in
theorem offSz_sum (D : H2ADict x hp) :
    ∑ j ∈ Finset.range (2^@Fintype.card D.I D.fin), offSz D j = D.count := by
  letI := D.fin
  letI := D.ord
  unfold H2ADict.count
  rw [← Fin.sum_univ_eq_sum_range (fun j => offSz D j) (2^Fintype.card D.I)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold offSz
  simp only [dif_pos j.isLt]

open Classical in
theorem offSz_offsets (D : H2ADict x hp) (m : ℕ) (hm : m ≤ 2^@Fintype.card D.I D.fin) :
    letI := D.fin
    letI := D.ord
    ((alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0) =
      ∑ j ∈ Finset.range m, offSz D j := by
  letI := D.fin
  letI := D.ord
  exact off_offsets_getD (alignedMaskBlockSize D.sites D.cap) m hm

open Classical in
theorem offSz_le_count (D : H2ADict x hp) (m : ℕ) (hm : m ≤ 2^@Fintype.card D.I D.fin) :
    ∑ j ∈ Finset.range m, offSz D j ≤ D.count := by
  rw [← offSz_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)

open Classical in
theorem offSz_eq (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (nG siteTab capTab : ℕ) (eG : D.SG ≃ Fin nG) (mem : ℕ → ℤ)
    (hsite : ∀ g i, mem (siteTab+(eG g).val*h2QSites x hp+(e i).val) =
      if i ∈ D.sites g then 1 else 0)
    (hcap : ∀ g, mem (capTab+(eG g).val) = (D.cap g : ℤ)) (m : ℕ) (hm : m < 2^h2QSites x hp)
    (b : ℕ → ℕ) (hb : ∀ k < h2QSites x hp, b k ≤ 1)
    (hsum : ∑ k ∈ Finset.range (h2QSites x hp), b k * 2^k = m) :
    offSz D m = if ∀ g < nG, ∑ k ∈ Finset.range (h2QSites x hp),
        bt mem (siteTab+g*h2QSites x hp+k) * b k ≤ bt mem (capTab+g)
      then ∏ k ∈ Finset.range (h2QSites x hp), (4-3*b k) else 0 := by
  letI := D.fin
  letI := D.ord
  have hcard : Fintype.card D.I = h2QSites x hp := by simpa using Fintype.card_congr e
  have hm' : m < 2^Fintype.card D.I := by rw [hcard]; exact hm
  unfold offSz
  rw [dif_pos hm']
  exact off_size_eq D.sites D.cap e he nG eG (fun g' k => bt mem (siteTab+g'*h2QSites x hp+k))
    (fun g' => bt mem (capTab+g')) (fun g i => by
      unfold bt; rw [hsite]; split_ifs <;> simp)
    (fun g => by unfold bt; rw [hcap]; simp) b hb m hm' hsum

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
# H2 / Q3, bank `tabs`, `off`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem H2Q3KRepAt.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {repT fr fr' : ℕ}
    (h : H2Q3KRepAt D mem live repT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KRepAt D mem' live' repT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive h2, fun t ht c hc => ?_⟩
  have hq : t*D.cols+c < D.tags*D.cols := by nlinarith
  have e : mem' (repT+t*D.cols+c) = mem (repT+t*D.cols+c) := hSame _ (by omega)
  rw [e]
  exact h3 t ht c hc

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
theorem h2q3kt_off_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr rw frw r₁ fr₁ dsc powT repT : ℕ} {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)}
    {P : Program} {d : ℕ} (hS : Std lim)
    (hSeg : Seg mem r [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),
      (selectorLowFullFoldCutoff (mid x hp) : ℤ),(repT : ℤ)])
    (hSpan : oracleLightDenseSpan live r 6) (hfrw : frw ≤ r) (hrfr : r+6 ≤ fr)
    (hW : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw)
    (hPow : H2Q3KPowAt x hp mem live powT r) (hRep : H2Q3KRepAt D mem live repT r)
    (hsp : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ 1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) ∧
      OracleNativeInitializedExec lim P d h2q3ktOffBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabO Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  have hNat0 := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat0
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
  obtain ⟨hA1, hA2, hA3⟩ := off_arith PP (h2QSites x hp) hPP hS8 h5
  rw [hpb] at hsp ⊢
  have gs := fun i (hi : i < 6) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 6) => h2q3m6_span_mem hSpan i hi
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hnG1 : nG ≤ h2QSites x hp+1 := hnG.1
  have hKS : 2^h2QSites x hp ≤ 5^h2QSites x hp := Nat.pow_le_pow_left (by norm_num) _
  have h5' : 5^h2QSites x hp ≤ lim.space := by omega
  have hsp' : fr+h2QSites x hp+2^h2QSites x hp+1+8 ≤ lim.space := by omega
  have hnG' : nG ≤ lim.space := by omega
  have hSq : (h2QSites x hp+1)^2 ≤ 2^5000*PP^5000 := by
    have : (h2QSites x hp+1)^2 ≤ 1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) := by
      calc _ ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hgS : nG*h2QSites x hp ≤ lim.space := by
    have h := Nat.mul_le_mul hnG1 (Nat.le_succ (h2QSites x hp))
    have e : (h2QSites x hp+1)*(h2QSites x hp+1) = (h2QSites x hp+1)^2 := (sq _).symm
    rw [e] at h
    clear * - h hSq hsp; omega
  have m1 : mem (r+1) = rw := by simpa using gs 1 (by norm_num)
  have m2 : mem (r+2) = powT := by simpa using gs 2 (by norm_num)
  have m3 : mem (r+3) = mid x hp := by simpa using gs 3 (by norm_num)
  have m4 : mem (r+4) = selectorLowFullFoldCutoff (mid x hp) := by simpa using gs 4 (by norm_num)
  have m5 : mem (r+5) = repT := by simpa using gs 5 (by norm_num)
  have hsite_raw : ∀ g < nG, ∀ k < h2QSites x hp, siteTab+g*h2QSites x hp+k < fr ∧
      ((siteTab+g*h2QSites x hp+k : ℕ) : ℤ) ∈ live ∧
      (mem (siteTab+g*h2QSites x hp+k) = 0 ∨ mem (siteTab+g*h2QSites x hp+k) = 1) := by
    intro g hg k hk
    have hlt : g*h2QSites x hp+k < nG*h2QSites x hp := by
      have h : (g+1)*h2QSites x hp ≤ nG*h2QSites x hp := Nat.mul_le_mul_right _ hg
      rw [Nat.add_mul, Nat.one_mul] at h
      clear * - h hk; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_assoc]; exact h2q3m6_span_mem d1 _ hlt
    · have := hsite (eG.symm ⟨g, hg⟩) (e.symm ⟨k, hk⟩)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]; split_ifs <;> simp
  have hcap_raw : ∀ g < nG, capTab+g < fr ∧ ((capTab+g : ℕ) : ℤ) ∈ live ∧ 0 ≤ mem (capTab+g) := by
    intro g hg
    refine ⟨by omega, h2q3m6_span_mem d2 _ hg, ?_⟩
    have := hcap (eG.symm ⟨g, hg⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact Int.natCast_nonneg _
  have hacc : ∀ m ≤ 2^h2QSites x hp, ∑ j ∈ Finset.range m, offSz D j ≤ lim.space := by
    intro m hm
    have h1 := offSz_le_count D m (by rw [hcard]; exact hm)
    have h2 := h2q3kc_count_le D
    rw [hcard] at h2
    omega
  have hrun := h2q3kt_off_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := h2QSites x hp) (nG := nG) (siteTab := siteTab) (capTab := capTab)
    (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp)) (repT := repT)
    (mem := mem) (live := live) (offSz D) hS hsp' h5' hnG' hgS (by omega) hrfr (by omega) (by omega)
    m1 m2 m3 m4 m5
    (gm 1 (by norm_num)) (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num))
    (gm 5 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegW 2 (by simp)) (h2q3m6_span_mem hSpanW 2 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegD 0 (by simp)) (by simpa using h2q3m1_seg_get hSegD 1 (by simp))
    (by simpa using h2q3m1_seg_get hSegD 2 (by simp)) (by simpa using h2q3m1_seg_get hSegD 3 (by simp))
    (by simpa using h2q3m6_span_mem hSpD 0 (by norm_num)) (by simpa using h2q3m6_span_mem hSpD 1 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpD 2 (by norm_num)) (by simpa using h2q3m6_span_mem hSpD 3 (by norm_num))
    hsite_raw hcap_raw hacc
    (fun m hm bb hbb hsum => offSz_eq D e hmono nG siteTab capTab eG mem (fun g i => by convert hsite g i) hcap m hm bb hbb hsum)
  generalize 2^5000*PP^5000 = K at *
  have hA1' : h2QSites x hp+2^h2QSites x hp+9 ≤ K := hA1
  clear hSq hA2 hA3 h5 hS8 hpb hq hqn hPP hsite_raw hcap_raw hacc hgS hsp hnG' h5' hKS
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6, p7⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z hz
  have hcnt : (∑ j ∈ Finset.range (2^h2QSites x hp), offSz D j) = D.count := by
    have := offSz_sum D
    rwa [hcard] at this
  rw [hcnt] at p6
  have hSw : ∀ z < frw, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hSp : ∀ z < r, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hLv : live ⊆ r' := p1.trans hr'
  have key : ∀ A S' : ℕ, fr ≤ fr+S'+A+1 ∧ fr+S'+A+1 < fr+S'+A+9 ∧ r ≤ fr+S'+A+1 ∧ frw ≤ fr+S'+A+1 := fun A S' => by omega
  obtain ⟨k1, k2, k3, k4⟩ := key (2^h2QSites x hp) (h2QSites x hp)
  refine ⟨sF.σ, t, r', fr+h2QSites x hp+2^h2QSites x hp+1,
    fr+h2QSites x hp+2^h2QSites x hp+9, ht.trans (off_tcost_le _ _ hnG1), hex, ?_, k1, k2,
    by omega, ?_, hr' (by simpa using p5 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+h2QSites x hp+2^h2QSites x hp+1) = _
    simpa using h2q3m1_seg_get p6 0 (by simp)
  refine ⟨rw, frw, r₁, fr₁, dsc, powT, repT, fr+h2QSites x hp, D, e,
    ⟨p6, h2q3m6_span_of fun i hi => hr' (p5 i (by simpa using hi)), k4,
      by simp only [List.length_cons, List.length_nil]; omega, hW.frame hSw hLv⟩,
    hPow.frame (fr' := fr+h2QSites x hp+2^h2QSites x hp+1) hSp hLv k3,
    hRep.frame (fr' := fr+h2QSites x hp+2^h2QSites x hp+1) hSp hLv k3, ?_⟩
  refine ⟨le_of_eq (by ring), h2q3m6_span_of fun i hi => hr' (p4 i (Nat.lt_succ_iff.mp hi)), ?_⟩
  intro m hm
  have hm' : m ≤ 2^h2QSites x hp := by omega
  show sF.μ (fr+h2QSites x hp+m) = _
  rw [p7 m hm']
  exact congrArg Nat.cast (offSz_offsets D m (by rw [hcard]; exact hm')).symm

end
end Frontier
end APSPResearch
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_idx_inj {t t' c c' n : ℕ} (hc : c < n) (hc' : c' < n) (h : t*n+c = t'*n+c') :
    t = t' ∧ c = c' := by
  have h1 : t = t' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · have : (t+1)*n ≤ t'*n := Nat.mul_le_mul_right _ h2
      nlinarith
    · have : (t'+1)*n ≤ t*n := Nat.mul_le_mul_right _ h2
      nlinarith
  subst h1
  exact ⟨rfl, by omega⟩

open Classical in
theorem h2q3kt_rep_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr rw frw r₁ fr₁ dsc powT : ℕ} {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)}
    {P : Program} {d : ℕ} (hS : Std lim)
    (hSeg : Seg mem r [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),
      (selectorLowFullFoldCutoff (mid x hp) : ℤ),(h2QReqs x hp : ℤ)])
    (hSpan : oracleLightDenseSpan live r 6) (hfrw : frw ≤ r) (hrfr : r+6 ≤ fr)
    (hW : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw)
    (hPow : H2Q3KPowAt x hp mem live powT r) (hsp : fr+D.tags*D.cols+6 ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ 108*(D.tags*D.cols)+120*h2QReqs x hp+1400 ∧
      OracleNativeInitializedExec lim P d h2q3ktRepBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧ fr' ≤ fr+D.tags*D.cols+6 ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabR Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  have hNat0 := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat0
  obtain ⟨hDt, -⟩ := hFacts
  let tf : ℕ → ℕ := fun z => if h : z < h2QReqs x hp then D.request ⟨z, h⟩ else 0
  let cf : ℕ → ℕ := fun z => if h : z < h2QReqs x hp then D.job ⟨z, h⟩ else 0
  have gs := fun i (hi : i < 6) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 6) => h2q3m6_span_mem hSpan i hi
  have hrun := h2q3kt_rep_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (reqs := h2QReqs x hp) (dsc := dsc) (tags := D.tags) (cols := D.cols) (reqTab := reqTab)
    (jobTab := jobTab) (mem := mem) (live := live) tf cf hS hsp hrfr (by omega) (by omega)
    (by simpa using gs 1 (by norm_num)) (by simpa using gs 2 (by norm_num))
    (by simpa using gs 3 (by norm_num)) (by simpa using gs 4 (by norm_num))
    (by simpa using gs 5 (by norm_num))
    (gm 1 (by norm_num)) (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num))
    (gm 5 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegW 2 (by simp)) (by simpa using h2q3m1_seg_get hSegW 3 (by simp))
    (by simpa using h2q3m1_seg_get hSegW 4 (by simp))
    (h2q3m6_span_mem hSpanW 2 (by norm_num)) (h2q3m6_span_mem hSpanW 3 (by norm_num))
    (h2q3m6_span_mem hSpanW 4 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegD 5 (by simp)) (by simpa using h2q3m1_seg_get hSegD 6 (by simp))
    (h2q3m6_span_mem hSpD 5 (by norm_num)) (h2q3m6_span_mem hSpD 6 (by norm_num))
    (fun z hz => by simp only [tf, dif_pos hz]; exact (hreq ⟨z, hz⟩).1)
    (fun z hz => by simp only [cf, dif_pos hz]; exact (hreq ⟨z, hz⟩).2.2)
    (fun z hz => ⟨by omega, by omega⟩)
    (fun z hz => ⟨h2q3m6_span_mem d3 z hz, h2q3m6_span_mem d4 z hz⟩)
    (fun z hz => by
      simp only [tf, cf, dif_pos hz]
      have h1 := (hDt ⟨z, hz⟩).1
      have h2 := (hDt ⟨z, hz⟩).2
      nlinarith)
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  refine ⟨sF.σ, t, r', fr+D.tags*D.cols, fr+D.tags*D.cols+6, ht, hex, ?_, by omega, by omega,
    by omega, ?_, hr' (by simpa using p3 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+D.tags*D.cols) = ((fr+D.tags*D.cols+6 : ℕ) : ℤ)
    simpa using h2q3m1_seg_get p5 0 (by simp)
  have hSw : ∀ z < frw, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hSp : ∀ z < r, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hLv : live ⊆ r' := p1.trans hr'
  refine ⟨rw, frw, r₁, fr₁, dsc, powT, fr, D, e, ⟨p5, h2q3m6_span_of fun i hi => hr' (p3 i hi),
    by omega, by simp only [List.length_cons, List.length_nil]; omega, hW.frame hSw hLv⟩, hPow.frame (fr' := fr+D.tags*D.cols) hSp hLv (by omega),
    by omega, h2q3m6_span_of fun i hi => hr' (p4 i hi), ?_⟩
  intro t0 ht0 c hc
  have hq : t0*D.cols+c < D.tags*D.cols := by nlinarith
  have hq0 : D.tags*D.cols ≤ D.tags*D.cols := le_rfl
  by_cases hexz : ∃ z < h2QReqs x hp, tf z*D.cols+cf z = t0*D.cols+c
  · right
    obtain ⟨z', hz', hzq', hv⟩ := (p6 _ hq).1 hexz
    simp only [tf, cf, dif_pos hz'] at hzq'
    obtain ⟨e1, e2⟩ := kt_idx_inj hc ((hDt ⟨z', hz'⟩).2) hzq'.symm
    refine ⟨⟨z', hz'⟩, ?_, e1.symm, e2.symm⟩
    show sF.μ (fr+t0*D.cols+c) = _
    rw [Nat.add_assoc, hv]
  · left
    refine ⟨?_, fun z ⟨h1, h2⟩ => hexz ⟨z.val, z.2, ?_⟩⟩
    · show sF.μ (fr+t0*D.cols+c) = _
      rw [Nat.add_assoc]
      exact (p6 _ hq).2 fun z hz hzq => hexz ⟨z, hz, hzq⟩
    · simp only [tf, cf, dif_pos z.2, h1, h2]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the stage `frontierH2Q3KT_rep_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock of `rep` on every input is at most `K·(env+1)` plus an envelope term. -/
theorem h2q3kt_rep_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hvol : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n])
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    108*(D.tags*D.cols)+120*h2QReqs x hp+1400 ≤
      h2Clock (120*K₀+1400) (max N₀ Q.N) (fun pars => 228*polyBound 5000 5000 pars+1400)
        (foldedScratchOracleTask.pars x) := by
  classical
  unfold h2Clock
  by_cases hR : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hR]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hR (hPack (h2Regular_mono (le_max_right N₀ Q.N) hR)) hcard
    have hY : 1 ≤ h2Q3KY D := by unfold h2Q3KY; omega
    have h1 : D.tags*D.cols ≤ (D.tags*D.cols+1)*h2Q3KY D :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hY)
    unfold h2Q3KFillWork at h
    have h3 : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    have h4 : (120*K₀+1400)*(h2Env (foldedScratchOracleTask.pars x)+1) =
        120*(K₀*(h2Env (foldedScratchOracleTask.pars x)+1)) +
          1400*(h2Env (foldedScratchOracleTask.pars x)+1) := by ring
    have h5 : 1400 ≤ 1400*(h2Env (foldedScratchOracleTask.pars x)+1) :=
      Nat.le_mul_of_pos_right _ h3
    omega
  · rw [if_neg hR]
    have h1 := h2q3kt_N_le x D hvol
    have h2 := h2q3kt_reqs_le x hp
    beta_reduce
    omega

def h2q3ktRepNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (rep, native S) -/
theorem frontierH2Q3KT_rep_done : stub_pi% @frontierH2Q3KT_rep.stmt := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun _ => [h2q3ktRepBody]) 0 (120*K₀+1400) (max N₀ Q.N)
    (fun pars => 228*polyBound 5000 5000 pars+1400) h2q3ktRepNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow⟩ := hPre
  have hbody : P[base+0]? = some h2q3ktRepBody := by
    rw [hInst 0 (by simp)]; simp
  have hvol := hW.2.2.2.2.2.2.2.2.1
  have hN := h2q3kt_N_le x D hvol
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktRepNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktRepNeed] at hc
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_rep_core (P := P) (d := d) hS hSeg hSpan hfrw hrfr hW hPow (by omega)
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_rep_clock hK x hp D (e := e) hvol hW.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktRepNeed]; omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the stage `frontierH2Q3KT_off_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3kt_off_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) ≤
      h2Clock (1836*K₀) (max N₀ Q.N) (fun pars => polyBound 5000 5000 pars)
        (foldedScratchOracleTask.pars x) := by
  classical
  unfold h2Clock
  by_cases hR : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hR]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hR (hPack (h2Regular_mono (le_max_right N₀ Q.N) hR)) hcard
    have h4 : (1836*K₀)*(h2Env (foldedScratchOracleTask.pars x)+1) =
        1836*(K₀*(h2Env (foldedScratchOracleTask.pars x)+1)) := by ring
    omega
  · rw [if_neg hR]
    obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
    obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
    obtain ⟨-, -, hA3⟩ := off_arith PP (h2QSites x hp) hPP hS8 h5
    beta_reduce
    rw [hpb]
    omega

def h2q3ktOffNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (off, native M) -/
theorem frontierH2Q3KT_off_done : stub_pi% @frontierH2Q3KT_off.stmt := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun _ => [h2q3ktOffBody]) 0 (1836*K₀) (max N₀ Q.N)
    (fun pars => polyBound 5000 5000 pars) h2q3ktOffNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, repT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow, hRep⟩ :=
    hPre
  have hbody : P[base+0]? = some h2q3ktOffBody := by
    rw [hInst 0 (by simp)]; simp
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktOffNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktOffNeed] at hc
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_off_core (P := P) (d := d) hS hSeg hSpan hfrw hrfr hW hPow hRep (by omega)
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_off_clock hK x hp D (e := e) hW.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktOffNeed]; omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock bound of `pow`. -/
def ktPowT (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  12*mid x hp+108*x.n+108*(mid x hp*20+3)+108*mid x hp+1300

open Classical in
theorem h2q3kt_pow_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr : ℕ} {P : Program} {d pc : ℕ} (hS : Std lim) (hD : d < lim.depth)
    (hpc : P[pc]? = some pcClog4Body)
    (hPre : H2Q3DWords Q ps lim x hp hn source plan b hb mem live r fr)
    (hc : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ ktPowT x hp ∧
      OracleNativeInitializedExec lim P d (h2q3ktPowBody pc) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabP Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW := h2Q3K_words_iff.mp hPre
  obtain ⟨r₁, fr₁, dsc, D, e, hWd⟩ := hW
  have hW0 := hWd
  obtain ⟨hSeg, hSpan, hfr1, hrfr, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  obtain ⟨ctx, red, hSegR, hSpanR, hctx, hr₁, hCtxOk, -⟩ := hRed
  obtain ⟨c0, c5, c6, lc0, lc5, lc6⟩ := kt_ctx_cells hCtxOk
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat
  set pb := polyBound 5000 5000 (foldedScratchOracleTask.pars x) with hpb
  have hpb1 : 1 ≤ pb := h2Q_polyBound_pos _ _ _
  obtain ⟨hsn, hnn, hlen, hreq', hL, hsit, h23, hpw, hcc, hA, hMC, hB4, hB1⟩ :=
    kt_pow_nums x hp hn hs1 hpn hsp4 (sp := lim.space) (by omega)
  obtain ⟨-, -, -, -, hL9, -⟩ := kt_pow_nums x hp hn hs1 hpn hsp4 (sp := pb) le_rfl
  have hM : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have gs := fun i (hi : i < 5) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 5) => h2q3m6_span_mem hSpan i hi
  have m1 : mem (r+1) = r₁ := by simpa using gs 1 (by norm_num)
  have m2 : mem (r+2) = dsc := by simpa using gs 2 (by norm_num)
  have f1 : mem (r₁+1) = ctx := by simpa using h2q3m1_seg_get hSegR 1 (by simp)
  have e0 : mem dsc = (h2QSites x hp : ℤ) := by simpa using h2q3m1_seg_get hSegD 0 (by simp)
  have hrun := kt_pow_run (lim := lim) (P := P) (d := d) (pc := pc) (b := b) (r := r) (fr := fr)
    (r₁ := r₁) (ctx := ctx) (dsc := dsc) (n := x.n) (s := x.s) (p := x.p) (sites := h2QSites x hp)
    (mem := mem) (live := live) hS hpc hD (by omega) (by omega) (by omega) (by omega) hB4 hB1
    m1 f1 c0 c5 c6 m2 e0 (by simpa using gm 1 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpanR 1 (by norm_num))
    lc0 lc5 lc6 (by simpa using gm 2 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpD 0 (by norm_num)) hs1 hsn hnn hlen hreq' (by omega) hsit h23
    (by omega) hpw hcc hA hMC
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hcut : Nat.clog 4 (x.s*x.p)*16049728942921248/100000000000000000+1 =
      selectorLowFullFoldCutoff (mid x hp) := by
    unfold selectorLowFullFoldCutoff
    rw [← hM, show 2*Nat.clog 4 (x.s*x.p)*8024864471460624 = Nat.clog 4 (x.s*x.p)*16049728942921248
      by ring]
    rw [show (10:ℕ)^17 = 100000000000000000 by norm_num]
  have hreqe : (x.n+x.s-1)/x.s*(x.n*x.n)*(h2QSites x hp+1) = h2QReqs x hp := by
    have h1 : h2QSites x hp+1 = runs x hp := by simp only [runs, h2QSites]; omega
    show x.len*(h2QSites x hp+1) = x.len*runs x hp
    rw [h1]
  have hWb : walshRedistributionWeightBits (2*mid x hp) = Nat.clog 4 (x.s*x.p)*20+3 := by
    simp only [walshRedistributionWeightBits]; rw [hM]; ring
  rw [hcut, hreqe] at p5
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  have hLv : live ⊆ r' := p1.trans hr'
  refine ⟨sF.σ, t, r', fr+(Nat.clog 4 (x.s*x.p)*20+3), fr+(Nat.clog 4 (x.s*x.p)*20+3)+6, ht, hex,
    ?_, by omega, by omega, by omega, ?_, hr' (by simpa using p3 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+(Nat.clog 4 (x.s*x.p)*20+3)) = _
    simpa using h2q3m1_seg_get p5 0 (by simp)
  refine ⟨r, fr, r₁, fr₁, dsc, fr, D, e, ⟨p5, h2q3m6_span_of fun i hi => hr' (p3 i hi), by omega,
    by simp only [List.length_cons, List.length_nil]; omega, hWd.frame hSame hLv⟩, ?_⟩
  refine ⟨by rw [hWb], ?_, ?_⟩
  · rw [hWb]; exact h2q3m6_span_of fun i hi => hr' (p4 i hi)
  · rw [hWb]; exact p6

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the stage `frontierH2Q3KT_pow_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_pow_T_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) : ktPowT x hp ≤ 2400*(h2QReqs x hp+1) := by
  have hpos : 1 ≤ x.p := hp
  obtain ⟨-, hc2⟩ := kt_clog_pow x.s x.p hs1 hpos
  have hspn : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp4
  have hM : mid x hp ≤ x.n := hc2.trans hspn
  have hr := kt_n_le_reqs x hp hn0 hs1
  unfold ktPowT
  omega

/-- The clock of `pow` on every input. -/
theorem h2q3kt_pow_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    ktPowT x hp ≤ h2Clock (2400*K₀+2400) (max N₀ Q.N)
      (fun pars => 2400*polyBound 5000 5000 pars+2400) (foldedScratchOracleTask.pars x) := by
  classical
  have hT := kt_pow_T_le x hp hn0 hs1 hsp4
  unfold h2Clock
  by_cases hReg : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hReg]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hReg (hPack (h2Regular_mono (le_max_right N₀ Q.N) hReg)) hcard
    have hR : h2QReqs x hp ≤ K₀*(h2Env (foldedScratchOracleTask.pars x)+1) :=
      le_trans (Nat.le_add_left _ _) h
    clear h hcard hPack hK hsp4 hReg
    generalize h2QReqs x hp = R at *
    generalize ktPowT x hp = T at *
    generalize h2Env (foldedScratchOracleTask.pars x) = E at *
    have h3 : 1 ≤ E+1 := by omega
    have h4 : (2400*K₀+2400)*(E+1) =
        2400*(K₀*(E+1)) + 2400*(E+1) := by ring
    have h5 : 2400 ≤ 2400*(E+1) := Nat.le_mul_of_pos_right _ h3
    linarith
  · rw [if_neg hReg]
    have h2 := h2q3kt_reqs_le x hp
    beta_reduce
    have h0 := Nat.zero_le ((2400*K₀+2400)*(h2Env (foldedScratchOracleTask.pars x)+1))
    clear hsp4 hPack hK hReg
    generalize polyBound 5000 5000 (foldedScratchOracleTask.pars x) = PB at *
    generalize h2QReqs x hp = R at *
    generalize ktPowT x hp = T at *
    linarith

def h2q3ktPowNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (pow, native M) -/
theorem frontierH2Q3KT_pow_done : stub_pi% @frontierH2Q3KT_pow.stmt := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun base => [h2q3ktPowBody (base+1), pcClog4Body]) 0 (2400*K₀+2400)
    (max N₀ Q.N) (fun pars => 2400*polyBound 5000 5000 pars+2400) h2q3ktPowNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  have hbody : P[base+0]? = some (h2q3ktPowBody (base+1)) := by
    rw [hInst 0 (by simp)]; simp
  have hpc : P[base+1]? = some pcClog4Body := by
    rw [hInst 1 (by simp)]; simp
  obtain ⟨r₁, fr₁, dsc, D, e, hWd⟩ := h2Q3K_words_iff.mp hPre
  obtain ⟨ctx, red, -, -, -, -, hCtxOk, -⟩ := hWd.2.2.2.2.1
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktPowNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktPowNeed] at hc
  have hD : d < lim.depth := by
    have := hNeed.depth
    simp only [h2q3ktPowNeed] at this
    omega
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_pow_core (P := P) (d := d) (pc := base+1) hS hD hpc hPre hc
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_pow_clock hK x hp hn hs1 hsp4 D (e := e) hWd.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktPowNeed]; omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the semantic equalities (slab, band number, `b`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_symm1 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    ((finProdFinEquiv.symm z).1.val : ℕ) = z.val/(h2QSites x hp+1) := by
  simp [finProdFinEquiv, Fin.divNat, runs, h2q3k1tp_sites_eq x hp]

theorem h2q3k1ak_slab_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    h2q3k1aSlab z = z.val/(h2QSites x hp+1)/(x.n*x.n) := by
  unfold h2q3k1aSlab; rw [h2q3k1ak_symm1]

theorem h2q3k1ak_bandNo_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool)
    (q slab t res rq rr tq tr sd idx f w : ℕ)
    (hq : q = z.val/(h2QSites x hp+1)) (hslab : slab = q/(x.n*x.n)) (ht : t = q-slab*(x.n*x.n))
    (hres : res = h2q3wpRes x source t) (hsd : sd = oracleUnitSide x.p) (hrq : rq = res/sd)
    (hrr : rr = res-rq*sd) (htq : tq = t/x.n) (htr : tr = t-tq*x.n)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) (hf : f = if right then 1 else 0)
    (hw : w = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*4^(outer x hp)) :
    h2q3k1aBandNo hn source z right = idx/w := by
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hside : 0 < sd := by rw [hsd]; exact (oracleUnitSide_bounds hp).1
  have ht' : t = q%(x.n*x.n) := by rw [ht, hslab, Nat.mod_def]; ring_nf
  have htq' : tq = q/x.n%x.n := by rw [htq, ht', Nat.mod_mul_right_div_self]
  have htr' : tr = q%x.n := by
    rw [htr, htq, ht']
    have h1 : q%(x.n*x.n)%x.n = q%x.n := Nat.mod_mod_of_dvd q (Dvd.intro _ rfl)
    have h2 := Nat.mod_add_div (q%(x.n*x.n)) x.n
    have h3 : x.n*(q%(x.n*x.n)/x.n) = q%(x.n*x.n)/x.n*x.n := Nat.mul_comm _ _
    omega
  have hrr' : rr = res%sd := by
    rw [hrr, hrq]
    have h2 := Nat.mod_add_div res sd
    have h3 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    omega
  have hpos := h2q3wpos_val x hp source hn q
  have hq1 : (finProdFinEquiv.symm z).1.val = q := by rw [h2q3k1ak_symm1, hq]
  have hpos2 : h2q3wPos x hp source hn q = (res%sd+sd*tr, res/sd+sd*tq) := by
    rw [hpos, hres, hsd, ← ht', htq', htr']
  unfold h2q3wPos at hpos2
  unfold h2q3k1aBandNo
  rw [hq1]
  simp only [Prod.mk.injEq] at hpos2
  obtain ⟨e1, e2⟩ := hpos2
  have hmid : (oracleUnitPackedLayout x q hp).middleBits = mid x hp := rfl
  dsimp only
  rw [hmid]
  unfold selectorPhysicalBandWidth
  rw [← hw]
  cases right
  · have : f ≠ 1 := by simp [hf]
    rw [if_neg this] at hidx
    simp only [Bool.false_eq_true, if_false]
    rw [hidx, e1, hrr']
  · have : f = 1 := by simp [hf]
    rw [if_pos this] at hidx
    simp only [if_true]
    rw [hidx, e2, hrq]

theorem h2q3k1ak_b_lt {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    b < 4^(mid x hp) := by
  obtain ⟨F, -, -⟩ := h2q3k1atr_facts (h2q3k1a2_pre h).1
  have h1 := F.b10.1
  have h2 := F.b10.2
  calc b < plan.shiftsL.length*plan.shiftsR.length := hb
    _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul h1 h2
    _ = 4^mid x hp := by rw [← mul_pow]; norm_num

theorem h2q3k1ak_r0 {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    (o.r₀ : ℤ) ∈ live ∧ 0 ≤ mem o.r₀ ∧ o.r₀ < oc := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hSeg := hRec.1
  have hSp := hRec.2.1
  have hr10 := hRec.2.2.2.1
  refine ⟨hlive (by simpa using hSp 0 (by norm_num) (by norm_num)), ?_, by omega⟩
  rw [hlow _ (by omega)]
  have := hSeg 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [this]; positivity

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the facts the core needs (part 1: words and the reads)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The word and space facts of the key, in plain naturals (`W = h2Q3KW x`). -/
theorem h2q3k1ak_words (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (S L cnt W : ℕ)
    (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n) (hS : S = 2*L)
    (hP : ∀ i j, i ≤ 50 → j ≤ 3000 → 2^(i*S)*(x.n+1)^j ≤ W) (hcnt : 12^L ≤ cnt) :
    x.n*x.n ≤ W ∧ S+1 ≤ W ∧ x.n+1 ≤ W ∧ 8*x.n ≤ W ∧ 4*(x.n*x.n) ≤ W ∧ 2^L ≤ cnt ∧ 4^L ≤ cnt ∧
      8^L ≤ cnt := by
  have hn1 : 1 ≤ x.n := by omega
  obtain ⟨h8, h4⟩ := h2q3k1ak_n8 hn1
  have e0 := hP 0 2 (by norm_num) (by norm_num)
  have e1 := hP 1 0 (by norm_num) (by norm_num)
  have e2 := hP 0 1 (by norm_num) (by norm_num)
  have e3 := hP 0 4 (by norm_num) (by norm_num)
  simp only [zero_mul, pow_zero, one_mul, one_mul, pow_one, mul_one] at e0 e1 e2 e3
  have hSS : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have hnn : x.n*x.n ≤ (x.n+1)^2 := by nlinarith
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the specification from the core
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_spec (Q : H2MDictReq) (ps : PlanStage) (a : ℕ) (P : Program)
    (hinst : Installed P a (h2q3k1akLib a)) : H2Q3K1aTpKeySpec Q ps 2000 a P := by
  obtain ⟨hB0, hPc, hPd, hPp, hPh, hPg, hPq⟩ := h2q3k1akLib_get hinst
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc
  obtain ⟨ctx, red, m3, m4, m2, m5, m6, l2, l3, l4, l5, l6, s2, s4, s6, hres⟩ := h2q3k1ak_reads hPre
  obtain ⟨m1, m7, m8, -, m9, mb, l1, l7, l8, -, l9, lb, hr10, s7, s8⟩ := h2q3k1tp_reads hPre
  obtain ⟨hr0l, hr0n, hr0o⟩ := h2q3k1ak_r0 hPre
  have hblt := h2q3k1ak_b_lt hPre
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := hPre
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := h2q3k1tp_sites_eq x hp
  have hdiv := h2q3k1tp_div_word x hp hn hs1 hpn hsp4 z
  have hzle := h2q3k1tp_z_le x hp hn hs1 z
  have hclog := h2q3k1tp_clog_le x hp hn hs1 z
  have hP := fun i j (hi : i ≤ 50) (hj : j ≤ 3000) => h2q3k1tp_pow_mul_le x hp hpn hsp4 i j hi hj
  have hsw := hStd.space_le
  have hWB : ∀ m : ℕ, m ≤ h2Q3KW x → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) (show ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word from hW)
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hY : h2Q3KY o.D = (o.D.count+1)*(h2QSites x hp+1)^4+(Nat.log 2 x.n+1) := rfl
  have hLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*((h2QSites x hp+8)*(h2QSites x hp+8)) := by
    unfold h2q3k1aLc; ring
  have hsl := h2q3k1ak_slab_eq x hp z
  have hsd0 := oracleUnitSide_bounds hp
  have hlg := h2q3k1tp_n_lt x.n hn
  rw [hLc] at hLoc
  have hgeq := h2q3k1ak_g_eq hLoc.2.2.1
  have hgle := h2q3k1ak_g_le (mid x hp) (outer x hp) (oc+16*((h2QSites x hp+8)*(h2QSites x hp+8))
    +(mid x hp+outer x hp)*(mid x hp+outer x hp)) mem
  have hdens := selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp)
  have hcard1 : 1 ≤ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
    have h1 : (1 : ℝ) ≤ (((mid x hp+outer x hp).choose (mid x hp) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℝ) := by
      linarith
    exact_mod_cast h2
  have hbN := h2q3k1ak_bandNo_eq x hp hn source z right
  have hwd := h2q3k1ak_words x hp hn (h2QSites x hp) (mid x hp+outer x hp) o.D.count (h2Q3KW x) hs1 hpn
    hS hP hcnt12
  generalize hSd : h2QSites x hp = S at *
  set L := mid x hp + outer x hp with hLd
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.clog 4 (z.val+1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = z.val/(S+1) := ⟨_, rfl⟩
  obtain ⟨slab, hslab⟩ : ∃ slab, slab = q/(x.n*x.n) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q-slab*(x.n*x.n) := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ aa, aa = Nat.clog 4 x.p := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ sd, sd = 2^aa := ⟨_, rfl⟩
  obtain ⟨res, hresd⟩ : ∃ res, res = (mem (red+t)).toNat := ⟨_, rfl⟩
  obtain ⟨rq, hrq⟩ : ∃ rq, rq = res/sd := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = res-rq*sd := ⟨_, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ tq, tq = t/x.n := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ tr, tr = t-tq*x.n := ⟨_, rfl⟩
  obtain ⟨gt, hgt⟩ : ∃ gt, gt = oc+16*((S+8)*(S+8))+L*L := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (h2q3k1abSg (mid x hp) mem gt (2^L)).length := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p4, p4 = 4^(outer x hp) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = g*p4 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = if right then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx, idx = if f = 1 then rq+sd*tq else rr+sd*tr := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = Nat.clog 4 (idx+1) := ⟨_, rfl⟩
  obtain ⟨bn, hbn⟩ : ∃ bn, bn = idx/w := ⟨_, rfl⟩
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have ht' : t = q%(x.n*x.n) := by rw [ht, hslab, Nat.mod_def]; ring_nf
  have htlt : t < x.n*x.n := by rw [ht']; exact Nat.mod_lt _ hnn
  obtain ⟨hm1, hlr, hoc1, hres2⟩ := hres t htlt
  have hsdd : sd = oracleUnitSide x.p := by rw [hsd, haa]; rfl
  have hresE : res = h2q3wpRes x source t := by
    rw [hresd, hm1]; simp
  have hresl : res < sd*sd := by rw [hresE, hsdd]; exact hres2
  have hgw : g = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
    rw [hg, hgt]; exact hgeq
  have hwc : w = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*4^(outer x hp) := by
    rw [hw, hgw, hp4]
  have hw1 : 1 ≤ w := by
    rw [hwc]; exact Nat.mul_pos (by omega) (by positivity)
  have hbnE := hbN q slab t res rq rr tq tr sd idx f w hq hslab ht hresE hsdd hrq hrr htq htr hidx hf hwc
  have hslE : h2q3k1aSlab z = slab := by rw [hsl, hslab, hq]
  obtain ⟨hnnW, hSW, hn1W, h8nW, h4nnW, h2Lc, h4Lc, h8Lc⟩ := hwd
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  obtain ⟨B, hBd⟩ : ∃ B, B = lim.word.toNat := ⟨_, rfl⟩
  have hBB : (B : ℤ) = lim.word := by rw [hBd]; exact Int.toNat_of_nonneg hw0
  have hWB' : ∀ m : ℕ, m ≤ h2Q3KW x → m ≤ B := fun m hm => by have := hWB m hm; omega
  have hsB : lim.space ≤ B := by omega
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨hU64, hU4, hSS, hS8⟩ := h2q3k1ak_U S
  have hLS : L ≤ S := by omega
  have hLL : L*L ≤ S*S := Nat.mul_le_mul hLS hLS
  have hspc := h2q3k1ak_spc oc S o.D.count lim.space (by rw [hCW] at hsp; exact hsp)
  have hcntB : o.D.count ≤ B := by omega
  have hz1 : z.val+1 ≤ B := by
    have h1 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : S+1 ≤ 2^S := Nat.lt_two_pow_self
    have h3 := hP 1 3 (by norm_num) (by norm_num)
    apply hWB'
    calc z.val+1 ≤ x.n^3*(S+1) := hzle
      _ ≤ (x.n+1)^3*2^S := Nat.mul_le_mul h1 h2
      _ = 2^(1*S)*(x.n+1)^3 := by ring
      _ ≤ _ := h3
  have hc' : Nat.clog 4 (z.val+1) = c := hc.symm
  rw [hc'] at hdiv
  have h4c : 4^c = 2^(c+c) := by rw [← two_mul, pow_mul]; norm_num
  have hzm : z.val < 2^(c+c) := by
    have := Nat.le_pow_clog (b := 4) (by norm_num) (z.val+1)
    rw [← hc, h4c] at this; omega
  have h2c : 2^(c+c) ≤ (S+1)*2^(c+c) := Nat.le_mul_of_pos_left _ (by omega)
  have hcc : c+c < 2^(c+c) := Nat.lt_two_pow_self
  have hXc : 2^(c+c) < 4*(z.val+1) := by
    have := h2q3k1ak_pow_clog_lt (z.val+1) (by omega)
    rw [← hc, h4c] at this; exact this
  have hdw23 := fun m (hm : m ≤ x.n*x.n) => h2q3k1ak_dw2 hn1 hm hXc hzle (Nat.lt_two_pow_self)
    (hP 1 8 (by norm_num) (by norm_num))
  have hside' : sd*sd < 4*x.p := by rw [hsdd]; exact hsd0.2.2.2
  have hsdp : sd ≤ x.p := by rw [hsdd]; exact hsd0.2.1
  have h4aa : 4^aa = sd*sd := by rw [hsd, ← mul_pow]; norm_num
  have hpsd : x.p ≤ sd*sd := by rw [hsdd]; exact hsd0.2.2.1
  have hsdpos : 1 ≤ sd := by rw [hsdd]; exact hsd0.1
  have haasd : aa < sd := by rw [hsd]; exact Nat.lt_two_pow_self
  have hpowj : ∀ j ≤ aa, 2^j ≤ B := fun j hj => hWB' _ (by
    have : 2^j ≤ 2^aa := Nat.pow_le_pow_right (by norm_num) hj
    omega)
  have hidxle := h2q3k1ak_idx_le hn1 hsdpos hresl htlt hrq hrr htq htr hidx
  have hsdn : sd ≤ x.n := le_trans hsdp hpn
  have hsn : sd*x.n ≤ x.n*x.n := Nat.mul_le_mul_right _ hsdn
  have hcbX : 2^(cb+cb) < 4*(x.n*x.n) := by
    have := h2q3k1ak_pow_clog_lt (idx+1) (by omega)
    rw [← hcb, show 4^cb = 2^(cb+cb) by rw [← two_mul, pow_mul]; norm_num] at this
    omega
  have hgk : g ≤ 2^L := by rw [hg]; exact h2q3k1ak_g_le _ _ _ _
  have hwle := h2q3k1ak_w_le hS hgk (show outer x hp ≤ L by omega) hp4 hw
  have hw8 : w ≤ o.D.count := by
    have h1 : 4^(outer x hp) ≤ 4^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : w ≤ 2^L*4^L := by rw [hw, hp4]; exact Nat.mul_le_mul hgk h1
    have h3 : 2^L*4^L = 8^L := by rw [← mul_pow]; norm_num
    omega
  have hB100 : 100 ≤ B := by have := hStd.const_le; omega
  have hocsp : oc+16 ≤ lim.space := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    h2q3k1ak_addr hr10 s2 s4 s6 s7 s8 hocsp hsB
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    h2q3k1ak_s3 hspc hgt hLS hS h2Lc hsB hU4 hS8 hLL
  have hH : ∀ r0' : Set ℤ, live ⊆ r0' → H2q3k1akGHyp (mid x hp) L gt o.r₀ mem r0' lim.space := by
    intro r0' hsub
    rw [hgt]
    exact h2q3k1ak_ghyp hLoc hsub (show oc+16*((S+8)*(S+8))+L*L+2^L ≤ lim.space by omega)
      hr0l hr0n (by omega)
  have h4cb : 4^cb = 2^(cb+cb) := by rw [← two_mul, pow_mul]; norm_num
  have hidxm : idx < 2^(cb+cb) := by
    have := Nat.le_pow_clog (b := 4) (by norm_num) (idx+1)
    rw [← hcb, h4cb] at this
    omega
  have hbB : b ≤ B := by
    have h1 : 4^(mid x hp) ≤ 4^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hslB : slab ≤ B := by
    have h1 := Nat.div_le_self q (x.n*x.n)
    have h2 := Nat.div_le_self z.val (S+1)
    omega
  have hbnB : bn ≤ B := by
    have h1 := Nat.div_le_self idx w
    have : idx+1 ≤ B := hWB' _ (by omega)
    omega
  have hbody := h2q3k1akKey_core (lim := lim) (P := P) (d := d) (a := a) (B := B) hStd hBB.le
    (by omega) hPc hPd hPp hPh hPg hPq
    o.r₀ z.val f oc o.rw o.r₁ ctx red x.n x.p o.dsc S (mid x hp) mem live
    c q slab t aa sd res rq rr tq tr L gt g (outer x hp) p4 w idx cb bn b
    m1 m2 m3 m4 m5 m6 m7 m8 m9 mb
    hc hq hslab ht haa hsd hresd.symm hrq hrr htq htr (by omega) hS hgt hg (by omega) hp4 hw hidx
    hcb hbn
    (by exact_mod_cast l1) (by exact_mod_cast l2) (by exact_mod_cast l3) (by exact_mod_cast l4)
    (by exact_mod_cast l5) (by exact_mod_cast l6) (by exact_mod_cast l7) (by exact_mod_cast l8)
    (by exact_mod_cast l9)
    a1 a2 a3 a4 a5 a6 a7 a8 a9
    (by omega) a10 a11 a12 a13 a14 (hWB' _ hnnW) (hWB' _ hSW)
    hn1 hz1 (by omega)
    (by rw [h4c]; exact hWB' _ (by omega))
    (hWB' _ (by omega)) hzm (by omega)
    (hWB _ hdiv) (hWB _ (hdw23 _ le_rfl)) (hWB _ (hdw23 x.n (Nat.le_mul_self _)))
    (hWB _ (by rw [← hsd]; omega))
    (fun _ => ⟨hoc1.trans_le (Nat.le_trans (Nat.le_add_right _ _) hocsp), hlr,
      hoc1.le.trans (Nat.le_trans (Nat.le_add_right _ _) (hocsp.trans hsB))⟩) (fun _ => by rw [hm1]; exact Int.natCast_nonneg _) hresl
    (by rw [h4aa]; exact hWB' _ (by omega)) hsdn (hWB' _ (by omega)) hpowj (hWB _ (by omega))
    (by omega) (by omega) c1 (by omega) c2 c3 c4 c5 c6 c7 c8
    (fun j hj => le_trans (Nat.pow_le_pow_right (by norm_num) (show j ≤ L by omega))
      (by omega)) (by rw [← hBB]; exact_mod_cast (show outer x hp ≤ B by omega))
    (by rw [← hw]; omega) hH
    (hWB' _ (by omega)) (by rw [h4cb]; exact hWB' _ (by omega))
    (hWB' _ (by have := Nat.lt_two_pow_self (n := cb+cb); omega)) hw1 hidxm
    (hWB _ (h2q3k1ak_dw hn1 hwle hcbX (hP 2 5 (by norm_num) (by norm_num))))
    (by exact_mod_cast lb) a16 a15 hbB hslB a17 a18 hbnB
  have hclog' := hclog
  rw [hc'] at hclog'
  have hcbl : cb ≤ Nat.log 2 x.n+1 := by
    rw [hcb]; exact h2q3k1ak_clog_lg hlg (by omega)
  have haal : aa ≤ Nat.log 2 x.n+1 := by
    rw [haa]; exact h2q3k1ak_clog_lg' hlg hpn
  have hcost := h2q3k1ak_cost hcbl haal hclog' h2Lc hLS
  refine IMeets.of_body hB0 ?_
  have hσ : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, f, oc] mem live).σ := by
    rw [m3init_σ]; subst hf; cases right <;> simp
  rw [hσ]
  have hYb : 100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb) ≤
      2000*h2Q3KY o.D := by rw [hY]; exact hcost
  refine IEnds.mono hbody hYb ?_
  rintro σ' r' ⟨hm', hr'⟩
  rw [hslE, hbnE, ← hbn]
  exact h2q3k1ak_post hm' hr'


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: the leaf `key`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1atp_key_done : stub_pi% @h2q3k1atp_key.stmt := by
  intro Q ps
  refine ⟨2000, ⟨{
    lib := fun a => h2q3k1akLib a
    len := 7
    hlen := fun a => by simp [h2q3k1akLib]
    ent := ![0]
    spec := fun a P base hown hinst _ => ?_ }⟩⟩
  have hA : a = base := by simpa using hown 0
  subst hA
  exact h2q3k1ak_spec Q ps a P hinst

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the final `cmp` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The kept list at the end. -/
def h2q3osx1Fin {n : ℕ} (par : Finset (Fin n)) (k : ℕ) : List ℕ :=
  (((osxTb par 0).filter fun e => decide (2^n*(min k (n+1)) ≤ e ∧
    e < 2^n*(min k (n+1))+2^n)).map (· - 2^n*(min k (n+1))))

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_post (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hI : h2q3osx1Inv n k out par μ r0 0 s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp4 : P[b+4]? = some h2q3osx1Cmp)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainPost b) s ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).ρ 0 = (h2q3osx1Fin par k).length ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).μ =
        h2q3osx1CmpMem (h2q3osx1CmpMem μ out (osxTb par 0)) out (h2q3osx1Fin par k) ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).r = s.r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hlen := osxTb_len_le par 0
  rw [Nat.sub_zero] at hlen
  have hmk : min k (n+1) ≤ n+1 := min_le_right _ _
  have hNk : 2^n * min k (n+1) ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ hmk
  have hN1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have hval : ∀ i < (osxTb par 0).length, s.μ (out+i) = (((osxTb par 0).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par 0).length, (osxTb par 0).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par 0 _ (List.getElem_mem hi)
  have hsL : h2q3osx1CmpLs s.μ out (osxTb par 0).length (2^n) (2^n * min k (n+1)) =
      h2q3osx1Fin par k := by
    rw [hm]; exact h2q3osx1_cmpLs_cmpMem μ out _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [smOk, h2q3osx1MainPost]
    refine ⟨h2q3osx1_ok_cmp s hB hdep hp4 ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by simp [Sm.ok, slRok], trivial⟩
    all_goals try simp only [h3, h9, h4, h13]
    · omega
    · omega
    · intro i hi; rw [hval i hi, Int.toNat_natCast]; have := hlt i hi; omega
    · intro i hi; rw [hval i hi]; positivity
    · exact hc
    · have : (osxTb par 0).length ≤ B := by omega
      exact le_trans (by exact_mod_cast this) hB
    all_goals omega
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, slEv, h3, h9, h4, h13, hsL]
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, slEv, h3, h9, h4, h13, hsL]
    rw [hm]
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1]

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
# shells X1: the clock of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osx1_Tc_pow (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+1) vals = 13*vals.getD 0 0+14 := by simp [h2q3osx1E]

theorem h2q3osx1_Tc_cmp (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+4) vals = 56*vals.getD 1 0+10 := by simp [h2q3osx1E]

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_cost (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hp4 : P[b+4]? = some h2q3osx1Cmp)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    m3cost (h2q3osx1E b) (h2q3osx1MainPre b) (h2q3osx1MainBody b) (h2q3osx1MainPost b) 14 (v 0) n
        (m3init [n, h2Q3Mask par, k, out] μ r0) ≤ 1000*((n+1)*2^n+1) := by
  have hloop := h2q3osx1_loop (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
    hB hdep hp1 hp2 hp3 hsp hsB hBig
  have hcpre : smCost (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0) ≤
      100 + 13*n := by
    simp [smCost, h2q3osx1MainPre, h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, m3init, Function.update_apply, h2q3osx1_Tc_pow]
    omega
  have hsum : (∑ j ∈ Finset.range n, (Expr.cost (v 0) + smCost (h2q3osx1E b) (h2q3osx1MainBody b)
      (smIter (h2q3osx1E b) (h2q3osx1MainBody b) 14
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) j) + 7))
      ≤ (208+Expr.cost (v 0))*n + 82*2^n := by
    refine le_trans (h2q3osx1_sum n (208 + Expr.cost (v 0)) _ ?_) le_rfl
    intro j hj
    have hI := hloop j hj.le
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    have := (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
      (n-(j+1)) (by omega) _ hI hB hdep hp2 hp3 hsp hsB hBig).2.2
    have hl := osxTb_len_le par (n-(j+1)+1)
    have e1 : n - (n-(j+1)+1) = j := by omega
    rw [e1] at hl
    rw [show n-1-j = n-(j+1) by omega]
    omega
  have hI0 := hloop n le_rfl
  rw [Nat.sub_self] at hI0
  obtain ⟨-, hpost1, -, -⟩ := h2q3osx1_post (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0 _
    hI0 hB hdep hp4 hsp hsB hBig
  have hcpost : smCost (h2q3osx1E b) (h2q3osx1MainPost b) (smIter (h2q3osx1E b)
      (h2q3osx1MainBody b) 14 (smRun (h2q3osx1E b) (h2q3osx1MainPre b)
        (m3init [n, h2Q3Mask par, k, out] μ r0)) n) ≤ 100 + 56*2^n := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI0
    have hlen := osxTb_len_le par 0
    rw [Nat.sub_zero] at hlen
    simp [smCost, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, Sm.cost, Expr.cost, slEv,
      h2q3osx1_Tc_cmp, h9, Function.update_apply]
    omega
  unfold m3cost
  have hX : 1 ≤ 2^n := Nat.one_le_two_pow
  have hn2 : n ≤ n*2^n := Nat.le_mul_of_pos_right _ hX
  have hexp : (n+1)*2^n = n*2^n+2^n := by ring
  have hc0 : Expr.cost (v 0) ≤ 1 := by simp [Expr.cost]
  have hcn : (208+Expr.cost (v 0))*n ≤ 209*n := by nlinarith
  rw [hexp]
  omega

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
# shells X1: `ssub` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b : ℕ}

theorem h2q3osx1_imeets (hp0 : P[b]? = some (h2q3osx1Main b)) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hp4 : P[b+4]? = some h2q3osx1Cmp) (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ)
    (r : Set ℤ) (hsp : out+2^n ≤ lim.space) (hstd : Std lim) (hd : d+2 ≤ lim.depth)
    (hw : ((16^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P b d [(n : ℤ),(h2Q3Mask par : ℤ),(k : ℤ),(out : ℤ)] μ r
      (1000*((n+1)*2^n+1))
      (fun ret μ' r' => ret = ((maskCandidates (h2Q3OSRest par) k).length : ℤ) ∧
        SameOutside μ μ' out (2^n) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (maskCandidates (h2Q3OSRest par) k).length ∧
        Seg μ' out (h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k))) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h16 : 16^n ≤ lim.word.toNat := by omega
  have hBig := h2q3osx1_big n _ h16 (by omega)
  have hdep : d < lim.depth := by omega
  set B := lim.word.toNat with hBdef
  have hloop := h2q3osx1_loop (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hp2 hp3 hsp hsB hBig
  have hpre := h2q3osx1_pre (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hsp hsB hBig
  have hI0 := hloop n le_rfl
  rw [Nat.sub_self] at hI0
  obtain ⟨hpo, hpo0, hpoμ, hpor⟩ := h2q3osx1_post (b := b) (B := B) (lim := lim) (P := P) (d := d)
    n k out par μ r _ hI0 hBw hdep hp4 hsp hsB hBig
  have hnB : (n : ℤ) ≤ lim.word := by
    have : n < 2^n := Nat.lt_two_pow_self
    have : n ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hmain := m3proc3_imeets (d := d) (h2q3osx1E b) hBw (h2q3osx1MainPre b) (h2q3osx1MainPost b)
    (h2q3osx1MainBody b) 14 (v 0) n [n, h2Q3Mask par, k, out] μ r hp0 hpre.1
    (by simp [h2q3osx1MainBody, Sm.dest]) ?_ ?_ hpo hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hloop j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    have hI := hloop j hj.le
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    exact (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
      (n-(j+1)) (by omega) _ hI hBw hdep hp2 hp3 hsp hsB hBig).1
  have hcost := h2q3osx1_cost (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hp2 hp3 hp4 hsp hsB hBig
  refine (by simpa using hmain : IMeets lim P b d _ μ r _ _).mono hcost ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  unfold m3fin at h1 h2 h3
  have hmasks := osx_final_clamp n k par
  have hlenF : (maskCandidates (h2Q3OSRest par) k).length = (h2q3osx1Fin par k).length := by
    rw [← List.length_map (f := fun s => h2Q3Mask s), hmasks]; rfl
  have hTlen := osxTb_len_le par 0
  rw [Nat.sub_zero] at hTlen
  have hFle : (h2q3osx1Fin par k).length ≤ (osxTb par 0).length := by
    unfold h2q3osx1Fin
    simp only [List.length_map]
    exact List.length_filter_le _ _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmI, hrI, hcI⟩ := hI0
  rw [hpo0] at h1; rw [hpoμ] at h2; rw [hpor] at h3
  refine ⟨by rw [h1, hlenF], ?_, hrI.trans h3, ?_, ?_⟩
  · intro z hz
    simp only [Outside] at hz
    rw [h2]
    simp only [h2q3osx1CmpMem]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi0 hi
    rw [hlenF] at hi
    have := hcI (show ((out : ℤ) + i) ∈ m3cells out (osxTb par 0).length from by
      simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)
    exact h3 this
  · intro i hi
    rw [h2]
    have hi' : i < (h2q3osx1Fin par k).length := by rw [← hlenF]; simpa [h2Q3OSMasks] using hi
    simp only [h2q3osx1CmpMem]
    rw [if_pos ⟨by omega, by omega⟩]
    have hmm : h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k) =
        (h2q3osx1Fin par k).map (fun x : ℕ => (x : ℤ)) := by
      unfold h2Q3OSMasks
      have hF : (maskCandidates (h2Q3OSRest par) k).map (fun s => h2Q3Mask s) =
          h2q3osx1Fin par k := hmasks
      rw [← hF, List.map_map]
      rfl
    simp only [hmm, List.getElem_map, show out + i - out = i by omega]
    rw [List.getD_eq_getElem _ _ hi']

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
# shells X1: `h2q3os_x1_ssub_done`

The library `[ssub, pow2, half, copy, cmp]` at `A.ssub = base`; clock `1000·((n+1)·2^n+1)`.
Facts: the word floor `100 ≤ lim.word` (`Std`) covers `n = 0`; no extra hypothesis needed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3os_x1_ssub_done : stub_pi% @h2q3os_x1_ssub.stmt := by
  refine ⟨1000, ⟨⟨fun A => h2q3osx1Lib A.ssub, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.ssub = base := by simpa using hown 0
  intro lim d n k par μ r out hsp hstd hd hw
  have h0 := hinst 0 (by simp [h2q3osx1Lib])
  have h1 := hinst 1 (by simp [h2q3osx1Lib])
  have h2 := hinst 2 (by simp [h2q3osx1Lib])
  have h3 := hinst 3 (by simp [h2q3osx1Lib])
  have h4 := hinst 4 (by simp [h2q3osx1Lib])
  rw [hA] at h0 ⊢
  simp only [h2q3osx1Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero] at h0 h1 h2 h3 h4
  exact h2q3osx1_imeets h0 h1 h2 h3 h4 n k out par μ r hsp hstd hd hw

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: the per-unit real bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `CatW` and `ReqW` of a unit are `≤ Γ·Y^{ℓ+5}·D` from `25^n ≤ Xc·Y^4·D`, `n ≤ S`, `L+1 ≤ ℓ`. -/
theorem h2q3osc_unit (n L ℓ S : ℕ) (hn : n ≤ S) (hL : L+1 ≤ ℓ) (Xc D : ℝ) (hXc : 0 ≤ Xc)
    (h25 : (25 : ℝ)^n ≤ Xc*((S : ℝ)+1)^4*D) :
    ((h2Q3OSCatW n L : ℕ) : ℝ) ≤ ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(((S : ℝ)+1)^(ℓ+5)*D) ∧
    ((h2Q3OSReqW n L : ℕ) : ℝ) ≤ ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(((S : ℝ)+1)^(ℓ+5)*D) := by
  set Y : ℝ := (S : ℝ)+1 with hY
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have hn2 : (n : ℝ)+2 ≤ 2*Y := by
    have : (n : ℝ) ≤ S := by exact_mod_cast hn
    rw [hY]; linarith
  have hpow : ((n : ℝ)+2)^(L+2) ≤ (2*Y)^(ℓ+1) :=
    calc ((n : ℝ)+2)^(L+2) ≤ (2*Y)^(L+2) := pow_le_pow_left₀ (by positivity) hn2 _
      _ ≤ (2*Y)^(ℓ+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hU0 : 0 ≤ Xc*Y^4*D := (by positivity : (0 : ℝ) ≤ 25^n).trans h25
  have h16 : (16 : ℝ)^n ≤ Xc*Y^4*D := (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans h25
  have h2 : (2 : ℝ)^n ≤ Xc*Y^4*D := (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans h25
  have hLℓ : (L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : ((L : ℝ)+2)^2 ≤ ((ℓ : ℝ)+2)^3 :=
    calc ((L : ℝ)+2)^2 ≤ ((ℓ : ℝ)+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((ℓ : ℝ)+2)^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL3 : ((L : ℝ)+3)^3 ≤ ((ℓ : ℝ)+2)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hE : ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) = ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(Y^(ℓ+5)*D) := by
    rw [mul_pow]; ring
  constructor
  · unfold h2Q3OSCatW; push_cast
    calc ((L : ℝ)+2)^2*((n : ℝ)+2)^(L+2)*16^n ≤ ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) :=
          mul_le_mul (mul_le_mul hL2 hpow (by positivity) (by positivity)) h16 (by positivity)
            (by positivity)
      _ = _ := hE
  · unfold h2Q3OSReqW; push_cast
    calc ((L : ℝ)+3)^3*((n : ℝ)+2)^(L+2)*2^n ≤ ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) :=
          mul_le_mul (mul_le_mul hL3 hpow (by positivity) (by positivity)) h2 (by positivity)
            (by positivity)
      _ = _ := hE

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: `h2q3os_cost_done`

On the regular set every term of `h2Q3OSWork` is `≤ coef·reqs·Y^e·D` (`Y = sites+1`,
`D = h2q3nicD`), by `h2q3nsc_unit'` (`25^{n_f} ≤ Xc·Y^4·D`) and `h2Q3_T_le`; then
`h2q3nic_absorb`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osc_work_real {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3OSObj C x hp) (ℓ e : ℕ) (Y Γ D Xc : ℝ) (hY : Y = (h2QSites x hp : ℝ)+1)
    (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hΓ : 0 ≤ Γ) (hFS : o.F ≤ h2QSites x hp) (hL : o.L+1 ≤ ℓ)
    (hnm : (o.nmax : ℝ)+2 ≤ 11*Y)
    (hT : (o.T : ℝ) ≤ (24*Y)^o.F) (he : o.F+ℓ+8 ≤ e) (hR1 : 1 ≤ h2QReqs x hp)
    (hcat : ∀ τ f, ((h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ) ≤ Γ*(Y^(ℓ+5)*D))
    (hreq : ∀ τ f, ((h2Q3OSReqW (o.U τ f).n o.L : ℕ) : ℝ) ≤ Γ*(Y^(ℓ+5)*D)) :
    (h2Q3OSWork o : ℝ) ≤ (24^o.F*Γ+Γ+(ℓ+1)*24^o.F+2+2*(11+ℓ)+1)*
      (((h2QReqs x hp : ℕ) : ℝ)*(Y^e*D)) := by
  set R : ℝ := ((h2QReqs x hp : ℕ) : ℝ) with hR
  have hR1' : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hR1
  set W : ℝ := Y^e*D with hW
  have hF0 : (0 : ℝ) ≤ o.F := Nat.cast_nonneg _
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    rw [hY]; linarith
  have hY0 : 0 < Y := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) hD1
  have hRW : W ≤ R*W := by nlinarith
  have hYe : ∀ i, i ≤ e → Y^i*D ≤ W := fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY1 hi) (by linarith)
  have hLℓ : (o.L : ℝ)+2 ≤ ℓ+1 := by
    have : (o.L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
    linarith
  have hS1 : ((h2QSites x hp : ℕ) : ℝ)+1 = Y := hY.symm
  have h24F : (0 : ℝ) ≤ 24^o.F := by positivity
  -- A
  have hA : ((∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ) ≤ (24^o.F*Γ)*(R*W) := by
    push_cast
    calc ∑ τ : Fin o.T, ∑ f : Fin o.F, ((h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ)
        ≤ ∑ τ : Fin o.T, ∑ f : Fin o.F, Γ*(Y^(ℓ+5)*D) :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => hcat τ f
      _ = (o.T : ℝ)*(o.F*(Γ*(Y^(ℓ+5)*D))) := by simp
      _ ≤ (24*Y)^o.F*(Y*(Γ*(Y^(ℓ+5)*D))) :=
          mul_le_mul hT (mul_le_mul_of_nonneg_right hFY (by positivity)) (by positivity)
            (by positivity)
      _ = (24^o.F*Γ)*(Y^(o.F+ℓ+6)*D) := by rw [mul_pow]; ring
      _ ≤ (24^o.F*Γ)*W := mul_le_mul_of_nonneg_left (hYe _ (by omega)) (by positivity)
      _ ≤ (24^o.F*Γ)*(R*W) := mul_le_mul_of_nonneg_left hRW (by positivity)
  -- B
  have hY2 : Y^2*D ≤ W := hYe 2 (by omega)
  have hB : ((∑ z, h2Q3OSReqWz o z : ℕ) : ℝ) ≤ (Γ+2)*(R*W) := by
    push_cast
    have hz : ∀ z : Fin (h2QReqs x hp), ((h2Q3OSReqWz o z : ℕ) : ℝ) ≤ o.F*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1) := by
      intro z
      unfold h2Q3OSReqWz
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ, ← hY]
      refine add_le_add ?_ le_rfl
      calc ∑ f : Fin o.F, ((h2Q3OSReqW (o.U (o.tau z) f).n o.L : ℕ) : ℝ)
          ≤ ∑ f : Fin o.F, Γ*(Y^(ℓ+5)*D) := Finset.sum_le_sum fun f _ => hreq _ f
        _ = _ := by simp
    calc ∑ z : Fin (h2QReqs x hp), ((h2Q3OSReqWz o z : ℕ) : ℝ)
        ≤ ∑ z : Fin (h2QReqs x hp), ((o.F : ℝ)*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1)) :=
          Finset.sum_le_sum fun z _ => hz z
      _ = R*((o.F : ℝ)*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
      _ ≤ R*(Γ*(Y^(ℓ+6)*D)+2*(Y^2*D)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (o.F : ℝ)*(Γ*(Y^(ℓ+5)*D)) ≤ Y*(Γ*(Y^(ℓ+5)*D)) :=
            mul_le_mul_of_nonneg_right hFY (by positivity)
          have h2 : Y*((o.F : ℝ)+1) ≤ 2*(Y^2*D) := by
            have : (o.F : ℝ)+1 ≤ 2*Y := by linarith
            have h3 : Y*((o.F : ℝ)+1) ≤ Y*(2*Y) := mul_le_mul_of_nonneg_left this hY0.le
            have h4 : 2*Y^2 ≤ 2*(Y^2*D) := by
              have : Y^2 ≤ Y^2*D := le_mul_of_one_le_right (by positivity) hD1
              linarith
            nlinarith
          have h5 : Y*(Γ*(Y^(ℓ+5)*D)) = Γ*(Y^(ℓ+6)*D) := by ring
          linarith
      _ ≤ R*(Γ*W+2*W) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hYe (ℓ+6) (by omega)
          nlinarith [mul_le_mul_of_nonneg_left this hΓ]
      _ = (Γ+2)*(R*W) := by ring
  -- C
  have hC : (((o.T*o.F*(o.L+2) : ℕ)) : ℝ) ≤ ((ℓ+1)*24^o.F)*(R*W) := by
    push_cast
    have h1 : (o.T : ℝ)*o.F*((o.L : ℝ)+2) ≤ (24*Y)^o.F*Y*(ℓ+1) :=
      mul_le_mul (mul_le_mul hT hFY hF0 (by positivity)) hLℓ (by positivity) (by positivity)
    have h2 : (24*Y)^o.F*Y*(ℓ+1) = ((ℓ+1)*24^o.F)*Y^(o.F+1) := by rw [mul_pow]; ring
    have h3 : Y^(o.F+1) ≤ W := by
      refine le_trans ?_ (hYe (o.F+1) (by omega))
      exact le_mul_of_one_le_right (by positivity) hD1
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ ((ℓ+1)*24^o.F)*W := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hRW (by positivity)
  -- E
  have hE : ((h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2) : ℕ) : ℝ) ≤ (2*(11+ℓ))*(R*W) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    have h1 : (o.F : ℝ)+1 ≤ 2*Y := by linarith
    have h2 : (o.nmax : ℝ)+o.L+2 ≤ (11+ℓ)*Y := by
      have : (o.L : ℝ) ≤ ℓ := by
        have : (o.L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
        linarith
      nlinarith
    have h3 : R*((o.F : ℝ)+1)*((o.nmax : ℝ)+o.L+2) ≤ R*(2*Y)*((11+ℓ)*Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    have h4 : R*(2*Y)*((11+ℓ)*Y) = (2*(11+ℓ))*(R*Y^2) := by ring
    have h5 : R*Y^2 ≤ R*W := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (le_mul_of_one_le_right (by positivity) hD1) hY2
    calc _ ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  unfold h2Q3OSWork
  push_cast
  have h1 : (1 : ℝ) ≤ R*W := le_trans hW1 hRW
  push_cast at hA hB hC hE
  nlinarith [hA, hB, hC, hE, h1]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: `h2q3os_cost_done`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3os_cost_done : stub_pi% @h2q3os_cost.stmt := by
  intro C Q ps ε hε hε1 hFε
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nic_absorb (Q.F+C.g.sizes.length+8+1)
  set ℓ : ℕ := C.g.sizes.length with hℓ
  set Xc : ℝ := 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 with hXc
  set Γ : ℝ := ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc with hΓ
  set Mc : ℝ := 24^Q.F*Γ+Γ+(ℓ+1)*24^Q.F+2+2*(11+ℓ)+1 with hMc
  refine ⟨⌈Mc*Kabs⌉₊, max Nabs (max Q.N 2), ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hF0, hFS, hT0, hLℓ, -, -, hnS⟩ := h2q3osx_atoms o hRec
  obtain ⟨⟨-, hNat, -, -, hRegf⟩, hLn⟩ := hRec
  obtain ⟨hFQ, hSz, -, hUM, -⟩ := hRegf hregQ
  have hcard : @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp := by
    obtain ⟨ra, fra, dsc, geo, eq, -⟩ := hNat
    have := @Fintype.card_congr _ _ o.D.fin _ eq
    simp only [Fintype.card_fin] at this
    omega
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  have hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  set Y : ℝ := (h2QSites x hp : ℝ)+1 with hY
  set D : ℝ := h2q3nicD x hp with hD
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
    linarith
  have hD1 : 1 ≤ D := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hXc0 : 0 ≤ Xc := by positivity
  have hm1 : ((mid x hp : ℝ)+1) ≤ Y := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hFε' : h2Q3MargConst C ≤ ε*o.F := by rw [hFQ]; exact hFε
  have hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D := fun τ f =>
    h2q3nsc_unit' o.G hSz hUM hε1 hFε' Y hm1 hFY τ f
  have hnm : (o.nmax : ℝ)+2 ≤ 11*Y := h2q3nic_cast1 _ _ hnmax
  have hTb := h2Q3_T_le o.G hSz hcard
  have hT24 : (o.T : ℝ) ≤ (24*Y)^o.F :=
    hTb.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hw := h2q3osc_work_real o ℓ (Q.F+ℓ+8) Y Γ D Xc hY hY1 hD1 (by positivity) hFS hLℓ hnm hT24
    (by omega) hR1 (fun τ f => (h2q3osc_unit _ _ ℓ _ (hnS τ f) hLℓ Xc D hXc0 (hunit τ f)).1)
    (fun τ f => (h2q3osc_unit _ _ ℓ _ (hnS τ f) hLℓ Xc D hXc0 (hunit τ f)).2)
  rw [hFQ] at hw
  have hR : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
    unfold h2QReqs h2QSites runs
    congr 1
    omega
  have hRr : ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*Y := by
    rw [hR, Nat.cast_mul, Nat.cast_succ, hY]
  have habs' := habs x hp hregA
  set E : ℝ := (h2Env (foldedScratchOracleTask.pars x) : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hZc : ((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D) ≤ Kabs*(E+1) := by
    have e : ((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D) =
        (x.len : ℝ)*(Y^(Q.F+ℓ+8+1)*D) := by rw [hRr]; ring
    rw [e]
    exact habs'
  have hMc0 : 0 ≤ Mc := by positivity
  have hK : Mc*Kabs ≤ (⌈Mc*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  refine (Nat.cast_le (α := ℝ)).mp ?_
  have h1 : Mc*(((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D)) ≤ Mc*(Kabs*(E+1)) :=
    mul_le_mul_of_nonneg_left hZc hMc0
  have h3 : Mc*Kabs*(E+1) ≤ (⌈Mc*Kabs⌉₊ : ℝ)*(E+1) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hcast : ((⌈Mc*Kabs⌉₊*(h2Env (foldedScratchOracleTask.pars x)+1) : ℕ) : ℝ) =
      (⌈Mc*Kabs⌉₊ : ℝ)*(E+1) := by rw [hE]; push_cast; ring
  rw [hcast]
  nlinarith [hw, h1, h3]

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells: `h2q3os_caps` (every-input caps)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osx_sum2 (T F B : ℕ) (g : Fin T → Fin F → ℕ) (h : ∀ τ f, g τ f ≤ B) :
    ∑ τ, ∑ f, g τ f ≤ T*F*B := by
  calc ∑ τ, ∑ f, g τ f ≤ ∑ _τ : Fin T, F*B := Finset.sum_le_sum fun τ _ => by
        calc ∑ f, g τ f ≤ ∑ _f : Fin F, B := Finset.sum_le_sum fun f _ => h τ f
          _ = F*B := by simp
    _ = T*F*B := by simp; ring

set_option maxHeartbeats 1600000 in
theorem h2q3os_caps_done : stub_pi% @h2q3os_caps.stmt := by
  intro C Q ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  refine ⟨300+(ℓ+56)*(ℓ+23), 300+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS⟩ := h2q3osx_atoms o hRec
  rw [← hℓ] at hL
  have hLn := hRec.2
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  obtain ⟨A, hAd⟩ : ∃ A, A = (x.n+2)*W := ⟨_, rfl⟩
  have hnx : x.n+h2QSites x hp+1 ≤ A := by
    rw [hAd]
    calc x.n+h2QSites x hp+1 ≤ (x.n+2)*(h2QSites x hp+1) := by
          have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp + x.n + 2*h2QSites x hp + 2 := by ring
          rw [e]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hWA : W ≤ A := by rw [hAd]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨B, hBd⟩ : ∃ B, B = W^(ℓ+7) := ⟨_, rfl⟩
  have hWB : W^2 ≤ B := by rw [hBd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hW2 : W ≤ W^2 := by rw [sq]; exact Nat.le_mul_self _
  have hW4 : W^4 ≤ B := by rw [hBd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB1 : 1 ≤ B := by omega
  obtain ⟨P, hPd⟩ : ∃ P, P = A*W*B := ⟨_, rfl⟩
  have hPW : W*W ≤ P := by
    rw [hPd]
    calc W*W ≤ 1*W*B := by rw [one_mul]; exact Nat.mul_le_mul_left W (hW2.trans hWB)
      _ ≤ A*W*B := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
  have hAP : A*W*W ≤ P := by
    rw [hPd]; exact Nat.mul_le_mul_left _ (hW2.trans hWB)
  have hP1 : 1 ≤ P := by rw [hPd]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB1
  have hunit : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp ∧
      ((o.G.fam τ).U f).L+1 ≤ ℓ := fun τ f =>
    ⟨hnS τ f, by rw [(o.G.fam τ).hL f, (hLn τ).1]; exact hL⟩
  have hcat : ∀ τ f, h2Q3OSCatW ((o.U τ f).n) o.L ≤ B := fun τ f => by
    have := h2q3osx_catW ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [(o.G.fam τ).hL f, (hLn τ).1] at this
    rw [hBd, hWd]; exact this
  have hreq : ∀ τ f, h2Q3OSReqW ((o.U τ f).n) o.L ≤ B := fun τ f => by
    have := h2q3osx_reqW ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [(o.G.fam τ).hL f, (hLn τ).1] at this
    rw [hBd, hWd]; exact this
  have hcel : ∀ τ f, h2Q3OSCatCellsU (o.U τ f) ≤ B := fun τ f => by
    have := h2q3osx_cellsU ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [hBd, hWd]; exact this
  set R := h2QReqs x hp with hRd
  have hT : o.T ≤ A := hT1.trans hnx
  have hF : o.F+1 ≤ W := by omega
  have hWB' : W ≤ B := hW2.trans hWB
  have hAWP : A*W ≤ P := by
    rw [hPd]; exact Nat.le_mul_of_pos_right _ hB1
  have hWBP : W*B ≤ P := by
    rw [hPd]
    calc W*B ≤ A*(W*B) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by ring
  have hTFB : o.T*o.F*B ≤ P := by
    rw [hPd]; exact Nat.mul_le_mul (Nat.mul_le_mul hT (by omega)) le_rfl
  have hTFW : o.T*o.F*(o.L+2) ≤ P := by
    calc o.T*o.F*(o.L+2) ≤ A*W*W := Nat.mul_le_mul (Nat.mul_le_mul hT (by omega)) (by omega)
      _ ≤ P := hAP
  have hnmL : o.nmax+o.L+2 ≤ 2*A := by omega
  have hRP : ∀ y, y ≤ P → R*y ≤ R*P := fun y hy => Nat.mul_le_mul_left _ hy
  have hRz : ∀ z, h2Q3OSReqWz o z ≤ 2*P := fun z => by
    unfold h2Q3OSReqWz
    have e1 : ∑ f, h2Q3OSReqW (o.U (o.tau z) f).n o.L ≤ o.F*B :=
      (Finset.sum_le_sum fun f _ => hreq (o.tau z) f).trans (by simp)
    have e2 : (h2QSites x hp+1)*(o.F+1) ≤ W*W := Nat.mul_le_mul hS1 hF
    have e3 : o.F*B ≤ W*B := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*W ≤ W*B := Nat.mul_le_mul_left _ hWB'
    omega
  have hRsum : ∑ z, h2Q3OSReqWz o z ≤ R*(2*P) := by
    calc _ ≤ ∑ _z : Fin (h2QReqs x hp), 2*P := Finset.sum_le_sum fun z _ => hRz z
      _ = R*(2*P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hRnm : R*(o.F+1)*(o.nmax+o.L+2) ≤ R*(2*P) := by
    calc R*(o.F+1)*(o.nmax+o.L+2) ≤ R*W*(2*A) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hF) hnmL
      _ = R*(2*(A*W)) := by ring
      _ ≤ R*(2*P) := Nat.mul_le_mul_left _ (by omega)
  have hwork : h2Q3OSWork o ≤ 5*((R+1)*P) := by
    unfold h2Q3OSWork
    have e1 : ∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L ≤ o.T*o.F*B := h2q3osx_sum2 _ _ _ _ hcat
    have hRnm2 : h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2) ≤ R*(2*P) := hRnm
    have e5 : 5*((R+1)*P) = 5*(R*P)+5*P := by ring
    have e6 : 0 ≤ R*P := Nat.zero_le _
    linarith only [e1, hRsum, hRnm2, hTFB, hTFW, hP1, e5, e6]
  have hcells : h2Q3OSCells o ≤ 64*((R+1)*P) := by
    unfold h2Q3OSCells
    have e1 : ∑ τ, ∑ f, h2Q3OSCatCellsU (o.U τ f) ≤ o.T*o.F*B := h2q3osx_sum2 _ _ _ _ hcel
    have hRnm2 : h2QReqs x hp*o.F*(o.nmax+o.L+1) ≤ R*(2*P) :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)) hRnm
    have hws : h2Q3OSWs (h2QSites x hp) ≤ 32*P := by
      unfold h2Q3OSWs
      have a1 : 4^(h2QSites x hp) ≤ W^2 := by
        calc 4^(h2QSites x hp) ≤ (2^(h2QSites x hp))^2 := by
              rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
          _ ≤ W^2 := Nat.pow_le_pow_left h2 2
      have a2 : 16*(h2QSites x hp+2)*4^(h2QSites x hp) ≤ 32*(W*W^2) :=
        calc _ ≤ (32*W)*W^2 := Nat.mul_le_mul (by omega) a1
          _ = _ := by ring
      have a3 : W*W^2 ≤ P := (Nat.mul_le_mul_left _ hWB).trans hWBP
      omega
    have hrs : h2Q3OSReqWs o ≤ 8*P := by
      unfold h2Q3OSReqWs
      have : W ≤ W*W := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hsc : (h2QSites x hp+2)*2^(h2QSites x hp) ≤ 2*P := by
      have b1 : (h2QSites x hp+2)*2^(h2QSites x hp) ≤ (2*W)*W :=
        Nat.mul_le_mul (by omega) h2
      have b2 : W*W ≤ W*B := Nat.mul_le_mul_left _ hWB'
      have e : 2*W*W = 2*(W*W) := by ring
      rw [e] at b1
      clear * - b1 b2 hWBP; omega
    have hT2 : o.T*o.F*(o.L+1)*2 ≤ 2*P := by
      have : o.T*o.F*(o.L+1) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have e5 : 64*((R+1)*P) = 64*(R*P)+64*P := by ring
    have e6 : 0 ≤ R*P := Nat.zero_le _
    have e7 : 16 ≤ 16*P := by omega
    linarith only [e1, hRnm2, hTFB, hws, hrs, hsc, hT2, hP1, e5, e6, e7]
  have hwordB : h2Q3OSWord x hp ≤ B+A^2 := by
    unfold h2Q3OSWord
    have a1 : 16^(h2QSites x hp) ≤ W^4 := by
      calc 16^(h2QSites x hp) = (2^(h2QSites x hp))^4 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ W^4 := Nat.pow_le_pow_left h2 4
    have hA2 : x.n+h2QSites x hp+2 ≤ A := by
      rw [hAd]
      calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by
              have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp + x.n + 2*h2QSites x hp + 2 := by ring
              rw [e]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hS1
    have a2 : (x.n+h2QSites x hp+2)^2 ≤ A^2 := Nat.pow_le_pow_left hA2 2
    omega
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbR := h2q3nsm_pb_reqs x hp
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  have pbP : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
      (1+(ℓ+56)*(ℓ+9)) (1+12*(ℓ+9)) P := by
    have : P = (x.n+2)*W^(ℓ+9) := by rw [hPd, hAd, hBd]; ring
    rw [this]
    exact h2q3nsmPB_mul pbn (h2q3nsmPB_pow (ℓ+9) pbW)
  have c64 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 6 0 64 :=
    h2q3nsmPB_const (by norm_num) hQ
  have pbAll := h2q3nsmPB_mul c64 (h2q3nsmPB_mul pbR pbP)
  have hs1 : 6+(9+(1+(ℓ+56)*(ℓ+9))) ≤ 300+(ℓ+56)*(ℓ+23) := by
    nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
  have hk1 : 0+(5+(1+12*(ℓ+9))) ≤ 300+12*ℓ := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le ?_ pbAll))
    calc _ ≤ 5*((R+1)*P) := hwork
      _ ≤ 64*((R+1)*P) := Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 64)
      _ = _ := by rw [hRd]
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le ?_ pbAll))
    exact hcells
  · have pbA := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    rw [← hAd] at pbA
    have pbB : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
        ((ℓ+56)*(ℓ+7)) (12*(ℓ+7)) B := by
      rw [hBd]; exact h2q3nsmPB_pow (ℓ+7) pbW
    have := h2q3nsmPB_add (h2q3nsmPB_mono hQ (le_refl _) (by omega : 12*(ℓ+7) ≤ 12*(ℓ+7)) pbB)
      (h2q3nsmPB_mono hQ (by nlinarith only [Nat.zero_le (ℓ*ℓ)] :
        (1+(ℓ+56))*2 ≤ (ℓ+56)*(ℓ+7)) (by omega : (12+1)*2 ≤ 12*(ℓ+7)) pbA)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le hwordB this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the math of `schild`

Lengths and nodup of `maskCandidates`, the greedy list is short and inside the candidates, the
children list as a map of the greedy list, masks of a disjoint union.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx3_len {S : Type} [DecidableEq S] : ∀ (l : List S) (d : ℕ),
    (maskCandidates l d).length = l.length.choose d
  | [], 0 => by simp [osx_cands_zero]
  | [], d+1 => by simp [osx_cands_nil]
  | a :: l, 0 => by simp [osx_cands_zero]
  | a :: l, d+1 => by
      rw [osx_cands_cons, List.length_append, List.length_map, osx3_len l, osx3_len l]
      simp [Nat.choose_succ_succ, add_comm]

theorem osx3_nodup {S : Type} [DecidableEq S] (l : List S) (hl : l.Nodup) (d : ℕ) :
    (maskCandidates l d).Nodup := by
  have h1 : (maskCandidates l d).toFinset = l.toFinset.powersetCard d := by
    ext q; rw [List.mem_toFinset, mem_maskCandidates l hl]
  have h2 : (maskCandidates l d).toFinset.card = (maskCandidates l d).length := by
    rw [h1, Finset.card_powersetCard, osx3_len, List.toFinset_card_of_nodup hl]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (by simpa using h2))

theorem osx3_greedy_len {S : Type} [DecidableEq S] (cs : List (Finset S)) :
    ∀ (R : ℕ) (qs : Finset (Finset S)), (runGreedyMasks cs R qs).length ≤ R
  | 0, qs => by simp [runGreedyMasks]
  | R+1, qs => by
      unfold runGreedyMasks
      cases hm : cs.argmax (fun mask => (coveredQueries qs mask).card) with
      | none => simp
      | some m => simpa using osx3_greedy_len cs R _

theorem osx3_greedy_mem {S : Type} [DecidableEq S] (cs : List (Finset S)) :
    ∀ (R : ℕ) (qs : Finset (Finset S)) (x : Finset S), x ∈ runGreedyMasks cs R qs → x ∈ cs
  | 0, qs, x, h => by simp [runGreedyMasks] at h
  | R+1, qs, x, h => by
      unfold runGreedyMasks at h
      cases hm : cs.argmax (fun mask => (coveredQueries qs mask).card) with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.argmax_mem hm
        · exact osx3_greedy_mem cs R _ x h

theorem osx3_rest_nodup {n : ℕ} (par : Finset (Fin n)) : (h2Q3OSRest par).Nodup :=
  (List.nodup_finRange n).filter _

theorem osx3_rest_len {n : ℕ} (par : Finset (Fin n)) :
    (h2Q3OSRest par).length = n - par.card := by
  have : (h2Q3OSRest par).toFinset = Finset.univ \ par := by
    ext x; simp [h2Q3OSRest]
  have h2 := List.toFinset_card_of_nodup (osx3_rest_nodup par)
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _)] at h2
  simp at h2; omega

/-- The greedy list of `schild`. -/
def osx3Greedy {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) : List (Finset (Fin n)) :=
  runGreedyMasks (maskCandidates (h2Q3OSRest par) (b - par.card))
    (localMaskRounds (h2Q3OSRest par).length (h - par.card) (b - par.card))
    (maskCandidates (h2Q3OSRest par) (h - par.card)).toFinset

theorem osx3_children {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) :
    buildMaskChildren (List.finRange n) par h b = (osx3Greedy par h b).map (fun s => par ∪ s) := rfl

theorem osx3_mask_union {n : ℕ} (par s : Finset (Fin n)) (h : Disjoint par s) :
    h2Q3Mask (par ∪ s) = h2Q3Mask par + h2Q3Mask s := by
  unfold h2Q3Mask; rw [Finset.sum_union h]

theorem osx3_greedy_disj {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) :
    ∀ s ∈ osx3Greedy par h b, Disjoint par s := by
  intro s hs
  have h1 := osx3_greedy_mem _ _ _ s hs
  rw [mem_maskCandidates _ (osx3_rest_nodup par)] at h1
  have h2 := (Finset.mem_powersetCard.mp h1).1
  rw [Finset.disjoint_left]
  intro x hx hxs
  have := h2 hxs
  simp [h2Q3OSRest] at this
  exact this hx


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the procedure `qdiv(X, D)`, `X / D` by repeated subtraction (`X` rounds)

Locals `0 X, 1 D, 2 rem, 3 cnt, 4 i, 5 bit`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx3DivPre : List Sm := [.set 2 (v 0), .set 3 (k 0)]

def osx3DivBody : List Sm :=
  [.set 5 (k 0), .cset (.lt (v 1) (v 2 +' k 1)) 5 (k 1), .set 2 (v 2 -' (v 5 *' v 1)),
   .set 3 (v 3 +' v 5)]

def osx3DivPost : List Sm := [.set 0 (v 3)]

def osx3Div : Stmt :=
  smStmt osx3DivPre ;; (Stmt.for 4 (v 0) (smStmt osx3DivBody) ;; smStmt osx3DivPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx3_div_iter (E : SmEnv) (X D : ℕ) (hD : 0 < D) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ X, ∀ s, s = smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j →
      s.ρ 0 = X ∧ s.ρ 1 = D ∧ s.ρ 4 = j ∧ s.ρ 3 = min j (X/D) ∧
      s.ρ 2 = X - D * min j (X/D) ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, osx3DivPre, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j = s' at *
    have hdm := Nat.div_add_mod X D
    have hml := Nat.mod_lt X hD
    by_cases hq : j < X / D
    · have hmin : min j (X/D) = j := by omega
      have hle : (j+1) * D ≤ X := (Nat.le_div_iff_mul_le hD).mp hq
      have hle2 : D * j + D ≤ X := by
        have := hle; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; exact this
      have hmin' : min (j+1) (X/D) = j+1 := by omega
      rw [hmin] at h3 h2
      rw [hmin']
      simp only [smRun, osx3DivBody, Sm.step, slEv, Function.update_apply, Cn.b, h1, h2, h3, h0,
        h4, hm, hr]
      have hc : decide (D < X - D * j + 1) = true := by
        simp only [decide_eq_true_eq]; omega
      have hd2 : D ≤ X - D * j := by omega
      have e1 : X - D * j - D = X - D * (j+1) := by rw [Nat.mul_succ]; omega
      simp [hc, hm, hr, h0, h1, h2, h3, h4, hd2, e1]
    · have hmin : min j (X/D) = X/D := by omega
      have hmin' : min (j+1) (X/D) = X/D := by omega
      rw [hmin] at h3 h2
      rw [hmin']
      have hc : decide (D < X - D * (X/D) + 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [smRun, osx3DivBody, Sm.step, slEv, Function.update_apply, Cn.b, h1, h2, h3, h0,
        h4, hm, hr, hc]
      have hnd : ¬ D ≤ X - D * (X/D) := by omega
      simp [hm, hr, h0, h1, h2, h3, hnd]

theorem osx3_div_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E osx3DivPre osx3DivBody osx3DivPost 4 (v 0) n s0 = 28*n+12 := by
  unfold m3cost
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, osx3DivPre, osx3DivBody, osx3DivPost, Finset.sum_const]
  ring

theorem osx3_div_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some osx3Div) (X D : ℕ) (hD : 0 < D) (hDB : D ≤ B) (hXB : X+2 ≤ B)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : (X : ℤ) ≤ lim.word) :
    IMeets lim P p d [(X : ℤ),(D : ℤ)] μ r0 (28*X+12)
      fun ret μ' r' => ret = ((X / D : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx3_div_iter E X D hD μ r0
  have hle : X / D ≤ X := Nat.div_le_self _ _
  have hmin : ∀ j ≤ X, min j (X/D) ≤ X := fun j _ => (min_le_right _ _).trans hle
  refine (m3proc3_imeets (d := d) E hB osx3DivPre osx3DivPost osx3DivBody 4 (v 0) X [X, D] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [osx3_div_cost]) ?_
  · simp only [smOk, osx3DivPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true, trivial]
    exact ⟨trivial, Nat.zero_le _⟩
  · simp [osx3DivBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj _ rfl
    refine ⟨trivial, ?_⟩
    simp only [slEv]; exact h0
  · intro j hj
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := hit j hj.le _ rfl
    generalize smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j = s at *
    have hdm := Nat.div_add_mod X D
    have hml := Nat.mod_lt X hD
    have hmj := hmin j hj.le
    have hmD : D * min j (X/D) ≤ X := by
      rcases le_total j (X/D) with h | h
      · rw [min_eq_left h]; exact le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le X D)
      · rw [min_eq_right h]; exact Nat.mul_div_le X D
    by_cases hq : j < X / D
    · have hmin' : min j (X/D) = j := by omega
      rw [hmin'] at h3 h2 hmD
      have hle' : (j+1) * D ≤ X := (Nat.le_div_iff_mul_le hD).mp hq
      have hle2 : D * j + D ≤ X := by
        have := hle'; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; exact this
      have hd2 : D ≤ X - D * j := by omega
      simp only [smOk, osx3DivBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4,
        Function.update_apply]
      simp [hd2, h0, h1, h2, h3, h4]
      omega
    · have hmin' : min j (X/D) = X/D := by omega
      rw [hmin'] at h3 h2 hmD
      have hc : decide (D < X - D * (X/D) + 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [smOk, osx3DivBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4,
        Function.update_apply]
      have hnd : ¬ D ≤ X - D * (X/D) := by omega
      simp [hnd, h0, h1, h2, h3, h4]
      omega
  · have hj := hit X le_rfl _ rfl
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := hj
    simp only [smOk, osx3DivPost, Sm.ok, slRok, and_true, trivial]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h4, h3', h2', hm, hr⟩ := hit X le_rfl _ rfl
    simp only [m3fin, smRun, osx3DivPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [ite_true, h3', hm, hr] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    rw [h1, min_eq_right (by omega)]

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
# shells X3: block and call steps for a body with relational calls

The state is a `SlSt` whose `μ` and `r` are the current memory and live set. `osx3_blk` runs a
register-only block (`set`/`cset`), `osx3_call` a call given by an `IMeets` (the result must be a
natural, the memory and live set are the callee's).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The (empty) environment of the register-only blocks. -/
def osx3E : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem osx3_blk (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) {rest : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hok : smOk osx3E lim P d B l s) (hr : (smRun osx3E l s).r = s.r) (hT : smCost osx3E l s ≤ T)
    (h : ∀ r', s.r ⊆ r' → IEnds lim P d rest (smRun osx3E l s).σ r' (T - smCost osx3E l s) Q) :
    IEnds lim P d (smStmt l ;; rest) s.σ s.r T Q := by
  refine IEnds.seq _ (smIEnds osx3E hB l s s.r (Set.Subset.refl _) hok) ?_ hT
  rintro σ' r' ⟨rfl, hr'⟩
  exact h r' (hr ▸ hr')

theorem osx3_call (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (p x : ℕ) (args : List Expr)
    {T' T : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {rest : Stmt} {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth)
    (vals : List ℤ) (hv : (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)) = vals)
    (hp : IMeets lim P p (d+1) vals s.μ s.r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∃ c : ℕ, ret = (c : ℤ) ∧
      IEnds lim P d rest (⟨Function.update s.ρ x c, μ', r'⟩ : SlSt).σ r'
        (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; rest) s.σ s.r T Q := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  refine IEnds.seq _ (IEnds.call (x := x) (args := args)
    (vals := vals) (T' := T') (R := R)
    (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ'⟩)
    hp (fun e he => (slEsr (r := s.r) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := s.r) hσ hB e (hargs e he)).2.2) hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ hT
  · rw [← hv, List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := s.r) hσ hB e (hargs e he)).2.1
  · rintro σ' r' ⟨ret, μ', hR, rfl⟩
    obtain ⟨c, rfl, hc⟩ := h ret μ' r' hR
    have e := update_σ_loc s x c
    simp only [SlSt.σ] at hc ⊢
    rw [show (fun y => ((s.ρ y : ℕ) : ℤ)) = s.σ.loc from rfl, e]
    exact hc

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
# shells X3: the code of `schild`, the result predicate, the context

Registers of `schild`: `0 n, 1 h, 2 b, 3 par, 4 ws, 5 out, 6 n', 7 |par|, 8 q, 9 d, 10 |cands|,
11 pool addr, 12 |pool|, 13 greedy ws, 14 greedy out, 15 C(q,d), 16 -, 17 X, 18 X/C(q,d),
19 rounds, 20 |greedy|, 21 offset, 22 (copy result)`.
Library: `schild` at `A.schild`, `qdiv` at `+1`, `copy` at `+2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx3T7 : Stmt := smStmt [.set 0 (v 20)]

def osx3T6 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 21 (v 5 -' v 14)] ;; (.call (A.schild+2) [v 14, v 21, v 20, v 3] 22 ;; osx3T7)

def osx3T5 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 19 (v 18 +' k 1)] ;;
    (.call A.sgreedy [v 0, v 4, v 10, v 11, v 12, v 19, v 13, v 14] 20 ;; osx3T6 A)

def osx3T4 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 17 (v 10 *' (v 6 +' k 1))] ;; (.call (A.schild+1) [v 17, v 15] 18 ;; osx3T5 A)

def osx3T3 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] ;;
    (.call A.ssub [v 8, k 0, v 9, v 14] 15 ;; osx3T4 A)

def osx3T2 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 11 (v 4 +' v 10)] ;; (.call A.ssub [v 0, v 3, v 8, v 11] 12 ;; osx3T3 A)

def osx3T1 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] ;;
    (.call A.ssub [v 0, v 3, v 9, v 4] 10 ;; osx3T2 A)

def osx3Main (A : H2Q3OSAddr) : Stmt := .call A.ssub [v 0, v 3, k 1, v 4] 6 ;; osx3T1 A

/-- The library of `schild` (entry `0`). -/
def osx3Lib (A : H2Q3OSAddr) : Program := [osx3Main A, osx3Div, h2q3osx1Copy]

/-- The result of `schild`. -/
def osx3R (n h b : ℕ) (par : Finset (Fin n)) (ws out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ret = ((buildMaskChildren (List.finRange n) par h b).length : ℤ) ∧
    SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs n ≤ y) ∧ (y < out ∨ out+(n+2)*2^n ≤ y)) μ0 μ' ∧
    r0 ⊆ r' ∧ oracleLightDenseSpan r' out (buildMaskChildren (List.finRange n) par h b).length ∧
    Seg μ' out (h2Q3OSMasks (buildMaskChildren (List.finRange n) par h b))

/-- The hypotheses of `schild`. -/
structure Osx3Ctx where
  lim : Limits
  d : ℕ
  n : ℕ
  h : ℕ
  b : ℕ
  par : Finset (Fin n)
  ws : ℕ
  out : ℕ
  hpar : par.card ≤ b
  hbh : b ≤ h
  hhn : h ≤ n
  hws : ws + h2Q3OSWs n ≤ out
  hout : out + (n+2)*2^n ≤ lim.space
  hstd : Std lim
  hd : d+4 ≤ lim.depth
  hw : ((16^n : ℕ) : ℤ) ≤ lim.word

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The word bound as a natural. -/
def B : ℕ := C.lim.word.toNat

theorem hB : ((C.B : ℕ) : ℤ) ≤ C.lim.word := by
  have := C.hstd.const_le; unfold B; omega

theorem Ws_ge : 16*((C.n+2)*2^C.n) ≤ h2Q3OSWs C.n := by
  unfold h2Q3OSWs
  have : 2^C.n ≤ 4^C.n := Nat.pow_le_pow_left (by norm_num) _
  calc 16*((C.n+2)*2^C.n) = 16*(C.n+2)*2^C.n := by ring
    _ ≤ 16*(C.n+2)*4^C.n := Nat.mul_le_mul_left _ this

theorem space_B : C.lim.space ≤ C.B := by
  have := C.hstd.space_le; have := C.hstd.const_le; unfold B; omega

theorem pow_B : 16^C.n ≤ C.B := by
  have := C.hw; have := C.hstd.const_le; unfold B; omega

theorem const_B : 100 ≤ C.B := by
  have := C.hstd.const_le; unfold B; omega

end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the derived quantities of `schild` and their bounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

def rest : List (Fin C.n) := h2Q3OSRest C.par
def np : ℕ := C.n - C.par.card
def q : ℕ := C.h - C.par.card
def kd : ℕ := C.b - C.par.card
def cn : ℕ := C.np.choose C.kd
def cp : ℕ := C.np.choose C.q
def cqd : ℕ := C.q.choose C.kd
def X : ℕ := C.cn * (C.np + 1)
def R : ℕ := C.X / C.cqd + 1
def cs : List (Finset (Fin C.n)) := maskCandidates C.rest C.kd
def qs : List (Finset (Fin C.n)) := maskCandidates C.rest C.q
def gl : List (Finset (Fin C.n)) := osx3Greedy C.par C.h C.b

theorem rest_len : C.rest.length = C.np := osx3_rest_len C.par

theorem card_le : C.par.card ≤ C.n := C.hpar.trans (C.hbh.trans C.hhn)

theorem k_le_q : C.kd ≤ C.q := by unfold kd q; have := C.hbh; omega
theorem q_le_np : C.q ≤ C.np := by unfold q np; have := C.hhn; omega
theorem np_le : C.np ≤ C.n := Nat.sub_le _ _

theorem cs_len : C.cs.length = C.cn := by unfold cs cn kd; rw [osx3_len, rest_len]
theorem qs_len : C.qs.length = C.cp := by unfold qs cp; rw [osx3_len, rest_len]

theorem qs_nodup : C.qs.Nodup := osx3_nodup _ (osx3_rest_nodup C.par) _

theorem choose_le (m j : ℕ) (h : m ≤ C.n) : m.choose j ≤ 2^C.n :=
  (Nat.choose_le_two_pow m j).trans (Nat.pow_le_pow_right (by norm_num) h)

theorem cn_le : C.cn ≤ 2^C.n := C.choose_le _ _ C.np_le
theorem cp_le : C.cp ≤ 2^C.n := C.choose_le _ _ C.np_le
theorem cqd_le : C.cqd ≤ 2^C.n := C.choose_le _ _ (C.q_le_np.trans C.np_le)
theorem cqd_pos : 0 < C.cqd := Nat.choose_pos C.k_le_q

theorem R_eq : localMaskRounds C.rest.length C.q C.kd = C.R := by
  unfold localMaskRounds R X cn cqd; rw [rest_len]

theorem R_le : C.R ≤ (C.n+2)*2^C.n := by
  rw [← R_eq, rest_len]
  refine (localMaskRounds_le _ _ _).trans ?_
  exact Nat.mul_le_mul (by have := C.np_le; omega) (Nat.pow_le_pow_right (by norm_num) C.np_le)

theorem gl_len_le : C.gl.length ≤ C.R := by
  unfold gl osx3Greedy
  refine (osx3_greedy_len _ _ _).trans ?_
  exact (R_eq C).le

theorem X_le : C.X ≤ (C.n+1)*2^C.n := by
  unfold X
  have := C.np_le
  have h2 := C.cn_le
  calc C.cn * (C.np + 1) ≤ 2^C.n * (C.n + 1) := Nat.mul_le_mul h2 (by omega)
    _ = _ := Nat.mul_comm _ _

theorem X_B : C.X + 2 ≤ C.B := by
  have h1 := C.X_le
  have h2 := C.pow_B
  have h3 := C.const_B
  rcases Nat.eq_zero_or_pos C.n with h | h
  · rw [h] at h1; simp at h1; omega
  · have e1 : C.n + 1 ≤ 2^C.n := Nat.lt_two_pow_self
    have e2 : (C.n+1)*2^C.n ≤ 4^C.n := by
      calc (C.n+1)*2^C.n ≤ 2^C.n*2^C.n := Nat.mul_le_mul_right _ e1
        _ = 4^C.n := by rw [← mul_pow]; norm_num
    have e3 : 4 ≤ 4^C.n := by
      calc 4 = 4^1 := by norm_num
        _ ≤ 4^C.n := Nat.pow_le_pow_right (by norm_num) h
    have e4 : 16^C.n = 4^C.n*4^C.n := by rw [← mul_pow]; norm_num
    nlinarith


theorem two_B : 2^C.n ≤ C.B := by
  have := C.pow_B
  have : 2^C.n ≤ 16^C.n := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem two2_B : 2*2^C.n ≤ C.B := by
  have h2 := C.pow_B
  have h3 := C.const_B
  rcases Nat.eq_zero_or_pos C.n with h | h
  · rw [h]; simp; omega
  · have : 2*2^C.n ≤ 16^C.n := by
      calc 2*2^C.n ≤ 2^C.n*2^C.n := Nat.mul_le_mul_right _ (by
            calc 2 = 2^1 := by norm_num
              _ ≤ 2^C.n := Nat.pow_le_pow_right (by norm_num) h)
        _ = 4^C.n := by rw [← mul_pow]; norm_num
        _ ≤ 16^C.n := Nat.pow_le_pow_left (by norm_num) _
    omega

theorem gl_eq : C.gl = runGreedyMasks C.cs C.R C.qs.toFinset :=
  congrArg (fun r => runGreedyMasks C.cs r C.qs.toFinset) (R_eq C)

theorem Ws_ge2 : 4*2^C.n + (C.n+2)*2^C.n ≤ h2Q3OSWs C.n := by
  have h1 := C.Ws_ge
  have h2 : 2*2^C.n ≤ (C.n+2)*2^C.n := Nat.mul_le_mul_right _ (by omega)
  have h3 : 1 ≤ 2^C.n := Nat.one_le_two_pow
  nlinarith

theorem q_term : (C.q+1)*2^C.q+1 ≤ (C.n+1)*2^C.n+1 := by
  have h1 : C.q ≤ C.n := C.q_le_np.trans C.np_le
  have : (C.q+1)*2^C.q ≤ (C.n+1)*2^C.n :=
    Nat.mul_le_mul (Nat.succ_le_succ h1) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1)
  omega

theorem w_q : ((16^C.q : ℕ) : ℤ) ≤ C.lim.word := by
  have : 16^C.q ≤ 16^C.n :=
    Nat.pow_le_pow_right (show 0 < 16 by norm_num) (C.q_le_np.trans C.np_le)
  exact le_trans (by exact_mod_cast this) C.hw

theorem mask_empty (m : ℕ) : h2Q3Mask (∅ : Finset (Fin m)) = 0 := by simp [h2Q3Mask]

theorem cqd_len : (maskCandidates (h2Q3OSRest (∅ : Finset (Fin C.q))) C.kd).length = C.cqd := by
  have : h2Q3OSRest (∅ : Finset (Fin C.q)) = List.finRange C.q := by simp [h2Q3OSRest]
  rw [this, osx3_len]; simp [cqd]

end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the last two stages (copy with `+ par`, return)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The result predicate as a postcondition. -/
def Q (μ0 : ℕ → ℤ) (r0 : Set ℤ) : State → Set ℤ → Prop :=
  fun σ r => osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 (σ.loc 0) σ.mem r

theorem bmc_len : (buildMaskChildren (List.finRange C.n) C.par C.h C.b).length = C.gl.length := by
  rw [osx3_children, List.length_map]; rfl

theorem R_mono {μ0 : ℕ → ℤ} {r0 r r' : Set ℤ} {ret : ℤ} {μ : ℕ → ℤ} (hr : r ⊆ r')
    (h : osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ret μ r) :
    osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ret μ r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3.trans hr, fun i hi hl => hr (h4 i hi hl), h5⟩

variable {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t7 (s : SlSt) (hρ : s.ρ 20 = C.gl.length)
    (hR : osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ((C.gl.length : ℕ) : ℤ) s.μ s.r) {T : ℕ}
    (hT : 5 ≤ T) : IEnds C.lim P C.d osx3T7 s.σ s.r T (C.Q μ0 r0) := by
  have hok : smOk osx3E C.lim P C.d C.B [.set 0 (v 20)] s := by
    simp [smOk, Sm.ok, slRok]
  refine (smIEnds osx3E C.hB [.set 0 (v 20)] s s.r (Set.Subset.refl _) hok).mono
    (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  refine C.R_mono (hr'.trans (le_refl _)) ?_
  simpa [Q, smRun, Sm.step, slEv, SlSt.σ, hρ] using hR

theorem t6 (A : H2Q3OSAddr) (hPc : P[A.schild+2]? = some h2q3osx1Copy) (s : SlSt) (og : ℕ)
    (h3 : s.ρ 3 = h2Q3Mask C.par) (h5 : s.ρ 5 = C.out) (h14 : s.ρ 14 = og)
    (h20 : s.ρ 20 = C.gl.length)
    (hM0 : SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 s.μ) (hr0 : r0 ⊆ s.r)
    (hseg : Seg s.μ og (h2Q3OSMasks C.gl)) (hspan : oracleLightDenseSpan s.r og C.gl.length)
    (hog : C.ws ≤ og) (hog2 : og + C.R ≤ C.ws + h2Q3OSWs C.n) {T : ℕ} (hT : 50 + 22*C.gl.length ≤ T) :
    IEnds C.lim P C.d (osx3T6 A) s.σ s.r T (C.Q μ0 r0) := by
  have hgl := C.gl_len_le
  have hRle := C.R_le
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have hmasks : ∀ i (hi : i < C.gl.length), s.μ (og+i) = ((h2Q3Mask C.gl[i] : ℕ) : ℤ) := by
    intro i hi
    have := hseg i (by simpa [h2Q3OSMasks] using hi)
    simpa [h2Q3OSMasks] using this
  have hlt : ∀ i (hi : i < C.gl.length), h2Q3Mask C.gl[i] < 2^C.n := fun i hi => h2q3s2a_mask_lt _
  have hpar := h2q3s2a_mask_lt C.par
  refine osx3_blk C.hB [.set 21 (v 5 -' v 14)] s (by
      simp [smOk, Sm.ok, slRok, slEv, h5, h14]; omega) (by simp [smRun, Sm.step]) (by
      simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 21 (v 5 -' v 14)] s ≤ 10 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 21 (v 5 -' v 14)] s with hs1
  have e3 : s1.ρ 3 = s.ρ 3 := by simp [hs1, smRun, Sm.step]
  have e14 : s1.ρ 14 = og := by simp [hs1, smRun, Sm.step, h14]
  have e20 : s1.ρ 20 = s.ρ 20 := by simp [hs1, smRun, Sm.step]
  have e21 : s1.ρ 21 = C.out - og := by simp [hs1, smRun, Sm.step, slEv, h5, h14]
  have eμ : s1.μ = s.μ := by simp [hs1, smRun, Sm.step]
  have hcp := h2q3osx1_copy_imeets (d := C.d+1) (lim := C.lim) (P := P) osx3E C.hB hPc og (C.out - og)
    C.gl.length (h2Q3Mask C.par) (by omega) s.μ r1 (by omega) C.space_B
    (fun i hi => by rw [hmasks i hi]; positivity)
    (fun i hi => by
      rw [hmasks i hi]; simp only [Int.toNat_natCast]
      have := hlt i hi; have := C.two2_B; omega)
    (fun z hz => by
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      have h1 := hspan (z - og) (by omega) (by omega)
      have e : (og : ℤ) + (z - og) = z := by ring
      rw [e] at h1
      exact hr1 h1)
    (by have := C.space_B; have := C.hB; omega)
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) (A.schild+2) 22 [v 14, v 21, v 20, v 3]
    (by simp [slRok]) (by have := C.hd; omega) [(og : ℤ), ((C.out - og : ℕ) : ℤ),
      ((C.gl.length : ℕ) : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ)]
    (by simp [slEv, e3, e14, e20, e21, h3, h20]) hcp (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hr0', hcell⟩
  refine ⟨og, rfl, ?_⟩
  refine C.t7 (P := P) (μ0 := μ0) (r0 := r0)
    (⟨Function.update s1.ρ 22 og, h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length
      (h2Q3Mask C.par), r'⟩ : SlSt) (by simp [e20, h20]) ?_ (by simp [Expr.cost]; omega)
  have hre : og + (C.out - og) = C.out := by omega
  have hmem : ∀ i (hi : i < C.gl.length), h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length
      (h2Q3Mask C.par) (C.out + i) = ((h2Q3Mask C.gl[i] + h2Q3Mask C.par : ℕ) : ℤ) := by
    intro i hi
    simp only [h2q3osx1CopyMem]
    rw [if_pos (And.intro (by omega) (by omega))]
    have e : C.out + i - (C.out - og) = og + i := by omega
    rw [e, hmasks i hi]
    simp
  refine ⟨by simp [C.bmc_len], ?_, hr0.trans (hr1.trans hr0'), ?_, ?_⟩
  · rintro y ⟨hy1, hy2⟩
    simp only [h2q3osx1CopyMem]
    rw [if_neg (by omega)]
    exact hM0 y hy1
  · intro i hi0 hi
    simp only [C.bmc_len] at hi
    have := hcell (show ((C.out : ℤ) + i) ∈ m3cells (og + (C.out - og)) C.gl.length from by
      simp only [m3cells, Set.mem_ofPred_eq]; rw [hre]; push_cast at hi ⊢; omega)
    simpa using this
  · intro i hi
    have hi' : i < C.gl.length := by simpa [h2Q3OSMasks, C.bmc_len] using hi
    show h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length (h2Q3Mask C.par) (C.out + i) = _
    rw [hmem i hi']
    simp only [osx3_children, h2Q3OSMasks, List.getElem_map]
    have hd : Disjoint C.par C.gl[i] := osx3_greedy_disj C.par C.h C.b C.gl[i] (List.getElem_mem hi')
    show (((h2Q3Mask C.gl[i] + h2Q3Mask C.par : ℕ)) : ℤ) = ((h2Q3Mask (C.par ∪ C.gl[i]) : ℕ) : ℤ)
    rw [osx3_mask_union C.par _ hd, Nat.add_comm]

end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the greedy call stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The memory facts once the candidates and the pool are written. -/
def G (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 μ ∧ r0 ⊆ r ∧
    Seg μ C.ws (h2Q3OSMasks C.cs) ∧ Seg μ (C.ws + C.cn) (h2Q3OSMasks C.qs) ∧
    oracleLightDenseSpan r C.ws C.cn ∧ oracleLightDenseSpan r (C.ws + C.cn) C.cp

variable {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t5 {c2 : ℕ} (A : H2Q3OSAddr) (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h10 : s.ρ 10 = C.cn) (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp)
    (h13 : s.ρ 13 = C.ws + C.cn + C.cp) (h14 : s.ρ 14 = C.ws + C.cn + C.cp + C.cp)
    (h18 : s.ρ 18 = C.X / C.cqd) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 200 + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T5 A) s.σ s.r T (C.Q μ0 r0) := by
  obtain ⟨hM0, hr0, hs1, hs2, hsp1, hsp2⟩ := hM
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hRle := C.R_le
  have hgl := C.gl_len_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have hXB := C.X_B
  have hdiv : C.X / C.cqd ≤ C.X := Nat.div_le_self _ _
  refine osx3_blk C.hB [.set 19 (v 18 +' k 1)] s (by
      simp [smOk, Sm.ok, slRok, slEv, h18]; omega) (by simp [smRun, Sm.step]) (by
      simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 19 (v 18 +' k 1)] s ≤ 10 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 19 (v 18 +' k 1)] s with hs1'
  have e19 : s1.ρ 19 = C.R := by simp [hs1', smRun, Sm.step, slEv, h18, Osx3Ctx.R]
  have ek : ∀ i, i ≠ 19 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hg := hG C.lim (C.d+1) C.n C.R C.cs C.qs s.μ r1 C.ws (C.ws + C.cn) (C.ws + C.cn + C.cp)
    (C.ws + C.cn + C.cp + C.cp) C.qs_nodup hs1 hs2
    (by rw [C.cs_len]; exact hr1.trans (le_refl _) |> fun _ => fun i hi hl => hr1 (hsp1 i hi (by simpa using hl)))
    (by rw [C.qs_len]; exact fun i hi hl => hr1 (hsp2 i hi (by simpa using hl)))
    (by rw [C.cs_len] <;> omega) (by rw [C.qs_len] <;> omega) (by rw [C.qs_len] <;> omega)
    (by omega) C.hstd (by have := C.hd; omega) C.hw
  simp only [C.cs_len, C.qs_len, ← C.gl_eq] at hg
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.sgreedy 20 [v 0, v 4, v 10, v 11, v 12, v 19, v 13, v 14]
    (by simp [slRok]) (by have := C.hd; omega)
    [(C.n : ℤ), (C.ws : ℤ), (C.cn : ℤ), ((C.ws + C.cn : ℕ) : ℤ), (C.cp : ℤ), (C.R : ℤ),
      ((C.ws + C.cn + C.cp : ℕ) : ℤ), ((C.ws + C.cn + C.cp + C.cp : ℕ) : ℤ)]
    (by simp [slEv, ek, e19, h0, h4, h10, h11, h12, h13, h14]) hg (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, hsame, hr1', hspan, hseg⟩
  refine ⟨C.gl.length, rfl, ?_⟩
  refine C.t6 (P := P) (μ0 := μ0) (r0 := r0) A hPc
    (⟨Function.update s1.ρ 20 C.gl.length, μ', r'⟩ : SlSt) (C.ws + C.cn + C.cp + C.cp)
    (by simp [ek, h3]) (by simp [ek, h5]) (by simp [ek, h14]) (by simp) ?_ (hr0.trans (hr1.trans hr1'))
    hseg hspan (by omega) (by omega) (by simp [Expr.cost]; omega)
  intro y hy
  exact (hsame y (by omega)).trans (hM0 y hy)

theorem t4 {c2 : ℕ} (A : H2Q3OSAddr) (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h10 : s.ρ 10 = C.cn) (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp)
    (h13 : s.ρ 13 = C.ws + C.cn + C.cp) (h14 : s.ρ 14 = C.ws + C.cn + C.cp + C.cp)
    (h15 : s.ρ 15 = C.cqd) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 400 + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T4 A) s.σ s.r T (C.Q μ0 r0) := by
  have hXB := C.X_B
  have hnp := C.np_le
  have hB1 := C.const_B
  have hpos := C.cqd_pos
  have hcqd := C.cqd_le
  have h2B := C.two_B
  have hXn : C.X = s.ρ 10 * (s.ρ 6 + 1) := by rw [h10, h6]; rfl
  have hnB : C.n + 1 ≤ C.B := by
    have : C.n < 2^C.n := Nat.lt_two_pow_self
    omega
  refine osx3_blk C.hB [.set 17 (v 10 *' (v 6 +' k 1))] s (by
      simp [smOk, Sm.ok, slRok, slEv, h10, h6]; refine ⟨by omega, ?_⟩; exact (show C.X ≤ C.B by omega))
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 17 (v 10 *' (v 6 +' k 1))] s ≤ 20 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 17 (v 10 *' (v 6 +' k 1))] s with hs1'
  have e17 : s1.ρ 17 = C.X := by simp [hs1', smRun, Sm.step, slEv, h6, h10, Osx3Ctx.X]
  have ek : ∀ i, i ≠ 17 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hdv := osx3_div_imeets (d := C.d+1) (lim := C.lim) (P := P) osx3E C.hB hPd C.X C.cqd hpos
    (hcqd.trans C.two_B) hXB s.μ r1 (by have := C.hB; omega)
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) (A.schild+1) 18 [v 17, v 15]
    (by simp [slRok]) (by have := C.hd; omega) [(C.X : ℤ), (C.cqd : ℤ)]
    (by simp [slEv, ek, e17, h15]) hdv (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hr1'⟩
  refine ⟨_, rfl, ?_⟩
  refine C.t5 (P := P) (μ0 := μ0) (r0 := r0) A hG hPc
    (⟨Function.update s1.ρ 18 (C.X / C.cqd), s.μ, r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h10]) (by simp [ek, h11]) (by simp [ek, h12])
    (by simp [ek, h13]) (by simp [ek, h14]) (by simp) ?_ (by simp [Expr.cost]; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hM
  exact ⟨a1, a2.trans (hr1.trans hr1'), a3, a4, fun i hi hl => hr1' (hr1 (a5 i hi hl)),
    fun i hi hl => hr1' (hr1 (a6 i hi hl))⟩

end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the `C(q, d)` call stage and the first three calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx) {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t3 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h8 : s.ρ 8 = C.q) (h9 : s.ρ 9 = C.kd) (h10 : s.ρ 10 = C.cn)
    (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 500 + c1*((C.n+1)*2^C.n+1) + (28*C.X+12) +
      c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T3 A) s.σ s.r T (C.Q μ0 r0) := by
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  have hqt := C.q_term
  have hqn : C.q ≤ C.n := C.q_le_np.trans C.np_le
  have h2q : 2^C.q ≤ 2^C.n := Nat.pow_le_pow_right (by norm_num) hqn
  have hmono : c1*((C.q+1)*2^C.q+1) ≤ c1*((C.n+1)*2^C.n+1) := Nat.mul_le_mul_left _ hqt
  refine osx3_blk C.hB [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h11, h12]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s ≤ 40 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s with hs1'
  have e13 : s1.ρ 13 = C.ws + C.cn + C.cp := by
    simp [hs1', smRun, Sm.step, slEv, h11, h12]
  have e14 : s1.ρ 14 = C.ws + C.cn + C.cp + C.cp := by
    simp [hs1', smRun, Sm.step, slEv, h11, h12]
  have ek : ∀ i, i ≠ 13 → i ≠ 14 → s1.ρ i = s.ρ i := by
    intro i hi hi'; simp [hs1', smRun, Sm.step, Function.update_apply, hi, hi']
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.q C.kd (∅ : Finset (Fin C.q)) s.μ r1 (C.ws + C.cn + C.cp + C.cp)
    (by omega) C.hstd (by have := C.hd; omega) C.w_q
  rw [Osx3Ctx.mask_empty] at hsub
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 15 [v 8, k 0, v 9, v 14]
    (by simp [slRok]) (by have := C.hd; omega) [(C.q : ℤ), ((0 : ℕ) : ℤ), (C.kd : ℤ),
      ((C.ws + C.cn + C.cp + C.cp : ℕ) : ℤ)]
    (by simp [slEv, ek, e14, h8, h9]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', -, -⟩
  rw [C.cqd_len] at hret
  refine ⟨_, hret, ?_⟩
  refine C.t4 (P := P) (μ0 := μ0) (r0 := r0) A hG hPc hPd
    (⟨Function.update s1.ρ 15 C.cqd, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [ek, h10]) (by simp [ek, h11])
    (by simp [ek, h12]) (by simp [e13]) (by simp [e14]) (by simp) ?_ (by simp [Expr.cost]; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hM
  have hlt : ∀ y, y < C.ws + C.cn + C.cp + C.cp → μ' y = s.μ y := fun y hy =>
    hsame y (Or.inl hy)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'),
    fun i hi => ?_, fun i hi => ?_, fun i hi hl => hr1' (hr1 (a5 i hi hl)),
    fun i hi hl => hr1' (hr1 (a6 i hi hl))⟩
  · have := a3 i hi
    simp only [h2Q3OSMasks, List.length_map, C.cs_len] at hi
    show μ' (C.ws + i) = _
    rw [hlt _ (by omega)]; exact this
  · have := a4 i hi
    simp only [h2Q3OSMasks, List.length_map, C.qs_len] at hi
    show μ' (C.ws + C.cn + i) = _
    rw [hlt _ (by omega)]; exact this

/-- The memory facts once the candidates are written. -/
def G2 (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 μ ∧ r0 ⊆ r ∧
    Seg μ C.ws (h2Q3OSMasks C.cs) ∧ oracleLightDenseSpan r C.ws C.cn

theorem t2 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h8 : s.ρ 8 = C.q) (h9 : s.ρ 9 = C.kd) (h10 : s.ρ 10 = C.cn)
    (hM : C.G2 μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 600 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + (28*C.X+12) +
      c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T2 A) s.σ s.r T (C.Q μ0 r0) := by
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  refine osx3_blk C.hB [.set 11 (v 4 +' v 10)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h4, h10]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 11 (v 4 +' v 10)] s ≤ 20 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 11 (v 4 +' v 10)] s with hs1'
  have e11 : s1.ρ 11 = C.ws + C.cn := by simp [hs1', smRun, Sm.step, slEv, h4, h10]
  have ek : ∀ i, i ≠ 11 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.n C.q C.par s.μ r1 (C.ws + C.cn) (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 12 [v 0, v 3, v 8, v 11]
    (by simp [slRok]) (by have := C.hd; omega) [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), (C.q : ℤ),
      ((C.ws + C.cn : ℕ) : ℤ)]
    (by simp [slEv, ek, e11, h0, h3, h8]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.cp : ℕ) : ℤ) := by rw [hret, ← C.qs_len]; rfl
  refine ⟨_, hret', ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hM
  refine C.t3 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s1.ρ 12 C.cp, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [ek, h8]) (by simp [ek, h9])
    (by simp [ek, h10]) (by simp [e11]) (by simp) ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'),
    fun i hi => ?_, hseg, fun i hi hl => hr1' (hr1 (a4 i hi hl)),
    by have hl : (maskCandidates (h2Q3OSRest C.par) C.q).length = C.cp := C.qs_len
       rw [hl] at hspan; exact hspan⟩
  · have := a3 i hi
    simp only [h2Q3OSMasks, List.length_map, C.cs_len] at hi
    show μ' (C.ws + i) = _
    rw [hsame _ (Or.inl (by omega))]; exact this

end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the first two calls and the body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx) {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t1 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h1 : s.ρ 1 = C.h) (h2 : s.ρ 2 = C.b) (h3 : s.ρ 3 = h2Q3Mask C.par)
    (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out) (h6 : s.ρ 6 = C.np)
    (hM : SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 s.μ ∧ r0 ⊆ s.r) {T : ℕ}
    (hT : 700 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T1 A) s.σ s.r T (C.Q μ0 r0) := by
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  have hnp := C.np_le
  have hcard := C.card_le
  have hbh := C.hbh
  have hpar := C.hpar
  have hhn := C.hhn
  have hnB : C.n < 2^C.n := Nat.lt_two_pow_self
  have e7 : C.n - C.np = C.par.card := by unfold np; omega
  refine osx3_blk C.hB [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h0, h1, h2, h6, e7]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s ≤ 60 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s
    with hs1'
  have e8 : s1.ρ 8 = C.q := by
    simp [hs1', smRun, Sm.step, slEv, h0, h1, h6, e7, Osx3Ctx.q]
  have e9 : s1.ρ 9 = C.kd := by
    simp [hs1', smRun, Sm.step, slEv, h0, h2, h6, e7, Osx3Ctx.kd]
  have ek : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → s1.ρ i = s.ρ i := by
    intro i hi hi' hi''; simp [hs1', smRun, Sm.step, Function.update_apply, hi, hi', hi'']
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.n C.kd C.par s.μ r1 C.ws (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 10 [v 0, v 3, v 9, v 4]
    (by simp [slRok]) (by have := C.hd; omega) [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), (C.kd : ℤ),
      (C.ws : ℤ)]
    (by simp [slEv, ek, e9, h0, h3, h4]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.cn : ℕ) : ℤ) := by rw [hret, ← C.cs_len]; rfl
  refine ⟨_, hret', ?_⟩
  obtain ⟨a1, a2⟩ := hM
  refine C.t2 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s1.ρ 10 C.cn, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [e8]) (by simp [e9]) (by simp)
    ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'), hseg, ?_⟩
  have hl : (maskCandidates (h2Q3OSRest C.par) C.kd).length = C.cn := C.cs_len
  rw [hl] at hspan; exact hspan

theorem t0 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h1 : s.ρ 1 = C.h) (h2 : s.ρ 2 = C.b) (h3 : s.ρ 3 = h2Q3Mask C.par)
    (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out) (hM : s.μ = μ0 ∧ s.r = r0) {T : ℕ}
    (hT : 800 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      c1*((C.n+1)*2^C.n+1) + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) +
      22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3Main A) s.σ s.r T (C.Q μ0 r0) := by
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  obtain ⟨hμ, hr⟩ := hM
  have hsub := hS C.lim (C.d+1) C.n 1 C.par s.μ s.r C.ws (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB s A.ssub 6 [v 0, v 3, k 1, v 4]
    (by simp [slRok]; have := C.const_B; omega) (by have := C.hd; omega)
    [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), ((1 : ℕ) : ℤ), (C.ws : ℤ)]
    (by simp [slEv, h0, h3, h4]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.np : ℕ) : ℤ) := by
    rw [hret, osx3_len, osx3_rest_len]; simp [np]
  refine ⟨_, hret', ?_⟩
  refine C.t1 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s.ρ 6 C.np, μ', r'⟩ : SlSt) (by simp [h0]) (by simp [h1]) (by simp [h2])
    (by simp [h3]) (by simp [h4]) (by simp [h5]) (by simp) ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => ?_, hr ▸ hr1'⟩
  show μ' y = μ0 y
  rw [hsame y (by omega), hμ]
  
end Osx3Ctx

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: `h2q3os_x3_schild_done`

The library `[schild, qdiv, copy]` at `A.schild = base`; clock `(c1+c2+60)·ChildW`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx3_childW (n : ℕ) : h2Q3OSChildW n = 16*((n+2)*(n+2)*2^n*2^n*2^n) := by
  unfold h2Q3OSChildW
  have : (8:ℕ)^n = 2^n*2^n*2^n := by
    rw [show (8:ℕ) = 2*2*2 by norm_num, mul_pow, mul_pow]
  rw [this]; ring

theorem Osx3Ctx.cost_le (C : Osx3Ctx) (c1 c2 : ℕ) :
    800 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      c1*((C.n+1)*2^C.n+1) + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤
      (c1+c2+60)*h2Q3OSChildW C.n := by
  rw [osx3_childW]
  have hE : 1 ≤ 2^C.n := Nat.one_le_two_pow
  have hX := C.X_le
  have hR := C.R_le
  have hcn := C.cn_le
  have hcp := C.cp_le
  generalize 2^C.n = E at *
  generalize C.X = X at *
  generalize C.R = R at *
  generalize C.cn = cn at *
  generalize C.cp = cp at *
  generalize C.n = n at *
  set W := (n+2)*(n+2)*E*E*E with hW
  have hW1 : 1 ≤ W := by
    have : 1 ≤ (n+2)*(n+2)*E*E*E := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact this
  have hNE : (n+2)*E ≤ W := by
    have h1 : 1 ≤ (n+2)*E*E := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (n+2)*E = (n+2)*E*1 := by ring
      _ ≤ (n+2)*E*((n+2)*E*E) := Nat.mul_le_mul_left _ h1
      _ = W := by rw [hW]; ring
  have hS : (n+1)*E+1 ≤ W := by nlinarith
  have hP : (n+1)*(R+1)*(cn+1)*(cp+1) ≤ 8*W := by
    have h1 : R + 1 ≤ 2*((n+2)*E) := by nlinarith
    have h2 : cn + 1 ≤ 2*E := by omega
    have h3 : cp + 1 ≤ 2*E := by omega
    have h4 : n + 1 ≤ n + 2 := by omega
    calc (n+1)*(R+1)*(cn+1)*(cp+1) ≤ (n+2)*(2*((n+2)*E))*(2*E)*(2*E) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
      _ = 8*W := by rw [hW]; ring
  have hA : c1*((n+1)*E+1) ≤ c1*W := Nat.mul_le_mul_left _ hS
  have hB : c2*((n+1)*(R+1)*(cn+1)*(cp+1)) ≤ c2*(8*W) := Nat.mul_le_mul_left _ hP
  have hX' : 28*X+12 ≤ 40*W := by nlinarith
  have hR' : 22*R ≤ 22*W := by nlinarith
  nlinarith

theorem h2q3os_x3_schild_done : stub_pi% @h2q3os_x3_schild.stmt := by
  intro c1 c2
  refine ⟨c1+c2+60, ⟨⟨fun A => osx3Lib A, 3, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst hneed
  obtain ⟨hS, hG⟩ := hneed
  have hA : A.schild = base := by simpa using hown 0
  have h0 := hinst 0 (by simp [osx3Lib])
  have h1 := hinst 1 (by simp [osx3Lib])
  have h2 := hinst 2 (by simp [osx3Lib])
  have h0' : P[A.schild]? = some (osx3Main A) := by
    rw [hA]; simpa [osx3Lib] using h0
  have h1' : P[A.schild+1]? = some osx3Div := by
    rw [hA]; simpa [osx3Lib] using h1
  have h2' : P[A.schild+2]? = some h2q3osx1Copy := by
    rw [hA]; simpa [osx3Lib] using h2
  intro lim d n h b par μ r ws out hpar hbh hhn hws hout hstd hd hw
  let C : Osx3Ctx := ⟨lim, d, n, h, b, par, ws, out, hpar, hbh, hhn, hws, hout, hstd, hd, hw⟩
  refine IMeets.of_body h0' ?_
  have hm := m3init_σ [n, h, b, h2Q3Mask par, ws, out] μ r
  have hv : (([n, h, b, h2Q3Mask par, ws, out] : List ℕ).map (fun z : ℕ => (z : ℤ))) =
      [(n : ℤ), (h : ℤ), (b : ℤ), (h2Q3Mask par : ℤ), (ws : ℤ), (out : ℤ)] := rfl
  rw [hv] at hm
  rw [← hm]
  refine (C.t0 (P := P) (μ0 := μ) (r0 := r) A hS hG h2' h1' (m3init [n, h, b, h2Q3Mask par, ws, out] μ r)
    rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (T := (c1+c2+60)*h2Q3OSChildW n) ?_).mono le_rfl ?_
  · exact (C.cost_le c1 c2)
  · exact fun _ _ h => h

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the code and its first block

Registers: `1 r, 2 fr, 3 rw, 4 dsc, 5 sites, 6 powT, 7 mid, 8 cut, 9 repT, 10 offT, 11 count,
12 P = 2^sites, 13 table base (= fr), 14 ordT, 15 2·mid, 16 2·outer, 20 loop counter, 21/22 the
table loop state, 26 ordT end, 27 record, 28 mask, 29 rank, 30..33 temporaries, 34 new `fr`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ordPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 2), .ld 5 (v 4), .ld 6 (v 1 +' k 2), .ld 7 (v 1 +' k 3),
   .ld 8 (v 1 +' k 4), .ld 9 (v 1 +' k 5), .ld 10 (v 1 +' k 6), .ld 11 (v 1 +' k 7),
   .set 12 (k 1)]

def ordPostA : List Sm :=
  [.set 13 (v 2), .set 14 (v 13 +' v 12), .set 15 (v 7 +' v 7), .set 16 (v 5 -' v 15),
   .st (v 13) (k 0), .set 21 (k 0), .set 22 (k 0)]

def ordPostB : List Sm :=
  [.set 28 (k 0), .set 29 (k 0), .set 26 (v 14 +' v 11), .set 27 (v 26 +' k 1), .set 34 (v 27 +' k 10)]

def ordPostC : List Sm :=
  [.st (v 27) (v 34),
   .st (v 27 +' k 1) (v 3), .st (v 27 +' k 2) (v 9), .st (v 27 +' k 3) (v 14),
   .st (v 27 +' k 4) (v 10), .st (v 27 +' k 5) (v 6), .st (v 27 +' k 6) (v 11),
   .st (v 27 +' k 7) (v 7), .st (v 27 +' k 8) (v 8), .st (v 27 +' k 9) (v 0), .set 0 (v 27)]

def h2q3ktOrdBody : Stmt :=
  (smStmt ordPre ;; (Stmt.for 20 (v 5) (smStmt ordABody) ;; smStmt ordPostA)) ;;
  ((smStmt [] ;; (Stmt.for 20 (v 12 -' k 1) (smStmt ordBBody) ;; smStmt ordPostB)) ;;
   (smStmt [] ;; (Stmt.for 20 (v 11 +' v 12) (smStmt ordCBody) ;; smStmt ordPostC)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_pre {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hr : r+7 < lim.space) (hrw : rw+2 < lim.space) (hds : dsc < lim.space) (hB : 1 ≤ lim.space)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live) :
    smOk ktE lim P d lim.space ordPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE ordPre (m3init [b,r,fr] mem live)).ρ;
      ρ 0 = b ∧ ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 4 = dsc ∧ ρ 5 = S ∧ ρ 6 = powT ∧ ρ 7 = mid ∧
        ρ 8 = cut ∧ ρ 9 = repT ∧ ρ 10 = offT ∧ ρ 11 = N ∧ ρ 12 = 1) ∧
    (smRun ktE ordPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE ordPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, ordPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, m6, m7, m8, m9, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false, add_assoc]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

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
# H2 / Q3, bank `tabs`, `ord`: the first segment (read the record, `P = 2^sites`, the table base)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_a_ok (s0 : SlSt) (S Pw : ℕ) (h12 : s0.ρ 12 = 1) (hS : S ≤ S) (hP : 2^S ≤ lim.space) :
    ∀ j < S, smOk ktE lim P d lim.space ordABody (smIter ktE ordABody 20 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -⟩ := ord_a_iter ktE s0 h12 j
  generalize smIter ktE ordABody 20 s0 j = s at *
  have hp : 2^(j+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) hj
  have hq : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp +decide only [smOk, ordABody, Sm.ok, slEv, slRok, g2]
  refine ⟨⟨trivial, trivial, ?_⟩, trivial⟩
  calc 2^j+2^j = 2^(j+1) := by ring
    _ ≤ _ := hp.trans hP

theorem ord_seg1 {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live r0 : Set ℤ}
    (hS : Std lim) (hr0 : live ⊆ r0) (hr : r+7 < lim.space) (hrw : rw+2 < lim.space)
    (hds : dsc < lim.space) (hB : 1 ≤ lim.space) (hPs : 2^S ≤ lim.space)
    (hfr : fr+2^S < lim.space) (hmid : mid+mid ≤ S)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live) :
    ∃ sF : SlSt, IEnds lim P d (smStmt ordPre ;; (Stmt.for 20 (v 5) (smStmt ordABody) ;;
        smStmt ordPostA)) (m3init [b,r,fr] mem live).σ r0 (108*S+700)
        (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = Function.update mem fr 0 ∧ live ⊆ sF.r ∧ ((fr : ℕ) : ℤ) ∈ sF.r ∧
      sF.ρ 0 = b ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧ sF.ρ 3 = rw ∧ sF.ρ 5 = S ∧ sF.ρ 6 = powT ∧
      sF.ρ 7 = mid ∧ sF.ρ 8 = cut ∧ sF.ρ 9 = repT ∧ sF.ρ 10 = offT ∧ sF.ρ 11 = N ∧
      sF.ρ 12 = 2^S ∧ sF.ρ 13 = fr ∧ sF.ρ 14 = fr+2^S ∧ sF.ρ 16 = S-(mid+mid) ∧
      sF.ρ 21 = 0 ∧ sF.ρ 22 = 0 := by
  have hB' : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨hpre, hρ, hμ0, hr0'⟩ := ord_pre (lim := lim) (P := P) (d := d) (b := b) (fr := fr)
    (live := live) (by omega) hrw hds hB m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5 l6 l7 l8 l9
  obtain ⟨ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, ρ7, ρ8, ρ9, ρ10, ρ11, ρ12⟩ := hρ
  set s1 := smRun ktE ordPre (m3init [b,r,fr] mem live) with hs1
  have hit := ord_a_iter ktE s1 ρ12
  have hbody : ∀ a ∈ ordABody, a.dest ≠ some 20 := by simp [ordABody, Sm.dest]
  have hSB : S ≤ lim.space := le_trans (Nat.lt_two_pow_self).le hPs
  have hhi : ∀ j ≤ S, slRok (smIter ktE ordABody 20 s1 j).ρ lim.space (v 5) ∧
      slEv (smIter ktE ordABody 20 s1 j).ρ (v 5) = S := fun j hj => by
    have e5 : (smIter ktE ordABody 20 s1 j).ρ 5 = S := by
      rw [(hit j).1 5 (by norm_num) (by norm_num), ρ5]
    exact ⟨by simp [slRok], by simp only [slEv]; exact e5⟩
  have hok := ord_a_ok (lim := lim) (P := P) (d := d) s1 S 0 ρ12 le_rfl hPs
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit S
  set sN := smIter ktE ordABody 20 s1 S with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), ρ1]
  have n0 : sN.ρ 0 = b := by rw [g0 0 (by norm_num) (by norm_num), ρ0]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), ρ2]
  have n3 : sN.ρ 3 = rw := by rw [g0 3 (by norm_num) (by norm_num), ρ3]
  have n5 : sN.ρ 5 = S := by rw [g0 5 (by norm_num) (by norm_num), ρ5]
  have n6 : sN.ρ 6 = powT := by rw [g0 6 (by norm_num) (by norm_num), ρ6]
  have n7 : sN.ρ 7 = mid := by rw [g0 7 (by norm_num) (by norm_num), ρ7]
  have n8 : sN.ρ 8 = cut := by rw [g0 8 (by norm_num) (by norm_num), ρ8]
  have n9 : sN.ρ 9 = repT := by rw [g0 9 (by norm_num) (by norm_num), ρ9]
  have n10 : sN.ρ 10 = offT := by rw [g0 10 (by norm_num) (by norm_num), ρ10]
  have n11 : sN.ρ 11 = N := by rw [g0 11 (by norm_num) (by norm_num), ρ11]
  have hpost : smOk ktE lim P d lim.space ordPostA sN := by
    generalize sN = st at *
    simp +decide only [smOk, ordPostA, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n2, n5, n7,
      g2, ite_true, ite_false, add_assoc]
    generalize 2^S = Pw at *
    and_intros <;> first | trivial | omega
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB' ordPre ordPostA
    ordABody 20 (v 5) S (m3init [b,r,fr] mem live) r0 (by simpa [m3init] using hr0) hpre hbody hhi hok
    hpost (le_trans (by exact_mod_cast hSB) hB')
  have hcb : ∀ st, smCost ktE ordABody st ≤ 100 := by
    intro st; simp [smCost, ordABody, Sm.cost, Expr.cost]
  have hpc1 : smCost ktE ordPre (m3init [b,r,fr] mem live) ≤ 300 := by
    simp [smCost, ordPre, Sm.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostA sN ≤ 300 := by
    simp [smCost, ordPostA, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostA sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range S, ((v 5).cost + smCost ktE ordABody
        (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j) + 7) ≤ S*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range S) (fun j => (v 5).cost + smCost ktE
        ordABody (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j) + 7) 108
        (fun j _ => by
          have := hcb (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j)
          simp [Expr.cost]; omega)
      simpa using this
    refine le_trans (Nat.add_le_add hpc1 (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    rw [gμ, hμ0]; simp
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    rw [gr, hr0']; exact Set.subset_insert _ _
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    exact Set.mem_insert _ _
  all_goals simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n0, n1, n2, n3,
    n5, n6, n7, n8, n9, n10, n11, g2, ite_true, ite_false]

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
# H2 / Q3, bank `tabs`, `ord`: the second segment (the popcount table)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_b_ok (s0 : SlSt) (Tb Pw : ℕ) (h13 : s0.ρ 13 = Tb) (h21 : s0.ρ 21 = 0)
    (h22 : s0.ρ 22 = 0) (hT0 : s0.μ Tb = 0) (hr0 : (Tb : ℤ) ∈ s0.r) (hsp : Tb+Pw ≤ lim.space)
    (hP1 : 1 ≤ Pw) :
    ∀ j < Pw-1, smOk ktE lim P d lim.space ordBBody (smIter ktE ordBBody 20 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, g3, gμ, -, gc⟩ := ord_b_iter ktE s0 Tb h13 h21 h22 hT0 hr0 j
  have e13 : (smIter ktE ordBBody 20 s0 j).ρ 13 = Tb := by
    rw [g0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h13]
  have hd : (j+1)/2 = j/2+j%2 := by omega
  have hdl : (j+1)/2 ≤ j := by omega
  have hrd : (smIter ktE ordBBody 20 s0 j).μ (Tb+(j+1)/2) = ((ordPc ((j+1)/2) : ℕ) : ℤ) := by
    rw [gμ]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]; simp
  have hrl : (((Tb+(j+1)/2 : ℕ)) : ℤ) ∈ (smIter ktE ordBBody 20 s0 j).r :=
    gc (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)
  generalize smIter ktE ordBBody 20 s0 j = s at *
  have hc1 : 1-j%2 = (j+1)%2 := by omega
  simp +decide only [smOk, ordBBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, g1, g2, g3,
    e13, hrd, Int.toNat_natCast, add_assoc, ite_true, ite_false]
  have hpl := ordPc_le ((j+1)/2)
  rw [← hd]
  rw [hrd, Int.toNat_natCast]
  refine ⟨⟨trivial, trivial, by omega⟩, ⟨by omega, trivial, by omega, by omega⟩,
    ⟨⟨trivial, trivial, by omega⟩, by omega, hrl, Int.natCast_nonneg _⟩,
    ⟨⟨⟨trivial, trivial, by omega⟩, by omega, by omega⟩, ⟨trivial, trivial, by omega⟩, by omega⟩,
    trivial⟩

theorem ord_seg2 {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (Tb Pw : ℕ) (hr0 : s.r ⊆ r0)
    (h12 : s.ρ 12 = Pw) (h13 : s.ρ 13 = Tb) (h21 : s.ρ 21 = 0) (h22 : s.ρ 22 = 0)
    (hT0 : s.μ Tb = 0) (hTr : (Tb : ℤ) ∈ s.r) (hsp : Tb+Pw ≤ lim.space) (hP1 : 1 ≤ Pw)
    (Ot N : ℕ) (h14 : s.ρ 14 = Ot) (h11 : s.ρ 11 = N) (hON : Ot+N+11 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 20 (v 12 -' k 1) (smStmt ordBBody) ;;
        smStmt ordPostB)) s.σ r0 (108*Pw+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = ordBMem s.μ Tb (Pw-1) ∧ s.r ⊆ sF.r ∧ m3cells Tb Pw ⊆ sF.r ∧
      (∀ x, x ≤ 19 → sF.ρ x = s.ρ x) ∧ sF.ρ 28 = 0 ∧ sF.ρ 29 = 0 ∧ sF.ρ 27 = Ot+N+1 ∧ sF.ρ 34 = Ot+N+11 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hit := ord_b_iter ktE s Tb h13 h21 h22 hT0 hTr
  have hbody : ∀ a ∈ ordBBody, a.dest ≠ some 20 := by simp [ordBBody, Sm.dest]
  have hPB : Pw ≤ lim.space := by omega
  have hhi : ∀ j ≤ Pw-1, slRok (smIter ktE ordBBody 20 s j).ρ lim.space (v 12 -' k 1) ∧
      slEv (smIter ktE ordBBody 20 s j).ρ (v 12 -' k 1) = Pw-1 := fun j hj => by
    have e12 : (smIter ktE ordBBody 20 s j).ρ 12 = Pw := by
      rw [(hit j).1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), h12]
    refine ⟨?_, ?_⟩
    · simp only [slRok, slEv, e12]; exact ⟨trivial, by omega, by omega⟩
    · simp only [slEv, e12]
  have hok := ord_b_ok (lim := lim) (P := P) (d := d) s Tb Pw h13 h21 h22 hT0 hTr hsp hP1
  obtain ⟨g0, g1, g2, g3, gμ, gr, gc⟩ := hit (Pw-1)
  set sN := smIter ktE ordBBody 20 s (Pw-1) with hsN
  have n14 : sN.ρ 14 = Ot := by rw [g0 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h14]
  have n11 : sN.ρ 11 = N := by rw [g0 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h11]
  have hpost : smOk ktE lim P d lim.space ordPostB sN := by
    generalize sN = st at *
    simp +decide only [smOk, ordPostB, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n14, n11,
      ite_true, ite_false, add_assoc]
    and_intros <;> first | trivial | omega
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB [] ordPostB
    ordBBody 20 (v 12 -' k 1) (Pw-1) s r0 hr0 trivial hbody hhi hok hpost
    (le_trans (by exact_mod_cast (show Pw-1 ≤ lim.space by omega)) hB)
  have hcb : ∀ st, smCost ktE ordBBody st ≤ 60 := by
    intro st; simp [smCost, ordBBody, Sm.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostB sN ≤ 200 := by
    simp [smCost, ordPostB, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostB sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range (Pw-1), ((v 12 -' k 1).cost + smCost ktE ordBBody
        (smIter ktE ordBBody 20 (smRun ktE [] s) j) + 7) ≤ (Pw-1)*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range (Pw-1)) (fun j => (v 12 -' k 1).cost + smCost ktE
        ordBBody (smIter ktE ordBBody 20 (smRun ktE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktE ordBBody 20 (smRun ktE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ordPostB, Sm.step, slEv, Function.update_apply]; exact gμ
  · exact gr
  · intro z hz
    refine (gc (?_)) 
    · simp only [m3cells, Set.mem_ofPred_eq] at hz ⊢; have : Pw-1+1 = Pw := by omega
      rw [this]; exact hz
  · intro x hx
    simp only [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact g0 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply, n14, n11]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply, n14, n11]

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
# H2 / Q3, bank `tabs`, `ord`: the third segment (the fill loop and the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_c_ok (s0 : SlSt) (S Of Tb Ot tw Pw N : ℕ) (offs pcv val : ℕ → ℕ)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (hpcS : ∀ m < Pw, pcv m ≤ S)
    (h5 : s0.ρ 5 = S) (h10 : s0.ρ 10 = Of) (h13 : s0.ρ 13 = Tb) (h14 : s0.ρ 14 = Ot)
    (h16 : s0.ρ 16 = tw) (h28 : s0.ρ 28 = 0) (h29 : s0.ρ 29 = 0)
    (hoff : ∀ m ≤ Pw, s0.μ (Of+m) = offs m) (hpc : ∀ m < Pw, s0.μ (Tb+m) = pcv m)
    (hmono : ∀ m < Pw, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs Pw = N)
    (hbd : ∀ m ≤ Pw, offs m ≤ N)
    (hOf : Of+Pw < Ot) (hTb : Tb+Pw ≤ Ot) (hP1 : 0 < Pw)
    (lo : ∀ m ≤ Pw, ((Of+m : ℕ) : ℤ) ∈ s0.r) (lp : ∀ m < Pw, ((Tb+m : ℕ) : ℤ) ∈ s0.r)
    (hsp : Ot+N < lim.space) (hS : S < lim.space) :
    ∀ t < N+Pw, smOk ktE lim P d lim.space ordCBody (smIter ktE ordCBody 20 s0 t) := by
  intro t ht
  obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, hr, hc⟩ :=
    ord_c_iter ktE s0 S Of Tb Ot tw Pw N offs pcv val hval h5 h10 h13 h14 h16 h28 h29 hoff hpc hmono h0 hP hbd
    hOf hTb hP1 t ht.le
  generalize smIter ktE ordCBody 20 s0 t = s at *
  have hcP : c < Pw := by
    by_contra hh
    have := i4 (by omega); omega
  obtain ⟨j1, j2⟩ := i3 hcP
  have e5 : s.ρ 5 = S := by rw [g0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), h5]
  have e10 : s.ρ 10 = Of := by rw [g0 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), h10]
  have e13 : s.ρ 13 = Tb := by rw [g0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), h13]
  have e14 : s.ρ 14 = Ot := by rw [g0 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), h14]
  have e16 : s.ρ 16 = tw := by rw [g0 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), h16]
  have m1 : s.μ (Of+(c+1)) = offs (c+1) := by
    rw [i6 _ (Or.inl (by omega)), hoff _ (by omega)]
  have m2 : s.μ (Tb+c) = pcv c := by
    rw [i6 _ (Or.inl (by omega)), hpc _ hcP]
  have hl1 : ((Of+(c+1) : ℕ) : ℤ) ∈ s.r := hr (lo _ (by omega))
  have hl2 : ((Tb+c : ℕ) : ℤ) ∈ s.r := hr (lp _ hcP)
  have hb1 := hbd (c+1) (by omega)
  have hS1 : jj + 1 ≤ lim.space := by omega
  have hc1 : c + 1 ≤ lim.space := by omega
  have hpcS' := hpcS c hcP
  have hlt2 : jj < offs (c+1) ↔ ¬ offs (c+1) < jj+1 := by omega
  by_cases htw : tw < S - pcv c + 1 <;> by_cases hadv : offs (c+1) < jj+1 <;>
  · simp +decide only [smOk, ordCBody, Sm.ok, Sm.step, slEv, slRok, Cn.ok, Cn.b, Function.update_apply,
      g1, g2, g3, e5, e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false,
      if_true, if_false, htw, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq]
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _ |
      (intro h; first | exact h.elim | (and_intros <;> first | trivial | omega))

/-- The record `[R+10, rw, repT, ordT, offT, powT, count, mid, cut, b]` at `R = ordT+count+1`. -/
theorem ord_post {B b rw powT mid cut repT Of N Ot R : ℕ} (sB : SlSt) (hsp : R+10 ≤ lim.space)
    (hBs : lim.space ≤ B) (e0 : sB.ρ 0 = b) (e3 : sB.ρ 3 = rw) (e6 : sB.ρ 6 = powT)
    (e7 : sB.ρ 7 = mid) (e8 : sB.ρ 8 = cut) (e9 : sB.ρ 9 = repT) (e10 : sB.ρ 10 = Of)
    (e11 : sB.ρ 11 = N) (e14 : sB.ρ 14 = Ot) (e27 : sB.ρ 27 = R) (e34 : sB.ρ 34 = R+10) :
    smOk ktE lim P d B ordPostC sB ∧ (smRun ktE ordPostC sB).ρ 0 = R ∧
    (∀ z, (z < R ∨ R+10 ≤ z) → (smRun ktE ordPostC sB).μ z = sB.μ z) ∧
    Seg (smRun ktE ordPostC sB).μ R
      [((R+10 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), (Ot : ℤ), (Of : ℤ), (powT : ℤ), (N : ℤ), (mid : ℤ),
        (cut : ℤ), (b : ℤ)] ∧
    sB.r ⊆ (smRun ktE ordPostC sB).r ∧
    (∀ i < 10, ((R+i : ℕ) : ℤ) ∈ (smRun ktE ordPostC sB).r) := by
  have hok : smOk ktE lim P d B ordPostC sB := by
    simp +decide only [smOk, ordPostC, Sm.ok, Sm.step, slEv, slRok,
      Function.update_apply, e0, e3, e6, e7, e8, e9, e10, e11, e14, e27, e34, ite_true, ite_false]
    and_intros <;> first | trivial | omega
  have hρ : (smRun ktE ordPostC sB).ρ 0 = R := by
    simp +decide only [smRun, ordPostC, Sm.step, slEv, Function.update_apply, e27, ite_true, ite_false]
  have hr : (smRun ktE ordPostC sB).r = insert ((R+9 : ℕ) : ℤ) (insert ((R+8 : ℕ) : ℤ)
      (insert ((R+7 : ℕ) : ℤ) (insert ((R+6 : ℕ) : ℤ) (insert ((R+5 : ℕ) : ℤ)
      (insert ((R+4 : ℕ) : ℤ) (insert ((R+3 : ℕ) : ℤ) (insert ((R+2 : ℕ) : ℤ)
      (insert ((R+1 : ℕ) : ℤ) (insert (R : ℤ) sB.r))))))))) := by
    simp only [smRun, ordPostC, Sm.step, slEv, e27, Nat.add_zero]
  have hμ : (smRun ktE ordPostC sB).μ = Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update sB.μ R ((R+10 : ℕ) : ℤ)) (R+1) (rw : ℤ)) (R+2) (repT : ℤ))
      (R+3) (Ot : ℤ)) (R+4) (Of : ℤ)) (R+5) (powT : ℤ)) (R+6) (N : ℤ)) (R+7) (mid : ℤ))
      (R+8) (cut : ℤ)) (R+9) (b : ℤ) := by
    simp only [smRun, ordPostC, Sm.step, slEv, e0, e3, e6, e7, e8, e9, e10, e11, e14, e27, e34,
      Nat.add_zero]
  refine ⟨hok, hρ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hμ]
    simp only [Function.update_apply]
    repeat' rw [if_neg (by omega)]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hμ]
    interval_cases i <;> simp [Function.update_apply]
  · rw [hr]
    intro z hz
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; right; right; right; right; right
    exact hz
  · intro i hi
    rw [hr]
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

theorem ord_seg3 {b rw powT mid cut repT S Of Tb Ot tw Pw N R : ℕ} {r0 : Set ℤ}
    (hS : Std lim) (s : SlSt) (offs pcv val : ℕ → ℕ) (hr0 : s.r ⊆ r0)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (hpcS : ∀ m < Pw, pcv m ≤ S)
    (e0 : s.ρ 0 = b) (e3 : s.ρ 3 = rw) (h5 : s.ρ 5 = S) (e6 : s.ρ 6 = powT) (e7 : s.ρ 7 = mid)
    (e8 : s.ρ 8 = cut) (e9 : s.ρ 9 = repT) (h10 : s.ρ 10 = Of) (e11 : s.ρ 11 = N)
    (e12 : s.ρ 12 = Pw) (h13 : s.ρ 13 = Tb) (h14 : s.ρ 14 = Ot) (h16 : s.ρ 16 = tw)
    (h28 : s.ρ 28 = 0) (h29 : s.ρ 29 = 0) (e27 : s.ρ 27 = R) (e34 : s.ρ 34 = R+10)
    (hR : R = Ot+N+1) (hoff : ∀ m ≤ Pw, s.μ (Of+m) = offs m) (hpc : ∀ m < Pw, s.μ (Tb+m) = pcv m)
    (hmono : ∀ m < Pw, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs Pw = N)
    (hbd : ∀ m ≤ Pw, offs m ≤ N) (hOf : Of+Pw < Ot) (hTb : Tb+Pw ≤ Ot) (hP1 : 0 < Pw)
    (lo : ∀ m ≤ Pw, ((Of+m : ℕ) : ℤ) ∈ s.r) (lp : ∀ m < Pw, ((Tb+m : ℕ) : ℤ) ∈ s.r)
    (hsp : R+10 ≤ lim.space) (hSl : S < lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 20 (v 11 +' v 12) (smStmt ordCBody) ;;
        smStmt ordPostC)) s.σ r0 (150*(N+Pw)+500) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.ρ 0 = R ∧ (∀ z, (z < Ot ∨ R+10 ≤ z) → sF.μ z = s.μ z) ∧
      Seg sF.μ R [((R+10 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), (Ot : ℤ), (Of : ℤ), (powT : ℤ), (N : ℤ),
        (mid : ℤ), (cut : ℤ), (b : ℤ)] ∧
      s.r ⊆ sF.r ∧ m3cells Ot N ⊆ sF.r ∧ (∀ i < 10, ((R+i : ℕ) : ℤ) ∈ sF.r) ∧
      (∀ j' < N, ∃ c' < Pw, offs c' ≤ j' ∧ j' < offs (c'+1) ∧ sF.μ (Ot+j') = ((val c' : ℕ) : ℤ)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hit := ord_c_iter ktE s S Of Tb Ot tw Pw N offs pcv val hval h5 h10 h13 h14 h16 h28 h29 hoff hpc
    hmono h0 hP hbd hOf hTb hP1
  have hbody : ∀ a ∈ ordCBody, a.dest ≠ some 20 := by simp [ordCBody, Sm.dest]
  have hNP : N+Pw ≤ lim.space := by omega
  have hhi : ∀ j ≤ N+Pw, slRok (smIter ktE ordCBody 20 s j).ρ lim.space (v 11 +' v 12) ∧
      slEv (smIter ktE ordCBody 20 s j).ρ (v 11 +' v 12) = N+Pw := fun j hj => by
    obtain ⟨c, jj, g0, -⟩ := hit j hj
    have a11 : (smIter ktE ordCBody 20 s j).ρ 11 = N := by
      rw [g0 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), e11]
    have a12 : (smIter ktE ordCBody 20 s j).ρ 12 = Pw := by
      rw [g0 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), e12]
    exact ⟨by simp only [slRok, slEv, a11, a12]; exact ⟨trivial, trivial, hNP⟩,
      by simp only [slEv, a11, a12]⟩
  have hok := ord_c_ok (lim := lim) (P := P) (d := d) s S Of Tb Ot tw Pw N offs pcv val hval hpcS h5
    h10 h13 h14 h16 h28 h29 hoff hpc hmono h0 hP hbd hOf hTb hP1 lo lp (by omega) hSl
  obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, gr, gc⟩ := hit (N+Pw) le_rfl
  have hcP : c = Pw := by
    by_contra hh
    obtain ⟨-, h2⟩ := i3 (by omega)
    have := hbd (c+1) (by omega)
    omega
  have hjN : jj = N := i4 hcP
  set sN := smIter ktE ordCBody 20 s (N+Pw) with hsN
  have n : ∀ x, x ≠ 20 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 → sN.ρ x = s.ρ x :=
    g0
  obtain ⟨hpost, p0, pμ, pSeg, pr, pc⟩ := ord_post (lim := lim) (P := P) (d := d) (B := lim.space)
    (b := b) (rw := rw) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (Of := Of) (N := N)
    (Ot := Ot) (R := R) sN hsp le_rfl (by rw [n 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), e0])
    (by rw [n 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e3])
    (by rw [n 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e6])
    (by rw [n 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e7])
    (by rw [n 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e8])
    (by rw [n 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e9])
    (by rw [n 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h10])
    (by rw [n 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e11])
    (by rw [n 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h14])
    (by rw [n 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e27])
    (by rw [n 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e34])
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB [] ordPostC
    ordCBody 20 (v 11 +' v 12) (N+Pw) s r0 hr0 trivial hbody hhi hok hpost
    (le_trans (by exact_mod_cast hNP) hB)
  have hcb : ∀ st, smCost ktE ordCBody st ≤ 120 := by
    intro st; simp [smCost, ordCBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostC sN ≤ 300 := by
    simp [smCost, ordPostC, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostC sN, key.mono ?_ (fun σ r h => h), p0, ?_, pSeg, ?_, ?_, pc, ?_⟩
  · have h1 : ∑ j ∈ Finset.range (N+Pw), ((v 11 +' v 12).cost + smCost ktE ordCBody
        (smIter ktE ordCBody 20 (smRun ktE [] s) j) + 7) ≤ (N+Pw)*150 := by
      have := Finset.sum_le_card_nsmul (Finset.range (N+Pw)) (fun j => (v 11 +' v 12).cost + smCost ktE
        ordCBody (smIter ktE ordCBody 20 (smRun ktE [] s) j) + 7) 150 (fun j _ => by
          have := hcb (smIter ktE ordCBody 20 (smRun ktE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · intro z hz
    rw [pμ z (by omega)]
    exact i6 z (by omega)
  · exact gr.trans pr
  · rw [← hjN]; exact gc.trans pr
  · intro j' hj'
    obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
    exact ⟨c', hc', k1, k2, by rw [pμ _ (by omega)]; exact k3⟩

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
# H2 / Q3, bank `tabs`, `ord`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_run {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (offs : ℕ → ℕ) (hS : Std lim) (hr : r+7 < lim.space) (hrw : rw+2 < lim.space)
    (hds : dsc < lim.space) (hmid : mid+mid ≤ S) (hsp : fr+2^S+N+11 ≤ lim.space)
    (hOf : offT+2^S < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live)
    (hoffm : ∀ m ≤ 2^S, mem (offT+m) = (offs m : ℤ)) (lo : ∀ m ≤ 2^S, ((offT+m : ℕ) : ℤ) ∈ live)
    (hmono : ∀ m < 2^S, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs (2^S) = N) :
    IEnds lim P d h2q3ktOrdBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (108*S+258*2^S+150*N+1500) fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
      sF.ρ 0 = fr+2^S+N+1 ∧ live ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+2^S+N+11 ≤ z) → sF.μ z = mem z) ∧
      Seg sF.μ (fr+2^S+N+1) [((fr+2^S+N+11 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), ((fr+2^S : ℕ) : ℤ),
        (offT : ℤ), (powT : ℤ), (N : ℤ), (mid : ℤ), (cut : ℤ), (b : ℤ)] ∧
      (∀ i < 10, ((fr+2^S+N+1+i : ℕ) : ℤ) ∈ sF.r) ∧ m3cells (fr+2^S) N ⊆ sF.r ∧
      (∀ j' < N, ∃ c' < 2^S, offs c' ≤ j' ∧ j' < offs (c'+1) ∧
        sF.μ (fr+2^S+j') = (((if S-(mid+mid) < S - ordPc c' + 1 then S - ordPc c' - (S-(mid+mid))
          else 0 : ℕ)) : ℤ)) := by
  have e : (m3init [b,r,fr] mem live).σ = ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ := by
    rw [m3init_σ]; rfl
  rw [← e]
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hPs : 2^S ≤ lim.space := by omega
  have hSl : S < lim.space := lt_of_lt_of_le Nat.lt_two_pow_self hPs
  have hP1 : 0 < 2^S := Nat.two_pow_pos S
  obtain ⟨sF1, I1, μ1, hl1, hf1, a0, a1, a2, a3, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a16,
      a21, a22⟩ := ord_seg1 (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := S) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (offT := offT)
    (N := N) (mem := mem) (live := live) (r0 := live) hS (Set.Subset.refl _) hr hrw hds
    (by omega) hPs (by omega) hmid m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5 l6 l7 l8 l9
  unfold h2q3ktOrdBody
  refine IEnds.seq (108*S+700) I1 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨sF2, I2, μ2, s2a, s2b, f2, g28, g29, g27, g34⟩ := ord_seg2 (lim := lim) (P := P) (d := d)
    (r0 := r1) hS sF1 (fr) (2^S) hr1 a12 a13 a21 a22 (by rw [μ1]; simp) hf1
    (by omega) hP1 (fr+2^S) N a14 a11 (by omega)
  refine IEnds.seq (108*2^S+300) I2 ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  have hρ : ∀ x, x ≤ 19 → sF2.ρ x = sF1.ρ x := f2
  have hoff1 : ∀ m ≤ 2^S, sF2.μ (offT+m) = offs m := by
    intro m hm
    rw [μ2]; simp only [ordBMem]; rw [if_neg (by omega), μ1, Function.update_of_ne (by omega)]
    exact hoffm m hm
  have hpc1 : ∀ m < 2^S, sF2.μ (fr+m) = ordPc m := by
    intro m hm
    rw [μ2]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]
    simp
  obtain ⟨sF3, I3, p0, pμ, pSeg, pr, pm3, pc3, pord⟩ := ord_seg3 (lim := lim) (P := P) (d := d)
    (b := b) (rw := rw) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (S := S) (Of := offT)
    (Tb := fr) (Ot := fr+2^S) (tw := S-(mid+mid)) (Pw := 2^S) (N := N) (R := fr+2^S+N+1) (r0 := r2)
    hS sF2 offs ordPc (fun c => if S-(mid+mid) < S - ordPc c + 1 then S - ordPc c - (S-(mid+mid))
      else 0) hr2 (fun c => rfl) (fun m hm => ordPc_le_log S m hm)
    (by rw [hρ 0 (by norm_num), a0]) (by rw [hρ 3 (by norm_num), a3]) (by rw [hρ 5 (by norm_num), a5])
    (by rw [hρ 6 (by norm_num), a6]) (by rw [hρ 7 (by norm_num), a7]) (by rw [hρ 8 (by norm_num), a8])
    (by rw [hρ 9 (by norm_num), a9]) (by rw [hρ 10 (by norm_num), a10])
    (by rw [hρ 11 (by norm_num), a11]) (by rw [hρ 12 (by norm_num), a12])
    (by rw [hρ 13 (by norm_num), a13]) (by rw [hρ 14 (by norm_num), a14])
    (by rw [hρ 16 (by norm_num), a16]) g28 g29 g27 (by rw [g34]) rfl hoff1 hpc1 hmono h0 hP
    (fun m hm => (ord_mono_le hmono m hm).trans hP.le) (by omega) (by omega) hP1
    (fun m hm => s2a (hl1 (lo m hm))) (fun m hm => s2b (by
      simp only [m3cells, Set.mem_ofPred_eq]
      have h1 : fr ≤ fr+m := Nat.le_add_right _ _
      have h2 : fr+m < fr+2^S := Nat.add_lt_add_left hm fr
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩))
    (by omega) hSl
  refine I3.mono (by omega) ?_
  rintro σ3 r3 ⟨rfl, hr3⟩
  refine ⟨sF3, rfl, hr3, p0, ?_, ?_, pSeg, pc3, pm3, ?_⟩
  · exact hl1.trans (s2a.trans pr)
  · intro z hz
    rw [pμ z (by omega), μ2]; simp only [ordBMem]
    split_ifs with h
    · exfalso; omega
    · rw [μ1, Function.update_of_ne (by omega)]
  · intro j' hj'
    obtain ⟨c', hc', k1, k2, k3⟩ := pord j' hj'
    exact ⟨c', hc', k1, k2, k3⟩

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
# H2 / Q3, bank `tabs`, `ord`: the offsets, the leaf values, the frames and the size facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem ord_getD {n : ℕ} (v : Vector ℕ (n+1)) (m : ℕ) (hm : m < n+1) :
    v.toList.getD m 0 = v.get ⟨m, hm⟩ := by
  simp [Vector.get, List.getD_eq_getElem?_getD, hm]

/-- The offsets array as a function. -/
def ordOffs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (m : ℕ) : ℕ :=
  open Classical in
  letI := D.fin
  letI := D.ord
  (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0

open Classical in
theorem ord_offs_facts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    letI := D.fin
    (∀ m < 2^Fintype.card D.I, ordOffs D m ≤ ordOffs D (m+1)) ∧ ordOffs D 0 = 0 ∧
      ordOffs D (2^Fintype.card D.I) = D.count := by
  letI := D.fin
  letI := D.ord
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · unfold ordOffs
    rw [ord_getD _ m (by omega), ord_getD _ (m+1) (by omega)]
    have : (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).get ⟨m+1, by omega⟩ =
        (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).get ⟨m, by omega⟩ +
          alignedMaskBlockSize D.sites D.cap ⟨m, hm⟩ :=
      alignedBlockOffsets_succ (alignedMaskBlockSize D.sites D.cap) ⟨m, hm⟩
    omega
  · unfold ordOffs
    rw [ord_getD _ 0 (Nat.succ_pos _)]
    exact alignedBlockOffsets_zero _
  · unfold ordOffs
    rw [ord_getD _ _ (by omega)]
    exact alignedBlockOffsets_last _

open Classical in
theorem ord_leaf_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (j : Fin D.count)
    (c : ℕ) (hc : c < 2^(@Fintype.card D.I D.fin)) (h1 : ordOffs D c ≤ j.val)
    (h2 : j.val < ordOffs D (c+1)) :
    letI := D.fin
    (ordinaryLeafSites (h2Q3KLeaf D j)).card = Fintype.card D.I - ordPc c := by
  letI := D.fin
  letI := D.ord
  have h := ord_leaf_block D.sites D.cap j ⟨c, hc⟩ (by
    unfold ordOffs at h1; rw [ord_getD _ c (by omega)] at h1; exact h1) (by
    unfold ordOffs at h2; rw [ord_getD _ (c+1) (by omega)] at h2; exact h2)
  show (ordinaryLeafSites
    ((alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl).symm j).val).card = _
  rw [h, ordPc_mask_card]

theorem H2Q3KRepAt.frame' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {repT fr fr' : ℕ}
    (h : H2Q3KRepAt D mem live repT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KRepAt D mem' live' repT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive h2, fun t ht c hc => ?_⟩
  have hq : t*D.cols+c < D.tags*D.cols := by nlinarith
  have e : mem' (repT+t*D.cols+c) = mem (repT+t*D.cols+c) := hSame _ (by omega)
  rw [e]
  exact h3 t ht c hc

open Classical in
theorem H2Q3KOffAt.frame' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {offT fr fr' : ℕ}
    (h : H2Q3KOffAt D mem live offT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KOffAt D mem' live' offT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, h2q3_dense_mono hLive h2, fun m hm => by rw [hSame _ (by omega)]; exact h3 m hm⟩

/-- The work of `ord` fits the polynomial bound. -/
theorem ord_size_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hpn : x.p ≤ x.n) (hsp4 : (x.s*x.p)^4 ≤ x.n) (cnt : ℕ) (hcnt : cnt ≤ 5^(h2QSites x hp)) :
    2^(h2QSites x hp)+cnt+11 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have hbig := kt_pb_ge x
  have hW := h2q3km_pow_le_W x hp hpn hsp4 10 3 (by norm_num) (by norm_num)
  have hW2 := kt_W_le x
  set S := h2QSites x hp
  have hn1 : 1 ≤ (x.n+1)^3 := Nat.one_le_pow _ _ (by omega)
  have h18 : 10^18 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) :=
    le_trans (Nat.le_mul_of_pos_right _ hn1) hbig
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · rw [h0] at hcnt ⊢; simp at hcnt ⊢; omega
  · have h5 : 5^S ≤ 2^(3*S) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^S ≤ 2^(3*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2^(3*S)+2^(3*S)+11 ≤ 2^(10*S+3) := by
      have e : 2^(10*S+3) = 2^(3*S)*2^(7*S+3) := by rw [← pow_add]; congr 1; omega
      have h8 : 2^10 ≤ 2^(7*S+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h16 : 8 ≤ 2^(3*S) := by
        calc 8 = 2^3 := by norm_num
          _ ≤ 2^(3*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock bound of `ord`. -/
def ktOrdT (S N : ℕ) : ℕ := 108*S+258*2^S+150*N+1500

open Classical in
theorem h2q3kt_ord_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr : ℕ} {P : Program} {d : ℕ} (hS : Std lim)
    (hPre : H2Q3KTabO Q ps lim x hp hn source plan b hb mem live r fr)
    (hc : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ) (D : H2ADict x hp)
      (e : D.I ≃ Fin (h2QSites x hp)),
      (1 ≤ x.s ∧ x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n ∧
        (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D)) ∧
      t ≤ ktOrdT (h2QSites x hp) D.count ∧
      OracleNativeInitializedExec lim P d h2q3ktOrdBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabs Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, repT, offT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow, hRep,
    hOff⟩ := hPre
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  obtain ⟨ctx, red, -, -, -, -, hCtxOk, -⟩ := hRed
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hcnt : D.count ≤ 5^(h2QSites x hp) := hcard ▸ h2q3kc_count_le D
  have hn0 : 0 < x.n := hn
  have hsz := ord_size_le x hp hn0 hs1 hpn hsp4 D.count hcnt
  have hbl : 1 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := h2Q_polyBound_pos _ _ _
  have hmidS : mid x hp + mid x hp ≤ h2QSites x hp := by simp only [h2QSites]; omega
  have gs := fun i (hi : i < 8) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 8) => h2q3m6_span_mem hSpan i hi
  have hOff0 := hOff
  obtain ⟨hOff1, hOff2, hOff3⟩ := hOff0
  have hF := ord_offs_facts D
  simp only [hcard] at hF
  obtain ⟨hFm, hF0, hFP⟩ := hF
  simp only [List.length_cons, List.length_nil] at hrfr
  have hrun := ord_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := h2QSites x hp) (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (repT := repT) (offT := offT) (N := D.count) (mem := mem) (live := live) (ordOffs D) hS
    (by omega) (by omega) (by omega) hmidS (by linarith) (by linarith)
    (by simpa using gs 1 (by norm_num)) (by simpa using h2q3m1_seg_get hSegW 2 (by simp))
    (by simpa using h2q3m1_seg_get hSegD 0 (by simp)) (by simpa using gs 2 (by norm_num))
    (by simpa using gs 3 (by norm_num)) (by simpa using gs 4 (by norm_num))
    (by simpa using gs 5 (by norm_num)) (by simpa using gs 6 (by norm_num))
    (by simpa using gs 7 (by norm_num))
    (gm 1 (by norm_num)) (h2q3m6_span_mem hSpanW 2 (by norm_num)) (h2q3m6_span_mem hSpD 0 (by norm_num))
    (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num)) (gm 5 (by norm_num))
    (gm 6 (by norm_num)) (gm 7 (by norm_num))
    (fun m hm => by rw [hOff3 m (Nat.lt_succ_of_le hm)]; rfl)
    (fun m hm => h2q3m6_span_mem hOff2 m (Nat.lt_succ_of_le hm)) hFm hF0 hFP
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  have hLv : live ⊆ r' := p1.trans hr'
  have hP0 := Nat.two_pow_pos (h2QSites x hp)
  refine ⟨sF.σ, t, r', fr+2^h2QSites x hp+D.count+1, fr+2^h2QSites x hp+D.count+11, D, e,
    ⟨hs1, hpn, hsp4, hPack⟩, ht, hex, ?_, by omega, by omega,
    by linarith, ?_, hr' (by simpa using p4 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+2^h2QSites x hp+D.count+1) = ((fr+2^h2QSites x hp+D.count+11 : ℕ) : ℤ)
    simpa using h2q3m1_seg_get p3 0 (by simp)
  refine ⟨rw, frw, r₁, fr₁, dsc, repT, fr+2^h2QSites x hp, offT, powT, D, e, p3,
    h2q3m6_span_of fun i hi => hr' (p4 i hi), by omega, by omega, hW.frame (fun z hz => hSame z (by omega)) hLv,
    hRep.frame' (fun z hz => hSame z (by omega)) hLv (by omega), ?_⟩
  refine (H2Q3KStaticAt_iff D sF.σ.mem r' (fr+2^h2QSites x hp) offT powT (fr+2^h2QSites x hp+D.count+1)).mpr ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, h2q3m6_span_of fun i hi => hr' (p5 (by
      simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)), fun j => ?_⟩
    obtain ⟨c', hc', k1, k2, k3⟩ := p6 j.val j.2
    have hl := ord_leaf_val D j c' (hcard ▸ hc') k1 k2
    simp only [hcard] at hl
    rw [hl]
    have hou : h2QSites x hp - (mid x hp+mid x hp) = 2*outer x hp := by simp only [h2QSites]; omega
    show sF.μ (fr+2^h2QSites x hp+j.val) = _
    rw [k3, hou]
    congr 1
    split_ifs <;> omega
  · exact hOff.frame' (fun z hz => hSame z (by omega)) hLv (by omega)
  · exact hPow.frame (fr' := fr+2^h2QSites x hp+D.count+1) (fun z hz => hSame z (by omega)) hLv (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the stage `frontierH2Q3KT_ord_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock of `ord` on every input. -/
theorem h2q3kt_ord_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    ktOrdT (h2QSites x hp) D.count ≤ h2Clock (1500*K₀+1500) (max N₀ Q.N)
      (fun pars => 2400*polyBound 5000 5000 pars+2400) (foldedScratchOracleTask.pars x) := by
  classical
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hcnt : D.count ≤ 5^h2QSites x hp := hcard ▸ h2q3kc_count_le D
  have hsz := ord_size_le x hp hn0 hs1 hpn hsp4 D.count hcnt
  have hSP : h2QSites x hp ≤ 2^h2QSites x hp := Nat.lt_two_pow_self.le
  unfold h2Clock ktOrdT
  by_cases hReg : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hReg]
    have h := hK x hp D hReg (hPack (h2Regular_mono (le_max_right N₀ Q.N) hReg)) hcard
    have hY : D.count ≤ h2Q3KFillWork D := by
      unfold h2Q3KFillWork h2Q3KY
      have h1 : D.count ≤ (D.count+1)*(h2QSites x hp+1)^4 :=
        le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
      generalize (D.count+1)*(h2QSites x hp+1)^4 = Y at *
      generalize D.tags*D.cols = TC at *
      generalize Nat.log 2 x.n+1 = L at *
      have h2 : Y ≤ (TC+1)*(Y+L) := by
        calc Y ≤ 1*(Y+L) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hA : h2QSites x hp ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 := by
      have h1 : h2QSites x hp < 2^h2QSites x hp := Nat.lt_two_pow_self
      have h2 : 1 ≤ (h2QSites x hp+1)^2 := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ 2^h2QSites x hp := h1.le
        _ = 2^h2QSites x hp*1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hA2 : 2^h2QSites x hp ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
    generalize 2^h2QSites x hp*(h2QSites x hp+1)^2 = A at *
    generalize 2^h2QSites x hp = P2 at *
    generalize h2Env (foldedScratchOracleTask.pars x) = E at *
    generalize h2QReqs x hp = R at *
    generalize h2Q3KFillWork D = FW at *
    generalize D.count = N at *
    generalize h2QSites x hp = S at *
    have h3 : 1 ≤ E+1 := by omega
    have h4 : (1500*K₀+1500)*(E+1) = 1500*(K₀*(E+1)) + 1500*(E+1) := by ring
    have h5 : 1500 ≤ 1500*(E+1) := Nat.le_mul_of_pos_right _ h3
    nlinarith
  · rw [if_neg hReg]
    beta_reduce
    generalize polyBound 5000 5000 (foldedScratchOracleTask.pars x) = PB at *
    generalize 2^h2QSites x hp = P2 at *
    generalize D.count = N at *
    generalize h2QSites x hp = S at *
    omega

/-- (ord, native M) -/
theorem frontierH2Q3KT_ord_done : stub_pi% @frontierH2Q3KT_ord.stmt := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun base => [h2q3ktOrdBody]) 0 (1500*K₀+1500)
    (max N₀ Q.N) (fun pars => 2400*polyBound 5000 5000 pars+2400) h2q3ktPowNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  have hbody : P[base+0]? = some h2q3ktOrdBody := by
    rw [hInst 0 (by simp)]; simp
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktPowNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktPowNeed] at hc
  obtain ⟨out, t, live', r', fr', D, e, ⟨hs1, hpn, hsp4, hPack⟩, ht, hex, hl0, hr1, hr2, hr3, hm, hlv,
    hsame, hpost⟩ := h2q3kt_ord_core (P := P) (d := d) hS hPre hc
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_ord_clock hK x hp hn hs1 hpn hsp4 D (e := e) hPack)
  · simp only [h2q3ktPowNeed]; omega

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the stage from the proved parts (`frontierH2Q3O_policy_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3op_kit_done (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : Nonempty (H2Q3OPKit C Q ps R) := by
  obtain ⟨c1, h1⟩ := h2q3op_y1_lits_done
  obtain ⟨X1⟩ := h1 (h2Q3OPLits R)
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3op_y2_pcls_done C Q ps R
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3op_y3_driver_done C Q ps R c1 c2
  exact ⟨⟨c1,c2,c3,X1,X2,X3⟩⟩

/-- (policy, proved from the proved parts) -/
theorem frontierH2Q3O_policy_done : stub_pi% @frontierH2Q3O_policy.stmt :=
  fun C ps M ε F Nh _Cp _Cs _hCost hDomR hPolE hε => by
  obtain ⟨R, hR⟩ := h2q3op_rule_done C M ε F Nh hDomR hPolE hε
  refine ⟨0, fun Q Nb hQF hQh _ hQN => ?_⟩
  obtain ⟨K₁, N, hcost⟩ := h2q3op_cost_done C Q ps R
  obtain ⟨s, k, hcap⟩ := h2q3op_caps_done C Q ps R
  obtain ⟨K⟩ := h2q3op_kit_done C Q ps R
  exact ⟨h2q3opStage C Q Nb M ε ps R K K₁ N s k hcost hcap
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hRec => h2q3op_good hR hQF hQh hQN hRec)⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: the program (sub-skeleton, `m11d_`/`h2q3m11` prefixes)

Registers: frame `0 b, 1 r₀, 2 fr₀`. Loaded `3 rd, 4 ra, 5 geo, 6 pol, 7 F, 8 T, 9 L, 10 NC,`
`11 ng, 12 grp, 13 cols, 15 nmax`. Computed `21 dg = fr₀+10+T·F, 35 K = F(L+1), 16 grp' = dg+K,`
`17 us = grp'+4ng, 18 a₀ = us+F·ctxW, 22 Σkeys, 19 w = a₀+cols·Σkeys`. Loop state
`36 τ, 37 code, 38 s, 39 a`; temps `28 i, 30 carry, 40 s₁, 41 f, 42 u, 43 tmp, 44 go, 45 ret`.
(`15 nmax, 21 dg, 35 K, 28, 30` are the registers of the reused odometer lemma `h2q3s7c_odo`.)

Layout from `fr₀`: globals `[fr₀, dg)`, digits `[dg, grp')` (G5), group records `[grp', us)`, unit
contexts `[us, a₀)`, values `[a₀, w)`, then the run workspace at `w` (also the `ctx` scratch).
`valid` is never called: a record's class is valid by `H2Q3ODescOK`.
The invariant of the (τ, code) loop: `s = #{s' | key s' < τ·NC+code}` (records sorted),
digits `= h2Q3ClsOf code` (at `code = NC` the digits are again `0`, so no reset per `τ`),
`a = a₀ + Σ_{s'<s} keys·cols`, the group records and values of `s' < s` are done.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The loads and the computed addresses. -/
def h2q3m11Load : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 3 +' k 3)) ;;
  .set 6 (M (v 1 +' k 5)) ;; .set 7 (M (v 5)) ;; .set 8 (M (v 5 +' k 1)) ;;
  .set 9 (M (v 5 +' k 2)) ;; .set 15 (M (v 5 +' k 3)) ;; .set 10 (M (v 6)) ;;
  .set 11 (M (v 1 +' k 7)) ;; .set 12 (M (v 1 +' k 8)) ;; .set 13 (M (v 4 +' k 4)) ;;
  .set 21 ((v 2 +' k 10) +' (v 8 *' v 7)) ;; .set 35 ((v 7 *' v 9) +' v 7) ;;
  .set 16 (v 21 +' v 35) ;; .set 17 (v 16 +' (k 4 *' v 11)) ;;
  .set 18 (v 17 +' (v 7 *' ((v 9 *' k 3) +' k 14)))

/-- The record `[fr', r₀, grp']` at `r'` (register `0`). -/
def h2q3m11Rec : Stmt :=
  .store (v 0) (v 0 +' k 3) ;; .store (v 0 +' k 1) (v 1) ;; .store (v 0 +' k 2) (v 16)

/-- `Σ keys·cols` over the records (register `22`; each partial sum is at most the cells), then
`w = a₀+Σ keys·cols`; the digits are zeroed. -/
def h2q3m11Sum : Stmt :=
  .set 22 (k 0) ;;
  Stmt.for 28 (v 11) (.set 43 (M ((v 12 +' (k 5 *' v 28)) +' k 2)) ;; .set 22 (v 22 +' (v 43 *' v 13))) ;;
  .set 19 (v 18 +' v 22) ;;
  Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0)) ;;
  .set 38 (k 0) ;; .set 39 (v 18)

/-- The run end: records `s₁ > s` with the same descriptor `(τ, code)`. -/
def h2q3m11Scan : Stmt :=
  .set 40 (v 38 +' k 1) ;; .set 44 (k 1) ;;
  .while (v 44 =' k 1)
    (.ite (v 40 <' v 11)
      (.set 43 (M ((v 12 +' (k 5 *' v 40)) +' k 3)) ;;
        .ite (M (v 43) =' v 36)
          (.ite (M (v 43 +' k 1) =' v 37) (.set 40 (v 40 +' k 1)) (.set 44 (k 0)))
          (.set 44 (k 0)))
      (.set 44 (k 0)))

/-- A class with records: contexts of every unit, the run end, `run`. -/
def h2q3m11Match (ctx run : ℕ) : Stmt :=
  Stmt.for 41 (v 7) (.set 42 (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14))) ;;
    .call ctx [v 2, v 36, v 37, v 41, v 42, v 19, v 21] 45) ;;
  h2q3m11Scan ;;
  .call run [v 1, v 38, v 40, v 17, v 16, v 39, v 19] 39 ;;
  .set 38 (v 40)

/-- One class code: the match test, then the odometer step. -/
def h2q3m11Step (ctx run : ℕ) : Stmt :=
  .ite (v 38 <' v 11)
    (.set 43 (M ((v 12 +' (k 5 *' v 38)) +' k 3)) ;;
      .ite (M (v 43) =' v 36)
        (.ite (M (v 43 +' k 1) =' v 37) (h2q3m11Match ctx run) .skip)
        .skip)
    .skip ;;
  .set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep

/-- The main part (`T > 0`). -/
def h2q3m11Main (glob ctx run : ℕ) : Stmt :=
  h2q3m11Load ;; .call glob [v 1, v 2] 29 ;; h2q3m11Sum ;;
  Stmt.for 36 (v 8) (Stmt.for 37 (v 10) (h2q3m11Step ctx run)) ;;
  .set 0 (v 19) ;; h2q3m11Rec

/-- The stage body. `T = 0`: the record at `fr₀` (no groups). -/
def h2q3m11Body (glob ctx run : ℕ) : Stmt :=
  .set 1 (v 1) ;; .set 8 (M (M (M (v 1 +' k 1) +' k 3) +' k 1)) ;;
  .ite (v 8 =' k 0)
    (.set 0 (v 2) ;; .set 16 (v 2) ;; h2q3m11Rec)
    (h2q3m11Main glob ctx run)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves and the proved composition (`m11d_`/`h2q3m11` prefixes)

The state between the blocks: `H2q3m11Regs` (the fixed registers after LOAD), `H2q3m11St j dc`
(the loop state: cursor `38 = S j`, value pointer `39 = a₀+Tot j`, digits of `dc` at `dg`, the
records `s` with `key s < j` done). `key s = desc₀·NC+desc₁` read in the initial memory `mem`
(records are sorted by key, `m11d_keys`). The memory below `fr₀` never changes; the bank cells of
the values are read in `mem`.

Leaves (each self-contained):
* `m11d_head` (S): the `T` read before the `ite`.
* `m11d_load` (M): LOAD and the `glob` call.
* `m11d_sum` (M): `Σ keys·cols`, `w`, digit zeroing → `St 0 0`.
* `m11d_scan` (S): the run-end scan (abstract descriptor pointers).
* `m11d_match` (M): `ctx` loop, scan, `run` → `St (j+1) code`.
* `m11d_step` (M): match test, `match`, odometer (`h2q3s7c_odo`) → `St (j+1) (code+1)`.
* `m11d_loops` (M): the two `for` loops (`IEnds.forSum`) → `St (T·NC) 0`.
* `m11d_rec` (M): the record `[rr+3, r₀, gp]` and `H2Q3MVals`.
* `m11d_keys` (M, math): keys `< T·NC`, sortedness (`key s < j ↔ s < S j`), decoding.
* `m11d_frame` (S): `o.Rec`, `BankWord` and the bank cells persist.
* `m11d_lay` (S, arith): `w+3`, `w+Ws ≤ fr₀+FillCells`.
* `m11d_time` (M, arith): the clock sum.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Layout, keys, states -/

section Defs

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The digits `dg = fr₀+10+T·F` (after the globals). -/
def h2q3m11DG : ℕ := o.fr₀+10+o.T*o.F
/-- The digit count `K = F(L+1)`. -/
def h2q3m11K : ℕ := o.F*(o.L+1)
/-- The group records `grp' = dg+K`. -/
def h2q3m11Gp : ℕ := h2q3m11DG o+h2q3m11K o
/-- The unit contexts `us = grp'+4ng`. -/
def h2q3m11Us : ℕ := h2q3m11Gp o+4*o.ng
/-- The values `a₀ = us+F·ctxW`. -/
def h2q3m11A0 : ℕ := h2q3m11Us o+o.F*h2Q3SCtxW o.L
/-- The workspace `w = a₀+Σ keys·cols`. -/
def h2q3m11W : ℕ := h2q3m11A0 o+∑ s, o.O.keys (o.gs s)*o.D.cols

/-- The key `τ·NC+code` of record `s` (its descriptor in `mem`). -/
def h2q3m11Key (mem : ℕ → ℤ) (s : Fin o.ng) : ℕ :=
  (mem (o.descPtr s)).toNat*o.NC+(mem (o.descPtr s+1)).toNat

/-- The records of key `< j`. -/
def h2q3m11Lo (mem : ℕ → ℤ) (j : ℕ) : Finset (Fin o.ng) :=
  Finset.univ.filter fun s => h2q3m11Key o mem s < j

/-- The cursor: the number of records of key `< j`. -/
def h2q3m11S (mem : ℕ → ℤ) (j : ℕ) : ℕ := (h2q3m11Lo o mem j).card

/-- The values of the records of key `< j`. -/
def h2q3m11Tot (mem : ℕ → ℤ) (j : ℕ) : ℕ :=
  ∑ s ∈ h2q3m11Lo o mem j, o.O.keys (o.gs s)*o.D.cols

/-- The fixed registers after LOAD. -/
def H2q3m11Regs (σ : State) : Prop :=
  σ.loc 1 = (o.r₀ : ℤ) ∧ σ.loc 2 = (o.fr₀ : ℤ) ∧ σ.loc 7 = (o.F : ℤ) ∧ σ.loc 8 = (o.T : ℤ) ∧
  σ.loc 9 = (o.L : ℤ) ∧ σ.loc 10 = (o.NC : ℤ) ∧ σ.loc 11 = (o.ng : ℤ) ∧ σ.loc 12 = (o.grp : ℤ) ∧
  σ.loc 13 = (o.D.cols : ℤ) ∧ σ.loc 15 = (o.nmax : ℤ) ∧ σ.loc 16 = (h2q3m11Gp o : ℤ) ∧
  σ.loc 17 = (h2q3m11Us o : ℤ) ∧ σ.loc 18 = (h2q3m11A0 o : ℤ) ∧ σ.loc 21 = (h2q3m11DG o : ℤ) ∧
  σ.loc 35 = (h2q3m11K o : ℤ)

open Classical in
/-- Record `s` is done (values in `[a₀, hi)`, bank cells read in `mem`). -/
def H2q3m11Done (mem μ : ℕ → ℤ) (r : Set ℤ) (hi : ℕ) (vp : Fin o.ng → ℕ) (s : Fin o.ng) : Prop :=
  Seg μ (h2q3m11Gp o+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
    (o.O.keys (o.gs s) : ℤ),(vp s : ℤ)] ∧ oracleLightDenseSpan r (h2q3m11Gp o+4*s.val) 4 ∧
  H2Q3SIn r (h2q3m11A0 o) hi (vp s) (o.O.keys (o.gs s)*o.D.cols) ∧
  ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
    μ (vp s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
      alignedCompressedOwnerValue o.O.copied o.O.key
        (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k

/-- The memory of the loop state: below `fr₀` as `mem`, the globals, the digits of `dc`, and the
records of key `< j` done. -/
def H2q3m11Mem (mem : ℕ → ℤ) (live : Set ℤ) (j dc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ y < o.fr₀, μ y = mem y) ∧ live ⊆ r ∧
  H2Q3SGlobAt C o.G o.sel o.NC μ r o.fr₀ (h2q3m11DG o) ∧
  (∀ e < h2q3m11K o, μ (h2q3m11DG o+e) = ((dc/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
    ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r) ∧
  ∃ vp : Fin o.ng → ℕ, ∀ s ∈ h2q3m11Lo o mem j,
    H2q3m11Done o mem μ r (h2q3m11A0 o+h2q3m11Tot o mem j) vp s

/-- The loop state at key bound `j` with digits of `dc`. -/
def H2q3m11St (mem : ℕ → ℤ) (live : Set ℤ) (j dc : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2q3m11Regs o σ ∧ σ.loc 19 = (h2q3m11W o : ℤ) ∧ σ.loc 38 = (h2q3m11S o mem j : ℤ) ∧
  σ.loc 39 = ((h2q3m11A0 o+h2q3m11Tot o mem j : ℕ) : ℤ) ∧ H2q3m11Mem o mem live j dc σ.mem r

/-! ### Clocks -/

/-- LOAD and `glob`. -/
def h2q3m11LoadT (c1 : ℕ) : ℕ := 300+c1*(o.T*(h2QSites x hp+o.F+1)+1)

/-- SUM. -/
def h2q3m11SumT : ℕ := 40*o.ng+40*h2q3m11K o+60

/-- One `ctx` call (the `H2Q3SClassSpec` clock without `c`). -/
def h2q3m11CtxC (τ : Fin o.T) (f : Fin o.F) : ℕ :=
  (o.F+1)*((o.G.fam τ).L+2)+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+2)^3

/-- The run of key `τ·NC+code` (the `H2Q3MRunSpec` clock without `c`). -/
def h2q3m11RunB (mem : ℕ → ℤ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  (o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)*(o.D.tags*o.D.cols)+
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => h2q3m11S o mem (τ.val*o.NC+code) ≤ s.val ∧
      s.val < h2q3m11S o mem (τ.val*o.NC+code+1)), ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
    ∑ f, h2Q3SUW ((o.G.fam τ).U f)

/-- MATCH. -/
def h2q3m11MatchT (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  ∑ f, (c7a*h2q3m11CtxC o τ f+40)+
    50*(h2q3m11S o mem (τ.val*o.NC+code+1)-h2q3m11S o mem (τ.val*o.NC+code))+
    c10*h2q3m11RunB o mem τ code+100

/-- One class code (STEP). -/
def h2q3m11StepT (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  40*h2q3m11K o+60+(if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
    then h2q3m11MatchT o mem c7a c10 τ code else 0)

/-- The two loops. -/
def h2q3m11LoopT (mem : ℕ → ℤ) (c7a c10 : ℕ) : ℕ :=
  ∑ τ : Fin o.T, (∑ code ∈ Finset.range o.NC, (h2q3m11StepT o mem c7a c10 τ code+10)+20)+20

end Defs

/-! ## The static hypotheses of the driver -/

/-- The hypotheses of `H2Q3MDriverSpec` (other than the depth). -/
def H2q3m11Hyp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  H2Q3MEnv C Q Nb Mn ε ps lim o mem live ∧ Std lim ∧
  o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ lim.space ∧
  (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) ∧ H2Q3MBankWord o.D mem lim ∧
  (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word)

/-! ## Leaves -/

section Leaves

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)

set_option linter.unusedVariables false in
/-- (S) **HEAD**: `.set 1 (v 1) ; .set 8 T` (the path `r₀+1 → rd → rd+3 → geo → geo+1`), then `s`. -/
def m11d_head.stmt (_ : ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (b : ℕ) (s : Stmt) (T : ℕ)
    (Qd : State → Set ℤ → Prop), H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → 30 ≤ T →
    (∀ σ' : State, σ'.loc 0 = (b : ℤ) → σ'.loc 1 = (o.r₀ : ℤ) → σ'.loc 2 = (o.fr₀ : ℤ) →
      σ'.loc 8 = (o.T : ℤ) → σ'.mem = mem → IEnds lim P d s σ' live (T-30) Qd) →
    IEnds lim P d (.set 1 (v 1) ;; .set 8 (M (M (M (v 1 +' k 1) +' k 3) +' k 1)) ;; s)
      ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live T Qd) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **LOAD** and the `glob` call (`T > 0`), then `s`. -/
def m11d_load.stmt (_ : ∀ (A : H2Q3MAddr) (P : Program) (c1 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (s : Stmt) (T : ℕ) (Qd : State → Set ℤ → Prop),
    H2Q3MGlobSpec C Q Nb Mn ε ps c1 A P → H2q3m11Hyp C Q Nb Mn ε ps lim o mem live →
    d+6 ≤ lim.depth → 0 < o.T → σ.loc 1 = (o.r₀ : ℤ) → σ.loc 2 = (o.fr₀ : ℤ) → σ.mem = mem →
    h2q3m11LoadT o c1 ≤ T →
    (∀ σ' r', H2q3m11Regs o σ' → live ⊆ r' →
      (∀ y, (y < o.fr₀ ∨ h2q3m11DG o ≤ y) → σ'.mem y = mem y) →
      H2Q3SGlobAt C o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11DG o) →
      IEnds lim P d s σ' r' (T-h2q3m11LoadT o c1) Qd) →
    IEnds lim P d (h2q3m11Load ;; .call A.glob [v 1, v 2] 29 ;; s) σ live T Qd) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **SUM**: `22 := Σ keys·cols` (records `grp+5t+2`), `19 := a₀+22`, digits `[dg, dg+K) := 0`,
`38 := 0`, `39 := a₀`. -/
def m11d_sum.stmt (_ : ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (σ : State) (r : Set ℤ),
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → 0 < o.T → H2q3m11Regs o σ → live ⊆ r →
    (∀ y < o.fr₀, σ.mem y = mem y) → H2Q3SGlobAt C o.G o.sel o.NC σ.mem r o.fr₀ (h2q3m11DG o) →
    IEnds lim P d h2q3m11Sum σ r (h2q3m11SumT o) (H2q3m11St o mem live 0 0)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **SCAN**: from `38 = s`, the first `t > s` whose descriptor (pointer `dp t` at `grp+5t+3`)
is not `(36, 37)`, or `ng`. -/
def m11d_scan.stmt (_ : ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ)
    (ng grp s s₁ : ℕ) (τ code : ℤ) (dp : ℕ → ℕ), Std lim →
    σ.loc 11 = (ng : ℤ) → σ.loc 12 = (grp : ℤ) → σ.loc 36 = τ → σ.loc 37 = code →
    σ.loc 38 = (s : ℤ) → grp+5*ng ≤ lim.space →
    (∀ t < ng, σ.mem (grp+5*t+3) = (dp t : ℤ) ∧ ((grp+5*t+3 : ℕ) : ℤ) ∈ r ∧ dp t+1 < lim.space ∧
      ((dp t : ℕ) : ℤ) ∈ r ∧ ((dp t+1 : ℕ) : ℤ) ∈ r) →
    s < s₁ → s₁ ≤ ng →
    (∀ t, s < t → t < ng → ((σ.mem (dp t) = τ ∧ σ.mem (dp t+1) = code) ↔ t < s₁)) →
    IEnds lim P d h2q3m11Scan σ r (50*(s₁-s)+30) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 40 = (s₁ : ℤ) ∧
      ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **MATCH**: key `j = τ·NC+code` has records `[S j, S (j+1))`: `ctx` for every unit
(`u = us+f·ctxW`, scratch `w`, the units' contexts framed to `top = a₀`), SCAN, `run`
(`[r₀, S j, S (j+1), us, grp', a, w]`), `38 := S (j+1)`. -/
def m11d_match.stmt (_ : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → code < o.NC →
    σ.loc 36 = (τ.val : ℤ) → σ.loc 37 = (code : ℤ) →
    H2q3m11St o mem live (τ.val*o.NC+code) code σ r →
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) →
    IEnds lim P d (h2q3m11Match A.ctx A.run) σ r (h2q3m11MatchT o mem c7a c10 τ code)
      fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) code σ' r') :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **STEP**: one class code: the match test on record `38`, MATCH (`m11d_match`) if the key
`τ·NC+code` has records, then the odometer (`h2q3s7c_odo`). -/
def m11d_step.stmt (_ : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → code < o.NC →
    σ.loc 36 = (τ.val : ℤ) → σ.loc 37 = (code : ℤ) →
    H2q3m11St o mem live (τ.val*o.NC+code) code σ r →
    IEnds lim P d (h2q3m11Step A.ctx A.run) σ r (h2q3m11StepT o mem c7a c10 τ code)
      fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) (code+1) σ' r') :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **LOOPS**: `for τ < T, for code < NC, STEP` (`IEnds.forSum` twice; between `τ`s the
digits of `NC = (nmax+1)^K` are those of `0`). -/
def m11d_loops.stmt (_ : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → 0 < o.T →
    H2q3m11St o mem live 0 0 σ r →
    IEnds lim P d (Stmt.for 36 (v 8) (Stmt.for 37 (v 10) (h2q3m11Step A.ctx A.run))) σ r
      (h2q3m11LoopT o mem c7a c10) (H2q3m11St o mem live (o.T*o.NC) 0)) :
    Prop := True

open Classical in
set_option linter.unusedVariables false in
/-- (M) **REC**: the record `[rr+3, r₀, gp]` at `rr = loc 0` and `H2Q3MVals`, from the records
at `gp` (values below `rr`, bank cells read in `mem`). -/
def m11d_rec.stmt (_ : ∀ (lim : Limits) (P : Program) (d : ℕ) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (r : Set ℤ) (rr gp : ℕ),
    o.Rec Q Nb Mn ε ps lim hn source plan b hb mem live → Std lim →
    σ.loc 0 = (rr : ℤ) → σ.loc 1 = (o.r₀ : ℤ) → σ.loc 16 = (gp : ℤ) →
    (∀ y < o.fr₀, σ.mem y = mem y) → live ⊆ r → o.fr₀ ≤ gp → gp+4*o.ng ≤ rr →
    rr+3 ≤ lim.space → (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] →
    (∃ vp : Fin o.ng → ℕ, ∀ s, Seg σ.mem (gp+4*s.val) [(o.O.tag (o.gs s) : ℤ),
        (o.O.entry (o.gs s) : ℤ),(o.O.keys (o.gs s) : ℤ),(vp s : ℤ)] ∧
      oracleLightDenseSpan r (gp+4*s.val) 4 ∧ H2Q3SIn r 0 rr (vp s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
        σ.mem (vp s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k) →
    IEnds lim P d h2q3m11Rec σ r 40 fun σ' r' =>
      σ'.loc 0 = (rr : ℤ) ∧ σ'.mem rr = ((rr+3 : ℕ) : ℤ) ∧ ((rr : ℕ) : ℤ) ∈ r' ∧
      (∀ z < o.fr₀, σ'.mem z = mem z) ∧
      H2Q3MVals C Q Nb Mn ε ps lim x hp hn source plan b hb σ'.mem r' rr (rr+3)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M, math) **KEYS**: every key is `< T·NC`; the records are sorted by key (`H2Q3ORoutesAt'`
order, codes `< NC`), so `key s < j ↔ s < S j`; a key `τ·NC+code` (`code < NC`) decodes to the
descriptor `(τ, code)` of a valid class `ClsOf code` with `ClsCode (ClsOf code) = code`. -/
def m11d_keys.stmt (_ : ∀ (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ), H2Q3MEnv C Q Nb Mn ε ps lim o mem live →
    (∀ s, h2q3m11Key o mem s < o.T*o.NC) ∧
    (∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) ∧
    (∀ (τ : Fin o.T) (code : ℕ) (s : Fin o.ng), code < o.NC →
      (h2q3m11Key o mem s = τ.val*o.NC+code ↔
        mem (o.descPtr s) = (τ.val : ℤ) ∧ mem (o.descPtr s+1) = (code : ℤ))) ∧
    ∀ (τ : Fin o.T) (code : ℕ) (s : Fin o.ng), code < o.NC →
      h2q3m11Key o mem s = τ.val*o.NC+code →
      (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **FRAME**: the routes record, the bank word bound and the bank cells persist when the
memory below `fr₀` is kept and the live set grows. -/
def m11d_frame.stmt (_ : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live r : Set ℤ),
    o.Rec Q Nb Mn ε ps lim hn source plan b hb mem live → (∀ y < o.fr₀, μ y = mem y) →
    live ⊆ r →
    o.Rec Q Nb Mn ε ps lim hn source plan b hb μ r ∧
    (H2Q3MBankWord o.D mem lim → H2Q3MBankWord o.D μ lim) ∧
    ∀ (s : Fin o.ng) (β : o.D.Base) (cc : Fin o.D.cols),
      μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) =
        mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S, arith) **LAY**: for `T > 0` the record at `w` and every class workspace at `w` fit the
cells (`Σ_s keys ≤ Σ_g keys` by injectivity of `gs`; `L = (fam τ).L`; the sup at `τ`, `c`). -/
def m11d_lay.stmt (_ : ∀ (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ), H2Q3MEnv C Q Nb Mn ε ps lim o mem live →
    0 < o.T →
    h2q3m11W o+3 ≤ o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ∧
    ∀ (τ : Fin o.T) (cl : (o.G.fam τ).Cls),
      h2q3m11W o+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤
        o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M, arith) **TIME**: the clocks of the blocks fit `c·(FillWork+1)` (`T > 0`). Classes with
records are valid and distinct (`m11d_keys`, `ClsOf` injective on them), so the run clocks sum to
at most `(L+2)^3·MargWork + ng + T·NC`; the `ctx` and `SUW` terms to `NC·Σ_τ Σ_f …` of
`h2Q3SmpWork`; the scans to `50·ng`; the odometer to `T·NC·(40K+…)`. -/
def m11d_time.stmt (c1 c7a c10 : ℕ) (_ : ∃ c : ℕ, ∀ (lim : Limits) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ),
    H2Q3MEnv C Q Nb Mn ε ps lim o mem live → 0 < o.T →
    h2q3m11LoadT o c1+h2q3m11SumT o+h2q3m11LoopT o mem c7a c10 ≤
      c*(h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC+1)) :
    Prop := True

end Leaves

/-! ## The composition -/


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_head`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_head_done : stub_pi% @m11d_head.stmt := by
  intro C Q Nb Mn ε ps lim P d x _ hp o mem live b s T Qd hH hT hk
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hgseg, hd7, hf7, -⟩ := hGM
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have cT : mem (geo+1) = (o.T : ℤ) := by simpa using hgseg 1 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have d7 := m2_dense_mem hd7 (i := 1) (by norm_num)
  have hsp := hS.space_le
  have hw := hS.const_le
  have hFC : 0 ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := Nat.zero_le _
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  refine H2q3s5.IEnds.setI (z := (o.r₀ : ℤ)) (H2q3s5.IPR.var (by simp [frame]))
    (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  have A1 := H2q3s5.IPR.addN (r := live) (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
    (cS (o.r₀+1) (by omega))
  have L1 := H2q3s5.IPR.load (w := (o.rd : ℤ)) A1 (by omega) (by rw [m1]; exact c1) d1
  have A2 := H2q3s5.IPR.addN L1 (H2q3s5.IPR.const (n := 3) (by omega)) (cS (o.rd+3) (by omega))
  have L2 := H2q3s5.IPR.load (w := (geo : ℤ)) A2 (by omega) (by rw [m1]; exact c4) d3
  have A3 := H2q3s5.IPR.addN L2 (H2q3s5.IPR.const (n := 1) (by omega)) (cS (geo+1) (by omega))
  have L3 := H2q3s5.IPR.load (w := (o.T : ℤ)) A3 (by omega) (by rw [m1]; exact cT) d7
  refine H2q3s5.IEnds.setI L3 (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 m2 => ?_
  refine (hk σ2 ?_ ?_ ?_ a2 (by rw [m2, m1])).mono (by simp [Expr.cost] <;> omega) (fun _ _ h => h)
  · rw [o2 0 (by decide), o1 0 (by decide)]; simp [frame]
  · rw [o2 1 (by decide)]; exact a1
  · rw [o2 2 (by decide), o1 2 (by decide)]; simp [frame]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_frame`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_frame_done : stub_pi% @m11d_frame.stmt := by
  intro C Q Nb Mn ε ps lim x _ hp hn source plan b hb o mem μ live r h hμ hr
  have hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live := ⟨hn, source, plan, b, hb, h⟩
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨-, -, -, -, r5, -⟩ := h
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := h
  obtain ⟨hbk, -⟩ := mrc_envBank o mem live hE
  refine ⟨⟨r1.congr fun i hi => hμ _ (by simp at hi; omega),
    h2q3_dense_mono hr r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hμ z (by omega)) hr le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hμ z (by omega)) hr le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hμ z (by omega)) hr, r8,
    h2q3mr_routes_frame r9 (fun z hz => hμ z (by omega)) hr, r10⟩, fun hBW => ?_,
    fun s β cc => hμ _ (h2q3mr_cell_lt Q Nb Mn ε ps o mem live hE s β cc.val cc.isLt)⟩
  intro t ht rr hrr k hk
  have hlt := mrc_cell_lt o ht hrr hk hbk
  have e : o.D.cell t rr k = o.D.bank+t*(o.D.cols*o.D.count)+k+o.D.cols*rr := by
    unfold H2ADict.cell; ring
  rw [e, hμ _ (by omega), ← e]
  exact hBW t ht rr hrr k hk

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_lay`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_keys_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (hinj : Function.Injective o.gs) :
    ∑ s, o.O.keys (o.gs s)*o.D.cols ≤ (∑ g, o.O.keys g)*o.D.cols := by
  rw [Finset.sum_mul]
  have e : ∑ s, o.O.keys (o.gs s)*o.D.cols =
      ∑ g ∈ Finset.univ.image o.gs, o.O.keys g*o.D.cols :=
    (Finset.sum_image (s := Finset.univ) (g := o.gs) (f := fun g => o.O.keys g*o.D.cols)
      (fun a _ b _ h => hinj h)).symm
  rw [e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem m11d_lay_done : stub_pi% @m11d_lay.stmt := by
  intro C Q Nb Mn ε ps lim x _ hp o mem live hE hT
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, hbase, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, -, hLn, -⟩ := hbase
  have hinj : Function.Injective o.gs := hR.1
  have hk := m11d_keys_le o hinj
  have hsup : ∀ (τ : Fin o.T) (cl : (o.G.fam τ).Cls),
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count+o.F*h2Q3SCtxW o.L+
        o.F*(o.L+1) ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng-
          (3+4*o.ng+(∑ g, o.O.keys g)*o.D.cols+(10+o.T*o.F)) := by
    intro τ cl
    have h1 := Finset.le_sup (f := fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) (Finset.mem_univ cl)
    have h2 := Finset.le_sup (f := fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) (Finset.mem_univ τ)
    have h3 := le_trans h1 h2
    try simp only at h3
    have e3 : o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1) = o.F*h2Q3SCtxW o.L+o.F*(o.L+1) := by
      rw [(hLn τ).1]
    unfold h2Q3MFillCells
    generalize (Finset.univ.sup fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) = SU at h3 ⊢
    generalize o.F*h2Q3SCtxW (o.G.fam τ).L = A1 at h3 e3
    generalize o.F*((o.G.fam τ).L+1) = A2 at h3 e3
    omega
  have hFC : 3+4*o.ng+(∑ g, o.O.keys g)*o.D.cols+(10+o.T*o.F) ≤
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hW : h2q3m11W o = o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*h2Q3SCtxW o.L+
      ∑ s, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG h2q3m11K; ring
  refine ⟨?_, fun τ cl => ?_⟩
  · have := hsup ⟨0, hT⟩ (fun _ _ => 0)
    omega
  · have := hsup τ cl
    omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_keys`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The descriptor of every record. -/
theorem m11d_desc (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (s : Fin o.ng) :
    ∃ (τ : Fin o.T) (c : (o.G.fam τ).Cls), (o.G.fam τ).ValidCls o.D.anchor c ∧
      mem (o.descPtr s) = (τ.val : ℤ) ∧ mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) c : ℤ) ∧
      h2Q3ClsCode (o.G.fam τ) c < o.NC := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, hbase, -, -, -, -, hR, hNC⟩ := hRec
  obtain ⟨-, -, hLn, -⟩ := hbase
  obtain ⟨-, -, -, -, -, -, -, hrec, -⟩ := hR
  obtain ⟨τ, c, hv, p, ω, hseg, -⟩ := (hrec s).2.2.2.2.2
  refine ⟨τ, c, hv, by simpa using hseg 0 (by simp), by simpa using hseg 1 (by simp), ?_⟩
  have := h2q3s7c_clsCode_lt (o.G.fam τ) c
  rw [(hLn τ).1, (hLn τ).2, ← hNC] at this
  exact this

theorem m11d_key_eq (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (s : Fin o.ng) {τ c : ℕ}
    (h0 : mem (o.descPtr s) = (τ : ℤ)) (h1 : mem (o.descPtr s+1) = (c : ℤ)) :
    h2q3m11Key o mem s = τ*o.NC+c := by
  unfold h2q3m11Key; rw [h0, h1]; simp

/-- The records are sorted by key. -/
theorem m11d_key_mono (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (s s' : Fin o.ng) (h : s ≤ s') :
    h2q3m11Key o mem s ≤ h2q3m11Key o mem s' := by
  obtain ⟨τ, c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
  obtain ⟨τ', c', -, b0, b1, b2⟩ := m11d_desc o mem live hE s'
  rw [m11d_key_eq o mem s a0 a1, m11d_key_eq o mem s' b0 b1]
  have hord : ∀ s s' : Fin o.ng, s ≤ s' → mem (o.descPtr s) < mem (o.descPtr s') ∨
      (mem (o.descPtr s) = mem (o.descPtr s') ∧ (mem (o.descPtr s+1) < mem (o.descPtr s'+1) ∨
        (mem (o.descPtr s+1) = mem (o.descPtr s'+1) ∧ o.O.tag (o.gs s) ≤ o.O.tag (o.gs s')))) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
    exact hR.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hord s s' h with h1 | ⟨h1, h2 | ⟨h2, -⟩⟩
  · rw [a0, b0] at h1
    have h1' : τ.val+1 ≤ τ'.val := by exact_mod_cast h1
    have := Nat.mul_le_mul_right o.NC h1'
    rw [Nat.add_mul, one_mul] at this
    omega
  · rw [a0, b0] at h1; rw [a1, b1] at h2
    have e : τ.val = τ'.val := by exact_mod_cast h1
    have : h2Q3ClsCode (o.G.fam τ) c < h2Q3ClsCode (o.G.fam τ') c' := by exact_mod_cast h2
    rw [e]; omega
  · rw [a0, b0] at h1; rw [a1, b1] at h2
    have e : τ.val = τ'.val := by exact_mod_cast h1
    have : h2Q3ClsCode (o.G.fam τ) c = h2Q3ClsCode (o.G.fam τ') c' := by exact_mod_cast h2
    rw [e, this]

end

theorem m11d_keys_done : stub_pi% @m11d_keys.stmt := by
  intro C Q Nb Mn ε ps lim x _ hp o mem live hE
  refine ⟨fun s => ?_, fun j s => ?_, fun τ code s hc => ?_, fun τ code s hc hk => ?_⟩
  · obtain ⟨τ, c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1]
    have h1 : τ.val+1 ≤ o.T := τ.isLt
    have := Nat.mul_le_mul_right o.NC h1
    rw [Nat.add_mul, one_mul] at this
    omega
  · simp only [h2q3m11S, h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hsub : Finset.Iic s ⊆ Finset.univ.filter fun t => h2q3m11Key o mem t < j := by
        intro t ht
        simp only [Finset.mem_Iic] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (m11d_key_mono o mem live hE t s ht) h
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro h
      by_contra hn
      have hsub : (Finset.univ.filter fun t => h2q3m11Key o mem t < j) ⊆ Finset.Iio s := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_Iio]
        by_contra ht'
        have := m11d_key_mono o mem live hE s t (not_lt.mp ht')
        omega
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  · obtain ⟨τ', c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1, a0, a1]
    constructor
    · intro h
      obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj a2 hc h
      exact ⟨by rw [e1], by rw [e2]⟩
    · rintro ⟨e1, e2⟩
      have e1' : τ'.val = τ.val := by exact_mod_cast e1
      have e2' : h2Q3ClsCode (o.G.fam τ') c = code := by exact_mod_cast e2
      rw [e1', e2']
  · obtain ⟨τ', c, hv, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1] at hk
    obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj a2 hc hk
    have : τ' = τ := Fin.ext e1
    subst this
    rw [← e2, h2Q3S_clsOf_code_done]
    exact ⟨hv, rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_rec`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 1000000 in
theorem m11d_rec_done : stub_pi% @m11d_rec.stmt := by
  intro C Q Nb Mn ε ps lim P d x _ hp hn source plan b hb o mem live σ r rr gp hRec hS g0 g1 g16
    hlow hlr hgp hrr hsp hvol ⟨vp, hvp⟩
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hr₀ : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  unfold h2q3m11Rec
  have A0 := H2q3s5.IPR.var (lim := lim) (r := r) g0
  refine H2q3s5.IEnds.storeI (b := rr) A0
    (H2q3s5.IPR.addN A0 (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega)))
    (by omega) (by simp [Expr.cost] <;> omega) fun σ1 l1 m1 o1 => ?_
  have B0 : σ1.loc 0 = (rr : ℤ) := by rw [l1]; exact g0
  refine H2q3s5.IEnds.storeI (b := rr+1)
    (H2q3s5.IPR.addN (H2q3s5.IPR.var B0) (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega)))
    (H2q3s5.IPR.var (z := (o.r₀ : ℤ)) (by rw [l1]; exact g1)) (by omega) (by simp [Expr.cost] <;> omega)
    fun σ2 l2 m2 o2 => ?_
  have C0 : σ2.loc 0 = (rr : ℤ) := by rw [l2]; exact B0
  refine H2q3s5.IEnds.storeL (b := rr+2)
    (H2q3s5.IPR.addN (H2q3s5.IPR.var C0) (H2q3s5.IPR.const (n := 2) (by omega)) (cS _ (by omega)))
    (H2q3s5.IPR.var (z := (gp : ℤ)) (by rw [l2, l1]; exact g16)) (by omega) (by simp [Expr.cost] <;> omega)
    fun σ3 l3 m3 o3 => ?_
  have hlow3 : ∀ y, y < rr → σ3.mem y = σ.mem y := fun y hy => by
    rw [o3 y (by omega), o2 y (by omega), o1 y (by omega)]
  have hfr : ∀ y < o.fr₀, σ3.mem y = mem y := fun y hy => by
    rw [hlow3 y (by omega)]; exact hlow y hy
  have hr3 : r ⊆ insert ((rr+2 : ℕ) : ℤ) (insert ((rr+1 : ℕ) : ℤ) (insert (rr : ℤ) r)) :=
    fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  obtain ⟨hRec3, -, hcell⟩ := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem
    σ3.mem live _ hRec hfr (hlr.trans hr3)
  have e0 : σ3.mem rr = ((rr+3 : ℕ) : ℤ) := by
    rw [o3 rr (by omega), o2 rr (by omega), m1]
  have e1 : σ3.mem (rr+1) = (o.r₀ : ℤ) := by rw [o3 (rr+1) (by omega), m2]
  have e2 : σ3.mem (rr+2) = (gp : ℤ) := m3
  refine ⟨by rw [l3, l2, l1]; exact g0, e0, ?_, fun z hz => hfr z hz, o, gp, vp, hRec3,
    by omega, ?_, ?_, le_rfl, ?_, hvol, fun s => ?_⟩
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using e0
    · simpa using e1
    · simpa using e2
  · intro i h0 hi
    have hi3 : i < 3 := by exact_mod_cast hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp
    · rw [show (rr : ℤ)+1 = ((rr+1 : ℕ) : ℤ) by push_cast; rfl]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [show (rr : ℤ)+2 = ((rr+2 : ℕ) : ℤ) by push_cast; rfl]
      exact Set.mem_insert _ _
  · refine ⟨Nat.zero_le _, hrr, fun i h0 hi => ?_⟩
    have hi' : i < 4*(o.ng : ℤ) := by exact_mod_cast hi
    have hs : i.toNat/4 < o.ng := by omega
    have hd := (hvp ⟨i.toNat/4, hs⟩).2.1 ((i.toNat%4 : ℕ) : ℤ) (Int.natCast_nonneg _) (by push_cast; omega)
    have e : (gp : ℤ)+4*((⟨i.toNat/4, hs⟩ : Fin o.ng).val : ℤ)+((i.toNat%4 : ℕ) : ℤ) = (gp : ℤ)+i := by
      simp only; omega
    rw [e] at hd
    exact hr3 hd
  · obtain ⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩ := hvp s
    refine ⟨h1.congr fun i hi => hlow3 _ ?_, ⟨h3, h4, h2q3_dense_mono hr3 h5⟩,
      fun k cc => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      have := s.isLt
      omega
    · have hk := (o.slot (o.gs s) k).isLt
      have hc := cc.isLt
      have hlt : (o.slot (o.gs s) k).val*o.D.cols+cc.val < o.O.keys (o.gs s)*o.D.cols := by
        have : ((o.slot (o.gs s) k).val+1)*o.D.cols ≤ o.O.keys (o.gs s)*o.D.cols :=
          Nat.mul_le_mul_right _ hk
        nlinarith
      rw [hlow3 _ (by omega), h6 k cc]
      congr 1
      funext β
      exact (hcell s β cc).symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_scan`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The scan invariant after round `i` (of `n = s₁-s`). -/
def M11ScanI (σ : State) (r : Set ℤ) (s s₁ : ℕ) (i : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.mem = σ.mem ∧ r' = r ∧ (∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y) ∧
  (i < s₁-s → σ'.loc 40 = ((s+1+i : ℕ) : ℤ) ∧ σ'.loc 44 = 1) ∧
  (i = s₁-s → σ'.loc 40 = (s₁ : ℤ) ∧ σ'.loc 44 = 0)

set_option maxHeartbeats 2000000 in
theorem m11d_scan_done : stub_pi% @m11d_scan.stmt := by
  intro lim P d σ r ng grp s s₁ τ code dp hS g11 g12 g36 g37 g38 hsp hrec hs hs₁ hrun
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  unfold h2q3m11Scan
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.addN (H2q3s5.IPR.var g38) (H2q3s5.IPR.const (n := 1)
    (by omega)) (cS (s+1) (by omega))) (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 1) (by omega)) (by simp [Expr.cost])
    fun σ2 a2 o2 m2 => ?_
  have hW := H2QS.IEnds.whileSum (lim := lim) (P := P) (d := d) (σ := σ2) (r := r) (c := v 44 =' k 1)
    (s := (.ite (v 40 <' v 11)
      (.set 43 (M ((v 12 +' (k 5 *' v 40)) +' k 3)) ;;
        .ite (M (v 43) =' v 36)
          (.ite (M (v 43 +' k 1) =' v 37) (.set 40 (v 40 +' k 1)) (.set 44 (k 0)))
          (.set 44 (k 0)))
      (.set 44 (k 0))))
    (Q := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 40 = (s₁ : ℤ) ∧
      ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y)
    (M11ScanI σ r s s₁) (s₁-s) (fun _ => 40) ?_ ?_ ?_
  · refine (hW.mono ?_ (fun _ _ h => h))
    simp [Cond.cost, Expr.cost]
    omega
  · refine ⟨by rw [m2, m1], rfl, fun y h1 h2 h3 => by rw [o2 y h3, o1 y h1], fun _ => ⟨?_, ?_⟩,
      fun h => by omega⟩
    · rw [o2 40 (by decide), a1] <;> push_cast <;> omega
    · rw [a2]; rfl
  · rintro i σ' r' hi ⟨hm, hr, hl, hlt, -⟩
    subst r'
    obtain ⟨h40, h44⟩ := hlt hi
    have c44 := H2q3s5.ICR.eq (lim := lim) (r := r) (H2q3s5.IPR.var h44)
      (H2q3s5.IPR.const (n := 1) (by omega))
    refine ⟨c44.1, c44.2.1.mpr (by simp), c44.2.2, ?_⟩
    have l11 : σ'.loc 11 = (ng : ℤ) := by rw [hl 11 (by decide) (by decide) (by decide)]; exact g11
    have l12 : σ'.loc 12 = (grp : ℤ) := by rw [hl 12 (by decide) (by decide) (by decide)]; exact g12
    have l36 : σ'.loc 36 = τ := by rw [hl 36 (by decide) (by decide) (by decide)]; exact g36
    have l37 : σ'.loc 37 = code := by rw [hl 37 (by decide) (by decide) (by decide)]; exact g37
    set t := s+1+i with ht
    -- the stop: `44 := 0`
    have stop : ∀ σ0 : State, σ0 = σ' → (i+1 = s₁-s) →
        IEnds lim P d (.set 44 (k 0)) σ0 r 30 (M11ScanI σ r s s₁ (i+1)) := by
      rintro σ0 rfl hlast
      refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
        fun σ3 a3 o3 m3 => ⟨by rw [m3, hm], rfl, fun y h1 h2 h3 => by rw [o3 y h3]; exact hl y h1 h2 h3,
          fun h => by omega, fun _ => ⟨?_, by rw [a3]; rfl⟩⟩
      rw [o3 40 (by decide), h40]; congr 1; omega
    refine H2q3s5.IEnds.iteL (H2q3s5.ICR.lt (H2q3s5.IPR.var h40) (H2q3s5.IPR.var l11))
      (fun htn => ?_) (fun htn => ?_) (by simp [Cond.cost, Expr.cost])
    · have htn' : t < ng := by exact_mod_cast htn
      obtain ⟨r1, r2, r3, r4, r5⟩ := hrec t htn'
      have A := H2q3s5.IPR.addN (H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r) l12)
        (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega)) (H2q3s5.IPR.var h40)
          (cS _ (by omega))) (cS _ (by omega))) (H2q3s5.IPR.const (n := 3) (by omega))
          (cS _ (by omega))
      have Ld := H2q3s5.IPR.load (w := (dp t : ℤ)) A (by omega) (by rw [hm]; exact r1) r2
      refine H2q3s5.IEnds.setI Ld (by simp [Expr.cost]) fun σ3 a3 o3 m3 => ?_
      have L0 := H2q3s5.IPR.load (w := σ.mem (dp t)) (H2q3s5.IPR.var (lim := lim) (r := r) a3)
        (by omega) (by rw [m3, hm]) r4
      have L1 := H2q3s5.IPR.load (w := σ.mem (dp t+1)) (H2q3s5.IPR.addN (H2q3s5.IPR.var a3)
        (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by omega) (by rw [m3, hm]) r5
      have k36 : σ3.loc 36 = τ := by rw [o3 36 (by decide)]; exact l36
      have k37 : σ3.loc 37 = code := by rw [o3 37 (by decide)]; exact l37
      have hl3 : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
        rw [o3 y h2]; exact hl y h1 h2 h3
      have hiff := hrun t (by omega) htn'
      refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq L0 (H2q3s5.IPR.var k36)) (fun e0 => ?_)
        (fun e0 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
      · refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq L1 (H2q3s5.IPR.var k37)) (fun e1 => ?_)
          (fun e1 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
        · have hts : t < s₁ := hiff.mp ⟨e0, e1⟩
          have h40' : σ3.loc 40 = ((s+1+i : ℕ) : ℤ) := by rw [o3 40 (by decide)]; exact h40
          refine H2q3s5.IEnds.setL (H2q3s5.IPR.addN (H2q3s5.IPR.var h40')
            (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by simp [Expr.cost] <;> omega)
            fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h1]; exact hl3 y h1 h2 h3,
              fun h => ⟨by rw [a4]; push_cast; ring, by rw [o4 44 (by decide), o3 44 (by decide)]; exact h44⟩,
              fun h => ⟨by rw [a4]; congr 1; omega, by rw [o4 44 (by decide), o3 44 (by decide), h44]; omega⟩⟩
        · have hlast : i+1 = s₁-s := by
            by_contra hc
            exact e1 (hiff.mpr (by omega)).2
          refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
            fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h3]; exact hl3 y h1 h2 h3,
              fun h => by omega, fun _ => ⟨?_, by rw [a4]; rfl⟩⟩
          rw [o4 40 (by decide), o3 40 (by decide), h40]; congr 1; omega
      · have hlast : i+1 = s₁-s := by
          by_contra hc
          exact e0 (hiff.mpr (by omega)).1
        refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
          fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h3]; exact hl3 y h1 h2 h3,
            fun h => by omega, fun _ => ⟨?_, by rw [a4]; rfl⟩⟩
        rw [o4 40 (by decide), o3 40 (by decide), h40]; congr 1; omega
    · have hlast : i+1 = s₁-s := by
        have : ¬ t < ng := fun h => htn (by exact_mod_cast h)
        omega
      exact (stop σ' rfl hlast).mono (by simp [Cond.cost, Expr.cost]) (fun _ _ h => h)
  · rintro σ' r' ⟨hm, hr, hl, -, hend⟩
    subst r'
    obtain ⟨h40, h44⟩ := hend rfl
    have c44 := H2q3s5.ICR.eq (lim := lim) (r := r) (H2q3s5.IPR.var h44)
      (H2q3s5.IPR.const (n := 1) (by omega))
    exact ⟨c44.1, fun h => by have := c44.2.1.mp h; norm_num at this, c44.2.2, hm, rfl, h40, hl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_loops` (proved from `m11d_step`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem m11_st_upd {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j dc : ℕ} {σ : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r) (y : ℕ) (hy : y = 36 ∨ y = 37) (z : ℤ) :
    H2q3m11St o mem live j dc { σ with loc := Function.update σ.loc y z } r := by
  rcases hy with rfl | rfl <;> simpa [H2q3m11St, H2q3m11Regs, Function.update_apply] using h

theorem m11_st_eq {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j j' dc : ℕ} {σ : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r) (e : j = j') : H2q3m11St o mem live j' dc σ r :=
  e ▸ h

/-- The digits of `(nmax+1)^K` below `K` are those of `0`. -/
theorem m11_digits_NC (B K e : ℕ) (hB : 0 < B) (he : e < K) : B^K/B^e % B = 0/B^e % B := by
  rw [Nat.zero_div, Nat.zero_mod, Nat.pow_div he.le hB]
  obtain ⟨m, hm⟩ : ∃ m, K-e = m+1 := ⟨K-e-1, by omega⟩
  rw [hm, pow_succ, Nat.mul_mod_left]

theorem m11_st_NC {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j : ℕ} {σ : State}
    {r : Set ℤ} (hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (h : H2q3m11St o mem live j o.NC σ r) :
    H2q3m11St o mem live j 0 σ r := by
  obtain ⟨a, b, c, e, f1, f2, f3, f4, f5⟩ := h
  refine ⟨a, b, c, e, f1, f2, f3, fun e' he' => ?_, f5⟩
  obtain ⟨g1, g2⟩ := f4 e' he'
  refine ⟨?_, g2⟩
  rw [g1, hNC, m11_digits_NC (o.nmax+1) (o.F*(o.L+1)) e' (by omega) he']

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
# H2 / Q3, marg M11 `driver`: clock helpers (telescoping over keys, classes with records)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Telescoping over `(τ, code)`, `j = τ·NC+code`. -/
theorem m11t_tele (T NC : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, (f (τ.val*NC+code+1)-f (τ.val*NC+code)) =
      f (T*NC)-f 0 := by
  have e1 : ∀ τ : ℕ, ∑ code ∈ Finset.range NC, (f (τ*NC+code+1)-f (τ*NC+code)) =
      f ((τ+1)*NC)-f (τ*NC) := by
    intro τ
    have := Finset.sum_range_tsub (f := fun code => f (τ*NC+code))
      (fun a b h => hf (by omega)) NC
    simp only [add_zero] at this
    rw [show (τ+1)*NC = τ*NC+NC by ring]; exact this
  rw [Fin.sum_univ_eq_sum_range (fun τ => ∑ code ∈ Finset.range NC,
    (f (τ*NC+code+1)-f (τ*NC+code))) T]
  simp only [e1]
  have := Finset.sum_range_tsub (f := fun τ => f (τ*NC))
    (fun a b h => hf (Nat.mul_le_mul_right _ h)) T
  simp only [zero_mul] at this
  exact this

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem m11t_S_mono (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) : Monotone (h2q3m11S o mem) := by
  intro a b h
  unfold h2q3m11S h2q3m11Lo
  exact Finset.card_le_card fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega

theorem m11t_S_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) : h2q3m11S o mem j ≤ o.ng := by
  unfold h2q3m11S
  exact (Finset.card_le_univ _).trans (by simp)

/-- Prefix sums over records. -/
def m11tH (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (m : ℕ) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s.val < m), h s

theorem m11t_H_mono (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) : Monotone (m11tH o h) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega

theorem m11t_H_le (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (m : ℕ) : m11tH o h m ≤ ∑ s, h s :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem m11t_range (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => a ≤ s.val ∧ s.val < b), h s =
      m11tH o h b-m11tH o h a := by
  unfold m11tH
  have hsub : Finset.univ.filter (fun s : Fin o.ng => s.val < a) ⊆
      Finset.univ.filter (fun s : Fin o.ng => s.val < b) := fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
  have e : Finset.univ.filter (fun s : Fin o.ng => a ≤ s.val ∧ s.val < b) =
      Finset.univ.filter (fun s : Fin o.ng => s.val < b) \
        Finset.univ.filter (fun s : Fin o.ng => s.val < a) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
  have := Finset.sum_sdiff (f := h) hsub
  rw [e]; omega

variable {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {lim : Limits}

/-- A key with records decodes to a valid class, and `ClsOf` is injective on such codes. -/
theorem m11t_rec_cls (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC)
    (h : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)) :
    (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code := by
  obtain ⟨-, hLo, -, hdec⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hlt : h2q3m11S o mem (τ.val*o.NC+code) < o.ng :=
    lt_of_lt_of_le h (m11t_S_le o mem _)
  set s : Fin o.ng := ⟨_, hlt⟩
  have h1 : s ∈ h2q3m11Lo o mem (τ.val*o.NC+code+1) := (hLo _ s).mpr h
  have h2 : s ∉ h2q3m11Lo o mem (τ.val*o.NC+code) := fun hm => by
    have := (hLo _ s).mp hm; simp [s] at this
  simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hdec τ code s hc (by omega)

open Classical in
/-- The class terms of the keys with records are at most the sum over valid classes. -/
theorem m11t_cls_sum (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (g : (o.G.fam τ).Cls → ℕ) :
    ∑ code ∈ Finset.range o.NC,
        (if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) then
          g (h2Q3ClsOf (o.G.fam τ) code) else 0) ≤
      ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c), g c := by
  rw [← Finset.sum_filter]
  set A := (Finset.range o.NC).filter fun code =>
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
  have hA : ∀ code ∈ A, (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code := fun code hc => by
    simp only [A, Finset.mem_filter, Finset.mem_range] at hc
    exact m11t_rec_cls o mem live hE τ code hc.1 hc.2
  rw [← Finset.sum_image (f := g) (s := A) (g := h2Q3ClsOf (o.G.fam τ)) (fun a ha b hb e => by
    rw [← (hA a ha).2, ← (hA b hb).2, e])]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨code, hcode, rfl⟩ := Finset.mem_image.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hA code hcode).1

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
# H2 / Q3, marg M11 `driver`: the clock of one class code (pointwise bound of `StepT`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The per-`τ` unit work: `ctx` and `SUW` of every unit. -/
def m11tW (o : H2Q3MObj C x hp) (τ : Fin o.T) : ℕ :=
  ∑ f, (h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f))

/-- The record weights of the run clocks. -/
def m11tRw (o : H2Q3MObj C x hp) (s : Fin o.ng) : ℕ := (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1

theorem m11t_step_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) :
    h2q3m11StepT o mem c7a c10 τ code+10 ≤
      40*h2q3m11K o+70+(c7a+c10+200)*(2*m11tW o τ+o.F+2)+
      50*(h2q3m11S o mem (τ.val*o.NC+code+1)-h2q3m11S o mem (τ.val*o.NC+code))+
      c10*(o.L+2)^3*(o.D.tags*o.D.cols)*
        (if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0)+
      c10*(m11tH o (m11tRw o) (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (m11tRw o) (h2q3m11S o mem (τ.val*o.NC+code))) := by
  unfold h2q3m11StepT m11tRw
  split_ifs with hr
  · unfold h2q3m11MatchT h2q3m11RunB
    rw [m11t_range o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) _ _ hr.le]
    set CC := c7a+c10+200
    set W := m11tW o τ
    have hsu : ∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ W :=
      Finset.sum_le_sum fun f _ => Nat.le_add_left _ _
    have a1 : ∑ f, (c7a*h2q3m11CtxC o τ f+40) ≤ CC*W+CC*o.F := by
      calc ∑ f, (c7a*h2q3m11CtxC o τ f+40)
          ≤ ∑ f : Fin o.F, (CC*(h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f))+CC) :=
            Finset.sum_le_sum fun f _ => by
              have : c7a*h2q3m11CtxC o τ f ≤
                  CC*(h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f)) :=
                Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
              omega
        _ = CC*W+CC*o.F := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [W, m11tW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    have a3 : c10*∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ CC*W := Nat.mul_le_mul (by omega) hsu
    have e2 : CC*(2*W+o.F+2) = CC*W+CC*W+CC*o.F+2*CC := by ring
    have e3 : c10*((o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)*
        (o.D.tags*o.D.cols)+
        (m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code)))+1+∑ f, h2Q3SUW ((o.G.fam τ).U f)) =
        c10*(o.L+2)^3*(o.D.tags*o.D.cols)*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)+
        c10*(m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code)))+c10+
        c10*∑ f, h2Q3SUW ((o.G.fam τ).U f) := by ring
    rw [e3, e2]
    have : c10 ≤ CC := by omega
    omega
  · omega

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
# H2 / Q3, marg M11 `driver`: the sums of the two loops
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11t_split {T NC : ℕ} (a : ℕ) (b : Fin T → ℕ) (e d g : Fin T → ℕ → ℕ) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, (a+b τ+e τ code+d τ code+g τ code) =
      T*NC*a+NC*∑ τ, b τ+∑ τ, ∑ code ∈ Finset.range NC, e τ code+
        ∑ τ, ∑ code ∈ Finset.range NC, d τ code+∑ τ, ∑ code ∈ Finset.range NC, g τ code := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem m11t_tele_mul (T NC k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, k*(f (τ.val*NC+code+1)-f (τ.val*NC+code)) =
      k*(f (T*NC)-f 0) := by
  simp only [← Finset.mul_sum]
  rw [m11t_tele T NC f hf]

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {lim : Limits}

open Classical in
/-- The two loops, in the atoms of the fill work. -/
theorem m11t_loop_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (c7a c10 : ℕ) :
    h2q3m11LoopT o mem c7a c10 ≤
      o.T*o.NC*(40*h2q3m11K o+70)+
      o.NC*((c7a+c10+200)*(2*∑ τ, m11tW o τ+o.T*(o.F+2)))+50*o.ng+
      c10*((o.L+2)^3*(o.D.tags*o.D.cols))*
        (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c)+
      c10*((o.F+1)*(∑ g, o.O.keys g)*o.D.cols+o.ng)+20*o.T+20 := by
  have hinj : Function.Injective o.gs := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
    exact hR.1
  have hk := m11d_keys_le o hinj
  set S := h2q3m11S o mem
  set H := m11tH o (m11tRw o)
  have hSm : Monotone S := m11t_S_mono o mem
  have hHm : Monotone (fun j => H (S j)) := (m11t_H_mono o _).comp hSm
  set CC := c7a+c10+200
  -- the step bound, summed
  have h1 : h2q3m11LoopT o mem c7a c10 ≤ ∑ τ : Fin o.T, (∑ code ∈ Finset.range o.NC,
      (40*h2q3m11K o+70+CC*(2*m11tW o τ+o.F+2)+50*(S (τ.val*o.NC+code+1)-S (τ.val*o.NC+code))+
        c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0)+
        c10*(H (S (τ.val*o.NC+code+1))-H (S (τ.val*o.NC+code))))+20)+20 := by
    unfold h2q3m11LoopT
    exact Nat.add_le_add_right (Finset.sum_le_sum fun τ _ => Nat.add_le_add_right
      (Finset.sum_le_sum fun code _ => m11t_step_le o mem c7a c10 τ code) _) _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  rw [m11t_split (40*h2q3m11K o+70) (fun τ => CC*(2*m11tW o τ+o.F+2))
    (fun τ code => 50*(S (τ.val*o.NC+code+1)-S (τ.val*o.NC+code)))
    (fun τ code => c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0))
    (fun τ code => c10*(H (S (τ.val*o.NC+code+1))-H (S (τ.val*o.NC+code))))] at h1
  rw [m11t_tele_mul _ _ 50 S hSm, m11t_tele_mul _ _ c10 (fun j => H (S j)) hHm] at h1
  -- the pieces
  have e2 : ∑ τ : Fin o.T, CC*(2*m11tW o τ+o.F+2) = CC*(2*∑ τ, m11tW o τ+o.T*(o.F+2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have e3 : 50*(S (o.T*o.NC)-S 0) ≤ 50*o.ng :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (m11t_S_le o mem _))
  have e4 : ∑ τ : Fin o.T, ∑ code ∈ Finset.range o.NC,
      c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0) ≤
      c10*((o.L+2)^3*(o.D.tags*o.D.cols))*∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c := by
    simp only [← Finset.mul_sum]
    rw [show c10*((o.L+2)^3*(o.D.tags*o.D.cols)) = c10*(o.L+2)^3*(o.D.tags*o.D.cols) by ring]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun τ _ =>
      m11t_cls_sum o mem live hE τ (h2Q3MClassW C o.G o.sel o.smp τ))
  have e5 : c10*(H (S (o.T*o.NC))-H (S 0)) ≤ c10*((o.F+1)*(∑ g, o.O.keys g)*o.D.cols+o.ng) := by
    refine Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ((m11t_H_le o _ _).trans ?_))
    have : ∑ s, m11tRw o s = (o.F+1)*∑ s, o.O.keys (o.gs s)*o.D.cols+o.ng := by
      simp only [m11tRw, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc]
    rw [this, mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
  rw [e2] at h1
  omega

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
# H2 / Q3, marg M11 `driver`: leaf `m11d_time`

`LoadT+SumT+LoopT ≤ c·(FillWork+1)` with `c = c1+3(c7a+c10+200)+1000`: the per-code bound
(`TimeB`) summed over `(τ, code)` (`TimeC`): the records telescope, the classes with records are
distinct valid classes, and the unit work `Σ_f (ctx+SUW)` is paid once per code (`SmpWork`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

open Classical in
theorem m11d_time_done : stub_pi% @m11d_time.stmt := by
  intro C Q Nb Mn ε ps c1 c7a c10
  refine ⟨c1+3*(c7a+c10+200)+1000, fun lim x _ hp o mem live hE hT => ?_⟩
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hloop := m11t_loop_le o mem live hE c7a c10
  -- the unit work is the samples work
  have hSW : o.NC*∑ τ, m11tW o τ ≤ h2Q3SmpWork o.G o.NC := by
    unfold h2Q3SmpWork
    refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
    congr 1
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [h2q3m11CtxC, (o.G.fam τ).hL f]
  have hMW : h2Q3MargWork C o.G o.sel o.smp o.O =
      (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c)*(o.D.tags*o.D.cols)+
        (o.F+1)*(∑ g, o.O.keys g)*o.D.cols := rfl
  have hFW : h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC =
      (o.L+2)^3*h2Q3MargWork C o.G o.sel o.smp o.O+o.ng+o.T*o.NC*(h2q3m11K o+1)+
        o.T*(h2QSites x hp+o.F+1)+1+h2Q3SmpWork o.G o.NC := rfl
  unfold h2q3m11LoadT h2q3m11SumT
  rw [hMW] at hFW
  generalize h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC = FW at hFW ⊢
  generalize h2q3m11LoopT o mem c7a c10 = LT at hloop ⊢
  generalize h2Q3SmpWork o.G o.NC = SW at hSW hFW
  generalize ∑ τ, m11tW o τ = W at hSW hloop
  generalize (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
      h2Q3MClassW C o.G o.sel o.smp τ c) = M1 at hloop hFW
  generalize (o.F+1)*(∑ g, o.O.keys g)*o.D.cols = KC at hloop hFW
  generalize o.D.tags*o.D.cols = tc at hloop hFW
  have hK : o.F ≤ h2q3m11K o := Nat.le_mul_of_pos_right _ (by omega)
  generalize h2q3m11K o = K at hK hloop hFW ⊢
  have hPL : 1 ≤ (o.L+2)^3 := Nat.one_le_pow _ _ (by omega)
  generalize (o.L+2)^3 = PL at hPL hloop hFW
  generalize h2QSites x hp = st at hFW ⊢
  generalize hCCe : c7a+c10+200 = CC at hloop ⊢
  have hCC : c10 ≤ CC := by omega
  -- pieces
  have hTN : o.T ≤ o.T*o.NC := Nat.le_mul_of_pos_right _ hNC1
  have hTNK : o.T*o.NC ≤ o.T*o.NC*(K+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hKK : K+1 ≤ o.T*o.NC*(K+1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hT hNC1)
  have ha : c1*(o.T*(st+o.F+1)+1) ≤ c1*FW := Nat.mul_le_mul_left _ (by omega)
  have hb : o.NC*(CC*(2*W+o.T*(o.F+2))) ≤ CC*(2*FW) := by
    rw [show o.NC*(CC*(2*W+o.T*(o.F+2))) = CC*(2*(o.NC*W)+o.T*o.NC*(o.F+2)) by ring]
    have : o.T*o.NC*(o.F+2) ≤ o.T*o.NC*(K+1)*2 := by
      rw [mul_assoc (o.T*o.NC)]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : c10*(PL*tc)*M1+c10*(KC+o.ng) ≤ CC*FW := by
    have : PL*tc*M1+KC ≤ PL*(M1*tc+KC) := by
      have : KC ≤ PL*KC := Nat.le_mul_of_pos_left _ hPL
      nlinarith
    calc c10*(PL*tc)*M1+c10*(KC+o.ng) = c10*(PL*tc*M1+KC+o.ng) := by ring
      _ ≤ CC*FW := Nat.mul_le_mul hCC (by omega)
  have hd : o.T*o.NC*(40*K+70) ≤ 70*(o.T*o.NC*(K+1)) := by
    rw [show 70*(o.T*o.NC*(K+1)) = o.T*o.NC*(70*K+70) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [show (c1+3*CC+1000)*(FW+1) = c1*FW+CC*(2*FW)+CC*FW+1000*FW+(c1+3*CC+1000) by ring]
  omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_load` (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_load_done : stub_pi% @m11d_load.stmt := by
  intro C Q Nb Mn ε ps A P c1 lim d x _ hp o mem live σ s T Qd hG hH hd hTp g1 g2 gm hT hk
  have hlay := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hTp).1
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  have hE0 := hE
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpol, -⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hgseg, hd7, hf7, hLn', -⟩ := hGM
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, -⟩ := hpol
  have hL : L = o.L := by
    have := (hLn ⟨0, hTp⟩).1; have := (hLn' ⟨0, hTp⟩).1; omega
  have hN : nmax = o.nmax := by
    have := (hLn ⟨0, hTp⟩).2; have := (hLn' ⟨0, hTp⟩).2; omega
  subst hL hN
  have c1' : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5a : mem (ra+4) = (o.D.cols : ℤ) := by simpa using hsegA 4 (by simp)
  have c7 : mem (o.r₀+7) = (o.ng : ℤ) := by simpa using hseg0 7 (by simp)
  have c8 : mem (o.r₀+8) = (o.grp : ℤ) := by simpa using hseg0 8 (by simp)
  have c13 : mem (o.r₀+5) = (o.pol : ℤ) := by simpa using hseg0 5 (by simp)
  have c15 : mem o.pol = (o.NC : ℤ) := by simpa using hsegP 0 (by simp)
  have g0 : mem geo = (o.F : ℤ) := by simpa using hgseg 0 (by simp)
  have g1' : mem (geo+1) = (o.T : ℤ) := by simpa using hgseg 1 (by simp)
  have g2' : mem (geo+2) = (o.L : ℤ) := by simpa using hgseg 2 (by simp)
  have g3' : mem (geo+3) = (o.nmax : ℤ) := by simpa using hgseg 3 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d5 := m2_dense_mem hd11 (i := 5) (by norm_num)
  have d7 := m2_dense_mem hd11 (i := 7) (by norm_num)
  have d8 := m2_dense_mem hd11 (i := 8) (by norm_num)
  have h1 := m2_dense_mem hdr4 (i := 1) (by norm_num)
  have h3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have a4 := m2_dense_mem hdA (i := 4) (by norm_num)
  have e0 := m2_dense_mem hd7 (i := 0) (by norm_num)
  have e1 := m2_dense_mem hd7 (i := 1) (by norm_num)
  have e2 := m2_dense_mem hd7 (i := 2) (by norm_num)
  have e3 := m2_dense_mem hd7 (i := 3) (by norm_num)
  have p0 := m2_dense_mem hdP (i := 0) (by norm_num)
  simp only [add_zero] at e0 p0
  have hsp := hS.space_le
  have hw := hS.const_le
  have hW : h2q3m11W o = o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*h2Q3SCtxW o.L+
      ∑ s, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG h2q3m11K; ring
  have hC : o.F*h2Q3SCtxW o.L = o.F*(o.L*3+14) := by unfold h2Q3SCtxW; ring
  have hK : o.F*o.L+o.F = o.F*(o.L+1) := by ring
  have hDG : h2q3m11DG o = o.fr₀+10+o.T*o.F := rfl
  have hK' : h2q3m11K o = o.F*(o.L+1) := rfl
  have hGp : h2q3m11Gp o = h2q3m11DG o + h2q3m11K o := rfl
  have hUs : h2q3m11Us o = h2q3m11Gp o + 4*o.ng := rfl
  have hA0 : h2q3m11A0 o = h2q3m11Us o + o.F*h2Q3SCtxW o.L := rfl
  have hFC : (o.T*o.F : ℕ) ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hSp : o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*(o.L*3+14) ≤ lim.space := by omega
  have hT3 : 300 ≤ T := by unfold h2q3m11LoadT at hT; omega
  have hA0le : h2q3m11Us o + o.F*(o.L*3+14) ≤ lim.space := by rw [hUs, hGp, hDG, hK']; omega
  have hLe : o.L*3+14 ≤ o.F*(o.L*3+14) := Nat.le_mul_of_pos_left _ hF0
  have hLeZ : (o.L:ℤ)*3+14 ≤ (o.F:ℤ)*((o.L:ℤ)*3+14) := by exact_mod_cast hLe
  have hFZ : (o.F:ℤ)*((o.L:ℤ)*3+14) ≤ lim.word := by
    have : ((o.F*(o.L*3+14) : ℕ):ℤ) ≤ lim.word := by omega
    exact_mod_cast this
  have hUZ : (h2q3m11Us o : ℤ) + (o.F:ℤ)*((o.L:ℤ)*3+14) ≤ lim.word := by
    have : ((h2q3m11Us o + o.F*(o.L*3+14) : ℕ):ℤ) ≤ lim.word := by omega
    exact_mod_cast this
  have hr0 : o.r₀+11 ≤ o.fr₀ := hf11
  refine IEnds.seq 250 (Q₁ := fun σ1 r1 => σ1.mem = mem ∧ r1 = live ∧ H2q3m11Regs o σ1) ?_
    (fun σ1 r1 hQ => ?_) (by omega)
  · rw [← gm] at c1' c2 c4 c5a c7 c8 c13 c15 g0 g1' g2' g3'
    unfold h2q3m11Load
    refine IEnds.ngkSetV (o.rd : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c1')
      (by ngk_side [g1]) (by ngk_side [g1, d1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := o.rd) (by simp [Function.update_apply, g1])]; exact c2)
      (by ngk_side [g1]) (by ngk_side [g1, h1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := o.rd) (by simp [Function.update_apply, g1])]; exact c4)
      (by ngk_side [g1]) (by ngk_side [g1, h3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.pol : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c13)
      (by ngk_side [g1]) (by ngk_side [g1, d5]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.F : ℤ) (by rw [ngk_ldval0 (x := 5) (A := geo) (by simp [Function.update_apply, g1])]; exact g0)
      (by ngk_side [g1]) (by ngk_side [g1, e0]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g1')
      (by ngk_side [g1]) (by ngk_side [g1, e1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g2')
      (by ngk_side [g1]) (by ngk_side [g1, e2]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g3')
      (by ngk_side [g1]) (by ngk_side [g1, e3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.NC : ℤ) (by rw [ngk_ldval0 (x := 6) (A := o.pol) (by simp [Function.update_apply, g1])]; exact c15)
      (by ngk_side [g1]) (by ngk_side [g1, p0]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.ng : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c7)
      (by ngk_side [g1]) (by ngk_side [g1, d7]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.grp : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c8)
      (by ngk_side [g1]) (by ngk_side [g1, d8]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.D.cols : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply, g1])]; exact c5a)
      (by ngk_side [g1]) (by ngk_side [g1, a4]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11DG o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, g2, hDG])
      (by ngk_side [g2]) (by ngk_side [g2]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11K o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hK']; ring)
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11Gp o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hGp, hDG, hK'])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11Us o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hUs, hGp, hDG, hK'])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetLV (h2q3m11A0 o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hA0, hUs, hGp, hDG, hK', hC])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine ⟨by simpa using gm, rfl, ?_⟩
    simp [H2q3m11Regs, Function.update_apply, g1, g2]
  · obtain ⟨hm1, hr1, hR⟩ := hQ
    rw [hr1]
    have hR' := hR
    obtain ⟨q1, q2, q7, q8, q9, q10, q11, q12, q13, q15, q16, q17, q18, q21, q35⟩ := hR'
    have hglob := hG lim (d+1) o mem live o.fr₀ hE0 hS (by omega) le_rfl (by omega)
    have hLT : h2q3m11LoadT o c1 = 300+c1*(o.T*(h2QSites x hp+o.F+1)+1) := rfl
    rw [hLT] at hT hk
    generalize c1*(o.T*(h2QSites x hp+o.F+1)+1) = XX at hglob hT hk ⊢
    refine IEnds.callVP2b (regs := [1, 2]) (vals := [(o.r₀ : ℤ), (o.fr₀ : ℤ)]) (by rw [hm1]; exact hglob)
      (by simp [q1, q2]) ?_ (by omega) (by simp; omega) ?_
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rw [abs_of_nonneg (by positivity)] <;> omega
    · intro ret μ' r' hRR σ' h29 hy hmem
      obtain ⟨hso, hsub, hgl⟩ := hRR
      refine (hk σ' r' ?_ hsub ?_ ?_).mono (by simp; omega) (fun _ _ h => h)
      · have e : ∀ i, i ≠ 29 → σ'.loc i = σ1.loc i := fun i hi => hy i hi
        exact ⟨by rw [e 1 (by decide)]; exact q1, by rw [e 2 (by decide)]; exact q2,
          by rw [e 7 (by decide)]; exact q7, by rw [e 8 (by decide)]; exact q8,
          by rw [e 9 (by decide)]; exact q9, by rw [e 10 (by decide)]; exact q10,
          by rw [e 11 (by decide)]; exact q11, by rw [e 12 (by decide)]; exact q12,
          by rw [e 13 (by decide)]; exact q13, by rw [e 15 (by decide)]; exact q15,
          by rw [e 16 (by decide)]; exact q16, by rw [e 17 (by decide)]; exact q17,
          by rw [e 18 (by decide)]; exact q18, by rw [e 21 (by decide)]; exact q21,
          by rw [e 35 (by decide)]; exact q35⟩
      · intro y hy
        have hy' : y < o.fr₀ ∨ o.fr₀ + (10 + o.T*o.F) ≤ y := by
          rcases hy with h | h
          · exact Or.inl h
          · right; have : h2q3m11DG o = o.fr₀ + 10 + o.T*o.F := rfl; omega
        rw [hmem]; exact hso y hy'
      · rw [hmem]
        simpa [h2q3m11DG, Nat.add_assoc] using hgl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: `m11d_sum`, the first loop (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The invariant of the sum loop after `j` rounds. -/
def M11sInv1 (σ : State) (r : Set ℤ) (kt : ℕ → ℕ) (cols : ℕ) (j : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 22 = ((∑ t ∈ Finset.range j, kt t*cols : ℕ) : ℤ) ∧
    ∀ y, y ≠ 22 → y ≠ 28 → y ≠ 43 → σ'.loc y = σ.loc y

theorem m11s_loop1 {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim) (σ : State) (r : Set ℤ)
    (ng grp cols : ℕ) (kt : ℕ → ℕ) (g11 : σ.loc 11 = (ng : ℤ)) (g12 : σ.loc 12 = (grp : ℤ))
    (g13 : σ.loc 13 = (cols : ℤ)) (g22 : σ.loc 22 = 0) (hsp : grp+5*ng ≤ lim.space)
    (hrec : ∀ t < ng, σ.mem (grp+5*t+2) = (kt t : ℤ) ∧ ((grp+5*t+2 : ℕ) : ℤ) ∈ r)
    (htot : ∑ t ∈ Finset.range ng, kt t*cols ≤ lim.space) :
    IEnds lim P d (Stmt.for 28 (v 11) (.set 43 (M ((v 12 +' (k 5 *' v 28)) +' k 2)) ;;
      .set 22 (v 22 +' (v 43 *' v 13)))) σ r (40*ng+10)
      (fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 22 = ((∑ t ∈ Finset.range ng, kt t*cols : ℕ) : ℤ) ∧
        ∀ y, y ≠ 22 → y ≠ 28 → y ≠ 43 → σ'.loc y = σ.loc y) := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hpre : ∀ j, j ≤ ng → ∑ t ∈ Finset.range j, kt t*cols ≤ lim.space := fun j hj =>
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) htot
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (M11sInv1 σ r kt cols) ng (fun _ => 30)
    ⟨by simp, rfl, by simp [Function.update_apply, g22], fun y h1 h2 h3 => by
      simp [Function.update_apply, h2]⟩ ?_ ?_ ?_ (cS ng (by omega)) ?_
  · rintro j σ1 r1 hj h28 ⟨hm, hr, h22, hl⟩
    subst hr
    have l11 : σ1.loc 11 = (ng : ℤ) := by rw [hl 11 (by decide) (by decide) (by decide)]; exact g11
    have l12 : σ1.loc 12 = (grp : ℤ) := by rw [hl 12 (by decide) (by decide) (by decide)]; exact g12
    have l13 : σ1.loc 13 = (cols : ℤ) := by rw [hl 13 (by decide) (by decide) (by decide)]; exact g13
    obtain ⟨r1', r2'⟩ := hrec j hj
    have A := H2q3s5.IPR.addN (H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l12)
      (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega)) (H2q3s5.IPR.var h28)
        (cS _ (by omega))) (cS _ (by omega))) (H2q3s5.IPR.const (n := 2) (by omega))
        (cS _ (by omega))
    have Ld := H2q3s5.IPR.load (w := (kt j : ℤ)) A (by omega) (by rw [hm]; exact r1') r2'
    refine H2q3s5.IEnds.setI Ld (by simp [Expr.cost]) fun σ2 a2 o2 m2 => ?_
    have l22 : σ2.loc 22 = ((∑ t ∈ Finset.range j, kt t*cols : ℕ) : ℤ) := by
      rw [o2 22 (by decide)]; exact h22
    have l13' : σ2.loc 13 = (cols : ℤ) := by rw [o2 13 (by decide)]; exact l13
    have hnx : ∑ t ∈ Finset.range j, kt t*cols + kt j*cols ≤ lim.space := by
      rw [← Finset.sum_range_succ]; exact hpre (j+1) (by omega)
    have kjc : kt j*cols ≤ lim.space := by omega
    have B := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l22)
      (H2q3s5.IPR.mulN (H2q3s5.IPR.var (lim := lim) (r := r1) a2) (H2q3s5.IPR.var (lim := lim) (r := r1) l13') (cS _ kjc)) (cS _ hnx)
    refine H2q3s5.IEnds.setL B (by simp [Expr.cost]) fun σ3 a3 o3 m3 => ?_
    refine ⟨by rw [o3 28 (by decide), o2 28 (by decide)]; exact h28, ?_⟩
    refine ⟨by simp [m3, m2, hm], rfl, ?_, fun y h1 h2 h3 => ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by decide), a3, Finset.sum_range_succ]
    · simp only [Function.update_apply]
      rw [if_neg h2, o3 y h1, o2 y h3]; exact hl y h1 h2 h3
  · rintro σ1 r1 h28 ⟨hm, hr, h22, hl⟩
    exact ⟨hm, hr, h22, hl⟩
  · rintro j σ1 r1 hj h28 ⟨hm, hr, h22, hl⟩
    refine ⟨trivial, ?_, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    simp [Expr.val, hl 11 (by decide) (by decide) (by decide), g11]
  · simp only [Expr.cost]
    simp
    omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: `m11d_sum`, the digit-zeroing loop (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The invariant of the zeroing loop after `j` rounds. -/
def M11sInv2 (σ : State) (r : Set ℤ) (dg : ℕ) (j : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  (∀ y, (y < dg ∨ dg+j ≤ y) → σ'.mem y = σ.mem y) ∧
  (∀ e < j, σ'.mem (dg+e) = 0 ∧ ((dg+e : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧
  ∀ y, y ≠ 28 → σ'.loc y = σ.loc y

theorem m11s_loop2 {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim) (σ : State) (r : Set ℤ)
    (dg K : ℕ) (g21 : σ.loc 21 = (dg : ℤ)) (g35 : σ.loc 35 = (K : ℤ)) (hsp : dg+K ≤ lim.space) :
    IEnds lim P d (Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0))) σ r (40*K+10)
      (fun σ' r' => (∀ y, (y < dg ∨ dg+K ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ e < K, σ'.mem (dg+e) = 0 ∧ ((dg+e : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧
        ∀ y, y ≠ 28 → σ'.loc y = σ.loc y) := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (M11sInv2 σ r dg) K (fun _ => 30)
    ⟨fun y _ => rfl, fun e he => by omega, fun _ h => h, fun y h1 => by
      simp [Function.update_apply, h1]⟩ ?_ ?_ ?_ (cS K (by omega)) ?_
  · rintro j σ1 r1 hj h28 ⟨hm, hz, hr, hl⟩
    have l21 : σ1.loc 21 = (dg : ℤ) := by rw [hl 21 (by decide)]; exact g21
    have A := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l21)
      (H2q3s5.IPR.var (lim := lim) (r := r1) h28) (cS _ (by omega))
    refine H2q3s5.IEnds.storeL (b := dg+j) A (H2q3s5.IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ2 e2 a2 o2 => ?_
    refine ⟨by rw [e2]; exact h28, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only []
      rw [o2 y (by omega), hm y (by omega)]
    · intro e he
      simp only [e2]
      by_cases hej : e = j
      · subst hej
        exact ⟨by simpa using a2, Set.mem_insert _ _⟩
      · have : e < j := by omega
        obtain ⟨z1, z2⟩ := hz e this
        exact ⟨by rw [o2 _ (by omega)]; exact z1, Set.mem_insert_of_mem _ z2⟩
    · exact hr.trans (Set.subset_insert _ _)
    · intro y hy
      simp only [Function.update_apply, e2]
      rw [if_neg hy]; exact hl y hy
  · rintro σ1 r1 h28 ⟨hm, hz, hr, hl⟩
    exact ⟨fun y hy => hm y hy, hz, hr, hl⟩
  · rintro j σ1 r1 hj h28 ⟨hm, hz, hr, hl⟩
    refine ⟨trivial, ?_, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    simp [Expr.val, hl 35 (by decide), g35]
  · simp only [Expr.cost]
    simp
    omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_sum` (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11s_sum_range {n : ℕ} (f : Fin n → ℕ) (c : ℕ) :
    ∑ t ∈ Finset.range n, (fun t => if h : t < n then f ⟨t, h⟩ else 0) t * c = ∑ s, f s * c := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (fun t => if h : t < n then f ⟨t, h⟩ else 0) t * c)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [s.isLt]

set_option maxHeartbeats 4000000 in
theorem m11d_sum_done : stub_pi% @m11d_sum.stmt := by
  intro C Q Nb Mn ε ps lim P d x _ hp o mem live σ r hH hTp hReg hlr hlow hGl
  have hlay := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hTp).1
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨-, -, hf11, hbase, -, -, -, -, hR, -⟩ := hrec
  obtain ⟨hinj, hgrp, hgrpd, -, -, -, -, hrecs, -⟩ := hR
  obtain ⟨q1, q2, q7, q8, q9, q10, q11, q12, q13, q15, q16, q17, q18, q21, q35⟩ := hReg
  have hsp := hS.space_le
  have hw := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hW : h2q3m11W o = h2q3m11A0 o + ∑ s, o.O.keys (o.gs s)*o.D.cols := rfl
  have hA0 : h2q3m11A0 o = h2q3m11Us o + o.F*h2Q3SCtxW o.L := rfl
  have hUs : h2q3m11Us o = h2q3m11Gp o + 4*o.ng := rfl
  have hGp : h2q3m11Gp o = h2q3m11DG o + h2q3m11K o := rfl
  have hWs : h2q3m11W o ≤ lim.space := by omega
  set kt : ℕ → ℕ := fun t => if h : t < o.ng then o.O.keys (o.gs ⟨t, h⟩) else 0 with hkt
  have hSig : ∑ t ∈ Finset.range o.ng, kt t*o.D.cols = ∑ s, o.O.keys (o.gs s)*o.D.cols :=
    m11s_sum_range (fun s => o.O.keys (o.gs s)) o.D.cols
  have hrk : ∀ t < o.ng, σ.mem (o.grp+5*t+2) = (kt t : ℤ) ∧ ((o.grp+5*t+2 : ℕ) : ℤ) ∈ r := by
    intro t ht
    obtain ⟨hseg, -⟩ := hrecs ⟨t, ht⟩
    have e : mem (o.grp+5*t+2) = (o.O.keys (o.gs ⟨t, ht⟩) : ℤ) := by simpa using hseg 2 (by simp)
    have d2 := m2_dense_mem hgrpd (i := 5*t+2) (by show 5*t+2 < 5*o.ng; clear * - ht; omega)
    refine ⟨?_, hlr (by simpa [add_assoc] using d2)⟩
    rw [hlow (o.grp+5*t+2) (by omega), e]; simp [hkt, ht]
  have hsp1 : o.grp+5*o.ng ≤ lim.space := by omega
  have htot : ∑ t ∈ Finset.range o.ng, kt t*o.D.cols ≤ lim.space := by rw [hSig]; omega
  have hdgK : h2q3m11DG o+h2q3m11K o ≤ lim.space := by omega
  have hT : h2q3m11SumT o = 40*o.ng+40*h2q3m11K o+60 := rfl
  unfold h2q3m11Sum
  rw [hT]
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 m1 => ?_
  have p11 : σ1.loc 11 = (o.ng : ℤ) := by rw [o1 11 (by decide)]; exact q11
  have p12 : σ1.loc 12 = (o.grp : ℤ) := by rw [o1 12 (by decide)]; exact q12
  have p13 : σ1.loc 13 = (o.D.cols : ℤ) := by rw [o1 13 (by decide)]; exact q13
  refine IEnds.seq (40*o.ng+10) (m11s_loop1 hS σ1 r o.ng o.grp o.D.cols kt p11 p12 p13 (by simpa using a1)
    hsp1 (fun t ht => by rw [m1]; exact hrk t ht) htot) (fun σ2 r2 hq => ?_) (by simp [Expr.cost] <;> omega)
  obtain ⟨hm2, hr2, h22, hl2⟩ := hq
  subst hr2
  have p18 : σ2.loc 18 = (h2q3m11A0 o : ℤ) := by rw [hl2 18 (by decide) (by decide) (by decide), o1 18 (by decide)]; exact q18
  have hWw : ((h2q3m11A0 o + ∑ t ∈ Finset.range o.ng, kt t*o.D.cols : ℕ) : ℤ) ≤ lim.word := by
    rw [hSig, ← hW]; exact cS _ hWs
  have B := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r2) p18)
    (H2q3s5.IPR.var (lim := lim) (r := r2) h22) hWw
  refine H2q3s5.IEnds.setI B (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 m3 => ?_
  have p21 : σ3.loc 21 = (h2q3m11DG o : ℤ) := by
    rw [o3 21 (by decide), hl2 21 (by decide) (by decide) (by decide), o1 21 (by decide)]; exact q21
  have p35 : σ3.loc 35 = (h2q3m11K o : ℤ) := by
    rw [o3 35 (by decide), hl2 35 (by decide) (by decide) (by decide), o1 35 (by decide)]; exact q35
  refine IEnds.seq (40*h2q3m11K o+10) (m11s_loop2 hS σ3 r2 (h2q3m11DG o) (h2q3m11K o) p21 p35 hdgK)
    (fun σ4 r4 hq => ?_) (by simp [Expr.cost] <;> omega)
  obtain ⟨hm4, hz4, hr4, hl4⟩ := hq
  have p18' : σ4.loc 18 = (h2q3m11A0 o : ℤ) := by
    rw [hl4 18 (by decide), o3 18 (by decide)]; exact p18
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
    fun σ5 a5 o5 m5 => ?_
  have p18'' : σ5.loc 18 = (h2q3m11A0 o : ℤ) := by rw [o5 18 (by decide)]; exact p18'
  refine H2q3s5.IEnds.setL (H2q3s5.IPR.var (lim := lim) (r := r4) p18'') (by simp [Expr.cost] <;> omega)
    fun σ6 a6 o6 m6 => ?_
  have e6 : ∀ y, y ≠ 19 → y ≠ 22 → y ≠ 28 → y ≠ 38 → y ≠ 39 → y ≠ 43 → σ6.loc y = σ.loc y := by
    intro y h19 h22' h28 h38 h39 h43
    rw [o6 y h39, o5 y h38, hl4 y h28, o3 y h19, hl2 y h22' h28 h43, o1 y h22']
  have mm : ∀ y, y < h2q3m11DG o → σ6.mem y = σ.mem y := by
    intro y hy
    rw [m6, m5, hm4 y (Or.inl hy), m3, hm2, m1]
  have hfrDG : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  refine ⟨⟨by rw [e6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q1,
    by rw [e6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q2,
    by rw [e6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q7,
    by rw [e6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q8,
    by rw [e6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q9,
    by rw [e6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q10,
    by rw [e6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q11,
    by rw [e6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q12,
    by rw [e6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q13,
    by rw [e6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q15,
    by rw [e6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q16,
    by rw [e6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q17,
    by rw [e6 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q18,
    by rw [e6 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q21,
    by rw [e6 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q35⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [o6 19 (by decide), o5 19 (by decide), hl4 19 (by decide), a3, hW, hSig]
  · rw [o6 38 (by decide), a5]
    simp [h2q3m11S, h2q3m11Lo]
  · rw [a6]
    simp [h2q3m11Tot, h2q3m11Lo]
  · refine ⟨fun y hy => ?_, hlr.trans hr4, ?_, fun e he => ?_, ⟨fun _ => 0, fun s hs => ?_⟩⟩
    · rw [mm y (by omega), hlow y hy]
    · exact h2q3s7c_globAt_frame C hGl mm hr4 le_rfl
    · obtain ⟨z1, z2⟩ := hz4 e he
      refine ⟨?_, z2⟩
      rw [m6, m5, z1]; simp
    · simp [h2q3m11Lo] at hs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `Seg` algebra and the row words of a catalog level
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_seg_append {μ : ℕ → ℤ} {a : ℕ} {l1 l2 : List ℤ} :
    Seg μ a (l1 ++ l2) ↔ Seg μ a l1 ∧ Seg μ (a+l1.length) l2 := by
  unfold Seg
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left]
    · have := h (l1.length+i) (by simp; omega)
      rw [show a+(l1.length+i) = a+l1.length+i by ring] at this
      rw [this, List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hl : i < l1.length
    · rw [List.getElem_append_left hl]; exact h1 i hl
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i-l1.length) (by simp at hi; omega)
      rw [show a+l1.length+(i-l1.length) = a+i by omega] at this
      exact this

theorem os4_seg_nil {μ : ℕ → ℤ} {a : ℕ} : Seg μ a [] := fun i hi => by simp at hi

theorem os4_seg_cons {μ : ℕ → ℤ} {a : ℕ} {x : ℤ} {l : List ℤ} :
    Seg μ a (x :: l) ↔ μ a = x ∧ Seg μ (a+1) l := by
  have := @os4_seg_append μ a [x] l
  simpa [Seg] using this

theorem os4_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hs : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hs i hi]; exact h i hi

/-- The words of the children of one parent, from the staged masks. -/
def os4Rows (prow : List ℤ) (ms : List ℤ) : List ℤ := ms.flatMap fun c => c :: prow

theorem os4Rows_length (prow ms : List ℤ) : (os4Rows prow ms).length = (prow.length+1)*ms.length := by
  unfold os4Rows
  induction ms with
  | nil => simp
  | cons c l ih => simp [List.flatMap_cons, ih]; ring

theorem os4Rows_take_succ (prow ms : List ℤ) (q : ℕ) (hq : q < ms.length) :
    os4Rows prow (ms.take (q+1)) = os4Rows prow (ms.take q) ++ (ms[q] :: prow) := by
  unfold os4Rows
  rw [List.take_add_one, List.getElem?_eq_getElem hq]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

section Hlp

variable {lim : Limits} {P : Program} {d : ℕ}

theorem os4_setThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {z : ℤ}
    {Q : State → Set ℤ → Prop} (he : e.Gives lim σ z) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧ r' = r)
    he.1 hr le_rfl (by rw [he.2]; exact ⟨rfl, rfl⟩)) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem os4_storeThen {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {b : ℕ} {z : ℤ}
    {Q : State → Set ℤ → Prop} (ha : a.Gives lim σ b) (he : e.Gives lim σ z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = { σ with mem := Function.update σ.mem b z } ∧
    r' = insert (b : ℤ) r) ha.1 he.1 ⟨by rw [ha.2]; positivity, by rw [ha.2]; exact_mod_cast hb⟩
    hra hre le_rfl (by rw [ha.2, he.2, Int.toNat_natCast]; exact ⟨rfl, rfl⟩))
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem os4_callThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Hlp

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the row writer `rows(L, pr, e, m, wsm)`

For each staged mask `ms[q]` (at `wsm+q`) write the row `ms[q] :: prow` at `e+(L+2)q`, where
`prow` (`L+1` words at `pr`) is copied with the `copy` procedure `pc`.
Locals: `0 L, 1 pr, 2 e, 3 m, 4 wsm, 5 i, 6 D, 7 mk, 8 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4RowsBody (pc : ℕ) : Stmt :=
  Stmt.for 5 (v 3)
    (.set 6 (v 2 +' ((v 0 +' k 2) *' v 5)) ;;
     (.set 7 (M (v 4 +' v 5)) ;;
      (.store (v 6) (v 7) ;;
       .call pc [v 1, v 6 +' k 1, v 0 +' k 1] 8)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem os4_rows_imeets {p pc : ℕ} (hp : P[p]? = some (os4RowsBody pc))
    (hc : P[pc]? = some copyBody) (hS : Std lim) (hd : d+1 < lim.depth)
    (L pr e m wsm : ℕ) (prow ms : List ℤ) (hprow : prow.length = L+1) (hms : ms.length = m)
    (hmsB : ∀ c ∈ ms, |c| ≤ lim.word) (μ : ℕ → ℤ) (r : Set ℤ) (hSp : Seg μ pr prow)
    (hSm : Seg μ wsm ms) (hlp : oracleLightDenseSpan r pr (L+1))
    (hlm : oracleLightDenseSpan r wsm m) (hsp : e+(L+2)*m ≤ lim.space) (h1 : pr+(L+1) ≤ e)
    (h2 : wsm+m ≤ e) :
    IMeets lim P p d [(L : ℤ),(pr : ℤ),(e : ℤ),(m : ℤ),(wsm : ℤ)] μ r
      (m*(copyTime (L+1)+80)+20)
      (fun _ μ' r' => Seg μ' e (os4Rows prow ms) ∧ (∀ z, Outside e ((L+2)*m) z → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' e ((L+2)*m)) := by
  obtain ⟨hs1, hs2⟩ := hS
  refine IMeets.of_body hp ?_
  unfold os4RowsBody
  have hmW : ((m : ℕ) : ℤ) ≤ lim.word := by
    have : m ≤ lim.space := by nlinarith
    exact le_trans (by exact_mod_cast this) hs1
  refine IEnds.for (fun q σ rr => σ.loc 0 = L ∧ σ.loc 1 = pr ∧ σ.loc 2 = e ∧ σ.loc 3 = m ∧
      σ.loc 4 = wsm ∧ Seg σ.mem e (os4Rows prow (ms.take q)) ∧
      (∀ z, Outside e ((L+2)*q) z → σ.mem z = μ z) ∧ r ⊆ rr ∧
      oracleLightDenseSpan rr e ((L+2)*q)) m (copyTime (L+1)+60) ?_ ?_ ?_ ?_ hmW ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      ?_, fun z _ => rfl, subset_rfl, fun i hi hl => by omega⟩
    simp only [List.take_zero, os4Rows, List.flatMap_nil]
    exact os4_seg_nil
  · rintro j σ rr hj hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    have hjm : j < ms.length := by omega
    have hX : (L+2)*j+(L+2) ≤ (L+2)*m := by nlinarith
    have hXz : ((L : ℤ)+2)*(j : ℤ) = (((L+2)*j : ℕ) : ℤ) := by push_cast; ring
    have hmem : σ.mem (wsm+j) = ms[j] := by
      rw [hOut _ (Or.inl (by omega))]; exact hSm j hjm
    have hlive : ((wsm+j : ℕ) : ℤ) ∈ rr := hR (hlm (wsm+j-wsm) (by omega) (by omega) |> fun h => by simpa using h)
    have hab : |(L : ℤ)+2| = L+2 := abs_of_nonneg (by positivity)
    have hjz : (0 : ℤ) ≤ j := by positivity
    have hw1 : (lim.space : ℤ) ≤ lim.word := hs1
    have hX1 : (L+2)*j+(L+2) ≤ (L+2)*m := hX
    have hXz' : (((L+2)*j : ℕ) : ℤ) = ((L : ℤ)+2)*j := by push_cast; ring
    have gD : (v 2 +' ((v 0 +' k 2) *' v 5)).Gives lim σ ((e+(L+2)*j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · simp [Expr.Safe, Expr.val, Op.eval, l0, l2, hloc, abs_le, hab]; omega
      · simp [Expr.val, Op.eval, l0, l2, hloc]
    refine os4_setThen gD (reads_reg rfl) (by simp [Expr.cost]) ?_
    have gA : (v 4 +' v 5).Gives lim { σ with loc := Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ) }
        ((wsm+j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · simp [Expr.Safe, Expr.val, Op.eval, l4, hloc, abs_le]; omega
      · simp [Expr.val, Op.eval, l4, hloc]
    have gM := lp_load_gives gA (by omega : wsm+j < lim.space) (by simpa using hmem)
    refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val, Op.eval, l4, hloc]) hlive)
      (by simp [Expr.cost]) ?_
    have hmb := hmsB _ (List.getElem_mem hjm)
    have gv6 : (v 6).Gives lim { σ with loc := Function.update (Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ)) 7 ms[j] }
        ((e+(L+2)*j : ℕ) : ℤ) := by
      refine ⟨?_, by simp [Expr.val]⟩
      simp [Expr.Safe, abs_le]
    have gv7 : (v 7).Gives lim { σ with loc := Function.update (Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ)) 7 ms[j] }
        ms[j] := ⟨by simp [Expr.Safe], by simp [Expr.val]⟩
    refine os4_storeThen gv6 gv7 (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
    set D : ℕ := e+(L+2)*j with hD
    have hIM := copy_imeets (lim := lim) (P := P) (d := d+1) (p := pc) (src := pr) (dst := D+1)
      (n := L+1) (μ := Function.update σ.mem D ms[j]) (r := insert ((D : ℕ) : ℤ) rr) hc hw1
      (by omega) (by omega) (Or.inl (by omega))
      (fun i hi hl => Set.mem_insert_of_mem _ (hR (by simpa using hlp i hi hl)))
    refine IEnds.call hIM ?_ ?_ ?_ (by omega) (by simp [Expr.cost, copyTime]; nlinarith) ?_
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl
      · simp [Expr.Safe, l1]
      · simp [Expr.Safe, Expr.val, Op.eval, abs_le]; omega
      · simp [Expr.Safe, Expr.val, Op.eval, l0, abs_le]; omega
    · simp [Expr.val, Op.eval, l1, l0]
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
    · rintro ret μ' r' ⟨hcp, hso, hrr, hsp'⟩
      have hLen : (os4Rows prow (ms.take j)).length = (L+2)*j := by
        rw [os4Rows_length, List.length_take, hprow]; rw [min_eq_left (by omega)]
      refine ⟨by simp [hloc], by simp [l0], by simp [l1], by simp [l2], by simp [l3], by simp [l4], ?_, ?_, ?_, ?_⟩
      · simp only
        rw [os4Rows_take_succ _ _ _ hjm, os4_seg_append, hLen, os4_seg_cons]
        refine ⟨?_, ?_, ?_⟩
        · refine os4_seg_congr hSeg fun i hi => ?_
          rw [hLen] at hi
          rw [hso _ (Or.inl (by omega))]
          simp only [Function.update_apply]
          rw [if_neg (by omega)]
        · rw [hso _ (Or.inl (by omega))]; simp [← hD]
        · intro i hi
          rw [hprow] at hi
          have h3 := hcp i (by omega)
          simp only [Function.update_apply] at h3
          rw [if_neg (by omega), hOut _ (Or.inl (by omega))] at h3
          rw [show e+(L+2)*j+1+i = D+1+i from rfl, h3]
          exact hSp i (by omega)
      · intro z hz
        have hm1 : (L+2)*(j+1) = (L+2)*j+(L+2) := by ring
        show μ' z = μ z
        rw [hso z (by rcases hz with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        simp only [Function.update_apply]
        rw [if_neg (by rcases hz with h | h <;> omega)]
        exact hOut z (by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
      · exact hR.trans fun z hz => hrr (Set.mem_insert_of_mem _ hz)
      · intro i hi0 hi1
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
        have hm1 : (L+2)*(j+1) = (L+2)*j+(L+2) := by ring
        have hm1z : (((L+2)*(j+1) : ℕ) : ℤ) = (((L+2)*j+(L+2) : ℕ) : ℤ) := by rw [hm1]
        have hi2 : i < (L+2)*j+(L+2) := by push_cast at hi1 hm1z; omega
        by_cases h3 : i < (L+2)*j
        · have := hSpan i (by positivity) (by push_cast; exact_mod_cast h3)
          exact hrr (Set.mem_insert_of_mem _ this)
        · by_cases h4 : i = (L+2)*j
          · subst h4
            exact hrr (Set.mem_insert _ _) |> fun h => by simpa [hD] using h
          · have := hsp' (i-((L+2)*j+1)) (by omega) (by push_cast; omega)
            convert this using 1
            push_cast [hD]; omega
  · rintro σ rr hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    refine ⟨?_, hOut, hR, hSpan⟩
    have : ms.take m = ms := by rw [← hms]; exact List.take_length
    rw [this] at hSeg; exact hSeg
  · rintro j σ rr hj hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    refine ⟨by simp [Expr.Safe, Limits.Addr], by simp [Expr.val, l3], by simp [OracleNativeExpressionReads]⟩
  · simp [Expr.cost]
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
# shells X4: the words of the children and the level algebra
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_hw_len {n : ℕ} (L : ℕ) (p : Hist n) : (h2Q3HistWords L p).length = L+2 := by
  simp [h2Q3HistWords]

theorem os4_words_child {n : ℕ} (L : ℕ) (c : Finset (Fin n)) (p : Hist n) :
    h2Q3HistWords L (c, p.1 :: p.2) = (h2Q3Mask c : ℤ) :: (h2Q3HistWords L p).take (L+1) := by
  apply List.ext_getElem
  · simp [h2Q3HistWords]
  · intro k h1 h2
    rcases k with _ | k
    · simp [h2Q3HistWords]
    · simp only [h2Q3HistWords, List.length_cons, List.length_map, List.length_range] at h1
      simp only [h2Q3HistWords, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        List.getElem_take]
      rcases k with _ | k
      · simp
      · simp

theorem os4_block {n : ℕ} (L h b : ℕ) (p : Hist n) :
    ((buildMaskChildren (List.finRange n) p.1 h b).map fun c => (c, p.1 :: p.2)).flatMap
        (h2Q3HistWords L) =
      os4Rows ((h2Q3HistWords L p).take (L+1))
        (h2Q3OSMasks (buildMaskChildren (List.finRange n) p.1 h b)) := by
  unfold os4Rows h2Q3OSMasks
  rw [List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr fun a _ => os4_words_child L a p


theorem os4_children_len (n h b : ℕ) (par : Finset (Fin n)) (hcb : par.card ≤ b) (hbh : b ≤ h)
    (hhn : h ≤ n) : (buildMaskChildren (List.finRange n) par h b).length ≤ (n+2)*2^n := by
  have hs := (buildMaskChildren_spec (List.finRange n) (List.nodup_finRange n) par h b
    (by simp) hcb hbh (by simpa using hhn)).1
  simp only [List.toFinset_finRange, Finset.card_univ, Fintype.card_fin] at hs
  have hc : (1 : ℝ) ≤ (h-par.card).choose (b-par.card) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2 : (((n-par.card).choose (b-par.card) : ℕ) : ℝ)/((h-par.card).choose (b-par.card) : ℕ) ≤ 2^n := by
    rw [div_le_iff₀ (by linarith)]
    have : (((n-par.card).choose (b-par.card) : ℕ) : ℝ) ≤ 2^n := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have h3 : ((buildMaskChildren (List.finRange n) par h b).length : ℝ) ≤ (((n+2)*2^n : ℕ) : ℝ) := by
    push_cast
    exact hs.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact_mod_cast h3

theorem os4_seg_block {μ : ℕ → ℤ} {a w : ℕ} {α : Type} (ps : List α) (f : α → List ℤ)
    (hf : ∀ p, (f p).length = w) (h : Seg μ a (ps.flatMap f)) (i : ℕ) (hi : i < ps.length) :
    Seg μ (a+w*i) (f ps[i]) := by
  have hsplit : ps.flatMap f = (ps.take i).flatMap f ++ (f ps[i] ++ (ps.drop (i+1)).flatMap f) := by
    have e1 : ps = ps.take i ++ (ps[i] :: ps.drop (i+1)) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rw [List.flatMap_congr (l := ps) (g := f) (fun _ _ => rfl)]
    conv_lhs => rw [e1]
    simp only [List.flatMap_append, List.flatMap_cons]
  have hlen : ((ps.take i).flatMap f).length = w*i := by
    clear h hsplit
    induction ps generalizing i with
    | nil => simp at hi
    | cons x l ih =>
      rcases i with _ | i
      · simp
      · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, hf]
        rw [ih i (by simpa using hi)]; ring
  rw [hsplit, os4_seg_append, hlen, os4_seg_append] at h
  exact h.2.1

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the level procedure, definitions

`level(n, L, h, b, pp, np, ws, e0)`: for each parent `i < np` (row at `pp+(L+2)i`) call `schild`
into the free area at `e`, stage the masks at `ws` with `copy`, write the rows with `rows`.
Returns the number of children. Locals `0 n, 1 L, 2 h, 3 b, 4 pp, 5 np, 6 ws, 7 e0, 8 i, 9 e,
10 cnt, 11 pr, 12 par, 13 m, 14 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4LevelBody (ps pr pc : ℕ) : Stmt :=
  .set 9 (v 7) ;; (.set 10 (k 0) ;;
    (Stmt.for 8 (v 5)
      (.set 11 (v 4 +' ((v 1 +' k 2) *' v 8)) ;;
       (.set 12 (M (v 11)) ;;
        (.call ps [v 0, v 2, v 3, v 12, v 6, v 9] 13 ;;
         (.call pc [v 9, v 6, v 13] 14 ;;
          (.call pr [v 1, v 11, v 9, v 13, v 6] 14 ;;
           (.set 9 (v 9 +' ((v 1 +' k 2) *' v 13)) ;;
            .set 10 (v 10 +' v 13)))))))
     ;; .set 0 (v 10)))

/-- All children of the parents. -/
def os4Kids (n h b : ℕ) (ps : List (Hist n)) : List (Finset (Fin n)) :=
  ps.flatMap fun p => buildMaskChildren (List.finRange n) p.1 h b

/-- The words written for the children of the parents. -/
def os4W (n L h b : ℕ) (ps : List (Hist n)) : List ℤ :=
  ps.flatMap fun p => os4Rows ((h2Q3HistWords L p).take (L+1))
    (h2Q3OSMasks (buildMaskChildren (List.finRange n) p.1 h b))

theorem os4Kids_take_succ {n : ℕ} (h b : ℕ) (ps : List (Hist n)) (i : ℕ) (hi : i < ps.length) :
    (os4Kids n h b (ps.take (i+1))).length =
      (os4Kids n h b (ps.take i)).length + (buildMaskChildren (List.finRange n) ps[i].1 h b).length := by
  unfold os4Kids
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]

theorem os4W_take_succ {n : ℕ} (L h b : ℕ) (ps : List (Hist n)) (i : ℕ) (hi : i < ps.length) :
    os4W n L h b (ps.take (i+1)) = os4W n L h b (ps.take i) ++
      os4Rows ((h2Q3HistWords L ps[i]).take (L+1))
        (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)) := by
  unfold os4W
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem os4W_length {n : ℕ} (L h b : ℕ) (ps : List (Hist n)) :
    (os4W n L h b ps).length = (L+2)*(os4Kids n h b ps).length := by
  unfold os4W os4Kids
  induction ps with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, os4Rows_length]
    have : ((h2Q3HistWords L p).take (L+1)).length = L+1 := by
      rw [List.length_take, os4_hw_len]; omega
    rw [this, h2Q3OSMasks, List.length_map]; ring

theorem os4Kids_take_le {n : ℕ} (h b : ℕ) (ps : List (Hist n)) (i : ℕ) :
    (os4Kids n h b (ps.take i)).length ≤ (os4Kids n h b ps).length := by
  unfold os4Kids
  conv_rhs => rw [← List.take_append_drop i ps]
  simp only [List.flatMap_append, List.length_append]
  omega

theorem os4_mask_len_le (n : ℕ) : (n+2)*2^n ≤ h2Q3OSWs n := by
  unfold h2Q3OSWs
  have : 2^n ≤ 4^n := Nat.pow_le_pow_left (by norm_num) _
  calc (n+2)*2^n ≤ (n+2)*4^n := Nat.mul_le_mul_left _ this
    _ ≤ 16*(n+2)*4^n := by nlinarith [Nat.zero_le ((n+2)*4^n)]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the level loop, context and invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The static hypotheses of the level procedure. -/
structure OS4Ctx (lim : Limits) (P : Program) (A : H2Q3OSAddr) (c3 prA pcA d : ℕ)
    (n L h b pp ws e0 : ℕ) (ps : List (Hist n)) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  hch : H2Q3OSChildSpec c3 A P
  hrows : P[prA]? = some (os4RowsBody pcA)
  hcopy : P[pcA]? = some copyBody
  hS : Std lim
  hd : d+5 ≤ lim.depth
  hw : ((16^n : ℕ) : ℤ) ≤ lim.word
  hcard : ∀ p ∈ ps, p.1.card ≤ b
  hbh : b ≤ h
  hhn : h ≤ n
  hSeg : Seg μ pp (ps.flatMap (h2Q3HistWords L))
  hlive : oracleLightDenseSpan r pp (((L+2)*ps.length : ℕ) : ℤ)
  hws : ws+h2Q3OSWs n ≤ pp
  hpp : pp+(L+2)*ps.length ≤ e0
  hcap : e0+(L+2)*(os4Kids n h b ps).length+(n+2)*2^n ≤ lim.space

/-- The loop invariant after `i` parents. -/
def os4Inv (n L h b pp ws e0 : ℕ) (ps : List (Hist n)) (μ : ℕ → ℤ) (r : Set ℤ) (i : ℕ)
    (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = L ∧ σ.loc 2 = h ∧ σ.loc 3 = b ∧ σ.loc 4 = pp ∧ σ.loc 5 = ps.length ∧
  σ.loc 6 = ws ∧ σ.loc 7 = e0 ∧
  σ.loc 9 = ((e0+(L+2)*(os4Kids n h b (ps.take i)).length : ℕ) : ℤ) ∧
  σ.loc 10 = (((os4Kids n h b (ps.take i)).length : ℕ) : ℤ) ∧
  Seg σ.mem e0 (os4W n L h b (ps.take i)) ∧
  (∀ z, (z < ws ∨ ws+h2Q3OSWs n ≤ z) →
    Outside e0 ((n+2)*2^n+(L+2)*(os4Kids n h b (ps.take i)).length) z → σ.mem z = μ z) ∧
  r ⊆ rr ∧ oracleLightDenseSpan rr e0 (((L+2)*(os4Kids n h b (ps.take i)).length : ℕ) : ℤ)

/-- Time of one round. -/
def os4Rnd (c3 n L : ℕ) : ℕ :=
  c3*h2Q3OSChildW n + (n+2)*2^n*(16*L+120) + 16*((n+2)*2^n) + 400

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: one round of the level loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4RoundBody (ps pr pc : ℕ) : Stmt :=
  (.set 11 (v 4 +' ((v 1 +' k 2) *' v 8)) ;;
   (.set 12 (M (v 11)) ;;
    (.call ps [v 0, v 2, v 3, v 12, v 6, v 9] 13 ;;
     (.call pc [v 9, v 6, v 13] 14 ;;
      (.call pr [v 1, v 11, v 9, v 13, v 6] 14 ;;
       (.set 9 (v 9 +' ((v 1 +' k 2) *' v 13)) ;;
        .set 10 (v 10 +' v 13)))))))

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA d : ℕ}
  {n L h b pp ws e0 : ℕ} {ps : List (Hist n)} {μ : ℕ → ℤ} {r : Set ℤ}

/-- Facts on parent `i`. -/
theorem os4_parent (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) :
    Seg μ (pp+(L+2)*i) (h2Q3HistWords L ps[i]) := by
  have := os4_seg_block (a := pp) (w := L+2) ps (h2Q3HistWords L) (fun p => os4_hw_len L p)
    C.hSeg i hi
  exact this

theorem os4_prow (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) :
    Seg μ (pp+(L+2)*i) ((h2Q3HistWords L ps[i]).take (L+1)) := by
  have h1 := os4_parent C i hi
  rw [← List.take_append_drop (L+1) (h2Q3HistWords L ps[i]), os4_seg_append] at h1
  exact h1.1

theorem os4_mask_head (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) : μ (pp+(L+2)*i) = (h2Q3Mask ps[i].1 : ℤ) := by
  have h1 := os4_parent C i hi
  have := h1 0 (by simp [os4_hw_len])
  simpa [h2Q3HistWords] using this

theorem os4_round (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) (σ : State) (rr : Set ℤ) (hloc : σ.loc 8 = i)
    (hI : os4Inv n L h b pp ws e0 ps μ r i σ rr) :
    IEnds lim P d (os4RoundBody A.schild prA pcA) σ rr (os4Rnd c3 n L)
      (fun σ' r' => σ'.loc 8 = i ∧
        os4Inv n L h b pp ws e0 ps μ r (i+1) { σ' with loc := Function.update σ'.loc 8 ((i : ℤ)+1) } r') := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l9, l10, hMem, hOut, hR, hSp⟩ := hI
  obtain ⟨hs1, hs2⟩ := C.hS
  have hpi : ps[i] ∈ ps := List.getElem_mem hi
  set K := (os4Kids n h b (ps.take i)).length with hK
  set m := (buildMaskChildren (List.finRange n) ps[i].1 h b).length with hm
  have hmle : m ≤ (n+2)*2^n := os4_children_len n h b _ (C.hcard _ hpi) C.hbh C.hhn
  have hK1 : (os4Kids n h b (ps.take (i+1))).length = K+m := os4Kids_take_succ h b ps i hi
  have hKle : (os4Kids n h b (ps.take (i+1))).length ≤ (os4Kids n h b ps).length :=
    os4Kids_take_le h b ps (i+1)
  have hWs : (n+2)*2^n ≤ h2Q3OSWs n := os4_mask_len_le n
  have hcap := C.hcap
  have hdd := C.hd
  have hws := C.hws
  have hpp := C.hpp
  have hi1 : (L+2)*(i+1) ≤ (L+2)*ps.length := Nat.mul_le_mul_left _ hi
  have hi2 : (L+2)*(i+1) = (L+2)*i+(L+2) := by ring
  have hLK : (L+2)*(K+m) = (L+2)*K+(L+2)*m := by ring
  have hLK1 : (L+2)*(os4Kids n h b (ps.take (i+1))).length = (L+2)*K+(L+2)*m := by
    rw [hK1, hLK]
  have hLKle : (L+2)*(os4Kids n h b (ps.take (i+1))).length ≤ (L+2)*(os4Kids n h b ps).length :=
    Nat.mul_le_mul_left _ hKle
  have hpmem : ∀ k < L+2, σ.mem (pp+(L+2)*i+k) = μ (pp+(L+2)*i+k) := fun k hk =>
    hOut _ (Or.inr (by omega)) (Or.inl (by omega))
  have hprow : Seg σ.mem (pp+(L+2)*i) ((h2Q3HistWords L ps[i]).take (L+1)) :=
    os4_seg_congr (os4_prow C i hi) fun k hk => by
      rw [hpmem k (by simp [os4_hw_len] at hk ⊢; omega)]
  have hab : |(L : ℤ)+2| = L+2 := abs_of_nonneg (by positivity)
  have hiz : (0 : ℤ) ≤ i := by positivity
  have hw1 : (lim.space : ℤ) ≤ lim.word := hs1
  have hXz : (((L+2)*i : ℕ) : ℤ) = ((L : ℤ)+2)*i := by push_cast; ring
  set pr : ℕ := pp+(L+2)*i with hpr
  have hprsp : pr < lim.space := by omega
  have gP : (v 4 +' ((v 1 +' k 2) *' v 8)).Gives lim σ ((pr : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, l1, l4, hloc, abs_le, hab]; omega
    · simp [Expr.val, Op.eval, l1, l4, hloc, hpr]
  unfold os4RoundBody
  refine os4_setThen gP (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  have hmaskv : σ.mem pr = (h2Q3Mask ps[i].1 : ℤ) := by
    rw [show pr = pp+(L+2)*i+0 by omega, hpmem 0 (by omega)]
    exact os4_mask_head C i hi
  have hprlive : ((pr : ℕ) : ℤ) ∈ rr := by
    have := C.hlive ((L+2)*i : ℕ) (by positivity) (by exact_mod_cast (by omega : (L+2)*i < (L+2)*ps.length))
    exact hR (by simpa [hpr] using this)
  have gA : (v 11).Gives lim { σ with loc := Function.update σ.loc 11 ((pr : ℕ) : ℤ) } ((pr : ℕ) : ℤ) :=
    ⟨by simp [Expr.Safe, abs_le] <;> omega, by simp [Expr.val]⟩
  have gM := lp_load_gives gA hprsp (by simpa using hmaskv)
  refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val]) hprlive)
    (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  have hM2 : 2 ≤ (n+2)*2^n := by
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    nlinarith
  have hrowT : m*(16*(L+1)+6+80)+20 ≤ (n+2)*2^n*(16*L+120) := by
    have h1 : m*(16*(L+1)+6+80) ≤ (n+2)*2^n*(16*L+102) := Nat.mul_le_mul hmle (by omega)
    have h2 : (n+2)*2^n*(16*L+120) = (n+2)*2^n*(16*L+102)+18*((n+2)*2^n) := by ring
    omega
  have hn16 : n ≤ 16^n := by
    have := Nat.lt_two_pow_self (n := n)
    have h2 : 2^n ≤ 16^n := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h16w : ((16^n : ℕ) : ℤ) ≤ lim.word := C.hw
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn16) h16w
  have hmk : (h2Q3Mask ps[i].1 : ℤ) < 2^n := by exact_mod_cast h2q3s2a_mask_lt _
  have h2n : ((2^n : ℕ) : ℤ) ≤ ((16^n : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_left (by norm_num) _
  have hmkw : (h2Q3Mask ps[i].1 : ℤ) ≤ lim.word := by push_cast at h2n h16w hmk; linarith
  have hmk0 : (0 : ℤ) ≤ h2Q3Mask ps[i].1 := by positivity
  have hLKle' : (L+2)*K ≤ (L+2)*(os4Kids n h b ps).length :=
    Nat.mul_le_mul_left _ (os4Kids_take_le h b ps i)
  set ei : ℕ := e0+(L+2)*K with hei
  have heiB : ei ≤ lim.space := by omega
  have hschild := C.hch lim (d+1) n h b ps[i].1 σ.mem rr ws ei (C.hcard _ hpi) C.hbh C.hhn
    (by omega) (by omega) ⟨hs1, hs2⟩ (by omega) C.hw
  refine os4_callThen (x := 13) hschild ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l0, l2, l3, l6, l9, hmaskv, abs_le] <;>
      omega
  · simp [Expr.val, Function.update_apply, l0, l2, l3, l6, l9, hmaskv, hei]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨hret, hso1, hr1, hsp1, hseg1⟩
  have hmi : ws+m ≤ ei := by omega
  have hcopy := copy_imeets (lim := lim) (P := P) (d := d+1) (p := pcA) (src := ei) (dst := ws)
    (n := m) (μ := μ1) (r := r1) C.hcopy hw1 (by omega) (by omega) (Or.inr hmi) hsp1
  refine os4_callThen (x := 14) hcopy ?_ ?_ ?_ (by omega) (by simp [Expr.cost, copyTime, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l6, l9, hret, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l6, l9, hret, hei] <;> exact hm.symm
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret2 μ2 r2 ⟨hc1, hso2, hr2, hsp2⟩
  have hmsl : (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)).length = m := by
    simp [h2Q3OSMasks, hm]
  have hprowl : ((h2Q3HistWords L ps[i]).take (L+1)).length = L+1 := by
    rw [List.length_take, os4_hw_len]; omega
  have hmsB : ∀ c ∈ h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b),
      |c| ≤ lim.word := by
    intro c hc
    simp only [h2Q3OSMasks, List.mem_map] at hc
    obtain ⟨s', -, rfl⟩ := hc
    have hmk' : (h2Q3Mask s' : ℤ) < 2^n := by exact_mod_cast h2q3s2a_mask_lt _
    have hmk0' : (0 : ℤ) ≤ h2Q3Mask s' := by positivity
    rw [abs_of_nonneg hmk0']
    push_cast at h2n h16w; linarith
  have hSm2 : Seg μ2 ws (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)) := by
    intro k hk
    rw [hmsl] at hk
    rw [hc1 k hk]
    exact hseg1 k (by rw [hmsl]; exact hk)
  have hSp2 : Seg μ2 pr ((h2Q3HistWords L ps[i]).take (L+1)) := by
    refine os4_seg_congr hprow fun k hk => ?_
    rw [hprowl] at hk
    rw [hso2 (pr+k) (Or.inr (by omega)), hso1 (pr+k) ⟨Or.inr (by omega), Or.inl (by omega)⟩]
  have hlp : oracleLightDenseSpan r2 (pr : ℤ) ((L : ℤ)+1) := by
    intro k hk0 hk1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have := C.hlive ((L+2)*i+k) (by positivity)
      (by push_cast; have : k < L+1 := by omega
          have h3 : (L+2)*i+k < (L+2)*ps.length := by omega
          exact_mod_cast h3)
    exact hr2 (hr1 (hR (by simpa [hpr, add_assoc] using this)))
  have hrows := os4_rows_imeets (lim := lim) (P := P) (d := d+1) (p := prA) (pc := pcA) C.hrows
    C.hcopy ⟨hs1, hs2⟩ (by omega) L pr ei m ws _ _ hprowl hmsl hmsB μ2 r2 hSp2 hSm2 hlp hsp2
    (by omega) (by omega) (by omega)
  refine os4_callThen (x := 14) hrows ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l1, l6, l9, hret, hei, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l1, l6, l9, hret, hei, hpr] <;> exact hm.symm
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret3 μ3 r3 ⟨hseg3, hso3, hr3, hsp3⟩
  have hmz : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : m ≤ lim.space)) hs1
  have hLmz : (((L+2)*m : ℕ) : ℤ) = ((L : ℤ)+2)*m := by push_cast; ring
  have hcapN : e0+(L+2)*K+(L+2)*m ≤ lim.space := by omega
  have hcapz : (e0 : ℤ)+((L : ℤ)+2)*K+((L : ℤ)+2)*m ≤ lim.space := by exact_mod_cast hcapN
  have hz0 : (0 : ℤ) ≤ ((L : ℤ)+2)*K := by positivity
  have hz1 : (0 : ℤ) ≤ ((L : ℤ)+2)*m := by positivity
  refine os4_setThen (z := ((ei+(L+2)*m : ℕ) : ℤ)) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l1, l9, hret, hei, abs_le, hab, ← hm]
    omega
  · simp [Expr.val, Op.eval, Function.update_apply, l1, l9, hret, hei, ← hm]
  refine IEnds.set (e := v 10 +' v 13) ?_ (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · have a := Nat.le_mul_of_pos_left K (by omega : 0 < L+2)
    have b := Nat.le_mul_of_pos_left m (by omega : 0 < L+2)
    have hKm : K+m ≤ lim.space := by omega
    have hKmz : (K : ℤ)+m ≤ lim.word := le_trans (by exact_mod_cast hKm) hs1
    simp [Expr.Safe, Function.update_apply, l10, hret, abs_le, ← hm]
    omega
  beta_reduce
  have hLen3 : (os4W n L h b (ps.take i)).length = (L+2)*K := os4W_length L h b _
  have hwsm : ws+m ≤ ws+h2Q3OSWs n := by omega
  refine ⟨by simp [Function.update_apply, hloc], ?_⟩
  unfold os4Inv
  refine ⟨by simp [Function.update_apply, l0], by simp [Function.update_apply, l1],
    by simp [Function.update_apply, l2], by simp [Function.update_apply, l3],
    by simp [Function.update_apply, l4], by simp [Function.update_apply, l5],
    by simp [Function.update_apply, l6], by simp [Function.update_apply, l7], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]; simp [hK1, hei, hret, ← hm]; ring
  · simp only [Function.update_apply]; simp [hK1, l10, hret, ← hm]
  · show Seg μ3 e0 (os4W n L h b (ps.take (i+1)))
    rw [os4W_take_succ L h b ps i hi, os4_seg_append, hLen3]
    refine ⟨?_, ?_⟩
    · refine os4_seg_congr hMem fun k hk => ?_
      rw [hLen3] at hk
      rw [hso3 _ (Or.inl (by omega)), hso2 _ (Or.inr (by omega)),
        hso1 _ ⟨Or.inr (by omega), Or.inl (by omega)⟩]
    · exact hseg3
  · intro z hz hz'
    show μ3 z = μ z
    have hz'' : z < e0 ∨ e0+((n+2)*2^n+(L+2)*K) ≤ z := by
      rcases hz' with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hLK1] at h; omega)
    rw [hso3 _ (by rcases hz' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by rw [hLK1] at h; omega)]),
      hso2 _ (by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]),
      hso1 _ ⟨hz, by rcases hz' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by rw [hLK1] at h; omega)]⟩]
    exact hOut z hz hz''
  · exact hR.trans (hr1.trans (hr2.trans hr3))
  · intro k hk0 hk1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hk2 : k < (L+2)*K+(L+2)*m := by
      rw [hLK1] at hk1; push_cast at hk1; exact_mod_cast hk1
    by_cases hk3 : k < (L+2)*K
    · have := hSp k (by positivity) (by exact_mod_cast hk3)
      exact hr3 (hr2 (hr1 (hR.trans (fun _ h => h) |> fun _ => this |> fun h' => by exact h')))
    · have := hsp3 ((k-(L+2)*K : ℕ) : ℤ) (by positivity) (by
        have h4 : k-(L+2)*K < (L+2)*m := by omega
        rw [show ((L:ℤ)+2)*m = (((L+2)*m : ℕ) : ℤ) from by push_cast; ring]
        exact_mod_cast h4)
      convert this using 1
      have h6 : (((k-(L+2)*K : ℕ)) : ℤ) = k-(L+2)*K := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h6, hei]; push_cast; ring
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
# shells X4: the level procedure as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA d : ℕ}
  {n L h b pp ws e0 : ℕ} {ps : List (Hist n)} {μ : ℕ → ℤ} {r : Set ℤ}

theorem os4_level_imeets (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) {p : ℕ}
    (hp : P[p]? = some (os4LevelBody A.schild prA pcA)) :
    IMeets lim P p d [(n : ℤ),(L : ℤ),(h : ℤ),(b : ℤ),(pp : ℤ),(ps.length : ℤ),(ws : ℤ),(e0 : ℤ)]
      μ r (ps.length*(os4Rnd c3 n L+20)+40)
      (fun ret μ' r' => ret = (((os4Kids n h b ps).length : ℕ) : ℤ) ∧
        Seg μ' e0 (os4W n L h b ps) ∧
        (∀ z, (z < ws ∨ ws+h2Q3OSWs n ≤ z) →
          Outside e0 ((n+2)*2^n+(L+2)*(os4Kids n h b ps).length) z → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' e0 (((L+2)*(os4Kids n h b ps).length : ℕ) : ℤ)) := by
  obtain ⟨hs1, hs2⟩ := C.hS
  refine IMeets.of_body hp ?_
  unfold os4LevelBody
  have hmul : ps.length*(os4Rnd c3 n L+20) = ps.length*(os4Rnd c3 n L+8)+12*ps.length := by ring
  have hcap := C.hcap
  have hpp := C.hpp
  have hnp : ((ps.length : ℕ) : ℤ) ≤ lim.word := by
    have : ps.length ≤ lim.space := by
      have := Nat.le_mul_of_pos_left ps.length (by omega : 0 < L+2); omega
    exact le_trans (by exact_mod_cast this) hs1
  have he0 : ((e0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : e0 ≤ lim.space)) hs1
  refine os4_setThen (z := (e0 : ℤ)) ⟨by simp [Expr.Safe, abs_le] <;> omega, by simp [Expr.val, frame]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  refine os4_setThen (z := ((0 : ℕ) : ℤ)) ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  refine IEnds.seq (ps.length*(os4Rnd c3 n L+8)+8)
    (Q₁ := fun σ rr => os4Inv n L h b pp ws e0 ps μ r ps.length σ rr)
    (IEnds.for (os4Inv n L h b pp ws e0 ps μ r) ps.length (os4Rnd c3 n L) ?_ ?_ ?_ ?_ hnp ?_) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], by simp [frame], by simp [frame], ?_, ?_, ?_, ?_, subset_rfl, ?_⟩
    · simp [os4Kids, Function.update_apply, frame]
    · simp [os4Kids, Function.update_apply, frame]
    · simp [os4W, os4_seg_nil]
    · intro z _ hz; rfl
    · intro k hk0 hk1; simp [os4Kids] at hk1; omega
  · intro j σ rr hj hloc hI
    exact os4_round C j hj σ rr hloc hI
  · intro σ rr _ hI; exact hI
  · intro j σ rr hj hloc hI
    refine ⟨by simp [Expr.Safe, abs_le], ?_, by simp [OracleNativeExpressionReads]⟩
    simp [Expr.val, hI.2.2.2.2.2.1]
  · simp [Expr.cost]; nlinarith
  · intro σ rr hI
    obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l9, l10, hMem, hOut, hR, hSp⟩ := hI
    rw [List.take_length] at l10 hMem hOut hSp
    have hKw : (((os4Kids n h b ps).length : ℕ) : ℤ) ≤ lim.word := by
      have := Nat.le_mul_of_pos_left (os4Kids n h b ps).length (by omega : 0 < L+2)
      exact le_trans (by exact_mod_cast (by omega : (os4Kids n h b ps).length ≤ lim.space)) hs1
    refine IEnds.set (e := v 10) (by simp [Expr.Safe, l10, abs_le] <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val, l10], hMem, hOut, hR, hSp⟩
  · simp [Expr.cost]; omega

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
# shells X4: the catalog levels as `os4W` and the cell accounting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_catalog_succ (U : UnitSpec) (t : ℕ) :
    U.catalog (t+1) = (U.catalog t).flatMap fun p =>
      (buildMaskChildren (List.finRange U.n) p.1 U.h (U.sizes (t+1))).map
        fun c => (c, p.1 :: p.2) := rfl

theorem os4_W_catalog (U : UnitSpec) (t : ℕ) :
    os4W U.n U.L U.h (U.sizes (t+1)) (U.catalog t) =
      (U.catalog (t+1)).flatMap (h2Q3HistWords U.L) := by
  rw [os4_catalog_succ, List.flatMap_assoc]
  unfold os4W
  exact List.flatMap_congr fun p _ => (os4_block U.L U.h (U.sizes (t+1)) p).symm

theorem os4_kids_catalog (U : UnitSpec) (t : ℕ) :
    (os4Kids U.n U.h (U.sizes (t+1)) (U.catalog t)).length = (U.catalog (t+1)).length := by
  rw [os4_catalog_succ]
  unfold os4Kids
  induction (U.catalog t) with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, ih]

theorem os4_cat_card (U : UnitSpec) (t : ℕ) (ht : t ≤ U.L) (p : Hist U.n) (hp : p ∈ U.catalog t) :
    p.1.card = U.sizes t :=
  (((U.catalog_spec t ((U.hmono ht).trans U.hsize)).2 p hp).1)

/-- Cells of the first `t` levels. -/
def os4Cells (U : UnitSpec) (t : ℕ) : ℕ := ∑ s ∈ Finset.range t, (U.L+2)*(U.catalog s).length

theorem os4Cells_succ (U : UnitSpec) (t : ℕ) :
    os4Cells U (t+1) = os4Cells U t + (U.L+2)*(U.catalog t).length := by
  unfold os4Cells; rw [Finset.sum_range_succ]

theorem os4Cells_mono (U : UnitSpec) {s t : ℕ} (h : s ≤ t) : os4Cells U s ≤ os4Cells U t := by
  unfold os4Cells
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem os4Cells_full (U : UnitSpec) : os4Cells U (U.L+1) = h2Q3OSCatCellsU U := by
  unfold os4Cells h2Q3OSCatCellsU
  rw [← Fin.sum_univ_eq_sum_range (fun s => (U.L+2)*(U.catalog s).length)]

theorem os4_cat_zero (U : UnitSpec) : U.catalog 0 = [(∅, [])] := rfl

theorem os4_words_zero (L : ℕ) (n : ℕ) :
    ([((∅ : Finset (Fin n)), ([] : List (Finset (Fin n))))].flatMap (h2Q3HistWords L)) =
      List.replicate (L+2) 0 := by
  simp [h2Q3HistWords, h2Q3Mask, List.replicate_succ, List.range_succ_eq_map]
  have : ((fun t : ℕ => (0 : ℤ)) ∘ Nat.succ) = fun _ => 0 := rfl
  rw [this, List.map_const', List.length_range]

theorem os4_flat_len {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, os4_hw_len, ih]; ring

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `scat`, definitions, context and invariant

`scat(n, L, u, ws, idx, out)`; locals `0 n, 1 L, 2 u, 3 ws, 4 idx, 5 out, 6 t, 7 e (end), 8 ptr_t,
9 |cat t|, 10 h, 11 b, 12 cnt, 13 (fill result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4ScRound (pl : ℕ) : Stmt :=
  (.set 11 (M (v 2 +' (v 6 +' k 2))) ;;
   (.call pl [v 0, v 1, v 10, v 11, v 8, v 9, v 3, v 7] 12 ;;
    (.store (v 4 +' ((v 6 +' k 1) *' k 2)) (v 7) ;;
     (.store ((v 4 +' ((v 6 +' k 1) *' k 2)) +' k 1) (v 12) ;;
      (.set 8 (v 7) ;;
       (.set 7 (v 7 +' ((v 1 +' k 2) *' v 12)) ;;
        .set 9 (v 12)))))))

def os4ScatBody (pl pf : ℕ) : Stmt :=
  .set 10 (M (v 2)) ;;
  (.call pf [v 5, v 1 +' k 2, k 0] 13 ;;
   (.store (v 4) (v 5) ;; (.store (v 4 +' k 1) (k 1) ;;
    (.set 7 (v 5 +' (v 1 +' k 2)) ;; (.set 8 (v 5) ;; (.set 9 (k 1) ;;
      (Stmt.for 6 (v 1) (os4ScRound pl) ;; .set 0 (v 7))))))))

/-- The static hypotheses of `scat`. -/
structure OS4ScCtx (lim : Limits) (P : Program) (A : H2Q3OSAddr) (c3 prA pcA pl pf d : ℕ)
    (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ) : Prop where
  hch : H2Q3OSChildSpec c3 A P
  hlevel : P[pl]? = some (os4LevelBody A.schild prA pcA)
  hrows : P[prA]? = some (os4RowsBody pcA)
  hcopy : P[pcA]? = some copyBody
  hfill : P[pf]? = some fillBody
  hS : Std lim
  hd : d+6 ≤ lim.depth
  hw : ((16^U.n : ℕ) : ℤ) ≤ lim.word
  hSegU : Seg μ u ((U.h : ℤ) :: (List.range (U.L+1)).map fun t => ((U.sizes t : ℕ) : ℤ))
  hspanU : oracleLightDenseSpan r u ((U.L+2 : ℕ) : ℤ)
  hu : u+(U.L+2) ≤ ws
  hws : ws+h2Q3OSWs U.n ≤ idx
  hidx : idx+2*(U.L+1) ≤ out
  hcap : out+h2Q3OSCatCellsU U+(U.n+2)*2^U.n ≤ lim.space

/-- The loop invariant: levels `0..t` are built. -/
def os4ScInv (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ) (t : ℕ)
    (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 0 = U.n ∧ σ.loc 1 = U.L ∧ σ.loc 2 = u ∧ σ.loc 3 = ws ∧ σ.loc 4 = idx ∧ σ.loc 5 = out ∧
  σ.loc 10 = U.h ∧
  σ.loc 7 = ((out+os4Cells U (t+1) : ℕ) : ℤ) ∧ σ.loc 8 = ((out+os4Cells U t : ℕ) : ℤ) ∧
  σ.loc 9 = (((U.catalog t).length : ℕ) : ℤ) ∧
  (∀ s ≤ t, Seg σ.mem (idx+2*s) [((out+os4Cells U s : ℕ) : ℤ), (((U.catalog s).length : ℕ) : ℤ)] ∧
    Seg σ.mem (out+os4Cells U s) ((U.catalog s).flatMap (h2Q3HistWords U.L))) ∧
  (∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) →
    (z < idx ∨ idx+2*(U.L+1) ≤ z) →
    (z < out ∨ out+os4Cells U (t+1)+(U.n+2)*2^U.n ≤ z) → σ.mem z = μ z) ∧
  r ⊆ rr ∧ oracleLightDenseSpan rr idx ((2*(t+1) : ℕ) : ℤ) ∧
  (∀ s ≤ t, oracleLightDenseSpan rr (out+os4Cells U s) (((U.L+2)*(U.catalog s).length : ℕ) : ℤ))

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: one level of `scat`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Time of one `scat` round. -/
def os4ScRnd (c3 n L : ℕ) : ℕ := (n+2)^L*2^n*(os4Rnd c3 n L+20)+300

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA pl pf d : ℕ}
  {U : UnitSpec} {μ : ℕ → ℤ} {r : Set ℤ} {u ws idx out : ℕ}

theorem os4_sc_round (C : OS4ScCtx lim P A c3 prA pcA pl pf d U μ r u ws idx out) (t : ℕ)
    (ht : t < U.L) (σ : State) (rr : Set ℤ) (hloc : σ.loc 6 = t)
    (hI : os4ScInv U μ r u ws idx out t σ rr) :
    IEnds lim P d (os4ScRound pl) σ rr (os4ScRnd c3 U.n U.L)
      (fun σ' r' => σ'.loc 6 = t ∧
        os4ScInv U μ r u ws idx out (t+1) { σ' with loc := Function.update σ'.loc 6 ((t : ℤ)+1) } r') := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l10, l7, l8, l9, hA, hB, hR, hSp, hSl⟩ := hI
  obtain ⟨hs1, hs2⟩ := C.hS
  have hdd := C.hd
  have hcap := C.hcap
  have hws := C.hws
  have hidx := C.hidx
  have hu := C.hu
  have ht1 : t+1 ≤ U.L := ht
  have hszh : U.sizes (t+1) ≤ U.h := (U.hmono ht1).trans U.hsize
  have hszt : U.sizes t ≤ U.sizes (t+1) := U.hmono (Nat.le_succ t)
  set pp : ℕ := out+os4Cells U t with hpp
  set e0 : ℕ := out+os4Cells U (t+1) with he0
  have hc1 : os4Cells U (t+1) = os4Cells U t + (U.L+2)*(U.catalog t).length := os4Cells_succ U t
  have hc2 : os4Cells U (t+2) = os4Cells U (t+1) + (U.L+2)*(U.catalog (t+1)).length :=
    os4Cells_succ U (t+1)
  have hc3 : os4Cells U (t+2) ≤ os4Cells U (U.L+1) := os4Cells_mono U (by omega)
  rw [os4Cells_full] at hc3
  have hK1 : (os4Kids U.n U.h (U.sizes (t+1)) (U.catalog t)).length = (U.catalog (t+1)).length :=
    os4_kids_catalog U t
  have hlen : (U.catalog t).length ≤ (U.n+2)^U.L*2^U.n := by
    have := h2Q3S_cat_len U t ht.le
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht.le))
  -- the size cell
  have hsz : σ.mem (u+(t+2)) = ((U.sizes (t+1) : ℕ) : ℤ) := by
    rw [hB _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    have := C.hSegU (t+2) (by simp; omega)
    simpa using this
  have hszlive : ((u+(t+2) : ℕ) : ℤ) ∈ rr := by
    have := C.hspanU (t+2 : ℕ) (by positivity) (by push_cast; omega)
    exact hR (by simpa using this)
  have hab : |(U.L : ℤ)+2| = U.L+2 := abs_of_nonneg (by positivity)
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have gA : (v 2 +' (v 6 +' k 2)).Gives lim σ ((u+(t+2) : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, l2, hloc, abs_le]; omega
    · simp [Expr.val, Op.eval, l2, hloc]
  have gM := lp_load_gives gA (by omega : u+(t+2) < lim.space) hsz
  unfold os4ScRound
  refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val, Op.eval, l2, hloc])
    hszlive) (by simp [Expr.cost, os4ScRnd] <;> omega) ?_
  have hcard : ∀ p ∈ U.catalog t, p.1.card ≤ U.sizes (t+1) := fun p hp =>
    (os4_cat_card U t ht.le p hp).le.trans hszt
  have C' : OS4Ctx lim P A c3 prA pcA (d+1) U.n U.L U.h (U.sizes (t+1)) pp ws e0 (U.catalog t) σ.mem rr :=
    ⟨C.hch, C.hrows, C.hcopy, ⟨hs1, hs2⟩, by omega, C.hw, hcard, hszh, U.hh, (hA t le_rfl).2,
      hSl t le_rfl, by omega, by omega, by rw [hK1]; omega⟩
  have hlev := os4_level_imeets (p := pl) C' C.hlevel
  have hT' : (U.catalog t).length*(os4Rnd c3 U.n U.L+20) ≤
      (U.n+2)^U.L*2^U.n*(os4Rnd c3 U.n U.L+20) := Nat.mul_le_mul_right _ hlen
  have hnw : ((U.n : ℕ) : ℤ) ≤ lim.word := by
    have : U.n ≤ 16^U.n := by
      have := Nat.lt_two_pow_self (n := U.n)
      have h2 : 2^U.n ≤ 16^U.n := Nat.pow_le_pow_left (by norm_num) _
      omega
    exact le_trans (by exact_mod_cast this) C.hw
  have hLw : ((U.L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L ≤ lim.space)) hs1
  refine os4_callThen (x := 12) hlev ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4ScRnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l0, l1, l3, l7, l8, l9, l10, hsz, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l0, l1, l3, l7, l8, l9, l10, hsz, hpp, he0]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨hret, hseg1, hout1, hr1, hsp1⟩
  rw [os4_W_catalog] at hseg1
  rw [hK1] at hret hout1 hsp1
  have hKt : (U.catalog (t+1)).length ≤ (U.n+2)^U.L*2^U.n := by
    have := h2Q3S_cat_len U (t+1) ht1
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht1))
  have hKw : (((U.catalog (t+1)).length : ℕ) : ℤ) ≤ lim.word := by
    have : (U.catalog (t+1)).length ≤ lim.space := by
      have := Nat.le_mul_of_pos_left (U.catalog (t+1)).length (by omega : 0 < U.L+2); omega
    exact le_trans (by exact_mod_cast this) hs1
  have habt : |(t:ℤ)+1| = t+1 := abs_of_nonneg (by positivity)
  set a1 : ℕ := idx+2*(t+1) with ha1
  have ha1l : a1+1 < lim.space := by omega
  have gS1 : (v 4 +' ((v 6 +' k 1) *' k 2)).Gives lim
      ⟨Function.update (Function.update σ.loc 11 ((U.sizes (t+1) : ℕ) : ℤ)) 12 ret, μ1⟩ (a1 : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l4, hloc, abs_le, habt]; omega
    · simp [Expr.val, Op.eval, Function.update_apply, l4, hloc, ha1]; ring
  have hT1 : os4ScRnd c3 U.n U.L = (U.n+2)^U.L*2^U.n*(os4Rnd c3 U.n U.L+20)+300 := rfl
  refine os4_storeThen (b := a1) (z := (e0 : ℤ)) gS1 ⟨by simp [Expr.Safe], by
    simp [Expr.val, Function.update_apply, l7]⟩ (by omega) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have gS2 : ((v 4 +' ((v 6 +' k 1) *' k 2)) +' k 1).Gives lim
      ⟨Function.update (Function.update σ.loc 11 ((U.sizes (t+1) : ℕ) : ℤ)) 12 ret,
        Function.update μ1 a1 (e0 : ℤ)⟩ ((a1+1 : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l4, hloc, abs_le, habt]; omega
    · simp [Expr.val, Op.eval, Function.update_apply, l4, hloc, ha1]; ring
  refine os4_storeThen (b := a1+1) (z := ret) gS2 ⟨by simp [Expr.Safe], by
    simp [Expr.val, Function.update_apply]⟩ (by omega) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  set M2 : ℕ → ℤ := Function.update (Function.update μ1 a1 (e0 : ℤ)) (a1+1) ret with hM2
  have hM2a : ∀ z, z ≠ a1 → z ≠ a1+1 → M2 z = μ1 z := fun z h1 h2 => by
    simp [hM2, Function.update_apply, h1, h2]
  have hM2b : M2 a1 = e0 := by simp [hM2, Function.update_apply]
  have hM2c : M2 (a1+1) = ret := by simp [hM2, Function.update_apply]
  have hflat : ∀ s, ((U.catalog s).flatMap (h2Q3HistWords U.L)).length = (U.L+2)*(U.catalog s).length :=
    fun s => os4_flat_len U.L _
  have hmono : ∀ s ≤ t, os4Cells U (s+1) ≤ os4Cells U (t+1) := fun s hs =>
    os4Cells_mono U (by omega)
  have hcs : ∀ s, os4Cells U (s+1) = os4Cells U s + (U.L+2)*(U.catalog s).length :=
    fun s => os4Cells_succ U s
  have hm1 : ∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) → (z < e0 ∨ e0+(U.n+2)*2^U.n+(U.L+2)*(U.catalog (t+1)).length ≤ z) →
      μ1 z = σ.mem z := fun z h1 h2 => hout1 z h1 (by rcases h2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  refine os4_setThen (z := (e0:ℤ)) ⟨by simp [Expr.Safe], by simp [Expr.val, l7]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine os4_setThen (z := ((e0+(U.L+2)*(U.catalog (t+1)).length : ℕ) : ℤ)) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · have hcN : e0 + (U.L+2)*(U.catalog (t+1)).length ≤ lim.space := by omega
    have hcZ : (e0 : ℤ) + ((U.L : ℤ)+2)*((U.catalog (t+1)).length : ℕ) ≤ lim.word := by
      have := le_trans (by exact_mod_cast hcN : ((e0 + (U.L+2)*(U.catalog (t+1)).length : ℕ) : ℤ) ≤ lim.space) hs1
      push_cast at this; exact this
    have hp0 : (0 : ℤ) ≤ ((U.L : ℤ)+2)*((U.catalog (t+1)).length : ℕ) := by positivity
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l1, l7, hret, abs_le, hab]
    refine ⟨?_, ?_⟩ <;> omega
  · simp [Expr.val, Op.eval, Function.update_apply, l1, hret, l7]
  refine IEnds.set (e := v 12) (by simp [Expr.Safe, abs_le] <;> omega) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  have hf1 : ∀ z, z < a1 → (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) → z < e0 := fun z h1 h2 => by omega
  have hc2' : os4Cells U (t+1+1) = os4Cells U (t+1) + (U.L+2)*(U.catalog (t+1)).length := hc2
  have hbase : ∀ z, z < ws ∨ ws+h2Q3OSWs U.n ≤ z → z < a1 → M2 z = σ.mem z := fun z h2 h1 => by
    rw [hM2a z (by omega) (by omega), hm1 z h2 (Or.inl (by omega))]
  refine ⟨by simp [Function.update_apply, hloc], ?_⟩
  unfold os4ScInv
  refine ⟨by simp [Function.update_apply, l0], by simp [Function.update_apply, l1],
    by simp [Function.update_apply, l2], by simp [Function.update_apply, l3],
    by simp [Function.update_apply, l4], by simp [Function.update_apply, l5],
    by simp [Function.update_apply, l10], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]; simp [l7, hret, l1, he0, hc2]; ring
  · simp [Function.update_apply, he0]
  · simp [Function.update_apply, hret]
  · intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hs | rfl
    · have hs' : s ≤ t := by omega
      obtain ⟨hA1, hA2⟩ := hA s hs'
      have hc := hcs s
      have hcm := hmono s hs'
      refine ⟨?_, ?_⟩
      · refine os4_seg_congr hA1 fun k hk => ?_
        simp at hk
        show M2 _ = σ.mem _
        rw [hbase _ (Or.inr (by omega)) (by omega)]
      · refine os4_seg_congr hA2 fun k hk => ?_
        rw [hflat] at hk
        show M2 _ = σ.mem _
        rw [hM2a _ (by omega) (by omega), hm1 _ (Or.inr (by omega)) (Or.inl (by omega))]
    · refine ⟨?_, ?_⟩
      · show Seg M2 (idx+2*(t+1)) [((out+os4Cells U (t+1) : ℕ) : ℤ), (((U.catalog (t+1)).length : ℕ) : ℤ)]
        rw [← ha1, os4_seg_cons, os4_seg_cons]
        exact ⟨hM2b, hM2c.trans hret, os4_seg_nil⟩
      · refine os4_seg_congr hseg1 fun k hk => ?_
        rw [hflat] at hk
        show M2 _ = μ1 _
        rw [hM2a _ (by omega) (by omega)]
  · intro z h1 h2 h3
    show M2 z = μ z
    have hz1 : z ≠ a1 := by omega
    have hz2 : z ≠ a1+1 := by omega
    rw [hM2a z hz1 hz2, hm1 z h1 (by rcases h3 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
    exact hB z h1 h2 (by rcases h3 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  · intro x hx
    exact Or.inr (Or.inr (hr1 (hR hx)))
  · intro i hi0 hi1
    have hi1' : i < ((2*(t+1+1) : ℕ) : ℤ) := hi1
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hi2 : i < 2*(t+1+1) := by exact_mod_cast hi1'
    by_cases hi3 : i < 2*(t+1)
    · have := hSp (i : ℤ) (by positivity) (by exact_mod_cast hi3)
      exact Or.inr (Or.inr (hr1 this))
    · have : i = 2*(t+1) ∨ i = 2*(t+1)+1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl (by simp [ha1]))
      · exact Or.inl (by simp [ha1]; ring)
  · intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hs | rfl
    · intro i hi0 hi1
      exact Or.inr (Or.inr (hr1 (hSl s (by omega) i hi0 hi1)))
    · intro i hi0 hi1
      have := hsp1 i hi0 hi1
      exact Or.inr (Or.inr (by simpa [he0] using this))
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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part A: the static facts (word bounds, scan hypotheses, `Ws` bound).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The word and size facts of a unit family of a marg object. -/
theorem m11m_static (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) :
    (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax ∧
    ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word ∧
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word ∧
    (∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) ∧
    ((∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, h5, hBW, hOW⟩ := hH
  have hT : 0 < o.T := by have := τ.isLt; omega
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live hE τ
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨hF0, hcap, hT', hLn⟩ := h2q3mmF0_base_facts o hRec
  have hw := hOW hT
  have hOp := h2Q3SOwnW_pos C
  have hnS : ∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp := fun f => by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  have hL := (hLn τ).1
  have hFs : o.F ≤ h2QSites x hp := hcap.1
  rw [← hL] at hw
  have hw1 : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hOp) hw
  refine ⟨hL, (hLn τ).2, hw1, hw, hnS, ?_⟩
  have hs3 : ∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) = h2QSites x hp+o.F := by
    rw [Finset.sum_add_distrib, hsum]; simp
  rw [hs3]
  refine le_trans ?_ h5
  have : h2QSites x hp+o.F ≤ 5^(h2QSites x hp+1) := by
    have h1 : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]; omega
  exact_mod_cast this

end

end

end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate
noncomputable section
theorem frontierPC_greedy_done : stub_pi% @APSPResearch.Frontier.frontierPC_greedy.stmt :=
  frontierPC_greedy_of_init_done pcCoverLoaded_initialized_done
end
end Frontier
end APSPResearch

end
